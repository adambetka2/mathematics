module

public import Gromov.Bendings.Statement

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Bendings
open scoped ContDiff Manifold
open Filter Topology Set Matrix Targets Rigidity Unification

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {X V Y : M → R q} {O K W : Set M}

theorem global_iff : BendsOn n X V univ ↔
    SmoothMap n V ∧ same (linearized X V) (0 : Tensors n M) := by
  constructor
  · intro h
    exact ⟨fun c => (onPatch_iff c.val.open_target _).mp
      (fun x => (h c _ x.property trivial).1),fun c _ hx => (h c _ hx trivial).2⟩
  · rintro ⟨hs,he⟩ c x hx _
    exact ⟨patch_of_map hs c ⟨x,hx⟩,he c hx⟩

lemma BendsOn.congr (h : BendsOn n X V O) (ho : IsOpen W) (hi : W ⊆ O)
    (he : EqOn Y V W) : BendsOn n X Y W := by
  intro c x hx hw
  have hh : localMap Y c =ᶠ[𝓝 x] localMap V c :=
    local_congr hx (he.eventuallyEq_of_mem (ho.mem_nhds hw))
  obtain ⟨hs,hz⟩ := h c x hx (hi hw)
  exact ⟨hs.congr_of_eventuallyEq hh,(linearized_germ hh).trans hz⟩

lemma skew_pair {A : MatQ q} (ha : Aᵀ = -A) (u v : R q) :
    u ⬝ᵥ (A *ᵥ v) + v ⬝ᵥ (A *ᵥ u) = 0 := by
  rw [dotProduct_mulVec,← mulVec_transpose,ha,neg_mulVec,neg_dotProduct,
    dotProduct_comm v,neg_add_cancel]

theorem KillingOn.bends (h : KillingOn X V O) (hx : SmoothMap n X) (ho : IsOpen O) :
    BendsOn n X V O := by
  obtain ⟨A,b,ha,hv⟩ := h
  let L : R q →L[ℝ] R q := A.mulVecLin.toContinuousLinearMap
  intro c x hc hy
  have hs := patch_of_map hx c ⟨x,hc⟩
  have he : localMap V c =ᶠ[𝓝 x] fun y => (L ∘ localMap X c) y + b :=
    local_congr (X := V) (Y := fun z => L (X z) + b) hc
      (Filter.eventually_of_mem (ho.mem_nhds hy) fun z hz => hv z hz)
  refine ⟨((L.contDiff.contDiffAt.comp x hs).add contDiffAt_const).congr_of_eventuallyEq he,?_⟩
  have hp (i : Fin n) : partialMap V c x i = A *ᵥ partialMap X c x i := by
    unfold partialMap
    rw [he.fderiv_eq,fderiv_add_const,fderiv_comp _ L.differentiableAt
      (hs.differentiableAt (by simp)),L.fderiv]
    rfl
  funext i j
  rw [linearized, Finset.sum_add_distrib, hp, hp]
  exact skew_pair ha _ _

theorem BendsOn.polarize (h : BendsOn n X V O) (hx : SmoothMap n X) (t : ℝ) :
    Realizes n (X - t • V) (X + t • V) O := by
  intro c x hc hy
  obtain ⟨hs,he⟩ := h c x hc hy
  have hX := patch_of_map hx c ⟨x,hc⟩
  refine ⟨hX.add (hs.const_smul t),?_⟩
  have df := hX.differentiableAt (by simp)
  have dg := hs.differentiableAt (by simp)
  have plus (i : Fin n) : partialMap (X + t • V) c x i =
      partialMap X c x i + t • partialMap V c x i := by
    change fderiv ℝ (localMap X c + t • localMap V c) x _ = _
    rw [fderiv_add df (dg.const_smul t),fderiv_const_smul dg]
    rfl
  have minus (i : Fin n) : partialMap (X - t • V) c x i =
      partialMap X c x i - t • partialMap V c x i := by
    change fderiv ℝ (localMap X c - t • localMap V c) x _ = _
    rw [fderiv_sub df (dg.const_smul t),fderiv_const_smul dg]
    rfl
  funext i j
  apply sub_eq_zero.mp
  calc
    _ = 2 * t * linearized X V c x i j := by
      simp only [metric,linearized,plus,minus,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
        smul_eq_mul,← Finset.sum_sub_distrib,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [he]

variable [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ,R n) ∞ M]

theorem truncate (X : M → R q) (ho : IsOpen O) (hk : IsCompact K) (hi : K ⊆ O) :
    ∃ W D : Set M, IsOpen W ∧ K ⊆ W ∧ W ⊆ D ∧ IsCompact D ∧ D ⊆ O ∧
      ∀ V, BendsOn n X V O → ∃ Y, SmoothMap n Y ∧ EqOn Y V W ∧ EqOn Y 0 Dᶜ := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  obtain ⟨D,hd,hkd,hdo⟩ := exists_compact_between hk ho hi
  obtain ⟨χ,hχ,h₀,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,R n) (n := ⊤) hk.isClosed hkd
  let W := interior D ∩ interior {z | χ z = 1}
  have hw : K ⊆ W := subset_inter hkd (subset_interior_iff_mem_nhdsSet.mpr hχ)
  refine ⟨W,D,isOpen_interior.inter isOpen_interior,hw,
    inter_subset_left.trans interior_subset,hd,hdo,?_⟩
  intro V hv
  let Y := fun z => χ z • V z
  have out : EqOn Y 0 Dᶜ := fun z hz => by simp [Y,h₀ z hz]
  refine ⟨Y,?_,fun z hz => by rw [show Y z = χ z • V z from rfl,
    show χ z = 1 from interior_subset hz.2,one_smul],out⟩
  intro c
  apply (onPatch_iff c.val.open_target _).mp
  intro x
  by_cases h : c.val.symm x.val ∈ D
  · exact (scalar_of_smooth χ.contMDiff c x).fun_smul (hv c _ x.property (hdo h)).1
  apply (contDiffAt_const (c := (0 : R q))).congr_of_eventuallyEq
  exact local_congr (X := Y) (Y := 0) x.property
    (out.eventuallyEq_of_mem (hd.isClosed.isOpen_compl.mem_nhds h))

end Gromov.Bendings
end
