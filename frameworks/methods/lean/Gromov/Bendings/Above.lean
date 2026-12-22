module

public import Gromov.Bendings.LocalResult
public import Gromov.Bendings.Splice
public import Gromov.Unification.Ambient

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Bendings
open scoped ContDiff Manifold
open Filter Topology Set Targets Rigidity Unification Curved Compare

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {X V : M → R q} {O : Set M} {U : Set (M → R q)}

lemma euclidean_change (X V : M → R q) (c : Chart n M) (d : Chart q (R q)) (x : R n) :
    change (identityMetric q d) (inCharts X c d) (V ∘ c.val.symm) x =
      linearized X V c x := by
  rw [only d,in_std]
  exact funext fun i => funext (identity_change _ _ _ i)

theorem inverse_as_curved (hi : Infinitesimal n U) : Inverts n (identityMetric q) U := by
  obtain ⟨a,b,Ω,r,hr,hΩ,h⟩ := hi
  refine ⟨a,b,fun c _ => Ω c,fun c _ => r c,fun c _ => hr c,?_,?_⟩
  · intro X hx c d x hd
    rw [in_std]
    exact hΩ X hx c x hd.1
  intro X hx g hg
  obtain ⟨V,hv,he,hj⟩ := h X hx g hg
  refine ⟨fun _ => V,along_std X hv,fun c d x hd => ⟨?_,?_⟩⟩
  · exact (euclidean_change X V c d x).trans (he c hd.1)
  · rw [in_std]
    exact hj c x hd.1

theorem bends_iff {Z : Chart q (R q) → M → R q} :
    Ambient.Solves (identityMetric q) X (0 : Tensors n M) Z O ↔
      BendsOn n X (Z (std q)) O := by
  constructor
  · intro h c x hx ho
    have hd : x ∈ Curved.domain X c (std q) := ⟨hx,trivial⟩
    obtain ⟨hs,he⟩ := h.1 c _ _ hd ho
    exact ⟨hs,(euclidean_change _ _ _ _ _).symm.trans he⟩
  intro h
  constructor
  · intro c d x hd ho
    rw [only d,euclidean_change]
    exact h c _ hd.1 ho
  intro d e p _ _ _
  rw [only d,only e]
  change Z (std q) p = fderiv ℝ (id : R q → R q) (X p) (Z (std q) p)
  rw [fderiv_id]
  rfl

lemma constant_bends (hx : SmoothMap n X) (v : R q) (ho : IsOpen O) :
    BendsOn n X (fun _ => v) O :=
  KillingOn.bends ⟨0,v,by simp,fun _ _ => by simp⟩ hx ho

lemma extend_of_splice (hx : SmoothMap n X) (hs : Ambient.Splice n (identityMetric q) X) :
    Extends n X := by
  intro O ho K hk hi
  obtain ⟨W,D,hw,hkw,hwd,hd,hdo,H⟩ := hs O ho K hk hi
  refine ⟨W,D,hw,hkw,hwd,hd,hdo,?_⟩
  intro V hv
  have h₀ : SmoothTensor (0 : Tensors n M) := by
    refine ⟨fun _ => contDiffOn_const,fun _ _ _ _ _ => rfl,?_⟩
    intro c a x _ _ i j
    simp
  obtain ⟨Z,hz,hin,hout⟩ := H _ h₀ (fun _ => V) 0 (bends_iff.mpr hv)
    (bends_iff.mpr (constant_bends hx 0 isOpen_univ))
  exact ⟨Z (std q),bends_iff.mp hz,fun p hp => hin _ p hp (mem_univ _),
    fun p hp => hout _ p hp (mem_univ _)⟩

variable [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ,R n) ∞ M]

theorem extend_of_inverse (hi : Infinitesimal n U) (hu : X ∈ U) (hx : SmoothMap n X) :
    Extends n X :=
  extend_of_splice hx (Ambient.splice (inverse_as_curved hi) identity_ok.1
    (smooth_std.mpr hx) hu)

variable [Nonempty M]

theorem strong77 (hn : 0 < n) (hq : slots n < q) :
    ∃ (k : ℕ) (C : Cover n M) (S : Nash.Machine n q k),
      GoodSet n (Lifting.ClassOf C S) ∧ Infinitesimal n (Lifting.ClassOf C S) ∧
      LocallyOpen n (Lifting.ClassOf C S) ∧ Lifting.Lifts C S ∧
      ∀ X ∈ Lifting.ClassOf C S, Extends n X := by
  obtain ⟨k,C,S,hg,hi,ho,hl⟩ := Lifting.parametric n q hn hq M
  exact ⟨k,C,S,hg,hi,ho,hl,fun X hx => extend_of_inverse hi hx (hg.1 X hx).1⟩

end Gromov.Bendings
end
