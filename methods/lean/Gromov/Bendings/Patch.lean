module

public import Gromov.Bendings.Increment

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Bendings.Paths
open scoped ContDiff Manifold
open Filter Topology Set Targets Nash Patching Lifting

variable {n q k : ℕ} {P M : Type} [TopologicalSpace P] [TopologicalSpace M]
    [ChartedSpace (R n) M] {K D : Set M} {C : Cover n M} {S : Machine n q k}
    {ρ : Partition n M} {g : P → Tensors n M} {Y : Time × P → M → R q}

structure Data (K : Set M) (g : P → Tensors n M) : Prop where
  smooth : ∀ p, SmoothTensor (g p)
  joint : ∀ c x, x ∈ c.val.target → ∀ p, Family (fun z => g z c) p x
  off : ∀ p c x, x ∈ c.val.target → c.val.symm x ∉ K → g p c x = 0

lemma maps_smooth {X : P → M → R q} (hx : Maps n univ X) (p : P) : SmoothMap n (X p) :=
  fun c x hc => (hx c x hc trivial p).atPt.contDiffWithinAt

def pieceSet (K : Set M) (ρ : Partition n M) (i : ℕ) := K ∩ tsupport (ρ i : M → ℝ)

lemma Data.outside (hg : Data K g) (ρ : Partition n M) (i : ℕ) (p : P)
    (c : Chart n M) (x : R n) (hx : x ∈ c.val.target) (hy : c.val.symm x ∉ pieceSet K ρ i) :
    ρ i (c.val.symm x) • g p c x = 0 := by
  by_cases hz : c.val.symm x ∈ K
  · have hi : i ∉ ρ.fintsupport (c.val.symm x) :=
      fun h => hy ⟨hz,(ρ.mem_fintsupport_iff _ _).mp h⟩
    rw [show ρ i (c.val.symm x) = 0 from (absent hi).eq_of_nhds,zero_smul]
  rw [hg.off p c x hx hz,smul_zero]

lemma Data.cut_off (hg : Data K g) (ρ : Partition n M) (i : ℕ) (p : P) (c : Chart n M) :
    Off (c.val '' pieceSet K ρ i) (cut ρ i (g p) c) := by
  intro x hx
  by_cases hy : x ∈ c.val.target
  · rw [(cut_in ρ i _ hy).eq_of_nhds]
    exact hg.outside ρ i p c x hy fun h => hx ⟨_,h,c.val.right_inv hy⟩
  simp [cut,hy]

variable [IsManifold 𝓘(ℝ,R n) ∞ M]

lemma Data.family (hg : Data K g) (ρ : Partition n M) (i : ℕ) (c : Chart n M)
    {x : R n} (hx : x ∈ c.val.target) (p : P) :
    Family (fun a => cut ρ i (g a) c) p x := by
  have hw : Family (fun _ : P => fun z => ρ i (c.val.symm z)) p x :=
    Family.const (reg_weight ρ i hx)
  apply (hw.bilin (hg.joint c x hx p) (ContinuousLinearMap.lsmul ℝ ℝ)).congr
  filter_upwards [c.val.open_target.eventually_mem hx] with y hy
  intro a
  exact ((cut_in ρ i (g a) hy).eq_of_nhds).symm

variable [T2Space M] [CompactSpace P]

theorem patch (hρ : Inside ρ C) (hk : IsCompact K) (hi : K ⊆ interior D) (hg : Data K g)
    (hy : Maps n univ Y) (hfit : ∀ p, Y (0,p) ∈ ClassOf C S) (i : ℕ) :
    ∃ U : Time × P → M → R q, Remainder n U ∧ (∀ p, U (0,p) = 0) ∧
      (∀ a, EqOn (U a) 0 Dᶜ) ∧ ∀ᶠ t in 𝓝 (0 : Time), ∀ p (c : Chart n M) x, x ∈ c.val.target →
        (metric (n := n) (Y (t,p) + U (t,p)) - metric (n := n) (Y (t,p))) c x =
          (t.val^2 * ρ i (c.val.symm x)) • g p c x := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  let d := C.chart i
  let E := pieceSet K ρ i
  have hE : IsCompact E := hk.inter_right (isClosed_tsupport _)
  have he : E ⊆ interior D ∩ interior (C.K i) := fun _ h => ⟨hi h.1,hρ i h.2⟩
  obtain ⟨L,hl,hel,hli⟩ := exists_compact_between hE
    (isOpen_interior.inter isOpen_interior) he
  have hld : L ⊆ D := fun _ h => interior_subset (hli h).1
  have hlk : L ⊆ C.K i := fun _ h => interior_subset (hli h).2
  have hd : L ⊆ d.val.source := hlk.trans (C.small_inside i)
  have hed : E ⊆ d.val.source := hel.trans (interior_subset.trans hd)
  have hw : d.val '' E ⊆ interior (d.val '' L) :=
    (image_mono hel).trans (interior_maximal (image_mono interior_subset)
      (d.val.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hd)))
  have ht : d.val '' L ⊆ d.val.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact d.val.map_source (hd hz)
  let F := fun a => localMap (Y a) d
  let G := fun p => cut ρ i (g p) d
  have hF : On (d.val '' L) F := fun a x hx => hy d x (ht hx) trivial a
  have hG : On (d.val '' L) G := fun p x hx => hg.family ρ i d (ht hx) p
  have hfit' : ∀ p, ∀ x ∈ d.val '' L, jet k (F (0,p)) x ∈ S.domain := by
    rintro p _ ⟨z,hz,rfl⟩
    exact (hfit p).2 i z (hlk hz) trivial
  obtain ⟨u,hu,ho,h₀,h₁,h₂⟩ := increment S
    (hE.image_of_continuousOn (d.val.continuousOn.mono hed))
    (hl.image_of_continuousOn (d.val.continuousOn.mono hd)) hw hF hG hfit'
    (fun p => cut_symm ρ i (hg.smooth p) d) (fun p => hg.cut_off ρ i p d)
  let U := fun a => place d (u a)
  have hU : Remainder n U := place_bound hl hd hu ho h₂
  have out (a) : EqOn (U a) 0 Lᶜ := fun _ hz => support_place hd (ho a) hz
  refine ⟨U,hU,fun p => ?_,fun a _ hz => out a (fun h => hz (hld h)),?_⟩
  · funext z
    simp [U,h₀,place]
  filter_upwards [h₁] with t htime
  intro p c x hx
  by_cases hz : c.val.symm x ∈ L
  · have hov : x ∈ overlap c d := ⟨hx,hd hz⟩
    have hs := maps_smooth hy (t,p)
    apply tensor_scale ((metric_tensor (hs.add (maps_smooth hU.maps (t,p)))).sub
      (metric_tensor hs)) (hg.smooth p) hov
    let y := changeCoord c d x
    have hxy : y ∈ d.val.target := (switched hov).1
    have hloc : localMap (Y (t,p) + U (t,p)) d =ᶠ[𝓝 y] F (t,p) + u (t,p) :=
      (EventuallyEq.refl _ (F (t,p))).add (place_germ hxy _)
    have hphi : phi (localMap (Y (t,p) + U (t,p)) d) y = phi (F (t,p) + u (t,p)) y := by
      simp only [phi,pair,hloc.fderiv_eq]
    change phi (localMap (Y (t,p) + U (t,p)) d) y - phi (F (t,p)) y =
      (t.val^2 * ρ i (c.val.symm x)) • g p d y
    rw [hphi,htime p,Pi.add_apply,add_sub_cancel_left,Pi.smul_apply,mul_smul]
    have hweight : G p y = ρ i (c.val.symm x) • g p d y := by
      rw [show G p = cut ρ i (g p) d from rfl,(cut_in ρ i _ hxy).eq_of_nhds,weighted]
      exact congrArg (fun z => ρ i z • g p d y) (d.val.left_inv (hd hz))
    rw [hweight]
  have hlocal : Y (t,p) + U (t,p) =ᶠ[𝓝 (c.val.symm x)] Y (t,p) :=
    (hl.isClosed.isOpen_compl.eventually_mem hz).mono fun _ h => add_eq_left.mpr (out _ h)
  have hz' : c.val.symm x ∉ E := fun h => hz (interior_subset (hel h))
  rw [Pi.sub_apply,Pi.sub_apply,metric_congr hx hlocal,sub_self,mul_smul,
    hg.outside ρ i p c x hx hz',smul_zero]

end Gromov.Bendings.Paths
end
