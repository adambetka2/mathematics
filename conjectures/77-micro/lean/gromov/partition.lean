module

public import gromov.transport

@[expose] public section

/-! Local finite sums indexed by the closed supports of a smooth
partition of unity. Points at which a weight vanishes may still
belong to its support. We retain all such indices. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set

namespace Gromov.Targets

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

abbrev Partition (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] :=
  SmoothPartitionOfUnity ℕ 𝓘(ℝ, R n) M univ

def Inside (ρ : Partition n M) (C : Cover n M) : Prop :=
  ρ.IsSubordinate (fun i => interior (C.K i))

lemma Cover.split [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ,R n) ∞ M]
    (C : Cover n M) : ∃ ρ : Partition n M, Inside ρ C := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  exact SmoothPartitionOfUnity.exists_isSubordinate _ isClosed_univ _
    (fun _ => isOpen_interior) (fun p _ => mem_iUnion.mpr (C.covers p))

variable {ρ : Partition n M} {C : Cover n M} {c : Chart n M} {x : R n}

lemma Inside.mem {p : M} {i : ℕ} (h : Inside ρ C) (hi : i ∈ ρ.fintsupport p) :
    p ∈ interior (C.K i) := h i ((ρ.mem_fintsupport_iff p i).mp hi)

lemma Inside.source {p : M} {i : ℕ} (h : Inside ρ C) (hi : i ∈ ρ.fintsupport p) :
    p ∈ (C.chart i).val.source := C.small_inside i (interior_subset (h.mem hi))

lemma Inside.overlap (h : Inside ρ C) (hx : x ∈ c.val.target) {i : ℕ}
    (hi : i ∈ ρ.fintsupport (c.val.symm x)) :
    x ∈ Targets.overlap c (C.chart i) := ⟨hx,h.source hi⟩

lemma absent {i : ℕ} {p : M} (h : i ∉ ρ.fintsupport p) :
    (ρ i : M → ℝ) =ᶠ[𝓝 p] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun he => h ((ρ.mem_fintsupport_iff p i).mpr he))

/-- If every inactive term vanishes, a varying finite sum agrees locally
with the fixed sum indexed by the center's closed supports. -/
lemma sum_near {E F : Type} [TopologicalSpace E] [AddCommMonoid F]
    (ρ : Partition n M) {p : E → M} {z : E} (hp : ContinuousAt p z) (f : ℕ → E → F)
    (hz : ∀ i ∈ ρ.fintsupport (p z), ∀ᶠ y in 𝓝 z, i ∉ ρ.fintsupport (p y) → f i y = 0) :
    (fun y => ∑ i ∈ ρ.fintsupport (p y), f i y) =ᶠ[𝓝 z]
      (fun y => ∑ i ∈ ρ.fintsupport (p z), f i y) := by
  have he : ∀ᶠ y in 𝓝 z, ∀ i ∈ ρ.fintsupport (p z), i ∉ ρ.fintsupport (p y) → f i y = 0 :=
    (Finset.eventually_all _).mpr hz
  filter_upwards [he,hp.eventually (ρ.eventually_fintsupport_subset (p z))] with y hy hs
  exact Finset.sum_subset hs hy

lemma linearized_germ {X V W : M → R q} (he : localMap V c =ᶠ[𝓝 x] localMap W c) :
    linearized X V c x = linearized X W c x := by
  funext i j
  simp only [linearized,partialMap,he.fderiv_eq]

lemma linearized_sum (X : M → R q) (Y : ℕ → M → R q)
    (I : Finset ℕ) (c : Chart n M) (x : R n)
    (hY : ∀ i ∈ I, ContDiffAt ℝ ∞ (localMap (Y i) c) x) (a b : Fin n) :
    linearized X (∑ i ∈ I, Y i) c x a b = ∑ i ∈ I, linearized X (Y i) c x a b := by
  have he : localMap (∑ i ∈ I, Y i) c = ∑ i ∈ I, localMap (Y i) c :=
    funext fun _ => by simp [localMap,Finset.sum_apply]
  have hd : fderiv ℝ (∑ i ∈ I, localMap (Y i) c) x =
      ∑ i ∈ I, fderiv ℝ (localMap (Y i) c) x :=
    (HasFDerivAt.sum fun i hi => ((hY i hi).differentiableAt (by simp)).hasFDerivAt).fderiv
  unfold linearized partialMap
  rw [Finset.sum_comm (s := I)]
  have heval (v : R n) : (∑ i ∈ I, fderiv ℝ (localMap (Y i) c) x) v =
      ∑ i ∈ I, fderiv ℝ (localMap (Y i) c) x v :=
    map_sum (ContinuousLinearMap.apply ℝ (R q) v) _ _
  simp only [he,hd,heval,Finset.sum_apply,
    Finset.mul_sum,Finset.sum_add_distrib]

end Gromov.Targets
end
