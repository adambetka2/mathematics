module

public import gromov.piece_rule

@[expose] public section

/-! The global finite-order infinitesimal inverse on a Whitney-open
dense family of immersions. This proves the original proposition A. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Universal

namespace Gromov.Targets

variable {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {C : Cover n M} {ρ : Partition n M} {A : Plan.System n q} {b : RingX n q}

def region (C : Cover n M) (ρ : Partition n M) (b : RingX n q) (k : ℕ) (c : Chart n M) :
    Set (Inputs n q k) :=
  {z | z.1 ∈ c.val.target ∧ ∀ i ∈ ρ.fintsupport (c.val.symm z.1),
    MvPolynomial.aeval (atMap c (C.chart i) k z) b ≠ 0}

def globalRule (C : Cover n M) (ρ : Partition n M) (A : Plan.System n q)
    (b : RingX n q) (k : ℕ) (c : Chart n M) : Rule n q k k :=
  fun z => ∑ i ∈ ρ.fintsupport (c.val.symm z.1), partRule ρ i c (C.chart i) A b k z

variable [IsManifold 𝓘(ℝ,R n) ∞ M]

theorem region_open (hρ : Inside ρ C) (b : RingX n q) (k : ℕ) (c : Chart n M) :
    IsOpen (region C ρ b k c) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  let p : Inputs n q k → M := c.val.symm ∘ Prod.fst
  have hp : ContinuousAt p z := (c.val.symm.continuousAt hz.1).comp (f := Prod.fst) continuousAt_fst
  have he : ∀ᶠ w in 𝓝 z, ∀ i ∈ ρ.fintsupport (p z),
      MvPolynomial.aeval (atMap c (C.chart i) k w) b ≠ 0 := by
    refine (Finset.eventually_all _).mpr fun i hi => ?_
    have hc := (Expr.polynomial_smooth (z := atMap c (C.chart i) k) (x := z)
      (atMap_smooth (hρ.overlap hz.1 hi)) b).continuousAt
    exact hc.preimage_mem_nhds (isOpen_ne.mem_nhds (hz.2 i hi))
  filter_upwards [continuousAt_fst.preimage_mem_nhds (c.val.open_target.mem_nhds hz.1),
    hp.eventually (ρ.eventually_fintsupport_subset (p z)),he] with w hw hs he'
  exact ⟨hw,fun i hi => he' i (hs hi)⟩

theorem globalRule_smooth (hρ : Inside ρ C) (A : Plan.System n q) (b : RingX n q)
    (k : ℕ) (c : Chart n M) :
    ContDiffOn ℝ ∞ (globalRule C ρ A b k c) (region C ρ b k c) := by
  intro z hz
  let p : Inputs n q k → M := c.val.symm ∘ Prod.fst
  have hp : ContinuousAt p z := (c.val.symm.continuousAt hz.1).comp (f := Prod.fst) continuousAt_fst
  let f := fun i => partRule ρ i c (C.chart i) A b k
  have hv : ∀ i ∈ ρ.fintsupport (p z), ∀ᶠ w in 𝓝 z, i ∉ ρ.fintsupport (p w) → f i w = 0 := by
    intro i hi
    have ho := hρ.overlap hz.1 hi
    filter_upwards [continuousAt_fst.preimage_mem_nhds
      ((overlap_open _ _).mem_nhds ho)] with w hw
    exact fun hn => partRule_zero (x := w.1) hw hn A b w.2
  have hs : ContDiffAt ℝ ∞ (fun w => ∑ i ∈ ρ.fintsupport (p z), f i w) z :=
    ContDiffAt.sum fun i hi => partRule_smooth ρ i A b (hρ.overlap hz.1 hi) (hz.2 i hi)
  exact (hs.congr_of_eventuallyEq (sum_near ρ hp f hv)).contDiffWithinAt

theorem region_mem (hρ : Inside ρ C) {X : M → R q} (hX : X ∈ C.admissible b k)
    (c : Chart n M) (x : R n) (hx : x ∈ c.val.target) :
    (x,jet k (localMap X c) x) ∈ region C ρ b k c := by
  refine ⟨hx,fun i hi => ?_⟩
  have ho := hρ.overlap hx hi
  rw [atMap_jet ho hX.1]
  exact hX.2 i _ ⟨_,interior_subset (hρ.mem hi),rfl⟩

theorem globalRule_eq (hρ : Inside ρ C) (A : Plan.System n q) (b : RingX n q)
    {X : M → R q} {h : Tensors n M} (hX : SmoothMap n X) (hh : SmoothTensor h)
    (c : Chart n M) (x : R n) (hx : x ∈ c.val.target) :
    localMap (glue C ρ A b X h) c x =
      globalRule C ρ A b (Expr.budget A b) c (x,jet (Expr.budget A b) (localMap X c) x)
        (jet (Expr.budget A b) (h c) x) := by
  let k := Expr.budget A b
  let L := ContinuousLinearMap.apply ℝ (R q) (jet k (h c) x)
  change glue C ρ A b X h (c.val.symm x) =
    L (globalRule C ρ A b k c (x,jet k (localMap X c) x))
  rw [globalRule,map_sum,glue]
  exact Finset.sum_congr rfl fun _ hi => (partRule_eq hρ A b hX hh hx hi).symm

variable [T2Space M]

theorem infinitesimal (hρ : Inside ρ C) (hA : Plan.Inverts A b) :
    Infinitesimal n (C.admissible b (Expr.budget A b)) := by
  let k := Expr.budget A b
  refine ⟨k,k,region C ρ b k,globalRule C ρ A b k,
    fun c => ⟨region_open hρ b k c,globalRule_smooth hρ A b k c⟩,
    fun _ hX => region_mem hρ hX,?_⟩
  intro X hX h hh
  exact ⟨glue C ρ A b X h,glue_smooth hρ hX hh,glue_inverse hρ hA hX hh,
    globalRule_eq hρ A b hX.1 hh⟩

/-- The Euclidean-target infinitesimal inversion statement of item 77,
with the same quantified proposition as in targets.lean. -/
theorem microflexibility : Microflexibility := by
  intro n q hn hq M hM htop hsep hcount hcharts hman
  obtain ⟨C,ρ,A,b,hρ,hA,hU,_⟩ := global_linear hn hq M
  exact ⟨_,hU,infinitesimal hρ hA⟩

end Gromov.Targets
end
