module

public import Gromov.Physics.Shrinking.Dilate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Shrinking
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace

open Gromov.Nash Einstein.Augmented
open scoped Topology

theorem chart_ball {r δ : ℝ} (hr : 0 < r) (hd : r ≤ δ) {x : Vec 3}
    (hx : x ∈ unitBall) : r • x ∈ Metric.ball (0 : Vec 3) δ := by
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have h := (norm_le_euclNorm x).trans_lt ((mem_unitBall_iff_euclNorm x).mp hx)
  exact lt_of_lt_of_le ((mul_lt_mul_of_pos_left h hr).trans_eq (mul_one r)) hd

theorem smooth_off {K U : Set (Vec 3)} {A : Tensor} (hK : IsClosed K)
    (hu : K ⊆ U) (ha : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) (hoff : Off K A) :
    ContDiff ℝ ∞ A := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ K
  · exact ha x (hu hx)
  · have he : A =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
      exact hoff y hy
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem to_test {K : Set (Vec 3)} (hK : IsCompact K) (hk : K ⊆ unitBall)
    {A : Tensor} (ha : ContDiff ℝ ∞ A) (hs : ∀ x, IsSymm (A x)) (ho : Off K A) :
    ∃ h : Test, field h = A ∧ tsupport h.1 ⊆ K := by
  let f (x) : Sym2Tensor := ⟨A x, hs x⟩
  have hc : ContDiff ℝ ∞ f := by
    have he : f = Sym2Tensor.symPartCLM ∘ A := by
      funext x
      exact (Sym2Tensor.symPartCLM_toSMatCLM (f x)).symm
    rw [he]
    exact Sym2Tensor.symPartCLM.contDiff.comp ha
  have ht : tsupport f ⊆ K := by
    refine closure_minimal (fun x hx => ?_) hK.isClosed
    by_contra hn
    exact hx (Sym2Tensor.ext (ho x hn))
  exact ⟨⟨f,hc,hK.of_isClosed_subset (isClosed_tsupport f) ht,ht.trans hk⟩,rfl,ht⟩

theorem dilate_to_test {K : Set (Vec 3)} (hK : IsCompact K) (hk : K ⊆ unitBall)
    {A : Tensor} (ha : ContDiff ℝ ∞ A) (hs : ∀ x, IsSymm (A x))
    {r : ℝ} (hr : 0 < r) (ho : Off ((fun y : Vec 3 => r⁻¹ • y) ⁻¹' K) A) (c : ℝ) :
    ∃ h : Test, field h = rescale c r A ∧ tsupport h.1 ⊆ K := by
  apply to_test hK hk
  · exact (ha.comp (show ContDiff ℝ ∞ (fun x : Vec 3 => r • x) by fun_prop)).const_smul c
  · intro x i j
    simp [rescale, hs (r • x) i j]
  · intro x hx
    have hn : r • x ∉ (fun y : Vec 3 => r⁻¹ • y) ⁻¹' K := by
      simpa only [Set.mem_preimage, inv_smul_smul₀ hr.ne'] using hx
    exact (congrArg (fun y => c • y) (ho _ hn)).trans (smul_zero _)

def support (ρ : CcInfB ℝ) (j : CcInfB EuclVec) : Set (Vec 3) :=
  tsupport ρ.1 ∪ tsupport j.1

theorem support_compact (ρ : CcInfB ℝ) (j : CcInfB EuclVec) : IsCompact (support ρ j) :=
  IsCompact.union (CcInfB.hasCompactSupport ρ) (CcInfB.hasCompactSupport j)

theorem support_subset (ρ : CcInfB ℝ) (j : CcInfB EuclVec) : support ρ j ⊆ unitBall :=
  Set.union_subset (CcInfB.tsupport_subset ρ) (CcInfB.tsupport_subset j)

end Gromov.Physics.Shrinking
