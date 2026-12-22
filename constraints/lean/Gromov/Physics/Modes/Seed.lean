module

public import Gromov.Physics.Curvature

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Modes
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology

def potential (x : E) := x 0 * x 1 * x 2 * rawBump x

theorem smooth : ContDiff ℝ ∞ potential := by
  have hh := rawBump_contDiff
  unfold potential
  fun_prop

theorem inside : tsupport potential ⊆ closedBallE (1/2) :=
  tsupport_mul_subset_right.trans rawBump_tsupport_subset

def curl (φ : E → ℝ) (x : E) : SMat 3 :=
  ![![0,pderiv 2 φ x,-pderiv 1 φ x],![pderiv 2 φ x,0,0],![-pderiv 1 φ x,0,0]]

theorem symmetry (φ : E → ℝ) (x : E) : IsSymm (curl φ x) := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem curl_smooth {φ : E → ℝ} (h : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (curl φ) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [curl] <;> first
    | exact contDiff_const
    | exact pderiv_contDiff _ h
    | exact (pderiv_contDiff _ h).neg

theorem vanishes (x : E) (hx : x ∉ closedBallE (1/2)) : curl potential x = 0 := by
  have hh : potential =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(closedBallE_isCompact (1/2)).isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport (fun hz => hy (inside hz))
  have he (i : Fin 3) : pderiv i potential x = 0 := (pderiv_congr i hh).trans (pderiv_const i _ _)
  funext i j
  fin_cases i <;> fin_cases j <;> simp [curl,he]

theorem tangent {φ : E → ℝ} (h : ContDiff ℝ ∞ φ) (x : E) :
    linHamiltonian flatMetric zeroExtrinsic (curl φ) 0 x = 0 := by
  rw [linHamiltonian_flat_entrywise]
  simp [Fin.sum_univ_succ,curl,pderiv_const,pderiv_neg]
  have h1 := pderiv_comm (x := x) 1 0 (pderiv_contDiff 2 h).contDiffAt
  have h2 := pderiv_comm (x := x) 2 0 (pderiv_contDiff 1 h).contDiffAt
  have he : pderiv 1 (pderiv 2 φ) = pderiv 2 (pderiv 1 φ) :=
    funext fun _ => pderiv_comm _ _ h.contDiffAt
  rw [h1,h2,he]
  ring

theorem coordinate (x : E) : linHamiltonian flatMetric zeroExtrinsic (curl potential) 0 x = 0 :=
  tangent smooth x

theorem seed : ∃ h : Test, field h = curl potential ∧ tsupport h.1 ⊆ closedBallE (1/2) :=
  to_test (closedBallE_isCompact _) (closedBallE_subset_unitBall (by norm_num))
    (curl_smooth smooth) (symmetry _) vanishes

end Gromov.Physics.Modes
