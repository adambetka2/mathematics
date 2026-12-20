module

public import gromov.quantum.gtg.dynamics

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
namespace Gromov.Quantum.GTG

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
variable {ι : Type*} [Fintype ι] {L : ℝ} {w : ι → K} {j : ι → H}
open Transfer
variable {T : H →L[ℝ] H} {Ω : H}

/-- Any approximate reconstruction yields a computable lower estimate.
The coefficient penalty prevents an ill-conditioned inverse from faking coverage. -/
theorem reconstruction (j : ι → H) (x : H) (c : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    s * (‖x‖^2 - ‖mix j c-x‖^2 - s * power c) ≤ power (response j x) := by
  have he : 2*s*⟪mix j c,x⟫ ≤ power (response j x) + s^2*power c := by
    simp only [mix, sum_inner, real_inner_smul_left, power, response, mul_sum,
      ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    nlinarith only [sq_nonneg (⟪j i,x⟫ - s*c i)]
  rw [norm_sub_sq_real]
  linarith only [he, mul_nonneg hs (sq_nonneg ‖mix j c‖)]

theorem Tests.of_reconstruction (h : Tests T w j) (B : Block T Ω)
    (hw : Overlap w L) (hL : 0 < L) {s η : ℝ} (hs : 0 ≤ s)
    (fit : ∀ x, ⟪x,Ω⟫ = 0 → ∃ c, ‖mix j c-x‖^2 + s * power c ≤ η * ‖x‖^2) :
    Coercive T Ω (s*(1-η)/L) := by
  apply h.coercive B hw hL
  intro x hx
  obtain ⟨c,hc⟩ := fit x hx
  refine le_trans ?_ (reconstruction j x c hs)
  linarith only [mul_le_mul_of_nonneg_left hc hs]

end Gromov.Quantum.GTG
