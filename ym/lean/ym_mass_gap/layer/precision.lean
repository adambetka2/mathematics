module

public import ym_mass_gap.layer.reflection
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp

/-! Four potentially large directions in a Gaussian integral. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset
namespace YMMassGap.Layer

/-- After subtracting the mean, the transverse cross term is at most
one quarter of the ordinary gradient form. -/
theorem transverse {c e j : ℝ} (hc : 3/4 ≤ c) (he : 0 ≤ e)
    (hj : |j| ≤ e) : e/2 ≤ c*e-2*(1/8)*j := by
  linarith only [mul_le_mul_of_nonneg_right hc he,(abs_le.mp hj).2]

theorem high_log {x t : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2)
    (ht' : t ≤ 1) : -log (1-t*x) ≤ 2*x := by
  have hp : 0 < 1-t*x := by nlinarith
  have e := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at e
  apply le_trans e
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hp]
  have p := mul_le_mul_of_nonneg_right (show 1-x ≤ 1-t*x by nlinarith)
    (show 0 ≤ 2*x+1 by positivity)
  linarith only [p,mul_nonneg hx (sub_nonneg.mpr hu)]

theorem low_log {x b : ℝ} (hu : x ≤ 1) (hb : 1 ≤ b) :
    -log (1-(1-b⁻¹)*x) ≤ log b := by
  have p : 0 < b := by linarith
  have n : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have a : b⁻¹ ≤ 1-(1-b⁻¹)*x := by nlinarith
  have l := log_le_log (inv_pos.mpr p) a
  rw [log_inv] at l
  linarith

/-- Only four eigenvalues incur a log b cost. All others together
are controlled by the trace on the mean-zero subspace. -/
theorem determinant {ι : Type*} (s : Finset ι) (x : ι → ℝ) (u : Fin 4 → ℝ)
    {b : ℝ} (hb : 1 ≤ b) (hu : ∀ i, u i ≤ 1)
    (hx : ∀ i ∈ s, 0 ≤ x i) (trace : ∑ i ∈ s, x i ≤ 1/4) :
    ((∑ i, -log (1-(1-b⁻¹)*u i)) +
      (∑ i ∈ s, -log (1-(1-b⁻¹)*x i)))/2 ≤ 2*log b+1/4 := by
  have p : 0 < b := by linarith
  have l : ∑ i, -log (1-(1-b⁻¹)*u i) ≤ ∑ _i : Fin 4, log b :=
    sum_le_sum (fun i _ => low_log (hu i) hb)
  have h : ∑ i ∈ s, -log (1-(1-b⁻¹)*x i) ≤ ∑ i ∈ s, 2*x i := by
    refine sum_le_sum fun i hi => high_log (hx i hi) ?_
      (by simp [p.le])
    linarith [single_le_sum hx hi]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at l
  rw [← mul_sum] at h
  linarith

/-- The diagonal potential gives a deterministic payment because every
spin has length one. Its extensive part cancels from the twist estimate. -/
theorem current_budget {logTwist logMoment cost b : ℝ}
    (small : cost ≤ 1/64)
    (gaussian : logTwist + (b-1)*cost ≤ 2*log b+1/4)
    (tilt : logMoment - b*cost ≤ logTwist) :
    logMoment ≤ 2*log b+1 := by linarith

end YMMassGap.Layer
