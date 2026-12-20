module

public import ym_mass_gap.quantum_rigidity.detector_angles
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Tactic.Linarith

/-!
Two-particle detector, detector-coupling.md, Candidate to keep for the Wilson trial.
The two radii are integrated against Lebesgue measure on the positive half-line.
The relative cosine has Lebesgue measure on [-1,1]. Overall solid-angle constants
cancel in the ratios. A one-particle exponent u includes the Gaussian form factor.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Set Filter
namespace YMMassGap.DetectorRadial

def moment (j : ℕ) (u : ℝ → ℝ) :=
  ∫ x : ℝ in Ioi 0, x^j * exp (u x)

def pair (u : ℝ → ℝ) :=
  ∫ p : ℝ in Ioi 0, ∫ k : ℝ in Ioi 0, ∫ z : ℝ in (-1)..1,
    (p*k)^2 * DetectorAngles.total p k z * exp (u p + u k)

theorem finite (j : ℕ) {u : ℝ → ℝ} (hc : Continuous u)
    (hu : ∀ x : ℝ, 0 < x → u x ≤ -(x^2)) :
    IntegrableOn (fun x => x^j * exp (u x)) (Ioi (0 : ℝ)) := by
  have h : IntegrableOn (fun x : ℝ => x^j * exp (-(x^2))) (Ioi 0) := by
    simpa only [Real.rpow_natCast, neg_one_mul] using
      integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos
        (s := (j:ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  apply Integrable.mono' h (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ x^j * exp (u x))]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hu x hx)) (by positivity)

theorem factor {u : ℝ → ℝ} (hc : Continuous u)
    (hu : ∀ x : ℝ, 0 < x → u x ≤ -(x^2)) :
    pair u = 4 * moment 4 u * moment 2 u := by
  have h₂ := finite 2 hc hu
  have h₄ := finite 4 hc hu
  have h (p k : ℝ) :
      2 * (p^4*k^2+p^2*k^4) * exp (u p + u k) =
        (2*(p^4 * exp (u p))) * (k^2 * exp (u k)) +
        (2*(p^2 * exp (u p))) * (k^4 * exp (u k)) := by
    rw [exp_add]
    ring
  have inner (p : ℝ) :
      (∫ k : ℝ in Ioi 0, 2 * (p^4*k^2+p^2*k^4) * exp (u p + u k)) =
        (p^4 * exp (u p)) * (2 * moment 2 u) +
        (p^2 * exp (u p)) * (2 * moment 4 u) := by
    simp_rw [h]
    rw [integral_add (h₂.integrable.const_mul _) (h₄.integrable.const_mul _),
      integral_const_mul, integral_const_mul]
    unfold moment
    ring
  unfold pair
  simp_rw [DetectorAngles.angular, inner]
  rw [integral_add (h₄.integrable.mul_const _) (h₂.integrable.mul_const _),
      integral_mul_const, integral_mul_const]
  unfold moment
  ring

end YMMassGap.DetectorRadial
