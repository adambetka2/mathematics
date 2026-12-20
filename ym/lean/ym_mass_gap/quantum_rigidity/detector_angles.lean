module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Ring

/-!
The relative cosine z in pair_trial (detector-coupling.md, Candidate to keep
for the Wilson trial). For equal coefficients the angular integration can
be done before either radial integration. The arbitrary radial multiplier
can include the form factor, loss and predictor.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace YMMassGap.DetectorAngles

def total (p k z : ℝ) := p^2 + k^2 + 2*p*k*z

def trial (s a b p k z : ℝ) :=
  exp (-s * (a * total p k z + b * total p k (-z)))

theorem matched (s a p k z : ℝ) :
    trial s a a p k z = exp (-2*s*a*p^2) * exp (-2*s*a*k^2) := by
  rw [← exp_add]
  unfold trial total
  congr 1
  ring

theorem angular (p k c : ℝ) :
    (∫ z : ℝ in (-1)..1, (p*k)^2 * total p k z * c) =
      2 * (p^4*k^2 + p^2*k^4) * c := by
  unfold total
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (f := fun _ : ℝ => p^2+k^2) (g := fun z : ℝ => 2*p*k*z)
      intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_id]
  simp only [smul_eq_mul]
  ring

theorem reduce (p k c s a : ℝ) (n : ℕ) :
    (∫ z : ℝ in (-1)..1, (p*k)^2 * total p k z * (c * trial s a a p k z ^ n)) =
      2 * (p^4*k^2 + p^2*k^4) *
        (c * (exp (-2*s*a*p^2) * exp (-2*s*a*k^2)) ^ n) := by
  simp only [matched]
  exact angular _ _ _

end YMMassGap.DetectorAngles
