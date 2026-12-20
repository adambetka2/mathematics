module

public import ym_mass_gap.continuum_target.foundations
import Mathlib.Algebra.QuadraticDiscriminant

/-! The forward cone from a common lower bound for energy in all inertial frames. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open YMMassGap.ContinuumTarget Set

namespace YMMassGap.ContinuumBridge

/-- A lower bound on squared energy that holds throughout a boost orbit
also bounds the squared energy minus the momentum along the boost. -/
private theorem add_axis {x y z : ℝ} (hz : 0 ≤ z)
    (h : ∀ u : ℝ, 0 ≤ Real.cosh u * x + Real.sinh u * y ∧
      z ≤ (Real.cosh u * x + Real.sinh u * y) ^ 2) :
    z + y ^ 2 ≤ x ^ 2 := by
  let q := fun t : ℝ => (x + y) * (t * t) + (-2 * √z) * t + (x - y)
  have pos (t : ℝ) (ht : 0 < t) : 0 ≤ q t := by
    have b := Real.sqrt_le_iff.mpr (h (Real.log t))
    rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, Real.exp_log ht] at b
    field_simp at b
    unfold q
    linarith
  have all (t : ℝ) : 0 ≤ q t := by
    have c : Continuous q := by unfold q; fun_prop
    have ha : 0 ≤ q |t| := closure_minimal (s := Ioi (0 : ℝ)) (t := {a | 0 ≤ q a})
      (fun a ha => pos a ha) (isClosed_le continuous_const c)
      (by rw [closure_Ioi]; exact abs_nonneg t)
    unfold q at ha ⊢
    rw [← sq, sq_abs] at ha
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self t) (Real.sqrt_nonneg z)]
  have hd := discrim_le_zero (a := x + y) (b := -2 * √z) (c := x - y) all
  unfold discrim at hd
  nlinarith [Real.sq_sqrt hz]

/-- Positivity of the time coordinate after every proper orthochronous
Lorentz transformation forces the full joint energy-momentum cone. -/
theorem forward_of_all_frames (p : X) (h : ∀ Λ : Lorentz, 0 ≤ Λ.L p 0) : Forward p := by
  have h₁ (Λ : Lorentz) : 0 + (Λ.L p 1) ^ 2 ≤ (Λ.L p 0) ^ 2 := by
    apply add_axis le_rfl
    exact fun u => ⟨h ((boost 1 (by decide) u).mul Λ), sq_nonneg _⟩
  have h₂ (Λ : Lorentz) : 0 + (Λ.L p 1) ^ 2 + (Λ.L p 2) ^ 2 ≤ (Λ.L p 0) ^ 2 := by
    apply add_axis (by positivity)
    exact fun u => ⟨h ((boost 2 (by decide) u).mul Λ), h₁ ((boost 2 (by decide) u).mul Λ)⟩
  have h₃ : 0 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 ≤ p 0 ^ 2 := by
    apply add_axis (by positivity)
    exact fun u => ⟨h (boost 3 (by decide) u), h₂ (boost 3 (by decide) u)⟩
  refine ⟨h Lorentz.id, ?_⟩
  simp [mink, Fin.sum_univ_four, sign]
  linarith

/-- A common finite lower bound suffices. For a negative energy, the
average of two opposite boosts would fall below any fixed bound. -/
theorem forward_of_bounded_frames (p : X) (m : ℝ) (h : ∀ Λ : Lorentz, m ≤ Λ.L p 0) :
    Forward p := by
  apply forward_of_all_frames
  intro Λ
  by_contra! he
  have large (a : ℝ) : a < Real.cosh (2 * a) := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp (2 * a), Real.exp_pos (-(2 * a))]
  let u := 2 * (m / Λ.L p 0)
  have low : Real.cosh u * Λ.L p 0 < m := (div_lt_iff_of_neg he).mp (large _)
  have bound (t : ℝ) : m ≤ Real.cosh t * Λ.L p 0 + Real.sinh t * Λ.L p 1 :=
    h ((boost 1 (by decide) t).mul Λ)
  have back := bound (-u)
  rw [Real.cosh_neg, Real.sinh_neg] at back
  linarith only [low, bound u, back]

end YMMassGap.ContinuumBridge
