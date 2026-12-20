module

public import ym_mass_gap.overlap.feature
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! From angle separation to a dimension-independent bound for
positive measures on two Wilson boundary layers. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real
namespace YMMassGap.Overlap

/-- Keeping the gradient factor is essential at a central holonomy. -/
theorem budget {s d ρ u : ℝ} (hs : 0 ≤ s)
    (hr : 0 ≤ ρ) (hr' : 128*ρ ≤ d) (hu : 0 ≤ u) (hu' : 128*u ≤ d) :
    4 * (ρ*s + ρ^2/2 + u*(s+ρ) + 6*u^2) ≤ d*(s+d)/16 := by
  have a : (128*ρ)^2 ≤ d^2 := pow_le_pow_left₀ (by positivity) hr' 2
  have b : (128*u)^2 ≤ d^2 := pow_le_pow_left₀ (by positivity) hu' 2
  linarith only [a,b,mul_le_mul_of_nonneg_right hr' hs,
    mul_le_mul_of_nonneg_right hu' hs,sq_nonneg (ρ-u),sq_nonneg d]

/-- Joint use of the bound linear in sin θ and the quadratic bound
prevents an artificial loss of two powers at the endpoints. -/
theorem gap {s d t v : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d)
    (ht : d/4 ≤ t) (h1 : s/2 ≤ v) (h2 : d/4 ≤ v) :
    d*(s+d)/16 ≤ 2*t*v := by
  have p := mul_le_mul ht (show (s/2+d/4)/2 ≤ v by linarith)
    (by positivity) (by linarith)
  linarith only [p,mul_nonneg hs hd]

theorem divide {p q A B : ℝ} (hq : 0 ≤ q) (ha : 0 < A)
    (h : (A*p)^2 ≤ B*q) (n : ℕ) (cut : 4^n * B ≤ A^2) :
    4^n*p^2 ≤ q := by
  apply le_of_mul_le_mul_left _ (pow_pos ha 2)
  calc
    _ = 4^n*(A*p)^2 := by ring
    _ ≤ 4^n*(B*q) := by gcongr
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right cut hq

/-- Use a polynomial of degree n in a corrected trace. The conclusion
bounds the actual normalized inner product of the integrated vectors. -/
theorem separated {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {a w : X → H} {c : Y → H}
    (i : Integrable a μ) (k : Integrable w μ) (j : Integrable c ν)
    {s d ρ u : ℝ} (hs : 0 ≤ s) (hd : 0 < d)
    (hr : 0 ≤ ρ) (hr' : 128*ρ ≤ d) (hu : 0 ≤ u) (hu' : 128*u ≤ d)
    (n : ℕ)
    (pos : ∀ x y, 0 ≤ inner ℝ (a x) (c y))
    (test : ∀ x y, (d*(s+d)/16)^n * inner ℝ (a x) (c y) ≤ inner ℝ (w x) (c y))
    (cost : ∀ x z, inner ℝ (w x) (w z) ≤
      ((ρ*s + ρ^2/2 + u*(s+ρ) + 6*u^2)^n)^2 * inner ℝ (a x) (a z)) :
    16^n * (inner ℝ (∫ x, a x ∂μ) (∫ y, c y ∂ν))^2 ≤
      ‖∫ x, a x ∂μ‖^2 * ‖∫ y, c y ∂ν‖^2 := by
  have g := witness i k j (by positivity : 0 ≤ (d*(s+d)/16)^n) pos test cost
  rw [mul_assoc _ (‖_‖^2) (‖_‖^2)] at g
  have cmp := pow_le_pow_left₀ (by positivity) (budget hs hr hr' hu hu') n
  rw [mul_pow] at cmp
  have p := pow_le_pow_left₀ (by positivity) cmp 2
  rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul] at p
  norm_num at p
  have e := divide (by positivity) (by positivity) g (2*n)
    (by rw [pow_mul]; norm_num; exact p)
  rw [pow_mul] at e
  norm_num at e
  exact e

end YMMassGap.Overlap
