module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The finite form Q in the proof of stress-innovation.md (1)

Only the local Hankel identities through q are needed. The discriminant
argument works for a semidefinite form and complex mixed pairings.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ComplexInnerProductSpace ComplexConjugate
namespace YMMassGap.StressForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def Q (q : ℕ) (x y : ℕ → E) : ℂ :=
  ⟪x 0,y 0⟫ - ⟪x 1,y 1⟫ + (q:ℂ)⁻¹ * ⟪x q,y q⟫

def Hankel (q : ℕ) (x y : ℕ → E) : Prop :=
  ∀ i : ℕ, i + 2 ≤ q → ⟪x i, y (i+2)⟫ = ⟪x (i+1), y (i+1)⟫

theorem diagonal (q : ℕ) (x : ℕ → E) :
    (Q q x x).re = ‖x 0‖^2 - ‖x 1‖^2 + ‖x q‖^2 / q := by
  have e : Q q x x = ((‖x 0‖^2 - ‖x 1‖^2 + ‖x q‖^2 / (q:ℝ) : ℝ) : ℂ) := by
    simp only [Q, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, div_eq_inv_mul]
  rw [e, Complex.ofReal_re]

theorem convexity {q : ℕ} {x : ℕ → E} (hx : Hankel q x x) (i : ℕ) (hi : i+2 ≤ q) :
    ‖x i‖^2 - 2*‖x (i+1)‖^2 + ‖x (i+2)‖^2 = ‖x i - x (i+2)‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ), hx i hi, inner_self_eq_norm_sq]

theorem slope {q : ℕ} {x : ℕ → E} (hx : Hankel q x x) :
    (q:ℝ) * (‖x 1‖^2 - ‖x 0‖^2) ≤ ‖x q‖^2 - ‖x 0‖^2 := by
  have step (i : ℕ) (hi : i+1 ≤ q) :
      ‖x 1‖^2 - ‖x 0‖^2 ≤ ‖x (i+1)‖^2 - ‖x i‖^2 := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have c := convexity hx i hi
      have h := ih (by omega)
      change _ ≤ ‖x (i+2)‖^2 - ‖x (i+1)‖^2
      linarith only [c,h,sq_nonneg ‖x i - x (i+2)‖]
  have sum (n : ℕ) (hn : n ≤ q) :
      (n:ℝ) * (‖x 1‖^2 - ‖x 0‖^2) ≤ ‖x n‖^2 - ‖x 0‖^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith only [ih (by omega), step n hn]
  exact sum q le_rfl

theorem positive {q : ℕ} (hq : 0 < q) {x : ℕ → E} (hx : Hankel q x x) :
    0 ≤ (Q q x x).re := by
  rw [diagonal]
  have h : 0 < (q:ℝ) := by positivity
  field_simp
  linarith only [slope hx, sq_nonneg ‖x 0‖]

private theorem expansion (q : ℕ) (y u : ℕ → E) (t : ℝ) :
    let z := Q q y u
    let x := fun i => ((t:ℂ)*z) • y i + u i
    (Q q x x).re = (‖z‖^2 * (Q q y y).re) * (t*t) +
      (2 * ‖z‖^2) * t + (Q q u u).re := by
  intro z x
  have sym : Q q u y = conj z := by
    simp only [z,Q,map_add,map_sub,map_mul,map_inv₀,map_natCast,inner_conj_symm]
  have e : Q q x x = (t:ℂ)*t*(conj z*z)*Q q y y +
      t*(conj z*z) + t*z*Q q u y + Q q u u := by
    simp only [x,z,Q,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
      map_mul,Complex.conj_ofReal]
    ring
  rw [e, sym, mul_assoc (t:ℂ) z, mul_comm z (conj z), Complex.conj_mul']
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem cauchy {q : ℕ} (hq : 0 < q) {y u : ℕ → E}
    (hyy : Hankel q y y) (hyu : Hankel q y u) (huy : Hankel q u y) (huu : Hankel q u u) :
    ‖Q q y u‖^2 ≤ (Q q y y).re * (Q q u u).re := by
  by_cases hz : Q q y u = 0
  · simpa only [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)] using
      mul_nonneg (positive hq hyy) (positive hq huu)
  have h (t : ℝ) : 0 ≤ (‖Q q y u‖^2 * (Q q y y).re) * (t*t) +
      (2 * ‖Q q y u‖^2) * t + (Q q u u).re := by
    rw [← expansion q y u t]
    apply positive hq
    intro i hi
    simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
      hyy i hi,hyu i hi,huy i hi,huu i hi]
  have d := discrim_le_zero h
  unfold discrim at d
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ‖Q q y u‖^2)
  linarith only [d]

end YMMassGap.StressForm
