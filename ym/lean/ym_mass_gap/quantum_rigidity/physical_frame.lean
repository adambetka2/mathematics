module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Basic.Real.Basic

/-!
# Varying endpoint frames in the physical score calculation

Section 3 of stress-physical-score.md. We use the squared smallest
singular value via its variational inequality and take the rotation
action on the bracket and the edge velocity as data.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
namespace YMMassGap.PhysicalFrame

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def hs (M : Matrix ι κ ℝ) : ℝ := ∑ j, M.col j ⬝ᵥ M.col j

theorem flip (M : Matrix ι κ ℝ) : hs Mᵀ = hs M := by
  simp only [hs, dotProduct, col_apply, transpose_apply]
  exact sum_comm

def pinv (A : Matrix (Fin 3) ι ℝ) : Matrix (Fin 3) ι ℝ := (A*Aᵀ)⁻¹*A

theorem cancel (A : Matrix (Fin 3) ι ℝ) (rank : IsUnit (A*Aᵀ).det) :
    pinv A * Aᵀ = 1 := by
  rw [pinv, Matrix.mul_assoc, nonsing_inv_mul _ rank]

theorem compress (A : Matrix (Fin 3) ι ℝ) (rank : IsUnit (A*Aᵀ).det)
    {s : ℝ} (lower : ∀ x, s^2*(x ⬝ᵥ x) ≤ (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x))
    (M : Matrix ι κ ℝ) : s^2*hs (pinv A * M) ≤ hs M := by
  rw [hs, hs, mul_sum]
  apply sum_le_sum
  intro j _
  rw [col_mul_eq_mulVec_col]
  let v := M.col j
  let x := pinv A *ᵥ v
  let w := Aᵀ *ᵥ x
  have e : A *ᵥ w = A *ᵥ v := by
    simp only [w,x,pinv,mulVec_mulVec]
    rw [← Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ rank]
  have z : w ⬝ᵥ w = v ⬝ᵥ w := by
    change w ⬝ᵥ (Aᵀ *ᵥ x) = v ⬝ᵥ (Aᵀ *ᵥ x)
    rw [dotProduct_transpose_mulVec, dotProduct_transpose_mulVec, e]
  have g : 0 ≤ (v-w) ⬝ᵥ (v-w) :=
    sum_nonneg fun _ _ => mul_self_nonneg _
  rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm w v] at g
  apply (lower x).trans
  change w ⬝ᵥ w ≤ v ⬝ᵥ v
  linarith

abbrev Vec := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def bracket (v : Vec) : Mat :=
  !![0, -2*v 2, 2*v 1; 2*v 2, 0, -2*v 0; -2*v 1, 2*v 0, 0]

def axis (L : Mat) : Vec :=
  ![(L 2 1 - L 1 2)/4, (L 0 2 - L 2 0)/4, (L 1 0 - L 0 1)/4]

theorem skew (L : Mat) : 2 • bracket (axis L) = L-Lᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [bracket,axis,two_smul] <;> ring

theorem scale (v : Vec) : hs (bracket v) = 8*(v ⬝ᵥ v) := by
  simp [hs, dotProduct, bracket, Fin.sum_univ_succ]
  ring

theorem contract (M : Mat) : 8*(axis M ⬝ᵥ axis M) ≤ hs M := by
  simp [hs, dotProduct, axis, Fin.sum_univ_succ]
  linarith only [sq_nonneg (M 0 0), sq_nonneg (M 1 1), sq_nonneg (M 2 2),
    sq_nonneg (M 0 1 + M 1 0), sq_nonneg (M 0 2 + M 2 0), sq_nonneg (M 1 2 + M 2 1)]

theorem rotate (R : Mat) (orth : R*Rᵀ = 1) (M : Mat) : hs (M*Rᵀ) = hs M := by
  rw [← flip, ← flip M, transpose_mul, transpose_transpose]
  apply sum_congr rfl
  intro j _
  rw [col_mul_eq_mulVec_col]
  have h : Rᵀ * R = 1 := mul_eq_one_comm.mp orth
  have g := dotProduct_transpose_mulVec R (Mᵀ.col j) (R *ᵥ Mᵀ.col j)
  rw [mulVec_mulVec, h, one_mulVec] at g
  exact g.symm

theorem transport (R : Mat) (ad : ∀ v, R * bracket v * Rᵀ = bracket (R *ᵥ v)) (L : Mat) :
    axis (R * L * Rᵀ) = R *ᵥ axis L := by
  have e : 2 • bracket (axis (R * L * Rᵀ)) = 2 • bracket (R *ᵥ axis L) := by
    rw [skew, ← ad, ← Matrix.smul_mul, ← Matrix.mul_smul, skew, Matrix.mul_sub,
      Matrix.sub_mul, transpose_mul, transpose_transpose, transpose_mul, Matrix.mul_assoc,
      Matrix.mul_assoc]
  have h (v : Vec) : axis (2 • bracket v) = 2 • v := by
    ext i
    fin_cases i <;> norm_num [axis,bracket,two_smul] <;> ring
  have g := congrArg axis e
  rw [h,h] at g
  ext i
  have t := congrFun g i
  simp only [two_smul, Pi.add_apply] at t
  linarith

theorem recover (A B DA DB : Matrix (Fin 3) ι ℝ) (R DR : Mat) (b : Vec)
    (ra : IsUnit (A*Aᵀ).det) (rb : IsUnit (B*Bᵀ).det) (orth : R*Rᵀ = 1)
    (ad : ∀ v, R * bracket v * Rᵀ = bracket (R *ᵥ v)) (vel : DR*Rᵀ = bracket b) :
    let D := DAᵀ*R*B + Aᵀ*DR*B + Aᵀ*R*DB
    axis (pinv A * D * (pinv B)ᵀ * Rᵀ) =
      b - axis (DA*(pinv A)ᵀ) + R *ᵥ axis (DB*(pinv B)ᵀ) := by
  intro D
  have c : B * (pinv B)ᵀ = 1 := by
    simpa using congrArg Matrix.transpose (cancel B rb)
  have f : pinv A * D * (pinv B)ᵀ * Rᵀ =
      (DA*(pinv A)ᵀ)ᵀ + bracket b + R*(DB*(pinv B)ᵀ)*Rᵀ := by
    simp only [D, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, cancel A ra,
      Matrix.one_mul, Matrix.mul_assoc _ B, c, Matrix.mul_one, transpose_mul,
      transpose_transpose, Matrix.mul_assoc _ R Rᵀ, orth, vel]
  rw [f, ← transport R ad]
  generalize DA * (pinv A)ᵀ = L₁
  generalize R * (DB * (pinv B)ᵀ) * Rᵀ = L₂
  ext i
  fin_cases i <;> simp [axis, bracket, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Per-edge estimate in (5), using the same axis at every incidence of a vertex. -/
theorem edge (A B DA DB : Matrix (Fin 3) ι ℝ) (R DR : Mat) (b : Vec)
    (ra : IsUnit (A*Aᵀ).det) (rb : IsUnit (B*Bᵀ).det) (orth : R*Rᵀ = 1)
    (ad : ∀ v, R * bracket v * Rᵀ = bracket (R *ᵥ v)) (vel : DR*Rᵀ = bracket b)
    {s t : ℝ} (sa : ∀ x, s^2*(x ⬝ᵥ x) ≤ (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x))
    (sb : ∀ x, t^2*(x ⬝ᵥ x) ≤ (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x)) :
    let u := b - axis (DA*(pinv A)ᵀ) + R *ᵥ axis (DB*(pinv B)ᵀ)
    8*s^2*t^2*(u ⬝ᵥ u) ≤ hs (DAᵀ*R*B + Aᵀ*DR*B + Aᵀ*R*DB) := by
  intro u
  let D := DAᵀ*R*B + Aᵀ*DR*B + Aᵀ*R*DB
  have low := contract (pinv A * D * (pinv B)ᵀ * Rᵀ)
  rw [rotate R orth, recover A B DA DB R DR b ra rb orth ad vel] at low
  have upper := compress B rb sb (pinv A * D)ᵀ
  rw [flip, ← flip (pinv B * _), transpose_mul, transpose_transpose] at upper
  have g := (mul_le_mul_of_nonneg_left low (sq_nonneg t)).trans upper
  have k := (mul_le_mul_of_nonneg_left g (sq_nonneg s)).trans (compress A ra sa D)
  dsimp [u,D] at *
  linarith only [k]

end YMMassGap.PhysicalFrame
