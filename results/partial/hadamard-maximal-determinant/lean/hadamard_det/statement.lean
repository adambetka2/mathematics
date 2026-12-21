module
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
@[expose] public section

/-!
# ProofAtlas #372 & #234: Hadamard Maximal Determinant Problem & Hadamard Matrix Existence

Core definitions for the **Hadamard Maximal Determinant Problem** (ProofAtlas `#372`,
`problem.hadamard-maximal-determinant-problem`) and the **Hadamard Matrix Existence
Conjecture** (ProofAtlas `#234`, `problem.the-hadamard-matrix-existence-conjecture`):

* `IsSignMatrix A`: every entry of `A : Matrix (Fin n) (Fin n) ℝ` lies in `{1, -1}`.
* `IsIntSignMatrix A`: integer version `A : Matrix (Fin n) (Fin n) ℤ`.
* `IsHadamard A`: `IsSignMatrix A` and `A * Aᵀ = n • 1` (mutually orthogonal rows).
* `HadamardExistenceConjecture`: for every `k ≥ 1`, a Hadamard matrix of order `4k` exists.
-/

namespace HadamardDet
open scoped Matrix

/-- A real `n × n` matrix with all entries in `{-1, +1}`. -/
def IsSignMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, A i j = 1 ∨ A i j = -1

/-- An integer `n × n` matrix with all entries in `{-1, +1}`. -/
def IsIntSignMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j : Fin n, A i j = 1 ∨ A i j = -1

/-- A real `n × n` Hadamard matrix: `±1` entries with mutually orthogonal rows. -/
def IsHadamard {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsSignMatrix A ∧ A * Aᵀ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- ProofAtlas `#234`: The Hadamard Matrix Existence Conjecture. -/
def HadamardExistenceConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ A : Matrix (Fin (4 * k)) (Fin (4 * k)) ℝ, IsHadamard A

lemma IsSignMatrix.sq_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSignMatrix A) (i j : Fin n) : A i j ^ 2 = 1 := by
  rcases hA i j with h | h <;> simp [h]

lemma IsSignMatrix.mul_self_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSignMatrix A) (i j : Fin n) : A i j * A i j = 1 := by
  rcases hA i j with h | h <;> norm_num [h]

lemma IsSignMatrix.gram_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSignMatrix A) (i : Fin n) : (A * Aᵀ) i i = (n : ℝ) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have h1 : ∀ j : Fin n, A i j * A i j = 1 := fun j => hA.mul_self_eq_one i j
  simp [h1]

lemma IsIntSignMatrix.cast_isSignMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsIntSignMatrix A) : IsSignMatrix (A.map (Int.cast : ℤ → ℝ)) := by
  intro i j
  rcases hA i j with h | h
  · left; simp [h]
  · right; simp [h]

/-- Every real `±1` matrix is the cast of a unique integer `±1` matrix. -/
lemma IsSignMatrix.exists_int {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSignMatrix A) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, IsIntSignMatrix B ∧ A = B.map (Int.cast : ℤ → ℝ) := by
  classical
  refine ⟨Matrix.of fun i j => if A i j = 1 then 1 else -1, ?_, ?_⟩
  · intro i j; simp only [Matrix.of_apply]; split_ifs <;> simp
  · ext i j
    simp only [Matrix.map_apply, Matrix.of_apply]
    rcases hA i j with h | h
    · simp [h]
    · simp [h]

end HadamardDet
