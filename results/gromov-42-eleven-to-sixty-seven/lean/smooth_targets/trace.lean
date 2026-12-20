module
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic.LinearCombination
@[expose] public section
noncomputable section
namespace Wave3.SmoothTargets.Trace
open Matrix
variable {K I : Type} [Field K] [CharZero K] {m : ℕ}
abbrev Mat (m : ℕ) (K : Type) := Matrix (Fin m) (Fin m) K

def diff (d : Derivation ℚ K K) (A : Mat m K) : Mat m K := A.map d

/-- Two consecutive lower-order matrices U and V in bases transported
by the distinguished direction t. E records any defect in the second
layer. In a genuine commuting representation it is zero. -/
structure Layers (m : ℕ) (t : I) (D : I → Derivation ℚ K K) (ξ : I → K) where
  T : I → Mat m K
  U : I → Mat m K
  V : I → Mat m K
  E : I → I → Mat m K
  upper : ∀ i a b, b < a → T i a b = 0
  diagonal : ∀ i a, T i a a = ξ i
  unit : T t = 1
  before : U t = 0
  after : V t = 0
  normalized : ∀ i, E t i = 0
  exchange : ∀ i j,
    T i * U j + V i * T j + diff (D i) (T j) =
    T j * U i + V j * T i + diff (D j) (T i) + E i j

variable {t : I} {D : I → Derivation ℚ K K} {ξ : I → K} (L : Layers m t D ξ)

lemma diff_one (d : Derivation ℚ K K) : diff d (1 : Mat m K) = 0 := by
  ext i j
  simp only [diff,map_apply,Matrix.one_apply]
  split <;> simp

lemma increment (i : I) : L.V i = L.U i + diff (D t) (L.T i) := by
  have e := L.exchange t i
  rw [L.before,L.after,L.unit,L.normalized,diff_one] at e
  simpa using e.symm

lemma diag_product (i j k : I) (a : Fin m) :
    (diff (D i) (L.T j) * L.T k) a a = D i (ξ j) * ξ k := by
  rw [Matrix.mul_apply,Finset.sum_eq_single a]
  · simp [diff,L.diagonal]
  · intro b _ e
    rcases lt_or_gt_of_ne e with h|h
    · simp [diff,L.upper _ _ _ h]
    · rw [L.upper _ _ _ h,mul_zero]
  · simp

lemma tr_product (i j k : I) :
    trace (diff (D i) (L.T j) * L.T k) = m * (D i (ξ j) * ξ k) := by
  simp [trace,diag_product L]

lemma tr_diff (i j : I) : trace (diff (D i) (L.T j)) = m * D i (ξ j) := by
  simp [trace,diff,L.diagonal]

def curl (t : I) (D : I → Derivation ℚ K K) (ξ : I → K) (i j : I) :=
  D i (ξ j) - D j (ξ i) + D t (ξ i) * ξ j - D t (ξ j) * ξ i

theorem defect (i j : I) : trace (L.E i j) = m * curl t D ξ i j := by
  have e := congrArg Matrix.trace (L.exchange i j)
  rw [increment L i,increment L j] at e
  simp only [Matrix.add_mul,Matrix.trace_add,tr_product L,tr_diff L,
    Matrix.trace_mul_comm (L.T i) (L.U j),Matrix.trace_mul_comm (L.T j) (L.U i)] at e
  unfold curl
  linear_combination -e

theorem frobenius (hm : 0 < m) (h : ∀ i j, trace (L.E i j) = 0) (i j : I) :
    curl t D ξ i j = 0 := by
  have e := h i j
  rw [defect] at e
  exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr hm.ne')
end Wave3.SmoothTargets.Trace
