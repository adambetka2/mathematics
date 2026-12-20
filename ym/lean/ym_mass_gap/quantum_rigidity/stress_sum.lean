module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Finite Hankel sums for a time-odd trial

The telescoping and selection steps in the proof of (1) in
ym/notes/wightman/stress-innovation.md. All indices on each side of the
Gram matrix stay inside the stated finite window.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped InnerProductSpace
namespace YMMassGap.StressSum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {v u : ℕ → E} {q K k : ℕ}

def Rect (n m : ℕ) (v u : ℕ → E) :=
  ∀ i j a b : ℕ, i ≤ n → j ≤ m → a ≤ n → b ≤ m → i+j = a+b →
    ⟪v i,u j⟫_ℂ = ⟪v a,u b⟫_ℂ

abbrev Hankel (n : ℕ) := @Rect E _ _ n n

def y (v : ℕ → E) (k i : ℕ) := ∑ j ∈ range k, v (i+2*j)

/-- The three local Gram identities used by the positive form on u and y. -/
theorem hankel_yy (h : Hankel (q+2*K) v v) (hk : k ≤ K) (i : ℕ) (hi : i+2 ≤ q) :
    ⟪y v k i, y v k (i+2)⟫_ℂ = ⟪y v k (i+1), y v k (i+1)⟫_ℂ := by
  unfold y
  rw [sum_inner, sum_inner]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [inner_sum, inner_sum]
  apply sum_congr rfl
  intro a ha
  rw [mem_range] at ha
  apply h <;> omega

theorem hankel_yu (h : Rect (q+2*K) q v u) (hk : k ≤ K) (i : ℕ) (hi : i+2 ≤ q) :
    ⟪y v k i, u (i+2)⟫_ℂ = ⟪y v k (i+1), u (i+1)⟫_ℂ := by
  unfold y
  rw [sum_inner, sum_inner]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  apply h <;> omega

theorem hankel_uy (h : Rect (q+2*K) q v u) (hk : k ≤ K) (i : ℕ) (hi : i+2 ≤ q) :
    ⟪u i, y v k (i+2)⟫_ℂ = ⟪u (i+1), y v k (i+1)⟫_ℂ := by
  unfold y
  rw [inner_sum, inner_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [← inner_conj_symm, ← inner_conj_symm (u (i+1))]
  congr 1
  apply h <;> omega

private theorem telescope {m : ℕ} (h : Rect (q+2*K) m v u) (hk : k ≤ K) {r : ℕ}
    (hr : r+1 ≤ m) :
    ⟪y v k 0,u r⟫_ℂ - ⟪y v k 1,u (r+1)⟫_ℂ =
    ⟪v 0,u r⟫_ℂ - ⟪v (2*k),u r⟫_ℂ := by
  unfold y
  rw [sum_inner, sum_inner, ← sum_sub_distrib]
  trans ∑ j ∈ range k, (⟪v (2*j),u r⟫_ℂ - ⟪v (2*(j+1)),u r⟫_ℂ)
  · apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [zero_add, h (1+2*j) (r+1) (2*(j+1)) r (by omega) hr
      (by omega) (by omega) (by omega)]
  · simpa using sum_range_sub' (fun j => ⟪v (2*j),u r⟫_ℂ) k

theorem mixed (hq : 0 < q) (h : Rect (q+2*K) q v u) (hk : k ≤ K) :
    ⟪y v k 0,u 0⟫_ℂ - ⟪y v k 1,u 1⟫_ℂ = ⟪v 0 - v (2*k),u 0⟫_ℂ := by
  rw [inner_sub_left]
  exact telescope h hk (by omega)

theorem diagonal (h : Hankel (q+2*K) v v) (hk : k ≤ K) :
    ⟪y v k 0,y v k 0⟫_ℂ - ⟪y v k 1,y v k 1⟫_ℂ =
      ((∑ j ∈ range k, (‖v j‖^2 - ‖v (j+k)‖^2) : ℝ) : ℂ) := by
  conv_lhs =>
    lhs; arg 3; unfold y
  conv_lhs =>
    rhs; arg 3; unfold y
  rw [inner_sum, inner_sum, ← sum_sub_distrib, Complex.ofReal_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [zero_add, add_comm 1, telescope h hk (by omega),
    h 0 (2*j) j j (by omega) (by omega) (by omega) (by omega) (by omega),
    h (2*k) (2*j) (j+k) (j+k) (by omega) (by omega) (by omega) (by omega) (by omega),
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

omit [InnerProductSpace ℂ E] in
private theorem subsum (budget : ∑ i ∈ range (q+2*K+1), ‖v i‖^2 ≤ 1/2)
    (f : ℕ → ℕ) (hinj : Function.Injective f) (h : ∀ i < k, f i ≤ q+2*K) :
    ∑ i ∈ range k, ‖v (f i)‖^2 ≤ 1/2 := by
  have sub : (range k).image f ⊆ range (q+2*K+1) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (h i (mem_range.mp hi)))
  rw [← sum_image (f := fun i => ‖v i‖^2) hinj.injOn]
  exact (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _).trans budget

theorem diagonal_le (h : Hankel (q+2*K) v v) (hk : k ≤ K)
    (budget : ∑ i ∈ range (q+2*K+1), ‖v i‖^2 ≤ 1/2) :
    (⟪y v k 0,y v k 0⟫_ℂ - ⟪y v k 1,y v k 1⟫_ℂ).re ≤ 1/2 := by
  rw [diagonal h hk, Complex.ofReal_re, sum_sub_distrib]
  exact (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)).trans
    (subsum (k := k) budget id Function.injective_id (fun i hi => by simp; omega))

omit [InnerProductSpace ℂ E] in
theorem norm_le (hk : k ≤ K)
    (budget : ∑ i ∈ range (q+2*K+1), ‖v i‖^2 ≤ 1/2) :
    ‖y v k q‖^2 ≤ (K:ℝ)/2 := by
  have part := subsum (k := k) budget (fun i => q+2*i)
    (by intro i j e; dsimp at e; omega) (by intro i hi; omega)
  unfold y
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine (sq_sum_le_card_mul_sum_sq (s := range k) (f := fun j => ‖v (q+2*j)‖)).trans ?_
  rw [card_range, div_eq_mul_one_div (K:ℝ)]
  exact mul_le_mul (by exact_mod_cast hk) part (sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)

omit [InnerProductSpace ℂ E] in
theorem select (hK : 0 < K)
    (budget : ∑ i ∈ range (q+2*K+1), ‖v i‖^2 ≤ 1/2) :
    ∃ k, 1 ≤ k ∧ k ≤ K ∧ ‖v (2*k)‖^2 ≤ 1/(2*(K:ℝ)) := by
  have part := subsum (k := K) budget (fun i => 2*(i+1))
    (by intro i j e; dsimp at e; omega) (by intro i hi; omega)
  by_contra! h
  have lt : (∑ _i ∈ range K, 1/(2*(K:ℝ))) < ∑ i ∈ range K, ‖v (2*(i+1))‖^2 := by
    refine sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hK.ne') ?_
    intro i hi
    exact h (i+1) (by omega) (mem_range.mp hi)
  have e : (∑ _i ∈ range K, 1/(2*(K:ℝ))) = 1/2 := by
    rw [sum_const, card_range, nsmul_eq_mul]
    field_simp
  exact (not_lt_of_ge part) (e ▸ lt)

end YMMassGap.StressSum
