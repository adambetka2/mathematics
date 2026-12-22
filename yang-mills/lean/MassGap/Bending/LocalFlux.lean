module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace YMMassGap.Bending.LocalFlux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem selection (z : E → E) (x y : E) (iso : ∀ v w, ⟪z v,z w⟫ = ⟪v,w⟫)
    (hx : z x = x) (hy : z y = -y) : ⟪x,y⟫ = 0 := by
  have p := iso x y
  rw [hx, hy, inner_neg_right] at p
  linarith

theorem relative_sign {ι : Type*} [Fintype ι] (z : ι → E → E)
    (x u : E) (c : ι → ℝ) (iso : ∀ i v w, ⟪z i v,z i w⟫ = ⟪v,w⟫)
    (hx : ∀ i, z i x = x) (hc : ∑ i, c i = 0) :
    ⟪x,∑ i, c i • z i u⟫ = 0 := by
  have p (i : ι) : ⟪x,z i u⟫ = ⟪x,u⟫ := by
    simpa only [hx] using iso i x u
  simp only [inner_sum, real_inner_smul_right, p, ← Finset.sum_mul, hc, zero_mul]

theorem leakage (x y r : E) (h : ⟪x,y - r⟫ = 0) :
    |⟪x,y⟫| ≤ ‖x‖ * ‖r‖ := by
  rw [inner_sub_right, sub_eq_zero] at h
  rw [h]
  exact abs_real_inner_le_norm x r

def HankelNine (v : ℤ → E) : Prop :=
  ∀ i j k l : ℤ, -4 ≤ i → i ≤ 4 → -4 ≤ j → j ≤ 4 →
    -4 ≤ k → k ≤ 4 → -4 ≤ l → l ≤ 4 → i + j = k + l → ⟪v i,v j⟫ = ⟪v k,v l⟫

def diff (v : ℤ → E) (i h : ℤ) : E := v (i-h) - v i + (v (i+h) - v i)

theorem diff_hankel (v : ℤ → E) (hv : HankelNine v)
    (i j k l : ℤ) (hi : -2 ≤ i ∧ i ≤ 2) (hj : -2 ≤ j ∧ j ≤ 2)
    (hk : -2 ≤ k ∧ k ≤ 2) (hl : -2 ≤ l ∧ l ≤ 2) (eq : i+j = k+l) :
    ⟪diff v i 2,diff v j 2⟫ = ⟪diff v k 2,diff v l 2⟫ := by
  unfold HankelNine at hv
  simp only [diff, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  repeat' first | (apply hv <;> omega) | congr 1

theorem double_identity (v : ℤ → E) (hv : HankelNine v) :
    ⟪diff v 0 2,diff v 0 4⟫ =
      4 * ‖diff v 0 2‖^2 + ‖diff v 1 2 - diff v (-1) 2‖^2 := by
  have decomp : diff v 0 4 =
      diff v (-2) 2 + diff v 0 2 + (diff v 0 2 + diff v 2 2) := by
    norm_num [diff]
    abel
  have a := diff_hankel v hv 0 (-2) (-1) (-1) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have b := diff_hankel v hv 0 2 1 1 (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have c := diff_hankel v hv 1 (-1) 0 0 (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [decomp, norm_sub_sq_real]
  simp only [inner_add_right, a, b, c, real_inner_self_eq_norm_sq]
  ring

theorem double (v : ℤ → E) (hv : HankelNine v) :
    4 * ‖diff v 0 2‖ ≤ ‖diff v 0 4‖ := by
  by_cases h : ‖diff v 0 2‖ = 0
  · rw [h, mul_zero]; exact norm_nonneg _
  have p := real_inner_le_norm (diff v 0 2) (diff v 0 4)
  rw [double_identity v hv] at p
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
  nlinarith only [p, sq_nonneg ‖diff v 1 2 - diff v (-1) 2‖]

omit [InnerProductSpace ℝ E] in
theorem dyadic (w : ℕ → E) (n : ℕ) (d : ∀ i < n, 4 * ‖w i‖ ≤ ‖w (i+1)‖) :
    (4:ℝ)^n * ‖w 0‖ ≤ ‖w n‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (fun i hi => d i (by omega)))
      (by norm_num : (0:ℝ) ≤ 4)).trans (d n (by omega))

theorem interior {E : Type*} [NormedAddCommGroup E] (w : ℕ → E) (n : ℕ) (d : ∀ i < n, 4 * ‖w i‖ ≤ ‖w (i+1)‖)
    {r s b : ℝ} (hr : 0 ≤ r) (last : r ≤ 2 * (2:ℝ)^n * s)
    (bound : ‖w n‖ ≤ 4 * b) : r^2 * ‖w 0‖ ≤ 16 * s^2 * b := by
  have p := (dyadic w n d).trans bound
  have e : (2 * (2:ℝ)^n * s)^2 = 4 * 4^n * s^2 := by
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm n, pow_mul]
    norm_num
  have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr last 2) (norm_nonneg (w 0))
  rw [e] at a
  nlinarith only [a, mul_le_mul_of_nonneg_left p (sq_nonneg s)]

theorem midpoint (u v w : E) (h : ⟪u,w⟫ = ⟪v,v⟫) :
    2 * ‖v‖^2 ≤ ‖u‖^2 + ‖w‖^2 := by
  have p := sq_nonneg ‖u-w‖
  rw [norm_sub_sq_real, h, real_inner_self_eq_norm_sq] at p
  linarith

theorem projection {ι : Type*} [Fintype ι] (v : ι → E) (proj : E)
    (proj_eq : ∑ i, v i = (Fintype.card ι : ℝ) • proj)
    {B : ℝ} (budget : ∀ i, ∑ j, |⟪v i,v j⟫| ≤ B) :
    (Fintype.card ι : ℝ)^2 * ‖proj‖^2 ≤ (Fintype.card ι : ℝ) * B := by
  have p := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => le_abs_self ⟪v i,v j⟫)).trans (budget i))
  simp only [← inner_sum, ← sum_inner, proj_eq, real_inner_self_eq_norm_sq,
    norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_pow,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at p
  exact p

theorem sparse {ι : Type*} [Fintype ι] (x : ι → E) {B V : ℝ} (hV : 0 < V)
    (orth : ∀ i j, i ≠ j → ⟪x i,x j⟫ = 0)
    (one : ∀ i, V^2 * ‖x i‖^2 ≤ V * B) :
    V * ‖∑ i, x i‖^2 ≤ (Fintype.card ι : ℝ) * B := by
  have p (i : ι) : V * ⟪x i,∑ j, x j⟫ ≤ B := by
    rw [inner_sum, Finset.sum_eq_single i, real_inner_self_eq_norm_sq]
    · apply le_of_mul_le_mul_left _ hV
      rw [← mul_assoc, ← sq]
      exact one i
    · exact fun j _ hj => orth i j (Ne.symm hj)
    · simp
  have z := Finset.sum_le_sum (s := Finset.univ) (fun i _ => p i)
  simp only [← Finset.mul_sum, ← sum_inner, real_inner_self_eq_norm_sq,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at z
  exact z

theorem excess {m k e d : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) (hd : 0 < d)
    (cone : e^2 ≤ m^2 + k^2) (missing : k + d ≤ e) :
    0 < m ∧ 2*k*d + d^2 ≤ m^2 := by
  have p : 2*k*d + d^2 ≤ m^2 := by
    nlinarith only [cone, pow_le_pow_left₀ (add_nonneg hk hd.le) missing 2]
  exact ⟨by nlinarith [mul_nonneg hk hd.le], p⟩

theorem translates {ι : Type*} [Fintype ι] (v : ι → E) (x y : E)
    (hy : ‖y‖ = 1) {r : ℝ} (h : ∀ i, |⟪x,y⟫ - ⟪v i,y⟫| ≤ r) :
    (Fintype.card ι : ℝ) * |⟪x,y⟫| ≤ ‖∑ i, v i‖ + (Fintype.card ι : ℝ) * r := by
  have p := (Finset.abs_sum_le_sum_abs (fun i => ⟪x,y⟫ - ⟪v i,y⟫) Finset.univ).trans
    (Finset.sum_le_sum (fun i _ => h i))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← sum_inner] at p
  have a := abs_real_inner_le_norm (∑ i, v i) y
  rw [hy, mul_one] at a
  rw [← abs_of_nonneg (Nat.cast_nonneg (Fintype.card ι) : 0 ≤ (Fintype.card ι : ℝ)),
    ← abs_mul, abs_of_nonneg (Nat.cast_nonneg (Fintype.card ι) : 0 ≤ (Fintype.card ι : ℝ))]
  have b := abs_add_le ((Fintype.card ι : ℝ) * ⟪x,y⟫ - ⟪∑ i, v i,y⟫) ⟪∑ i, v i,y⟫
  rw [sub_add_cancel] at b
  linarith

theorem full_average {ι : Type*} [Fintype ι] (A : E →ₗ[ℝ] E)
    (h : ∀ z, ‖A z‖ ≤ ‖z‖) (x : E) (v : ι → E) (fix : ∀ i, A (v i) = A x) :
    (Fintype.card ι : ℝ)^2 * ‖A x‖^2 ≤
        ∑ i, ∑ j, ⟪v i,v j⟫ := by
  have p := pow_le_pow_left₀ (norm_nonneg _) (h (∑ i, v i)) 2
  simp only [map_sum, fix, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    mul_pow] at p
  simp only [← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  exact p

theorem correlations {ι : Type*} [Fintype ι] (c d : ι → ℝ)
    (s : ∀ i, |d i| ≤ |c i|) :
    (∑ i, d i)^2 ≤ (Fintype.card ι : ℝ) * ∑ i, (c i)^2 := by
  have p := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1:ℝ)) d
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at p
  apply p.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum (fun i _ => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (s i) 2)

theorem select_sign {bad mean tol lower loss : ℝ}
    (ht : 0 < tol) (h : 0 ≤ lower) (markov : bad * tol ≤ mean)
    (good : (1 - bad) * lower ≤ loss) :
    (tol - mean) * lower ≤ tol * loss := by
  nlinarith only [mul_le_mul_of_nonneg_right markov h, mul_le_mul_of_nonneg_left good ht.le]

theorem bounded_test {q b variance cost time d : ℝ}
    (ht : 0 < time) (hd : 0 < d) (balance : b ≤ 1/4)
    (retained : 1 - 2*q - b ≤ variance)
    (heat : time * cost ≤ 2*q)
    (stiff : 1/2 ≤ variance → d * variance ≤ cost) :
    min (1/8) (time*d/4) ≤ q := by
  by_cases h : 1/8 ≤ q
  · exact (min_le_left _ _).trans h
  have v : 1/2 ≤ variance := by linarith
  have a : d * (1/2) ≤ cost := (mul_le_mul_of_nonneg_left v hd.le).trans (stiff v)
  apply (min_le_right _ _).trans
  nlinarith only [mul_le_mul_of_nonneg_left a ht.le, heat]

end YMMassGap.Bending.LocalFlux
