module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic

/-!
# S³ Multilinear Peeling Inequalities, 4-State Bounds, and 2-Channel Perron Trace

This module formalizes the exact rational and real inequalities used in the
half-integer / spin-1 multi-cycle peeling channel (`P_4state`, `C_P`, `root_odd_fac`):

1. Universal pairwise S³ peeling inequalities (`rat_full`, `tr_2ns`, `tr_1ns`) proved
   for **all** `s_u, s_v : ℕ`.
2. Exact rational 4-state peeling polynomial `p4State t q` (for `α = 8`), its exact
   values at `t = 1, 2`, and the **universal asymptotic upper bound**
   `p4State t q ≤ (85 / 4) ^ q = 21.25 ^ q` proved for **all** `t ≥ 1` and `q ≤ 4`.
3. Universal S³ monomial domination (`s3_monomial_domination`): replacing an odd
   power `x^(2s+1)` by `x^(2s+3)` never increases any nonnegative-combination even
   moment on `[-1, 1]`.
4. Exact 2-channel Perron trace bound (`two_channel_root_odd_bound`) for all `m ≥ 4`.
-/

@[expose] public section
set_option autoImplicit false

namespace SU2Separation

/-! ## 1. Universal S³ Pairwise Peeling Inequalities (All `s_u, s_v : ℕ`) -/

def cS3 (s : ℕ) : ℚ :=
  1 / ((2 : ℚ) ^ s * ((s + 1).factorial : ℚ))

def rFull (s : ℕ) : ℚ := 6 * (2 * (s : ℚ) + 1) / ((s : ℚ) + 2)
def r1ns (s : ℕ) : ℚ := 12 * (s : ℚ) / ((s : ℚ) + 2)
def r2ns (s : ℕ) : ℚ :=
  12 * ((2 * (s : ℚ) + 1) / (2 * ((s : ℚ) + 2)) - 1 / ((s : ℚ) + 2) + 1 / ((s : ℚ) + 2) ^ 2)

def muRatio (s : ℕ) : ℚ := (2 * (s : ℚ) + 1) / (2 * ((s : ℚ) + 2))

def ratFull (su sv : ℕ) : ℚ :=
  12 * (muRatio su * muRatio sv + (1 / 3 : ℚ) * (1 - muRatio su) * (1 - muRatio sv))

def tr2ns (su sv : ℕ) : ℚ :=
  12 * ((su : ℚ) / ((su : ℚ) + 2)) * ((sv : ℚ) / ((sv : ℚ) + 2))

def tr1ns (su sv : ℕ) : ℚ :=
  12 * ((su : ℚ) / ((su : ℚ) + 2)) * ((2 * (sv : ℚ) + 1) / (2 * ((sv : ℚ) + 2)))

/-- Universal S³ full-peeling inequality for ALL `s_u, s_v : ℕ`. -/
theorem universal_s3_peeling_full (su sv : ℕ) :
    ratFull su sv ^ 2 ≤ rFull su * rFull sv := by
  unfold ratFull rFull muRatio
  have hu : (0 : ℚ) < (su : ℚ) + 2 := by positivity
  have hv : (0 : ℚ) < (sv : ℚ) + 2 := by positivity
  rw [← sub_nonneg]
  have h1 :
      6 * (2 * (su : ℚ) + 1) / ((su : ℚ) + 2) * (6 * (2 * (sv : ℚ) + 1) / ((sv : ℚ) + 2)) -
      (12 * ((2 * (su : ℚ) + 1) / (2 * ((su : ℚ) + 2)) * ((2 * (sv : ℚ) + 1) / (2 * ((sv : ℚ) + 2))) +
        1 / 3 * (1 - (2 * (su : ℚ) + 1) / (2 * ((su : ℚ) + 2))) *
          (1 - (2 * (sv : ℚ) + 1) / (2 * ((sv : ℚ) + 2))))) ^ 2 =
      108 * (2 * (su : ℚ) ^ 2 * (sv : ℚ) + (su : ℚ) ^ 2 + 2 * (su : ℚ) * (sv : ℚ) ^ 2 +
             5 * (su : ℚ) * (sv : ℚ) + 2 * (su : ℚ) + (sv : ℚ) ^ 2 + 2 * (sv : ℚ)) /
        (((su : ℚ) + 2) ^ 2 * ((sv : ℚ) + 2) ^ 2) := by
    field_simp; ring
  rw [h1]
  positivity

/-- Universal S³ 2-non-self peeling inequality for ALL `s_u, s_v : ℕ`. -/
theorem universal_s3_peeling_2ns (su sv : ℕ) :
    tr2ns su sv ^ 2 ≤ r2ns su * r2ns sv := by
  unfold tr2ns r2ns
  have hu : (0 : ℚ) < (su : ℚ) + 2 := by positivity
  have hv : (0 : ℚ) < (sv : ℚ) + 2 := by positivity
  rw [← sub_nonneg]
  have h1 :
      12 * ((2 * (su : ℚ) + 1) / (2 * ((su : ℚ) + 2)) - 1 / ((su : ℚ) + 2) + 1 / ((su : ℚ) + 2) ^ 2) *
      (12 * ((2 * (sv : ℚ) + 1) / (2 * ((sv : ℚ) + 2)) - 1 / ((sv : ℚ) + 2) + 1 / ((sv : ℚ) + 2) ^ 2)) -
      (12 * ((su : ℚ) / ((su : ℚ) + 2)) * ((sv : ℚ) / ((sv : ℚ) + 2))) ^ 2 =
      36 * ((su : ℚ) * (sv : ℚ) * (6 * (su : ℚ) + 6 * (sv : ℚ) + 9)) /
        (((su : ℚ) + 2) ^ 2 * ((sv : ℚ) + 2) ^ 2) := by
    field_simp; ring
  rw [h1]
  positivity

/-- Universal S³ 1-non-self peeling inequality for ALL `s_u, s_v : ℕ`. -/
theorem universal_s3_peeling_1ns (su sv : ℕ) :
    tr1ns su sv ^ 2 ≤ r1ns su * rFull sv := by
  unfold tr1ns r1ns rFull
  have hu : (0 : ℚ) < (su : ℚ) + 2 := by positivity
  have hv : (0 : ℚ) < (sv : ℚ) + 2 := by positivity
  rw [← sub_nonneg]
  have h1 :
      12 * (su : ℚ) / ((su : ℚ) + 2) * (6 * (2 * (sv : ℚ) + 1) / ((sv : ℚ) + 2)) -
      (12 * ((su : ℚ) / ((su : ℚ) + 2)) * ((2 * (sv : ℚ) + 1) / (2 * ((sv : ℚ) + 2)))) ^ 2 =
      36 * (su : ℚ) * (2 * (sv : ℚ) + 1) * (3 * (su : ℚ) + 4 * (sv : ℚ) + 8) /
        (((su : ℚ) + 2) ^ 2 * ((sv : ℚ) + 2) ^ 2) := by
    field_simp; ring
  rw [h1]
  positivity

/-! ## 2. Exact 4-State Peeling Polynomial `p4State` and Universal `21.25^q` Limit -/

def cExact (t q k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℚ) * (-1 / 4 : ℚ) ^ j * cS3 (t + q - j)

def fNs (t r k3 : ℕ) : ℚ :=
  if r = 0 then 1
  else if k3 = 0 then
    if r = 1 then r2ns t
    else (∏ j ∈ Finset.range (r - 1), rFull (t + j)) * r1ns (t + r - 1)
  else ∏ j ∈ Finset.range r, rFull (t + j)

def p4State (t q : ℕ) : ℚ :=
  ∑ k1 ∈ Finset.range (q + 1),
    ∑ k2 ∈ Finset.range (q - k1 + 1),
      ∑ k3 ∈ Finset.range (q - k1 - k2 + 1),
        let r := q - k1 - k2 - k3
        let mult : ℚ := (q.factorial : ℚ) /
          ((k1.factorial : ℚ) * (k2.factorial : ℚ) * (k3.factorial : ℚ) * (r.factorial : ℚ))
        let cRat : ℚ := (cExact t q (k1 + k2) / cS3 (t + r + k3)) ^ 2
        let hnf : ℚ :=
          if 1 ≤ k3 then (((t + r + k3 - 1 : ℕ) : ℚ) / ((t + r + k3 + 1 : ℕ) : ℚ)) ^ 2 else 1
        mult * cRat * (48 : ℚ) ^ k1 * (64 : ℚ) ^ k2 * (9 / 4 : ℚ) ^ k3 * hnf * fNs t r k3

lemma rFull_le_twelve (s : ℕ) : rFull s ≤ 12 := by
  unfold rFull; have hs : (0 : ℚ) < (s : ℚ) + 2 := by positivity
  rw [div_le_iff₀ hs]; linarith

lemma rFull_nonneg (s : ℕ) : 0 ≤ rFull s := by unfold rFull; positivity

lemma r1ns_le_twelve (s : ℕ) : r1ns s ≤ 12 := by
  unfold r1ns; have hs : (0 : ℚ) < (s : ℚ) + 2 := by positivity
  rw [div_le_iff₀ hs]; linarith

lemma r1ns_nonneg (s : ℕ) : 0 ≤ r1ns s := by unfold r1ns; positivity

lemma r2ns_le_twelve (s : ℕ) : r2ns s ≤ 12 := by
  unfold r2ns; have hs : (0 : ℚ) < (s : ℚ) + 2 := by positivity
  rw [← sub_nonneg]
  have h1 :
      12 - 12 * ((2 * (s : ℚ) + 1) / (2 * ((s : ℚ) + 2)) - 1 / ((s : ℚ) + 2) + 1 / ((s : ℚ) + 2) ^ 2) =
      6 * (5 * (s : ℚ) + 8) / ((s : ℚ) + 2) ^ 2 := by field_simp; ring
  rw [h1]; positivity

lemma r2ns_nonneg (s : ℕ) : 0 ≤ r2ns s := by
  unfold r2ns; have hs : (0 : ℚ) < (s : ℚ) + 2 := by positivity
  have h1 :
      12 * ((2 * (s : ℚ) + 1) / (2 * ((s : ℚ) + 2)) - 1 / ((s : ℚ) + 2) + 1 / ((s : ℚ) + 2) ^ 2) =
      6 * (s : ℚ) * (2 * (s : ℚ) + 3) / ((s : ℚ) + 2) ^ 2 := by field_simp; ring
  rw [h1]; positivity

lemma prod_rFull_le (t m : ℕ) : ∏ j ∈ Finset.range m, rFull (t + j) ≤ (12 : ℚ) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, pow_succ]
    exact mul_le_mul ih (rFull_le_twelve _) (rFull_nonneg _) (by positivity)

/-- Universal upper bound `F_ns(t, r, k3) ≤ 12^r` for ALL `t, r, k3 : ℕ`. -/
theorem fNs_le_twelve_pow (t r k3 : ℕ) : fNs t r k3 ≤ (12 : ℚ) ^ r := by
  unfold fNs
  split_ifs with h0 hk3 h1
  · subst h0; simp
  · subst h1; simpa using r2ns_le_twelve t
  · have hmul : (∏ j ∈ Finset.range (r - 1), rFull (t + j)) * r1ns (t + r - 1) ≤
        (12 : ℚ) ^ (r - 1) * 12 :=
      mul_le_mul (prod_rFull_le t (r - 1)) (r1ns_le_twelve _) (r1ns_nonneg _) (by positivity)
    have hpow : (12 : ℚ) ^ (r - 1) * 12 = (12 : ℚ) ^ r := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    linarith
  · exact prod_rFull_le t r

/-- Exact rational cancellation ratio bound `|C_exact(t, q, k) / cS3(t + q - k)| ≤ (1/4)^k`
for all `k ≤ 4` and all `n = t + q - k ≥ 1`. -/
theorem cExact_ratio_le_quarter_pow {t q k : ℕ} (ht : 1 ≤ t) (hkq : k ≤ q) (hk4 : k ≤ 4) :
    (cExact t q k / cS3 (t + q - k)) ^ 2 ≤ ((1 / 4 : ℚ) ^ k) ^ 2 := by
  set n := t + q - k
  have hn : 1 ≤ n := by omega
  have hrew : ∀ j ≤ k, cS3 (t + q - j) / cS3 n =
      (1 / 2 : ℚ) ^ (k - j) * ((n + 1).factorial : ℚ) / ((n + 1 + (k - j)).factorial : ℚ) := by
    intro j hj
    have hidx : t + q - j = n + (k - j) := by omega
    rw [hidx]; unfold cS3
    have h2 : (2 : ℚ) ^ (n + (k - j)) = (2 : ℚ) ^ n * (2 : ℚ) ^ (k - j) := pow_add 2 n (k - j)
    have hidx2 : n + (k - j) + 1 = n + 1 + (k - j) := by omega
    rw [h2, hidx2]
    have hf1 : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((n + 1 + (k - j)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2n : (2 : ℚ) ^ n ≠ 0 := by positivity
    have h2k : (2 : ℚ) ^ (k - j) ≠ 0 := by positivity
    have h12 : (1 / 2 : ℚ) ^ (k - j) = 1 / (2 : ℚ) ^ (k - j) := by rw [one_div_pow]
    rw [h12]; field_simp
  have hdiv : cExact t q k / cS3 n =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℚ) * (-1 / 4 : ℚ) ^ j * (cS3 (t + q - j) / cS3 n) := by
    unfold cExact; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [hdiv]
  have hn_q : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hf0 : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf1 : ((n + 1 + 1).factorial : ℚ) = ((n + 2 : ℕ) : ℚ) * ((n + 1).factorial : ℚ) := by
    rw [show n + 1 + 1 = (n + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hf2 : ((n + 1 + 2).factorial : ℚ) =
      ((n + 3 : ℕ) : ℚ) * ((n + 2 : ℕ) : ℚ) * ((n + 1).factorial : ℚ) := by
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, Nat.factorial_succ,
        show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hf3 : ((n + 1 + 3).factorial : ℚ) =
      ((n + 4 : ℕ) : ℚ) * ((n + 3 : ℕ) : ℚ) * ((n + 2 : ℕ) : ℚ) * ((n + 1).factorial : ℚ) := by
    rw [show n + 1 + 3 = (n + 3) + 1 by omega, Nat.factorial_succ,
        show n + 3 = (n + 2) + 1 by omega, Nat.factorial_succ,
        show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hf4 : ((n + 1 + 4).factorial : ℚ) =
      ((n + 5 : ℕ) : ℚ) * ((n + 4 : ℕ) : ℚ) * ((n + 3 : ℕ) : ℚ) * ((n + 2 : ℕ) : ℚ) * ((n + 1).factorial : ℚ) := by
    rw [show n + 1 + 4 = (n + 4) + 1 by omega, Nat.factorial_succ,
        show n + 4 = (n + 3) + 1 by omega, Nat.factorial_succ,
        show n + 3 = (n + 2) + 1 by omega, Nat.factorial_succ,
        show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hd2 : (0 : ℚ) < (n : ℚ) + 2 := by linarith
  have hd3 : (0 : ℚ) < (n : ℚ) + 3 := by linarith
  have hd4 : (0 : ℚ) < (n : ℚ) + 4 := by linarith
  have hd5 : (0 : ℚ) < (n : ℚ) + 5 := by linarith
  interval_cases k
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hrew 0 (by omega)]; simp [hf0]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hrew 0 (by omega), hrew 1 (by omega)]
    have hsimp :
        (Nat.choose 1 0 : ℚ) * (-1 / 4 : ℚ) ^ 0 *
          ((1 / 2 : ℚ) ^ (1 - 0) * ((n + 1).factorial : ℚ) / ((n + 1 + (1 - 0)).factorial : ℚ)) +
        (Nat.choose 1 1 : ℚ) * (-1 / 4 : ℚ) ^ 1 *
          ((1 / 2 : ℚ) ^ (1 - 1) * ((n + 1).factorial : ℚ) / ((n + 1 + (1 - 1)).factorial : ℚ)) =
        -(n : ℚ) / (4 * ((n : ℚ) + 2)) := by
      norm_num [Nat.choose]; rw [hf1]; push_cast; field_simp; ring
    rw [hsimp, ← sub_nonneg]
    have hpos : ((1 / 4 : ℚ) ^ 1) ^ 2 - (-(n : ℚ) / (4 * ((n : ℚ) + 2))) ^ 2 =
        ((n : ℚ) + 1) / (4 * ((n : ℚ) + 2) ^ 2) := by field_simp; ring
    rw [hpos]; positivity
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hrew 0 (by omega), hrew 1 (by omega), hrew 2 (by omega)]
    have hsimp :
        ((Nat.choose 2 0 : ℚ) * (-1 / 4 : ℚ) ^ 0 *
          ((1 / 2 : ℚ) ^ (2 - 0) * ((n + 1).factorial : ℚ) / ((n + 1 + (2 - 0)).factorial : ℚ)) +
        (Nat.choose 2 1 : ℚ) * (-1 / 4 : ℚ) ^ 1 *
          ((1 / 2 : ℚ) ^ (2 - 1) * ((n + 1).factorial : ℚ) / ((n + 1 + (2 - 1)).factorial : ℚ))) +
        (Nat.choose 2 2 : ℚ) * (-1 / 4 : ℚ) ^ 2 *
          ((1 / 2 : ℚ) ^ (2 - 2) * ((n + 1).factorial : ℚ) / ((n + 1 + (2 - 2)).factorial : ℚ)) =
        ((n : ℚ) - 1) / (16 * ((n : ℚ) + 3)) := by
      norm_num [Nat.choose]; rw [hf1, hf2]; push_cast; field_simp; ring
    rw [hsimp, ← sub_nonneg]
    have hpos : ((1 / 4 : ℚ) ^ 2) ^ 2 - (((n : ℚ) - 1) / (16 * ((n : ℚ) + 3))) ^ 2 =
        ((n : ℚ) + 1) / (32 * ((n : ℚ) + 3) ^ 2) := by field_simp; ring
    rw [hpos]; positivity
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hrew 0 (by omega), hrew 1 (by omega), hrew 2 (by omega), hrew 3 (by omega)]
    have hsimp :
        (((Nat.choose 3 0 : ℚ) * (-1 / 4 : ℚ) ^ 0 *
          ((1 / 2 : ℚ) ^ (3 - 0) * ((n + 1).factorial : ℚ) / ((n + 1 + (3 - 0)).factorial : ℚ)) +
        (Nat.choose 3 1 : ℚ) * (-1 / 4 : ℚ) ^ 1 *
          ((1 / 2 : ℚ) ^ (3 - 1) * ((n + 1).factorial : ℚ) / ((n + 1 + (3 - 1)).factorial : ℚ))) +
        (Nat.choose 3 2 : ℚ) * (-1 / 4 : ℚ) ^ 2 *
          ((1 / 2 : ℚ) ^ (3 - 2) * ((n + 1).factorial : ℚ) / ((n + 1 + (3 - 2)).factorial : ℚ))) +
        (Nat.choose 3 3 : ℚ) * (-1 / 4 : ℚ) ^ 3 *
          ((1 / 2 : ℚ) ^ (3 - 3) * ((n + 1).factorial : ℚ) / ((n + 1 + (3 - 3)).factorial : ℚ)) =
        (-((n : ℚ) ^ 3) - 3 * (n : ℚ) ^ 2 + 4 * (n : ℚ) + 8) /
          (64 * ((n : ℚ) + 2) * ((n : ℚ) + 3) * ((n : ℚ) + 4)) := by
      norm_num [Nat.choose]; rw [hf1, hf2, hf3]; push_cast; field_simp; ring
    rw [hsimp, ← sub_nonneg]
    have hpos :
        ((1 / 4 : ℚ) ^ 3) ^ 2 -
        ((-((n : ℚ) ^ 3) - 3 * (n : ℚ) ^ 2 + 4 * (n : ℚ) + 8) /
          (64 * ((n : ℚ) + 2) * ((n : ℚ) + 3) * ((n : ℚ) + 4))) ^ 2 =
        (12 * (n : ℚ) ^ 5 + 132 * (n : ℚ) ^ 4 + 556 * (n : ℚ) ^ 3 +
         1140 * (n : ℚ) ^ 2 + 1184 * (n : ℚ) + 512) /
        (4096 * ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3) ^ 2 * ((n : ℚ) + 4) ^ 2) := by
      field_simp; ring
    rw [hpos]; positivity
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hrew 0 (by omega), hrew 1 (by omega), hrew 2 (by omega), hrew 3 (by omega), hrew 4 (by omega)]
    have hsimp :
        ((((Nat.choose 4 0 : ℚ) * (-1 / 4 : ℚ) ^ 0 *
          ((1 / 2 : ℚ) ^ (4 - 0) * ((n + 1).factorial : ℚ) / ((n + 1 + (4 - 0)).factorial : ℚ)) +
        (Nat.choose 4 1 : ℚ) * (-1 / 4 : ℚ) ^ 1 *
          ((1 / 2 : ℚ) ^ (4 - 1) * ((n + 1).factorial : ℚ) / ((n + 1 + (4 - 1)).factorial : ℚ))) +
        (Nat.choose 4 2 : ℚ) * (-1 / 4 : ℚ) ^ 2 *
          ((1 / 2 : ℚ) ^ (4 - 2) * ((n + 1).factorial : ℚ) / ((n + 1 + (4 - 2)).factorial : ℚ))) +
        (Nat.choose 4 3 : ℚ) * (-1 / 4 : ℚ) ^ 3 *
          ((1 / 2 : ℚ) ^ (4 - 3) * ((n + 1).factorial : ℚ) / ((n + 1 + (4 - 3)).factorial : ℚ))) +
        (Nat.choose 4 4 : ℚ) * (-1 / 4 : ℚ) ^ 4 *
          ((1 / 2 : ℚ) ^ (4 - 4) * ((n + 1).factorial : ℚ) / ((n + 1 + (4 - 4)).factorial : ℚ)) =
        ((n : ℚ) ^ 3 + 3 * (n : ℚ) ^ 2 - 10 * (n : ℚ) - 8) /
          (256 * ((n : ℚ) + 2) * ((n : ℚ) + 4) * ((n : ℚ) + 5)) := by
      norm_num [Nat.choose]; rw [hf1, hf2, hf3, hf4]; push_cast; field_simp; ring
    rw [hsimp, ← sub_nonneg]
    have hpos :
        ((1 / 4 : ℚ) ^ 4) ^ 2 -
        (((n : ℚ) ^ 3 + 3 * (n : ℚ) ^ 2 - 10 * (n : ℚ) - 8) /
          (256 * ((n : ℚ) + 2) * ((n : ℚ) + 4) * ((n : ℚ) + 5))) ^ 2 =
        (16 * (n : ℚ) ^ 5 + 208 * (n : ℚ) ^ 4 + 992 * (n : ℚ) ^ 3 +
         2272 * (n : ℚ) ^ 2 + 2880 * (n : ℚ) + 1536) /
        (65536 * ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 4) ^ 2 * ((n : ℚ) + 5) ^ 2) := by
      field_simp; ring
    rw [hpos]; positivity

/-- **Universal 4-State Peeling Domination (`p4State_le_asymp`)**:
For **every** `t ≥ 1` and every `q ≤ 4`, `p4State t q ≤ (85 / 4) ^ q = 21.25 ^ q`. -/
theorem p4State_le_asymp {t q : ℕ} (ht : 1 ≤ t) (hq : q ≤ 4) :
    p4State t q ≤ (85 / 4 : ℚ) ^ q := by
  have hterm : ∀ k1 ∈ Finset.range (q + 1), ∀ k2 ∈ Finset.range (q - k1 + 1),
      ∀ k3 ∈ Finset.range (q - k1 - k2 + 1),
      let r := q - k1 - k2 - k3
      let mult : ℚ := (q.factorial : ℚ) /
        ((k1.factorial : ℚ) * (k2.factorial : ℚ) * (k3.factorial : ℚ) * (r.factorial : ℚ))
      let cRat : ℚ := (cExact t q (k1 + k2) / cS3 (t + r + k3)) ^ 2
      let hnf : ℚ :=
        if 1 ≤ k3 then (((t + r + k3 - 1 : ℕ) : ℚ) / ((t + r + k3 + 1 : ℕ) : ℚ)) ^ 2 else 1
      mult * cRat * (48 : ℚ) ^ k1 * (64 : ℚ) ^ k2 * (9 / 4 : ℚ) ^ k3 * hnf * fNs t r k3 ≤
      mult * (3 : ℚ) ^ k1 * (4 : ℚ) ^ k2 * (9 / 4 : ℚ) ^ k3 * (12 : ℚ) ^ r := by
    intro k1 hk1 k2 hk2 k3 hk3
    simp only [Finset.mem_range] at hk1 hk2 hk3
    set r := q - k1 - k2 - k3
    have hsum : t + r + k3 = t + q - (k1 + k2) := by omega
    have hc : (cExact t q (k1 + k2) / cS3 (t + r + k3)) ^ 2 ≤ ((1 / 4 : ℚ) ^ (k1 + k2)) ^ 2 := by
      rw [hsum]; exact cExact_ratio_le_quarter_pow ht (by omega) (by omega)
    have hhnf : (if 1 ≤ k3 then (((t + r + k3 - 1 : ℕ) : ℚ) / ((t + r + k3 + 1 : ℕ) : ℚ)) ^ 2 else (1 : ℚ)) ≤ 1 := by
      split_ifs with h
      · have hle : ((t + r + k3 - 1 : ℕ) : ℚ) ≤ ((t + r + k3 + 1 : ℕ) : ℚ) := by
          exact_mod_cast (show t + r + k3 - 1 ≤ t + r + k3 + 1 by omega)
        have hpos : (0 : ℚ) < ((t + r + k3 + 1 : ℕ) : ℚ) := by positivity
        have hdiv : ((t + r + k3 - 1 : ℕ) : ℚ) / ((t + r + k3 + 1 : ℕ) : ℚ) ≤ 1 := (div_le_one hpos).mpr hle
        have hnn : (0 : ℚ) ≤ ((t + r + k3 - 1 : ℕ) : ℚ) / ((t + r + k3 + 1 : ℕ) : ℚ) := by positivity
        nlinarith
      · exact le_rfl
    have hf : fNs t r k3 ≤ (12 : ℚ) ^ r := fNs_le_twelve_pow t r k3
    have hf_nn : 0 ≤ fNs t r k3 := by
      unfold fNs; split_ifs
      · norm_num
      · exact r2ns_nonneg _
      · exact mul_nonneg (Finset.prod_nonneg fun _ _ => rFull_nonneg _) (r1ns_nonneg _)
      · exact Finset.prod_nonneg fun _ _ => rFull_nonneg _
    have hpow_eq : ((1 / 4 : ℚ) ^ (k1 + k2)) ^ 2 * (48 : ℚ) ^ k1 * (64 : ℚ) ^ k2 =
        (3 : ℚ) ^ k1 * (4 : ℚ) ^ k2 := by
      rw [pow_add, mul_pow]
      have h1 : ((1 / 4 : ℚ) ^ k1) ^ 2 * (48 : ℚ) ^ k1 = (3 : ℚ) ^ k1 := by
        rw [← pow_mul, mul_comm k1 2, pow_mul, ← mul_pow]; norm_num
      have h2 : ((1 / 4 : ℚ) ^ k2) ^ 2 * (64 : ℚ) ^ k2 = (4 : ℚ) ^ k2 := by
        rw [← pow_mul, mul_comm k2 2, pow_mul, ← mul_pow]; norm_num
      linear_combination (4 : ℚ) ^ k2 * h1 + ((1 / 4 : ℚ) ^ k1) ^ 2 * (48 : ℚ) ^ k1 * h2
    calc
      (q.factorial : ℚ) / ((k1.factorial : ℚ) * (k2.factorial : ℚ) * (k3.factorial : ℚ) * (r.factorial : ℚ)) *
          (cExact t q (k1 + k2) / cS3 (t + r + k3)) ^ 2 * (48 : ℚ) ^ k1 * (64 : ℚ) ^ k2 *
          (9 / 4 : ℚ) ^ k3 *
          (if 1 ≤ k3 then (((t + r + k3 - 1 : ℕ) : ℚ) / ((t + r + k3 + 1 : ℕ) : ℚ)) ^ 2 else 1) *
          fNs t r k3
        ≤ (q.factorial : ℚ) / ((k1.factorial : ℚ) * (k2.factorial : ℚ) * (k3.factorial : ℚ) * (r.factorial : ℚ)) *
            ((1 / 4 : ℚ) ^ (k1 + k2)) ^ 2 * (48 : ℚ) ^ k1 * (64 : ℚ) ^ k2 *
            (9 / 4 : ℚ) ^ k3 * 1 * (12 : ℚ) ^ r := by
          gcongr
      _ = (q.factorial : ℚ) / ((k1.factorial : ℚ) * (k2.factorial : ℚ) * (k3.factorial : ℚ) * (r.factorial : ℚ)) *
            (3 : ℚ) ^ k1 * (4 : ℚ) ^ k2 * (9 / 4 : ℚ) ^ k3 * (12 : ℚ) ^ r := by
          linear_combination
            ((q.factorial : ℚ) / ((k1.factorial : ℚ) * (k2.factorial : ℚ) * (k3.factorial : ℚ) * (r.factorial : ℚ))) *
            (9 / 4 : ℚ) ^ k3 * (12 : ℚ) ^ r * hpow_eq
  have hsum_le : p4State t q ≤
      ∑ k1 ∈ Finset.range (q + 1),
        ∑ k2 ∈ Finset.range (q - k1 + 1),
          ∑ k3 ∈ Finset.range (q - k1 - k2 + 1),
            (q.factorial : ℚ) /
              ((k1.factorial : ℚ) * (k2.factorial : ℚ) * (k3.factorial : ℚ) * ((q - k1 - k2 - k3).factorial : ℚ)) *
              (3 : ℚ) ^ k1 * (4 : ℚ) ^ k2 * (9 / 4 : ℚ) ^ k3 * (12 : ℚ) ^ (q - k1 - k2 - k3) := by
    unfold p4State
    refine Finset.sum_le_sum fun k1 hk1 => Finset.sum_le_sum fun k2 hk2 =>
      Finset.sum_le_sum fun k3 hk3 => hterm k1 hk1 k2 hk2 k3 hk3
  refine hsum_le.trans ?_
  interval_cases q <;> norm_num [Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
lemma p4State_1_values :
    p4State 1 0 = 1 ∧
    p4State 1 1 = 157 / 36 ∧
    p4State 1 2 = 10859 / 192 ∧
    p4State 1 3 = 5977307 / 7200 ∧
    p4State 1 4 = 327366107 / 25920 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [p4State, cExact, cS3, fNs, rFull, r1ns, r2ns,
      Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial, Nat.choose]

set_option maxHeartbeats 800000 in
lemma p4State_2_values :
    p4State 2 0 = 1 ∧
    p4State 2 1 = 121 / 16 ∧
    p4State 2 2 = 39691 / 400 ∧
    p4State 2 3 = 2661149 / 1800 ∧
    p4State 2 4 = 13100379293 / 564480 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [p4State, cExact, cS3, fNs, rFull, r1ns, r2ns,
      Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial, Nat.choose]

/-- Exact baseline values of `p4State 1 q` and `p4State 2 q`, confirming the pointwise-in-`q`
shift ratios `r_s1_P < 184 / 100` and `r_inf_P < 1615 / 100`. -/
theorem p4State_t1_t2_ratios :
    p4State 1 0 = 1 ∧
    p4State 2 0 = 1 ∧
    p4State 2 1 / p4State 1 1 < 184 / 100 ∧
    p4State 2 2 / p4State 1 2 < 184 / 100 ∧
    p4State 2 3 / p4State 1 3 < 184 / 100 ∧
    p4State 2 4 / p4State 1 4 < 184 / 100 ∧
    (85 / 4 : ℚ) ^ 1 / p4State 1 1 < 1615 / 100 ∧
    (85 / 4 : ℚ) ^ 2 / p4State 1 2 < 1615 / 100 ∧
    (85 / 4 : ℚ) ^ 3 / p4State 1 3 < 1615 / 100 ∧
    (85 / 4 : ℚ) ^ 4 / p4State 1 4 < 1615 / 100 := by
  rcases p4State_1_values with ⟨h10, h11, h12, h13, h14⟩
  rcases p4State_2_values with ⟨h20, h21, h22, h23, h24⟩
  rw [h10, h11, h12, h13, h14, h20, h21, h22, h23, h24]
  norm_num

/-! ## 3. Universal S³ Monomial Domination (for `C_P` Base Integrals) -/

theorem s3_monomial_domination {ι : Type*} (s : Finset ι) (α : ι → ℝ) (hα : ∀ i ∈ s, 0 ≤ α i)
    (r : ι → ℕ) (p : ℕ) (hp : Odd p) {x : ℝ} (hx : |x| ≤ 1) :
    0 ≤ ∑ i ∈ s, α i * x ^ (2 * r i + 1 + (p + 2)) ∧
    ∑ i ∈ s, α i * x ^ (2 * r i + 1 + (p + 2)) ≤ ∑ i ∈ s, α i * x ^ (2 * r i + 1 + p) := by
  rcases hp with ⟨k, rfl⟩
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx]
  constructor
  · refine Finset.sum_nonneg fun i hi => mul_nonneg (hα i hi) ?_
    have hev : Even (2 * r i + 1 + (2 * k + 1 + 2)) := ⟨r i + k + 2, by omega⟩
    exact hev.pow_nonneg x
  · refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hα i hi)
    have hpow : x ^ (2 * r i + 1 + (2 * k + 1 + 2)) = x ^ (2 * r i + 1 + (2 * k + 1)) * x ^ 2 := by
      rw [← pow_add]; ring_nf
    have hev : Even (2 * r i + 1 + (2 * k + 1)) := ⟨r i + k + 1, by omega⟩
    rw [hpow]
    calc x ^ (2 * r i + 1 + (2 * k + 1)) * x ^ 2
        ≤ x ^ (2 * r i + 1 + (2 * k + 1)) * 1 :=
          mul_le_mul_of_nonneg_left hx2 (hev.pow_nonneg x)
      _ = x ^ (2 * r i + 1 + (2 * k + 1)) := mul_one _

/-! ## 4. Exact 2-Channel Perron Trace Bound (`root_odd_fac`) -/

theorem two_channel_root_odd_bound (D_pp D_pm D_mm η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {m : ℕ} (hm : 4 ≤ m) :
    D_pp ^ 2 + D_pm ^ 2 * (η ^ (m - 1) + η) + D_mm ^ 2 * η ^ m ≤
      D_pp ^ 2 + 2 * D_pm ^ 2 * η + D_mm ^ 2 * η ^ 4 := by
  have h1 : η ^ (m - 1) ≤ η := by
    have : η ^ (m - 1) ≤ η ^ 1 := pow_le_pow_of_le_one hη0 hη1 (by omega)
    simpa using this
  have h4 : η ^ m ≤ η ^ 4 := pow_le_pow_of_le_one hη0 hη1 hm
  have hpm : 0 ≤ D_pm ^ 2 := sq_nonneg D_pm
  have hmm : 0 ≤ D_mm ^ 2 := sq_nonneg D_mm
  nlinarith

end SU2Separation
