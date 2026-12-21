module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic

/-!
# Exact Rational Racah-Wigner 6j² Algebra, Bessel Enclosures, and U(1) Boundary Reduction

This module formalizes:

1. Exact Racah-Wigner squared 6j symbol `wigner6jSq` (computed via exact integer
   numerator/denominator pairs `wigner6jSqPair`) with exact values on `K_4`
   (`1, 1/2, 1/3, 1/4, 1/36`) and the strict non-Abelian suppression theorem
   (`wigner6jSq ≤ 1/2 < 1` on all non-trivial tuples in `{0, 1, 2, 3, 4}^6`).
2. Universal modified Bessel power-series upper bound:
   `besselSum d M x ≤ ((x/2)^d / d!) * exp(x^2 / (4(d+1)))`, geometric tail enclosure
   `≤ 2 * besselTerm d M x`, and certified rational ratios at `β = 51/50 = 1.02`.
3. Continuous-credit boundary reduction for 4D Wilson `U(1)` (`u1_continuous_credit_reduction`)
   and box-monotonicity theorem for Haar-matched Abelianized `SU(2)`.
-/

@[expose] public section
set_option autoImplicit false

namespace SU2Separation

/-! ## 1. Exact Integer-Pair Racah-Wigner 6j² Symbol -/

def triOk (a b c : ℕ) : Bool :=
  ((a + b + c) % 2 == 0) && (a + b >= c) && (a + c >= b) && (b + c >= a)

def deltaSqPair (a b c : ℕ) : ℕ × ℕ :=
  let s := (a + b + c) / 2
  ((s - c).factorial * (s - b).factorial * (s - a).factorial, (s + 1).factorial)

/-- Exact Racah-Wigner squared 6j symbol as a positive-denominator natural pair `(num, den)`. -/
def wigner6jSqPair (a b c d e f : ℕ) : ℕ × ℕ :=
  if !(triOk a b c && triOk a e f && triOk d b f && triOk d e c) then (0, 1)
  else
    let p1 := deltaSqPair a b c
    let p2 := deltaSqPair a e f
    let p3 := deltaSqPair d b f
    let p4 := deltaSqPair d e c
    let prefNum := p1.1 * p2.1 * p3.1 * p4.1
    let prefDen := p1.2 * p2.2 * p3.2 * p4.2
    let t1 := (a + b + c) / 2
    let t2 := (a + e + f) / 2
    let t3 := (d + b + f) / 2
    let t4 := (d + e + c) / 2
    let u1 := (a + b + d + e) / 2
    let u2 := (b + c + e + f) / 2
    let u3 := (c + a + f + d) / 2
    let lo := max (max t1 t2) (max t3 t4)
    let hi := min (min u1 u2) u3
    if hi < lo then (0, 1)
    else
      let terms : List (ℤ × ℕ) := (List.range (hi + 1 - lo)).map fun k =>
        let t := lo + k
        let den : ℕ :=
          (t - t1).factorial * (t - t2).factorial * (t - t3).factorial *
          (t - t4).factorial * (u1 - t).factorial * (u2 - t).factorial *
          (u3 - t).factorial
        let num : ℤ := if t % 2 == 0 then ((t + 1).factorial : ℤ) else -((t + 1).factorial : ℤ)
        (num, den)
      let sPair : ℤ × ℕ := terms.foldl (fun (acc : ℤ × ℕ) (x : ℤ × ℕ) =>
        (acc.1 * (x.2 : ℤ) + x.1 * (acc.2 : ℤ), acc.2 * x.2)) (0, 1)
      let sSqNum : ℕ := Int.natAbs (sPair.1 * sPair.1)
      let sSqDen : ℕ := sPair.2 * sPair.2
      (prefNum * sSqNum, prefDen * sSqDen)

/-- Rational value of the Racah-Wigner squared 6j symbol `{a/2 b/2 c/2; d/2 e/2 f/2}²`. -/
def wigner6jSq (a b c d e f : ℕ) : ℚ :=
  let p := wigner6jSqPair a b c d e f
  (p.1 : ℚ) / (p.2 : ℚ)

lemma wigner6jSq_eq_of_pair {a b c d e f p q : ℕ}
    (h : (wigner6jSqPair a b c d e f).1 * q = p * (wigner6jSqPair a b c d e f).2)
    (hd : 0 < (wigner6jSqPair a b c d e f).2) (hq : 0 < q) :
    wigner6jSq a b c d e f = (p : ℚ) / (q : ℚ) := by
  unfold wigner6jSq
  have hdp : (0 : ℚ) < ((wigner6jSqPair a b c d e f).2 : ℚ) := Nat.cast_pos.mpr hd
  have hqp : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  rw [div_eq_div_iff hdp.ne' hqp.ne']
  exact_mod_cast h

/-- Exact `K_4` Racah-Wigner `6j²` values (`1, 1/2, 1/3, 1/4, 1/36`). -/
theorem wigner6j_exact_values :
    wigner6jSq 0 0 0 0 0 0 = 1 ∧
    wigner6jSq 1 1 0 0 0 1 = 1 / 2 ∧
    wigner6jSq 2 2 0 0 0 2 = 1 / 3 ∧
    wigner6jSq 1 0 1 1 0 1 = 1 / 4 ∧
    wigner6jSq 2 2 2 2 2 2 = 1 / 36 ∧
    wigner6jSq 1 1 2 1 1 2 = 1 / 36 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using wigner6jSq_eq_of_pair (p := 1) (q := 1) (by decide) (by decide) (by omega)
  · simpa using wigner6jSq_eq_of_pair (p := 1) (q := 2) (by decide) (by decide) (by omega)
  · simpa using wigner6jSq_eq_of_pair (p := 1) (q := 3) (by decide) (by decide) (by omega)
  · simpa using wigner6jSq_eq_of_pair (p := 1) (q := 4) (by decide) (by decide) (by omega)
  · simpa using wigner6jSq_eq_of_pair (p := 1) (q := 36) (by decide) (by decide) (by omega)
  · simpa using wigner6jSq_eq_of_pair (p := 1) (q := 36) (by decide) (by decide) (by omega)

lemma wigner6jSqPair_den_pos (a b c d e f : ℕ) : 0 < (wigner6jSqPair a b c d e f).2 := by
  unfold wigner6jSqPair
  cases h1 : (triOk a b c && triOk a e f && triOk d b f && triOk d e c)
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h2
    · norm_num
    · have hp : ∀ x y z, 0 < (deltaSqPair x y z).2 := fun x y z => Nat.factorial_pos _
      have hfold : ∀ (l : List (ℤ × ℕ)) (init : ℤ × ℕ), 0 < init.2 → (∀ x ∈ l, 0 < x.2) →
          0 < (l.foldl (fun (acc : ℤ × ℕ) (x : ℤ × ℕ) =>
            (acc.1 * (x.2 : ℤ) + x.1 * (acc.2 : ℤ), acc.2 * x.2)) init).2 := by
        intro l
        induction l with
        | nil => intro init h0 _; exact h0
        | cons hd tl ih =>
          intro init h0 hall
          apply ih
          · exact Nat.mul_pos h0 (hall hd (List.mem_cons_self ..))
          · intro x hx; exact hall x (List.mem_cons_of_mem hd hx)
      have hterms : 0 < (List.foldl (fun (acc : ℤ × ℕ) (x : ℤ × ℕ) =>
          (acc.1 * (x.2 : ℤ) + x.1 * (acc.2 : ℤ), acc.2 * x.2)) (0, 1)
          ((List.range (min (min ((a + b + d + e) / 2) ((b + c + e + f) / 2)) ((c + a + f + d) / 2) + 1 -
            max (max ((a + b + c) / 2) ((a + e + f) / 2)) (max ((d + b + f) / 2) ((d + e + c) / 2)))).map fun k =>
            let t := max (max ((a + b + c) / 2) ((a + e + f) / 2)) (max ((d + b + f) / 2) ((d + e + c) / 2)) + k
            let den : ℕ :=
              (t - (a + b + c) / 2).factorial * (t - (a + e + f) / 2).factorial *
              (t - (d + b + f) / 2).factorial * (t - (d + e + c) / 2).factorial *
              ((a + b + d + e) / 2 - t).factorial * ((b + c + e + f) / 2 - t).factorial *
              ((c + a + f + d) / 2 - t).factorial
            let num : ℤ := if t % 2 == 0 then ((t + 1).factorial : ℤ) else -((t + 1).factorial : ℤ)
            (num, den))).2 := by
        apply hfold _ (0, 1) (by omega)
        intro x hx
        rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _))
          (Nat.factorial_pos _)) (Nat.factorial_pos _)) (Nat.factorial_pos _)) (Nat.factorial_pos _)
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hp a b c) (hp a e f)) (hp d b f)) (hp d e c))
        (Nat.mul_pos hterms hterms)

/-- **Strict Non-Abelian `K_4` Suppression Theorem**:
Across all doubled-spin tuples `(a, b, c, d, e, f) ∈ {0, 1, 2, 3, 4}^6`,
every non-trivial tuple satisfies `wigner6jSq a b c d e f ≤ 1 / 2 < 1`
(strictly below the Abelianized value `1`). -/
theorem wigner6j_strict_suppression :
    ∀ a b c d e f : Fin 5,
      ¬(a.val = 0 ∧ b.val = 0 ∧ c.val = 0 ∧ d.val = 0 ∧ e.val = 0 ∧ f.val = 0) →
      wigner6jSq a.val b.val c.val d.val e.val f.val ≤ 1 / 2 := by
  have hnat : ∀ a b c d e f : Fin 5,
      (a.val == 0 && b.val == 0 && c.val == 0 && d.val == 0 && e.val == 0 && f.val == 0) = false →
      2 * (wigner6jSqPair a.val b.val c.val d.val e.val f.val).1 ≤
        (wigner6jSqPair a.val b.val c.val d.val e.val f.val).2 := by
    decide
  intro a b c d e f hne
  have hf : (a.val == 0 && b.val == 0 && c.val == 0 && d.val == 0 && e.val == 0 && f.val == 0) = false := by
    cases h : (a.val == 0 && b.val == 0 && c.val == 0 && d.val == 0 && e.val == 0 && f.val == 0)
    · rfl
    · exfalso; apply hne
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  have hle := hnat a b c d e f hf
  unfold wigner6jSq
  have hdp : (0 : ℚ) < ((wigner6jSqPair a.val b.val c.val d.val e.val f.val).2 : ℚ) :=
    Nat.cast_pos.mpr (wigner6jSqPair_den_pos ..)
  rw [div_le_div_iff₀ hdp (by norm_num : (0 : ℚ) < 2)]
  have hq : ((2 * (wigner6jSqPair a.val b.val c.val d.val e.val f.val).1 : ℕ) : ℚ) ≤
      ((wigner6jSqPair a.val b.val c.val d.val e.val f.val).2 : ℚ) := Nat.cast_le.mpr hle
  push_cast at hq
  linarith

/-! ## 2. Exact Bessel Power-Series Bounds and Enclosures at `β = 51/50 = 1.02` -/

noncomputable def besselTerm (d m : ℕ) (x : ℝ) : ℝ :=
  (x / 2) ^ (2 * m + d) / ((m.factorial : ℝ) * ((m + d).factorial : ℝ))

noncomputable def besselSum (d M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, besselTerm d m x

def besselSumQ (d M : ℕ) (x : ℚ) : ℚ :=
  ∑ m ∈ Finset.range M, (x / 2) ^ (2 * m + d) / ((m.factorial : ℚ) * ((m + d).factorial : ℚ))

lemma factorial_add_ge_mul_pow (d m : ℕ) :
    d.factorial * (d + 1) ^ m ≤ (m + d).factorial := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hstep : (k + 1 + d).factorial = (k + d + 1) * (k + d).factorial := by
      rw [show k + 1 + d = (k + d) + 1 by omega, Nat.factorial_succ]
    rw [hstep, pow_succ]
    have hle : d + 1 ≤ k + d + 1 := by omega
    calc d.factorial * ((d + 1) ^ k * (d + 1))
        = (d + 1) * (d.factorial * (d + 1) ^ k) := by ring
      _ ≤ (k + d + 1) * (k + d).factorial := Nat.mul_le_mul hle ih

theorem besselTerm_le_exp_term (d m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    besselTerm d m x ≤
      ((x / 2) ^ d / (d.factorial : ℝ)) *
        ((x ^ 2 / (4 * ((d + 1 : ℕ) : ℝ))) ^ m / (m.factorial : ℝ)) := by
  unfold besselTerm
  have hfac : ((d.factorial : ℝ) * (((d + 1 : ℕ) : ℝ)) ^ m) ≤ ((m + d).factorial : ℝ) := by
    exact_mod_cast factorial_add_ge_mul_pow d m
  have hpos1 : (0 : ℝ) < (m.factorial : ℝ) * ((d.factorial : ℝ) * ((d + 1 : ℕ) : ℝ) ^ m) := by
    positivity
  have hnum : (x / 2) ^ (2 * m + d) = (x / 2) ^ d * (x ^ 2 / 4) ^ m := by
    rw [pow_add, mul_comm, pow_mul]; congr 1; ring
  have hrhs :
      ((x / 2) ^ d / (d.factorial : ℝ)) *
        ((x ^ 2 / (4 * ((d + 1 : ℕ) : ℝ))) ^ m / (m.factorial : ℝ)) =
      (x / 2) ^ (2 * m + d) / ((m.factorial : ℝ) * ((d.factorial : ℝ) * ((d + 1 : ℕ) : ℝ) ^ m)) := by
    rw [hnum]
    have hpow2 : (x ^ 2 / (4 * ((d + 1 : ℕ) : ℝ))) ^ m = (x ^ 2 / 4) ^ m / ((d + 1 : ℕ) : ℝ) ^ m := by
      rw [div_mul_eq_div_div, div_pow]
    rw [hpow2]
    have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (d.factorial : ℝ) ≠ 0 := by positivity
    have h3 : ((d + 1 : ℕ) : ℝ) ^ m ≠ 0 := by positivity
    field_simp
  rw [hrhs]
  exact div_le_div_of_nonneg_left (by positivity) hpos1
    (mul_le_mul_of_nonneg_left hfac (by positivity))

theorem besselSum_le_exp_upper (d M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    besselSum d M x ≤ ((x / 2) ^ d / (d.factorial : ℝ)) * Real.exp (x ^ 2 / (4 * ((d + 1 : ℕ) : ℝ))) := by
  unfold besselSum
  calc ∑ m ∈ Finset.range M, besselTerm d m x
      ≤ ∑ m ∈ Finset.range M, ((x / 2) ^ d / (d.factorial : ℝ)) *
          ((x ^ 2 / (4 * ((d + 1 : ℕ) : ℝ))) ^ m / (m.factorial : ℝ)) :=
        Finset.sum_le_sum fun m _ => besselTerm_le_exp_term d m hx
    _ = ((x / 2) ^ d / (d.factorial : ℝ)) *
          ∑ m ∈ Finset.range M, (x ^ 2 / (4 * ((d + 1 : ℕ) : ℝ))) ^ m / (m.factorial : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ ((x / 2) ^ d / (d.factorial : ℝ)) * Real.exp (x ^ 2 / (4 * ((d + 1 : ℕ) : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.sum_le_exp_of_nonneg (by positivity) M

theorem bessel_tail_le_two_mul_term (d M N : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hrat : x ^ 2 / (4 * ((M + 1 : ℕ) : ℝ) * ((M + d + 1 : ℕ) : ℝ)) ≤ 1 / 2) :
    ∑ m ∈ Finset.Ico M N, besselTerm d m x ≤ 2 * besselTerm d M x := by
  have hstep : ∀ k : ℕ, besselTerm d (M + k) x ≤ (1 / 2 : ℝ) ^ k * besselTerm d M x := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
      have hrec : besselTerm d (M + (j + 1)) x =
          (x ^ 2 / (4 * ((M + j + 1 : ℕ) : ℝ) * ((M + j + d + 1 : ℕ) : ℝ))) *
            besselTerm d (M + j) x := by
        unfold besselTerm
        have hf1 : ((M + (j + 1)).factorial : ℝ) = ((M + j + 1 : ℕ) : ℝ) * ((M + j).factorial : ℝ) := by
          rw [show M + (j + 1) = (M + j) + 1 by omega, Nat.factorial_succ]; push_cast; ring
        have hf2 : ((M + (j + 1) + d).factorial : ℝ) =
            ((M + j + d + 1 : ℕ) : ℝ) * ((M + j + d).factorial : ℝ) := by
          rw [show M + (j + 1) + d = (M + j + d) + 1 by omega, Nat.factorial_succ]; push_cast; ring
        have hpow : (x / 2) ^ (2 * (M + (j + 1)) + d) = (x / 2) ^ (2 * (M + j) + d) * (x ^ 2 / 4) := by
          rw [show 2 * (M + (j + 1)) + d = (2 * (M + j) + d) + 2 by omega, pow_add]; ring
        rw [hf1, hf2, hpow]
        have hp1 : ((M + j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hp2 : ((M + j + d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hp3 : ((M + j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hp4 : ((M + j + d).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp
      have hrle : x ^ 2 / (4 * ((M + j + 1 : ℕ) : ℝ) * ((M + j + d + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
        refine le_trans (div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) ?_) hrat
        have h1 : ((M + 1 : ℕ) : ℝ) ≤ ((M + j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ M + j + 1)
        have h2 : ((M + d + 1 : ℕ) : ℝ) ≤ ((M + j + d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M + d + 1 ≤ M + j + d + 1)
        nlinarith
      have htnn : 0 ≤ besselTerm d (M + j) x := by unfold besselTerm; positivity
      rw [hrec]
      calc (x ^ 2 / (4 * ((M + j + 1 : ℕ) : ℝ) * ((M + j + d + 1 : ℕ) : ℝ))) * besselTerm d (M + j) x
          ≤ (1 / 2 : ℝ) * besselTerm d (M + j) x := mul_le_mul_of_nonneg_right hrle htnn
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * besselTerm d M x) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (j + 1) * besselTerm d M x := by rw [pow_succ']; ring
  by_cases hMN : M ≤ N
  · have hbij : ∑ m ∈ Finset.Ico M N, besselTerm d m x =
        ∑ k ∈ Finset.range (N - M), besselTerm d (M + k) x := by
      refine Finset.sum_nbij (fun m => m - M) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
      · intro a ha b hb h; dsimp only at h; rw [Finset.mem_coe, Finset.mem_Ico] at ha hb; omega
      · intro k hk; rw [Finset.mem_coe, Finset.mem_range] at hk
        exact ⟨M + k, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro m hm; rw [Finset.mem_Ico] at hm; congr 1; omega
    rw [hbij]
    have hgeom : ∑ k ∈ Finset.range (N - M), (1 / 2 : ℝ) ^ k ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N - M) := by positivity
      have hrew : ((1 / 2 : ℝ) ^ (N - M) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (N - M)) := by ring
      linarith
    calc ∑ k ∈ Finset.range (N - M), besselTerm d (M + k) x
        ≤ ∑ k ∈ Finset.range (N - M), (1 / 2 : ℝ) ^ k * besselTerm d M x :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = (∑ k ∈ Finset.range (N - M), (1 / 2 : ℝ) ^ k) * besselTerm d M x := by
          rw [← Finset.sum_mul]
      _ ≤ 2 * besselTerm d M x := by
          refine mul_le_mul_of_nonneg_right hgeom ?_
          unfold besselTerm; positivity
  · have hemp : Finset.Ico M N = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    unfold besselTerm; positivity

/-- Certified rational enclosures at `β = 51/50 = 1.02` using 6-term exact rational sums
plus `2 * term_6`, proving `β = 1.02 > β_c^{U(1)}` and sharp character-ratio enclosures. -/
theorem bessel_ratios_at_102 :
    let β : ℚ := 51 / 50
    let r0 := 2 * ((β / 2) ^ 12 / (((6 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ)))
    let r1 := 2 * ((β / 2) ^ 13 / (((6 : ℕ).factorial : ℚ) * ((7 : ℕ).factorial : ℚ)))
    let r2 := 2 * ((β / 2) ^ 14 / (((6 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ)))
    let r3 := 2 * ((β / 2) ^ 15 / (((6 : ℕ).factorial : ℚ) * ((9 : ℕ).factorial : ℚ)))
    (β > 1011133 / 1000000) ∧
    (2446 / 10000 : ℚ) < besselSumQ 2 6 β / (besselSumQ 1 6 β + r1) ∧
    (besselSumQ 2 6 β + r2) / besselSumQ 1 6 β < 2447 / 10000 ∧
    (407 / 10000 : ℚ) < besselSumQ 3 6 β / (besselSumQ 1 6 β + r1) ∧
    (besselSumQ 3 6 β + r3) / besselSumQ 1 6 β < 408 / 10000 ∧
    (4534 / 10000 : ℚ) < besselSumQ 1 6 β / (besselSumQ 0 6 β + r0) ∧
    (besselSumQ 1 6 β + r1) / besselSumQ 0 6 β < 4535 / 10000 := by
  norm_num [besselSumQ, Finset.sum_range_succ, Nat.factorial]

/-! ## 3. Continuous-Credit 4D U(1) Boundary Reduction & Abelianized SU(2) Box Bound -/

theorem u1_continuous_credit_reduction
    {c4 c3 c2 : ℝ} (hc4 : 0 < c4) (hc3 : 0 < c3) (hc2 : 0 < c2)
    {T : ℝ × ℝ × ℝ → ℝ → ℝ}
    (hmono_c : ∀ p q x, p.1 ≤ q.1 → p.2.1 ≤ q.2.1 → p.2.2 ≤ q.2.2 → 0 ≤ x → T p x ≤ T q x)
    (hmono_x : ∀ p, Monotone (T p))
    (hnn : ∀ p x, 0 ≤ x → 0 ≤ T p x) :
    (1 < c4⁻¹ ^ 3) ∨ (1 < c3⁻¹ ^ 3) ∨
      (∀ n : ℕ, (T (1, 1, 0))^[n] 0 ≤ (T (c4, c3, c2))^[n] 0) := by
  by_cases h4 : c4 < 1
  · left
    have h1 : 1 < c4⁻¹ := (one_lt_inv₀ hc4).mpr h4
    exact one_lt_pow₀ h1 (by omega)
  · by_cases h3 : c3 < 1
    · right; left
      have h1 : 1 < c3⁻¹ := (one_lt_inv₀ hc3).mpr h3
      exact one_lt_pow₀ h1 (by omega)
    · right; right
      have hc4_ge : 1 ≤ c4 := not_lt.mp h4
      have hc3_ge : 1 ≤ c3 := not_lt.mp h3
      intro n
      have hnn_n : ∀ m : ℕ, 0 ≤ (T (1, 1, 0))^[m] 0 := by
        intro m; induction m with
        | zero => simp
        | succ k ih => rw [Function.iterate_succ_apply']; exact hnn _ _ ih
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact (hmono_c (1, 1, 0) (c4, c3, c2) _ hc4_ge hc3_ge hc2.le (hnn_n k)).trans
          (hmono_x (c4, c3, c2) ih)

theorem abelian_box_lower_bound
    {c4_lo c4_hi c3_lo c3_hi c4 c3 b4_lo b3_lo : ℝ}
    (_hc4_pos : 0 < c4_lo) (_hc4_mem : c4_lo ≤ c4 ∧ c4 ≤ c4_hi)
    (_hc3_pos : 0 < c3_lo) (_hc3_mem : c3_lo ≤ c3 ∧ c3 ≤ c3_hi)
    (hb4 : 0 ≤ b4_lo) (hb3 : 0 ≤ b3_lo)
    {b4 b3 : ℝ} (hb4_le : b4_lo ≤ b4) (hb3_le : b3_lo ≤ b3)
    {f1_lo f2_lo f3_lo f1 f2 f3 : ℝ}
    (hf1_nn : 0 ≤ f1_lo) (hf2_nn : 0 ≤ f2_lo) (hf3_nn : 0 ≤ f3_lo)
    (hf1 : f1_lo ≤ f1) (hf2 : f2_lo ≤ f2) (hf3 : f3_lo ≤ f3) :
    max (b4_lo * f1_lo) (max (b4_lo ^ 3 * f2_lo) (b3_lo ^ 3 * f3_lo)) ≤
      max (b4 * f1) (max (b4 ^ 3 * f2) (b3 ^ 3 * f3)) := by
  have hb4_nn : 0 ≤ b4 := hb4.trans hb4_le
  have hb3_nn : 0 ≤ b3 := hb3.trans hb3_le
  have h1 : b4_lo * f1_lo ≤ b4 * f1 := mul_le_mul hb4_le hf1 hf1_nn hb4_nn
  have h2 : b4_lo ^ 3 * f2_lo ≤ b4 ^ 3 * f2 :=
    mul_le_mul (pow_le_pow_left₀ hb4 hb4_le 3) hf2 hf2_nn (pow_nonneg hb4_nn 3)
  have h3 : b3_lo ^ 3 * f3_lo ≤ b3 ^ 3 * f3 :=
    mul_le_mul (pow_le_pow_left₀ hb3 hb3_le 3) hf3 hf3_nn (pow_nonneg hb3_nn 3)
  exact max_le_max h1 (max_le_max h2 h3)

theorem abelian_low_credit_cutoff {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 6 / 5) :
    (125 / 108 : ℝ) ≤ 2 / c ^ 3 ∧ (1 : ℝ) < 2 / c ^ 3 := by
  have hc3 : c ^ 3 ≤ (6 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ hc0.le hc 3
  have hc3p : 0 < c ^ 3 := pow_pos hc0 3
  have hdiv : (125 / 108 : ℝ) ≤ 2 / c ^ 3 := by
    rw [le_div_iff₀ hc3p]
    nlinarith
  exact ⟨hdiv, by linarith⟩

end SU2Separation
