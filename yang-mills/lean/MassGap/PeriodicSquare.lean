module

public import MassGap.Thermal.Periods

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology
open Gromov.Quantum.Thermal

namespace YMMassGap.Periods

structure Square (P : Sample) (k : ℕ) where
  L : ℕ
  F : ℝ
  v : ℝ
  d : ℕ → ℝ
  pos : ∀ i, 0 ≤ d i
  original : HasSum (fun i => P.box.r P.N P.N P.N i ^ L * d i) (P.ratio 0 * F - v)
  extended : HasSum (fun i => P.box.r P.N P.N P.N i ^ (L+k*P.step) * d i) (P.A k - v)

namespace Square
variable {P : Sample} {k : ℕ} (W : Square P k)

def error := P.ratio 0 * W.F - P.A k

theorem bracket : 0 ≤ W.error ∧ W.error ≤ P.ratio 0 * W.F - W.v := by
  have hn : 3 ≤ P.N := by have := P.ht; have := P.hn; omega
  have h := P.box.ratios P.N P.N P.N hn hn hn
  have he := hasSum_le (fun i =>
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (h i).1 (h i).2
      (show W.L ≤ W.L + k*P.step by omega)) (W.pos i)) W.extended W.original
  have hp := W.extended.nonneg fun i => mul_nonneg (pow_nonneg (h i).1 _) (W.pos i)
  unfold error
  constructor <;> linarith only [he,hp]

def Fourth (G : ℝ) : Prop :=
  P.N ≤ 2*W.L ∧ ∀ M : ℕ, (∑ i ∈ Finset.range M,
    P.box.r P.N P.N P.N i ^ (2*W.L-P.N) * W.d i ^ 2) ≤ G

theorem fourth_bound {G : ℝ} (h : W.Fourth G) :
    W.error ≤ √((P.ratio 0 - 1) * G) := by
  have hn : 3 ≤ P.N := by have := P.ht; have := P.hn; omega
  have hp := P.box.ratios P.N P.N P.N hn hn hn
  have tr : HasSum (fun i => P.box.r P.N P.N P.N i ^ P.N) (P.ratio 0 - 1) := by
    simpa only [Sample.ratio, zero_mul, add_zero, Tori.thermal] using
      P.box.trace P.N P.N P.N P.N hn hn hn hn
  refine W.bracket.2.trans (le_sqrt_of_sq_le ?_)
  refine le_of_tendsto_of_tendsto (W.original.tendsto_sum_nat.pow 2)
    (tr.tendsto_sum_nat.mul_const G) (Eventually.of_forall fun M => ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.2 M)
    (Finset.sum_nonneg fun i _ => pow_nonneg (hp i).1 _))
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (hf := fun i _ => pow_nonneg (hp i).1 _)
    (hg := fun i _ => mul_nonneg (pow_nonneg (hp i).1 _) (sq_nonneg _))
  intro i _
  rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h.1, mul_comm W.L]

theorem bounded {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, W.d i ≤ M) (hL : P.N ≤ 3*W.L) :
    W.error ≤ exp (-log (125/98) * P.size) * M := by
  have ht := P.ht
  have hn := P.hn
  have hn3 : 3 ≤ P.N := by omega
  have hp := P.box.ratios P.N P.N P.N hn3 hn3 hn3
  have hx := (P.box.box.partition ht (P.Z (3*P.t) (3*P.t) (3*P.t))
    (P.box.c (3*P.t) (3*P.t) (3*P.t)) (fun s _ => by simp [Tori.thermal])).1.trans P.test
  obtain ⟨j,h₁,h₂,hj⟩ := P.box.box.thermal_tail ht hx hn
  have hl : 3 ≤ 2^j*P.t := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hs := P.box.trace P.N P.N P.N _ hn3 hn3 hn3 hl
  refine W.bracket.2.trans ((hasSum_le ?_ W.original (hs.mul_right M)).trans
    (mul_le_mul_of_nonneg_right (hj.trans ?_) hM))
  · intro i
    exact mul_le_mul (pow_le_pow_of_le_one (hp i).1 (hp i).2 (by omega))
      (h i) (W.pos i) (pow_nonneg (hp i).1 _)
  have he : 784 * seed P.box.thermal P.t ≤ exp (-log (125/98)) := by
    rw [exp_neg, exp_log (by norm_num)]
    linarith only [hx]
  refine (pow_le_pow_left₀ (mul_nonneg (by norm_num) (P.box.box.nonneg ht)) he _).trans ?_
  rw [← exp_natCast_mul, exp_le_exp, Sample.size, ← mul_div_assoc,
    le_div_iff₀ (show 0 < 6 * (P.t : ℝ) by
      have : 0 < P.t := by omega
      positivity)]
  have he' : (P.N : ℝ) ≤ 6 * ((↑(2^j : ℕ) : ℝ) * P.t) := by exact_mod_cast h₂.le
  linarith only [mul_le_mul_of_nonneg_left he' (log_nonneg (by norm_num : (1:ℝ) ≤ 125/98))]

def Control (M : ℝ) : Prop :=
  0 ≤ M ∧ (W.Fourth M ∨ (P.N ≤ 3*W.L ∧ ∀ i, W.d i ≤ M))

theorem error_limit {P : ℕ → Sample}
    (hs : Tendsto (fun n => (P n).size) atTop atTop)
    {k : ℕ} (u : ∀ n, Square (P n) k)
    (hu : ∃ M, ∀ n, (u n).Control M) :
    Tendsto (fun n => (u n).error) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := hu
  have hp : 0 < log (125/98) := log_pos (by norm_num)
  have he := tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))
  have hl := (he.mul_const M).add (he.mul_const M).sqrt
  simp only [zero_mul, sqrt_zero, add_zero, Function.comp_def] at hl
  refine squeeze_zero (fun n => (u n).bracket.1) (fun n => ?_) hl
  obtain ⟨hm,hc⟩ := hM n
  rcases hc with h|⟨hL,h⟩
  · refine ((u n).fourth_bound h).trans (le_add_of_nonneg_of_le
      (mul_nonneg (exp_pos _).le hm) (sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ hm)))
    linarith only [((P n).ratio_bounds 0).2]
  · exact ((u n).bounded hm h hL).trans (le_add_of_nonneg_right (sqrt_nonneg _))

theorem difference {P : ℕ → Sample} (hs : Tendsto (fun n => (P n).size) atTop atTop)
    {j l : ℕ} (u : ∀ n, Square (P n) j) (v : ∀ n, Square (P n) l)
    (hu : ∃ M, ∀ n, (u n).Control M) (hv : ∃ M, ∀ n, (v n).Control M)
    {a : ℝ} (h : Tendsto (fun n => (u n).F - (v n).F) atTop (𝓝 a)) :
    Tendsto (fun n => (P n).A j - (P n).A l) atTop (𝓝 a) := by
  have hp : 0 < log (125/98) := log_pos (by norm_num)
  have he := tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))
  have hr : Tendsto (fun n => (P n).ratio 0) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun i => ((P i).ratio_bounds 0).1) (fun i => ((P i).ratio_bounds 0).2)
    simpa only [add_zero, Function.comp_def] using he.const_add 1
  have hlim := (hr.mul h).sub ((error_limit hs u hu).sub (error_limit hs v hv))
  have hid (n : ℕ) : (P n).ratio 0 * ((u n).F - (v n).F) -
      ((u n).error - (v n).error) = (P n).A j - (P n).A l := by
    unfold error
    ring
  simpa only [hid, one_mul, sub_zero] using hlim

theorem linked {P : ℕ → Sample} (hs : Tendsto (fun n => (P n).size) atTop atTop)
    (u : ∀ n, Square (P n) 0) (v : ∀ n, Square (P n) 1) (w : ∀ n, Square (P n) 2)
    (hu : ∃ M, ∀ n, (u n).Control M) (hv : ∃ M, ∀ n, (v n).Control M)
    (hw : ∃ M, ∀ n, (w n).Control M) {a b : ℝ}
    (ha : Tendsto (fun n => (u n).F - (v n).F) atTop (𝓝 a))
    (hb : Tendsto (fun n => (v n).F - (w n).F) atTop (𝓝 b)) :
    Linked a b :=
  ⟨P, difference hs u v hu hv ha, difference hs v w hv hw hb⟩

end Square
end YMMassGap.Periods
