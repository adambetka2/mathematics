module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Gromov.Quantum.Thermal
open Filter Topology Real

structure Slice (X : ℕ → ℕ → ℝ) : Prop where
  pos : ∀ a t, 3 ≤ a → 3 ≤ t → 0 ≤ X a t
  anti : ∀ a t u, 3 ≤ a → 3 ≤ t → t ≤ u → X a u ≤ X a t
  exchange : ∃ c : ℕ → ℝ, ∀ a t, 3 ≤ a → 3 ≤ t →
    X a t + t * c a = X t a + a * c t

namespace Slice
variable {X : ℕ → ℕ → ℝ} (h : Slice X)

include h

theorem grow {t p a : ℕ} (ht : 3 ≤ t) (hp : t < p) (ha : p ≤ a) :
    ((p : ℝ) - t) * X a t ≤ a * X p t := by
  obtain ⟨c, hc⟩ := h.exchange
  have hp3 : 3 ≤ p := by omega
  have ha3 : 3 ≤ a := by omega
  have hpt : 0 ≤ (p : ℝ) - t := sub_nonneg.mpr (by exact_mod_cast hp.le)
  let D := (a : ℝ) * (c t - c p) + (p - (t : ℝ)) * c a
  let M := (a : ℝ) * X t 3 + (p - (t : ℝ)) * X a 3
  have hd : 0 ≤ D := by
    have lim : Tendsto (fun s : ℕ => -M / (s : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine le_of_tendsto lim ?_
    filter_upwards [eventually_ge_atTop 3] with s hs
    have hs0 : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    rw [div_le_iff₀ hs0]
    have hl := mul_le_mul_of_nonneg_left (h.anti s t p hs ht hp.le) (Nat.cast_nonneg (α := ℝ) a)
    have hu := mul_le_mul_of_nonneg_left (h.anti t 3 s ht le_rfl hs) (Nat.cast_nonneg (α := ℝ) a)
    have hv := mul_le_mul_of_nonneg_left (h.anti a 3 s ha3 le_rfl hs) hpt
    have hw := mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (h.pos p s hp3 hs)
    have hz := mul_nonneg hpt (h.pos s a hs ha3)
    unfold D M
    linarith only [hl, hu, hv, hw, hz, congrArg ((a : ℝ) * ·) (hc s t hs ht),
      congrArg ((a : ℝ) * ·) (hc s p hs hp3), congrArg (((p : ℝ) - t) * ·) (hc s a hs ha3)]
  have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hd
  have h₂ := mul_le_mul_of_nonneg_left (h.anti t p a ht hp3 ha) hpt
  have h₃ := mul_le_mul_of_nonneg_right
    (show (p : ℝ) - t ≤ (a : ℝ) by
      exact (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast ha)) (h.pos t p ht hp3)
  unfold D at h₁
  linarith only [h₁, h₂, h₃, congrArg (((p : ℝ) - t) * ·) (hc a t ha3 ht),
    congrArg ((a : ℝ) * ·) (hc p t hp3 ht)]

theorem triple {t a : ℕ} (ht : 3 ≤ t) (ha : 3*t ≤ a) (hu : a ≤ 6*t) :
    X a t ≤ 3 * X (3*t) t := by
  have hg := h.grow ht (p := 3*t) (by omega) ha
  have hb := mul_le_mul_of_nonneg_right
    (show (a : ℝ) ≤ 6 * (t : ℝ) by exact_mod_cast hu) (h.pos (3*t) t (by omega) ht)
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  apply le_of_mul_le_mul_left _ ht0
  push_cast at hg
  linarith only [hg, hb]

end Slice

structure Box (X : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop where
  first : ∀ b c, 3 ≤ b → 3 ≤ c → Slice (fun a t => X a b c t)
  second : ∀ a c, 3 ≤ a → 3 ≤ c → Slice (fun b t => X a b c t)
  third : ∀ a b, 3 ≤ a → 3 ≤ b → Slice (fun c t => X a b c t)
  square : ∀ n t, 3 ≤ n → 3 ≤ t →
    exp (X n n n (2*t)) - 1 ≤ (exp (X n n n t) - 1)^2

variable {X : ℕ → ℕ → ℕ → ℕ → ℝ}

def seed (X : ℕ → ℕ → ℕ → ℕ → ℝ) (t : ℕ) : ℝ := X (3*t) (3*t) (3*t) t

namespace Box
variable (h : Box X)
include h

theorem nonneg {t : ℕ} (ht : 3 ≤ t) : 0 ≤ seed X t :=
  (h.first (3*t) (3*t) (by omega) (by omega)).pos (3*t) t (by omega) ht

theorem window {t n : ℕ} (ht : 3 ≤ t) (hn : 3*t ≤ n) (hu : n ≤ 6*t) :
    X n n n t ≤ 27 * seed X t := by
  have hn3 : 3 ≤ n := by omega
  have ht3 : 3 ≤ 3*t := by omega
  have h₁ := (h.first n n hn3 hn3).triple ht hn hu
  have h₂ := (h.second (3*t) n ht3 hn3).triple ht hn hu
  have h₃ := (h.third (3*t) (3*t) ht3 ht3).triple ht hn hu
  unfold seed
  linarith only [h₁, h₂, h₃]

theorem excess {t n : ℕ} (ht : 3 ≤ t) (hn : 3*t ≤ n) (hu : n ≤ 6*t)
    (hs : seed X t ≤ 1/1000) :
    exp (X n n n t) - 1 ≤ 28 * seed X t := by
  have h₀ := h.nonneg ht
  have he := add_one_le_exp (-(27 * seed X t))
  rw [exp_neg] at he
  have h₁ := mul_le_mul_of_nonneg_right he (exp_pos (27 * seed X t)).le
  rw [inv_mul_cancel₀ (exp_pos _).ne'] at h₁
  have h₂ : exp (27 * seed X t) ≤ 1 + 28 * seed X t := by
    apply le_of_mul_le_mul_left _ (show 0 < 1 - 27 * seed X t by linarith)
    linarith only [h₁, mul_le_mul_of_nonneg_right hs h₀, h₀]
  linarith only [(exp_monotone (h.window ht hn hu)).trans h₂]

theorem doubling {t : ℕ} (ht : 3 ≤ t) (hs : seed X t ≤ 1/1000) :
    seed X (2*t) ≤ 784 * (seed X t)^2 := by
  let n := 3 * (2*t)
  have hn : 3 ≤ n := by unfold n; omega
  have h₁ := h.excess (n := n) ht (by unfold n; omega) (by unfold n; omega) hs
  have h₂ : 0 ≤ exp (X n n n t) - 1 :=
    sub_nonneg.mpr (one_le_exp_iff.mpr ((h.first n n hn hn).pos n t hn ht))
  change X n n n (2*t) ≤ _
  linarith only [add_one_le_exp (X n n n (2*t)), h.square n t hn ht,
    pow_le_pow_left₀ h₂ h₁ 2]

theorem iterate {t : ℕ} (ht : 3 ≤ t) (hs : seed X t ≤ 1/1000) (j : ℕ) :
    seed X (2^j*t) ≤ 1/1000 ∧
    784 * seed X (2^j*t) ≤ (784 * seed X t)^(2^j : ℕ) := by
  induction j with
  | zero => simpa using hs
  | succ j ih =>
    have hj : 3 ≤ 2^j*t := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have hg := h.doubling hj ih.1
    have hz := h.nonneg hj
    rw [pow_succ', mul_assoc, mul_comm 2 (2^j : ℕ), pow_mul]
    constructor
    · linarith only [hg, pow_le_pow_left₀ hz ih.1 2]
    linarith only [hg, pow_le_pow_left₀ (mul_nonneg (by norm_num) hz) ih.2 2]

theorem thermal_tail {t n : ℕ} (ht : 3 ≤ t) (hs : seed X t ≤ 1/1000) (hn : 3*t ≤ n) :
    ∃ j : ℕ, 3 * (2^j*t) ≤ n ∧ n < 6 * (2^j*t) ∧
      exp (X n n n (2^j*t)) - 1 ≤ (784 * seed X t)^(2^j : ℕ) := by
  have ht0 : 0 < 3*t := by omega
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (x := n / (3*t)) (y := 2)
    ((Nat.le_div_iff_mul_le ht0).mpr (by simpa using hn)) (by decide)
  have h₁ := (Nat.le_div_iff_mul_le ht0).mp hj
  have h₂ := (Nat.div_lt_iff_lt_mul ht0).mp hj'
  rw [pow_succ] at h₂
  rw [← mul_assoc, mul_comm _ 3, mul_assoc] at h₁
  have hu : n < 6 * (2^j*t) := by
    convert h₂ using 1
    ring
  have hl : 3 ≤ 2^j*t := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨ha, hb⟩ := h.iterate ht hs j
  exact ⟨j, h₁, hu, (h.excess hl h₁ hu.le ha).trans
    ((mul_le_mul_of_nonneg_right (by norm_num) (h.nonneg hl)).trans hb)⟩

theorem gap {t n : ℕ} (ht : 3 ≤ t) (hs : seed X t ≤ 1/1000) (hn : 3*t ≤ n)
    {r : ℝ} (hr : 0 ≤ r) (htrace : ∀ s : ℕ, 3 ≤ s → r^s ≤ exp (X n n n s) - 1) :
    r^t ≤ 784 * seed X t := by
  obtain ⟨j, _, _, hj⟩ := h.thermal_tail ht hs hn
  have hl : 3 ≤ 2^j*t := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have he := (htrace _ hl).trans hj
  rw [mul_comm, pow_mul] at he
  exact (pow_le_pow_iff_left₀ (pow_nonneg hr _) (mul_nonneg (by norm_num) (h.nonneg ht))
    (by positivity : (2^j : ℕ) ≠ 0)).mp he

theorem partition {t : ℕ} (ht : 3 ≤ t) (Z : ℕ → ℝ) (c : ℝ)
    (hz : ∀ s : ℕ, 3 ≤ s → Z s = X (3*t) (3*t) (3*t) s + s * c) :
    seed X t ≤ 2 * Z t - Z (2*t) ∧ 2 * Z t - Z (2*t) ≤ 2 * seed X t := by
  have ht3 : 3 ≤ 3*t := by omega
  have ha := (h.first _ _ ht3 ht3).anti (3*t) t (2*t) ht3 ht (by omega)
  have hp := (h.first _ _ ht3 ht3).pos (3*t) (2*t) ht3 (by omega)
  rw [hz t ht, hz (2*t) (by omega)]
  unfold seed
  push_cast
  constructor <;> linarith only [ha, hp]

theorem symmetric {t n : ℕ} (ht : 3 ≤ t) (hs : seed X t ≤ 1/1000) (hn : 3*t ≤ n) :
    exp (X n n n n) - 1 ≤ exp (-(log (125/98)) * n / (6 * t)) := by
  obtain ⟨j, h₁, h₂, hj⟩ := h.thermal_tail ht hs hn
  have hl : 3 ≤ 2^j*t := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hn3 : 3 ≤ n := by omega
  have hm := (h.first _ _ hn3 hn3).anti n (2^j*t) n hn3 hl (by omega)
  have hh : 784 * seed X t ≤ exp (-log (125/98)) := by
    rw [exp_neg, exp_log (by norm_num)]
    linarith only [hs]
  refine (sub_le_sub (exp_monotone hm) le_rfl).trans (hj.trans ?_)
  refine (pow_le_pow_left₀ (mul_nonneg (by norm_num) (h.nonneg ht)) hh _).trans ?_
  rw [← exp_natCast_mul, exp_le_exp, le_div_iff₀ (show 0 < 6 * (t : ℝ) by
    have : 0 < t := by omega
    positivity)]
  have he : (n : ℝ) ≤ 6 * ((↑(2^j : ℕ) : ℝ) * t) := by exact_mod_cast h₂.le
  linarith only [mul_le_mul_of_nonneg_left he (log_nonneg (by norm_num : (1 : ℝ) ≤ 125/98))]

theorem physical {t n : ℕ} (ht : 3 ≤ t) (hs : seed X t ≤ 1/1000) (hn : 3*t ≤ n)
    {a τ E : ℝ} (ha : 0 < a) (htime : t * a ≤ τ) (hE : 0 ≤ E)
    (htrace : ∀ s : ℕ, 3 ≤ s → exp (-a * E)^s ≤ exp (X n n n s) - 1) :
    log (125/98) / τ ≤ E := by
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hτ : 0 < τ := lt_of_lt_of_le (mul_pos ht0 ha) htime
  have hg := h.gap ht hs hn (exp_pos _).le htrace
  have hl : exp (t * (-a * E)) ≤ exp (-log (125/98)) := by
    rw [exp_natCast_mul, exp_neg, exp_log (by norm_num)]
    linarith only [hs, hg]
  rw [div_le_iff₀ hτ]
  linarith only [exp_le_exp.mp hl, mul_le_mul_of_nonneg_right htime hE]

end Box

structure Tori (Z : ℕ → ℕ → ℕ → ℕ → ℝ) where
  c : ℕ → ℕ → ℕ → ℝ
  r : ℕ → ℕ → ℕ → ℕ → ℝ
  ratios : ∀ a b d, 3 ≤ a → 3 ≤ b → 3 ≤ d → ∀ i, r a b d i ∈ Set.Icc (0 : ℝ) 1
  trace : ∀ a b d t, 3 ≤ a → 3 ≤ b → 3 ≤ d → 3 ≤ t →
    HasSum (fun i => (r a b d i)^t) (exp (Z a b d t - t * c a b d) - 1)
  axes : ∀ a b d t, 3 ≤ a → 3 ≤ b → 3 ≤ d → 3 ≤ t →
    Z a b d t = Z t b d a ∧ Z a b d t = Z a t d b ∧ Z a b d t = Z a b t d

namespace Tori

variable {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Tori Z)

def thermal (a b d t : ℕ) : ℝ := Z a b d t - t * H.c a b d

theorem term {n t : ℕ} (hn : 3 ≤ n) (ht : 3 ≤ t) (i : ℕ) :
    (H.r n n n i)^t ≤ exp (H.thermal n n n t) - 1 := by
  have h := H.trace n n n t hn hn hn ht
  exact (h.summable.le_tsum i fun j _ =>
    pow_nonneg (H.ratios n n n hn hn hn j).1 t).trans_eq h.tsum_eq

theorem box : Box H.thermal := by
  have hp (a b d t : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 3 ≤ d) (ht : 3 ≤ t) :
      0 ≤ H.thermal a b d t := by
    apply one_le_exp_iff.mp
    exact sub_nonneg.mp ((H.trace a b d t ha hb hd ht).nonneg
      (fun i => pow_nonneg (H.ratios a b d ha hb hd i).1 t))
  have hm (a b d t u : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 3 ≤ d)
      (ht : 3 ≤ t) (hu : t ≤ u) : H.thermal a b d u ≤ H.thermal a b d t := by
    apply exp_le_exp.mp
    apply (sub_le_sub_iff_right (1 : ℝ)).mp
    exact hasSum_le (fun i => pow_le_pow_of_le_one
      (H.ratios a b d ha hb hd i).1 (H.ratios a b d ha hb hd i).2 hu)
      (H.trace a b d u ha hb hd (ht.trans hu)) (H.trace a b d t ha hb hd ht)
  constructor
  · intro b d hb hd
    refine ⟨fun a t ha => hp a b d t ha hb hd, fun a t u ha => hm a b d t u ha hb hd,
      fun a => H.c a b d, fun a t ha ht => ?_⟩
    simpa only [thermal, sub_add_cancel] using (H.axes a b d t ha hb hd ht).1
  · intro a d ha hd
    refine ⟨fun b t hb => hp a b d t ha hb hd, fun b t u hb => hm a b d t u ha hb hd,
      fun b => H.c a b d, fun b t hb ht => ?_⟩
    simpa only [thermal, sub_add_cancel] using (H.axes a b d t ha hb hd ht).2.1
  · intro a b ha hb
    refine ⟨fun d t hd => hp a b d t ha hb hd, fun d t u hd => hm a b d t u ha hb hd,
      H.c a b, fun d t hd ht => ?_⟩
    simpa only [thermal, sub_add_cancel] using (H.axes a b d t ha hb hd ht).2.2
  intro n t hn ht
  rw [sq]
  refine hasSum_le ?_ (H.trace n n n (2*t) hn hn hn (by omega))
    ((H.trace n n n t hn hn hn ht).mul_left _)
  intro i
  rw [two_mul, pow_add]
  exact mul_le_mul_of_nonneg_right (H.term hn ht i)
    (pow_nonneg (H.ratios n n n hn hn hn i).1 t)

theorem criterion {t n : ℕ} (ht : 3 ≤ t) (hn : 3*t ≤ n)
    (hs : 2 * Z (3*t) (3*t) (3*t) t - Z (3*t) (3*t) (3*t) (2*t) ≤ 1/1000) :
    (∀ i, (H.r n n n i)^t ≤ 98/125) ∧
    exp (H.thermal n n n n) - 1 ≤ exp (-(log (125/98)) * n / (6 * t)) := by
  have hx := (H.box.partition ht (Z (3*t) (3*t) (3*t)) (H.c (3*t) (3*t) (3*t))
    (fun s _ => by simp [thermal])).1.trans hs
  refine ⟨fun i => ?_, H.box.symmetric ht hx hn⟩
  have hn3 : 3 ≤ n := by omega
  have hg := H.box.gap ht hx hn (H.ratios n n n hn3 hn3 hn3 i).1 (fun _ h => H.term hn3 h i)
  linarith only [hx, hg]

end Tori

theorem slab {n w : ℕ} (hw : 2*w ≤ n) {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i)
    {ε C : ℝ} (hε : HasSum (fun i => (r i)^n) ε)
    {z : ℕ → ℂ} {μ v : ℂ}
    (hμ : HasSum (fun i => (r i)^(n-w) • z i) ((1 + ε) • μ - v))
    (hC : ∀ m : ℕ, ‖v‖^2 + (∑ i ∈ Finset.range m, (r i)^(n-2*w) * ‖z i‖^2) ≤ (1+ε)*C) :
    ‖μ - v‖^2 ≤ ε * (C - ‖μ‖^2) := by
  have he : 0 ≤ ε := hε.nonneg (fun i => pow_nonneg (hr i) _)
  have hc : ‖(1+ε) • μ - v‖^2 ≤ ε * ((1+ε)*C - ‖v‖^2) := by
    refine le_of_tendsto_of_tendsto (hμ.tendsto_sum_nat.norm.pow 2)
      (hε.tendsto_sum_nat.mul_const _) (Eventually.of_forall fun m => ?_)
    have hd := hC m
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr hd)
      (Finset.sum_nonneg fun i _ => pow_nonneg (hr i) _))
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (hf := fun i _ => pow_nonneg (hr i) _)
      (hg := fun i _ => mul_nonneg (pow_nonneg (hr i) _) (sq_nonneg _))
    intro i _
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (hr i) _), mul_pow,
      ← pow_mul, ← mul_assoc, ← pow_add, show (n-w)*2 = n + (n-2*w) by omega]
  apply le_of_mul_le_mul_left _ (show 0 < 1 + ε by linarith)
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul] at hc ⊢
  linarith only [hc]

end Gromov.Quantum.Thermal
