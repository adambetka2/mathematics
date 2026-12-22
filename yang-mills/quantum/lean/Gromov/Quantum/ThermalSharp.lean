module

public import Gromov.Quantum.Thermal
public import Mathlib.Analysis.MeanInequalities

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Gromov.Quantum.Thermal
open Filter Topology Real

namespace Slice

def sharpWitness (p : ℕ) (x y : ℕ) : ℝ :=
  if y ≤ p then
    if x ≤ p then max (0 : ℝ) ((x : ℝ) - y) else (x : ℝ)
  else 0

theorem sharpWitness_slice (p : ℕ) : Slice (sharpWitness p) where
  pos a t _ _ := by
    unfold sharpWitness
    split_ifs
    · exact le_max_left _ _
    · exact Nat.cast_nonneg a
    · exact le_rfl
  anti a t u _ _ htu := by
    unfold sharpWitness
    by_cases hu : u ≤ p <;> by_cases ht : t ≤ p <;> by_cases ha : a ≤ p
    · simp only [hu, ht, ha, ↓reduceIte]
      exact max_le_max_left 0 (sub_le_sub_left (by exact_mod_cast htu) (a : ℝ))
    · simp only [hu, ht, ha, ↓reduceIte, le_rfl]
    · omega
    · omega
    · simp only [hu, ht, ha, ↓reduceIte, le_max_left]
    · simp only [hu, ht, ha, ↓reduceIte, Nat.cast_nonneg]
    · simp only [hu, ht, ↓reduceIte, le_rfl]
    · simp only [hu, ht, ↓reduceIte, le_rfl]
  exchange := by
    refine ⟨fun n => if n ≤ p then 1 else 0, fun a t _ _ => ?_⟩
    unfold sharpWitness
    by_cases ha : a ≤ p <;> by_cases ht : t ≤ p
    · simp only [ha, ht, ↓reduceIte, mul_one]
      rcases le_total (a : ℝ) (t : ℝ) with h | h
      · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
        ring
      · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
        ring
    · simp [ha, ht]
    · simp [ha, ht]
    · simp [ha, ht]

theorem grow_sharp {t p a : ℕ} (_ht : 3 ≤ t) (hp : t < p) (ha : p < a) :
    ∃ X : ℕ → ℕ → ℝ, Slice X ∧ X p t = (p : ℝ) - t ∧
      ((p : ℝ) - t) * X a t = (a : ℝ) * X p t := by
  refine ⟨sharpWitness p, sharpWitness_slice p, ?_, ?_⟩
  · have hpt : t ≤ p := hp.le
    have hnn : (0 : ℝ) ≤ (p : ℝ) - t := sub_nonneg.mpr (by exact_mod_cast hpt)
    simp only [sharpWitness, hpt, le_rfl, ↓reduceIte, max_eq_right hnn]
  · have hpt : t ≤ p := hp.le
    have hna : ¬ a ≤ p := not_le.mpr ha
    have hnn : (0 : ℝ) ≤ (p : ℝ) - t := sub_nonneg.mpr (by exact_mod_cast hpt)
    simp only [sharpWitness, hpt, hna, le_rfl, ↓reduceIte, max_eq_right hnn]
    ring

theorem triple_sharp {t : ℕ} (ht : 3 ≤ t) :
    ∃ X : ℕ → ℕ → ℝ, Slice X ∧ 0 < X (3 * t) t ∧ X (6 * t) t = 3 * X (3 * t) t := by
  obtain ⟨X, hS, hval, heq⟩ := grow_sharp ht (p := 3 * t) (a := 6 * t) (by omega) (by omega)
  refine ⟨X, hS, ?_, ?_⟩
  · rw [hval]
    push_cast
    have htR : (3 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  · push_cast at heq
    have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    nlinarith

end Slice

structure ConvexSlice (X : ℕ → ℕ → ℝ) : Prop extends Slice X where
  convex : ∀ (a t p u : ℕ), 3 ≤ a → 3 ≤ t → t ≤ p → p ≤ u →
    ((u : ℝ) - t) * X a p ≤ ((u : ℝ) - p) * X a t + ((p : ℝ) - t) * X a u

namespace ConvexSlice

variable {X : ℕ → ℕ → ℝ} (h : ConvexSlice X)
include h

theorem grow {t p a : ℕ} (ht : 3 ≤ t) (hp : t < p) (ha : p ≤ a) :
    ((p : ℝ) - t) * X a t ≤ ((a : ℝ) - t) * X p t := by
  obtain ⟨c, hc⟩ := h.exchange
  have hp3 : 3 ≤ p := by omega
  have ha3 : 3 ≤ a := by omega
  have hpt : 0 ≤ (p : ℝ) - t := sub_nonneg.mpr (by exact_mod_cast hp.le)
  have hap : 0 ≤ (a : ℝ) - p := sub_nonneg.mpr (by exact_mod_cast ha)
  have hat : 0 ≤ (a : ℝ) - t := sub_nonneg.mpr (by exact_mod_cast (hp.le.trans ha))

  let D : ℝ := ((a : ℝ) - p) * c t + ((p : ℝ) - t) * c a - ((a : ℝ) - t) * c p
  let M : ℝ := ((a : ℝ) - p) * X t 3 + ((p : ℝ) - t) * X a 3
  have hd : 0 ≤ D := by
    have lim : Tendsto (fun s : ℕ => -M / (s : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine le_of_tendsto lim ?_
    filter_upwards [eventually_ge_atTop 3] with s hs
    have hs0 : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    rw [div_le_iff₀ hs0]
    have hconv := h.convex s t p a hs ht hp.le ha
    have hxt := mul_le_mul_of_nonneg_left (h.anti t 3 s ht le_rfl hs) hap
    have hxa := mul_le_mul_of_nonneg_left (h.anti a 3 s ha3 le_rfl hs) hpt
    have hxp := mul_nonneg hat (h.pos p s hp3 hs)
    have het := congrArg (((a : ℝ) - p) * ·) (hc s t hs ht)
    have hea := congrArg (((p : ℝ) - t) * ·) (hc s a hs ha3)
    have hep := congrArg (((a : ℝ) - t) * ·) (hc s p hs hp3)
    unfold D M
    linarith only [hconv, hxt, hxa, hxp, het, hea, hep]
  have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hd
  have h2 := mul_le_mul_of_nonneg_left (h.anti t p a ht hp3 ha) hpt
  have h3 := mul_nonneg hap (h.pos t p ht hp3)
  have hea := congrArg (((p : ℝ) - t) * ·) (hc a t ha3 ht)
  have hep := congrArg (((a : ℝ) - t) * ·) (hc p t hp3 ht)
  unfold D at h1
  linarith only [h1, h2, h3, hea, hep]

theorem window_factor {t a : ℕ} (ht : 3 ≤ t) (ha : 3 * t ≤ a) (hu : a ≤ 6 * t) :
    X a t ≤ 5 / 2 * X (3 * t) t := by
  have hg := h.grow ht (p := 3 * t) (by omega) ha
  have hb := mul_le_mul_of_nonneg_right
    (show (a : ℝ) - t ≤ 5 * (t : ℝ) by
      have : (a : ℝ) ≤ 6 * t := by exact_mod_cast hu
      linarith)
    (h.pos (3 * t) t (by omega) ht)
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  apply le_of_mul_le_mul_left _ ht0
  push_cast at hg
  linarith only [hg, hb]

end ConvexSlice

structure ConvexBox (X : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop where
  first : ∀ b c, 3 ≤ b → 3 ≤ c → ConvexSlice (fun a t => X a b c t)
  second : ∀ a c, 3 ≤ a → 3 ≤ c → ConvexSlice (fun b t => X a b c t)
  third : ∀ a b, 3 ≤ a → 3 ≤ b → ConvexSlice (fun c t => X a b c t)
  square : ∀ n t, 3 ≤ n → 3 ≤ t →
    exp (X n n n (2 * t)) - 1 ≤ (exp (X n n n t) - 1) ^ 2

namespace ConvexBox

variable {X : ℕ → ℕ → ℕ → ℕ → ℝ} (h : ConvexBox X)
include h

theorem toBox : Box X where
  first b c hb hc := (h.first b c hb hc).toSlice
  second a c ha hc := (h.second a c ha hc).toSlice
  third a b ha hb := (h.third a b ha hb).toSlice
  square := h.square

theorem nonneg {t : ℕ} (ht : 3 ≤ t) : 0 ≤ seed X t :=
  h.toBox.nonneg ht

theorem window {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n) (hu : n ≤ 6 * t) :
    X n n n t ≤ 125 / 8 * seed X t := by
  have hn3 : 3 ≤ n := by omega
  have ht3 : 3 ≤ 3 * t := by omega
  have h1 := (h.first n n hn3 hn3).window_factor ht hn hu
  have h2 := (h.second (3 * t) n ht3 hn3).window_factor ht hn hu
  have h3 := (h.third (3 * t) (3 * t) ht3 ht3).window_factor ht hn hu
  unfold seed
  linarith only [h1, h2, h3]

theorem excess_of {s₀ K : ℝ} (hK : 0 < K) (hstep : 125 / 8 ≤ K * (1 - 125 / 8 * s₀))
    {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n) (hu : n ≤ 6 * t) (hs : seed X t ≤ s₀) :
    exp (X n n n t) - 1 ≤ K * seed X t := by
  have h0 := h.nonneg ht
  have hsub_pos : 0 < 1 - 125 / 8 * s₀ := by nlinarith
  have hsub_t : 0 < 1 - 125 / 8 * seed X t := by linarith
  have he := add_one_le_exp (-(125 / 8 * seed X t))
  rw [exp_neg] at he
  have h1 := mul_le_mul_of_nonneg_right he (exp_pos (125 / 8 * seed X t)).le
  rw [inv_mul_cancel₀ (exp_pos _).ne'] at h1
  have hK_t : 125 / 8 ≤ K * (1 - 125 / 8 * seed X t) := by
    have : 1 - 125 / 8 * s₀ ≤ 1 - 125 / 8 * seed X t := by linarith
    nlinarith
  have h2 : exp (125 / 8 * seed X t) ≤ 1 + K * seed X t := by
    apply le_of_mul_le_mul_left _ hsub_t
    have hmul := mul_le_mul_of_nonneg_right hK_t h0
    nlinarith only [h1, hmul, h0]
  linarith only [(exp_monotone (h.window ht hn hu)).trans h2]

theorem doubling_of {s₀ K : ℝ} (hK : 0 < K) (hstep : 125 / 8 ≤ K * (1 - 125 / 8 * s₀))
    {t : ℕ} (ht : 3 ≤ t) (hs : seed X t ≤ s₀) :
    seed X (2 * t) ≤ K ^ 2 * (seed X t) ^ 2 := by
  let n := 3 * (2 * t)
  have hn : 3 ≤ n := by unfold n; omega
  have h1 := h.excess_of hK hstep (n := n) ht (by unfold n; omega) (by unfold n; omega) hs
  have h2 : 0 ≤ exp (X n n n t) - 1 :=
    sub_nonneg.mpr (one_le_exp_iff.mpr ((h.first n n hn hn).pos n t hn ht))
  change X n n n (2 * t) ≤ _
  have hsq : (K * seed X t) ^ 2 = K ^ 2 * (seed X t) ^ 2 := by ring
  linarith only [add_one_le_exp (X n n n (2 * t)), h.square n t hn ht,
    pow_le_pow_left₀ h2 h1 2, hsq]

theorem iterate_of {s₀ K : ℝ} (hK : 0 < K) (hstep : 125 / 8 ≤ K * (1 - 125 / 8 * s₀))
    (hclose : K ^ 2 * s₀ ≤ 1) {t : ℕ} (ht : 3 ≤ t) (hs : seed X t ≤ s₀) (j : ℕ) :
    seed X (2 ^ j * t) ≤ s₀ ∧
    K ^ 2 * seed X (2 ^ j * t) ≤ (K ^ 2 * seed X t) ^ (2 ^ j : ℕ) := by
  induction j with
  | zero => simpa using hs
  | succ j ih =>
    have hj : 3 ≤ 2 ^ j * t := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have hg := h.doubling_of hK hstep hj ih.1
    have hz := h.nonneg hj
    rw [pow_succ', mul_assoc, mul_comm 2 (2 ^ j : ℕ), pow_mul]
    constructor
    · have h1 : (seed X (2 ^ j * t)) ^ 2 ≤ s₀ * seed X (2 ^ j * t) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right ih.1 hz
      have h2 : K ^ 2 * (seed X (2 ^ j * t)) ^ 2 ≤ (K ^ 2 * s₀) * seed X (2 ^ j * t) := by
        nlinarith [sq_nonneg K]
      have h3 : (K ^ 2 * s₀) * seed X (2 ^ j * t) ≤ 1 * seed X (2 ^ j * t) :=
        mul_le_mul_of_nonneg_right hclose hz
      linarith only [hg, h2, h3, ih.1]
    · have hsq_mul : K ^ 2 * (K ^ 2 * (seed X (2 ^ j * t)) ^ 2) =
          (K ^ 2 * seed X (2 ^ j * t)) ^ 2 := by ring
      have hpow := pow_le_pow_left₀ (mul_nonneg (sq_nonneg K) hz) ih.2 2
      have hmul := mul_le_mul_of_nonneg_left hg (sq_nonneg K)
      linarith only [hmul, hsq_mul, hpow]

theorem thermal_tail_of {s₀ K : ℝ} (hK : 1 ≤ K) (hstep : 125 / 8 ≤ K * (1 - 125 / 8 * s₀))
    (hclose : K ^ 2 * s₀ ≤ 1) {t n : ℕ} (ht : 3 ≤ t) (hs : seed X t ≤ s₀) (hn : 3 * t ≤ n) :
    ∃ j : ℕ, 3 * (2 ^ j * t) ≤ n ∧ n < 6 * (2 ^ j * t) ∧
      exp (X n n n (2 ^ j * t)) - 1 ≤ (K ^ 2 * seed X t) ^ (2 ^ j : ℕ) := by
  have ht0 : 0 < 3 * t := by omega
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (x := n / (3 * t)) (y := 2)
    ((Nat.le_div_iff_mul_le ht0).mpr (by simpa using hn)) (by decide)
  have h1 := (Nat.le_div_iff_mul_le ht0).mp hj
  have h2 := (Nat.div_lt_iff_lt_mul ht0).mp hj'
  rw [pow_succ] at h2
  rw [← mul_assoc, mul_comm _ 3, mul_assoc] at h1
  have hu : n < 6 * (2 ^ j * t) := by convert h2 using 1; ring
  have hl : 3 ≤ 2 ^ j * t := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  obtain ⟨ha, hb⟩ := h.iterate_of hKpos hstep hclose ht hs j
  have hKle : K ≤ K ^ 2 := by nlinarith
  exact ⟨j, h1, hu, (h.excess_of hKpos hstep hl h1 hu.le ha).trans
    ((mul_le_mul_of_nonneg_right hKle (h.nonneg hl)).trans hb)⟩

theorem gap_of {s₀ K : ℝ} (hK : 1 ≤ K) (hstep : 125 / 8 ≤ K * (1 - 125 / 8 * s₀))
    (hclose : K ^ 2 * s₀ ≤ 1) {t n : ℕ} (ht : 3 ≤ t) (hs : seed X t ≤ s₀) (hn : 3 * t ≤ n)
    {r : ℝ} (hr : 0 ≤ r) (htrace : ∀ s : ℕ, 3 ≤ s → r ^ s ≤ exp (X n n n s) - 1) :
    r ^ t ≤ K ^ 2 * seed X t := by
  obtain ⟨j, _, _, hj⟩ := h.thermal_tail_of hK hstep hclose ht hs hn
  have hl : 3 ≤ 2 ^ j * t := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have he := (htrace _ hl).trans hj
  rw [mul_comm, pow_mul] at he
  exact (pow_le_pow_iff_left₀ (pow_nonneg hr _) (mul_nonneg (sq_nonneg K) (h.nonneg ht))
    (by positivity : (2 ^ j : ℕ) ≠ 0)).mp he

theorem symmetric_of {s₀ K q : ℝ} (hK : 1 ≤ K) (hstep : 125 / 8 ≤ K * (1 - 125 / 8 * s₀))
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hKq : K ^ 2 * s₀ ≤ q)
    {t n : ℕ} (ht : 3 ≤ t) (hs : seed X t ≤ s₀) (hn : 3 * t ≤ n) :
    exp (X n n n n) - 1 ≤ exp (-(log q⁻¹) * n / (6 * t)) := by
  have hclose : K ^ 2 * s₀ ≤ 1 := hKq.trans hq1
  obtain ⟨j, h1, h2, hj⟩ := h.thermal_tail_of hK hstep hclose ht hs hn
  have hl : 3 ≤ 2 ^ j * t := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hn3 : 3 ≤ n := by omega
  have hm := (h.first _ _ hn3 hn3).anti n (2 ^ j * t) n hn3 hl (by omega)
  have hh : K ^ 2 * seed X t ≤ exp (-log q⁻¹) := by
    rw [exp_neg, exp_log (inv_pos.mpr hq0), inv_inv]
    exact (mul_le_mul_of_nonneg_left hs (sq_nonneg K)).trans hKq
  refine (sub_le_sub (exp_monotone hm) le_rfl).trans (hj.trans ?_)
  refine (pow_le_pow_left₀ (mul_nonneg (sq_nonneg K) (h.nonneg ht)) hh _).trans ?_
  have ht0 : (0 : ℝ) < 6 * (t : ℝ) := by
    have : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    positivity
  rw [← exp_natCast_mul, exp_le_exp, le_div_iff₀ ht0]
  have he : (n : ℝ) ≤ 6 * ((↑(2 ^ j : ℕ) : ℝ) * t) := by exact_mod_cast h2.le
  have hlog_nn : 0 ≤ log q⁻¹ := log_nonneg (one_le_inv₀ hq0 |>.mpr hq1)
  linarith only [mul_le_mul_of_nonneg_left he hlog_nn]

theorem physical_of {s₀ K q : ℝ} (hK : 1 ≤ K) (hstep : 125 / 8 ≤ K * (1 - 125 / 8 * s₀))
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hKq : K ^ 2 * s₀ ≤ q)
    {t n : ℕ} (ht : 3 ≤ t) (hs : seed X t ≤ s₀) (hn : 3 * t ≤ n)
    {a τ E : ℝ} (ha : 0 < a) (htime : t * a ≤ τ) (hE : 0 ≤ E)
    (htrace : ∀ s : ℕ, 3 ≤ s → exp (-a * E) ^ s ≤ exp (X n n n s) - 1) :
    log q⁻¹ / τ ≤ E := by
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hτ : 0 < τ := lt_of_lt_of_le (mul_pos ht0 ha) htime
  have hg := h.gap_of hK hstep (hKq.trans hq1) ht hs hn (exp_pos _).le htrace
  have hl : exp (t * (-a * E)) ≤ exp (-log q⁻¹) := by
    rw [exp_natCast_mul, exp_neg, exp_log (inv_pos.mpr hq0), inv_inv]
    exact hg.trans ((mul_le_mul_of_nonneg_left hs (sq_nonneg K)).trans hKq)
  rw [div_le_iff₀ hτ]
  linarith only [exp_le_exp.mp hl, mul_le_mul_of_nonneg_right htime hE]

end ConvexBox

private theorem hasSum_log_convex {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i)
    {t p u : ℕ} (ht : 0 < t) (htp : t ≤ p) (hpu : p ≤ u)
    {Xt Xp Xu : ℝ}
    (hst : HasSum (fun i => r i ^ t) (exp Xt - 1))
    (hsp : HasSum (fun i => r i ^ p) (exp Xp - 1))
    (hsu : HasSum (fun i => r i ^ u) (exp Xu - 1)) :
    ((u : ℝ) - t) * Xp ≤ ((u : ℝ) - p) * Xt + ((p : ℝ) - t) * Xu := by
  rcases eq_or_lt_of_le (htp.trans hpu) with heq | hlt
  · have hp1 : p = t := by omega
    have hp2 : u = t := by omega
    subst hp1 hp2
    simp
  have hut : 0 < (u : ℝ) - t := sub_pos.mpr (by exact_mod_cast hlt)
  let w₁ : ℝ := ((u : ℝ) - p) / ((u : ℝ) - t)
  let w₂ : ℝ := ((p : ℝ) - t) / ((u : ℝ) - t)
  have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hpu)) hut.le
  have hw₂ : 0 ≤ w₂ := div_nonneg (sub_nonneg.mpr (by exact_mod_cast htp)) hut.le
  have hw : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp; ring
  let A : ℝ := exp Xt
  let B : ℝ := exp Xu
  have hA : 0 < A := exp_pos Xt
  have hB : 0 < B := exp_pos Xu
  have hC : 0 < A ^ w₁ * B ^ w₂ := mul_pos (rpow_pos_of_pos hA w₁) (rpow_pos_of_pos hB w₂)
  have hpoint (x : ℝ) (hx : 0 ≤ x) :
      x ^ p / (A ^ w₁ * B ^ w₂) ≤ w₁ * (x ^ t / A) + w₂ * (x ^ u / B) := by
    have hmean := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
      (div_nonneg (pow_nonneg hx t) hA.le) (div_nonneg (pow_nonneg hx u) hB.le) hw
    have hlhs : (x ^ t / A) ^ w₁ * (x ^ u / B) ^ w₂ = x ^ p / (A ^ w₁ * B ^ w₂) := by
      rw [div_rpow (pow_nonneg hx t) hA.le, div_rpow (pow_nonneg hx u) hB.le, div_mul_div_comm]
      congr 1
      rcases hx.eq_or_lt with rfl | hxpos
      · have hp0 : p ≠ 0 := by omega
        have ht0 : t ≠ 0 := by omega
        have hu0 : u ≠ 0 := by omega
        rw [zero_pow hp0, zero_pow ht0, zero_pow hu0]
        rcases hw₁.eq_or_lt with h1 | h1
        · have h2 : w₂ = 1 := by linarith
          rw [← h1, h2, rpow_zero, rpow_one, one_mul]
        · rw [zero_rpow h1.ne', zero_mul]
      · rw [← rpow_natCast x t, ← rpow_natCast x u, ← rpow_natCast x p,
          ← rpow_mul hxpos.le, ← rpow_mul hxpos.le, ← rpow_add hxpos]
        congr 1
        dsimp only [w₁, w₂]
        field_simp
        ring
    linarith only [hmean, hlhs]
  have hterm : HasSum (fun i => r i ^ p / (A ^ w₁ * B ^ w₂)) ((exp Xp - 1) / (A ^ w₁ * B ^ w₂)) :=
    hsp.div_const (A ^ w₁ * B ^ w₂)
  have hrhs : HasSum (fun i => w₁ * (r i ^ t / A) + w₂ * (r i ^ u / B))
      (w₁ * ((A - 1) / A) + w₂ * ((B - 1) / B)) :=
    ((hst.div_const A).mul_left w₁).add ((hsu.div_const B).mul_left w₂)
  have hsum_le : (exp Xp - 1) / (A ^ w₁ * B ^ w₂) ≤ w₁ * ((A - 1) / A) + w₂ * ((B - 1) / B) :=
    hasSum_le (fun i => hpoint (r i) (hr i)) hterm hrhs
  have h1_le : 1 / (A ^ w₁ * B ^ w₂) ≤ w₁ * (1 / A) + w₂ * (1 / B) := by
    simpa only [one_pow] using hpoint 1 zero_le_one
  have htot : exp Xp / (A ^ w₁ * B ^ w₂) ≤ 1 := by
    have hA_ne : A ≠ 0 := hA.ne'
    have hB_ne : B ≠ 0 := hB.ne'
    have hadd : exp Xp / (A ^ w₁ * B ^ w₂) =
        1 / (A ^ w₁ * B ^ w₂) + (exp Xp - 1) / (A ^ w₁ * B ^ w₂) := by ring
    have hr1 : w₁ * (1 / A) + w₁ * ((A - 1) / A) = w₁ := by field_simp; ring
    have hr2 : w₂ * (1 / B) + w₂ * ((B - 1) / B) = w₂ := by field_simp; ring
    linarith only [hadd, h1_le, hsum_le, hr1, hr2, hw]
  have hexp_le : exp Xp ≤ exp (w₁ * Xt + w₂ * Xu) := by
    have h1 := (div_le_one hC).mp htot
    have hAB : A ^ w₁ * B ^ w₂ = exp (w₁ * Xt + w₂ * Xu) := by
      dsimp only [A, B]
      rw [← exp_mul, ← exp_mul, ← exp_add]
      congr 1; ring
    rwa [hAB] at h1
  have hlog_le : Xp ≤ w₁ * Xt + w₂ * Xu := exp_le_exp.mp hexp_le
  have hmul := mul_le_mul_of_nonneg_left hlog_le hut.le
  have hrhs_eq : ((u : ℝ) - t) * (w₁ * Xt + w₂ * Xu) =
      ((u : ℝ) - p) * Xt + ((p : ℝ) - t) * Xu := by
    dsimp only [w₁, w₂]
    field_simp
  linarith only [hmul, hrhs_eq]

namespace Tori

variable {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Tori Z)

theorem convexBox : ConvexBox H.thermal := by
  have hb := H.box
  have hconv (a b d t p u : ℕ) (ha : 3 ≤ a) (hb' : 3 ≤ b) (hd : 3 ≤ d)
      (ht : 3 ≤ t) (htp : t ≤ p) (hpu : p ≤ u) :
      ((u : ℝ) - t) * H.thermal a b d p ≤
        ((u : ℝ) - p) * H.thermal a b d t + ((p : ℝ) - t) * H.thermal a b d u :=
    hasSum_log_convex (fun i => (H.ratios a b d ha hb' hd i).1) (by omega) htp hpu
      (H.trace a b d t ha hb' hd ht)
      (H.trace a b d p ha hb' hd (ht.trans htp))
      (H.trace a b d u ha hb' hd ((ht.trans htp).trans hpu))
  refine ⟨fun b c hb' hc => ⟨hb.first b c hb' hc, fun a t p u ha ht htp hpu =>
      hconv a b c t p u ha hb' hc ht htp hpu⟩,
    fun a c ha hc => ⟨hb.second a c ha hc, fun b t p u hb' ht htp hpu =>
      hconv a b c t p u ha hb' hc ht htp hpu⟩,
    fun a b ha hb' => ⟨hb.third a b ha hb', fun c t p u hc ht htp hpu =>
      hconv a b c t p u ha hb' hc ht htp hpu⟩,
    hb.square⟩

theorem criterion_sharp {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n)
    (hs : 2 * Z (3 * t) (3 * t) (3 * t) t - Z (3 * t) (3 * t) (3 * t) (2 * t) ≤ 1 / 1000) :
    (∀ i, (H.r n n n i) ^ t ≤ 32 / 125) ∧
    exp (H.thermal n n n n) - 1 ≤ exp (-(log (125 / 32)) * n / (6 * t)) := by
  have hx := (H.box.partition ht (Z (3 * t) (3 * t) (3 * t)) (H.c (3 * t) (3 * t) (3 * t))
    (fun s _ => by simp [thermal])).1.trans hs
  have hcb := H.convexBox
  have hn3 : 3 ≤ n := by omega
  refine ⟨fun i => ?_, ?_⟩
  · have hg := hcb.gap_of (s₀ := 1 / 1000) (K := 16) (by norm_num) (by norm_num) (by norm_num)
      ht hx hn (H.ratios n n n hn3 hn3 hn3 i).1 (fun _ h => H.term hn3 h i)
    linarith only [hx, hg]
  · simpa only [show (32 / 125 : ℝ)⁻¹ = 125 / 32 by norm_num] using
      hcb.symmetric_of (s₀ := 1 / 1000) (K := 16) (q := 32 / 125)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht hx hn

theorem physical_sharp {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n)
    (hs : 2 * Z (3 * t) (3 * t) (3 * t) t - Z (3 * t) (3 * t) (3 * t) (2 * t) ≤ 1 / 1000)
    {a τ E : ℝ} (ha : 0 < a) (htime : t * a ≤ τ) (hE : 0 ≤ E)
    (htrace : ∀ s : ℕ, 3 ≤ s → exp (-a * E) ^ s ≤ exp (H.thermal n n n s) - 1) :
    log (125 / 32) / τ ≤ E := by
  have hx := (H.box.partition ht (Z (3 * t) (3 * t) (3 * t)) (H.c (3 * t) (3 * t) (3 * t))
    (fun s _ => by simp [thermal])).1.trans hs
  simpa only [show (32 / 125 : ℝ)⁻¹ = 125 / 32 by norm_num] using
    H.convexBox.physical_of (s₀ := 1 / 1000) (K := 16) (q := 32 / 125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ht hx hn ha htime hE htrace

theorem criterion_wide {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n)
    (hs : 2 * Z (3 * t) (3 * t) (3 * t) t - Z (3 * t) (3 * t) (3 * t) (2 * t) ≤ 1 / 300) :
    (∀ i, (H.r n n n i) ^ t ≤ 289 / 300) ∧
    exp (H.thermal n n n n) - 1 ≤ exp (-(log (300 / 289)) * n / (6 * t)) := by
  have hx := (H.box.partition ht (Z (3 * t) (3 * t) (3 * t)) (H.c (3 * t) (3 * t) (3 * t))
    (fun s _ => by simp [thermal])).1.trans hs
  have hcb := H.convexBox
  have hn3 : 3 ≤ n := by omega
  refine ⟨fun i => ?_, ?_⟩
  · have hg := hcb.gap_of (s₀ := 1 / 300) (K := 17) (by norm_num) (by norm_num) (by norm_num)
      ht hx hn (H.ratios n n n hn3 hn3 hn3 i).1 (fun _ h => H.term hn3 h i)
    linarith only [hx, hg]
  · simpa only [show (289 / 300 : ℝ)⁻¹ = 300 / 289 by norm_num] using
      hcb.symmetric_of (s₀ := 1 / 300) (K := 17) (q := 289 / 300)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht hx hn

theorem criterion_ultra_wide {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n)
    (hs : 2 * Z (3 * t) (3 * t) (3 * t) t - Z (3 * t) (3 * t) (3 * t) (2 * t) ≤ 9 / 2500) :
    (∀ i, (H.r n n n i) ^ t ≤ 62001 / 62500) ∧
    exp (H.thermal n n n n) - 1 ≤ exp (-(log (62500 / 62001)) * n / (6 * t)) := by
  have hx := (H.box.partition ht (Z (3 * t) (3 * t) (3 * t)) (H.c (3 * t) (3 * t) (3 * t))
    (fun s _ => by simp [thermal])).1.trans hs
  have hcb := H.convexBox
  have hn3 : 3 ≤ n := by omega
  refine ⟨fun i => ?_, ?_⟩
  · have hg := hcb.gap_of (s₀ := 9 / 2500) (K := 83 / 5) (by norm_num) (by norm_num) (by norm_num)
      ht hx hn (H.ratios n n n hn3 hn3 hn3 i).1 (fun _ h => H.term hn3 h i)
    linarith only [hx, hg]
  · simpa only [show (62001 / 62500 : ℝ)⁻¹ = 62500 / 62001 by norm_num] using
      hcb.symmetric_of (s₀ := 9 / 2500) (K := 83 / 5) (q := 62001 / 62500)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht hx hn

end Tori

end Gromov.Quantum.Thermal
