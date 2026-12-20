module

public import gromov.curved_nonlinear.statement
public import gromov.curved_nonlinear.taylor
public import gromov.orbit_bounds

@[expose] public section

/-! Sharpened `κ = 4/3` Nash-Moser frequency clock (`t_{i+1}^3 = t_i^4`), balance
inequalities, and `ShiftGrowth`-preserving history invariants. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Gromov.Nash Filter Metric Set Topology

namespace Gromov.CurvedNonlinear

variable {n q k m d j i : ℕ} {B C D t : ℝ}

/-- Smoothing passes at step `i` for the sharpened clock. -/
def sharpPasses (k m i : ℕ) : ℕ := sharpStart k m + i

/-- Double-exponential frequency clock with ratio `κ = 4/3` (`t_{i+1}^3 = t_i^4`). -/
structure SharpClock (k m : ℕ) where
  t : ℕ → ℝ
  seed : 64 ≤ t 0
  many : (2 : ℝ) ^ sharpStart k m ≤ t 0
  pos : ∀ i, 0 < t i
  link : ∀ i, (t (i + 1)) ^ 3 = (t i) ^ 4

namespace SharpClock

/-- Construct a `SharpClock k m` whose initial frequency equals `max Q (max 64 (2 ^ sharpStart k m))`
exactly (giving explicit quantitative lower bounds on `1 / c.t 0 ^ sharpPower k m`). -/
theorem exists_exact_seed (k m : ℕ) (Q : ℝ) :
    ∃ c : SharpClock k m, c.t 0 = max Q (max 64 ((2 : ℝ) ^ sharpStart k m)) := by
  let T : ℝ := max Q (max 64 ((2 : ℝ) ^ sharpStart k m))
  let t : ℕ → ℝ := Nat.rec T (fun _ x => x ^ ((4 : ℝ) / 3))
  have hs : 64 ≤ t 0 := (le_max_left _ _).trans (le_max_right _ _)
  have hm : (2 : ℝ) ^ sharpStart k m ≤ t 0 := (le_max_right _ _).trans (le_max_right _ _)
  have hp : ∀ i : ℕ, 0 < t i := by
    intro i
    induction i with
    | zero => linarith
    | succ i ih => exact Real.rpow_pos_of_pos ih _
  have hlink : ∀ i : ℕ, (t (i + 1)) ^ 3 = (t i) ^ 4 := by
    intro i
    change (t i ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) = (t i) ^ (4 : ℕ)
    rw [← Real.rpow_natCast (t i ^ ((4 : ℝ) / 3)) 3, ← Real.rpow_mul (hp i).le]
    norm_num
  exact ⟨⟨t, hs, hm, hp, hlink⟩, rfl⟩

theorem exists_large (k m : ℕ) (Q : ℝ) : ∃ c : SharpClock k m, Q ≤ c.t 0 := by
  obtain ⟨c, hc⟩ := exists_exact_seed k m Q
  exact ⟨c, hc ▸ le_max_left _ _⟩

variable (c : SharpClock k m)

def prev (i : ℕ) : ℝ := if i = 0 then 1 else c.t (i - 1)

@[simp] lemma prev_next (i : ℕ) : c.prev (i + 1) = c.t i := by simp [prev]

lemma grow (i : ℕ) : 64 ≤ c.t i ∧ 4 * c.t i ≤ c.t (i + 1) := by
  suffices h : ∀ i, 64 ≤ c.t i → 4 * c.t i ≤ c.t (i + 1) by
    induction i with
    | zero => exact ⟨c.seed, h _ c.seed⟩
    | succ i ih =>
      have he : 64 ≤ c.t (i + 1) := by linarith [ih.1, ih.2]
      exact ⟨he, h _ he⟩
  intro i hi
  have h3 : (4 * c.t i) ^ 3 ≤ (c.t (i + 1)) ^ 3 := by
    rw [c.link, mul_pow]
    have h64 : (4 : ℝ) ^ 3 = 64 := by norm_num
    rw [h64, show c.t i ^ 4 = c.t i * c.t i ^ 3 by ring]
    exact mul_le_mul_of_nonneg_right hi (pow_nonneg (c.pos i).le 3)
  exact (pow_le_pow_iff_left₀ (by positivity) (c.pos (i + 1)).le (by norm_num : 3 ≠ 0)).mp h3

lemma one (i : ℕ) : 1 ≤ c.t i := by linarith [(c.grow i).1]
lemma up (i : ℕ) : c.t i ≤ c.t (i + 1) := by linarith [(c.grow i).2, c.pos i]
lemma seed_le (i : ℕ) : c.t 0 ≤ c.t i := monotone_nat_of_le_succ c.up (Nat.zero_le i)

lemma prev_one (i : ℕ) : 1 ≤ c.prev i := by
  cases i with
  | zero => simp [prev]
  | succ i => rw [prev_next]; exact c.one i

lemma prev_le (i : ℕ) : c.prev i ≤ c.t i := by
  cases i with
  | zero => exact c.one 0
  | succ i => rw [prev_next]; exact c.up i

lemma fourth (i : ℕ) : c.prev i ^ 4 ≤ c.t i ^ 3 := by
  cases i with
  | zero =>
    simp only [prev, ite_true, one_pow]
    exact one_le_pow₀ (c.one _)
  | succ i => rw [prev_next, ← c.link]

lemma big (i : ℕ) : (4 : ℝ) ^ i * c.t 0 ≤ c.t i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (c.grow i).2

lemma mass (i : ℕ) : (2 : ℝ) ^ sharpPasses k m i * 2 ^ i ≤ c.t i := by
  rw [sharpPasses, pow_add, mul_assoc, ← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num, mul_comm]
  exact (mul_le_mul_of_nonneg_left c.many (by positivity)).trans (c.big i)

lemma cost (i : ℕ) : (2 : ℝ) ^ sharpPasses k m i ≤ c.t i :=
  (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))).trans (c.mass i)

lemma travel {δ : ℝ} (hd : 0 < δ) (h0 : (2 : ℝ) ^ sharpStart k m / δ ≤ c.t 0) (i : ℕ) :
    (sharpPasses k m i : ℝ) / c.t i ≤ δ * decay i := by
  have hh : (sharpPasses k m i : ℝ) ≤ (2 : ℝ) ^ sharpPasses k m i := by
    exact_mod_cast (Nat.lt_two_pow_self (n := sharpPasses k m i)).le
  rw [decay, ← mul_div_assoc, mul_one, div_le_div_iff₀ (c.pos _) (by positivity), mul_comm δ]
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  rw [sharpPasses, pow_add, mul_assoc, ← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num, mul_comm]
  exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mp h0) (by positivity)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (c.big i) hd.le)

lemma tail (i : ℕ) : 1 / c.t i ≤ decay i / c.t 0 := by
  rw [decay, div_div]
  exact one_div_le_one_div_of_le (mul_pos (by positivity) (c.pos _))
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 4) i)
      (c.pos _).le).trans (c.big i))

lemma tends : Tendsto c.t atTop atTop := by
  refine tendsto_atTop_mono ?_ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4))
  exact fun i => (le_mul_of_one_le_right (by positivity) (c.one 0)).trans (c.big i)

/-! ### Balance inequalities for `κ = 4/3` -/

lemma gain (hC : 0 ≤ C) (i d : ℕ) :
    (2 : ℝ) ^ sharpPasses k m i *
      (C * c.prev i ^ ((2 * k + 2 + sharpDepth k m d) - m)) / c.t i ^ sharpDepth k m d ≤
    C / c.t (i + 1) ^ (d + 2) := by
  let s := sharpDepth k m d
  let E := (2 * k + 2 + s) - m
  have hp := c.pos i
  have hq := c.pos (i + 1)
  have hpr := zero_le_one.trans (c.prev_one i)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hmain : (2 : ℝ) ^ sharpPasses k m i * c.prev i ^ E * c.t (i + 1) ^ (d + 2) ≤ c.t i ^ s := by
    have hstep1 : (2 : ℝ) ^ sharpPasses k m i * c.prev i ^ E * c.t (i + 1) ^ (d + 2) ≤
        c.t i * c.prev i ^ E * c.t (i + 1) ^ (d + 2) := by
      gcongr
      exact c.cost i
    refine hstep1.trans ?_
    have hpow12 : (c.t i * c.prev i ^ E * c.t (i + 1) ^ (d + 2)) ^ 12 ≤ (c.t i ^ s) ^ 12 := by
      have hexp : 12 + 9 * E + 16 * (d + 2) ≤ 12 * s := by
        have h1 : (4 * d + 13) / 3 ≤ s := le_max_left _ _
        have h2 : ((18 * k + 16 * d + 62) - 9 * m + 2) / 3 ≤ s := le_max_right _ _
        omega
      calc
        (c.t i * c.prev i ^ E * c.t (i + 1) ^ (d + 2)) ^ 12
          = c.t i ^ 12 * (c.prev i ^ 4) ^ (3 * E) * (c.t (i + 1) ^ 3) ^ (4 * (d + 2)) := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
              congr 1; congr 1
              · rw [show E * 12 = 4 * (3 * E) by omega]
              · rw [show (d + 2) * 12 = 3 * (4 * (d + 2)) by omega]
        _ ≤ c.t i ^ 12 * (c.t i ^ 3) ^ (3 * E) * (c.t i ^ 4) ^ (4 * (d + 2)) := by
              rw [c.link i]
              gcongr
              exact c.fourth i
        _ = c.t i ^ (12 + 9 * E + 16 * (d + 2)) := by
              rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
              congr 1; omega
        _ ≤ c.t i ^ (12 * s) := pow_le_pow_right₀ (c.one i) hexp
        _ = (c.t i ^ s) ^ 12 := by rw [← pow_mul, mul_comm]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 12 ≠ 0)).mp hpow12
  calc
    (2 : ℝ) ^ sharpPasses k m i * (C * c.prev i ^ E) * c.t (i + 1) ^ (d + 2)
      = C * ((2 : ℝ) ^ sharpPasses k m i * c.prev i ^ E * c.t (i + 1) ^ (d + 2)) := by ring
    _ ≤ C * c.t i ^ s := mul_le_mul_of_nonneg_left hmain hC

lemma squared (hd : sharpPower k m ≤ d) (i : ℕ) (C : ℝ) :
    (C * c.t i ^ (k + 2) / c.t i ^ d) ^ 2 ≤ C ^ 2 / c.t (i + 1) ^ (d + 2) := by
  have hp := c.pos i
  have hq := c.pos (i + 1)
  rw [div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have he : (((c.t i ^ (k + 2)) ^ 2) * c.t (i + 1) ^ (d + 2)) ^ 3 ≤ ((c.t i ^ d) ^ 2) ^ 3 := by
    have hk : 3 * k + 10 ≤ d := (le_max_right (m + 2) (3 * k + 10)).trans hd
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      show (d + 2) * 3 = 3 * (d + 2) by omega, pow_mul (c.t (i + 1)), c.link,
      ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (c.one i) (by omega)
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp he

lemma low_cost (hC : 0 ≤ C) (hD : 0 ≤ D) (i d : ℕ) {j : ℕ} (hj : j ≤ k + 1) :
    C * c.t i ^ j * (2 : ℝ) ^ sharpPasses k m i * (D / c.t i ^ d) ≤
    C * D * c.t i ^ (k + 2) / c.t i ^ d := by
  rw [← mul_div_assoc, pow_succ]
  calc
    _ ≤ C * c.t i ^ (k + 1) * c.t i * D / c.t i ^ d := by
      have hp := c.one i
      have h := c.pos i
      gcongr
      exact c.cost i
    _ = _ := by ring

lemma high_cost (hC : 0 ≤ C) (hD : 0 ≤ D) (i j : ℕ) (hd : m + 2 ≤ d) :
    C * c.t i ^ j * (2 : ℝ) ^ sharpPasses k m i * (D / c.t i ^ d) ≤
    C * D * (decay i / c.t 0) * c.t i ^ (j - m) := by
  have hp := c.pos i
  have hq := c.pos 0
  rw [← mul_div_assoc]
  calc
    _ ≤ C * c.t i ^ (m + (j - m)) * c.t i * D / c.t i ^ (m + 2) := by
      have he := c.one i
      gcongr
      · omega
      · exact c.cost i
    _ = C * D * (1 / c.t i) * c.t i ^ (j - m) := by rw [pow_add, pow_add]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (c.tail i) (by positivity)) (by positivity)

lemma reset (hC : C ≤ c.t 0) (i d : ℕ) :
    C / c.t (i + 1) ^ (d + 2) ≤ 1 / c.t (i + 1) ^ d := by
  have hp := c.pos (i + 1)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add, mul_comm C]
  exact mul_le_mul_of_nonneg_left
    (hC.trans ((c.seed_le _).trans (le_self_pow₀ (c.one _) (by decide)))) (by positivity)

lemma improve (C : ℝ) (d : ℕ) :
    ∀ᶠ i in atTop, C / c.t (i + 1) ^ (d + 2) ≤ 1 / c.t (i + 1) ^ (d + 1) := by
  filter_upwards [c.tends.eventually (eventually_ge_atTop C)] with i hi
  have hp := c.pos (i + 1)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_succ _ (d + 1), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hi.trans (c.up i)) (by positivity)

/-! ### Smoothed updates for `SharpClock` -/

def update (i : ℕ) (V : R n → R q) : R n → R q :=
  smooth (c.t i) (sharpPasses k m i) V

lemma update_low {V : R n → R q} (hs : ContDiff ℝ ∞ V) (hc : HasCompactSupport V)
    (hD : 0 ≤ D) (h : Bound 0 V (D / c.t i ^ d)) :
    Small (k + 1) (c.update i V)
      ((Ksmooth n q (k + 1)).cost * D * c.t i ^ (k + 2) / c.t i ^ d) := by
  let S := Ksmooth n q (k + 1)
  exact small_iff.mpr fun j hj => (S.bound hs hc h (c.pos i) _ j hj).mono
    (c.low_cost (zero_le_one.trans S.pos) hD i d hj)

lemma update_high {V : R n → R q} (hs : ContDiff ℝ ∞ V) (hc : HasCompactSupport V)
    (hD : 0 ≤ D) (h : Bound 0 V (D / c.t i ^ d)) (hd : m + 2 ≤ d) {a : ℕ} (hj : j ≤ a) :
    Bound j (c.update i V)
      ((Ksmooth n q a).cost * D * (decay i / c.t 0) * c.t i ^ (j - m)) :=
  ((Ksmooth n q a).bound hs hc h (c.pos i) _ j hj).mono
    (c.high_cost (zero_le_one.trans (Ksmooth n q a).pos) hD i j hd)

lemma update_error {V : R n → R q} (hs : ContDiff ℝ ∞ V) (hc : HasCompactSupport V)
    (hD : 0 ≤ D)
    (h : Small (k + 1 + sharpDepth k m d) V
      (D * c.prev i ^ ((2 * k + 2 + sharpDepth k m d) - m)))
    (hp : sharpDepth k m d ≤ sharpPasses k m i) :
    Small (k + 1) (V - c.update i V) (D / c.t (i + 1) ^ (d + 2)) :=
  small_iff.mpr fun j hj => (smooth_error hs hc (c.pos i) hp
    (h.der (j := j + sharpDepth k m d) (by omega))).mono (c.gain hD i d)

end SharpClock

/-! ### History invariant and support propagation for `SharpClock` -/

def SharpHistory (c : SharpClock k m) (D : ℝ) (i : ℕ) (u : R n → R q) : Prop :=
  ∀ a j : ℕ, j ≤ a →
    Bound j u ((Ksmooth n q a).cost * D * (elapsed i / c.t 0) * c.prev i ^ (j - m))

lemma sharpHistory_zero (c : SharpClock k m) (D : ℝ) :
    SharpHistory c D 0 (0 : R n → R q) := by
  intro a j _ x
  simp

lemma SharpHistory.next {c : SharpClock k m} {u V : R n → R q}
    (hu : SharpHistory c D i u) (hs : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ V) (hc : HasCompactSupport V)
    (hD : 0 ≤ D) (h : Bound 0 V (D / c.t i ^ sharpPower k m)) :
    SharpHistory c D (i + 1) (u + c.update i V) := by
  intro a j hj
  have he := c.update_high hv hc hD h (le_max_left (m + 2) (3 * k + 10)) hj
  refine ((hu a j hj).add he hs (smooth_reg hv _ _)).mono ?_
  rw [elapsed_next, add_div, mul_add, add_mul, c.prev_next]
  have hK := zero_le_one.trans (Ksmooth n q a).pos
  have hi := elapsed_nonneg i
  have hp := c.pos 0
  have hr := zero_le_one.trans (c.prev_one i)
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr (c.prev_le i) _) (by positivity)) _

lemma SharpHistory.low {c : SharpClock k m} {u : R n → R q}
    (hu : SharpHistory c D i u) (hD : 0 ≤ D) {δ : ℝ}
    (hd : 0 < δ) (h0 : ceiling n q m D / δ ≤ c.t 0) :
    Small m u δ := by
  refine small_iff.mpr fun j hj => (hu m j hj).mono ?_
  rw [Nat.sub_eq_zero_of_le hj, pow_zero, mul_one, ← mul_div_assoc, div_le_iff₀ (c.pos _),
    mul_comm δ]
  have hc : ceiling n q m D = (Ksmooth n q m).cost * D * 2 := rfl
  exact (mul_le_mul_of_nonneg_left (elapsed_lt i).le
    (mul_nonneg (zero_le_one.trans (Ksmooth n q m).pos) hD)).trans
    (by rw [← hc]; exact (div_le_iff₀ hd).mp h0)

/-- `SharpHistory` yields `ShiftGrowth m r` directly with ZERO loss in the shift index `m`. -/
lemma SharpHistory.high {c : SharpClock k m} {u : R n → R q}
    (hu : SharpHistory c D i u) (hD : 0 ≤ D) (x : R n) (r : ℕ) :
    ShiftGrowth m r u x (ceiling n q r D) (c.prev i) := by
  intro l hl
  have hp := elapsed_nonneg i
  have hC := zero_le_one.trans (Ksmooth n q r).pos
  have hD' := c.pos 0
  have hr := c.prev_one i
  refine (hu r l hl x).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((div_le_self hp (c.one 0)).trans (elapsed_lt i).le)
      (mul_nonneg hC hD))
    (pow_nonneg (zero_le_one.trans hr) _)

lemma sharp_off_next {c : SharpClock k m} {K : Set (R n)} {δ : ℝ} {u V : R n → R q}
    (hu : Off (zone K δ i) u) (hv : Off (zone K δ i) V) (hd : 0 < δ)
    (ht : (2 : ℝ) ^ sharpStart k m / δ ≤ c.t 0) :
    Off (zone K δ (i + 1)) (u + c.update i V) := by
  intro x hx
  have hz : ∀ y, dist y x ≤ (sharpPasses k m i : ℝ) / c.t i → y ∉ zone K δ i := by
    intro y hy he
    apply hx
    have hh := closedBall_subset_cthickening he (δ * decay i)
      (mem_closedBall.mpr (by rw [dist_comm]; exact hy.trans (c.travel hd ht i)) :
        x ∈ closedBall y (δ * decay i))
    unfold zone at *
    rw [elapsed_next, add_comm (elapsed i), mul_add]
    exact cthickening_cthickening_subset (mul_nonneg hd.le (decay_pos i).le)
      (mul_nonneg hd.le (elapsed_nonneg i)) K hh
  have h0 := c.pos i
  rw [Pi.add_apply, hu x (hz x (by rw [dist_self]; positivity)), zero_add]
  exact smooth_local h0 _ x (fun y hy => hv y (hz y hy))

end Gromov.CurvedNonlinear
end
