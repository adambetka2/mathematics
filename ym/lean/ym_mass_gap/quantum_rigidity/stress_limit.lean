module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Curry
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
The varying-trial limit in stress-innovation.md §1. The filter can be
the ordered period and cutoff filter. No limit of the trial is used.
The score is the square of the normalized response, including the
convention that a null trial has zero score.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Real
open scoped Topology
namespace YMMassGap.StressLimit

def rhs (k q a b c : ℝ) :=
  √((1+k/q)*(a-b+c/q)) + √(a/k) + √(k*c)/q

private theorem fixed {ι : Type*} {l : Filter ι} {A B C : ι → ℝ} {a b c : ℝ}
    (k q : ℝ) (ha : Tendsto A l (𝓝 a)) (hb : Tendsto B l (𝓝 b))
    (hc : Tendsto C l (𝓝 c)) :
    Tendsto (fun i => (rhs k q (A i) (B i) (C i))^2) l (𝓝 ((rhs k q a b c)^2)) := by
  exact ((((((ha.sub hb).add (hc.div_const q)).const_mul (1+k/q)).sqrt).add
    (ha.div_const k).sqrt).add ((hc.const_mul k).sqrt.div_const q)).pow 2

theorem large {a b : ℝ} (hab : b ≤ a) (ha : 0 ≤ a) :
    Tendsto (fun K : ℕ => (rhs K ((K:ℝ)^2) a b a)^2) atTop (𝓝 (a-b)) := by
  have t : Tendsto (fun K : ℕ => (K:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := ((((t.const_add 1).mul (((t.pow 2).const_mul a).const_add (a-b))).sqrt.add
    (t.const_mul a).sqrt).add ((t.pow 3).const_mul a).sqrt).pow 2
  simp only [zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), mul_zero,
    add_zero, one_mul, sqrt_zero, sq_sqrt (sub_nonneg.mpr hab)] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with K hk
  have hp : 0 < (K:ℝ) := by exact_mod_cast hk
  have e : √((K:ℝ)*a)/((K:ℝ)^2) = √(a*((K:ℝ)⁻¹)^3) := by
    rw [← sqrt_sq (sq_nonneg (K:ℝ))]
    rw [← sqrt_div (by positivity)]
    congr 1
    field_simp
  unfold rhs
  rw [e, show (K:ℝ) / (K:ℝ)^2 = (K:ℝ)⁻¹ by field_simp]
  simp only [div_eq_mul_inv, inv_pow]

variable {ι : Type*} {l : Filter ι} {A B : ι → ℝ} {C : ℕ → ι → ℝ}
    {a b : ℝ} {c : ℕ → ℝ} {S : ι → ℝ}

def Estimate (l : Filter ι) (A B : ι → ℝ) (C : ℕ → ι → ℝ) (S : ι → ℝ) :=
  ∀ K : ℕ, 0 < K → ∀ᶠ i in l,
    S i ≤ (rhs K ((K:ℝ)^2) (A i) (B i) (C (K^2) i))^2

theorem eventual (ha : Tendsto A l (𝓝 a)) (hb : Tendsto B l (𝓝 b))
    (hc : ∀ q, Tendsto (C q) l (𝓝 (c q))) (hab : b ≤ a) (pa : 0 ≤ a)
    (bound : ∀ q, c q ≤ a) (box : Estimate l A B C S) :
    ∀ r : ℝ, a-b < r → ∀ᶠ i in l, S i < r := by
  intro r hr
  obtain ⟨K,hK,small⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((large hab pa).eventually_lt_const hr)).exists
  have hp : 0 < (K:ℝ) := by exact_mod_cast hK
  have t : (rhs K ((K:ℝ)^2) a b (c (K^2)))^2 < r := by
    refine lt_of_le_of_lt ?_ small
    unfold rhs
    have le := bound (K^2)
    gcongr
  exact ((box K hK).and ((fixed _ _ ha hb (hc _)).eventually_lt_const t)).mono
    fun _ hi => hi.1.trans_lt hi.2

theorem drop {ε : ℝ} (ha : Tendsto A l (𝓝 a)) (hb : Tendsto B l (𝓝 b))
    (hc : ∀ q, Tendsto (C q) l (𝓝 (c q))) (hab : b ≤ a) (pa : 0 ≤ a)
    (bound : ∀ q, c q ≤ a) (box : Estimate l A B C S)
    (success : ∃ᶠ i in l, ε * A i ≤ S i) :
    b ≤ (1-ε)*a := by
  by_contra! h
  obtain ⟨r,lo,hi⟩ := exists_between (show a-b < ε*a by linarith)
  obtain ⟨i,win,h₁,h₂⟩ := (success.and_eventually
    ((eventual ha hb hc hab pa bound box r lo).and
      ((ha.const_mul ε).eventually_const_lt hi))).exists
  exact h₂.not_ge (win.trans h₁.le)

/-- Literal nested upper limits. For all sufficiently late outer indices
the inner scores are eventually bounded above and below. -/
theorem nested {A B S : ℕ × ℕ → ℝ} {C : ℕ → ℕ × ℕ → ℝ}
    (ha : Tendsto A (atTop.curry atTop) (𝓝 a))
    (hb : Tendsto B (atTop.curry atTop) (𝓝 b))
    (hc : ∀ q, Tendsto (C q) (atTop.curry atTop) (𝓝 (c q)))
    (hab : b ≤ a) (pa : 0 ≤ a) (bound : ∀ q, c q ≤ a)
    (box : Estimate (atTop.curry atTop) A B C S) (pos : ∀ i, 0 ≤ S i) :
    limsup (fun j => limsup (fun N => S (j,N)) atTop) atTop ≤ a-b := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have h := eventual ha hb hc hab pa bound box (a-b+η) (by linarith)
  rw [eventually_curry_iff] at h
  have two : ∀ᶠ j in atTop, 0 ≤ limsup (fun N => S (j,N)) atTop ∧
      limsup (fun N => S (j,N)) atTop ≤ a-b+η := by
    filter_upwards [h] with j hj
    have low : IsBoundedUnder (· ≥ ·) atTop (fun N => S (j,N)) :=
      ⟨0, show ∀ᶠ N in atTop, 0 ≤ S (j,N) from Eventually.of_forall fun _ => pos _⟩
    have high : IsBoundedUnder (· ≤ ·) atTop (fun N => S (j,N)) :=
      ⟨a-b+η,hj.mono fun _ hN => hN.le⟩
    refine ⟨le_limsup_of_le high ?_,limsup_le_of_le low.isCoboundedUnder_le
      (hj.mono fun _ hN => hN.le)⟩
    intro w hw
    obtain ⟨N,hN⟩ := hw.exists
    exact (pos _).trans hN
  have low : IsBoundedUnder (· ≥ ·) atTop
      (fun j => limsup (fun N => S (j,N)) atTop) := ⟨0,two.mono fun _ h => h.1⟩
  exact limsup_le_of_le low.isCoboundedUnder_le (two.mono fun _ h => h.2)

def rate (ε : ℝ) := -log (1-ε)/2

theorem rate_pos {ε : ℝ} (he : 0 < ε) (hlt : ε < 1) : 0 < rate ε :=
  div_pos (neg_pos.mpr (log_neg (by linarith) (by linarith))) (by norm_num)

theorem one_step {ε x : ℝ} (hlt : ε < 1) (pa : 0 ≤ a)
    (reflect : x^2 ≤ a*b) (gain : b ≤ (1-ε)*a) :
    exp (rate ε)*x ≤ a := by
  have e : exp (rate ε)^2 = (1-ε)⁻¹ := by
    rw [sq, ← exp_add, show rate ε + rate ε = -log (1-ε) by unfold rate; ring,
      exp_neg, exp_log (by linarith)]
  have hs : (exp (rate ε)*x)^2 ≤ a^2 := by
    rw [mul_pow, e, inv_mul_le_iff₀ (by linarith : 0 < 1-ε)]
    nlinarith only [reflect,mul_le_mul_of_nonneg_left gain pa]
  exact le_of_sq_le_sq hs pa

theorem finite_step {ε γ x : ℝ} {X : ι → ℝ} (hlt : ε < 1) (pa : 0 < a)
    (reflect : x^2 ≤ a*b) (gain : b ≤ (1-ε)*a)
    (hg : γ < rate ε) (ha : Tendsto A l (𝓝 a)) (hx : Tendsto X l (𝓝 x)) :
    ∀ᶠ i in l, exp γ * X i < A i := by
  apply (hx.const_mul _).eventually_lt ha
  by_cases h : 0 < x
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (exp_lt_exp.mpr hg) h)
      (one_step hlt pa.le reflect gain)
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (le_of_not_gt h)) pa

end YMMassGap.StressLimit
