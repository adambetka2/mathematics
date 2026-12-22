module

public import MassGap.Periodic
public import MassGap.Shared.Diagonal

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology MeasureTheory
open Gromov.Quantum.Thermal YMMassGap.ContinuumTarget YMMassGap.SelfRotor

namespace YMMassGap.Periods

structure Sample where
  Z : ℕ → ℕ → ℕ → ℕ → ℝ
  box : Tori Z
  N : ℕ
  t : ℕ
  ht : 3 ≤ t
  hn : 3*t ≤ N
  test : 2 * Z (3*t) (3*t) (3*t) t - Z (3*t) (3*t) (3*t) (2*t) ≤ 1/1000
  step : ℕ
  long : t ≤ step
  b : ℝ
  c : ℕ → ℝ
  pos : ∀ i, 0 ≤ c i
  A : ℕ → ℝ
  trace : ∀ k : ℕ, k ≤ 2 →
    HasSum (fun i => (box.r N N N i ^ step)^k * c i) (A k - b)

namespace Sample
variable (P : Sample)

theorem compare :
    P.A 1 - P.A 2 ≤ 98/125 * (P.A 0 - P.A 1) := by
  have hn : 3 ≤ P.N := by have := P.ht; have := P.hn; omega
  have h (i : ℕ) : P.box.r P.N P.N P.N i ^ P.step ≤ 98/125 := by
    have r := P.box.ratios P.N P.N P.N hn hn hn i
    exact (pow_le_pow_of_le_one r.1 r.2 P.long).trans ((P.box.criterion P.ht P.hn P.test).1 i)
  have a := (P.trace 1 (by decide)).sub (P.trace 2 (by decide))
  have b := ((P.trace 0 (by decide)).sub (P.trace 1 (by decide))).mul_left (98/125)
  suffices (P.A 1-P.b) - (P.A 2-P.b) ≤ 98/125 * ((P.A 0-P.b)-(P.A 1-P.b)) by
    linarith only [this]
  refine hasSum_le (fun i => ?_) a b
  have hu : P.box.r P.N P.N P.N i ^ P.step ≤ 1 := (h i).trans (by norm_num)
  have he := mul_nonneg (mul_nonneg (sub_nonneg.mpr (h i))
    (sub_nonneg.mpr hu)) (P.pos i)
  linarith only [he]

def ratio (k : ℕ) := exp (P.box.thermal P.N P.N P.N (P.N+k*P.step))
def observed (k : ℕ) := P.A k / P.ratio k
def size := P.N / (6 * (P.t : ℝ))

theorem ratio_bounds (k : ℕ) :
    1 ≤ P.ratio k ∧ P.ratio k ≤ 1 + exp (-log (125/98) * P.size) := by
  have hn : 3 ≤ P.N := by have := P.ht; have := P.hn; omega
  have hp := P.box.trace P.N P.N P.N (P.N+k*P.step) hn hn hn (by omega)
  have hq := P.box.trace P.N P.N P.N P.N hn hn hn hn
  have ha (i : ℕ) := P.box.ratios P.N P.N P.N hn hn hn i
  have hx : P.ratio k - 1 ≤ P.ratio 0 - 1 := by
    simp only [ratio, zero_mul, add_zero]
    exact hasSum_le (fun i => pow_le_pow_of_le_one (ha i).1 (ha i).2 (by omega)) hp hq
  have hb : P.ratio 0 - 1 ≤ exp (-log (125/98) * P.size) := by
    simp only [ratio, size, zero_mul, add_zero, ← mul_div_assoc]
    exact (P.box.criterion P.ht P.hn P.test).2
  exact ⟨sub_nonneg.mp (hp.nonneg fun i => pow_nonneg (ha i).1 _),by linarith only [hx,hb]⟩

theorem raw_limit {P : ℕ → Sample} (hs : Tendsto (fun n => (P n).size) atTop atTop)
    {k : ℕ} {a : ℝ} (h : Tendsto (fun n => (P n).observed k) atTop (𝓝 a)) :
    Tendsto (fun n => (P n).A k) atTop (𝓝 a) := by
  have hp : 0 < log (125/98) := log_pos (by norm_num)
  have he := tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))
  have hr : Tendsto (fun n => (P n).ratio k) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun i => ((P i).ratio_bounds k).1) (fun i => ((P i).ratio_bounds k).2)
    simpa only [add_zero,Function.comp_def] using he.const_add 1
  have hw (n : ℕ) : (P n).observed k * (P n).ratio k = (P n).A k :=
    div_mul_cancel₀ _ (ne_of_gt (lt_of_lt_of_le zero_lt_one ((P n).ratio_bounds k).1))
  simpa only [hw, mul_one] using h.mul hr

end Sample

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (S : Sector H) (x : H) {s h t δ : ℝ}

theorem forget (hx : inner ℂ S.Ω x = 0) : Tendsto (diag S x) atTop (𝓝 0) := by
  have := S.finite x
  have hz : Tendsto (fun t : ℝ => ∫ p, exp (-p 0 * t) ∂S.law x) atTop
      (𝓝 (∫ _ : X, (0:ℝ) ∂S.law x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu using (S.integrable x hu).1
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
      filter_upwards [S.no_extra_zero hx] with p hp
      rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) hu
    · filter_upwards [S.no_extra_zero hx] with p hp
      exact tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))
  rw [integral_zero] at hz
  exact hz.congr' ((eventually_ge_atTop 0).mono fun u hu => (S.laplace x hu).symm)

def loss (h t : ℝ) := diag S x t - diag S x (t+h)

theorem loss_formula (ht : 0 ≤ t) (hh : 0 ≤ h) :
    loss S x h t = ∫ p, exp (-p 0 * t) * (1-exp (-p 0 * h)) ∂S.law x := by
  rw [loss, diag, diag, S.laplace x ht, S.laplace x (add_nonneg ht hh),
    ← integral_sub (S.integrable x ht) (S.integrable x (add_nonneg ht hh))]
  apply integral_congr_ae
  filter_upwards with p
  rw [mul_add,exp_add,mul_sub,mul_one]

theorem integrable_loss (ht : 0 ≤ t) (hh : 0 ≤ h) :
    Integrable (fun p => exp (-p 0 * t) * (1-exp (-p 0 * h))) (S.law x) := by
  simpa only [Pi.sub_def,mul_sub,mul_one,mul_add,exp_add] using
    (S.integrable x ht).sub (S.integrable x (add_nonneg ht hh))

theorem earlier_loss (hs : 0 ≤ s) (hst : s ≤ t) (hh : 0 ≤ h)
    (ht : loss S x h (t+h) ≤ exp (-δ*h)*loss S x h t) :
    loss S x h (s+h) ≤ exp (-δ*h)*loss S x h s := by
  have ht₀ := hs.trans hst
  have hi (r : ℝ) (hr : 0 ≤ r) := (integrable_loss S x (add_nonneg hr hh) hh).sub
    ((integrable_loss S x hr hh).const_mul (exp (-δ*h)))
  have hb := integral_mono_ae ((hi s hs).const_mul (exp (-δ*(t-s)))) (hi t ht₀) (by
    filter_upwards [S.cone x] with p hp
    have hu := sub_nonneg.mpr (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.1) hh))
    simpa only [sub_mul,mul_assoc,Pi.sub_apply] using
      mul_le_mul_of_nonneg_right (tilt (Δ:=δ) (p 0) hst hh) hu)
  simp only [Pi.sub_apply,integral_const_mul,
    integral_sub (integrable_loss S x (add_nonneg hs hh) hh)
      ((integrable_loss S x hs hh).const_mul _),
    integral_sub (integrable_loss S x (add_nonneg ht₀ hh) hh)
      ((integrable_loss S x ht₀ hh).const_mul _)] at hb
  rw [loss_formula S x (add_nonneg ht₀ hh) hh,loss_formula S x ht₀ hh] at ht
  rw [loss_formula S x (add_nonneg hs hh) hh,loss_formula S x hs hh]
  apply sub_nonpos.mp
  exact nonpos_of_mul_nonpos_right (hb.trans (sub_nonpos.mpr ht)) (exp_pos _)

theorem restore (hx : inner ℂ S.Ω x = 0) (hh : 0 < h)
    (ht : ∃ᶠ t : ℝ in atTop, loss S x h (t+h) ≤ exp (-δ*h)*loss S x h t)
    (hs : 0 ≤ s) : diag S x (s+h) ≤ exp (-δ*h)*diag S x s := by
  let R (u : ℝ) := diag S x (u+h) - exp (-δ*h)*diag S x u
  have step (u : ℝ) (hu : 0 ≤ u) : R u ≤ R (u+h) := by
    obtain ⟨v,hv,hv'⟩ := frequently_atTop.mp ht u
    have hw := earlier_loss S x hu hv hh.le hv'
    unfold R
    unfold loss at hw
    linarith only [hw]
  have hb (n : ℕ) : R s ≤ R (s+n*h) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
      exact ih.trans (step _ (by positivity))
  have hg : Tendsto (fun n : ℕ => s+n*h) atTop atTop :=
    tendsto_atTop_add_const_left _ s (tendsto_natCast_atTop_atTop.atTop_mul_const hh)
  have he : Tendsto (fun n : ℕ => R (s+n*h)) atTop (𝓝 0) := by
    simpa only [R, Function.comp_def, mul_zero, sub_zero] using
      ((forget S x hx).comp (tendsto_atTop_add_const_right _ h hg)).sub
        (((forget S x hx).comp hg).const_mul (exp (-δ*h)))
  exact sub_nonpos.mp (ge_of_tendsto he (Eventually.of_forall hb))

def Linked (a b : ℝ) : Prop :=
  ∃ P : ℕ → Sample, Tendsto (fun n => (P n).A 0 - (P n).A 1) atTop (𝓝 a) ∧
    Tendsto (fun n => (P n).A 1 - (P n).A 2) atTop (𝓝 b)

theorem Linked.bound {a b : ℝ} (h : Linked a b) : b ≤ 98/125 * a := by
  obtain ⟨P,h₀,h₁⟩ := h
  exact le_of_tendsto_of_tendsto h₁ (h₀.const_mul (98/125))
    (Eventually.of_forall fun i => (P i).compare)

theorem of_observed {P : ℕ → Sample} (hs : Tendsto (fun n => (P n).size) atTop atTop)
    {a b c : ℝ}
    (h₀ : Tendsto (fun n => (P n).observed 0) atTop (𝓝 a))
    (h₁ : Tendsto (fun n => (P n).observed 1) atTop (𝓝 b))
    (h₂ : Tendsto (fun n => (P n).observed 2) atTop (𝓝 c)) :
    Linked (a-b) (b-c) :=
  ⟨P,(Sample.raw_limit hs h₀).sub (Sample.raw_limit hs h₁),
    (Sample.raw_limit hs h₁).sub (Sample.raw_limit hs h₂)⟩

def Returns (h : ℝ) : Prop :=
  ∃ᶠ t : ℝ in atTop, Linked (loss S x h t) (loss S x h (t+h))

theorem sparse (hx : inner ℂ S.Ω x = 0) (hh : 0 < h) (hr : Returns S x h) :
    S.Sparse x (log (125/98) / h) := by
  apply late_drop S x hh
  have he : exp (-(log (125/98) / h)*h) = 98/125 := by
    rw [neg_mul,div_mul_cancel₀ _ hh.ne',exp_neg,exp_log (by norm_num)]
    norm_num
  have hu : ∃ᶠ t : ℝ in atTop,
      loss S x h (t+h) ≤ exp (-(log (125/98) / h)*h)*loss S x h t := by
    rw [he]
    exact hr.mono fun _ a => a.bound
  exact ((eventually_ge_atTop (0:ℝ)).mono fun _ hs => restore S x hx hh hu hs).frequently

theorem gap {P : Set H} (hd : Dense (Submodule.span ℂ P : Set H))
    (hh : 0 < h) (ha : ∀ y ∈ P, Returns S (S.center y) h) :
    S.OpenGap (log (125/98) / h) :=
  S.gap_iff_open.mp ((S.gap_iff_total hd).mpr
    ⟨div_pos (log_pos (by norm_num)) hh,fun y hy => sparse S _ (S.centered y) hh (ha y hy)⟩)

theorem move {u : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) :
    diag S (S.T u x) s = diag S x (s+2*u) := by
  rw [diag,diag,S.t_symm hu,show s+2*u = u+(s+u) by ring,
    S.t_add hu (add_nonneg hs hu),S.t_add hs hu]
  rfl

theorem advance {u : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) (hh : 0 ≤ h) :
    loss S (S.T u x) h s = loss S x h (s+2*u) := by
  rw [loss,loss,move S x hu hs,move S x hu (add_nonneg hs hh),
    show s+h+2*u = s+2*u+h by ring]

theorem fixed_iff {P : Set H} (hd : Dense P) (hs : 0 ≤ s) (hh : 0 < h) (hd₀ : 0 < δ) :
    S.OpenGap δ ↔ ∀ y ∈ P, loss S y h (s+h) ≤ exp (-δ*h)*loss S y h s := by
  constructor
  · intro hg y _
    have hz : ∀ᵐ p ∂S.law y, ¬ (0 < p 0 ∧ p 0 < δ) := by
      simpa only [ae_iff,not_not] using hg.2 y
    rw [loss_formula S y (add_nonneg hs hh.le) hh.le,loss_formula S y hs hh.le,
      ←integral_const_mul]
    refine integral_mono_ae (integrable_loss S y (add_nonneg hs hh.le) hh.le)
      ((integrable_loss S y hs hh.le).const_mul _) ?_
    filter_upwards [S.cone y,hz] with p hp hn
    rcases hp.1.eq_or_lt with he|he
    · simp [←he]
    rw [mul_add,exp_add,mul_comm (exp (-p 0*s)),mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg
        (le_of_not_gt fun hlt => hn ⟨he,hlt⟩)) hh.le))
      (mul_nonneg (exp_pos _).le (sub_nonneg.mpr (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) hh.le))))
  · intro test
    have hc (v : ℝ) : Continuous (fun y : H => loss S y h v) := by
      unfold loss diag
      exact (Complex.continuous_re.comp (continuous_id.inner (𝕜 := ℂ) (S.T v).continuous)).sub
        (Complex.continuous_re.comp (continuous_id.inner (𝕜 := ℂ) (S.T (v+h)).continuous))
    have full (y : H) : loss S y h (s+h) ≤ exp (-δ*h)*loss S y h s :=
      hd.denseRange_subtypeVal.induction_on (p := fun z =>
        loss S z h (s+h) ≤ exp (-δ*h)*loss S z h s) y
        (isClosed_le (hc _) (continuous_const.mul (hc _))) fun v => test v v.property
    apply S.gap_iff_open.mp
    refine ⟨hd₀,fun y hy => S.support_of_sparse (late_drop S y hh ?_)⟩
    have late : ∃ᶠ u in atTop, loss S y h (u+h) ≤ exp (-δ*h)*loss S y h u := by
      apply Eventually.frequently
      filter_upwards [eventually_ge_atTop s] with u hu
      have ha : 0 ≤ (u-s)/2 := by linarith
      have e := full (S.T ((u-s)/2) y)
      rw [advance S y ha (add_nonneg hs hh.le) hh.le,advance S y ha hs hh.le,
        show s+h+2*((u-s)/2) = u+h by ring, show s+2*((u-s)/2) = u by ring] at e
      exact e
    exact ((eventually_ge_atTop (0:ℝ)).mono fun _ hu => restore S y hy hh late hu).frequently

theorem fixed {P : Set H} (hd : Dense P) (hs : 0 ≤ s) (hh : 0 < h)
    (test : ∀ y ∈ P, Linked (loss S y h s) (loss S y h (s+h))) :
    S.OpenGap (log (125/98) / h) := by
  apply (fixed_iff S hd hs hh (div_pos (log_pos (by norm_num : (1:ℝ) < 125/98)) hh)).mpr
  rw [neg_mul,div_mul_cancel₀ _ hh.ne',exp_neg,exp_log (by norm_num)]
  norm_num
  exact fun y hy => (test y hy).bound

theorem rounded {D t : ℕ} (hD : 0 < D) {h : ℝ} (hh : 0 < h) (ht : (t:ℝ) ≤ h*D) :
    t ≤ ⌈h*D⌉₊ ∧ h ≤ (⌈h*D⌉₊:ℝ)/D ∧ (⌈h*D⌉₊:ℝ)/D < h + (D:ℝ)⁻¹ := by
  have hp : (0:ℝ) < D := by positivity
  have h₀ := Nat.le_ceil (h*(D:ℝ))
  have h₁ := Nat.ceil_lt_add_one (show 0 ≤ h*(D:ℝ) by positivity)
  refine ⟨by exact_mod_cast ht.trans h₀,(le_div_iff₀ hp).mpr h₀,?_⟩
  rw [div_lt_iff₀ hp,add_mul,inv_mul_cancel₀ hp.ne']
  exact h₁

theorem rounded_limit {D : ℕ → ℕ} (hd : ∀ i, 0 < D i)
    (ht : Tendsto D atTop atTop) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun i => (⌈h*D i⌉₊:ℝ)/D i) atTop (𝓝 h) := by
  have b (i : ℕ) := (rounded (hd i) hh
    (show ((0:ℕ):ℝ) ≤ h*D i by rw [Nat.cast_zero]; positivity)).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun i => (b i).1) (fun i => (b i).2.le)
  have he : Tendsto (fun i => (D i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  simpa only [add_zero,Pi.inv_apply] using he.inv_tendsto_atTop.const_add h

end YMMassGap.Periods
