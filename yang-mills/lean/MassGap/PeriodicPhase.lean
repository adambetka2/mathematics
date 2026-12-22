module

public import MassGap.PeriodicSquare
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Filter Topology
open YMMassGap.ContinuumTarget

namespace YMMassGap.Periods

def ConvexLoss (f : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ f n) ∧ Monotone (fun n => f (n+1) - f n)

theorem loss_convex {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : Sector H) (x : H) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    ConvexLoss (fun n => (125/98)^n * loss S x h (s+n*h)) := by
  let g (n : ℕ) (p : X) := (125/98 : ℝ)^n *
    (exp (-p 0 * (s+n*h)) * (1-exp (-p 0*h)))
  have hi (n : ℕ) : Integrable (g n) (S.law x) :=
    (integrable_loss S x (show 0 ≤ s+n*h by positivity) hh).const_mul _
  have hn (n : ℕ) : 0 ≤ᵐ[S.law x] g n := by
    filter_upwards [S.cone x] with p hp
    exact mul_nonneg (by positivity) (mul_nonneg (exp_pos _).le
      (sub_nonneg.mpr (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.1) hh))))
  have he (n : ℕ) : (125/98 : ℝ)^n * loss S x h (s+n*h) = ∫ p, g n p ∂S.law x := by
    unfold g
    rw [integral_const_mul, loss_formula S x (by positivity) hh]
  have hr (n : ℕ) (p : X) : g (n+1) p = (125/98 * exp (-p 0*h)) * g n p := by
    unfold g
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, mul_add (-p 0),
      exp_add, pow_succ]
    ring
  constructor
  · intro n
    simp only [he]
    exact integral_nonneg_of_ae (hn n)
  apply monotone_nat_of_le_succ
  intro n
  simp only [he]
  rw [← integral_sub (hi _) (hi _), ← integral_sub (hi _) (hi _)]
  apply integral_mono_ae ((hi _).sub (hi _)) ((hi _).sub (hi _))
  filter_upwards [hn n] with p hp
  simp only [Pi.sub_apply, hr]
  linarith only [mul_nonneg (sq_nonneg (125/98 * exp (-p 0*h) - 1)) hp]

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
  {μ : Measure A} [μ.IsOpenPosMeasure]

theorem mixture_convex {u : ℕ → A → ℝ}
    (hi : ∀ n, Integrable (u n) μ) (hc : ∀ n, Continuous (u n))
    (hv : ∀ a, ConvexLoss (fun n => u n a))
    (hl : ∃ᶠ n in atTop, (∫ a, u (n+1) a ∂μ) ≤ ∫ a, u n a ∂μ) :
    ∀ a m, u (m+1) a ≤ u m a := by
  have hm : Monotone (fun n => (∫ a, u (n+1) a ∂μ) - ∫ a, u n a ∂μ) := by
    intro m n h
    dsimp only
    rw [← integral_sub (hi _) (hi _), ← integral_sub (hi _) (hi _)]
    exact integral_mono ((hi _).sub (hi _)) ((hi _).sub (hi _)) fun a => (hv a).2 h
  have hu (n : ℕ) : (∫ a, u n a ∂μ) ≤ ∫ a, u 0 a ∂μ := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      obtain ⟨k,hk,hkn⟩ := (hl.and_eventually (eventually_ge_atTop n)).exists
      exact (sub_nonpos.mp ((hm hkn).trans (sub_nonpos.mpr hk))).trans ih
  intro a₀ m
  let d (a : A) := max (u (m+1) a - u m a) 0
  have hd : Integrable d μ := ((hi (m+1)).sub (hi m)).pos_part
  have hp (a : A) : 0 ≤ d a := le_max_right _ _
  have hb (a : A) (n : ℕ) : n * d a ≤ u (m+n) a := by
    by_cases h : u (m+1) a ≤ u m a
    · simpa [d, max_eq_right (sub_nonpos.mpr h)] using (hv a).1 (m+n)
    have hg : d a = u (m+1) a - u m a := max_eq_left (sub_nonneg.mpr (le_of_not_ge h))
    induction n with
    | zero => simpa using (hv a).1 m
    | succ n ih =>
      have hs : u (m+1) a - u m a ≤ u (m+n+1) a - u (m+n) a := (hv a).2 (Nat.le_add_right _ _)
      rw [Nat.cast_succ, ← Nat.add_assoc]
      linarith only [ih,hs,hg]
  have hz : (∫ a, d a ∂μ) = 0 := by
    by_contra hn
    have he := lt_of_le_of_ne (integral_nonneg hp (μ := μ)) (Ne.symm hn)
    obtain ⟨n,h⟩ := exists_nat_gt ((∫ a, u 0 a ∂μ)/(∫ a, d a ∂μ))
    rw [div_lt_iff₀ he] at h
    apply h.not_ge
    rw [← integral_const_mul]
    exact (integral_mono (hd.const_mul _) (hi (m+n)) (fun a => hb a n)).trans (hu (m+n))
  have he : d = fun _ => 0 := Measure.eq_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hp) hd).mp hz)
    (((hc (m+1)).sub (hc m)).max continuous_const) continuous_const
  exact sub_nonpos.mp ((le_max_left _ _).trans (show d a₀ = 0 from congrFun he a₀).le)

structure Mixed (μ : Measure A) (f : ℕ → A → ℝ) : Prop where
  integrable : ∀ n, Integrable (f n) μ
  continuous : ∀ n, Continuous (f n)
  shape : ∀ a, ConvexLoss (fun n => (125/98)^n * f n a)
  observed : ∃ᶠ n in atTop, Linked (∫ a, f n a ∂μ) (∫ a, f (n+1) a ∂μ)

theorem Mixed.drop {f : ℕ → A → ℝ} (D : Mixed μ f) (a : A) (n : ℕ) :
    f (n+1) a ≤ (98/125) * f n a := by
  let u (k : ℕ) (b : A) := (125/98 : ℝ)^k * f k b
  have hv : ∃ᶠ k in atTop, (∫ b, u (k+1) b ∂μ) ≤ ∫ b, u k b ∂μ := by
    refine D.observed.mono fun k h => ?_
    unfold u
    rw [integral_const_mul, integral_const_mul, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [h.bound]) (by positivity)
  have he := mixture_convex (u := u) (fun k => (D.integrable k).const_mul _)
    (fun k => continuous_const.mul (D.continuous k)) D.shape hv a n
  unfold u at he
  rw [pow_succ, mul_assoc] at he
  have hx := le_of_mul_le_mul_left he (by positivity)
  linarith only [hx]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (S : Sector H) {h : ℝ}

def Selected (μ : Measure A) (a : A) (x : H) (h : ℝ) : Prop :=
  ∃ (s : ℝ) (f : ℕ → A → ℝ), 0 ≤ s ∧ Mixed μ f ∧
    ∀ n : ℕ, f n a = loss S x h (s+n*h)

theorem selected_sparse {x : H} (hx : inner ℂ S.Ω x = 0) (hh : 0 < h) {a : A}
    (d : Selected S μ a x h) : S.Sparse x (log (125/98) / h) := by
  obtain ⟨s,f,_,D,hf⟩ := d
  have he : exp (-(log (125/98) / h)*h) = 98/125 := by
    rw [neg_mul,div_mul_cancel₀ _ hh.ne',exp_neg,exp_log (by norm_num)]
    norm_num
  have hl : ∃ᶠ t : ℝ in atTop,
      loss S x h (t+h) ≤ exp (-(log (125/98) / h)*h)*loss S x h t := by
    have hg : Tendsto (fun n : ℕ => s+n*h) atTop atTop :=
      tendsto_atTop_add_const_left _ s (tendsto_natCast_atTop_atTop.atTop_mul_const hh)
    refine hg.frequently <| Eventually.frequently <| Eventually.of_forall fun n => ?_
    have hb := D.drop a n
    rw [hf, hf, Nat.cast_succ, add_mul, one_mul, ← add_assoc] at hb
    simpa only [he] using hb
  apply YMMassGap.SelfRotor.late_drop S x hh
  exact ((eventually_ge_atTop (0:ℝ)).mono fun _ hs => restore S x hx hh hl hs).frequently

theorem selected_gap {P : Set H} (hd : Dense (Submodule.span ℂ P : Set H))
    (hh : 0 < h) {a : A} (test : ∀ y ∈ P, Selected S μ a (S.center y) h) :
    S.OpenGap (log (125/98) / h) :=
  S.gap_iff_open.mp ((S.gap_iff_total hd).mpr
    ⟨div_pos (log_pos (by norm_num)) hh,
      fun y hy => selected_sparse S (S.centered y) hh (test y hy)⟩)

end YMMassGap.Periods
