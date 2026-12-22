module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology Metric

namespace YMMassGap.Torus

theorem norm_cosh_le (w : ℂ) : ‖Complex.cosh w‖ ≤ Real.cosh w.re := by
  unfold Complex.cosh
  rw [norm_div, Complex.norm_ofNat, Real.cosh_eq]
  gcongr
  refine (norm_add_le _ _).trans_eq ?_
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re]

theorem cosh_one_lt : Real.cosh 1 < 2 := by
  have h := Real.exp_one_lt_three
  have g : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  rw [Real.cosh_eq]
  linarith only [h,g]

theorem cosh_half : 9/8 ≤ Real.cosh (1/2) := by
  have h := Real.exp_one_gt_d9
  have g := Real.exp_neg_one_gt_d9
  have d := Real.cosh_two_mul (1/2)
  have q := Real.cosh_sq (1/2)
  rw [show 2*(1/2:ℝ) = 1 by norm_num, Real.cosh_eq] at d
  refine abs_le_of_sq_le_sq' ?_ (Real.cosh_pos _).le |>.2
  norm_num at h g d q ⊢
  linarith only [h,g,d,q]

theorem ellipse {f : ℂ → ℂ} {c ρ κ ε M : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ)
    (hd : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ κ → DifferentiableAt ℂ f (c + ρ * Complex.cosh w))
    (hb : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ κ → ‖f (c + ρ * Complex.cosh w)‖ ≤ M)
    (small : ∀ x : ℝ, c-ρ ≤ x → x ≤ c+ρ → ‖f x‖ ≤ ε) {w : ℂ} (h₀ : 0 ≤ w.re) (h₁ : w.re ≤ κ) :
    ‖f (c + ρ * Complex.cosh w)‖ ≤ ε^(1-w.re/κ) * M^(w.re/κ) := by
  let φ (w : ℂ) : ℂ := c + ρ * Complex.cosh w
  have dφ : Differentiable ℂ φ :=
    (differentiable_const _).add ((differentiable_const _).mul Complex.differentiable_cosh)
  have sub : closure (Complex.HadamardThreeLines.verticalStrip 0 κ) ⊆
      Complex.HadamardThreeLines.verticalClosedStrip 0 κ :=
    closure_minimal (fun w hw => ⟨hw.1.le,hw.2.le⟩) (isClosed_Icc.preimage Complex.continuous_re)
  have at_ (w : ℂ) (hw : w ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 κ) :
      DifferentiableAt ℂ (f ∘ φ) w := (hd w hw.1 hw.2).comp w (dφ w)
  have three := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := f ∘ φ) (z := w) (a := ε) (b := M) (l := 0) (u := κ) hκ ⟨h₀,h₁⟩
    ⟨fun w hw => (at_ w ⟨hw.1.le,hw.2.le⟩).differentiableWithinAt,
      fun w hw => (at_ w (sub hw)).continuousAt.continuousWithinAt⟩
    (by
      refine ⟨M,?_⟩
      rintro _ ⟨w,hw,rfl⟩
      exact hb w hw.1 hw.2)
    (by
      intro w hw
      have re0 : w.re = 0 := hw
      have e : w = (w.im:ℂ) * Complex.I := by
        apply Complex.ext <;> simp [re0]
      have v : φ w = ((c + ρ * Real.cos w.im : ℝ) : ℂ) := by
        change (c:ℂ) + ρ * Complex.cosh w = _
        rw [e, Complex.cosh_mul_I]
        push_cast
        simp
      change ‖f (φ w)‖ ≤ ε
      rw [v]
      have l := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos w.im) hρ.le
      have u := mul_le_mul_of_nonneg_left (Real.cos_le_one w.im) hρ.le
      exact small _ (by linarith only [l]) (by linarith only [u]))
    (by
      intro w hw
      have re1 : w.re = κ := hw
      exact hb w (by rw [re1]; exact hκ.le) re1.le)
  simpa only [Function.comp_apply, sub_zero] using three

theorem advance {f : ℂ → ℂ} {c ρ ε M : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (hM : ε ≤ M)
    (hd : DifferentiableOn ℂ f (ball (c:ℂ) (2*ρ)))
    (hb : ∀ z ∈ ball (c:ℂ) (2*ρ), ‖f z‖ ≤ M)
    (small : ∀ x : ℝ, c-ρ ≤ x → x ≤ c+ρ → ‖f x‖ ≤ ε)
    {x : ℝ} (hx : c-ρ ≤ x) (hx' : x ≤ c+ρ+ρ/8) : ‖f x‖ ≤ √(ε*M) := by
  have base : ε ≤ √(ε*M) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left hM hε.le
  rcases le_or_gt x (c+ρ) with le|gt
  · exact (small x hx le).trans base

  obtain ⟨s,hs,es⟩ : ∃ s ∈ Icc (0:ℝ) (1/2), Real.cosh s = (x-c)/ρ := by
    refine intermediate_value_Icc (by norm_num) Real.continuous_cosh.continuousOn ⟨?_,?_⟩
    · rw [Real.cosh_zero, le_div_iff₀ hρ]
      linarith only [gt]
    · refine le_trans ?_ cosh_half
      rw [div_le_iff₀ hρ]
      linarith only [hx']
  have inside (w : ℂ) (h₀ : 0 ≤ w.re) (h₁ : w.re ≤ 1) :
      (c:ℂ) + ρ * Complex.cosh w ∈ ball (c:ℂ) (2*ρ) := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
    have m : Real.cosh w.re ≤ Real.cosh 1 := by
      rw [Real.cosh_le_cosh, abs_of_nonneg h₀, abs_one]
      exact h₁
    have := mul_lt_mul_of_pos_left (((norm_cosh_le w).trans m).trans_lt cosh_one_lt) hρ
    linarith only [this]
  have three := ellipse (f := f) hρ one_pos
    (fun w h₀ h₁ => hd.differentiableAt (isOpen_ball.mem_nhds (inside w h₀ h₁)))
    (fun w h₀ h₁ => hb _ (inside w h₀ h₁)) small (w := (s:ℂ)) (by simpa using hs.1)
    (by simpa using hs.2.trans (by norm_num))
  have point : (c:ℂ) + ρ * Complex.cosh (s:ℂ) = (x:ℂ) := by
    rw [← Complex.ofReal_cosh, es]
    have := hρ.ne'
    push_cast
    field_simp
    ring
  rw [point, Complex.ofReal_re, div_one] at three
  refine three.trans ?_
  have M0 := hε.trans_le hM
  have q : 1 ≤ M/ε := (one_le_div hε).mpr hM
  have e₁ : ε ^ (1-s) * M ^ s = ε * (M/ε)^s := by
    rw [Real.rpow_sub hε, Real.rpow_one, Real.div_rpow M0.le hε.le]
    ring
  have e₂ : √(ε*M) = ε * (M/ε)^(1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div M0.le, Real.sqrt_mul hε.le]
    have h := Real.mul_self_sqrt hε.le
    have p := (Real.sqrt_pos.mpr hε).ne'
    field_simp
    rw [sq, h]
  rw [e₁, e₂]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q hs.2) hε.le

def Extends (p : ℝ → ℝ) (B r M : ℝ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → c ≤ B → ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball (c:ℂ) r) ∧
    (∀ z ∈ ball (c:ℂ) r, ‖F z‖ ≤ M) ∧ ∀ x : ℝ, |x-c| < r → F x = p x

def worn (ε M : ℝ) (n : ℕ) : ℝ := M * (ε/M)^((1/2:ℝ)^n)

theorem worn_next {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) (n : ℕ) :
    worn ε M (n+1) = √(worn ε M n * M) := by
  have q : 0 < ε/M := div_pos hε hM
  unfold worn
  have e : M * (ε/M)^((1/2:ℝ)^n) * M = (M * (ε/M)^((1/2:ℝ)^(n+1)))^2 := by
    have half : (1/2:ℝ)^(n+1) * ((2:ℕ):ℝ) = (1/2)^n := by
      rw [pow_succ]
      push_cast
      ring
    rw [mul_pow, ← Real.rpow_natCast ((ε/M)^((1/2:ℝ)^(n+1))) 2, ← Real.rpow_mul q.le, half]
    ring
  rw [e, Real.sqrt_sq (by positivity)]

theorem sweep {p : ℝ → ℝ} {B r M a ε : ℝ} (hr : 0 < r) (ha : 0 < a) (hε : 0 < ε) (hM : ε ≤ M)
    (ext : Extends p B r M) (small : ∀ x, 0 ≤ x → x ≤ a → |p x| ≤ ε) (n : ℕ) :
    ∀ x, 0 ≤ x → x ≤ B → x ≤ a + n * (min r a / 16) → |p x| ≤ worn ε M n := by
  have M0 := hε.trans_le hM
  have q₀ : 0 < ε/M := div_pos hε M0
  have q₁ : ε/M ≤ 1 := (div_le_one M0).mpr hM
  have top (n : ℕ) : worn ε M n ≤ M := by
    have := Real.rpow_le_one q₀.le q₁ (show (0:ℝ) ≤ (1/2)^n by positivity)
    exact (mul_le_mul_of_nonneg_left this M0.le).trans_eq (mul_one _)
  have pos (n : ℕ) : 0 < worn ε M n := mul_pos M0 (Real.rpow_pos_of_pos q₀ _)
  induction n with
  | zero =>
    intro x h₀ _ h
    refine (small x h₀ (by simpa using h)).trans_eq ?_
    unfold worn
    rw [pow_zero, Real.rpow_one]
    field_simp
  | succ n ih =>
    intro x h₀ hB h
    rw [worn_next hε M0]
    have keep : worn ε M n ≤ √(worn ε M n * M) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left (top n) (pos n).le
    let ρ := min r a / 2
    have ρ0 : 0 < ρ := half_pos (lt_min hr ha)
    have ρr : 2*ρ ≤ r := by
      have := min_le_left r a
      unfold ρ
      linarith only [this]
    have ρa : 2*ρ ≤ a := by
      have := min_le_right r a
      unfold ρ
      linarith only [this]
    let X := a + n * (min r a / 16)
    have hX : a ≤ X := le_add_of_nonneg_right (by
      have := lt_min hr ha
      positivity)
    rcases le_or_gt x X with le|gt
    · exact (ih x h₀ hB le).trans keep
    obtain ⟨F,dF,bF,eF⟩ := ext (X-ρ) (by linarith only [hX,ρa,ρ0]) (by linarith only [gt,hB,ρ0])
    have mono : ball ((X-ρ : ℝ):ℂ) (2*ρ) ⊆ ball ((X-ρ : ℝ):ℂ) r := ball_subset_ball ρr
    have on (y : ℝ) (l : X-2*ρ ≤ y) (u : y < X+ρ) : ‖F y‖ = |p y| := by
      rw [eF y (by
        rw [abs_lt]
        constructor
        · linarith only [l,ρr,ρ0]
        · linarith only [u,ρr]), Complex.norm_real, Real.norm_eq_abs]
    have step := advance (f := F) (c := X-ρ) (ρ := ρ) (x := x) ρ0 (pos n) (top n) (dF.mono mono)
      (fun z hz => bF z (mono hz))
      (fun y l u => by
        rw [on y (by linarith only [l]) (by linarith only [u,ρ0])]
        exact ih y (by linarith only [l,hX,ρa]) (by linarith only [u,gt,hB])
          (show y ≤ X by linarith only [u]))
      (by linarith only [gt,ρ0])
      (by
        push_cast at h
        unfold X ρ
        linarith only [h])
    rwa [on x (by linarith only [gt,ρ0]) (by
      push_cast at h
      change x < a + n * (min r a / 16) + min r a / 2
      have := lt_min hr ha
      linarith only [h,this])] at step

theorem local_log {Z : ℂ → ℂ} {y : ℝ → ℝ} {S c r : ℝ} (hZ : Differentiable ℂ Z)
    (hy : ∀ x : ℝ, Z x = y x) (pos : ∀ x, 0 < y x) (hS : 0 < S)
    (bound : ∀ z, ‖Z z‖ ≤ exp ((1+‖z‖) * S)) (hr : 0 < r) (free : ∀ z ∈ ball (c:ℂ) r, Z z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (c:ℂ) r) ∧
      (∀ x : ℝ, |x-c| < r → g x = Real.log (y x)) ∧
      ∀ z ∈ ball (c:ℂ) (r/2), ‖g z‖ ≤ 2*((1+|c|+r)*S) + 3*|Real.log (y c)| := by
  have dq : DifferentiableOn ℂ (fun z => deriv Z z / Z z) (ball (c:ℂ) r) :=
    (hZ.deriv.differentiableOn).div hZ.differentiableOn free
  obtain ⟨G,hG⟩ := dq.isExactOn_ball
  let g (z : ℂ) : ℂ := G z - G c + Real.log (y c)
  have cc : (c:ℂ) ∈ ball (c:ℂ) r := mem_ball_self hr
  have dg (z : ℂ) (hz : z ∈ ball (c:ℂ) r) : HasDerivAt g (deriv Z z / Z z) z :=
    ((hG z hz).sub_const _).add_const _
  have gc : g c = Real.log (y c) := by simp [g]

  have ex (z : ℂ) (hz : z ∈ ball (c:ℂ) r) : Complex.exp (g z) = Z z := by
    let h (z : ℂ) := Z z * Complex.exp (-(g z))
    have dh (z : ℂ) (hz : z ∈ ball (c:ℂ) r) : HasDerivAt h 0 z := by
      have := (hZ z).hasDerivAt.mul ((dg z hz).neg.cexp)
      convert this using 1
      have n := free z hz
      field_simp
      ring
    have const : h z = h c := by
      refine (convex_ball (c:ℂ) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
        (fun w hw => (dh w hw).differentiableAt.differentiableWithinAt) (fun w hw => ?_) hz cc
      rw [fderivWithin_of_isOpen isOpen_ball hw]
      ext
      simp [(dh w hw).hasFDerivAt.fderiv]
    have one : h c = 1 := by
      change Z c * Complex.exp (-(g c)) = 1
      rw [gc, hy, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Real.exp_neg,
        Real.exp_log (pos c), mul_inv_cancel₀ (pos c).ne', Complex.ofReal_one]
    rw [one] at const
    change Z z * Complex.exp (-(g z)) = 1 at const
    rw [Complex.exp_neg] at const
    have n := Complex.exp_ne_zero (g z)
    field_simp at const
    exact const.symm
  refine ⟨g,fun z hz => (dg z hz).differentiableAt.differentiableWithinAt,fun x hx => ?_,
    fun z hz => ?_⟩
  ·
    let u (x : ℝ) : ℂ := g x - Real.log (y x)
    have mem (x : ℝ) (hx : x ∈ Ioo (c-r) (c+r)) : (x:ℂ) ∈ ball (c:ℂ) r := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_lt]
      exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    have du (x : ℝ) (hx : x ∈ Ioo (c-r) (c+r)) : HasDerivAt u 0 x := by
      have z := (hZ (x:ℂ)).hasDerivAt
      have yr : HasDerivAt y (deriv Z x).re x := by
        have h := z.real_of_complex
        exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [hy])
      have yc : deriv Z x = ((deriv Z x).re : ℂ) := by
        have h₁ := z.comp_ofReal
        have h₂ := yr.ofReal_comp
        exact h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall fun t => hy t))
      have l := (yr.log (pos x).ne').ofReal_comp
      have k := ((dg x (mem x hx)).comp_ofReal).sub l
      convert k using 1
      rw [hy x, yc]
      push_cast
      simp
    have hx' : x ∈ Ioo (c-r) (c+r) := by
      rw [abs_lt] at hx
      exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    have hc' : c ∈ Ioo (c-r) (c+r) := ⟨by linarith only [hr],by linarith only [hr]⟩
    have const : u x = u c := by
      refine (convex_Ioo (c-r) (c+r)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (fun w hw => (du w hw).differentiableAt.differentiableWithinAt) (fun w hw => ?_) hx' hc'
      rw [fderivWithin_of_isOpen isOpen_Ioo hw]
      ext
      simp [(du w hw).hasFDerivAt.fderiv]
    have z : u c = 0 := by simp [u,gc]
    rw [z] at const
    exact sub_eq_zero.mp const
  · let f (w : ℂ) : ℂ := g (c+w)
    have sh (w : ℂ) (hw : w ∈ ball (0:ℂ) r) : (c:ℂ)+w ∈ ball (c:ℂ) r := by
      rw [mem_ball, dist_eq_norm] at *
      simpa using hw
    have df : DifferentiableOn ℂ f (ball 0 r) := fun w hw =>
      ((dg _ (sh w hw)).differentiableAt.comp w
        ((differentiableAt_const _).add differentiableAt_id)).differentiableWithinAt
    have re : MapsTo f (ball 0 r) {z | z.re ≤ (1+|c|+r)*S} := by
      intro w hw
      have e := ex _ (sh w hw)
      have b := bound ((c:ℂ)+w)
      rw [← e, Complex.norm_exp, Real.exp_le_exp] at b
      refine b.trans (mul_le_mul_of_nonneg_right ?_ hS.le)
      have n := norm_add_le (c:ℂ) w
      rw [Complex.norm_real, Real.norm_eq_abs] at n
      have := (mem_ball_zero_iff.mp hw).le
      linarith only [this,n]
    have hw : z-c ∈ ball (0:ℂ) r := by
      rw [mem_ball, dist_eq_norm] at *
      simp only [sub_zero]
      linarith only [hz,hr]
    have small : ‖z-c‖ ≤ r/2 := by
      rw [mem_ball, dist_eq_norm] at hz
      exact hz.le
    have B := Complex.borelCaratheodory (M := (1+|c|+r)*S) (by positivity) df re hr hw
    have e0 : f 0 = Real.log (y c) := by
      change g ((c:ℂ)+0) = _
      rw [add_zero, gc]
    have ez : f (z-c) = g z := by
      change g ((c:ℂ)+(z-c)) = _
      rw [add_sub_cancel]
    rw [e0, ez, Complex.norm_real, Real.norm_eq_abs] at B
    refine B.trans (add_le_add ?_ ?_)
    · rw [div_le_iff₀ (by linarith only [small,hr])]
      have := mul_le_mul_of_nonneg_left (show ‖z-c‖ ≤ r-‖z-c‖ by linarith only [small])
        (show 0 ≤ 2*((1+|c|+r)*S) by positivity)
      exact this
    · rw [div_le_iff₀ (by linarith only [small,hr])]
      have := mul_le_mul_of_nonneg_left
        (show r+‖z-c‖ ≤ 3*(r-‖z-c‖) by linarith only [small]) (abs_nonneg (Real.log (y c)))
      linarith only [this]

end YMMassGap.Torus
