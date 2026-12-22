module

public import MassGap.Torus.Continuation
public import MassGap.Torus.Limit
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Arsinh

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Set Real Topology Filter Metric
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Torus

def zone (C X : ℝ) : Set ℂ := {R | C * log (2+‖R‖) < R.re ∧ ‖R‖ < X}

theorem log_cont : Continuous fun R : ℂ => log (2+‖R‖) :=
  (continuous_const.add continuous_norm).log fun R => by
    have := norm_nonneg R
    change 2+‖R‖ ≠ 0
    linarith only [this]

theorem zone_open (C X : ℝ) : IsOpen (zone C X) :=
  (isOpen_lt (continuous_const.mul log_cont) Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)

theorem zone_closure {C X : ℝ} (hC : 1 ≤ C) {R : ℂ} (h : R ∈ closure (zone C X)) :
    C * log (2+‖R‖) ≤ R.re ∧ ‖R‖ ≤ X ∧ 0 < R.re := by
  have cl : IsClosed {R : ℂ | C * log (2+‖R‖) ≤ R.re ∧ ‖R‖ ≤ X} :=
    (isClosed_le (continuous_const.mul log_cont) Complex.continuous_re).inter
      (isClosed_le continuous_norm continuous_const)
  have sub : zone C X ⊆ {R : ℂ | C * log (2+‖R‖) ≤ R.re ∧ ‖R‖ ≤ X} :=
    fun z hz => ⟨hz.1.le,hz.2.le⟩
  obtain ⟨a,b⟩ := closure_minimal sub cl h
  have l : 0 < log (2+‖R‖) := log_pos (by have := norm_nonneg R; linarith only [this])
  exact ⟨a,b,(mul_pos (one_pos.trans_le hC) l).trans_le a⟩

theorem zone_frontier {C X : ℝ} {R : ℂ} (h : R ∈ frontier (zone C X)) :
    R.re ≤ C * log (2+‖R‖) ∨ X ≤ ‖R‖ := by
  rw [(zone_open C X).frontier_eq] at h
  by_contra! no
  exact h.2 ⟨no.1,no.2⟩

theorem zone_real {C : ℝ} (hC : 1 ≤ C) {R : ℝ} (h : 2+2*C*log (4*C) ≤ R) :
    C * log (2+R) < R := by
  have C0 := one_pos.trans_le hC
  have l0 : 0 ≤ log (4*C) := log_nonneg (by linarith only [hC])
  have R2 : 2 ≤ R := le_trans (by have := mul_nonneg C0.le l0; linarith only [this]) h
  have q := Real.log_le_sub_one_of_pos (show 0 < (2+R)/(4*C) by positivity)
  rw [log_div (by linarith only [R2]) (by positivity)] at q
  have m := mul_le_mul_of_nonneg_left q C0.le
  have e : C * ((2+R)/(4*C) - 1) = (2+R)/4 - C := by field_simp
  rw [e] at m
  have := mul_nonneg C0.le l0
  linarith only [m,h,R2,hC,this]

def depth (X : ℝ) (R : ℂ) : ℂ := -Complex.log (R/X)

theorem depth_re {X : ℝ} (hX : 0 < X) (R : ℂ) : (depth X R).re = log (X/‖R‖) := by
  unfold depth
  rw [Complex.neg_re, Complex.log_re, norm_div, Complex.norm_real, Real.norm_of_nonneg hX.le,
    ← inv_div X, log_inv, neg_neg]

theorem depth_im {X : ℝ} (hX : 0 < X) (R : ℂ) : (depth X R).im = -Complex.arg R := by
  unfold depth
  rw [Complex.neg_im, Complex.log_im, div_eq_mul_inv, ← Complex.ofReal_inv,
    Complex.arg_mul_ofReal _ (inv_pos.mpr hX)]

theorem depth_real {X x : ℝ} (hX : 0 < X) : depth X ((X * exp (-x) : ℝ):ℂ) = x := by
  unfold depth
  rw [← Complex.ofReal_div, mul_div_cancel_left₀ _ hX.ne', ← Complex.ofReal_log (exp_pos _).le,
    log_exp, ← Complex.ofReal_neg, neg_neg]

theorem push_outer {X : ℝ} (hX : 0 < X) {R : ℂ} (h₀ : 0 ≤ R.re) (far : ‖R‖ = X)
    (out : R.re^2 ≤ R.im^2) : (push X R).re ≤ 0 := by
  have n : R.re^2 + R.im^2 = X^2 := by
    rw [← far, Complex.sq_norm, Complex.normSq_apply]
    ring
  have cube : (R^3).re = R.re^3 - 3*R.re*R.im^2 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
    ring
  have e : (push X R).re = R.re + (R.re^3 - 3*R.re*R.im^2)/X^2 := by
    unfold push
    rw [Complex.add_re, ← Complex.ofReal_pow, Complex.div_ofReal_re, cube]
  have s : R.re + (R.re^3 - 3*R.re*R.im^2)/X^2 = 2*R.re*(R.re^2-R.im^2)/X^2 := by
    have := hX.ne'
    rw [← n]
    have p : R.re^2 + R.im^2 ≠ 0 := by rw [n]; positivity
    field_simp
    ring
  rw [e, s]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr out)) (by positivity)

theorem push_le {X : ℝ} (hX : 0 < X) {R : ℂ} (h₀ : 0 ≤ R.re) (h : ‖R‖ ≤ X) :
    (push X R).re ≤ 2*R.re := by
  have cube : (R^3).re = R.re * (R.re^2 - 3*R.im^2) := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
    ring
  have sq : R.re^2 ≤ X^2 := pow_le_pow_left₀ h₀ ((Complex.re_le_norm R).trans h) 2
  have e : (push X R).re = R.re + R.re * (R.re^2 - 3*R.im^2)/X^2 := by
    unfold push
    rw [Complex.add_re, ← Complex.ofReal_pow, Complex.div_ofReal_re, cube]
  have c : R.re * (R.re^2 - 3*R.im^2)/X^2 ≤ R.re := by
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith only [sq,sq_nonneg R.im]) h₀
  rw [e]
  linarith only [c]

theorem arg_quarter {R : ℂ} (h : 0 < R.re) (mid : R.im^2 ≤ R.re^2) : |Complex.arg R| ≤ π/4 := by
  have hπ := Real.pi_pos
  have half := Complex.abs_arg_le_pi_div_two_iff.mpr h.le
  have re := Complex.norm_mul_cos_arg R
  have im := Complex.norm_mul_sin_arg R
  by_contra! big
  have c₂ : Real.cos (2*|Complex.arg R|) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith only [big]) (by linarith only [half,hπ])
  have e : Real.cos (2*|Complex.arg R|) =
      Real.cos (Complex.arg R)^2 - Real.sin (Complex.arg R)^2 := by
    rw [← abs_two, ← abs_mul, Real.cos_abs, Real.cos_two_mul, Real.sin_sq]
    ring
  rw [← re, ← im, mul_pow, mul_pow] at mid
  have r₂ : 0 < ‖R‖^2 := pow_pos (h.trans_le (Complex.re_le_norm R)) 2
  have := mul_neg_of_pos_of_neg r₂ (e ▸ c₂)
  linarith only [this,mid]

theorem cosh_parts (W : ℂ) : Complex.cosh W =
    ((Real.cosh W.re * Real.cos W.im : ℝ) : ℂ) +
      ((Real.sinh W.re * Real.sin W.im : ℝ) : ℂ) * Complex.I := by
  conv_lhs => rw [← Complex.re_add_im W]
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  push_cast
  ring

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}

namespace Family
variable (S : Family ν)

def Stable : Prop := ∃ r > 0, ∃ (K C : ℝ) (m : ℕ), 1 ≤ K ∧ 1 ≤ C ∧
  ∀ᶠ k in atTop, ∀ x : ℂ, -r < x.re → |x.im| < π/2 →
    C * log (2 + rung k * exp (-x.re)) ≤ rung k * exp (-x.re) * cos x.im →
      DifferentiableAt ℂ (S.F k) x ∧ ‖S.F k x‖ ≤ K * (1 + rung k * exp (-x.re))^m

variable {S}

theorem inner {r K C : ℝ} {m : ℕ} (hC : 1 ≤ C)
    (h : ∀ᶠ k in atTop, ∀ x : ℂ, -r < x.re → |x.im| < π/2 →
      C * log (2 + rung k * exp (-x.re)) ≤ rung k * exp (-x.re) * cos x.im →
        DifferentiableAt ℂ (S.F k) x ∧ ‖S.F k x‖ ≤ K * (1 + rung k * exp (-x.re))^m) (L : ℝ) :
    ∀ᶠ k in atTop, ∀ x : ℂ, -r < x.re → x.re ≤ L → |x.im| ≤ 3/4*(π/2) →
      DifferentiableAt ℂ (S.F k) x ∧ ‖S.F k x‖ ≤ K * (1 + rung k * exp (-x.re))^m := by
  have hπ := Real.pi_pos
  filter_upwards [h,(rung_limit.atTop_mul_const (exp_pos (-L))).eventually_ge_atTop
    (2+2*(4*C)*log (4*(4*C)))] with k h₁ h₂ x a b c
  refine h₁ x a (by linarith only [c,hπ]) ?_
  have big : 2+2*(4*C)*log (4*(4*C)) ≤ rung k * exp (-x.re) :=
    h₂.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [b])) (rung_pos k).le)
  have z := zone_real (by linarith only [hC] : 1 ≤ 4*C) big
  have q : 1/4 ≤ cos x.im := by
    have j := Real.one_sub_mul_le_cos (abs_nonneg x.im) (c.trans (by linarith only [hπ]))
    rw [Real.cos_abs] at j
    have u := mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 2/π)
    have e : 2/π*(3/4*(π/2)) = 3/4 := by have := Real.pi_ne_zero; field_simp
    linarith only [j,u,e]
  have p : 0 < rung k * exp (-x.re) := mul_pos (rung_pos k) (exp_pos _)
  have := mul_le_mul_of_nonneg_left q p.le
  linarith only [z,this]

theorem Stable.bounded (h : S.Stable) (B : ℝ) : S.Bounded B := by
  have hπ := Real.pi_pos
  obtain ⟨r,hr,K,C,m,hK,hC,h⟩ := h
  have r0 : 0 < min r (π/4) := lt_min hr (by positivity)
  let q := exp r
  have q1 : 1 ≤ q := Real.one_le_exp hr.le
  refine ⟨min r (π/4),r0,K*(2*q)^m,m,?_⟩
  filter_upwards [inner hC h (B+r)] with k hk c c₀ hc
  have near {z : ℂ} (hz : z ∈ ball (c:ℂ) (min r (π/4))) :
      -r < z.re ∧ z.re ≤ B+r ∧ |z.im| ≤ 3/4*(π/2) := by
    rw [mem_ball, dist_eq_norm] at hz
    have a := (Complex.abs_re_le_norm (z-c)).trans_lt hz
    have b := (Complex.abs_im_le_norm (z-c)).trans_lt hz
    rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at a
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at b
    have l₁ := min_le_left r (π/4)
    have l₂ := min_le_right r (π/4)
    exact ⟨by linarith only [a.1,l₁,c₀],by linarith only [a.2,l₁,hc],by linarith only [b,l₂,hπ]⟩
  refine ⟨fun z hz => ?_,fun z hz => ?_⟩
  · obtain ⟨x,y,i⟩ := near hz
    exact (hk z x y i).1.differentiableWithinAt
  · obtain ⟨x,y,i⟩ := near hz
    refine (hk z x y i).2.trans ?_
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
      (zero_le_one.trans hK)
    have e : exp (-z.re) ≤ q := exp_le_exp.mpr (by linarith only [x])
    have a := mul_le_mul_of_nonneg_left e (rung_pos k).le
    have b := mul_le_mul q1 (rung_one k) zero_le_one (zero_le_one.trans q1)
    linarith only [a,b]

variable [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] [T2Space G]

theorem ground {B : ℝ} (h : S.Bounded B) : ∃ t : ℕ, 3 ≤ t ∧ ∀ᶠ k in atTop, ∀ x ∈ Icc 0 B,
    |exp (remainder (S.A x) ν (S.φ x) (rung k)) - 1| ≤ 27 * ThermalBridge.fade t (rung k) := by
  obtain ⟨t,ht,pass⟩ := S.rigid h
  obtain ⟨k₁,near⟩ := settled (ν := ν) (G := G) ht
  refine ⟨t,ht,(eventually_ge_atTop k₁).mono fun k hk x hx => ?_⟩
  exact near k hk _ _ (pass x hx).1 (pass x hx).2

theorem Stable.anchor (h : S.Stable) : ∃ c > 0, ∀ᶠ k in atTop, ∀ y : ℝ, |y| ≤ π/4 →
    ‖S.F k ((π:ℂ) + (y:ℂ) * Complex.I)‖ ≤ exp (-c * rung k) := by
  have hπ := Real.pi_pos
  let w := π/2
  have w0 : 0 < w := by unfold w; positivity
  obtain ⟨t,ht,small⟩ := ground (h.bounded (4*w))
  obtain ⟨r,hr,K,C,m,hK,hC,h⟩ := h
  have bd := inner hC h (4*w)
  let κ := arsinh (3/4)
  let s₁ := arsinh (1/2)
  have κ0 : 0 < κ := arsinh_pos_iff.mpr (by norm_num)
  have sκ : s₁ < κ := arsinh_lt_arsinh.mpr (by norm_num)
  have s0 : 0 < s₁ := arsinh_pos_iff.mpr (by norm_num)
  let q := s₁/κ
  have q0 : 0 ≤ q := (div_pos s0 κ0).le
  have q1 : q < 1 := (div_lt_one κ0).mpr sκ
  have coshκ : Real.cosh κ = 5/4 := by
    unfold κ
    rw [cosh_arsinh, show (1:ℝ)+(3/4)^2 = (5/4)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have t0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  let γ := log (125/98) / (6*t)
  have γ0 : 0 < γ := div_pos (log_pos (by norm_num)) (by positivity)
  let c := (1-q)*γ/2
  have c0 : 0 < c := div_pos (mul_pos (sub_pos.mpr q1) γ0) two_pos

  have lim : Tendsto (fun k => 27 * (K*(1+(rung k:ℝ))^m) * exp (-(c*rung k))) atTop (𝓝 0) := by
    have run := (tendsto_atTop_add_const_left atTop 1 rung_limit).const_mul_atTop c0
    have base := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp run).const_mul
      (27*K*exp c/c^m)
    rw [mul_zero] at base
    refine base.congr fun k => ?_
    simp only [Function.comp_apply]
    have hc := pow_ne_zero m c0.ne'
    have ex : exp (-(c*(1+rung k))) * exp c = exp (-(c*rung k)) := by
      rw [← exp_add]
      congr 1
      ring
    rw [← ex, mul_pow]
    field_simp
  refine ⟨c,c0,?_⟩
  filter_upwards [small,bd,lim.eventually (ge_mem_nhds one_pos)] with k near bd absorb y hy
  let n : ℝ := rung k
  let M := K*(1+n)^m
  let ε := 27 * ThermalBridge.fade t (rung k)
  have n0 : 0 < n := rung_pos k
  have M1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (by linarith only [n0]))
  have fade : ThermalBridge.fade t (rung k) = exp (-(γ*n)) := by
    unfold ThermalBridge.fade γ
    congr 1
    ring

  have place (W : ℂ) (h₀ : 0 ≤ W.re) (h₁ : W.re ≤ κ) :
      0 < (((2*w:ℝ):ℂ) + w*Complex.cosh W).re ∧ (((2*w:ℝ):ℂ) + w*Complex.cosh W).re ≤ 4*w ∧
      |(((2*w:ℝ):ℂ) + w*Complex.cosh W).im| ≤ 3/4*(π/2) := by
    have n₁ : |(Complex.cosh W).re| ≤ 5/4 := by
      refine (Complex.abs_re_le_norm _).trans ((norm_cosh_le W).trans ?_)
      rw [← coshκ, Real.cosh_le_cosh, abs_of_nonneg h₀, abs_of_pos κ0]
      exact h₁
    have n₂ : |(Complex.cosh W).im| ≤ 3/4 := by
      have i : (Complex.cosh W).im = Real.sinh W.re * Real.sin W.im := by
        rw [cosh_parts, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]
        ring
      rw [i, abs_mul]
      have a : |Real.sinh W.re| ≤ 3/4 := by
        rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr h₀), ← Real.sinh_arsinh (3/4)]
        exact Real.sinh_le_sinh.mpr h₁
      exact (mul_le_mul a (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans_eq
        (mul_one _)
    have re : (((2*w:ℝ):ℂ) + w*Complex.cosh W).re = 2*w + w*(Complex.cosh W).re := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    have im : (((2*w:ℝ):ℂ) + w*Complex.cosh W).im = w*(Complex.cosh W).im := by
      rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add]
    obtain ⟨l,u⟩ := abs_le.mp n₁
    have l' := mul_le_mul_of_nonneg_left l w0.le
    have u' := mul_le_mul_of_nonneg_left u w0.le
    rw [re, im, abs_mul, abs_of_pos w0]
    refine ⟨by linarith only [l',w0],by linarith only [u',w0],?_⟩
    have := mul_le_mul_of_nonneg_left n₂ w0.le
    change w * |(Complex.cosh W).im| ≤ 3/4*w
    linarith only [this]
  have three (W : ℂ) (h₀ : 0 ≤ W.re) (h₁ : W.re ≤ κ) :=
    ellipse (f := S.F k) (c := 2*w) (ρ := w) (κ := κ) (ε := ε) (M := M) w0 κ0
      (fun W h₀ h₁ => by
        obtain ⟨a,b,i⟩ := place W h₀ h₁
        exact (bd _ (by linarith only [a,hr]) b i).1)
      (fun W h₀ h₁ => by
        obtain ⟨a,b,i⟩ := place W h₀ h₁
        refine (bd _ (by linarith only [a,hr]) b i).2.trans ?_
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
          (zero_le_one.trans hK)
        have e : exp (-(((2*w:ℝ):ℂ) + w*Complex.cosh W).re) ≤ 1 :=
          exp_le_one_iff.mpr (by linarith only [a])
        have := mul_le_mul_of_nonneg_left e n0.le
        change 1 + n * _ ≤ 1 + n
        linarith only [this])
      (fun x l u => by
        rw [S.value, Complex.norm_real, Real.norm_eq_abs]
        exact near x ⟨by linarith only [l,w0],by linarith only [u,w0]⟩) h₀ h₁

  let s := arsinh (|y|/w)
  have sn : 0 ≤ s := arsinh_nonneg_iff.mpr (by positivity)
  have ss : s ≤ s₁ := arsinh_le_arsinh.mpr (by
    rw [div_le_iff₀ w0]
    unfold w
    linarith only [hy])
  obtain ⟨θ,hθ,hs⟩ : ∃ θ : ℝ, cos θ = 0 ∧ |y| * sin θ = y := by
    rcases le_total 0 y with h|h
    · exact ⟨π/2,Real.cos_pi_div_two,by rw [Real.sin_pi_div_two, abs_of_nonneg h, mul_one]⟩
    · refine ⟨-(π/2),by rw [Real.cos_neg, Real.cos_pi_div_two],?_⟩
      rw [Real.sin_neg, Real.sin_pi_div_two, abs_of_nonpos h]
      ring
  have b := three (s + θ*Complex.I) (by simpa using sn) (by simpa using ss.trans sκ.le)
  have point : ((2*w:ℝ):ℂ) + w*Complex.cosh (s + θ*Complex.I) = (π:ℂ) + (y:ℂ) * Complex.I := by
    have re : ((s:ℂ) + θ*Complex.I).re = s := by simp
    have im : ((s:ℂ) + θ*Complex.I).im = θ := by simp
    rw [cosh_parts, re, im, hθ, mul_zero, Complex.ofReal_zero, zero_add, Real.sinh_arsinh,
      ← mul_assoc, ← Complex.ofReal_mul]
    have e₁ : w*(|y|/w*sin θ) = y := by
      have := w0.ne'
      field_simp
      exact hs
    have e₂ : 2*w = π := by unfold w; ring
    rw [e₁, e₂]
  rw [point, show ((s:ℂ) + θ*Complex.I).re = s by simp] at b
  refine b.trans ?_
  let p := s/κ
  have p0 : 0 ≤ p := div_nonneg sn κ0.le
  have pq : p ≤ q := (div_le_div_iff_of_pos_right κ0).mpr ss
  have F1 : ThermalBridge.fade t (rung k) ≤ 1 := by
    rw [fade]
    exact exp_le_one_iff.mpr (by have := mul_pos γ0 n0; linarith only [this])
  have f₁ : ε^(1-p) ≤ 27 * exp (-(2*c*n)) := by
    unfold ε
    rw [Real.mul_rpow (by norm_num) ThermalBridge.fade_pos.le]
    have a : (27:ℝ)^(1-p) ≤ 27 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 27)
        (show 1-p ≤ 1 by linarith only [p0])
      rwa [Real.rpow_one] at this
    have b : ThermalBridge.fade t (rung k)^(1-p) ≤ exp (-(2*c*n)) := by
      refine (Real.rpow_le_rpow_of_exponent_ge ThermalBridge.fade_pos F1
        (show 1-q ≤ 1-p by linarith only [pq])).trans_eq ?_
      rw [fade, ← Real.exp_mul]
      congr 1
      unfold c
      ring
    exact mul_le_mul a b (Real.rpow_nonneg ThermalBridge.fade_pos.le _) (by norm_num)
  have f₂ : M^p ≤ M := by
    have := Real.rpow_le_rpow_of_exponent_le M1 (show p ≤ 1 by linarith only [pq,q1])
    rwa [Real.rpow_one] at this
  have done := mul_le_mul_of_nonneg_right absorb (exp_pos (-(c*n))).le
  calc
    _ ≤ (27 * exp (-(2*c*n))) * M :=
      mul_le_mul f₁ f₂ (Real.rpow_nonneg (zero_le_one.trans M1) _) (by positivity)
    _ = 27 * M * exp (-(c*n)) * exp (-(c*n)) := by
      rw [show -(2*c*n) = -(c*n) + -(c*n) by ring, exp_add]
      ring
    _ ≤ 1 * exp (-(c*n)) := done
    _ = _ := by rw [one_mul, neg_mul]

theorem Stable.sector (h : S.Stable) : ∃ (K C c : ℝ) (m : ℕ), 1 ≤ K ∧ 1 ≤ C ∧ 0 < c ∧
    ∀ᶠ k in atTop, ∃ T : Sector K (2*C) c m, T.U = zone C (rung k) ∧
      ∀ R, T.F R = S.F k (π + depth (rung k) R) := by
  obtain ⟨c,c0,tiny⟩ := h.anchor
  obtain ⟨r,hr,K,C₀,m,hK,hC,h⟩ := h
  have hπ := Real.pi_pos
  have e1 : 1 ≤ exp π := Real.one_le_exp hπ.le
  have C1 : 1 ≤ C₀*exp π := one_le_mul_of_one_le_of_one_le hC e1
  refine ⟨K,C₀*exp π,c,m,hK,C1,c0,?_⟩
  filter_upwards [h,tiny] with k h tiny
  have X0 := rung_pos k
  have norm0 {R : ℂ} (h : 0 < R.re) : 0 < ‖R‖ := h.trans_le (Complex.re_le_norm R)
  let z (R : ℂ) : ℂ := π + depth (rung k) R
  have zre (R : ℂ) : (z R).re = π + log (rung k/‖R‖) := by
    change (_ + depth (rung k) R).re = _
    rw [Complex.add_re, Complex.ofReal_re, depth_re X0]
  have zim (R : ℂ) : (z R).im = -Complex.arg R := by
    change (_ + depth (rung k) R).im = _
    rw [Complex.add_im, Complex.ofReal_im, zero_add, depth_im X0]
  have size {R : ℂ} (h : 0 < R.re) : rung k * exp (-(z R).re) = exp (-π) * ‖R‖ := by
    have p := norm0 h
    rw [zre, neg_add, exp_add, exp_neg (log _), exp_log (div_pos X0 p)]
    field_simp
  have data {R : ℂ} (hc : R ∈ closure (zone (C₀*exp π) (rung k))) :
      DifferentiableAt ℂ (S.F k) (z R) ∧ ‖S.F k (z R)‖ ≤ K * (1+‖R‖)^m := by
    obtain ⟨a,b,r0⟩ := zone_closure C1 hc
    have p := norm0 r0
    have small : exp (-π) * ‖R‖ ≤ ‖R‖ :=
      mul_le_of_le_one_left p.le (exp_le_one_iff.mpr (by linarith only [hπ]))
    obtain ⟨d,u⟩ := h (z R)
      (by
        rw [zre]
        have := log_nonneg ((one_le_div p).mpr b)
        linarith only [this,hπ,hr])
      (by
        rw [zim, abs_neg]
        exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl r0))
      (by
        rw [size r0, zim, cos_neg, mul_assoc, Complex.norm_mul_cos_arg]
        have m := mul_le_mul_of_nonneg_left a (exp_pos (-π)).le
        have id : exp (-π) * (C₀*exp π*log (2+‖R‖)) = C₀*log (2+‖R‖) := by
          have : exp (-π)*exp π = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
          linear_combination C₀*log (2+‖R‖)*this
        rw [id] at m
        refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_)
          (zero_le_one.trans hC)) m
        linarith only [small])
    rw [size r0] at u
    refine ⟨d,u.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
      (zero_le_one.trans hK))⟩
    linarith only [small]
  have dF {R : ℂ} (h : R ∈ closure (zone (C₀*exp π) (rung k))) :
      DifferentiableAt ℂ (fun R => S.F k (z R)) R := by
    have slit : R/((rung k:ℝ):ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      rw [Complex.div_ofReal_re]
      exact div_pos (zone_closure C1 h).2.2 X0
    exact (data h).1.comp R ((((differentiableAt_id.div_const _).clog slit).neg).const_add _)
  refine ⟨{
    U := zone (C₀*exp π) (rung k)
    X := rung k
    pos := X0
    F := fun R => S.F k (z R)
    bounded := (isBounded_ball (x := (0:ℂ)) (r := rung k)).subset fun R h => by
      rw [mem_ball_zero_iff]
      exact h.2
    hol := ⟨fun R h => (dF (subset_closure h)).differentiableWithinAt,
      fun R h => (dF h).continuousAt.continuousWithinAt⟩
    right := fun R h => (zone_closure C1 (frontier_subset_closure h)).2.2.le
    poly := fun R h => (data (frontier_subset_closure h)).2
    edge := fun R h => ?_ },rfl,fun _ => rfl⟩
  obtain ⟨_,b,r0⟩ := zone_closure C1 (frontier_subset_closure h)
  have l0 : 0 ≤ 2*(C₀*exp π) * log (2+‖R‖) := by
    have := log_nonneg (show 1 ≤ 2+‖R‖ by have := norm_nonneg R; linarith only [this])
    have := zero_le_one.trans C1
    positivity
  rcases zone_frontier h with low|far
  · left
    have := push_le X0 r0.le b
    linarith only [this,low]
  · have far := le_antisymm b far
    rcases le_total (R.re^2) (R.im^2) with out|mid
    · left
      exact (push_outer X0 r0.le far out).trans l0
    · right
      refine ⟨far,?_⟩
      have e : z R = (π:ℂ) + ((-Complex.arg R : ℝ):ℂ) * Complex.I := by
        refine Complex.ext ?_ ?_
        · rw [zre, far, div_self X0.ne', log_one]
          simp
        · rw [zim]
          simp
      rw [e]
      exact tiny _ (by rw [abs_neg]; exact arg_quarter r0 mid)

theorem Stable.rate (h : S.Stable) : ∃ R₀ > 0, ∀ᶠ k in atTop, ∀ x : ℝ, 0 ≤ x →
    R₀ * exp x ≤ rung k → Test (table (S.A x) ν) (rung k) := by
  have hπ := Real.pi_pos
  obtain ⟨t,ht,near⟩ := ground (h.bounded π)
  obtain ⟨K,C,c,m,hK,C1,c0,sec⟩ := h.sector
  obtain ⟨R₁,_,far⟩ := sector_small (C := 2*C) (m := m) hK c0 (by norm_num : (0:ℝ) < 1/200000)
  have thin := ((ThermalBridge.fade_limit ht).comp rung_nat).const_mul 27
  rw [mul_zero] at thin
  let R₂ := 2+2*C*log (4*C)
  have two : 2 ≤ R₂ := by
    have := mul_nonneg (zero_le_one.trans C1) (log_nonneg (show 1 ≤ 4*C by linarith only [C1]))
    unfold R₂
    linarith only [this]
  have small : ∀ᶠ k in atTop, ∀ x : ℝ, 0 ≤ x → max R₁ R₂ * exp x ≤ rung k →
      |exp (remainder (S.A x) ν (S.φ x) (rung k)) - 1| ≤ 1/200000 := by
    filter_upwards [near,sec,thin.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/200000))]
      with k near sec low x hx big
    rcases le_or_gt x π with le|gt
    · exact (near x ⟨hx,le⟩).trans low
    obtain ⟨T,hU,hF⟩ := sec
    have X0 := rung_pos k
    let R := (rung k:ℝ) * exp (-(x-π))
    have large : max R₁ R₂ ≤ R := by
      have e : exp (-(x-π)) = exp π * exp (-x) := by
        rw [← exp_add]
        congr 1
        ring
      have m := mul_le_mul_of_nonneg_right big (exp_pos (-x)).le
      rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at m
      have one := mul_le_mul_of_nonneg_right (Real.one_le_exp hπ.le)
        (mul_pos X0 (exp_pos (-x))).le
      change _ ≤ rung k * exp (-(x-π))
      rw [e]
      linarith only [m,one]
    have n : ‖(R:ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have mem : (R:ℂ) ∈ T.U := by
      rw [hU]
      refine ⟨?_,?_⟩
      · rw [n, Complex.ofReal_re]
        exact zone_real C1 ((le_max_right _ _).trans large)
      · rw [n]
        exact mul_lt_of_lt_one_right X0 (exp_lt_one_iff.mpr (by linarith only [gt]))
    have s := far T R ((le_max_left _ _).trans large) mem
    rw [hF] at s
    have e : (π:ℂ) + depth (rung k) (R:ℂ) = (x:ℂ) := by
      change _ + depth (rung k) (((rung k:ℝ) * exp (-(x-π)) : ℝ):ℂ) = _
      rw [depth_real X0, ← Complex.ofReal_add, add_sub_cancel]
    rwa [e, S.value, Complex.norm_real, Real.norm_eq_abs] at s
  refine ⟨max R₁ R₂,lt_of_lt_of_le (by linarith only [two]) (le_max_right _ _),?_⟩
  filter_upwards [small,(tendsto_add_atTop_nat 1).eventually small] with k s₁ s₂ x hx big
  have next : rung (k+1) = 3*rung k := by unfold rung; ring
  have a := small_log (s₁ x hx big)
  have b := small_log (s₂ x hx (big.trans (by
    rw [next]
    push_cast
    linarith only [rung_pos k])))
  rw [next] at b
  exact test_of_remainder _ (rung_ge k) (S.φ x) (le_of_abs_le a)
    (by linarith only [neg_le_of_abs_le b])

def cutoff (S : Family ν) {R ℓ : ℝ} (hR : 0 < R) (hℓ : 0 < ℓ) (k₀ : ℕ)
    (test : ∀ k, Test (table (S.A (log (rung (k+k₀)/R))) ν) (rung (k+k₀)))
    (n : ℕ → ℕ) (hn : ∀ k, 3*rung (k+k₀) ≤ n k) (k : ℕ) : Cutoff ν where
  A := S.A (log (rung (k+k₀)/R))
  t := rung (k+k₀)
  n := n k
  a := ℓ*R/rung (k+k₀)
  ha := div_pos (mul_pos hℓ hR) (rung_pos _)
  ht := rung_ge _
  hn := hn k
  test := test k

theorem Stable.tests (h : S.Stable) : ∃ R₀ > 0, ∀ R, R₀ ≤ R → ∃ k₀, ∀ k,
    Test (table (S.A (log (rung (k+k₀)/R))) ν) (rung (k+k₀)) := by
  obtain ⟨R₀,h₀,h⟩ := h.rate
  refine ⟨R₀,h₀,fun R hR => ?_⟩
  have R0 : 0 < R := h₀.trans_le hR
  obtain ⟨k₀,hk⟩ := (h.and (rung_limit.eventually_ge_atTop R)).exists_forall_of_atTop
  refine ⟨k₀,fun k => ?_⟩
  obtain ⟨go,big⟩ := hk (k+k₀) (Nat.le_add_left _ _)
  refine go _ (log_nonneg ((one_le_div R0).mpr big)) ?_
  rw [exp_log (div_pos (rung_pos _) R0)]
  have q : R₀/R ≤ 1 := (div_le_one R0).mpr hR
  have := mul_le_mul_of_nonneg_right q (rung_pos (k+k₀)).le
  rw [one_mul] at this
  refine (le_of_eq ?_).trans this
  ring

end Family

section Linear
variable [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] [T2Space G]
open Family

theorem strip_rate (A D : Action G) {w r a K C : ℝ} {m : ℕ} {f : ℂ → ℂ} {φ : ℝ → ℝ} (hw : 0 < w)
    (hr : 0 < r) (ha : 0 < a) (hK : 1 ≤ K) (hC : 1 ≤ C)
    (hol : DifferentiableOn ℂ f {b | -r < b.re ∧ |b.im| < w}) (real : ∀ x : ℝ, f x = φ x)
    (start : ∀ x, 0 ≤ x → x ≤ a → Tendsto (remainder (A.along D x) ν (φ x)) atTop (𝓝 0))
    (upper : ∀ᶠ k in atTop, ∀ b : ℂ, -r < b.re → |b.im| < w →
      C * log (2 + rung k * exp (-(π*b.re/(2*w)))) ≤
        rung k * exp (-(π*b.re/(2*w))) * cos (π*b.im/(2*w)) →
      ‖partition A D ν (rung k) b * Complex.exp (-(f b * (rung k:ℂ)^4)) - 1‖ ≤
        K * (1 + rung k * exp (-(π*b.re/(2*w))))^m) :
    ∃ R₀ > 0, ∀ᶠ k in atTop, ∀ b : ℝ, 0 ≤ b → R₀ * exp (π*b/(2*w)) ≤ rung k →
      Test (table (A.along D b) ν) (rung k) := by
  have hπ := Real.pi_pos
  obtain ⟨t,ht,b₀,hb,near⟩ := linear_start (ν := ν) A D ha start
  let β := 2*w/π
  have β0 : 0 < β := by positivity
  have unit (y : ℝ) : π*(β*y)/(2*w) = y := by
    unfold β
    have := hπ.ne'
    have := hw.ne'
    field_simp
  let S : Family ν := running A D (fun x => f (β*x)) (fun x => β*x) (fun x => φ (β*x))
    (fun x => β*x) (fun x => by push_cast; rfl) (fun x => by rw [← Complex.ofReal_mul, real]) ht
    (div_pos hb β0) (fun x x₀ hx => near (β*x) (by positivity) (by
      rw [le_div_iff₀ β0] at hx
      linarith only [hx]))
  have stable : S.Stable := by
    refine ⟨r/β,div_pos hr β0,K,C,m,hK,hC,upper.mono fun k h x x₀ x₁ x₂ => ?_⟩
    have re : ((β:ℂ)*x).re = β*x.re := Complex.re_ofReal_mul _ _
    have im : ((β:ℂ)*x).im = β*x.im := Complex.im_ofReal_mul _ _
    have a₀ : -r < β*x.re := by
      have := mul_lt_mul_of_pos_left x₀ β0
      have e : β*(-(r/β)) = -r := by field_simp
      rwa [e] at this
    have a₁ : |β*x.im| < w := by
      rw [abs_mul, abs_of_pos β0]
      have := mul_lt_mul_of_pos_left x₁ β0
      have e : β*(π/2) = w := by unfold β; field_simp
      rwa [e] at this
    have u := h (β*x) (by rwa [re]) (by rwa [im]) (by rwa [re, im, unit, unit])
    rw [re, unit] at u
    refine ⟨?_,u⟩
    have open_ : IsOpen {b : ℂ | -r < b.re ∧ |b.im| < w} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_im.abs continuous_const)
    have df : DifferentiableAt ℂ f (β*x) :=
      hol.differentiableAt (open_.mem_nhds ⟨by rwa [re],by rwa [im]⟩)
    have lin : DifferentiableAt ℂ (fun x : ℂ => (β:ℂ)*x) x := differentiableAt_id.const_mul _
    have dp : DifferentiableAt ℂ (fun x : ℂ => partition A D ν (rung k) (β*x)) x :=
      (partition_entire (ν := ν) A D (rung k) (β*x)).comp x lin
    have de : DifferentiableAt ℂ (fun x : ℂ => f (β*x)) x := df.comp x lin
    exact (dp.mul ((de.mul_const _).neg.cexp)).sub_const _
  obtain ⟨R₀,h₀,h⟩ := stable.rate
  refine ⟨R₀,h₀,h.mono fun k go b hb big => ?_⟩
  have e : β*(π*b/(2*w)) = b := by unfold β; field_simp
  have g := go (π*b/(2*w)) (by positivity) big
  change Test (table (A.along D (β*(π*b/(2*w)))) ν) (rung k) at g
  rwa [e] at g

end Linear
end YMMassGap.Torus
