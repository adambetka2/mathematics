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

variable [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] [T2Space G]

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

end Family

section Linear
variable [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] [T2Space G]
open Family

end Linear
end YMMassGap.Torus
