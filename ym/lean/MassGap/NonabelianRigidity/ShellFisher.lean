module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Filter Topology

namespace YMMassGap.NonabelianRigidity.ShellFisher

lemma cosh_ge_half_exp (u : ℝ) : Real.exp u / 2 ≤ Real.cosh u := by
  rw [Real.cosh_eq]
  have : 0 < Real.exp (-u) := Real.exp_pos (-u)
  linarith

lemma cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
  have h2 : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.mpr (neg_le_abs x)
  linarith

lemma exp_ge_sq_div_four {u : ℝ} (hu : 0 ≤ u) : u ^ 2 / 4 ≤ Real.exp u := by
  have h1 : 1 + u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
  have h2 : u / 2 ≤ Real.exp (u / 2) := by linarith
  have hsq : (u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h2 2
  have hexp : (Real.exp (u / 2)) ^ 2 = Real.exp u := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp] at hsq
  linarith

lemma one_le_cosh' (x : ℝ) : (1 : ℝ) ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  have h1 : 0 < Real.exp x := Real.exp_pos x
  have h2 : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  rw [h2]
  have hsq : 0 ≤ (Real.exp x - 1) ^ 2 := sq_nonneg _
  have hmul : 2 * Real.exp x ≤ Real.exp x * Real.exp x + 1 := by nlinarith
  have hdiv : 2 ≤ Real.exp x + (Real.exp x)⁻¹ := by
    apply le_of_mul_le_mul_right _ h1
    field_simp [h1.ne']
    linarith
  linarith

lemma cosh_le_cosh_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
  have hea : 1 ≤ Real.exp a := Real.one_le_exp ha
  have heb : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have ha0 : 0 < Real.exp a := Real.exp_pos a
  have hb0 : 0 < Real.exp b := Real.exp_pos b
  have hdiff : (Real.exp b + (Real.exp b)⁻¹) - (Real.exp a + (Real.exp a)⁻¹) =
      (Real.exp b - Real.exp a) * (Real.exp a * Real.exp b - 1) / (Real.exp a * Real.exp b) := by
    field_simp [ha0.ne', hb0.ne']; ring
  have hnn : 0 ≤ (Real.exp b - Real.exp a) * (Real.exp a * Real.exp b - 1) /
      (Real.exp a * Real.exp b) := by
    have h1 : 0 ≤ Real.exp b - Real.exp a := by linarith
    have h2 : 0 ≤ Real.exp a * Real.exp b - 1 := by nlinarith
    have h3 : 0 < Real.exp a * Real.exp b := mul_pos ha0 hb0
    exact div_nonneg (mul_nonneg h1 h2) h3.le
  linarith

lemma cosh_lt_cosh_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Real.cosh a < Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
  have hea : 1 ≤ Real.exp a := Real.one_le_exp ha
  have heb : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  have ha0 : 0 < Real.exp a := Real.exp_pos a
  have hb0 : 0 < Real.exp b := Real.exp_pos b
  have hdiff : (Real.exp b + (Real.exp b)⁻¹) - (Real.exp a + (Real.exp a)⁻¹) =
      (Real.exp b - Real.exp a) * (Real.exp a * Real.exp b - 1) / (Real.exp a * Real.exp b) := by
    field_simp [ha0.ne', hb0.ne']; ring
  have hpos : 0 < (Real.exp b - Real.exp a) * (Real.exp a * Real.exp b - 1) /
      (Real.exp a * Real.exp b) := by
    have h1 : 0 < Real.exp b - Real.exp a := by linarith
    have h2 : 0 < Real.exp a * Real.exp b - 1 := by nlinarith
    have h3 : 0 < Real.exp a * Real.exp b := mul_pos ha0 hb0
    exact div_pos (mul_pos h1 h2) h3
  linarith

lemma hasDerivAt_cosh' (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have hfun : Real.cosh = fun t => (Real.exp t + Real.exp (-t)) / 2 := by
    funext t; exact Real.cosh_eq t
  rw [hfun, Real.sinh_eq]
  have h1 := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (hasDerivAt_id x).neg.exp
  convert (h1.add h2).div_const 2 using 1
  ring

lemma hasDerivAt_sinh' (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have hfun : Real.sinh = fun t => (Real.exp t - Real.exp (-t)) / 2 := by
    funext t; exact Real.sinh_eq t
  rw [hfun, Real.cosh_eq]
  have h1 := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (hasDerivAt_id x).neg.exp
  convert (h1.sub h2).div_const 2 using 1
  ring

lemma two_cosh_mul_cosh (a b : ℝ) :
    2 * (Real.cosh a * Real.cosh b) = Real.cosh (a + b) + Real.cosh (a - b) := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.cosh_eq, Real.cosh_eq,
    Real.exp_add, Real.exp_sub, Real.exp_neg, Real.exp_neg]
  have ha : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
  have hb : Real.exp b ≠ 0 := (Real.exp_pos b).ne'
  have hab : Real.exp (-(a + b)) = (Real.exp a)⁻¹ * (Real.exp b)⁻¹ := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
  have hsub : Real.exp (-(a - b)) = (Real.exp a)⁻¹ * Real.exp b := by
    rw [neg_sub, Real.exp_sub, div_eq_mul_inv, mul_comm]
  rw [hab, hsub]
  field_simp [ha, hb]
  ring

lemma two_sinh_mul_sinh (a b : ℝ) :
    2 * (Real.sinh a * Real.sinh b) = Real.cosh (a + b) - Real.cosh (a - b) := by
  rw [Real.sinh_eq, Real.sinh_eq, Real.cosh_eq, Real.cosh_eq,
    Real.exp_add, Real.exp_sub, Real.exp_neg, Real.exp_neg]
  have ha : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
  have hb : Real.exp b ≠ 0 := (Real.exp_pos b).ne'
  have hab : Real.exp (-(a + b)) = (Real.exp a)⁻¹ * (Real.exp b)⁻¹ := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
  have hsub : Real.exp (-(a - b)) = (Real.exp a)⁻¹ * Real.exp b := by
    rw [neg_sub, Real.exp_sub, div_eq_mul_inv, mul_comm]
  rw [hab, hsub]
  field_simp [ha, hb]
  ring

lemma exp_neg_cosh_dom {z z₀ c u : ℝ} (hz₀ : 0 < z₀) (hz : z₀ ≤ z) (hu : 0 ≤ u) :
    Real.exp (-z * Real.cosh u) * Real.exp (c * u) ≤
      Real.exp (2 * (c + 1) ^ 2 / z₀) * Real.exp (-u) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hc1 : Real.exp u / 2 ≤ Real.cosh u := cosh_ge_half_exp u
  have hc2 : u ^ 2 / 4 ≤ Real.exp u := exp_ge_sq_div_four hu
  have hc3 : u ^ 2 / 8 ≤ Real.cosh u := by linarith
  have hz_pos : 0 < z := lt_of_lt_of_le hz₀ hz
  have h1 : -z * Real.cosh u ≤ -z₀ * (u ^ 2 / 8) := by
    nlinarith [Real.cosh_pos u]
  have hsq : 0 ≤ z₀ / 8 * (u - 4 * (c + 1) / z₀) ^ 2 := by positivity
  have hquad : -z₀ * (u ^ 2 / 8) + (c + 1) * u ≤ 2 * (c + 1) ^ 2 / z₀ := by
    have heq : 2 * (c + 1) ^ 2 / z₀ - (-z₀ * (u ^ 2 / 8) + (c + 1) * u) =
        z₀ / 8 * (u - 4 * (c + 1) / z₀) ^ 2 := by
      field_simp [hz₀.ne']
      ring
    linarith
  linarith

def besselK (ν z : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh u) * Real.cosh (ν * u)

lemma besselK_integrand_le {ν z z₀ u : ℝ} (hz₀ : 0 < z₀) (hz : z₀ ≤ z) (hu : 0 ≤ u) :
    ‖Real.exp (-z * Real.cosh u) * Real.cosh (ν * u)‖ ≤
      Real.exp (2 * (|ν| + 1) ^ 2 / z₀) * Real.exp (-u) := by
  have hnn : 0 ≤ Real.exp (-z * Real.cosh u) * Real.cosh (ν * u) :=
    mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
  rw [Real.norm_of_nonneg hnn]
  calc Real.exp (-z * Real.cosh u) * Real.cosh (ν * u)
      ≤ Real.exp (-z * Real.cosh u) * Real.exp (|ν| * u) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        have habs : |ν * u| = |ν| * u := by rw [abs_mul, abs_of_nonneg hu]
        rw [← habs]; exact cosh_le_exp_abs _
    _ ≤ Real.exp (2 * (|ν| + 1) ^ 2 / z₀) * Real.exp (-u) :=
        exp_neg_cosh_dom hz₀ hz hu

lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

lemma integrableOn_exp_neg_Ioi :
    IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi (0 : ℝ)) volume := by
  have h1 : Continuous (fun u : ℝ => Real.exp (-u)) := by fun_prop
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (I := (1 : ℝ)) (a := (0 : ℝ)) (l := atTop)
    (fun b => (h1.continuousOn).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) tendsto_id ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with b _hb
  have hnn : ∀ u, ‖Real.exp (-u)‖ = Real.exp (-u) := fun u => Real.norm_of_nonneg (Real.exp_pos _).le
  simp_rw [id_eq, hnn]
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) b, HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-u)) u := by
    intro u _
    have h0 : HasDerivAt (fun t : ℝ => -t) (-1) u := (hasDerivAt_id u).neg
    have h := (h0.exp).neg
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h1.intervalIntegrable 0 b)]
  have hexp : 0 < Real.exp (-b) := Real.exp_pos (-b)
  simp only [neg_zero, Real.exp_zero]
  linarith

lemma integrableOn_besselK (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun u : ℝ => Real.exp (-z * Real.cosh u) * Real.cosh (ν * u))
      (Set.Ioi (0 : ℝ)) volume := by
  have hdom : IntegrableOn (fun u : ℝ => Real.exp (2 * (|ν| + 1) ^ 2 / z) * Real.exp (-u))
      (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_exp_neg_Ioi.const_mul _
  refine hdom.mono' ?_ ?_
  · have hcont : Continuous (fun u : ℝ => Real.exp (-z * Real.cosh u) * Real.cosh (ν * u)) := by
      fun_prop
    exact hcont.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact besselK_integrand_le hz le_rfl (le_of_lt hu)

lemma besselK_pos (ν : ℝ) {z : ℝ} (hz : 0 < z) : 0 < besselK ν z := by
  unfold besselK
  have hint := integrableOn_besselK ν hz
  have hcont : Continuous (fun u : ℝ => Real.exp (-z * Real.cosh u) * Real.cosh (ν * u)) := by
    fun_prop
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun u hu => hu.1
  have hpos_on : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      Real.exp (-z * Real.cosh 1) ≤ Real.exp (-z * Real.cosh u) * Real.cosh (ν * u) := by
    intro u hu
    have hc_le : Real.cosh u ≤ Real.cosh 1 := cosh_le_cosh_of_nonneg hu.1.le hu.2.le
    have he : Real.exp (-z * Real.cosh 1) ≤ Real.exp (-z * Real.cosh u) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h1 : (1 : ℝ) ≤ Real.cosh (ν * u) := one_le_cosh' _
    nlinarith [Real.exp_pos (-z * Real.cosh u)]
  have hge_Ioo :
      ∫ u in Set.Ioo (0 : ℝ) 1, Real.exp (-z * Real.cosh 1) ≤
      ∫ u in Set.Ioo (0 : ℝ) 1, Real.exp (-z * Real.cosh u) * Real.cosh (ν * u) := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
      measurableSet_Ioo hpos_on
  have hle_Ioi :
      ∫ u in Set.Ioo (0 : ℝ) 1, Real.exp (-z * Real.cosh u) * Real.cosh (ν * u) ≤
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh u) * Real.cosh (ν * u) := by
    refine setIntegral_mono_set hint ?_ (Eventually.of_forall hsub)
    filter_upwards with u
    exact mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
  have hconst : ∫ _u in Set.Ioo (0 : ℝ) 1, Real.exp (-z * Real.cosh 1) =
      Real.exp (-z * Real.cosh 1) := by
    simp
  have hexp_pos : 0 < Real.exp (-z * Real.cosh 1) := Real.exp_pos _
  linarith

theorem besselK_exp_decay (ν : ℝ) {z : ℝ} (hz : 1 ≤ z) :
    besselK ν z ≤ Real.exp (-(z - 1)) * besselK ν 1 := by
  unfold besselK
  rw [← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_besselK ν (by linarith))
    ((integrableOn_besselK ν one_pos).const_mul _) measurableSet_Ioi fun u _ => ?_
  rw [← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.cosh_pos _).le
  apply Real.exp_le_exp.mpr
  have hc : 1 ≤ Real.cosh u := one_le_cosh' u
  nlinarith

theorem hasDerivAt_besselK (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (besselK ν) (-(besselK (ν + 1) z + besselK (ν - 1) z) / 2) z := by
  set F : ℝ → ℝ → ℝ := fun s u => Real.exp (-s * Real.cosh u) * Real.cosh (ν * u)
  set F' : ℝ → ℝ → ℝ := fun s u => -(Real.exp (-s * Real.cosh u) * Real.cosh (ν * u) * Real.cosh u)
  set bound : ℝ → ℝ := fun u => Real.exp (2 * (|ν| + 2) ^ 2 / (z / 2)) * Real.exp (-u)
  have hball : Metric.ball z (z / 2) ∈ nhds z := Metric.ball_mem_nhds z (by linarith)
  have hF_meas : ∀ᶠ s in nhds z, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi 0)) := by
    refine Eventually.of_forall fun s => ?_
    exact (show Continuous (F s) by unfold F; fun_prop).aestronglyMeasurable
  have hF_int : Integrable (F z) (volume.restrict (Set.Ioi 0)) := integrableOn_besselK ν hz
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Set.Ioi 0)) :=
    (show Continuous (F' z) by unfold F'; fun_prop).aestronglyMeasurable
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) :=
    integrableOn_exp_neg_Ioi.const_mul _
  have hbound : ∀ᵐ u ∂(volume.restrict (Set.Ioi 0)),
      ∀ s ∈ Metric.ball z (z / 2), ‖F' s u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hs
    have hu_nn : 0 ≤ u := le_of_lt hu
    have hs_ge : z / 2 ≤ s := by
      have hdist : |s - z| < z / 2 := by simpa [Real.dist_eq] using hs
      linarith [(abs_lt.mp hdist).1]
    have hnn : 0 ≤ Real.exp (-s * Real.cosh u) * Real.cosh (ν * u) * Real.cosh u := by
      have h1 := (Real.exp_pos (-s * Real.cosh u)).le
      have h2 := (Real.cosh_pos (ν * u)).le
      have h3 := (Real.cosh_pos u).le
      positivity
    simp only [F', bound, norm_neg, Real.norm_of_nonneg hnn]
    calc Real.exp (-s * Real.cosh u) * Real.cosh (ν * u) * Real.cosh u
        ≤ Real.exp (-s * Real.cosh u) * Real.exp ((|ν| + 1) * u) := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          have h1 : Real.cosh (ν * u) ≤ Real.exp (|ν| * u) := by
            have : |ν * u| = |ν| * u := by rw [abs_mul, abs_of_nonneg hu_nn]
            rw [← this]; exact cosh_le_exp_abs _
          have h2 : Real.cosh u ≤ Real.exp u := by
            simpa [abs_of_nonneg hu_nn] using cosh_le_exp_abs u
          calc Real.cosh (ν * u) * Real.cosh u
              ≤ Real.exp (|ν| * u) * Real.exp u :=
                mul_le_mul h1 h2 (Real.cosh_pos _).le (Real.exp_pos _).le
            _ = Real.exp ((|ν| + 1) * u) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (2 * ((|ν| + 1) + 1) ^ 2 / (z / 2)) * Real.exp (-u) :=
          exp_neg_cosh_dom (by linarith) hs_ge hu_nn
      _ = Real.exp (2 * (|ν| + 2) ^ 2 / (z / 2)) * Real.exp (-u) := by ring_nf
  have hderiv : ∀ᵐ u ∂(volume.restrict (Set.Ioi 0)),
      ∀ s ∈ Metric.ball z (z / 2), HasDerivAt (fun x => F x u) (F' s u) s := by
    filter_upwards with u s _
    unfold F F'
    have h1 : HasDerivAt (fun x => -x * Real.cosh u) (-Real.cosh u) s := by
      simpa using ((hasDerivAt_id s).neg).mul_const (Real.cosh u)
    convert (h1.exp).mul_const (Real.cosh (ν * u)) using 1
    ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int hF'_meas
    hbound hbound_int hderiv).2
  have heq : ∫ u in Set.Ioi (0 : ℝ), F' z u = -(besselK (ν + 1) z + besselK (ν - 1) z) / 2 := by
    have hpt : ∀ u : ℝ,
        F' z u = -(1 / 2 : ℝ) *
          (Real.exp (-z * Real.cosh u) * Real.cosh ((ν + 1) * u) +
           Real.exp (-z * Real.cosh u) * Real.cosh ((ν - 1) * u)) := by
      intro u
      unfold F'
      have h2 := two_cosh_mul_cosh (ν * u) u
      have hadd : ν * u + u = (ν + 1) * u := by ring
      have hsub : ν * u - u = (ν - 1) * u := by ring
      rw [hadd, hsub] at h2
      linarith [congrArg (fun x => Real.exp (-z * Real.cosh u) * x) h2]
    simp_rw [hpt]
    rw [integral_const_mul, integral_add (integrableOn_besselK (ν + 1) hz)
      (integrableOn_besselK (ν - 1) hz)]
    unfold besselK
    ring
  rw [heq] at hmain
  exact hmain

theorem besselK_recurrence (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    z * (besselK (ν + 1) z - besselK (ν - 1) z) = 2 * ν * besselK ν z := by
  let g : ℝ → ℝ := fun u => Real.sinh (ν * u) * Real.exp (-z * Real.cosh u)
  let g' : ℝ → ℝ := fun u =>
    ν * (Real.exp (-z * Real.cosh u) * Real.cosh (ν * u)) -
    (z / 2) * (Real.exp (-z * Real.cosh u) * Real.cosh ((ν + 1) * u) -
               Real.exp (-z * Real.cosh u) * Real.cosh ((ν - 1) * u))
  have hg_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' u) u := by
    intro u _
    unfold g g'
    have h1 : HasDerivAt (fun t => Real.sinh (ν * t)) (Real.cosh (ν * u) * ν) u := by
      have hm : HasDerivAt (fun t => ν * t) ν u := by simpa using (hasDerivAt_id u).const_mul ν
      simpa [Function.comp_def] using (hasDerivAt_sinh' (ν * u)).comp u hm
    have h2 : HasDerivAt (fun t => Real.exp (-z * Real.cosh t))
        (Real.exp (-z * Real.cosh u) * (-z * Real.sinh u)) u := by
      have hc : HasDerivAt (fun t => -z * Real.cosh t) (-z * Real.sinh u) u :=
        (hasDerivAt_cosh' u).const_mul (-z)
      exact hc.exp
    convert h1.mul h2 using 1
    have hsh := two_sinh_mul_sinh (ν * u) u
    have hadd : ν * u + u = (ν + 1) * u := by ring
    have hsub : ν * u - u = (ν - 1) * u := by ring
    rw [hadd, hsub] at hsh
    linarith [congrArg (fun x => z * Real.exp (-z * Real.cosh u) * x) hsh]
  have hg'_int : IntegrableOn g' (Set.Ioi (0 : ℝ)) volume := by
    unfold g'
    exact ((integrableOn_besselK ν hz).const_mul ν).sub
      (((integrableOn_besselK (ν + 1) hz).sub (integrableOn_besselK (ν - 1) hz)).const_mul (z / 2))
  have hg_tendsto : Tendsto g atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by
      have h0 : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using h0.const_mul (Real.exp (2 * (|ν| + 1) ^ 2 / z)))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    simp only [g, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hsh_le : ‖Real.sinh (ν * u)‖ ≤ Real.exp (|ν| * u) := by
      rw [Real.norm_eq_abs, Real.sinh_eq]
      have h1 : Real.exp (ν * u) ≤ Real.exp (|ν| * u) := by
        apply Real.exp_le_exp.mpr
        have : ν * u ≤ |ν * u| := le_abs_self _
        rwa [abs_mul, abs_of_nonneg hu] at this
      have h2 : Real.exp (-(ν * u)) ≤ Real.exp (|ν| * u) := by
        apply Real.exp_le_exp.mpr
        have : -(ν * u) ≤ |ν * u| := neg_le_abs _
        rwa [abs_mul, abs_of_nonneg hu] at this
      have h3 : 0 < Real.exp (ν * u) := Real.exp_pos _
      have h4 : 0 < Real.exp (-(ν * u)) := Real.exp_pos _
      rw [abs_le]; constructor <;> linarith
    calc ‖Real.sinh (ν * u)‖ * Real.exp (-z * Real.cosh u)
        ≤ Real.exp (|ν| * u) * Real.exp (-z * Real.cosh u) :=
          mul_le_mul_of_nonneg_right hsh_le (Real.exp_pos _).le
      _ = Real.exp (-z * Real.cosh u) * Real.exp (|ν| * u) := mul_comm _ _
      _ ≤ Real.exp (2 * (|ν| + 1) ^ 2 / z) * Real.exp (-u) := exp_neg_cosh_dom hz le_rfl hu
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hg_deriv hg'_int hg_tendsto
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hftc
  have hsplit : ∫ u in Set.Ioi (0 : ℝ), g' u =
      ν * besselK ν z - (z / 2) * (besselK (ν + 1) z - besselK (ν - 1) z) := by
    have hA : IntegrableOn (fun u => ν * (Real.exp (-z * Real.cosh u) * Real.cosh (ν * u)))
        (Set.Ioi 0) volume := (integrableOn_besselK ν hz).const_mul ν
    have hB1 : IntegrableOn (fun u => Real.exp (-z * Real.cosh u) * Real.cosh ((ν + 1) * u))
        (Set.Ioi 0) volume := integrableOn_besselK (ν + 1) hz
    have hB2 : IntegrableOn (fun u => Real.exp (-z * Real.cosh u) * Real.cosh ((ν - 1) * u))
        (Set.Ioi 0) volume := integrableOn_besselK (ν - 1) hz
    have hB : IntegrableOn (fun u => (z / 2) *
        (Real.exp (-z * Real.cosh u) * Real.cosh ((ν + 1) * u) -
         Real.exp (-z * Real.cosh u) * Real.cosh ((ν - 1) * u)))
        (Set.Ioi 0) volume := (hB1.sub hB2).const_mul (z / 2)
    unfold g' besselK
    rw [integral_sub hA hB, integral_const_mul, integral_const_mul, integral_sub hB1 hB2]
  linarith

theorem chebyshev_strict_anti_Ioi {w f g : ℝ → ℝ}
    (hw_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < w u)
    (hf_mono : StrictMonoOn f (Set.Ioi 0))
    (hg_anti : StrictAntiOn g (Set.Ioi 0))
    (hw_cont : ContinuousOn w (Set.Ioi 0))
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hw_int : IntegrableOn w (Set.Ioi 0) volume)
    (hfw_int : IntegrableOn (fun u => f u * w u) (Set.Ioi 0) volume)
    (hgw_int : IntegrableOn (fun u => g u * w u) (Set.Ioi 0) volume)
    (hfgw_int : IntegrableOn (fun u => f u * g u * w u) (Set.Ioi 0) volume) :
    (∫ u in Set.Ioi (0 : ℝ), f u * g u * w u) * (∫ u in Set.Ioi (0 : ℝ), w u) <
      (∫ u in Set.Ioi (0 : ℝ), f u * w u) * (∫ u in Set.Ioi (0 : ℝ), g u * w u) := by
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  have hdiff_eq :
      2 * ((∫ u, f u * w u ∂μ) * (∫ v, g v * w v ∂μ) -
           (∫ u, f u * g u * w u ∂μ) * (∫ v, w v ∂μ)) =
      ∫ p : ℝ × ℝ, (f p.1 - f p.2) * (g p.2 - g p.1) * (w p.1 * w p.2) ∂(μ.prod μ) := by
    have h1 : Integrable (fun p : ℝ × ℝ => (f p.1 * w p.1) * (g p.2 * w p.2)) (μ.prod μ) :=
      hfw_int.mul_prod hgw_int
    have h2 : Integrable (fun p : ℝ × ℝ => (g p.1 * w p.1) * (f p.2 * w p.2)) (μ.prod μ) :=
      hgw_int.mul_prod hfw_int
    have h3 : Integrable (fun p : ℝ × ℝ => (f p.1 * g p.1 * w p.1) * w p.2) (μ.prod μ) :=
      hfgw_int.mul_prod hw_int
    have h4 : Integrable (fun p : ℝ × ℝ => w p.1 * (f p.2 * g p.2 * w p.2)) (μ.prod μ) :=
      hw_int.mul_prod hfgw_int
    have hpt : (fun p : ℝ × ℝ => (f p.1 - f p.2) * (g p.2 - g p.1) * (w p.1 * w p.2)) =
        fun p => ((f p.1 * w p.1) * (g p.2 * w p.2) + (g p.1 * w p.1) * (f p.2 * w p.2)) -
          ((f p.1 * g p.1 * w p.1) * w p.2 + w p.1 * (f p.2 * g p.2 * w p.2)) := by
      funext p; ring
    have h12 : Integrable (fun p : ℝ × ℝ => (f p.1 * w p.1) * (g p.2 * w p.2) +
        (g p.1 * w p.1) * (f p.2 * w p.2)) (μ.prod μ) := h1.add h2
    have h34 : Integrable (fun p : ℝ × ℝ => (f p.1 * g p.1 * w p.1) * w p.2 +
        w p.1 * (f p.2 * g p.2 * w p.2)) (μ.prod μ) := h3.add h4
    rw [hpt, integral_sub h12 h34, integral_add h1 h2, integral_add h3 h4,
      integral_prod_mul (f := fun u => f u * w u) (g := fun v => g v * w v),
      integral_prod_mul (f := fun u => g u * w u) (g := fun v => f v * w v),
      integral_prod_mul (f := fun u => f u * g u * w u) (g := w),
      integral_prod_mul (f := w) (g := fun v => f v * g v * w v)]
    ring

  have hbox_pos : 0 < ∫ p : ℝ × ℝ,
      (f p.1 - f p.2) * (g p.2 - g p.1) * (w p.1 * w p.2) ∂(μ.prod μ) := by
    let Φ : ℝ × ℝ → ℝ := fun p => (f p.1 - f p.2) * (g p.2 - g p.1) * (w p.1 * w p.2)
    have hΦ_int : Integrable Φ (μ.prod μ) := by
      have h1 := hfw_int.mul_prod hgw_int
      have h2 := hgw_int.mul_prod hfw_int
      have h3 := hfgw_int.mul_prod hw_int
      have h4 := hw_int.mul_prod hfgw_int
      have hpt : Φ = fun p => ((f p.1 * w p.1) * (g p.2 * w p.2) + (g p.1 * w p.1) * (f p.2 * w p.2)) -
          ((f p.1 * g p.1 * w p.1) * w p.2 + w p.1 * (f p.2 * g p.2 * w p.2)) := by
        funext p; simp only [Φ]; ring
      rw [hpt]; exact (h1.add h2).sub (h3.add h4)
    have hΦ_nn : 0 ≤ᵐ[μ.prod μ] Φ := by
      have hmem : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ Set.Ioi (0 : ℝ) ∧ p.2 ∈ Set.Ioi (0 : ℝ) := by
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
        exact hp
      filter_upwards [hmem] with p ⟨h1, h2⟩
      simp only [Φ]
      have hw12 : 0 ≤ w p.1 * w p.2 := mul_nonneg (hw_pos p.1 h1).le (hw_pos p.2 h2).le
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · have hf' : f p.1 < f p.2 := hf_mono h1 h2 hlt
        have hg' : g p.2 < g p.1 := hg_anti h1 h2 hlt
        exact mul_nonneg (by nlinarith) hw12
      · simp [heq]
      · have hf' : f p.2 < f p.1 := hf_mono h2 h1 hgt
        have hg' : g p.1 < g p.2 := hg_anti h2 h1 hgt
        exact mul_nonneg (by nlinarith) hw12

    let S : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (3 : ℝ) 4
    have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
    have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
    have hS_ne : S.Nonempty := ⟨(1, 3), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    have hS_sub : S ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
      intro p ⟨h1, h2⟩
      exact ⟨lt_of_lt_of_le one_pos h1.1, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) h2.1⟩
    have hΦ_cont : ContinuousOn Φ S := by
      have hf1 : ContinuousOn (fun p : ℝ × ℝ => f p.1) S :=
        hf_cont.comp continuous_fst.continuousOn (fun p hp => (hS_sub hp).1)
      have hf2 : ContinuousOn (fun p : ℝ × ℝ => f p.2) S :=
        hf_cont.comp continuous_snd.continuousOn (fun p hp => (hS_sub hp).2)
      have hg1 : ContinuousOn (fun p : ℝ × ℝ => g p.1) S :=
        hg_cont.comp continuous_fst.continuousOn (fun p hp => (hS_sub hp).1)
      have hg2 : ContinuousOn (fun p : ℝ × ℝ => g p.2) S :=
        hg_cont.comp continuous_snd.continuousOn (fun p hp => (hS_sub hp).2)
      have hw1 : ContinuousOn (fun p : ℝ × ℝ => w p.1) S :=
        hw_cont.comp continuous_fst.continuousOn (fun p hp => (hS_sub hp).1)
      have hw2 : ContinuousOn (fun p : ℝ × ℝ => w p.2) S :=
        hw_cont.comp continuous_snd.continuousOn (fun p hp => (hS_sub hp).2)
      exact ((hf1.sub hf2).mul (hg2.sub hg1)).mul (hw1.mul hw2)
    obtain ⟨p₀, hp₀S, hp₀_min⟩ := hS_comp.exists_isMinOn hS_ne hΦ_cont
    have hΦ_p₀_pos : 0 < Φ p₀ := by
      have h1 : p₀.1 ∈ Set.Ioi (0 : ℝ) := (hS_sub hp₀S).1
      have h2 : p₀.2 ∈ Set.Ioi (0 : ℝ) := (hS_sub hp₀S).2
      have hlt : p₀.1 < p₀.2 := lt_of_le_of_lt hp₀S.1.2 (lt_of_lt_of_le (by norm_num) hp₀S.2.1)
      have hf' : f p₀.1 < f p₀.2 := hf_mono h1 h2 hlt
      have hg' : g p₀.2 < g p₀.1 := hg_anti h1 h2 hlt
      have hw12 : 0 < w p₀.1 * w p₀.2 := mul_pos (hw_pos p₀.1 h1) (hw_pos p₀.2 h2)
      simp only [Φ]
      have hprod : 0 < (f p₀.1 - f p₀.2) * (g p₀.2 - g p₀.1) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      exact mul_pos hprod hw12
    have hS_vol : (μ.prod μ) S = 1 := by
      rw [Measure.prod_restrict, Measure.restrict_apply hS_meas, Set.inter_eq_left.mpr hS_sub,
        Measure.prod_prod]
      simp [Real.volume_Icc]
      norm_num
    have hle1 : ∫ _p in S, Φ p₀ ∂(μ.prod μ) ≤ ∫ p in S, Φ p ∂(μ.prod μ) :=
      setIntegral_mono_on (integrableOn_const (by rw [hS_vol]; simp)) hΦ_int.integrableOn hS_meas
        (fun p hp => hp₀_min hp)
    have hle2 : ∫ p in S, Φ p ∂(μ.prod μ) ≤ ∫ p, Φ p ∂(μ.prod μ) :=
      setIntegral_le_integral hΦ_int hΦ_nn
    have hconst : ∫ _p in S, Φ p₀ ∂(μ.prod μ) = Φ p₀ := by
      rw [setIntegral_const, Measure.real, hS_vol]; simp
    linarith
  linarith

theorem strictAntiOn_cosh2_div_cosh3 :
    StrictAntiOn (fun u : ℝ => Real.cosh (2 * u) / Real.cosh (3 * u)) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) ?_ ?_
  · refine ContinuousOn.div ?_ ?_ (fun u _ => (Real.cosh_pos _).ne')
    · fun_prop
    · fun_prop
  · intro u hu
    rw [interior_Ioi] at hu
    have h2 : HasDerivAt (fun t => Real.cosh (2 * t)) (Real.sinh (2 * u) * 2) u := by
      have hm : HasDerivAt (fun t => 2 * t) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
      simpa [Function.comp_def] using (hasDerivAt_cosh' (2 * u)).comp u hm
    have h3 : HasDerivAt (fun t => Real.cosh (3 * t)) (Real.sinh (3 * u) * 3) u := by
      have hm : HasDerivAt (fun t => 3 * t) 3 u := by simpa using (hasDerivAt_id u).const_mul 3
      simpa [Function.comp_def] using (hasDerivAt_cosh' (3 * u)).comp u hm
    have hdiv : HasDerivAt (fun t => Real.cosh (2 * t) / Real.cosh (3 * t))
        ((Real.sinh (2 * u) * 2 * Real.cosh (3 * u) - Real.cosh (2 * u) * (Real.sinh (3 * u) * 3)) /
          (Real.cosh (3 * u)) ^ 2) u := h2.div h3 (Real.cosh_pos (3 * u)).ne'
    rw [hdiv.deriv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos (Real.cosh_pos (3 * u)))

    have hnum : Real.sinh (2 * u) * 2 * Real.cosh (3 * u) -
        Real.cosh (2 * u) * (Real.sinh (3 * u) * 3) =
        -(Real.sinh (5 * u) + 5 * Real.sinh u) / 2 := by
      rw [Real.sinh_eq, Real.sinh_eq, Real.sinh_eq, Real.sinh_eq, Real.cosh_eq, Real.cosh_eq]
      have h5 : Real.exp (5 * u) = Real.exp (2 * u) * Real.exp (3 * u) := by
        rw [← Real.exp_add]; congr 1; ring
      have hn5 : Real.exp (-(5 * u)) = Real.exp (-(2 * u)) * Real.exp (-(3 * u)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h1 : Real.exp u = Real.exp (3 * u) * Real.exp (-(2 * u)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hn1 : Real.exp (-u) = Real.exp (2 * u) * Real.exp (-(3 * u)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h5, hn5, h1, hn1]
      ring
    rw [hnum]
    have hu0 : 0 < u := hu
    have hs1 : 0 < Real.sinh u := sinh_pos_of_pos hu0
    have hs5 : 0 < Real.sinh (5 * u) := sinh_pos_of_pos (by linarith)
    linarith

def xShell (z : ℝ) : ℝ :=
  z * besselK 2 z / besselK 3 z

def u2Shell (z : ℝ) : ℝ :=
  z ^ 2 * besselK 1 z / besselK 3 z

def VShell (z : ℝ) : ℝ :=
  u2Shell z - xShell z * (xShell z + 1) + 6

lemma xShell_pos {z : ℝ} (hz : 0 < z) : 0 < xShell z :=
  div_pos (mul_pos hz (besselK_pos 2 hz)) (besselK_pos 3 hz)

theorem u2Shell_eq {z : ℝ} (hz : 0 < z) : u2Shell z = z ^ 2 - 4 * xShell z := by
  have hrec := besselK_recurrence 2 hz
  norm_num at hrec
  have hK3 : besselK 3 z ≠ 0 := (besselK_pos 3 hz).ne'
  unfold u2Shell xShell
  field_simp [hK3]
  linarith [congrArg (fun x => z * x) hrec]

theorem deriv_besselK2_div_besselK3_pos {z : ℝ} (hz : 0 < z) :
    0 < deriv (fun s => besselK 2 s / besselK 3 s) z := by
  have h2 := hasDerivAt_besselK 2 hz
  have h3 := hasDerivAt_besselK 3 hz
  have hK3 := besselK_pos 3 hz
  have hdiv : HasDerivAt (fun s => besselK 2 s / besselK 3 s)
      ((-(besselK (2 + 1) z + besselK (2 - 1) z) / 2 * besselK 3 z -
        besselK 2 z * (-(besselK (3 + 1) z + besselK (3 - 1) z) / 2)) /
        (besselK 3 z) ^ 2) z := h2.div h3 hK3.ne'
  rw [hdiv.deriv]
  refine div_pos ?_ (sq_pos_of_pos hK3)

  let w : ℝ → ℝ := fun u => Real.exp (-z * Real.cosh u) * Real.cosh (3 * u)
  let f : ℝ → ℝ := Real.cosh
  let g : ℝ → ℝ := fun u => Real.cosh (2 * u) / Real.cosh (3 * u)
  have hw_int : IntegrableOn w (Set.Ioi 0) volume := integrableOn_besselK 3 hz
  have hgw_eq : (fun u => g u * w u) = fun u => Real.exp (-z * Real.cosh u) * Real.cosh (2 * u) := by
    funext u; simp only [g, w]; field_simp [(Real.cosh_pos (3 * u)).ne']
  have hgw_int : IntegrableOn (fun u => g u * w u) (Set.Ioi 0) volume := by
    rw [hgw_eq]; exact integrableOn_besselK 2 hz
  have hfw_eq : (fun u => f u * w u) =
      fun u => (1 / 2 : ℝ) * (Real.exp (-z * Real.cosh u) * Real.cosh (4 * u) +
                              Real.exp (-z * Real.cosh u) * Real.cosh (2 * u)) := by
    funext u
    simp only [f, w]
    have hc := two_cosh_mul_cosh (3 * u) u
    have h4 : 3 * u + u = 4 * u := by ring
    have h2' : 3 * u - u = 2 * u := by ring
    rw [h4, h2'] at hc
    linarith [congrArg (fun x => Real.exp (-z * Real.cosh u) * x) hc]
  have hfw_int : IntegrableOn (fun u => f u * w u) (Set.Ioi 0) volume := by
    rw [hfw_eq]
    exact ((integrableOn_besselK 4 hz).add (integrableOn_besselK 2 hz)).const_mul _
  have hfgw_eq : (fun u => f u * g u * w u) =
      fun u => (1 / 2 : ℝ) * (Real.exp (-z * Real.cosh u) * Real.cosh (3 * u) +
                              Real.exp (-z * Real.cosh u) * Real.cosh (1 * u)) := by
    funext u
    simp only [f, g, w]
    have hcancel : Real.cosh u * (Real.cosh (2 * u) / Real.cosh (3 * u)) *
        (Real.exp (-z * Real.cosh u) * Real.cosh (3 * u)) =
        Real.exp (-z * Real.cosh u) * (Real.cosh (2 * u) * Real.cosh u) := by
      field_simp [(Real.cosh_pos (3 * u)).ne']
    rw [hcancel]
    have hc := two_cosh_mul_cosh (2 * u) u
    have h3' : 2 * u + u = 3 * u := by ring
    have h1' : 2 * u - u = 1 * u := by ring
    rw [h3', h1'] at hc
    linarith [congrArg (fun x => Real.exp (-z * Real.cosh u) * x) hc]
  have hfgw_int : IntegrableOn (fun u => f u * g u * w u) (Set.Ioi 0) volume := by
    rw [hfgw_eq]
    exact ((integrableOn_besselK 3 hz).add (integrableOn_besselK 1 hz)).const_mul _
  have hcheb := chebyshev_strict_anti_Ioi
    (w := w) (f := f) (g := g)
    (fun u _ => mul_pos (Real.exp_pos _) (Real.cosh_pos _))
    (fun u hu v hv huv => cosh_lt_cosh_of_nonneg hu.le huv)
    strictAntiOn_cosh2_div_cosh3
    (by unfold w; fun_prop)
    (by unfold f; fun_prop)
    (ContinuousOn.div (by fun_prop) (by fun_prop) (fun u _ => (Real.cosh_pos _).ne'))
    hw_int hfw_int hgw_int hfgw_int

  have iw : ∫ u in Set.Ioi (0 : ℝ), w u = besselK 3 z := rfl
  have igw : ∫ u in Set.Ioi (0 : ℝ), g u * w u = besselK 2 z := by rw [hgw_eq]; rfl
  have ifw : ∫ u in Set.Ioi (0 : ℝ), f u * w u = (besselK 4 z + besselK 2 z) / 2 := by
    rw [hfw_eq, integral_const_mul, integral_add (integrableOn_besselK 4 hz) (integrableOn_besselK 2 hz)]
    unfold besselK; ring
  have ifgw : ∫ u in Set.Ioi (0 : ℝ), f u * g u * w u = (besselK 3 z + besselK 1 z) / 2 := by
    rw [hfgw_eq, integral_const_mul, integral_add (integrableOn_besselK 3 hz) (integrableOn_besselK 1 hz)]
    unfold besselK; ring
  rw [iw, igw, ifw, ifgw] at hcheb
  norm_num at hcheb ⊢
  linarith

theorem VShell_lt_six {z : ℝ} (hz : 0 < z) : VShell z < 6 := by
  have hpos := deriv_besselK2_div_besselK3_pos hz
  have h2 := hasDerivAt_besselK 2 hz
  have h3 := hasDerivAt_besselK 3 hz
  have hK3 := besselK_pos 3 hz
  have hdiv : HasDerivAt (fun s => besselK 2 s / besselK 3 s)
      ((-(besselK (2 + 1) z + besselK (2 - 1) z) / 2 * besselK 3 z -
        besselK 2 z * (-(besselK (3 + 1) z + besselK (3 - 1) z) / 2)) /
        (besselK 3 z) ^ 2) z := h2.div h3 hK3.ne'
  rw [hdiv.deriv] at hpos
  have hnum_pos :
      0 < -(besselK (2 + 1) z + besselK (2 - 1) z) / 2 * besselK 3 z -
          besselK 2 z * (-(besselK (3 + 1) z + besselK (3 - 1) z) / 2) := by
    have := (div_pos_iff_of_pos_right (sq_pos_of_pos hK3)).mp hpos
    exact this
  norm_num at hnum_pos
  have hrec3 := besselK_recurrence 3 hz
  norm_num at hrec3

  have hK4 : z * besselK 4 z = z * besselK 2 z + 6 * besselK 3 z := by linarith

  have hnum_pos' : 0 < -(besselK 3 z + besselK 1 z) / 2 * besselK 3 z -
      besselK 2 z * (-(besselK 4 z + besselK 2 z) / 2) := by linarith
  have hnum2 : 0 < 2 * z * (-(besselK 3 z + besselK 1 z) / 2 * besselK 3 z -
      besselK 2 z * (-(besselK 4 z + besselK 2 z) / 2)) :=
    mul_pos (by positivity) hnum_pos'
  have hexpand :
      2 * z * (-(besselK 3 z + besselK 1 z) / 2 * besselK 3 z -
        besselK 2 z * (-(besselK 4 z + besselK 2 z) / 2)) =
      besselK 2 z * (z * besselK 4 z) + z * (besselK 2 z) ^ 2 -
        z * (besselK 3 z) ^ 2 - z * besselK 1 z * besselK 3 z := by ring
  rw [hexpand, hK4] at hnum2
  have hrec2 := besselK_recurrence 2 hz
  norm_num at hrec2

  have hkey :
      2 * (besselK 3 z) ^ 2 * (6 - VShell z) =
      z * (besselK 2 z * (z * besselK 2 z + 6 * besselK 3 z) + z * (besselK 2 z) ^ 2 -
        z * (besselK 3 z) ^ 2 - z * besselK 1 z * besselK 3 z) := by
    unfold VShell
    rw [u2Shell_eq hz]
    unfold xShell
    field_simp [hK3.ne']
    linear_combination -(z * besselK 3 z) * hrec2
  have hpos2 : 0 < 2 * (besselK 3 z) ^ 2 * (6 - VShell z) := by
    rw [hkey]
    exact mul_pos hz hnum2
  have hfac_pos : 0 < 2 * (besselK 3 z) ^ 2 := by positivity
  nlinarith

theorem fisher_total_variance_eq {Ex Ex2 EVm6 EK : ℝ}
    (hK : EK = Ex2 + Ex + EVm6) :
    (EK - Ex * (Ex + 1)) = (Ex2 - Ex ^ 2) + EVm6 := by
  linarith

theorem fisher_var_ge_V_minus_six {Ex Ex2 EVm6 EK : ℝ}
    (hK : EK = Ex2 + Ex + EVm6) (hEVm6 : EVm6 ≤ 0) :
    EK - Ex * (Ex + 1) ≤ Ex2 - Ex ^ 2 := by
  linarith

theorem fisher_var_gt_V_minus_six {Ex Ex2 EVm6 EK : ℝ}
    (hK : EK = Ex2 + Ex + EVm6) (hEVm6 : EVm6 < 0) :
    EK - Ex * (Ex + 1) < Ex2 - Ex ^ 2 := by
  linarith

end YMMassGap.NonabelianRigidity.ShellFisher
