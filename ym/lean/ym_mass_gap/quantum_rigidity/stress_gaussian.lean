module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The single Gaussian mode in stress-divergence.md §3.
Subtracting the linear prediction leaves noise independent of the pin.
The covariance alone does not force the constant mean to vanish. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal
namespace YMMassGap.StressGaussian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ} {r m : ℝ}

theorem residual (g : HasGaussianLaw (fun ω => (X ω,Y ω)) P)
    (vx : Var[X; P] = 1) (vy : Var[Y; P] = 1) (c : cov[X,Y; P] = r)
    (ex : P[X] = m) (ey : P[Y] = m) :
    IndepFun (X - r • Y) Y P ∧
    P[X - r • Y] = (1-r)*m ∧ Var[X - r • Y; P] = 1-r^2 ∧
    P.map (X - r • Y) = gaussianReal ((1-r)*m) (1-r^2).toNNReal := by
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  have joint : HasGaussianLaw (fun ω => ((X - r • Y) ω, Y ω)) P :=
    g.map_fun ((A - r • B).prod B)
  have i := g.fst.memLp_two
  have j := g.snd.memLp_two
  have k := (g.snd.smul r).memLp_two
  have e : P[X - r • Y] = (1-r)*m := by
    rw [integral_sub' g.fst.integrable (g.snd.smul r).integrable]
    simp only [Pi.smul_apply, integral_const_mul, ex,ey,smul_eq_mul]
    ring
  have v : Var[X - r • Y; P] = 1-r^2 := by
    rw [variance_sub i k, covariance_smul_right, variance_smul, c,vx,vy]
    ring
  refine ⟨joint.indepFun_of_covariance_eq_zero ?_,e,v,?_⟩
  · rw [covariance_sub_left i k j,covariance_smul_left,covariance_self j.aemeasurable,vy,c]
    ring
  · rw [joint.fst.map_eq_gaussianReal,e,v]

theorem prediction (g : HasGaussianLaw (fun ω => (X ω,Y ω)) P)
    (vx : Var[X; P] = 1) (vy : Var[Y; P] = 1) (c : cov[X,Y; P] = r)
    (ex : P[X] = m) (ey : P[Y] = m) (mx : Measurable X) (my : Measurable Y) :
    P[X | MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun ω => r * Y ω + (1-r)*m := by
  obtain ⟨ind,e,_⟩ := residual g vx vy c ex ey
  have mr : Measurable (X - r • Y) := mx.sub (measurable_const.mul my)
  have a := condExp_indep_eq (μ := P) mr.comap_le my.comap_le
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable ind
  have b : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] (r • Y) :=
    (measurable_iff_comap_le.mpr le_rfl : Measurable[MeasurableSpace.comap Y inferInstance] Y).stronglyMeasurable.const_smul r
  have h := (condExp_sub (m := MeasurableSpace.comap Y inferInstance)
    g.fst.integrable (g.snd.smul r).integrable).symm.trans a
  rw [condExp_of_stronglyMeasurable my.comap_le b (g.snd.smul r).integrable,e] at h
  filter_upwards [h] with ω hw
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hw
  linarith only [hw]

theorem score (v : ℝ≥0) (hv : v ≠ 0) (r y x : ℝ) :
    HasDerivAt (fun z => log (gaussianPDFReal (r*z) v x)) (r / v * (x-r*y)) y := by
  have a : (√(2 * π * (v : ℝ)))⁻¹ ≠ 0 := by positivity
  simp only [gaussianPDFReal, log_mul a (exp_ne_zero _), log_exp]
  have h := ((((hasDerivAt_const y x).sub ((hasDerivAt_id' y).const_mul r)).pow 2).neg.div_const
    (2 * (v : ℝ))).const_add (log (√(2 * π * (v : ℝ)))⁻¹)
  convert h using 1
  simp only [Pi.sub_apply]
  ring

theorem fisher (v : ℝ≥0) (hv : v ≠ 0) (r y : ℝ) :
    (∫ x, (deriv (fun z => log (gaussianPDFReal (r*z) v x)) y)^2
      ∂gaussianReal (r*y) v) = r^2 / (v : ℝ) := by
  have a := variance_id_gaussianReal (μ := r*y) (v := v)
  rw [variance_eq_integral measurable_id.aemeasurable] at a
  simp only [id_eq,integral_id_gaussianReal] at a
  simp_rw [(score v hv r y _).deriv, mul_pow]
  rw [integral_const_mul,a]
  have h : (v : ℝ) ≠ 0 := by positivity
  field_simp

theorem centered_necessary (hr : r < 1) (hm : m ≠ 0)
    (ex : P[X] = m) (ey : P[Y] = m) (my : Measurable Y) :
    ¬ P[X | MeasurableSpace.comap Y inferInstance] =ᵐ[P] r • Y := by
  intro h
  have a := integral_congr_ae h
  rw [integral_condExp my.comap_le,ex] at a
  simp only [Pi.smul_apply,integral_const_mul,ey,smul_eq_mul] at a
  exact (mul_ne_zero (sub_ne_zero.mpr hr.ne') hm) (by linarith only [a])

theorem mode {Z : ℝ → Ω → ℝ} {a : ℝ} (g : IsGaussianProcess Z P)
    (center : ∀ s, P[Z s] = 0)
    (covar : ∀ s t, cov[Z s,Z t; P] = exp (-a * |s-t|))
    (meas : ∀ s, Measurable (Z s)) (s : ℝ) :
    let k := exp (-a * |s|)
    IndepFun (Z s - k • Z 0) (Z 0) P ∧
    P.map (Z s - k • Z 0) = gaussianReal 0 (1-k^2).toNNReal ∧
    P[Z s | MeasurableSpace.comap (Z 0) inferInstance] =ᵐ[P] k • Z 0 := by
  intro k
  have v (t : ℝ) : Var[Z t; P] = 1 := by
    rw [← covariance_self (meas t).aemeasurable, covar]
    simp
  have c : cov[Z s,Z 0; P] = k := by simpa [k] using covar s 0
  obtain ⟨i,_,_,law⟩ := residual g.hasGaussianLaw_prodMk (v s) (v 0) c (center s) (center 0)
  refine ⟨i, by simpa using law, ?_⟩
  have h := prediction g.hasGaussianLaw_prodMk (v s) (v 0) c (center s) (center 0) (meas s) (meas 0)
  filter_upwards [h] with ω hw
  simpa using hw

theorem reading_rate (a : ℝ) (n : ℕ) :
    let D := fun j : ℕ => exp (-a * (((j:ℝ)+2)/2)) ^ 2
    (-log (D (n+1) / D n)) = a := by
  intro D
  unfold D
  rw [log_div (by positivity) (by positivity), log_pow, log_pow, log_exp, log_exp]
  push_cast
  ring

end YMMassGap.StressGaussian
