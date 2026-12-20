module

public import ym_mass_gap.continuum_bridge.cauchy
public import ym_mass_gap.continuum_bridge.os_spectral
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Euclidean evolution from the real-time translation law

The scalar Fourier law makes translations strongly continuous. Average them
over a Cauchy-distributed time to construct the Euclidean operators. Their
composition follows from convolution, their diagonal from Fubini, and their
large-time limit detects exactly the translation-invariant vectors.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology ProbabilityTheory
open YMMassGap.ContinuumTarget YMMassGap.AxisContinuum

namespace YMMassGap.ContinuumBridge

/-- Only the real-time representation and its scalar momentum laws.
No continuity, Euclidean operators, projection data or mass bound. -/
structure Translations (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  U : X → H ≃ₗᵢ[ℂ] H
  add : ∀ a b x, U (a + b) x = U a (U b x)
  law : H → Measure X
  finite : ∀ x, IsFiniteMeasure (law x)
  cone : ∀ x, ∀ᵐ p ∂law x, Forward p
  fourier : ∀ x a, inner ℂ x (U a x) =
    ∫ p, Complex.exp (Complex.I * (mink p a : ℂ)) ∂law x

namespace Translations

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (D : Translations H)

theorem zero (x : H) : D.U 0 x = x :=
  (D.U 0).injective (by rw [← D.add, zero_add])

theorem continuous (x : H) : Continuous (fun a => D.U a x) := by
  have := D.finite x
  have hc : Continuous (fun a => inner ℂ x (D.U a x)) := by
    simp_rw [D.fourier]
    refine continuous_of_dominated (bound := fun _ => (1 : ℝ))
      (fun a => Continuous.aestronglyMeasurable (by unfold mink; fun_prop))
      (fun a => Eventually.of_forall fun p => ?_) (integrable_const _)
      (Eventually.of_forall fun p => by unfold mink; fun_prop)
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [continuous_iff_continuousAt]
  intro a
  have h : Continuous (fun b => ‖D.U b x - D.U a x‖ ^ 2) := by
    have e (b : X) : inner ℂ (D.U b x) (D.U a x) = inner ℂ x (D.U (a-b) x) := by
      conv_rhs => rw [← (D.U b).inner_map_map, ← D.add, add_sub_cancel]
    simp_rw [norm_sub_sq (𝕜 := ℂ), e, LinearIsometryEquiv.norm_map, RCLike.re_to_complex]
    exact (continuous_const.sub (continuous_const.mul
      (hc.comp (continuous_const.sub continuous_id)).re)).add continuous_const
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa using h.sqrt.tendsto a

private theorem orbit (x : H) : Continuous (fun r => D.U (time r) x) :=
  (D.continuous x).comp (show Continuous time by unfold time; fun_prop)

private theorem orbit_int (x : H) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun r => D.U (time r) x) μ :=
  (integrable_const ‖x‖).mono' (D.orbit x).aestronglyMeasurable
    (Eventually.of_forall fun _ => (LinearIsometryEquiv.norm_map _ x).le)

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- Bochner integral of translations applied to a vector. No separability
or continuity in the operator norm is required. -/
def average (t : ℝ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    ({ toFun := fun x => ∫ r, D.U (time r) x ∂ν.map (t * ·)
       map_add' := fun x y => by
         simp only [map_add, integral_add (D.orbit_int x _) (D.orbit_int y _)]
       map_smul' := fun c x => by simp [integral_smul] } : H →ₗ[ℂ] H)
    1 (fun x => by
      change ‖∫ r, D.U (time r) x ∂ν.map (t * ·)‖ ≤ 1 * ‖x‖
      simpa using norm_integral_le_integral_norm (μ := ν.map (t * ·)) (fun r => D.U (time r) x))

theorem average_apply (t : ℝ) (x : H) :
    D.average ν t x = ∫ r, D.U (time (t * r)) x ∂ν :=
  integral_map (by fun_prop) (D.orbit x).aestronglyMeasurable

theorem average_cont (x : H) : Continuous (fun t => D.average ν t x) := by
  simp_rw [average_apply]
  exact continuous_of_dominated (bound := fun _ => ‖x‖)
    (fun t => ((D.orbit x).comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun r => (LinearIsometryEquiv.norm_map _ x).le)
    (integrable_const _) (Eventually.of_forall fun r =>
      (D.orbit x).comp (continuous_id.mul continuous_const))

variable [CompleteSpace H] (hν : ∀ t, charFun ν t = (Real.exp (-|t|) : ℂ))

include hν in
theorem average_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    D.average ν (s+t) = (D.average ν s).comp (D.average ν t) := by
  have conv : ν.map ((s+t) * ·) = ν.map (s * ·) ∗ ν.map (t * ·) := by
    apply Measure.ext_of_charFun
    funext u
    rw [charFun_conv, charFun_map_mul, charFun_map_mul, charFun_map_mul,
      hν, hν, hν, abs_mul, abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht,
      abs_of_nonneg (add_nonneg hs ht), add_mul, neg_add, Real.exp_add, Complex.ofReal_mul]
  ext x
  change (∫ r, D.U (time r) x ∂ν.map ((s+t) * ·)) =
    ∫ r, D.U (time r) (∫ u, D.U (time u) x ∂ν.map (t * ·)) ∂ν.map (s * ·)
  rw [conv, integral_conv (D.orbit_int x _)]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [show ∀ u, time (r+u) = time r + time u from fun _ => add_smul _ _ _, D.add]
  exact (D.U (time r)).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
    (D.orbit_int x _)

include hν in
theorem average_diag (x : H) {t : ℝ} (ht : 0 ≤ t) :
    inner ℂ x (D.average ν t x) = ((∫ p, Real.exp (-p 0 * t) ∂D.law x : ℝ) : ℂ) := by
  have := D.finite x
  let μ := ν.map (t * ·)
  change inner ℂ x (∫ r, D.U (time r) x ∂μ) = _
  rw [← integral_inner (D.orbit_int x μ), ← integral_complex_ofReal]
  simp_rw [D.fourier, mink_time]
  rw [integral_integral_swap]
  · refine integral_congr_ae ?_
    filter_upwards [D.cone x] with p hp
    have hc := (charFun_map_mul (μ := ν) t (p 0)).trans (hν _)
    rw [charFun_apply_real, abs_of_nonneg (mul_nonneg ht hp.1), mul_comm t, ← neg_mul] at hc
    simpa only [μ, Complex.ofReal_mul, mul_comm Complex.I] using hc
  · refine (integrable_const (1 : ℝ)).mono' (by unfold Function.uncurry; fun_prop) ?_
    filter_upwards with z
    simp only [Function.uncurry, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, le_refl]

include hν in
theorem average_symm {t : ℝ} (ht : 0 ≤ t) :
    (D.average ν t).toLinearMap.IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_inner_map_self_real]
  intro x
  change starRingEnd ℂ (inner ℂ (D.average ν t x) x) = inner ℂ (D.average ν t x) x
  rw [← inner_conj_symm (D.average ν t x) x, D.average_diag ν hν x ht]
  simp

theorem average_zero : D.average ν 0 = ContinuousLinearMap.id ℂ H := by
  ext x
  simp [average_apply, time, D.zero]

include hν

theorem limit_diag (x : H) :
    Tendsto (fun u => (inner ℂ x (D.average ν u x)).re) atTop
      (𝓝 ((D.law x).real {p | p 0 = 0})) := by
  have := D.finite x
  have hm : Measurable (fun p : X => p 0) := measurable_pi_apply 0
  have hn : ∀ᵐ r ∂(D.law x).map (fun p => p 0), 0 ≤ r := by
    rw [ae_map_iff hm.aemeasurable measurableSet_Ici]
    filter_upwards [D.cone x] with p hp using hp.1
  have h := tendsto_laplace_atTop_atom_zero hn
  rw [Measure.real_def, Measure.map_apply hm (measurableSet_singleton _)] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  rw [D.average_diag ν hν x hu, Complex.ofReal_re, integral_map hm.aemeasurable (by fun_prop)]
  simp only [neg_mul, mul_comm u]

omit hν [CompleteSpace H] [IsProbabilityMeasure ν] in
/-- At zero energy the forward cone reduces to the origin. -/
private theorem momentum_zero {p : X} (hp : Forward p) (hz : p 0 = 0) : p = 0 := by
  have h := hp.2
  norm_num [mink, sign, Fin.sum_univ_four, hz] at h
  ext i
  fin_cases i <;> simp only [Pi.zero_apply] <;> apply sq_eq_zero_iff.mp <;>
    nlinarith! [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]

private theorem fixed {y : H} (hy : D.average ν 1 y = y) (a : X) : D.U a y = y := by
  have := D.finite y
  have h (n : ℕ) : D.average ν n y = y := by
    induction n with
    | zero => simp [average_zero]
    | succ n ih =>
      rw [Nat.cast_succ, D.average_add ν hν (by positivity) zero_le_one,
        ContinuousLinearMap.comp_apply, hy, ih]
  have hw := (D.limit_diag ν hν y).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have self : (inner ℂ y y).re = ‖y‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
  simp only [Function.comp_def, h, self] at hw
  have hm : (D.law y).real univ = ‖y‖^2 := by
    have e := D.average_diag ν hν y (le_refl 0)
    rw [average_zero, ContinuousLinearMap.id_apply] at e
    simpa only [mul_zero, Real.exp_zero, integral_const, smul_eq_mul, mul_one,
      Complex.ofReal_re, self] using congrArg Complex.re e.symm
  have hall : (D.law y) {p | p 0 = 0} = (D.law y) univ := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact (tendsto_nhds_unique hw tendsto_const_nhds).trans hm.symm
  have hz : ∀ᵐ p ∂D.law y, p 0 = 0 := by
    have hmz : MeasurableSet {p : X | p 0 = 0} :=
      measurableSet_eq_fun (continuous_apply 0).measurable measurable_const
    apply ae_iff.mpr
    change D.law y {p | p 0 = 0}ᶜ = 0
    rw [measure_compl hmz (measure_ne_top _ _), hall, tsub_self]
  have hi : inner ℂ y (D.U a y) = inner ℂ y y := by
    rw [D.fourier]
    conv_rhs => arg 3; rw [← D.zero y]
    rw [D.fourier]
    refine integral_congr_ae ?_
    filter_upwards [hz, D.cone y] with p hp hc
    simp [momentum_zero hc hp, mink]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq (𝕜 := ℂ), LinearIsometryEquiv.norm_map, ← inner_conj_symm, hi,
    inner_conj_symm, inner_self_eq_norm_sq]
  ring

/-- The diagonal limit makes the vectors Cauchy, without a gap estimate. -/
theorem limit_fixed (x : H) :
    ∃ y : H, Tendsto (fun n : ℕ => D.average ν n x) atTop (𝓝 y) ∧ ∀ a, D.U a y = y := by
  let f (n : ℕ) := D.average ν n x
  have lim := (D.limit_diag ν hν x).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let m := (D.law x).real {p | p 0 = 0}
  have pair (i j : ℕ) :
      (inner ℂ (f i) (f j)).re = (inner ℂ x (D.average ν (↑(i+j : ℕ)) x)).re := by
    rw [Nat.cast_add, D.average_add ν hν (by positivity) (by positivity)]
    exact congrArg Complex.re (D.average_symm ν hν (Nat.cast_nonneg i) x (f j))
  have hc : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp lim (ε^2/4) (by positivity)
    have h (i j : ℕ) (hi : N ≤ i) : |(inner ℂ (f i) (f j)).re - m| < ε^2/4 := by
      rw [pair]
      exact (Real.dist_eq _ _ ▸ hN (i+j) (by omega))
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    apply lt_of_pow_lt_pow_left₀ 2 hε.le
    rw [norm_sub_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    simp only [RCLike.re_to_complex]
    linarith [(abs_lt.mp (h i i hi)).2, (abs_lt.mp (h j j hj)).2, (abs_lt.mp (h i j hi)).1]
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y, hy, D.fixed ν hν ?_⟩
  apply tendsto_nhds_unique (((D.average ν 1).continuous.tendsto _).comp hy)
  refine ((tendsto_add_atTop_iff_nat 1).mpr hy).congr fun n => ?_
  simp only [f, Nat.cast_add, Nat.cast_one, add_comm (n : ℝ),
    D.average_add ν hν zero_le_one (Nat.cast_nonneg n), ContinuousLinearMap.comp_apply,
    Function.comp_def]

variable {Ω : H} (vac : ∀ a, D.U a Ω = Ω)
  (unique : ∀ x, (∀ a, D.U a x = x) → x = inner ℂ Ω x • Ω)

omit hν in
include vac in
theorem average_vac (t : ℝ) : D.average ν t Ω = Ω := by
  simp [average_apply, vac]

include vac unique in
/-- Strong vacuum convergence follows from uniqueness among invariant vectors.
No rate of convergence is asserted. -/
theorem projects (x : H) :
    Tendsto (fun n : ℕ => D.average ν n x) atTop (𝓝 (inner ℂ Ω x • Ω)) := by
  obtain ⟨y,hy,hfix⟩ := D.limit_fixed ν hν x
  have he : inner ℂ Ω y = inner ℂ Ω x := by
    refine tendsto_nhds_unique (tendsto_const_nhds.inner hy) ?_
    refine tendsto_const_nhds.congr fun n => ?_
    exact (congrArg (fun z => inner ℂ z x) (D.average_vac ν vac n).symm).trans
      (D.average_symm ν hν (Nat.cast_nonneg n) Ω x)
  rwa [← he, ← unique y hfix]

omit hν [IsProbabilityMeasure ν] in
include vac unique in
/-- Uniqueness of the translation-invariant line suffices for the scalar atom law. -/
theorem atom (x : H) : (D.law x).real {p | p 0 = 0} = ‖inner ℂ Ω x‖^2 := by
  let μ := cauchyMeasure 0 1
  have h := D.projects μ cauchy_char vac unique x
  have e : (inner ℂ x (inner ℂ Ω x • Ω)).re = ‖inner ℂ Ω x‖^2 := by
    rw [inner_smul_right, ← inner_conj_symm x Ω, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [← e]
  exact tendsto_nhds_unique ((D.limit_diag μ cauchy_char x).comp tendsto_natCast_atTop_atTop)
    ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) h).re

omit hν [IsProbabilityMeasure ν] in
/-- Construct the project's full spectral sector from real-time data. -/
def toSector (unit : ‖Ω‖ = 1) (vac : ∀ a, D.U a Ω = Ω)
    (unique : ∀ x, (∀ a, D.U a x = x) → x = inner ℂ Ω x • Ω) : Sector H :=
  let μ := cauchyMeasure 0 1
  let h := cauchy_char
  { Ω := Ω
    unit := unit
    U := D.U
    u_zero := D.zero
    u_add := D.add
    u_cont := D.continuous
    u_vac := vac
    law := D.law
    finite := D.finite
    cone := D.cone
    atom := D.atom vac unique
    fourier := D.fourier
    T := D.average μ
    t_zero := D.average_zero μ
    t_add := D.average_add μ h
    t_cont := fun x => (D.average_cont μ x).continuousOn
    t_vac := fun {_} _ => D.average_vac μ vac _
    t_symm := fun {_} ht => D.average_symm μ h ht
    laplace := fun x {_} ht => by rw [D.average_diag μ h x ht, Complex.ofReal_re] }

omit hν [IsProbabilityMeasure ν] in
def ofSector (S : Sector H) : Translations H :=
  ⟨S.U, S.u_add, S.law, S.finite, S.cone, S.fourier⟩

/-- Every existing sector has this same Euclidean evolution on nonnegative times.
Negative times are unconstrained in the definition of a sector. -/
theorem reconstruction (S : Sector H) {t : ℝ} (ht : 0 ≤ t) (x : H) :
    S.T t x = ∫ r, S.U (time (t * r)) x ∂ν := by
  let A := (ofSector S).average ν t
  have he : (S.T t).toLinearMap = A.toLinearMap := by
    refine (ext_inner_map _ _).mp fun y => ?_
    change inner ℂ (S.T t y) y = inner ℂ (A y) y
    have him : (inner ℂ y (S.T t y)).im = 0 :=
      Complex.conj_eq_iff_im.mp ((inner_conj_symm _ _).trans (S.t_symm ht _ _))
    rw [S.t_symm ht]
    have hs : inner ℂ (A y) y = inner ℂ y (A y) := (ofSector S).average_symm ν hν ht _ _
    rw [hs]
    unfold A
    rw [average_diag _ ν hν y ht]
    exact Complex.ext (S.laplace y ht) him
  exact (LinearMap.congr_fun he x).trans ((ofSector S).average_apply ν t x)

end Translations
end YMMassGap.ContinuumBridge
