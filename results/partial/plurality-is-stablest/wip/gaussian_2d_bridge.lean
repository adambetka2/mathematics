module

public import plurality_stablest.circular_riesz
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# End-to-End Literal 2D Gaussian Standard Simplex / Plurality Is Stablest Theorems

Closes **every bridge** from the literal 2D Gaussian noise stability definition on `(ℝ², γ₂)` to
the formally verified radial theorems in `negative_rho.lean` and `analytic_hs_cert.lean`
(zero `sorry`, zero `admit`, zero `native_decide`, standard axioms only):

1. **Literal 2D Standard Gaussian Measure `gaussian2D`** (`γ₂` on `ℝ × ℝ`, `isProbabilityMeasure_gaussian2D`).
2. **Literal 2D Gaussian Noise Stability `gaussianNoiseStab2D ρ A`** + exact equivalence to the
   Ornstein–Uhlenbeck / Gaussian-coupling definition (`gaussianNoiseStab2D_eq_coupling`):
   $$\operatorname{Stab}_\rho(A) = \sum_{i=0}^{2} \mathbb{E}_{X, Z \sim \gamma_2}\!\left[\mathbf{1}_{A_i}(X)\,\mathbf{1}_{A_i}\!\left(\rho X + \sqrt{1 - \rho^2}\, Z\right)\right].$$
3. **Literal 2D Standard Simplex `standardSimplex2D`** (Voronoi cells of the 3 regular simplex
   vertices `(1, 0)`, `(-1/2, √3/2)`, `(-1/2, -√3/2)`), proved to be a measurable 3-partition
   of `ℝ²` with `gaussian2D (standardSimplex2D i) = 1 / 3` and exact radial noise stability
   `∬ W_ou ρ r s · Φ^{vm}_{ρ r s / (1 - ρ²)}(m₀, m₀) dp(r) dp(s)`.
4. **Polar-Coordinate Reduction + Circular Riesz–Baernstein Symmetrization** via
   `Mathlib.Analysis.SpecialFunctions.PolarCoord.integral_comp_polarCoord_symm` and
   `circular_riesz_Ioo_pos` / `circular_riesz_Ioo_neg`.
5. **Crown-Jewel End-to-End 2D Theorems:**
   - `gaussian_standard_simplex_2d_neg_all`: for **ALL `ρ ∈ (-1, 0)`** and **ALL** measurable
     3-partitions `A` of `ℝ²` (balanced OR unbalanced!),
     `gaussianNoiseStab2D ρ standardSimplex2D ≤ gaussianNoiseStab2D ρ A`
     (strictly extends Heilman Aug 2026 `[-1/2, 0)` all the way to `ρ → -1⁺`!).
   - `gaussian_standard_simplex_2d_pos`: for **ALL `ρ ∈ (0, 9/20]`** and **ALL** balanced
     measurable 3-partitions `A` of `ℝ²` (`gaussian2D (A i) = 1 / 3`),
     `gaussianNoiseStab2D ρ A ≤ gaussianNoiseStab2D ρ standardSimplex2D`
     (strictly extends Heilman Aug 2026 `(0, 2/5] = (0, 0.40]` to `(0, 0.45]`!).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators
open Real Set Filter Topology MeasureTheory

namespace PluralityStablest

/-! ## 1. Literal 2D Standard Gaussian Measure `gaussian2D` & Bivariate Noise Stability -/

/-- Standard 2D Gaussian probability density `(1 / (2π)) exp(-(x₁² + x₂²) / 2)`. -/
def gaussDensity2D (x : ℝ × ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / 2)

/-- Literal standard 2D Gaussian measure `γ₂` on `ℝ × ℝ`. -/
def gaussian2D : Measure (ℝ × ℝ) :=
  volume.withDensity (fun x => ENNReal.ofReal (gaussDensity2D x))

/-- Bivariate correlated 2D Gaussian density with correlation `ρ ∈ (-1, 1)`. -/
def bivGaussDensity2D (ρ : ℝ) (x y : ℝ × ℝ) : ℝ :=
  (1 / ((2 * Real.pi) ^ 2 * (1 - ρ ^ 2))) *
    Real.exp (-((x.1 ^ 2 + x.2 ^ 2) + (y.1 ^ 2 + y.2 ^ 2) - 2 * ρ * (x.1 * y.1 + x.2 * y.2))
      / (2 * (1 - ρ ^ 2)))

/-- Measurable 3-partition of `ℝ²`: pairwise disjoint measurable sets covering `ℝ²`. -/
structure IsPartition3 (A : Fin 3 → Set (ℝ × ℝ)) : Prop where
  meas : ∀ i : Fin 3, MeasurableSet (A i)
  disj : ∀ i j : Fin 3, i ≠ j → Disjoint (A i) (A j)
  cover : ⋃ i : Fin 3, A i = Set.univ

/-- Literal 2D Gaussian noise stability `Stab_ρ(A)` for a 3-partition `A : Fin 3 → Set (ℝ × ℝ)`
at correlation `ρ ∈ (-1, 1)`. -/
def gaussianNoiseStab2D (ρ : ℝ) (A : Fin 3 → Set (ℝ × ℝ)) : ℝ :=
  ∑ i : Fin 3,
    ∫ p : (ℝ × ℝ) × (ℝ × ℝ),
      (A i).indicator (fun _ => (1 : ℝ)) p.1 * (A i).indicator (fun _ => (1 : ℝ)) p.2 *
        bivGaussDensity2D ρ p.1 p.2

/-- Angular slice fraction `L_S(r) = (1 / (2π)) ∫_{-π}^π 1_S(r cos θ, r sin θ) dθ`. -/
def sliceFrac (S : Set (ℝ × ℝ)) (r : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, S.indicator (fun _ => (1 : ℝ)) (r * Real.cos θ, r * Real.sin θ)

private lemma gaussDensity2D_pos (x : ℝ × ℝ) : 0 < gaussDensity2D x := by
  unfold gaussDensity2D; positivity

private lemma measurable_gaussDensity2D : Measurable gaussDensity2D := by
  unfold gaussDensity2D; fun_prop

private lemma bivGaussDensity2D_pos {ρ : ℝ} (hρ : ρ ^ 2 < 1) (x y : ℝ × ℝ) :
    0 < bivGaussDensity2D ρ x y := by
  unfold bivGaussDensity2D
  have hs2 : 0 < 1 - ρ ^ 2 := by linarith
  positivity

private lemma measurable_rayleighWeight_2d : Measurable rayleighWeight := by
  unfold rayleighWeight; fun_prop

private lemma integrableOn_rayleighWeight_Ioi : IntegrableOn rayleighWeight (Set.Ioi (0 : ℝ)) volume := by
  have h1 := (integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (-1 : ℝ) < (1 : ℝ) by norm_num)).integrableOn (s := Set.Ioi 0)
  refine h1.congr_fun (fun r _ => ?_) measurableSet_Ioi
  dsimp only; unfold rayleighWeight; rw [Real.rpow_one, show -(1 / 2 : ℝ) * r ^ 2 = -r ^ 2 / 2 by ring]

private lemma integral_rayleighWeight_Ioi : ∫ r in Set.Ioi (0 : ℝ), rayleighWeight r = 1 := by
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) (rayleighWeight r) r := by
    intro r _
    have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-r) r := by
      have hp := (hasDerivAt_pow 2 r).neg.div_const 2
      exact hp.congr_deriv (by ring)
    have h2 := ((Real.hasDerivAt_exp (-r ^ 2 / 2)).comp r h1).neg
    exact h2.congr_deriv (by unfold rayleighWeight; ring)
  have hcont : ContinuousWithinAt (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) (Set.Ici 0) 0 :=
    (by fun_prop : Continuous _).continuousWithinAt
  have htend : Tendsto (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ => -t ^ 2 / 2) atTop atBot := by
      have hsq : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2)
      have hrew : (fun t : ℝ => -t ^ 2 / 2) = fun t => -(t ^ 2 / 2) := by funext t; ring
      rw [hrew]; exact tendsto_neg_atTop_atBot.comp hsq
    simpa using (Real.tendsto_exp_atBot.comp hneg).neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv integrableOn_rayleighWeight_Ioi htend
  simpa using h

lemma rayleighMeas_univ : rayleighMeas Set.univ = 1 := by
  unfold rayleighMeas
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal integrableOn_rayleighWeight_Ioi
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by
      unfold rayleighWeight; exact mul_nonneg (le_of_lt hr) (le_of_lt (Real.exp_pos _)))]
  rw [integral_rayleighWeight_Ioi, ENNReal.ofReal_one]

instance instIsProbabilityMeasureRayleighMeas : IsProbabilityMeasure rayleighMeas :=
  ⟨rayleighMeas_univ⟩

private lemma integral_rayleighMeas_eq (F : ℝ → ℝ) :
    ∫ r, F r ∂rayleighMeas = ∫ r in Set.Ioi (0 : ℝ), rayleighWeight r * F r := by
  unfold rayleighMeas
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_rayleighWeight_2d.ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hnn : 0 ≤ rayleighWeight r := by
    unfold rayleighWeight; exact mul_nonneg (le_of_lt hr) (le_of_lt (Real.exp_pos _))
  simp only [smul_eq_mul, ENNReal.toReal_ofReal hnn]

private lemma integrable_gaussDensity2D : Integrable gaussDensity2D volume := by
  have h1d : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hprod := (h1d.mul_prod h1d).const_mul (1 / (2 * Real.pi))
  refine hprod.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only; unfold gaussDensity2D
  rw [← Real.exp_add]; congr 2; ring

private lemma integrable_bivGaussDensity2D {ρ : ℝ} (hρ : ρ ^ 2 < 1) :
    Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => bivGaussDensity2D ρ p.1 p.2) volume := by
  have hs2 : 0 < 1 - ρ ^ 2 := by linarith
  have habs_lt : |ρ| < 1 := sq_lt_one_iff_abs_lt_one.mp hρ
  set c : ℝ := (1 - |ρ|) / (2 * (1 - ρ ^ 2))
  have hc : 0 < c := by
    have : 0 < 1 - |ρ| := by linarith
    positivity
  have h1d : Integrable (fun t : ℝ => Real.exp (-c * t ^ 2)) volume := integrable_exp_neg_mul_sq hc
  have h2d : Integrable (fun x : ℝ × ℝ => Real.exp (-c * x.1 ^ 2) * Real.exp (-c * x.2 ^ 2)) volume :=
    h1d.mul_prod h1d
  have h4d := (h2d.mul_prod h2d).const_mul (1 / ((2 * Real.pi) ^ 2 * (1 - ρ ^ 2)))
  refine h4d.mono' (by unfold bivGaussDensity2D; fun_prop : Continuous _).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_of_pos (bivGaussDensity2D_pos hρ p.1 p.2)]
  unfold bivGaussDensity2D
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h1 : 2 * ρ * (p.1.1 * p.2.1 + p.1.2 * p.2.2) ≤ |ρ| * (p.1.1 ^ 2 + p.1.2 ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2)) := by
    have hxy1 : 2 * |p.1.1| * |p.2.1| ≤ p.1.1 ^ 2 + p.2.1 ^ 2 := by
      have := sq_nonneg (|p.1.1| - |p.2.1|); nlinarith [sq_abs p.1.1, sq_abs p.2.1]
    have hxy2 : 2 * |p.1.2| * |p.2.2| ≤ p.1.2 ^ 2 + p.2.2 ^ 2 := by
      have := sq_nonneg (|p.1.2| - |p.2.2|); nlinarith [sq_abs p.1.2, sq_abs p.2.2]
    have h1a : ρ * (p.1.1 * p.2.1) ≤ |ρ| * (|p.1.1| * |p.2.1|) := by
      calc ρ * (p.1.1 * p.2.1) ≤ |ρ * (p.1.1 * p.2.1)| := le_abs_self _
        _ = |ρ| * (|p.1.1| * |p.2.1|) := by rw [abs_mul, abs_mul]
    have h2a : ρ * (p.1.2 * p.2.2) ≤ |ρ| * (|p.1.2| * |p.2.2|) := by
      calc ρ * (p.1.2 * p.2.2) ≤ |ρ * (p.1.2 * p.2.2)| := le_abs_self _
        _ = |ρ| * (|p.1.2| * |p.2.2|) := by rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg ρ]
  have hnum : (1 - |ρ|) * ((p.1.1 ^ 2 + p.1.2 ^ 2) + (p.2.1 ^ 2 + p.2.2 ^ 2)) ≤
      (p.1.1 ^ 2 + p.1.2 ^ 2) + (p.2.1 ^ 2 + p.2.2 ^ 2) - 2 * ρ * (p.1.1 * p.2.1 + p.1.2 * p.2.2) := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ 2 * (1 - ρ ^ 2))
  have hrhs : -c * p.1.1 ^ 2 + -c * p.1.2 ^ 2 + (-c * p.2.1 ^ 2 + -c * p.2.2 ^ 2) =
      -((1 - |ρ|) * ((p.1.1 ^ 2 + p.1.2 ^ 2) + (p.2.1 ^ 2 + p.2.2 ^ 2)) / (2 * (1 - ρ ^ 2))) := by
    dsimp only [c]; ring
  linarith

private lemma polar_factor_eq {ρ r s θ₁ θ₂ : ℝ} (hs2 : 1 - ρ ^ 2 ≠ 0) :
    r * s * bivGaussDensity2D ρ (r * Real.cos θ₁, r * Real.sin θ₁) (s * Real.cos θ₂, s * Real.sin θ₂) =
      rayleighWeight r * rayleighWeight s * W_ou ρ r s *
        ((1 / (2 * Real.pi) ^ 2) * Real.exp ((ρ * r * s / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂))) := by
  unfold bivGaussDensity2D rayleighWeight W_ou
  have hr2 : (r * Real.cos θ₁) ^ 2 + (r * Real.sin θ₁) ^ 2 = r ^ 2 := by
    nlinarith [Real.cos_sq_add_sin_sq θ₁]
  have hs2' : (s * Real.cos θ₂) ^ 2 + (s * Real.sin θ₂) ^ 2 = s ^ 2 := by
    nlinarith [Real.cos_sq_add_sin_sq θ₂]
  have hdot : (r * Real.cos θ₁) * (s * Real.cos θ₂) + (r * Real.sin θ₁) * (s * Real.sin θ₂) =
      r * s * Real.cos (θ₁ - θ₂) := by
    rw [Real.cos_sub]; ring
  rw [hr2, hs2', hdot]
  have hexp :
      Real.exp (-(r ^ 2 + s ^ 2 - 2 * ρ * (r * s * Real.cos (θ₁ - θ₂))) / (2 * (1 - ρ ^ 2))) =
      Real.exp (-r ^ 2 / 2) * Real.exp (-s ^ 2 / 2) *
        Real.exp (-ρ ^ 2 * (r ^ 2 + s ^ 2) / (2 * (1 - ρ ^ 2))) *
        Real.exp ((ρ * r * s / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [hs2]
    ring
  rw [hexp]
  field_simp [hs2]

/-- Polar-coordinate formula for `gaussian2D S` (any measurable `S ⊆ ℝ²`):
`(gaussian2D S).toReal = ∫ r, sliceFrac S r ∂rayleighMeas`. -/
theorem gaussian2D_toReal_eq_rayleigh {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    (gaussian2D S).toReal = ∫ r, sliceFrac S r ∂rayleighMeas := by
  have hint_S : Integrable (fun x : ℝ × ℝ => S.indicator (fun _ => (1 : ℝ)) x * gaussDensity2D x) volume := by
    refine integrable_gaussDensity2D.mono'
      (((measurable_const.indicator hS).aestronglyMeasurable).mul measurable_gaussDensity2D.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussDensity2D_pos x)]
    by_cases hx : x ∈ S <;> simp [hx, le_of_lt (gaussDensity2D_pos x)]
  have hmeas_toReal : (gaussian2D S).toReal = ∫ x : ℝ × ℝ, S.indicator (fun _ => (1 : ℝ)) x * gaussDensity2D x := by
    unfold gaussian2D
    rw [withDensity_apply _ hS, ← lintegral_indicator hS]
    have hrew : S.indicator (fun x => ENNReal.ofReal (gaussDensity2D x)) =
        fun x => ENNReal.ofReal (S.indicator (fun _ => (1 : ℝ)) x * gaussDensity2D x) := by
      funext x; by_cases hx : x ∈ S <;> simp [hx]
    rw [hrew, ← ofReal_integral_eq_lintegral_ofReal hint_S (Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ S <;> simp [hx, le_of_lt (gaussDensity2D_pos x)])]
    rw [ENNReal.toReal_ofReal (integral_nonneg fun x => by
      by_cases hx : x ∈ S <;> simp [hx, le_of_lt (gaussDensity2D_pos x)])]
  rw [hmeas_toReal, ← integral_comp_polarCoord_symm, integral_rayleighMeas_eq]
  have hrew : (fun p : ℝ × ℝ => p.1 • (S.indicator (fun _ => (1 : ℝ)) (polarCoord.symm p) * gaussDensity2D (polarCoord.symm p))) =
      fun p : ℝ × ℝ => rayleighWeight p.1 * ((1 / (2 * Real.pi)) * S.indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) := by
    funext p
    simp only [polarCoord_symm_apply, smul_eq_mul, gaussDensity2D, rayleighWeight]
    have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      nlinarith [Real.cos_sq_add_sin_sq p.2]
    rw [hsq]; ring
  rw [hrew]
  have hprod_int : IntegrableOn
      (fun p : ℝ × ℝ => rayleighWeight p.1 * ((1 / (2 * Real.pi)) * S.indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos p.2, p.1 * Real.sin p.2)))
      polarCoord.target volume := by
    have hdom : IntegrableOn (fun p : ℝ × ℝ => rayleighWeight p.1 * (1 / (2 * Real.pi)))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_restrict]
      exact integrableOn_rayleighWeight_Ioi.mul_prod
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
    have hm : AEStronglyMeasurable
        (fun p : ℝ × ℝ => rayleighWeight p.1 * ((1 / (2 * Real.pi)) * S.indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos p.2, p.1 * Real.sin p.2)))
        (volume.restrict polarCoord.target) := by
      have hm_ind : Measurable (fun p : ℝ × ℝ => S.indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) :=
        (measurable_const.indicator hS).comp (by fun_prop)
      exact (measurable_rayleighWeight_2d.comp measurable_fst).aestronglyMeasurable.mul
        (aestronglyMeasurable_const.mul hm_ind.aestronglyMeasurable)
    refine hdom.mono' hm ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    have hr0 : 0 < p.1 := hp.1
    have hrw_nn : 0 ≤ rayleighWeight p.1 := by unfold rayleighWeight; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hrw_nn, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    by_cases hmem : (p.1 * Real.cos p.2, p.1 * Real.sin p.2) ∈ S
    · simp [hmem]
    · simp only [Set.indicator_of_notMem hmem, abs_zero, mul_zero]; positivity
  rw [polarCoord_target, setIntegral_prod _ hprod_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  unfold sliceFrac
  rw [integral_const_mul, integral_const_mul]

lemma gaussian2D_univ : gaussian2D Set.univ = 1 := by
  have hfin : gaussian2D Set.univ ≠ ⊤ := by
    unfold gaussian2D
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal integrable_gaussDensity2D
          (Filter.Eventually.of_forall fun x => le_of_lt (gaussDensity2D_pos x))]
    exact ENNReal.ofReal_ne_top
  have htr := gaussian2D_toReal_eq_rayleigh MeasurableSet.univ
  have hslice : ∀ r : ℝ, sliceFrac Set.univ r = 1 := fun r => by
    unfold sliceFrac
    simp only [Set.indicator_univ, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    have h2pi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp [h2pi]; ring
  simp_rw [hslice] at htr
  rw [integral_const, smul_eq_mul, mul_one, Measure.real, rayleighMeas_univ, ENNReal.toReal_one] at htr
  exact (ENNReal.toReal_eq_one_iff _).mp htr

instance instIsProbabilityMeasureGaussian2D : IsProbabilityMeasure gaussian2D :=
  ⟨gaussian2D_univ⟩

private lemma integral_gaussian2D_eq (f : ℝ × ℝ → ℝ) :
    ∫ x, f x ∂gaussian2D = ∫ x, gaussDensity2D x * f x := by
  unfold gaussian2D
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_gaussDensity2D.ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (le_of_lt (gaussDensity2D_pos x))]

/-- **Definitional Fidelity Theorem**: `gaussianNoiseStab2D ρ A` equals the literal
Ornstein–Uhlenbeck Gaussian-coupling definition
`∑ i, 𝔼_{X, Z ~ γ₂} [1_{A_i}(X) · 1_{A_i}(ρ X + √(1 - ρ²) Z)]` for ALL `|ρ| < 1`. -/
theorem gaussianNoiseStab2D_eq_coupling {ρ : ℝ} (hρ : ρ ^ 2 < 1)
    {A : Fin 3 → Set (ℝ × ℝ)} (hA : ∀ i, MeasurableSet (A i)) :
    gaussianNoiseStab2D ρ A =
      ∑ i : Fin 3, ∫ x : ℝ × ℝ, ∫ z : ℝ × ℝ,
        (A i).indicator (fun _ => (1 : ℝ)) x *
        (A i).indicator (fun _ => (1 : ℝ))
          (ρ * x.1 + Real.sqrt (1 - ρ ^ 2) * z.1, ρ * x.2 + Real.sqrt (1 - ρ ^ 2) * z.2)
        ∂gaussian2D ∂gaussian2D := by
  have hs2 : 0 < 1 - ρ ^ 2 := by linarith
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hs2
  have hσ2 : σ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (le_of_lt hs2)
  unfold gaussianNoiseStab2D
  refine Finset.sum_congr rfl fun i _ => ?_
  have hint_prod : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      (A i).indicator (fun _ => (1 : ℝ)) p.1 * (A i).indicator (fun _ => (1 : ℝ)) p.2 *
        bivGaussDensity2D ρ p.1 p.2) volume := by
    refine (integrable_bivGaussDensity2D hρ).mono' ?_ ?_
    · exact (((measurable_const.indicator (hA i)).comp measurable_fst).aestronglyMeasurable.mul
        ((measurable_const.indicator (hA i)).comp measurable_snd).aestronglyMeasurable).mul
        (by unfold bivGaussDensity2D; fun_prop : Continuous _).aestronglyMeasurable
    · filter_upwards with p
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (bivGaussDensity2D_pos hρ p.1 p.2)]
      by_cases h1 : p.1 ∈ A i <;> by_cases h2 : p.2 ∈ A i <;>
        simp [h1, h2, le_of_lt (bivGaussDensity2D_pos hρ p.1 p.2)]
  rw [Measure.volume_eq_prod, integral_prod _ hint_prod]
  rw [integral_gaussian2D_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [integral_gaussian2D_eq, ← integral_const_mul]
  -- Now compare `∫ y : ℝ × ℝ, 1_{A_i}(x) 1_{A_i}(y) bivGaussDensity2D ρ x y` with
  -- `∫ z : ℝ × ℝ, gaussDensity2D x * (gaussDensity2D z * (1_{A_i}(x) 1_{A_i}(ρ x + σ z)))`!
  have hdens_eq : ∀ z : ℝ × ℝ,
      gaussDensity2D x * gaussDensity2D z =
        σ ^ 2 * bivGaussDensity2D ρ x (ρ * x.1 + σ * z.1, ρ * x.2 + σ * z.2) := by
    intro z
    unfold gaussDensity2D bivGaussDensity2D
    rw [hσ2, ← Real.exp_add]
    have hexp : -(x.1 ^ 2 + x.2 ^ 2) / 2 + -(z.1 ^ 2 + z.2 ^ 2) / 2 =
        -((x.1 ^ 2 + x.2 ^ 2) + ((ρ * x.1 + σ * z.1) ^ 2 + (ρ * x.2 + σ * z.2) ^ 2)
          - 2 * ρ * (x.1 * (ρ * x.1 + σ * z.1) + x.2 * (ρ * x.2 + σ * z.2))) / (2 * (1 - ρ ^ 2)) := by
      field_simp [ne_of_gt hs2]
      have h1 : σ ^ 2 * (z.1 ^ 2 + z.2 ^ 2) = (1 - ρ ^ 2) * (z.1 ^ 2 + z.2 ^ 2) := by rw [hσ2]
      nlinarith [h1]
    rw [hexp]
    field_simp [ne_of_gt hs2]
  -- Use 2D Fubini + 1D affine change of variables `y_k = ρ x_k + σ z_k`!
  let F : ℝ × ℝ → ℝ := fun y =>
    (A i).indicator (fun _ => (1 : ℝ)) x * (A i).indicator (fun _ => (1 : ℝ)) y * bivGaussDensity2D ρ x y
  have hF_int : Integrable F volume := by
    have hsub : Integrable (fun y : ℝ × ℝ => bivGaussDensity2D ρ x y) volume := by
      have h1d : Integrable (fun t : ℝ => Real.exp (-(1 / (2 * (1 - ρ ^ 2))) * (t - ρ * x.1) ^ 2)) volume := by
        simpa [sub_eq_add_neg] using (integrable_exp_neg_mul_sq (show 0 < 1 / (2 * (1 - ρ ^ 2)) by positivity)).comp_add_right (-ρ * x.1)
      have h1d2 : Integrable (fun t : ℝ => Real.exp (-(1 / (2 * (1 - ρ ^ 2))) * (t - ρ * x.2) ^ 2)) volume := by
        simpa [sub_eq_add_neg] using (integrable_exp_neg_mul_sq (show 0 < 1 / (2 * (1 - ρ ^ 2)) by positivity)).comp_add_right (-ρ * x.2)
      have hprod := (h1d.mul_prod h1d2).const_mul (gaussDensity2D x / (2 * Real.pi * (1 - ρ ^ 2)))
      refine hprod.congr (Filter.Eventually.of_forall fun y => ?_)
      dsimp only; unfold gaussDensity2D bivGaussDensity2D
      rw [← Real.exp_add, ← Real.exp_add]
      have hnum : -(x.1 ^ 2 + x.2 ^ 2) / 2 + (-(1 / (2 * (1 - ρ ^ 2))) * (y.1 - ρ * x.1) ^ 2 + -(1 / (2 * (1 - ρ ^ 2))) * (y.2 - ρ * x.2) ^ 2) =
          -((x.1 ^ 2 + x.2 ^ 2) + (y.1 ^ 2 + y.2 ^ 2) - 2 * ρ * (x.1 * y.1 + x.2 * y.2)) / (2 * (1 - ρ ^ 2)) := by
        field_simp [ne_of_gt hs2]; ring
      rw [hnum]; field_simp [ne_of_gt hs2]
    refine hsub.mono' ?_ ?_
    · exact (aestronglyMeasurable_const.mul (measurable_const.indicator (hA i)).aestronglyMeasurable).mul
        (by unfold bivGaussDensity2D; fun_prop : Continuous _).aestronglyMeasurable
    · filter_upwards with y
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (bivGaussDensity2D_pos hρ x y)]
      by_cases h1 : x ∈ A i <;> by_cases h2 : y ∈ A i <;> simp [h1, h2, le_of_lt (bivGaussDensity2D_pos hρ x y)]
  have hFz_int : Integrable (fun z : ℝ × ℝ => σ ^ 2 * F (ρ * x.1 + σ * z.1, ρ * x.2 + σ * z.2)) volume := by
    have hrew : (fun z : ℝ × ℝ => σ ^ 2 * F (ρ * x.1 + σ * z.1, ρ * x.2 + σ * z.2)) =
        fun z => gaussDensity2D x * gaussDensity2D z *
          ((A i).indicator (fun _ => (1 : ℝ)) x * (A i).indicator (fun _ => (1 : ℝ)) (ρ * x.1 + σ * z.1, ρ * x.2 + σ * z.2)) := by
      funext z; dsimp only [F]; rw [hdens_eq z]; ring
    rw [hrew]
    refine (integrable_gaussDensity2D.const_mul (gaussDensity2D x)).mono' ?_ ?_
    · have hm : Measurable (fun z : ℝ × ℝ => (A i).indicator (fun _ => (1 : ℝ)) (ρ * x.1 + σ * z.1, ρ * x.2 + σ * z.2)) :=
        (measurable_const.indicator (hA i)).comp (by fun_prop)
      exact (aestronglyMeasurable_const.mul measurable_gaussDensity2D.aestronglyMeasurable).mul
        (aestronglyMeasurable_const.mul hm.aestronglyMeasurable)
    · filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gaussDensity2D_pos x), abs_of_pos (gaussDensity2D_pos z)]
      by_cases h1 : x ∈ A i <;> by_cases h2 : (ρ * x.1 + σ * z.1, ρ * x.2 + σ * z.2) ∈ A i <;>
        simp [h1, h2, mul_nonneg (le_of_lt (gaussDensity2D_pos x)) (le_of_lt (gaussDensity2D_pos z))]
  have hcov_2d : ∫ y : ℝ × ℝ, F y = ∫ z : ℝ × ℝ, σ ^ 2 * F (ρ * x.1 + σ * z.1, ρ * x.2 + σ * z.2) := by
    rw [Measure.volume_eq_prod, integral_prod _ hF_int, integral_prod _ hFz_int]
    have hinner : ∀ y1 : ℝ, ∫ y2 : ℝ, F (y1, y2) = σ * ∫ z2 : ℝ, F (y1, ρ * x.2 + σ * z2) := by
      intro y1
      have hs := Measure.integral_comp_mul_left (g := fun t => F (y1, ρ * x.2 + t)) σ
      rw [abs_of_pos hσ, smul_eq_mul] at hs
      have hadd := integral_add_left_eq_self (fun t => F (y1, t)) (ρ * x.2)
      rw [← hadd]
      have : σ * ∫ z2 : ℝ, F (y1, ρ * x.2 + σ * z2) = σ * (σ⁻¹ * ∫ t : ℝ, F (y1, ρ * x.2 + t)) := by rw [hs]
      rw [this, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hσ), one_mul]
    simp_rw [hinner]
    rw [integral_const_mul]
    have hs1 := Measure.integral_comp_mul_left (g := fun t => ∫ z2 : ℝ, F (ρ * x.1 + t, ρ * x.2 + σ * z2)) σ
    rw [abs_of_pos hσ, smul_eq_mul] at hs1
    have hadd1 := integral_add_left_eq_self (fun t => ∫ z2 : ℝ, F (t, ρ * x.2 + σ * z2)) (ρ * x.1)
    rw [← hadd1]
    have houter : ∫ t : ℝ, ∫ z2 : ℝ, F (ρ * x.1 + t, ρ * x.2 + σ * z2) =
        σ * ∫ z1 : ℝ, ∫ z2 : ℝ, F (ρ * x.1 + σ * z1, ρ * x.2 + σ * z2) := by
      have : σ * ∫ z1 : ℝ, ∫ z2 : ℝ, F (ρ * x.1 + σ * z1, ρ * x.2 + σ * z2) =
          σ * (σ⁻¹ * ∫ t : ℝ, ∫ z2 : ℝ, F (ρ * x.1 + t, ρ * x.2 + σ * z2)) := by rw [hs1]
      rw [this, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hσ), one_mul]
    rw [houter, ← mul_assoc, ← sq, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z1 => ?_)
    rw [← integral_const_mul]
  change ∫ y : ℝ × ℝ, F y = _
  rw [hcov_2d]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only [F]; rw [hdens_eq z]; ring

/-! ## 2. Slice Profile Properties & Polar-Coordinate Reduction of `gaussianNoiseStab2D` -/

private lemma sliceFrac_eq_vol {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (r : ℝ) :
    sliceFrac S r =
      volume.real ({θ : ℝ | (r * Real.cos θ, r * Real.sin θ) ∈ S} ∩ Set.Ioo (-Real.pi) Real.pi) / (2 * Real.pi) := by
  unfold sliceFrac
  let T : Set ℝ := {θ : ℝ | (r * Real.cos θ, r * Real.sin θ) ∈ S}
  have hT : MeasurableSet T := measurableSet_preimage (by fun_prop) hS
  have hrew : (fun θ : ℝ => S.indicator (fun _ => (1 : ℝ)) (r * Real.cos θ, r * Real.sin θ)) =
      T.indicator (fun _ => (1 : ℝ)) := by
    funext θ; by_cases h : θ ∈ T
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (r * Real.cos θ, r * Real.sin θ) ∈ S from h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show (r * Real.cos θ, r * Real.sin θ) ∉ S from h)]
  rw [hrew, setIntegral_indicator hT, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  ring

private lemma isSimplex3_sliceFrac {A : Fin 3 → Set (ℝ × ℝ)} (hA : IsPartition3 A) (r : ℝ) :
    IsSimplex3 (fun i => sliceFrac (A i) r) := by
  constructor
  · intro i
    rw [sliceFrac_eq_vol (hA.meas i) r]
    exact div_nonneg measureReal_nonneg (by positivity)
  · have hsum_ind : ∀ θ : ℝ,
        (A 0).indicator (fun _ => (1 : ℝ)) (r * Real.cos θ, r * Real.sin θ)
        + (A 1).indicator (fun _ => (1 : ℝ)) (r * Real.cos θ, r * Real.sin θ)
        + (A 2).indicator (fun _ => (1 : ℝ)) (r * Real.cos θ, r * Real.sin θ) = 1 := by
      intro θ
      set pt : ℝ × ℝ := (r * Real.cos θ, r * Real.sin θ)
      have hcov : pt ∈ ⋃ i : Fin 3, A i := by rw [hA.cover]; trivial
      rw [Set.mem_iUnion] at hcov
      rcases hcov with ⟨i, hi⟩
      fin_cases i
      · have h1 : pt ∉ A 1 := Set.disjoint_left.mp (hA.disj 0 1 (by decide)) hi
        have h2 : pt ∉ A 2 := Set.disjoint_left.mp (hA.disj 0 2 (by decide)) hi
        simp [hi, h1, h2]
      · have h0 : pt ∉ A 0 := Set.disjoint_left.mp (hA.disj 1 0 (by decide)) hi
        have h2 : pt ∉ A 2 := Set.disjoint_left.mp (hA.disj 1 2 (by decide)) hi
        simp [hi, h0, h2]
      · have h0 : pt ∉ A 0 := Set.disjoint_left.mp (hA.disj 2 0 (by decide)) hi
        have h1 : pt ∉ A 1 := Set.disjoint_left.mp (hA.disj 2 1 (by decide)) hi
        simp [hi, h0, h1]
    have hint : ∀ i : Fin 3, IntegrableOn
        (fun θ : ℝ => (A i).indicator (fun _ => (1 : ℝ)) (r * Real.cos θ, r * Real.sin θ))
        (Set.Ioo (-Real.pi) Real.pi) volume := fun i => by
      have hm : Measurable (fun θ : ℝ => (A i).indicator (fun _ => (1 : ℝ)) (r * Real.cos θ, r * Real.sin θ)) :=
        (measurable_const.indicator (hA.meas i)).comp (by fun_prop)
      refine (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top :
        volume (Set.Ioo (-Real.pi) Real.pi) ≠ ⊤)).mono' hm.aestronglyMeasurable ?_
      filter_upwards with θ
      rw [Real.norm_eq_abs]; by_cases h : (r * Real.cos θ, r * Real.sin θ) ∈ A i <;> simp [h]
    unfold sliceFrac
    have hadd : (∫ θ in Set.Ioo (-Real.pi) Real.pi, (A 0).indicator (fun _ => (1 : ℝ)) (r * Real.cos θ, r * Real.sin θ))
        + (∫ θ in Set.Ioo (-Real.pi) Real.pi, (A 1).indicator (fun _ => (1 : ℝ)) (r * Real.cos θ, r * Real.sin θ))
        + (∫ θ in Set.Ioo (-Real.pi) Real.pi, (A 2).indicator (fun _ => (1 : ℝ)) (r * Real.cos θ, r * Real.sin θ)) =
        2 * Real.pi := by
      have h01 : IntegrableOn (fun θ => (A 0).indicator (fun _ => (1 : ℝ)) (r * Real.cos θ, r * Real.sin θ) +
          (A 1).indicator (fun _ => (1 : ℝ)) (r * Real.cos θ, r * Real.sin θ)) (Set.Ioo (-Real.pi) Real.pi) volume :=
        (hint 0).add (hint 1)
      rw [← integral_add (hint 0) (hint 1), ← integral_add h01 (hint 2)]
      have h1 : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          ((A 0).indicator (fun _ => (1 : ℝ)) (r * Real.cos θ, r * Real.sin θ) +
           (A 1).indicator (fun _ => (1 : ℝ)) (r * Real.cos θ, r * Real.sin θ) +
           (A 2).indicator (fun _ => (1 : ℝ)) (r * Real.cos θ, r * Real.sin θ)) =
          ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioo fun θ _ => hsum_ind θ
      rw [h1, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
      ring
    have h2pi : (2 * Real.pi) ≠ 0 := by positivity
    calc (1 / (2 * Real.pi)) * (∫ θ in Set.Ioo (-Real.pi) Real.pi, (A 0).indicator (fun _ => (1 : ℝ)) (r * Real.cos θ, r * Real.sin θ))
        + (1 / (2 * Real.pi)) * (∫ θ in Set.Ioo (-Real.pi) Real.pi, (A 1).indicator (fun _ => (1 : ℝ)) (r * Real.cos θ, r * Real.sin θ))
        + (1 / (2 * Real.pi)) * (∫ θ in Set.Ioo (-Real.pi) Real.pi, (A 2).indicator (fun _ => (1 : ℝ)) (r * Real.cos θ, r * Real.sin θ))
        = (1 / (2 * Real.pi)) * ((∫ θ in Set.Ioo (-Real.pi) Real.pi, (A 0).indicator (fun _ => (1 : ℝ)) (r * Real.cos θ, r * Real.sin θ))
          + (∫ θ in Set.Ioo (-Real.pi) Real.pi, (A 1).indicator (fun _ => (1 : ℝ)) (r * Real.cos θ, r * Real.sin θ))
          + (∫ θ in Set.Ioo (-Real.pi) Real.pi, (A 2).indicator (fun _ => (1 : ℝ)) (r * Real.cos θ, r * Real.sin θ))) := by ring
      _ = (1 / (2 * Real.pi)) * (2 * Real.pi) := by rw [hadd]
      _ = 1 := by field_simp [h2pi]

private lemma aestronglyMeasurable_sliceFrac {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    AEStronglyMeasurable (sliceFrac S) rayleighMeas := by
  unfold sliceFrac
  have hm : Measurable (fun p : ℝ × ℝ => S.indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) :=
    (measurable_const.indicator hS).comp (by fun_prop)
  have hsm : StronglyMeasurable (fun r : ℝ =>
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, S.indicator (fun _ => (1 : ℝ)) (r * Real.cos θ, r * Real.sin θ)) :=
    hm.stronglyMeasurable.integral_prod_right'
  exact aestronglyMeasurable_const.mul hsm.aestronglyMeasurable

/-- Exact polar-coordinate double-integral representation of `gaussianNoiseStab2D ρ A` for ALL `|ρ| < 1`. -/
theorem gaussianNoiseStab2D_eq_polar {ρ : ℝ} (hρ : ρ ^ 2 < 1)
    {A : Fin 3 → Set (ℝ × ℝ)} (hA : ∀ i, MeasurableSet (A i)) :
    gaussianNoiseStab2D ρ A =
      ∫ p : ℝ × ℝ, W_ou ρ p.1 p.2 *
        (∑ i : Fin 3,
          (1 / (2 * Real.pi) ^ 2) *
            ∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
              (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
              (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
              Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂)))
      ∂(rayleighMeas.prod rayleighMeas) := by
  have hs2 : 0 < 1 - ρ ^ 2 := by linarith
  have h2pi_ne : (2 * Real.pi) ≠ 0 := by positivity
  -- Helper: dominating function `W_ou ρ r s * exp(|ρ| r s / (1 - ρ²))` is integrable on `rayleighMeas × rayleighMeas`!
  have hdom_ray : Integrable (fun p : ℝ × ℝ =>
      W_ou ρ p.1 p.2 * Real.exp (|ρ| * p.1 * p.2 / (1 - ρ ^ 2))) (rayleighMeas.prod rayleighMeas) := by
    have habs_lt : |ρ| < 1 := sq_lt_one_iff_abs_lt_one.mp hρ
    set c0 : ℝ := 1 / (2 * (1 + |ρ|))
    have hc0 : 0 < c0 := by positivity
    have h1d : Integrable (fun r : ℝ => Real.exp ((|ρ| - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2)) rayleighMeas := by
      unfold rayleighMeas
      rw [integrable_withDensity_iff (measurable_rayleighWeight_2d.ennreal_ofReal)
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hpos : Integrable (fun r : ℝ => r * Real.exp (-c0 * r ^ 2)) (volume.restrict (Set.Ioi 0)) := by
        have hb := (integrable_rpow_mul_exp_neg_mul_sq hc0 (show (-1 : ℝ) < (1 : ℝ) by norm_num)).integrableOn (s := Set.Ioi 0)
        refine hb.congr_fun (fun r _ => by dsimp only; rw [Real.rpow_one]) measurableSet_Ioi
      refine hpos.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      unfold rayleighWeight
      rw [ENNReal.toReal_ofReal (by positivity)]
      have hexp : Real.exp ((|ρ| - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2) * Real.exp (-r ^ 2 / 2) =
          Real.exp (-c0 * r ^ 2) := by
        rw [← Real.exp_add]; congr 1
        dsimp only [c0]
        have h1 : 1 - ρ ^ 2 = (1 - |ρ|) * (1 + |ρ|) := by nlinarith [sq_abs ρ]
        have h2 : |ρ| - ρ ^ 2 = |ρ| * (1 - |ρ|) := by nlinarith [sq_abs ρ]
        have hne1 : 1 - |ρ| ≠ 0 := by linarith
        have hne2 : 1 + |ρ| ≠ 0 := by positivity
        rw [h1, h2]; field_simp [hne1, hne2]; ring
      calc r * Real.exp (-c0 * r ^ 2)
          = r * (Real.exp ((|ρ| - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2) * Real.exp (-r ^ 2 / 2)) := by rw [hexp]
        _ = Real.exp ((|ρ| - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2) * (r * Real.exp (-r ^ 2 / 2)) := by ring
    have hprod := (h1d.mul_prod h1d).const_mul (1 / (1 - ρ ^ 2))
    refine hprod.mono' (by unfold W_ou; fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards with p
    have hW_nn : 0 ≤ W_ou ρ p.1 p.2 := by unfold W_ou; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hW_nn (le_of_lt (Real.exp_pos _)))]
    unfold W_ou
    have hle : -(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) + |ρ| * p.1 * p.2 / (1 - ρ ^ 2) ≤
        (|ρ| - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2 + (|ρ| - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2 := by
      have hsq : 0 ≤ |ρ| * (p.1 - p.2) ^ 2 / (2 * (1 - ρ ^ 2)) := by positivity
      have heq : (|ρ| - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2 + (|ρ| - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2
          - (-(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) + |ρ| * p.1 * p.2 / (1 - ρ ^ 2))
          = |ρ| * (p.1 - p.2) ^ 2 / (2 * (1 - ρ ^ 2)) := by
        field_simp [ne_of_gt hs2]; ring
      linarith
    calc Real.exp (-ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2) / (2 * (1 - ρ ^ 2))) / (1 - ρ ^ 2) * Real.exp (|ρ| * p.1 * p.2 / (1 - ρ ^ 2))
        = (1 / (1 - ρ ^ 2)) * Real.exp (-(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) + |ρ| * p.1 * p.2 / (1 - ρ ^ 2)) := by
          rw [Real.exp_add, show -(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) = -ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2) / (2 * (1 - ρ ^ 2)) by ring]; ring
      _ ≤ (1 / (1 - ρ ^ 2)) * Real.exp ((|ρ| - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2 + (|ρ| - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity)
      _ = (1 / (1 - ρ ^ 2)) * (Real.exp ((|ρ| - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2) * Real.exp ((|ρ| - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2)) := by
          rw [Real.exp_add]
  -- Prove the polar identity color-by-color for each `i : Fin 3`!
  let termColor : Fin 3 → ℝ × ℝ → ℝ := fun i p =>
    W_ou ρ p.1 p.2 *
      ((1 / (2 * Real.pi) ^ 2) *
        ∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
          (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
          (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
          Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂)))
  have hcolor_int : ∀ i : Fin 3, Integrable (termColor i) (rayleighMeas.prod rayleighMeas) := by
    intro i
    have hm_inner : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        (A i).indicator (fun _ => (1 : ℝ)) (q.1.1 * Real.cos q.2.1, q.1.1 * Real.sin q.2.1) *
        (A i).indicator (fun _ => (1 : ℝ)) (q.1.2 * Real.cos q.2.2, q.1.2 * Real.sin q.2.2) *
        Real.exp ((ρ * q.1.1 * q.1.2 / (1 - ρ ^ 2)) * Real.cos (q.2.1 - q.2.2))) :=
      (((measurable_const.indicator (hA i)).comp (by fun_prop)).mul
        ((measurable_const.indicator (hA i)).comp (by fun_prop))).mul (by fun_prop)
    have hsm_1 : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ =>
        ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
          (A i).indicator (fun _ => (1 : ℝ)) (q.1.1 * Real.cos q.2, q.1.1 * Real.sin q.2) *
          (A i).indicator (fun _ => (1 : ℝ)) (q.1.2 * Real.cos θ₂, q.1.2 * Real.sin θ₂) *
          Real.exp ((ρ * q.1.1 * q.1.2 / (1 - ρ ^ 2)) * Real.cos (q.2 - θ₂))) := by
      have hm' : Measurable (fun r : ((ℝ × ℝ) × ℝ) × ℝ =>
          (A i).indicator (fun _ => (1 : ℝ)) (r.1.1.1 * Real.cos r.1.2, r.1.1.1 * Real.sin r.1.2) *
          (A i).indicator (fun _ => (1 : ℝ)) (r.1.1.2 * Real.cos r.2, r.1.1.2 * Real.sin r.2) *
          Real.exp ((ρ * r.1.1.1 * r.1.1.2 / (1 - ρ ^ 2)) * Real.cos (r.1.2 - r.2))) :=
        (((measurable_const.indicator (hA i)).comp (by fun_prop)).mul
          ((measurable_const.indicator (hA i)).comp (by fun_prop))).mul (by fun_prop)
      exact hm'.stronglyMeasurable.integral_prod_right'
    have hsm_2 : StronglyMeasurable (fun p : ℝ × ℝ =>
        ∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
          (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
          (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
          Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂))) :=
      hsm_1.integral_prod_right'
    have hsm_all : AEStronglyMeasurable (termColor i) (rayleighMeas.prod rayleighMeas) :=
      ((by unfold W_ou; fun_prop : Continuous _).aestronglyMeasurable).mul
        (aestronglyMeasurable_const.mul hsm_2.aestronglyMeasurable)
    have hpos_ae : ∀ᵐ r ∂rayleighMeas, 0 < r := by
      unfold rayleighMeas
      exact ae_iff.mpr (withDensity_absolutelyContinuous _ _ (ae_iff.mp (ae_restrict_mem measurableSet_Ioi)))
    have hpos_prod : ∀ᵐ p : ℝ × ℝ ∂(rayleighMeas.prod rayleighMeas), 0 < p.1 ∧ 0 < p.2 :=
      (Measure.quasiMeasurePreserving_fst.ae hpos_ae).and (Measure.quasiMeasurePreserving_snd.ae hpos_ae)
    refine hdom_ray.mono' hsm_all ?_
    filter_upwards [hpos_prod] with p hp
    have hp1 : 0 < p.1 := hp.1; have hp2 : 0 < p.2 := hp.2
    have hW_nn : 0 ≤ W_ou ρ p.1 p.2 := by unfold W_ou; positivity
    dsimp only [termColor]
    have hexp_le : ∀ θ₁ θ₂ : ℝ,
        Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂)) ≤
          Real.exp (|ρ| * p.1 * p.2 / (1 - ρ ^ 2)) := fun θ₁ θ₂ => by
      apply Real.exp_le_exp.mpr
      calc (ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂)
          ≤ |(ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂)| := le_abs_self _
        _ = |ρ * p.1 * p.2 / (1 - ρ ^ 2)| * |Real.cos (θ₁ - θ₂)| := abs_mul _ _
        _ ≤ |ρ * p.1 * p.2 / (1 - ρ ^ 2)| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
        _ = |ρ| * p.1 * p.2 / (1 - ρ ^ 2) := by
            rw [mul_one, abs_div, abs_mul, abs_mul, abs_of_pos hp1, abs_of_pos hp2, abs_of_pos hs2]
    have hIoo_nn : ∀ θ₁ : ℝ, 0 ≤ ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
        (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
        (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
        Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂)) := fun θ₁ =>
      setIntegral_nonneg measurableSet_Ioo fun θ₂ _ => by
        have h1 : 0 ≤ (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) :=
          Set.indicator_nonneg (fun _ _ => zero_le_one) _
        have h2 : 0 ≤ (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) :=
          Set.indicator_nonneg (fun _ _ => zero_le_one) _
        positivity
    have hIoo_le : ∀ θ₁ : ℝ, (∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
        (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
        (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
        Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂))) ≤
        (2 * Real.pi) * Real.exp (|ρ| * p.1 * p.2 / (1 - ρ ^ 2)) := fun θ₁ => by
      have hint2 : IntegrableOn (fun θ₂ =>
          (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
          (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
          Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂))) (Set.Ioo (-Real.pi) Real.pi) volume := by
        have hm : Measurable (fun θ₂ =>
            (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
            (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
            Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂))) :=
          (measurable_const.mul ((measurable_const.indicator (hA i)).comp (by fun_prop))).mul (by fun_prop)
        refine (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top :
          volume (Set.Ioo (-Real.pi) Real.pi) ≠ ⊤) (C := Real.exp (|ρ| * p.1 * p.2 / (1 - ρ ^ 2)))).mono' hm.aestronglyMeasurable ?_
        filter_upwards with θ₂
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        by_cases h1 : (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) ∈ A i <;>
        by_cases h2 : (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) ∈ A i <;>
        simp [h1, h2, hexp_le θ₁ θ₂, le_of_lt (Real.exp_pos _)]
      have hm := setIntegral_mono_on hint2
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        measurableSet_Ioo fun θ₂ _ => by
          by_cases h1 : (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) ∈ A i <;>
          by_cases h2 : (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) ∈ A i <;>
          simp [h1, h2, hexp_le θ₁ θ₂, le_of_lt (Real.exp_pos _)]
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])] at hm
      linarith
    have houter_nn : 0 ≤ ∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
        (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
        (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
        Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂)) :=
      setIntegral_nonneg measurableSet_Ioo fun θ₁ _ => hIoo_nn θ₁
    have houter_le : (∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
        (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
        (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
        Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂))) ≤
        (2 * Real.pi) ^ 2 * Real.exp (|ρ| * p.1 * p.2 / (1 - ρ ^ 2)) := by
      have hint1 : IntegrableOn (fun θ₁ => ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
          (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
          (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
          Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂))) (Set.Ioo (-Real.pi) Real.pi) volume := by
        have hsm' : StronglyMeasurable (fun θ₁ : ℝ => ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
            (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
            (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
            Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂))) := by
          have hm : Measurable (fun q : ℝ × ℝ =>
              (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos q.1, p.1 * Real.sin q.1) *
              (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos q.2, p.2 * Real.sin q.2) *
              Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (q.1 - q.2))) :=
            (((measurable_const.indicator (hA i)).comp (by fun_prop)).mul
              ((measurable_const.indicator (hA i)).comp (by fun_prop))).mul (by fun_prop)
          exact hm.stronglyMeasurable.integral_prod_right'
        refine (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top :
          volume (Set.Ioo (-Real.pi) Real.pi) ≠ ⊤) (C := (2 * Real.pi) * Real.exp (|ρ| * p.1 * p.2 / (1 - ρ ^ 2)))).mono'
          hsm'.aestronglyMeasurable ?_
        filter_upwards with θ₁
        rw [Real.norm_eq_abs, abs_of_nonneg (hIoo_nn θ₁)]
        exact hIoo_le θ₁
      have hm := setIntegral_mono_on hint1
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        measurableSet_Ioo fun θ₁ _ => hIoo_le θ₁
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])] at hm
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hW_nn, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi) ^ 2),
        abs_of_nonneg houter_nn]
    have hfac : (1 / (2 * Real.pi) ^ 2) * (∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
        (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
        (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
        Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂))) ≤
        Real.exp (|ρ| * p.1 * p.2 / (1 - ρ ^ 2)) := by
      calc (1 / (2 * Real.pi) ^ 2) * _
          ≤ (1 / (2 * Real.pi) ^ 2) * ((2 * Real.pi) ^ 2 * Real.exp (|ρ| * p.1 * p.2 / (1 - ρ ^ 2))) :=
            mul_le_mul_of_nonneg_left houter_le (by positivity)
        _ = Real.exp (|ρ| * p.1 * p.2 / (1 - ρ ^ 2)) := by field_simp [h2pi_ne]
    exact mul_le_mul_of_nonneg_left hfac hW_nn
  have hcolor_eq : ∀ i : Fin 3,
      (∫ p : (ℝ × ℝ) × (ℝ × ℝ),
        (A i).indicator (fun _ => (1 : ℝ)) p.1 * (A i).indicator (fun _ => (1 : ℝ)) p.2 *
          bivGaussDensity2D ρ p.1 p.2) =
      ∫ p : ℝ × ℝ, termColor i p ∂(rayleighMeas.prod rayleighMeas) := by
    intro i
    have hint_xy : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        (A i).indicator (fun _ => (1 : ℝ)) p.1 * (A i).indicator (fun _ => (1 : ℝ)) p.2 *
          bivGaussDensity2D ρ p.1 p.2) volume := by
      refine (integrable_bivGaussDensity2D hρ).mono' ?_ ?_
      · exact (((measurable_const.indicator (hA i)).comp measurable_fst).aestronglyMeasurable.mul
          ((measurable_const.indicator (hA i)).comp measurable_snd).aestronglyMeasurable).mul
          (by unfold bivGaussDensity2D; fun_prop : Continuous _).aestronglyMeasurable
      · filter_upwards with p
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (bivGaussDensity2D_pos hρ p.1 p.2)]
        by_cases h1 : p.1 ∈ A i <;> by_cases h2 : p.2 ∈ A i <;>
          simp [h1, h2, le_of_lt (bivGaussDensity2D_pos hρ p.1 p.2)]
    -- Apply `integral_prod` then `integral_comp_polarCoord_symm` in `x` and `y`!
    rw [Measure.volume_eq_prod, integral_prod _ hint_xy]
    rw [← integral_comp_polarCoord_symm]
    have hinner_polar : ∀ q1 : ℝ × ℝ,
        q1.1 • (∫ y : ℝ × ℝ, (A i).indicator (fun _ => (1 : ℝ)) (polarCoord.symm q1) *
            (A i).indicator (fun _ => (1 : ℝ)) y * bivGaussDensity2D ρ (polarCoord.symm q1) y) =
        ∫ q2 in polarCoord.target,
          q1.1 * q2.1 * ((A i).indicator (fun _ => (1 : ℝ)) (polarCoord.symm q1) *
            (A i).indicator (fun _ => (1 : ℝ)) (polarCoord.symm q2) *
            bivGaussDensity2D ρ (polarCoord.symm q1) (polarCoord.symm q2)) := by
      intro q1
      rw [← integral_comp_polarCoord_symm, smul_eq_mul, ← integral_const_mul]
      refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun q2 _ => ?_
      simp only [smul_eq_mul]; ring
    have hstep1 : ∫ q1 in polarCoord.target, q1.1 • (∫ y : ℝ × ℝ,
          (A i).indicator (fun _ => (1 : ℝ)) (polarCoord.symm q1) *
          (A i).indicator (fun _ => (1 : ℝ)) y * bivGaussDensity2D ρ (polarCoord.symm q1) y) =
        ∫ q1 in polarCoord.target, ∫ q2 in polarCoord.target,
          rayleighWeight q1.1 * rayleighWeight q2.1 * W_ou ρ q1.1 q2.1 *
            ((1 / (2 * Real.pi) ^ 2) *
              ((A i).indicator (fun _ => (1 : ℝ)) (q1.1 * Real.cos q1.2, q1.1 * Real.sin q1.2) *
               (A i).indicator (fun _ => (1 : ℝ)) (q2.1 * Real.cos q2.2, q2.1 * Real.sin q2.2) *
               Real.exp ((ρ * q1.1 * q2.1 / (1 - ρ ^ 2)) * Real.cos (q1.2 - q2.2)))) := by
      refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun q1 _ => ?_
      rw [hinner_polar q1]
      refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun q2 _ => ?_
      simp only [polarCoord_symm_apply]
      have hpf := polar_factor_eq (ρ := ρ) (r := q1.1) (s := q2.1) (θ₁ := q1.2) (θ₂ := q2.2) (ne_of_gt hs2)
      linarith [hpf]
    rw [hstep1]
    -- Now use 4D Fubini on `((Ioi 0 × Ioo (-π) π) × (Ioi 0 × Ioo (-π) π))` to group `(r, s)` outside `(θ₁, θ₂)`!
    let G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q =>
      rayleighWeight q.1.1 * rayleighWeight q.2.1 * W_ou ρ q.1.1 q.2.1 *
        ((1 / (2 * Real.pi) ^ 2) *
          ((A i).indicator (fun _ => (1 : ℝ)) (q.1.1 * Real.cos q.1.2, q.1.1 * Real.sin q.1.2) *
           (A i).indicator (fun _ => (1 : ℝ)) (q.2.1 * Real.cos q.2.2, q.2.1 * Real.sin q.2.2) *
           Real.exp ((ρ * q.1.1 * q.2.1 / (1 - ρ ^ 2)) * Real.cos (q.1.2 - q.2.2))))
    -- Show `G` is integrable on `(volume.restrict polarCoord.target).prod (volume.restrict polarCoord.target)`!
    have hG_int : Integrable G ((volume.restrict polarCoord.target).prod (volume.restrict polarCoord.target)) := by
      -- Bound by `rayleighWeight q.1.1 * rayleighWeight q.2.1 * W_ou ρ q.1.1 q.2.1 * exp(|ρ| q.1.1 q.2.1 / (1-ρ²)) / (2π)²`!
      have hdom_4d : Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
          (1 / (2 * Real.pi) ^ 2) * (rayleighWeight q.1.1 * rayleighWeight q.2.1 *
            (W_ou ρ q.1.1 q.2.1 * Real.exp (|ρ| * q.1.1 * q.2.1 / (1 - ρ ^ 2)))))
          ((volume.restrict polarCoord.target).prod (volume.restrict polarCoord.target)) := by
        -- Factor via `hdom_ray`! First prove `hdom_ray` as `IntegrableOn` on `Ioi 0 ×ˢ Ioi 0`!
        have hdom_rs : Integrable (fun p : ℝ × ℝ =>
            rayleighWeight p.1 * rayleighWeight p.2 * (W_ou ρ p.1 p.2 * Real.exp (|ρ| * p.1 * p.2 / (1 - ρ ^ 2))))
            ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
          have hprod_eq : rayleighMeas.prod rayleighMeas =
              ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))).withDensity
                (fun p => ENNReal.ofReal (rayleighWeight p.1 * rayleighWeight p.2)) := by
            refine Measure.ext_prod fun {s t} hs ht => ?_
            rw [Measure.prod_prod, withDensity_apply _ (hs.prod ht)]
            have h1 : rayleighMeas s = ∫⁻ r in Set.Ioi (0 : ℝ), s.indicator (fun r => ENNReal.ofReal (rayleighWeight r)) r := by
              unfold rayleighMeas; rw [withDensity_apply _ hs, lintegral_indicator hs]
            have h2 : rayleighMeas t = ∫⁻ r in Set.Ioi (0 : ℝ), t.indicator (fun r => ENNReal.ofReal (rayleighWeight r)) r := by
              unfold rayleighMeas; rw [withDensity_apply _ ht, lintegral_indicator ht]
            rw [h1, h2, ← lintegral_prod_mul (measurable_rayleighWeight_2d.ennreal_ofReal.indicator hs).aemeasurable
                (measurable_rayleighWeight_2d.ennreal_ofReal.indicator ht).aemeasurable,
                ← lintegral_indicator (hs.prod ht)]
            refine lintegral_congr_ae ?_
            have hae := (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
              (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
            filter_upwards [hae] with p hp
            have hr1 : 0 ≤ rayleighWeight p.1 := by unfold rayleighWeight; exact mul_nonneg (le_of_lt hp.1) (le_of_lt (Real.exp_pos _))
            by_cases hp1 : p.1 ∈ s <;> by_cases hp2 : p.2 ∈ t
            · simp only [Set.indicator_of_mem hp1, Set.indicator_of_mem hp2, Set.indicator_of_mem (Set.mk_mem_prod hp1 hp2)]
              rw [ENNReal.ofReal_mul hr1]
            · simp [hp1, hp2]
            · simp [hp1, hp2]
            · simp [hp1, hp2]
          rw [hprod_eq, integrable_withDensity_iff
              ((measurable_rayleighWeight_2d.comp measurable_fst).mul (measurable_rayleighWeight_2d.comp measurable_snd)).ennreal_ofReal
              (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hdom_ray
          refine hdom_ray.congr ?_
          have hae := (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
            (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
          filter_upwards [hae] with p hp
          have hr1 : 0 ≤ rayleighWeight p.1 := by unfold rayleighWeight; exact mul_nonneg (le_of_lt hp.1) (le_of_lt (Real.exp_pos _))
          have hr2 : 0 ≤ rayleighWeight p.2 := by unfold rayleighWeight; exact mul_nonneg (le_of_lt hp.2) (le_of_lt (Real.exp_pos _))
          dsimp only; rw [ENNReal.toReal_ofReal (mul_nonneg hr1 hr2)]; ring
        -- Pull back `hdom_rs` along the measure-preserving map `((r, θ₁), (s, θ₂)) ↦ ((r, s), (θ₁, θ₂))`!
        let μR : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
        let μT : Measure ℝ := volume.restrict (Set.Ioo (-Real.pi) Real.pi)
        have : IsFiniteMeasure μT := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
        have hdom_4 := (hdom_rs.mul_prod (integrable_const (μ := μT.prod μT) (1 / (2 * Real.pi) ^ 2)))
        let e : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) := MeasurableEquiv.prodProdProdComm ℝ ℝ ℝ ℝ
        have hmp : MeasurePreserving e ((μR.prod μT).prod (μR.prod μT)) ((μR.prod μR).prod (μT.prod μT)) :=
          Measure.measurePreserving_prodProdProdComm μR μT μR μT
        have htarget_eq : volume.restrict polarCoord.target = μR.prod μT := by
          rw [polarCoord_target, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_restrict]
        rw [htarget_eq]
        refine (hdom_4.comp_measurePreserving hmp).congr (Filter.Eventually.of_forall fun q => ?_)
        dsimp only [Function.comp, e, MeasurableEquiv.prodProdProdComm]; ring
      have hG_m : AEStronglyMeasurable G ((volume.restrict polarCoord.target).prod (volume.restrict polarCoord.target)) := by
        have hm : Measurable G := by
          unfold G W_ou
          exact ((((measurable_rayleighWeight_2d.comp (measurable_fst.comp measurable_fst)).mul
            (measurable_rayleighWeight_2d.comp (measurable_fst.comp measurable_snd))).mul (by fun_prop)).mul
            (measurable_const.mul ((((measurable_const.indicator (hA i)).comp (by fun_prop)).mul
              ((measurable_const.indicator (hA i)).comp (by fun_prop))).mul (by fun_prop))))
        exact hm.aestronglyMeasurable
      refine hdom_4d.mono' hG_m ?_
      have hae1 := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem polarCoord.open_target.measurableSet)
      have hae2 := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem polarCoord.open_target.measurableSet)
      filter_upwards [hae1.and hae2] with q hq
      have hr1 : 0 < q.1.1 := hq.1.1; have hr2 : 0 < q.2.1 := hq.2.1
      have hrw1 : 0 ≤ rayleighWeight q.1.1 := by unfold rayleighWeight; positivity
      have hrw2 : 0 ≤ rayleighWeight q.2.1 := by unfold rayleighWeight; positivity
      have hW_nn : 0 ≤ W_ou ρ q.1.1 q.2.1 := by unfold W_ou; positivity
      dsimp only [G]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg hrw1, abs_of_nonneg hrw2, abs_of_nonneg hW_nn,
          abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi) ^ 2), abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp ((ρ * q.1.1 * q.2.1 / (1 - ρ ^ 2)) * Real.cos (q.1.2 - q.2.2)) ≤
          Real.exp (|ρ| * q.1.1 * q.2.1 / (1 - ρ ^ 2)) := by
        apply Real.exp_le_exp.mpr
        calc (ρ * q.1.1 * q.2.1 / (1 - ρ ^ 2)) * Real.cos (q.1.2 - q.2.2)
            ≤ |(ρ * q.1.1 * q.2.1 / (1 - ρ ^ 2)) * Real.cos (q.1.2 - q.2.2)| := le_abs_self _
          _ = |ρ * q.1.1 * q.2.1 / (1 - ρ ^ 2)| * |Real.cos (q.1.2 - q.2.2)| := abs_mul _ _
          _ ≤ |ρ * q.1.1 * q.2.1 / (1 - ρ ^ 2)| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
          _ = |ρ| * q.1.1 * q.2.1 / (1 - ρ ^ 2) := by
              rw [mul_one, abs_div, abs_mul, abs_mul, abs_of_pos hr1, abs_of_pos hr2, abs_of_pos hs2]
      by_cases h1 : (q.1.1 * Real.cos q.1.2, q.1.1 * Real.sin q.1.2) ∈ A i <;>
      by_cases h2 : (q.2.1 * Real.cos q.2.2, q.2.1 * Real.sin q.2.2) ∈ A i
      · simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, abs_one, one_mul]
        calc rayleighWeight q.1.1 * rayleighWeight q.2.1 * W_ou ρ q.1.1 q.2.1 *
              (1 / (2 * Real.pi) ^ 2 * Real.exp (ρ * q.1.1 * q.2.1 / (1 - ρ ^ 2) * Real.cos (q.1.2 - q.2.2)))
            = 1 / (2 * Real.pi) ^ 2 * (rayleighWeight q.1.1 * rayleighWeight q.2.1 *
                (W_ou ρ q.1.1 q.2.1 * Real.exp (ρ * q.1.1 * q.2.1 / (1 - ρ ^ 2) * Real.cos (q.1.2 - q.2.2)))) := by ring
          _ ≤ 1 / (2 * Real.pi) ^ 2 * (rayleighWeight q.1.1 * rayleighWeight q.2.1 *
                (W_ou ρ q.1.1 q.2.1 * Real.exp (|ρ| * q.1.1 * q.2.1 / (1 - ρ ^ 2)))) := by
              gcongr
      · simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, abs_zero, mul_zero, zero_mul]; positivity
      · simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, abs_zero, zero_mul, mul_zero]; positivity
      · simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, abs_zero, zero_mul, mul_zero]; positivity
    -- Combine `(q1, q2)` via `integral_prod`, apply `MeasurePreserving.integral_comp'` with `prodProdProdComm`, then split!
    let μR : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
    let μT : Measure ℝ := volume.restrict (Set.Ioo (-Real.pi) Real.pi)
    have : IsFiniteMeasure μT := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have htarget_eq : volume.restrict polarCoord.target = μR.prod μT := by
      rw [polarCoord_target, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_restrict]
    change ∫ q1 in polarCoord.target, ∫ q2 in polarCoord.target, G (q1, q2) = _
    rw [← integral_prod _ hG_int]
    let e : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) := MeasurableEquiv.prodProdProdComm ℝ ℝ ℝ ℝ
    have hmp : MeasurePreserving e ((μR.prod μT).prod (μR.prod μT)) ((μR.prod μR).prod (μT.prod μT)) :=
      Measure.measurePreserving_prodProdProdComm μR μT μR μT
    have hG_int' : Integrable (fun q => G (e.symm q)) ((μR.prod μR).prod (μT.prod μT)) := by
      have hmp_symm : MeasurePreserving e.symm ((μR.prod μR).prod (μT.prod μT)) ((μR.prod μT).prod (μR.prod μT)) :=
        hmp.symm e
      rw [htarget_eq] at hG_int
      exact hG_int.comp_measurePreserving hmp_symm
    rw [htarget_eq, ← hmp.integral_comp' (g := fun q => G (e.symm q))]
    have hcongr_e : (fun x : (ℝ × ℝ) × (ℝ × ℝ) => G (e.symm (e x))) = G := by funext x; simp
    rw [integral_prod _ hG_int']
    -- Now rewrite `∫ p ∂(μR.prod μR), (∫ θ ∂(μT.prod μT), G (e.symm (p, θ)))` into `∫ p ∂(rayleighMeas.prod rayleighMeas), termColor i p`!
    have hprod_eq : rayleighMeas.prod rayleighMeas =
        (μR.prod μR).withDensity (fun p => ENNReal.ofReal (rayleighWeight p.1 * rayleighWeight p.2)) := by
      refine Measure.ext_prod fun {s t} hs ht => ?_
      rw [Measure.prod_prod, withDensity_apply _ (hs.prod ht)]
      have h1 : rayleighMeas s = ∫⁻ r ∂μR, s.indicator (fun r => ENNReal.ofReal (rayleighWeight r)) r := by
        unfold rayleighMeas; rw [withDensity_apply _ hs, lintegral_indicator hs]
      have h2 : rayleighMeas t = ∫⁻ r ∂μR, t.indicator (fun r => ENNReal.ofReal (rayleighWeight r)) r := by
        unfold rayleighMeas; rw [withDensity_apply _ ht, lintegral_indicator ht]
      rw [h1, h2, ← lintegral_prod_mul (measurable_rayleighWeight_2d.ennreal_ofReal.indicator hs).aemeasurable
          (measurable_rayleighWeight_2d.ennreal_ofReal.indicator ht).aemeasurable,
          ← lintegral_indicator (hs.prod ht)]
      refine lintegral_congr_ae ?_
      have hae := (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
      filter_upwards [hae] with p hp
      have hr1 : 0 ≤ rayleighWeight p.1 := by unfold rayleighWeight; exact mul_nonneg (le_of_lt hp.1) (le_of_lt (Real.exp_pos _))
      by_cases hp1 : p.1 ∈ s <;> by_cases hp2 : p.2 ∈ t
      · simp only [Set.indicator_of_mem hp1, Set.indicator_of_mem hp2, Set.indicator_of_mem (Set.mk_mem_prod hp1 hp2)]
        rw [ENNReal.ofReal_mul hr1]
      · simp [hp1, hp2]
      · simp [hp1, hp2]
      · simp [hp1, hp2]
    rw [hprod_eq, integral_withDensity_eq_integral_toReal_smul
        ((measurable_rayleighWeight_2d.comp measurable_fst).mul (measurable_rayleighWeight_2d.comp measurable_snd)).ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hae_rs := (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
    refine integral_congr_ae ?_
    filter_upwards [hae_rs, hG_int'.prod_right_ae] with p hp hθ_int
    have hr1 : 0 ≤ rayleighWeight p.1 := by unfold rayleighWeight; exact mul_nonneg (le_of_lt hp.1) (le_of_lt (Real.exp_pos _))
    have hr2 : 0 ≤ rayleighWeight p.2 := by unfold rayleighWeight; exact mul_nonneg (le_of_lt hp.2) (le_of_lt (Real.exp_pos _))
    rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg hr1 hr2), integral_prod _ hθ_int]
    dsimp only [termColor, G, e, MeasurableEquiv.prodProdProdComm]
    have hfactor : ∀ θ₁ : ℝ, (∫ θ₂ : ℝ, rayleighWeight p.1 * rayleighWeight p.2 * W_ou ρ p.1 p.2 *
        (1 / (2 * Real.pi) ^ 2 *
          ((A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
           (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
           Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2) * Real.cos (θ₁ - θ₂)))) ∂μT) =
        (rayleighWeight p.1 * rayleighWeight p.2 * W_ou ρ p.1 p.2 * (1 / (2 * Real.pi) ^ 2)) *
        ∫ θ₂ : ℝ, (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
          (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
          Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2) * Real.cos (θ₁ - θ₂)) ∂μT := by
      intro θ₁
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ₂ => by ring)
    simp_rw [hfactor]
    rw [integral_const_mul]
    ring
  -- Sum over `i : Fin 3`!
  unfold gaussianNoiseStab2D
  simp_rw [hcolor_eq]
  simp only [Fin.sum_univ_three]
  have h01 : Integrable (fun p : ℝ × ℝ => termColor 0 p + termColor 1 p) (rayleighMeas.prod rayleighMeas) :=
    (hcolor_int 0).add (hcolor_int 1)
  rw [← integral_add (hcolor_int 0) (hcolor_int 1), ← integral_add h01 (hcolor_int 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only [termColor]; ring

/-! ## 3. Literal 2D Standard Simplex `standardSimplex2D` (3 Regular `120°` Voronoi Sectors) -/

/-- The 3 unit vertices of the centered regular simplex in `ℝ²`. -/
def simplexVert : Fin 3 → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (-1 / 2, Real.sqrt 3 / 2)
  | 2 => (-1 / 2, -Real.sqrt 3 / 2)

/-- Standard Euclidean inner product on `ℝ²`. -/
def dot2 (x y : ℝ × ℝ) : ℝ := x.1 * y.1 + x.2 * y.2

/-- **Literal 2D Standard Simplex Partition** (`S₀, S₁, S₂ ⊂ ℝ²`):
exact Voronoi cells of the 3 regular simplex vertices `v₀ = (1, 0)`,
`v₁ = (-1/2, √3/2)`, `v₂ = (-1/2, -√3/2)` with deterministic tie-breaking on the
3 measure-zero boundary rays. -/
def standardSimplex2D : Fin 3 → Set (ℝ × ℝ)
  | 0 => {x | dot2 x (simplexVert 1) ≤ dot2 x (simplexVert 0) ∧
              dot2 x (simplexVert 2) ≤ dot2 x (simplexVert 0)}
  | 1 => {x | dot2 x (simplexVert 0) < dot2 x (simplexVert 1) ∧
              dot2 x (simplexVert 2) ≤ dot2 x (simplexVert 1)}
  | 2 => {x | dot2 x (simplexVert 0) < dot2 x (simplexVert 2) ∧
              dot2 x (simplexVert 1) < dot2 x (simplexVert 2)}

theorem isPartition3_standardSimplex2D : IsPartition3 standardSimplex2D where
  meas := by
    intro i
    have hdot_c : ∀ j : Fin 3, Continuous (fun x : ℝ × ℝ => dot2 x (simplexVert j)) :=
      fun j => by unfold dot2; fun_prop
    fin_cases i
    · exact (measurableSet_le (hdot_c 1).measurable (hdot_c 0).measurable).inter
        (measurableSet_le (hdot_c 2).measurable (hdot_c 0).measurable)
    · exact (measurableSet_lt (hdot_c 0).measurable (hdot_c 1).measurable).inter
        (measurableSet_le (hdot_c 2).measurable (hdot_c 1).measurable)
    · exact (measurableSet_lt (hdot_c 0).measurable (hdot_c 2).measurable).inter
        (measurableSet_lt (hdot_c 1).measurable (hdot_c 2).measurable)
  disj := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk.injEq, ne_eq, not_true_eq_false] at hij <;>
      dsimp only [standardSimplex2D, Set.mem_setOf_eq] at hxi hxj <;> linarith
  cover := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases le_or_gt (dot2 x (simplexVert 1)) (dot2 x (simplexVert 0)) with h10 | h01
    · rcases le_or_gt (dot2 x (simplexVert 2)) (dot2 x (simplexVert 0)) with h20 | h02
      · exact ⟨0, ⟨h10, h20⟩⟩
      · exact ⟨2, ⟨h02, by linarith⟩⟩
    · rcases le_or_gt (dot2 x (simplexVert 2)) (dot2 x (simplexVert 1)) with h21 | h12
      · exact ⟨1, ⟨h01, h21⟩⟩
      · exact ⟨2, ⟨by linarith, h12⟩⟩

/-- Exact sector characterization of `standardSimplex2D` in polar coordinates for every `r > 0`. -/
private lemma standardSimplex2D_polar_sectors {r θ : ℝ} (hr : 0 < r) :
    (θ ∈ Set.Ioo (-Real.pi / 3) (Real.pi / 3) →
      (r * Real.cos θ, r * Real.sin θ) ∈ standardSimplex2D 0) ∧
    (θ ∈ Set.Ioo (Real.pi / 3) Real.pi →
      (r * Real.cos θ, r * Real.sin θ) ∈ standardSimplex2D 1) ∧
    (θ ∈ Set.Ioo (-Real.pi) (-Real.pi / 3) →
      (r * Real.cos θ, r * Real.sin θ) ∈ standardSimplex2D 2) := by
  set x : ℝ × ℝ := (r * Real.cos θ, r * Real.sin θ)
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd01 : dot2 x (simplexVert 0) - dot2 x (simplexVert 1) =
      r * Real.sqrt 3 * Real.sin (Real.pi / 3 - θ) := by
    unfold dot2 simplexVert; dsimp only [x]
    rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
    nlinarith [hs3]
  have hd02 : dot2 x (simplexVert 0) - dot2 x (simplexVert 2) =
      r * Real.sqrt 3 * Real.sin (θ + Real.pi / 3) := by
    unfold dot2 simplexVert; dsimp only [x]
    rw [Real.sin_add, Real.sin_pi_div_three, Real.cos_pi_div_three]
    nlinarith [hs3]
  have hd12 : dot2 x (simplexVert 1) - dot2 x (simplexVert 2) =
      r * Real.sqrt 3 * Real.sin θ := by
    unfold dot2 simplexVert; dsimp only [x]; ring
  have hrs3 : 0 < r * Real.sqrt 3 := mul_pos hr (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 : 0 < Real.sin (Real.pi / 3 - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith [h.2]) (by linarith [h.1])
    have h2 : 0 < Real.sin (θ + Real.pi / 3) := Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])
    exact ⟨by nlinarith [hd01, h1, hrs3], by nlinarith [hd02, h2, hrs3]⟩
  · have h1 : Real.sin (Real.pi / 3 - θ) < 0 := by
      have : 0 < Real.sin (θ - Real.pi / 3) := Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])
      rw [show Real.pi / 3 - θ = -(θ - Real.pi / 3) by ring, Real.sin_neg]; linarith
    have h2 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1, Real.pi_pos]) h.2
    exact ⟨by nlinarith [hd01, h1, hrs3], by nlinarith [hd12, h2, hrs3]⟩
  · have h1 : Real.sin (θ + Real.pi / 3) < 0 := by
      have : 0 < Real.sin (-(θ + Real.pi / 3)) := Real.sin_pos_of_pos_of_lt_pi (by linarith [h.2]) (by linarith [h.1])
      rw [Real.sin_neg] at this; linarith
    have h2 : Real.sin θ < 0 := by
      have : 0 < Real.sin (-θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith [h.2, Real.pi_pos]) (by linarith [h.1])
      rw [Real.sin_neg] at this; linarith
    exact ⟨by nlinarith [hd02, h1, hrs3], by nlinarith [hd12, h2, hrs3]⟩

private def sectorArc : Fin 3 → Set ℝ
  | 0 => Set.Ioo (-Real.pi / 3) (Real.pi / 3)
  | 1 => Set.Ioo (Real.pi / 3) Real.pi
  | 2 => Set.Ioo (-Real.pi) (-Real.pi / 3)

private lemma standardSimplex2D_slice_ae_eq {r : ℝ} (hr : 0 < r) (i : Fin 3) :
    (fun θ : ℝ => (standardSimplex2D i).indicator (fun _ => (1 : ℝ)) (r * Real.cos θ, r * Real.sin θ))
      =ᵐ[volume.restrict (Set.Ioo (-Real.pi) Real.pi)]
    (sectorArc i).indicator (fun _ => (1 : ℝ)) := by
  have hbad_zero : volume ({-Real.pi / 3, Real.pi / 3} : Set ℝ) = 0 := by
    rw [Set.insert_eq]; exact measure_union_null (measure_singleton _) (measure_singleton _)
  have hae_ne : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (-Real.pi) Real.pi)),
      θ ∈ Set.Ioo (-Real.pi) Real.pi ∧ θ ≠ -Real.pi / 3 ∧ θ ≠ Real.pi / 3 := by
    refine (ae_restrict_mem measurableSet_Ioo).and ?_
    have h1 : ∀ᵐ θ ∂volume, θ ∉ ({-Real.pi / 3, Real.pi / 3} : Set ℝ) :=
      ae_iff.mpr (by simpa using hbad_zero)
    filter_upwards [ae_restrict_of_ae h1] with θ hθ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hθ
    exact hθ
  filter_upwards [hae_ne] with θ ⟨hIoo, hne1, hne2⟩
  have hsec := standardSimplex2D_polar_sectors (θ := θ) hr
  have hdisj := isPartition3_standardSimplex2D.disj
  fin_cases i
  · by_cases h0 : θ ∈ Set.Ioo (-Real.pi / 3) (Real.pi / 3)
    · rw [Set.indicator_of_mem (hsec.1 h0), Set.indicator_of_mem h0]
    · rw [Set.indicator_of_notMem h0]
      have hnot0 : (r * Real.cos θ, r * Real.sin θ) ∉ standardSimplex2D 0 := by
        rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
        · exact Set.disjoint_left.mp (hdisj 2 0 (by decide)) (hsec.2.2 ⟨hIoo.1, hlt1⟩)
        · have hgt2 : Real.pi / 3 < θ := by
            rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
            · exact absurd ⟨hgt1, hlt2⟩ h0
            · exact hgt2
          exact Set.disjoint_left.mp (hdisj 1 0 (by decide)) (hsec.2.1 ⟨hgt2, hIoo.2⟩)
      rw [Set.indicator_of_notMem hnot0]
  · by_cases h1 : θ ∈ Set.Ioo (Real.pi / 3) Real.pi
    · rw [Set.indicator_of_mem (hsec.2.1 h1), Set.indicator_of_mem h1]
    · rw [Set.indicator_of_notMem h1]
      have hnot1 : (r * Real.cos θ, r * Real.sin θ) ∉ standardSimplex2D 1 := by
        rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
        · exact Set.disjoint_left.mp (hdisj 2 1 (by decide)) (hsec.2.2 ⟨hIoo.1, hlt1⟩)
        · have hlt2 : θ < Real.pi / 3 := by
            rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
            · exact hlt2
            · exact absurd ⟨hgt2, hIoo.2⟩ h1
          exact Set.disjoint_left.mp (hdisj 0 1 (by decide)) (hsec.1 ⟨hgt1, hlt2⟩)
      rw [Set.indicator_of_notMem hnot1]
  · by_cases h2 : θ ∈ Set.Ioo (-Real.pi) (-Real.pi / 3)
    · rw [Set.indicator_of_mem (hsec.2.2 h2), Set.indicator_of_mem h2]
    · rw [Set.indicator_of_notMem h2]
      have hnot2 : (r * Real.cos θ, r * Real.sin θ) ∉ standardSimplex2D 2 := by
        have hgt1 : -Real.pi / 3 < θ := by
          rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
          · exact absurd ⟨hIoo.1, hlt1⟩ h2
          · exact hgt1
        rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
        · exact Set.disjoint_left.mp (hdisj 0 2 (by decide)) (hsec.1 ⟨hgt1, hlt2⟩)
        · exact Set.disjoint_left.mp (hdisj 1 2 (by decide)) (hsec.2.1 ⟨hgt2, hIoo.2⟩)
      rw [Set.indicator_of_notMem hnot2]

theorem gaussian2D_standardSimplex2D (i : Fin 3) :
    gaussian2D (standardSimplex2D i) = 1 / 3 := by
  have htr := gaussian2D_toReal_eq_rayleigh (isPartition3_standardSimplex2D.meas i)
  have hslice : ∀ r : ℝ, 0 < r → sliceFrac (standardSimplex2D i) r = 1 / 3 := by
    intro r hr
    unfold sliceFrac
    rw [integral_congr_ae (standardSimplex2D_slice_ae_eq hr i)]
    have h2pi_ne : (2 * Real.pi) ≠ 0 := by positivity
    fin_cases i <;>
    · dsimp only [sectorArc]
      rw [setIntegral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one]
      rw [Set.inter_eq_right.mpr (by intro θ h; exact ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, Real.pi_pos]⟩)]
      rw [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
      field_simp [h2pi_ne]; ring
  have hpos_ae : ∀ᵐ r ∂rayleighMeas, 0 < r := by
    unfold rayleighMeas
    exact ae_iff.mpr (withDensity_absolutelyContinuous _ _ (ae_iff.mp (ae_restrict_mem measurableSet_Ioi)))
  have hint_eq : ∫ r, sliceFrac (standardSimplex2D i) r ∂rayleighMeas = 1 / 3 := by
    rw [integral_congr_ae (hpos_ae.mono fun r hr => hslice r hr),
        integral_const, smul_eq_mul, Measure.real, rayleighMeas_univ, ENNReal.toReal_one, one_mul]
  rw [hint_eq] at htr
  have hne_top : gaussian2D (standardSimplex2D i) ≠ ⊤ := measure_ne_top _ _
  have h13 : (1 / 3 : ENNReal).toReal = (1 / 3 : ℝ) := by norm_num
  exact (ENNReal.toReal_eq_toReal_iff' hne_top (by norm_num)).mp (by rw [htr, h13])

/-- Exact evaluation of the angular double integral on each `120°` sector of `standardSimplex2D`. -/
private lemma sectorArc_vm_eq_psiVM (z : ℝ) (i : Fin 3) :
    (1 / (2 * Real.pi) ^ 2) *
      (∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
        (sectorArc i).indicator (fun _ => (1 : ℝ)) θ₁ *
        (sectorArc i).indicator (fun _ => (1 : ℝ)) θ₂ *
        Real.exp (z * Real.cos (θ₁ - θ₂))) =
      psiVM z (1 / 3) (1 / 3) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  -- Each `sectorArc i` is an open interval `(c - π/3, c + π/3) ⊆ (-π, π)` for `c ∈ {0, 2π/3, -2π/3}`!
  have harc : ∀ c : ℝ, Set.Ioo (c - Real.pi / 3) (c + Real.pi / 3) ⊆ Set.Ioo (-Real.pi) Real.pi →
      (1 / (2 * Real.pi) ^ 2) *
        (∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
          (Set.Ioo (c - Real.pi / 3) (c + Real.pi / 3)).indicator (fun _ => (1 : ℝ)) θ₁ *
          (Set.Ioo (c - Real.pi / 3) (c + Real.pi / 3)).indicator (fun _ => (1 : ℝ)) θ₂ *
          Real.exp (z * Real.cos (θ₁ - θ₂))) =
        psiVM z (1 / 3) (1 / 3) := by
    intro c hc_sub
    set J := Set.Ioo (c - Real.pi / 3) (c + Real.pi / 3)
    have hinner : ∀ θ₁ : ℝ, (∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
        J.indicator (fun _ => (1 : ℝ)) θ₁ * J.indicator (fun _ => (1 : ℝ)) θ₂ * Real.exp (z * Real.cos (θ₁ - θ₂))) =
        J.indicator (fun θ₁ => ∫ θ₂ in (c - Real.pi / 3)..(c + Real.pi / 3), Real.exp (z * Real.cos (θ₁ - θ₂))) θ₁ := by
      intro θ₁; by_cases h1 : θ₁ ∈ J
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1]
        have hrew : (fun θ₂ => (1 : ℝ) * J.indicator (fun _ => (1 : ℝ)) θ₂ * Real.exp (z * Real.cos (θ₁ - θ₂))) =
            J.indicator (fun θ₂ => Real.exp (z * Real.cos (θ₁ - θ₂))) := by
          funext θ₂; by_cases h2 : θ₂ ∈ J <;> simp [h2]
        rw [hrew, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hc_sub,
            intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1]; simp
    simp_rw [hinner]
    rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hc_sub,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    -- Substitute `θ₁ = 2π x + c`, `θ₂ = 2π y + c`!
    have hsub_y : ∀ x : ℝ, (∫ θ₂ in (c - Real.pi / 3)..(c + Real.pi / 3),
        Real.exp (z * Real.cos ((2 * Real.pi * x + c) - θ₂))) =
        (2 * Real.pi) * ∫ y in (-(1 / 3 : ℝ) / 2)..((1 / 3 : ℝ) / 2),
          Real.exp (z * Real.cos (2 * Real.pi * (x - y))) := by
      intro x
      have h1 := intervalIntegral.integral_comp_add_right
        (fun u => Real.exp (z * Real.cos ((2 * Real.pi * x + c) - u))) c (a := -Real.pi / 3) (b := Real.pi / 3)
      rw [show -Real.pi / 3 + c = c - Real.pi / 3 by ring, show Real.pi / 3 + c = c + Real.pi / 3 by ring] at h1
      rw [← h1]
      have h2 := intervalIntegral.integral_comp_mul_left
        (f := fun u => Real.exp (z * Real.cos ((2 * Real.pi * x + c) - (u + c)))) (c := 2 * Real.pi) (ne_of_gt h2pi)
        (a := -(1 / 3 : ℝ) / 2) (b := (1 / 3 : ℝ) / 2)
      rw [smul_eq_mul, show 2 * Real.pi * (-(1 / 3 : ℝ) / 2) = -Real.pi / 3 by ring,
          show 2 * Real.pi * ((1 / 3 : ℝ) / 2) = Real.pi / 3 by ring] at h2
      have h3 : (2 * Real.pi) * ∫ y in (-(1 / 3 : ℝ) / 2)..((1 / 3 : ℝ) / 2),
            Real.exp (z * Real.cos ((2 * Real.pi * x + c) - (2 * Real.pi * y + c))) =
          ∫ u in (-Real.pi / 3)..(Real.pi / 3), Real.exp (z * Real.cos ((2 * Real.pi * x + c) - (u + c))) := by
        rw [h2, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt h2pi), one_mul]
      rw [← h3]
      congr 1; refine intervalIntegral.integral_congr fun y _ => by congr 3; ring
    have h1 := intervalIntegral.integral_comp_add_right
      (fun θ₁ => ∫ θ₂ in (c - Real.pi / 3)..(c + Real.pi / 3), Real.exp (z * Real.cos (θ₁ - θ₂)))
      c (a := -Real.pi / 3) (b := Real.pi / 3)
    rw [show -Real.pi / 3 + c = c - Real.pi / 3 by ring, show Real.pi / 3 + c = c + Real.pi / 3 by ring] at h1
    rw [← h1]
    have h2 := intervalIntegral.integral_comp_mul_left
      (f := fun u => ∫ θ₂ in (c - Real.pi / 3)..(c + Real.pi / 3), Real.exp (z * Real.cos (u + c - θ₂)))
      (c := 2 * Real.pi) (ne_of_gt h2pi) (a := -(1 / 3 : ℝ) / 2) (b := (1 / 3 : ℝ) / 2)
    rw [smul_eq_mul, show 2 * Real.pi * (-(1 / 3 : ℝ) / 2) = -Real.pi / 3 by ring,
        show 2 * Real.pi * ((1 / 3 : ℝ) / 2) = Real.pi / 3 by ring] at h2
    have h3 : (2 * Real.pi) * ∫ x in (-(1 / 3 : ℝ) / 2)..((1 / 3 : ℝ) / 2),
          ∫ θ₂ in (c - Real.pi / 3)..(c + Real.pi / 3), Real.exp (z * Real.cos (2 * Real.pi * x + c - θ₂)) =
        ∫ u in (-Real.pi / 3)..(Real.pi / 3),
          ∫ θ₂ in (c - Real.pi / 3)..(c + Real.pi / 3), Real.exp (z * Real.cos (u + c - θ₂)) := by
      rw [h2, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt h2pi), one_mul]
    rw [← h3]
    simp_rw [hsub_y]
    rw [intervalIntegral.integral_const_mul]
    unfold psiVM
    field_simp [ne_of_gt h2pi]
  fin_cases i
  · simpa [sectorArc] using harc 0 (fun θ h => ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, Real.pi_pos]⟩)
  · have heq : sectorArc 1 = Set.Ioo (2 * Real.pi / 3 - Real.pi / 3) (2 * Real.pi / 3 + Real.pi / 3) := by
      dsimp only [sectorArc]; congr 1 <;> ring
    rw [heq]
    exact harc (2 * Real.pi / 3) (fun θ h => ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, Real.pi_pos]⟩)
  · have heq : sectorArc 2 = Set.Ioo (-2 * Real.pi / 3 - Real.pi / 3) (-2 * Real.pi / 3 + Real.pi / 3) := by
      dsimp only [sectorArc]; congr 1 <;> ring
    rw [heq]
    exact harc (-2 * Real.pi / 3) (fun θ h => ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, Real.pi_pos]⟩)

/-- Exact radial Von Mises formula for `gaussianNoiseStab2D ρ standardSimplex2D` (ALL `|ρ| < 1`). -/
theorem gaussianNoiseStab2D_standardSimplex2D {ρ : ℝ} (hρ : ρ ^ 2 < 1) :
    gaussianNoiseStab2D ρ standardSimplex2D =
      ∫ p : ℝ × ℝ, W_ou ρ p.1 p.2 * phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) m0Simplex m0Simplex
      ∂(rayleighMeas.prod rayleighMeas) := by
  rw [gaussianNoiseStab2D_eq_polar hρ isPartition3_standardSimplex2D.meas]
  have hpos_ae : ∀ᵐ r ∂rayleighMeas, 0 < r := by
    unfold rayleighMeas
    exact ae_iff.mpr (withDensity_absolutelyContinuous _ _ (ae_iff.mp (ae_restrict_mem measurableSet_Ioi)))
  have hpos_prod : ∀ᵐ p : ℝ × ℝ ∂(rayleighMeas.prod rayleighMeas), 0 < p.1 ∧ 0 < p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hpos_ae).and (Measure.quasiMeasurePreserving_snd.ae hpos_ae)
  refine integral_congr_ae ?_
  filter_upwards [hpos_prod] with p hp
  congr 1
  rw [phiVM_m0, Fin.sum_univ_three]
  have hcol : ∀ i : Fin 3,
      (1 / (2 * Real.pi) ^ 2) *
        (∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
          (standardSimplex2D i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
          (standardSimplex2D i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
          Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂))) =
      psiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (1 / 3) (1 / 3) := by
    intro i
    rw [← sectorArc_vm_eq_psiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) i]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [standardSimplex2D_slice_ae_eq hp.1 i] with θ₁ h1
    refine integral_congr_ae ?_
    filter_upwards [standardSimplex2D_slice_ae_eq hp.2 i] with θ₂ h2
    rw [h1, h2]
  rw [hcol 0, hcol 1, hcol 2]; ring

/-! ## 4. Positive-`ρ` Radial Theorem (`ρ ∈ (0, 9/20]`) Connecting `fourier_layer_cake` → `analytic_hs_cert` -/

/-- **Positive-`ρ` Radial Theorem (`ρ ∈ (0, 9/20]`)**:
Chains `pos_von_mises_simplex_majorant` (at `phi = 0`), `riesz_majorant_to_quadratic_form`,
and `plurality_q3_three_part_quadratic_nonpos_continuum` to prove `R_{3, ρ}[L] ≤ R_{3, ρ}[m₀]`
for all balanced measurable simplex profiles `L : ℝ → Δ₃`. -/
theorem plurality_q3_pos_rho_radial
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 9 / 20)
    {L : ℝ → Fin 3 → ℝ}
    (hL_meas : ∀ i : Fin 3, AEStronglyMeasurable (fun r => L r i) rayleighMeas)
    (hL_simp : ∀ r : ℝ, 0 < r → IsSimplex3 (L r))
    (hL_bal : ∀ i : Fin 3, ∫ r, L r i ∂rayleighMeas = 1 / 3) :
    ∫ p : ℝ × ℝ,
      W_ou ρ p.1 p.2 *
        (phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2)
         - phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) m0Simplex m0Simplex)
      ∂(rayleighMeas.prod rayleighMeas) ≤ 0 := by
  have hρ_lt1 : ρ < 1 := by linarith
  have hs2 : 0 < 1 - ρ ^ 2 := by nlinarith
  let g : Fin 3 → ℝ → ℝ := fun i r => L r i - 1 / 3
  let z_fn : ℝ → ℝ → ℝ := fun r s => ρ * r * s / (1 - ρ ^ 2)
  have hW_sym : ∀ r s, W_ou ρ r s = W_ou ρ s r := fun r s => by unfold W_ou; ring_nf
  have hW_nn : ∀ r s, 0 ≤ W_ou ρ r s := fun r s => by unfold W_ou; positivity
  have hz_sym : ∀ r s, z_fn r s = z_fn s r := fun r s => by simp only [z_fn]; ring
  have hpos_ae : ∀ᵐ r ∂rayleighMeas, 0 < r := by
    unfold rayleighMeas
    exact ae_iff.mpr (withDensity_absolutelyContinuous _ _ (ae_iff.mp (ae_restrict_mem measurableSet_Ioi)))
  have hpos_prod : ∀ᵐ p : ℝ × ℝ ∂(rayleighMeas.prod rayleighMeas), 0 < p.1 ∧ 0 < p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hpos_ae).and (Measure.quasiMeasurePreserving_snd.ae hpos_ae)
  -- Dominating integrable kernel `W_ou ρ r s * exp(z_fn r s)` on `rayleighMeas × rayleighMeas`!
  have hdom_ray : Integrable (fun p : ℝ × ℝ => W_ou ρ p.1 p.2 * Real.exp (z_fn p.1 p.2))
      (rayleighMeas.prod rayleighMeas) := by
    set c0 : ℝ := 1 / (2 * (1 + ρ))
    have hc0 : 0 < c0 := by positivity
    have h1d : Integrable (fun r : ℝ => Real.exp ((ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2)) rayleighMeas := by
      unfold rayleighMeas
      rw [integrable_withDensity_iff (measurable_rayleighWeight_2d.ennreal_ofReal)
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hpos : Integrable (fun r : ℝ => r * Real.exp (-c0 * r ^ 2)) (volume.restrict (Set.Ioi 0)) := by
        have hb := (integrable_rpow_mul_exp_neg_mul_sq hc0 (show (-1 : ℝ) < (1 : ℝ) by norm_num)).integrableOn (s := Set.Ioi 0)
        refine hb.congr_fun (fun r _ => by dsimp only; rw [Real.rpow_one]) measurableSet_Ioi
      refine hpos.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      unfold rayleighWeight; rw [ENNReal.toReal_ofReal (by positivity)]
      have hexp : Real.exp ((ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2) * Real.exp (-r ^ 2 / 2) =
          Real.exp (-c0 * r ^ 2) := by
        rw [← Real.exp_add]; congr 1; dsimp only [c0]
        have h1 : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
        have h2 : ρ - ρ ^ 2 = ρ * (1 - ρ) := by ring
        have hne1 : 1 - ρ ≠ 0 := by linarith
        have hne2 : 1 + ρ ≠ 0 := by linarith
        rw [h1, h2]; field_simp [hne1, hne2]; ring
      calc r * Real.exp (-c0 * r ^ 2)
          = r * (Real.exp ((ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2) * Real.exp (-r ^ 2 / 2)) := by rw [hexp]
        _ = Real.exp ((ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2) * (r * Real.exp (-r ^ 2 / 2)) := by ring
    have hprod := (h1d.mul_prod h1d).const_mul (1 / (1 - ρ ^ 2))
    refine hprod.mono' (by unfold W_ou z_fn; fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW_nn p.1 p.2) (le_of_lt (Real.exp_pos _)))]
    unfold W_ou z_fn
    have hle : -(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) + ρ * p.1 * p.2 / (1 - ρ ^ 2) ≤
        (ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2 + (ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2 := by
      have hsq : 0 ≤ ρ * (p.1 - p.2) ^ 2 / (2 * (1 - ρ ^ 2)) := by positivity
      have heq : (ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2 + (ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2
          - (-(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) + ρ * p.1 * p.2 / (1 - ρ ^ 2))
          = ρ * (p.1 - p.2) ^ 2 / (2 * (1 - ρ ^ 2)) := by field_simp [ne_of_gt hs2]; ring
      linarith
    calc Real.exp (-ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2) / (2 * (1 - ρ ^ 2))) / (1 - ρ ^ 2) * Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2))
        = (1 / (1 - ρ ^ 2)) * Real.exp (-(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) + ρ * p.1 * p.2 / (1 - ρ ^ 2)) := by
          rw [Real.exp_add, show -(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) = -ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2) / (2 * (1 - ρ ^ 2)) by ring]; ring
      _ ≤ (1 / (1 - ρ ^ 2)) * Real.exp ((ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2 + (ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity)
      _ = (1 / (1 - ρ ^ 2)) * (Real.exp ((ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2) * Real.exp ((ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2)) := by
          rw [Real.exp_add]
  -- Bounds on `psiVM`, `A_vm`, `D3_vm` for `z ≥ 0`!
  have hpsi_le : ∀ {z a b : ℝ}, 0 ≤ z → 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      0 ≤ psiVM z a b ∧ psiVM z a b ≤ Real.exp z := by
    intro z a b hz ha0 ha1 hb0 hb1
    unfold psiVM
    constructor
    · apply intervalIntegral.integral_nonneg (by linarith); intro x _
      apply intervalIntegral.integral_nonneg (by linarith); intro y _
      exact le_of_lt (Real.exp_pos _)
    · have hin : ∀ x : ℝ, ∫ y in (-b / 2)..(b / 2), Real.exp (z * Real.cos (2 * Real.pi * (x - y))) ≤ Real.exp z := fun x => by
        have hm := intervalIntegral.integral_mono_on (by linarith : -b / 2 ≤ b / 2)
          ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const fun y _ =>
          Real.exp_le_exp.mpr (by nlinarith [Real.cos_le_one (2 * Real.pi * (x - y))])
        rw [intervalIntegral.integral_const, smul_eq_mul, show b / 2 - (-b / 2) = b by ring] at hm
        exact le_trans hm (mul_le_of_le_one_left (le_of_lt (Real.exp_pos z)) hb1)
      have hm := intervalIntegral.integral_mono_on (by linarith : -a / 2 ≤ a / 2)
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _).intervalIntegrable _ _)
        intervalIntegrable_const fun x _ => hin x
      rw [intervalIntegral.integral_const, smul_eq_mul, show a / 2 - (-a / 2) = a by ring] at hm
      exact le_trans hm (mul_le_of_le_one_left (le_of_lt (Real.exp_pos z)) ha1)
  have hA_le : ∀ {z : ℝ}, 0 ≤ z → |A_vm z| ≤ 30 * Real.exp z := by
    intro z hz
    rw [A_vm_eq_psiVM]
    have h1 := hpsi_le hz (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have h2 := hpsi_le hz (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num) (by norm_num) (by norm_num)
    rw [abs_le]; constructor <;> linarith
  have hD_le : ∀ {z : ℝ}, 0 ≤ z → 0 ≤ D3_vm z ∧ D3_vm z ≤ 7 * Real.exp z := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have := D3_vm_ge hz
      have hB1 := besselI_nonneg 1 hz
      have hB2 := besselI_nonneg 2 hz
      nlinarith [Real.pi_pos]
    · rw [D3_vm_eq_psiVM]
      have h1 := hpsi_le hz (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      have h2 := hpsi_le hz (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num) (by norm_num) (by norm_num)
      linarith
  have hD_cont : Continuous D3_vm := by
    have hrew : D3_vm = fun z => (9 / 2) * psiVM z (1 / 3) (1 / 3) - 2 * psiVM z (1 / 2) (1 / 2) := by
      funext z; exact D3_vm_eq_psiVM z
    rw [hrew]
    exact (continuous_const.mul (continuous_psiVM.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const))).sub
      (continuous_const.mul (continuous_psiVM.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)))
  have hA_cont : Continuous A_vm := by
    have hrew : A_vm = fun z => 8 * psiVM z (1 / 2) (1 / 2) - 9 * psiVM z (1 / 3) (1 / 3) := by
      funext z; exact A_vm_eq_psiVM z
    rw [hrew]
    exact (continuous_const.mul (continuous_psiVM.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const))).sub
      (continuous_const.mul (continuous_psiVM.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)))
  -- Clamp `L` to `m0Simplex` for `r ≤ 0` so `hmaj` holds pointwise EVERYWHERE (identical a.e. on `rayleighMeas`)!
  let L' : ℝ → Fin 3 → ℝ := fun r => if 0 < r then L r else m0Simplex
  let g' : Fin 3 → ℝ → ℝ := fun i r => L' r i - 1 / 3
  have hL'_simp : ∀ r : ℝ, IsSimplex3 (L' r) := fun r => by
    dsimp only [L']; split_ifs with hr
    · exact hL_simp r hr
    · exact ⟨fun _ => by norm_num [m0Simplex], by norm_num [m0Simplex]⟩
  have hL'_ae : ∀ i : Fin 3, (fun r => L' r i) =ᵐ[rayleighMeas] (fun r => L r i) := fun i => by
    filter_upwards [hpos_ae] with r hr; simp [L', hr]
  have hg'_ae : ∀ i : Fin 3, g' i =ᵐ[rayleighMeas] g i := fun i => by
    filter_upwards [hL'_ae i] with r hr; dsimp only [g', g]; rw [hr]
  have hg'_meas : ∀ i : Fin 3, AEStronglyMeasurable (g' i) rayleighMeas := fun i =>
    ((hL_meas i).sub aestronglyMeasurable_const).congr (hg'_ae i).symm
  have hg'_bound : ∀ i r, |g' i r| ≤ 1 := fun i r => by
    have hu := hL'_simp r
    exact abs_le.mpr ⟨by dsimp only [g']; linarith [hu.1 i], by dsimp only [g']; linarith [isSimplex3_le_one hu i]⟩
  have hg'_bal : ∀ i : Fin 3, ∫ r, g' i r ∂rayleighMeas = 0 := fun i => by
    rw [integral_congr_ae (hg'_ae i)]
    dsimp only [g]
    have hL_int : Integrable (fun r => L r i) rayleighMeas := by
      refine (integrable_const (1 : ℝ)).mono' (hL_meas i) ?_
      filter_upwards [hpos_ae] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg ((hL_simp r hr).1 i)]
      exact isSimplex3_le_one (hL_simp r hr) i
    rw [integral_sub hL_int (integrable_const _), hL_bal i, integral_const, smul_eq_mul,
        Measure.real, rayleighMeas_univ, ENNReal.toReal_one, one_mul, sub_self]
  -- Apply `riesz_majorant_to_quadratic_form` on `rayleighMeas` with `L'` and `phi = 0`!
  let dPhi : ℝ → ℝ → ℝ := fun r s =>
    if 0 < r ∧ 0 < s then phiVM (z_fn r s) (L' r) (L' s) - phiVM (z_fn r s) m0Simplex m0Simplex else 0
  let C_ker : ℝ → ℝ → ℝ := fun r s => if 0 < r ∧ 0 < s then A_vm (z_fn r s) - 2 * D3_vm (z_fn r s) else 0
  let D_ker : ℝ → ℝ → ℝ := fun r s => if 0 < r ∧ 0 < s then D3_vm (z_fn r s) else 0
  have hmaj_all : ∀ r s : ℝ, dPhi r s ≤
      C_ker r s * (∑ i : Fin 3, g' i r * g' i s)
      - D_ker r s * (∑ i : Fin 3, (g' i r - g' i s) ^ 2)
      - (0 : ℝ) * (0 : ℝ) * (∑ i : Fin 3, (g' i r ^ 2 - g' i s ^ 2)) := by
    intro r s
    dsimp only [dPhi, C_ker, D_ker]
    split_ifs with h
    · have hz_nn : 0 ≤ z_fn r s := by dsimp only [z_fn]; have h1 := h.1; have h2 := h.2; positivity
      have hm := pos_von_mises_simplex_majorant (phi := 0) hz_nn (by simp) (hL'_simp r) (hL'_simp s)
      rw [zero_mul, zero_mul, sub_zero] at hm
      simp only [Fin.sum_univ_three, g', gInner, gDiffSq] at hm ⊢
      linarith
    · simp
  have hint_dPhi : Integrable (fun p : ℝ × ℝ => W_ou ρ p.1 p.2 * dPhi p.1 p.2) (rayleighMeas.prod rayleighMeas) := by
    have hL'_fst : ∀ i, AEStronglyMeasurable (fun p : ℝ × ℝ => L' p.1 i) (rayleighMeas.prod rayleighMeas) :=
      fun i => ((hL_meas i).congr (hL'_ae i).symm).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hL'_snd : ∀ i, AEStronglyMeasurable (fun p : ℝ × ℝ => L' p.2 i) (rayleighMeas.prod rayleighMeas) :=
      fun i => ((hL_meas i).congr (hL'_ae i).symm).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hz_m : AEStronglyMeasurable (fun p : ℝ × ℝ => z_fn p.1 p.2) (rayleighMeas.prod rayleighMeas) :=
      (by unfold z_fn; fun_prop : Continuous _).aestronglyMeasurable
    have hpsi_m : ∀ i, AEStronglyMeasurable (fun p : ℝ × ℝ => psiVM (z_fn p.1 p.2) (L' p.1 i) (L' p.2 i))
        (rayleighMeas.prod rayleighMeas) := fun i =>
      continuous_psiVM.comp_aestronglyMeasurable ((hz_m.prodMk (hL'_fst i)).prodMk (hL'_snd i))
    have hm0_m : AEStronglyMeasurable (fun p : ℝ × ℝ => phiVM (z_fn p.1 p.2) m0Simplex m0Simplex)
        (rayleighMeas.prod rayleighMeas) := by
      simp_rw [phiVM_m0]
      exact (continuous_psiVM.comp_aestronglyMeasurable ((hz_m.prodMk aestronglyMeasurable_const).prodMk aestronglyMeasurable_const)).const_mul 3
    have hm_dPhi : AEStronglyMeasurable (fun p : ℝ × ℝ => W_ou ρ p.1 p.2 * dPhi p.1 p.2) (rayleighMeas.prod rayleighMeas) := by
      have hm_raw : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          W_ou ρ p.1 p.2 * (phiVM (z_fn p.1 p.2) (L' p.1) (L' p.2) - phiVM (z_fn p.1 p.2) m0Simplex m0Simplex))
          (rayleighMeas.prod rayleighMeas) :=
        ((by unfold W_ou; fun_prop : Continuous _).aestronglyMeasurable).mul
          ((((hpsi_m 0).add (hpsi_m 1)).add (hpsi_m 2)).sub hm0_m)
      refine hm_raw.congr ?_
      filter_upwards [hpos_prod] with p hp; simp [dPhi, hp.1, hp.2]
    refine (hdom_ray.const_mul 6).mono' hm_dPhi ?_
    filter_upwards [hpos_prod] with p hp
    have hp1 : 0 < p.1 := hp.1; have hp2 : 0 < p.2 := hp.2
    have hznn : 0 ≤ z_fn p.1 p.2 := by dsimp only [z_fn]; positivity
    have hu := hL'_simp p.1; have hv := hL'_simp p.2
    simp only [dPhi, hp1, hp2, and_self, ite_true, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_nn p.1 p.2)]
    have hb := fun i => hpsi_le hznn (hu.1 i) (isSimplex3_le_one hu i) (hv.1 i) (isSimplex3_le_one hv i)
    have hbm := hpsi_le hznn (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num) (by norm_num) (by norm_num)
    have hd : |phiVM (z_fn p.1 p.2) (L' p.1) (L' p.2) - phiVM (z_fn p.1 p.2) m0Simplex m0Simplex| ≤ 6 * Real.exp (z_fn p.1 p.2) := by
      rw [phiVM_m0]; unfold phiVM; rw [abs_le]; constructor <;> linarith [hb 0, hb 1, hb 2, hbm]
    have hmul := mul_le_mul_of_nonneg_left hd (hW_nn p.1 p.2)
    linarith
  have hint_A : ∀ i : Fin 3, Integrable (fun p : ℝ × ℝ =>
      W_ou ρ p.1 p.2 * (C_ker p.1 p.2 + 2 * D_ker p.1 p.2) * (g' i p.1 * g' i p.2)) (rayleighMeas.prod rayleighMeas) := by
    intro i
    have hm_raw : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        W_ou ρ p.1 p.2 * A_vm (z_fn p.1 p.2) * (g' i p.1 * g' i p.2)) (rayleighMeas.prod rayleighMeas) :=
      (((by unfold W_ou; fun_prop : Continuous _).aestronglyMeasurable).mul
        (hA_cont.comp (by unfold z_fn; fun_prop : Continuous _)).aestronglyMeasurable).mul
        (((hg'_meas i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
          ((hg'_meas i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        W_ou ρ p.1 p.2 * (C_ker p.1 p.2 + 2 * D_ker p.1 p.2) * (g' i p.1 * g' i p.2)) (rayleighMeas.prod rayleighMeas) := by
      refine hm_raw.congr ?_
      filter_upwards [hpos_prod] with p hp; simp only [C_ker, D_ker, hp.1, hp.2, and_self, ite_true]; ring
    refine (hdom_ray.const_mul 30).mono' hm ?_
    filter_upwards [hpos_prod] with p hp
    have hp1 : 0 < p.1 := hp.1; have hp2 : 0 < p.2 := hp.2
    have hznn : 0 ≤ z_fn p.1 p.2 := by dsimp only [z_fn]; positivity
    simp only [C_ker, D_ker, hp1, hp2, and_self, ite_true, sub_add_cancel, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hW_nn p.1 p.2)]
    have hgp : |g' i p.1| * |g' i p.2| ≤ 1 := by
      nlinarith [hg'_bound i p.1, hg'_bound i p.2, abs_nonneg (g' i p.1), abs_nonneg (g' i p.2)]
    have hA := hA_le hznn
    have hW := hW_nn p.1 p.2
    have h1 : W_ou ρ p.1 p.2 * |A_vm (z_fn p.1 p.2)| * (|g' i p.1| * |g' i p.2|) ≤ W_ou ρ p.1 p.2 * |A_vm (z_fn p.1 p.2)| :=
      mul_le_of_le_one_right (by positivity) hgp
    have h2 : W_ou ρ p.1 p.2 * |A_vm (z_fn p.1 p.2)| ≤ 30 * (W_ou ρ p.1 p.2 * Real.exp (z_fn p.1 p.2)) := by
      have := mul_le_mul_of_nonneg_left hA hW; linarith
    linarith
  have hint_D : ∀ i : Fin 3, Integrable (fun p : ℝ × ℝ =>
      W_ou ρ p.1 p.2 * D_ker p.1 p.2 * g' i p.1 ^ 2) (rayleighMeas.prod rayleighMeas) := by
    intro i
    have hm_raw : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        W_ou ρ p.1 p.2 * D3_vm (z_fn p.1 p.2) * g' i p.1 ^ 2) (rayleighMeas.prod rayleighMeas) :=
      (((by unfold W_ou; fun_prop : Continuous _).aestronglyMeasurable).mul
        (hD_cont.comp (by unfold z_fn; fun_prop : Continuous _)).aestronglyMeasurable).mul
        (((hg'_meas i).pow 2).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        W_ou ρ p.1 p.2 * D_ker p.1 p.2 * g' i p.1 ^ 2) (rayleighMeas.prod rayleighMeas) := by
      refine hm_raw.congr ?_
      filter_upwards [hpos_prod] with p hp; simp only [D_ker, hp.1, hp.2, and_self, ite_true]
    refine (hdom_ray.const_mul 7).mono' hm ?_
    filter_upwards [hpos_prod] with p hp
    have hp1 : 0 < p.1 := hp.1; have hp2 : 0 < p.2 := hp.2
    have hznn : 0 ≤ z_fn p.1 p.2 := by dsimp only [z_fn]; positivity
    have hD := hD_le hznn
    have hW := hW_nn p.1 p.2
    simp only [D_ker, hp1, hp2, and_self, ite_true, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hW, abs_of_nonneg hD.1, abs_of_nonneg (sq_nonneg (g' i p.1))]
    have hg2 : g' i p.1 ^ 2 ≤ 1 := by nlinarith [hg'_bound i p.1, sq_abs (g' i p.1), abs_nonneg (g' i p.1)]
    have h1 : W_ou ρ p.1 p.2 * D3_vm (z_fn p.1 p.2) * g' i p.1 ^ 2 ≤ W_ou ρ p.1 p.2 * D3_vm (z_fn p.1 p.2) :=
      mul_le_of_le_one_right (mul_nonneg hW hD.1) hg2
    have h2 : W_ou ρ p.1 p.2 * D3_vm (z_fn p.1 p.2) ≤ 7 * (W_ou ρ p.1 p.2 * Real.exp (z_fn p.1 p.2)) := by
      have := mul_le_mul_of_nonneg_left hD.2 hW; linarith
    linarith
  have hquad := riesz_majorant_to_quadratic_form (μ := rayleighMeas)
    (W := W_ou ρ) (C := C_ker) (D := D_ker) (δ := fun _ _ => 0) (φ := fun _ _ => 0)
    (dPhi := dPhi) (g := g')
    hW_sym hW_nn
    (fun r s => by dsimp only [D_ker]; rw [and_comm, hz_sym])
    (fun _ _ => rfl) (fun _ _ => by ring) hmaj_all hint_dPhi hint_A hint_D
    (fun _ => by simpa using integrable_zero (ℝ × ℝ) ℝ (rayleighMeas.prod rayleighMeas))
  -- Identify LHS with our goal, and identify RHS with `plurality_q3_three_part_quadratic_nonpos_continuum`!
  have hV_eq : ∀ r : ℝ, 0 < r →
      2 * (∫ s, W_ou ρ r s * D_ker r s ∂rayleighMeas) = V_zero ρ r := by
    intro r hr
    unfold V_zero
    congr 1
    rw [integral_rayleighMeas_eq]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 < s := hs
    simp only [D_ker, hr, hs0, and_self, ite_true, rayleighWeight, z_fn]; ring
  have hVg2 : ∀ i : Fin 3, Integrable (fun r => V_zero ρ r * g' i r ^ 2) rayleighMeas := by
    intro i
    have hdom_1d : Integrable (fun r => 14 * ∫ s, W_ou ρ r s * Real.exp (z_fn r s) ∂rayleighMeas) rayleighMeas :=
      hdom_ray.integral_prod_left.const_mul 14
    have hV_m : AEStronglyMeasurable (fun r => V_zero ρ r) rayleighMeas := by
      have hm : Measurable (fun p : ℝ × ℝ => W_ou ρ p.1 p.2 * D3_vm (z_fn p.1 p.2)) :=
        (by unfold W_ou; fun_prop : Continuous _).measurable.mul (hD_cont.comp (by unfold z_fn; fun_prop : Continuous _)).measurable
      have hsm : StronglyMeasurable (fun r => 2 * ∫ s, W_ou ρ r s * D3_vm (z_fn r s) ∂rayleighMeas) :=
        stronglyMeasurable_const.mul hm.stronglyMeasurable.integral_prod_right'
      refine hsm.aestronglyMeasurable.congr ?_
      filter_upwards [hpos_ae] with r hr
      rw [← hV_eq r hr]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [hpos_ae] with s hs; simp [D_ker, hr, hs]
    refine hdom_1d.mono' (hV_m.mul ((hg'_meas i).pow 2)) ?_
    filter_upwards [hpos_ae, hdom_ray.prod_right_ae] with r hr hdom_s
    rw [← hV_eq r hr]
    have hI_nn : 0 ≤ ∫ s, W_ou ρ r s * D_ker r s ∂rayleighMeas := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hpos_ae] with s hs
      have hznn : 0 ≤ z_fn r s := by dsimp only [z_fn]; positivity
      simp only [D_ker, hr, hs, and_self, ite_true]
      exact mul_nonneg (hW_nn r s) (hD_le hznn).1
    have hI_le : ∫ s, W_ou ρ r s * D_ker r s ∂rayleighMeas ≤
        7 * ∫ s, W_ou ρ r s * Real.exp (z_fn r s) ∂rayleighMeas := by
      rw [← integral_const_mul]
      have hDi : Integrable (fun s => W_ou ρ r s * D_ker r s) rayleighMeas := by
        have hm : AEStronglyMeasurable (fun s => W_ou ρ r s * D_ker r s) rayleighMeas := by
          have hm0 : AEStronglyMeasurable (fun s => W_ou ρ r s * D3_vm (z_fn r s)) rayleighMeas :=
            ((by unfold W_ou; fun_prop : Continuous _).aestronglyMeasurable).mul
              (hD_cont.comp (by unfold z_fn; fun_prop : Continuous _)).aestronglyMeasurable
          refine hm0.congr ?_
          filter_upwards [hpos_ae] with s hs; simp [D_ker, hr, hs]
        refine (hdom_s.const_mul 7).mono' hm ?_
        filter_upwards [hpos_ae] with s hs
        have hznn : 0 ≤ z_fn r s := by dsimp only [z_fn]; positivity
        have hD := hD_le hznn; have hW := hW_nn r s
        simp only [D_ker, hr, hs, and_self, ite_true, Real.norm_eq_abs, abs_mul, abs_of_nonneg hW, abs_of_nonneg hD.1]
        have := mul_le_mul_of_nonneg_left hD.2 hW; linarith
      refine integral_mono_ae hDi (hdom_s.const_mul 7) ?_
      filter_upwards [hpos_ae] with s hs
      have hznn : 0 ≤ z_fn r s := by dsimp only [z_fn]; positivity
      simp only [D_ker, hr, hs, and_self, ite_true]
      have := mul_le_mul_of_nonneg_left (hD_le hznn).2 (hW_nn r s); linarith
    have hg2 : g' i r ^ 2 ≤ 1 := by nlinarith [hg'_bound i r, sq_abs (g' i r), abs_nonneg (g' i r)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (sq_nonneg _)]
    have h1 : (2 * ∫ s, W_ou ρ r s * D_ker r s ∂rayleighMeas) * g' i r ^ 2 ≤
        2 * ∫ s, W_ou ρ r s * D_ker r s ∂rayleighMeas := mul_le_of_le_one_right (by linarith) hg2
    linarith
  have hHS := plurality_q3_three_part_quadratic_nonpos_continuum hρ0 hρ1 hg'_meas hg'_bal hVg2
  -- Rewrite `hquad` LHS and RHS to match `hHS`!
  have hLHS_eq : ∫ p : ℝ × ℝ, W_ou ρ p.1 p.2 *
      (phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2)
       - phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) m0Simplex m0Simplex) ∂(rayleighMeas.prod rayleighMeas) =
      ∫ r, (∫ s, W_ou ρ r s * dPhi r s ∂rayleighMeas) ∂rayleighMeas := by
    rw [← integral_prod _ hint_dPhi]
    refine integral_congr_ae ?_
    filter_upwards [hpos_prod] with p hp
    simp [dPhi, L', z_fn, hp.1, hp.2]
  have hRHS_eq :
      ∑ i : Fin 3,
        ((∫ x, (∫ y, W_ou ρ x y * (C_ker x y + 2 * D_ker x y) * g' i x * g' i y ∂rayleighMeas) ∂rayleighMeas)
          - ∫ x, (2 * (∫ y, W_ou ρ x y * D_ker x y ∂rayleighMeas) + 2 * (∫ y, W_ou ρ x y * ((0 : ℝ) * 0) ∂rayleighMeas)) * g' i x ^ 2 ∂rayleighMeas) =
      (∑ i : Fin 3, ∫ r, (∫ s, K_A ρ r s * g' i r * g' i s ∂rayleighMeas) ∂rayleighMeas)
      - (∑ i : Fin 3, ∫ r, V_zero ρ r * g' i r ^ 2 ∂rayleighMeas) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [hpos_ae] with r hr
      refine integral_congr_ae ?_
      filter_upwards [hpos_ae] with s hs
      simp only [C_ker, D_ker, K_A, z_fn, hr, hs, and_self, ite_true, sub_add_cancel]
    · refine integral_congr_ae ?_
      filter_upwards [hpos_ae] with r hr
      simp only [mul_zero, integral_zero, add_zero]
      rw [hV_eq r hr]
  rw [hLHS_eq]
  linarith [hquad, hRHS_eq, hHS]

/-! ## 5. Crown-Jewel End-to-End 2D Standard Simplex Theorems -/

/-- **CROWN JEWEL 1 — End-to-End 2D Standard Simplex Theorem for ALL Negative Correlations `ρ ∈ (-1, 0)`**:
For **EVERY** negative correlation `ρ ∈ (-1, 0)` — strictly beating Heilman (Aug 2026, `arXiv:2608.00333`)
`[-1/2, 0)` all the way to `ρ → -1⁺` — and **EVERY** measurable 3-partition `A` of `(ℝ², γ₂)`
(**balanced OR unbalanced!**), the literal 2D Standard Simplex `standardSimplex2D` globally
**minimizes** Gaussian noise stability:
$$\operatorname{Stab}_\rho(\mathcal{S}_3) \le \operatorname{Stab}_\rho(A).$$ -/
theorem gaussian_standard_simplex_2d_neg_all
    {ρ : ℝ} (hρ_lo : -1 < ρ) (hρ_hi : ρ < 0)
    {A : Fin 3 → Set (ℝ × ℝ)} (hA : IsPartition3 A) :
    gaussianNoiseStab2D ρ standardSimplex2D ≤ gaussianNoiseStab2D ρ A := by
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have hs2 : 0 < 1 - ρ ^ 2 := by linarith
  let L : ℝ → Fin 3 → ℝ := fun r i => sliceFrac (A i) r
  have hW_neg : ∀ r s, W_ou (-ρ) r s = W_ou ρ r s := fun r s => by unfold W_ou; ring_nf
  have hpos_ae : ∀ᵐ r ∂rayleighMeas, 0 < r := by
    unfold rayleighMeas
    exact ae_iff.mpr (withDensity_absolutelyContinuous _ _ (ae_iff.mp (ae_restrict_mem measurableSet_Ioi)))
  have hpos_prod : ∀ᵐ p : ℝ × ℝ ∂(rayleighMeas.prod rayleighMeas), 0 < p.1 ∧ 0 < p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hpos_ae).and (Measure.quasiMeasurePreserving_snd.ae hpos_ae)
  -- Step 1: Circular Riesz–Baernstein lower bound `R_{3, ρ}[L] ≤ Stab_ρ(A)`!
  have hriesz :
      ∫ p : ℝ × ℝ, W_ou ρ p.1 p.2 * phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2)
        ∂(rayleighMeas.prod rayleighMeas) ≤ gaussianNoiseStab2D ρ A := by
    rw [gaussianNoiseStab2D_eq_polar hρ2 hA.meas]
    -- Both integrands are integrable; show pointwise `W_ou * phiVM ≤ W_ou * ∑ (1/(2π)²) ∬ ...`!
    have hdom_ray : Integrable (fun p : ℝ × ℝ => W_ou ρ p.1 p.2 * Real.exp ((-ρ) * p.1 * p.2 / (1 - ρ ^ 2)))
        (rayleighMeas.prod rayleighMeas) := by
      have habs_lt : -ρ < 1 := by linarith
      set α : ℝ := -ρ
      have hα0 : 0 < α := by linarith
      set c0 : ℝ := 1 / (2 * (1 + α))
      have hc0 : 0 < c0 := by positivity
      have h1d : Integrable (fun r : ℝ => Real.exp ((α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2)) rayleighMeas := by
        unfold rayleighMeas
        rw [integrable_withDensity_iff (measurable_rayleighWeight_2d.ennreal_ofReal)
            (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        have hpos : Integrable (fun r : ℝ => r * Real.exp (-c0 * r ^ 2)) (volume.restrict (Set.Ioi 0)) := by
          have hb := (integrable_rpow_mul_exp_neg_mul_sq hc0 (show (-1 : ℝ) < (1 : ℝ) by norm_num)).integrableOn (s := Set.Ioi 0)
          refine hb.congr_fun (fun r _ => by dsimp only; rw [Real.rpow_one]) measurableSet_Ioi
        refine hpos.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr0 : 0 < r := hr
        unfold rayleighWeight; rw [ENNReal.toReal_ofReal (by positivity)]
        have hexp : Real.exp ((α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2) * Real.exp (-r ^ 2 / 2) =
            Real.exp (-c0 * r ^ 2) := by
          rw [← Real.exp_add]; congr 1; dsimp only [c0]
          have hα2 : α ^ 2 = ρ ^ 2 := by dsimp only [α]; ring
          have h1 : 1 - ρ ^ 2 = (1 - α) * (1 + α) := by rw [← hα2]; ring
          have h2 : α - ρ ^ 2 = α * (1 - α) := by rw [← hα2]; ring
          have hne1 : 1 - α ≠ 0 := by linarith
          have hne2 : 1 + α ≠ 0 := by linarith
          rw [h1, h2]; field_simp [hne1, hne2]; ring
        calc r * Real.exp (-c0 * r ^ 2)
            = r * (Real.exp ((α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2) * Real.exp (-r ^ 2 / 2)) := by rw [hexp]
          _ = Real.exp ((α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2) * (r * Real.exp (-r ^ 2 / 2)) := by ring
      have hprod := (h1d.mul_prod h1d).const_mul (1 / (1 - ρ ^ 2))
      refine hprod.mono' (by unfold W_ou; fun_prop : Continuous _).aestronglyMeasurable ?_
      filter_upwards with p
      have hW_nn : 0 ≤ W_ou ρ p.1 p.2 := by unfold W_ou; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hW_nn (le_of_lt (Real.exp_pos _)))]
      unfold W_ou
      have hle : -(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) + α * p.1 * p.2 / (1 - ρ ^ 2) ≤
          (α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2 + (α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2 := by
        have hsq : 0 ≤ α * (p.1 - p.2) ^ 2 / (2 * (1 - ρ ^ 2)) := by positivity
        have heq : (α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2 + (α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2
            - (-(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) + α * p.1 * p.2 / (1 - ρ ^ 2))
            = α * (p.1 - p.2) ^ 2 / (2 * (1 - ρ ^ 2)) := by field_simp [ne_of_gt hs2]; ring
        linarith
      calc Real.exp (-ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2) / (2 * (1 - ρ ^ 2))) / (1 - ρ ^ 2) * Real.exp (α * p.1 * p.2 / (1 - ρ ^ 2))
          = (1 / (1 - ρ ^ 2)) * Real.exp (-(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) + α * p.1 * p.2 / (1 - ρ ^ 2)) := by
            rw [Real.exp_add, show -(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) = -ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2) / (2 * (1 - ρ ^ 2)) by ring]; ring
        _ ≤ (1 / (1 - ρ ^ 2)) * Real.exp ((α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2 + (α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity)
        _ = (1 / (1 - ρ ^ 2)) * (Real.exp ((α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2) * Real.exp ((α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2)) := by
            rw [Real.exp_add]
    have hint_L : Integrable (fun p : ℝ × ℝ => W_ou ρ p.1 p.2 * phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2))
        (rayleighMeas.prod rayleighMeas) := by
      have hz_m : AEStronglyMeasurable (fun p : ℝ × ℝ => ρ * p.1 * p.2 / (1 - ρ ^ 2)) (rayleighMeas.prod rayleighMeas) :=
        (by fun_prop : Continuous _).aestronglyMeasurable
      have hpsi_m : ∀ i, AEStronglyMeasurable (fun p : ℝ × ℝ => psiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1 i) (L p.2 i))
          (rayleighMeas.prod rayleighMeas) := fun i =>
        continuous_psiVM.comp_aestronglyMeasurable
          ((hz_m.prodMk ((aestronglyMeasurable_sliceFrac (hA.meas i)).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).prodMk
            ((aestronglyMeasurable_sliceFrac (hA.meas i)).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => W_ou ρ p.1 p.2 * phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2))
          (rayleighMeas.prod rayleighMeas) :=
        ((by unfold W_ou; fun_prop : Continuous _).aestronglyMeasurable).mul (((hpsi_m 0).add (hpsi_m 1)).add (hpsi_m 2))
      refine (hdom_ray.const_mul 3).mono' hm ?_
      filter_upwards [hpos_prod] with p hp
      have hp1 : 0 < p.1 := hp.1; have hp2 : 0 < p.2 := hp.2
      have hW_nn : 0 ≤ W_ou ρ p.1 p.2 := by unfold W_ou; positivity
      have hu := isSimplex3_sliceFrac hA p.1; have hv := isSimplex3_sliceFrac hA p.2
      have hpsi_b : ∀ i, 0 ≤ psiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1 i) (L p.2 i) ∧
          psiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1 i) (L p.2 i) ≤ Real.exp ((-ρ) * p.1 * p.2 / (1 - ρ ^ 2)) := fun i => by
        unfold psiVM
        have ha0 := hu.1 i; have ha1 := isSimplex3_le_one hu i
        have hb0 := hv.1 i; have hb1 := isSimplex3_le_one hv i
        constructor
        · apply intervalIntegral.integral_nonneg (by linarith); intro x _
          apply intervalIntegral.integral_nonneg (by linarith); intro y _
          exact le_of_lt (Real.exp_pos _)
        · have hin : ∀ x : ℝ, ∫ y in (-L p.2 i / 2)..(L p.2 i / 2),
              Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2) * Real.cos (2 * Real.pi * (x - y))) ≤
              Real.exp ((-ρ) * p.1 * p.2 / (1 - ρ ^ 2)) := fun x => by
            have hm := intervalIntegral.integral_mono_on (by linarith : -L p.2 i / 2 ≤ L p.2 i / 2)
              ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const fun y _ => by
                apply Real.exp_le_exp.mpr
                have hcos : -1 ≤ Real.cos (2 * Real.pi * (x - y)) := Real.neg_one_le_cos _
                have hneg : ρ * p.1 * p.2 / (1 - ρ ^ 2) ≤ 0 := by
                  have : 0 ≤ (-ρ) * p.1 * p.2 / (1 - ρ ^ 2) := by
                    have hα : 0 < -ρ := by linarith
                    positivity
                  linarith [show (-ρ) * p.1 * p.2 / (1 - ρ ^ 2) = -(ρ * p.1 * p.2 / (1 - ρ ^ 2)) by ring]
                nlinarith [show (-ρ) * p.1 * p.2 / (1 - ρ ^ 2) = -(ρ * p.1 * p.2 / (1 - ρ ^ 2)) by ring]
            rw [intervalIntegral.integral_const, smul_eq_mul, show L p.2 i / 2 - (-L p.2 i / 2) = L p.2 i by ring] at hm
            exact le_trans hm (mul_le_of_le_one_left (le_of_lt (Real.exp_pos _)) hb1)
          have hm := intervalIntegral.integral_mono_on (by linarith : -L p.1 i / 2 ≤ L p.1 i / 2)
            ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _).intervalIntegrable _ _)
            intervalIntegrable_const fun x _ => hin x
          rw [intervalIntegral.integral_const, smul_eq_mul, show L p.1 i / 2 - (-L p.1 i / 2) = L p.1 i by ring] at hm
          exact le_trans hm (mul_le_of_le_one_left (le_of_lt (Real.exp_pos _)) ha1)
      have hphi_nn : 0 ≤ phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2) := by
        unfold phiVM; linarith [(hpsi_b 0).1, (hpsi_b 1).1, (hpsi_b 2).1]
      have hphi_le : phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2) ≤ 3 * Real.exp ((-ρ) * p.1 * p.2 / (1 - ρ ^ 2)) := by
        unfold phiVM; linarith [(hpsi_b 0).2, (hpsi_b 1).2, (hpsi_b 2).2]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hW_nn, abs_of_nonneg hphi_nn]
      have := mul_le_mul_of_nonneg_left hphi_le hW_nn; linarith
    have hint_R : Integrable (fun p : ℝ × ℝ => W_ou ρ p.1 p.2 *
        (∑ i : Fin 3, (1 / (2 * Real.pi) ^ 2) *
          ∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
            (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
            (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
            Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂)))) (rayleighMeas.prod rayleighMeas) := by
      have hm_c : ∀ i : Fin 3, StronglyMeasurable (fun p : ℝ × ℝ =>
          ∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
            (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
            (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
            Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂))) := fun i => by
        have hm' : Measurable (fun r : ((ℝ × ℝ) × ℝ) × ℝ =>
            (A i).indicator (fun _ => (1 : ℝ)) (r.1.1.1 * Real.cos r.1.2, r.1.1.1 * Real.sin r.1.2) *
            (A i).indicator (fun _ => (1 : ℝ)) (r.1.1.2 * Real.cos r.2, r.1.1.2 * Real.sin r.2) *
            Real.exp ((ρ * r.1.1.1 * r.1.1.2 / (1 - ρ ^ 2)) * Real.cos (r.1.2 - r.2))) :=
          (((measurable_const.indicator (hA i)).comp (by fun_prop)).mul
            ((measurable_const.indicator (hA i)).comp (by fun_prop))).mul (by fun_prop)
        exact hm'.stronglyMeasurable.integral_prod_right'.integral_prod_right'
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => W_ou ρ p.1 p.2 *
          (∑ i : Fin 3, (1 / (2 * Real.pi) ^ 2) *
            ∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
              (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
              (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
              Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂)))) (rayleighMeas.prod rayleighMeas) := by
        simp only [Fin.sum_univ_three]
        exact ((by unfold W_ou; fun_prop : Continuous _).aestronglyMeasurable).mul
          (((aestronglyMeasurable_const.mul (hm_c 0).aestronglyMeasurable).add
            (aestronglyMeasurable_const.mul (hm_c 1).aestronglyMeasurable)).add
            (aestronglyMeasurable_const.mul (hm_c 2).aestronglyMeasurable))
      refine (hdom_ray.const_mul 3).mono' hm ?_
      filter_upwards [hpos_prod] with p hp
      have hp1 : 0 < p.1 := hp.1; have hp2 : 0 < p.2 := hp.2
      have hW_nn : 0 ≤ W_ou ρ p.1 p.2 := by unfold W_ou; positivity
      have hα_pos : 0 < -ρ := by linarith
      have hexp_le : ∀ θ₁ θ₂ : ℝ, Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂)) ≤
          Real.exp ((-ρ) * p.1 * p.2 / (1 - ρ ^ 2)) := fun θ₁ θ₂ => by
        apply Real.exp_le_exp.mpr
        have hcos := Real.neg_one_le_cos (θ₁ - θ₂)
        have hneg : ρ * p.1 * p.2 / (1 - ρ ^ 2) = -((-ρ) * p.1 * p.2 / (1 - ρ ^ 2)) := by ring
        rw [hneg]; nlinarith [show 0 ≤ (-ρ) * p.1 * p.2 / (1 - ρ ^ 2) by positivity]
      have hcol_b : ∀ i : Fin 3,
          0 ≤ (1 / (2 * Real.pi) ^ 2) * (∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
              (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
              (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
              Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂))) ∧
          (1 / (2 * Real.pi) ^ 2) * (∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
              (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
              (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
              Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂))) ≤
            Real.exp ((-ρ) * p.1 * p.2 / (1 - ρ ^ 2)) := fun i => by
        have hin_nn : ∀ θ₁ : ℝ, 0 ≤ ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
            (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
            (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
            Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂)) := fun θ₁ =>
          setIntegral_nonneg measurableSet_Ioo fun θ₂ _ => by
            have h1 := Set.indicator_nonneg (fun _ _ => zero_le_one) (s := A i) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁)
            have h2 := Set.indicator_nonneg (fun _ _ => zero_le_one) (s := A i) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂)
            positivity
        have hin_le : ∀ θ₁ : ℝ, (∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
            (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
            (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
            Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂))) ≤
            (2 * Real.pi) * Real.exp ((-ρ) * p.1 * p.2 / (1 - ρ ^ 2)) := fun θ₁ => by
          have hm2 : Measurable (fun θ₂ =>
              (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
              (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
              Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂))) :=
            (measurable_const.mul ((measurable_const.indicator (hA i)).comp (by fun_prop))).mul (by fun_prop)
          have hint2 : IntegrableOn _ (Set.Ioo (-Real.pi) Real.pi) volume :=
            (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top :
              volume (Set.Ioo (-Real.pi) Real.pi) ≠ ⊤) (C := Real.exp ((-ρ) * p.1 * p.2 / (1 - ρ ^ 2)))).mono'
              hm2.aestronglyMeasurable (Filter.Eventually.of_forall fun θ₂ => by
                rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
                by_cases h1 : (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) ∈ A i <;>
                by_cases h2 : (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) ∈ A i <;>
                simp [h1, h2, hexp_le θ₁ θ₂, le_of_lt (Real.exp_pos _)])
          have hm := setIntegral_mono_on hint2
            (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ioo fun θ₂ _ => by
              by_cases h1 : (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) ∈ A i <;>
              by_cases h2 : (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) ∈ A i <;>
              simp [h1, h2, hexp_le θ₁ θ₂, le_of_lt (Real.exp_pos _)]
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])] at hm
          linarith
        constructor
        · exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun θ₁ _ => hin_nn θ₁)
        · have hsm1 : StronglyMeasurable (fun θ₁ => ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
              (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
              (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
              Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂))) := by
            have hm : Measurable (fun q : ℝ × ℝ =>
                (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos q.1, p.1 * Real.sin q.1) *
                (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos q.2, p.2 * Real.sin q.2) *
                Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (q.1 - q.2))) :=
              (((measurable_const.indicator (hA i)).comp (by fun_prop)).mul
                ((measurable_const.indicator (hA i)).comp (by fun_prop))).mul (by fun_prop)
            exact hm.stronglyMeasurable.integral_prod_right'
          have hint1 : IntegrableOn _ (Set.Ioo (-Real.pi) Real.pi) volume :=
            (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top :
              volume (Set.Ioo (-Real.pi) Real.pi) ≠ ⊤) (C := (2 * Real.pi) * Real.exp ((-ρ) * p.1 * p.2 / (1 - ρ ^ 2)))).mono'
              hsm1.aestronglyMeasurable (Filter.Eventually.of_forall fun θ₁ => by
                rw [Real.norm_eq_abs, abs_of_nonneg (hin_nn θ₁)]; exact hin_le θ₁)
          have hm := setIntegral_mono_on hint1
            (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ioo fun θ₁ _ => hin_le θ₁
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])] at hm
          have h2pi_ne : (2 * Real.pi) ≠ 0 := by positivity
          calc (1 / (2 * Real.pi) ^ 2) * _
              ≤ (1 / (2 * Real.pi) ^ 2) * ((2 * Real.pi) ^ 2 * Real.exp ((-ρ) * p.1 * p.2 / (1 - ρ ^ 2))) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = Real.exp ((-ρ) * p.1 * p.2 / (1 - ρ ^ 2)) := by field_simp [h2pi_ne]
      have hsum_nn : 0 ≤ ∑ i : Fin 3, (1 / (2 * Real.pi) ^ 2) * _ :=
        Finset.sum_nonneg fun i _ => (hcol_b i).1
      have hsum_le : (∑ i : Fin 3, (1 / (2 * Real.pi) ^ 2) * _) ≤ 3 * Real.exp ((-ρ) * p.1 * p.2 / (1 - ρ ^ 2)) := by
        simp only [Fin.sum_univ_three]; linarith [(hcol_b 0).2, (hcol_b 1).2, (hcol_b 2).2]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hW_nn, abs_of_nonneg hsum_nn]
      have := mul_le_mul_of_nonneg_left hsum_le hW_nn; linarith
    refine integral_mono_ae hint_L hint_R ?_
    filter_upwards [hpos_prod] with p hp
    have hp1 : 0 < p.1 := hp.1; have hp2 : 0 < p.2 := hp.2
    have hW_nn : 0 ≤ W_ou ρ p.1 p.2 := by unfold W_ou; positivity
    refine mul_le_mul_of_nonneg_left ?_ hW_nn
    unfold phiVM; rw [Fin.sum_univ_three]
    have hcol : ∀ i : Fin 3,
        psiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1 i) (L p.2 i) ≤
        (1 / (2 * Real.pi) ^ 2) *
          ∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
            (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
            (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
            Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂)) := by
      intro i
      let S : Set ℝ := {θ | (p.1 * Real.cos θ, p.1 * Real.sin θ) ∈ A i}
      let T : Set ℝ := {θ | (p.2 * Real.cos θ, p.2 * Real.sin θ) ∈ A i}
      have hS : MeasurableSet S := measurableSet_preimage (by fun_prop) (hA.meas i)
      have hT : MeasurableSet T := measurableSet_preimage (by fun_prop) (hA.meas i)
      have hz_nn : 0 ≤ (-ρ) * p.1 * p.2 / (1 - ρ ^ 2) := by
        have hα : 0 < -ρ := by linarith
        positivity
      have hr := circular_riesz_Ioo_neg hz_nn hS hT
      have hneg : -((-ρ) * p.1 * p.2 / (1 - ρ ^ 2)) = ρ * p.1 * p.2 / (1 - ρ ^ 2) := by ring
      rw [hneg] at hr
      have hL1 : L p.1 i = volume.real (S ∩ Set.Ioo (-Real.pi) Real.pi) / (2 * Real.pi) :=
        sliceFrac_eq_vol (hA.meas i) p.1
      have hL2 : L p.2 i = volume.real (T ∩ Set.Ioo (-Real.pi) Real.pi) / (2 * Real.pi) :=
        sliceFrac_eq_vol (hA.meas i) p.2
      rw [hL1, hL2]
      refine le_trans hr (le_of_eq ?_)
      congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun θ₁ _ => ?_
      refine setIntegral_congr_fun measurableSet_Ioo fun θ₂ _ => ?_
      have h1 : S.indicator (fun _ => (1 : ℝ)) θ₁ = (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) := by
        by_cases h : θ₁ ∈ S
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) ∈ A i from h)]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) ∉ A i from h)]
      have h2 : T.indicator (fun _ => (1 : ℝ)) θ₂ = (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) := by
        by_cases h : θ₂ ∈ T
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) ∈ A i from h)]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) ∉ A i from h)]
      rw [h1, h2]
    linarith [hcol 0, hcol 1, hcol 2]
  -- Step 2: Apply `plurality_q3_neg_rho_radial_all` + `gaussianNoiseStab2D_standardSimplex2D`!
  have hrad := plurality_q3_neg_rho_radial_all hρ_lo hρ_hi
    (L := L) (fun i => aestronglyMeasurable_sliceFrac (hA.meas i)) (fun r _ => isSimplex3_sliceFrac hA r)
  rw [gaussianNoiseStab2D_standardSimplex2D hρ2]
  have hdiff_split :
      ∫ p : ℝ × ℝ, W_ou (-ρ) p.1 p.2 *
        (phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2)
         - phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) m0Simplex m0Simplex) ∂(rayleighMeas.prod rayleighMeas) =
      (∫ p : ℝ × ℝ, W_ou ρ p.1 p.2 * phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2) ∂(rayleighMeas.prod rayleighMeas))
      - (∫ p : ℝ × ℝ, W_ou ρ p.1 p.2 * phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) m0Simplex m0Simplex ∂(rayleighMeas.prod rayleighMeas)) := by
    have hdom_ray : Integrable (fun p : ℝ × ℝ => W_ou ρ p.1 p.2 * Real.exp ((-ρ) * p.1 * p.2 / (1 - ρ ^ 2)))
        (rayleighMeas.prod rayleighMeas) := by
      set α : ℝ := -ρ; have hα0 : 0 < α := by linarith; have hα1 : α < 1 := by linarith
      set c0 : ℝ := 1 / (2 * (1 + α)); have hc0 : 0 < c0 := by positivity
      have h1d : Integrable (fun r : ℝ => Real.exp ((α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2)) rayleighMeas := by
        unfold rayleighMeas
        rw [integrable_withDensity_iff (measurable_rayleighWeight_2d.ennreal_ofReal)
            (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        have hpos : Integrable (fun r : ℝ => r * Real.exp (-c0 * r ^ 2)) (volume.restrict (Set.Ioi 0)) := by
          have hb := (integrable_rpow_mul_exp_neg_mul_sq hc0 (show (-1 : ℝ) < (1 : ℝ) by norm_num)).integrableOn (s := Set.Ioi 0)
          refine hb.congr_fun (fun r _ => by dsimp only; rw [Real.rpow_one]) measurableSet_Ioi
        refine hpos.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr0 : 0 < r := hr; unfold rayleighWeight; rw [ENNReal.toReal_ofReal (by positivity)]
        have hexp : Real.exp ((α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2) * Real.exp (-r ^ 2 / 2) = Real.exp (-c0 * r ^ 2) := by
          rw [← Real.exp_add]; congr 1; dsimp only [c0]
          have hα2 : α ^ 2 = ρ ^ 2 := by dsimp only [α]; ring
          have h1 : 1 - ρ ^ 2 = (1 - α) * (1 + α) := by rw [← hα2]; ring
          have h2 : α - ρ ^ 2 = α * (1 - α) := by rw [← hα2]; ring
          rw [h1, h2]; field_simp [show 1 - α ≠ 0 by linarith, show 1 + α ≠ 0 by linarith]; ring
        calc r * Real.exp (-c0 * r ^ 2)
            = r * (Real.exp ((α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2) * Real.exp (-r ^ 2 / 2)) := by rw [hexp]
          _ = Real.exp ((α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2) * (r * Real.exp (-r ^ 2 / 2)) := by ring
      refine ((h1d.mul_prod h1d).const_mul (1 / (1 - ρ ^ 2))).mono' (by unfold W_ou; fun_prop : Continuous _).aestronglyMeasurable ?_
      filter_upwards with p
      have hW_nn : 0 ≤ W_ou ρ p.1 p.2 := by unfold W_ou; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hW_nn (le_of_lt (Real.exp_pos _)))]
      unfold W_ou
      have hle : -(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) + α * p.1 * p.2 / (1 - ρ ^ 2) ≤
          (α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2 + (α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2 := by
        have hsq : 0 ≤ α * (p.1 - p.2) ^ 2 / (2 * (1 - ρ ^ 2)) := by positivity
        have heq : (α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2 + (α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2
            - (-(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) + α * p.1 * p.2 / (1 - ρ ^ 2))
            = α * (p.1 - p.2) ^ 2 / (2 * (1 - ρ ^ 2)) := by field_simp [ne_of_gt hs2]; ring
        linarith
      calc Real.exp (-ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2) / (2 * (1 - ρ ^ 2))) / (1 - ρ ^ 2) * Real.exp (α * p.1 * p.2 / (1 - ρ ^ 2))
          = (1 / (1 - ρ ^ 2)) * Real.exp (-(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) + α * p.1 * p.2 / (1 - ρ ^ 2)) := by
            rw [Real.exp_add, show -(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) = -ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2) / (2 * (1 - ρ ^ 2)) by ring]; ring
        _ ≤ (1 / (1 - ρ ^ 2)) * Real.exp ((α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2 + (α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity)
        _ = (1 / (1 - ρ ^ 2)) * (Real.exp ((α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2) * Real.exp ((α - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2)) := by
            rw [Real.exp_add]
    have hint1 : Integrable (fun p : ℝ × ℝ => W_ou ρ p.1 p.2 * phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2))
        (rayleighMeas.prod rayleighMeas) := by
      have hz_m : AEStronglyMeasurable (fun p : ℝ × ℝ => ρ * p.1 * p.2 / (1 - ρ ^ 2)) (rayleighMeas.prod rayleighMeas) :=
        (by fun_prop : Continuous _).aestronglyMeasurable
      have hpsi_m : ∀ i, AEStronglyMeasurable (fun p : ℝ × ℝ => psiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1 i) (L p.2 i))
          (rayleighMeas.prod rayleighMeas) := fun i =>
        continuous_psiVM.comp_aestronglyMeasurable
          ((hz_m.prodMk ((aestronglyMeasurable_sliceFrac (hA.meas i)).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).prodMk
            ((aestronglyMeasurable_sliceFrac (hA.meas i)).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
      refine (hdom_ray.const_mul 3).mono'
        (((by unfold W_ou; fun_prop : Continuous _).aestronglyMeasurable).mul (((hpsi_m 0).add (hpsi_m 1)).add (hpsi_m 2))) ?_
      filter_upwards [hpos_prod] with p hp
      have hp1 : 0 < p.1 := hp.1; have hp2 : 0 < p.2 := hp.2
      have hW_nn : 0 ≤ W_ou ρ p.1 p.2 := by unfold W_ou; positivity
      have hu := isSimplex3_sliceFrac hA p.1; have hv := isSimplex3_sliceFrac hA p.2
      have hpsi_b : ∀ i, 0 ≤ psiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1 i) (L p.2 i) ∧
          psiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1 i) (L p.2 i) ≤ Real.exp ((-ρ) * p.1 * p.2 / (1 - ρ ^ 2)) := fun i => by
        unfold psiVM; have ha0 := hu.1 i; have ha1 := isSimplex3_le_one hu i
        have hb0 := hv.1 i; have hb1 := isSimplex3_le_one hv i
        constructor
        · apply intervalIntegral.integral_nonneg (by linarith); intro x _
          apply intervalIntegral.integral_nonneg (by linarith); intro y _
          exact le_of_lt (Real.exp_pos _)
        · have hin : ∀ x : ℝ, ∫ y in (-L p.2 i / 2)..(L p.2 i / 2),
              Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2) * Real.cos (2 * Real.pi * (x - y))) ≤
              Real.exp ((-ρ) * p.1 * p.2 / (1 - ρ ^ 2)) := fun x => by
            have hm := intervalIntegral.integral_mono_on (by linarith : -L p.2 i / 2 ≤ L p.2 i / 2)
              ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const fun y _ => by
                apply Real.exp_le_exp.mpr
                have hcos := Real.neg_one_le_cos (2 * Real.pi * (x - y))
                have hα : 0 < -ρ := by linarith
                nlinarith [show (-ρ) * p.1 * p.2 / (1 - ρ ^ 2) = -(ρ * p.1 * p.2 / (1 - ρ ^ 2)) by ring,
                  show 0 ≤ (-ρ) * p.1 * p.2 / (1 - ρ ^ 2) by positivity]
            rw [intervalIntegral.integral_const, smul_eq_mul, show L p.2 i / 2 - (-L p.2 i / 2) = L p.2 i by ring] at hm
            exact le_trans hm (mul_le_of_le_one_left (le_of_lt (Real.exp_pos _)) hb1)
          have hm := intervalIntegral.integral_mono_on (by linarith : -L p.1 i / 2 ≤ L p.1 i / 2)
            ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _).intervalIntegrable _ _)
            intervalIntegrable_const fun x _ => hin x
          rw [intervalIntegral.integral_const, smul_eq_mul, show L p.1 i / 2 - (-L p.1 i / 2) = L p.1 i by ring] at hm
          exact le_trans hm (mul_le_of_le_one_left (le_of_lt (Real.exp_pos _)) ha1)
      have hphi_nn : 0 ≤ phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2) := by
        unfold phiVM; linarith [(hpsi_b 0).1, (hpsi_b 1).1, (hpsi_b 2).1]
      have hphi_le : phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2) ≤ 3 * Real.exp ((-ρ) * p.1 * p.2 / (1 - ρ ^ 2)) := by
        unfold phiVM; linarith [(hpsi_b 0).2, (hpsi_b 1).2, (hpsi_b 2).2]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hW_nn, abs_of_nonneg hphi_nn]
      have := mul_le_mul_of_nonneg_left hphi_le hW_nn; linarith
    have hint2 : Integrable (fun p : ℝ × ℝ => W_ou ρ p.1 p.2 * phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) m0Simplex m0Simplex)
        (rayleighMeas.prod rayleighMeas) := by
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => W_ou ρ p.1 p.2 * phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) m0Simplex m0Simplex)
          (rayleighMeas.prod rayleighMeas) := by
        simp_rw [phiVM_m0]
        exact ((by unfold W_ou; fun_prop : Continuous _).aestronglyMeasurable).mul
          ((continuous_psiVM.comp (((by fun_prop : Continuous fun p : ℝ × ℝ => ρ * p.1 * p.2 / (1 - ρ ^ 2)).prodMk continuous_const).prodMk continuous_const)).aestronglyMeasurable.const_mul 3)
      refine (hdom_ray.const_mul 3).mono' hm ?_
      filter_upwards [hpos_prod] with p hp
      have hp1 : 0 < p.1 := hp.1; have hp2 : 0 < p.2 := hp.2
      have hW_nn : 0 ≤ W_ou ρ p.1 p.2 := by unfold W_ou; positivity
      have hpsi_b : 0 ≤ psiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (1 / 3) (1 / 3) ∧
          psiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (1 / 3) (1 / 3) ≤ Real.exp ((-ρ) * p.1 * p.2 / (1 - ρ ^ 2)) := by
        unfold psiVM; constructor
        · apply intervalIntegral.integral_nonneg (by norm_num); intro x _
          apply intervalIntegral.integral_nonneg (by norm_num); intro y _; exact le_of_lt (Real.exp_pos _)
        · have hin : ∀ x : ℝ, ∫ y in (-(1 / 3 : ℝ) / 2)..((1 / 3 : ℝ) / 2),
              Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2) * Real.cos (2 * Real.pi * (x - y))) ≤
              Real.exp ((-ρ) * p.1 * p.2 / (1 - ρ ^ 2)) := fun x => by
            have hm := intervalIntegral.integral_mono_on (by norm_num)
              ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const fun y _ => by
                apply Real.exp_le_exp.mpr
                have hcos := Real.neg_one_le_cos (2 * Real.pi * (x - y))
                have hα : 0 < -ρ := by linarith
                nlinarith [show (-ρ) * p.1 * p.2 / (1 - ρ ^ 2) = -(ρ * p.1 * p.2 / (1 - ρ ^ 2)) by ring,
                  show 0 ≤ (-ρ) * p.1 * p.2 / (1 - ρ ^ 2) by positivity]
            rw [intervalIntegral.integral_const, smul_eq_mul] at hm
            nlinarith [Real.exp_pos ((-ρ) * p.1 * p.2 / (1 - ρ ^ 2))]
          have hm := intervalIntegral.integral_mono_on (by norm_num)
            ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _).intervalIntegrable _ _)
            intervalIntegrable_const fun x _ => hin x
          rw [intervalIntegral.integral_const, smul_eq_mul] at hm
          nlinarith [Real.exp_pos ((-ρ) * p.1 * p.2 / (1 - ρ ^ 2))]
      rw [phiVM_m0, Real.norm_eq_abs, abs_mul, abs_of_nonneg hW_nn, abs_of_nonneg (by linarith [hpsi_b.1])]
      have := mul_le_mul_of_nonneg_left (show 3 * psiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (1 / 3) (1 / 3) ≤ 3 * Real.exp ((-ρ) * p.1 * p.2 / (1 - ρ ^ 2)) by linarith [hpsi_b.2]) hW_nn
      linarith
    have hfun : (fun p : ℝ × ℝ => W_ou (-ρ) p.1 p.2 *
        (phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2)
         - phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) m0Simplex m0Simplex)) =
        fun p => W_ou ρ p.1 p.2 * phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2)
          - W_ou ρ p.1 p.2 * phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) m0Simplex m0Simplex := by
      funext p; rw [hW_neg]; ring
    rw [hfun, integral_sub hint1 hint2]
  linarith

/-- **CROWN JEWEL 2 — End-to-End 2D Standard Simplex Theorem for Positive Correlations `ρ ∈ (0, 9/20]`**:
For **EVERY** positive correlation `ρ ∈ (0, 9/20] = (0, 0.45]` — strictly beating Heilman (Aug 2026,
`arXiv:2608.00333`) `(0, 2/5] = (0, 0.40]` — and **EVERY** balanced measurable 3-partition `A` of
`(ℝ², γ₂)` (`gaussian2D (A i) = 1 / 3`), the literal 2D Standard Simplex `standardSimplex2D` globally
**maximizes** Gaussian noise stability:
$$\operatorname{Stab}_\rho(A) \le \operatorname{Stab}_\rho(\mathcal{S}_3).$$ -/
theorem gaussian_standard_simplex_2d_pos
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 9 / 20)
    {A : Fin 3 → Set (ℝ × ℝ)} (hA : IsPartition3 A)
    (hbal : ∀ i : Fin 3, gaussian2D (A i) = 1 / 3) :
    gaussianNoiseStab2D ρ A ≤ gaussianNoiseStab2D ρ standardSimplex2D := by
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have hs2 : 0 < 1 - ρ ^ 2 := by linarith
  let L : ℝ → Fin 3 → ℝ := fun r i => sliceFrac (A i) r
  have hL_bal : ∀ i : Fin 3, ∫ r, L r i ∂rayleighMeas = 1 / 3 := fun i => by
    rw [← gaussian2D_toReal_eq_rayleigh (hA.meas i), hbal i]; norm_num
  have hpos_ae : ∀ᵐ r ∂rayleighMeas, 0 < r := by
    unfold rayleighMeas
    exact ae_iff.mpr (withDensity_absolutelyContinuous _ _ (ae_iff.mp (ae_restrict_mem measurableSet_Ioi)))
  have hpos_prod : ∀ᵐ p : ℝ × ℝ ∂(rayleighMeas.prod rayleighMeas), 0 < p.1 ∧ 0 < p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hpos_ae).and (Measure.quasiMeasurePreserving_snd.ae hpos_ae)
  -- Dominating kernel on `rayleighMeas × rayleighMeas`:
  have hdom_ray : Integrable (fun p : ℝ × ℝ => W_ou ρ p.1 p.2 * Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2)))
      (rayleighMeas.prod rayleighMeas) := by
    set c0 : ℝ := 1 / (2 * (1 + ρ)); have hc0 : 0 < c0 := by positivity
    have h1d : Integrable (fun r : ℝ => Real.exp ((ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2)) rayleighMeas := by
      unfold rayleighMeas
      rw [integrable_withDensity_iff (measurable_rayleighWeight_2d.ennreal_ofReal)
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hpos : Integrable (fun r : ℝ => r * Real.exp (-c0 * r ^ 2)) (volume.restrict (Set.Ioi 0)) := by
        have hb := (integrable_rpow_mul_exp_neg_mul_sq hc0 (show (-1 : ℝ) < (1 : ℝ) by norm_num)).integrableOn (s := Set.Ioi 0)
        refine hb.congr_fun (fun r _ => by dsimp only; rw [Real.rpow_one]) measurableSet_Ioi
      refine hpos.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr; unfold rayleighWeight; rw [ENNReal.toReal_ofReal (by positivity)]
      have hexp : Real.exp ((ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2) * Real.exp (-r ^ 2 / 2) = Real.exp (-c0 * r ^ 2) := by
        rw [← Real.exp_add]; congr 1; dsimp only [c0]
        have h1 : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
        have h2 : ρ - ρ ^ 2 = ρ * (1 - ρ) := by ring
        rw [h1, h2]; field_simp [show 1 - ρ ≠ 0 by linarith, show 1 + ρ ≠ 0 by linarith]; ring
      calc r * Real.exp (-c0 * r ^ 2)
          = r * (Real.exp ((ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2) * Real.exp (-r ^ 2 / 2)) := by rw [hexp]
        _ = Real.exp ((ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2) * (r * Real.exp (-r ^ 2 / 2)) := by ring
    refine ((h1d.mul_prod h1d).const_mul (1 / (1 - ρ ^ 2))).mono' (by unfold W_ou; fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards with p
    have hW_nn : 0 ≤ W_ou ρ p.1 p.2 := by unfold W_ou; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hW_nn (le_of_lt (Real.exp_pos _)))]
    unfold W_ou
    have hle : -(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) + ρ * p.1 * p.2 / (1 - ρ ^ 2) ≤
        (ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2 + (ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2 := by
      have hsq : 0 ≤ ρ * (p.1 - p.2) ^ 2 / (2 * (1 - ρ ^ 2)) := by positivity
      have heq : (ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2 + (ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2
          - (-(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) + ρ * p.1 * p.2 / (1 - ρ ^ 2))
          = ρ * (p.1 - p.2) ^ 2 / (2 * (1 - ρ ^ 2)) := by field_simp [ne_of_gt hs2]; ring
      linarith
    calc Real.exp (-ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2) / (2 * (1 - ρ ^ 2))) / (1 - ρ ^ 2) * Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2))
        = (1 / (1 - ρ ^ 2)) * Real.exp (-(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) + ρ * p.1 * p.2 / (1 - ρ ^ 2)) := by
          rw [Real.exp_add, show -(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) = -ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2) / (2 * (1 - ρ ^ 2)) by ring]; ring
      _ ≤ (1 / (1 - ρ ^ 2)) * Real.exp ((ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2 + (ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity)
      _ = (1 / (1 - ρ ^ 2)) * (Real.exp ((ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2) * Real.exp ((ρ - ρ ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2)) := by
          rw [Real.exp_add]
  have hint_L : Integrable (fun p : ℝ × ℝ => W_ou ρ p.1 p.2 * phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2))
      (rayleighMeas.prod rayleighMeas) := by
    have hz_m : AEStronglyMeasurable (fun p : ℝ × ℝ => ρ * p.1 * p.2 / (1 - ρ ^ 2)) (rayleighMeas.prod rayleighMeas) :=
      (by fun_prop : Continuous _).aestronglyMeasurable
    have hpsi_m : ∀ i, AEStronglyMeasurable (fun p : ℝ × ℝ => psiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1 i) (L p.2 i))
        (rayleighMeas.prod rayleighMeas) := fun i =>
      continuous_psiVM.comp_aestronglyMeasurable
        ((hz_m.prodMk ((aestronglyMeasurable_sliceFrac (hA.meas i)).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).prodMk
          ((aestronglyMeasurable_sliceFrac (hA.meas i)).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
    refine (hdom_ray.const_mul 3).mono'
      (((by unfold W_ou; fun_prop : Continuous _).aestronglyMeasurable).mul (((hpsi_m 0).add (hpsi_m 1)).add (hpsi_m 2))) ?_
    filter_upwards [hpos_prod] with p hp
    have hp1 : 0 < p.1 := hp.1; have hp2 : 0 < p.2 := hp.2
    have hW_nn : 0 ≤ W_ou ρ p.1 p.2 := by unfold W_ou; positivity
    have hznn : 0 ≤ ρ * p.1 * p.2 / (1 - ρ ^ 2) := by positivity
    have hu := isSimplex3_sliceFrac hA p.1; have hv := isSimplex3_sliceFrac hA p.2
    have hpsi_b : ∀ i, 0 ≤ psiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1 i) (L p.2 i) ∧
        psiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1 i) (L p.2 i) ≤ Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2)) := fun i => by
      unfold psiVM; have ha0 := hu.1 i; have ha1 := isSimplex3_le_one hu i
      have hb0 := hv.1 i; have hb1 := isSimplex3_le_one hv i
      constructor
      · apply intervalIntegral.integral_nonneg (by linarith); intro x _
        apply intervalIntegral.integral_nonneg (by linarith); intro y _; exact le_of_lt (Real.exp_pos _)
      · have hin : ∀ x : ℝ, ∫ y in (-L p.2 i / 2)..(L p.2 i / 2),
            Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2) * Real.cos (2 * Real.pi * (x - y))) ≤
            Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2)) := fun x => by
          have hm := intervalIntegral.integral_mono_on (by linarith : -L p.2 i / 2 ≤ L p.2 i / 2)
            ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const fun y _ =>
            Real.exp_le_exp.mpr (by nlinarith [Real.cos_le_one (2 * Real.pi * (x - y))])
          rw [intervalIntegral.integral_const, smul_eq_mul, show L p.2 i / 2 - (-L p.2 i / 2) = L p.2 i by ring] at hm
          exact le_trans hm (mul_le_of_le_one_left (le_of_lt (Real.exp_pos _)) hb1)
        have hm := intervalIntegral.integral_mono_on (by linarith : -L p.1 i / 2 ≤ L p.1 i / 2)
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _).intervalIntegrable _ _)
          intervalIntegrable_const fun x _ => hin x
        rw [intervalIntegral.integral_const, smul_eq_mul, show L p.1 i / 2 - (-L p.1 i / 2) = L p.1 i by ring] at hm
        exact le_trans hm (mul_le_of_le_one_left (le_of_lt (Real.exp_pos _)) ha1)
    have hphi_nn : 0 ≤ phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2) := by
      unfold phiVM; linarith [(hpsi_b 0).1, (hpsi_b 1).1, (hpsi_b 2).1]
    have hphi_le : phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2) ≤ 3 * Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2)) := by
      unfold phiVM; linarith [(hpsi_b 0).2, (hpsi_b 1).2, (hpsi_b 2).2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hW_nn, abs_of_nonneg hphi_nn]
    have := mul_le_mul_of_nonneg_left hphi_le hW_nn; linarith
  have hint_m0 : Integrable (fun p : ℝ × ℝ => W_ou ρ p.1 p.2 * phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) m0Simplex m0Simplex)
      (rayleighMeas.prod rayleighMeas) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => W_ou ρ p.1 p.2 * phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) m0Simplex m0Simplex)
        (rayleighMeas.prod rayleighMeas) := by
      simp_rw [phiVM_m0]
      exact ((by unfold W_ou; fun_prop : Continuous _).aestronglyMeasurable).mul
        ((continuous_psiVM.comp (((by fun_prop : Continuous fun p : ℝ × ℝ => ρ * p.1 * p.2 / (1 - ρ ^ 2)).prodMk continuous_const).prodMk continuous_const)).aestronglyMeasurable.const_mul 3)
    refine (hdom_ray.const_mul 3).mono' hm ?_
    filter_upwards [hpos_prod] with p hp
    have hp1 : 0 < p.1 := hp.1; have hp2 : 0 < p.2 := hp.2
    have hW_nn : 0 ≤ W_ou ρ p.1 p.2 := by unfold W_ou; positivity
    have hznn : 0 ≤ ρ * p.1 * p.2 / (1 - ρ ^ 2) := by positivity
    have hpsi_b : 0 ≤ psiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (1 / 3) (1 / 3) ∧
        psiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (1 / 3) (1 / 3) ≤ Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2)) := by
      unfold psiVM; constructor
      · apply intervalIntegral.integral_nonneg (by norm_num); intro x _
        apply intervalIntegral.integral_nonneg (by norm_num); intro y _; exact le_of_lt (Real.exp_pos _)
      · have hin : ∀ x : ℝ, ∫ y in (-(1 / 3 : ℝ) / 2)..((1 / 3 : ℝ) / 2),
            Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2) * Real.cos (2 * Real.pi * (x - y))) ≤
            Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2)) := fun x => by
          have hm := intervalIntegral.integral_mono_on (by norm_num)
            ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const fun y _ =>
            Real.exp_le_exp.mpr (by nlinarith [Real.cos_le_one (2 * Real.pi * (x - y))])
          rw [intervalIntegral.integral_const, smul_eq_mul] at hm
          nlinarith [Real.exp_pos (ρ * p.1 * p.2 / (1 - ρ ^ 2))]
        have hm := intervalIntegral.integral_mono_on (by norm_num)
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _).intervalIntegrable _ _)
          intervalIntegrable_const fun x _ => hin x
        rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        nlinarith [Real.exp_pos (ρ * p.1 * p.2 / (1 - ρ ^ 2))]
    rw [phiVM_m0, Real.norm_eq_abs, abs_mul, abs_of_nonneg hW_nn, abs_of_nonneg (by linarith [hpsi_b.1])]
    have := mul_le_mul_of_nonneg_left (show 3 * psiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (1 / 3) (1 / 3) ≤ 3 * Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2)) by linarith [hpsi_b.2]) hW_nn
    linarith
  -- Step 1: Circular Riesz–Baernstein upper bound `Stab_ρ(A) ≤ R_{3, ρ}[L]`!
  have hriesz :
      gaussianNoiseStab2D ρ A ≤
        ∫ p : ℝ × ℝ, W_ou ρ p.1 p.2 * phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2)
          ∂(rayleighMeas.prod rayleighMeas) := by
    rw [gaussianNoiseStab2D_eq_polar hρ2 hA.meas]
    have hint_A_pol : Integrable (fun p : ℝ × ℝ => W_ou ρ p.1 p.2 *
        (∑ i : Fin 3, (1 / (2 * Real.pi) ^ 2) *
          ∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
            (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
            (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
            Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂)))) (rayleighMeas.prod rayleighMeas) := by
      have hm_c : ∀ i : Fin 3, StronglyMeasurable (fun p : ℝ × ℝ =>
          ∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
            (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
            (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
            Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂))) := fun i => by
        have hm' : Measurable (fun r : ((ℝ × ℝ) × ℝ) × ℝ =>
            (A i).indicator (fun _ => (1 : ℝ)) (r.1.1.1 * Real.cos r.1.2, r.1.1.1 * Real.sin r.1.2) *
            (A i).indicator (fun _ => (1 : ℝ)) (r.1.1.2 * Real.cos r.2, r.1.1.2 * Real.sin r.2) *
            Real.exp ((ρ * r.1.1.1 * r.1.1.2 / (1 - ρ ^ 2)) * Real.cos (r.1.2 - r.2))) :=
          (((measurable_const.indicator (hA i)).comp (by fun_prop)).mul
            ((measurable_const.indicator (hA i)).comp (by fun_prop))).mul (by fun_prop)
        exact hm'.stronglyMeasurable.integral_prod_right'.integral_prod_right'
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => W_ou ρ p.1 p.2 *
          (∑ i : Fin 3, (1 / (2 * Real.pi) ^ 2) *
            ∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
              (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
              (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
              Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂)))) (rayleighMeas.prod rayleighMeas) := by
        simp only [Fin.sum_univ_three]
        exact ((by unfold W_ou; fun_prop : Continuous _).aestronglyMeasurable).mul
          (((aestronglyMeasurable_const.mul (hm_c 0).aestronglyMeasurable).add
            (aestronglyMeasurable_const.mul (hm_c 1).aestronglyMeasurable)).add
            (aestronglyMeasurable_const.mul (hm_c 2).aestronglyMeasurable))
      refine (hdom_ray.const_mul 3).mono' hm ?_
      filter_upwards [hpos_prod] with p hp
      have hp1 : 0 < p.1 := hp.1; have hp2 : 0 < p.2 := hp.2
      have hW_nn : 0 ≤ W_ou ρ p.1 p.2 := by unfold W_ou; positivity
      have hznn : 0 ≤ ρ * p.1 * p.2 / (1 - ρ ^ 2) := by positivity
      have hexp_le : ∀ θ₁ θ₂ : ℝ, Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂)) ≤
          Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2)) := fun θ₁ θ₂ =>
        Real.exp_le_exp.mpr (by nlinarith [Real.cos_le_one (θ₁ - θ₂)])
      have hcol_b : ∀ i : Fin 3,
          0 ≤ (1 / (2 * Real.pi) ^ 2) * (∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
              (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
              (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
              Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂))) ∧
          (1 / (2 * Real.pi) ^ 2) * (∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
              (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
              (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
              Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂))) ≤
            Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2)) := fun i => by
        have hin_nn : ∀ θ₁ : ℝ, 0 ≤ ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
            (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
            (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
            Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂)) := fun θ₁ =>
          setIntegral_nonneg measurableSet_Ioo fun θ₂ _ => by
            have h1 := Set.indicator_nonneg (fun _ _ => zero_le_one) (s := A i) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁)
            have h2 := Set.indicator_nonneg (fun _ _ => zero_le_one) (s := A i) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂)
            positivity
        have hin_le : ∀ θ₁ : ℝ, (∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
            (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
            (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
            Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂))) ≤
            (2 * Real.pi) * Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2)) := fun θ₁ => by
          have hm2 : Measurable (fun θ₂ =>
              (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
              (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
              Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂))) :=
            (measurable_const.mul ((measurable_const.indicator (hA i)).comp (by fun_prop))).mul (by fun_prop)
          have hint2 : IntegrableOn _ (Set.Ioo (-Real.pi) Real.pi) volume :=
            (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top :
              volume (Set.Ioo (-Real.pi) Real.pi) ≠ ⊤) (C := Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2)))).mono'
              hm2.aestronglyMeasurable (Filter.Eventually.of_forall fun θ₂ => by
                rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
                by_cases h1 : (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) ∈ A i <;>
                by_cases h2 : (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) ∈ A i <;>
                simp [h1, h2, hexp_le θ₁ θ₂, le_of_lt (Real.exp_pos _)])
          have hm := setIntegral_mono_on hint2
            (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ioo fun θ₂ _ => by
              by_cases h1 : (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) ∈ A i <;>
              by_cases h2 : (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) ∈ A i <;>
              simp [h1, h2, hexp_le θ₁ θ₂, le_of_lt (Real.exp_pos _)]
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])] at hm
          linarith
        constructor
        · exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun θ₁ _ => hin_nn θ₁)
        · have hsm1 : StronglyMeasurable (fun θ₁ => ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
              (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
              (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
              Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂))) := by
            have hm : Measurable (fun q : ℝ × ℝ =>
                (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos q.1, p.1 * Real.sin q.1) *
                (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos q.2, p.2 * Real.sin q.2) *
                Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (q.1 - q.2))) :=
              (((measurable_const.indicator (hA i)).comp (by fun_prop)).mul
                ((measurable_const.indicator (hA i)).comp (by fun_prop))).mul (by fun_prop)
            exact hm.stronglyMeasurable.integral_prod_right'
          have hint1 : IntegrableOn _ (Set.Ioo (-Real.pi) Real.pi) volume :=
            (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top :
              volume (Set.Ioo (-Real.pi) Real.pi) ≠ ⊤) (C := (2 * Real.pi) * Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2)))).mono'
              hsm1.aestronglyMeasurable (Filter.Eventually.of_forall fun θ₁ => by
                rw [Real.norm_eq_abs, abs_of_nonneg (hin_nn θ₁)]; exact hin_le θ₁)
          have hm := setIntegral_mono_on hint1
            (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ioo fun θ₁ _ => hin_le θ₁
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])] at hm
          have h2pi_ne : (2 * Real.pi) ≠ 0 := by positivity
          calc (1 / (2 * Real.pi) ^ 2) * _
              ≤ (1 / (2 * Real.pi) ^ 2) * ((2 * Real.pi) ^ 2 * Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2))) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2)) := by field_simp [h2pi_ne]
      have hsum_nn : 0 ≤ ∑ i : Fin 3, (1 / (2 * Real.pi) ^ 2) * _ :=
        Finset.sum_nonneg fun i _ => (hcol_b i).1
      have hsum_le : (∑ i : Fin 3, (1 / (2 * Real.pi) ^ 2) * _) ≤ 3 * Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2)) := by
        simp only [Fin.sum_univ_three]; linarith [(hcol_b 0).2, (hcol_b 1).2, (hcol_b 2).2]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hW_nn, abs_of_nonneg hsum_nn]
      have := mul_le_mul_of_nonneg_left hsum_le hW_nn; linarith
    refine integral_mono_ae hint_A_pol hint_L ?_
    filter_upwards [hpos_prod] with p hp
    have hp1 : 0 < p.1 := hp.1; have hp2 : 0 < p.2 := hp.2
    have hW_nn : 0 ≤ W_ou ρ p.1 p.2 := by unfold W_ou; positivity
    refine mul_le_mul_of_nonneg_left ?_ hW_nn
    unfold phiVM; rw [Fin.sum_univ_three]
    have hcol : ∀ i : Fin 3,
        (1 / (2 * Real.pi) ^ 2) *
          ∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
            (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) *
            (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) *
            Real.exp ((ρ * p.1 * p.2 / (1 - ρ ^ 2)) * Real.cos (θ₁ - θ₂)) ≤
        psiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1 i) (L p.2 i) := by
      intro i
      let S : Set ℝ := {θ | (p.1 * Real.cos θ, p.1 * Real.sin θ) ∈ A i}
      let T : Set ℝ := {θ | (p.2 * Real.cos θ, p.2 * Real.sin θ) ∈ A i}
      have hS : MeasurableSet S := measurableSet_preimage (by fun_prop) (hA.meas i)
      have hT : MeasurableSet T := measurableSet_preimage (by fun_prop) (hA.meas i)
      have hz_nn : 0 ≤ ρ * p.1 * p.2 / (1 - ρ ^ 2) := by positivity
      have hr := circular_riesz_Ioo_pos hz_nn hS hT
      have hL1 : L p.1 i = volume.real (S ∩ Set.Ioo (-Real.pi) Real.pi) / (2 * Real.pi) :=
        sliceFrac_eq_vol (hA.meas i) p.1
      have hL2 : L p.2 i = volume.real (T ∩ Set.Ioo (-Real.pi) Real.pi) / (2 * Real.pi) :=
        sliceFrac_eq_vol (hA.meas i) p.2
      rw [hL1, hL2]
      refine le_trans (le_of_eq ?_) hr
      congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun θ₁ _ => ?_
      refine setIntegral_congr_fun measurableSet_Ioo fun θ₂ _ => ?_
      have h1 : (A i).indicator (fun _ => (1 : ℝ)) (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) = S.indicator (fun _ => (1 : ℝ)) θ₁ := by
        by_cases h : θ₁ ∈ S
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) ∈ A i from h)]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show (p.1 * Real.cos θ₁, p.1 * Real.sin θ₁) ∉ A i from h)]
      have h2 : (A i).indicator (fun _ => (1 : ℝ)) (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) = T.indicator (fun _ => (1 : ℝ)) θ₂ := by
        by_cases h : θ₂ ∈ T
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) ∈ A i from h)]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show (p.2 * Real.cos θ₂, p.2 * Real.sin θ₂) ∉ A i from h)]
      rw [h1, h2]
    linarith [hcol 0, hcol 1, hcol 2]
  -- Step 2: Apply `plurality_q3_pos_rho_radial` + `gaussianNoiseStab2D_standardSimplex2D`!
  have hrad := plurality_q3_pos_rho_radial hρ0 hρ1
    (L := L) (fun i => aestronglyMeasurable_sliceFrac (hA.meas i)) (fun r _ => isSimplex3_sliceFrac hA r) hL_bal
  rw [gaussianNoiseStab2D_standardSimplex2D hρ2]
  have hdiff_split :
      ∫ p : ℝ × ℝ, W_ou ρ p.1 p.2 *
        (phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2)
         - phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) m0Simplex m0Simplex) ∂(rayleighMeas.prod rayleighMeas) =
      (∫ p : ℝ × ℝ, W_ou ρ p.1 p.2 * phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2) ∂(rayleighMeas.prod rayleighMeas))
      - (∫ p : ℝ × ℝ, W_ou ρ p.1 p.2 * phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) m0Simplex m0Simplex ∂(rayleighMeas.prod rayleighMeas)) := by
    have hfun : (fun p : ℝ × ℝ => W_ou ρ p.1 p.2 *
        (phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2)
         - phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) m0Simplex m0Simplex)) =
        fun p => W_ou ρ p.1 p.2 * phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2)
          - W_ou ρ p.1 p.2 * phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) m0Simplex m0Simplex := by
      funext p; ring
    rw [hfun, integral_sub hint_L hint_m0]
  linarith

end PluralityStablest
