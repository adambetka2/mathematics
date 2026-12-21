module

public import polya_eigenvalues.statement
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic

/-!
# The Universal Berezin–Li–Yau Theorem (Arbitrary Bounded Measurable Domains in `ℝ^d`)

This module proves the **Berezin–Li–Yau universal eigenvalue lower bound** (Berezin 1972;
Li–Yau 1983) for *arbitrary* finite-measure measurable (in particular, arbitrary nonempty bounded
open) domains `Ω ⊂ ℝ^d` — with **no tiling, convexity, connectivity, or boundary-smoothness
assumptions**:

1. **`integral_norm_sq_ball`**: exact radial second-moment integral over a Euclidean ball in `ℝ^d`,
   $$\int_{\operatorname{ball}(0, R)} \|\xi\|^2\,d\xi = \frac{d}{d + 2}\,\omega_d\,R^{d + 2},$$
   computed directly from Mathlib's layer-cake formula (`Integrable.integral_eq_integral_Ioc_meas_le`)
   and `intervalIntegral.integral_rpow`.
2. **`bathtub_radial_sq_lower`**: unconditional Bathtub Principle for any measurable function
   `f : ℝ^d → ℝ` satisfying `0 ≤ f ξ ≤ M` a.e. and `∫ f = K`:
   $$\int_{\mathbb{R}^d} \|\xi\|^2 f(\xi)\,d\xi \ge \frac{d}{d + 2}\,K\left(\frac{K}{M\,\omega_d}\right)^{2/d}.$$
3. **`sum_fourier_sq_le_vol`**: Fourier–Bessel pointwise upper bound for any `k` `L²`-orthonormal
   functions supported on a finite-measure measurable set `Ω ⊂ ℝ^d`:
   $$\forall \xi \in \mathbb{R}^d,\qquad \sum_{j=1}^k |\widehat{\varphi}_j(\xi)|^2 \le (2\pi)^{-d}\,|\Omega|.$$
4. **`berezin_li_yau_sum_lower` & `berezin_li_yau_kth_lower` & `berezin_li_yau_bounded_open`**:
   universal lower bounds on eigenvalue sums and individual Dirichlet eigenvalues:
   $$\sum_{j=1}^k \lambda_j \ge \frac{d}{d + 2}\,(2\pi)^2\,k\left(\frac{k}{\omega_d |\Omega|}\right)^{2/d},
   \qquad
   \lambda_k \ge \frac{d}{d + 2}\,(2\pi)^2\left(\frac{k}{\omega_d |\Omega|}\right)^{2/d}.$$
-/

@[expose] public section
set_option autoImplicit false

namespace PolyaEigenvalues

open MeasureTheory Real

section RadialBallIntegral

/-- Exact second-moment integral of `‖ξ‖^2` over the Euclidean ball `Metric.ball 0 R` in `ℝ^d`,
proved directly via the layer-cake formula without spherical coordinates. -/
theorem integral_norm_sq_ball {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 ≤ R) :
    ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖ξ‖ ^ 2 =
      ((d : ℝ) / (d + 2)) * omega_d d * R ^ (d + 2) := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 R
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict B
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_fin : volume B < ⊤ := by
    rw [volume_ball_eq_omega_d hd hR 0]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hB_fin.ne
  have hf_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => ‖ξ‖ ^ 2) μ := by
    refine Integrable.mono' (integrable_const (R ^ 2) (μ := μ))
      ((continuous_norm.pow 2).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' hB_meas).mpr (Filter.Eventually.of_forall fun ξ hξ => ?_)
    have hnorm : ‖ξ‖ < R := by simpa [B, Metric.mem_ball, dist_zero_right] using hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg ξ) hnorm.le 2
  have hf_nn : 0 ≤ᵐ[μ] (fun ξ : EuclideanSpace ℝ (Fin d) => ‖ξ‖ ^ 2) :=
    Filter.Eventually.of_forall fun _ => sq_nonneg _
  have hf_bdd : (fun ξ : EuclideanSpace ℝ (Fin d) => ‖ξ‖ ^ 2) ≤ᵐ[μ] (fun _ => R ^ 2) := by
    refine (ae_restrict_iff' hB_meas).mpr (Filter.Eventually.of_forall fun ξ hξ => ?_)
    have hnorm : ‖ξ‖ < R := by simpa [B, Metric.mem_ball, dist_zero_right] using hξ
    exact pow_le_pow_left₀ (norm_nonneg ξ) hnorm.le 2
  have hlayer := hf_int.integral_eq_integral_Ioc_meas_le hf_nn hf_bdd
  have htail : ∀ t ∈ Set.Ioc (0 : ℝ) (R ^ 2),
      μ.real {ξ : EuclideanSpace ℝ (Fin d) | t ≤ ‖ξ‖ ^ 2} =
        omega_d d * (R ^ d - t ^ ((d : ℝ) / 2)) := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have ht_le : t ≤ R ^ 2 := ht.2
    have hsqrt_le : Real.sqrt t ≤ R := by
      have h1 := Real.sqrt_le_sqrt ht_le
      rwa [Real.sqrt_sq hR] at h1
    have hset_meas : MeasurableSet {ξ : EuclideanSpace ℝ (Fin d) | t ≤ ‖ξ‖ ^ 2} :=
      (isClosed_le continuous_const (continuous_norm.pow 2)).measurableSet
    have hset_eq : {ξ : EuclideanSpace ℝ (Fin d) | t ≤ ‖ξ‖ ^ 2} ∩ B =
        B \ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt t) := by
      ext ξ
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff, B, Metric.mem_ball,
        dist_zero_right, not_lt]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h2, ?_⟩
        have := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (norm_nonneg ξ)] at this
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1⟩
        have := pow_le_pow_left₀ (Real.sqrt_nonneg t) h2 2
        rwa [Real.sq_sqrt ht_pos.le] at this
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt t) ⊆ B :=
      Metric.ball_subset_ball hsqrt_le
    have hsub_fin : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt t)) ≠ ⊤ := by
      rw [volume_ball_eq_omega_d hd (Real.sqrt_nonneg t) 0]
      exact ENNReal.ofReal_ne_top
    have hmeas_diff : μ {ξ : EuclideanSpace ℝ (Fin d) | t ≤ ‖ξ‖ ^ 2} =
        volume B - volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt t)) := by
      rw [Measure.restrict_apply hset_meas, hset_eq,
        measure_sdiff hsub Metric.isOpen_ball.measurableSet.nullMeasurableSet hsub_fin]
    rw [measureReal_def, hmeas_diff,
      ENNReal.toReal_sub_of_le (measure_mono hsub) hB_fin.ne,
      volume_ball_toReal_eq hd hR 0,
      volume_ball_toReal_eq hd (Real.sqrt_nonneg t) 0]
    have hsqrt_pow : (Real.sqrt t) ^ d = t ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
      congr 1; ring
    rw [hsqrt_pow]
    ring
  have hIoc_eq : ∫ t in Set.Ioc (0 : ℝ) (R ^ 2),
        μ.real {ξ : EuclideanSpace ℝ (Fin d) | t ≤ ‖ξ‖ ^ 2} =
      ∫ t in Set.Ioc (0 : ℝ) (R ^ 2), omega_d d * (R ^ d - t ^ ((d : ℝ) / 2)) :=
    setIntegral_congr_fun measurableSet_Ioc htail
  have hint_eq : ∫ t in Set.Ioc (0 : ℝ) (R ^ 2), omega_d d * (R ^ d - t ^ ((d : ℝ) / 2)) =
      ∫ t in (0 : ℝ)..(R ^ 2), omega_d d * (R ^ d - t ^ ((d : ℝ) / 2)) :=
    (intervalIntegral.integral_of_le (sq_nonneg R)).symm
  have hgt_neg_one : (-1 : ℝ) < (d : ℝ) / 2 := by
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  have hrpow_int : IntervalIntegrable (fun t : ℝ => t ^ ((d : ℝ) / 2)) volume 0 (R ^ 2) :=
    intervalIntegral.intervalIntegrable_rpow' hgt_neg_one
  have hconst_int : IntervalIntegrable (fun _ : ℝ => R ^ d) volume 0 (R ^ 2) :=
    intervalIntegrable_const
  have hcalc : ∫ t in (0 : ℝ)..(R ^ 2), omega_d d * (R ^ d - t ^ ((d : ℝ) / 2)) =
      ((d : ℝ) / (d + 2)) * omega_d d * R ^ (d + 2) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hconst_int hrpow_int,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      integral_rpow (Or.inl hgt_neg_one)]
    have hexp_pos : (0 : ℝ) < (d : ℝ) / 2 + 1 := by positivity
    rw [Real.zero_rpow hexp_pos.ne', sub_zero]
    have hRpow : (R ^ 2) ^ ((d : ℝ) / 2 + 1) = R ^ (d + 2) := by
      rw [show (R ^ 2 : ℝ) = R ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hR]
      have he : (2 : ℝ) * ((d : ℝ) / 2 + 1) = ((d + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [he, Real.rpow_natCast]
    rw [hRpow]
    have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
    have hd2' : (d : ℝ) / 2 + 1 ≠ 0 := hexp_pos.ne'
    have hpow : R ^ 2 * R ^ d = R ^ (d + 2) := by ring
    rw [hpow]
    field_simp [hd2, hd2']
    ring
  calc ∫ ξ in B, ‖ξ‖ ^ 2
      = ∫ t in Set.Ioc (0 : ℝ) (R ^ 2),
          μ.real {ξ : EuclideanSpace ℝ (Fin d) | t ≤ ‖ξ‖ ^ 2} := hlayer
    _ = ∫ t in Set.Ioc (0 : ℝ) (R ^ 2), omega_d d * (R ^ d - t ^ ((d : ℝ) / 2)) := hIoc_eq
    _ = ∫ t in (0 : ℝ)..(R ^ 2), omega_d d * (R ^ d - t ^ ((d : ℝ) / 2)) := hint_eq
    _ = ((d : ℝ) / (d + 2)) * omega_d d * R ^ (d + 2) := hcalc

end RadialBallIntegral

section BathtubPrinciple

/-- **Unconditional Bathtub Principle on `ℝ^d`:**
Among all measurable functions `f : ℝ^d → ℝ` satisfying `0 ≤ f ξ ≤ M` a.e. (`M > 0`) and
total mass `∫ f = K` (`K ≥ 0`), the radial second moment `∫ ‖ξ‖^2 f(ξ) dξ` is minimized by
`M · 1_{ball(0, R)}` with `M ω_d R^d = K`, yielding
`∫ ‖ξ‖^2 f(ξ) dξ ≥ (d / (d + 2)) * K * (K / (M * ω_d))^(2 / d)`. -/
theorem bathtub_radial_sq_lower {d : ℕ} (hd : 1 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M K : ℝ}
    (hM : 0 < M) (hK : 0 ≤ K)
    (hf_int : Integrable f)
    (hf_sq_int : Integrable (fun ξ => ‖ξ‖ ^ 2 * f ξ))
    (hf_nonneg : ∀ᵐ ξ, 0 ≤ f ξ)
    (hf_le : ∀ᵐ ξ, f ξ ≤ M)
    (hf_mass : ∫ ξ, f ξ = K) :
    ((d : ℝ) / (d + 2)) * K * (K / (M * omega_d d)) ^ ((2 : ℝ) / d) ≤
      ∫ ξ, ‖ξ‖ ^ 2 * f ξ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hMω_pos : 0 < M * omega_d d := mul_pos hM (omega_d_pos d)
  let R : ℝ := (K / (M * omega_d d)) ^ ((1 : ℝ) / d)
  have hR_nonneg : 0 ≤ R := Real.rpow_nonneg (div_nonneg hK hMω_pos.le) _
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 R
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_fin : volume B < ⊤ := by
    rw [volume_ball_eq_omega_d hd hR_nonneg 0]
    exact ENNReal.ofReal_lt_top
  let g : EuclideanSpace ℝ (Fin d) → ℝ := B.indicator (fun _ => M)
  have hg_int : Integrable g := (integrableOn_const hB_fin.ne).integrable_indicator hB_meas
  have hRd : R ^ d = K / (M * omega_d d) := by
    dsimp only [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hK hMω_pos.le)]
    have he : ((1 : ℝ) / d) * d = 1 := by field_simp [hd_pos.ne']
    rw [he, Real.rpow_one]
  have hg_mass : ∫ ξ, g ξ = K := by
    dsimp only [g]
    rw [integral_indicator_const M hB_meas, smul_eq_mul, measureReal_def,
      volume_ball_toReal_eq hd hR_nonneg 0, hRd]
    field_simp [hM.ne', (omega_d_pos d).ne']
  have hg_sq_eq : (fun ξ : EuclideanSpace ℝ (Fin d) => ‖ξ‖ ^ 2 * g ξ) =
      B.indicator (fun ξ => M * ‖ξ‖ ^ 2) := by
    ext ξ
    by_cases hξ : ξ ∈ B
    · simp [g, hξ, mul_comm]
    · simp [g, hξ]
  have hnorm_sq_intOn : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) => ‖ξ‖ ^ 2) B volume := by
    refine Integrable.mono' (integrableOn_const (C := R ^ 2) hB_fin.ne)
      ((continuous_norm.pow 2).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' hB_meas).mpr (Filter.Eventually.of_forall fun ξ hξ => ?_)
    have hnorm : ‖ξ‖ < R := by simpa [B, Metric.mem_ball, dist_zero_right] using hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg ξ) hnorm.le 2
  have hg_sq_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => ‖ξ‖ ^ 2 * g ξ) := by
    rw [hg_sq_eq]
    exact IntegrableOn.integrable_indicator (hnorm_sq_intOn.const_mul M) hB_meas
  have hg_sq_val : ∫ ξ, ‖ξ‖ ^ 2 * g ξ =
      ((d : ℝ) / (d + 2)) * K * (K / (M * omega_d d)) ^ ((2 : ℝ) / d) := by
    rw [hg_sq_eq, integral_indicator hB_meas, integral_const_mul, integral_norm_sq_ball hd hR_nonneg]
    have hR2 : R ^ 2 = (K / (M * omega_d d)) ^ ((2 : ℝ) / d) := by
      dsimp only [R]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hK hMω_pos.le)]
      congr 1; ring
    have hRpow : R ^ (d + 2) = (K / (M * omega_d d)) * (K / (M * omega_d d)) ^ ((2 : ℝ) / d) := by
      rw [pow_add, hRd, hR2]
    rw [hRpow]
    have hMω_ne : M * omega_d d ≠ 0 := hMω_pos.ne'
    calc M * (((d : ℝ) / (d + 2)) * omega_d d *
          (K / (M * omega_d d) * (K / (M * omega_d d)) ^ ((2 : ℝ) / d)))
        = ((d : ℝ) / (d + 2)) * ((M * omega_d d) * (K / (M * omega_d d))) *
          (K / (M * omega_d d)) ^ ((2 : ℝ) / d) := by ring
      _ = ((d : ℝ) / (d + 2)) * K * (K / (M * omega_d d)) ^ ((2 : ℝ) / d) := by
          rw [mul_div_cancel₀ K hMω_ne]
  -- Pointwise bathtub inequality: `(‖ξ‖^2 - R^2) * (f ξ - g ξ) ≥ 0` a.e.
  have hpointwise : 0 ≤ᵐ[volume]
      (fun ξ : EuclideanSpace ℝ (Fin d) => (‖ξ‖ ^ 2 - R ^ 2) * (f ξ - g ξ)) := by
    filter_upwards [hf_nonneg, hf_le] with ξ hξ0 hξM
    by_cases hξ : ξ ∈ B
    · have hnorm : ‖ξ‖ < R := by simpa [B, Metric.mem_ball, dist_zero_right] using hξ
      have h1 : ‖ξ‖ ^ 2 - R ^ 2 ≤ 0 := by nlinarith [norm_nonneg ξ, hR_nonneg]
      have h2 : f ξ - g ξ ≤ 0 := by simp [g, hξ]; linarith
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
    · have hnorm : R ≤ ‖ξ‖ := by simpa [B, Metric.mem_ball, dist_zero_right] using hξ
      have h1 : 0 ≤ ‖ξ‖ ^ 2 - R ^ 2 := by nlinarith [norm_nonneg ξ, hR_nonneg]
      have h2 : 0 ≤ f ξ - g ξ := by simp [g, hξ, hξ0]
      exact mul_nonneg h1 h2
  have hexpand : (fun ξ : EuclideanSpace ℝ (Fin d) => (‖ξ‖ ^ 2 - R ^ 2) * (f ξ - g ξ)) =
      fun ξ => (‖ξ‖ ^ 2 * f ξ - ‖ξ‖ ^ 2 * g ξ) - R ^ 2 * (f ξ - g ξ) := by
    ext ξ; ring
  have hdiff_nonneg : 0 ≤ ∫ ξ, ((‖ξ‖ ^ 2 * f ξ - ‖ξ‖ ^ 2 * g ξ) - R ^ 2 * (f ξ - g ξ)) := by
    rw [← hexpand]
    exact integral_nonneg_of_ae hpointwise
  have hsub_int : ∫ ξ, ((‖ξ‖ ^ 2 * f ξ - ‖ξ‖ ^ 2 * g ξ) - R ^ 2 * (f ξ - g ξ)) =
      (∫ ξ, ‖ξ‖ ^ 2 * f ξ) - (∫ ξ, ‖ξ‖ ^ 2 * g ξ) := by
    have h1_int : Integrable (fun ξ => ‖ξ‖ ^ 2 * f ξ - ‖ξ‖ ^ 2 * g ξ) :=
      hf_sq_int.sub hg_sq_int
    have h2_int : Integrable (fun ξ => R ^ 2 * (f ξ - g ξ)) :=
      (hf_int.sub hg_int).const_mul (R ^ 2)
    rw [integral_sub h1_int h2_int,
      integral_sub hf_sq_int hg_sq_int, integral_const_mul, integral_sub hf_int hg_int,
      hf_mass, hg_mass, sub_self, mul_zero, sub_zero]
  rw [hsub_int, hg_sq_val] at hdiff_nonneg
  linarith

end BathtubPrinciple

section FourierBesselBound

/-- Complex-conjugate identity `‖z‖^2 = (conj z * z).re`. -/
private lemma complex_norm_sq_eq_re_conj_mul (z : ℂ) :
    ‖z‖ ^ 2 = (starRingEnd ℂ z * z).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

/-- **Fourier–Bessel Pointwise Upper Bound:**
For ANY finite-measure measurable set `Ω ⊂ ℝ^d` and ANY `k` functions `φ_0, ..., φ_{k-1} ∈ L²(ℝ^d)`
supported in `Ω` that are orthonormal in `L²(ℝ^d)`, the sum of squared unitary Fourier transforms
satisfies
`∀ ξ ∈ ℝ^d, ∑ j, ‖fourierNorm d (φ j) ξ‖^2 ≤ (2π)^(-d) * |Ω|`. -/
theorem sum_fourier_sq_le_vol {d k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ}
    (hsupp : ∀ j x, x ∉ Ω → φ j x = 0)
    (hmemLp : ∀ j, MemLp (φ j) 2 volume)
    (horth : ∀ i j : Fin k,
      ∫ x : EuclideanSpace ℝ (Fin d), starRingEnd ℂ (φ i x) * φ j x = if i = j then 1 else 0)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin k, ‖fourierNorm d (φ j) ξ‖ ^ 2 ≤
      (2 * Real.pi) ^ (-(d : ℝ)) * (volume Ω).toReal := by
  -- Define the plane wave `e(x) = 1_Ω(x) * exp(i ⟨ξ, x⟩)` on `Ω`.
  let e : EuclideanSpace ℝ (Fin d) → ℂ :=
    Ω.indicator (fun x => Complex.exp (Complex.I * ((inner ℝ ξ x : ℝ) : ℂ)))
  have he_norm : ∀ x, ‖e x‖ = Ω.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ Ω
    · simp only [e, Set.indicator_of_mem hx]
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    · simp [e, hx]
  have he_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
      Complex.exp (Complex.I * ((inner ℝ ξ x : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
  have he_memLp : MemLp e 2 volume := by
    have hconst : MemLp (Ω.indicator (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ))) 2 volume :=
      memLp_indicator_const 2 hΩ_meas.nullMeasurableSet (1 : ℝ) (Or.inr hΩ_fin)
    exact hconst.mono' (he_cont.aestronglyMeasurable.indicator hΩ_meas)
      (Filter.Eventually.of_forall fun x => (he_norm x).le)
  have hconj_memLp : ∀ {ψ : EuclideanSpace ℝ (Fin d) → ℂ},
      MemLp ψ 2 volume → MemLp (fun x => starRingEnd ℂ (ψ x)) 2 volume := by
    intro ψ hψ
    refine hψ.mono (Complex.continuous_conj.comp_aestronglyMeasurable hψ.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    simp
  have he_conj_memLp : MemLp (fun x => starRingEnd ℂ (e x)) 2 volume := hconj_memLp he_memLp
  have hφ_conj_memLp : ∀ j, MemLp (fun x => starRingEnd ℂ (φ j x)) 2 volume :=
    fun j => hconj_memLp (hmemLp j)
  -- Fourier coefficients `c j = ⟨φ_j, e⟩ = ∫ conj(φ_j) * e`.
  let c : Fin k → ℂ := fun j => ∫ x, starRingEnd ℂ (φ j x) * e x
  have hconj_c : ∀ j : Fin k,
      starRingEnd ℂ (c j) = ∫ x, starRingEnd ℂ (e x) * φ j x := by
    intro j
    dsimp only [c]
    rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [mul_comm]
  have hconj_c_eq_fourier : ∀ j : Fin k,
      starRingEnd ℂ (c j) =
        ∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * ((inner ℝ ξ x : ℝ) : ℂ)) * φ j x := by
    intro j
    rw [hconj_c j]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ω
    · simp only [e, Set.indicator_of_mem hx, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, neg_mul]
    · simp [e, hx, hsupp j x hx]
  -- Residual `r x = e x - ∑ j, c j * φ j x` and integrability of all cross-terms.
  let r : EuclideanSpace ℝ (Fin d) → ℂ := fun x => e x - ∑ j : Fin k, c j * φ j x
  have hint_ee : Integrable (fun x => starRingEnd ℂ (e x) * e x) :=
    he_conj_memLp.integrable_mul he_memLp
  have hint_eφ : ∀ j : Fin k, Integrable (fun x => starRingEnd ℂ (e x) * φ j x) :=
    fun j => he_conj_memLp.integrable_mul (hmemLp j)
  have hint_φe : ∀ j : Fin k, Integrable (fun x => starRingEnd ℂ (φ j x) * e x) :=
    fun j => (hφ_conj_memLp j).integrable_mul he_memLp
  have hint_φφ : ∀ i j : Fin k, Integrable (fun x => starRingEnd ℂ (φ i x) * φ j x) :=
    fun i j => (hφ_conj_memLp i).integrable_mul (hmemLp j)
  have hr_memLp : MemLp r 2 volume :=
    he_memLp.sub (memLp_finsetSum Finset.univ fun j _ => (hmemLp j).const_mul (c j))
  have hint_rr : Integrable (fun x => starRingEnd ℂ (r x) * r x) :=
    (hconj_memLp hr_memLp).integrable_mul hr_memLp
  -- Expand `starRingEnd ℂ (r x) * r x` algebraically.
  have hrr_expand : ∀ x, starRingEnd ℂ (r x) * r x =
      starRingEnd ℂ (e x) * e x
      - ∑ j : Fin k, c j * (starRingEnd ℂ (e x) * φ j x)
      - ∑ j : Fin k, starRingEnd ℂ (c j) * (starRingEnd ℂ (φ j x) * e x)
      + ∑ i : Fin k, ∑ j : Fin k,
          (starRingEnd ℂ (c i) * c j) * (starRingEnd ℂ (φ i x) * φ j x) := by
    intro x
    dsimp only [r]
    rw [map_sub, map_sum]
    have hmap : ∑ j : Fin k, starRingEnd ℂ (c j * φ j x) =
        ∑ j : Fin k, starRingEnd ℂ (c j) * starRingEnd ℂ (φ j x) :=
      Finset.sum_congr rfl fun j _ => map_mul _ _ _
    rw [hmap]
    have h1 : (starRingEnd ℂ (e x) - ∑ j : Fin k, starRingEnd ℂ (c j) * starRingEnd ℂ (φ j x)) *
          (e x - ∑ j : Fin k, c j * φ j x) =
        starRingEnd ℂ (e x) * e x
        - starRingEnd ℂ (e x) * ∑ j : Fin k, c j * φ j x
        - (∑ j : Fin k, starRingEnd ℂ (c j) * starRingEnd ℂ (φ j x)) * e x
        + (∑ i : Fin k, starRingEnd ℂ (c i) * starRingEnd ℂ (φ i x)) *
            (∑ j : Fin k, c j * φ j x) := by ring
    rw [h1, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    congr 1
    · congr 1
      · congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      · refine Finset.sum_congr rfl fun j _ => by ring
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  -- Evaluate `∫ x, starRingEnd ℂ (e x) * e x = |Ω|`.
  have hee_val : ∫ x, starRingEnd ℂ (e x) * e x = (((volume Ω).toReal : ℝ) : ℂ) := by
    have hpt : (fun x => starRingEnd ℂ (e x) * e x) = Ω.indicator (fun _ => (1 : ℂ)) := by
      ext x
      by_cases hx : x ∈ Ω
      · simp only [e, Set.indicator_of_mem hx, ← Complex.exp_conj, map_mul, Complex.conj_I,
          Complex.conj_ofReal, ← Complex.exp_add]
        ring_nf
        exact Complex.exp_zero
      · simp [e, hx]
    rw [hpt, integral_indicator_const (1 : ℂ) hΩ_meas, Complex.real_smul, mul_one, measureReal_def]
  -- Integrate the expansion term-by-term.
  have hT1_int : Integrable (fun x => ∑ j : Fin k, c j * (starRingEnd ℂ (e x) * φ j x)) :=
    integrable_finsetSum _ fun j _ => (hint_eφ j).const_mul (c j)
  have hT2_int : Integrable (fun x => ∑ j : Fin k, starRingEnd ℂ (c j) * (starRingEnd ℂ (φ j x) * e x)) :=
    integrable_finsetSum _ fun j _ => (hint_φe j).const_mul (starRingEnd ℂ (c j))
  have hT3_int : Integrable (fun x => ∑ i : Fin k, ∑ j : Fin k,
      (starRingEnd ℂ (c i) * c j) * (starRingEnd ℂ (φ i x) * φ j x)) :=
    integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hint_φφ i j).const_mul _
  have hrr_int_val : ∫ x, starRingEnd ℂ (r x) * r x =
      (((volume Ω).toReal : ℝ) : ℂ) - ∑ j : Fin k, starRingEnd ℂ (c j) * c j := by
    have hcongr : ∫ x, starRingEnd ℂ (r x) * r x =
        ∫ x, (starRingEnd ℂ (e x) * e x
          - ∑ j : Fin k, c j * (starRingEnd ℂ (e x) * φ j x)
          - ∑ j : Fin k, starRingEnd ℂ (c j) * (starRingEnd ℂ (φ j x) * e x)
          + ∑ i : Fin k, ∑ j : Fin k,
              (starRingEnd ℂ (c i) * c j) * (starRingEnd ℂ (φ i x) * φ j x)) :=
      integral_congr_ae (Filter.Eventually.of_forall hrr_expand)
    have hsub1_int : Integrable (fun x => starRingEnd ℂ (e x) * e x -
        ∑ j : Fin k, c j * (starRingEnd ℂ (e x) * φ j x)) := hint_ee.sub hT1_int
    have hsub2_int : Integrable (fun x => starRingEnd ℂ (e x) * e x -
        ∑ j : Fin k, c j * (starRingEnd ℂ (e x) * φ j x) -
        ∑ j : Fin k, starRingEnd ℂ (c j) * (starRingEnd ℂ (φ j x) * e x)) :=
      hsub1_int.sub hT2_int
    rw [hcongr,
      integral_add hsub2_int hT3_int,
      integral_sub hsub1_int hT2_int,
      integral_sub hint_ee hT1_int,
      hee_val,
      integral_finsetSum _ (fun j _ => (hint_eφ j).const_mul _),
      integral_finsetSum _ (fun j _ => (hint_φe j).const_mul _),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (hint_φφ i j).const_mul _)]
    have hsum1 : ∑ j : Fin k, ∫ x, c j * (starRingEnd ℂ (e x) * φ j x) =
        ∑ j : Fin k, starRingEnd ℂ (c j) * c j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, ← hconj_c j, mul_comm]
    have hsum2 : ∑ j : Fin k, ∫ x, starRingEnd ℂ (c j) * (starRingEnd ℂ (φ j x) * e x) =
        ∑ j : Fin k, starRingEnd ℂ (c j) * c j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]
    have hsum3 : ∑ i : Fin k, ∫ x, (∑ j : Fin k,
          (starRingEnd ℂ (c i) * c j) * (starRingEnd ℂ (φ i x) * φ j x)) =
        ∑ i : Fin k, starRingEnd ℂ (c i) * c i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => (hint_φφ i j).const_mul _)]
      have hinner : ∀ j : Fin k,
          ∫ x, (starRingEnd ℂ (c i) * c j) * (starRingEnd ℂ (φ i x) * φ j x) =
            if i = j then starRingEnd ℂ (c i) * c i else 0 := by
        intro j
        rw [integral_const_mul, horth i j]
        split_ifs with hij
        · subst hij; simp
        · simp
      simp_rw [hinner]
      simp
    rw [hsum1, hsum2, hsum3]
    ring
  -- Take real parts: `0 ≤ ∫ ‖r x‖^2 = |Ω| - ∑ ‖c j‖^2`.
  have hre_nonneg : 0 ≤ (∫ x, starRingEnd ℂ (r x) * r x).re := by
    have hre_eq : (∫ x, starRingEnd ℂ (r x) * r x).re = ∫ x, ‖r x‖ ^ 2 := by
      have h1 : (∫ x, starRingEnd ℂ (r x) * r x).re =
          ∫ x, (starRingEnd ℂ (r x) * r x).re := by
        simpa using (integral_re hint_rr).symm
      rw [h1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      exact (complex_norm_sq_eq_re_conj_mul (r x)).symm
    rw [hre_eq]
    exact integral_nonneg fun x => sq_nonneg _
  rw [hrr_int_val, Complex.sub_re, Complex.ofReal_re, Complex.re_sum] at hre_nonneg
  have hbessel : ∑ j : Fin k, ‖c j‖ ^ 2 ≤ (volume Ω).toReal := by
    have hsum_re : ∑ j : Fin k, (starRingEnd ℂ (c j) * c j).re = ∑ j : Fin k, ‖c j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ => (complex_norm_sq_eq_re_conj_mul (c j)).symm
    linarith
  -- Convert `‖c j‖^2` to `‖fourierNorm d (φ j) ξ‖^2`.
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hnorm_fourier : ∀ j : Fin k,
      ‖fourierNorm d (φ j) ξ‖ ^ 2 = (2 * Real.pi) ^ (-(d : ℝ)) * ‖c j‖ ^ 2 := by
    intro j
    unfold fourierNorm
    rw [← hconj_c_eq_fourier j, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg h2pi.le _), RCLike.norm_conj, mul_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul h2pi.le]
    congr 2
    ring
  simp_rw [hnorm_fourier]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hbessel (Real.rpow_nonneg h2pi.le _)

end FourierBesselBound

section BerezinLiYauTheorem

/-- **Universal Berezin–Li–Yau Theorem (Eigenvalue Sum Form):**
For EVERY dimension `d ≥ 1`, EVERY finite-measure measurable set `Ω ⊂ ℝ^d` with `0 < |Ω| < ∞`,
and EVERY `DirichletEigenfamily d k Ω`,
$$\sum_{j=1}^k \lambda_j \ge \frac{d}{d + 2}\,(2\pi)^2\,k\left(\frac{k}{\omega_d |\Omega|}\right)^{2/d}.$$ -/
theorem berezin_li_yau_sum_lower {d k : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_pos : 0 < (volume Ω).toReal) (hΩ_fin : volume Ω ≠ ⊤)
    (E : DirichletEigenfamily d k Ω) :
    ((d : ℝ) / (d + 2)) * (2 * Real.pi) ^ 2 * (k : ℝ) *
        ((k : ℝ) / (omega_d d * (volume Ω).toReal)) ^ ((2 : ℝ) / d) ≤
      ∑ j : Fin k, E.lam j := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h2pi : 0 < 2 * Real.pi := by positivity
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ => ∑ j : Fin k, ‖fourierNorm d (E.φ j) ξ‖ ^ 2
  let M : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) * (volume Ω).toReal
  have hM_pos : 0 < M := mul_pos (Real.rpow_pos_of_pos h2pi _) hΩ_pos
  have hf_int : Integrable f :=
    integrable_finsetSum Finset.univ fun j _ => E.integrable_fourier_sq j
  have hf_sq_eq : (fun ξ => ‖ξ‖ ^ 2 * f ξ) =
      fun ξ => ∑ j : Fin k, ‖ξ‖ ^ 2 * ‖fourierNorm d (E.φ j) ξ‖ ^ 2 := by
    ext ξ; dsimp only [f]; rw [Finset.mul_sum]
  have hf_sq_int : Integrable (fun ξ => ‖ξ‖ ^ 2 * f ξ) := by
    rw [hf_sq_eq]
    exact integrable_finsetSum Finset.univ fun j _ => E.integrable_energy j
  have hf_nonneg : ∀ᵐ ξ, 0 ≤ f ξ :=
    Filter.Eventually.of_forall fun ξ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hf_le : ∀ᵐ ξ, f ξ ≤ M :=
    Filter.Eventually.of_forall fun ξ =>
      sum_fourier_sq_le_vol hΩ_meas hΩ_fin E.support E.memLp E.orthonormal ξ
  have hf_mass : ∫ ξ, f ξ = (k : ℝ) := by
    dsimp only [f]
    rw [integral_finsetSum Finset.univ fun j _ => E.integrable_fourier_sq j]
    simp_rw [E.plancherel]
    simp
  have hf_energy : ∫ ξ, ‖ξ‖ ^ 2 * f ξ = ∑ j : Fin k, E.lam j := by
    rw [hf_sq_eq, integral_finsetSum Finset.univ fun j _ => E.integrable_energy j]
    simp_rw [E.energy]
  have hbat := bathtub_radial_sq_lower hd hM_pos (Nat.cast_nonneg k) hf_int hf_sq_int
    hf_nonneg hf_le hf_mass
  rw [hf_energy] at hbat
  have hden_pos : 0 < omega_d d * (volume Ω).toReal := mul_pos (omega_d_pos d) hΩ_pos
  have hfactor : ((k : ℝ) / (M * omega_d d)) ^ ((2 : ℝ) / d) =
      (2 * Real.pi) ^ 2 * ((k : ℝ) / (omega_d d * (volume Ω).toReal)) ^ ((2 : ℝ) / d) := by
    have hfrac : (k : ℝ) / (M * omega_d d) =
        (2 * Real.pi) ^ (d : ℝ) * ((k : ℝ) / (omega_d d * (volume Ω).toReal)) := by
      dsimp only [M]
      rw [Real.rpow_neg h2pi.le]
      have hpow_ne : (2 * Real.pi) ^ (d : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h2pi _).ne'
      have hω_ne : omega_d d ≠ 0 := (omega_d_pos d).ne'
      have hv_ne : (volume Ω).toReal ≠ 0 := hΩ_pos.ne'
      field_simp [hpow_ne, hω_ne, hv_ne]
    rw [hfrac, Real.mul_rpow (Real.rpow_nonneg h2pi.le _)
      (div_nonneg (Nat.cast_nonneg k) hden_pos.le),
      ← Real.rpow_mul h2pi.le]
    have he : (d : ℝ) * ((2 : ℝ) / d) = (2 : ℝ) := by field_simp [hd_pos.ne']
    rw [he]
    norm_cast
  rw [hfactor] at hbat
  linarith

/-- **Universal Berezin–Li–Yau Theorem (Cesàro Eigenvalue Average Form):**
For `k ≥ 1`, the average of the first `k` Dirichlet eigenvalues satisfies
`(1 / k) ∑_{j=1}^k λ_j ≥ (d / (d + 2)) * (2π)^2 * (k / (ω_d |Ω|))^(2/d)`. -/
theorem berezin_li_yau_average_lower {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_pos : 0 < (volume Ω).toReal) (hΩ_fin : volume Ω ≠ ⊤)
    (E : DirichletEigenfamily d k Ω) :
    ((d : ℝ) / (d + 2)) * (2 * Real.pi) ^ 2 *
        ((k : ℝ) / (omega_d d * (volume Ω).toReal)) ^ ((2 : ℝ) / d) ≤
      (∑ j : Fin k, E.lam j) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [le_div_iff₀ hk_pos]
  have hsum := berezin_li_yau_sum_lower hd hΩ_meas hΩ_pos hΩ_fin E
  linarith

/-- **Universal Berezin–Li–Yau Theorem (`k`-th Eigenvalue Form):**
For EVERY dimension `d ≥ 1`, EVERY `k ≥ 1`, EVERY finite-measure measurable `Ω ⊂ ℝ^d` with
`0 < |Ω| < ∞`, and EVERY monotone `DirichletEigenfamily d k Ω` (`λ_1 ≤ ... ≤ λ_k`),
$$\lambda_k \ge \frac{d}{d + 2}\,(2\pi)^2\left(\frac{k}{\omega_d |\Omega|}\right)^{2/d}.$$ -/
theorem berezin_li_yau_kth_lower {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_pos : 0 < (volume Ω).toReal) (hΩ_fin : volume Ω ≠ ⊤)
    (E : DirichletEigenfamily d k Ω) (hmono : Monotone E.lam) :
    ((d : ℝ) / (d + 2)) * (2 * Real.pi) ^ 2 *
        ((k : ℝ) / (omega_d d * (volume Ω).toReal)) ^ ((2 : ℝ) / d) ≤
      E.lam ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  have hsum_le : ∑ j : Fin k, E.lam j ≤ (k : ℝ) * E.lam last := by
    calc ∑ j : Fin k, E.lam j
        ≤ ∑ _j : Fin k, E.lam last :=
          Finset.sum_le_sum fun j _ => hmono (by show j.1 ≤ k - 1; omega)
      _ = (k : ℝ) * E.lam last := by simp
  have havg := berezin_li_yau_average_lower hd hk hΩ_meas hΩ_pos hΩ_fin E
  have hle : (∑ j : Fin k, E.lam j) / (k : ℝ) ≤ E.lam last := by
    rw [div_le_iff₀ hk_pos]
    linarith
  exact le_trans havg hle

/-- **Berezin–Li–Yau for Arbitrary Nonempty Bounded Open Domains `Ω ⊂ ℝ^d`:**
Automatically discharges measurability, positivity, and finiteness of `volume Ω` from
`IsOpen Ω`, `Ω.Nonempty`, and `Bornology.IsBounded Ω`. -/
theorem berezin_li_yau_bounded_open {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (E : DirichletEigenfamily d k Ω) (hmono : Monotone E.lam) :
    ((d : ℝ) / (d + 2)) * (2 * Real.pi) ^ 2 * (k : ℝ) *
        ((k : ℝ) / (omega_d d * (volume Ω).toReal)) ^ ((2 : ℝ) / d) ≤
      ∑ j : Fin k, E.lam j ∧
    ((d : ℝ) / (d + 2)) * (2 * Real.pi) ^ 2 *
        ((k : ℝ) / (omega_d d * (volume Ω).toReal)) ^ ((2 : ℝ) / d) ≤
      E.lam ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
  obtain ⟨D₀, hD₀_sub⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let D : ℝ := max D₀ 1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right D₀ 1)
  have hΩ_ball : Ω ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D :=
    hD₀_sub.trans (Metric.closedBall_subset_closedBall (le_max_left D₀ 1))
  have hΩ_fin : volume Ω ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono hΩ_ball) ?_)
    rw [volume_closedBall_eq_omega_d hd hD_pos.le 0]
    exact ENNReal.ofReal_lt_top
  have hΩ_pos_enn : 0 < volume Ω := by
    refine lt_of_lt_of_le ?_ (measure_mono hε_sub)
    rw [volume_ball_eq_omega_d hd hε_pos.le x₀, ENNReal.ofReal_pos]
    exact mul_pos (omega_d_pos d) (pow_pos hε_pos d)
  have hΩ_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hΩ_pos_enn.ne' hΩ_fin
  exact ⟨berezin_li_yau_sum_lower hd hopen.measurableSet hΩ_pos hΩ_fin E,
    berezin_li_yau_kth_lower hd hk hopen.measurableSet hΩ_pos hΩ_fin E hmono⟩

end BerezinLiYauTheorem

section PlancherelDerivation

open FourierTransform

/-- Relating our unitary Fourier transform `fourierNorm d φ ξ` to Mathlib's `𝓕 φ`:
`fourierNorm d φ ξ = (2π)^(-d/2) * 𝓕 φ ((2π)⁻¹ • ξ)`. -/
lemma fourierNorm_eq_fourier {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierNorm d φ ξ =
      (((2 * Real.pi : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * 𝓕 φ ((2 * Real.pi)⁻¹ • ξ) := by
  unfold fourierNorm
  congr 1
  rw [Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 1
  congr 1
  rw [inner_smul_right, real_inner_comm x ξ]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have harg : -2 * Real.pi * ((2 * Real.pi)⁻¹ * inner ℝ x ξ) = -inner ℝ x ξ := by
    field_simp [h2pi]
  rw [harg]
  push_cast
  ring

/-- For any `φ ∈ L¹(ℝ^d) ∩ L²(ℝ^d)`, the `L²` Fourier transform `𝓕 (hφ2.toLp φ)` agrees a.e.
with the classical pointwise Fourier integral `𝓕 φ`. -/
lemma lpFourier_ae_eq_fourier {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ2 : MemLp φ 2 volume) (hφ1 : Integrable φ) :
    ((𝓕 (hφ2.toLp φ) : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] 𝓕 φ := by
  have hloc1 : LocallyIntegrable ((𝓕 (hφ2.toLp φ) : Lp ℂ 2 volume) :
      EuclideanSpace ℝ (Fin d) → ℂ) volume :=
    (Lp.memLp _).locallyIntegrable (by norm_num)
  have hcont_F : Continuous (𝓕 φ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hφ1
  have hloc2 : LocallyIntegrable (𝓕 φ) volume := hcont_F.locallyIntegrable
  refine ae_eq_of_integral_contDiff_smul_eq hloc1 hloc2 ?_
  intro g hg_smooth hg_cpt
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
  have hg₂ : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ g) :=
    Complex.ofRealCLM.contDiff.comp hg_smooth
  let gS : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ := hg₁.toSchwartzMap hg₂
  have hlhs : ∫ ξ, g ξ • ((𝓕 (hφ2.toLp φ) : Lp ℂ 2 volume) ξ) =
      ((𝓕 (hφ2.toLp φ) : Lp ℂ 2 volume) : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) gS := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp [gS, Complex.real_smul]
  have htd : ((𝓕 (hφ2.toLp φ) : Lp ℂ 2 volume) :
        TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) gS =
      ∫ x, (𝓕 (gS : EuclideanSpace ℝ (Fin d) → ℂ) x) • φ x := by
    rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hφ2.coeFn_toLp] with x hx
    rw [hx, SchwartzMap.fourier_coe]
  have hfub : ∫ x, (𝓕 (gS : EuclideanSpace ℝ (Fin d) → ℂ) x) • φ x =
      ∫ ξ, (gS ξ) • (𝓕 φ ξ) := by
    have hflip := VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (L := innerₗ (EuclideanSpace ℝ (Fin d)))
      (ContinuousLinearMap.lsmul ℂ ℂ) Real.continuous_fourierChar
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).continuous₂
      (gS.integrable (μ := volume)) hφ1
    have hflip_eq : (innerₗ (EuclideanSpace ℝ (Fin d))).flip =
        innerₗ (EuclideanSpace ℝ (Fin d)) := by
      ext u v
      exact real_inner_comm u v
    rw [hflip_eq] at hflip
    simpa [smul_eq_mul, FourierTransform.fourier] using hflip
  have hrhs : ∫ ξ, (gS ξ) • (𝓕 φ ξ) = ∫ ξ, g ξ • (𝓕 φ ξ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp [gS, Complex.real_smul]
  rw [hlhs, htd, hfub, hrhs]

/-- For any `f : Lp ℂ 2 volume`, `‖f‖^2 = ∫ x, ‖f x‖^2`. -/
private lemma lp_norm_sq_eq_integral {d : ℕ} (f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have hinner : ‖f‖ ^ 2 = RCLike.re (inner ℂ f f) := by
    rw [inner_self_eq_norm_sq]
  rw [hinner, L2.inner_def]
  have hint : Integrable (fun x => inner ℂ (f x) (f x)) := L2.integrable_inner f f
  rw [← integral_re hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [inner_self_eq_norm_sq]

/-- **Unconditional Plancherel Theorem for `fourierNorm` on `L¹(ℝ^d) ∩ L²(ℝ^d)`:**
For ANY `φ ∈ L¹(ℝ^d) ∩ L²(ℝ^d)`:
1. `fun ξ => ‖fourierNorm d φ ξ‖ ^ 2` is integrable on `ℝ^d`, and
2. `∫ ξ, ‖fourierNorm d φ ξ‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2`. -/
theorem plancherel_fourierNorm {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ2 : MemLp φ 2 volume) (hφ1 : Integrable φ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => ‖fourierNorm d φ ξ‖ ^ 2) ∧
      ∫ ξ : EuclideanSpace ℝ (Fin d), ‖fourierNorm d φ ξ‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hae := lpFourier_ae_eq_fourier hφ2 hφ1
  have hF_memLp : MemLp (𝓕 φ) 2 volume := (Lp.memLp (𝓕 (hφ2.toLp φ))).ae_eq hae
  have hF_sq_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) => ‖𝓕 φ w‖ ^ 2) :=
    hF_memLp.norm.integrable_sq
  have hF_sq_eq : ∫ w : EuclideanSpace ℝ (Fin d), ‖𝓕 φ w‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 := by
    have h1 : ∫ w, ‖(𝓕 (hφ2.toLp φ) : Lp ℂ 2 volume) w‖ ^ 2 = ∫ w, ‖𝓕 φ w‖ ^ 2 :=
      integral_congr_ae (hae.mono fun w hw => by dsimp only; rw [hw])
    have h2 : ∫ x, ‖(hφ2.toLp φ : Lp ℂ 2 volume) x‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 :=
      integral_congr_ae (hφ2.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
    rw [← h1, ← h2, ← lp_norm_sq_eq_integral, ← lp_norm_sq_eq_integral, Lp.norm_fourier_eq]
  have hpt : (fun ξ : EuclideanSpace ℝ (Fin d) => ‖fourierNorm d φ ξ‖ ^ 2) =
      fun ξ => (2 * Real.pi) ^ (-(d : ℝ)) * ‖𝓕 φ ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2 := by
    ext ξ
    rw [fourierNorm_eq_fourier, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg h2pi.le _), mul_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul h2pi.le]
    congr 2
    ring
  rw [hpt]
  have hcomp_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      ‖𝓕 φ ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2) :=
    (integrable_comp_smul_iff volume (fun w => ‖𝓕 φ w‖ ^ 2) (inv_ne_zero h2pi.ne')).mpr hF_sq_int
  refine ⟨hcomp_int.const_mul _, ?_⟩
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul volume (fun w => ‖𝓕 φ w‖ ^ 2) (2 * Real.pi),
    finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (pow_pos h2pi d), hF_sq_eq]
  have hcancel : (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d = 1 := by
    rw [Real.rpow_neg h2pi.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_pos h2pi d).ne']
  rw [← mul_assoc, hcancel, one_mul]

/-- Any `L²(ℝ^d)` function supported on a finite-measure measurable set `Ω` is automatically
integrable (`L¹(ℝ^d)`). -/
lemma integrable_of_memLp_of_support {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {φ : EuclideanSpace ℝ (Fin d) → ℂ} (hsupp : ∀ x, x ∉ Ω → φ x = 0)
    (hmemLp : MemLp φ 2 volume) :
    Integrable φ := by
  have hind_memLp : MemLp (Ω.indicator (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℂ))) 2 volume :=
    memLp_indicator_const 2 hΩ_meas.nullMeasurableSet (1 : ℂ) (Or.inr hΩ_fin)
  have hmul : (fun x => Ω.indicator (fun _ => (1 : ℂ)) x * φ x) = φ := by
    ext x
    by_cases hx : x ∈ Ω
    · simp [hx]
    · simp [hx, hsupp x hx]
  rw [← hmul]
  exact hind_memLp.integrable_mul hmemLp

/-- Construct a `DirichletEigenfamily` from `L²`-orthonormal functions supported in a
finite-measure measurable set `Ω`, **automatically proving** both `plancherel` and
`integrable_fourier_sq` from Mathlib's `L²` Plancherel theorem. -/
noncomputable def DirichletEigenfamily.ofOrthonormal {d k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (lam : Fin k → ℝ)
    (hsupp : ∀ j x, x ∉ Ω → φ j x = 0)
    (hmemLp : ∀ j, MemLp (φ j) 2 volume)
    (horth : ∀ i j : Fin k,
      ∫ x : EuclideanSpace ℝ (Fin d), starRingEnd ℂ (φ i x) * φ j x = if i = j then 1 else 0)
    (henergy : ∀ j : Fin k,
      ∫ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ^ 2 * ‖fourierNorm d (φ j) ξ‖ ^ 2 = lam j)
    (hint_energy : ∀ j : Fin k,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => ‖ξ‖ ^ 2 * ‖fourierNorm d (φ j) ξ‖ ^ 2)) :
    DirichletEigenfamily d k Ω where
  φ := φ
  lam := lam
  support := hsupp
  memLp := hmemLp
  orthonormal := horth
  plancherel := fun j => by
    have hφ1 : Integrable (φ j) := integrable_of_memLp_of_support hΩ_meas hΩ_fin (hsupp j) (hmemLp j)
    have hpl := (plancherel_fourierNorm (hmemLp j) hφ1).2
    have hnorm1 : ∫ x : EuclideanSpace ℝ (Fin d), ‖φ j x‖ ^ 2 = 1 := by
      have hconj_memLp : MemLp (fun x => starRingEnd ℂ (φ j x)) 2 volume :=
        (hmemLp j).mono
          (Complex.continuous_conj.comp_aestronglyMeasurable (hmemLp j).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => by simp)
      have hint_sq : Integrable (fun x => starRingEnd ℂ (φ j x) * φ j x) :=
        hconj_memLp.integrable_mul (hmemLp j)
      have hre := integral_re hint_sq
      have hjj := horth j j
      simp only [↓reduceIte] at hjj
      have hcongr : ∫ x, ‖φ j x‖ ^ 2 = ∫ x, (starRingEnd ℂ (φ j x) * φ j x).re :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => complex_norm_sq_eq_re_conj_mul _)
      rw [hcongr]
      simpa [hjj] using hre
    rw [hpl, hnorm1]
  energy := henergy
  integrable_fourier_sq := fun j =>
    (plancherel_fourierNorm (hmemLp j)
      (integrable_of_memLp_of_support hΩ_meas hΩ_fin (hsupp j) (hmemLp j))).1
  integrable_energy := hint_energy

/-- **Zero-Plancherel-Hypothesis Berezin–Li–Yau Theorem:**
For ANY dimension `d ≥ 1`, ANY `k ≥ 1`, ANY nonempty bounded open domain `Ω ⊂ ℝ^d`, and ANY
`k` `L²`-orthonormal functions `φ_0, ..., φ_{k-1} ∈ L²(ℝ^d)` supported in `Ω` with finite
nondecreasing Dirichlet energies `λ_j = ∫ ‖ξ‖^2 ‖φ̂_j(ξ)‖^2 dξ`, BOTH the Berezin–Li–Yau
eigenvalue-sum bound and `k`-th eigenvalue bound hold unconditionally — with the Plancherel
normalization `∫ ‖φ̂_j‖^2 = 1` proved automatically from Mathlib's `L²` Fourier isometry. -/
theorem berezin_li_yau_of_orthonormal {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (lam : Fin k → ℝ)
    (hsupp : ∀ j x, x ∉ Ω → φ j x = 0)
    (hmemLp : ∀ j, MemLp (φ j) 2 volume)
    (horth : ∀ i j : Fin k,
      ∫ x : EuclideanSpace ℝ (Fin d), starRingEnd ℂ (φ i x) * φ j x = if i = j then 1 else 0)
    (henergy : ∀ j : Fin k,
      ∫ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ^ 2 * ‖fourierNorm d (φ j) ξ‖ ^ 2 = lam j)
    (hint_energy : ∀ j : Fin k,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => ‖ξ‖ ^ 2 * ‖fourierNorm d (φ j) ξ‖ ^ 2))
    (hmono : Monotone lam) :
    ((d : ℝ) / (d + 2)) * (2 * Real.pi) ^ 2 * (k : ℝ) *
        ((k : ℝ) / (omega_d d * (volume Ω).toReal)) ^ ((2 : ℝ) / d) ≤
      ∑ j : Fin k, lam j ∧
    ((d : ℝ) / (d + 2)) * (2 * Real.pi) ^ 2 *
        ((k : ℝ) / (omega_d d * (volume Ω).toReal)) ^ ((2 : ℝ) / d) ≤
      lam ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
  obtain ⟨D₀, hD₀_sub⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let D : ℝ := max D₀ 1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right D₀ 1)
  have hΩ_ball : Ω ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D :=
    hD₀_sub.trans (Metric.closedBall_subset_closedBall (le_max_left D₀ 1))
  have hΩ_fin : volume Ω ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono hΩ_ball) ?_)
    rw [volume_closedBall_eq_omega_d hd hD_pos.le 0]
    exact ENNReal.ofReal_lt_top
  let E := DirichletEigenfamily.ofOrthonormal hopen.measurableSet hΩ_fin φ lam
    hsupp hmemLp horth henergy hint_energy
  exact berezin_li_yau_bounded_open hd hk hopen hne hbdd E hmono

end PlancherelDerivation

end PolyaEigenvalues
