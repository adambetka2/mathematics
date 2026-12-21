module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Finite positive quadrature approximation for stress dilation observables

Formalizes the finite-quadrature and nested-limit interface in
`docs/ym/wightman/stress-dilation.md` (§"Interface and limits"):

* `spatial_tail_bound`: under the connected Cauchy bound `|C(u, x)| ≤ P(u)`,
  the spatial difference `g(u, x) = P(u) - C(u, x)` lies in `[0, 2 P(u)]`, so
  truncating a spatial average to a measurable region `S` incurs error at most
  `2 P(u) μ(Sᶜ)`.
* `beta_dilation_tail_bound`: under `0 ≤ G(u) ≤ 2 P(u)` and `u⁶ P(u) ≤ M` for
  `u ≥ t`, the Beta(1/2, 5/2) time-dilation integrand `(t / √b)⁶ G(t / √b) / (240 π)`
  is uniformly bounded by `M / (120 π)`, and truncating `b ∈ (0, 1]` to `[δ, 1]`
  incurs tail error at most `(M / (120 π)) * (∫_{0}^{δ} w_B(b) db) ≤ C M √δ`.
* `positive_quadrature_approx`: for any continuous function `f` and continuous
  nonnegative weight `w` on a compact interval `[a, b]` (`a < b`), and any
  `ε > 0`, there exists a finite positive quadrature `(α_k ≥ 0, x_k ∈ [a, b])`
  with `∑ α_k = ∫_a^b w` approximating `∫_a^b f(x) w(x) dx` within `ε`.
* `nested_limit_finite_quadrature`: if finite-box readings `F_{j,N}(x_k)` converge
  along the nested limit (`lim_j lim_N`) at each node `x_k` of a finite positive
  quadrature, then the finite-box quadrature converges along the same nested limit
  to the continuum quadrature, with no uniform-convergence assumption.
* `dilation_quadrature_series_error`: combining finite quadrature approximations
  of `L^j Q(t)` (`0 ≤ j < k`) with the geometric reconstruction `0 ≤ F - ∑ L^j Q ≤ ρ^k F`
  gives total error at most `ρ^k F(t) + ∑_{j < k} δ_j`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology Real Set Finset

namespace YMMassGap.StressDilationQuadrature

/-- Spatial difference tail bound (`docs/ym/wightman/stress-dilation.md`, Interface and limits):
if `0 ≤ P` and `|C x| ≤ P` for all `x`, then `g x = P - C x` satisfies `0 ≤ g x ≤ 2 P`,
and restricting the expectation of `g` to any measurable set `S` changes the integral by
at most `2 P * μ.real Sᶜ`. -/
theorem spatial_tail_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P : ℝ} {C : Ω → ℝ} (_hP : 0 ≤ P) (hC_meas : AEStronglyMeasurable C μ)
    (hC_le : ∀ x, |C x| ≤ P) {S : Set Ω} (hS : MeasurableSet S) :
    (∀ x, 0 ≤ P - C x ∧ P - C x ≤ 2 * P) ∧
    0 ≤ (∫ x, (P - C x) ∂μ) - ∫ x in S, (P - C x) ∂μ ∧
    (∫ x, (P - C x) ∂μ) - ∫ x in S, (P - C x) ∂μ ≤ 2 * P * μ.real Sᶜ := by
  have hpt : ∀ x, 0 ≤ P - C x ∧ P - C x ≤ 2 * P := fun x => by
    have h1 := abs_le.mp (hC_le x)
    exact ⟨by linarith, by linarith⟩
  have hint : Integrable (fun x => P - C x) μ := by
    refine (integrable_const (2 * P)).mono' (aestronglyMeasurable_const.sub hC_meas) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hpt x).1]
    exact (hpt x).2
  have hsplit : ∫ x, (P - C x) ∂μ = (∫ x in S, (P - C x) ∂μ) + ∫ x in Sᶜ, (P - C x) ∂μ :=
    (integral_add_compl hS hint).symm
  have hdiff : (∫ x, (P - C x) ∂μ) - ∫ x in S, (P - C x) ∂μ = ∫ x in Sᶜ, (P - C x) ∂μ := by
    linarith
  refine ⟨hpt, ?_, ?_⟩
  · rw [hdiff]
    exact setIntegral_nonneg hS.compl fun x _ => (hpt x).1
  · rw [hdiff]
    have hle : ∫ x in Sᶜ, (P - C x) ∂μ ≤ ∫ _ in Sᶜ, (2 * P) ∂μ :=
      setIntegral_mono_on hint.integrableOn
        (integrableOn_const (hs := measure_ne_top μ _)) hS.compl fun x _ => (hpt x).2
    simpa [setIntegral_const, mul_comm] using hle

/-- Beta(1/2, 5/2) dilation tail bound (`docs/ym/wightman/stress-dilation.md`, Interface and limits):
for `t > 0`, `M ≥ 0`, if `0 ≤ G u ≤ 2 P u` and `u^6 * P u ≤ M` for all `u ≥ t`, then for
`b ∈ (0, 1]` and `u = t / √b`,
`0 ≤ u^6 * G u / (240 π) ≤ M / (120 π)`.
Moreover, for any `δ ∈ (0, 1]`, integrating the unnormalized `Beta(1/2, 5/2)` weight
`b^{-1/2} (1 - b)^{3/2}` over `[0, δ]` gives at most `2 √δ`, so the truncated tail of the
dilation integral over `(0, δ]` is at most `(M / (60 π)) * √δ`. -/
theorem beta_dilation_tail_bound {t M δ : ℝ} {G P : ℝ → ℝ}
    (ht : 0 < t) (_hM : 0 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hG : ∀ u, t ≤ u → 0 ≤ G u ∧ G u ≤ 2 * P u)
    (hP : ∀ u, t ≤ u → u ^ 6 * P u ≤ M) :
    (∀ b ∈ Ioc (0 : ℝ) 1,
      let u := t / √b
      0 ≤ u ^ 6 * G u / (240 * Real.pi) ∧
      u ^ 6 * G u / (240 * Real.pi) ≤ M / (120 * Real.pi)) ∧
    ∫ b in (0 : ℝ)..δ, b ^ (-(1 / 2 : ℝ)) * (1 - b) ^ (3 / 2 : ℝ) ≤ 2 * √δ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨fun b hb => ?_, ?_⟩
  · intro u
    have hb_pos : 0 < b := hb.1
    have hsq_pos : 0 < √b := Real.sqrt_pos.mpr hb_pos
    have hsq_le1 : √b ≤ 1 := by
      calc √b ≤ √1 := Real.sqrt_le_sqrt hb.2
        _ = 1 := Real.sqrt_one
    have hu_ge : t ≤ u := by
      dsimp [u]
      exact (le_div_iff₀ hsq_pos).mpr (by nlinarith)
    have hGu := hG u hu_ge
    have hPu := hP u hu_ge
    refine ⟨div_nonneg (mul_nonneg (pow_nonneg (div_nonneg ht.le hsq_pos.le) 6) hGu.1)
      (by positivity), ?_⟩
    have hnum : u ^ 6 * G u ≤ 2 * M := by
      calc u ^ 6 * G u ≤ u ^ 6 * (2 * P u) := mul_le_mul_of_nonneg_left hGu.2 (by positivity)
        _ = 2 * (u ^ 6 * P u) := by ring
        _ ≤ 2 * M := by linarith
    calc u ^ 6 * G u / (240 * Real.pi)
        ≤ (2 * M) / (240 * Real.pi) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = M / (120 * Real.pi) := by ring
  · -- Compare `b^{-1/2} (1 - b)^{3/2} ≤ b^{-1/2}` on `(0, δ]` and evaluate `∫_0^δ b^{-1/2} db = 2 √δ`
    have hint1 : IntervalIntegrable (fun b : ℝ => b ^ (-(1 / 2 : ℝ))) volume 0 δ :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hmeas : AEStronglyMeasurable (fun b : ℝ => b ^ (-(1 / 2 : ℝ)) * (1 - b) ^ (3 / 2 : ℝ))
        (volume.restrict (uIoc 0 δ)) := by
      have h1 : Measurable (fun b : ℝ => b ^ (-(1 / 2 : ℝ)) * (1 - b) ^ (3 / 2 : ℝ)) := by
        fun_prop
      exact h1.aestronglyMeasurable
    have hdom : ∀ b ∈ Ioc (0 : ℝ) δ,
        ‖b ^ (-(1 / 2 : ℝ)) * (1 - b) ^ (3 / 2 : ℝ)‖ ≤ b ^ (-(1 / 2 : ℝ)) := fun b hb => by
      have hb0 : 0 ≤ b := hb.1.le
      have h1b0 : 0 ≤ 1 - b := by linarith [hb.2]
      have h1b1 : 1 - b ≤ 1 := by linarith [hb.1]
      have hpow1 : (1 - b) ^ (3 / 2 : ℝ) ≤ 1 := by
        calc (1 - b) ^ (3 / 2 : ℝ) ≤ (1 : ℝ) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow h1b0 h1b1 (by norm_num)
          _ = 1 := Real.one_rpow _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hb0 _)
        (Real.rpow_nonneg h1b0 _))]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hb0 _) hpow1
    have hint2 : IntervalIntegrable (fun b : ℝ => b ^ (-(1 / 2 : ℝ)) * (1 - b) ^ (3 / 2 : ℝ))
        volume 0 δ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ0.le]
      refine hint1.1.mono' (by simpa [uIoc_of_le hδ0.le] using hmeas) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
      exact hdom b hb
    have hle : ∫ b in (0 : ℝ)..δ, b ^ (-(1 / 2 : ℝ)) * (1 - b) ^ (3 / 2 : ℝ) ≤
        ∫ b in (0 : ℝ)..δ, b ^ (-(1 / 2 : ℝ)) := by
      refine intervalIntegral.integral_mono_on hδ0.le hint2 hint1 fun b hb => ?_
      have h1b0 : 0 ≤ 1 - b := by linarith [hb.2]
      have h1b1 : 1 - b ≤ 1 := by linarith [hb.1]
      have hpow1 : (1 - b) ^ (3 / 2 : ℝ) ≤ 1 := by
        calc (1 - b) ^ (3 / 2 : ℝ) ≤ (1 : ℝ) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow h1b0 h1b1 (by norm_num)
          _ = 1 := Real.one_rpow _
      exact mul_le_of_le_one_right (Real.rpow_nonneg hb.1 _) hpow1
    have heval : ∫ b in (0 : ℝ)..δ, b ^ (-(1 / 2 : ℝ)) = 2 * √δ := by
      rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
      have h0 : (0 : ℝ) ^ (-(1 / 2 : ℝ) + 1) = 0 := Real.zero_rpow (by norm_num)
      rw [h0, sub_zero, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      ring
    linarith

/-- Finite positive quadrature approximation on a compact interval
(`docs/ym/wightman/stress-dilation.md`, Interface and limits):
for continuous `f` and continuous nonnegative weight `w` on `[a, b]` (`a < b`), and every
`ε > 0`, there exists `N ≥ 1`, nodes `x : Fin N → ℝ` in `[a, b]`, and nonnegative weights
`α : Fin N → ℝ` with `∑ α_k = ∫_a^b w` such that
`|∫_a^b f(t) w(t) dt - ∑_k α_k f(x_k)| ≤ ε`. -/
theorem positive_quadrature_approx {a b ε : ℝ} {f w : ℝ → ℝ}
    (hab : a < b) (hε : 0 < ε)
    (hf : ContinuousOn f (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hw_nn : ∀ t ∈ Icc a b, 0 ≤ w t) :
    ∃ (N : ℕ) (x α : Fin N → ℝ),
      (∀ k, x k ∈ Icc a b) ∧
      (∀ k, 0 ≤ α k) ∧
      (∑ k, α k = ∫ t in a..b, w t) ∧
      |(∫ t in a..b, f t * w t) - ∑ k, α k * f (x k)| ≤ ε := by
  have hW_int : IntervalIntegrable w volume a b :=
    hw.intervalIntegrable_of_Icc hab.le
  have hW_nn : 0 ≤ ∫ t in a..b, w t :=
    intervalIntegral.integral_nonneg hab.le hw_nn
  set W := ∫ t in a..b, w t
  have htol_pos : 0 < ε / (1 + W) := div_pos hε (by linarith)
  have huc : UniformContinuousOn f (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (1 + W)) htol_pos
  -- Choose `N : ℕ` so `(b - a) / N < δ`
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((b - a) / δ)
  set N := N0 + 1
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (Nat.succ_pos N0)
  have hstep_lt : (b - a) / (N : ℝ) < δ := by
    have h1 : (b - a) / δ < (N : ℝ) := by
      have : (N0 : ℝ) < (N : ℝ) := by dsimp [N]; push_cast; linarith
      linarith
    rw [div_lt_iff₀ hN_pos]
    rw [div_lt_iff₀ hδ_pos] at h1
    linarith
  set h := (b - a) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hN_pos
  -- Grid points `g k = a + k * h` for `k = 0..N`
  let g : ℕ → ℝ := fun k => a + (k : ℝ) * h
  have hg_mono : ∀ k : ℕ, g k ≤ g (k + 1) := fun k => by
    dsimp [g]; push_cast; linarith
  have hg_in : ∀ k ≤ N, g k ∈ Icc a b := fun k hk => by
    dsimp [g]
    have hk_r : (k : ℝ) ≤ N := by exact_mod_cast hk
    have h0 : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
    have h1 : (k : ℝ) * h ≤ b - a := by
      calc (k : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hk_r hh_pos.le
        _ = b - a := by dsimp [h]; field_simp [hN_pos.ne']
    exact ⟨by linarith, by linarith⟩
  have hg0 : g 0 = a := by dsimp [g]; simp
  have hgN : g N = b := by dsimp [g, h]; field_simp [hN_pos.ne']; ring
  let x : Fin N → ℝ := fun k => g k.val
  let α : Fin N → ℝ := fun k => ∫ t in g k.val..g (k.val + 1), w t
  have hx_in : ∀ k : Fin N, x k ∈ Icc a b := fun k => hg_in k.val k.isLt.le
  have hsub_Icc : ∀ k : Fin N, Icc (g k.val) (g (k.val + 1)) ⊆ Icc a b := fun k =>
    Icc_subset_Icc (hg_in k.val k.isLt.le).1 (hg_in (k.val + 1) k.isLt).2
  have hα_nn : ∀ k : Fin N, 0 ≤ α k := fun k =>
    intervalIntegral.integral_nonneg (hg_mono k.val) fun t ht => hw_nn t (hsub_Icc k ht)
  have hα_sum : ∑ k : Fin N, α k = W := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ∫ t in g j..g (j + 1), w t) N]
    have hadd := intervalIntegral.sum_integral_adjacent_intervals (a := g) (n := N) (f := w)
      (μ := volume) fun j hj =>
        (hw.mono (Icc_subset_Icc (hg_in j hj.le).1 (hg_in (j + 1) hj).2)).intervalIntegrable_of_Icc
          (hg_mono j)
    rw [hadd, hg0, hgN]
  have hfw_sum : ∫ t in a..b, f t * w t = ∑ k : Fin N, ∫ t in g k.val..g (k.val + 1), f t * w t := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ∫ t in g j..g (j + 1), f t * w t) N]
    have hadd := intervalIntegral.sum_integral_adjacent_intervals (a := g) (n := N)
      (f := fun t => f t * w t) (μ := volume) fun j hj =>
        ((hf.mul hw).mono (Icc_subset_Icc (hg_in j hj.le).1 (hg_in (j + 1) hj).2)).intervalIntegrable_of_Icc
          (hg_mono j)
    rw [hadd, hg0, hgN]
  refine ⟨N, x, α, hx_in, hα_nn, hα_sum, ?_⟩
  have hdiff_k : ∀ k : Fin N,
      |(∫ t in g k.val..g (k.val + 1), f t * w t) - α k * f (x k)| ≤ (ε / (1 + W)) * α k := by
    intro k
    have h1 : α k * f (x k) = ∫ t in g k.val..g (k.val + 1), f (x k) * w t := by
      dsimp [α]
      rw [intervalIntegral.integral_const_mul, mul_comm]
    have hi1 : IntervalIntegrable (fun t => f t * w t) volume (g k.val) (g (k.val + 1)) :=
      ((hf.mul hw).mono (hsub_Icc k)).intervalIntegrable_of_Icc (hg_mono k.val)
    have hi2 : IntervalIntegrable (fun t => f (x k) * w t) volume (g k.val) (g (k.val + 1)) :=
      ((hw.mono (hsub_Icc k)).intervalIntegrable_of_Icc (hg_mono k.val)).const_mul _
    rw [h1, ← intervalIntegral.integral_sub hi1 hi2]
    have hsub_eq : (fun t => f t * w t - f (x k) * w t) = fun t => (f t - f (x k)) * w t := by
      ext t; ring
    rw [hsub_eq]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (hg_mono k.val)
      (f := fun t => (f t - f (x k)) * w t)
      (g := fun t => (ε / (1 + W)) * w t)
      (by
        filter_upwards with t ht
        have ht_icc : t ∈ Icc (g k.val) (g (k.val + 1)) := ⟨ht.1.le, ht.2⟩
        have hdist : dist t (x k) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_icc.1)]
          have hgap : g (k.val + 1) - g k.val = h := by dsimp [g]; push_cast; ring
          linarith [ht_icc.2]
        have hf_close : |f t - f (x k)| < ε / (1 + W) := by
          have := hδ t (hsub_Icc k ht_icc) (x k) (hx_in k) hdist
          rwa [Real.dist_eq] at this
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn t (hsub_Icc k ht_icc))]
        exact mul_le_mul_of_nonneg_right hf_close.le (hw_nn t (hsub_Icc k ht_icc)))
      (((hw.mono (hsub_Icc k)).intervalIntegrable_of_Icc (hg_mono k.val)).const_mul _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hnorm
    exact hnorm
  calc |(∫ t in a..b, f t * w t) - ∑ k, α k * f (x k)|
      = |∑ k : Fin N, ((∫ t in g k.val..g (k.val + 1), f t * w t) - α k * f (x k))| := by
        rw [hfw_sum, ← Finset.sum_sub_distrib]
    _ ≤ ∑ k : Fin N, |(∫ t in g k.val..g (k.val + 1), f t * w t) - α k * f (x k)| :=
        Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ k : Fin N, (ε / (1 + W)) * α k := Finset.sum_le_sum fun k _ => hdiff_k k
    _ = (ε / (1 + W)) * ∑ k : Fin N, α k := (Finset.mul_sum ..).symm
    _ = (ε / (1 + W)) * W := by rw [hα_sum]
    _ ≤ ε := by
        have hW1 : W ≤ 1 + W := by linarith
        calc (ε / (1 + W)) * W ≤ (ε / (1 + W)) * (1 + W) :=
              mul_le_mul_of_nonneg_left hW1 htol_pos.le
          _ = ε := by field_simp [(by linarith : (1 + W) ≠ 0)]

/-- Nested-limit stability of finite positive quadratures
(`docs/ym/wightman/stress-dilation.md`, Interface and limits):
for any finite list of weights `α_k` and finite-box readings `F_{j,N}(k)` satisfying the
ordered nested limit (for every `ε > 0`, eventually in `j`, eventually in `N`,
`|F_{j,N}(k) - L(k)| < ε`) at each node `k : Fin M`, the finite-box quadrature
`∑_k α_k F_{j,N}(k)` satisfies the exact same nested limit with limit `∑_k α_k L(k)`. -/
theorem nested_limit_finite_quadrature {M : ℕ} (α : Fin M → ℝ) (F : ℕ → ℕ → Fin M → ℝ)
    (L : Fin M → ℝ)
    (hlim : ∀ (k : Fin M) (δ : ℝ), 0 < δ →
      ∃ j₀, ∀ j ≥ j₀, ∃ N₀, ∀ N ≥ N₀, |F j N k - L k| < δ) :
    ∀ ε : ℝ, 0 < ε →
      ∃ j₀, ∀ j ≥ j₀, ∃ N₀, ∀ N ≥ N₀,
        |(∑ k, α k * F j N k) - ∑ k, α k * L k| < ε := by
  intro ε hε
  set S := ∑ k : Fin M, |α k|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set δ := ε / (1 + S)
  have hδ : 0 < δ := div_pos hε (by linarith)
  -- For each node `k`, pick `j₀(k)`
  have hjk : ∀ k : Fin M, ∃ j₀, ∀ j ≥ j₀, ∃ N₀, ∀ N ≥ N₀, |F j N k - L k| < δ :=
    fun k => hlim k δ hδ
  choose j₀ hj₀ using hjk
  refine ⟨Finset.univ.sup j₀, fun j hj => ?_⟩
  have hNk : ∀ k : Fin M, ∃ N₀, ∀ N ≥ N₀, |F j N k - L k| < δ :=
    fun k => hj₀ k j (le_trans (Finset.le_sup (f := j₀) (Finset.mem_univ k)) hj)
  choose N₀ hN₀ using hNk
  refine ⟨Finset.univ.sup N₀, fun N hN => ?_⟩
  have hpt : ∀ k : Fin M, |α k * (F j N k - L k)| ≤ |α k| * δ := fun k => by
    rw [abs_mul]
    have hlt := hN₀ k N (le_trans (Finset.le_sup (f := N₀) (Finset.mem_univ k)) hN)
    exact mul_le_mul_of_nonneg_left hlt.le (abs_nonneg _)
  have hsum : |(∑ k, α k * F j N k) - ∑ k, α k * L k| ≤ S * δ := by
    calc |(∑ k, α k * F j N k) - ∑ k, α k * L k|
        = |∑ k, α k * (F j N k - L k)| := by
          rw [← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k, |α k * (F j N k - L k)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ k, |α k| * δ := Finset.sum_le_sum fun k _ => hpt k
      _ = S * δ := (Finset.sum_mul ..).symm
  have hlt : S * δ < ε := by
    dsimp [δ]
    have h1 : S < 1 + S := by linarith
    have h2 : S * (ε / (1 + S)) < (1 + S) * (ε / (1 + S)) :=
      mul_lt_mul_of_pos_right h1 (div_pos hε (by linarith))
    have h3 : (1 + S) * (ε / (1 + S)) = ε := by field_simp [(by linarith : (1 + S) ≠ 0)]
    linarith
  linarith

/-- Combined geometric-series and quadrature reconstruction bound
(`docs/ym/wightman/stress-dilation.md`, Interface and limits):
if `0 ≤ F - ∑_{j < k} L_j ≤ ρ^k F` and finite quadratures `Q_j` satisfy `|L_j - Q_j| ≤ δ_j`,
then `|F - ∑_{j < k} Q_j| ≤ ρ^k F + ∑_{j < k} δ_j`. -/
theorem dilation_quadrature_series_error {k : ℕ} {F ρ : ℝ} {L Q δ : ℕ → ℝ}
    (hrem_nn : 0 ≤ F - ∑ j ∈ range k, L j)
    (hrem_le : F - ∑ j ∈ range k, L j ≤ ρ ^ k * F)
    (hquad : ∀ j ∈ range k, |L j - Q j| ≤ δ j) :
    |F - ∑ j ∈ range k, Q j| ≤ ρ ^ k * F + ∑ j ∈ range k, δ j := by
  have hsplit : F - ∑ j ∈ range k, Q j =
      (F - ∑ j ∈ range k, L j) + ∑ j ∈ range k, (L j - Q j) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsplit]
  calc |(F - ∑ j ∈ range k, L j) + ∑ j ∈ range k, (L j - Q j)|
      ≤ |F - ∑ j ∈ range k, L j| + |∑ j ∈ range k, (L j - Q j)| := abs_add_le ..
    _ = (F - ∑ j ∈ range k, L j) + |∑ j ∈ range k, (L j - Q j)| := by
        rw [abs_of_nonneg hrem_nn]
    _ ≤ ρ ^ k * F + ∑ j ∈ range k, |L j - Q j| :=
        add_le_add hrem_le (Finset.abs_sum_le_sum_abs ..)
    _ ≤ ρ ^ k * F + ∑ j ∈ range k, δ j :=
        add_le_add (le_refl _) (Finset.sum_le_sum hquad)

end YMMassGap.StressDilationQuadrature
