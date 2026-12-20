module

public import ym_mass_gap.quantum_rigidity.gtg_crossover_simplification
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Sharp All-$r$ `SU(2)` vMF Poincaré Inequality (`λ₁ ≥ 3`, Zero `C¹` Hypothesis)
# & Literal 4D `SU(2)` Strong-Coupling Push to `0 < β < √3 / 9 ≈ 0.19245`

Proves the **exact, sharp, zero-Bessel, all-$r$ von Mises–Fisher Poincaré inequality** on
`SU(2) ≅ S³` for EVERY chordal 1-Lipschitz function (with NO `C¹` smoothness assumption!):

1. **Pure 1D Elementary Complete-the-Square Poincaré Suite (zero Fourier / zero Legendre / zero Bessel):**
   - `wirtinger_s1`: `λ₁(S¹) = 1` via IVT antipodal shift + `cot t` complete-the-square.
   - `poincare_s2_transverse` & `poincare_s2_radial`: `λ₁(S²) = 2` via `cot φ` and antiderivative `2 cot φ`.
   - `poincare_s3_transverse` & `poincare_s3_radial`: `λ₁(μ_r) ≥ 3` for ALL `r ≥ 0` via the exact
     `r`-uniform Darboux/Barta factors `cot θ + (r/5) sin θ` (residual `+(4/25) r² sin² θ`) and
     `3 cot θ - (3/5) r sin θ` (residual `+(6/25) r² sin² θ`)!
2. **Exact Spherical-Coordinate `su2Haar` Integration (`su2Haar_sph_eq`):**
   Proved via `SO(4)` planar rotations `rotPath i (t/2) * u * rotPath i (t/2)`, single-coordinate
   Haar sign-flips, Wallis monomial recursion, and Stone–Weierstrass.
3. **Exact vMF Heat-Kernel Mollification (`su2Mollify`) & `su2_vmf_poincare_three_lip`:**
   For EVERY `V : Fin 4 → ℝ` and EVERY chordal 1-Lipschitz `f : SU2 → ℝ`:
   `su2Var V f ≤ 1 / 3`!
4. **Sharp `1 / (2 √3)` Chordal-$W_1$ Contraction & Literal 4D `SU(2)` Upgrade (`0 < β < √3 / 9`):**
   - `su2_boltzmann_chordal_w1_inv_two_sqrt_three`:
     `|su2Expect V' f - su2Expect V f| ≤ (1 / (2 * √3)) * √(qnormSq (V' - V))`.
   - `wilson4D_strong_coupling_decay_sqrt3_over_9` & `wilson4D_polyakov_confinement_sqrt3_over_9`:
     Unconditional literal 4D `SU(2)` exponential decay and Polyakov confinement for ALL `L, T ≥ 2`
     and ALL `0 < β < √3 / 9 ≈ 0.19245` (**13.86×** `1 / 72`, up from `2 / (9 √3) ≈ 0.12830`)!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open scoped BigOperators Topology intervalIntegral
open Set Real Filter Topology Metric MeasureTheory
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.GTGCrossoverSimplification

namespace YMMassGap.QuantumRigidity.SU2VMFPoincare

/-! ## Part 1: Elementary 1D Complete-the-Square Poincaré Suite (`S¹`, `S²`, `S³` All-$r$) -/

section OneDPoincare

private lemma sin_ge_half_of_le_pi_div_four {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 4) :
    x / 2 ≤ Real.sin x := by
  have h1 := Real.mul_le_sin hx0 (hx1.trans (by linarith [Real.pi_pos]))
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hfrac : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
  nlinarith

private lemma abs_sub_le_mul_of_deriv_le {f f' : ℝ → ℝ} {M a b : ℝ} (_hab : a ≤ b)
    (hderiv : ∀ t, HasDerivAt f (f' t) t) (hM : ∀ t ∈ Icc a b, |f' t| ≤ M)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x - f y| ≤ M * |x - y| := by
  have hbd : ∀ t ∈ Icc a b, ‖f' t‖ ≤ M := fun t ht => by simpa [Real.norm_eq_abs] using hM t ht
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hderiv t).hasDerivWithinAt) hbd (convex_Icc a b) hy hx
  simpa [Real.norm_eq_abs] using h

private lemma tendsto_intervalIntegral_symm {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 Real.pi) :
    Tendsto (fun ε : ℝ => ∫ t in ε..(Real.pi - ε), h t) (𝓝[>] 0) (nhds (∫ t in (0 : ℝ)..Real.pi, h t)) := by
  have hsplit : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ t in ε..(Real.pi - ε), h t) =
      (∫ t in (0 : ℝ)..(Real.pi - ε), h t) - (∫ t in (0 : ℝ)..ε, h t) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 2 by positivity)] with ε hε
    have h1 : IntervalIntegrable h volume 0 ε :=
      hh.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (Or.inl ⟨hε.1.le, by linarith [hε.2, Real.pi_pos]⟩)))
    have h2 : IntervalIntegrable h volume ε (Real.pi - ε) :=
      hh.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨hε.1.le, by linarith [hε.2, Real.pi_pos]⟩))
        (mem_uIcc.mpr (Or.inl ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1]⟩)))
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith
  refine Filter.Tendsto.congr' (EventuallyEq.symm hsplit) ?_
  have hc : ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, h t) (uIcc 0 Real.pi) :=
    intervalIntegral.continuousOn_primitive_interval' hh left_mem_uIcc
  have hlim1 : Tendsto (fun ε : ℝ => ∫ t in (0 : ℝ)..(Real.pi - ε), h t) (𝓝[>] 0)
      (nhds (∫ t in (0 : ℝ)..Real.pi, h t)) := by
    have hsub : Tendsto (fun ε : ℝ => Real.pi - ε) (𝓝[>] 0) (𝓝[uIcc 0 Real.pi] Real.pi) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun ε : ℝ => Real.pi - ε) (𝓝 0) (𝓝 (Real.pi - 0)) :=
          tendsto_const_nhds.sub tendsto_id
        rw [sub_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 2 by positivity)] with ε hε
        exact mem_uIcc.mpr (Or.inl ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1]⟩)
    exact (hc Real.pi right_mem_uIcc).tendsto.comp hsub
  have hlim2 : Tendsto (fun ε : ℝ => ∫ t in (0 : ℝ)..ε, h t) (𝓝[>] 0)
      (nhds (∫ t in (0 : ℝ)..(0 : ℝ), h t)) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝[uIcc 0 Real.pi] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 2 by positivity)] with ε hε
      exact mem_uIcc.mpr (Or.inl ⟨hε.1.le, by linarith [hε.2, Real.pi_pos]⟩)
    exact (hc 0 left_mem_uIcc).tendsto.comp hid
  simpa using hlim1.sub hlim2

/-- 1D Dirichlet Poincaré inequality on `[0, π]`: `v(0) = v(π) = 0 → ∫_0^π v² ≤ ∫_0^π v'²`. -/
lemma poincare_dirichlet_pi {v v' : ℝ → ℝ}
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv'_cont : Continuous v')
    (h0 : v 0 = 0) (hpi : v Real.pi = 0) :
    ∫ t in (0 : ℝ)..Real.pi, v t ^ 2 ≤ ∫ t in (0 : ℝ)..Real.pi, v' t ^ 2 := by
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  obtain ⟨tM, _, htM⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr Real.pi_pos.le) hv'_cont.abs.continuousOn
  set M : ℝ := |v' tM|
  have hM : ∀ t ∈ Icc (0 : ℝ) Real.pi, |v' t| ≤ M := fun t ht => htM ht
  have hstep : ∀ ε ∈ Ioo (0 : ℝ) (Real.pi / 4),
      -(4 * M ^ 2 * ε) ≤ ∫ t in ε..(Real.pi - ε), (v' t ^ 2 - v t ^ 2) := by
    intro ε hε
    have hε_le : ε ≤ Real.pi - ε := by linarith [hε.2, Real.pi_pos]
    let F : ℝ → ℝ := fun t => (Real.cos t / Real.sin t) * v t ^ 2
    let F' : ℝ → ℝ := fun t =>
      -(v t ^ 2 / Real.sin t ^ 2) + 2 * (Real.cos t / Real.sin t) * v t * v' t
    have hsin_pos : ∀ t ∈ uIcc ε (Real.pi - ε), 0 < Real.sin t := fun t ht => by
      rw [uIcc_of_le hε_le] at ht
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hε.1, ht.1]) (by linarith [hε.1, ht.2])
    have hF_deriv : ∀ t ∈ uIcc ε (Real.pi - ε), HasDerivAt F (F' t) t := fun t ht => by
      have hs : Real.sin t ≠ 0 := (hsin_pos t ht).ne'
      have hcot : HasDerivAt (fun x => Real.cos x / Real.sin x) (-(1 / Real.sin t ^ 2)) t := by
        have h := (Real.hasDerivAt_cos t).div (Real.hasDerivAt_sin t) hs
        convert h using 1
        have hcs := Real.sin_sq_add_cos_sq t
        field_simp [hs]; linarith
      have hv2 : HasDerivAt (fun x => v x ^ 2) (2 * v t * v' t) t := by
        have h := (hv t).mul (hv t)
        convert h using 1
        · funext x; simp [sq]
        · ring
      convert hcot.mul hv2 using 1
      dsimp only [F']; field_simp [hs]
    have hF'_cont : ContinuousOn F' (uIcc ε (Real.pi - ε)) := by
      have hs_ne : ∀ t ∈ uIcc ε (Real.pi - ε), Real.sin t ≠ 0 := fun t ht => (hsin_pos t ht).ne'
      have h1 : ContinuousOn (fun t => -(v t ^ 2 / Real.sin t ^ 2)) (uIcc ε (Real.pi - ε)) :=
        (((by fun_prop : Continuous (fun t => v t ^ 2)).continuousOn).div
          ((by fun_prop : Continuous (fun t => Real.sin t ^ 2)).continuousOn)
          (fun t ht => pow_ne_zero 2 (hs_ne t ht))).neg
      have h2 : ContinuousOn (fun t => 2 * (Real.cos t / Real.sin t) * v t * v' t) (uIcc ε (Real.pi - ε)) :=
        ((continuousOn_const.mul (Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn hs_ne)).mul
          hv_cont.continuousOn).mul hv'_cont.continuousOn
      exact h1.add h2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hF'_cont.intervalIntegrable)
    have hnn : 0 ≤ ∫ t in ε..(Real.pi - ε), (v' t ^ 2 - v t ^ 2 - F' t) := by
      refine intervalIntegral.integral_nonneg hε_le fun t ht => ?_
      have hs : Real.sin t ≠ 0 := (hsin_pos t (uIcc_of_le hε_le ▸ ht)).ne'
      have hid : v' t ^ 2 - v t ^ 2 - F' t = (v' t - (Real.cos t / Real.sin t) * v t) ^ 2 := by
        dsimp only [F']
        have hcs := Real.sin_sq_add_cos_sq t
        field_simp [hs]; nlinarith [hcs]
      rw [hid]; exact sq_nonneg _
    have hint1 : IntervalIntegrable (fun t => v' t ^ 2 - v t ^ 2) volume ε (Real.pi - ε) :=
      (by fun_prop : Continuous (fun t => v' t ^ 2 - v t ^ 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hint1 hF'_cont.intervalIntegrable, hftc] at hnn
    have hvε : |v ε| ≤ M * ε := by
      have h := abs_sub_le_mul_of_deriv_le Real.pi_pos.le hv hM
        ⟨hε.1.le, by linarith [hε.2, Real.pi_pos]⟩ (left_mem_Icc.mpr Real.pi_pos.le)
      rw [h0, sub_zero, sub_zero, abs_of_pos hε.1] at h; exact h
    have hvpi : |v (Real.pi - ε)| ≤ M * ε := by
      have h := abs_sub_le_mul_of_deriv_le Real.pi_pos.le hv hM
        (right_mem_Icc.mpr Real.pi_pos.le)
        (show Real.pi - ε ∈ Icc (0 : ℝ) Real.pi from ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1]⟩)
      rw [hpi, zero_sub, abs_neg, show Real.pi - (Real.pi - ε) = ε by ring, abs_of_pos hε.1] at h
      exact h
    have hsinε : ε / 2 ≤ Real.sin ε := sin_ge_half_of_le_pi_div_four hε.1.le hε.2.le
    have hsin_posε : 0 < Real.sin ε := by linarith [hε.1]
    have hε2_pos : 0 < ε / 2 := by linarith [hε.1]
    have hM0 : 0 ≤ M := abs_nonneg _
    have hFε : |F ε| ≤ 2 * M ^ 2 * ε := by
      dsimp only [F]
      rw [abs_mul, abs_div, abs_of_pos hsin_posε, abs_pow]
      calc |Real.cos ε| / Real.sin ε * |v ε| ^ 2
          ≤ (1 / (ε / 2)) * (M * ε) ^ 2 := by
            refine mul_le_mul ?_ (pow_le_pow_left₀ (abs_nonneg _) hvε 2) (sq_nonneg _) (by positivity)
            exact div_le_div₀ zero_le_one (Real.abs_cos_le_one ε) hε2_pos hsinε
        _ = 2 * M ^ 2 * ε := by field_simp [hε.1.ne']
    have hFpi : |F (Real.pi - ε)| ≤ 2 * M ^ 2 * ε := by
      dsimp only [F]
      rw [Real.sin_pi_sub, Real.cos_pi_sub, abs_mul, abs_div, abs_neg, abs_of_pos hsin_posε, abs_pow]
      calc |Real.cos ε| / Real.sin ε * |v (Real.pi - ε)| ^ 2
          ≤ (1 / (ε / 2)) * (M * ε) ^ 2 := by
            refine mul_le_mul ?_ (pow_le_pow_left₀ (abs_nonneg _) hvpi 2) (sq_nonneg _) (by positivity)
            exact div_le_div₀ zero_le_one (Real.abs_cos_le_one ε) hε2_pos hsinε
        _ = 2 * M ^ 2 * ε := by field_simp [hε.1.ne']
    have hdiff : -(4 * M ^ 2 * ε) ≤ F (Real.pi - ε) - F ε := by
      have h1 := neg_abs_le (F (Real.pi - ε))
      have h2 := le_abs_self (F ε)
      linarith
    linarith
  have hlim_rhs := tendsto_intervalIntegral_symm
    ((by fun_prop : Continuous (fun t => v' t ^ 2 - v t ^ 2)).intervalIntegrable 0 Real.pi)
  have hlim_lhs : Tendsto (fun ε : ℝ => -(4 * M ^ 2 * ε)) (𝓝[>] 0) (nhds 0) := by
    have h : Continuous (fun ε : ℝ => -(4 * M ^ 2 * ε)) := by fun_prop
    have h0 := h.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h0
  have hge : (0 : ℝ) ≤ ∫ t in (0 : ℝ)..Real.pi, (v' t ^ 2 - v t ^ 2) :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 4 by positivity)] with ε hε
      exact hstep ε hε)
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous (fun t => v' t ^ 2)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t => v t ^ 2)).intervalIntegrable _ _)] at hge
  linarith

/-- **Sharp `S¹` Wirtinger Inequality (`λ₁(S¹) = 1`, zero Fourier series):**
For every `2π`-periodic `C¹` function `u` with mean `0`, `∫_0^{2π} u² ≤ ∫_0^{2π} u'²`. -/
theorem wirtinger_s1 {u u' : ℝ → ℝ}
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu'_cont : Continuous u')
    (hper : ∀ t, u (t + 2 * Real.pi) = u t)
    (hmean : ∫ t in (0 : ℝ)..(2 * Real.pi), u t = 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), u t ^ 2 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), u' t ^ 2 := by
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have hu'_per : Function.Periodic u' (2 * Real.pi) := fun t => by
    have h1 : HasDerivAt (fun x => u (x + 2 * Real.pi)) (u' (t + 2 * Real.pi)) t := by
      have hc := (hu (t + 2 * Real.pi)).comp t ((hasDerivAt_id t).add_const (2 * Real.pi))
      rw [mul_one] at hc; exact hc
    have heq : (fun x => u (x + 2 * Real.pi)) = u := funext hper
    rw [heq] at h1
    exact h1.unique (hu t)
  let w : ℝ → ℝ := fun t => u t - u (t + Real.pi)
  have hw_cont : Continuous w := hu_cont.sub (hu_cont.comp (continuous_id.add continuous_const))
  have hw_anti : w Real.pi = -w 0 := by
    dsimp only [w]
    have h2pi : Real.pi + Real.pi = 0 + 2 * Real.pi := by ring
    rw [h2pi, hper 0, zero_add]; ring
  obtain ⟨t₀, _, ht₀⟩ : ∃ t₀ ∈ Icc (0 : ℝ) Real.pi, w t₀ = 0 := by
    by_cases h0 : w 0 ≤ 0
    · exact intermediate_value_Icc Real.pi_pos.le hw_cont.continuousOn ⟨h0, by linarith⟩
    · push Not at h0
      exact intermediate_value_Icc' Real.pi_pos.le hw_cont.continuousOn ⟨by linarith, h0.le⟩
  have heq_t0 : u t₀ = u (t₀ + Real.pi) := sub_eq_zero.mp ht₀
  set c : ℝ := u t₀
  let v : ℝ → ℝ := fun t => u (t₀ + t) - c
  let v' : ℝ → ℝ := fun t => u' (t₀ + t)
  have hv : ∀ t, HasDerivAt v (v' t) t := fun t => by
    have hc := ((hu (t₀ + t)).comp t ((hasDerivAt_id t).const_add t₀)).sub_const c
    simpa [v, v', Function.comp] using hc
  have hv'_cont : Continuous v' := hu'_cont.comp (continuous_const.add continuous_id)
  have hv0 : v 0 = 0 := by simp [v, c]
  have hvpi : v Real.pi = 0 := by simp [v, c, heq_t0]
  have hv2pi : v (2 * Real.pi) = 0 := by
    simp only [v, c, hper t₀, sub_self]
  have h1 := poincare_dirichlet_pi hv hv'_cont hv0 hvpi
  have h2_shift := poincare_dirichlet_pi
    (v := fun t => v (t + Real.pi)) (v' := fun t => v' (t + Real.pi))
    (fun t => by
      have hc := (hv (t + Real.pi)).comp t ((hasDerivAt_id t).add_const Real.pi)
      rw [mul_one] at hc; exact hc)
    (hv'_cont.comp (continuous_id.add continuous_const))
    (by simpa using hvpi)
    (by simpa [show Real.pi + Real.pi = 2 * Real.pi by ring] using hv2pi)
  rw [intervalIntegral.integral_comp_add_right (fun t => v t ^ 2) Real.pi,
      intervalIntegral.integral_comp_add_right (fun t => v' t ^ 2) Real.pi,
      zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at h2_shift
  have hsum : ∫ t in (0 : ℝ)..(2 * Real.pi), v t ^ 2 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), v' t ^ 2 := by
    have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
    rw [← intervalIntegral.integral_add_adjacent_intervals
          ((by fun_prop : Continuous (fun t => v t ^ 2)).intervalIntegrable 0 Real.pi)
          ((by fun_prop : Continuous (fun t => v t ^ 2)).intervalIntegrable Real.pi (2 * Real.pi)),
        ← intervalIntegral.integral_add_adjacent_intervals
          ((by fun_prop : Continuous (fun t => v' t ^ 2)).intervalIntegrable 0 Real.pi)
          ((by fun_prop : Continuous (fun t => v' t ^ 2)).intervalIntegrable Real.pi (2 * Real.pi))]
    linarith
  have hper_u : Function.Periodic u (2 * Real.pi) := hper
  have hper_u2 : Function.Periodic (fun t => u t ^ 2) (2 * Real.pi) := fun t => by simp [hper t]
  have hper_u'2 : Function.Periodic (fun t => u' t ^ 2) (2 * Real.pi) := fun t => by simp [hu'_per t]
  have hmean_shift : ∫ t in (0 : ℝ)..(2 * Real.pi), u (t₀ + t) = 0 := by
    have h := intervalIntegral.integral_comp_add_left u t₀ (a := 0) (b := 2 * Real.pi)
    rw [add_zero] at h
    rw [h, hper_u.intervalIntegral_add_eq t₀ 0, zero_add, hmean]
  have hu2_shift : ∫ t in (0 : ℝ)..(2 * Real.pi), u (t₀ + t) ^ 2 =
      ∫ t in (0 : ℝ)..(2 * Real.pi), u t ^ 2 := by
    have h := intervalIntegral.integral_comp_add_left (fun t => u t ^ 2) t₀ (a := 0) (b := 2 * Real.pi)
    rw [add_zero] at h
    rw [h, hper_u2.intervalIntegral_add_eq t₀ 0, zero_add]
  have hu'2_shift : ∫ t in (0 : ℝ)..(2 * Real.pi), v' t ^ 2 =
      ∫ t in (0 : ℝ)..(2 * Real.pi), u' t ^ 2 := by
    have h := intervalIntegral.integral_comp_add_left (fun t => u' t ^ 2) t₀ (a := 0) (b := 2 * Real.pi)
    rw [add_zero] at h
    dsimp only [v']
    rw [h, hper_u'2.intervalIntegral_add_eq t₀ 0, zero_add]
  have hexp : ∫ t in (0 : ℝ)..(2 * Real.pi), v t ^ 2 =
      (∫ t in (0 : ℝ)..(2 * Real.pi), u t ^ 2) + 2 * Real.pi * c ^ 2 := by
    have hpt : (fun t => v t ^ 2) = fun t => (u (t₀ + t) ^ 2 - 2 * c * u (t₀ + t)) + c ^ 2 := by
      funext t; dsimp only [v]; ring
    have hc1 : Continuous (fun t => u (t₀ + t) ^ 2) := by fun_prop
    have hc2 : Continuous (fun t => 2 * c * u (t₀ + t)) := by fun_prop
    have hc12 : Continuous (fun t => u (t₀ + t) ^ 2 - 2 * c * u (t₀ + t)) := by fun_prop
    rw [hpt, intervalIntegral.integral_add (hc12.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        show (fun t => 2 * c * u (t₀ + t)) = fun t => (2 * c) * u (t₀ + t) by funext t; ring,
        intervalIntegral.integral_const_mul, hmean_shift, mul_zero, sub_zero, hu2_shift,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [hexp, hu'2_shift] at hsum
  nlinarith [Real.pi_pos, sq_nonneg c]

/-- **Sharp `S²` Transverse Complete-the-Square Inequality (`λ₁ = 2`):**
For `v ∈ C¹` with `v(0) = v(π) = 0` and `v² / sin` integrable on `[0, π]`,
`2 ∫_0^π v² sin φ ≤ ∫_0^π (v'² sin φ + v² / sin φ)`. -/
theorem poincare_s2_transverse {v v' : ℝ → ℝ}
    (hv : ∀ φ, HasDerivAt v (v' φ) φ) (hv'_cont : Continuous v')
    (h0 : v 0 = 0) (hpi : v Real.pi = 0)
    (hdiv_int : IntervalIntegrable (fun φ => v φ ^ 2 / Real.sin φ) volume 0 Real.pi) :
    2 * ∫ φ in (0 : ℝ)..Real.pi, v φ ^ 2 * Real.sin φ ≤
      ∫ φ in (0 : ℝ)..Real.pi, (v' φ ^ 2 * Real.sin φ + v φ ^ 2 / Real.sin φ) := by
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun φ => (hv φ).continuousAt
  have hstep : ∀ ε ∈ Ioo (0 : ℝ) (Real.pi / 4),
      -(v (Real.pi - ε) ^ 2 + v ε ^ 2) ≤
        ∫ φ in ε..(Real.pi - ε), (v' φ ^ 2 * Real.sin φ + v φ ^ 2 / Real.sin φ - 2 * v φ ^ 2 * Real.sin φ) := by
    intro ε hε
    have hε_le : ε ≤ Real.pi - ε := by linarith [hε.2, Real.pi_pos]
    let F : ℝ → ℝ := fun φ => v φ ^ 2 * Real.cos φ
    let F' : ℝ → ℝ := fun φ => 2 * v φ * v' φ * Real.cos φ - v φ ^ 2 * Real.sin φ
    have hF_deriv : ∀ φ ∈ uIcc ε (Real.pi - ε), HasDerivAt F (F' φ) φ := fun φ _ => by
      have hv2 : HasDerivAt (fun x => v x ^ 2) (2 * v φ * v' φ) φ := by
        have h := (hv φ).mul (hv φ)
        convert h using 1
        · funext x; simp [sq]
        · ring
      convert hv2.mul (Real.hasDerivAt_cos φ) using 1
      dsimp only [F']; ring
    have hF'_cont : Continuous F' := by dsimp only [F']; fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hF'_cont.intervalIntegrable _ _)
    have hnn : 0 ≤ ∫ φ in ε..(Real.pi - ε),
        ((v' φ ^ 2 * Real.sin φ + v φ ^ 2 / Real.sin φ - 2 * v φ ^ 2 * Real.sin φ) - F' φ) := by
      refine intervalIntegral.integral_nonneg hε_le fun φ hφ => ?_
      have hsp : 0 < Real.sin φ :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hε.1, hφ.1]) (by linarith [hε.1, hφ.2])
      have hs : Real.sin φ ≠ 0 := hsp.ne'
      have hid : (v' φ ^ 2 * Real.sin φ + v φ ^ 2 / Real.sin φ - 2 * v φ ^ 2 * Real.sin φ) - F' φ =
          (v' φ * Real.sin φ - v φ * Real.cos φ) ^ 2 / Real.sin φ := by
        dsimp only [F']
        have hcs := Real.sin_sq_add_cos_sq φ
        field_simp [hs]; nlinarith [hcs]
      rw [hid]; positivity
    have hint_main : IntervalIntegrable
        (fun φ => v' φ ^ 2 * Real.sin φ + v φ ^ 2 / Real.sin φ - 2 * v φ ^ 2 * Real.sin φ)
        volume ε (Real.pi - ε) := by
      have hsub : uIcc ε (Real.pi - ε) ⊆ uIcc 0 Real.pi :=
        uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨hε.1.le, by linarith [hε.2, Real.pi_pos]⟩))
          (mem_uIcc.mpr (Or.inl ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1]⟩))
      exact (((by fun_prop : Continuous (fun φ => v' φ ^ 2 * Real.sin φ)).intervalIntegrable _ _).add
        (hdiv_int.mono_set hsub)).sub
        ((by fun_prop : Continuous (fun φ => 2 * v φ ^ 2 * Real.sin φ)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_sub hint_main (hF'_cont.intervalIntegrable _ _), hftc] at hnn
    have hF_bd : -(v (Real.pi - ε) ^ 2 + v ε ^ 2) ≤ F (Real.pi - ε) - F ε := by
      dsimp only [F]
      have hc1 : -1 ≤ Real.cos (Real.pi - ε) := Real.neg_one_le_cos _
      have hc2 : Real.cos ε ≤ 1 := Real.cos_le_one _
      nlinarith [sq_nonneg (v (Real.pi - ε)), sq_nonneg (v ε)]
    linarith
  have hint_full : IntervalIntegrable
      (fun φ => v' φ ^ 2 * Real.sin φ + v φ ^ 2 / Real.sin φ - 2 * v φ ^ 2 * Real.sin φ)
      volume 0 Real.pi :=
    (((by fun_prop : Continuous (fun φ => v' φ ^ 2 * Real.sin φ)).intervalIntegrable _ _).add hdiv_int).sub
      ((by fun_prop : Continuous (fun φ => 2 * v φ ^ 2 * Real.sin φ)).intervalIntegrable _ _)
  have hlim_rhs := tendsto_intervalIntegral_symm hint_full
  have hlim_lhs : Tendsto (fun ε : ℝ => -(v (Real.pi - ε) ^ 2 + v ε ^ 2)) (𝓝[>] 0) (nhds 0) := by
    have hc : Continuous (fun ε : ℝ => -(v (Real.pi - ε) ^ 2 + v ε ^ 2)) := by fun_prop
    have h0' := hc.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [h0, hpi] using h0'
  have hge : (0 : ℝ) ≤ ∫ φ in (0 : ℝ)..Real.pi,
      (v' φ ^ 2 * Real.sin φ + v φ ^ 2 / Real.sin φ - 2 * v φ ^ 2 * Real.sin φ) :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 4 by positivity)] with ε hε
      exact hstep ε hε)
  rw [intervalIntegral.integral_sub
        (((by fun_prop : Continuous (fun φ => v' φ ^ 2 * Real.sin φ)).intervalIntegrable _ _).add hdiv_int)
        ((by fun_prop : Continuous (fun φ => 2 * v φ ^ 2 * Real.sin φ)).intervalIntegrable _ _),
      show (fun φ => 2 * v φ ^ 2 * Real.sin φ) = fun φ => 2 * (v φ ^ 2 * Real.sin φ) by funext φ; ring,
      intervalIntegral.integral_const_mul] at hge
  linarith

/-- **Sharp `S²` Radial Complete-the-Square Inequality (`λ₁ = 2`):**
For `u ∈ C¹` with `∫_0^π u(φ) sin φ dφ = 0`,
`2 ∫_0^π u² sin φ ≤ ∫_0^π u'² sin φ`. -/
theorem poincare_s2_radial {u u' : ℝ → ℝ}
    (hu : ∀ φ, HasDerivAt u (u' φ) φ) (hu'_cont : Continuous u')
    (hmean : ∫ φ in (0 : ℝ)..Real.pi, u φ * Real.sin φ = 0) :
    2 * ∫ φ in (0 : ℝ)..Real.pi, u φ ^ 2 * Real.sin φ ≤
      ∫ φ in (0 : ℝ)..Real.pi, u' φ ^ 2 * Real.sin φ := by
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun φ => (hu φ).continuousAt
  let W : ℝ → ℝ := fun φ => ∫ t in (0 : ℝ)..φ, u t * Real.sin t
  have hW_deriv : ∀ φ, HasDerivAt W (u φ * Real.sin φ) φ := fun φ =>
    intervalIntegral.integral_hasDerivAt_right
      ((hu_cont.mul Real.continuous_sin).intervalIntegrable 0 φ)
      ((hu_cont.mul Real.continuous_sin).stronglyMeasurableAtFilter volume (𝓝 φ))
      (hu_cont.mul Real.continuous_sin).continuousAt
  have hW_cont : Continuous W := continuous_iff_continuousAt.mpr fun φ => (hW_deriv φ).continuousAt
  have hW0 : W 0 = 0 := by simp [W]
  have hWpi : W Real.pi = 0 := hmean
  obtain ⟨φM, _, hφM⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr Real.pi_pos.le) hu_cont.abs.continuousOn
  set M : ℝ := |u φM|
  have hM : ∀ t ∈ Icc (0 : ℝ) Real.pi, |u t| ≤ M := fun t ht => hφM ht
  have hW_left : ∀ φ ∈ Icc (0 : ℝ) Real.pi, |W φ| ≤ M * (1 - Real.cos φ) := by
    intro φ hφ
    have hcos : ∫ t in (0 : ℝ)..φ, M * Real.sin t = M * (1 - Real.cos φ) := by
      rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero]
    rw [← hcos]
    calc |W φ| ≤ ∫ t in (0 : ℝ)..φ, |u t * Real.sin t| :=
          intervalIntegral.abs_integral_le_integral_abs hφ.1
      _ ≤ ∫ t in (0 : ℝ)..φ, M * Real.sin t :=
          intervalIntegral.integral_mono_on hφ.1
            ((hu_cont.mul Real.continuous_sin).abs.intervalIntegrable _ _)
            ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _)
            fun t ht => by
              rw [abs_mul, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨ht.1, ht.2.trans hφ.2⟩)]
              exact mul_le_mul_of_nonneg_right (hM t ⟨ht.1, ht.2.trans hφ.2⟩)
                (Real.sin_nonneg_of_mem_Icc ⟨ht.1, ht.2.trans hφ.2⟩)
  have hW_right : ∀ φ ∈ Icc (0 : ℝ) Real.pi, |W φ| ≤ M * (1 + Real.cos φ) := by
    intro φ hφ
    have hneg : W φ = -(∫ t in φ..Real.pi, u t * Real.sin t) := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hu_cont.mul Real.continuous_sin).intervalIntegrable (μ := volume) 0 φ)
        ((hu_cont.mul Real.continuous_sin).intervalIntegrable (μ := volume) φ Real.pi)
      simp only [Pi.mul_apply] at hadd; dsimp only [W]; linarith [hmean]
    have hcos : ∫ t in φ..Real.pi, M * Real.sin t = M * (1 + Real.cos φ) := by
      rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_pi]; ring
    rw [hneg, abs_neg, ← hcos]
    calc |∫ t in φ..Real.pi, u t * Real.sin t|
        ≤ ∫ t in φ..Real.pi, |u t * Real.sin t| :=
          intervalIntegral.abs_integral_le_integral_abs hφ.2
      _ ≤ ∫ t in φ..Real.pi, M * Real.sin t :=
          intervalIntegral.integral_mono_on hφ.2
            ((hu_cont.mul Real.continuous_sin).abs.intervalIntegrable _ _)
            ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _)
            fun t ht => by
              rw [abs_mul, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hφ.1.trans ht.1, ht.2⟩)]
              exact mul_le_mul_of_nonneg_right (hM t ⟨hφ.1.trans ht.1, ht.2⟩)
                (Real.sin_nonneg_of_mem_Icc ⟨hφ.1.trans ht.1, ht.2⟩)
  -- On [ε, π - ε], combine 0 ≤ ((1/2) u' sin + W)² / sin with Darboux (2 cos / sin²) W²
  have hstep : ∀ ε ∈ Ioo (0 : ℝ) (Real.pi / 4),
      -(2 * M ^ 2 * (1 - Real.cos ε)) ≤
        ∫ φ in ε..(Real.pi - ε),
          ((1 / 4 : ℝ) * u' φ ^ 2 * Real.sin φ + u' φ * W φ + (1 / 2 : ℝ) * u φ ^ 2 * Real.sin φ) := by
    intro ε hε
    have hε_le : ε ≤ Real.pi - ε := by linarith [hε.2, Real.pi_pos]
    let F : ℝ → ℝ := fun φ => (Real.cos φ / Real.sin φ ^ 2) * W φ ^ 2
    let F' : ℝ → ℝ := fun φ =>
      (-(Real.sin φ ^ 2 + 2 * Real.cos φ ^ 2) / Real.sin φ ^ 3) * W φ ^ 2 +
      2 * (Real.cos φ / Real.sin φ) * W φ * u φ
    have hsin_pos : ∀ φ ∈ uIcc ε (Real.pi - ε), 0 < Real.sin φ := fun φ hφ => by
      rw [uIcc_of_le hε_le] at hφ
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hε.1, hφ.1]) (by linarith [hε.1, hφ.2])
    have hF_deriv : ∀ φ ∈ uIcc ε (Real.pi - ε), HasDerivAt F (F' φ) φ := fun φ hφ => by
      have hs : Real.sin φ ≠ 0 := (hsin_pos φ hφ).ne'
      have hs2 : Real.sin φ ^ 2 ≠ 0 := pow_ne_zero 2 hs
      have h1 : HasDerivAt (fun x => Real.cos x / Real.sin x ^ 2)
          (-(Real.sin φ ^ 2 + 2 * Real.cos φ ^ 2) / Real.sin φ ^ 3) φ := by
        have hsin2 : HasDerivAt (fun x => Real.sin x ^ 2) (2 * Real.sin φ * Real.cos φ) φ := by
          have h := (Real.hasDerivAt_sin φ).mul (Real.hasDerivAt_sin φ)
          convert h using 1
          · funext x; simp [sq]
          · ring
        convert (Real.hasDerivAt_cos φ).div hsin2 hs2 using 1
        field_simp [hs]; ring
      have hW2 : HasDerivAt (fun x => W x ^ 2) (2 * W φ * (u φ * Real.sin φ)) φ := by
        have h := (hW_deriv φ).mul (hW_deriv φ)
        convert h using 1
        · funext x; simp [sq]
        · ring
      convert h1.mul hW2 using 1
      dsimp only [F']; field_simp [hs]
    have hF'_cont : ContinuousOn F' (uIcc ε (Real.pi - ε)) := by
      have hs_ne : ∀ φ ∈ uIcc ε (Real.pi - ε), Real.sin φ ≠ 0 := fun φ hφ => (hsin_pos φ hφ).ne'
      have h1 : ContinuousOn (fun φ => (-(Real.sin φ ^ 2 + 2 * Real.cos φ ^ 2) / Real.sin φ ^ 3) * W φ ^ 2)
          (uIcc ε (Real.pi - ε)) :=
        (((by fun_prop : Continuous (fun φ => -(Real.sin φ ^ 2 + 2 * Real.cos φ ^ 2))).continuousOn.div
          ((by fun_prop : Continuous (fun φ => Real.sin φ ^ 3)).continuousOn) (fun φ hφ => pow_ne_zero 3 (hs_ne φ hφ))).mul
          ((by fun_prop : Continuous (fun φ => W φ ^ 2)).continuousOn))
      have h2 : ContinuousOn (fun φ => 2 * (Real.cos φ / Real.sin φ) * W φ * u φ) (uIcc ε (Real.pi - ε)) :=
        ((continuousOn_const.mul (Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn hs_ne)).mul
          hW_cont.continuousOn).mul hu_cont.continuousOn
      exact h1.add h2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hF'_cont.intervalIntegrable)
    have hnn : 0 ≤ ∫ φ in ε..(Real.pi - ε),
        (((1 / 4 : ℝ) * u' φ ^ 2 * Real.sin φ + u' φ * W φ + (1 / 2 : ℝ) * u φ ^ 2 * Real.sin φ) - F' φ) := by
      refine intervalIntegral.integral_nonneg hε_le fun φ hφ => ?_
      have hsp : 0 < Real.sin φ := hsin_pos φ (uIcc_of_le hε_le ▸ hφ)
      have hs : Real.sin φ ≠ 0 := hsp.ne'
      have hid : ((1 / 4 : ℝ) * u' φ ^ 2 * Real.sin φ + u' φ * W φ + (1 / 2 : ℝ) * u φ ^ 2 * Real.sin φ) - F' φ =
          (((1 / 2 : ℝ) * u' φ * Real.sin φ + W φ) ^ 2 +
            (1 / 2 : ℝ) * (u φ * Real.sin φ - (2 * Real.cos φ / Real.sin φ) * W φ) ^ 2) / Real.sin φ := by
        dsimp only [F']
        have hcs := Real.sin_sq_add_cos_sq φ
        field_simp [hs]; nlinarith [hcs]
      rw [hid]; positivity
    have hc_main : Continuous (fun φ =>
        (1 / 4 : ℝ) * u' φ ^ 2 * Real.sin φ + u' φ * W φ + (1 / 2 : ℝ) * u φ ^ 2 * Real.sin φ) := by fun_prop
    rw [intervalIntegral.integral_sub (hc_main.intervalIntegrable _ _) hF'_cont.intervalIntegrable, hftc] at hnn
    -- Endpoint bound: |F ε| ≤ M² (1 - cos ε), |F (π - ε)| ≤ M² (1 - cos ε)
    have hcos_pos : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith [hε.1, Real.pi_pos], by linarith [hε.2, Real.pi_pos]⟩
    have h1pc : 1 ≤ 1 + Real.cos ε := by linarith
    have h1mc_nn : 0 ≤ 1 - Real.cos ε := by linarith [Real.cos_le_one ε]
    have hsin_sq_eq : Real.sin ε ^ 2 = (1 - Real.cos ε) * (1 + Real.cos ε) := by
      nlinarith [Real.sin_sq_add_cos_sq ε]
    have hsin_posε : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε.1 (by linarith [hε.2, Real.pi_pos])
    have h1mc_pos : 0 < 1 - Real.cos ε := by
      have hsq := sq_pos_of_pos hsin_posε
      rw [hsin_sq_eq] at hsq
      nlinarith [hcos_pos]
    have hWε : W ε ^ 2 ≤ M ^ 2 * (1 - Real.cos ε) ^ 2 := by
      have h := hW_left ε ⟨hε.1.le, by linarith [hε.2, Real.pi_pos]⟩
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs, mul_pow] at hsq; exact hsq
    have hWpiε : W (Real.pi - ε) ^ 2 ≤ M ^ 2 * (1 - Real.cos ε) ^ 2 := by
      have h := hW_right (Real.pi - ε) ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1]⟩
      rw [Real.cos_pi_sub] at h
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs, mul_pow] at hsq; exact hsq
    have hFε : |F ε| ≤ M ^ 2 * (1 - Real.cos ε) := by
      dsimp only [F]
      rw [abs_mul, abs_div, abs_of_pos hcos_pos, abs_of_pos (sq_pos_of_pos hsin_posε), abs_of_nonneg (sq_nonneg _)]
      calc Real.cos ε / Real.sin ε ^ 2 * W ε ^ 2
          ≤ (1 / Real.sin ε ^ 2) * (M ^ 2 * (1 - Real.cos ε) ^ 2) :=
            mul_le_mul (div_le_div_of_nonneg_right (Real.cos_le_one ε) (sq_nonneg _)) hWε (sq_nonneg _) (by positivity)
        _ = M ^ 2 * (1 - Real.cos ε) * (1 / (1 + Real.cos ε)) := by
            rw [hsin_sq_eq]; field_simp [h1mc_pos.ne', (by linarith : (0 : ℝ) < 1 + Real.cos ε).ne']
        _ ≤ M ^ 2 * (1 - Real.cos ε) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_one (by linarith)]; linarith
        _ = M ^ 2 * (1 - Real.cos ε) := mul_one _
    have hFpi : |F (Real.pi - ε)| ≤ M ^ 2 * (1 - Real.cos ε) := by
      dsimp only [F]
      rw [Real.cos_pi_sub, Real.sin_pi_sub, abs_mul, abs_div, abs_neg, abs_of_pos hcos_pos,
        abs_of_pos (sq_pos_of_pos hsin_posε), abs_of_nonneg (sq_nonneg _)]
      calc Real.cos ε / Real.sin ε ^ 2 * W (Real.pi - ε) ^ 2
          ≤ (1 / Real.sin ε ^ 2) * (M ^ 2 * (1 - Real.cos ε) ^ 2) :=
            mul_le_mul (div_le_div_of_nonneg_right (Real.cos_le_one ε) (sq_nonneg _)) hWpiε (sq_nonneg _) (by positivity)
        _ = M ^ 2 * (1 - Real.cos ε) * (1 / (1 + Real.cos ε)) := by
            rw [hsin_sq_eq]; field_simp [h1mc_pos.ne', (by linarith : (0 : ℝ) < 1 + Real.cos ε).ne']
        _ ≤ M ^ 2 * (1 - Real.cos ε) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_one (by linarith)]; linarith
        _ = M ^ 2 * (1 - Real.cos ε) := mul_one _
    have hdiff : -(2 * M ^ 2 * (1 - Real.cos ε)) ≤ F (Real.pi - ε) - F ε := by
      have h1 := neg_abs_le (F (Real.pi - ε))
      have h2 := le_abs_self (F ε)
      linarith
    linarith
  have hc_full : Continuous (fun φ =>
      (1 / 4 : ℝ) * u' φ ^ 2 * Real.sin φ + u' φ * W φ + (1 / 2 : ℝ) * u φ ^ 2 * Real.sin φ) := by fun_prop
  have hlim_rhs := tendsto_intervalIntegral_symm (hc_full.intervalIntegrable 0 Real.pi)
  have hlim_lhs : Tendsto (fun ε : ℝ => -(2 * M ^ 2 * (1 - Real.cos ε))) (𝓝[>] 0) (nhds 0) := by
    have h : Continuous (fun ε : ℝ => -(2 * M ^ 2 * (1 - Real.cos ε))) := by fun_prop
    have h0' := h.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [Real.cos_zero] using h0'
  have hge : (0 : ℝ) ≤ ∫ φ in (0 : ℝ)..Real.pi,
      ((1 / 4 : ℝ) * u' φ ^ 2 * Real.sin φ + u' φ * W φ + (1 / 2 : ℝ) * u φ ^ 2 * Real.sin φ) :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 4 by positivity)] with ε hε
      exact hstep ε hε)
  have hibp : ∫ φ in (0 : ℝ)..Real.pi, u' φ * W φ = -(∫ φ in (0 : ℝ)..Real.pi, u φ ^ 2 * Real.sin φ) := by
    have hderiv : ∀ φ ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x => u x * W x) (u' φ * W φ + u φ ^ 2 * Real.sin φ) φ := fun φ _ => by
      convert (hu φ).mul (hW_deriv φ) using 1; ring
    have hcont : Continuous (fun φ => u' φ * W φ + u φ ^ 2 * Real.sin φ) := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
    rw [hW0, hWpi, mul_zero, mul_zero, sub_self,
      intervalIntegral.integral_add ((by fun_prop : Continuous (fun φ => u' φ * W φ)).intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun φ => u φ ^ 2 * Real.sin φ)).intervalIntegrable _ _)] at hftc
    linarith
  have h1 : IntervalIntegrable (fun φ => (1 / 4 : ℝ) * u' φ ^ 2 * Real.sin φ) volume 0 Real.pi :=
    (by fun_prop : Continuous (fun φ => (1 / 4 : ℝ) * u' φ ^ 2 * Real.sin φ)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun φ => u' φ * W φ) volume 0 Real.pi :=
    (by fun_prop : Continuous (fun φ => u' φ * W φ)).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun φ => (1 / 2 : ℝ) * u φ ^ 2 * Real.sin φ) volume 0 Real.pi :=
    (by fun_prop : Continuous (fun φ => (1 / 2 : ℝ) * u φ ^ 2 * Real.sin φ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2, hibp,
      show (fun φ => (1 / 4 : ℝ) * u' φ ^ 2 * Real.sin φ) = fun φ => (1 / 4 : ℝ) * (u' φ ^ 2 * Real.sin φ) by funext φ; ring,
      show (fun φ => (1 / 2 : ℝ) * u φ ^ 2 * Real.sin φ) = fun φ => (1 / 2 : ℝ) * (u φ ^ 2 * Real.sin φ) by funext φ; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hge
  linarith

/-- **Sharp All-$r$ `S³` Transverse Complete-the-Square Inequality (`λ₁ ≥ 3`, ZERO division by `sin`!):**
For ALL `r : ℝ` and ALL `v ∈ C¹([0, π])`:
`3 ∫_0^π v² e^{r cos θ} sin² θ ≤ ∫_0^π (v'² sin² θ + 2 v²) e^{r cos θ}`! -/
theorem poincare_s3_transverse (r : ℝ) {v v' : ℝ → ℝ}
    (hv : ∀ θ, HasDerivAt v (v' θ) θ) (hv'_cont : Continuous v') :
    3 * ∫ θ in (0 : ℝ)..Real.pi, v θ ^ 2 * (Real.exp (r * Real.cos θ) * Real.sin θ ^ 2) ≤
      ∫ θ in (0 : ℝ)..Real.pi, (v' θ ^ 2 * Real.sin θ ^ 2 + 2 * v θ ^ 2) * Real.exp (r * Real.cos θ) := by
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun θ => (hv θ).continuousAt
  let F : ℝ → ℝ := fun θ =>
    (Real.cos θ * Real.sin θ + (r / 5) * Real.sin θ ^ 3) * Real.exp (r * Real.cos θ) * v θ ^ 2
  let F' : ℝ → ℝ := fun θ =>
    (((Real.cos θ ^ 2 - Real.sin θ ^ 2 + (3 * r / 5) * Real.sin θ ^ 2 * Real.cos θ) -
      r * Real.sin θ * (Real.cos θ * Real.sin θ + (r / 5) * Real.sin θ ^ 3)) * v θ ^ 2 +
      2 * (Real.cos θ * Real.sin θ + (r / 5) * Real.sin θ ^ 3) * v θ * v' θ) *
      Real.exp (r * Real.cos θ)
  have hF_deriv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt F (F' θ) θ := fun θ _ => by
    have h1 : HasDerivAt (fun x => Real.cos x * Real.sin x + (r / 5) * Real.sin x ^ 3)
        (Real.cos θ ^ 2 - Real.sin θ ^ 2 + (3 * r / 5) * Real.sin θ ^ 2 * Real.cos θ) θ := by
      have ha := (Real.hasDerivAt_cos θ).mul (Real.hasDerivAt_sin θ)
      have hsin3 : HasDerivAt (fun x => Real.sin x ^ 3) (3 * Real.sin θ ^ 2 * Real.cos θ) θ := by
        convert (Real.hasDerivAt_sin θ).pow 3 using 1
      have hb := hsin3.const_mul (r / 5)
      convert ha.add hb using 1; ring
    have h2 : HasDerivAt (fun x => Real.exp (r * Real.cos x))
        ((-r * Real.sin θ) * Real.exp (r * Real.cos θ)) θ := by
      have he := ((Real.hasDerivAt_cos θ).const_mul r).exp
      convert he using 1; ring
    have h3 : HasDerivAt (fun x => v x ^ 2) (2 * v θ * v' θ) θ := by
      have h := (hv θ).mul (hv θ)
      convert h using 1
      · funext x; simp [sq]
      · ring
    convert (h1.mul h2).mul h3 using 1
    dsimp only [F', Pi.mul_apply]; ring
  have hF'_cont : Continuous F' := by dsimp only [F']; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hF'_cont.intervalIntegrable _ _)
  have hF0 : F 0 = 0 := by simp [F]
  have hFpi : F Real.pi = 0 := by simp [F]
  rw [hFpi, hF0, sub_self] at hftc
  have hnn : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi,
      (((v' θ ^ 2 * Real.sin θ ^ 2 + 2 * v θ ^ 2) * Real.exp (r * Real.cos θ) -
        3 * (v θ ^ 2 * (Real.exp (r * Real.cos θ) * Real.sin θ ^ 2))) - F' θ) := by
    refine intervalIntegral.integral_nonneg Real.pi_pos.le fun θ _ => ?_
    have hid : ((v' θ ^ 2 * Real.sin θ ^ 2 + 2 * v θ ^ 2) * Real.exp (r * Real.cos θ) -
        3 * (v θ ^ 2 * (Real.exp (r * Real.cos θ) * Real.sin θ ^ 2))) - F' θ =
        ((v' θ * Real.sin θ - (Real.cos θ + (r / 5) * Real.sin θ ^ 2) * v θ) ^ 2 +
          (4 / 25 : ℝ) * r ^ 2 * Real.sin θ ^ 4 * v θ ^ 2) * Real.exp (r * Real.cos θ) := by
      dsimp only [F']
      have hcs := Real.sin_sq_add_cos_sq θ
      linear_combination -(2 * v θ ^ 2 * Real.exp (r * Real.cos θ)) * hcs
    rw [hid]; positivity
  have hcA : Continuous (fun θ => (v' θ ^ 2 * Real.sin θ ^ 2 + 2 * v θ ^ 2) * Real.exp (r * Real.cos θ)) := by fun_prop
  have hcB : Continuous (fun θ => 3 * (v θ ^ 2 * (Real.exp (r * Real.cos θ) * Real.sin θ ^ 2))) := by fun_prop
  have hcAB : Continuous (fun θ => (v' θ ^ 2 * Real.sin θ ^ 2 + 2 * v θ ^ 2) * Real.exp (r * Real.cos θ) -
      3 * (v θ ^ 2 * (Real.exp (r * Real.cos θ) * Real.sin θ ^ 2))) := by fun_prop
  rw [intervalIntegral.integral_sub (hcAB.intervalIntegrable _ _) (hF'_cont.intervalIntegrable _ _),
      hftc, sub_zero, intervalIntegral.integral_sub (hcA.intervalIntegrable _ _) (hcB.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at hnn
  linarith

/-- **Sharp All-$r$ `S³` Radial Complete-the-Square Inequality (`λ₁(μ_r) ≥ 3`):**
For ALL `r : ℝ` and ALL `u ∈ C¹([0, π])` with `∫_0^π u(θ) e^{r cos θ} sin² θ dθ = 0`:
`3 ∫_0^π u² e^{r cos θ} sin² θ ≤ ∫_0^π u'² e^{r cos θ} sin² θ`! -/
theorem poincare_s3_radial (r : ℝ) {u u' : ℝ → ℝ}
    (hu : ∀ θ, HasDerivAt u (u' θ) θ) (hu'_cont : Continuous u')
    (hmean : ∫ θ in (0 : ℝ)..Real.pi, u θ * (Real.exp (r * Real.cos θ) * Real.sin θ ^ 2) = 0) :
    3 * ∫ θ in (0 : ℝ)..Real.pi, u θ ^ 2 * (Real.exp (r * Real.cos θ) * Real.sin θ ^ 2) ≤
      ∫ θ in (0 : ℝ)..Real.pi, u' θ ^ 2 * (Real.exp (r * Real.cos θ) * Real.sin θ ^ 2) := by
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun θ => (hu θ).continuousAt
  let w : ℝ → ℝ := fun θ => Real.exp (r * Real.cos θ) * Real.sin θ ^ 2
  have hw_cont : Continuous w := ((continuous_const.mul Real.continuous_cos).rexp).mul (Real.continuous_sin.pow 2)
  let W : ℝ → ℝ := fun θ => ∫ t in (0 : ℝ)..θ, u t * w t
  have hW_deriv : ∀ θ, HasDerivAt W (u θ * w θ) θ := fun θ =>
    intervalIntegral.integral_hasDerivAt_right
      ((hu_cont.mul hw_cont).intervalIntegrable 0 θ)
      ((hu_cont.mul hw_cont).stronglyMeasurableAtFilter volume (𝓝 θ))
      (hu_cont.mul hw_cont).continuousAt
  have hW_cont : Continuous W := continuous_iff_continuousAt.mpr fun θ => (hW_deriv θ).continuousAt
  have hW0 : W 0 = 0 := by simp [W]
  have hWpi : W Real.pi = 0 := hmean
  obtain ⟨θM, _, hθM⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr Real.pi_pos.le) hu_cont.abs.continuousOn
  set M : ℝ := |u θM|
  have hM : ∀ t ∈ Icc (0 : ℝ) Real.pi, |u t| ≤ M := fun t ht => hθM ht
  set E : ℝ := Real.exp |r|
  have hE_pos : 0 < E := Real.exp_pos |r|
  have hexp_le : ∀ t : ℝ, Real.exp (r * Real.cos t) ≤ E := fun t => by
    apply Real.exp_le_exp.mpr
    calc r * Real.cos t ≤ |r * Real.cos t| := le_abs_self _
      _ = |r| * |Real.cos t| := abs_mul r _
      _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg r)
      _ = |r| := mul_one _
  have hW_left : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), |W θ| ≤ M * E * Real.sin θ * (1 - Real.cos θ) := by
    intro θ hθ
    have hsin_mono : ∀ t ∈ Icc (0 : ℝ) θ, Real.sin t ≤ Real.sin θ := fun t ht =>
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1, Real.pi_pos]) hθ.2 ht.2
    have hcos : ∫ t in (0 : ℝ)..θ, (M * E * Real.sin θ) * Real.sin t = M * E * Real.sin θ * (1 - Real.cos θ) := by
      rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero]
    rw [← hcos]
    calc |W θ| ≤ ∫ t in (0 : ℝ)..θ, |u t * w t| := intervalIntegral.abs_integral_le_integral_abs hθ.1
      _ ≤ ∫ t in (0 : ℝ)..θ, (M * E * Real.sin θ) * Real.sin t :=
          intervalIntegral.integral_mono_on hθ.1
            ((hu_cont.mul hw_cont).abs.intervalIntegrable _ _)
            ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _)
            fun t ht => by
              have hst_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc ⟨ht.1, by linarith [ht.2, hθ.2, Real.pi_pos]⟩
              have hw_nn : 0 ≤ w t := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
              rw [abs_mul, abs_of_nonneg hw_nn]
              calc |u t| * (Real.exp (r * Real.cos t) * Real.sin t ^ 2)
                  ≤ M * (E * (Real.sin θ * Real.sin t)) := by
                    refine mul_le_mul (hM t ⟨ht.1, by linarith [ht.2, hθ.2, Real.pi_pos]⟩) ?_ hw_nn (abs_nonneg _)
                    refine mul_le_mul (hexp_le t) ?_ (sq_nonneg _) hE_pos.le
                    rw [sq]; exact mul_le_mul_of_nonneg_right (hsin_mono t ht) hst_nn
                _ = (M * E * Real.sin θ) * Real.sin t := by ring
  have hW_right : ∀ θ ∈ Icc (Real.pi / 2) Real.pi, |W θ| ≤ M * E * Real.sin θ * (1 + Real.cos θ) := by
    intro θ hθ
    have hneg : W θ = -(∫ t in θ..Real.pi, u t * w t) := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hu_cont.mul hw_cont).intervalIntegrable (μ := volume) 0 θ)
        ((hu_cont.mul hw_cont).intervalIntegrable (μ := volume) θ Real.pi)
      simp only [Pi.mul_apply] at hadd; dsimp only [W]; linarith [hmean]
    have hsin_anti : ∀ t ∈ Icc θ Real.pi, Real.sin t ≤ Real.sin θ := fun t ht => by
      rw [← Real.sin_pi_sub t, ← Real.sin_pi_sub θ]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.2, Real.pi_pos])
        (by linarith [hθ.1]) (by linarith [ht.1])
    have hcos : ∫ t in θ..Real.pi, (M * E * Real.sin θ) * Real.sin t = M * E * Real.sin θ * (1 + Real.cos θ) := by
      rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_pi]; ring
    rw [hneg, abs_neg, ← hcos]
    calc |∫ t in θ..Real.pi, u t * w t| ≤ ∫ t in θ..Real.pi, |u t * w t| :=
          intervalIntegral.abs_integral_le_integral_abs hθ.2
      _ ≤ ∫ t in θ..Real.pi, (M * E * Real.sin θ) * Real.sin t :=
          intervalIntegral.integral_mono_on hθ.2
            ((hu_cont.mul hw_cont).abs.intervalIntegrable _ _)
            ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _)
            fun t ht => by
              have hst_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc ⟨by linarith [hθ.1, ht.1, Real.pi_pos], ht.2⟩
              have hw_nn : 0 ≤ w t := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
              rw [abs_mul, abs_of_nonneg hw_nn]
              calc |u t| * (Real.exp (r * Real.cos t) * Real.sin t ^ 2)
                  ≤ M * (E * (Real.sin θ * Real.sin t)) := by
                    refine mul_le_mul (hM t ⟨by linarith [hθ.1, ht.1, Real.pi_pos], ht.2⟩) ?_ hw_nn (abs_nonneg _)
                    refine mul_le_mul (hexp_le t) ?_ (sq_nonneg _) hE_pos.le
                    rw [sq]; exact mul_le_mul_of_nonneg_right (hsin_anti t ht) hst_nn
                _ = (M * E * Real.sin θ) * Real.sin t := by ring
  -- On [ε, π - ε], combine 0 ≤ ((1/3) u' w + W)² / w with Darboux (1/3) q (W² / w)
  let B : ℝ := (2 / 3 : ℝ) * (3 + (3 / 5 : ℝ) * |r|) * E ^ 3 * M ^ 2
  have hstep : ∀ ε ∈ Ioo (0 : ℝ) (Real.pi / 4),
      -(B * (1 - Real.cos ε)) ≤
        ∫ θ in ε..(Real.pi - ε),
          ((1 / 9 : ℝ) * u' θ ^ 2 * w θ + (2 / 3 : ℝ) * u' θ * W θ + (1 / 3 : ℝ) * u θ ^ 2 * w θ) := by
    intro ε hε
    have hε_le : ε ≤ Real.pi - ε := by linarith [hε.2, Real.pi_pos]
    let q : ℝ → ℝ := fun θ => 3 * Real.cos θ / Real.sin θ - (3 / 5 : ℝ) * r * Real.sin θ
    let F : ℝ → ℝ := fun θ => (1 / 3 : ℝ) * q θ * (W θ ^ 2 / w θ)
    let F' : ℝ → ℝ := fun θ =>
      (1 / 3 : ℝ) * ((-(3 + (6 / 25 : ℝ) * r ^ 2 * Real.sin θ ^ 2) - q θ ^ 2) * (W θ ^ 2 / w θ) +
        2 * q θ * u θ * W θ)
    have hsin_pos : ∀ θ ∈ uIcc ε (Real.pi - ε), 0 < Real.sin θ := fun θ hθ => by
      rw [uIcc_of_le hε_le] at hθ
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hε.1, hθ.1]) (by linarith [hε.1, hθ.2])
    have hw_pos : ∀ θ ∈ uIcc ε (Real.pi - ε), 0 < w θ := fun θ hθ =>
      mul_pos (Real.exp_pos _) (sq_pos_of_pos (hsin_pos θ hθ))
    have hF_deriv : ∀ θ ∈ uIcc ε (Real.pi - ε), HasDerivAt F (F' θ) θ := fun θ hθ => by
      have hs : Real.sin θ ≠ 0 := (hsin_pos θ hθ).ne'
      have hwp : w θ ≠ 0 := (hw_pos θ hθ).ne'
      have hexp_ne : Real.exp (r * Real.cos θ) ≠ 0 := (Real.exp_pos _).ne'
      have hq_d : HasDerivAt q (-(3 / Real.sin θ ^ 2) - (3 / 5 : ℝ) * r * Real.cos θ) θ := by
        have h1 : HasDerivAt (fun x => 3 * Real.cos x / Real.sin x) (-(3 / Real.sin θ ^ 2)) θ := by
          convert ((Real.hasDerivAt_cos θ).const_mul 3).div (Real.hasDerivAt_sin θ) hs using 1
          have hcs := Real.sin_sq_add_cos_sq θ
          field_simp [hs]; linarith
        have h2 : HasDerivAt (fun x => (3 / 5 : ℝ) * r * Real.sin x) ((3 / 5 : ℝ) * r * Real.cos θ) θ :=
          (Real.hasDerivAt_sin θ).const_mul _
        exact h1.sub h2
      have hw_d : HasDerivAt w
          ((-r * Real.sin θ * Real.sin θ ^ 2 + 2 * Real.sin θ * Real.cos θ) * Real.exp (r * Real.cos θ)) θ := by
        have he : HasDerivAt (fun x => Real.exp (r * Real.cos x)) ((-r * Real.sin θ) * Real.exp (r * Real.cos θ)) θ := by
          convert ((Real.hasDerivAt_cos θ).const_mul r).exp using 1; ring
        have hs2 : HasDerivAt (fun x => Real.sin x ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
          have h := (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)
          convert h using 1
          · funext x; simp [sq]
          · ring
        convert he.mul hs2 using 1; ring
      have hW2_d : HasDerivAt (fun x => W x ^ 2) (2 * W θ * (u θ * w θ)) θ := by
        have h := (hW_deriv θ).mul (hW_deriv θ)
        convert h using 1
        · funext x; simp [sq]
        · ring
      have hdiv_d := hW2_d.div hw_d hwp
      have hprod_d := (hq_d.const_mul (1 / 3 : ℝ)).mul hdiv_d
      convert hprod_d using 1
      dsimp only [F', q, w, Pi.div_apply]
      have hcs := Real.sin_sq_add_cos_sq θ
      have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [hcs]
      field_simp [hs, hexp_ne]
      ring_nf; rw [hcos2]; ring
    have hF'_cont : ContinuousOn F' (uIcc ε (Real.pi - ε)) := by
      have hs_ne : ∀ θ ∈ uIcc ε (Real.pi - ε), Real.sin θ ≠ 0 := fun θ hθ => (hsin_pos θ hθ).ne'
      have hw_ne : ∀ θ ∈ uIcc ε (Real.pi - ε), w θ ≠ 0 := fun θ hθ => (hw_pos θ hθ).ne'
      have hq_cont : ContinuousOn q (uIcc ε (Real.pi - ε)) :=
        ((continuousOn_const.mul Real.continuous_cos.continuousOn).div Real.continuous_sin.continuousOn hs_ne).sub
          (continuousOn_const.mul Real.continuous_sin.continuousOn)
      have h1 : ContinuousOn (fun θ => (-(3 + (6 / 25 : ℝ) * r ^ 2 * Real.sin θ ^ 2) - q θ ^ 2) * (W θ ^ 2 / w θ))
          (uIcc ε (Real.pi - ε)) :=
        (((by fun_prop : Continuous (fun θ => -(3 + (6 / 25 : ℝ) * r ^ 2 * Real.sin θ ^ 2))).continuousOn.sub
          (hq_cont.pow 2)).mul (((by fun_prop : Continuous (fun θ => W θ ^ 2)).continuousOn).div hw_cont.continuousOn hw_ne))
      have h2 : ContinuousOn (fun θ => 2 * q θ * u θ * W θ) (uIcc ε (Real.pi - ε)) :=
        ((continuousOn_const.mul hq_cont).mul hu_cont.continuousOn).mul hW_cont.continuousOn
      exact continuousOn_const.mul (h1.add h2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF'_cont.intervalIntegrable
    have hnn : 0 ≤ ∫ θ in ε..(Real.pi - ε),
        (((1 / 9 : ℝ) * u' θ ^ 2 * w θ + (2 / 3 : ℝ) * u' θ * W θ + (1 / 3 : ℝ) * u θ ^ 2 * w θ) - F' θ) := by
      refine intervalIntegral.integral_nonneg hε_le fun θ hθ => ?_
      have hwp : 0 < w θ := hw_pos θ (uIcc_of_le hε_le ▸ hθ)
      have hwn : w θ ≠ 0 := hwp.ne'
      have hid : ((1 / 9 : ℝ) * u' θ ^ 2 * w θ + (2 / 3 : ℝ) * u' θ * W θ + (1 / 3 : ℝ) * u θ ^ 2 * w θ) - F' θ =
          (((1 / 3 : ℝ) * u' θ * w θ + W θ) ^ 2 +
            (1 / 3 : ℝ) * (u θ * w θ - q θ * W θ) ^ 2 +
            (2 / 25 : ℝ) * r ^ 2 * Real.sin θ ^ 2 * W θ ^ 2) / w θ := by
        dsimp only [F']
        field_simp [hwn]; ring
      rw [hid]; positivity
    have hc_main : Continuous (fun θ =>
        (1 / 9 : ℝ) * u' θ ^ 2 * w θ + (2 / 3 : ℝ) * u' θ * W θ + (1 / 3 : ℝ) * u θ ^ 2 * w θ) := by fun_prop
    rw [intervalIntegral.integral_sub (hc_main.intervalIntegrable _ _) hF'_cont.intervalIntegrable, hftc] at hnn
    have hsin_posε : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε.1 (by linarith [hε.2, Real.pi_pos])
    have hcos_pos : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith [hε.1, Real.pi_pos], by linarith [hε.2, Real.pi_pos]⟩
    have h1mc_pos : 0 < 1 - Real.cos ε := by
      have hcs := Real.sin_sq_add_cos_sq ε
      have : Real.cos ε < 1 := by nlinarith [sq_pos_of_pos hsin_posε, Real.cos_le_one ε]
      linarith
    have hsin_sq_eq : Real.sin ε ^ 2 = (1 - Real.cos ε) * (1 + Real.cos ε) := by
      nlinarith [Real.sin_sq_add_cos_sq ε]
    have hexp_inv : ∀ θ : ℝ, (Real.exp (r * Real.cos θ))⁻¹ ≤ E := fun θ => by
      rw [← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      calc -(r * Real.cos θ) ≤ |r * Real.cos θ| := neg_le_abs _
        _ = |r| * |Real.cos θ| := abs_mul r _
        _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg r)
        _ = |r| := mul_one _
    have hq_sharp : ∀ θ : ℝ, Real.sin θ = Real.sin ε →
        |q θ| * Real.sin ε ≤ 3 + (3 / 5 : ℝ) * |r| := fun θ hst => by
      dsimp only [q]
      rw [hst]
      calc |3 * Real.cos θ / Real.sin ε - (3 / 5 : ℝ) * r * Real.sin ε| * Real.sin ε
          ≤ (|3 * Real.cos θ / Real.sin ε| + |(3 / 5 : ℝ) * r * Real.sin ε|) * Real.sin ε :=
            mul_le_mul_of_nonneg_right (abs_sub _ _) hsin_posε.le
        _ = 3 * |Real.cos θ| + (3 / 5 : ℝ) * |r| * Real.sin ε ^ 2 := by
            rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hsin_posε,
              abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]
            field_simp [hsin_posε.ne']
        _ ≤ 3 * 1 + (3 / 5 : ℝ) * |r| * 1 := by
            have h1 := Real.abs_cos_le_one θ
            have h2 : Real.sin ε ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq ε, sq_nonneg (Real.cos ε)]
            nlinarith [abs_nonneg r]
        _ = 3 + (3 / 5 : ℝ) * |r| := by ring
    have hF_bound_gen : ∀ θ : ℝ, Real.sin θ = Real.sin ε →
        |W θ| ≤ M * E * Real.sin ε * (1 - Real.cos ε) →
        |F θ| ≤ (1 / 3 : ℝ) * (3 + (3 / 5 : ℝ) * |r|) * E ^ 3 * M ^ 2 * (1 - Real.cos ε) := by
      intro θ hst hWbd
      dsimp only [F, w]
      rw [hst, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), abs_div,
        abs_of_nonneg (sq_nonneg (W θ)), abs_of_pos (mul_pos (Real.exp_pos _) (sq_pos_of_pos hsin_posε))]
      have hW2 : W θ ^ 2 ≤ (M * E * Real.sin ε * (1 - Real.cos ε)) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hWbd 2
        rwa [sq_abs] at this
      have hdiv_le : |q θ| * (W θ ^ 2 / (Real.exp (r * Real.cos θ) * Real.sin ε ^ 2)) ≤
          (|q θ| * Real.sin ε) * E * M ^ 2 * E ^ 2 * (1 - Real.cos ε) := by
        have hstep1 : W θ ^ 2 / (Real.exp (r * Real.cos θ) * Real.sin ε ^ 2) ≤
            E * (M ^ 2 * E ^ 2 * (1 - Real.cos ε) ^ 2) := by
          rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
          have h1 : W θ ^ 2 * (Real.exp (r * Real.cos θ))⁻¹ ≤
              (M * E * Real.sin ε * (1 - Real.cos ε)) ^ 2 * E :=
            mul_le_mul hW2 (hexp_inv θ) (inv_nonneg.mpr (Real.exp_pos _).le) (by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (sq_nonneg (Real.sin ε)))
          calc W θ ^ 2 * (Real.exp (r * Real.cos θ))⁻¹ * (Real.sin ε ^ 2)⁻¹
              ≤ (M * E * Real.sin ε * (1 - Real.cos ε)) ^ 2 * E * (Real.sin ε ^ 2)⁻¹ := h2
            _ = E * (M ^ 2 * E ^ 2 * (1 - Real.cos ε) ^ 2) := by field_simp [hsin_posε.ne']
        have hrat : 1 - Real.cos ε ≤ Real.sin ε := by
          have hsq : (1 - Real.cos ε) ^ 2 ≤ Real.sin ε ^ 2 := by
            rw [hsin_sq_eq]; nlinarith [hcos_pos, h1mc_pos]
          nlinarith [sq_nonneg (1 - Real.cos ε - Real.sin ε), h1mc_pos, hsin_posε]
        calc |q θ| * (W θ ^ 2 / (Real.exp (r * Real.cos θ) * Real.sin ε ^ 2))
            ≤ |q θ| * (E * (M ^ 2 * E ^ 2 * (1 - Real.cos ε) ^ 2)) :=
              mul_le_mul_of_nonneg_left hstep1 (abs_nonneg _)
          _ = |q θ| * (1 - Real.cos ε) * (E * M ^ 2 * E ^ 2 * (1 - Real.cos ε)) := by ring
          _ ≤ |q θ| * Real.sin ε * (E * M ^ 2 * E ^ 2 * (1 - Real.cos ε)) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (abs_nonneg _)) (by positivity)
          _ = (|q θ| * Real.sin ε) * E * M ^ 2 * E ^ 2 * (1 - Real.cos ε) := by ring
      calc (1 / 3 : ℝ) * |q θ| * (W θ ^ 2 / (Real.exp (r * Real.cos θ) * Real.sin ε ^ 2))
          = (1 / 3 : ℝ) * (|q θ| * (W θ ^ 2 / (Real.exp (r * Real.cos θ) * Real.sin ε ^ 2))) := by ring
        _ ≤ (1 / 3 : ℝ) * ((|q θ| * Real.sin ε) * E * M ^ 2 * E ^ 2 * (1 - Real.cos ε)) :=
            mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
        _ ≤ (1 / 3 : ℝ) * ((3 + (3 / 5 : ℝ) * |r|) * E * M ^ 2 * E ^ 2 * (1 - Real.cos ε)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have hq1 := hq_sharp θ hst
            have hnn_f : 0 ≤ E * M ^ 2 * E ^ 2 * (1 - Real.cos ε) := by positivity
            have := mul_le_mul_of_nonneg_right hq1 hnn_f
            linarith
        _ = (1 / 3 : ℝ) * (3 + (3 / 5 : ℝ) * |r|) * E ^ 3 * M ^ 2 * (1 - Real.cos ε) := by ring
    have hFε := hF_bound_gen ε rfl (hW_left ε ⟨hε.1.le, by linarith [hε.2, Real.pi_pos]⟩)
    have hFpi := hF_bound_gen (Real.pi - ε) (Real.sin_pi_sub ε) (by
      have h := hW_right (Real.pi - ε) ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1]⟩
      rwa [Real.sin_pi_sub, Real.cos_pi_sub] at h)
    have hdiff : -(B * (1 - Real.cos ε)) ≤ F (Real.pi - ε) - F ε := by
      have h1 := neg_abs_le (F (Real.pi - ε))
      have h2 := le_abs_self (F ε)
      dsimp only [B]; linarith
    linarith
  have hc_full : Continuous (fun θ =>
      (1 / 9 : ℝ) * u' θ ^ 2 * w θ + (2 / 3 : ℝ) * u' θ * W θ + (1 / 3 : ℝ) * u θ ^ 2 * w θ) := by fun_prop
  have hlim_rhs := tendsto_intervalIntegral_symm (hc_full.intervalIntegrable 0 Real.pi)
  have hlim_lhs : Tendsto (fun ε : ℝ => -(B * (1 - Real.cos ε))) (𝓝[>] 0) (nhds 0) := by
    have h : Continuous (fun ε : ℝ => -(B * (1 - Real.cos ε))) := by fun_prop
    have h0' := h.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [Real.cos_zero] using h0'
  have hge : (0 : ℝ) ≤ ∫ θ in (0 : ℝ)..Real.pi,
      ((1 / 9 : ℝ) * u' θ ^ 2 * w θ + (2 / 3 : ℝ) * u' θ * W θ + (1 / 3 : ℝ) * u θ ^ 2 * w θ) :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 4 by positivity)] with ε hε
      exact hstep ε hε)
  have hibp : ∫ θ in (0 : ℝ)..Real.pi, u' θ * W θ = -(∫ θ in (0 : ℝ)..Real.pi, u θ ^ 2 * w θ) := by
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x => u x * W x) (u' θ * W θ + u θ ^ 2 * w θ) θ := fun θ _ => by
      convert (hu θ).mul (hW_deriv θ) using 1; ring
    have hcont : Continuous (fun θ => u' θ * W θ + u θ ^ 2 * w θ) := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
    rw [hW0, hWpi, mul_zero, mul_zero, sub_self,
      intervalIntegral.integral_add ((by fun_prop : Continuous (fun θ => u' θ * W θ)).intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun θ => u θ ^ 2 * w θ)).intervalIntegrable _ _)] at hftc
    linarith
  have h1 : IntervalIntegrable (fun θ => (1 / 9 : ℝ) * u' θ ^ 2 * w θ) volume 0 Real.pi :=
    (by fun_prop : Continuous (fun θ => (1 / 9 : ℝ) * u' θ ^ 2 * w θ)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ => (2 / 3 : ℝ) * u' θ * W θ) volume 0 Real.pi :=
    (by fun_prop : Continuous (fun θ => (2 / 3 : ℝ) * u' θ * W θ)).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun θ => (1 / 3 : ℝ) * u θ ^ 2 * w θ) volume 0 Real.pi :=
    (by fun_prop : Continuous (fun θ => (1 / 3 : ℝ) * u θ ^ 2 * w θ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
      show (fun θ => (1 / 9 : ℝ) * u' θ ^ 2 * w θ) = fun θ => (1 / 9 : ℝ) * (u' θ ^ 2 * w θ) by funext θ; ring,
      show (fun θ => (2 / 3 : ℝ) * u' θ * W θ) = fun θ => (2 / 3 : ℝ) * (u' θ * W θ) by funext θ; ring,
      show (fun θ => (1 / 3 : ℝ) * u θ ^ 2 * w θ) = fun θ => (1 / 3 : ℝ) * (u θ ^ 2 * w θ) by funext θ; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hibp] at hge
  dsimp only [w] at hge
  linarith

end OneDPoincare

/-! ## Part 2: Exact Spherical-Coordinate Integration on `su2Haar` (`su2Haar_sph_eq`) -/

section SphericalHaar

/-- Hyperspherical parameterization of `SU(2) ≅ S³ ⊂ ℝ⁴`. -/
def su2Sph (θ φ ψ : ℝ) : SU2 :=
  ⟨![Real.cos θ,
     Real.sin θ * Real.cos φ,
     Real.sin θ * Real.sin φ * Real.cos ψ,
     Real.sin θ * Real.sin φ * Real.sin ψ], by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 := Real.sin_sq_add_cos_sq ψ
    have h2 := Real.sin_sq_add_cos_sq φ
    have h3 := Real.sin_sq_add_cos_sq θ
    linear_combination h3 + Real.sin θ ^ 2 * h2 + Real.sin θ ^ 2 * Real.sin φ ^ 2 * h1⟩

/-- Spherical integral functional on `SU2 → ℝ`:
`(1 / (2 π²)) ∫_0^π sin² θ ∫_0^π sin φ ∫_0^{2π} F(su2Sph θ φ ψ) dψ dφ dθ`. -/
def sphInt (F : SU2 → ℝ) : ℝ :=
  (1 / (2 * Real.pi ^ 2)) *
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 *
      ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ)

private lemma continuous_su2Sph_coord (k : Fin 4) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => (su2Sph p.1.1 p.1.2 p.2).1 k) := by
  fin_cases k
  · exact Real.continuous_cos.comp (continuous_fst.comp continuous_fst)
  · exact (Real.continuous_sin.comp (continuous_fst.comp continuous_fst)).mul
      (Real.continuous_cos.comp (continuous_snd.comp continuous_fst))
  · exact ((Real.continuous_sin.comp (continuous_fst.comp continuous_fst)).mul
      (Real.continuous_sin.comp (continuous_snd.comp continuous_fst))).mul
      (Real.continuous_cos.comp continuous_snd)
  · exact ((Real.continuous_sin.comp (continuous_fst.comp continuous_fst)).mul
      (Real.continuous_sin.comp (continuous_snd.comp continuous_fst))).mul
      (Real.continuous_sin.comp continuous_snd)

private lemma continuous_su2Sph : Continuous (fun p : (ℝ × ℝ) × ℝ => su2Sph p.1.1 p.1.2 p.2) :=
  Continuous.subtype_mk (continuous_pi continuous_su2Sph_coord) _

/-- Elementary Wallis integration-by-parts recursion on `[0, b]` whenever `sin(0) = sin(b) = 0`. -/
private lemma wallis_cos_step (b : ℝ) (hb : Real.sin b = 0) (a m : ℕ) :
    ((a + m + 2 : ℕ) : ℝ) * (∫ x in (0 : ℝ)..b, Real.cos x ^ (a + 2) * Real.sin x ^ m) =
      ((a + 1 : ℕ) : ℝ) * (∫ x in (0 : ℝ)..b, Real.cos x ^ a * Real.sin x ^ m) := by
  let G : ℝ → ℝ := fun x => Real.cos x ^ (a + 1) * Real.sin x ^ (m + 1)
  let G' : ℝ → ℝ := fun x =>
    -((a + 1 : ℕ) : ℝ) * Real.cos x ^ a * Real.sin x ^ (m + 2) +
    ((m + 1 : ℕ) : ℝ) * Real.cos x ^ (a + 2) * Real.sin x ^ m
  have hG_deriv : ∀ x ∈ uIcc (0 : ℝ) b, HasDerivAt G (G' x) x := fun x _ => by
    have hc : HasDerivAt (fun t => Real.cos t ^ (a + 1)) (((a + 1 : ℕ) : ℝ) * Real.cos x ^ a * (-Real.sin x)) x := by
      convert (Real.hasDerivAt_cos x).pow (a + 1) using 1
      simp
    have hs : HasDerivAt (fun t => Real.sin t ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * Real.sin x ^ m * Real.cos x) x := by
      convert (Real.hasDerivAt_sin x).pow (m + 1) using 1
      simp
    convert hc.mul hs using 1
    dsimp only [G']; rw [pow_succ, pow_succ]; ring
  have hG'_cont : Continuous G' := by dsimp only [G']; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hG'_cont.intervalIntegrable _ _)
  have hG0 : G 0 = 0 := by simp [G]
  have hGb : G b = 0 := by simp [G, hb]
  rw [hGb, hG0, sub_self] at hftc
  have hpt : G' = fun x =>
      ((a + m + 2 : ℕ) : ℝ) * (Real.cos x ^ (a + 2) * Real.sin x ^ m) -
      ((a + 1 : ℕ) : ℝ) * (Real.cos x ^ a * Real.sin x ^ m) := by
    funext x; dsimp only [G']
    have hcs := Real.sin_sq_add_cos_sq x
    push_cast; rw [pow_add, pow_add]
    linear_combination -(((a : ℝ) + 1) * Real.cos x ^ a * Real.sin x ^ m) * hcs
  rw [hpt, intervalIntegral.integral_sub
        ((by fun_prop : Continuous (fun x => ((a + m + 2 : ℕ) : ℝ) * (Real.cos x ^ (a + 2) * Real.sin x ^ m))).intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun x => ((a + 1 : ℕ) : ℝ) * (Real.cos x ^ a * Real.sin x ^ m))).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  linarith

private lemma wallis_sin_step (b : ℝ) (hb : Real.sin b = 0) (a m : ℕ) :
    ((a + m + 2 : ℕ) : ℝ) * (∫ x in (0 : ℝ)..b, Real.cos x ^ a * Real.sin x ^ (m + 2)) =
      ((m + 1 : ℕ) : ℝ) * (∫ x in (0 : ℝ)..b, Real.cos x ^ a * Real.sin x ^ m) := by
  have hsum : (∫ x in (0 : ℝ)..b, Real.cos x ^ (a + 2) * Real.sin x ^ m) +
      (∫ x in (0 : ℝ)..b, Real.cos x ^ a * Real.sin x ^ (m + 2)) =
      ∫ x in (0 : ℝ)..b, Real.cos x ^ a * Real.sin x ^ m := by
    rw [← intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun x => Real.cos x ^ (a + 2) * Real.sin x ^ m)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun x => Real.cos x ^ a * Real.sin x ^ (m + 2))).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hcs := Real.sin_sq_add_cos_sq x
    rw [pow_add, pow_add]
    linear_combination (Real.cos x ^ a * Real.sin x ^ m) * hcs
  have hc := wallis_cos_step b hb a m
  push_cast at hc ⊢
  linear_combination ((a : ℝ) + m + 2) * hsum - hc

private lemma sphInt_one : sphInt (fun _ => 1) = 1 := by
  unfold sphInt
  have hpsi : ∫ _ψ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) = 2 * Real.pi := by simp
  have hphi : ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * (2 * Real.pi) = 4 * Real.pi := by
    rw [intervalIntegral.integral_mul_const, integral_sin, Real.cos_pi, Real.cos_zero]; ring
  have hth2 : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 = Real.pi / 2 := by simp
  simp_rw [hpsi, hphi, intervalIntegral.integral_mul_const, hth2]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring

private lemma integral_cos_odd_zero_pi (k m : ℕ) :
    ∫ x in (0 : ℝ)..Real.pi, Real.cos x ^ (2 * k + 1) * Real.sin x ^ m = 0 := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun x => Real.cos x ^ (2 * k + 1) * Real.sin x ^ m) Real.pi (a := 0) (b := Real.pi)
  rw [sub_zero, sub_self] at hsub
  have hpt : (fun x => Real.cos (Real.pi - x) ^ (2 * k + 1) * Real.sin (Real.pi - x) ^ m) =
      fun x => -(Real.cos x ^ (2 * k + 1) * Real.sin x ^ m) := by
    funext x; rw [Real.cos_pi_sub, Real.sin_pi_sub, Odd.neg_pow ⟨k, rfl⟩]; ring
  rw [hpt, intervalIntegral.integral_neg] at hsub
  linarith

private lemma integral_sin_odd_zero_two_pi (a k : ℕ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x ^ a * Real.sin x ^ (2 * k + 1) = 0 := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun x => Real.cos x ^ a * Real.sin x ^ (2 * k + 1)) (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
  rw [sub_zero, sub_self] at hsub
  have hpt : (fun x => Real.cos (2 * Real.pi - x) ^ a * Real.sin (2 * Real.pi - x) ^ (2 * k + 1)) =
      fun x => -(Real.cos x ^ a * Real.sin x ^ (2 * k + 1)) := by
    funext x; rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub, Odd.neg_pow ⟨k, rfl⟩]; ring
  rw [hpt, intervalIntegral.integral_neg] at hsub
  linarith

private lemma integral_cos_odd_zero_two_pi (k b : ℕ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x ^ (2 * k + 1) * Real.sin x ^ b = 0 := by
  have hadd := intervalIntegral.integral_comp_add_right
    (fun x => Real.cos x ^ (2 * k + 1) * Real.sin x ^ b) Real.pi (a := 0) (b := Real.pi)
  rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hadd
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((by fun_prop : Continuous (fun x => Real.cos x ^ (2 * k + 1) * Real.sin x ^ b)).intervalIntegrable (μ := volume) 0 Real.pi)
    ((by fun_prop : Continuous (fun x => Real.cos x ^ (2 * k + 1) * Real.sin x ^ b)).intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  have h01 := integral_cos_odd_zero_pi k b
  have hpt : (fun x => Real.cos (x + Real.pi) ^ (2 * k + 1) * Real.sin (x + Real.pi) ^ b) =
      fun x => (-1) ^ b * -(Real.cos x ^ (2 * k + 1) * Real.sin x ^ b) := by
    funext x; rw [Real.cos_add_pi, Real.sin_add_pi, Odd.neg_pow ⟨k, rfl⟩]
    have : (-Real.sin x) ^ b = (-1) ^ b * Real.sin x ^ b := by rw [← neg_one_mul, mul_pow]
    rw [this]; ring
  rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, h01, neg_zero, mul_zero] at hadd
  linarith

/-- Factorization of `sphInt` on any monomial `u₀^a u₁^b u₂^c u₃^d`. -/
private lemma sphInt_monomial (a b c d : ℕ) :
    sphInt (fun u : SU2 => u.1 0 ^ a * u.1 1 ^ b * u.1 2 ^ c * u.1 3 ^ d) =
      (1 / (2 * Real.pi ^ 2)) *
        (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ a * Real.sin θ ^ (b + c + d + 2)) *
        (∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ b * Real.sin φ ^ (c + d + 1)) *
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ ^ c * Real.sin ψ ^ d) := by
  unfold sphInt
  have hpt : ∀ θ φ ψ : ℝ,
      (su2Sph θ φ ψ).1 0 ^ a * (su2Sph θ φ ψ).1 1 ^ b *
      (su2Sph θ φ ψ).1 2 ^ c * (su2Sph θ φ ψ).1 3 ^ d =
      (Real.cos θ ^ a * Real.sin θ ^ (b + c + d)) *
      (Real.cos φ ^ b * Real.sin φ ^ (c + d)) *
      (Real.cos ψ ^ c * Real.sin ψ ^ d) := fun θ φ ψ => by
    simp only [su2Sph, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, pow_add, pow_add, pow_add]
    ring
  simp_rw [hpt, intervalIntegral.integral_const_mul]
  have h1 : ∀ θ : ℝ,
      (∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
        ((Real.cos θ ^ a * Real.sin θ ^ (b + c + d)) * (Real.cos φ ^ b * Real.sin φ ^ (c + d)) *
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ ^ c * Real.sin ψ ^ d)) =
      (Real.cos θ ^ a * Real.sin θ ^ (b + c + d)) *
        (∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ b * Real.sin φ ^ (c + d + 1)) *
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ ^ c * Real.sin ψ ^ d) := fun θ => by
    have hrew : (fun φ => Real.sin φ * ((Real.cos θ ^ a * Real.sin θ ^ (b + c + d)) *
        (Real.cos φ ^ b * Real.sin φ ^ (c + d)) *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ ^ c * Real.sin ψ ^ d)) =
        fun φ => ((Real.cos θ ^ a * Real.sin θ ^ (b + c + d)) *
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ ^ c * Real.sin ψ ^ d) *
          (Real.cos φ ^ b * Real.sin φ ^ (c + d + 1)) := by
      funext φ; rw [pow_succ]; ring
    rw [hrew, intervalIntegral.integral_const_mul]; ring
  simp_rw [h1]
  have h2 : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 *
        ((Real.cos θ ^ a * Real.sin θ ^ (b + c + d)) *
          (∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ b * Real.sin φ ^ (c + d + 1)) *
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ ^ c * Real.sin ψ ^ d))) =
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ a * Real.sin θ ^ (b + c + d + 2)) *
        (∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ b * Real.sin φ ^ (c + d + 1)) *
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ ^ c * Real.sin ψ ^ d) := by
    have hrew : (fun θ => Real.sin θ ^ 2 * ((Real.cos θ ^ a * Real.sin θ ^ (b + c + d)) *
        (∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ b * Real.sin φ ^ (c + d + 1)) *
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ ^ c * Real.sin ψ ^ d))) =
        fun θ => ((∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ b * Real.sin φ ^ (c + d + 1)) *
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ ^ c * Real.sin ψ ^ d)) *
          (Real.cos θ ^ a * Real.sin θ ^ (b + c + d + 2)) := by
      funext θ; rw [pow_add]; ring
    rw [hrew, intervalIntegral.integral_const_mul]; ring
  rw [h2]; ring

/-- Single-coordinate sign-flip involutions on `SU2` preserving `su2Haar`. -/
private def negOneSU2 : SU2 := ⟨![-1, 0, 0, 0], by norm_num⟩

private lemma su2Haar_odd_monomial_zero (a b c d : ℕ) (hodd : Odd a ∨ Odd b ∨ Odd c ∨ Odd d) :
    ∫ u : SU2, u.1 0 ^ a * u.1 1 ^ b * u.1 2 ^ c * u.1 3 ^ d ∂su2Haar = 0 := by
  let flip : Fin 4 → SU2 → SU2 := fun k u => match k with
    | 0 => negOneSU2 * u⁻¹
    | 1 => imagUnit 0 * u⁻¹ * (imagUnit 0)⁻¹
    | 2 => imagUnit 1 * u⁻¹ * (imagUnit 1)⁻¹
    | 3 => imagUnit 2 * u⁻¹ * (imagUnit 2)⁻¹
  have hflip_int : ∀ (k : Fin 4) (h : SU2 → ℝ), ∫ u : SU2, h (flip k u) ∂su2Haar = ∫ u : SU2, h u ∂su2Haar := by
    intro k h
    fin_cases k
    · exact (integral_su2Haar_inv (fun u => h (negOneSU2 * u))).trans (integral_su2Haar_mul_left negOneSU2 h)
    · exact ((integral_su2Haar_inv (fun u => h (imagUnit 0 * u * (imagUnit 0)⁻¹))).trans
        (integral_su2Haar_mul_left (imagUnit 0) (fun u => h (u * (imagUnit 0)⁻¹)))).trans
        (integral_su2Haar_mul_right (imagUnit 0)⁻¹ h)
    · exact ((integral_su2Haar_inv (fun u => h (imagUnit 1 * u * (imagUnit 1)⁻¹))).trans
        (integral_su2Haar_mul_left (imagUnit 1) (fun u => h (u * (imagUnit 1)⁻¹)))).trans
        (integral_su2Haar_mul_right (imagUnit 1)⁻¹ h)
    · exact ((integral_su2Haar_inv (fun u => h (imagUnit 2 * u * (imagUnit 2)⁻¹))).trans
        (integral_su2Haar_mul_left (imagUnit 2) (fun u => h (u * (imagUnit 2)⁻¹)))).trans
        (integral_su2Haar_mul_right (imagUnit 2)⁻¹ h)
  have hflip_coord : ∀ (k j : Fin 4) (u : SU2), (flip k u).1 j = if j = k then -(u.1 j) else u.1 j := by
    intro k j u
    fin_cases k <;> fin_cases j <;>
      simp [flip, negOneSU2, imagUnit, SU2.qmul, SU2.qconj,
        show ∀ p q : SU2, (p * q).1 = SU2.qmul p.1 q.1 from fun _ _ => rfl,
        show ∀ p : SU2, (p⁻¹).1 = SU2.qconj p.1 from fun _ => rfl]
  let f : SU2 → ℝ := fun u => u.1 0 ^ a * u.1 1 ^ b * u.1 2 ^ c * u.1 3 ^ d
  have hneg : ∀ k : Fin 4, (∀ u : SU2, f (flip k u) = -f u) → ∫ u : SU2, f u ∂su2Haar = 0 := fun k hk => by
    have h1 := hflip_int k f
    simp_rw [hk, integral_neg] at h1; linarith
  rcases hodd with ha | hb | hc | hd
  · exact hneg 0 fun u => by dsimp only [f]; simp [hflip_coord, ha.neg_pow]
  · exact hneg 1 fun u => by dsimp only [f]; simp [hflip_coord, hb.neg_pow]
  · exact hneg 2 fun u => by dsimp only [f]; simp [hflip_coord, hc.neg_pow]
  · exact hneg 3 fun u => by dsimp only [f]; simp [hflip_coord, hd.neg_pow]

/-- Exact `SO(4)` planar rotation in the `(0, i+1)`-plane preserving `su2Haar` and fixing the other 2 coords. -/
private def rotPlane0 (i : Fin 3) (t : ℝ) (u : SU2) : SU2 :=
  rotPath i (t / 2) * u * rotPath i (t / 2)

private lemma rotPlane0_coord (i : Fin 3) (t : ℝ) (u : SU2) (k : Fin 4) :
    (rotPlane0 i t u).1 k =
      if k = 0 then Real.cos t * u.1 0 - Real.sin t * u.1 i.succ
      else if k = i.succ then Real.sin t * u.1 0 + Real.cos t * u.1 i.succ
      else u.1 k := by
  have hcos : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
    have := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    have := Real.sin_two_mul (t / 2)
    rwa [show 2 * (t / 2) = t by ring] at this
  change SU2.qmul (SU2.qmul (rotPath i (t / 2)).1 u.1) (rotPath i (t / 2)).1 k = _
  fin_cases i <;> fin_cases k <;>
    simp [SU2.qmul, rotPath] <;>
    (try rw [hcos, hsin]) <;>
    ring_nf <;>
    simp only [Real.cos_sq'] <;>
    ring

/-- Planar-rotation Schwinger–Dyson monomial swap identity on `su2Haar`. -/
private lemma su2Haar_monomial_swap (i : Fin 3) (p q r s : ℕ) :
    let M : ℕ → ℕ → ℕ → ℕ → ℝ := fun a b c d =>
      ∫ u : SU2, u.1 0 ^ a * u.1 1 ^ b * u.1 2 ^ c * u.1 3 ^ d ∂su2Haar
    match i with
    | 0 => ((2 * p + 1 : ℕ) : ℝ) * M (2 * p) (2 * q + 2) (2 * r) (2 * s) =
           ((2 * q + 1 : ℕ) : ℝ) * M (2 * p + 2) (2 * q) (2 * r) (2 * s)
    | 1 => ((2 * p + 1 : ℕ) : ℝ) * M (2 * p) (2 * q) (2 * r + 2) (2 * s) =
           ((2 * r + 1 : ℕ) : ℝ) * M (2 * p + 2) (2 * q) (2 * r) (2 * s)
    | 2 => ((2 * p + 1 : ℕ) : ℝ) * M (2 * p) (2 * q) (2 * r) (2 * s + 2) =
           ((2 * s + 1 : ℕ) : ℝ) * M (2 * p + 2) (2 * q) (2 * r) (2 * s) := by
  intro M
  -- Generic planar-rotation differentiation lemma:
  have hgen : ∀ (j : Fin 3) (m n : ℕ) (h : SU2 → ℝ), Continuous h →
      (∀ t u, h (rotPlane0 j t u) = h u) →
      ((m + 1 : ℕ) : ℝ) * (∫ u : SU2, u.1 0 ^ m * u.1 j.succ ^ (n + 2) * h u ∂su2Haar) =
      ((n + 1 : ℕ) : ℝ) * (∫ u : SU2, u.1 0 ^ (m + 2) * u.1 j.succ ^ n * h u ∂su2Haar) := by
    intro j m n h hh_cont hh_inv
    let F : ℝ → SU2 → ℝ := fun t u =>
      (Real.cos t * u.1 0 - Real.sin t * u.1 j.succ) ^ (m + 1) *
      (Real.sin t * u.1 0 + Real.cos t * u.1 j.succ) ^ (n + 1) * h u
    let F' : ℝ → SU2 → ℝ := fun t u =>
      (((m + 1 : ℕ) : ℝ) * (Real.cos t * u.1 0 - Real.sin t * u.1 j.succ) ^ m *
        (-Real.sin t * u.1 0 - Real.cos t * u.1 j.succ) *
        (Real.sin t * u.1 0 + Real.cos t * u.1 j.succ) ^ (n + 1) +
       (Real.cos t * u.1 0 - Real.sin t * u.1 j.succ) ^ (m + 1) *
        (((n + 1 : ℕ) : ℝ) * (Real.sin t * u.1 0 + Real.cos t * u.1 j.succ) ^ n *
          (Real.cos t * u.1 0 - Real.sin t * u.1 j.succ))) * h u
    have hconst : ∀ t : ℝ, ∫ u : SU2, F t u ∂su2Haar = ∫ u : SU2, F 0 u ∂su2Haar := fun t => by
      have hpt : (fun u : SU2 => F t u) = fun u => F 0 (rotPlane0 j t u) := by
        funext u; dsimp only [F]
        rw [Real.cos_zero, Real.sin_zero, hh_inv t u, rotPlane0_coord, rotPlane0_coord]
        have hj0 : j.succ ≠ 0 := Fin.succ_ne_zero j
        simp [hj0]
      rw [hpt]
      unfold rotPlane0
      simp_rw [mul_assoc]
      exact (integral_su2Haar_mul_right (rotPath j (t / 2)) (fun u => F 0 (rotPath j (t / 2) * u))).trans
        (integral_su2Haar_mul_left (rotPath j (t / 2)) (F 0))
    have hdz : HasDerivAt (fun t : ℝ => ∫ u : SU2, F t u ∂su2Haar) 0 0 := by
      rw [show (fun t => ∫ u, F t u ∂su2Haar) = fun _ => ∫ u, F 0 u ∂su2Haar from funext hconst]
      exact hasDerivAt_const 0 _
    obtain ⟨uM, _, huM⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hh_cont.abs.continuousOn
    set H : ℝ := |h uM|
    let C : ℝ := (((m + 1 : ℕ) : ℝ) * 2 ^ m * 2 * 2 ^ (n + 1) + 2 ^ (m + 1) * (((n + 1 : ℕ) : ℝ) * 2 ^ n * 2)) * H
    have hcF : ∀ t : ℝ, Continuous (F t) := fun t =>
      ((((continuous_const.mul (continuous_su2_coord 0)).sub
          (continuous_const.mul (continuous_su2_coord j.succ))).pow (m + 1)).mul
       (((continuous_const.mul (continuous_su2_coord 0)).add
          (continuous_const.mul (continuous_su2_coord j.succ))).pow (n + 1))).mul hh_cont
    have hcF'0 : Continuous (F' 0) := by
      dsimp only [F']
      have h1 : Continuous (fun u : SU2 => Real.cos 0 * u.1 0 - Real.sin 0 * u.1 j.succ) :=
        (continuous_const.mul (continuous_su2_coord 0)).sub (continuous_const.mul (continuous_su2_coord j.succ))
      have h2 : Continuous (fun u : SU2 => Real.sin 0 * u.1 0 + Real.cos 0 * u.1 j.succ) :=
        (continuous_const.mul (continuous_su2_coord 0)).add (continuous_const.mul (continuous_su2_coord j.succ))
      have h3 : Continuous (fun u : SU2 => -Real.sin 0 * u.1 0 - Real.cos 0 * u.1 j.succ) :=
        (continuous_const.mul (continuous_su2_coord 0)).sub (continuous_const.mul (continuous_su2_coord j.succ))
      exact (((((continuous_const.mul (h1.pow m)).mul h3).mul (h2.pow (n + 1))).add
        ((h1.pow (m + 1)).mul ((continuous_const.mul (h2.pow n)).mul h1)))).mul hh_cont
    have hdi := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := su2Haar) (F := F) (F' := F')
      (bound := fun _ => C) (Metric.ball_mem_nhds (0 : ℝ) one_pos)
      (Eventually.of_forall fun t => (hcF t).aestronglyMeasurable)
      ((hcF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      hcF'0.aestronglyMeasurable
      (Eventually.of_forall fun u t _ => by
        have ha : |Real.cos t * u.1 0 - Real.sin t * u.1 j.succ| ≤ 2 := by
          calc |Real.cos t * u.1 0 - Real.sin t * u.1 j.succ|
              ≤ |Real.cos t| * |u.1 0| + |Real.sin t| * |u.1 j.succ| := by
                rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
            _ ≤ 1 * 1 + 1 * 1 := add_le_add
                (mul_le_mul (Real.abs_cos_le_one t) (SU2.abs_coord_le_one u 0) (abs_nonneg _) zero_le_one)
                (mul_le_mul (Real.abs_sin_le_one t) (SU2.abs_coord_le_one u j.succ) (abs_nonneg _) zero_le_one)
            _ = 2 := by norm_num
        have hb : |Real.sin t * u.1 0 + Real.cos t * u.1 j.succ| ≤ 2 := by
          calc |Real.sin t * u.1 0 + Real.cos t * u.1 j.succ|
              ≤ |Real.sin t| * |u.1 0| + |Real.cos t| * |u.1 j.succ| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
            _ ≤ 1 * 1 + 1 * 1 := add_le_add
                (mul_le_mul (Real.abs_sin_le_one t) (SU2.abs_coord_le_one u 0) (abs_nonneg _) zero_le_one)
                (mul_le_mul (Real.abs_cos_le_one t) (SU2.abs_coord_le_one u j.succ) (abs_nonneg _) zero_le_one)
            _ = 2 := by norm_num
        have hc : |-Real.sin t * u.1 0 - Real.cos t * u.1 j.succ| ≤ 2 := by
          rw [show -Real.sin t * u.1 0 - Real.cos t * u.1 j.succ = -(Real.sin t * u.1 0 + Real.cos t * u.1 j.succ) by ring,
            abs_neg]; exact hb
        have hh_u : |h u| ≤ H := huM (Set.mem_univ u)
        rw [Real.norm_eq_abs]; dsimp only [F', C]
        rw [abs_mul]
        refine mul_le_mul ?_ hh_u (abs_nonneg _) (by positivity)
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (Nat.cast_nonneg (m + 1))]
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ha m) (Nat.cast_nonneg _))
            hc (abs_nonneg _) (by positivity)) (pow_le_pow_left₀ (abs_nonneg _) hb (n + 1)) (by positivity) (by positivity)
        · simp only [abs_mul, abs_pow, Nat.abs_cast]
          refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha (m + 1))
            (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb n) (Nat.cast_nonneg _))
              ha (abs_nonneg _) (by positivity)) (by positivity) (by positivity))
      (integrable_const C)
      (Eventually.of_forall fun u t _ => by
        have h1 : HasDerivAt (fun x => Real.cos x * u.1 0 - Real.sin x * u.1 j.succ)
            (-Real.sin t * u.1 0 - Real.cos t * u.1 j.succ) t := by
          convert ((Real.hasDerivAt_cos t).mul_const (u.1 0)).sub
            ((Real.hasDerivAt_sin t).mul_const (u.1 j.succ)) using 1
        have h2 : HasDerivAt (fun x => Real.sin x * u.1 0 + Real.cos x * u.1 j.succ)
            (Real.cos t * u.1 0 - Real.sin t * u.1 j.succ) t := by
          convert ((Real.hasDerivAt_sin t).mul_const (u.1 0)).add
            ((Real.hasDerivAt_cos t).mul_const (u.1 j.succ)) using 1
          ring
        have hd := ((h1.pow (m + 1)).mul (h2.pow (n + 1))).mul_const (h u)
        convert hd using 1; dsimp only [F']; simp)).2
    have h0 : ∫ u : SU2, F' 0 u ∂su2Haar = 0 := hdi.unique hdz
    have hpt0 : F' 0 = fun u =>
        ((n + 1 : ℕ) : ℝ) * (u.1 0 ^ (m + 2) * u.1 j.succ ^ n * h u) -
        ((m + 1 : ℕ) : ℝ) * (u.1 0 ^ m * u.1 j.succ ^ (n + 2) * h u) := by
      funext u; dsimp only [F']
      simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, neg_zero, sub_zero, zero_sub, zero_add]
      rw [show u.1 0 ^ (m + 1) * (((n + 1 : ℕ) : ℝ) * u.1 j.succ ^ n * u.1 0) =
            ((n + 1 : ℕ) : ℝ) * (u.1 0 ^ (m + 2) * u.1 j.succ ^ n) by rw [pow_succ, pow_succ]; ring,
          show ((m + 1 : ℕ) : ℝ) * u.1 0 ^ m * -u.1 j.succ * u.1 j.succ ^ (n + 1) =
            -(((m + 1 : ℕ) : ℝ) * (u.1 0 ^ m * u.1 j.succ ^ (n + 2))) by rw [pow_succ, pow_succ]; ring]
      ring
    have hiA : Integrable (fun u : SU2 => ((n + 1 : ℕ) : ℝ) * (u.1 0 ^ (m + 2) * u.1 j.succ ^ n * h u)) su2Haar :=
      (continuous_const.mul ((((continuous_su2_coord 0).pow (m + 2)).mul
        ((continuous_su2_coord j.succ).pow n)).mul hh_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hiB : Integrable (fun u : SU2 => ((m + 1 : ℕ) : ℝ) * (u.1 0 ^ m * u.1 j.succ ^ (n + 2) * h u)) su2Haar :=
      (continuous_const.mul ((((continuous_su2_coord 0).pow m).mul
        ((continuous_su2_coord j.succ).pow (n + 2))).mul hh_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hpt0] at h0; dsimp only at h0
    rw [integral_sub hiA hiB, integral_const_mul, integral_const_mul] at h0
    linarith
  fin_cases i
  · have h := hgen 0 (2 * p) (2 * q) (fun u => u.1 2 ^ (2 * r) * u.1 3 ^ (2 * s))
      (((continuous_su2_coord 2).pow (2 * r)).mul ((continuous_su2_coord 3).pow (2 * s)))
      (fun t u => by simp [rotPlane0_coord])
    simpa only [M, Fin.succ_zero_eq_one, mul_assoc] using h
  · have h := hgen 1 (2 * p) (2 * r) (fun u => u.1 1 ^ (2 * q) * u.1 3 ^ (2 * s))
      (((continuous_su2_coord 1).pow (2 * q)).mul ((continuous_su2_coord 3).pow (2 * s)))
      (fun t u => by simp [rotPlane0_coord])
    have hL : (fun u : SU2 => u.1 0 ^ (2 * p) * u.1 2 ^ (2 * r + 2) * (u.1 1 ^ (2 * q) * u.1 3 ^ (2 * s))) =
        fun u => u.1 0 ^ (2 * p) * u.1 1 ^ (2 * q) * u.1 2 ^ (2 * r + 2) * u.1 3 ^ (2 * s) := by funext u; ring
    have hR : (fun u : SU2 => u.1 0 ^ (2 * p + 2) * u.1 2 ^ (2 * r) * (u.1 1 ^ (2 * q) * u.1 3 ^ (2 * s))) =
        fun u => u.1 0 ^ (2 * p + 2) * u.1 1 ^ (2 * q) * u.1 2 ^ (2 * r) * u.1 3 ^ (2 * s) := by funext u; ring
    simpa only [M, Fin.succ_one_eq_two, hL, hR] using h
  · have h := hgen 2 (2 * p) (2 * s) (fun u => u.1 1 ^ (2 * q) * u.1 2 ^ (2 * r))
      (((continuous_su2_coord 1).pow (2 * q)).mul ((continuous_su2_coord 2).pow (2 * r)))
      (fun t u => by simp [rotPlane0_coord])
    have hL : (fun u : SU2 => u.1 0 ^ (2 * p) * u.1 3 ^ (2 * s + 2) * (u.1 1 ^ (2 * q) * u.1 2 ^ (2 * r))) =
        fun u => u.1 0 ^ (2 * p) * u.1 1 ^ (2 * q) * u.1 2 ^ (2 * r) * u.1 3 ^ (2 * s + 2) := by funext u; ring
    have hR : (fun u : SU2 => u.1 0 ^ (2 * p + 2) * u.1 3 ^ (2 * s) * (u.1 1 ^ (2 * q) * u.1 2 ^ (2 * r))) =
        fun u => u.1 0 ^ (2 * p + 2) * u.1 1 ^ (2 * q) * u.1 2 ^ (2 * r) * u.1 3 ^ (2 * s) := by funext u; ring
    simpa only [M, Fin.reduceSucc, hL, hR] using h

/-- Exact monomial equality between `su2Haar` and `sphInt` for ALL `(a, b, c, d) : ℕ⁴`. -/
private lemma su2Haar_eq_sphInt_monomial (a b c d : ℕ) :
    ∫ u : SU2, u.1 0 ^ a * u.1 1 ^ b * u.1 2 ^ c * u.1 3 ^ d ∂su2Haar =
      sphInt (fun u : SU2 => u.1 0 ^ a * u.1 1 ^ b * u.1 2 ^ c * u.1 3 ^ d) := by
  by_cases heven : Even a ∧ Even b ∧ Even c ∧ Even d
  · rcases heven with ⟨⟨p, rfl⟩, ⟨q, rfl⟩, ⟨r, rfl⟩, ⟨s, rfl⟩⟩
    rw [← two_mul p, ← two_mul q, ← two_mul r, ← two_mul s]
    -- Induction on N = p + q + r + s
    suffices hN : ∀ N p q r s : ℕ, p + q + r + s = N →
        ∫ u : SU2, u.1 0 ^ (2 * p) * u.1 1 ^ (2 * q) * u.1 2 ^ (2 * r) * u.1 3 ^ (2 * s) ∂su2Haar =
          sphInt (fun u : SU2 => u.1 0 ^ (2 * p) * u.1 1 ^ (2 * q) * u.1 2 ^ (2 * r) * u.1 3 ^ (2 * s)) from
      hN (p + q + r + s) p q r s rfl
    intro N
    induction N with
    | zero =>
      intro p q r s hsum
      have hp : p = 0 := by omega
      have hq : q = 0 := by omega
      have hr : r = 0 := by omega
      have hs : s = 0 := by omega
      subst hp; subst hq; subst hr; subst hs
      simp only [mul_zero, pow_zero, mul_one, sphInt_one, integral_const, probReal_univ, one_smul]
    | succ N ih =>
      intro p q r s hsum
      let M : ℕ → ℕ → ℕ → ℕ → ℝ := fun a b c d =>
        ∫ u : SU2, u.1 0 ^ a * u.1 1 ^ b * u.1 2 ^ c * u.1 3 ^ d ∂su2Haar
      let S : ℕ → ℕ → ℕ → ℕ → ℝ := fun a b c d =>
        sphInt (fun u : SU2 => u.1 0 ^ a * u.1 1 ^ b * u.1 2 ^ c * u.1 3 ^ d)
      -- Helper: for any (p', q', r', s') with sum N, M and S satisfy the exact same step factors!
      have hM_step : ∀ p' q' r' s' : ℕ,
          ((2 * (p' + q' + r' + s') + 4 : ℕ) : ℝ) * M (2 * p' + 2) (2 * q') (2 * r') (2 * s') =
            ((2 * p' + 1 : ℕ) : ℝ) * M (2 * p') (2 * q') (2 * r') (2 * s') ∧
          ((2 * (p' + q' + r' + s') + 4 : ℕ) : ℝ) * M (2 * p') (2 * q' + 2) (2 * r') (2 * s') =
            ((2 * q' + 1 : ℕ) : ℝ) * M (2 * p') (2 * q') (2 * r') (2 * s') ∧
          ((2 * (p' + q' + r' + s') + 4 : ℕ) : ℝ) * M (2 * p') (2 * q') (2 * r' + 2) (2 * s') =
            ((2 * r' + 1 : ℕ) : ℝ) * M (2 * p') (2 * q') (2 * r') (2 * s') ∧
          ((2 * (p' + q' + r' + s') + 4 : ℕ) : ℝ) * M (2 * p') (2 * q') (2 * r') (2 * s' + 2) =
            ((2 * s' + 1 : ℕ) : ℝ) * M (2 * p') (2 * q') (2 * r') (2 * s') := by
        intro p' q' r' s'
        have hunit : M (2 * p') (2 * q') (2 * r') (2 * s') =
            M (2 * p' + 2) (2 * q') (2 * r') (2 * s') +
            M (2 * p') (2 * q' + 2) (2 * r') (2 * s') +
            M (2 * p') (2 * q') (2 * r' + 2) (2 * s') +
            M (2 * p') (2 * q') (2 * r') (2 * s' + 2) := by
          dsimp only [M]
          have hint : ∀ a b c d : ℕ, Integrable (fun u : SU2 => u.1 0 ^ a * u.1 1 ^ b * u.1 2 ^ c * u.1 3 ^ d) su2Haar :=
            fun a b c d => (((((continuous_su2_coord 0).pow a).mul ((continuous_su2_coord 1).pow b)).mul
              ((continuous_su2_coord 2).pow c)).mul ((continuous_su2_coord 3).pow d)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hi12 : Integrable (fun u : SU2 => u.1 0 ^ (2 * p' + 2) * u.1 1 ^ (2 * q') * u.1 2 ^ (2 * r') * u.1 3 ^ (2 * s') +
              u.1 0 ^ (2 * p') * u.1 1 ^ (2 * q' + 2) * u.1 2 ^ (2 * r') * u.1 3 ^ (2 * s')) su2Haar :=
            (hint _ _ _ _).add (hint _ _ _ _)
          have hi123 : Integrable (fun u : SU2 => (u.1 0 ^ (2 * p' + 2) * u.1 1 ^ (2 * q') * u.1 2 ^ (2 * r') * u.1 3 ^ (2 * s') +
              u.1 0 ^ (2 * p') * u.1 1 ^ (2 * q' + 2) * u.1 2 ^ (2 * r') * u.1 3 ^ (2 * s')) +
              u.1 0 ^ (2 * p') * u.1 1 ^ (2 * q') * u.1 2 ^ (2 * r' + 2) * u.1 3 ^ (2 * s')) su2Haar :=
            hi12.add (hint _ _ _ _)
          rw [← integral_add (hint _ _ _ _) (hint _ _ _ _), ← integral_add hi12 (hint _ _ _ _),
              ← integral_add hi123 (hint _ _ _ _)]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          have hu := u.2
          dsimp only
          rw [pow_add, pow_add, pow_add, pow_add]
          linear_combination -(u.1 0 ^ (2 * p') * u.1 1 ^ (2 * q') * u.1 2 ^ (2 * r') * u.1 3 ^ (2 * s')) * hu
        have h1 := su2Haar_monomial_swap 0 p' q' r' s'
        have h2 := su2Haar_monomial_swap 1 p' q' r' s'
        have h3 := su2Haar_monomial_swap 2 p' q' r' s'
        dsimp only at h1 h2 h3
        have hp_pos : (0 : ℝ) < ((2 * p' + 1 : ℕ) : ℝ) := by positivity
        have h0 : ((2 * (p' + q' + r' + s') + 4 : ℕ) : ℝ) * M (2 * p' + 2) (2 * q') (2 * r') (2 * s') =
            ((2 * p' + 1 : ℕ) : ℝ) * M (2 * p') (2 * q') (2 * r') (2 * s') := by
          push_cast at h1 h2 h3 ⊢; nlinarith
        refine ⟨h0, ?_, ?_, ?_⟩
        · push_cast at h0 h1 ⊢; nlinarith
        · push_cast at h0 h2 ⊢; nlinarith
        · push_cast at h0 h3 ⊢; nlinarith
      have hS_step : ∀ p' q' r' s' : ℕ,
          ((2 * (p' + q' + r' + s') + 4 : ℕ) : ℝ) * S (2 * p' + 2) (2 * q') (2 * r') (2 * s') =
            ((2 * p' + 1 : ℕ) : ℝ) * S (2 * p') (2 * q') (2 * r') (2 * s') ∧
          ((2 * (p' + q' + r' + s') + 4 : ℕ) : ℝ) * S (2 * p') (2 * q' + 2) (2 * r') (2 * s') =
            ((2 * q' + 1 : ℕ) : ℝ) * S (2 * p') (2 * q') (2 * r') (2 * s') ∧
          ((2 * (p' + q' + r' + s') + 4 : ℕ) : ℝ) * S (2 * p') (2 * q') (2 * r' + 2) (2 * s') =
            ((2 * r' + 1 : ℕ) : ℝ) * S (2 * p') (2 * q') (2 * r') (2 * s') ∧
          ((2 * (p' + q' + r' + s') + 4 : ℕ) : ℝ) * S (2 * p') (2 * q') (2 * r') (2 * s' + 2) =
            ((2 * s' + 1 : ℕ) : ℝ) * S (2 * p') (2 * q') (2 * r') (2 * s') := by
        intro p' q' r' s'
        have hth_c := wallis_cos_step Real.pi Real.sin_pi (2 * p') (2 * q' + 2 * r' + 2 * s' + 2)
        have hth_s := wallis_sin_step Real.pi Real.sin_pi (2 * p') (2 * q' + 2 * r' + 2 * s' + 2)
        have hph_c := wallis_cos_step Real.pi Real.sin_pi (2 * q') (2 * r' + 2 * s' + 1)
        have hph_s := wallis_sin_step Real.pi Real.sin_pi (2 * q') (2 * r' + 2 * s' + 1)
        have hps_c := wallis_cos_step (2 * Real.pi) Real.sin_two_pi (2 * r') (2 * s')
        have hps_s := wallis_sin_step (2 * Real.pi) Real.sin_two_pi (2 * r') (2 * s')
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp only [S]; rw [sphInt_monomial, sphInt_monomial]
          have heq_n : (2 * (p' + q' + r' + s') + 4 : ℕ) = 2 * p' + (2 * q' + 2 * r' + 2 * s' + 2) + 2 := by omega
          rw [heq_n]; linear_combination (1 / (2 * Real.pi ^ 2) *
            (∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ (2 * q') * Real.sin φ ^ (2 * r' + 2 * s' + 1)) *
            (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ ^ (2 * r') * Real.sin ψ ^ (2 * s'))) * hth_c
        · dsimp only [S]; rw [sphInt_monomial, sphInt_monomial]
          have h1 : 2 * q' + 2 + 2 * r' + 2 * s' + 2 = (2 * q' + 2 * r' + 2 * s' + 2) + 2 := by omega
          have h2 : (2 * (p' + q' + r' + s') + 4 : ℕ) = 2 * p' + (2 * q' + 2 * r' + 2 * s' + 2) + 2 := by omega
          have h3 : ((2 * q' + 2 * r' + 2 * s' + 2 + 1 : ℕ) : ℝ) = ((2 * q' + (2 * r' + 2 * s' + 1) + 2 : ℕ) : ℝ) := by
            push_cast; ring
          rw [h1, h2]
          have hph_c' : ((2 * q' + 2 * r' + 2 * s' + 2 + 1 : ℕ) : ℝ) *
              (∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ (2 * q' + 2) * Real.sin φ ^ (2 * r' + 2 * s' + 1)) =
              ((2 * q' + 1 : ℕ) : ℝ) *
              (∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ (2 * q') * Real.sin φ ^ (2 * r' + 2 * s' + 1)) := by
            rw [h3]; exact hph_c
          linear_combination
            (1 / (2 * Real.pi ^ 2) *
              (∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ (2 * q' + 2) * Real.sin φ ^ (2 * r' + 2 * s' + 1)) *
              (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ ^ (2 * r') * Real.sin ψ ^ (2 * s'))) * hth_s +
            (1 / (2 * Real.pi ^ 2) *
              (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * p') * Real.sin θ ^ (2 * q' + 2 * r' + 2 * s' + 2)) *
              (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ ^ (2 * r') * Real.sin ψ ^ (2 * s'))) * hph_c'
        · dsimp only [S]; rw [sphInt_monomial, sphInt_monomial]
          have h1 : 2 * q' + (2 * r' + 2) + 2 * s' + 2 = (2 * q' + 2 * r' + 2 * s' + 2) + 2 := by omega
          have h2 : 2 * r' + 2 + 2 * s' + 1 = (2 * r' + 2 * s' + 1) + 2 := by omega
          have h3 : (2 * (p' + q' + r' + s') + 4 : ℕ) = 2 * p' + (2 * q' + 2 * r' + 2 * s' + 2) + 2 := by omega
          have h4 : ((2 * q' + 2 * r' + 2 * s' + 2 + 1 : ℕ) : ℝ) = ((2 * q' + (2 * r' + 2 * s' + 1) + 2 : ℕ) : ℝ) := by push_cast; ring
          have h5 : ((2 * r' + 2 * s' + 1 + 1 : ℕ) : ℝ) = ((2 * r' + 2 * s' + 2 : ℕ) : ℝ) := by push_cast; ring
          rw [h1, h2, h3]
          have hph_s' : ((2 * q' + 2 * r' + 2 * s' + 2 + 1 : ℕ) : ℝ) *
              (∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ (2 * q') * Real.sin φ ^ (2 * r' + 2 * s' + 1 + 2)) =
              ((2 * r' + 2 * s' + 1 + 1 : ℕ) : ℝ) *
              (∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ (2 * q') * Real.sin φ ^ (2 * r' + 2 * s' + 1)) := by
            rw [h4]; exact hph_s
          have hps_c' : ((2 * r' + 2 * s' + 1 + 1 : ℕ) : ℝ) *
              (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ ^ (2 * r' + 2) * Real.sin ψ ^ (2 * s')) =
              ((2 * r' + 1 : ℕ) : ℝ) *
              (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ ^ (2 * r') * Real.sin ψ ^ (2 * s')) := by
            rw [h5]; exact hps_c
          linear_combination
            (1 / (2 * Real.pi ^ 2) *
              (∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ (2 * q') * Real.sin φ ^ (2 * r' + 2 * s' + 1 + 2)) *
              (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ ^ (2 * r' + 2) * Real.sin ψ ^ (2 * s'))) * hth_s +
            (1 / (2 * Real.pi ^ 2) *
              (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * p') * Real.sin θ ^ (2 * q' + 2 * r' + 2 * s' + 2)) *
              (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ ^ (2 * r' + 2) * Real.sin ψ ^ (2 * s'))) * hph_s' +
            (1 / (2 * Real.pi ^ 2) *
              (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * p') * Real.sin θ ^ (2 * q' + 2 * r' + 2 * s' + 2)) *
              (∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ (2 * q') * Real.sin φ ^ (2 * r' + 2 * s' + 1))) * hps_c'
        · dsimp only [S]; rw [sphInt_monomial, sphInt_monomial]
          have h1 : 2 * q' + 2 * r' + (2 * s' + 2) + 2 = (2 * q' + 2 * r' + 2 * s' + 2) + 2 := by omega
          have h2 : 2 * r' + (2 * s' + 2) + 1 = (2 * r' + 2 * s' + 1) + 2 := by omega
          have h3 : (2 * (p' + q' + r' + s') + 4 : ℕ) = 2 * p' + (2 * q' + 2 * r' + 2 * s' + 2) + 2 := by omega
          have h4 : ((2 * q' + 2 * r' + 2 * s' + 2 + 1 : ℕ) : ℝ) = ((2 * q' + (2 * r' + 2 * s' + 1) + 2 : ℕ) : ℝ) := by push_cast; ring
          have h5 : ((2 * r' + 2 * s' + 1 + 1 : ℕ) : ℝ) = ((2 * r' + 2 * s' + 2 : ℕ) : ℝ) := by push_cast; ring
          rw [h1, h2, h3]
          have hph_s' : ((2 * q' + 2 * r' + 2 * s' + 2 + 1 : ℕ) : ℝ) *
              (∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ (2 * q') * Real.sin φ ^ (2 * r' + 2 * s' + 1 + 2)) =
              ((2 * r' + 2 * s' + 1 + 1 : ℕ) : ℝ) *
              (∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ (2 * q') * Real.sin φ ^ (2 * r' + 2 * s' + 1)) := by
            rw [h4]; exact hph_s
          have hps_s' : ((2 * r' + 2 * s' + 1 + 1 : ℕ) : ℝ) *
              (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ ^ (2 * r') * Real.sin ψ ^ (2 * s' + 2)) =
              ((2 * s' + 1 : ℕ) : ℝ) *
              (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ ^ (2 * r') * Real.sin ψ ^ (2 * s')) := by
            rw [h5]; exact hps_s
          linear_combination
            (1 / (2 * Real.pi ^ 2) *
              (∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ (2 * q') * Real.sin φ ^ (2 * r' + 2 * s' + 1 + 2)) *
              (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ ^ (2 * r') * Real.sin ψ ^ (2 * s' + 2))) * hth_s +
            (1 / (2 * Real.pi ^ 2) *
              (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * p') * Real.sin θ ^ (2 * q' + 2 * r' + 2 * s' + 2)) *
              (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ ^ (2 * r') * Real.sin ψ ^ (2 * s' + 2))) * hph_s' +
            (1 / (2 * Real.pi ^ 2) *
              (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * p') * Real.sin θ ^ (2 * q' + 2 * r' + 2 * s' + 2)) *
              (∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ (2 * q') * Real.sin φ ^ (2 * r' + 2 * s' + 1))) * hps_s'
      have hpos : (0 : ℝ) < ((2 * N + 4 : ℕ) : ℝ) := by positivity
      change M (2 * p) (2 * q) (2 * r) (2 * s) = S (2 * p) (2 * q) (2 * r) (2 * s)
      by_cases hp : 0 < p
      · obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
        have hih : M (2 * p') (2 * q) (2 * r) (2 * s) = S (2 * p') (2 * q) (2 * r) (2 * s) :=
          ih p' q r s (by omega)
        have hm := (hM_step p' q r s).1
        have hs' := (hS_step p' q r s).1
        have hN_eq : p' + q + r + s = N := by omega
        have hp_eq : 2 * (p' + 1) = 2 * p' + 2 := by omega
        rw [hN_eq] at hm hs'; rw [hp_eq]; nlinarith
      · by_cases hq : 0 < q
        · obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
          have hih : M (2 * p) (2 * q') (2 * r) (2 * s) = S (2 * p) (2 * q') (2 * r) (2 * s) :=
            ih p q' r s (by omega)
          have hm := (hM_step p q' r s).2.1
          have hs' := (hS_step p q' r s).2.1
          have hN_eq : p + q' + r + s = N := by omega
          have hq_eq : 2 * (q' + 1) = 2 * q' + 2 := by omega
          rw [hN_eq] at hm hs'; rw [hq_eq]; nlinarith
        · by_cases hr : 0 < r
          · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
            have hih : M (2 * p) (2 * q) (2 * r') (2 * s) = S (2 * p) (2 * q) (2 * r') (2 * s) :=
              ih p q r' s (by omega)
            have hm := (hM_step p q r' s).2.2.1
            have hs' := (hS_step p q r' s).2.2.1
            have hN_eq : p + q + r' + s = N := by omega
            have hr_eq : 2 * (r' + 1) = 2 * r' + 2 := by omega
            rw [hN_eq] at hm hs'; rw [hr_eq]; nlinarith
          · have hs : 0 < s := by omega
            obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
            have hih : M (2 * p) (2 * q) (2 * r) (2 * s') = S (2 * p) (2 * q) (2 * r) (2 * s') :=
              ih p q r s' (by omega)
            have hm := (hM_step p q r s').2.2.2
            have hs' := (hS_step p q r s').2.2.2
            have hN_eq : p + q + r + s' = N := by omega
            have hs_eq : 2 * (s' + 1) = 2 * s' + 2 := by omega
            rw [hN_eq] at hm hs'; rw [hs_eq]; nlinarith
  · have hodd : Odd a ∨ Odd b ∨ Odd c ∨ Odd d := by
      simp only [Nat.not_even_iff_odd, not_and_or] at heven ⊢; exact heven
    rw [su2Haar_odd_monomial_zero a b c d hodd, sphInt_monomial]
    rcases hodd with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [integral_cos_odd_zero_pi]; ring
    · rw [integral_cos_odd_zero_pi]; ring
    · rw [integral_cos_odd_zero_two_pi]; ring
    · rw [integral_sin_odd_zero_two_pi]; ring

private lemma sphInt_abs_le {F : SU2 → ℝ} (hF : Continuous F) {M : ℝ} (hM : ∀ u, |F u| ≤ M) :
    |sphInt F| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1)
  have h1 : ∀ θ φ : ℝ, |∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ)| ≤ M * (2 * Real.pi) := fun θ φ => by
    have hcont : Continuous (fun ψ => F (su2Sph θ φ ψ)) :=
      hF.comp (continuous_su2Sph.comp ((continuous_const (y := (θ, φ))).prodMk continuous_id))
    calc |∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ)|
        ≤ ∫ ψ in (0 : ℝ)..(2 * Real.pi), |F (su2Sph θ φ ψ)| :=
          intervalIntegral.abs_integral_le_integral_abs (by positivity)
      _ ≤ ∫ _ψ in (0 : ℝ)..(2 * Real.pi), M :=
          intervalIntegral.integral_mono_on (by positivity) (hcont.abs.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) fun ψ _ => hM _
      _ = M * (2 * Real.pi) := by simp [mul_comm]
  have hcont_psi : Continuous (fun p : ℝ × ℝ => ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph p.1 p.2 ψ)) := by
    have hcomp : Continuous (Function.uncurry fun (p : ℝ × ℝ) (ψ : ℝ) => F (su2Sph p.1 p.2 ψ)) :=
      hF.comp continuous_su2Sph
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcomp 0 (2 * Real.pi)
  have h2 : ∀ θ : ℝ, |∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ)| ≤ M * (4 * Real.pi) := fun θ => by
    have hc : Continuous (fun φ => Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ)) :=
      Real.continuous_sin.mul (hcont_psi.comp (continuous_const.prodMk continuous_id))
    have hsin : ∫ φ in (0 : ℝ)..Real.pi, (M * (2 * Real.pi)) * Real.sin φ = M * (4 * Real.pi) := by
      rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_pi, Real.cos_zero]; ring
    rw [← hsin]
    calc |∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ)|
        ≤ ∫ φ in (0 : ℝ)..Real.pi, |Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ)| :=
          intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
      _ ≤ ∫ φ in (0 : ℝ)..Real.pi, (M * (2 * Real.pi)) * Real.sin φ :=
          intervalIntegral.integral_mono_on Real.pi_pos.le (hc.abs.intervalIntegrable _ _)
            ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _) fun φ hφ => by
              rw [abs_mul, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hφ)]
              nlinarith [h1 θ φ, Real.sin_nonneg_of_mem_Icc hφ]
  have hcont_phi : Continuous (fun θ : ℝ => ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ)) := by
    have hcomp : Continuous (Function.uncurry fun (θ φ : ℝ) => Real.sin φ *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ)) :=
      (Real.continuous_sin.comp continuous_snd).mul hcont_psi
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcomp 0 Real.pi
  have hth2 : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 = Real.pi / 2 := by simp
  unfold sphInt
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi ^ 2))]
  have hc_th : Continuous (fun θ => Real.sin θ ^ 2 *
      ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ)) :=
    (by fun_prop : Continuous (fun θ => Real.sin θ ^ 2)).mul hcont_phi
  have h3 : |∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 *
      ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ)| ≤
      M * (2 * Real.pi ^ 2) := by
    calc |∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 *
          ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ)|
        ≤ ∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ ^ 2 *
          ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ)| :=
          intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
      _ ≤ ∫ θ in (0 : ℝ)..Real.pi, (M * (4 * Real.pi)) * Real.sin θ ^ 2 :=
          intervalIntegral.integral_mono_on Real.pi_pos.le (hc_th.abs.intervalIntegrable _ _)
            ((by fun_prop : Continuous (fun θ => (M * (4 * Real.pi)) * Real.sin θ ^ 2)).intervalIntegrable _ _) fun θ _ => by
              rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
              nlinarith [h2 θ, sq_nonneg (Real.sin θ)]
      _ = M * (4 * Real.pi) * (Real.pi / 2) := by rw [intervalIntegral.integral_const_mul, hth2]
      _ = M * (2 * Real.pi ^ 2) := by ring
  calc (1 / (2 * Real.pi ^ 2)) *
        |∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 *
          ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ)|
      ≤ (1 / (2 * Real.pi ^ 2)) * (M * (2 * Real.pi ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = M := by field_simp [Real.pi_ne_zero]

private lemma sphInt_add {F G : SU2 → ℝ} (hF : Continuous F) (hG : Continuous G) :
    sphInt (fun u => F u + G u) = sphInt F + sphInt G := by
  unfold sphInt
  have hcont : ∀ H : SU2 → ℝ, Continuous H →
      Continuous (fun p : ℝ × ℝ => ∫ ψ in (0 : ℝ)..(2 * Real.pi), H (su2Sph p.1 p.2 ψ)) := fun H hH => by
    have hc : Continuous (Function.uncurry fun (p : ℝ × ℝ) (ψ : ℝ) => H (su2Sph p.1 p.2 ψ)) :=
      hH.comp continuous_su2Sph
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 (2 * Real.pi)
  have hpsi : ∀ θ φ : ℝ,
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), (F (su2Sph θ φ ψ) + G (su2Sph θ φ ψ))) =
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ)) +
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), G (su2Sph θ φ ψ)) := fun θ φ => by
    have hcF : Continuous (fun ψ => F (su2Sph θ φ ψ)) :=
      hF.comp (continuous_su2Sph.comp ((continuous_const (y := (θ, φ))).prodMk continuous_id))
    have hcG : Continuous (fun ψ => G (su2Sph θ φ ψ)) :=
      hG.comp (continuous_su2Sph.comp ((continuous_const (y := (θ, φ))).prodMk continuous_id))
    exact intervalIntegral.integral_add (hcF.intervalIntegrable _ _) (hcG.intervalIntegrable _ _)
  simp_rw [hpsi, mul_add]
  have hphi : ∀ θ : ℝ,
      (∫ φ in (0 : ℝ)..Real.pi, ((Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ)) +
        (Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), G (su2Sph θ φ ψ)))) =
      (∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ)) +
      (∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), G (su2Sph θ φ ψ)) := fun θ => by
    have hcF : Continuous (fun φ => Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ)) :=
      Real.continuous_sin.mul ((hcont F hF).comp ((continuous_const (y := θ)).prodMk continuous_id))
    have hcG : Continuous (fun φ => Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), G (su2Sph θ φ ψ)) :=
      Real.continuous_sin.mul ((hcont G hG).comp ((continuous_const (y := θ)).prodMk continuous_id))
    exact intervalIntegral.integral_add (hcF.intervalIntegrable (μ := volume) 0 Real.pi)
      (hcG.intervalIntegrable (μ := volume) 0 Real.pi)
  simp_rw [hphi, mul_add]
  have hcont2 : ∀ H : SU2 → ℝ, Continuous H →
      Continuous (fun θ : ℝ => ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), H (su2Sph θ φ ψ)) := fun H hH => by
    have hc : Continuous (Function.uncurry fun (θ φ : ℝ) => Real.sin φ *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), H (su2Sph θ φ ψ)) :=
      (Real.continuous_sin.comp continuous_snd).mul (hcont H hH)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 Real.pi
  have hcF2 : Continuous (fun θ => Real.sin θ ^ 2 * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ)) :=
    (by fun_prop : Continuous (fun θ => Real.sin θ ^ 2)).mul (hcont2 F hF)
  have hcG2 : Continuous (fun θ => Real.sin θ ^ 2 * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), G (su2Sph θ φ ψ)) :=
    (by fun_prop : Continuous (fun θ => Real.sin θ ^ 2)).mul (hcont2 G hG)
  rw [intervalIntegral.integral_add (hcF2.intervalIntegrable _ _) (hcG2.intervalIntegrable _ _), mul_add]

private lemma sphInt_const_mul (c : ℝ) (F : SU2 → ℝ) :
    sphInt (fun u => c * F u) = c * sphInt F := by
  unfold sphInt
  have h1 : ∀ θ φ : ℝ, ∫ ψ in (0 : ℝ)..(2 * Real.pi), c * F (su2Sph θ φ ψ) =
      c * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ) := fun θ φ => intervalIntegral.integral_const_mul _ _
  have h2 : ∀ θ : ℝ, ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * (c * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ)) =
      c * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ) := fun θ => by
    rw [show (fun φ => Real.sin φ * (c * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ))) =
      fun φ => c * (Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ)) by funext φ; ring,
      intervalIntegral.integral_const_mul]
  have h3 : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * (c * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ)) =
      c * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ) := by
    rw [show (fun θ => Real.sin θ ^ 2 * (c * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ))) =
      fun θ => c * (Real.sin θ ^ 2 * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (su2Sph θ φ ψ)) by funext θ; ring,
      intervalIntegral.integral_const_mul]
  simp_rw [h1, h2]; rw [h3]; ring

/-- **Exact Spherical-Coordinate Integration Formula on `su2Haar`:**
For EVERY continuous function `F : SU2 → ℝ`,
`∫ u : SU2, F u ∂su2Haar = sphInt F`! -/
theorem su2Haar_sph_eq {F : SU2 → ℝ} (hF : Continuous F) :
    ∫ u : SU2, F u ∂su2Haar = sphInt F := by
  let c : Fin 4 → C(SU2, ℝ) := fun k => ⟨fun u => u.1 k, continuous_su2_coord k⟩
  let monSet : Set C(SU2, ℝ) :=
    {m | ∃ a b c' d : ℕ, m = c 0 ^ a * c 1 ^ b * c 2 ^ c' * c 3 ^ d}
  let spanMod : Submodule ℝ C(SU2, ℝ) := Submodule.span ℝ monSet
  have hmul_mem : ∀ f ∈ spanMod, ∀ g ∈ spanMod, f * g ∈ spanMod := by
    intro f hf
    refine Submodule.span_induction (p := fun f _ => ∀ g ∈ spanMod, f * g ∈ spanMod) ?_ ?_ ?_ ?_ hf
    · rintro m ⟨a1, b1, c1, d1, rfl⟩ g hg
      refine Submodule.span_induction (p := fun g _ => (c 0 ^ a1 * c 1 ^ b1 * c 2 ^ c1 * c 3 ^ d1) * g ∈ spanMod)
        ?_ ?_ ?_ ?_ hg
      · rintro m2 ⟨a2, b2, c2, d2, rfl⟩
        refine Submodule.subset_span ⟨a1 + a2, b1 + b2, c1 + c2, d1 + d2, ?_⟩
        ext u; simp only [FunLike.coe_mul, FunLike.coe_pow, Pi.mul_apply, Pi.pow_apply, pow_add]; ring
      · simp
      · intro x y _ _ hx hy; rw [mul_add]; exact spanMod.add_mem hx hy
      · intro r x _ hx; rw [mul_smul_comm]; exact spanMod.smul_mem r hx
    · intro g _; simp
    · intro x y _ _ hx hy g hg; rw [add_mul]; exact spanMod.add_mem (hx g hg) (hy g hg)
    · intro r x _ hx g hg; rw [smul_mul_assoc]; exact spanMod.smul_mem r (hx g hg)
  have hone_mem : (1 : C(SU2, ℝ)) ∈ spanMod :=
    Submodule.subset_span ⟨0, 0, 0, 0, by ext u; simp⟩
  let A : Subalgebra ℝ C(SU2, ℝ) :=
    { carrier := spanMod
      one_mem' := hone_mem
      mul_mem' := fun {x y} hx hy => hmul_mem x hx y hy
      add_mem' := fun {x y} hx hy => spanMod.add_mem hx hy
      zero_mem' := spanMod.zero_mem
      algebraMap_mem' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact spanMod.smul_mem r hone_mem }
  have hsep : A.SeparatesPoints := by
    intro u v huv
    have hne : ∃ k : Fin 4, u.1 k ≠ v.1 k := by
      by_contra hall; push Not at hall
      exact huv (Subtype.ext (funext hall))
    obtain ⟨k, hk⟩ := hne
    refine ⟨c k, ⟨c k, ?_, rfl⟩, hk⟩
    fin_cases k
    · exact Submodule.subset_span ⟨1, 0, 0, 0, by ext w; simp⟩
    · exact Submodule.subset_span ⟨0, 1, 0, 0, by ext w; simp⟩
    · exact Submodule.subset_span ⟨0, 0, 1, 0, by ext w; simp⟩
    · exact Submodule.subset_span ⟨0, 0, 0, 1, by ext w; simp⟩
  have hdense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hagree_A : ∀ g ∈ A, ∫ u : SU2, g u ∂su2Haar = sphInt g := by
    intro g hg
    change g ∈ spanMod at hg
    refine Submodule.span_induction (p := fun (g : C(SU2, ℝ)) _ => ∫ u : SU2, g u ∂su2Haar = sphInt g) ?_ ?_ ?_ ?_ hg
    · rintro m ⟨a, b, c', d, rfl⟩
      change ∫ u : SU2, u.1 0 ^ a * u.1 1 ^ b * u.1 2 ^ c' * u.1 3 ^ d ∂su2Haar =
        sphInt (fun u : SU2 => u.1 0 ^ a * u.1 1 ^ b * u.1 2 ^ c' * u.1 3 ^ d)
      exact su2Haar_eq_sphInt_monomial a b c' d
    · have h0 : sphInt (0 : SU2 → ℝ) = 0 := by unfold sphInt; simp
      simpa using h0.symm
    · intro x y _ _ hx hy
      have hL : ∫ u : SU2, (x + y) u ∂su2Haar = (∫ u : SU2, x u ∂su2Haar) + ∫ u : SU2, y u ∂su2Haar :=
        integral_add (x.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (y.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      have hR : sphInt (fun u => (x + y) u) = sphInt x + sphInt y := sphInt_add x.continuous y.continuous
      change ∫ u : SU2, (x + y) u ∂su2Haar = sphInt (fun u => (x + y) u)
      linarith
    · intro r x _ hx
      have hL : ∫ u : SU2, (r • x) u ∂su2Haar = r * ∫ u : SU2, x u ∂su2Haar :=
        integral_const_mul r (fun u => x u)
      have hR : sphInt (fun u => (r • x) u) = r * sphInt x := sphInt_const_mul r x
      change ∫ u : SU2, (r • x) u ∂su2Haar = sphInt (fun u => (r • x) u)
      rw [hL, hR, hx]
  let Fc : C(SU2, ℝ) := ⟨F, hF⟩
  have hmem : Fc ∈ closure (A : Set C(SU2, ℝ)) := by
    have : Fc ∈ A.topologicalClosure := by rw [hdense]; trivial
    exact this
  have hclose : ∀ ε > 0, |∫ u : SU2, F u ∂su2Haar - sphInt F| ≤ 2 * ε := by
    intro ε hε
    obtain ⟨g, hgA, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
    have hpt : ∀ u : SU2, |F u - g u| ≤ ε := fun u => by
      have := ContinuousMap.dist_apply_le_dist u (f := Fc) (g := g)
      rw [Real.dist_eq] at this
      exact this.trans hdist.le
    have h1 : |(∫ u : SU2, F u ∂su2Haar) - ∫ u : SU2, g u ∂su2Haar| ≤ ε := by
      rw [← integral_sub (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      calc |∫ u : SU2, (F u - g u) ∂su2Haar| ≤ ∫ u : SU2, |F u - g u| ∂su2Haar := abs_integral_le_integral_abs
        _ ≤ ∫ _u : SU2, ε ∂su2Haar := integral_mono
            ((hF.sub g.continuous).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const ε) hpt
        _ = ε := by simp [integral_const]
    have h2 : |sphInt F - sphInt g| ≤ ε := by
      have hsub : sphInt (fun u => F u - g u) = sphInt F - sphInt g := by
        have hadd := sphInt_add hF (g.continuous.neg)
        have hneg : sphInt (fun u => -g u) = -sphInt g := by
          simpa using sphInt_const_mul (-1) g
        have hrew : (fun u => F u - g u) = fun u => F u + (-⇑g) u := by funext u; simp [sub_eq_add_neg]
        rw [hrew, hadd]
        have hneg' : sphInt (-⇑g) = -sphInt g := hneg
        rw [hneg']; ring
      rw [← hsub]
      exact sphInt_abs_le (hF.sub g.continuous) hpt
    have hg_eq := hagree_A g hgA
    calc |(∫ u : SU2, F u ∂su2Haar) - sphInt F|
        = |((∫ u : SU2, F u ∂su2Haar) - ∫ u : SU2, g u ∂su2Haar) + (sphInt g - sphInt F)| := by
          rw [hg_eq]; ring_nf
      _ ≤ |(∫ u : SU2, F u ∂su2Haar) - ∫ u : SU2, g u ∂su2Haar| + |sphInt g - sphInt F| := abs_add_le _ _
      _ = |(∫ u : SU2, F u ∂su2Haar) - ∫ u : SU2, g u ∂su2Haar| + |sphInt F - sphInt g| := by
          rw [abs_sub_comm (sphInt g) (sphInt F)]
      _ ≤ ε + ε := add_le_add h1 h2
      _ = 2 * ε := by ring
  by_contra hne
  have hpos : 0 < |∫ u : SU2, F u ∂su2Haar - sphInt F| := abs_pos.mpr (sub_ne_zero.mpr hne)
  linarith [hclose (|∫ u : SU2, F u ∂su2Haar - sphInt F| / 3) (by positivity)]

end SphericalHaar

/-! ## Part 3: Smooth vMF Mollification & Sharp `su2_vmf_poincare_three_lip` (`λ₁ ≥ 3`, Zero `C¹`) -/

section VMFPoincareThree

private lemma su2Z_pos (V : Fin 4 → ℝ) : 0 < su2Z V := by
  unfold su2Z
  have hM : ∀ u : SU2, Real.exp (-Real.sqrt (qnormSq V)) ≤ Real.exp (qdot u.1 V) := fun u => by
    apply Real.exp_monotone
    have hsq : (qdot u.1 V) ^ 2 ≤ qnormSq V := by simpa [qnormSq_su2] using qdot_sq_le u.1 V
    exact neg_le_of_abs_le ((Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg V)).mpr (by rwa [sq_abs]))
  have hle := integral_mono (integrable_const (μ := su2Haar) (Real.exp (-Real.sqrt (qnormSq V))))
    ((continuous_qdot_su2 V).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hM
  rw [integral_const, probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

private lemma su2Z_scale_unit (M : ℝ) (x : SU2) :
    su2Z (fun k => M * x.1 k) = su2Z (fun k => M * e0Vec k) := by
  unfold su2Z
  rw [← integral_su2Haar_mul_right x (fun u => Real.exp (qdot u.1 (fun k => M * x.1 k)))]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  congr 1
  have h1 : qdot (u * x).1 (fun k => M * x.1 k) = M * qdot (u * x).1 x.1 := by unfold qdot; ring
  have h2 : qdot (u * x).1 x.1 = u.1 0 := by
    rw [qdot_su2_eq_normTrace_mul_inv, mul_inv_cancel_right]; rfl
  have h3 : qdot u.1 (fun k => M * e0Vec k) = M * u.1 0 := by unfold qdot e0Vec; simp; ring
  rw [h1, h2, h3]

/-- Exact vMF heat-kernel mollification on `SU(2)`: `F_M(x) = su2Expect (M • x) f`. -/
def su2Mollify (M : ℝ) (f : SU2 → ℝ) (x : SU2) : ℝ :=
  su2Expect (fun k => M * x.1 k) f

/-- Ambient `ℝ⁴` extension of `su2Mollify M f`: `C^∞` on all of `ℝ⁴` with constant denominator `su2Z (M • e0)`. -/
private def su2MollifyExt (M : ℝ) (f : SU2 → ℝ) (y : Fin 4 → ℝ) : ℝ :=
  (∫ u : SU2, f u * Real.exp (M * qdot u.1 y) ∂su2Haar) / su2Z (fun k => M * e0Vec k)

private def su2MollifyGrad (M : ℝ) (f : SU2 → ℝ) (y : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  (∫ u : SU2, f u * (M * u.1 k) * Real.exp (M * qdot u.1 y) ∂su2Haar) / su2Z (fun k => M * e0Vec k)

private lemma su2Mollify_eq_ext (M : ℝ) (f : SU2 → ℝ) (x : SU2) :
    su2Mollify M f x = su2MollifyExt M f x.1 := by
  unfold su2Mollify su2Expect su2MollifyExt
  rw [su2Z_scale_unit M x]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  have hq : qdot u.1 (fun k => M * x.1 k) = M * qdot u.1 x.1 := by unfold qdot; ring
  rw [hq]

private lemma su2Mollify_eq_conv (M : ℝ) (f : SU2 → ℝ) (x : SU2) :
    su2Mollify M f x = su2Expect (fun k => M * e0Vec k) (fun u => f (u * x)) := by
  unfold su2Mollify su2Expect
  rw [su2Z_scale_unit M x]
  congr 1
  rw [← integral_su2Haar_mul_right x (fun u => f u * Real.exp (qdot u.1 (fun k => M * x.1 k)))]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  have h1 : qdot (u * x).1 (fun k => M * x.1 k) = M * qdot (u * x).1 x.1 := by unfold qdot; ring
  have h2 : qdot (u * x).1 x.1 = u.1 0 := by
    rw [qdot_su2_eq_normTrace_mul_inv, mul_inv_cancel_right]; rfl
  have h3 : qdot u.1 (fun k => M * e0Vec k) = M * u.1 0 := by unfold qdot e0Vec; simp; ring
  rw [h1, h2, h3]

private lemma su2ChordDist_mul_right (p q a : SU2) : su2ChordDist (p * a) (q * a) = su2ChordDist p q := by
  unfold su2ChordDist su2ChordSq
  have ha := a.2
  have hq : qnormSq ((p * a).1 - (q * a).1) = qnormSq (p.1 - q.1) := by
    unfold qnormSq qdot; simp only [Pi.sub_apply]
    change (SU2.qmul p.1 a.1 0 - SU2.qmul q.1 a.1 0) * (SU2.qmul p.1 a.1 0 - SU2.qmul q.1 a.1 0) +
        (SU2.qmul p.1 a.1 1 - SU2.qmul q.1 a.1 1) * (SU2.qmul p.1 a.1 1 - SU2.qmul q.1 a.1 1) +
        (SU2.qmul p.1 a.1 2 - SU2.qmul q.1 a.1 2) * (SU2.qmul p.1 a.1 2 - SU2.qmul q.1 a.1 2) +
        (SU2.qmul p.1 a.1 3 - SU2.qmul q.1 a.1 3) * (SU2.qmul p.1 a.1 3 - SU2.qmul q.1 a.1 3) = _
    simp only [SU2.qmul]
    linear_combination ((p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2 + (p.1 2 - q.1 2) ^ 2 + (p.1 3 - q.1 3) ^ 2) * ha
  rw [hq]

private lemma su2ChordDist_mul_left (a p q : SU2) : su2ChordDist (a * p) (a * q) = su2ChordDist p q := by
  unfold su2ChordDist su2ChordSq
  have ha := a.2
  have hq : qnormSq ((a * p).1 - (a * q).1) = qnormSq (p.1 - q.1) := by
    unfold qnormSq qdot; simp only [Pi.sub_apply]
    change (SU2.qmul a.1 p.1 0 - SU2.qmul a.1 q.1 0) * (SU2.qmul a.1 p.1 0 - SU2.qmul a.1 q.1 0) +
        (SU2.qmul a.1 p.1 1 - SU2.qmul a.1 q.1 1) * (SU2.qmul a.1 p.1 1 - SU2.qmul a.1 q.1 1) +
        (SU2.qmul a.1 p.1 2 - SU2.qmul a.1 q.1 2) * (SU2.qmul a.1 p.1 2 - SU2.qmul a.1 q.1 2) +
        (SU2.qmul a.1 p.1 3 - SU2.qmul a.1 q.1 3) * (SU2.qmul a.1 p.1 3 - SU2.qmul a.1 q.1 3) = _
    simp only [SU2.qmul]
    linear_combination ((p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2 + (p.1 2 - q.1 2) ^ 2 + (p.1 3 - q.1 3) ^ 2) * ha
  rw [hq]

private lemma continuous_of_isChordalLip1_local {f : SU2 → ℝ} (hf : IsChordalLip1 f) : Continuous f := by
  rw [Metric.continuous_iff]
  intro u ε hε
  have hcd : Continuous (fun v : SU2 => su2ChordDist u v) := by
    unfold su2ChordDist su2ChordSq
    have hq : Continuous (fun v : SU2 => qnormSq (u.1 - v.1)) := by
      unfold qnormSq qdot; simp only [Pi.sub_apply]
      have hc : ∀ k : Fin 4, Continuous (fun v : SU2 => (u.1 k - v.1 k) * (u.1 k - v.1 k)) := fun k =>
        (continuous_const.sub (continuous_su2_coord k)).mul (continuous_const.sub (continuous_su2_coord k))
      exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)
    exact Real.continuous_sqrt.comp hq
  have h0 : su2ChordDist u u = 0 := by unfold su2ChordDist su2ChordSq qnormSq qdot; simp
  have hnhds : {v : SU2 | su2ChordDist u v < ε} ∈ 𝓝 u :=
    (isOpen_lt hcd continuous_const).mem_nhds (by simpa [h0] using hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨δ, hδ, fun v hv => ?_⟩
  rw [Real.dist_eq]
  have hsym : su2ChordDist v u = su2ChordDist u v := by
    unfold su2ChordDist su2ChordSq; congr 1
    unfold qnormSq qdot; simp only [Pi.sub_apply]; ring
  exact (hf v u).trans_lt (by rw [hsym]; exact hball hv)

private lemma su2Mollify_isChordalLip1 (M : ℝ) {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    IsChordalLip1 (su2Mollify M f) := by
  intro x y
  rw [su2Mollify_eq_conv, su2Mollify_eq_conv]
  set V : Fin 4 → ℝ := fun k => M * e0Vec k
  have hZ : 0 < su2Z V := su2Z_pos V
  have hf_cont : Continuous f := continuous_of_isChordalLip1_local hf
  unfold su2Expect
  rw [← sub_div, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  have hi1 : Integrable (fun u : SU2 => f (u * x) * Real.exp (qdot u.1 V)) su2Haar :=
    ((hf_cont.comp (continuous_id.mul continuous_const)).mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun u : SU2 => f (u * y) * Real.exp (qdot u.1 V)) su2Haar :=
    ((hf_cont.comp (continuous_id.mul continuous_const)).mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub hi1 hi2,
    show (fun u : SU2 => f (u * x) * Real.exp (qdot u.1 V) - f (u * y) * Real.exp (qdot u.1 V)) =
      fun u => (f (u * x) - f (u * y)) * Real.exp (qdot u.1 V) by funext u; ring]
  calc |∫ u : SU2, (f (u * x) - f (u * y)) * Real.exp (qdot u.1 V) ∂su2Haar|
      ≤ ∫ u : SU2, |(f (u * x) - f (u * y)) * Real.exp (qdot u.1 V)| ∂su2Haar := abs_integral_le_integral_abs
    _ ≤ ∫ u : SU2, su2ChordDist x y * Real.exp (qdot u.1 V) ∂su2Haar :=
        integral_mono
          ((((hf_cont.comp (continuous_id.mul continuous_const)).sub
            (hf_cont.comp (continuous_id.mul continuous_const))).mul
            (continuous_qdot_su2 V).rexp).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((continuous_const.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          fun u => by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            simpa [su2ChordDist_mul_left] using hf (u * x) (u * y)
    _ = su2ChordDist x y * su2Z V := by unfold su2Z; rw [integral_const_mul]

/-- Uniform approximation `|su2Mollify M f x - f x| ≤ √(3 / M)` for all `M > 0`, `IsChordalLip1 f`. -/
private lemma su2Mollify_approx {M : ℝ} (hM : 0 < M) {f : SU2 → ℝ} (hf : IsChordalLip1 f) (x : SU2) :
    |su2Mollify M f x - f x| ≤ Real.sqrt (3 / M) := by
  rw [su2Mollify_eq_conv]
  set V : Fin 4 → ℝ := fun k => M * e0Vec k
  have hZ : 0 < su2Z V := su2Z_pos V
  have hf_cont : Continuous f := continuous_of_isChordalLip1_local hf
  have hconst : f x = su2Expect V (fun _ => f x) := by
    unfold su2Expect; rw [integral_const_mul]; exact (mul_div_cancel_right₀ _ hZ.ne').symm
  rw [hconst]; unfold su2Expect
  rw [← sub_div, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  have hi1 : Integrable (fun u : SU2 => f (u * x) * Real.exp (qdot u.1 V)) su2Haar :=
    ((hf_cont.comp (continuous_id.mul continuous_const)).mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun u : SU2 => f x * Real.exp (qdot u.1 V)) su2Haar :=
    (continuous_const.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub hi1 hi2,
    show (fun u : SU2 => f (u * x) * Real.exp (qdot u.1 V) - f x * Real.exp (qdot u.1 V)) =
      fun u => (f (u * x) - f x) * Real.exp (qdot u.1 V) by funext u; ring]
  have hchord : ∀ u : SU2, |f (u * x) - f x| ≤ su2ChordDist u 1 := fun u => by
    have h1 := hf (u * x) (1 * x)
    rw [su2ChordDist_mul_right, one_mul] at h1
    exact h1
  have hcd_cont : Continuous (fun u : SU2 => su2ChordDist u 1) := by
    unfold su2ChordDist su2ChordSq
    have hq : Continuous (fun u : SU2 => qnormSq (u.1 - (1 : SU2).1)) := by
      unfold qnormSq qdot; simp only [Pi.sub_apply]
      have hc : ∀ k : Fin 4, Continuous (fun u : SU2 => (u.1 k - (1 : SU2).1 k) * (u.1 k - (1 : SU2).1 k)) := fun k =>
        ((continuous_su2_coord k).sub continuous_const).mul ((continuous_su2_coord k).sub continuous_const)
      exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)
    exact Real.continuous_sqrt.comp hq
  -- By Cauchy-Schwarz: (∫ d(u, 1) e^{qdot})² ≤ (∫ d(u, 1)² e^{qdot}) * su2Z V
  have hI1 : |∫ u : SU2, (f (u * x) - f x) * Real.exp (qdot u.1 V) ∂su2Haar| ≤
      ∫ u : SU2, su2ChordDist u 1 * Real.exp (qdot u.1 V) ∂su2Haar := by
    calc |∫ u : SU2, (f (u * x) - f x) * Real.exp (qdot u.1 V) ∂su2Haar|
        ≤ ∫ u : SU2, |(f (u * x) - f x) * Real.exp (qdot u.1 V)| ∂su2Haar := abs_integral_le_integral_abs
      _ ≤ ∫ u : SU2, su2ChordDist u 1 * Real.exp (qdot u.1 V) ∂su2Haar :=
          integral_mono
            ((((hf_cont.comp (continuous_id.mul continuous_const)).sub continuous_const).mul
              (continuous_qdot_su2 V).rexp).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            ((hcd_cont.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            fun u => by
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul_of_nonneg_right (hchord u) (Real.exp_pos _).le
  set I1 : ℝ := ∫ u : SU2, su2ChordDist u 1 * Real.exp (qdot u.1 V) ∂su2Haar
  set I2 : ℝ := ∫ u : SU2, su2ChordSq u 1 * Real.exp (qdot u.1 V) ∂su2Haar
  have hcs : I1 ^ 2 ≤ I2 * su2Z V := by
    have hnn : ∀ t : ℝ, 0 ≤ t ^ 2 * su2Z V - 2 * t * I1 + I2 := fun t => by
      have h0 : 0 ≤ ∫ u : SU2, (t - su2ChordDist u 1) ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar :=
        integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      have hpt : (fun u : SU2 => (t - su2ChordDist u 1) ^ 2 * Real.exp (qdot u.1 V)) =
          fun u => (t ^ 2 * Real.exp (qdot u.1 V) - 2 * t * (su2ChordDist u 1 * Real.exp (qdot u.1 V))) +
            su2ChordSq u 1 * Real.exp (qdot u.1 V) := by
        funext u; have hsq : su2ChordDist u 1 ^ 2 = su2ChordSq u 1 := Real.sq_sqrt (qnormSq_nonneg _)
        linear_combination (Real.exp (qdot u.1 V)) * hsq
      rw [hpt] at h0
      have hiA : Integrable (fun u : SU2 => t ^ 2 * Real.exp (qdot u.1 V)) su2Haar :=
        (continuous_const.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hiB : Integrable (fun u : SU2 => 2 * t * (su2ChordDist u 1 * Real.exp (qdot u.1 V))) su2Haar :=
        (continuous_const.mul (hcd_cont.mul (continuous_qdot_su2 V).rexp)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hiC : Integrable (fun u : SU2 => su2ChordSq u 1 * Real.exp (qdot u.1 V)) su2Haar := by
        have hsq_eq : ∀ u : SU2, su2ChordSq u 1 = 2 * (1 - u.1 0) := fun u => by
          unfold su2ChordSq qnormSq qdot
          have hu := u.2
          simp only [Pi.sub_apply]
          have h10 : (1 : SU2).1 0 = 1 := rfl
          have h11 : (1 : SU2).1 1 = 0 := rfl
          have h12 : (1 : SU2).1 2 = 0 := rfl
          have h13 : (1 : SU2).1 3 = 0 := rfl
          rw [h10, h11, h12, h13]; linear_combination hu
        simp_rw [hsq_eq]
        exact ((continuous_const.mul (continuous_const.sub (continuous_su2_coord 0))).mul
          (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hiAB : Integrable (fun u : SU2 => t ^ 2 * Real.exp (qdot u.1 V) -
          2 * t * (su2ChordDist u 1 * Real.exp (qdot u.1 V))) su2Haar := hiA.sub hiB
      rw [integral_add hiAB hiC, integral_sub hiA hiB, integral_const_mul, integral_const_mul] at h0
      exact h0
    have := hnn (I1 / su2Z V)
    have hZne : su2Z V ≠ 0 := hZ.ne'
    have hrew : (I1 / su2Z V) ^ 2 * su2Z V - 2 * (I1 / su2Z V) * I1 + I2 = (I2 * su2Z V - I1 ^ 2) / su2Z V := by
      field_simp [hZne]; ring
    rw [hrew, div_nonneg_iff] at this
    rcases this with ⟨h, _⟩ | ⟨_, h⟩
    · linarith
    · linarith
  have hI2_eq : I2 = 2 * (1 - su2Mean M) * su2Z V := by
    dsimp only [I2]
    have hsq_eq : ∀ u : SU2, su2ChordSq u 1 = 2 * (1 - u.1 0) := fun u => by
      unfold su2ChordSq qnormSq qdot
      have hu := u.2; simp only [Pi.sub_apply]
      have h10 : (1 : SU2).1 0 = 1 := rfl
      have h11 : (1 : SU2).1 1 = 0 := rfl
      have h12 : (1 : SU2).1 2 = 0 := rfl
      have h13 : (1 : SU2).1 3 = 0 := rfl
      rw [h10, h11, h12, h13]; linear_combination hu
    simp_rw [hsq_eq, show ∀ a b : ℝ, 2 * (1 - a) * b = 2 * (b - a * b) from fun a b => by ring,
      integral_const_mul]
    have hi_e : Integrable (fun u : SU2 => Real.exp (qdot u.1 V)) su2Haar :=
      (continuous_qdot_su2 V).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_u0 : Integrable (fun u : SU2 => u.1 0 * Real.exp (qdot u.1 V)) su2Haar :=
      ((continuous_su2_coord 0).mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hi_e hi_u0]
    have hmean_def : ∫ u : SU2, u.1 0 * Real.exp (qdot u.1 V) ∂su2Haar = su2Mean M * su2Z V := by
      unfold su2Mean su2Expect; exact (div_mul_cancel₀ _ hZ.ne').symm
    change 2 * (su2Z V - ∫ u : SU2, u.1 0 * Real.exp (qdot u.1 V) ∂su2Haar) = _
    rw [hmean_def]
  have hlow := su2Mean_ge_asymptotic_lower hM
  have hI2_le : I2 ≤ (3 / M) * su2Z V := by
    rw [hI2_eq]
    have : 2 * (1 - su2Mean M) ≤ 3 / M := by
      have h2m : 2 * (3 / (2 * M)) = 3 / M := by field_simp [hM.ne']
      linarith
    exact mul_le_mul_of_nonneg_right this hZ.le
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun u => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hI1_le : I1 ≤ Real.sqrt (3 / M) * su2Z V := by
    have hsq : I1 ^ 2 ≤ (Real.sqrt (3 / M) * su2Z V) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc I1 ^ 2 ≤ I2 * su2Z V := hcs
        _ ≤ ((3 / M) * su2Z V) * su2Z V := mul_le_mul_of_nonneg_right hI2_le hZ.le
        _ = 3 / M * su2Z V ^ 2 := by ring
    have hrhs_nn : 0 ≤ Real.sqrt (3 / M) * su2Z V := by positivity
    nlinarith [sq_nonneg (Real.sqrt (3 / M) * su2Z V - I1)]
  exact hI1.trans hI1_le

/-- Differentiation of `su2MollifyExt M f` along ANY `C¹` curve `γ : ℝ → Fin 4 → ℝ`! -/
private lemma hasDerivAt_su2MollifyExt_comp (M : ℝ) {f : SU2 → ℝ} (hf : Continuous f)
    {γ γ' : ℝ → Fin 4 → ℝ} (hγ : ∀ k t, HasDerivAt (fun x => γ x k) (γ' t k) t)
    (hγ'_cont : ∀ k, Continuous (fun t => γ' t k)) (t₀ : ℝ) :
    HasDerivAt (fun t => su2MollifyExt M f (γ t)) (qdot (su2MollifyGrad M f (γ t₀)) (γ' t₀)) t₀ := by
  have hγ_cont : ∀ k, Continuous (fun t => γ t k) := fun k =>
    continuous_iff_continuousAt.mpr fun t => (hγ k t).continuousAt
  let F : ℝ → SU2 → ℝ := fun t u => f u * Real.exp (M * qdot u.1 (γ t))
  let F' : ℝ → SU2 → ℝ := fun t u => f u * (M * qdot u.1 (γ' t)) * Real.exp (M * qdot u.1 (γ t))
  obtain ⟨uM, _, huM⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.abs.continuousOn
  set Kf : ℝ := |f uM|
  have hKγ : ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ k : Fin 4, |γ t k| ≤ R ∧ |γ' t k| ≤ R := by
    have hcomp : IsCompact (Icc (t₀ - 1) (t₀ + 1)) := isCompact_Icc
    have hne : (Icc (t₀ - 1) (t₀ + 1)).Nonempty := nonempty_Icc.mpr (by linarith)
    have hbd_each : ∀ k : Fin 4, ∃ Rk : ℝ, ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), |γ t k| ≤ Rk ∧ |γ' t k| ≤ Rk := fun k => by
      obtain ⟨t1, _, ht1⟩ := hcomp.exists_isMaxOn hne (hγ_cont k).abs.continuousOn
      obtain ⟨t2, _, ht2⟩ := hcomp.exists_isMaxOn hne (hγ'_cont k).abs.continuousOn
      exact ⟨max |γ t1 k| |γ' t2 k|, fun t ht => ⟨(ht1 ht).trans (le_max_left _ _), (ht2 ht).trans (le_max_right _ _)⟩⟩
    choose Rk hRk using hbd_each
    refine ⟨max (max (Rk 0) (Rk 1)) (max (Rk 2) (Rk 3)), fun t ht k => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    have hmem : t ∈ Icc (t₀ - 1) (t₀ + 1) := ⟨by linarith, by linarith⟩
    have h1 := hRk k t hmem
    fin_cases k
    · exact ⟨h1.1.trans ((le_max_left _ _).trans (le_max_left _ _)), h1.2.trans ((le_max_left _ _).trans (le_max_left _ _))⟩
    · exact ⟨h1.1.trans ((le_max_right _ _).trans (le_max_left _ _)), h1.2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
    · exact ⟨h1.1.trans ((le_max_left _ _).trans (le_max_right _ _)), h1.2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    · exact ⟨h1.1.trans ((le_max_right _ _).trans (le_max_right _ _)), h1.2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  obtain ⟨R, hR⟩ := hKγ
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR t₀ (Metric.mem_ball_self one_pos) 0).1
  let B : ℝ := Kf * (|M| * (4 * R)) * Real.exp (|M| * (4 * R))
  have hcF : ∀ t, Continuous (F t) := fun t =>
    hf.mul ((continuous_const.mul (continuous_qdot_su2 (γ t))).rexp)
  have hcF'0 : Continuous (F' t₀) :=
    (hf.mul (continuous_const.mul (continuous_qdot_su2 (γ' t₀)))).mul
      ((continuous_const.mul (continuous_qdot_su2 (γ t₀))).rexp)
  have hdi := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := su2Haar) (F := F) (F' := F')
    (bound := fun _ => B) (Metric.ball_mem_nhds t₀ one_pos)
    (Eventually.of_forall fun t => (hcF t).aestronglyMeasurable)
    ((hcF t₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hcF'0.aestronglyMeasurable
    (Eventually.of_forall fun u t ht => by
      have hdot1 : |qdot u.1 (γ t)| ≤ 4 * R := by
        unfold qdot
        have hb := fun k => mul_le_mul (SU2.abs_coord_le_one u k) (hR t ht k).1 (abs_nonneg _) zero_le_one
        have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
        rw [← abs_mul] at h0 h1 h2 h3
        linarith [abs_add_le (u.1 0 * γ t 0 + u.1 1 * γ t 1 + u.1 2 * γ t 2) (u.1 3 * γ t 3),
          abs_add_le (u.1 0 * γ t 0 + u.1 1 * γ t 1) (u.1 2 * γ t 2),
          abs_add_le (u.1 0 * γ t 0) (u.1 1 * γ t 1)]
      have hdot2 : |qdot u.1 (γ' t)| ≤ 4 * R := by
        unfold qdot
        have hb := fun k => mul_le_mul (SU2.abs_coord_le_one u k) (hR t ht k).2 (abs_nonneg _) zero_le_one
        have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
        rw [← abs_mul] at h0 h1 h2 h3
        linarith [abs_add_le (u.1 0 * γ' t 0 + u.1 1 * γ' t 1 + u.1 2 * γ' t 2) (u.1 3 * γ' t 3),
          abs_add_le (u.1 0 * γ' t 0 + u.1 1 * γ' t 1) (u.1 2 * γ' t 2),
          abs_add_le (u.1 0 * γ' t 0) (u.1 1 * γ' t 1)]
      rw [Real.norm_eq_abs]; dsimp only [F', B]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul (mul_le_mul (huM (Set.mem_univ u))
        (mul_le_mul_of_nonneg_left hdot2 (abs_nonneg M)) (by positivity) (abs_nonneg _))
        (Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdot1 (abs_nonneg M))))
        (Real.exp_pos _).le (by positivity))
    (integrable_const B)
    (Eventually.of_forall fun u t _ => by
      have hdq : HasDerivAt (fun x => qdot u.1 (γ x)) (qdot u.1 (γ' t)) t := by
        unfold qdot
        exact ((((hγ 0 t).const_mul (u.1 0)).add ((hγ 1 t).const_mul (u.1 1))).add
          ((hγ 2 t).const_mul (u.1 2))).add ((hγ 3 t).const_mul (u.1 3))
      convert ((hdq.const_mul M).exp).const_mul (f u) using 1
      dsimp only [F']; ring)).2
  have hdiv := hdi.div_const (su2Z (fun k => M * e0Vec k))
  change HasDerivAt (fun t => (∫ u : SU2, F t u ∂su2Haar) / su2Z (fun k => M * e0Vec k))
    (qdot (su2MollifyGrad M f (γ t₀)) (γ' t₀)) t₀
  convert hdiv using 1
  rw [show qdot (su2MollifyGrad M f (γ t₀)) (γ' t₀) =
      su2MollifyGrad M f (γ t₀) 0 * γ' t₀ 0 + su2MollifyGrad M f (γ t₀) 1 * γ' t₀ 1 +
      su2MollifyGrad M f (γ t₀) 2 * γ' t₀ 2 + su2MollifyGrad M f (γ t₀) 3 * γ' t₀ 3 from rfl]
  unfold su2MollifyGrad
  have hint : ∀ k : Fin 4, Integrable (fun u : SU2 => f u * (M * u.1 k) * Real.exp (M * qdot u.1 (γ t₀))) su2Haar :=
    fun k => ((hf.mul (continuous_const.mul (continuous_su2_coord k))).mul
      ((continuous_const.mul (continuous_qdot_su2 (γ t₀))).rexp)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi01 : Integrable (fun u : SU2 => f u * (M * u.1 0) * Real.exp (M * qdot u.1 (γ t₀)) * γ' t₀ 0 +
      f u * (M * u.1 1) * Real.exp (M * qdot u.1 (γ t₀)) * γ' t₀ 1) su2Haar :=
    ((hint 0).mul_const _).add ((hint 1).mul_const _)
  have hi012 : Integrable (fun u : SU2 => (f u * (M * u.1 0) * Real.exp (M * qdot u.1 (γ t₀)) * γ' t₀ 0 +
      f u * (M * u.1 1) * Real.exp (M * qdot u.1 (γ t₀)) * γ' t₀ 1) +
      f u * (M * u.1 2) * Real.exp (M * qdot u.1 (γ t₀)) * γ' t₀ 2) su2Haar :=
    hi01.add ((hint 2).mul_const _)
  have hpt : F' t₀ = fun u =>
      ((f u * (M * u.1 0) * Real.exp (M * qdot u.1 (γ t₀)) * γ' t₀ 0 +
        f u * (M * u.1 1) * Real.exp (M * qdot u.1 (γ t₀)) * γ' t₀ 1) +
        f u * (M * u.1 2) * Real.exp (M * qdot u.1 (γ t₀)) * γ' t₀ 2) +
        f u * (M * u.1 3) * Real.exp (M * qdot u.1 (γ t₀)) * γ' t₀ 3 := by
    funext u; dsimp only [F']
    rw [show qdot u.1 (γ' t₀) = u.1 0 * γ' t₀ 0 + u.1 1 * γ' t₀ 1 + u.1 2 * γ' t₀ 2 + u.1 3 * γ' t₀ 3 from rfl]
    ring
  rw [hpt]; dsimp only
  rw [integral_add hi012 ((hint 3).mul_const _), integral_add hi01 ((hint 2).mul_const _),
      integral_add ((hint 0).mul_const _) ((hint 1).mul_const _),
      integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const]
  ring

private lemma continuous_su2MollifyGrad_coord (M : ℝ) {f : SU2 → ℝ} (hf : Continuous f) (k : Fin 4) :
    Continuous (fun y : Fin 4 → ℝ => su2MollifyGrad M f y k) := by
  unfold su2MollifyGrad
  refine Continuous.div_const ?_ _
  rw [continuous_iff_continuousAt]; intro y₀
  obtain ⟨uM, _, huM⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.abs.continuousOn
  set Kf : ℝ := |f uM|
  set R0 : ℝ := |y₀ 0| + |y₀ 1| + |y₀ 2| + |y₀ 3| + 4
  refine continuousAt_of_dominated (bound := fun _ : SU2 => Kf * |M| * Real.exp (|M| * R0)) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun y =>
      ((hf.mul (continuous_const.mul (continuous_su2_coord k))).mul
        ((continuous_const.mul (continuous_qdot_su2 y)).rexp)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds y₀ one_pos] with y hy
    filter_upwards with u
    rw [Metric.mem_ball, dist_pi_lt_iff one_pos] at hy
    have hdot : |qdot u.1 y| ≤ R0 := by
      have hcomp : ∀ j : Fin 4, |y j| ≤ |y₀ j| + 1 := fun j => by
        have := hy j; rw [Real.dist_eq] at this; linarith [abs_sub_abs_le_abs_sub (y j) (y₀ j)]
      have hb := fun j => mul_le_mul (SU2.abs_coord_le_one u j) (hcomp j) (abs_nonneg _) zero_le_one
      have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
      rw [← abs_mul] at h0 h1 h2 h3
      unfold qdot; dsimp only [R0]
      linarith [abs_add_le (u.1 0 * y 0 + u.1 1 * y 1 + u.1 2 * y 2) (u.1 3 * y 3),
        abs_add_le (u.1 0 * y 0 + u.1 1 * y 1) (u.1 2 * y 2),
        abs_add_le (u.1 0 * y 0) (u.1 1 * y 1)]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |f u| * (|M| * |u.1 k|) * Real.exp (M * qdot u.1 y)
        ≤ Kf * (|M| * 1) * Real.exp (|M| * R0) :=
          mul_le_mul (mul_le_mul (huM (Set.mem_univ u))
            (mul_le_mul_of_nonneg_left (SU2.abs_coord_le_one u k) (abs_nonneg M)) (by positivity) (abs_nonneg _))
            (Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdot (abs_nonneg M))))
            (Real.exp_pos _).le (by positivity)
      _ = Kf * |M| * Real.exp (|M| * R0) := by ring
  · filter_upwards with u
    have hq_cont : Continuous (fun y : Fin 4 → ℝ => qdot u.1 y) := by
      unfold qdot
      exact ((((continuous_const.mul (continuous_apply 0)).add (continuous_const.mul (continuous_apply 1))).add
        (continuous_const.mul (continuous_apply 2))).add (continuous_const.mul (continuous_apply 3)))
    exact (continuous_const.mul ((continuous_const.mul hq_cont).rexp)).continuousAt

/-- Spherical tangent vectors of `su2Sph θ φ ψ`. -/
private def dThetaSph (θ φ ψ : ℝ) : Fin 4 → ℝ :=
  ![-Real.sin θ, Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ * Real.cos ψ, Real.cos θ * Real.sin φ * Real.sin ψ]

private def dPhiSph (θ φ ψ : ℝ) : Fin 4 → ℝ :=
  ![0, -Real.sin θ * Real.sin φ, Real.sin θ * Real.cos φ * Real.cos ψ, Real.sin θ * Real.cos φ * Real.sin ψ]

private def dPsiSph (θ φ ψ : ℝ) : Fin 4 → ℝ :=
  ![0, 0, -Real.sin θ * Real.sin φ * Real.sin ψ, Real.sin θ * Real.sin φ * Real.cos ψ]

/-- **Sharp `S³` Riemannian Gradient Bound for `F_M = su2Mollify M f`:**
At EVERY `(θ, φ, ψ)` with `sin θ ≠ 0` and `sin φ ≠ 0`,
`(∂_θ g)² + (∂_φ g)² / sin² θ + (∂_ψ g)² / (sin² θ sin² φ) ≤ 1`! -/
private lemma su2Mollify_sph_grad_sq_le_one (M : ℝ) {f : SU2 → ℝ} (hf : IsChordalLip1 f)
    {θ φ ψ : ℝ} (hθ : Real.sin θ ≠ 0) (hφ : Real.sin φ ≠ 0) :
    let G := su2MollifyGrad M f (su2Sph θ φ ψ).1
    qdot G (dThetaSph θ φ ψ) ^ 2 +
      qdot G (dPhiSph θ φ ψ) ^ 2 / Real.sin θ ^ 2 +
      qdot G (dPsiSph θ φ ψ) ^ 2 / (Real.sin θ ^ 2 * Real.sin φ ^ 2) ≤ 1 := by
  intro G
  have hf_cont : Continuous f := continuous_of_isChordalLip1_local hf
  have hFM_lip : IsChordalLip1 (su2Mollify M f) := su2Mollify_isChordalLip1 M hf
  -- For any (a, b, c) ∈ ℝ³, consider the curve γ(t) = su2Sph (θ + t a) (φ + t b / sin θ) (ψ + t c / (sin θ sin φ))
  have hdir : ∀ a b c : ℝ,
      |a * qdot G (dThetaSph θ φ ψ) + (b / Real.sin θ) * qdot G (dPhiSph θ φ ψ) +
        (c / (Real.sin θ * Real.sin φ)) * qdot G (dPsiSph θ φ ψ)| ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
    intro a b c
    let γu : ℝ → SU2 := fun t => su2Sph (θ + t * a) (φ + t * (b / Real.sin θ)) (ψ + t * (c / (Real.sin θ * Real.sin φ)))
    let γ : ℝ → Fin 4 → ℝ := fun t => (γu t).1
    let γ' : ℝ → Fin 4 → ℝ := fun t k =>
      a * dThetaSph (θ + t * a) (φ + t * (b / Real.sin θ)) (ψ + t * (c / (Real.sin θ * Real.sin φ))) k +
      (b / Real.sin θ) * dPhiSph (θ + t * a) (φ + t * (b / Real.sin θ)) (ψ + t * (c / (Real.sin θ * Real.sin φ))) k +
      (c / (Real.sin θ * Real.sin φ)) * dPsiSph (θ + t * a) (φ + t * (b / Real.sin θ)) (ψ + t * (c / (Real.sin θ * Real.sin φ))) k
    have hγ_d : ∀ k t, HasDerivAt (fun x => γ x k) (γ' t k) t := fun k t => by
      have h1 : HasDerivAt (fun x => θ + x * a) a t := by simpa using ((hasDerivAt_id t).mul_const a).const_add θ
      have h2 : HasDerivAt (fun x => φ + x * (b / Real.sin θ)) (b / Real.sin θ) t := by
        simpa using ((hasDerivAt_id t).mul_const (b / Real.sin θ)).const_add φ
      have h3 : HasDerivAt (fun x => ψ + x * (c / (Real.sin θ * Real.sin φ))) (c / (Real.sin θ * Real.sin φ)) t := by
        simpa using ((hasDerivAt_id t).mul_const (c / (Real.sin θ * Real.sin φ))).const_add ψ
      fin_cases k
      · change HasDerivAt (fun x => Real.cos (θ + x * a)) _ t
        dsimp only [γ', dThetaSph, dPhiSph, dPsiSph]
        convert h1.cos using 1; simp; ring
      · change HasDerivAt (fun x => Real.sin (θ + x * a) * Real.cos (φ + x * (b / Real.sin θ))) _ t
        dsimp only [γ', dThetaSph, dPhiSph, dPsiSph]
        convert h1.sin.mul h2.cos using 1; simp; ring
      · change HasDerivAt (fun x => Real.sin (θ + x * a) * Real.sin (φ + x * (b / Real.sin θ)) *
            Real.cos (ψ + x * (c / (Real.sin θ * Real.sin φ)))) _ t
        dsimp only [γ', dThetaSph, dPhiSph, dPsiSph]
        convert (h1.sin.mul h2.sin).mul h3.cos using 1; simp; ring
      · change HasDerivAt (fun x => Real.sin (θ + x * a) * Real.sin (φ + x * (b / Real.sin θ)) *
            Real.sin (ψ + x * (c / (Real.sin θ * Real.sin φ)))) _ t
        dsimp only [γ', dThetaSph, dPhiSph, dPsiSph]
        convert (h1.sin.mul h2.sin).mul h3.sin using 1; simp; ring
    have hγ'_cont : ∀ k, Continuous (fun t => γ' t k) := fun k => by
      fin_cases k
      · change Continuous (fun t => a * (-Real.sin (θ + t * a)) + (b / Real.sin θ) * 0 + (c / (Real.sin θ * Real.sin φ)) * 0)
        fun_prop
      · change Continuous (fun t => a * (Real.cos (θ + t * a) * Real.cos (φ + t * (b / Real.sin θ))) +
          (b / Real.sin θ) * (-Real.sin (θ + t * a) * Real.sin (φ + t * (b / Real.sin θ))) +
          (c / (Real.sin θ * Real.sin φ)) * 0)
        fun_prop
      · change Continuous (fun t => a * (Real.cos (θ + t * a) * Real.sin (φ + t * (b / Real.sin θ)) * Real.cos (ψ + t * (c / (Real.sin θ * Real.sin φ)))) +
          (b / Real.sin θ) * (Real.sin (θ + t * a) * Real.cos (φ + t * (b / Real.sin θ)) * Real.cos (ψ + t * (c / (Real.sin θ * Real.sin φ)))) +
          (c / (Real.sin θ * Real.sin φ)) * (-Real.sin (θ + t * a) * Real.sin (φ + t * (b / Real.sin θ)) * Real.sin (ψ + t * (c / (Real.sin θ * Real.sin φ)))))
        fun_prop
      · change Continuous (fun t => a * (Real.cos (θ + t * a) * Real.sin (φ + t * (b / Real.sin θ)) * Real.sin (ψ + t * (c / (Real.sin θ * Real.sin φ)))) +
          (b / Real.sin θ) * (Real.sin (θ + t * a) * Real.cos (φ + t * (b / Real.sin θ)) * Real.sin (ψ + t * (c / (Real.sin θ * Real.sin φ)))) +
          (c / (Real.sin θ * Real.sin φ)) * (Real.sin (θ + t * a) * Real.sin (φ + t * (b / Real.sin θ)) * Real.cos (ψ + t * (c / (Real.sin θ * Real.sin φ)))))
        fun_prop
    have hd := hasDerivAt_su2MollifyExt_comp M hf_cont hγ_d hγ'_cont 0
    -- Derivative value at 0 equals a*g_θ + (b/sin θ)*g_φ + (c/(sin θ sin φ))*g_ψ
    have hd_val : qdot (su2MollifyGrad M f (γ 0)) (γ' 0) =
        a * qdot G (dThetaSph θ φ ψ) + (b / Real.sin θ) * qdot G (dPhiSph θ φ ψ) +
        (c / (Real.sin θ * Real.sin φ)) * qdot G (dPsiSph θ φ ψ) := by
      have h0 : γ 0 = (su2Sph θ φ ψ).1 := by simp [γ, γu]
      rw [h0]
      change qdot G (γ' 0) = _
      unfold qdot; dsimp only [γ']; simp only [zero_mul, add_zero]; ring
    rw [hd_val] at hd
    -- Norm of γ' 0 is √(a² + b² + c²)
    have hnorm0 : qnormSq (γ' 0) = a ^ 2 + b ^ 2 + c ^ 2 := by
      unfold qnormSq qdot; dsimp only [γ', dThetaSph, dPhiSph, dPsiSph]
      simp only [zero_mul, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h1 : Real.cos ψ ^ 2 = 1 - Real.sin ψ ^ 2 := by linarith [Real.sin_sq_add_cos_sq ψ]
      have h2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
      have h3 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      field_simp [hθ, hφ]
      ring_nf; rw [h1]; ring_nf; rw [h2]; ring_nf; rw [h3]; ring
    -- Slope limit of |su2MollifyExt (γ t) - su2MollifyExt (γ 0)| / t ≤ √(qnormSq (γ t - γ 0)) / t → √(a² + b² + c²)
    have hslope_L : Tendsto (fun t : ℝ => |su2MollifyExt M f (γ t) - su2MollifyExt M f (γ 0)| / t) (𝓝[>] 0)
        (nhds |a * qdot G (dThetaSph θ φ ψ) + (b / Real.sin θ) * qdot G (dPhiSph θ φ ψ) +
          (c / (Real.sin θ * Real.sin φ)) * qdot G (dPsiSph θ φ ψ)|) := by
      have h2 : Tendsto (fun t : ℝ => |(su2MollifyExt M f (γ t) - su2MollifyExt M f (γ 0)) / t|) (𝓝[>] 0)
          (nhds |a * qdot G (dThetaSph θ φ ψ) + (b / Real.sin θ) * qdot G (dPhiSph θ φ ψ) +
            (c / (Real.sin θ * Real.sin φ)) * qdot G (dPsiSph θ φ ψ)|) := by
        have h := (continuous_abs.tendsto _).comp ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
          (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x (hx : 0 < x) => ne_of_gt hx)))
        refine h.congr fun t => by simp [Function.comp_apply, slope_def_field, div_eq_inv_mul]
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [abs_div, abs_of_pos ht]
    have hslope_R : Tendsto (fun t : ℝ => Real.sqrt (qnormSq (γ t - γ 0)) / t) (𝓝[>] 0)
        (nhds (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2))) := by
      have hcoord : ∀ k : Fin 4, Tendsto (fun t : ℝ => (γ t k - γ 0 k) / t) (𝓝[>] 0) (nhds (γ' 0 k)) := fun k => by
        have h := (hasDerivAt_iff_tendsto_slope.mp (hγ_d k 0)).mono_left
          (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x (hx : 0 < x) => ne_of_gt hx))
        refine h.congr fun t => by simp [slope_def_field, div_eq_inv_mul]
      have hsum : Tendsto (fun t : ℝ =>
          ((γ t 0 - γ 0 0) / t) ^ 2 + ((γ t 1 - γ 0 1) / t) ^ 2 +
          ((γ t 2 - γ 0 2) / t) ^ 2 + ((γ t 3 - γ 0 3) / t) ^ 2) (𝓝[>] 0)
          (nhds (γ' 0 0 ^ 2 + γ' 0 1 ^ 2 + γ' 0 2 ^ 2 + γ' 0 3 ^ 2)) :=
        ((((hcoord 0).pow 2).add ((hcoord 1).pow 2)).add ((hcoord 2).pow 2)).add ((hcoord 3).pow 2)
      have hsq_eq : γ' 0 0 ^ 2 + γ' 0 1 ^ 2 + γ' 0 2 ^ 2 + γ' 0 3 ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
        rw [← hnorm0]; unfold qnormSq qdot; ring
      rw [hsq_eq] at hsum
      have hsqrt := (Real.continuous_sqrt.tendsto _).comp hsum
      refine hsqrt.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hrew : ((γ t 0 - γ 0 0) / t) ^ 2 + ((γ t 1 - γ 0 1) / t) ^ 2 +
          ((γ t 2 - γ 0 2) / t) ^ 2 + ((γ t 3 - γ 0 3) / t) ^ 2 = qnormSq (γ t - γ 0) / t ^ 2 := by
        unfold qnormSq qdot; simp only [Pi.sub_apply]; field_simp [ht.ne']
      dsimp only [Function.comp_apply]
      rw [hrew, Real.sqrt_div (qnormSq_nonneg _), Real.sqrt_sq ht.le]
    refine le_of_tendsto_of_tendsto hslope_L hslope_R ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    refine div_le_div_of_nonneg_right ?_ ht.le
    rw [← su2Mollify_eq_ext M f (γu t), ← su2Mollify_eq_ext M f (γu 0)]
    exact hFM_lip (γu t) (γu 0)
  -- Plug in a = g_θ, b = g_φ / sin θ, c = g_ψ / (sin θ sin φ)
  set A : ℝ := qdot G (dThetaSph θ φ ψ)
  set B : ℝ := qdot G (dPhiSph θ φ ψ) / Real.sin θ
  set C : ℝ := qdot G (dPsiSph θ φ ψ) / (Real.sin θ * Real.sin φ)
  have h1 := hdir A B C
  have hlhs : A * qdot G (dThetaSph θ φ ψ) + (B / Real.sin θ) * qdot G (dPhiSph θ φ ψ) +
      (C / (Real.sin θ * Real.sin φ)) * qdot G (dPsiSph θ φ ψ) = A ^ 2 + B ^ 2 + C ^ 2 := by
    dsimp only [A, B, C]; ring
  rw [hlhs, abs_of_nonneg (by positivity)] at h1
  have hsq : A ^ 2 + B ^ 2 + C ^ 2 ≤ 1 := by
    by_cases h0 : A ^ 2 + B ^ 2 + C ^ 2 = 0
    · linarith
    · have hpos : 0 < A ^ 2 + B ^ 2 + C ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      have hsq2 := pow_le_pow_left₀ hpos.le h1 2
      rw [Real.sq_sqrt hpos.le] at hsq2
      nlinarith
  have hrew : qdot G (dThetaSph θ φ ψ) ^ 2 +
      qdot G (dPhiSph θ φ ψ) ^ 2 / Real.sin θ ^ 2 +
      qdot G (dPsiSph θ φ ψ) ^ 2 / (Real.sin θ ^ 2 * Real.sin φ ^ 2) = A ^ 2 + B ^ 2 + C ^ 2 := by
    dsimp only [A, B, C]; rw [div_pow, div_pow, mul_pow]
  rwa [hrew]

/-- Parametric differentiation under a compact interval integral for continuous `H, H'`. -/
private lemma diff_intervalIntegral_param (a b : ℝ) (hab : a ≤ b) (H H' : ℝ → ℝ → ℝ)
    (hH : Continuous (fun p : ℝ × ℝ => H p.1 p.2))
    (hH' : Continuous (fun p : ℝ × ℝ => H' p.1 p.2))
    (hd : ∀ x y, HasDerivAt (fun t => H t y) (H' x y) x) (x₀ : ℝ) :
    HasDerivAt (fun x => ∫ y in a..b, H x y) (∫ y in a..b, H' x₀ y) x₀ := by
  obtain ⟨pM, _, hpM⟩ := (isCompact_Icc.prod (isCompact_Icc (a := a) (b := b))).exists_isMaxOn
    ((nonempty_Icc.mpr (by linarith : x₀ - 1 ≤ x₀ + 1)).prod (nonempty_Icc.mpr hab))
    (hH'.abs.continuousOn)
  set K : ℝ := |H' pM.1 pM.2|
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := H) (F' := H')
    (bound := fun _ => K) (Metric.ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x =>
      (hH.comp ((continuous_const (y := x)).prodMk continuous_id)).aestronglyMeasurable)
    ((hH.comp ((continuous_const (y := x₀)).prodMk continuous_id)).intervalIntegrable a b)
    ((hH'.comp ((continuous_const (y := x₀)).prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun y hy x hx => by
      rw [uIoc_of_le hab] at hy
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      rw [Real.norm_eq_abs]
      exact hpM (a := (x, y)) ⟨⟨by linarith, by linarith⟩, ⟨hy.1.le, hy.2⟩⟩)
    (intervalIntegrable_const)
    (Eventually.of_forall fun y _ x _ => hd x y)).2

/-- Fubini swap for interval integrals via `MeasureTheory.integral_integral_swap`. -/
private lemma intervalIntegral_swap {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ → ℝ → ℝ}
    (hf : IntegrableOn (Function.uncurry f) (Ioc a b ×ˢ Ioc c d) (volume.prod volume)) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hf' : Integrable (Function.uncurry f) ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rwa [Measure.prod_restrict]
  exact MeasureTheory.integral_integral_swap hf'

/-- Fubini swap for continuous integrands on `[a, b] × [c, d]`. -/
private lemma intervalIntegral_swap_continuous {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y :=
  intervalIntegral_swap hab hcd
    ((hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))

/-- **2D `S²` Poincaré Slice (`λ₁(S²) = 2`):**
Combines `wirtinger_s1`, `poincare_s2_transverse`, and `poincare_s2_radial` on a fixed latitude `S²`. -/
private lemma sph_s2_poincare_slice
    {h h_φ h_ψ : ℝ → ℝ → ℝ}
    (hh_cont : Continuous (fun p : ℝ × ℝ => h p.1 p.2))
    (hhφ_cont : Continuous (fun p : ℝ × ℝ => h_φ p.1 p.2))
    (hhψ_cont : Continuous (fun p : ℝ × ℝ => h_ψ p.1 p.2))
    (hh_dφ : ∀ φ ψ, HasDerivAt (fun x => h x ψ) (h_φ φ ψ) φ)
    (hh_dψ : ∀ φ ψ, HasDerivAt (fun x => h φ x) (h_ψ φ ψ) ψ)
    (hh_per : ∀ φ ψ, h φ (ψ + 2 * Real.pi) = h φ ψ)
    (hh_osc : ∀ φ ψ ψ', |h φ ψ - h φ ψ'| ≤ 2 * |Real.sin φ|)
    (hhψ_bd : ∀ φ ∈ Ioo (0 : ℝ) Real.pi, ∀ ψ, h_ψ φ ψ ^ 2 ≤ Real.sin φ ^ 2) :
    let h₁ : ℝ → ℝ := fun φ => (1 / (2 * Real.pi)) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), h φ ψ
    let h₀ : ℝ := (1 / 2) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * h₁ φ
    2 * ((1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h φ ψ - h₀) ^ 2) ≤
    (1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi,
      (Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), h_φ φ ψ ^ 2) +
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), h_ψ φ ψ ^ 2) / Real.sin φ) := by
  intro h₁ h₀
  let h₁_φ : ℝ → ℝ := fun φ => (1 / (2 * Real.pi)) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), h_φ φ ψ
  have hh₁_cont : Continuous h₁ :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hh_cont 0 (2 * Real.pi))
  have hh₁φ_cont : Continuous h₁_φ :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hhφ_cont 0 (2 * Real.pi))
  have hh₁_dφ : ∀ φ, HasDerivAt h₁ (h₁_φ φ) φ := fun φ =>
    (diff_intervalIntegral_param 0 (2 * Real.pi) (by positivity) h h_φ hh_cont hhφ_cont hh_dφ φ).const_mul _
  have hdiff_ψ_bd : ∀ φ ψ, |h φ ψ - h₁ φ| ≤ 2 * |Real.sin φ| := fun φ ψ => by
    dsimp only [h₁]
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hc : Continuous (fun ψ' => h φ ψ') := hh_cont.comp ((continuous_const (y := φ)).prodMk continuous_id)
    have hrew : h φ ψ - (1 / (2 * Real.pi)) * ∫ ψ' in (0 : ℝ)..(2 * Real.pi), h φ ψ' =
        (1 / (2 * Real.pi)) * ∫ ψ' in (0 : ℝ)..(2 * Real.pi), (h φ ψ - h φ ψ') := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [h2pi.ne']
    rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
    have hle : |∫ ψ' in (0 : ℝ)..(2 * Real.pi), (h φ ψ - h φ ψ')| ≤ (2 * |Real.sin φ|) * (2 * Real.pi) := by
      calc |∫ ψ' in (0 : ℝ)..(2 * Real.pi), (h φ ψ - h φ ψ')|
          ≤ ∫ ψ' in (0 : ℝ)..(2 * Real.pi), |h φ ψ - h φ ψ'| :=
            intervalIntegral.abs_integral_le_integral_abs h2pi.le
        _ ≤ ∫ _ψ' in (0 : ℝ)..(2 * Real.pi), (2 * |Real.sin φ|) :=
            intervalIntegral.integral_mono_on h2pi.le
              ((continuous_const.sub hc).abs.intervalIntegrable _ _)
              (continuous_const.intervalIntegrable _ _) fun ψ' _ => hh_osc φ ψ ψ'
        _ = (2 * |Real.sin φ|) * (2 * Real.pi) := by simp; ring
    calc (1 / (2 * Real.pi)) * |∫ ψ' in (0 : ℝ)..(2 * Real.pi), (h φ ψ - h φ ψ')|
        ≤ (1 / (2 * Real.pi)) * ((2 * |Real.sin φ|) * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 2 * |Real.sin φ| := by field_simp [h2pi.ne']
  have horth_ψ : ∀ φ, ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h φ ψ - h₀) ^ 2 =
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), (h φ ψ - h₁ φ) ^ 2) + 2 * Real.pi * (h₁ φ - h₀) ^ 2 := fun φ => by
    have hc : Continuous (fun ψ => h φ ψ) := hh_cont.comp ((continuous_const (y := φ)).prodMk continuous_id)
    have hpt : (fun ψ => (h φ ψ - h₀) ^ 2) =
        fun ψ => ((h φ ψ - h₁ φ) ^ 2 + 2 * (h₁ φ - h₀) * (h φ ψ - h₁ φ)) + (h₁ φ - h₀) ^ 2 := by
      funext ψ; ring
    have hzero : ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h φ ψ - h₁ φ) = 0 := by
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      dsimp only [h₁]; field_simp [Real.pi_ne_zero]; ring
    have hi1 : IntervalIntegrable (fun ψ => (h φ ψ - h₁ φ) ^ 2) volume 0 (2 * Real.pi) :=
      ((hc.sub continuous_const).pow 2).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun ψ => 2 * (h₁ φ - h₀) * (h φ ψ - h₁ φ)) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (hc.sub continuous_const)).intervalIntegrable _ _
    have hi12 : IntervalIntegrable (fun ψ => (h φ ψ - h₁ φ) ^ 2 + 2 * (h₁ φ - h₀) * (h φ ψ - h₁ φ)) volume 0 (2 * Real.pi) :=
      hi1.add hi2
    have hi3 : IntervalIntegrable (fun _ => (h₁ φ - h₀) ^ 2) volume 0 (2 * Real.pi) :=
      continuous_const.intervalIntegrable _ _
    rw [hpt, intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, hzero, mul_zero, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have horth_φ : ∀ φ, ∫ ψ in (0 : ℝ)..(2 * Real.pi), h_φ φ ψ ^ 2 =
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), (h_φ φ ψ - h₁_φ φ) ^ 2) + 2 * Real.pi * h₁_φ φ ^ 2 := fun φ => by
    have hc : Continuous (fun ψ => h_φ φ ψ) := hhφ_cont.comp ((continuous_const (y := φ)).prodMk continuous_id)
    have hpt : (fun ψ => h_φ φ ψ ^ 2) =
        fun ψ => ((h_φ φ ψ - h₁_φ φ) ^ 2 + 2 * h₁_φ φ * (h_φ φ ψ - h₁_φ φ)) + h₁_φ φ ^ 2 := by
      funext ψ; ring
    have hzero : ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h_φ φ ψ - h₁_φ φ) = 0 := by
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      dsimp only [h₁_φ]; field_simp [Real.pi_ne_zero]; ring
    have hi1 : IntervalIntegrable (fun ψ => (h_φ φ ψ - h₁_φ φ) ^ 2) volume 0 (2 * Real.pi) :=
      ((hc.sub continuous_const).pow 2).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun ψ => 2 * h₁_φ φ * (h_φ φ ψ - h₁_φ φ)) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (hc.sub continuous_const)).intervalIntegrable _ _
    have hi12 : IntervalIntegrable (fun ψ => (h_φ φ ψ - h₁_φ φ) ^ 2 + 2 * h₁_φ φ * (h_φ φ ψ - h₁_φ φ)) volume 0 (2 * Real.pi) :=
      hi1.add hi2
    have hi3 : IntervalIntegrable (fun _ => h₁_φ φ ^ 2) volume 0 (2 * Real.pi) :=
      continuous_const.intervalIntegrable _ _
    rw [hpt, intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, hzero, mul_zero, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hrad_s2 : 2 * ∫ φ in (0 : ℝ)..Real.pi, (h₁ φ - h₀) ^ 2 * Real.sin φ ≤
      ∫ φ in (0 : ℝ)..Real.pi, h₁_φ φ ^ 2 * Real.sin φ := by
    refine poincare_s2_radial (fun φ => (hh₁_dφ φ).sub_const h₀) hh₁φ_cont ?_
    have hpt : (fun φ => (h₁ φ - h₀) * Real.sin φ) = fun φ => Real.sin φ * h₁ φ - h₀ * Real.sin φ := by
      funext φ; ring
    have hi1 : IntervalIntegrable (fun φ => Real.sin φ * h₁ φ) volume 0 Real.pi :=
      (Real.continuous_sin.mul hh₁_cont).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun φ => h₀ * Real.sin φ) volume 0 Real.pi :=
      (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
    rw [hpt, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, integral_sin, Real.cos_pi, Real.cos_zero]
    dsimp only [h₀]; ring
  have hint_div_ψ : ∀ ψ, IntervalIntegrable (fun φ => (h φ ψ - h₁ φ) ^ 2 / Real.sin φ) volume 0 Real.pi := fun ψ => by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
    have hc : Continuous (fun φ => (h φ ψ - h₁ φ) ^ 2) :=
      ((hh_cont.comp (continuous_id.prodMk (continuous_const (y := ψ)))).sub hh₁_cont).pow 2
    refine MeasureTheory.IntegrableOn.of_bound measure_Ioo_lt_top
      ((hc.measurable.div Real.continuous_sin.measurable).aestronglyMeasurable) 4 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
    have hsp : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos hsp, div_le_iff₀ hsp]
    have hsq : (h φ ψ - h₁ φ) ^ 2 ≤ 4 * Real.sin φ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hdiff_ψ_bd φ ψ) 2
      rw [sq_abs, mul_pow, sq_abs] at this; linarith
    nlinarith [Real.sin_le_one φ]
  have htr_ψ : ∀ ψ : ℝ,
      2 * ∫ φ in (0 : ℝ)..Real.pi, (h φ ψ - h₁ φ) ^ 2 * Real.sin φ ≤
      ∫ φ in (0 : ℝ)..Real.pi, ((h_φ φ ψ - h₁_φ φ) ^ 2 * Real.sin φ +
        (h φ ψ - h₁ φ) ^ 2 / Real.sin φ) := fun ψ => by
    have h0 : h 0 ψ - h₁ 0 = 0 := by
      have hbd := hdiff_ψ_bd 0 ψ; rw [Real.sin_zero, abs_zero, mul_zero] at hbd
      exact abs_nonpos_iff.mp hbd
    have hpi : h Real.pi ψ - h₁ Real.pi = 0 := by
      have hbd := hdiff_ψ_bd Real.pi ψ; rw [Real.sin_pi, abs_zero, mul_zero] at hbd
      exact abs_nonpos_iff.mp hbd
    exact poincare_s2_transverse (fun φ => (hh_dφ φ ψ).sub (hh₁_dφ φ))
      ((hhφ_cont.comp (continuous_id.prodMk (continuous_const (y := ψ)))).sub hh₁φ_cont) h0 hpi (hint_div_ψ ψ)
  have hint_div2 : IntervalIntegrable (fun φ => (∫ ψ in (0 : ℝ)..(2 * Real.pi), h_ψ φ ψ ^ 2) / Real.sin φ)
      volume 0 Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
    have hc : Continuous (fun φ => ∫ ψ in (0 : ℝ)..(2 * Real.pi), h_ψ φ ψ ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (show Continuous (Function.uncurry fun φ ψ => h_ψ φ ψ ^ 2) from hhψ_cont.pow 2) 0 (2 * Real.pi)
    refine MeasureTheory.IntegrableOn.of_bound measure_Ioo_lt_top
      ((hc.measurable.div Real.continuous_sin.measurable).aestronglyMeasurable) (2 * Real.pi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
    have hsp : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
    have hnn : 0 ≤ ∫ ψ in (0 : ℝ)..(2 * Real.pi), h_ψ φ ψ ^ 2 :=
      intervalIntegral.integral_nonneg (by positivity) fun ψ _ => sq_nonneg _
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hnn, abs_of_pos hsp, div_le_iff₀ hsp]
    have hle : ∫ ψ in (0 : ℝ)..(2 * Real.pi), h_ψ φ ψ ^ 2 ≤ Real.sin φ ^ 2 * (2 * Real.pi) := by
      calc ∫ ψ in (0 : ℝ)..(2 * Real.pi), h_ψ φ ψ ^ 2
          ≤ ∫ _ψ in (0 : ℝ)..(2 * Real.pi), Real.sin φ ^ 2 :=
            intervalIntegral.integral_mono_on (by positivity)
              (((hhψ_cont.comp ((continuous_const (y := φ)).prodMk continuous_id)).pow 2).intervalIntegrable _ _)
              (continuous_const.intervalIntegrable _ _) fun ψ _ => hhψ_bd φ hφ ψ
        _ = Real.sin φ ^ 2 * (2 * Real.pi) := by simp; ring
    nlinarith [Real.sin_le_one φ, Real.pi_pos, sq_nonneg (Real.sin φ)]
  have htr_s2 : 2 * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h φ ψ - h₁ φ) ^ 2 ≤
      ∫ φ in (0 : ℝ)..Real.pi,
        (Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (h_φ φ ψ - h₁_φ φ) ^ 2) +
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), h_ψ φ ψ ^ 2) / Real.sin φ) := by
    have hwirt : ∀ φ : ℝ, ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h φ ψ - h₁ φ) ^ 2 ≤
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), h_ψ φ ψ ^ 2 := fun φ => by
      refine wirtinger_s1 (fun ψ => (hh_dψ φ ψ).sub_const (h₁ φ))
        (hhψ_cont.comp ((continuous_const (y := φ)).prodMk continuous_id))
        (fun ψ => by rw [hh_per φ ψ]) ?_
      have hc : Continuous (fun ψ => h φ ψ) := hh_cont.comp ((continuous_const (y := φ)).prodMk continuous_id)
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      dsimp only [h₁]; field_simp [Real.pi_ne_zero]; ring
    have hint_div1 : IntervalIntegrable (fun φ => (∫ ψ in (0 : ℝ)..(2 * Real.pi), (h φ ψ - h₁ φ) ^ 2) / Real.sin φ)
        volume 0 Real.pi := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
      have hc : Continuous (fun φ => ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h φ ψ - h₁ φ) ^ 2) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (show Continuous (Function.uncurry fun φ ψ => (h φ ψ - h₁ φ) ^ 2) from
            (hh_cont.sub (hh₁_cont.comp continuous_fst)).pow 2) 0 (2 * Real.pi)
      refine MeasureTheory.IntegrableOn.of_bound measure_Ioo_lt_top
        ((hc.measurable.div Real.continuous_sin.measurable).aestronglyMeasurable) (8 * Real.pi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
      have hsp : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
      have hnn : 0 ≤ ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h φ ψ - h₁ φ) ^ 2 :=
        intervalIntegral.integral_nonneg (by positivity) fun ψ _ => sq_nonneg _
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hnn, abs_of_pos hsp, div_le_iff₀ hsp]
      have hle : ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h φ ψ - h₁ φ) ^ 2 ≤ (4 * Real.sin φ ^ 2) * (2 * Real.pi) := by
        calc ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h φ ψ - h₁ φ) ^ 2
            ≤ ∫ _ψ in (0 : ℝ)..(2 * Real.pi), (4 * Real.sin φ ^ 2) :=
              intervalIntegral.integral_mono_on (by positivity)
                ((((hh_cont.comp ((continuous_const (y := φ)).prodMk continuous_id)).sub continuous_const).pow 2).intervalIntegrable _ _)
                (continuous_const.intervalIntegrable _ _) fun ψ _ => by
                  have := pow_le_pow_left₀ (abs_nonneg _) (hdiff_ψ_bd φ ψ) 2
                  rw [sq_abs, mul_pow, sq_abs] at this; linarith
          _ = (4 * Real.sin φ ^ 2) * (2 * Real.pi) := by simp; ring
      nlinarith [Real.sin_le_one φ, Real.pi_pos]
    have hint_prod : IntegrableOn (Function.uncurry fun ψ φ => (h φ ψ - h₁ φ) ^ 2 / Real.sin φ)
        (Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 Real.pi) (volume.prod volume) := by
      have hmeas : Measurable (fun p : ℝ × ℝ => (h p.2 p.1 - h₁ p.2) ^ 2 / Real.sin p.2) :=
        ((((hh_cont.comp (continuous_snd.prodMk continuous_fst)).sub
          (hh₁_cont.comp continuous_snd)).pow 2).measurable).div
          (Real.continuous_sin.comp continuous_snd).measurable
      have hfin : (volume.prod volume) (Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 Real.pi) < ⊤ := by
        rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
      refine MeasureTheory.IntegrableOn.of_bound hfin hmeas.aestronglyMeasurable 4 ?_
      have hae : ∀ᵐ p : ℝ × ℝ ∂volume.prod volume, p.2 ≠ Real.pi := by
        rw [ae_iff]
        have hset : {p : ℝ × ℝ | ¬ p.2 ≠ Real.pi} = Set.univ ×ˢ {Real.pi} := by ext p; simp
        rw [hset, Measure.prod_prod, Real.volume_singleton, mul_zero]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc),
        ae_restrict_of_ae hae] with p hp hne
      have hφ : p.2 ∈ Ioo (0 : ℝ) Real.pi := ⟨hp.2.1, lt_of_le_of_ne hp.2.2 hne⟩
      have hsp : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
      rw [Real.norm_eq_abs, Function.uncurry, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos hsp, div_le_iff₀ hsp]
      have hsq : (h p.2 p.1 - h₁ p.2) ^ 2 ≤ 4 * Real.sin p.2 ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hdiff_ψ_bd p.2 p.1) 2
        rw [sq_abs, mul_pow, sq_abs] at this; linarith
      nlinarith [Real.sin_le_one p.2]
    have hswap1 : ∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..Real.pi, (h φ ψ - h₁ φ) ^ 2 * Real.sin φ =
        ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h φ ψ - h₁ φ) ^ 2 := by
      have hcont_p : Continuous (fun p : ℝ × ℝ => (h p.2 p.1 - h₁ p.2) ^ 2 * Real.sin p.2) :=
        (((hh_cont.comp (continuous_snd.prodMk continuous_fst)).sub (hh₁_cont.comp continuous_snd)).pow 2).mul
          (Real.continuous_sin.comp continuous_snd)
      rw [intervalIntegral_swap_continuous (by positivity) Real.pi_pos.le hcont_p]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      rw [intervalIntegral.integral_mul_const, mul_comm]
    have hswap2 : ∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..Real.pi, (h_φ φ ψ - h₁_φ φ) ^ 2 * Real.sin φ =
        ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h_φ φ ψ - h₁_φ φ) ^ 2 := by
      have hcont_p : Continuous (fun p : ℝ × ℝ => (h_φ p.2 p.1 - h₁_φ p.2) ^ 2 * Real.sin p.2) :=
        (((hhφ_cont.comp (continuous_snd.prodMk continuous_fst)).sub (hh₁φ_cont.comp continuous_snd)).pow 2).mul
          (Real.continuous_sin.comp continuous_snd)
      rw [intervalIntegral_swap_continuous (by positivity) Real.pi_pos.le hcont_p]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      rw [intervalIntegral.integral_mul_const, mul_comm]
    have hswap3 : ∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..Real.pi, (h φ ψ - h₁ φ) ^ 2 / Real.sin φ =
        ∫ φ in (0 : ℝ)..Real.pi, (∫ ψ in (0 : ℝ)..(2 * Real.pi), (h φ ψ - h₁ φ) ^ 2) / Real.sin φ := by
      rw [intervalIntegral_swap (by positivity) Real.pi_pos.le hint_prod]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      rw [intervalIntegral.integral_div]
    have hint_L : IntervalIntegrable (fun ψ => 2 * ∫ φ in (0 : ℝ)..Real.pi, (h φ ψ - h₁ φ) ^ 2 * Real.sin φ)
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (show Continuous (Function.uncurry fun ψ φ => (h φ ψ - h₁ φ) ^ 2 * Real.sin φ) from
          (((hh_cont.comp (continuous_snd.prodMk continuous_fst)).sub (hh₁_cont.comp continuous_snd)).pow 2).mul
            (Real.continuous_sin.comp continuous_snd)) 0 Real.pi)).intervalIntegrable _ _
    have hint_R1 : IntervalIntegrable (fun ψ => ∫ φ in (0 : ℝ)..Real.pi, (h_φ φ ψ - h₁_φ φ) ^ 2 * Real.sin φ)
        volume 0 (2 * Real.pi) :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (show Continuous (Function.uncurry fun ψ φ => (h_φ φ ψ - h₁_φ φ) ^ 2 * Real.sin φ) from
          (((hhφ_cont.comp (continuous_snd.prodMk continuous_fst)).sub (hh₁φ_cont.comp continuous_snd)).pow 2).mul
            (Real.continuous_sin.comp continuous_snd)) 0 Real.pi).intervalIntegrable _ _
    have hint_R2 : IntervalIntegrable (fun ψ => ∫ φ in (0 : ℝ)..Real.pi, (h φ ψ - h₁ φ) ^ 2 / Real.sin φ)
        volume 0 (2 * Real.pi) := by
      have hint_prod' : Integrable (Function.uncurry fun ψ φ => (h φ ψ - h₁ φ) ^ 2 / Real.sin φ)
          ((volume.restrict (Ioc 0 (2 * Real.pi))).prod (volume.restrict (Ioc 0 Real.pi))) := by
        rwa [Measure.prod_restrict]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
      exact hint_prod'.integral_prod_left
    have hint_R : ∀ ψ, ∫ φ in (0 : ℝ)..Real.pi, ((h_φ φ ψ - h₁_φ φ) ^ 2 * Real.sin φ +
        (h φ ψ - h₁ φ) ^ 2 / Real.sin φ) =
        (∫ φ in (0 : ℝ)..Real.pi, (h_φ φ ψ - h₁_φ φ) ^ 2 * Real.sin φ) +
        (∫ φ in (0 : ℝ)..Real.pi, (h φ ψ - h₁ φ) ^ 2 / Real.sin φ) := fun ψ =>
      intervalIntegral.integral_add
        (((((hhφ_cont.comp (continuous_id.prodMk (continuous_const (y := ψ)))).sub hh₁φ_cont).pow 2).mul
          Real.continuous_sin).intervalIntegrable _ _) (hint_div_ψ ψ)
    have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      hint_L (hint_R1.add hint_R2) fun ψ _ => by rw [← hint_R ψ]; exact htr_ψ ψ
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_R1 hint_R2, hswap1, hswap2, hswap3] at hmono
    have hwirt_int : ∫ φ in (0 : ℝ)..Real.pi, (∫ ψ in (0 : ℝ)..(2 * Real.pi), (h φ ψ - h₁ φ) ^ 2) / Real.sin φ ≤
        ∫ φ in (0 : ℝ)..Real.pi, (∫ ψ in (0 : ℝ)..(2 * Real.pi), h_ψ φ ψ ^ 2) / Real.sin φ := by
      refine intervalIntegral.integral_mono_ae_restrict Real.pi_pos.le hint_div1 hint_div2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (show ∀ᵐ φ : ℝ ∂volume, φ ≠ 0 by rw [ae_iff]; simp),
        ae_restrict_of_ae (show ∀ᵐ φ : ℝ ∂volume, φ ≠ Real.pi by rw [ae_iff]; simp)] with φ hφ h0 hne
      exact div_le_div_of_nonneg_right (hwirt φ)
        (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hφ.1 (Ne.symm h0)) (lt_of_le_of_ne hφ.2 hne)).le
    have hint_R1_φ : IntervalIntegrable (fun φ => Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h_φ φ ψ - h₁_φ φ) ^ 2)
        volume 0 Real.pi :=
      (Real.continuous_sin.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (show Continuous (Function.uncurry fun φ ψ => (h_φ φ ψ - h₁_φ φ) ^ 2) from
          (hhφ_cont.sub (hh₁φ_cont.comp continuous_fst)).pow 2) 0 (2 * Real.pi))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hint_R1_φ hint_div2]; linarith
  have hL_split : ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h φ ψ - h₀) ^ 2 =
      (∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h φ ψ - h₁ φ) ^ 2) +
      (2 * Real.pi) * ∫ φ in (0 : ℝ)..Real.pi, (h₁ φ - h₀) ^ 2 * Real.sin φ := by
    have hiL1 : IntervalIntegrable (fun φ => Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h φ ψ - h₁ φ) ^ 2) volume 0 Real.pi :=
      (Real.continuous_sin.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (show Continuous (Function.uncurry fun φ ψ => (h φ ψ - h₁ φ) ^ 2) from
          (hh_cont.sub (hh₁_cont.comp continuous_fst)).pow 2) 0 (2 * Real.pi))).intervalIntegrable _ _
    have hiL2 : IntervalIntegrable (fun φ => Real.sin φ * (2 * Real.pi * (h₁ φ - h₀) ^ 2)) volume 0 Real.pi :=
      (Real.continuous_sin.mul (continuous_const.mul ((hh₁_cont.sub continuous_const).pow 2))).intervalIntegrable _ _
    simp_rw [horth_ψ, mul_add]
    rw [intervalIntegral.integral_add hiL1 hiL2,
      show (fun φ => Real.sin φ * (2 * Real.pi * (h₁ φ - h₀) ^ 2)) =
        fun φ => (2 * Real.pi) * ((h₁ φ - h₀) ^ 2 * Real.sin φ) by funext φ; ring,
      intervalIntegral.integral_const_mul]
  have hR_split : ∫ φ in (0 : ℝ)..Real.pi,
        (Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), h_φ φ ψ ^ 2) +
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), h_ψ φ ψ ^ 2) / Real.sin φ) =
      (∫ φ in (0 : ℝ)..Real.pi,
        (Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (h_φ φ ψ - h₁_φ φ) ^ 2) +
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), h_ψ φ ψ ^ 2) / Real.sin φ)) +
      (2 * Real.pi) * ∫ φ in (0 : ℝ)..Real.pi, h₁_φ φ ^ 2 * Real.sin φ := by
    have hiR1 : IntervalIntegrable (fun φ => Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h_φ φ ψ - h₁_φ φ) ^ 2) volume 0 Real.pi :=
      (Real.continuous_sin.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (show Continuous (Function.uncurry fun φ ψ => (h_φ φ ψ - h₁_φ φ) ^ 2) from
          (hhφ_cont.sub (hh₁φ_cont.comp continuous_fst)).pow 2) 0 (2 * Real.pi))).intervalIntegrable _ _
    have hiR12 : IntervalIntegrable (fun φ => (Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h_φ φ ψ - h₁_φ φ) ^ 2) +
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), h_ψ φ ψ ^ 2) / Real.sin φ) volume 0 Real.pi := hiR1.add hint_div2
    have hiR3 : IntervalIntegrable (fun φ => (2 * Real.pi) * (h₁_φ φ ^ 2 * Real.sin φ)) volume 0 Real.pi :=
      (continuous_const.mul ((hh₁φ_cont.pow 2).mul Real.continuous_sin)).intervalIntegrable _ _
    simp_rw [horth_φ, mul_add]
    have hrew : (fun φ => (Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h_φ φ ψ - h₁_φ φ) ^ 2) +
          Real.sin φ * (2 * Real.pi * h₁_φ φ ^ 2) +
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), h_ψ φ ψ ^ 2) / Real.sin φ) =
        fun φ => ((Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h_φ φ ψ - h₁_φ φ) ^ 2) +
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), h_ψ φ ψ ^ 2) / Real.sin φ) +
          (2 * Real.pi) * (h₁_φ φ ^ 2 * Real.sin φ) := by funext φ; ring
    rw [hrew, intervalIntegral.integral_add hiR12 hiR3, intervalIntegral.integral_const_mul]
  rw [hL_split, hR_split]
  have hcomb : 2 * ((∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h φ ψ - h₁ φ) ^ 2) +
      (2 * Real.pi) * ∫ φ in (0 : ℝ)..Real.pi, (h₁ φ - h₀) ^ 2 * Real.sin φ) ≤
      (∫ φ in (0 : ℝ)..Real.pi,
        (Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (h_φ φ ψ - h₁_φ φ) ^ 2) +
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), h_ψ φ ψ ^ 2) / Real.sin φ)) +
      (2 * Real.pi) * ∫ φ in (0 : ℝ)..Real.pi, h₁_φ φ ^ 2 * Real.sin φ := by
    nlinarith [Real.pi_pos, htr_s2, hrad_s2]
  have h4pi : 0 ≤ 1 / (4 * Real.pi) := by positivity
  nlinarith

/-- **Pointwise Latitude-`θ` Energy Combination (`S²` Poincaré + `|∇_{S³}|² ≤ 1`):** -/
private lemma sph_s2_comb_slice {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    {h h_θ h_φ h_ψ : ℝ → ℝ → ℝ}
    (hh_cont : Continuous (fun p : ℝ × ℝ => h p.1 p.2))
    (hhθ_cont : Continuous (fun p : ℝ × ℝ => h_θ p.1 p.2))
    (hhφ_cont : Continuous (fun p : ℝ × ℝ => h_φ p.1 p.2))
    (hhψ_cont : Continuous (fun p : ℝ × ℝ => h_ψ p.1 p.2))
    (hh_dφ : ∀ φ ψ, HasDerivAt (fun x => h x ψ) (h_φ φ ψ) φ)
    (hh_dψ : ∀ φ ψ, HasDerivAt (fun x => h φ x) (h_ψ φ ψ) ψ)
    (hh_per : ∀ φ ψ, h φ (ψ + 2 * Real.pi) = h φ ψ)
    (hh_osc : ∀ φ ψ ψ', |h φ ψ - h φ ψ'| ≤ 2 * |Real.sin φ|)
    (hgrad : ∀ φ ∈ Ioo (0 : ℝ) Real.pi, ∀ ψ,
      h_θ φ ψ ^ 2 + h_φ φ ψ ^ 2 / Real.sin θ ^ 2 + h_ψ φ ψ ^ 2 / (Real.sin θ ^ 2 * Real.sin φ ^ 2) ≤ 1) :
    let h₁ : ℝ → ℝ := fun φ => (1 / (2 * Real.pi)) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), h φ ψ
    let h₀ : ℝ := (1 / 2) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * h₁ φ
    let h₁_θ : ℝ → ℝ := fun φ => (1 / (2 * Real.pi)) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), h_θ φ ψ
    let h₀_θ : ℝ := (1 / 2) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * h₁_θ φ
    (h₀_θ ^ 2 + (1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h_θ φ ψ - h₀_θ) ^ 2) * Real.sin θ ^ 2 +
    2 * ((1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h φ ψ - h₀) ^ 2) ≤ Real.sin θ ^ 2 := by
  intro h₁ h₀ h₁_θ h₀_θ
  have hθ_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hhψ_bd0 : ∀ φ ∈ Ioo (0 : ℝ) Real.pi, ∀ ψ, h_ψ φ ψ ^ 2 ≤ Real.sin θ ^ 2 * Real.sin φ ^ 2 := fun φ hφ ψ => by
    have hsp : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
    have h1 := hgrad φ hφ ψ
    have hdiv : h_ψ φ ψ ^ 2 / (Real.sin θ ^ 2 * Real.sin φ ^ 2) ≤ 1 := by
      nlinarith [sq_nonneg (h_θ φ ψ), div_nonneg (sq_nonneg (h_φ φ ψ)) (sq_nonneg (Real.sin θ))]
    exact (div_le_one (by positivity)).mp hdiv
  have hhψ_bd : ∀ φ ∈ Ioo (0 : ℝ) Real.pi, ∀ ψ, h_ψ φ ψ ^ 2 ≤ Real.sin φ ^ 2 := fun φ hφ ψ => by
    have hst1 : Real.sin θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
    nlinarith [hhψ_bd0 φ hφ ψ, sq_nonneg (Real.sin φ)]
  have hS2 := sph_s2_poincare_slice hh_cont hhφ_cont hhψ_cont hh_dφ hh_dψ hh_per hh_osc hhψ_bd
  dsimp only at hS2
  have hh₁θ_cont : Continuous h₁_θ :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hhθ_cont 0 (2 * Real.pi))
  have horth_θ : h₀_θ ^ 2 + (1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h_θ φ ψ - h₀_θ) ^ 2 =
      (1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), h_θ φ ψ ^ 2 := by
    have hsub : ∀ φ, ∫ ψ in (0 : ℝ)..(2 * Real.pi), (h_θ φ ψ - h₀_θ) ^ 2 =
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), h_θ φ ψ ^ 2) -
        2 * h₀_θ * (2 * Real.pi * h₁_θ φ) + 2 * Real.pi * h₀_θ ^ 2 := fun φ => by
      have hc : Continuous (fun ψ => h_θ φ ψ) := hhθ_cont.comp ((continuous_const (y := φ)).prodMk continuous_id)
      have hpt : (fun ψ => (h_θ φ ψ - h₀_θ) ^ 2) =
          fun ψ => (h_θ φ ψ ^ 2 - 2 * h₀_θ * h_θ φ ψ) + h₀_θ ^ 2 := by funext ψ; ring
      have hi1 : IntervalIntegrable (fun ψ => h_θ φ ψ ^ 2) volume 0 (2 * Real.pi) :=
        (hc.pow 2).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun ψ => 2 * h₀_θ * h_θ φ ψ) volume 0 (2 * Real.pi) :=
        (continuous_const.mul hc).intervalIntegrable _ _
      have hi12 : IntervalIntegrable (fun ψ => h_θ φ ψ ^ 2 - 2 * h₀_θ * h_θ φ ψ) volume 0 (2 * Real.pi) :=
        hi1.sub hi2
      have hi3 : IntervalIntegrable (fun _ => h₀_θ ^ 2) volume 0 (2 * Real.pi) :=
        continuous_const.intervalIntegrable _ _
      rw [hpt, intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      dsimp only [h₁_θ]; field_simp [Real.pi_ne_zero]
    simp_rw [hsub]
    have hrew : (fun φ => Real.sin φ * ((∫ ψ in (0 : ℝ)..(2 * Real.pi), h_θ φ ψ ^ 2) -
          2 * h₀_θ * (2 * Real.pi * h₁_θ φ) + 2 * Real.pi * h₀_θ ^ 2)) =
        fun φ => ((Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), h_θ φ ψ ^ 2) -
          (4 * Real.pi * h₀_θ) * (Real.sin φ * h₁_θ φ)) + (2 * Real.pi * h₀_θ ^ 2) * Real.sin φ := by
      funext φ; ring
    have hi1 : IntervalIntegrable (fun φ => Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), h_θ φ ψ ^ 2) volume 0 Real.pi :=
      (Real.continuous_sin.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (show Continuous (Function.uncurry fun φ ψ => h_θ φ ψ ^ 2) from hhθ_cont.pow 2) 0 (2 * Real.pi))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun φ => (4 * Real.pi * h₀_θ) * (Real.sin φ * h₁_θ φ)) volume 0 Real.pi :=
      (continuous_const.mul (Real.continuous_sin.mul hh₁θ_cont)).intervalIntegrable _ _
    have hi12 : IntervalIntegrable (fun φ => (Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), h_θ φ ψ ^ 2) -
        (4 * Real.pi * h₀_θ) * (Real.sin φ * h₁_θ φ)) volume 0 Real.pi := hi1.sub hi2
    have hi3 : IntervalIntegrable (fun φ => (2 * Real.pi * h₀_θ ^ 2) * Real.sin φ) volume 0 Real.pi :=
      (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
    rw [hrew, intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin, Real.cos_pi, Real.cos_zero]
    have hh0_eq : ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * h₁_θ φ = 2 * h₀_θ := by dsimp only [h₀_θ]; ring
    rw [hh0_eq]; field_simp [Real.pi_ne_zero]; ring
  rw [horth_θ]
  have hint_div : IntervalIntegrable (fun φ => (∫ ψ in (0 : ℝ)..(2 * Real.pi), h_ψ φ ψ ^ 2) / Real.sin φ)
      volume 0 Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
    have hc : Continuous (fun φ => ∫ ψ in (0 : ℝ)..(2 * Real.pi), h_ψ φ ψ ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (show Continuous (Function.uncurry fun φ ψ => h_ψ φ ψ ^ 2) from hhψ_cont.pow 2) 0 (2 * Real.pi)
    refine MeasureTheory.IntegrableOn.of_bound measure_Ioo_lt_top
      ((hc.measurable.div Real.continuous_sin.measurable).aestronglyMeasurable) (2 * Real.pi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
    have hsp : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
    have hnn : 0 ≤ ∫ ψ in (0 : ℝ)..(2 * Real.pi), h_ψ φ ψ ^ 2 :=
      intervalIntegral.integral_nonneg (by positivity) fun ψ _ => sq_nonneg _
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hnn, abs_of_pos hsp, div_le_iff₀ hsp]
    have hle : ∫ ψ in (0 : ℝ)..(2 * Real.pi), h_ψ φ ψ ^ 2 ≤ Real.sin φ ^ 2 * (2 * Real.pi) := by
      calc ∫ ψ in (0 : ℝ)..(2 * Real.pi), h_ψ φ ψ ^ 2
          ≤ ∫ _ψ in (0 : ℝ)..(2 * Real.pi), Real.sin φ ^ 2 :=
            intervalIntegral.integral_mono_on (by positivity)
              (((hhψ_cont.comp ((continuous_const (y := φ)).prodMk continuous_id)).pow 2).intervalIntegrable _ _)
              (continuous_const.intervalIntegrable _ _) fun ψ _ => hhψ_bd φ hφ ψ
        _ = Real.sin φ ^ 2 * (2 * Real.pi) := by simp; ring
    nlinarith [Real.sin_le_one φ, Real.pi_pos, sq_nonneg (Real.sin φ)]
  have h1_int : IntervalIntegrable (fun φ => Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), h_θ φ ψ ^ 2) * Real.sin θ ^ 2)
      volume 0 Real.pi :=
    ((Real.continuous_sin.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (Function.uncurry fun φ ψ => h_θ φ ψ ^ 2) from hhθ_cont.pow 2) 0 (2 * Real.pi))).mul
      continuous_const).intervalIntegrable _ _
  have h2_int : IntervalIntegrable (fun φ => Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), h_φ φ ψ ^ 2))
      volume 0 Real.pi :=
    (Real.continuous_sin.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (Function.uncurry fun φ ψ => h_φ φ ψ ^ 2) from hhφ_cont.pow 2) 0 (2 * Real.pi))).intervalIntegrable _ _
  have h23_int : IntervalIntegrable (fun φ => (Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), h_φ φ ψ ^ 2) +
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), h_ψ φ ψ ^ 2) / Real.sin φ) volume 0 Real.pi := h2_int.add hint_div
  have hmono : ∫ φ in (0 : ℝ)..Real.pi,
        (Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), h_θ φ ψ ^ 2) * Real.sin θ ^ 2 +
          (Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), h_φ φ ψ ^ 2) +
            (∫ ψ in (0 : ℝ)..(2 * Real.pi), h_ψ φ ψ ^ 2) / Real.sin φ)) ≤
      ∫ φ in (0 : ℝ)..Real.pi, (2 * Real.pi * Real.sin θ ^ 2) * Real.sin φ := by
    refine intervalIntegral.integral_mono_ae_restrict Real.pi_pos.le
      (h1_int.add h23_int) ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (show ∀ᵐ φ : ℝ ∂volume, φ ≠ 0 by rw [ae_iff]; simp),
      ae_restrict_of_ae (show ∀ᵐ φ : ℝ ∂volume, φ ≠ Real.pi by rw [ae_iff]; simp)] with φ hφ h0 hne
    have hφ_oo : φ ∈ Ioo (0 : ℝ) Real.pi := ⟨lt_of_le_of_ne hφ.1 (Ne.symm h0), lt_of_le_of_ne hφ.2 hne⟩
    have hsp : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_oo.1 hφ_oo.2
    have hpt_grad : ∀ ψ : ℝ,
        Real.sin φ * h_θ φ ψ ^ 2 * Real.sin θ ^ 2 +
          (Real.sin φ * h_φ φ ψ ^ 2 + h_ψ φ ψ ^ 2 / Real.sin φ) ≤ Real.sin θ ^ 2 * Real.sin φ := fun ψ => by
      have hg1 := hgrad φ hφ_oo ψ
      have hmul := mul_le_mul_of_nonneg_left hg1 (mul_nonneg (sq_nonneg (Real.sin θ)) hsp.le)
      have hrew : Real.sin θ ^ 2 * Real.sin φ *
          (h_θ φ ψ ^ 2 + h_φ φ ψ ^ 2 / Real.sin θ ^ 2 + h_ψ φ ψ ^ 2 / (Real.sin θ ^ 2 * Real.sin φ ^ 2)) =
          Real.sin φ * h_θ φ ψ ^ 2 * Real.sin θ ^ 2 +
            (Real.sin φ * h_φ φ ψ ^ 2 + h_ψ φ ψ ^ 2 / Real.sin φ) := by
        field_simp [hθ_ne, hsp.ne']; ring
      linarith
    have hi1 : IntervalIntegrable (fun ψ => Real.sin φ * h_θ φ ψ ^ 2 * Real.sin θ ^ 2) volume 0 (2 * Real.pi) :=
      ((continuous_const.mul ((hhθ_cont.comp ((continuous_const (y := φ)).prodMk continuous_id)).pow 2)).mul
        continuous_const).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun ψ => Real.sin φ * h_φ φ ψ ^ 2) volume 0 (2 * Real.pi) :=
      (continuous_const.mul ((hhφ_cont.comp ((continuous_const (y := φ)).prodMk continuous_id)).pow 2)).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun ψ => h_ψ φ ψ ^ 2 / Real.sin φ) volume 0 (2 * Real.pi) :=
      (((hhψ_cont.comp ((continuous_const (y := φ)).prodMk continuous_id)).pow 2).div_const _).intervalIntegrable _ _
    have hi23 : IntervalIntegrable (fun ψ => Real.sin φ * h_φ φ ψ ^ 2 + h_ψ φ ψ ^ 2 / Real.sin φ) volume 0 (2 * Real.pi) :=
      hi2.add hi3
    have hsum_int : Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), h_θ φ ψ ^ 2) * Real.sin θ ^ 2 +
        (Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), h_φ φ ψ ^ 2) +
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), h_ψ φ ψ ^ 2) / Real.sin φ) =
        ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (Real.sin φ * h_θ φ ψ ^ 2 * Real.sin θ ^ 2 +
            (Real.sin φ * h_φ φ ψ ^ 2 + h_ψ φ ψ ^ 2 / Real.sin φ)) := by
      rw [intervalIntegral.integral_add hi1 hi23, intervalIntegral.integral_add hi2 hi3,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
    rw [hsum_int]
    calc ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (Real.sin φ * h_θ φ ψ ^ 2 * Real.sin θ ^ 2 +
            (Real.sin φ * h_φ φ ψ ^ 2 + h_ψ φ ψ ^ 2 / Real.sin φ))
        ≤ ∫ _ψ in (0 : ℝ)..(2 * Real.pi), (Real.sin θ ^ 2 * Real.sin φ) :=
          intervalIntegral.integral_mono_on (by positivity) (hi1.add hi23) (continuous_const.intervalIntegrable _ _)
            fun ψ _ => hpt_grad ψ
      _ = (2 * Real.pi * Real.sin θ ^ 2) * Real.sin φ := by simp; ring
  have hrhs : ∫ φ in (0 : ℝ)..Real.pi, (2 * Real.pi * Real.sin θ ^ 2) * Real.sin φ =
      4 * Real.pi * Real.sin θ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_pi, Real.cos_zero]; ring
  rw [hrhs, intervalIntegral.integral_add h1_int h23_int, intervalIntegral.integral_mul_const] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 1 / (4 * Real.pi))
  have hrhs2 : (1 / (4 * Real.pi)) * (4 * Real.pi * Real.sin θ ^ 2) = Real.sin θ ^ 2 := by
    field_simp [Real.pi_ne_zero]
  nlinarith

/-- **Integrated `S³` Transverse Poincaré Inequality over `(φ, ψ) ∈ [0, π] × [0, 2π]`:** -/
private lemma sph_s3_transverse_int (r : ℝ)
    {g g_θ : ℝ → ℝ → ℝ → ℝ} {g₀ g₀_θ : ℝ → ℝ}
    (hg_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => g p.1.1 p.1.2 p.2))
    (hgθ_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => g_θ p.1.1 p.1.2 p.2))
    (hg₀_cont : Continuous g₀) (hg₀θ_cont : Continuous g₀_θ)
    (hg_dθ : ∀ θ φ ψ, HasDerivAt (fun x => g x φ ψ) (g_θ θ φ ψ) θ)
    (hg₀_dθ : ∀ θ, HasDerivAt g₀ (g₀_θ θ) θ) :
    3 * ∫ θ in (0 : ℝ)..Real.pi,
          ((1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
            ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) *
          (Real.exp (r * Real.cos θ) * Real.sin θ ^ 2) ≤
      ∫ θ in (0 : ℝ)..Real.pi,
        (((1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
            ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g_θ θ φ ψ - g₀_θ θ) ^ 2) * Real.sin θ ^ 2 +
          2 * ((1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
            ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2)) * Real.exp (r * Real.cos θ) := by
  let w : ℝ → ℝ := fun θ => Real.exp (r * Real.cos θ) * Real.sin θ ^ 2
  have hw_cont : Continuous w := ((continuous_const.mul Real.continuous_cos).rexp).mul (Real.continuous_sin.pow 2)
  have hpt_tr : ∀ φ ψ : ℝ,
      3 * ∫ θ in (0 : ℝ)..Real.pi, (g θ φ ψ - g₀ θ) ^ 2 * w θ ≤
      ∫ θ in (0 : ℝ)..Real.pi, ((g_θ θ φ ψ - g₀_θ θ) ^ 2 * Real.sin θ ^ 2 +
        2 * (g θ φ ψ - g₀ θ) ^ 2) * Real.exp (r * Real.cos θ) := fun φ ψ =>
    poincare_s3_transverse r (fun θ => (hg_dθ θ φ ψ).sub (hg₀_dθ θ))
      ((hgθ_cont.comp ((continuous_id.prodMk (continuous_const (y := φ))).prodMk (continuous_const (y := ψ)))).sub hg₀θ_cont)
  have hφ_tr : ∀ φ ∈ Icc (0 : ℝ) Real.pi,
      3 * ∫ θ in (0 : ℝ)..Real.pi, Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) * w θ ≤
      ∫ θ in (0 : ℝ)..Real.pi,
        (Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (g_θ θ φ ψ - g₀_θ θ) ^ 2) * Real.sin θ ^ 2 +
          2 * (Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2)) * Real.exp (r * Real.cos θ) := by
    intro φ hφ
    have hs_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_mem_Icc hφ
    have hc1 : Continuous (fun p : ℝ × ℝ => (g p.2 φ p.1 - g₀ p.2) ^ 2 * w p.2) :=
      (((hg_cont.comp ((continuous_snd.prodMk (continuous_const (y := φ))).prodMk continuous_fst)).sub
        (hg₀_cont.comp continuous_snd)).pow 2).mul (hw_cont.comp continuous_snd)
    have hc2 : Continuous (fun p : ℝ × ℝ =>
        ((g_θ p.2 φ p.1 - g₀_θ p.2) ^ 2 * Real.sin p.2 ^ 2 + 2 * (g p.2 φ p.1 - g₀ p.2) ^ 2) *
          Real.exp (r * Real.cos p.2)) :=
      (((((hgθ_cont.comp ((continuous_snd.prodMk (continuous_const (y := φ))).prodMk continuous_fst)).sub
        (hg₀θ_cont.comp continuous_snd)).pow 2).mul ((Real.continuous_sin.comp continuous_snd).pow 2)).add
        (continuous_const.mul (((hg_cont.comp ((continuous_snd.prodMk (continuous_const (y := φ))).prodMk continuous_fst)).sub
          (hg₀_cont.comp continuous_snd)).pow 2))).mul
        ((continuous_const.mul (Real.continuous_cos.comp continuous_snd)).rexp)
    have hψ_mono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      ((continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (show Continuous (Function.uncurry fun ψ θ => (g θ φ ψ - g₀ θ) ^ 2 * w θ) from hc1) 0 Real.pi)).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (show Continuous (Function.uncurry fun ψ θ =>
          ((g_θ θ φ ψ - g₀_θ θ) ^ 2 * Real.sin θ ^ 2 + 2 * (g θ φ ψ - g₀ θ) ^ 2) * Real.exp (r * Real.cos θ)) from hc2)
        0 Real.pi).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      fun ψ _ => hpt_tr φ ψ
    dsimp only [Pi.mul_apply] at hψ_mono
    rw [intervalIntegral.integral_const_mul] at hψ_mono
    have hsw1 : ∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi, (g θ φ ψ - g₀ θ) ^ 2 * w θ =
        ∫ θ in (0 : ℝ)..Real.pi, (∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) * w θ := by
      rw [intervalIntegral_swap_continuous (by positivity) Real.pi_pos.le hc1]
      exact intervalIntegral.integral_congr fun θ _ => intervalIntegral.integral_mul_const _ _
    have hsw2 : ∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
          ((g_θ θ φ ψ - g₀_θ θ) ^ 2 * Real.sin θ ^ 2 + 2 * (g θ φ ψ - g₀ θ) ^ 2) * Real.exp (r * Real.cos θ) =
        ∫ θ in (0 : ℝ)..Real.pi,
          ((∫ ψ in (0 : ℝ)..(2 * Real.pi), (g_θ θ φ ψ - g₀_θ θ) ^ 2) * Real.sin θ ^ 2 +
            2 * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) * Real.exp (r * Real.cos θ) := by
      rw [intervalIntegral_swap_continuous (by positivity) Real.pi_pos.le hc2]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hA : IntervalIntegrable (fun ψ => (g_θ θ φ ψ - g₀_θ θ) ^ 2 * Real.sin θ ^ 2) volume 0 (2 * Real.pi) :=
        ((((hgθ_cont.comp (((continuous_const (y := θ)).prodMk (continuous_const (y := φ))).prodMk continuous_id)).sub
          continuous_const).pow 2).mul continuous_const).intervalIntegrable _ _
      have hB : IntervalIntegrable (fun ψ => 2 * (g θ φ ψ - g₀ θ) ^ 2) volume 0 (2 * Real.pi) :=
        (continuous_const.mul (((hg_cont.comp (((continuous_const (y := θ)).prodMk (continuous_const (y := φ))).prodMk continuous_id)).sub
          continuous_const).pow 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add hA hB,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    rw [hsw1, hsw2] at hψ_mono
    have hmul := mul_le_mul_of_nonneg_left hψ_mono hs_nn
    have hLrew : Real.sin φ * (3 * ∫ θ in (0 : ℝ)..Real.pi, (∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) * w θ) =
        3 * ∫ θ in (0 : ℝ)..Real.pi, Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) * w θ := by
      rw [show Real.sin φ * (3 * ∫ θ in (0 : ℝ)..Real.pi, (∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) * w θ) =
            3 * (Real.sin φ * ∫ θ in (0 : ℝ)..Real.pi, (∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) * w θ) by ring,
          ← intervalIntegral.integral_const_mul]
      congr 1; exact intervalIntegral.integral_congr fun θ _ => by ring
    have hRrew : Real.sin φ * ∫ θ in (0 : ℝ)..Real.pi,
          ((∫ ψ in (0 : ℝ)..(2 * Real.pi), (g_θ θ φ ψ - g₀_θ θ) ^ 2) * Real.sin θ ^ 2 +
            2 * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) * Real.exp (r * Real.cos θ) =
        ∫ θ in (0 : ℝ)..Real.pi,
          (Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (g_θ θ φ ψ - g₀_θ θ) ^ 2) * Real.sin θ ^ 2 +
            2 * (Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2)) * Real.exp (r * Real.cos θ) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ => by ring
    rw [hLrew, hRrew] at hmul; exact hmul
  have hcontA : Continuous (fun p : ℝ × ℝ => Real.sin p.1 * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (g p.2 p.1 ψ - g₀ p.2) ^ 2)) :=
    (Real.continuous_sin.comp continuous_fst).mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (show Continuous (Function.uncurry fun (p : ℝ × ℝ) (ψ : ℝ) => (g p.2 p.1 ψ - g₀ p.2) ^ 2) from
          ((hg_cont.comp ((continuous_snd.comp continuous_fst |>.prodMk (continuous_fst.comp continuous_fst)) |>.prodMk continuous_snd)).sub
            (hg₀_cont.comp (continuous_snd.comp continuous_fst))).pow 2) 0 (2 * Real.pi))
  have hcontB : Continuous (fun p : ℝ × ℝ => Real.sin p.1 * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (g_θ p.2 p.1 ψ - g₀_θ p.2) ^ 2)) :=
    (Real.continuous_sin.comp continuous_fst).mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (show Continuous (Function.uncurry fun (p : ℝ × ℝ) (ψ : ℝ) => (g_θ p.2 p.1 ψ - g₀_θ p.2) ^ 2) from
          ((hgθ_cont.comp ((continuous_snd.comp continuous_fst |>.prodMk (continuous_fst.comp continuous_fst)) |>.prodMk continuous_snd)).sub
            (hg₀θ_cont.comp (continuous_snd.comp continuous_fst))).pow 2) 0 (2 * Real.pi))
  have hL_cont : Continuous (fun p : ℝ × ℝ =>
      Real.sin p.1 * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (g p.2 p.1 ψ - g₀ p.2) ^ 2) * w p.2) :=
    hcontA.mul (hw_cont.comp continuous_snd)
  have hR_cont : Continuous (fun p : ℝ × ℝ =>
      (Real.sin p.1 * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (g_θ p.2 p.1 ψ - g₀_θ p.2) ^ 2) * Real.sin p.2 ^ 2 +
        2 * (Real.sin p.1 * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g p.2 p.1 ψ - g₀ p.2) ^ 2)) * Real.exp (r * Real.cos p.2)) :=
    ((hcontB.mul ((Real.continuous_sin.comp continuous_snd).pow 2)).add (continuous_const.mul hcontA)).mul
      ((continuous_const.mul (Real.continuous_cos.comp continuous_snd)).rexp)
  have hφ_int := intervalIntegral.integral_mono_on Real.pi_pos.le
    ((continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (Function.uncurry fun φ θ =>
        Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) * w θ) from hL_cont) 0 Real.pi)).intervalIntegrable (μ := volume) 0 Real.pi)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (Function.uncurry fun φ θ =>
        (Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (g_θ θ φ ψ - g₀_θ θ) ^ 2) * Real.sin θ ^ 2 +
          2 * (Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2)) * Real.exp (r * Real.cos θ)) from hR_cont)
      0 Real.pi).intervalIntegrable (μ := volume) 0 Real.pi)
    hφ_tr
  have hswL := intervalIntegral_swap_continuous
    (f := fun φ θ => Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) * w θ)
    Real.pi_pos.le Real.pi_pos.le hL_cont
  have hswR := intervalIntegral_swap_continuous
    (f := fun φ θ =>
      (Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (g_θ θ φ ψ - g₀_θ θ) ^ 2) * Real.sin θ ^ 2 +
        2 * (Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2)) * Real.exp (r * Real.cos θ))
    Real.pi_pos.le Real.pi_pos.le hR_cont
  dsimp only [Pi.mul_apply] at hφ_int
  rw [intervalIntegral.integral_const_mul, hswL, hswR] at hφ_int
  have hmul := mul_le_mul_of_nonneg_left hφ_int (by positivity : (0 : ℝ) ≤ 1 / (4 * Real.pi))
  have hL_eq : (1 / (4 * Real.pi)) * (3 * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
      Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) * w θ) =
      3 * ∫ θ in (0 : ℝ)..Real.pi,
        ((1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) * w θ := by
    rw [show (1 / (4 * Real.pi)) * (3 * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
          Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) * w θ) =
        3 * ((1 / (4 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
          Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) * w θ) by ring,
        ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [intervalIntegral.integral_mul_const]; ring
  have hR_eq : (1 / (4 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
      (Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (g_θ θ φ ψ - g₀_θ θ) ^ 2) * Real.sin θ ^ 2 +
        2 * (Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2)) * Real.exp (r * Real.cos θ) =
      ∫ θ in (0 : ℝ)..Real.pi,
        (((1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
            ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g_θ θ φ ψ - g₀_θ θ) ^ 2) * Real.sin θ ^ 2 +
          2 * ((1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
            ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2)) * Real.exp (r * Real.cos θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hiB : IntervalIntegrable (fun φ => Real.sin φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (g_θ θ φ ψ - g₀_θ θ) ^ 2) * Real.sin θ ^ 2)
        volume 0 Real.pi :=
      ((hcontB.comp (continuous_id.prodMk (continuous_const (y := θ)))).mul continuous_const).intervalIntegrable _ _
    have hiA : IntervalIntegrable (fun φ => 2 * (Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2))
        volume 0 Real.pi :=
      (continuous_const.mul (hcontA.comp (continuous_id.prodMk (continuous_const (y := θ))))).intervalIntegrable _ _
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add hiB hiA,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    ring
  linarith

/-- **Abstract 3D `S³` Spherical vMF Poincaré Assembly (`3 * varZ ≤ Z`):**
Purely in spherical coordinates `(θ, φ, ψ)` with zero unfolding of `su2Mollify`/`su2Sph`! -/
private lemma sph_s3_poincare_assemble (r μ Z varZ : ℝ)
    {g g_θ g_φ g_ψ : ℝ → ℝ → ℝ → ℝ}
    (hg_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => g p.1.1 p.1.2 p.2))
    (hgθ_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => g_θ p.1.1 p.1.2 p.2))
    (hgφ_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => g_φ p.1.1 p.1.2 p.2))
    (hgψ_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => g_ψ p.1.1 p.1.2 p.2))
    (hg_dθ : ∀ θ φ ψ, HasDerivAt (fun x => g x φ ψ) (g_θ θ φ ψ) θ)
    (hg_dφ : ∀ θ φ ψ, HasDerivAt (fun x => g θ x ψ) (g_φ θ φ ψ) φ)
    (hg_dψ : ∀ θ φ ψ, HasDerivAt (fun x => g θ φ x) (g_ψ θ φ ψ) ψ)
    (hg_per : ∀ θ φ ψ, g θ φ (ψ + 2 * Real.pi) = g θ φ ψ)
    (hg_osc : ∀ θ φ ψ ψ', |g θ φ ψ - g θ φ ψ'| ≤ 2 * |Real.sin φ|)
    (hgrad : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, ∀ φ ∈ Ioo (0 : ℝ) Real.pi, ∀ ψ,
      g_θ θ φ ψ ^ 2 + g_φ θ φ ψ ^ 2 / Real.sin θ ^ 2 + g_ψ θ φ ψ ^ 2 / (Real.sin θ ^ 2 * Real.sin φ ^ 2) ≤ 1)
    (hZ : Z = (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (r * Real.cos θ) * Real.sin θ ^ 2)
    (hmean : (1 / (2 * Real.pi ^ 2)) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 *
        ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - μ) * Real.exp (r * Real.cos θ) = 0)
    (hvar : varZ = (1 / (2 * Real.pi ^ 2)) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 *
        ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - μ) ^ 2 * Real.exp (r * Real.cos θ)) :
    3 * varZ ≤ Z := by
  let g₁ : ℝ → ℝ → ℝ := fun θ φ => (1 / (2 * Real.pi)) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), g θ φ ψ
  let g₀ : ℝ → ℝ := fun θ => (1 / 2) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * g₁ θ φ
  let g₁_θ : ℝ → ℝ → ℝ := fun θ φ => (1 / (2 * Real.pi)) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), g_θ θ φ ψ
  let g₀_θ : ℝ → ℝ := fun θ => (1 / 2) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * g₁_θ θ φ
  let w : ℝ → ℝ := fun θ => Real.exp (r * Real.cos θ) * Real.sin θ ^ 2
  have hw_cont : Continuous w := ((continuous_const.mul Real.continuous_cos).rexp).mul (Real.continuous_sin.pow 2)
  have hg₁_cont : Continuous (fun p : ℝ × ℝ => g₁ p.1 p.2) :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_cont 0 (2 * Real.pi))
  have hg₁θ_cont : Continuous (fun p : ℝ × ℝ => g₁_θ p.1 p.2) :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgθ_cont 0 (2 * Real.pi))
  have hg₁_dθ : ∀ θ φ, HasDerivAt (fun x => g₁ x φ) (g₁_θ θ φ) θ := fun θ φ =>
    (diff_intervalIntegral_param 0 (2 * Real.pi) (by positivity) (fun x ψ => g x φ ψ) (fun x ψ => g_θ x φ ψ)
      (hg_cont.comp ((continuous_fst.prodMk (continuous_const (y := φ))).prodMk continuous_snd))
      (hgθ_cont.comp ((continuous_fst.prodMk (continuous_const (y := φ))).prodMk continuous_snd))
      (fun x ψ => hg_dθ x φ ψ) θ).const_mul _
  have hg₀_dθ : ∀ θ, HasDerivAt g₀ (g₀_θ θ) θ := fun θ =>
    (diff_intervalIntegral_param 0 Real.pi Real.pi_pos.le (fun x φ => Real.sin φ * g₁ x φ) (fun x φ => Real.sin φ * g₁_θ x φ)
      ((Real.continuous_sin.comp continuous_snd).mul hg₁_cont)
      ((Real.continuous_sin.comp continuous_snd).mul hg₁θ_cont)
      (fun x φ => (hg₁_dθ x φ).const_mul (Real.sin φ)) θ).const_mul _
  have hg₀_cont : Continuous g₀ :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (Function.uncurry fun θ φ => Real.sin φ * g₁ θ φ) from
        (Real.continuous_sin.comp continuous_snd).mul hg₁_cont) 0 Real.pi)
  have hg₀θ_cont : Continuous g₀_θ :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (Function.uncurry fun θ φ => Real.sin φ * g₁_θ θ φ) from
        (Real.continuous_sin.comp continuous_snd).mul hg₁θ_cont) 0 Real.pi)
  have hmean_g0 : ∫ θ in (0 : ℝ)..Real.pi, (g₀ θ - μ) * w θ = 0 := by
    have hinner : ∀ θ, (∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - μ) * Real.exp (r * Real.cos θ)) =
        (4 * Real.pi) * (g₀ θ - μ) * Real.exp (r * Real.cos θ) := fun θ => by
      have h1 : ∀ φ, ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - μ) * Real.exp (r * Real.cos θ) =
          (2 * Real.pi * Real.exp (r * Real.cos θ)) * (g₁ θ φ - μ) := fun φ => by
        have hc : Continuous (fun ψ => g θ φ ψ) :=
          hg_cont.comp (((continuous_const (y := θ)).prodMk (continuous_const (y := φ))).prodMk continuous_id)
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        dsimp only [g₁]; field_simp [Real.pi_ne_zero]
      simp_rw [h1]
      have hi1 : IntervalIntegrable (fun φ => Real.sin φ * g₁ θ φ) volume 0 Real.pi :=
        (Real.continuous_sin.mul (hg₁_cont.comp ((continuous_const (y := θ)).prodMk continuous_id))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun φ => μ * Real.sin φ) volume 0 Real.pi :=
        (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
      rw [show (fun φ => Real.sin φ * (2 * Real.pi * Real.exp (r * Real.cos θ) * (g₁ θ φ - μ))) =
            fun φ => (2 * Real.pi * Real.exp (r * Real.cos θ)) * (Real.sin φ * g₁ θ φ - μ * Real.sin φ) by funext φ; ring,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1 hi2,
          intervalIntegral.integral_const_mul, integral_sin, Real.cos_pi, Real.cos_zero]
      dsimp only [g₀]; ring
    simp_rw [hinner] at hmean
    have hrew : (fun θ => Real.sin θ ^ 2 * (4 * Real.pi * (g₀ θ - μ) * Real.exp (r * Real.cos θ))) =
        fun θ => (4 * Real.pi) * ((g₀ θ - μ) * w θ) := by funext θ; dsimp only [w]; ring
    rw [hrew, intervalIntegral.integral_const_mul] at hmean
    have hfac : (1 / (2 * Real.pi ^ 2)) * (4 * Real.pi) ≠ 0 := by positivity
    have hprod : ((1 / (2 * Real.pi ^ 2)) * (4 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi, (g₀ θ - μ) * w θ = 0 := by
      linarith
    exact (mul_eq_zero.mp hprod).resolve_left hfac
  have hc_tr2 : Continuous (fun θ => (1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (Function.uncurry fun θ φ => Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) from
        (Real.continuous_sin.comp continuous_snd).mul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (show Continuous (Function.uncurry fun (p : ℝ × ℝ) (ψ : ℝ) => (g p.1 p.2 ψ - g₀ p.1) ^ 2) from
              (hg_cont.sub (hg₀_cont.comp (continuous_fst.comp continuous_fst))).pow 2) 0 (2 * Real.pi))) 0 Real.pi)
  have hc_tr1 : Continuous (fun θ => (1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g_θ θ φ ψ - g₀_θ θ) ^ 2) :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (Function.uncurry fun θ φ => Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g_θ θ φ ψ - g₀_θ θ) ^ 2) from
        (Real.continuous_sin.comp continuous_snd).mul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (show Continuous (Function.uncurry fun (p : ℝ × ℝ) (ψ : ℝ) => (g_θ p.1 p.2 ψ - g₀_θ p.1) ^ 2) from
              (hgθ_cont.sub (hg₀θ_cont.comp (continuous_fst.comp continuous_fst))).pow 2) 0 (2 * Real.pi))) 0 Real.pi)
  have hVar_sph : varZ =
      (2 / Real.pi) * ((∫ θ in (0 : ℝ)..Real.pi, (g₀ θ - μ) ^ 2 * w θ) +
        ∫ θ in (0 : ℝ)..Real.pi,
          ((1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
            ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) * w θ) := by
    rw [hvar]
    have hinner : ∀ θ,
        (∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - μ) ^ 2 * Real.exp (r * Real.cos θ)) =
        (4 * Real.pi) * ((g₀ θ - μ) ^ 2 +
          (1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
            ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) * Real.exp (r * Real.cos θ) := fun θ => by
      have h1 : ∀ φ, ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - μ) ^ 2 * Real.exp (r * Real.cos θ) =
          Real.exp (r * Real.cos θ) * ((∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) +
            2 * (g₀ θ - μ) * (2 * Real.pi * (g₁ θ φ - g₀ θ)) + 2 * Real.pi * (g₀ θ - μ) ^ 2) := fun φ => by
        rw [intervalIntegral.integral_mul_const]
        have hc : Continuous (fun ψ => g θ φ ψ) :=
          hg_cont.comp (((continuous_const (y := θ)).prodMk (continuous_const (y := φ))).prodMk continuous_id)
        have hpt : (fun ψ => (g θ φ ψ - μ) ^ 2) =
            fun ψ => ((g θ φ ψ - g₀ θ) ^ 2 + 2 * (g₀ θ - μ) * (g θ φ ψ - g₀ θ)) + (g₀ θ - μ) ^ 2 := by
          funext ψ; ring
        have hmean1 : ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) = 2 * Real.pi * (g₁ θ φ - g₀ θ) := by
          rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
            intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          dsimp only [g₁]; field_simp [Real.pi_ne_zero]
        have hi1 : IntervalIntegrable (fun ψ => (g θ φ ψ - g₀ θ) ^ 2) volume 0 (2 * Real.pi) :=
          ((hc.sub continuous_const).pow 2).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun ψ => 2 * (g₀ θ - μ) * (g θ φ ψ - g₀ θ)) volume 0 (2 * Real.pi) :=
          (continuous_const.mul (hc.sub continuous_const)).intervalIntegrable _ _
        have hi12 : IntervalIntegrable (fun ψ => (g θ φ ψ - g₀ θ) ^ 2 + 2 * (g₀ θ - μ) * (g θ φ ψ - g₀ θ)) volume 0 (2 * Real.pi) :=
          hi1.add hi2
        have hi3 : IntervalIntegrable (fun _ => (g₀ θ - μ) ^ 2) volume 0 (2 * Real.pi) :=
          continuous_const.intervalIntegrable _ _
        rw [hpt, intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, hmean1, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        ring
      simp_rw [h1]
      have hiA : IntervalIntegrable (fun φ => Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) volume 0 Real.pi :=
        (Real.continuous_sin.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (show Continuous (Function.uncurry fun φ ψ => (g θ φ ψ - g₀ θ) ^ 2) from
            ((hg_cont.comp (((continuous_const (y := θ)).prodMk continuous_fst).prodMk continuous_snd)).sub continuous_const).pow 2)
          0 (2 * Real.pi))).intervalIntegrable _ _
      have hiB : IntervalIntegrable (fun φ => (4 * Real.pi * (g₀ θ - μ)) * (Real.sin φ * (g₁ θ φ - g₀ θ))) volume 0 Real.pi :=
        (continuous_const.mul (Real.continuous_sin.mul
          ((hg₁_cont.comp ((continuous_const (y := θ)).prodMk continuous_id)).sub continuous_const))).intervalIntegrable _ _
      have hiAB : IntervalIntegrable (fun φ => (Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) +
          (4 * Real.pi * (g₀ θ - μ)) * (Real.sin φ * (g₁ θ φ - g₀ θ))) volume 0 Real.pi := hiA.add hiB
      have hiC : IntervalIntegrable (fun φ => (2 * Real.pi * (g₀ θ - μ) ^ 2) * Real.sin φ) volume 0 Real.pi :=
        (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
      have hzero2 : ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * (g₁ θ φ - g₀ θ) = 0 := by
        have h1' : IntervalIntegrable (fun φ => Real.sin φ * g₁ θ φ) volume 0 Real.pi :=
          (Real.continuous_sin.mul (hg₁_cont.comp ((continuous_const (y := θ)).prodMk continuous_id))).intervalIntegrable _ _
        have h2' : IntervalIntegrable (fun φ => g₀ θ * Real.sin φ) volume 0 Real.pi :=
          (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
        rw [show (fun φ => Real.sin φ * (g₁ θ φ - g₀ θ)) = fun φ => Real.sin φ * g₁ θ φ - g₀ θ * Real.sin φ by funext φ; ring,
            intervalIntegral.integral_sub h1' h2', intervalIntegral.integral_const_mul, integral_sin, Real.cos_pi, Real.cos_zero]
        dsimp only [g₀]; ring
      have hrew : (fun φ => Real.sin φ * (Real.exp (r * Real.cos θ) *
            ((∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) +
              2 * (g₀ θ - μ) * (2 * Real.pi * (g₁ θ φ - g₀ θ)) + 2 * Real.pi * (g₀ θ - μ) ^ 2))) =
          fun φ => Real.exp (r * Real.cos θ) *
            (((Real.sin φ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) +
              (4 * Real.pi * (g₀ θ - μ)) * (Real.sin φ * (g₁ θ φ - g₀ θ))) +
              (2 * Real.pi * (g₀ θ - μ) ^ 2) * Real.sin φ) := by funext φ; ring
      rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hiAB hiC,
        intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_const_mul, hzero2, mul_zero, add_zero,
        intervalIntegral.integral_const_mul, integral_sin, Real.cos_pi, Real.cos_zero]
      field_simp [Real.pi_ne_zero]; ring
    simp_rw [hinner]
    have hiV1 : IntervalIntegrable (fun θ => (g₀ θ - μ) ^ 2 * w θ) volume 0 Real.pi :=
      (((hg₀_cont.sub continuous_const).pow 2).mul hw_cont).intervalIntegrable _ _
    have hiV2 : IntervalIntegrable (fun θ => ((1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) * w θ) volume 0 Real.pi :=
      (hc_tr2.mul hw_cont).intervalIntegrable _ _
    have hrew : (fun θ => Real.sin θ ^ 2 * (4 * Real.pi * ((g₀ θ - μ) ^ 2 +
          (1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
            ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) * Real.exp (r * Real.cos θ))) =
        fun θ => (4 * Real.pi) * ((g₀ θ - μ) ^ 2 * w θ +
          ((1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
            ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) * w θ) := by
      funext θ; dsimp only [w]; ring
    rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hiV1 hiV2]
    field_simp [Real.pi_ne_zero]; ring
  have hS3_rad : 3 * ∫ θ in (0 : ℝ)..Real.pi, (g₀ θ - μ) ^ 2 * w θ ≤
      ∫ θ in (0 : ℝ)..Real.pi, g₀_θ θ ^ 2 * w θ :=
    poincare_s3_radial r (fun θ => (hg₀_dθ θ).sub_const μ) hg₀θ_cont hmean_g0
  have hS3_tr := sph_s3_transverse_int r hg_cont hgθ_cont hg₀_cont hg₀θ_cont hg_dθ hg₀_dθ
  have hS2_comb : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      (g₀_θ θ ^ 2 + (1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g_θ θ φ ψ - g₀_θ θ) ^ 2) * Real.sin θ ^ 2 +
      2 * ((1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2) ≤ Real.sin θ ^ 2 := fun θ hθ =>
    sph_s2_comb_slice hθ
      (hg_cont.comp (((continuous_const (y := θ)).prodMk continuous_fst).prodMk continuous_snd))
      (hgθ_cont.comp (((continuous_const (y := θ)).prodMk continuous_fst).prodMk continuous_snd))
      (hgφ_cont.comp (((continuous_const (y := θ)).prodMk continuous_fst).prodMk continuous_snd))
      (hgψ_cont.comp (((continuous_const (y := θ)).prodMk continuous_fst).prodMk continuous_snd))
      (fun φ ψ => hg_dφ θ φ ψ) (fun φ ψ => hg_dψ θ φ ψ)
      (fun φ ψ => hg_per θ φ ψ) (fun φ ψ ψ' => hg_osc θ φ ψ ψ') (hgrad θ hθ)
  have hiR1 : IntervalIntegrable (fun θ => g₀_θ θ ^ 2 * w θ) volume 0 Real.pi :=
    ((hg₀θ_cont.pow 2).mul hw_cont).intervalIntegrable _ _
  have hiR2 : IntervalIntegrable (fun θ =>
      (((1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g_θ θ φ ψ - g₀_θ θ) ^ 2) * Real.sin θ ^ 2 +
        2 * ((1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2)) * Real.exp (r * Real.cos θ)) volume 0 Real.pi :=
    (((hc_tr1.mul (Real.continuous_sin.pow 2)).add (continuous_const.mul hc_tr2)).mul
      ((continuous_const.mul Real.continuous_cos).rexp)).intervalIntegrable _ _
  have hRHS_le : (∫ θ in (0 : ℝ)..Real.pi, g₀_θ θ ^ 2 * w θ) +
      (∫ θ in (0 : ℝ)..Real.pi,
        (((1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
            ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g_θ θ φ ψ - g₀_θ θ) ^ 2) * Real.sin θ ^ 2 +
          2 * ((1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
            ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2)) * Real.exp (r * Real.cos θ)) ≤
      ∫ θ in (0 : ℝ)..Real.pi, w θ := by
    rw [← intervalIntegral.integral_add hiR1 hiR2]
    refine intervalIntegral.integral_mono_ae_restrict Real.pi_pos.le (hiR1.add hiR2) (hw_cont.intervalIntegrable _ _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (show ∀ᵐ θ : ℝ ∂volume, θ ≠ 0 by rw [ae_iff]; simp),
      ae_restrict_of_ae (show ∀ᵐ θ : ℝ ∂volume, θ ≠ Real.pi by rw [ae_iff]; simp)] with θ hθ h0 hne
    have hθ_oo : θ ∈ Ioo (0 : ℝ) Real.pi := ⟨lt_of_le_of_ne hθ.1 (Ne.symm h0), lt_of_le_of_ne hθ.2 hne⟩
    have h1 := hS2_comb θ hθ_oo
    have hrew : g₀_θ θ ^ 2 * w θ +
        (((1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
            ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g_θ θ φ ψ - g₀_θ θ) ^ 2) * Real.sin θ ^ 2 +
          2 * ((1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
            ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2)) * Real.exp (r * Real.cos θ) =
        ((g₀_θ θ ^ 2 + (1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
            ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g_θ θ φ ψ - g₀_θ θ) ^ 2) * Real.sin θ ^ 2 +
          2 * ((1 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
            ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - g₀ θ) ^ 2)) * Real.exp (r * Real.cos θ) := by
      dsimp only [w]; ring
    rw [hrew]; dsimp only [w]
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (r * Real.cos θ)).le
    linarith
  rw [hVar_sph, hZ]
  have h2pi : 0 ≤ 2 / Real.pi := by positivity
  nlinarith [hS3_rad, hS3_tr, hRHS_le]

/-- **Sharp All-$r$ vMF Poincaré for Smooth Mollified 1-Lip Functions (`su2Var (r • e0) (su2Mollify M f) ≤ 1 / 3`):**
Applies `su2Haar_sph_eq` + `su2Mollify_sph_grad_sq_le_one` + `sph_s3_poincare_assemble`! -/
private lemma su2_vmf_poincare_three_mollify (r M : ℝ) {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    su2Var (fun k => r * e0Vec k) (su2Mollify M f) ≤ 1 / 3 := by
  have hf_cont : Continuous f := continuous_of_isChordalLip1_local hf
  set F : SU2 → ℝ := su2Mollify M f
  have hF_lip : IsChordalLip1 F := su2Mollify_isChordalLip1 M hf
  have hF_cont : Continuous F := continuous_of_isChordalLip1_local hF_lip
  set V : Fin 4 → ℝ := fun k => r * e0Vec k
  have hZ_pos : 0 < su2Z V := su2Z_pos V
  set μ : ℝ := su2Expect V F
  let g : ℝ → ℝ → ℝ → ℝ := fun θ φ ψ => F (su2Sph θ φ ψ)
  let g_θ : ℝ → ℝ → ℝ → ℝ := fun θ φ ψ => qdot (su2MollifyGrad M f (su2Sph θ φ ψ).1) (dThetaSph θ φ ψ)
  let g_φ : ℝ → ℝ → ℝ → ℝ := fun θ φ ψ => qdot (su2MollifyGrad M f (su2Sph θ φ ψ).1) (dPhiSph θ φ ψ)
  let g_ψ : ℝ → ℝ → ℝ → ℝ := fun θ φ ψ => qdot (su2MollifyGrad M f (su2Sph θ φ ψ).1) (dPsiSph θ φ ψ)
  have hg_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => g p.1.1 p.1.2 p.2) := hF_cont.comp continuous_su2Sph
  have hgrad_cont : ∀ k : Fin 4, Continuous (fun p : (ℝ × ℝ) × ℝ => su2MollifyGrad M f (su2Sph p.1.1 p.1.2 p.2).1 k) :=
    fun k => (continuous_su2MollifyGrad_coord M hf_cont k).comp (continuous_pi continuous_su2Sph_coord)
  have hcθ : Continuous (fun p : (ℝ × ℝ) × ℝ => p.1.1) := continuous_fst.comp continuous_fst
  have hcφ : Continuous (fun p : (ℝ × ℝ) × ℝ => p.1.2) := continuous_snd.comp continuous_fst
  have hcψ : Continuous (fun p : (ℝ × ℝ) × ℝ => p.2) := continuous_snd
  have hgθ_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => g_θ p.1.1 p.1.2 p.2) := by
    change Continuous (fun p : (ℝ × ℝ) × ℝ =>
      su2MollifyGrad M f (su2Sph p.1.1 p.1.2 p.2).1 0 * (-Real.sin p.1.1) +
      su2MollifyGrad M f (su2Sph p.1.1 p.1.2 p.2).1 1 * (Real.cos p.1.1 * Real.cos p.1.2) +
      su2MollifyGrad M f (su2Sph p.1.1 p.1.2 p.2).1 2 * (Real.cos p.1.1 * Real.sin p.1.2 * Real.cos p.2) +
      su2MollifyGrad M f (su2Sph p.1.1 p.1.2 p.2).1 3 * (Real.cos p.1.1 * Real.sin p.1.2 * Real.sin p.2))
    exact ((((hgrad_cont 0).mul (Real.continuous_sin.comp hcθ).neg).add
      ((hgrad_cont 1).mul ((Real.continuous_cos.comp hcθ).mul (Real.continuous_cos.comp hcφ)))).add
      ((hgrad_cont 2).mul (((Real.continuous_cos.comp hcθ).mul (Real.continuous_sin.comp hcφ)).mul (Real.continuous_cos.comp hcψ)))).add
      ((hgrad_cont 3).mul (((Real.continuous_cos.comp hcθ).mul (Real.continuous_sin.comp hcφ)).mul (Real.continuous_sin.comp hcψ)))
  have hgφ_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => g_φ p.1.1 p.1.2 p.2) := by
    change Continuous (fun p : (ℝ × ℝ) × ℝ =>
      su2MollifyGrad M f (su2Sph p.1.1 p.1.2 p.2).1 0 * 0 +
      su2MollifyGrad M f (su2Sph p.1.1 p.1.2 p.2).1 1 * (-Real.sin p.1.1 * Real.sin p.1.2) +
      su2MollifyGrad M f (su2Sph p.1.1 p.1.2 p.2).1 2 * (Real.sin p.1.1 * Real.cos p.1.2 * Real.cos p.2) +
      su2MollifyGrad M f (su2Sph p.1.1 p.1.2 p.2).1 3 * (Real.sin p.1.1 * Real.cos p.1.2 * Real.sin p.2))
    exact ((((hgrad_cont 0).mul continuous_const).add
      ((hgrad_cont 1).mul ((Real.continuous_sin.comp hcθ).neg.mul (Real.continuous_sin.comp hcφ)))).add
      ((hgrad_cont 2).mul (((Real.continuous_sin.comp hcθ).mul (Real.continuous_cos.comp hcφ)).mul (Real.continuous_cos.comp hcψ)))).add
      ((hgrad_cont 3).mul (((Real.continuous_sin.comp hcθ).mul (Real.continuous_cos.comp hcφ)).mul (Real.continuous_sin.comp hcψ)))
  have hgψ_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => g_ψ p.1.1 p.1.2 p.2) := by
    change Continuous (fun p : (ℝ × ℝ) × ℝ =>
      su2MollifyGrad M f (su2Sph p.1.1 p.1.2 p.2).1 0 * 0 +
      su2MollifyGrad M f (su2Sph p.1.1 p.1.2 p.2).1 1 * 0 +
      su2MollifyGrad M f (su2Sph p.1.1 p.1.2 p.2).1 2 * (-Real.sin p.1.1 * Real.sin p.1.2 * Real.sin p.2) +
      su2MollifyGrad M f (su2Sph p.1.1 p.1.2 p.2).1 3 * (Real.sin p.1.1 * Real.sin p.1.2 * Real.cos p.2))
    exact ((((hgrad_cont 0).mul continuous_const).add ((hgrad_cont 1).mul continuous_const)).add
      ((hgrad_cont 2).mul (((Real.continuous_sin.comp hcθ).neg.mul (Real.continuous_sin.comp hcφ)).mul (Real.continuous_sin.comp hcψ)))).add
      ((hgrad_cont 3).mul (((Real.continuous_sin.comp hcθ).mul (Real.continuous_sin.comp hcφ)).mul (Real.continuous_cos.comp hcψ)))
  have hg_dθ : ∀ θ φ ψ, HasDerivAt (fun x => g x φ ψ) (g_θ θ φ ψ) θ := fun θ φ ψ => by
    have hrew : (fun x => g x φ ψ) = fun x => su2MollifyExt M f (su2Sph x φ ψ).1 := funext fun x => su2Mollify_eq_ext M f _
    rw [hrew]
    refine hasDerivAt_su2MollifyExt_comp M hf_cont (γ := fun x => (su2Sph x φ ψ).1)
      (γ' := fun x => dThetaSph x φ ψ) ?_ ?_ θ
    · intro k x; fin_cases k
      · change HasDerivAt (fun t => Real.cos t) (-Real.sin x) x; exact Real.hasDerivAt_cos x
      · change HasDerivAt (fun t => Real.sin t * Real.cos φ) (Real.cos x * Real.cos φ) x
        exact (Real.hasDerivAt_sin x).mul_const _
      · change HasDerivAt (fun t => Real.sin t * Real.sin φ * Real.cos ψ) (Real.cos x * Real.sin φ * Real.cos ψ) x
        exact ((Real.hasDerivAt_sin x).mul_const _).mul_const _
      · change HasDerivAt (fun t => Real.sin t * Real.sin φ * Real.sin ψ) (Real.cos x * Real.sin φ * Real.sin ψ) x
        exact ((Real.hasDerivAt_sin x).mul_const _).mul_const _
    · intro k; fin_cases k
      · change Continuous (fun t => -Real.sin t); fun_prop
      · change Continuous (fun t => Real.cos t * Real.cos φ); fun_prop
      · change Continuous (fun t => Real.cos t * Real.sin φ * Real.cos ψ); fun_prop
      · change Continuous (fun t => Real.cos t * Real.sin φ * Real.sin ψ); fun_prop
  have hg_dφ : ∀ θ φ ψ, HasDerivAt (fun x => g θ x ψ) (g_φ θ φ ψ) φ := fun θ φ ψ => by
    have hrew : (fun x => g θ x ψ) = fun x => su2MollifyExt M f (su2Sph θ x ψ).1 := funext fun x => su2Mollify_eq_ext M f _
    rw [hrew]
    refine hasDerivAt_su2MollifyExt_comp M hf_cont (γ := fun x => (su2Sph θ x ψ).1)
      (γ' := fun x => dPhiSph θ x ψ) ?_ ?_ φ
    · intro k x; fin_cases k
      · change HasDerivAt (fun _ => Real.cos θ) 0 x; exact hasDerivAt_const x _
      · change HasDerivAt (fun t => Real.sin θ * Real.cos t) (-Real.sin θ * Real.sin x) x
        convert (Real.hasDerivAt_cos x).const_mul (Real.sin θ) using 1; ring
      · change HasDerivAt (fun t => Real.sin θ * Real.sin t * Real.cos ψ) (Real.sin θ * Real.cos x * Real.cos ψ) x
        exact ((Real.hasDerivAt_sin x).const_mul (Real.sin θ)).mul_const (Real.cos ψ)
      · change HasDerivAt (fun t => Real.sin θ * Real.sin t * Real.sin ψ) (Real.sin θ * Real.cos x * Real.sin ψ) x
        exact ((Real.hasDerivAt_sin x).const_mul (Real.sin θ)).mul_const (Real.sin ψ)
    · intro k; fin_cases k
      · change Continuous (fun _ : ℝ => (0 : ℝ)); exact continuous_const
      · change Continuous (fun t => -Real.sin θ * Real.sin t); fun_prop
      · change Continuous (fun t => Real.sin θ * Real.cos t * Real.cos ψ); fun_prop
      · change Continuous (fun t => Real.sin θ * Real.cos t * Real.sin ψ); fun_prop
  have hg_dψ : ∀ θ φ ψ, HasDerivAt (fun x => g θ φ x) (g_ψ θ φ ψ) ψ := fun θ φ ψ => by
    have hrew : (fun x => g θ φ x) = fun x => su2MollifyExt M f (su2Sph θ φ x).1 := funext fun x => su2Mollify_eq_ext M f _
    rw [hrew]
    refine hasDerivAt_su2MollifyExt_comp M hf_cont (γ := fun x => (su2Sph θ φ x).1)
      (γ' := fun x => dPsiSph θ φ x) ?_ ?_ ψ
    · intro k x; fin_cases k
      · change HasDerivAt (fun _ => Real.cos θ) 0 x; exact hasDerivAt_const x _
      · change HasDerivAt (fun _ => Real.sin θ * Real.cos φ) 0 x; exact hasDerivAt_const x _
      · change HasDerivAt (fun t => Real.sin θ * Real.sin φ * Real.cos t) (-Real.sin θ * Real.sin φ * Real.sin x) x
        convert (Real.hasDerivAt_cos x).const_mul (Real.sin θ * Real.sin φ) using 1; ring
      · change HasDerivAt (fun t => Real.sin θ * Real.sin φ * Real.sin t) (Real.sin θ * Real.sin φ * Real.cos x) x
        exact (Real.hasDerivAt_sin x).const_mul (Real.sin θ * Real.sin φ)
    · intro k; fin_cases k
      · change Continuous (fun _ : ℝ => (0 : ℝ)); exact continuous_const
      · change Continuous (fun _ : ℝ => (0 : ℝ)); exact continuous_const
      · change Continuous (fun t => -Real.sin θ * Real.sin φ * Real.sin t); fun_prop
      · change Continuous (fun t => Real.sin θ * Real.sin φ * Real.cos t); fun_prop
  have hdot : ∀ θ φ ψ, qdot (su2Sph θ φ ψ).1 V = r * Real.cos θ := fun θ φ ψ => by
    unfold qdot su2Sph V e0Vec; simp; ring
  have hZ_sph : su2Z V = (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (r * Real.cos θ) * Real.sin θ ^ 2 := by
    unfold su2Z; rw [su2Haar_sph_eq ((continuous_qdot_su2 V).rexp)]; unfold sphInt
    simp_rw [hdot, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hphi : ∀ θ, ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * (2 * Real.pi * Real.exp (r * Real.cos θ)) =
        4 * Real.pi * Real.exp (r * Real.cos θ) := fun θ => by
      rw [intervalIntegral.integral_mul_const, integral_sin, Real.cos_pi, Real.cos_zero]; ring
    simp_rw [hphi]
    rw [show (fun θ => Real.sin θ ^ 2 * (4 * Real.pi * Real.exp (r * Real.cos θ))) =
          fun θ => (4 * Real.pi) * (Real.exp (r * Real.cos θ) * Real.sin θ ^ 2) by funext θ; ring,
        intervalIntegral.integral_const_mul]
    field_simp [Real.pi_ne_zero]; ring
  have hmean_sph : (1 / (2 * Real.pi ^ 2)) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 *
      ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - μ) * Real.exp (r * Real.cos θ) = 0 := by
    have hE_eq : ∫ u : SU2, (F u - μ) * Real.exp (qdot u.1 V) ∂su2Haar = 0 := by
      have h1 : ∫ u : SU2, F u * Real.exp (qdot u.1 V) ∂su2Haar = μ * su2Z V := by
        dsimp only [μ]; unfold su2Expect; exact (div_mul_cancel₀ _ hZ_pos.ne').symm
      have hiF : Integrable (fun u : SU2 => F u * Real.exp (qdot u.1 V)) su2Haar :=
        (hF_cont.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hiM : Integrable (fun u : SU2 => μ * Real.exp (qdot u.1 V)) su2Haar :=
        (continuous_const.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [show (fun u : SU2 => (F u - μ) * Real.exp (qdot u.1 V)) =
            fun u => F u * Real.exp (qdot u.1 V) - μ * Real.exp (qdot u.1 V) by funext u; ring,
          integral_sub hiF hiM, integral_const_mul]
      change (∫ u : SU2, F u * Real.exp (qdot u.1 V) ∂su2Haar) - μ * su2Z V = 0; linarith
    rw [su2Haar_sph_eq (show Continuous (fun u : SU2 => (F u - μ) * Real.exp (qdot u.1 V)) from
      (hF_cont.sub continuous_const).mul (continuous_qdot_su2 V).rexp)] at hE_eq
    unfold sphInt at hE_eq; simp_rw [hdot] at hE_eq; exact hE_eq
  have hvar_sph : su2Var V F * su2Z V = (1 / (2 * Real.pi ^ 2)) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 *
      ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ - μ) ^ 2 * Real.exp (r * Real.cos θ) := by
    have hvar_eq : su2Var V F * su2Z V = ∫ u : SU2, (F u - μ) ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar := by
      unfold su2Var su2Expect; exact div_mul_cancel₀ _ hZ_pos.ne'
    rw [hvar_eq, su2Haar_sph_eq (show Continuous (fun u : SU2 => (F u - μ) ^ 2 * Real.exp (qdot u.1 V)) from
      ((hF_cont.sub continuous_const).pow 2).mul (continuous_qdot_su2 V).rexp)]
    unfold sphInt; simp_rw [hdot]; rfl
  have h3var := sph_s3_poincare_assemble r μ (su2Z V) (su2Var V F * su2Z V)
    hg_cont hgθ_cont hgφ_cont hgψ_cont hg_dθ hg_dφ hg_dψ
    (fun θ φ ψ => by
      dsimp only [g, su2Sph]; congr 1; apply Subtype.ext; funext k
      fin_cases k <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi])
    (fun θ φ ψ ψ' => by
      refine (hF_lip (su2Sph θ φ ψ) (su2Sph θ φ ψ')).trans ?_
      unfold su2ChordDist su2ChordSq qnormSq qdot su2Sph
      simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      have h1 := Real.sin_sq_add_cos_sq ψ; have h2 := Real.sin_sq_add_cos_sq ψ'
      have h3 : Real.sin θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
      have h4 : (Real.cos ψ - Real.cos ψ') ^ 2 + (Real.sin ψ - Real.sin ψ') ^ 2 ≤ 4 := by
        have hcs : Real.cos ψ * Real.cos ψ' + Real.sin ψ * Real.sin ψ' ≥ -1 := by
          nlinarith [sq_nonneg (Real.cos ψ + Real.cos ψ'), sq_nonneg (Real.sin ψ + Real.sin ψ'), h1, h2]
        nlinarith [h1, h2]
      have hrew : (Real.cos θ - Real.cos θ) * (Real.cos θ - Real.cos θ) +
          (Real.sin θ * Real.cos φ - Real.sin θ * Real.cos φ) * (Real.sin θ * Real.cos φ - Real.sin θ * Real.cos φ) +
          (Real.sin θ * Real.sin φ * Real.cos ψ - Real.sin θ * Real.sin φ * Real.cos ψ') *
            (Real.sin θ * Real.sin φ * Real.cos ψ - Real.sin θ * Real.sin φ * Real.cos ψ') +
          (Real.sin θ * Real.sin φ * Real.sin ψ - Real.sin θ * Real.sin φ * Real.sin ψ') *
            (Real.sin θ * Real.sin φ * Real.sin ψ - Real.sin θ * Real.sin φ * Real.sin ψ') =
          Real.sin θ ^ 2 * Real.sin φ ^ 2 * ((Real.cos ψ - Real.cos ψ') ^ 2 + (Real.sin ψ - Real.sin ψ') ^ 2) := by ring
      rw [hrew, mul_pow, sq_abs]
      have h34 : Real.sin θ ^ 2 * ((Real.cos ψ - Real.cos ψ') ^ 2 + (Real.sin ψ - Real.sin ψ') ^ 2) ≤ 4 := by
        nlinarith [sq_nonneg (Real.cos ψ - Real.cos ψ'), sq_nonneg (Real.sin ψ - Real.sin ψ'), sq_nonneg (Real.sin θ)]
      nlinarith [sq_nonneg (Real.sin φ)])
    (fun θ hθ φ hφ ψ =>
      su2Mollify_sph_grad_sq_le_one M hf (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
        (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).ne')
    hZ_sph hmean_sph hvar_sph
  nlinarith [hZ_pos]

/-- **Sharp All-$V$ `SU(2)` vMF Poincaré Inequality for ALL Chordal 1-Lipschitz Functions (ZERO `C¹` Hypothesis!):**
For EVERY external field `V : Fin 4 → ℝ` and EVERY chordal 1-Lipschitz `f : SU2 → ℝ`,
`su2Var V f ≤ 1 / 3`! -/
theorem su2_vmf_poincare_three_lip (V : Fin 4 → ℝ) {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    su2Var V f ≤ 1 / 3 := by
  -- Step 1: Rotate V to r • e0Vec with r = √(qnormSq V) ≥ 0
  have hrot : ∃ (r : ℝ) (g : SU2 → ℝ), IsChordalLip1 g ∧ su2Var V f = su2Var (fun k => r * e0Vec k) g := by
    by_cases h0 : qnormSq V = 0
    · have hV0 : V = fun _ => 0 := funext fun k => by
        have h0' : V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2 = 0 := by unfold qnormSq qdot at h0; linarith
        have hv0 : V 0 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
        have hv1 : V 1 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
        have hv2 : V 2 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
        have hv3 : V 3 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
        fin_cases k <;> assumption
      refine ⟨0, f, hf, ?_⟩
      have heq : V = fun k => (0 : ℝ) * e0Vec k := by rw [hV0]; funext k; simp
      rw [heq]
    · have hpos : 0 < qnormSq V := lt_of_le_of_ne (qnormSq_nonneg V) (Ne.symm h0)
      set r : ℝ := Real.sqrt (qnormSq V)
      have hr : 0 < r := Real.sqrt_pos.mpr hpos
      have hr2 : r ^ 2 = qnormSq V := Real.sq_sqrt hpos.le
      let q : SU2 := ⟨fun k => V k / r, by
        have hq : V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2 = r ^ 2 := by
          rw [hr2]; unfold qnormSq qdot; ring
        field_simp [hr.ne']; linarith⟩
      refine ⟨r, fun u => f (u * q), fun u v => by simpa [su2ChordDist_mul_right] using hf (u * q) (v * q), ?_⟩
      have hdot : ∀ u : SU2, qdot (u * q).1 V = qdot u.1 (fun k => r * e0Vec k) := fun u => by
        have h1 : qdot (u * q).1 V = r * qdot (u * q).1 q.1 := by
          unfold qdot; dsimp only [q]; field_simp [hr.ne']
        have h2 : qdot (u * q).1 q.1 = u.1 0 := by
          rw [qdot_su2_eq_normTrace_mul_inv, mul_inv_cancel_right]; rfl
        have h3 : qdot u.1 (fun k => r * e0Vec k) = r * u.1 0 := by unfold qdot e0Vec; simp; ring
        rw [h1, h2, h3]
      have hZ_eq : su2Z V = su2Z (fun k => r * e0Vec k) := by
        unfold su2Z; rw [← integral_su2Haar_mul_right q]
        exact integral_congr_ae (Eventually.of_forall fun u => by dsimp only; rw [hdot u])
      have hE_eq : ∀ h : SU2 → ℝ, su2Expect V h = su2Expect (fun k => r * e0Vec k) (fun u => h (u * q)) := fun h => by
        unfold su2Expect; rw [hZ_eq, ← integral_su2Haar_mul_right q]
        congr 1; exact integral_congr_ae (Eventually.of_forall fun u => by dsimp only; rw [hdot u])
      unfold su2Var; rw [hE_eq, hE_eq]
  obtain ⟨r, g, hg, hvar_eq⟩ := hrot
  rw [hvar_eq]
  -- Step 2: Take M → ∞ in su2_vmf_poincare_three_mollify r M hg using |su2Mollify M g x - g x| ≤ √(3/M)!
  set V0 : Fin 4 → ℝ := fun k => r * e0Vec k
  have hZ_pos : 0 < su2Z V0 := su2Z_pos V0
  have hg_cont : Continuous g := continuous_of_isChordalLip1_local hg
  have happrox : ∀ n : ℕ, |su2Var V0 (su2Mollify ((n : ℝ) + 1) g) - su2Var V0 g| ≤
      2 * (4 + 2 * Real.sqrt (3 / ((n : ℝ) + 1))) * Real.sqrt (3 / ((n : ℝ) + 1)) := by
    intro n
    set M : ℝ := (n : ℝ) + 1
    have hM : 0 < M := by positivity
    set ε : ℝ := Real.sqrt (3 / M)
    have hε : 0 ≤ ε := Real.sqrt_nonneg _
    set F : SU2 → ℝ := su2Mollify M g
    have hF_lip : IsChordalLip1 F := su2Mollify_isChordalLip1 M hg
    have hF_cont : Continuous F := continuous_of_isChordalLip1_local hF_lip
    have hdiff_pt : ∀ u : SU2, |F u - g u| ≤ ε := fun u => su2Mollify_approx hM hg u
    have hE_diff : |su2Expect V0 F - su2Expect V0 g| ≤ ε := by
      unfold su2Expect
      rw [← sub_div, abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
      have hiF : Integrable (fun u : SU2 => F u * Real.exp (qdot u.1 V0)) su2Haar :=
        (hF_cont.mul (continuous_qdot_su2 V0).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hig : Integrable (fun u : SU2 => g u * Real.exp (qdot u.1 V0)) su2Haar :=
        (hg_cont.mul (continuous_qdot_su2 V0).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub hiF hig,
        show (fun u : SU2 => F u * Real.exp (qdot u.1 V0) - g u * Real.exp (qdot u.1 V0)) =
          fun u => (F u - g u) * Real.exp (qdot u.1 V0) by funext u; ring]
      calc |∫ u : SU2, (F u - g u) * Real.exp (qdot u.1 V0) ∂su2Haar|
          ≤ ∫ u : SU2, |(F u - g u) * Real.exp (qdot u.1 V0)| ∂su2Haar := abs_integral_le_integral_abs
        _ ≤ ∫ u : SU2, ε * Real.exp (qdot u.1 V0) ∂su2Haar :=
            integral_mono
              (((hF_cont.sub hg_cont).mul (continuous_qdot_su2 V0).rexp).abs.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              ((continuous_const.mul (continuous_qdot_su2 V0).rexp).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              fun u => by
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                exact mul_le_mul_of_nonneg_right (hdiff_pt u) (Real.exp_pos _).le
        _ = ε * su2Z V0 := by unfold su2Z; rw [integral_const_mul]
    -- Bound |g u - E[g]| ≤ 2 and |F u - E[F]| ≤ 2 (diameter of S³ is 2!)
    have hdiam : ∀ (h : SU2 → ℝ), IsChordalLip1 h → ∀ u : SU2, |h u - su2Expect V0 h| ≤ 2 := fun h hh u => by
      have hh_cont : Continuous h := continuous_of_isChordalLip1_local hh
      have hconst : h u = su2Expect V0 (fun _ => h u) := by
        unfold su2Expect; rw [integral_const_mul]; exact (mul_div_cancel_right₀ _ hZ_pos.ne').symm
      rw [hconst]; unfold su2Expect
      have hic : Integrable (fun v : SU2 => h u * Real.exp (qdot v.1 V0)) su2Haar :=
        (continuous_const.mul (continuous_qdot_su2 V0).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hih : Integrable (fun v : SU2 => h v * Real.exp (qdot v.1 V0)) su2Haar :=
        (hh_cont.mul (continuous_qdot_su2 V0).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← sub_div, abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos,
        ← integral_sub hic hih,
        show (fun v : SU2 => h u * Real.exp (qdot v.1 V0) - h v * Real.exp (qdot v.1 V0)) =
          fun v => (h u - h v) * Real.exp (qdot v.1 V0) by funext v; ring]
      calc |∫ v : SU2, (h u - h v) * Real.exp (qdot v.1 V0) ∂su2Haar|
          ≤ ∫ v : SU2, |(h u - h v) * Real.exp (qdot v.1 V0)| ∂su2Haar := abs_integral_le_integral_abs
        _ ≤ ∫ v : SU2, (2 : ℝ) * Real.exp (qdot v.1 V0) ∂su2Haar :=
            integral_mono
              (((continuous_const.sub hh_cont).mul (continuous_qdot_su2 V0).rexp).abs.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              ((continuous_const.mul (continuous_qdot_su2 V0).rexp).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              fun v => by
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                refine mul_le_mul_of_nonneg_right ((hh u v).trans ?_) (Real.exp_pos _).le
                unfold su2ChordDist su2ChordSq
                rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
                have hcs := qdot_sq_le u.1 v.1
                rw [qnormSq_su2, qnormSq_su2, mul_one] at hcs
                have hge : -1 ≤ qdot u.1 v.1 := by nlinarith
                have hexp : qnormSq (u.1 - v.1) = qnormSq u.1 + qnormSq v.1 - 2 * qdot u.1 v.1 := by
                  unfold qnormSq qdot; simp only [Pi.sub_apply]; ring
                rw [hexp, qnormSq_su2, qnormSq_su2]; linarith
        _ = 2 * su2Z V0 := by unfold su2Z; rw [integral_const_mul]
    unfold su2Var su2Expect
    have hiFv : Integrable (fun u : SU2 => (F u - su2Expect V0 F) ^ 2 * Real.exp (qdot u.1 V0)) su2Haar :=
      (((hF_cont.sub continuous_const).pow 2).mul (continuous_qdot_su2 V0).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have higv : Integrable (fun u : SU2 => (g u - su2Expect V0 g) ^ 2 * Real.exp (qdot u.1 V0)) su2Haar :=
      (((hg_cont.sub continuous_const).pow 2).mul (continuous_qdot_su2 V0).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← sub_div, abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    change |∫ u : SU2, (F u - su2Expect V0 F) ^ 2 * Real.exp (qdot u.1 V0) ∂su2Haar -
      ∫ u : SU2, (g u - su2Expect V0 g) ^ 2 * Real.exp (qdot u.1 V0) ∂su2Haar| ≤ _
    rw [← integral_sub hiFv higv,
      show (fun u : SU2 => (F u - su2Expect V0 F) ^ 2 * Real.exp (qdot u.1 V0) -
            (g u - su2Expect V0 g) ^ 2 * Real.exp (qdot u.1 V0)) =
        fun u => ((F u - su2Expect V0 F) ^ 2 - (g u - su2Expect V0 g) ^ 2) * Real.exp (qdot u.1 V0) by funext u; ring]
    calc |∫ u : SU2, ((F u - su2Expect V0 F) ^ 2 - (g u - su2Expect V0 g) ^ 2) * Real.exp (qdot u.1 V0) ∂su2Haar|
        ≤ ∫ u : SU2, |((F u - su2Expect V0 F) ^ 2 - (g u - su2Expect V0 g) ^ 2) * Real.exp (qdot u.1 V0)| ∂su2Haar :=
          abs_integral_le_integral_abs
      _ ≤ ∫ u : SU2, (2 * (4 + 2 * ε) * ε) * Real.exp (qdot u.1 V0) ∂su2Haar :=
          integral_mono
            (((((hF_cont.sub continuous_const).pow 2).sub ((hg_cont.sub continuous_const).pow 2)).mul
              (continuous_qdot_su2 V0).rexp).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            ((continuous_const.mul (continuous_qdot_su2 V0).rexp).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            fun u => by
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              set a := F u - su2Expect V0 F
              set b := g u - su2Expect V0 g
              have hsub : |a - b| ≤ 2 * ε := by
                have heq : a - b = (F u - g u) - (su2Expect V0 F - su2Expect V0 g) := by dsimp only [a, b]; ring
                rw [heq]; linarith [abs_sub (F u - g u) (su2Expect V0 F - su2Expect V0 g), hdiff_pt u, hE_diff]
              have hsum : |a + b| ≤ 4 + 2 * ε := by
                have h1 := hdiam F hF_lip u
                have h2 := hdiam g hg u
                linarith [abs_add_le a b]
              rw [show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul]
              calc |a + b| * |a - b| ≤ (4 + 2 * ε) * (2 * ε) := mul_le_mul hsum hsub (abs_nonneg _) (by positivity)
                _ = 2 * (4 + 2 * ε) * ε := by ring
      _ = 2 * (4 + 2 * ε) * ε * su2Z V0 := by unfold su2Z; rw [integral_const_mul]
  have hle_n : ∀ n : ℕ, su2Var V0 g ≤
      1 / 3 + 2 * (4 + 2 * Real.sqrt (3 / ((n : ℝ) + 1))) * Real.sqrt (3 / ((n : ℝ) + 1)) := fun n => by
    have h1 := su2_vmf_poincare_three_mollify r ((n : ℝ) + 1) hg
    have h2 := happrox n
    have h3 := neg_abs_le (su2Var V0 (su2Mollify ((n : ℝ) + 1) g) - su2Var V0 g)
    linarith
  have hlim_eps : Tendsto (fun n : ℕ => Real.sqrt (3 / ((n : ℝ) + 1))) atTop (nhds 0) := by
    have hdiv : Tendsto (fun n : ℕ => (3 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)).comp (tendsto_add_atTop_nat 1)
      exact h.congr fun n => by simp [Nat.cast_add, Nat.cast_one]
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hdiv
    rw [Real.sqrt_zero] at hsq
    exact hsq.congr fun _ => rfl
  have hlim : Tendsto (fun n : ℕ =>
      1 / 3 + 2 * (4 + 2 * Real.sqrt (3 / ((n : ℝ) + 1))) * Real.sqrt (3 / ((n : ℝ) + 1))) atTop (nhds (1 / 3)) := by
    have h := (tendsto_const_nhds (x := (1 / 3 : ℝ))).add
      (((tendsto_const_nhds (x := (4 : ℝ))).add (hlim_eps.const_mul 2)).const_mul 2 |>.mul hlim_eps)
    simpa using h
  exact ge_of_tendsto' hlim hle_n

end VMFPoincareThree

/-! ## Part 4: Sharp `1 / (2 √3)` Chordal-$W_1$ Bound & Literal 4D Upgrade (`0 < β < √3 / 9`) -/

section ChordalW1Sqrt3Over9

/-- **Sharp Global `1 / (2 √3)` Chordal-$W_1$ Lipschitz Constant on `SU(2)` (Zero `C¹`, Zero Bessel):**
Combines `su2_vmf_poincare_three_lip` (`Var(f) ≤ 1/3`) and `su2_boltzmann_directional_var_le_quarter`
(`Var(⟨u, w⟩) ≤ (1/4) ‖w‖²`) via Cauchy–Schwarz along the linear segment `V(t) = (1 - t) V + t V'`! -/
theorem su2_boltzmann_chordal_w1_inv_two_sqrt_three (V V' : Fin 4 → ℝ)
    {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    |su2Expect V' f - su2Expect V f| ≤ (1 / (2 * Real.sqrt 3)) * Real.sqrt (qnormSq (V' - V)) := by
  have hf_cont : Continuous f := continuous_of_isChordalLip1_local hf
  set W : Fin 4 → ℝ := V' - V
  let Vt : ℝ → Fin 4 → ℝ := fun t k => V k + t * W k
  let num : ℝ → ℝ := fun t => ∫ u : SU2, f u * Real.exp (qdot u.1 (Vt t)) ∂su2Haar
  let den : ℝ → ℝ := fun t => su2Z (Vt t)
  let Φ : ℝ → ℝ := fun t => su2Expect (Vt t) f
  have hΦ_eq : ∀ t, Φ t = num t / den t := fun _ => rfl
  have hΦ0 : Φ 0 = su2Expect V f := by
    have : Vt 0 = V := funext fun k => by simp [Vt]
    simp [Φ, this]
  have hΦ1 : Φ 1 = su2Expect V' f := by
    have : Vt 1 = V' := funext fun k => by simp [Vt, W]
    simp [Φ, this]
  -- Derivative of Φ(t) = Cov_{Vt t}(f, ⟨u, W⟩)
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ
      (su2Expect (Vt t) (fun u => (f u - su2Expect (Vt t) f) *
        (qdot u.1 W - su2Expect (Vt t) (fun v => qdot v.1 W)))) t := by
    intro t
    have hZ_pos : 0 < den t := su2Z_pos (Vt t)
    -- Differentiate num(t) and den(t) via dominated convergence
    obtain ⟨uM, _, huM⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf_cont.abs.continuousOn
    set Kf : ℝ := |f uM|
    set Mv : ℝ := Real.sqrt (qnormSq V)
    set Mw : ℝ := Real.sqrt (qnormSq W)
    have hdot_le : ∀ (v : Fin 4 → ℝ) (u : SU2), |qdot u.1 v| ≤ Real.sqrt (qnormSq v) := fun v u =>
      (Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg v)).mpr (by rw [sq_abs]; simpa [qnormSq_su2] using qdot_sq_le u.1 v)
    have hdiff_gen : ∀ (g : SU2 → ℝ) (hg : Continuous g),
        HasDerivAt (fun s => ∫ u : SU2, g u * Real.exp (qdot u.1 (Vt s)) ∂su2Haar)
          (∫ u : SU2, g u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) t := by
      intro g hg
      obtain ⟨ug, _, hug⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.abs.continuousOn
      set Kg : ℝ := |g ug|
      let B : ℝ := Kg * Mw * Real.exp (Mv + (|t| + 1) * Mw)
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := su2Haar)
        (F := fun s u => g u * Real.exp (qdot u.1 (Vt s)))
        (F' := fun s u => g u * qdot u.1 W * Real.exp (qdot u.1 (Vt s)))
        (bound := fun _ => B) (Metric.ball_mem_nhds t one_pos)
        (Eventually.of_forall fun s => (hg.mul (continuous_qdot_su2 (Vt s)).rexp).aestronglyMeasurable)
        ((hg.mul (continuous_qdot_su2 (Vt t)).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hg.mul (continuous_qdot_su2 W)).mul (continuous_qdot_su2 (Vt t)).rexp).aestronglyMeasurable
        (Eventually.of_forall fun u s hs => by
          rw [Metric.mem_ball, Real.dist_eq] at hs
          have hs_le : |s| ≤ |t| + 1 := by linarith [abs_sub_abs_le_abs_sub s t]
          have hVt_le : qdot u.1 (Vt s) ≤ Mv + (|t| + 1) * Mw := by
            have hlin : qdot u.1 (Vt s) = qdot u.1 V + s * qdot u.1 W := by unfold qdot Vt; ring
            rw [hlin]
            have h1 := (le_abs_self _).trans (hdot_le V u)
            have h2 : s * qdot u.1 W ≤ (|t| + 1) * Mw := (le_abs_self _).trans (by
              rw [abs_mul]; exact mul_le_mul hs_le (hdot_le W u) (abs_nonneg _) (by positivity))
            linarith
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (mul_le_mul (hug (Set.mem_univ u)) (hdot_le W u) (abs_nonneg _) (abs_nonneg _))
            (Real.exp_le_exp.mpr hVt_le) (Real.exp_pos _).le (by positivity))
        (integrable_const B)
        (Eventually.of_forall fun u s _ => by
          have hlin : ∀ x, qdot u.1 (Vt x) = qdot u.1 V + x * qdot u.1 W := fun x => by unfold qdot Vt; ring
          simp_rw [hlin]
          have hd : HasDerivAt (fun x => qdot u.1 V + x * qdot u.1 W) (qdot u.1 W) s := by
            simpa using ((hasDerivAt_id s).mul_const (qdot u.1 W)).const_add (qdot u.1 V)
          convert (hd.exp).const_mul (g u) using 1; ring)).2
    have hnum_d := hdiff_gen f hf_cont
    have hden_d : HasDerivAt den (∫ u : SU2, qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) t := by
      simpa [den, su2Z] using hdiff_gen (fun _ => 1) continuous_const
    have hquot := hnum_d.div hden_d hZ_pos.ne'
    have hΦ_fun : Φ = (fun s => ∫ u : SU2, f u * Real.exp (qdot u.1 (Vt s)) ∂su2Haar) / den :=
      funext fun s => rfl
    rw [hΦ_fun]
    convert hquot using 1
    -- Algebraic identity: Cov(f, ⟨u, W⟩) = (E[f W] Z - E[f] E[W] Z²) / Z²
    set Z := su2Z (Vt t)
    set mf := su2Expect (Vt t) f
    set mw := su2Expect (Vt t) (fun v => qdot v.1 W)
    have h1 : ∫ u : SU2, f u * Real.exp (qdot u.1 (Vt t)) ∂su2Haar = mf * Z := (div_mul_cancel₀ _ hZ_pos.ne').symm
    have h2 : ∫ u : SU2, qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar = mw * Z := (div_mul_cancel₀ _ hZ_pos.ne').symm
    have hexp : ∫ u : SU2, (f u - mf) * (qdot u.1 W - mw) * Real.exp (qdot u.1 (Vt t)) ∂su2Haar =
        (∫ u : SU2, f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) - mf * mw * Z := by
      have hpt : (fun u : SU2 => (f u - mf) * (qdot u.1 W - mw) * Real.exp (qdot u.1 (Vt t))) =
          fun u => ((f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) -
            mw * (f u * Real.exp (qdot u.1 (Vt t)))) -
            mf * (qdot u.1 W * Real.exp (qdot u.1 (Vt t)))) +
            (mf * mw) * Real.exp (qdot u.1 (Vt t)) := by funext u; ring
      have hi1 : Integrable (fun u : SU2 => f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t))) su2Haar :=
        ((hf_cont.mul (continuous_qdot_su2 W)).mul (continuous_qdot_su2 (Vt t)).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun u : SU2 => mw * (f u * Real.exp (qdot u.1 (Vt t)))) su2Haar :=
        (continuous_const.mul (hf_cont.mul (continuous_qdot_su2 (Vt t)).rexp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi3 : Integrable (fun u : SU2 => mf * (qdot u.1 W * Real.exp (qdot u.1 (Vt t)))) su2Haar :=
        (continuous_const.mul ((continuous_qdot_su2 W).mul (continuous_qdot_su2 (Vt t)).rexp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi4 : Integrable (fun u : SU2 => (mf * mw) * Real.exp (qdot u.1 (Vt t))) su2Haar :=
        (continuous_const.mul (continuous_qdot_su2 (Vt t)).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi12 : Integrable (fun u : SU2 => f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) -
          mw * (f u * Real.exp (qdot u.1 (Vt t)))) su2Haar := hi1.sub hi2
      have hi123 : Integrable (fun u : SU2 => (f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) -
          mw * (f u * Real.exp (qdot u.1 (Vt t)))) -
          mf * (qdot u.1 W * Real.exp (qdot u.1 (Vt t)))) su2Haar := hi12.sub hi3
      rw [hpt, integral_add hi123 hi4, integral_sub hi12 hi3, integral_sub hi1 hi2,
        integral_const_mul, integral_const_mul, integral_const_mul, h1, h2]
      change (∫ u : SU2, f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) - mw * (mf * Z) -
        mf * (mw * Z) + mf * mw * Z = _
      ring
    unfold su2Expect; dsimp only [den]
    rw [hexp, h1, h2]
    change ((∫ u : SU2, f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) - mf * mw * Z) / Z =
      ((∫ u : SU2, f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) * Z -
        mf * Z * (mw * Z)) / Z ^ 2
    field_simp [hZ_pos.ne']
  -- Bound |Φ'(t)| ≤ √(Var(f) * Var(⟨u, W⟩)) ≤ (1 / (2 √3)) * √(qnormSq W)!
  have hderiv_bd : ∀ t : ℝ,
      |su2Expect (Vt t) (fun u => (f u - su2Expect (Vt t) f) *
        (qdot u.1 W - su2Expect (Vt t) (fun v => qdot v.1 W)))| ≤
      (1 / (2 * Real.sqrt 3)) * Real.sqrt (qnormSq W) := by
    intro t
    have hZ_pos : 0 < su2Z (Vt t) := su2Z_pos (Vt t)
    set A : SU2 → ℝ := fun u => f u - su2Expect (Vt t) f
    set B : SU2 → ℝ := fun u => qdot u.1 W - su2Expect (Vt t) (fun v => qdot v.1 W)
    have hA_cont : Continuous A := hf_cont.sub continuous_const
    have hB_cont : Continuous B := (continuous_qdot_su2 W).sub continuous_const
    -- Cauchy–Schwarz: (E[A B])² ≤ E[A²] * E[B²] = su2Var (Vt t) f * su2Var (Vt t) (qdot · W)
    have hcs : (su2Expect (Vt t) (fun u => A u * B u)) ^ 2 ≤
        su2Var (Vt t) f * su2Var (Vt t) (fun u => qdot u.1 W) := by
      have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * su2Var (Vt t) f + 2 * s * su2Expect (Vt t) (fun u => A u * B u) +
          su2Var (Vt t) (fun u => qdot u.1 W) := fun s => by
        have hnn : 0 ≤ su2Expect (Vt t) (fun u => (s * A u + B u) ^ 2) :=
          div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZ_pos.le
        have hpt : (fun u : SU2 => (s * A u + B u) ^ 2 * Real.exp (qdot u.1 (Vt t))) =
            fun u => (s ^ 2 * (A u ^ 2 * Real.exp (qdot u.1 (Vt t))) +
              2 * s * (A u * B u * Real.exp (qdot u.1 (Vt t)))) +
              B u ^ 2 * Real.exp (qdot u.1 (Vt t)) := by funext u; ring
        have hi1 : Integrable (fun u : SU2 => s ^ 2 * (A u ^ 2 * Real.exp (qdot u.1 (Vt t)))) su2Haar :=
          (continuous_const.mul ((hA_cont.pow 2).mul (continuous_qdot_su2 (Vt t)).rexp)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi2 : Integrable (fun u : SU2 => 2 * s * (A u * B u * Real.exp (qdot u.1 (Vt t)))) su2Haar :=
          (continuous_const.mul ((hA_cont.mul hB_cont).mul (continuous_qdot_su2 (Vt t)).rexp)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi3 : Integrable (fun u : SU2 => B u ^ 2 * Real.exp (qdot u.1 (Vt t))) su2Haar :=
          ((hB_cont.pow 2).mul (continuous_qdot_su2 (Vt t)).rexp).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi12 : Integrable (fun u : SU2 => s ^ 2 * (A u ^ 2 * Real.exp (qdot u.1 (Vt t))) +
            2 * s * (A u * B u * Real.exp (qdot u.1 (Vt t)))) su2Haar := hi1.add hi2
        unfold su2Var su2Expect at hnn ⊢
        rw [hpt, integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul, integral_const_mul] at hnn
        have hrew : (s ^ 2 * (∫ u : SU2, A u ^ 2 * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) +
            2 * s * (∫ u : SU2, A u * B u * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) +
            ∫ u : SU2, B u ^ 2 * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) / su2Z (Vt t) =
            s ^ 2 * ((∫ u : SU2, A u ^ 2 * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) / su2Z (Vt t)) +
            2 * s * ((∫ u : SU2, A u * B u * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) / su2Z (Vt t)) +
            (∫ u : SU2, B u ^ 2 * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) / su2Z (Vt t) := by ring
        change 0 ≤ s ^ 2 * ((∫ u : SU2, A u ^ 2 * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) / su2Z (Vt t)) +
            2 * s * ((∫ u : SU2, A u * B u * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) / su2Z (Vt t)) +
            (∫ u : SU2, B u ^ 2 * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) / su2Z (Vt t)
        linarith
      by_cases hA0 : su2Var (Vt t) f = 0
      · have hlin : ∀ s : ℝ, 0 ≤ 2 * s * su2Expect (Vt t) (fun u => A u * B u) +
            su2Var (Vt t) (fun u => qdot u.1 W) := fun s => by simpa [hA0] using hquad s
        have hzero : su2Expect (Vt t) (fun u => A u * B u) = 0 := by
          by_contra hne
          have := hlin (-(su2Var (Vt t) (fun u => qdot u.1 W) + 1) / (2 * su2Expect (Vt t) (fun u => A u * B u)))
          have hrew : 2 * (-(su2Var (Vt t) (fun u => qdot u.1 W) + 1) / (2 * su2Expect (Vt t) (fun u => A u * B u))) *
              su2Expect (Vt t) (fun u => A u * B u) + su2Var (Vt t) (fun u => qdot u.1 W) = -1 := by
            field_simp [hne]; ring
          linarith
        rw [hzero, hA0]; norm_num
      · have hApos : 0 < su2Var (Vt t) f :=
          lt_of_le_of_ne (div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZ_pos.le)
            (Ne.symm hA0)
        have hmin := hquad (-su2Expect (Vt t) (fun u => A u * B u) / su2Var (Vt t) f)
        have hrew : (-su2Expect (Vt t) (fun u => A u * B u) / su2Var (Vt t) f) ^ 2 * su2Var (Vt t) f +
            2 * (-su2Expect (Vt t) (fun u => A u * B u) / su2Var (Vt t) f) * su2Expect (Vt t) (fun u => A u * B u) +
            su2Var (Vt t) (fun u => qdot u.1 W) =
            (su2Var (Vt t) f * su2Var (Vt t) (fun u => qdot u.1 W) -
              su2Expect (Vt t) (fun u => A u * B u) ^ 2) / su2Var (Vt t) f := by
          field_simp [hApos.ne']; ring
        rw [hrew, div_nonneg_iff] at hmin
        rcases hmin with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
    have hv1 : su2Var (Vt t) f ≤ 1 / 3 := su2_vmf_poincare_three_lip (Vt t) hf
    have hv2 : su2Var (Vt t) (fun u => qdot u.1 W) ≤ (1 / 4) * qnormSq W :=
      su2_boltzmann_directional_var_le_quarter (Vt t) W
    have hv1_nn : 0 ≤ su2Var (Vt t) f :=
      div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZ_pos.le
    have hsq_bd : (su2Expect (Vt t) (fun u => A u * B u)) ^ 2 ≤
        ((1 / (2 * Real.sqrt 3)) * Real.sqrt (qnormSq W)) ^ 2 := by
      rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        Real.sq_sqrt (qnormSq_nonneg W)]
      have hprod := mul_le_mul hv1 hv2
        (div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZ_pos.le)
        (by norm_num : (0 : ℝ) ≤ 1 / 3)
      linarith
    have hrhs_nn : 0 ≤ (1 / (2 * Real.sqrt 3)) * Real.sqrt (qnormSq W) := by positivity
    nlinarith [sq_abs (su2Expect (Vt t) (fun u => A u * B u)),
      sq_nonneg (|su2Expect (Vt t) (fun u => A u * B u)| - (1 / (2 * Real.sqrt 3)) * Real.sqrt (qnormSq W))]
  have hmvt := abs_sub_le_mul_of_deriv_le zero_le_one hΦ_deriv (fun t _ => hderiv_bd t)
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  rw [hΦ1, hΦ0, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt

/-- Scaled sharp `1 / (2 √3)` chordal-$W_1$ bound on `su2Haar`. -/
lemma su2_boltzmann_chordal_w1_inv_two_sqrt_three_scaled (V V' : Fin 4 → ℝ)
    {f : SU2 → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ u w : SU2, |f u - f w| ≤ c * su2ChordDist u w) :
    |su2Expect V' f - su2Expect V f| ≤ (1 / (2 * Real.sqrt 3)) * c * Real.sqrt (qnormSq (V' - V)) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hconst : f = fun _ => f 1 := funext fun u => by
      have h0 : |f u - f 1| ≤ 0 := by simpa using hf u 1
      linarith [abs_nonpos_iff.mp h0]
    rw [hconst]
    have hE : ∀ W : Fin 4 → ℝ, su2Expect W (fun _ => f 1) = f 1 := fun W => by
      unfold su2Expect; rw [integral_const_mul]; exact mul_div_cancel_right₀ _ (su2Z_pos W).ne'
    rw [hE V', hE V, sub_self, abs_zero, mul_zero, zero_mul]
  · let g : SU2 → ℝ := fun u => f u / c
    have hg : IsChordalLip1 g := fun u w => by
      unfold g; rw [← sub_div, abs_div, abs_of_pos hc_pos, div_le_iff₀ hc_pos]
      simpa [mul_comm] using hf u w
    have h1 := su2_boltzmann_chordal_w1_inv_two_sqrt_three V V' hg
    have hsc : ∀ W : Fin 4 → ℝ, su2Expect W f = c * su2Expect W g := fun W => by
      unfold su2Expect g
      rw [show (fun u : SU2 => f u * Real.exp (qdot u.1 W)) = fun u => c * (f u / c * Real.exp (qdot u.1 W)) by
        funext u; field_simp [hc_pos.ne'], integral_const_mul, mul_div_assoc]
    rw [hsc V', hsc V, ← mul_sub, abs_mul, abs_of_pos hc_pos]
    calc c * |su2Expect V' g - su2Expect V g|
        ≤ c * ((1 / (2 * Real.sqrt 3)) * Real.sqrt (qnormSq (V' - V))) := mul_le_mul_of_nonneg_left h1 hc_pos.le
      _ = (1 / (2 * Real.sqrt 3)) * c * Real.sqrt (qnormSq (V' - V)) := by ring

/-- Exact sharp Poincaré chordal-$W_1$ 4D Dobrushin matrix `(1 / (2 √3)) * β * stapleMult4 e e'`,
with row sum `≤ 3 √3 β` (`< 1` for ALL `0 < β < √3 / 9 ≈ 0.19245`, 13.86× `1 / 72`!). -/
def wilson4DPoincareMatrix {L T : ℕ} [NeZero L] [NeZero T]
    (β : ℝ) (e e' : Link4 L T) : ℝ :=
  ((1 / (2 * Real.sqrt 3)) * β) * (stapleMult4 e e' : ℝ)

private lemma isChordalLinkLip_singleLinkCond_poincare {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β)
    {F : Config4 L T → ℝ} (hF_cont : Continuous F)
    {v : Link4 L T → ℝ} (hF_lip : IsChordalLinkLip F v) (e : Link4 L T) :
    IsChordalLinkLip (singleLinkCond (wilsonAction4 β) e F)
      (dobrushinUpdate (wilson4DPoincareMatrix β) e v) := by
  refine ⟨fun e' => ?_, fun U V e' hUV => ?_⟩
  · unfold dobrushinUpdate wilson4DPoincareMatrix
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hF_lip.1 e') (mul_nonneg (by positivity) (hF_lip.1 e))
  · unfold dobrushinUpdate
    by_cases he' : e' = e
    · simp only [he', ↓reduceIte, zero_mul]
      have hupd : ∀ u : SU2, Function.update U e u = Function.update V e u := fun u => by
        funext x; by_cases hx : x = e
        · subst hx; simp
        · simp [Function.update, hx, hUV x (he' ▸ hx)]
      unfold singleLinkCond singleLinkZ; simp_rw [hupd]; simp
    · simp only [he', ↓reduceIte]
      rw [singleLinkCond_wilsonAction4_eq_su2Expect hL hT β e F U,
          singleLinkCond_wilsonAction4_eq_su2Expect hL hT β e F V]
      set VU : Fin 4 → ℝ := fun k => β * stapleSum4 U e k
      set VV : Fin 4 → ℝ := fun k => β * stapleSum4 V e k
      set fU : SU2 → ℝ := fun u => F (Function.update U e u)
      set fV : SU2 → ℝ := fun u => F (Function.update V e u)
      have hfU_cont : Continuous fU := hF_cont.comp (continuous_pi fun x => by
        by_cases hx : x = e
        · subst hx; convert continuous_id using 1; ext u; simp
        · simpa [Function.update, hx] using continuous_const)
      have hfV_cont : Continuous fV := hF_cont.comp (continuous_pi fun x => by
        by_cases hx : x = e
        · subst hx; convert continuous_id using 1; ext u; simp
        · simpa [Function.update, hx] using continuous_const)
      have hZpos : 0 < su2Z VU := su2Z_pos VU
      have hterm1 : |su2Expect VU fU - su2Expect VU fV| ≤ v e' * su2ChordDist (U e') (V e') := by
        unfold su2Expect
        have hiU : Integrable (fun u : SU2 => fU u * Real.exp (qdot u.1 VU)) su2Haar :=
          (hfU_cont.mul (continuous_qdot_su2 VU).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hiV : Integrable (fun u : SU2 => fV u * Real.exp (qdot u.1 VU)) su2Haar :=
          (hfV_cont.mul (continuous_qdot_su2 VU).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [← sub_div, abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos,
          ← integral_sub hiU hiV,
          show (fun u : SU2 => fU u * Real.exp (qdot u.1 VU) - fV u * Real.exp (qdot u.1 VU)) =
            fun u => (fU u - fV u) * Real.exp (qdot u.1 VU) by funext u; ring]
        calc |∫ u : SU2, (fU u - fV u) * Real.exp (qdot u.1 VU) ∂su2Haar|
            ≤ ∫ u : SU2, |(fU u - fV u) * Real.exp (qdot u.1 VU)| ∂su2Haar := abs_integral_le_integral_abs
          _ ≤ ∫ u : SU2, (v e' * su2ChordDist (U e') (V e')) * Real.exp (qdot u.1 VU) ∂su2Haar :=
              integral_mono
                (((hfU_cont.sub hfV_cont).mul (continuous_qdot_su2 VU).rexp).abs.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                ((continuous_const.mul (continuous_qdot_su2 VU).rexp).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                fun u => by
                  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                  have := hF_lip.2 (Function.update U e u) (Function.update V e u) e' fun x hx => by
                    by_cases hxe : x = e
                    · subst hxe; simp
                    · simp [Function.update, hxe, hUV x hx]
                  simpa [Function.update, he'] using this
          _ = v e' * su2ChordDist (U e') (V e') * su2Z VU := by unfold su2Z; rw [integral_const_mul]
      have hfV_lip : ∀ u w : SU2, |fV u - fV w| ≤ v e * su2ChordDist u w := fun u w => by
        have := hF_lip.2 (Function.update V e u) (Function.update V e w) e fun x hx => by simp [Function.update, hx]
        simpa [Function.update] using this
      have hw1 := su2_boltzmann_chordal_w1_inv_two_sqrt_three_scaled VV VU (hF_lip.1 e) hfV_lip
      have hVdiff : Real.sqrt (qnormSq (VU - VV)) ≤ β * (stapleMult4 e e' : ℝ) * su2ChordDist (U e') (V e') := by
        have hsq : qnormSq (VU - VV) = β ^ 2 * qnormSq (stapleSum4 U e - stapleSum4 V e) := by
          unfold VU VV qnormSq qdot; simp only [Pi.sub_apply]; ring
        rw [hsq, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]
        have hst := ((stapleSum4_diff_norm_le hL hT e).2.2 e' he' U V hUV).1
        linarith [mul_le_mul_of_nonneg_left hst hβ]
      have hterm2 : |su2Expect VU fV - su2Expect VV fV| ≤
          wilson4DPoincareMatrix β e e' * v e * su2ChordDist (U e') (V e') := by
        calc |su2Expect VU fV - su2Expect VV fV|
            ≤ (1 / (2 * Real.sqrt 3)) * v e * Real.sqrt (qnormSq (VU - VV)) := hw1
          _ ≤ (1 / (2 * Real.sqrt 3)) * v e * (β * (stapleMult4 e e' : ℝ) * su2ChordDist (U e') (V e')) :=
              mul_le_mul_of_nonneg_left hVdiff (mul_nonneg (by positivity) (hF_lip.1 e))
          _ = wilson4DPoincareMatrix β e e' * v e * su2ChordDist (U e') (V e') := by
              unfold wilson4DPoincareMatrix; ring
      calc |su2Expect VU fU - su2Expect VV fV|
          = |(su2Expect VU fU - su2Expect VU fV) + (su2Expect VU fV - su2Expect VV fV)| := by ring_nf
        _ ≤ |su2Expect VU fU - su2Expect VU fV| + |su2Expect VU fV - su2Expect VV fV| := abs_add_le _ _
        _ ≤ (v e' + wilson4DPoincareMatrix β e e' * v e) * su2ChordDist (U e') (V e') := by linarith

private lemma continuous_singleLinkCond_local {E : Type*} [Fintype E] [DecidableEq E]
    {S F : (E → SU2) → ℝ} (hS : Continuous S) (hF : Continuous F) (e : E) :
    Continuous (singleLinkCond S e F) := by
  have hupd : Continuous (fun p : (E → SU2) × SU2 => Function.update p.1 e p.2) :=
    continuous_pi fun x => by
      by_cases hx : x = e
      · subst hx; simpa using continuous_snd
      · convert (continuous_apply x).comp continuous_fst using 1; ext p; simp [Function.update, hx]
  have hS_upd : Continuous (fun p : (E → SU2) × SU2 => Real.exp (S (Function.update p.1 e p.2))) := (hS.comp hupd).rexp
  have hF_upd : Continuous (fun p : (E → SU2) × SU2 => F (Function.update p.1 e p.2) * Real.exp (S (Function.update p.1 e p.2))) :=
    (hF.comp hupd).mul hS_upd
  have hnum_cont : Continuous (fun U : E → SU2 =>
      ∫ u : SU2, F (Function.update U e u) * Real.exp (S (Function.update U e u)) ∂su2Haar) := by
    obtain ⟨p0, _, hp0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF_upd.norm.continuousOn
    exact continuous_of_dominated
      (fun U => (hF_upd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun U => Eventually.of_forall fun u => hp0 (Set.mem_univ (U, u)))
      (integrable_const _)
      (Eventually.of_forall fun u => hF_upd.comp (continuous_id.prodMk continuous_const))
  have hden_cont : Continuous (singleLinkZ S e) := by
    unfold singleLinkZ
    obtain ⟨p0, _, hp0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hS_upd.norm.continuousOn
    exact continuous_of_dominated
      (fun U => (hS_upd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun U => Eventually.of_forall fun u => hp0 (Set.mem_univ (U, u)))
      (integrable_const _)
      (Eventually.of_forall fun u => hS_upd.comp (continuous_id.prodMk continuous_const))
  have hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hS.abs.continuousOn
    exact ⟨|S U0|, fun U => hU0 (Set.mem_univ U)⟩
  unfold singleLinkCond
  exact (hden_cont.inv₀ fun U => (singleLinkZ_pos hS.measurable hS_bd e U).ne').mul hnum_cont

/-- **Unconditional 13.86× Strong-Coupling Upgrade on Literal 4D `SU(2)` (`0 < β < √3 / 9 ≈ 0.19245`):**
For ALL `L, T ≥ 2` (even OR odd!), ALL `0 < β < √3 / 9`, ALL chordal link-Lipschitz continuous `F`
supported on `A`, and ALL continuous `G` supported on `B` with oscillation `≤ oscG`:
```
  |wilsonCov4 L T β F G| ≤ 2 * (∑ e ∈ A, v e) * oscG *
    exp (-(-log (3 * √3 * β)) * linkFinsetDist4 A B).
``` -/
theorem wilson4D_strong_coupling_decay_sqrt3_over_9 (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt 3 / 9)
    (A B : Finset (Link4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : Config4 L T → ℝ}
    (hF_cont : Continuous F)
    {v : Link4 L T → ℝ} (hF_lip : IsChordalLinkLip F v) (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hG_cont : Continuous G)
    (hG_dep : ∀ U V, (∀ e ∈ B, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |wilsonCov4 L T β F G| ≤
      2 * (∑ e ∈ A, v e) * oscG *
        Real.exp (-(-Real.log (3 * Real.sqrt 3 * β)) * (linkFinsetDist4 A B hA hB : ℝ)) := by
  rw [wilsonCov4_eq_gibbsCov]
  set S : Config4 L T → ℝ := wilsonAction4 β
  have hS_cont : Continuous S := continuous_wilsonAction4 β
  have hS_meas : Measurable S := hS_cont.measurable
  have hS_bd : ∃ B0 : ℝ, ∀ U : Config4 L T, |S U| ≤ B0 := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hS_cont.abs.continuousOn
    exact ⟨|S U0|, fun U => hU0 (Set.mem_univ U)⟩
  obtain ⟨MF, hMF⟩ : ∃ MF : ℝ, ∀ U : Config4 L T, |F U| ≤ MF := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF_cont.abs.continuousOn
    exact ⟨|F U0|, fun U => hU0 (Set.mem_univ U)⟩
  have hG_bd : ∃ MG : ℝ, ∀ U : Config4 L T, |G U| ≤ MG := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hG_cont.abs.continuousOn
    exact ⟨|G U0|, fun U => hU0 (Set.mem_univ U)⟩
  let C : Link4 L T → Link4 L T → ℝ := wilson4DPoincareMatrix β
  let α : ℝ := 3 * Real.sqrt 3 * β
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_lt : α < 1 := by
    dsimp only [α]
    have hmul := mul_lt_mul_of_pos_left hβ_lt (by positivity : (0 : ℝ) < 3 * Real.sqrt 3)
    have hrhs : 3 * Real.sqrt 3 * (Real.sqrt 3 / 9) = 1 := by nlinarith [hs3_sq]
    linarith
  have hC_nn : ∀ e e', 0 ≤ C e e' := fun e e' => by unfold C wilson4DPoincareMatrix; positivity
  have hC_diag : ∀ e, C e e = 0 := fun e => by unfold C wilson4DPoincareMatrix stapleMult4; simp
  have hC_sum : ∀ e, ∑ e' : Link4 L T, C e e' ≤ α := fun e => by
    unfold C wilson4DPoincareMatrix
    rw [← Finset.mul_sum]
    have h18 := (stapleSum4_diff_norm_le hL hT e).1
    have hmul := mul_le_mul_of_nonneg_left h18 (by positivity : 0 ≤ (1 / (2 * Real.sqrt 3)) * β)
    have heq : (1 / (2 * Real.sqrt 3)) * β * 18 = α := by
      dsimp only [α]; field_simp [hs3.ne']; nlinarith [hs3_sq]
    linarith
  let d : Link4 L T → ℝ := fun e => (linkSetDist4 A hA e : ℝ)
  have hd_lip : ∀ e e', C e e' ≠ 0 → d e' ≤ d e + 1 := fun e e' hne => by
    have hm_ne : stapleMult4 e e' ≠ 0 := by intro h0; apply hne; unfold C wilson4DPoincareMatrix; simp [h0]
    dsimp only [d]
    exact_mod_cast linkSetDist4_lip A hA ((stapleSum4_diff_norm_le hL hT e).2.1 e' hm_ne)
  let lam : ℝ := -Real.log α
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  let rest : Finset (Link4 L T) := Finset.univ \ B
  let q : ℝ := 1 - (1 - α) / (max rest.card 1 : ℝ)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have h1 : (1 : ℝ) ≤ (max rest.card 1 : ℝ) := by exact_mod_cast le_max_right rest.card 1
    linarith [div_le_self (by linarith : 0 ≤ 1 - α) h1]
  have hq_lt : q < 1 := by
    dsimp only [q]
    have hpos : 0 < (max rest.card 1 : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right rest.card 1)
    linarith [div_pos (by linarith : 0 < 1 - α) hpos]
  have hsweep : ∀ n : ℕ, ∃ (Fn : Config4 L T → ℝ) (vn : Link4 L T → ℝ),
      Continuous Fn ∧ (∀ U, |Fn U| ≤ MF) ∧ IsChordalLinkLip Fn vn ∧
      (∑ e : Link4 L T, Real.exp (lam * d e) * vn e ≤ ∑ e : Link4 L T, Real.exp (lam * d e) * v e) ∧
      (∑ e ∈ rest, vn e ≤ q ^ n * ∑ e ∈ rest, v e) ∧ gibbsCov S F G = gibbsCov S Fn G := by
    intro n; induction n with
    | zero => exact ⟨F, v, hF_cont, hMF, hF_lip, le_rfl, by simp, rfl⟩
    | succ n ih =>
      rcases ih with ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hlyap, hrem, hcov⟩
      by_cases hne : rest.Nonempty
      · obtain ⟨eStar, heStar_mem, heStar_max⟩ := Finset.exists_max_image rest vn hne
        have heStar_notB : eStar ∉ B := (Finset.mem_sdiff.mp heStar_mem).2
        let Fn1 := singleLinkCond S eStar Fn
        let vn1 := dobrushinUpdate C eStar vn
        refine ⟨Fn1, vn1, continuous_singleLinkCond_local hS_cont hFn_cont eStar,
          fun U => abs_singleLinkCond_le hS_meas hS_bd hFn_cont.measurable hFn_bd eStar U,
          isChordalLinkLip_singleLinkCond_poincare hL hT hβ_pos.le hFn_cont hFn_lip eStar,
          (dobrushin_lyapunov_le hα_pos hα_lt (hFn_lip.1 eStar) (hC_nn eStar) (hC_diag eStar)
            (hC_sum eStar) (hd_lip eStar)).trans hlyap, ?_, ?_⟩
        · have hstep_sum : ∑ e' ∈ rest, vn1 e' ≤ (∑ e' ∈ rest, vn e') - (1 - α) * vn eStar := by
            have hsub : ∑ e' ∈ rest, vn1 e' - ∑ e' ∈ rest, vn e' =
                vn eStar * (∑ e' ∈ rest, C eStar e') - vn eStar := by
              rw [← Finset.sum_sub_distrib]
              have hterm : ∀ e' ∈ rest, vn1 e' - vn e' =
                  (if e' = eStar then -vn eStar else C eStar e' * vn eStar) := fun e' _ => by
                by_cases h : e' = eStar <;> simp [vn1, dobrushinUpdate, h]
              rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase _ _ heStar_mem]
              simp only [↓reduceIte]
              have hC_rest : ∑ e' ∈ rest.erase eStar, (if e' = eStar then -vn eStar else C eStar e' * vn eStar) =
                  vn eStar * ∑ e' ∈ rest, C eStar e' := by
                have h1 : ∑ e' ∈ rest.erase eStar, (if e' = eStar then -vn eStar else C eStar e' * vn eStar) =
                    ∑ e' ∈ rest.erase eStar, C eStar e' * vn eStar :=
                  Finset.sum_congr rfl fun e' he' => by simp [(Finset.mem_erase.mp he').1]
                rw [h1, Finset.mul_sum, ← Finset.add_sum_erase _ _ heStar_mem, hC_diag eStar, mul_zero, zero_add]
                exact Finset.sum_congr rfl fun e' _ => by ring
              rw [hC_rest]; ring
            have hle_sum : ∑ e' ∈ rest, C eStar e' ≤ α :=
              (Finset.sum_le_univ_sum_of_nonneg (hC_nn eStar)).trans (hC_sum eStar)
            linarith [mul_le_mul_of_nonneg_left hle_sum (hFn_lip.1 eStar)]
          have hcard_pos : (0 : ℝ) < (max rest.card 1 : ℝ) := by
            exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right rest.card 1)
          have havg : ∑ e' ∈ rest, vn e' ≤ (max rest.card 1 : ℝ) * vn eStar := by
            calc ∑ e' ∈ rest, vn e' ≤ ∑ _e' ∈ rest, vn eStar := Finset.sum_le_sum heStar_max
              _ = (rest.card : ℝ) * vn eStar := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (max rest.card 1 : ℝ) * vn eStar :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left rest.card 1) (hFn_lip.1 eStar)
          have hge_vn : (∑ e' ∈ rest, vn e') / (max rest.card 1 : ℝ) ≤ vn eStar :=
            (div_le_iff₀ hcard_pos).mpr (by linarith)
          have hq_step : ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := by
            have := mul_le_mul_of_nonneg_left hge_vn (by linarith : 0 ≤ 1 - α)
            dsimp only [q]
            have hrew : (1 - (1 - α) / (max rest.card 1 : ℝ)) * ∑ e' ∈ rest, vn e' =
                (∑ e' ∈ rest, vn e') - (1 - α) * ((∑ e' ∈ rest, vn e') / (max rest.card 1 : ℝ)) := by ring
            linarith
          calc ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := hq_step
            _ ≤ q * (q ^ n * ∑ e' ∈ rest, v e') := mul_le_mul_of_nonneg_left hrem hq_nn
            _ = q ^ (n + 1) * ∑ e' ∈ rest, v e' := by rw [pow_succ']; ring
        · rw [hcov]; symm
          exact gibbsCov_singleLinkCond hS_meas hS_bd hFn_cont.measurable ⟨MF, hFn_bd⟩
            hG_cont.measurable hG_bd eStar fun U u => hG_dep _ _ fun e he => by
              have hne' : e ≠ eStar := fun h => heStar_notB (h ▸ he)
              simp [Function.update, hne']
      · have hempty : rest = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        exact ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hlyap, by simp [hempty], hcov⟩
  let D : ℝ := (linkFinsetDist4 A B hA hB : ℝ)
  have hD : ∀ e ∈ B, D ≤ d e := fun e he => by
    dsimp only [D, d]; exact_mod_cast Finset.inf'_le (fun b => linkSetDist4 A hA b) he
  have hstep_n : ∀ n : ℕ, |gibbsCov S F G| ≤
      2 * ((∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG := by
    intro n
    obtain ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hlyap, hrem, hcov⟩ := hsweep n
    let U0 : Config4 L T := fun _ => 1
    rw [hcov, gibbsCov_eq_expect_centered hS_meas hS_bd hFn_cont.measurable ⟨MF, hFn_bd⟩
      hG_cont.measurable hG_bd (Fn U0)]
    have hB_le : ∑ e ∈ B, vn e ≤ (∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := by
      have hmul : Real.exp (lam * D) * ∑ e ∈ B, vn e ≤ ∑ e : Link4 L T, Real.exp (lam * d e) * v e := by
        rw [Finset.mul_sum]
        calc ∑ e ∈ B, Real.exp (lam * D) * vn e
            ≤ ∑ e ∈ B, Real.exp (lam * d e) * vn e := Finset.sum_le_sum fun e he =>
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hD e he) hlam_pos.le))
                (hFn_lip.1 e)
          _ ≤ ∑ e : Link4 L T, Real.exp (lam * d e) * vn e :=
              Finset.sum_le_univ_sum_of_nonneg fun e => mul_nonneg (Real.exp_pos _).le (hFn_lip.1 e)
          _ ≤ ∑ e : Link4 L T, Real.exp (lam * d e) * v e := hlyap
      calc ∑ e ∈ B, vn e = Real.exp (-lam * D) * (Real.exp (lam * D) * ∑ e ∈ B, vn e) := by
            rw [← mul_assoc, ← Real.exp_add, show -lam * D + lam * D = 0 by ring, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-lam * D) * ∑ e : Link4 L T, Real.exp (lam * d e) * v e :=
            mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = (∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := mul_comm _ _
    have hsum_split : ∑ e : Link4 L T, vn e = (∑ e ∈ B, vn e) + ∑ e ∈ rest, vn e := by
      dsimp only [rest]
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ B)]
    have habs_le : ∀ U : Config4 L T, |Fn U - Fn U0| ≤ 2 * ∑ e : Link4 L T, vn e := fun U => by
      have hlip : IsLinkLip Fn (fun e => 2 * vn e) := ⟨fun e => mul_nonneg (by norm_num) (hFn_lip.1 e),
        fun U' V' e hUV => (hFn_lip.2 U' V' e hUV).trans (by
          have h2 : su2ChordDist (U' e) (V' e) ≤ 2 := by
            unfold su2ChordDist su2ChordSq; rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
            have hcs := qdot_sq_le (U' e).1 (V' e).1; rw [qnormSq_su2, qnormSq_su2, mul_one] at hcs
            have hge : -1 ≤ qdot (U' e).1 (V' e).1 := by nlinarith
            have hexp : qnormSq ((U' e).1 - (V' e).1) = qnormSq (U' e).1 + qnormSq (V' e).1 - 2 * qdot (U' e).1 (V' e).1 := by
              unfold qnormSq qdot; simp only [Pi.sub_apply]; ring
            rw [hexp, qnormSq_su2, qnormSq_su2]; linarith
          nlinarith [hFn_lip.1 e])⟩
      calc |Fn U - Fn U0| ≤ ∑ e : Link4 L T, 2 * vn e := hlip.abs_sub_le U U0
        _ = 2 * ∑ e : Link4 L T, vn e := (Finset.mul_sum _ _ _).symm
    exact abs_gibbsExpect_le hS_meas hS_bd
      ((hFn_cont.measurable.sub measurable_const).mul (hG_cont.measurable.sub measurable_const)) fun U => by
        dsimp only [Pi.mul_apply, Pi.sub_apply]; rw [abs_mul]
        refine mul_le_mul ?_ (gibbsExpect_sub_le_of_osc hS_meas hS_bd hG_cont.measurable hG_bd hoscG U)
          (abs_nonneg _) ?_
        · calc |Fn U - Fn U0| ≤ 2 * ∑ e : Link4 L T, vn e := habs_le U
            _ = 2 * ((∑ e ∈ B, vn e) + ∑ e ∈ rest, vn e) := by rw [hsum_split]
            _ ≤ 2 * ((∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
                q ^ n * ∑ e ∈ rest, v e) := mul_le_mul_of_nonneg_left (add_le_add hB_le hrem) (by norm_num)
        · exact mul_nonneg (by norm_num) (add_nonneg
            (mul_nonneg (Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_pos _).le (hF_lip.1 e)) (Real.exp_pos _).le)
            (mul_nonneg (pow_nonneg hq_nn n) (Finset.sum_nonneg fun e _ => hF_lip.1 e)))
  have hlim : Tendsto
      (fun n : ℕ => 2 * ((∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG)
      atTop (nhds (2 * ((∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        0 * ∑ e ∈ rest, v e) * oscG)) :=
    ((((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const _).const_add _).const_mul 2).mul_const _
  have hle := ge_of_tendsto' hlim hstep_n
  simp only [zero_mul, add_zero] at hle
  have hsumA : ∑ e : Link4 L T, Real.exp (lam * d e) * v e = ∑ e ∈ A, v e := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun e he => by
        dsimp only [d]; rw [linkSetDist4_eq_zero_of_mem hA he, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
    · intro e _ he; rw [hv_supp e he, mul_zero]
  rw [hsumA] at hle; dsimp only [lam, α, D] at hle; linarith

/-- **Unconditional 13.86× Literal 4D `SU(2)` Polyakov-Loop Confinement (`0 < β < √3 / 9 ≈ 0.19245`):**
For ALL `L, T ≥ 2`, ALL `0 < β < √3 / 9`, and ALL spatial sites `x, y`:
`|E_{L,T,β}[P(x) P(y)]| ≤ 4 T * exp (-(-log (3 * √3 * β)) * spatialDist3 x y)`. -/
theorem wilson4D_polyakov_confinement_sqrt3_over_9 (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt 3 / 9)
    (x y : Fin L × Fin L × Fin L) :
    |wilsonExpect4 L T β (fun U => polyakovLoop4 U x * polyakovLoop4 U y)| ≤
      4 * (T : ℝ) * Real.exp (-(-Real.log (3 * Real.sqrt 3 * β)) * (spatialDist3 x y : ℝ)) := by
  let A : Finset (Link4 L T) := Finset.univ.image fun t : Fin T => ((x.1, x.2.1, x.2.2, t), (3 : Fin 4))
  let B : Finset (Link4 L T) := Finset.univ.image fun t : Fin T => ((y.1, y.2.1, y.2.2, t), (3 : Fin 4))
  have hA : A.Nonempty := ⟨((x.1, x.2.1, x.2.2, 0), 3), Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hB : B.Nonempty := ⟨((y.1, y.2.1, y.2.2, 0), 3), Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hcov_eq : wilsonExpect4 L T β (fun U => polyakovLoop4 U x * polyakovLoop4 U y) =
      wilsonCov4 L T β (fun U => polyakovLoop4 U x) (fun U => polyakovLoop4 U y) := by
    unfold wilsonCov4; rw [wilson4D_polyakov_zero L T β x, zero_mul, sub_zero]
  rw [hcov_eq]
  have hP_cont : ∀ z : Fin L × Fin L × Fin L, Continuous (fun U : Config4 L T => polyakovLoop4 U z) := by
    have hfold_cont : ∀ (l : List (Fin T)) (g : Fin T → Config4 L T → SU2)
        (init : Config4 L T → SU2), Continuous init → (∀ a, Continuous (g a)) →
        Continuous (fun U => l.foldl (fun acc a => acc * g a U) (init U)) := by
      intro l; induction l with
      | nil => intro _ init hinit _; exact hinit
      | cons a tl ih => intro g init hinit hg; exact ih g (fun U => init U * g a U) (hinit.mul (hg a)) hg
    intro z; unfold polyakovLoop4 polyakovHol4
    exact SU2.continuous_normTrace.comp (hfold_cont (List.finRange T)
      (fun t U => U ((z.1, z.2.1, z.2.2, t), 3)) (fun _ => 1) continuous_const fun _ => continuous_apply _)
  have hfold_chord : ∀ (l : List (Fin T)) (hl : l.Nodup) (t₀ : Fin T)
      (a b : SU2) (g₁ g₂ : Fin T → SU2), (∀ t, t ≠ t₀ → g₁ t = g₂ t) →
      su2ChordDist (l.foldl (fun acc t => acc * g₁ t) a) (l.foldl (fun acc t => acc * g₂ t) b) ≤
        (if t₀ ∈ l then su2ChordDist (g₁ t₀) (g₂ t₀) else 0) + su2ChordDist a b := by
    intro l; induction l with
    | nil => intro _ _ a b _ _ _; simp
    | cons hd tl ih =>
      intro hl t₀ a b g₁ g₂ hneq
      rw [List.nodup_cons] at hl; simp only [List.foldl_cons, List.mem_cons]
      by_cases hhd : hd = t₀
      · subst hhd
        have htl_eq : ∀ t ∈ tl, g₁ t = g₂ t := fun t ht => hneq t (fun h => hl.1 (h ▸ ht))
        have hfold_eq : ∀ (l' : List (Fin T)), (∀ t ∈ l', g₁ t = g₂ t) → ∀ (p q : SU2),
            su2ChordDist (l'.foldl (fun acc t => acc * g₁ t) p) (l'.foldl (fun acc t => acc * g₂ t) q) =
            su2ChordDist p q := by
          intro l'; induction l' with
          | nil => intro _ p q; rfl
          | cons t' tl' iht =>
            intro htl' p q; simp only [List.foldl_cons]
            rw [htl' t' (by simp), iht (fun t ht => htl' t (by simp [ht])), su2ChordDist_mul_right]
        rw [hfold_eq tl htl_eq]; simp only [true_or, ↓reduceIte]
        have htri : ∀ p q r : SU2, su2ChordDist p r ≤ su2ChordDist p q + su2ChordDist q r := fun p q r => by
          unfold su2ChordDist su2ChordSq
          have hsub : p.1 - r.1 = (p.1 - q.1) + (q.1 - r.1) := by funext k; simp
          rw [hsub]
          have ha := qnormSq_nonneg (p.1 - q.1); have hb := qnormSq_nonneg (q.1 - r.1)
          have hcs := qdot_sq_le (p.1 - q.1) (q.1 - r.1)
          have hdot : qdot (p.1 - q.1) (q.1 - r.1) ≤ Real.sqrt (qnormSq (p.1 - q.1)) * Real.sqrt (qnormSq (q.1 - r.1)) := by
            have hsq : (qdot (p.1 - q.1) (q.1 - r.1)) ^ 2 ≤ (Real.sqrt (qnormSq (p.1 - q.1)) * Real.sqrt (qnormSq (q.1 - r.1))) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]; exact hcs
            have habs := sq_le_sq.mp hsq
            rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at habs
            exact (le_abs_self _).trans habs
          have hexp : qnormSq ((p.1 - q.1) + (q.1 - r.1)) = qnormSq (p.1 - q.1) + qnormSq (q.1 - r.1) + 2 * qdot (p.1 - q.1) (q.1 - r.1) := by
            unfold qnormSq qdot; simp only [Pi.add_apply]; ring
          rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
          rw [hexp, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; linarith
        calc su2ChordDist (a * g₁ hd) (b * g₂ hd)
            ≤ su2ChordDist (a * g₁ hd) (a * g₂ hd) + su2ChordDist (a * g₂ hd) (b * g₂ hd) := htri _ _ _
          _ = su2ChordDist (g₁ hd) (g₂ hd) + su2ChordDist a b := by rw [su2ChordDist_mul_left, su2ChordDist_mul_right]
      · simp only [Ne.symm hhd, false_or, hneq hd hhd]
        simpa [su2ChordDist_mul_right] using ih hl.2 t₀ (a * g₂ hd) (b * g₂ hd) g₁ g₂ hneq
  let v : Link4 L T → ℝ := fun e => if e ∈ A then 1 else 0
  have hF_lip : IsChordalLinkLip (fun U : Config4 L T => polyakovLoop4 U x) v := by
    refine ⟨fun e => by dsimp only [v]; split_ifs <;> norm_num, fun U V e hUV => ?_⟩
    dsimp only [v]
    by_cases he : e ∈ A
    · simp only [he, ↓reduceIte, one_mul]
      obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp he
      have htr_le : ∀ p q : SU2, |SU2.normTrace p - SU2.normTrace q| ≤ su2ChordDist p q := fun p q => by
        unfold SU2.normTrace su2ChordDist su2ChordSq
        rw [Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg _), sq_abs]
        unfold qnormSq qdot; simp only [Pi.sub_apply]
        nlinarith [sq_nonneg (p.1 1 - q.1 1), sq_nonneg (p.1 2 - q.1 2), sq_nonneg (p.1 3 - q.1 3)]
      refine (htr_le _ _).trans ?_
      unfold polyakovHol4
      have h1 := hfold_chord (List.finRange T) (List.nodup_finRange T) t₀ 1 1
        (fun t => U ((x.1, x.2.1, x.2.2, t), 3)) (fun t => V ((x.1, x.2.1, x.2.2, t), 3))
        fun t ht => hUV _ (fun h => ht (by injection h with hs; injection hs with _ hs2; injection hs2 with _ hs3; exact (Prod.mk.inj hs3).2))
      have h0 : su2ChordDist (1 : SU2) 1 = 0 := by unfold su2ChordDist su2ChordSq qnormSq qdot; simp
      simpa [List.mem_finRange t₀, h0] using h1
    · simp only [he, ↓reduceIte, zero_mul]
      have heq : polyakovLoop4 U x = polyakovLoop4 V x :=
        polyakovLoop4_dep x fun t => hUV _ fun h => he (h ▸ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
      simp [heq]
  have hoscG : ∀ U V : Config4 L T, |polyakovLoop4 U y - polyakovLoop4 V y| ≤ 2 := fun U V => by
    unfold polyakovLoop4
    linarith [abs_sub (SU2.normTrace (polyakovHol4 U y)) (SU2.normTrace (polyakovHol4 V y)),
      SU2.abs_normTrace_le_one (polyakovHol4 U y), SU2.abs_normTrace_le_one (polyakovHol4 V y)]
  have hdec := wilson4D_strong_coupling_decay_sqrt3_over_9 L T hL hT hβ_pos hβ_lt A B hA hB
    (hP_cont x) hF_lip (fun e he => by dsimp only [v]; simp [he])
    (hP_cont y) (fun U V h => polyakovLoop4_dep y fun t => h _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)) hoscG
  have hsumA : ∑ e ∈ A, v e ≤ (T : ℝ) := by
    have h1 : ∑ e ∈ A, v e = ∑ _e ∈ A, (1 : ℝ) := Finset.sum_congr rfl fun e he => by simp [v, he]
    calc ∑ e ∈ A, v e = (A.card : ℝ) := by rw [h1]; simp
      _ ≤ (T : ℝ) := by exact_mod_cast (Finset.card_image_le.trans (by simp))
  have hdist : spatialDist3 x y ≤ linkFinsetDist4 A B hA hB := by
    unfold linkFinsetDist4
    refine Finset.le_inf' hB _ fun b hb => ?_
    obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp hb
    unfold linkSetDist4
    refine Finset.le_inf' hA _ fun a ha => ?_
    obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp ha
    simp only [linkDist4, siteDist4, spatialDist3, max_le_iff]
    exact ⟨le_trans (le_max_left _ _) (le_max_left _ _), le_trans (le_max_right _ _) (le_max_left _ _),
      le_trans (le_max_left _ _) (le_max_right _ _)⟩
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hα_lt : 3 * Real.sqrt 3 * β < 1 := by
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hmul := mul_lt_mul_of_pos_left hβ_lt (by positivity : (0 : ℝ) < 3 * Real.sqrt 3)
    have hrhs : 3 * Real.sqrt 3 * (Real.sqrt 3 / 9) = 1 := by nlinarith [hs3_sq]
    linarith
  have hlam : 0 < -Real.log (3 * Real.sqrt 3 * β) := neg_pos.mpr (Real.log_neg (by positivity) hα_lt)
  calc |wilsonCov4 L T β (fun U => polyakovLoop4 U x) (fun U => polyakovLoop4 U y)|
      ≤ 2 * (∑ e ∈ A, v e) * 2 * Real.exp (-(-Real.log (3 * Real.sqrt 3 * β)) * (linkFinsetDist4 A B hA hB : ℝ)) := hdec
    _ ≤ 4 * (T : ℝ) * Real.exp (-(-Real.log (3 * Real.sqrt 3 * β)) * (spatialDist3 x y : ℝ)) := by
        refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
        have hdist_r : (spatialDist3 x y : ℝ) ≤ (linkFinsetDist4 A B hA hB : ℝ) := by exact_mod_cast hdist
        nlinarith

end ChordalW1Sqrt3Over9

end YMMassGap.QuantumRigidity.SU2VMFPoincare

