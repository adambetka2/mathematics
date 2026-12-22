module

public import MassGap.MiddleWindow.UpperBridge

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators Topology Classical
open Set Filter Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly YMMassGap.ScaleAnomaly.ContinuumLog2Wiring
open YMMassGap.MultiscalePolymer YMMassGap.Torus YMMassGap.RigidityStep
open Gromov.Quantum.Thermal Gromov.Quantum.ThermalScale

namespace YMMassGap.MiddleBridge

section MobiusExactOscillation

def mobiusResidual (c s x : ℝ) : ℝ :=
  -(c * s) * mobiusMap s x + c * Real.log (mobiusDenom s x)

def mobiusOscFn (s : ℝ) : ℝ :=
  s * Real.cosh s / Real.sinh s - 1 + Real.log (Real.sinh s / s)

lemma hyperbolic_elementary_bounds {s : ℝ} (hs : 0 < s) :
    s < Real.sinh s ∧
    Real.sinh s < s * Real.cosh s ∧
    3 * s * Real.cosh s ≤ (3 + s ^ 2) * Real.sinh s := by
  have h1 : s < Real.sinh s := by
    have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun x => Real.sinh x - x) (Real.cosh t - 1) t :=
      fun t _ => (Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id' t)
    have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < Real.cosh t - 1 := by
      intro t ht
      have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
      have hcs : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
      have hc : 0 < Real.cosh t := Real.cosh_pos t
      nlinarith
    have hmono : StrictMonoOn (fun x => Real.sinh x - x) (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (Real.continuous_sinh.sub continuous_id).continuousOn
        (fun t ht => by rw [interior_Ici] at ht; rw [(hderiv t (le_of_lt ht)).deriv]; exact hpos t ht)
    have hlt := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (show s ∈ Set.Ici 0 from hs.le) hs
    simp only [Real.sinh_zero, sub_zero] at hlt
    linarith
  have h2 : Real.sinh s < s * Real.cosh s := by
    have hderiv : ∀ t : ℝ, HasDerivAt (fun x => x * Real.cosh x - Real.sinh x) (t * Real.sinh t) t := by
      intro t
      have h := ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub (Real.hasDerivAt_sinh t)
      convert h using 1; ring
    have hmono : StrictMonoOn (fun x => x * Real.cosh x - Real.sinh x) (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
        (fun t ht => by
          rw [interior_Ici] at ht
          rw [(hderiv t).deriv]
          exact mul_pos ht (Real.sinh_pos_iff.mpr ht))
    have hlt := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (show s ∈ Set.Ici 0 from hs.le) hs
    simp only [zero_mul, Real.sinh_zero, sub_zero] at hlt
    linarith
  have h3 : 3 * s * Real.cosh s ≤ (3 + s ^ 2) * Real.sinh s := by

    have hderiv : ∀ t : ℝ, HasDerivAt (fun x => (3 + x ^ 2) * Real.sinh x - 3 * x * Real.cosh x)
        (t * (t * Real.cosh t - Real.sinh t)) t := by
      intro t
      have ha : HasDerivAt (fun x : ℝ => 3 + x ^ 2) (2 * t) t := by
        have := ((hasDerivAt_id' t).fun_pow 2).const_add 3
        convert this using 1; ring
      have hb : HasDerivAt (fun x : ℝ => 3 * x) 3 t := by
        have := (hasDerivAt_id' t).const_mul 3
        convert this using 1; ring
      have h := (ha.fun_mul (Real.hasDerivAt_sinh t)).fun_sub (hb.fun_mul (Real.hasDerivAt_cosh t))
      convert h using 1; ring
    have hmono : MonotoneOn (fun x => (3 + x ^ 2) * Real.sinh x - 3 * x * Real.cosh x) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (((continuous_const.add (continuous_pow 2)).mul Real.continuous_sinh).sub
          ((continuous_const.mul continuous_id).mul Real.continuous_cosh)).continuousOn
        (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Ici] at ht
          rw [(hderiv t).deriv]
          have hsub : 0 < t * Real.cosh t - Real.sinh t := by
            have hderiv2 : ∀ u : ℝ, HasDerivAt (fun x => x * Real.cosh x - Real.sinh x) (u * Real.sinh u) u := by
              intro u
              have h := ((hasDerivAt_id' u).fun_mul (Real.hasDerivAt_cosh u)).fun_sub (Real.hasDerivAt_sinh u)
              convert h using 1; ring
            have hm2 : StrictMonoOn (fun x => x * Real.cosh x - Real.sinh x) (Set.Ici 0) :=
              strictMonoOn_of_deriv_pos (convex_Ici 0)
                ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
                (fun u hu => by rw [interior_Ici] at hu; rw [(hderiv2 u).deriv]; exact mul_pos hu (Real.sinh_pos_iff.mpr hu))
            have hlt := hm2 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (show t ∈ Set.Ici 0 from ht.le) ht
            simpa using hlt
          exact mul_nonneg ht.le hsub.le)
    have hge := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (show s ∈ Set.Ici 0 from hs.le) hs.le
    simp only [sq, mul_zero, add_zero, Real.sinh_zero, Real.cosh_zero, mul_one, sub_zero] at hge
    linarith
  exact ⟨h1, h2, h3⟩

theorem mobius_osc_le_half_sq {s : ℝ} (hs : 0 < s) :
    s * Real.cosh s / Real.sinh s - 1 ≤ s ^ 2 / 3 ∧
    Real.log (Real.sinh s / s) ≤ s ^ 2 / 6 ∧
    mobiusOscFn s ≤ s ^ 2 / 2 := by
  have hsh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
  have h1 : s * Real.cosh s / Real.sinh s - 1 ≤ s ^ 2 / 3 := by
    have h3 := (hyperbolic_elementary_bounds hs).2.2
    rw [sub_le_iff_le_add, div_le_iff₀ hsh]
    linarith

  have h2 : Real.log (Real.sinh s / s) ≤ s ^ 2 / 6 := by

    let f : ℝ → ℝ := fun t => t ^ 2 / 6 - Real.log (Real.sinh t / t)
    have hf_deriv : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt f ((t ^ 2 / 3 - (t * Real.cosh t / Real.sinh t - 1)) / t) t := by
      intro t ht
      have hst : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
      have hdiv_pos : 0 < Real.sinh t / t := div_pos hst ht
      have hq : HasDerivAt (fun x => Real.sinh x / x)
          ((Real.cosh t * t - Real.sinh t * 1) / t ^ 2) t :=
        (Real.hasDerivAt_sinh t).fun_div (hasDerivAt_id' t) ht.ne'
      have hlog : HasDerivAt (fun x => Real.log (Real.sinh x / x))
          (((Real.cosh t * t - Real.sinh t * 1) / t ^ 2) / (Real.sinh t / t)) t :=
        hq.log hdiv_pos.ne'
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 6) (t / 3) t := by
        have := ((hasDerivAt_id' t).fun_pow 2).div_const 6
        convert this using 1; ring
      have hsub := hsq.fun_sub hlog
      convert hsub using 1
      field_simp [ht.ne', hst.ne']
    have hf_mono : MonotoneOn f (Ioi 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Ioi] at ht
          rw [(hf_deriv t ht).deriv]
          have hst : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
          have h3t := (hyperbolic_elementary_bounds ht).2.2
          have hnum : 0 ≤ t ^ 2 / 3 - (t * Real.cosh t / Real.sinh t - 1) := by
            have : t * Real.cosh t / Real.sinh t - 1 ≤ t ^ 2 / 3 := by
              rw [sub_le_iff_le_add, div_le_iff₀ hst]; linarith
            linarith
          exact div_nonneg hnum ht.le)

    have hlim_ratio : Tendsto (fun t : ℝ => Real.sinh t / t) (𝓝[>] 0) (𝓝 1) := by
      have hd0 : HasDerivAt Real.sinh 1 0 := by simpa using Real.hasDerivAt_sinh 0
      have hslope := hd0.tendsto_slope_zero_right
      simpa [smul_eq_mul, div_eq_inv_mul] using hslope
    have hlim_f : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => t ^ 2 / 6) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ => t ^ 2 / 6) := (continuous_pow 2).div_const 6
        have h0 := hc.tendsto 0
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun t : ℝ => Real.log (Real.sinh t / t)) (𝓝[>] 0) (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hlim_ratio
      rw [Real.log_one] at h2
      simpa only [f, sub_zero] using h1.sub h2
    have hle_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ f s := by
      filter_upwards [Ioo_mem_nhdsGT hs] with t ht
      exact hf_mono ht.1 hs ht.2.le
    have h0_le : 0 ≤ f s := le_of_tendsto hlim_f hle_ev
    dsimp only [f] at h0_le
    linarith
  exact ⟨h1, h2, by unfold mobiusOscFn; linarith⟩

theorem mobiusResidual_exact_global_bounds {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    mobiusResidual c s (-1) = 0 ∧
    mobiusResidual c s 1 = 0 ∧
    (∀ x ∈ Icc (-1 : ℝ) 1,
      -c * mobiusOscFn s ≤ mobiusResidual c s x ∧ mobiusResidual c s x ≤ 0) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, -(c * s ^ 2 / 2) ≤ mobiusResidual c s x) := by
  have hsh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
  have hch : 0 < Real.cosh s := Real.cosh_pos s
  have hcs : Real.cosh s ^ 2 - Real.sinh s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq s
  have hdm1 : mobiusDenom s (-1) = Real.exp (-s) := by
    unfold mobiusDenom; rw [Real.sinh_eq, Real.cosh_eq]; ring
  have hdp1 : mobiusDenom s 1 = Real.exp s := by
    unfold mobiusDenom; rw [Real.sinh_eq, Real.cosh_eq]; ring
  rcases s3_mobius_exact_jacobian s with ⟨hm1, hp1, hm_deriv, _, _⟩
  have hRm1 : mobiusResidual c s (-1) = 0 := by
    unfold mobiusResidual; rw [hm1, hdm1, Real.log_exp]; ring
  have hRp1 : mobiusResidual c s 1 = 0 := by
    unfold mobiusResidual; rw [hp1, hdp1, Real.log_exp]; ring

  have hR_deriv : ∀ x ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (mobiusResidual c s)
        (c * (Real.sinh s * mobiusDenom s x - s) / mobiusDenom s x ^ 2) x := by
    intro x hx
    have hdpos := mobiusDenom_pos s hx
    have hd_deriv : HasDerivAt (mobiusDenom s) (Real.sinh s) x := by
      have h := ((hasDerivAt_id' x).const_mul (Real.sinh s)).add_const (Real.cosh s)
      have h' : HasDerivAt (fun t => Real.sinh s * t + Real.cosh s) (Real.sinh s) x := by
        convert h using 1; ring
      exact h'
    have hlog_d : HasDerivAt (fun t => Real.log (mobiusDenom s t)) (Real.sinh s / mobiusDenom s x) x :=
      hd_deriv.log hdpos.ne'
    have h1 := (hm_deriv x hx).const_mul (-(c * s))
    have h2 := hlog_d.const_mul c
    have h3 := h1.fun_add h2
    have h3' : HasDerivAt (fun i => -(c * s) * mobiusMap s i + c * Real.log (mobiusDenom s i))
        (c * (Real.sinh s * mobiusDenom s x - s) / mobiusDenom s x ^ 2) x := by
      convert h3 using 1
      field_simp [hdpos.ne']
      ring
    exact h3'

  set xStar : ℝ := (s / Real.sinh s - Real.cosh s) / Real.sinh s
  have hxStar_mem : xStar ∈ Icc (-1 : ℝ) 1 := by
    have h1 := (hyperbolic_elementary_bounds hs).1
    have h2 : Real.exp (-s) < s / Real.sinh s := by

      rw [lt_div_iff₀ hsh]
      have hlt : 1 - Real.exp (-2 * s) < 2 * s := by
        have := Real.add_one_lt_exp (show (-2 * s : ℝ) ≠ 0 by linarith)
        linarith
      have hprod : Real.exp (-s) * Real.sinh s = (1 - Real.exp (-2 * s)) / 2 := by
        rw [Real.sinh_eq]
        have h1e : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have h2e : Real.exp (-s) * Real.exp (-s) = Real.exp (-2 * s) := by rw [← Real.exp_add]; congr 1; ring
        linarith [show Real.exp (-s) * ((Real.exp s - Real.exp (-s)) / 2) =
          (Real.exp (-s) * Real.exp s - Real.exp (-s) * Real.exp (-s)) / 2 by ring]
      linarith
    have hcosh_sub : Real.cosh s - Real.sinh s = Real.exp (-s) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have hlo : -1 < xStar := by
      dsimp only [xStar]
      rw [lt_div_iff₀ hsh]; linarith
    have hhi : xStar < 0 := by
      dsimp only [xStar]
      rw [div_lt_iff₀ hsh, zero_mul]
      have hlt1 : s / Real.sinh s < 1 := (div_lt_one hsh).mpr h1
      have h1ch : 1 ≤ Real.cosh s := Real.one_le_cosh s
      linarith
    exact ⟨hlo.le, by linarith⟩

  have hDxStar : mobiusDenom s xStar = s / Real.sinh s := by
    unfold mobiusDenom; dsimp only [xStar]; field_simp [hsh.ne']; ring
  have hmxStar : mobiusMap s xStar = (s * Real.cosh s - Real.sinh s) / (s * Real.sinh s) := by
    unfold mobiusMap
    rw [show Real.sinh s * xStar + Real.cosh s = mobiusDenom s xStar from rfl, hDxStar]
    dsimp only [xStar]
    field_simp [hsh.ne', hs.ne']
    nlinarith [hcs]
  have hRxStar : mobiusResidual c s xStar = -c * mobiusOscFn s := by
    unfold mobiusResidual mobiusOscFn
    rw [hmxStar, hDxStar, Real.log_div hs.ne' hsh.ne', Real.log_div hsh.ne' hs.ne']
    field_simp [hs.ne', hsh.ne']
    ring

  have hanti : AntitoneOn (mobiusResidual c s) (Icc (-1 : ℝ) xStar) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (-1) xStar)
      (fun x hx => (hR_deriv x ⟨hx.1, hx.2.trans hxStar_mem.2⟩).continuousAt.continuousWithinAt)
      (fun x hx => (hR_deriv x ⟨(interior_subset hx).1, (interior_subset hx).2.trans hxStar_mem.2⟩).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hxin : x ∈ Icc (-1 : ℝ) 1 := ⟨(interior_subset hx).1, (interior_subset hx).2.trans hxStar_mem.2⟩
    rw [(hR_deriv x hxin).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hDx : mobiusDenom s x ≤ mobiusDenom s xStar := by
      unfold mobiusDenom; nlinarith [(interior_subset hx).2]
    rw [hDxStar] at hDx
    have hmul : Real.sinh s * mobiusDenom s x ≤ s := by
      have := mul_le_mul_of_nonneg_left hDx hsh.le
      rwa [mul_div_cancel₀ _ hsh.ne'] at this
    nlinarith
  have hmono : MonotoneOn (mobiusResidual c s) (Icc xStar 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc xStar 1)
      (fun x hx => (hR_deriv x ⟨hxStar_mem.1.trans hx.1, hx.2⟩).continuousAt.continuousWithinAt)
      (fun x hx => (hR_deriv x ⟨hxStar_mem.1.trans (interior_subset hx).1, (interior_subset hx).2⟩).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hxin : x ∈ Icc (-1 : ℝ) 1 := ⟨hxStar_mem.1.trans (interior_subset hx).1, (interior_subset hx).2⟩
    rw [(hR_deriv x hxin).deriv]
    refine div_nonneg ?_ (sq_nonneg _)
    have hDx : mobiusDenom s xStar ≤ mobiusDenom s x := by
      unfold mobiusDenom; nlinarith [(interior_subset hx).1]
    rw [hDxStar] at hDx
    have hmul : s ≤ Real.sinh s * mobiusDenom s x := by
      have := mul_le_mul_of_nonneg_left hDx hsh.le
      rwa [mul_div_cancel₀ _ hsh.ne'] at this
    nlinarith
  have hbounds : ∀ x ∈ Icc (-1 : ℝ) 1,
      -c * mobiusOscFn s ≤ mobiusResidual c s x ∧ mobiusResidual c s x ≤ 0 := by
    intro x hx
    rcases le_total x xStar with hle | hge
    · constructor
      · rw [← hRxStar]; exact hanti ⟨hx.1, hle⟩ ⟨hxStar_mem.1, le_rfl⟩ hle
      · rw [← hRm1]; exact hanti ⟨le_rfl, hxStar_mem.1⟩ ⟨hx.1, hle⟩ hx.1
    · constructor
      · rw [← hRxStar]; exact hmono ⟨le_rfl, hxStar_mem.2⟩ ⟨hge, hx.2⟩ hge
      · rw [← hRp1]; exact hmono ⟨hge, hx.2⟩ ⟨hxStar_mem.2, le_rfl⟩ hx.2
  refine ⟨hRm1, hRp1, hbounds, fun x hx => ?_⟩
  have hosc := (mobius_osc_le_half_sq hs).2.2
  have hlow := (hbounds x hx).1
  nlinarith

theorem mobius_osc_strict_u1_separation {k : ℝ} (hk : 0 < k) :
    3 * mobiusOscFn (k / 3) ≤ k ^ 2 / 6 ∧
    3 * mobiusOscFn (k / 3) < mobiusOscFn k := by
  have hk3 : 0 < k / 3 := by positivity
  have hquad : 3 * mobiusOscFn (k / 3) ≤ k ^ 2 / 6 := by
    have h := (mobius_osc_le_half_sq hk3).2.2
    linarith

  let hp : ℝ → ℝ := fun t => 2 * Real.cosh t / Real.sinh t - t / Real.sinh t ^ 2 - 1 / t
  have h_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt mobiusOscFn (hp t) t := by
    intro t ht
    have hst : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
    have hcs : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    have h1 : HasDerivAt (fun x => x * Real.cosh x / Real.sinh x)
        (((1 * Real.cosh t + t * Real.sinh t) * Real.sinh t - (t * Real.cosh t) * Real.cosh t) /
          Real.sinh t ^ 2) t :=
      ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t)).fun_div (Real.hasDerivAt_sinh t) hst.ne'
    have h2 : HasDerivAt (fun x => Real.log (Real.sinh x / x))
        (((Real.cosh t * t - Real.sinh t * 1) / t ^ 2) / (Real.sinh t / t)) t :=
      ((Real.hasDerivAt_sinh t).fun_div (hasDerivAt_id' t) ht.ne').log (div_pos hst ht).ne'
    have h3 := (h1.sub_const 1).fun_add h2
    have h3' : HasDerivAt (fun i => i * Real.cosh i / Real.sinh i - 1 + Real.log (Real.sinh i / i))
        (hp t) t := by
      convert h3 using 1
      dsimp only [hp]
      field_simp [ht.ne', hst.ne']
      have hcs' : Real.cosh t ^ 2 = Real.sinh t ^ 2 + 1 := by linarith [hcs]
      rw [hcs']
      ring
    exact h3'
  have hp_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt hp
        ((Real.sinh t * (Real.sinh t ^ 2 - t ^ 2) + 2 * t ^ 2 * (t * Real.cosh t - Real.sinh t)) /
          (t ^ 2 * Real.sinh t ^ 3)) t := by
    intro t ht
    have hst : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
    have hcs : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    have ha : HasDerivAt (fun x => 2 * Real.cosh x / Real.sinh x)
        (((2 * Real.sinh t) * Real.sinh t - (2 * Real.cosh t) * Real.cosh t) / Real.sinh t ^ 2) t :=
      ((Real.hasDerivAt_cosh t).const_mul 2).fun_div (Real.hasDerivAt_sinh t) hst.ne'
    have hb : HasDerivAt (fun x => x / Real.sinh x ^ 2)
        ((1 * Real.sinh t ^ 2 - t * (2 * Real.sinh t * Real.cosh t)) / (Real.sinh t ^ 2) ^ 2) t := by
      have hsh2 : HasDerivAt (fun x => Real.sinh x ^ 2) (2 * Real.sinh t * Real.cosh t) t := by
        have := (Real.hasDerivAt_sinh t).fun_pow 2
        convert this using 1; ring
      exact (hasDerivAt_id' t).fun_div hsh2 (pow_ne_zero 2 hst.ne')
    have hc : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / t ^ 2)) t := by
      have := (hasDerivAt_const t (1 : ℝ)).fun_div (hasDerivAt_id' t) ht.ne'
      convert this using 1; ring
    have htot := (ha.fun_sub hb).fun_sub hc
    convert htot using 1
    field_simp [ht.ne', hst.ne']
    have hcs' : Real.cosh t ^ 2 = Real.sinh t ^ 2 + 1 := by linarith [hcs]
    rw [hcs']
    ring
  have hp_smono : StrictMonoOn hp (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun t ht => (hp_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ioi] at ht
        rw [(hp_deriv t ht).deriv]
        have ht0 : 0 < t := ht
        have hst : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht0
        have hb := hyperbolic_elementary_bounds ht0
        have hnum1 : 0 < Real.sinh t * (Real.sinh t ^ 2 - t ^ 2) :=
          mul_pos hst (by nlinarith [hb.1, ht0])
        have hnum2 : 0 < 2 * t ^ 2 * (t * Real.cosh t - Real.sinh t) :=
          mul_pos (by positivity) (by linarith [hb.2.1])
        exact div_pos (by linarith) (by positivity))

  let g : ℝ → ℝ := fun t => mobiusOscFn (3 * t) - 3 * mobiusOscFn t
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (3 * (hp (3 * t) - hp t)) t := by
    intro t ht
    have h3t : 3 * t ∈ Ioi (0 : ℝ) := by change 0 < 3 * t; linarith [show 0 < t from ht]
    have h1 : HasDerivAt (fun x => mobiusOscFn (3 * x)) (hp (3 * t) * 3) t := by
      have hlin : HasDerivAt (fun x : ℝ => 3 * x) 3 t := by
        simpa using (hasDerivAt_id' t).const_mul 3
      exact (h_deriv (3 * t) h3t).comp t hlin
    have h2 := (h_deriv t ht).const_mul 3
    have h3 := h1.fun_sub h2
    convert h3 using 1; ring
  have hg_smono : StrictMonoOn g (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ioi] at ht
        rw [(hg_deriv t ht).deriv]
        have hlt := hp_smono ht (by change 0 < 3 * t; linarith [show 0 < t from ht]) (by linarith [show 0 < t from ht])
        linarith)

  have hosc_nn : ∀ t : ℝ, 0 < t → 0 ≤ mobiusOscFn t := fun t ht => by
    have hst : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
    have hb := hyperbolic_elementary_bounds ht
    have h1 : 1 < t * Real.cosh t / Real.sinh t := (one_lt_div hst).mpr hb.2.1
    have h2 : 0 < Real.log (Real.sinh t / t) := Real.log_pos ((one_lt_div ht).mpr hb.1)
    unfold mobiusOscFn; linarith
  have hlim_osc : Tendsto mobiusOscFn (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by
        have hc : Continuous (fun t : ℝ => t ^ 2 / 2) := (continuous_pow 2).div_const 2
        have h0 := hc.tendsto 0
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at h0
        exact h0.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hosc_nn t ht)
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (mobius_osc_le_half_sq ht).2.2)
  have hlim_g : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have h3 : Tendsto (fun t : ℝ => 3 * t) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun t : ℝ => (3 : ℝ) * t) (𝓝 0) (𝓝 0) := by
          simpa only [id_eq, mul_zero] using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (3 : ℝ)
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        change 0 < 3 * t; linarith [show 0 < t from ht]
    have h1 : Tendsto (fun t : ℝ => mobiusOscFn (3 * t)) (𝓝[>] 0) (𝓝 0) := hlim_osc.comp h3
    have h2 : Tendsto (fun t : ℝ => 3 * mobiusOscFn t) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hlim_osc.const_mul 3
    simpa only [g, sub_zero] using h1.sub h2

  have ht0 : 0 < k / 6 := by positivity
  have hle_t0 : 0 ≤ g (k / 6) := by
    refine le_of_tendsto hlim_g ?_
    filter_upwards [Ioo_mem_nhdsGT ht0] with t ht
    exact (hg_smono ht.1 ht0 ht.2).le
  have hlt_k3 : g (k / 6) < g (k / 3) := hg_smono ht0 hk3 (by linarith)
  have hgk3 : g (k / 3) = mobiusOscFn k - 3 * mobiusOscFn (k / 3) := by
    dsimp only [g]; rw [show 3 * (k / 3) = k by ring]
  exact ⟨hquad, by linarith⟩

end MobiusExactOscillation

section LowerBridgeCoarseMarginal

theorem lower_bridge_perturbed_coarse_kp_to_log2
    {Z : ThermalBridge.Table} (H : Tori Z)
    {Vf₁ Vc₁ Γ₁ Vf₂ Vc₂ Γ₂ : Type*}
    [Fintype Vf₁] [DecidableEq Vf₁] [Fintype Vc₁] [DecidableEq Vc₁] [DecidableEq Γ₁]
    [Fintype Vf₂] [DecidableEq Vf₂] [Fintype Vc₂] [DecidableEq Vc₂] [DecidableEq Γ₂]
    {supp₁ : Γ₁ → Finset Vf₁} {U₁ Λ₁ : Finset Γ₁} {w₀₁ w_pert₁ w_full₁ : Γ₁ → ℂ}
    {supp₂ : Γ₂ → Finset Vf₂} {U₂ Λ₂ : Finset Γ₂} {w₀₂ w_pert₂ w_full₂ : Γ₂ → ℂ}
    (proj₁ : Vf₁ → Vc₁) (proj₂ : Vf₂ → Vc₂)
    {c δ μ₀ ε_nl bulk x_max : ℝ} {s t L_wrap : ℕ}
    (hs : 2 ≤ s) (ht : 3 ≤ t)
    (hx_pos : 0 < x_max) (hx_lt : x_max < Real.log 2)
    (hcontract : (2 * (s : ℝ) - 1) ^ 3 * (Real.exp x_max - 1) ^ s ≤ (1 / 2 : ℝ) * x_max)
    (hμ₀ : 0 < μ₀) (hε : 0 ≤ ε_nl)

    (hM₀₁ : KPMargin supp₁ U₁ w₀₁ c (δ + μ₀)) (hΛ₁ : Λ₁ ⊆ U₁)
    (hshift₁ : ∀ γ ∈ U₁, ‖w_pert₁ γ‖ ≤ Real.exp (δ * ((supp₁ γ).card : ℝ)) * ‖w₀₁ γ‖)
    (hfiber₁ : ∀ b : Vc₁, (Finset.univ.filter (fun x : Vf₁ => proj₁ x = b)).card ≤ 16)
    (hscale₁ : ∀ γ ∈ interBlock supp₁ proj₁ Λ₁,
      2 * ((coarseSupp supp₁ proj₁ γ).card : ℝ) ≤ ((supp₁ γ).card : ℝ))
    (hclosed₁ : ∀ γ ∈ U₁, 6 ≤ (supp₁ γ).card)
    (hpert₁ : ∀ γ ∈ U₁, ‖w_full₁ γ‖ ≤ (1 + ε_nl) * ‖w_pert₁ γ‖)
    (hM₀₂ : KPMargin supp₂ U₂ w₀₂ c (δ + μ₀)) (hΛ₂ : Λ₂ ⊆ U₂)
    (hshift₂ : ∀ γ ∈ U₂, ‖w_pert₂ γ‖ ≤ Real.exp (δ * ((supp₂ γ).card : ℝ)) * ‖w₀₂ γ‖)
    (hfiber₂ : ∀ b : Vc₂, (Finset.univ.filter (fun x : Vf₂ => proj₂ x = b)).card ≤ 16)
    (hscale₂ : ∀ γ ∈ interBlock supp₂ proj₂ Λ₂,
      2 * ((coarseSupp supp₂ proj₂ γ).card : ℝ) ≤ ((supp₂ γ).card : ℝ))
    (hclosed₂ : ∀ γ ∈ U₂, 6 ≤ (supp₂ γ).card)
    (hpert₂ : ∀ γ ∈ U₂, ‖w_full₂ γ‖ ≤ (1 + ε_nl) * ‖w_pert₂ γ‖)
    (hthresh : c + Real.log 16 / 3 + Real.log (1 + ε_nl) / 6 ≤ μ₀)
    (hZ₁ : Z (2 * s * t) (2 * s * t) (2 * s * t) t =
      bulk + (kpLog (coarseSupp supp₁ proj₁) (renormActivity supp₁ proj₁ Λ₁ w_full₁)
        (interBlock supp₁ proj₁ Λ₁)).re)
    (hZ₂ : Z (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) =
      2 * bulk + (kpLog (coarseSupp supp₂ proj₂) (renormActivity supp₂ proj₂ Λ₂ w_full₂)
        (interBlock supp₂ proj₂ Λ₂)).re)
    (hmatch : ∃ δ₀ > 0, ∀ ζ : ℂ, ‖ζ‖ < δ₀ →
      (2 : ℂ) * ∑ A ∈ (Finset.univ : Finset Vc₁).powerset.filter (fun A => A.card < L_wrap),
        kpCluster (coarseSupp supp₁ proj₁)
          (scaleW (coarseSupp supp₁ proj₁) (renormActivity supp₁ proj₁ Λ₁ w_full₁) ζ)
          (interBlock supp₁ proj₁ Λ₁) A =
      ∑ A ∈ (Finset.univ : Finset Vc₂).powerset.filter (fun A => A.card < L_wrap),
        kpCluster (coarseSupp supp₂ proj₂)
          (scaleW (coarseSupp supp₂ proj₂) (renormActivity supp₂ proj₂ Λ₂ w_full₂) ζ)
          (interBlock supp₂ proj₂ Λ₂) A)
    (hsmall : (2 * (Fintype.card Vc₁ : ℝ) + (Fintype.card Vc₂ : ℝ)) * c *
        Real.exp (-((μ₀ - Real.log (1 + ε_nl) / 6) * (L_wrap : ℝ))) ≤ x_max) :
    RigidityStep.Test Z (14 * s ^ 2 * t) ∧
    ThermalBridge.pressure Z (3 * (14 * s ^ 2 * t)) ≤ 1 / 2000 := by
  have hM₁ : KPMargin supp₁ U₁ w_pert₁ c μ₀ :=
    (kp_margin_additive_action_shift hμ₀ hM₀₁ hshift₁).1
  have hM₂ : KPMargin supp₂ U₂ w_pert₂ c μ₀ :=
    (kp_margin_additive_action_shift hμ₀ hM₀₂ hshift₂).1
  exact upper_bridge_coarse_kp_fires_log2_rigidity H proj₁ proj₂ hs ht hx_pos hx_lt hcontract
    hε hM₁ hΛ₁ hfiber₁ hscale₁ hclosed₁ hpert₁ hM₂ hΛ₂ hfiber₂ hscale₂ hclosed₂ hpert₂
    hthresh hZ₁ hZ₂ hmatch hsmall

end LowerBridgeCoarseMarginal

section TwoSidedPincerMaster

theorem middle_bridge_two_sided_sandwich :

    (((1045 / 1000 : ℝ) < 2 ∧ (2 : ℝ) < 275 / 100 ∧ (275 / 100 : ℝ) < 385 / 100 ∧
      (385 / 100 : ℝ) - 275 / 100 < 2 * (65 / 100 : ℝ)) ∧
      ((385 / 100 : ℝ) - 40 * (185 / 4000 : ℝ) = 2 ∧
        quarticPullbackDensity (385 / 100) (185 / 4000) 2 = 992 / 100)) ∧

    ((∀ {β c_eff : ℝ}, (385 / 100 : ℝ) ≤ β → (9 / 10 : ℝ) * β ≤ c_eff →
        su2DefI1MB (4 * β) * su2DefI1MB c_eff * su2DefI1MB β / (su2DefI1MB (6 * β)) ^ (3 : ℕ) ≤ 708) ∧
      (∀ {β c_eff : ℝ}, (385 / 100 : ℝ) ≤ β → (9 / 10 : ℝ) * β ≤ c_eff →
        Real.exp (-β * (7 / 4)) *
          (su2DefI1MB (4 * β) * su2DefI1MB c_eff * su2DefI1MB β / (su2DefI1MB (6 * β)) ^ (3 : ℕ)) ≤ 85 / 100 ∧
        Real.exp (-β * 2) *
          (su2DefI1MB (4 * β) * su2DefI1MB c_eff * su2DefI1MB β / (su2DefI1MB (6 * β)) ^ (3 : ℕ)) ≤ 1 / 3)) ∧

    ((∀ {k : ℝ}, 0 < k → ∀ x ∈ Icc (-1 : ℝ) 1,
        -(k ^ 2 / 6) ≤ mobiusResidual 3 (k / 3) x ∧ mobiusResidual 3 (k / 3) x ≤ 0) ∧
      (∀ {k : ℝ}, 0 < k → 3 * mobiusOscFn (k / 3) < mobiusOscFn k)) ∧

    (((39 / 100 : ℝ) < Real.exp (33 / 100 : ℝ) - 1 ∧
      (267 / 100 : ℝ) * (146 / 1000 : ℝ) < Real.exp (33 / 100 : ℝ) - 1) ∧
      ((66 : ℝ) * 19 < (6 : ℝ) * 21 * 10)) ∧

    ((∀ (U : SU2) (θ : ℝ),
        4 * s3Lap (fun V => 1 - SU2.normTrace V) U = 12 * SU2.normTrace U ∧
        4 * deriv (deriv (fun x => 1 - Real.cos x)) θ = 4 * Real.cos θ) ∧
      (∀ (U : SU2) (θ : ℝ),
        4 * s3Lap (fun V => (1 - SU2.normTrace V) ^ 2) U =
          40 * (1 - SU2.normTrace U) - 32 * (1 - SU2.normTrace U) ^ 2 ∧
        4 * deriv (deriv (fun x => (1 - Real.cos x) ^ 2)) θ =
          24 * (1 - Real.cos θ) - 16 * (1 - Real.cos θ) ^ 2) ∧
      (∀ β : ℝ, 0 < β → (1 / 6 : ℝ) * Real.log (1 + 6 * β) < (1 / 2 : ℝ) * Real.log (1 + 2 * β)) ∧
      (∀ {β E_W E_r γ : ℝ}, 0 < β → 4 ≤ E_W → 0 ≤ E_r → 0 < γ →
        ¬ ((Real.sqrt E_W + Real.sqrt (E_r / γ)) ^ 2 ≤
            4 - (44 * Real.log 2 / (3 * Real.pi ^ 2)) / β))) := by
  refine ⟨⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
      quartic_flow_385_to_200_cert.1, quartic_flow_385_to_200_cert.2.1⟩,
    ⟨zero_blowup_3link_peierls_cert.1, zero_blowup_3link_peierls_cert.2.1⟩,
    ⟨fun {k} hk x hx => by
        have h := mobiusResidual_exact_global_bounds (c := 3) (s := k / 3) (by norm_num) (by positivity)
        have hlo : -(k ^ 2 / 6) = -(3 * (k / 3) ^ 2 / 2) := by ring
        rw [hlo]
        exact ⟨h.2.2.2 x hx, (h.2.2.1 x hx).2⟩,
      fun {k} hk => (mobius_osc_strict_u1_separation hk).2⟩,
    ⟨⟨perturbed_ir_basin_headroom_cert.2.1, perturbed_ir_basin_headroom_cert.2.2⟩, by norm_num⟩,
    ⟨upper_bridge_u1_separation.1, upper_bridge_u1_separation.2.1,
      upper_bridge_u1_separation.2.2.1,
      fun hβ hEW hEr hγ => (upper_bridge_u1_separation.2.2.2.2 hβ hEW hEr hγ).2⟩⟩

end TwoSidedPincerMaster

end YMMassGap.MiddleBridge
