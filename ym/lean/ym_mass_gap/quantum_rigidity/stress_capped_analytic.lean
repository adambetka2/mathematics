module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Analytic estimates for the capped inverse Wilson test

Formalizes the paper calculations in `docs/ym/wightman/stress-capped.md` (§§1–7),
complementing the scalar module `stress_capped.lean`:

* §1: Zero conditional mean of the capped test `H = T_φ R_* / R_* - φ(X)`
  (`capped_test_zero_mean`).
* §2: Exact radial Laplacian of the $B^4$ barrier `b(r) = 1 - exp(-β(1 - r²))`
  and uniform comparison lower bound `(β² - Δ)(b W) / W ≥ β² / 8` for all
  `r ∈ [0, 1]` and `β ≥ 2` (`barrier_radial_laplacian`, `barrier_uniform_lower`).
* §3: Exponentially accurate centering residual bound in `L^a` (`capped_centering_moment`).
* §4: Exact score pairing identity (7) `⟨(H - r)(U₁ - U₂)ᵀ⟩ = A + ⟨D_X r + r(U - U₁)ᵀ⟩`
  (`exact_score_pairing`) and conflict-colored diagonal covariance domination
  (`colored_covariance_bound`).
* §5: Singular-value truncation dimension bound (`singular_subspace_codim`),
  Loewner inverse-covariance bound `(Q I Q)⁻¹ ⪯ G_Y` (`inverse_covariance_loewner`),
  and regularized inverse-moment trace bound (1) (`regularized_trace_bound`).
* §6: Prescribed-support simultaneous lower bound probability (10)
  (`simultaneous_prescribed_support`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology Real Set Finset

namespace YMMassGap.StressCappedAnalytic

/-! ## §1. Exact zero-mean identity for the capped weight -/

/-- Exact centering identity in §1 of `docs/ym/wightman/stress-capped.md`:
if `∫ K(y) (T_φ R_*)(y) dy = φ_X · ∫ K(y) R_*(y) dy` and `R_*(y) > 0`,
then `H(y) = (T_φ R_*)(y) / R_*(y) - φ_X` satisfies `∫ K(y) R_*(y) H(y) dy = 0`. -/
theorem capped_test_zero_mean {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {K R_star TR : Y → ℝ} {φ_X : ℝ}
    (hR_pos : ∀ y, 0 < R_star y)
    (hKTR_int : Integrable (fun y => K y * TR y) ν)
    (hKR_int : Integrable (fun y => K y * R_star y) ν)
    (hop : ∫ y, K y * TR y ∂ν = φ_X * ∫ y, K y * R_star y ∂ν) :
    ∫ y, K y * R_star y * (TR y / R_star y - φ_X) ∂ν = 0 := by
  have hpt : ∀ y, K y * R_star y * (TR y / R_star y - φ_X) =
      K y * TR y - φ_X * (K y * R_star y) := fun y => by
    have h0 := (hR_pos y).ne'
    field_simp [h0]
  simp_rw [hpt]
  rw [integral_sub hKTR_int (hKR_int.const_mul φ_X), integral_const_mul, hop, sub_self]

/-! ## §2. Radial barrier comparison in the unit 4-ball -/

/-- Exact radial derivative and 4D polar Laplacian of the barrier
`b(r) = 1 - exp(-β (1 - r²))` (`docs/ym/wightman/stress-capped.md` §2):
1. `b'(r) = -2 β r e(r)` where `e(r) = exp(-β (1 - r²))`;
2. `b''(r) = -(2 β + 4 β² r²) e(r)`;
3. `-Δ₄ b(r) = -(b''(r) + (3 / r) b'(r)) = (8 β + 4 β² r²) e(r)`. -/
theorem barrier_radial_laplacian (β r : ℝ) :
    let e : ℝ → ℝ := fun x => exp (-β * (1 - x ^ 2))
    let b : ℝ → ℝ := fun x => 1 - e x
    HasDerivAt b (-2 * β * r * e r) r ∧
    HasDerivAt (fun x => -2 * β * x * e x) (-(2 * β + 4 * β ^ 2 * r ^ 2) * e r) r ∧
    (r ≠ 0 → -((-(2 * β + 4 * β ^ 2 * r ^ 2) * e r) + (3 / r) * (-2 * β * r * e r)) =
      (8 * β + 4 * β ^ 2 * r ^ 2) * e r) := by
  intro e b
  have he_deriv : ∀ x : ℝ, HasDerivAt e (2 * β * x * e x) x := fun x => by
    have harg : HasDerivAt (fun t : ℝ => -β * (1 - t ^ 2)) (2 * β * x) x := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * x)) x := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
          have := (hasDerivAt_id x).mul (hasDerivAt_id x)
          have hrew : (fun t : ℝ => t ^ 2) = fun t => t * t := by ext t; ring
          rw [hrew]
          exact this.congr_deriv (by simp only [id_eq]; ring)
        exact hsq.const_sub 1
      exact (h1.const_mul (-β)).congr_deriv (by ring)
    exact (harg.exp).congr_deriv (by dsimp [e]; ring)
  have hb_deriv : HasDerivAt b (-2 * β * r * e r) r :=
    ((he_deriv r).const_sub 1).congr_deriv (by ring)
  have hb2_deriv : HasDerivAt (fun x => -2 * β * x * e x)
      (-(2 * β + 4 * β ^ 2 * r ^ 2) * e r) r := by
    have hlin : HasDerivAt (fun x : ℝ => -2 * β * x) (-2 * β) r := by
      simpa using (hasDerivAt_id r).const_mul (-2 * β)
    exact (hlin.mul (he_deriv r)).congr_deriv (by ring)
  refine ⟨hb_deriv, hb2_deriv, fun hr => ?_⟩
  field_simp [hr]
  ring

/-- Uniform barrier lower bound in §2 of `docs/ym/wightman/stress-capped.md`:
for `β ≥ 2` and `r ∈ [0, 1]`, with `e = exp(-β (1 - r²))` and `b = 1 - e`,
`b * (β² / 2) + e * (8 β + 4 β² r² - β² r / 2) ≥ β² / 8`. -/
theorem barrier_uniform_lower {β r : ℝ} (hβ : 2 ≤ β) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let e := exp (-β * (1 - r ^ 2))
    let b := 1 - e
    β ^ 2 / 8 ≤ b * (β ^ 2 / 2) + e * (8 * β + 4 * β ^ 2 * r ^ 2 - β ^ 2 * r / 2) := by
  intro e b
  have he_pos : 0 < e := exp_pos _
  have he_le1 : e ≤ 1 := by
    dsimp [e]
    have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hb_nn : 0 ≤ b := by dsimp [b]; linarith
  by_cases hr_big : 1 / 4 ≤ r
  · -- For `r ≥ 1/4`: `4 β² r² - β² r / 2 = β² r (4 r - 1/2) ≥ β² / 8`
    have hextra : β ^ 2 / 8 ≤ 8 * β + 4 * β ^ 2 * r ^ 2 - β ^ 2 * r / 2 := by
      have hquad : 0 ≤ r * (4 * r - 1 / 2) - 1 / 8 := by nlinarith
      nlinarith [sq_nonneg β]
    have hstep1 : e * (β ^ 2 / 8) ≤ e * (8 * β + 4 * β ^ 2 * r ^ 2 - β ^ 2 * r / 2) :=
      mul_le_mul_of_nonneg_left hextra he_pos.le
    dsimp [b] at *
    nlinarith [sq_nonneg β]
  · -- For `0 ≤ r < 1/4`: `1 - r² ≥ 15/16`, `β (1 - r²) ≥ 15/8`, so `e ≤ 1/4`, `b ≥ 3/4`.
    push Not at hr_big
    have h1r2 : 15 / 16 ≤ 1 - r ^ 2 := by nlinarith
    have harg : 15 / 8 ≤ β * (1 - r ^ 2) := by nlinarith
    have hexp_ge4 : 4 ≤ exp (β * (1 - r ^ 2)) := by
      have h1 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ β * (1 - r ^ 2)) 3
      have h2 : ∑ i ∈ Finset.range 3, (β * (1 - r ^ 2)) ^ i / (i.factorial : ℝ) =
          1 + β * (1 - r ^ 2) + (β * (1 - r ^ 2)) ^ 2 / 2 := by
        simp [Finset.sum_range_succ, Nat.factorial]
      rw [h2] at h1
      nlinarith
    have he_le_q : e ≤ 1 / 4 := by
      dsimp [e]
      rw [show -β * (1 - r ^ 2) = -(β * (1 - r ^ 2)) by ring, Real.exp_neg]
      rw [inv_le_comm₀ (exp_pos _) (by norm_num)]
      linarith
    have hb_ge : 3 / 4 ≤ b := by dsimp [b]; linarith
    have hterm_e : -(β ^ 2 / 8) ≤ 8 * β + 4 * β ^ 2 * r ^ 2 - β ^ 2 * r / 2 := by
      nlinarith [sq_nonneg β, sq_nonneg r]
    have he_bd : -(e * (β ^ 2 / 8)) ≤ e * (8 * β + 4 * β ^ 2 * r ^ 2 - β ^ 2 * r / 2) := by
      have := mul_le_mul_of_nonneg_left hterm_e he_pos.le
      linarith
    nlinarith [sq_nonneg β]

/-! ## §3. Exponentially accurate centering residual bound -/

/-- `L^a` residual estimate in §3 of `docs/ym/wightman/stress-capped.md`:
if `0 ≤ |r_B| ≤ C` everywhere, `|r_B| ≤ C e^{-δ β} / M` on a measurable event `G`
where `M ≥ c e^{-δ β / 2}`, and `μ Gᶜ ≤ C₀ e^{-c₁ β}`, then for any `a ≥ 1`:
`∫ |r_B|^a dμ ≤ C^a ((c⁻¹ e^{-δ β / 2})^a + C₀ e^{-c₁ β})`. -/
theorem capped_centering_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {rB M : Ω → ℝ} {G : Set Ω} {C c δ β C₀ c₁ a : ℝ}
    (hG : MeasurableSet G) (hC : 0 ≤ C) (hc : 0 < c) (ha : 1 ≤ a)
    (hbd_all : ∀ ω, |rB ω| ≤ C)
    (hbd_G : ∀ ω ∈ G, |rB ω| ≤ C * exp (-δ * β) / M ω ∧ c * exp (-δ * β / 2) ≤ M ω)
    (hfail : (μ Gᶜ).toReal ≤ C₀ * exp (-c₁ * β))
    (hint : Integrable (fun ω => |rB ω| ^ a) μ) :
    ∫ ω, |rB ω| ^ a ∂μ ≤
      C ^ a * ((c⁻¹ * exp (-δ * β / 2)) ^ a + C₀ * exp (-c₁ * β)) := by
  have ha0 : 0 ≤ a := by linarith
  have hG_pt : ∀ ω ∈ G, |rB ω| ^ a ≤ C ^ a * (c⁻¹ * exp (-δ * β / 2)) ^ a := fun ω hω => by
    obtain ⟨h1, h2⟩ := hbd_G ω hω
    have hMpos : 0 < M ω := lt_of_lt_of_le (by positivity) h2
    have hle : |rB ω| ≤ C * (c⁻¹ * exp (-δ * β / 2)) := by
      calc |rB ω| ≤ C * exp (-δ * β) / M ω := h1
        _ ≤ C * exp (-δ * β) / (c * exp (-δ * β / 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h2
        _ = C * (c⁻¹ * exp (-δ * β / 2)) := by
            have hexp : exp (-δ * β) = exp (-δ * β / 2) * exp (-δ * β / 2) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp]
            field_simp [hc.ne', (exp_pos (-δ * β / 2)).ne']
    calc |rB ω| ^ a ≤ (C * (c⁻¹ * exp (-δ * β / 2))) ^ a :=
          Real.rpow_le_rpow (abs_nonneg _) hle ha0
      _ = C ^ a * (c⁻¹ * exp (-δ * β / 2)) ^ a := Real.mul_rpow hC (by positivity)
  have hGc_pt : ∀ ω ∈ Gᶜ, |rB ω| ^ a ≤ C ^ a := fun ω _ =>
    Real.rpow_le_rpow (abs_nonneg _) (hbd_all ω) ha0
  have hsplit : ∫ ω, |rB ω| ^ a ∂μ =
      (∫ ω in G, |rB ω| ^ a ∂μ) + ∫ ω in Gᶜ, |rB ω| ^ a ∂μ :=
    (integral_add_compl hG hint).symm
  rw [hsplit]
  have hI1 : ∫ ω in G, |rB ω| ^ a ∂μ ≤ C ^ a * (c⁻¹ * exp (-δ * β / 2)) ^ a := by
    have hle := setIntegral_mono_on hint.integrableOn integrableOn_const hG hG_pt
    rw [setIntegral_const, smul_eq_mul] at hle
    have hμG : μ.real G ≤ 1 := by
      rw [Measure.real_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ) (s := G))
    exact hle.trans (mul_le_of_le_one_left (by positivity) hμG)
  have hI2 : ∫ ω in Gᶜ, |rB ω| ^ a ∂μ ≤ C ^ a * (C₀ * exp (-c₁ * β)) := by
    have hle := setIntegral_mono_on hint.integrableOn
      integrableOn_const hG.compl hGc_pt
    rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hle
    calc ∫ ω in Gᶜ, |rB ω| ^ a ∂μ
        ≤ (μ Gᶜ).toReal * C ^ a := hle
      _ ≤ (C₀ * exp (-c₁ * β)) * C ^ a := mul_le_mul_of_nonneg_right hfail (rpow_nonneg hC _)
      _ = C ^ a * (C₀ * exp (-c₁ * β)) := mul_comm _ _
  linarith

/-! ## §4. Exact score pairing (Equation (7)) and colored covariance domination -/

/-- Exact score pairing identity (Equation (7) of `docs/ym/wightman/stress-capped.md`):
given matrix expectations `HU₁ = HU = A + D_X μ + μ uᵀ`, `D_X μ + μ uᵀ = DXr + rU`,
and `HU₂ - rU₂ = 0`, we obtain `(H - r)(U₁ - U₂)ᵀ = A + (DXr + r(U - U₁)ᵀ)`. -/
theorem exact_score_pairing {m n : ℕ}
    {HU₁ HU₂ rU₁ rU₂ HU rU A DXμ μuT DXr : Matrix (Fin m) (Fin n) ℝ}
    (horth₂ : HU₂ - rU₂ = 0)
    (hbridge : HU₁ = HU)
    (hdiffH : HU = A + DXμ + μuT)
    (hdiffR : DXμ + μuT = DXr + rU) :
    (HU₁ - rU₁) - (HU₂ - rU₂) = A + (DXr + (rU - rU₁)) := by
  rw [horth₂, sub_zero, hbridge, hdiffH, add_assoc, hdiffR]
  abel

/-- Conflict-colored covariance domination (§4 of `docs/ym/wightman/stress-capped.md`):
if a finite family `X : ι → H` in a real inner product space is partitioned into `C`
color classes (`color : ι → Fin C`) such that distinct elements of the same color are
orthogonal (`color i = color j → i ≠ j → ⟨X i, X j⟩ = 0`), then for any coefficients `v`,
`‖∑ i ∈ s, v i • X i‖² ≤ C * ∑ i ∈ s, (v i)² * ‖X i‖²`. -/
theorem colored_covariance_bound {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : ℕ} (s : Finset ι) (color : ι → Fin C) (X : ι → H) (v : ι → ℝ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, color i = color j → i ≠ j → inner ℝ (X i) (X j) = 0) :
    ‖∑ i ∈ s, v i • X i‖ ^ 2 ≤ (C : ℝ) * ∑ i ∈ s, (v i) ^ 2 * ‖X i‖ ^ 2 := by
  -- Split `∑_{i ∈ s}` by color `q : Fin C`
  let Y : Fin C → H := fun q => ∑ i ∈ s.filter (fun i => color i = q), v i • X i
  have hdecomp : ∑ i ∈ s, v i • X i = ∑ q : Fin C, Y q := by
    exact (Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.univ)
      (g := color) (f := fun i => v i • X i) (fun _ _ => Finset.mem_univ _)).symm
  rw [hdecomp]
  -- Within each color `q`, `‖Y q‖² = ∑_{i in color q} (v i)² ‖X i‖²`
  have hcolor_sq : ∀ q : Fin C,
      ‖Y q‖ ^ 2 = ∑ i ∈ s.filter (fun i => color i = q), (v i) ^ 2 * ‖X i‖ ^ 2 := fun q => by
    dsimp only [Y]
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum]
    have hfi := Finset.mem_filter.mp hi
    rw [Finset.sum_eq_single i (fun j hj hji => ?_) (fun hni => absurd hi hni)]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
    · have hfj := Finset.mem_filter.mp hj
      rw [real_inner_smul_left, real_inner_smul_right,
        horth i hfi.1 j hfj.1 (hfi.2.trans hfj.2.symm) hji.symm, mul_zero, mul_zero]
  -- Cauchy–Schwarz across `C` colors: `‖∑ q, Y q‖² ≤ C * ∑ q, ‖Y q‖²`
  have htri : ‖∑ q : Fin C, Y q‖ ≤ ∑ q : Fin C, ‖Y q‖ := norm_sum_le Finset.univ Y
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin C))
    (fun _ => (1 : ℝ)) (fun q => ‖Y q‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hsum_all : ∑ q : Fin C, ‖Y q‖ ^ 2 = ∑ i ∈ s, (v i) ^ 2 * ‖X i‖ ^ 2 := by
    simp_rw [hcolor_sq]
    exact Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.univ)
      (g := color) (f := fun i => (v i) ^ 2 * ‖X i‖ ^ 2) (fun _ _ => Finset.mem_univ _)
  calc ‖∑ q : Fin C, Y q‖ ^ 2
      ≤ (∑ q : Fin C, ‖Y q‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (C : ℝ) * ∑ q : Fin C, ‖Y q‖ ^ 2 := hcs
    _ = (C : ℝ) * ∑ i ∈ s, (v i) ^ 2 * ‖X i‖ ^ 2 := by rw [hsum_all]

/-! ## §5–§6. Singular subspace codimension, inverse covariance, and regularized trace (Equations (1), (10)) -/

/-- Singular-value truncation dimension bound (§5 of `docs/ym/wightman/stress-capped.md`):
the number of nonnegative singular values exceeding `1 / 2` is at most twice their sum. -/
theorem singular_subspace_codim {ι : Type*} (s : Finset ι) {σ : ι → ℝ}
    (hnn : ∀ i ∈ s, 0 ≤ σ i) :
    ((s.filter (fun i => 1 / 2 < σ i)).card : ℝ) ≤ 2 * ∑ i ∈ s, σ i := by
  have h1 : ∑ _i ∈ s.filter (fun i => 1 / 2 < σ i), (1 / 2 : ℝ) ≤
      ∑ i ∈ s.filter (fun i => 1 / 2 < σ i), σ i :=
    Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
  have h2 : ∑ i ∈ s.filter (fun i => 1 / 2 < σ i), σ i ≤ ∑ i ∈ s, σ i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ => hnn i hi
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  linarith

/-- Loewner inverse-covariance bound (`(Q I Q)⁻¹ ⪯ G_Y`) in §5 of
`docs/ym/wightman/stress-capped.md`:
if random real variables `y = vᵀ Y` and `s = wᵀ S` satisfy `⟨y, s⟩ = q` where
`q = vᵀ w = wᵀ I_Q w > 0` (i.e. `w = I_Q⁻¹ v`), then Cauchy–Schwarz `q² ≤ ‖y‖² · ‖s‖²`
with `‖s‖² = q` yields `q ≤ ‖y‖² = vᵀ G_Y v`. -/
theorem inverse_covariance_loewner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {y s : H} {q : ℝ} (hq : 0 < q)
    (hpair : inner ℝ y s = q) (hs_norm : ‖s‖ ^ 2 = q) :
    q ≤ ‖y‖ ^ 2 := by
  have hcs : |inner ℝ y s| ≤ ‖y‖ * ‖s‖ := abs_real_inner_le_norm y s
  have hsq : q ^ 2 ≤ ‖y‖ ^ 2 * ‖s‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs, hpair, mul_pow] at h1
    exact h1
  rw [hs_norm] at hsq
  nlinarith

/-- Regularized trace bound (Equation (1) of `docs/ym/wightman/stress-capped.md`):
splitting eigenvalues into the retained subspace `Q` (with `∑_{k ∈ Q} λ_k⁻ᵖ ≤ 4^p C_p n`)
and the missing subspace of size `m_miss` (each eigenvalue `≥ 0` contributing at most
`(e^{-c β})⁻ᵖ = e^{c p β}`), if `m_miss ≤ 2 C_E n e^{-c₀ β}` and `0 < c ≤ c₀ / p` (`p ≥ 1`, `β ≥ 0`),
then the regularized trace is at most `(4^p C_p + 2 C_E) n`. -/
theorem regularized_trace_bound {ι : Type*} (Q M : Finset ι) {lam : ι → ℝ}
    {p : ℕ} {c c₀ β C_p C_E n : ℝ}
    (_hp : 1 ≤ p) (hβ : 0 ≤ β) (hCE : 0 ≤ C_E) (hn : 0 ≤ n)
    (hc : c * (p : ℝ) ≤ c₀)
    (hQ_pos : ∀ i ∈ Q, 0 < lam i)
    (hM_nn : ∀ i ∈ M, 0 ≤ lam i)
    (hQ_bd : ∑ i ∈ Q, (lam i)⁻¹ ^ p ≤ (4 : ℝ) ^ p * C_p * n)
    (hM_card : (M.card : ℝ) ≤ 2 * C_E * n * exp (-c₀ * β)) :
    (∑ i ∈ Q, (lam i + exp (-c * β))⁻¹ ^ p) + (∑ i ∈ M, (lam i + exp (-c * β))⁻¹ ^ p) ≤
      ((4 : ℝ) ^ p * C_p + 2 * C_E) * n := by
  have hQ_le : ∑ i ∈ Q, (lam i + exp (-c * β))⁻¹ ^ p ≤ (4 : ℝ) ^ p * C_p * n := by
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) hQ_bd
    have hinv : (lam i + exp (-c * β))⁻¹ ≤ (lam i)⁻¹ :=
      inv_anti₀ (hQ_pos i hi) (by linarith [exp_pos (-c * β)])
    exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [hQ_pos i hi, exp_pos (-c * β)])) hinv p
  have hM_le : ∑ i ∈ M, (lam i + exp (-c * β))⁻¹ ^ p ≤ 2 * C_E * n := by
    have hterm : ∀ i ∈ M, (lam i + exp (-c * β))⁻¹ ^ p ≤ exp (c * (p : ℝ) * β) := fun i hi => by
      have hinv : (lam i + exp (-c * β))⁻¹ ≤ (exp (-c * β))⁻¹ :=
        inv_anti₀ (exp_pos _) (by linarith [hM_nn i hi])
      have hpow := pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [hM_nn i hi, exp_pos (-c * β)])) hinv p
      refine hpow.trans_eq ?_
      rw [← Real.exp_neg, show -(-c * β) = c * β by ring, ← Real.exp_natCast_mul]
      congr 1; ring
    calc ∑ i ∈ M, (lam i + exp (-c * β))⁻¹ ^ p
        ≤ ∑ _i ∈ M, exp (c * (p : ℝ) * β) := Finset.sum_le_sum hterm
      _ = (M.card : ℝ) * exp (c * (p : ℝ) * β) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * C_E * n * exp (-c₀ * β)) * exp (c * (p : ℝ) * β) :=
            mul_le_mul_of_nonneg_right hM_card (exp_pos _).le
      _ = 2 * C_E * n * exp ((c * (p : ℝ) - c₀) * β) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 2 * C_E * n * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.exp_zero]
            exact exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hβ)
      _ = 2 * C_E * n := mul_one _
  linarith

/-- Prescribed-support simultaneous lower bound probability (Equation (10) of
`docs/ym/wightman/stress-capped.md`):
if a nonnegative random integer count `N(ω) ≥ 0` satisfies `1 ≤ N(ω)` on a bad event `B`
(e.g. `λ_min(ω) ≤ t`) and `∫ N dμ ≤ C * l * (t + exp(-c β))^p`, then
`μ.real B ≤ C * l * (t + exp(-c β))^p`. -/
theorem simultaneous_prescribed_support {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : Ω → ℝ} {B : Set Ω} {C l t c β : ℝ} {p : ℕ}
    (hB : MeasurableSet B)
    (hN_nn : ∀ ω, 0 ≤ N ω)
    (hB_ge1 : ∀ ω ∈ B, 1 ≤ N ω)
    (hN_int : Integrable N μ)
    (hN_bd : ∫ ω, N ω ∂μ ≤ C * l * (t + exp (-c * β)) ^ p) :
    μ.real B ≤ C * l * (t + exp (-c * β)) ^ p := by
  have h1 : μ.real B ≤ ∫ ω in B, N ω ∂μ := by
    have h := setIntegral_mono_on integrableOn_const
      hN_int.integrableOn hB hB_ge1
    simpa [setIntegral_const] using h
  have h2 : ∫ ω in B, N ω ∂μ ≤ ∫ ω, N ω ∂μ :=
    setIntegral_le_integral hN_int (Eventually.of_forall hN_nn)
  exact (h1.trans h2).trans hN_bd

end YMMassGap.StressCappedAnalytic
