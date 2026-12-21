module

public import ym_mass_gap.scale_anomaly.post_squaring_torus_bridge
public import ym_mass_gap.multiscale_polymer.kotecky_preiss
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Perturbed IR Basin Action-Shift Absorption and KPMargin to Sharp log 2 Torus Purity Bridge

Closes two gaps connecting Kotecky-Preiss polymer expansions to the perturbed-action RG
landing basin and the 4D reflection-positive `Tori` spectral-gap bootstrap:

1. **Additive Pointwise Action-Shift Absorption and Non-Local Headroom
   (`kp_margin_additive_action_shift`, `perturbed_ir_basin_headroom_cert`)**:
   Proves that if a bare polymer system satisfies `KPMargin supp U w0 c (delta + a_rem)`
   (`0 <= delta`, `0 < a_rem`), then any pointwise plaquette-action perturbation obeying
   `||w_pert gamma|| <= exp (delta * |supp gamma|) * ||w0 gamma||` preserves `KPMargin` at
   residual margin `a_rem > 0`, and any further non-local perturbation with
   `||w_full gamma|| <= (1 + eps_nl) * ||w_pert gamma||` preserves `KPCond` whenever
   `eps_nl <= exp a_rem - 1`. Certifies exact rational headroom for our 2-step APE2
   perturbed IR basin (`a_KP = 35/100`, `delta = 2/100`, `a_rem = 33/100`,
   `exp(33/100) - 1 > 39/100 > (267/100) * (146/1000)`).

2. **KPMargin to Sharp `log 2` 4D `Tori` Purity-Bootstrap Bridge
   (`kp_margin_fires_tori_log2_bootstrap`, `kp_margin_explicit_box_scale`)**:
   Connects `YMMassGap.MultiscalePolymer.kp_defect_exp_decay` directly into
   `YMMassGap.ScaleAnomaly.PostSquaringTorus.tori_universal_log2_threshold`:
   for any 4D reflection-positive `Tori Z` whose log-partition functions on `(2*s*t)^3 x t`
   and `(2*s*t)^3 x (2*t)` decompose into a volume-linear bulk term plus `KPMargin` cluster
   logarithms whose sub-wrapping Mobius clusters match 2-to-1 up to size `L_wrap`, clearing
   `(2 * |V1| + |V2|) * c * exp(-(mu * L_wrap)) <= x_max < log 2` certifies a uniform
   all-volume transfer-matrix spectral gap `(H.r n n n i)^t <= (1/2)^(1/s) < 1` and
   exponential symmetric-torus decay for every `n >= 2 * s * t`, together with an explicit
   closed-form box scale `t_*` at which any `KPMargin` polymer gas with `mu > 0` clears `x_max`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped Classical BigOperators
open Real Finset Gromov.Quantum.Thermal YMMassGap.ClayTrack YMMassGap.MultiscalePolymer
open YMMassGap.ScaleAnomaly.PostSquaringTorus

namespace YMMassGap.ScaleAnomaly

/-! ## 1. Additive Pointwise Action-Shift Absorption and Perturbed IR Basin Headroom -/

section PerturbedIRBasinShift

/-- **Additive Pointwise Action-Shift Absorption (`kp_margin_additive_action_shift`)**:
If a reference polymer system `w₀` satisfies `KPMargin supp U w₀ c (δ + a_rem)` (`0 ≤ δ`,
`0 < a_rem`), and a perturbed action shifts each polymer activity by at most `δ` per site
(`‖w_pert γ‖ ≤ exp (δ * |supp γ|) * ‖w₀ γ‖`), then:
1. `w_pert` satisfies `KPMargin supp U w_pert c a_rem`;
2. Any further multiplicative non-local perturbation obeying `‖w_full γ‖ ≤ (1 + ε_nl) * ‖w_pert γ‖`
   with `0 ≤ ε_nl` and `1 + ε_nl ≤ exp a_rem` preserves `KPCond supp U w_full (fun _ => c)`
   (yielding zero-freeness `Z(Λ) ≠ 0` and volume-linear `kpLog` bounds for all `Λ ⊆ U`). -/
theorem kp_margin_additive_action_shift
    {V Γ : Type*} [DecidableEq V] [DecidableEq Γ]
    {supp : Γ → Finset V} {U : Finset Γ} {w₀ w_pert : Γ → ℂ} {c δ a_rem : ℝ}
    (ha : 0 < a_rem)
    (hM : KPMargin supp U w₀ c (δ + a_rem))
    (hshift : ∀ γ ∈ U, ‖w_pert γ‖ ≤ Real.exp (δ * ((supp γ).card : ℝ)) * ‖w₀ γ‖) :
    KPMargin supp U w_pert c a_rem ∧
    (∀ (w_full : Γ → ℂ) (ε_nl : ℝ), 0 ≤ ε_nl → 1 + ε_nl ≤ Real.exp a_rem →
      (∀ γ ∈ U, ‖w_full γ‖ ≤ (1 + ε_nl) * ‖w_pert γ‖) →
      KPCond supp U w_full (fun _ => c) ∧
      ∀ Λ ⊆ U, polymerZ (overlap supp) w_full Λ ≠ 0) := by
  have hM_pert : KPMargin supp U w_pert c a_rem := by
    refine ⟨hM.1, ha, hM.2.2.mono_weight fun γ hγU => ?_⟩
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp_eq :
        Real.exp (a_rem * ((supp γ).card : ℝ)) * Real.exp (δ * ((supp γ).card : ℝ)) =
        Real.exp ((δ + a_rem) * ((supp γ).card : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (a_rem * ((supp γ).card : ℝ)) * ‖w_pert γ‖
        ≤ Real.exp (a_rem * ((supp γ).card : ℝ)) *
            (Real.exp (δ * ((supp γ).card : ℝ)) * ‖w₀ γ‖) :=
          mul_le_mul_of_nonneg_left (hshift γ hγU) (Real.exp_pos _).le
      _ = (Real.exp (a_rem * ((supp γ).card : ℝ)) * Real.exp (δ * ((supp γ).card : ℝ))) * ‖w₀ γ‖ := by
          ring
      _ = Real.exp ((δ + a_rem) * ((supp γ).card : ℝ)) * ‖w₀ γ‖ := by rw [hexp_eq]
  refine ⟨hM_pert, fun w_full ε_nl hε hle hpert => ?_⟩
  have hKP_full : KPCond supp U w_full (fun _ => c) := by
    refine hM_pert.2.2.mono_weight fun γ hγU => ?_
    have hne : (supp γ).Nonempty := hM_pert.2.2.1 γ hγU
    have hcard_ge1 : (1 : ℝ) ≤ ((supp γ).card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr hne
    have hexp_ge : 1 + ε_nl ≤ Real.exp (a_rem * ((supp γ).card : ℝ)) := by
      have ha_le : a_rem ≤ a_rem * ((supp γ).card : ℝ) := by nlinarith
      exact hle.trans (Real.exp_le_exp.mpr ha_le)
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖w_full γ‖ ≤ (1 + ε_nl) * ‖w_pert γ‖ := hpert γ hγU
      _ ≤ Real.exp (a_rem * ((supp γ).card : ℝ)) * ‖w_pert γ‖ :=
          mul_le_mul_of_nonneg_right hexp_ge (norm_nonneg _)
  exact ⟨hKP_full, fun Λ hΛ => kp_ne_zero hKP_full hΛ⟩

/-- **Exact Rational Certification of the 2-Step APE2 Perturbed IR Basin Headroom
(`perturbed_ir_basin_headroom_cert`)**:
Certifies the numerical headroom of the `L = 4` perturbed IR basin at `(β_F = 0.6712, β_A = -0.0167)`:
with `a_KP = 35/100`, pointwise plaquette shift `δ = 2/100` (bounding `0.0179`), and residual
margin `a_rem = 33/100`, the non-local polymer radius `exp (33/100) - 1` strictly exceeds `39/100`
and exceeds `2.67` times the measured non-local coupling norm `146/1000`. -/
theorem perturbed_ir_basin_headroom_cert :
    (35 / 100 : ℝ) = 2 / 100 + 33 / 100 ∧
    (39 / 100 : ℝ) < Real.exp (33 / 100 : ℝ) - 1 ∧
    (267 / 100 : ℝ) * (146 / 1000 : ℝ) < Real.exp (33 / 100 : ℝ) - 1 := by
  have hx_nn : (0 : ℝ) ≤ 33 / 100 := by norm_num
  -- Use `∑_{n < 4} x^n / n! ≤ exp x` (`Real.sum_le_exp_of_nonneg`)
  have hsum := Real.sum_le_exp_of_nonneg hx_nn 4
  have heval : ∑ n ∈ Finset.range 4, (33 / 100 : ℝ) ^ n / (n.factorial : ℝ) =
      1 + 33 / 100 + (33 / 100) ^ 2 / 2 + (33 / 100) ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [heval] at hsum
  refine ⟨by norm_num, ?_, ?_⟩
  · norm_num at hsum ⊢; linarith
  · norm_num at hsum ⊢; linarith

end PerturbedIRBasinShift

/-! ## 2. KPMargin to Sharp log 2 4D Tori Purity-Bootstrap Bridge -/

section KPToTorusBootstrap

/-- **End-to-End `KPMargin` to Sharp `log 2` 4D `Tori` Purity-Bootstrap Bridge
(`kp_margin_fires_tori_log2_bootstrap`)**:
Connects `YMMassGap.MultiscalePolymer.kp_defect_exp_decay` directly into
`YMMassGap.ScaleAnomaly.PostSquaringTorus.tori_universal_log2_threshold`.

Given ANY 4D reflection-positive `H : Tori Z` and box parameters `(s, t, x_max)` (`2 ≤ s`, `3 ≤ t`,
`0 < x_max < log 2`, `(2*s - 1)^3 * (exp x_max - 1)^s ≤ (1/2) * x_max`), suppose the two-box
log-partition functions on `(2*s*t)^3 × t` and `(2*s*t)^3 × (2*t)` decompose as
  `Z (2*s*t) (2*s*t) (2*s*t) t = bulk + (kpLog supp₁ w₁ Λ₁).re`,
  `Z (2*s*t) (2*s*t) (2*s*t) (2*t) = 2 * bulk + (kpLog supp₂ w₂ Λ₂).re`
for `KPMargin` polymer systems `(V₁, Λ₁, w₁)` and `(V₂, Λ₂, w₂)` with uniform site credit `c`
and mass margin `μ > 0`, whose sub-wrapping Möbius clusters of size `< L_wrap` match 2-to-1,
and whose exponential defect clears `x_max`:
  `(2 * |V₁| + |V₂|) * c * exp (-(μ * L_wrap)) ≤ x_max`.

Then for EVERY cube `n ≥ 2 * s * t`:
1. Uniform all-volume transfer-matrix spectral gap: `∀ i, (H.r n n n i)^t ≤ (1/2)^(1/s) < 1`;
2. Exponential symmetric-torus decay: `exp (H.thermal n n n n) - 1 ≤ exp (-(log 2) * n / (2 * s^2 * t))`. -/
theorem kp_margin_fires_tori_log2_bootstrap
    {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Tori Z)
    {V₁ Γ₁ V₂ Γ₂ : Type*} [Fintype V₁] [DecidableEq V₁] [DecidableEq Γ₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq Γ₂]
    {supp₁ : Γ₁ → Finset V₁} {U₁ Λ₁ : Finset Γ₁} {w₁ : Γ₁ → ℂ}
    {supp₂ : Γ₂ → Finset V₂} {U₂ Λ₂ : Finset Γ₂} {w₂ : Γ₂ → ℂ}
    {c μ bulk x_max : ℝ} {s t L_wrap : ℕ}
    (hs : 2 ≤ s) (ht : 3 ≤ t)
    (hx_pos : 0 < x_max) (hx_lt : x_max < Real.log 2)
    (hcontract : (2 * (s : ℝ) - 1) ^ 3 * (Real.exp x_max - 1) ^ s ≤ (1 / 2 : ℝ) * x_max)
    (hM₁ : KPMargin supp₁ U₁ w₁ c μ) (hM₂ : KPMargin supp₂ U₂ w₂ c μ)
    (hΛ₁ : Λ₁ ⊆ U₁) (hΛ₂ : Λ₂ ⊆ U₂)
    (hZ₁ : Z (2 * s * t) (2 * s * t) (2 * s * t) t = bulk + (kpLog supp₁ w₁ Λ₁).re)
    (hZ₂ : Z (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) = 2 * bulk + (kpLog supp₂ w₂ Λ₂).re)
    (hmatch : ∃ δ₀ > 0, ∀ ζ : ℂ, ‖ζ‖ < δ₀ →
      (2 : ℂ) * ∑ A ∈ (Finset.univ : Finset V₁).powerset.filter (fun A => A.card < L_wrap),
            kpCluster supp₁ (scaleW supp₁ w₁ ζ) Λ₁ A =
      (1 : ℂ) * ∑ A ∈ (Finset.univ : Finset V₂).powerset.filter (fun A => A.card < L_wrap),
            kpCluster supp₂ (scaleW supp₂ w₂ ζ) Λ₂ A)
    (hclear : (2 * (Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ)) * c *
      Real.exp (-(μ * (L_wrap : ℝ))) ≤ x_max) :
    ∀ n : ℕ, 2 * s * t ≤ n →
      (∀ i, (H.r n n n i) ^ t ≤ (1 / 2 : ℝ) ^ (1 / (s : ℝ))) ∧
      Real.exp (H.thermal n n n n) - 1 ≤
        Real.exp (-(Real.log 2) * n / (2 * (s : ℝ) ^ 2 * t)) := by
  -- Step 1: Extract real two-box purity defect via `kp_defect_exp_decay`
  have hdec := kp_defect_exp_decay hM₁ hM₂ hΛ₁ hΛ₂ (2 : ℂ) (1 : ℂ) hmatch
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by simp
  have hnorm1 : ‖(1 : ℂ)‖ = 1 := by simp
  rw [hnorm2, hnorm1, one_mul, one_mul] at hdec
  have hre_eq :
      2 * Z (2 * s * t) (2 * s * t) (2 * s * t) t -
        Z (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) =
      ((2 : ℂ) * kpLog supp₁ w₁ Λ₁ - kpLog supp₂ w₂ Λ₂).re := by
    rw [hZ₁, hZ₂]
    simp [Complex.sub_re, Complex.mul_re]
    ring
  have hre_le :
      ((2 : ℂ) * kpLog supp₁ w₁ Λ₁ - kpLog supp₂ w₂ Λ₂).re ≤
      ‖(2 : ℂ) * kpLog supp₁ w₁ Λ₁ - kpLog supp₂ w₂ Λ₂‖ :=
    Complex.re_le_norm _
  have hPsi : 2 * Z (2 * s * t) (2 * s * t) (2 * s * t) t -
      Z (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) ≤ x_max := by
    rw [hre_eq]
    exact (hre_le.trans hdec).trans hclear
  -- Step 2: Apply `tori_universal_log2_threshold` uniformly for every cube `n ≥ 2 * s * t`.
  intro n hn
  exact tori_universal_log2_threshold H hs ht hn hx_pos hx_lt hcontract hPsi

/-- **Explicit Constructive Box-Scale Clearing Theorem (`kp_margin_explicit_box_scale`)**:
For any 4D volume prefactor `A_vol ≥ 0` (covering `(2 * |V₁| + |V₂|) * c ≤ A_vol * t^4` on
`(2*s*t)^3 × t`), wrapping-length slope `c_w > 0` (`c_w * t ≤ L_wrap`), Kotecky-Preiss margin
`μ > 0`, and purity target `x_max > 0`, EVERY integer `t ≥ (2 / (μ * c_w)) * log (1 + 384 * A_vol / ((μ * c_w)^4 * x_max))`
satisfies `A_vol * (t : ℝ)^4 * exp (-(μ * c_w * t)) ≤ x_max`, automatically supplying `hclear`
in `kp_margin_fires_tori_log2_bootstrap`. -/
theorem kp_margin_explicit_box_scale
    {A_vol c_w μ x_max : ℝ} (hA : 0 ≤ A_vol) (hcw : 0 < c_w) (hμ : 0 < μ) (hx : 0 < x_max) :
    let γ : ℝ := μ * c_w
    let C4 : ℝ := 384 * A_vol / γ ^ 4
    let t_star : ℝ := (2 / γ) * Real.log (1 + C4 / x_max)
    ∀ t : ℝ, 0 ≤ t → t_star ≤ t →
      A_vol * t ^ 4 * Real.exp (-(μ * c_w * t)) ≤ x_max := by
  intro γ C4 t_star t ht0 ht_ge
  have hγ : 0 < γ := mul_pos hμ hcw
  have hC4_nn : 0 ≤ C4 := by dsimp only [C4]; positivity
  -- Use `(γ * t / 2)^4 / 4! ≤ exp (γ * t / 2)` (`4! = 24`, `2^4 * 24 = 384`)
  have hhalf_nn : 0 ≤ γ * t / 2 := by positivity
  have hfact := Real.pow_div_factorial_le_exp (γ * t / 2) hhalf_nn 4
  have hpow4 : t ^ 4 * Real.exp (-(γ * t)) ≤ (384 / γ ^ 4) * Real.exp (-(γ * t / 2)) := by
    have hsplit : Real.exp (-(γ * t)) = Real.exp (-(γ * t / 2)) * Real.exp (-(γ * t / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_right hfact (Real.exp_pos (-(γ * t / 2))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    have h1 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-(γ * t / 2))).le
    have h24 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h24, one_mul] at h1
    have hlhs : (γ * t / 2) ^ 4 / 24 * Real.exp (-(γ * t / 2)) * Real.exp (-(γ * t / 2)) =
        (γ ^ 4 / 384) * (t ^ 4 * Real.exp (-(γ * t))) := by
      rw [hsplit]; ring
    rw [hlhs] at h1
    have hscale : 0 < 384 / γ ^ 4 := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 hscale.le
    have hcancel : (384 / γ ^ 4) * ((γ ^ 4 / 384) * (t ^ 4 * Real.exp (-(γ * t)))) =
        t ^ 4 * Real.exp (-(γ * t)) := by
      field_simp [(pow_pos hγ 4).ne']
    linarith
  have hstep1 : A_vol * t ^ 4 * Real.exp (-(μ * c_w * t)) ≤ C4 * Real.exp (-(γ * t / 2)) := by
    have hm := mul_le_mul_of_nonneg_left hpow4 hA
    have hl : A_vol * (t ^ 4 * Real.exp (-(γ * t))) = A_vol * t ^ 4 * Real.exp (-(μ * c_w * t)) := by
      dsimp only [γ]; ring
    have hr : A_vol * ((384 / γ ^ 4) * Real.exp (-(γ * t / 2))) = C4 * Real.exp (-(γ * t / 2)) := by
      dsimp only [C4]; ring
    linarith
  have hlog_le : Real.log (1 + C4 / x_max) ≤ γ * t / 2 := by
    have hm := mul_le_mul_of_nonneg_left ht_ge (by positivity : 0 ≤ γ / 2)
    have hl : (γ / 2) * t_star = Real.log (1 + C4 / x_max) := by
      dsimp only [t_star]; field_simp [hγ.ne']
    linarith
  have h1C_pos : 0 < 1 + C4 / x_max := by positivity
  have hexp_le : 1 + C4 / x_max ≤ Real.exp (γ * t / 2) := by
    rw [← Real.exp_log h1C_pos]
    exact Real.exp_le_exp.mpr hlog_le
  have hinv_exp : Real.exp (-(γ * t / 2)) ≤ 1 / (1 + C4 / x_max) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le h1C_pos hexp_le
  have hstep2 : C4 * Real.exp (-(γ * t / 2)) ≤ C4 * (1 / (1 + C4 / x_max)) :=
    mul_le_mul_of_nonneg_left hinv_exp hC4_nn
  have hstep3 : C4 * (1 / (1 + C4 / x_max)) ≤ x_max := by
    rw [mul_one_div, div_le_iff₀ h1C_pos]
    have heq : x_max * (1 + C4 / x_max) = x_max + C4 := by field_simp [hx.ne']
    linarith
  exact hstep1.trans (hstep2.trans hstep3)

end KPToTorusBootstrap

end YMMassGap.ScaleAnomaly
