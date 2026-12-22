module

public import MassGap.ScaleAnomaly.TorusSquaring
public import MassGap.MultiscalePolymer.KoteckyPreiss
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped Classical BigOperators
open Real Finset Gromov.Quantum.Thermal YMMassGap.ClayTrack YMMassGap.MultiscalePolymer
open YMMassGap.ScaleAnomaly.PostSquaringTorus

namespace YMMassGap.ScaleAnomaly

section PerturbedIRBasinShift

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

theorem perturbed_ir_basin_headroom_cert :
    (35 / 100 : ℝ) = 2 / 100 + 33 / 100 ∧
    (39 / 100 : ℝ) < Real.exp (33 / 100 : ℝ) - 1 ∧
    (267 / 100 : ℝ) * (146 / 1000 : ℝ) < Real.exp (33 / 100 : ℝ) - 1 := by
  have hx_nn : (0 : ℝ) ≤ 33 / 100 := by norm_num

  have hsum := Real.sum_le_exp_of_nonneg hx_nn 4
  have heval : ∑ n ∈ Finset.range 4, (33 / 100 : ℝ) ^ n / (n.factorial : ℝ) =
      1 + 33 / 100 + (33 / 100) ^ 2 / 2 + (33 / 100) ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [heval] at hsum
  refine ⟨by norm_num, ?_, ?_⟩
  · norm_num at hsum ⊢; linarith
  · norm_num at hsum ⊢; linarith

end PerturbedIRBasinShift

section KPToTorusBootstrap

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

  intro n hn
  exact tori_universal_log2_threshold H hs ht hn hx_pos hx_lt hcontract hPsi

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
