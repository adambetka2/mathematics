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

end KPToTorusBootstrap

end YMMassGap.ScaleAnomaly
