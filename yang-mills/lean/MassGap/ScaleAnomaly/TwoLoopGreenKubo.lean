module

public import MassGap.ScaleAnomaly.QuantumGreenKubo

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators RealInnerProductSpace
open Set Filter Topology Real Finset
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.ClayTrack YMMassGap.Compensation
open YMMassGap.RotationShear

namespace YMMassGap.ScaleAnomaly

section HelfferSjostrandScreening

theorem helffer_sjostrand_kinetic_variance_drop
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {G : H →L[ℝ] K} {L : H →L[ℝ] H} {K₁ H_BE : K →L[ℝ] K}
    (hDir : ∀ x y : H, ⟪x, L y⟫ = ⟪G x, G y⟫)
    (hIntertwine : ∀ u : H, G (L u) = K₁ (G u) + H_BE (G u))
    (hK₁_nn : ∀ v : K, 0 ≤ ⟪v, K₁ v⟫)
    (hH_symm : ∀ v₁ v₂ : K, ⟪v₁, H_BE v₂⟫ = ⟪v₂, H_BE v₁⟫)
    (hH_nn : ∀ v : K, 0 ≤ ⟪v, H_BE v⟫)
    {u g : H} {h : K} (hPois : L u = g) (hClass : H_BE h = G g) :
    let w : K := G u
    ‖g‖ ^ 2 = ⟪w, K₁ w⟫ + ⟪w, H_BE w⟫ ∧
    ‖g‖ ^ 2 = ⟪h, G g⟫ - ⟪w, K₁ w⟫ - ⟪w - h, H_BE (w - h)⟫ ∧
    ‖g‖ ^ 2 ≤ ⟪h, G g⟫ ∧
    (0 < ⟪w, K₁ w⟫ → ‖g‖ ^ 2 < ⟪h, G g⟫) := by
  intro w
  have hw_eq : K₁ w + H_BE w = G g := by
    dsimp only [w]
    rw [← hIntertwine u, hPois]
  have hvar : ‖g‖ ^ 2 = ⟪w, G g⟫ := by
    calc ‖g‖ ^ 2 = ⟪g, g⟫ := (real_inner_self_eq_norm_sq g).symm
      _ = ⟪g, L u⟫ := by rw [hPois]
      _ = ⟪G g, G u⟫ := hDir g u
      _ = ⟪w, G g⟫ := real_inner_comm (G u) (G g)
  have hHS : ‖g‖ ^ 2 = ⟪w, K₁ w⟫ + ⟪w, H_BE w⟫ := by
    rw [hvar, ← hw_eq, inner_add_right]
  have hdiff : ⟪w - h, H_BE (w - h)⟫ = ⟪w, H_BE w⟫ - 2 * ⟪w, H_BE h⟫ + ⟪h, H_BE h⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hH_symm h w]
    ring
  have hdrop : ‖g‖ ^ 2 = ⟪h, G g⟫ - ⟪w, K₁ w⟫ - ⟪w - h, H_BE (w - h)⟫ := by
    rw [hdiff, hClass, ← hvar]
    linarith [hHS]
  have hKnn : 0 ≤ ⟪w, K₁ w⟫ := hK₁_nn w
  have hHnn : 0 ≤ ⟪w - h, H_BE (w - h)⟫ := hH_nn (w - h)
  exact ⟨hHS, hdrop, by linarith, fun hpos => by linarith⟩

theorem quantum_gk_kinetic_screening_bound
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {G : H →L[ℝ] K} {L : H →L[ℝ] H} {K₁ H_BE : K →L[ℝ] K}
    (hDir : ∀ x y : H, ⟪x, L y⟫ = ⟪G x, G y⟫)
    (hIntertwine : ∀ u : H, G (L u) = K₁ (G u) + H_BE (G u))
    (hK₁_symm : ∀ v₁ v₂ : K, ⟪v₁, K₁ v₂⟫ = ⟪v₂, K₁ v₁⟫)
    (hH_symm : ∀ v₁ v₂ : K, ⟪v₁, H_BE v₂⟫ = ⟪v₂, H_BE v₁⟫)
    {u g : H} (hPois : L u = g)
    {w₀ w_perp : K}
    (hsplit : G u = w₀ + w_perp)
    (horth : ⟪w₀, w_perp⟫ = 0)
    (hK₁_zero : K₁ w₀ = 0)
    (hη_orth : ⟪w_perp, G g⟫ = 0)
    {γ_V γ_BE lam_bar σ : ℝ}
    (hγ_tot : 0 < γ_V + γ_BE) (hσ : 0 ≤ σ)
    (hK₁_gap : γ_V * ‖w_perp‖ ^ 2 ≤ ⟪w_perp, K₁ w_perp⟫)
    (hH_fluct : γ_BE * ‖w_perp‖ ^ 2 ≤ ⟪w_perp, H_BE w_perp⟫)
    (hH_bar : lam_bar * ‖w₀‖ ^ 2 ≤ ⟪w₀, H_BE w₀⟫)
    (hcross : |⟪w_perp, H_BE w₀⟫| ≤ σ * ‖w_perp‖ * ‖w₀‖) :
    let γ_tot : ℝ := γ_V + γ_BE
    let lam_eff : ℝ := lam_bar - σ ^ 2 / γ_tot
    ‖w_perp‖ ≤ (σ / γ_tot) * ‖w₀‖ ∧
    lam_eff * ‖w₀‖ ≤ ‖G g‖ ∧
    (0 < lam_eff →
      ⟪u, g⟫ ≤ (1 + (σ / γ_tot) ^ 2) * (‖G g‖ / lam_eff) ^ 2) := by
  intro γ_tot lam_eff
  have hL1 : K₁ (w₀ + w_perp) + H_BE (w₀ + w_perp) = G g := by
    rw [← hsplit, ← hIntertwine u, hPois]
  have hQ_eq : ⟪w_perp, K₁ w_perp⟫ + ⟪w_perp, H_BE w_perp⟫ = -⟪w_perp, H_BE w₀⟫ := by
    have h1 : ⟪w_perp, K₁ (w₀ + w_perp) + H_BE (w₀ + w_perp)⟫ = 0 := by
      rw [hL1, hη_orth]
    rw [map_add, map_add, hK₁_zero, zero_add, inner_add_right, inner_add_right] at h1
    linarith
  have hQ_ge : γ_tot * ‖w_perp‖ ^ 2 ≤ ⟪w_perp, K₁ w_perp⟫ + ⟪w_perp, H_BE w_perp⟫ := by
    dsimp only [γ_tot]; linarith
  have hneg_le : -⟪w_perp, H_BE w₀⟫ ≤ σ * ‖w_perp‖ * ‖w₀‖ :=
    (neg_le_abs _).trans hcross
  have hw_perp_le : ‖w_perp‖ ≤ (σ / γ_tot) * ‖w₀‖ := by
    by_cases hwp : ‖w_perp‖ = 0
    · rw [hwp]
      exact mul_nonneg (div_nonneg hσ hγ_tot.le) (norm_nonneg _)
    · have hwp_pos : 0 < ‖w_perp‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hwp)
      have h1 : γ_tot * ‖w_perp‖ ^ 2 ≤ σ * ‖w_perp‖ * ‖w₀‖ := by linarith
      have h2 : γ_tot * ‖w_perp‖ ≤ σ * ‖w₀‖ := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hγ_tot]
      linarith
  have hQ_le : ⟪w_perp, K₁ w_perp⟫ + ⟪w_perp, H_BE w_perp⟫ ≤ (σ ^ 2 / γ_tot) * ‖w₀‖ ^ 2 := by
    calc ⟪w_perp, K₁ w_perp⟫ + ⟪w_perp, H_BE w_perp⟫
        = -⟪w_perp, H_BE w₀⟫ := hQ_eq
      _ ≤ σ * ‖w_perp‖ * ‖w₀‖ := hneg_le
      _ ≤ σ * ((σ / γ_tot) * ‖w₀‖) * ‖w₀‖ := by
          have h1 := mul_le_mul_of_nonneg_left hw_perp_le hσ
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = (σ ^ 2 / γ_tot) * ‖w₀‖ ^ 2 := by ring
  have hK0_perp : ⟪w₀, K₁ w_perp⟫ = 0 := by
    rw [hK₁_symm, hK₁_zero, inner_zero_right]
  have hconst_eq : ⟪w₀, H_BE w₀⟫ - (⟪w_perp, K₁ w_perp⟫ + ⟪w_perp, H_BE w_perp⟫) = ⟪w₀, G g⟫ := by
    have h1 : ⟪w₀, K₁ (w₀ + w_perp) + H_BE (w₀ + w_perp)⟫ = ⟪w₀, G g⟫ := by
      rw [hL1]
    rw [map_add, map_add, hK₁_zero, zero_add, inner_add_right, inner_add_right, hK0_perp,
      zero_add, hH_symm w₀ w_perp] at h1
    linarith [hQ_eq]
  have hcs : ⟪w₀, G g⟫ ≤ ‖w₀‖ * ‖G g‖ := real_inner_le_norm w₀ (G g)
  have hlam_w0 : lam_eff * ‖w₀‖ ≤ ‖G g‖ := by
    by_cases hw0 : ‖w₀‖ = 0
    · rw [hw0, mul_zero]; exact norm_nonneg _
    · have hw0_pos : 0 < ‖w₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
      have hsq : lam_eff * ‖w₀‖ ^ 2 ≤ ‖w₀‖ * ‖G g‖ := by
        dsimp only [lam_eff]
        nlinarith [hH_bar, hQ_le, hconst_eq, hcs]
      nlinarith
  refine ⟨hw_perp_le, hlam_w0, fun hleff_pos => ?_⟩
  have hGK_eq : ⟪u, g⟫ = ‖w₀‖ ^ 2 + ‖w_perp‖ ^ 2 := by
    have h1 := (quantum_greenkubo_coarse_dirichlet_exact hDir hPois).1
    rw [← h1, hsplit, norm_add_sq_real, horth]
    ring
  have hw0_le : ‖w₀‖ ≤ ‖G g‖ / lam_eff := by
    rw [le_div_iff₀ hleff_pos]
    linarith
  have hw0_sq : ‖w₀‖ ^ 2 ≤ (‖G g‖ / lam_eff) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hw0_le 2
  have hwp_sq : ‖w_perp‖ ^ 2 ≤ (σ / γ_tot) ^ 2 * ‖w₀‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hw_perp_le 2
    simpa only [mul_pow] using h
  rw [hGK_eq]
  calc ‖w₀‖ ^ 2 + ‖w_perp‖ ^ 2
      ≤ ‖w₀‖ ^ 2 + (σ / γ_tot) ^ 2 * ‖w₀‖ ^ 2 := by linarith
    _ = (1 + (σ / γ_tot) ^ 2) * ‖w₀‖ ^ 2 := by ring
    _ ≤ (1 + (σ / γ_tot) ^ 2) * (‖G g‖ / lam_eff) ^ 2 :=
        mul_le_mul_of_nonneg_left hw0_sq (by positivity)

end HelfferSjostrandScreening

section TwoLoopAsymptoticFreedom

def afBeta1 (g : Gauge) : ℝ :=
  34 * g.ca ^ 2 / (3 * (16 * Real.pi ^ 2) ^ 2)

lemma afBeta1_pos (g : Gauge) : 0 < afBeta1 g := by
  unfold afBeta1
  have hca : (0 : ℝ) < g.ca := g.positive
  positivity

theorem af_two_loop_exponent_eq_51_121 (g : Gauge) :
    afBeta1 g / (2 * (afBetaSlope g) ^ 2) = 51 / 121 := by
  unfold afBeta1 afBetaSlope
  have hca : (g.ca : ℝ) ≠ 0 := (g.positive).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hca, hpi]
  ring

theorem two_loop_af_step_count_bound
    {β_seq : ℕ → ℝ} {Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 ≤ Δ₂) (K : ℕ)
    (hβ_pos : ∀ j ≤ K, 0 < β_seq j)
    (hstep : ∀ j < K, β_seq (j + 1) ≤ β_seq j - Δ₁ - Δ₂ / β_seq j) :
    let c : ℝ := Δ₂ / Δ₁
    let M : ℝ := c + Δ₁ + Δ₂ / β_seq K
    (K : ℝ) * Δ₁ ≤ (β_seq 0 - β_seq K) - c * Real.log ((β_seq 0 + M) / (β_seq K + M)) ∧
    (K : ℝ) ≤ (β_seq 0 - β_seq K) / Δ₁ -
      (Δ₂ / Δ₁ ^ 2) * Real.log ((β_seq 0 + M) / (β_seq K + M)) := by
  intro c M
  have hc_nn : 0 ≤ c := div_nonneg hΔ₂ hΔ₁.le
  have hβK_pos : 0 < β_seq K := hβ_pos K (le_refl K)
  have hM_ge_c : c ≤ M := by
    dsimp only [M]
    have : 0 ≤ Δ₂ / β_seq K := div_nonneg hΔ₂ hβK_pos.le
    linarith
  have hM_pos : 0 < M := by
    dsimp only [M]
    have : 0 ≤ Δ₂ / β_seq K := div_nonneg hΔ₂ hβK_pos.le
    linarith

  have hanti : ∀ m ≤ K, β_seq K ≤ β_seq (K - m) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : K - (m + 1) < K := by omega
      have hsucc : K - (m + 1) + 1 = K - m := by omega
      have hprev := ih (by omega)
      have hs := hstep (K - (m + 1)) hm_lt
      rw [hsucc] at hs
      have hbj : 0 < β_seq (K - (m + 1)) := hβ_pos _ (by omega)
      have hnonneg : 0 ≤ Δ₂ / β_seq (K - (m + 1)) := div_nonneg hΔ₂ hbj.le
      linarith
  have hβK_le : ∀ j ≤ K, β_seq K ≤ β_seq j := fun j hj => by
    have h := hanti (K - j) (Nat.sub_le K j)
    rwa [Nat.sub_sub_self hj] at h

  have hper : ∀ j < K,
      Δ₁ ≤ (β_seq j - β_seq (j + 1)) - c * (Real.log (β_seq j + M) - Real.log (β_seq (j + 1) + M)) := by
    intro j hj
    have hbj : 0 < β_seq j := hβ_pos j (Nat.le_of_lt hj)
    have hbj1 : 0 < β_seq (j + 1) := hβ_pos (j + 1) (Nat.succ_le_of_lt hj)
    have hβK_le_j : β_seq K ≤ β_seq j := hβK_le j (Nat.le_of_lt hj)
    set x_star : ℝ := β_seq j - Δ₁ - Δ₂ / β_seq j
    have hx_ge : β_seq (j + 1) ≤ x_star := hstep j hj
    have hx_pos : 0 < x_star := lt_of_lt_of_le hbj1 hx_ge
    have hbjM : 0 < β_seq j + M := by linarith
    have hxM : 0 < x_star + M := by linarith
    have hbj1M : 0 < β_seq (j + 1) + M := by linarith

    have hxM_ge : β_seq j + c ≤ x_star + M := by
      have hinv : Δ₂ / β_seq j ≤ Δ₂ / β_seq K := by
        rcases eq_or_lt_of_le hΔ₂ with h0 | hpos
        · simp [← h0]
        · exact div_le_div_of_nonneg_left hpos.le hβK_pos hβK_le_j
      dsimp only [x_star, M]
      linarith

    have hlog1 : c * (Real.log (β_seq j + M) - Real.log (x_star + M)) ≤ Δ₂ / β_seq j := by
      have hl := Real.log_le_sub_one_of_pos (div_pos hbjM hxM)
      rw [Real.log_div hbjM.ne' hxM.ne'] at hl
      have hsub : (β_seq j + M) / (x_star + M) - 1 = (Δ₁ + Δ₂ / β_seq j) / (x_star + M) := by
        have h1 : (β_seq j + M) / (x_star + M) - 1 = (β_seq j - x_star) / (x_star + M) := by
          field_simp [hxM.ne']; ring
        have h2 : β_seq j - x_star = Δ₁ + Δ₂ / β_seq j := by dsimp only [x_star]; ring
        rw [h1, h2]
      have hnum_nn : 0 ≤ Δ₁ + Δ₂ / β_seq j := by positivity
      have hden_pos : 0 < β_seq j + c := by linarith
      have hdiv_le : (Δ₁ + Δ₂ / β_seq j) / (x_star + M) ≤ (Δ₁ + Δ₂ / β_seq j) / (β_seq j + c) :=
        div_le_div_of_nonneg_left hnum_nn hden_pos hxM_ge
      have hsimp : c * ((Δ₁ + Δ₂ / β_seq j) / (β_seq j + c)) = Δ₂ / β_seq j := by
        dsimp only [c]
        have hden' : β_seq j + Δ₂ / Δ₁ ≠ 0 := hden_pos.ne'
        field_simp [hΔ₁.ne', hbj.ne', hden']
      have h1 : Real.log (β_seq j + M) - Real.log (x_star + M) ≤ (Δ₁ + Δ₂ / β_seq j) / (β_seq j + c) :=
        (hl.trans_eq hsub).trans hdiv_le
      exact (mul_le_mul_of_nonneg_left h1 hc_nn).trans_eq hsimp

    have hlog2 : c * (Real.log (x_star + M) - Real.log (β_seq (j + 1) + M)) ≤ x_star - β_seq (j + 1) := by
      have hl := Real.log_le_sub_one_of_pos (div_pos hxM hbj1M)
      rw [Real.log_div hxM.ne' hbj1M.ne'] at hl
      have hsub : (x_star + M) / (β_seq (j + 1) + M) - 1 = (x_star - β_seq (j + 1)) / (β_seq (j + 1) + M) := by
        field_simp [hbj1M.ne']
        ring
      have hdiff_nn : 0 ≤ x_star - β_seq (j + 1) := sub_nonneg.mpr hx_ge
      have hratio_le1 : c / (β_seq (j + 1) + M) ≤ 1 := (div_le_one hbj1M).mpr (by linarith)
      have h1 : c * (Real.log (x_star + M) - Real.log (β_seq (j + 1) + M)) ≤
          (c / (β_seq (j + 1) + M)) * (x_star - β_seq (j + 1)) := by
        have hm := mul_le_mul_of_nonneg_left (hl.trans_eq hsub) hc_nn
        have heq : c * ((x_star - β_seq (j + 1)) / (β_seq (j + 1) + M)) =
            (c / (β_seq (j + 1) + M)) * (x_star - β_seq (j + 1)) := by ring
        linarith
      have h2 : (c / (β_seq (j + 1) + M)) * (x_star - β_seq (j + 1)) ≤ 1 * (x_star - β_seq (j + 1)) :=
        mul_le_mul_of_nonneg_right hratio_le1 hdiff_nn
      linarith
    have hsplit_log :
        c * (Real.log (β_seq j + M) - Real.log (β_seq (j + 1) + M)) =
        c * (Real.log (β_seq j + M) - Real.log (x_star + M)) +
        c * (Real.log (x_star + M) - Real.log (β_seq (j + 1) + M)) := by ring
    dsimp only [x_star] at hlog2 ⊢
    linarith

  have hind : ∀ n ≤ K,
      (n : ℝ) * Δ₁ ≤ (β_seq 0 - β_seq n) - c * (Real.log (β_seq 0 + M) - Real.log (β_seq n + M)) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hn_lt : n < K := Nat.lt_of_succ_le hn
      have hprev := ih (Nat.le_of_lt hn_lt)
      have hcur := hper n hn_lt
      push_cast
      linarith
  have hK := hind K (le_refl K)
  have hbc0 : 0 < β_seq 0 + M := by linarith [hβ_pos 0 (Nat.zero_le K)]
  have hbcK : 0 < β_seq K + M := by linarith [hβ_pos K (le_refl K)]
  rw [← Real.log_div hbc0.ne' hbcK.ne'] at hK
  refine ⟨hK, ?_⟩
  have hdiv := div_le_div_of_nonneg_right hK hΔ₁.le
  rw [mul_div_cancel_right₀ _ hΔ₁.ne'] at hdiv
  have hrhs_eq :
      ((β_seq 0 - β_seq K) - c * Real.log ((β_seq 0 + M) / (β_seq K + M))) / Δ₁ =
      (β_seq 0 - β_seq K) / Δ₁ - (Δ₂ / Δ₁ ^ 2) * Real.log ((β_seq 0 + M) / (β_seq K + M)) := by
    dsimp only [c]
    field_simp [hΔ₁.ne']
  rwa [hrhs_eq] at hdiv

end TwoLoopAsymptoticFreedom

section TwoLoopQuantumGKMaster

theorem af_weighted_summable_linear_recursion
    {C γ_fluct β_seq d : ℕ → ℝ} {B D C_UV M_θ : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hCUV : 0 ≤ C_UV) (hd_nn : ∀ j, 0 ≤ d j) (K : ℕ)
    (hβ_pos : ∀ j ≤ K, 0 < β_seq j)
    (hstep : ∀ j < K,
      C j ≤ 1 / γ_fluct j + (4 * (β_seq (j + 1) / β_seq j) * (1 + d j)) * C (j + 1))
    (hlin : ∀ j < K, β_seq j / γ_fluct j ≤ B + ((K - 1 - j : ℕ) : ℝ) * D)
    (hanchor : C K ≤ C_UV)
    (hsum : ∑ j ∈ Finset.range K, d j ≤ M_θ) :
    β_seq 0 * C 0 ≤ Real.exp M_θ * (4 : ℝ) ^ K * (β_seq K * C_UV + B / 3 + D / 9) := by
  let C_phys : ℕ → ℝ := fun j => β_seq j * C j
  have h1pd_ge1 : ∀ j, 1 ≤ 1 + d j := fun j => by linarith [hd_nn j]
  have hprod_ge1 : ∀ S : Finset ℕ, 1 ≤ ∏ j ∈ S, (1 + d j) := fun S => by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h1 : 1 ≤ 1 + d a := h1pd_ge1 a
      nlinarith
  have hstep_p : ∀ j < K,
      C_phys j ≤ B + ((K - 1 - j : ℕ) : ℝ) * D + (4 * (1 + d j)) * C_phys (j + 1) := by
    intro j hj
    have hβj : 0 < β_seq j := hβ_pos j (Nat.le_of_lt hj)
    have hs := mul_le_mul_of_nonneg_left (hstep j hj) hβj.le
    dsimp only [C_phys]
    have hmul_eq :
        β_seq j * (1 / γ_fluct j + (4 * (β_seq (j + 1) / β_seq j) * (1 + d j)) * C (j + 1)) =
        β_seq j / γ_fluct j + (4 * (1 + d j)) * (β_seq (j + 1) * C (j + 1)) := by
      field_simp [hβj.ne']
    linarith [hlin j hj]
  have hanc_p : C_phys K ≤ β_seq K * C_UV :=
    mul_le_mul_of_nonneg_left hanchor (hβ_pos K (le_refl K)).le
  have h_ind : ∀ m ≤ K,
      C_phys (K - m) ≤ (∏ j ∈ Finset.Ico (K - m) K, (1 + d j)) *
        ((4 : ℝ) ^ m * (β_seq K * C_UV) +
          B * ((4 : ℝ) ^ m - 1) / 3 +
          D * ((4 : ℝ) ^ m - 1 - 3 * (m : ℝ)) / 9) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.sub_zero, Finset.Ico_self, Finset.prod_empty, one_mul, pow_zero, sub_self,
        mul_zero, zero_div, add_zero, Nat.cast_zero]
      exact hanc_p
    | succ m ih =>
      have hm_lt : K - (m + 1) < K := by omega
      have hsucc : K - (m + 1) + 1 = K - m := by omega
      have hidx : K - 1 - (K - (m + 1)) = m := by omega
      have hprev := ih (by omega)
      have hs := hstep_p (K - (m + 1)) hm_lt
      rw [hsucc, hidx] at hs
      set P_tail : ℝ := ∏ j ∈ Finset.Ico (K - m) K, (1 + d j)
      have hP_ge1 : 1 ≤ P_tail := hprod_ge1 _
      have hP_next : ∏ j ∈ Finset.Ico (K - (m + 1)) K, (1 + d j) =
          (1 + d (K - (m + 1))) * P_tail := by
        have hIco : Finset.Ico (K - (m + 1)) K = insert (K - (m + 1)) (Finset.Ico (K - m) K) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnotmem : K - (m + 1) ∉ Finset.Ico (K - m) K := by
          simp only [Finset.mem_Ico]; omega
        rw [hIco, Finset.prod_insert hnotmem]
      have hPnext_ge1 : 1 ≤ (1 + d (K - (m + 1))) * P_tail := by
        have h1 : 1 ≤ 1 + d (K - (m + 1)) := h1pd_ge1 _
        nlinarith
      have hBm_nn : 0 ≤ B + (m : ℝ) * D := by positivity
      have hBm_P : B + (m : ℝ) * D ≤ ((1 + d (K - (m + 1))) * P_tail) * (B + (m : ℝ) * D) := by
        nlinarith
      have h4_nn : 0 ≤ 4 * (1 + d (K - (m + 1))) := by
        have := h1pd_ge1 (K - (m + 1)); positivity
      rw [hP_next]
      calc C_phys (K - (m + 1))
          ≤ B + (m : ℝ) * D + (4 * (1 + d (K - (m + 1)))) * C_phys (K - m) := hs
        _ ≤ B + (m : ℝ) * D + (4 * (1 + d (K - (m + 1)))) *
            (P_tail * ((4 : ℝ) ^ m * (β_seq K * C_UV) +
              B * ((4 : ℝ) ^ m - 1) / 3 +
              D * ((4 : ℝ) ^ m - 1 - 3 * (m : ℝ)) / 9)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hprev h4_nn)
        _ ≤ ((1 + d (K - (m + 1))) * P_tail) * (B + (m : ℝ) * D) +
            ((1 + d (K - (m + 1))) * P_tail) *
              (4 * ((4 : ℝ) ^ m * (β_seq K * C_UV) +
                B * ((4 : ℝ) ^ m - 1) / 3 +
                D * ((4 : ℝ) ^ m - 1 - 3 * (m : ℝ)) / 9)) := by
            have hre : (4 * (1 + d (K - (m + 1)))) *
                (P_tail * ((4 : ℝ) ^ m * (β_seq K * C_UV) +
                  B * ((4 : ℝ) ^ m - 1) / 3 +
                  D * ((4 : ℝ) ^ m - 1 - 3 * (m : ℝ)) / 9)) =
                ((1 + d (K - (m + 1))) * P_tail) *
                  (4 * ((4 : ℝ) ^ m * (β_seq K * C_UV) +
                    B * ((4 : ℝ) ^ m - 1) / 3 +
                    D * ((4 : ℝ) ^ m - 1 - 3 * (m : ℝ)) / 9)) := by ring
            linarith
        _ = ((1 + d (K - (m + 1))) * P_tail) *
            ((4 : ℝ) ^ (m + 1) * (β_seq K * C_UV) +
              B * ((4 : ℝ) ^ (m + 1) - 1) / 3 +
              D * ((4 : ℝ) ^ (m + 1) - 1 - 3 * ((m + 1 : ℕ) : ℝ)) / 9) := by
            rw [pow_succ']
            push_cast
            ring
  have h0 := h_ind K (le_refl K)
  rw [Nat.sub_self, Nat.Ico_zero_eq_range] at h0
  have hprod_le_exp : (∏ j ∈ Finset.range K, (1 + d j)) ≤ Real.exp M_θ := by
    have hprod_le : ∀ S : Finset ℕ, (∏ j ∈ S, (1 + d j)) ≤ ∏ j ∈ S, Real.exp (d j) := fun S => by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha2 : 1 + d a ≤ Real.exp (d a) := by linarith [Real.add_one_le_exp (d a)]
        have hs0 : 0 ≤ ∏ j ∈ s, (1 + d j) := by linarith [hprod_ge1 s]
        exact mul_le_mul ha2 ih hs0 (Real.exp_pos _).le
    calc (∏ j ∈ Finset.range K, (1 + d j))
        ≤ ∏ j ∈ Finset.range K, Real.exp (d j) := hprod_le (Finset.range K)
      _ = Real.exp (∑ j ∈ Finset.range K, d j) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp M_θ := Real.exp_le_exp.mpr hsum
  have h4ge_all : ∀ n : ℕ, (1 : ℝ) + 3 * (n : ℝ) ≤ (4 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ']
      push_cast
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      nlinarith
  have h4ge : (1 : ℝ) + 3 * (K : ℝ) ≤ (4 : ℝ) ^ K := h4ge_all K
  have hbrack_nn :
      0 ≤ (4 : ℝ) ^ K * (β_seq K * C_UV) + B * ((4 : ℝ) ^ K - 1) / 3 +
        D * ((4 : ℝ) ^ K - 1 - 3 * (K : ℝ)) / 9 := by
    have hβK : 0 ≤ β_seq K := (hβ_pos K (le_refl K)).le
    have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    have ht1 : 0 ≤ (4 : ℝ) ^ K * (β_seq K * C_UV) := by positivity
    have ht2 : 0 ≤ B * ((4 : ℝ) ^ K - 1) / 3 := by nlinarith
    have ht3 : 0 ≤ D * ((4 : ℝ) ^ K - 1 - 3 * (K : ℝ)) / 9 := by nlinarith
    linarith
  have hbrack_le :
      (4 : ℝ) ^ K * (β_seq K * C_UV) + B * ((4 : ℝ) ^ K - 1) / 3 +
        D * ((4 : ℝ) ^ K - 1 - 3 * (K : ℝ)) / 9 ≤
      (4 : ℝ) ^ K * (β_seq K * C_UV + B / 3 + D / 9) := by
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have h1 : B * ((4 : ℝ) ^ K - 1) ≤ B * (4 : ℝ) ^ K := by nlinarith
    have h2 : D * ((4 : ℝ) ^ K - 1 - 3 * (K : ℝ)) ≤ D * (4 : ℝ) ^ K := by nlinarith
    linarith
  calc β_seq 0 * C 0
      ≤ (∏ j ∈ Finset.range K, (1 + d j)) *
          ((4 : ℝ) ^ K * (β_seq K * C_UV) + B * ((4 : ℝ) ^ K - 1) / 3 +
            D * ((4 : ℝ) ^ K - 1 - 3 * (K : ℝ)) / 9) := h0
    _ ≤ Real.exp M_θ *
          ((4 : ℝ) ^ K * (β_seq K * C_UV) + B * ((4 : ℝ) ^ K - 1) / 3 +
            D * ((4 : ℝ) ^ K - 1 - 3 * (K : ℝ)) / 9) :=
        mul_le_mul_of_nonneg_right hprod_le_exp hbrack_nn
    _ ≤ Real.exp M_θ * ((4 : ℝ) ^ K * (β_seq K * C_UV + B / 3 + D / 9)) :=
        mul_le_mul_of_nonneg_left hbrack_le (Real.exp_pos _).le
    _ = Real.exp M_θ * (4 : ℝ) ^ K * (β_seq K * C_UV + B / 3 + D / 9) := by ring

end TwoLoopQuantumGKMaster

end YMMassGap.ScaleAnomaly
