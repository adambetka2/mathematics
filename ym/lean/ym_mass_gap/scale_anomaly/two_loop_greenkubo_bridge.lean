module

public import ym_mass_gap.scale_anomaly.quantum_greenkubo_bridge

/-!
# Helffer-Sjostrand Quantum Green-Kubo Screening and 2-Loop Asymptotic-Freedom Bridge

Extends `quantum_greenkubo_bridge.lean` by closing two analytical gaps in the multiscale
continuum mass-gap bridge:

1. **Helffer-Sjostrand Witten 1-Form Kinetic Drop and Fluctuation Screening
   (`helffer_sjostrand_kinetic_variance_drop`, `quantum_gk_kinetic_screening_bound`)**:
   In real Hilbert spaces `(H, K)` with gradient `G : H ->L[R] K`, reversible generator
   `L : H ->L[R] H` (`<x, L y> = <G x, G y>`), and intertwined 1-form Witten Laplacian
   `L1 = K1 + H_BE` (`G (L u) = L1 (G u)`, `K1 >= 0`, `H_BE` symmetric):
   - proves the exact identity
     `||g||^2 = <h, G g> - <w, K1 w> - <w - h, H_BE (w - h)> <= <h, G g>`
     where `L u = g`, `w = G u`, and `H_BE h = G g`;
   - decomposing `w = w0 + w_perp` orthogonally with `K1 w0 = 0`,
     `<w_perp, K1 w_perp> >= gamma_V ||w_perp||^2`, and
     `<w_perp, H_BE w_perp> >= gamma_BE ||w_perp||^2` (permitting `gamma_BE <= 0` so long as
     `gamma_V + gamma_BE > 0`), proves the exact all-orders quantum Green-Kubo bound
     `<u, g> = ||w0||^2 + ||w_perp||^2 <= (1 + (sigma / (gamma_V + gamma_BE))^2) * (||G g|| / (lam_bar - sigma^2 / (gamma_V + gamma_BE)))^2`.

2. **Universal 2-Loop Asymptotic-Freedom Exponent and Exact Discrete Step-Count Bound
   (`af_two_loop_exponent_eq_51_121`, `two_loop_af_step_count_bound`)**:
   Defines the universal 2-loop beta-function coefficient `afBeta1 g = 34 * g.ca^2 / (3 * (16 * pi^2)^2)`
   for every compact simple gauge group `g : Gauge`, proves `afBeta1 g / (2 * (afBetaSlope g)^2) = 51 / 121`,
   and proves by exact telescoping (using only `log x <= x - 1`, with no ODE approximation and no
   upper bound on step size) that any discrete 2-loop running sequence
   `beta (j + 1) <= beta j - Delta1 - Delta2 / beta j` obeys
   `K <= (beta 0 - beta K) / Delta1 - (Delta2 / Delta1^2) * log ((beta 0 + M) / (beta K + M))`
   with `M = Delta2 / Delta1 + Delta1 + Delta2 / beta K`.

3. **Unified 2-Loop + Quantum Green-Kubo + Summable Non-Gaussian Continuum Mass-Gap Theorem
   (`af_weighted_summable_linear_recursion`, `quantum_gk_two_loop_master_continuum_gap`)**:
   Combines coupling-weighted AF recursion with summable non-Gaussian error `sum d_j <= M_theta`,
   linear coupling-weighted UV inverse-gap growth `beta_j / gamma_fluct_j <= B + (K - 1 - j) * D`,
   exact 2-loop asymptotic scaling `a k <= a0 * (beta_0 / beta_UV)^(51/121) * exp(-(beta_0 - beta_UV)/(2 kappa b0))`,
   and exact `beta_0`-matched transfer-gap recovery `sqrt(1 / (beta_0 * C 0)) <= m k`, canceling
   the diverging 2-loop prefactor `(beta_0 / beta_UV)^(51/121)` identically into `HasContinuousGap`
   and dyadic `Axis.SmallMean` for every compact simple gauge group `g : Gauge`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators RealInnerProductSpace
open Set Filter Topology Real Finset
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.ClayTrack YMMassGap.Compensation
open YMMassGap.RotationShear

namespace YMMassGap.ScaleAnomaly

/-! ## 1. Helffer-Sjostrand Witten 1-Form Kinetic Drop and Screening Bound -/

section HelfferSjostrandScreening

/-- **Exact Helffer-Sjostrand Kinetic Variance Drop (`helffer_sjostrand_kinetic_variance_drop`)**:
In real Hilbert spaces `H, K` with Dirichlet gradient `G : H →L[ℝ] K`, generator `L : H →L[ℝ] H`
(`⟪x, L y⟫ = ⟪G x, G y⟫`), and intertwined 1-form Witten Laplacian `K₁ + H_BE`
(`∀ u, G (L u) = K₁ (G u) + H_BE (G u)`) where `K₁` is positive semidefinite and `H_BE` is
symmetric positive semidefinite: for `L u = g`, `w = G u`, and classical 1-form inverse
`H_BE h = G g`,
1. `‖g‖² = ⟪w, K₁ w⟫ + ⟪w, H_BE w⟫`,
2. `‖g‖² = ⟪h, G g⟫ - ⟪w, K₁ w⟫ - ⟪w - h, H_BE (w - h)⟫`,
3. `‖g‖² ≤ ⟪h, G g⟫`, with strict inequality whenever `0 < ⟪w, K₁ w⟫`. -/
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

/-- **All-Orders Quantum Green-Kubo Kinetic Screening Bound (`quantum_gk_kinetic_screening_bound`)**:
In real Hilbert spaces `H, K` with `⟪x, L y⟫ = ⟪G x, G y⟫` and `G (L u) = (K₁ + H_BE) (G u)`
(`K₁, H_BE` symmetric), suppose `L u = g` and `w = G u` decomposes orthogonally as `w = w₀ + w_perp`
(`⟪w₀, w_perp⟫ = 0`) into a constant-mode 1-form `w₀` (`K₁ w₀ = 0`) and a zero-mean fluctuating
1-form `w_perp` orthogonal to the constant score gradient `G g` (`⟪w_perp, G g⟫ = 0`).
Assume:
- Conditional kinetic gap on fluctuations: `γ_V * ‖w_perp‖² ≤ ⟪w_perp, K₁ w_perp⟫`;
- Fluctuation Hessian lower bound (allowing `γ_BE ≤ 0`): `γ_BE * ‖w_perp‖² ≤ ⟪w_perp, H_BE w_perp⟫`
  with combined quantum denominator `γ_tot := γ_V + γ_BE > 0`;
- Constant-mode averaged Hessian floor: `lam_bar * ‖w₀‖² ≤ ⟪w₀, H_BE w₀⟫`;
- Fluctuating cross-coupling norm bound: `|⟪w_perp, H_BE w₀⟫| ≤ σ * ‖w_perp‖ * ‖w₀‖` (`0 ≤ σ`).

Then:
1. `‖w_perp‖ ≤ (σ / (γ_V + γ_BE)) * ‖w₀‖`,
2. `(lam_bar - σ² / (γ_V + γ_BE)) * ‖w₀‖ ≤ ‖G g‖`,
3. Whenever `0 < lam_bar - σ² / (γ_V + γ_BE)`, the exact all-orders quantum Green-Kubo constant
   `⟪u, g⟫ = ‖w‖²` obeys:
   `⟪u, g⟫ ≤ (1 + (σ / (γ_V + γ_BE))²) * (‖G g‖ / (lam_bar - σ² / (γ_V + γ_BE)))²`. -/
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

/-! ## 2. Universal 2-Loop Asymptotic-Freedom Exponent and Exact Discrete Step-Count Bound -/

section TwoLoopAsymptoticFreedom

/-- Universal 2-loop pure Yang-Mills beta-function coefficient `b₁(g) = 34 C_A(g)² / (3 (16 π²)²)`
for every compact simple gauge group `g : Gauge`. -/
def afBeta1 (g : Gauge) : ℝ :=
  34 * g.ca ^ 2 / (3 * (16 * Real.pi ^ 2) ^ 2)

lemma afBeta1_pos (g : Gauge) : 0 < afBeta1 g := by
  unfold afBeta1
  have hca : (0 : ℝ) < g.ca := g.positive
  positivity

/-- **Universal 2-Loop Exponent Identity (`af_two_loop_exponent_eq_51_121`)**:
For EVERY compact simple gauge group `g : Gauge` (`SU(N), SO(N), Sp(N), G₂, F₄, E₆, E₇, E₈`),
the 2-loop asymptotic-scaling exponent `b₁(g) / (2 b₀(g)²)` is independent of `g` and equals
`51 / 121` identically. -/
theorem af_two_loop_exponent_eq_51_121 (g : Gauge) :
    afBeta1 g / (2 * (afBetaSlope g) ^ 2) = 51 / 121 := by
  unfold afBeta1 afBetaSlope
  have hca : (g.ca : ℝ) ≠ 0 := (g.positive).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hca, hpi]
  ring

/-- **Exact Discrete 2-Loop Asymptotic-Freedom Step-Count Bound (`two_loop_af_step_count_bound`)**:
Let `β_seq : ℕ → ℝ` be ANY positive discrete RG coupling sequence obeying the 2-loop running law
`β_seq (j + 1) ≤ β_seq j - Δ₁ - Δ₂ / β_seq j` (`Δ₁ > 0`, `Δ₂ ≥ 0`) for all `j < K` (with no
upper bound required on step sizes). With `c := Δ₂ / Δ₁` and shift
`M := Δ₂ / Δ₁ + Δ₁ + Δ₂ / β_seq K`, exact telescoping via `log y ≤ y - 1` proves:
  `(K : ℝ) * Δ₁ ≤ (β_seq 0 - β_seq K) - c * log ((β_seq 0 + M) / (β_seq K + M))`,
and consequently:
  `(K : ℝ) ≤ (β_seq 0 - β_seq K) / Δ₁ - (Δ₂ / Δ₁ ^ 2) * log ((β_seq 0 + M) / (β_seq K + M))`. -/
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
  -- Monotonicity: `β_seq K ≤ β_seq j` for all `j ≤ K`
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
  -- Exact per-step telescoping inequality with zero step-size upper bound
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
    -- Key denominator comparison: `β_seq j + c ≤ x_star + M`
    have hxM_ge : β_seq j + c ≤ x_star + M := by
      have hinv : Δ₂ / β_seq j ≤ Δ₂ / β_seq K := by
        rcases eq_or_lt_of_le hΔ₂ with h0 | hpos
        · simp [← h0]
        · exact div_le_div_of_nonneg_left hpos.le hβK_pos hβK_le_j
      dsimp only [x_star, M]
      linarith
    -- Part 1: `c * log ((β_j + M) / (x_* + M)) ≤ Δ₂ / β_j`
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
    -- Part 2: `c * log ((x_* + M) / (β_{j+1} + M)) ≤ x_* - β_{j+1}`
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
  -- Induction on `n ≤ K` to sum the telescoping step inequalities:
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

/-! ## 3. Unified 2-Loop + Quantum Green-Kubo + Summable Non-Gaussian Continuum Mass-Gap Theorem -/

section TwoLoopQuantumGKMaster

/-- **Coupling-Weighted Summable Non-Gaussian Linear-Inverse-Gap Recursion
(`af_weighted_summable_linear_recursion`)**:
Unifies `af_weighted_poincare_recursion`, `multiscale_summable_theta_error_recursion`, and
`multiscale_linear_inv_gap_recursion` in one exact induction:
if `C j ≤ 1 / γ_fluct j + (4 * (β_seq (j + 1) / β_seq j) * (1 + d j)) * C (j + 1)` with
`0 ≤ d j`, `∑_{j < K} d j ≤ M_θ`, `β_seq j / γ_fluct j ≤ B + (K - 1 - j) * D` (`0 ≤ B, D`),
and `C K ≤ C_UV` (`0 ≤ C_UV`), then:
  `β_seq 0 * C 0 ≤ exp M_θ * 4 ^ K * (β_seq K * C_UV + B / 3 + D / 9)`. -/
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

/-- **Master Exact 2-Loop + Quantum Green-Kubo + Summable Non-Gaussian Continuum Mass-Gap Theorem
(`quantum_gk_two_loop_master_continuum_gap`)**:
Closes the 2-loop asymptotic-scaling gap across every compact simple gauge group `g : Gauge`:
from the discrete 2-loop RG running law
  `β_seq k (j + 1) ≤ β_seq k j - 2 κ b₀ log 2 - (2 κ² b₁ log 2) / β_seq k j`
stopping in `[β_min, β_UV]`, combined with:
- AF-weighted quantum Green-Kubo coarse-Dirichlet scaling with summable non-Gaussian error
  `∑_{j < K k} d k j ≤ M_θ`,
- linear coupling-weighted UV inverse-gap bound `β_seq k j / γ_fluct k j ≤ B + (K k - 1 - j) * D`,
- exact `β_0`-matched transfer-gap recovery `√(1 / (β_seq k 0 * C k 0)) ≤ m k`, and
- the true 2-loop asymptotic scaling lattice spacing
  `a k ≤ a₀ * (β_seq k 0 / β_UV) ^ (51 / 121) * exp (-(β_seq k 0 - β_UV) / (2 κ b₀))`,

proves that the 2-loop step-count speedup cancels `(β_seq k 0 / β_UV) ^ (51 / 121)` identically,
yielding a strictly positive continuum Osterwalder-Schrader mass gap `Δ > 0`,
`HasContinuousGap (osContSemigroup S) (osContVac S) Δ`, and dyadic `Axis.SmallMean`. -/
theorem quantum_gk_two_loop_master_continuum_gap (g : Gauge)
    {S : ContinuousOSSystem} {D_os : ℕ → DiscreteOSSystem} {a m : ℕ → ℝ}
    (hScale : Survival.Scaling S D_os a)
    (hTransfer : ∀ k, HasTransferGap (osTransfer (D_os k)) (osVac (D_os k)) (m k))
    {κ β_min β_UV B D_lin C_UV M_θ a₀ : ℝ}
    (hκ : 0 < κ) (hβmin : 0 < β_min) (hβmin_le : β_min ≤ β_UV)
    (hB : 0 ≤ B) (hD : 0 ≤ D_lin) (hCUV : 0 < C_UV) (ha₀ : 0 < a₀)
    (K : ℕ → ℕ) (β_seq C γ_fluct d : ℕ → ℕ → ℝ)
    (hd_nn : ∀ k j, 0 ≤ d k j)
    (hβ_pos : ∀ k, ∀ j ≤ K k, 0 < β_seq k j)
    (hβ_lo : ∀ k, β_min ≤ β_seq k (K k))
    (hβ_hi : ∀ k, β_seq k (K k) ≤ β_UV)
    (h2loop : ∀ k, ∀ j < K k,
      β_seq k (j + 1) ≤
        β_seq k j - 2 * κ * afBetaSlope g * Real.log 2 -
          (2 * κ ^ 2 * afBeta1 g * Real.log 2) / β_seq k j)
    (hstep : ∀ k, ∀ j < K k,
      C k j ≤ 1 / γ_fluct k j +
        (4 * (β_seq k (j + 1) / β_seq k j) * (1 + d k j)) * C k (j + 1))
    (hlin : ∀ k, ∀ j < K k,
      β_seq k j / γ_fluct k j ≤ B + ((K k - 1 - j : ℕ) : ℝ) * D_lin)
    (hanchor : ∀ k, C k (K k) ≤ C_UV)
    (hsum : ∀ k, ∑ j ∈ Finset.range (K k), d k j ≤ M_θ)
    (hC0_pos : ∀ k, 0 < C k 0)
    (hTune2Loop : ∀ k,
      a k ≤ a₀ * (β_seq k 0 / β_UV) ^ ((51 : ℝ) / 121) *
        Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g))))
    (hMassExact : ∀ k, Real.sqrt (1 / (β_seq k 0 * C k 0)) ≤ m k) :
    let b₀ : ℝ := afBetaSlope g
    let b₁ : ℝ := afBeta1 g
    let M_shift : ℝ := κ * b₁ / b₀ + 2 * κ * b₀ * Real.log 2 +
      (2 * κ ^ 2 * b₁ * Real.log 2) / β_min
    let R₂ : ℝ := (1 + M_shift / β_UV) ^ ((102 : ℝ) / 121) *
      Real.exp ((β_UV - β_min) / (κ * b₀))
    let M_eff : ℝ := Real.exp M_θ * (β_UV * C_UV + B / 3 + D_lin / 9)
    let c_eff : ℝ := 1 / (R₂ * M_eff)
    0 < Real.sqrt c_eff / a₀ ∧
    HasContinuousGap (osContSemigroup S) (osContVac S) (Real.sqrt c_eff / a₀) ∧
    ∀ (S₀ : OSContHilbert S →L[ℝ] OSContHilbert S),
      S₀ (osContVac S) = 0 → (∀ x, ⟪osContVac S, S₀ x⟫ = 0) →
      Tendsto (fun L : ℝ => ‖paddedOpReal (osContSemigroup S) S₀ L‖) atTop (𝓝 0) ∧
      ∀ L₀ : ℝ, 0 < L₀ →
        Axis.SmallMean (fun j : ℕ => ‖paddedOpReal (osContSemigroup S) S₀ (L₀ * (2 : ℝ) ^ j)‖) := by
  dsimp only
  set b₀ : ℝ := afBetaSlope g
  set b₁ : ℝ := afBeta1 g
  have hb₀ : 0 < b₀ := by
    dsimp only [b₀]; unfold afBetaSlope; have hca : (0 : ℝ) < g.ca := g.positive; positivity
  have hb₁ : 0 < b₁ := afBeta1_pos g
  have hβUV : 0 < β_UV := lt_of_lt_of_le hβmin hβmin_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Δ₁ : ℝ := 2 * κ * b₀ * Real.log 2
  set Δ₂ : ℝ := 2 * κ ^ 2 * b₁ * Real.log 2
  have hΔ₁ : 0 < Δ₁ := by positivity
  have hΔ₂ : 0 < Δ₂ := by positivity
  set c_shift : ℝ := κ * b₁ / b₀
  have hc_eq : Δ₂ / Δ₁ = c_shift := by
    dsimp only [Δ₁, Δ₂, c_shift]
    field_simp [hκ.ne', hb₀.ne', hlog2.ne']
  set M_shift : ℝ := c_shift + Δ₁ + Δ₂ / β_min
  have hM_shift_pos : 0 < M_shift := by
    dsimp only [M_shift, c_shift, Δ₁, Δ₂]; positivity
  have hexp51 : b₁ / (2 * b₀ ^ 2) = 51 / 121 := af_two_loop_exponent_eq_51_121 g
  have h2α : 2 * (Δ₂ / Δ₁ ^ 2) * Real.log 2 = 102 / 121 := by
    have h1 : 2 * (Δ₂ / Δ₁ ^ 2) * Real.log 2 = 2 * (b₁ / (2 * b₀ ^ 2)) := by
      dsimp only [Δ₁, Δ₂]
      field_simp [hκ.ne', hb₀.ne', hlog2.ne']
    rw [h1, hexp51]; norm_num
  set R₂ : ℝ := (1 + M_shift / β_UV) ^ ((102 : ℝ) / 121) *
    Real.exp ((β_UV - β_min) / (κ * b₀))
  have h1c_pos : 0 < 1 + M_shift / β_UV := by positivity
  have hR₂_pos : 0 < R₂ := by
    dsimp only [R₂]
    exact mul_pos (Real.rpow_pos_of_pos h1c_pos _) (Real.exp_pos _)
  set M_eff : ℝ := Real.exp M_θ * (β_UV * C_UV + B / 3 + D_lin / 9)
  have hMeff_pos : 0 < M_eff := by
    dsimp only [M_eff]
    have h1 : 0 < β_UV * C_UV + B / 3 + D_lin / 9 := by positivity
    exact mul_pos (Real.exp_pos _) h1
  set c_eff : ℝ := 1 / (R₂ * M_eff)
  have hceff_pos : 0 < c_eff := by positivity
  have hΔ_pos : 0 < Real.sqrt c_eff / a₀ := div_pos (Real.sqrt_pos.mpr hceff_pos) ha₀
  have hBound : ∀ k, (Real.sqrt c_eff / a₀) * a k ≤ m k := by
    intro k
    have hβ0_pos : 0 < β_seq k 0 := hβ_pos k 0 (Nat.zero_le _)
    have hβK_pos : 0 < β_seq k (K k) := hβ_pos k (K k) (le_refl _)
    have hrec0 := af_weighted_summable_linear_recursion hB hD hCUV.le (hd_nn k) (K k)
      (hβ_pos k) (hstep k) (hlin k) (hanchor k) (hsum k)
    have hrec : β_seq k 0 * C k 0 ≤ (4 : ℝ) ^ (K k) * M_eff := by
      have h1 : β_seq k (K k) * C_UV + B / 3 + D_lin / 9 ≤ β_UV * C_UV + B / 3 + D_lin / 9 := by
        have := mul_le_mul_of_nonneg_right (hβ_hi k) hCUV.le
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos (Real.exp_pos M_θ) (by positivity : (0 : ℝ) < (4 : ℝ) ^ (K k))).le
      have h3 : Real.exp M_θ * (4 : ℝ) ^ (K k) * (β_UV * C_UV + B / 3 + D_lin / 9) =
          (4 : ℝ) ^ (K k) * M_eff := by dsimp only [M_eff]; ring
      linarith
    -- Exact discrete 2-loop step-count bound on `4 ^ (K k)`
    have h2step := (two_loop_af_step_count_bound hΔ₁ hΔ₂.le (K k) (hβ_pos k) (h2loop k)).2
    set M_k : ℝ := c_shift + Δ₁ + Δ₂ / β_seq k (K k)
    have hMk_pos : 0 < M_k := by dsimp only [M_k, c_shift]; positivity
    have hMk_le : M_k ≤ M_shift := by
      dsimp only [M_k, M_shift]
      have hdiv := div_le_div_of_nonneg_left hΔ₂.le hβmin (hβ_lo k)
      linarith
    have h4K : (4 : ℝ) ^ (K k) ≤
        R₂ * (β_UV / β_seq k 0) ^ ((102 : ℝ) / 121) *
          Real.exp ((β_seq k 0 - β_UV) / (κ * b₀)) := by
      have h4eq : (4 : ℝ) ^ (K k) = Real.exp (((K k) : ℝ) * (2 * Real.log 2)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
        congr 1
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        push_cast; ring
      have hrat_ge : β_seq k 0 / (β_UV + M_shift) ≤
          (β_seq k 0 + M_k) / (β_seq k (K k) + M_k) := by
        have hden1 : 0 < β_UV + M_shift := by linarith
        have hden2 : 0 < β_seq k (K k) + M_k := by linarith
        rw [div_le_div_iff₀ hden1 hden2]
        nlinarith [hβ_hi k, hMk_le]
      have hlog_ge : Real.log (β_seq k 0 / β_UV) - Real.log (1 + M_shift / β_UV) ≤
          Real.log ((β_seq k 0 + M_k) / (β_seq k (K k) + M_k)) := by
        have hrat_eq : β_seq k 0 / (β_UV + M_shift) =
            (β_seq k 0 / β_UV) / (1 + M_shift / β_UV) := by
          have hden : β_UV + M_shift ≠ 0 := by positivity
          field_simp [hβUV.ne', hden]
        have h1 := Real.log_le_log (div_pos hβ0_pos (by linarith)) hrat_ge
        rw [hrat_eq, Real.log_div (div_pos hβ0_pos hβUV).ne' h1c_pos.ne'] at h1
        exact h1
      have hdiff_le : β_seq k 0 - β_seq k (K k) ≤ (β_seq k 0 - β_UV) + (β_UV - β_min) := by
        linarith [hβ_lo k]
      have hK_mul : ((K k) : ℝ) * (2 * Real.log 2) ≤
          ((β_seq k 0 - β_UV) / (κ * b₀) + (β_UV - β_min) / (κ * b₀)) +
          ((102 : ℝ) / 121) * Real.log (1 + M_shift / β_UV) +
          ((102 : ℝ) / 121) * Real.log (β_UV / β_seq k 0) := by
        have hmul := mul_le_mul_of_nonneg_right h2step (by positivity : 0 ≤ 2 * Real.log 2)
        have hMk_eq : Δ₂ / Δ₁ + Δ₁ + Δ₂ / β_seq k (K k) = M_k := by
          dsimp only [M_k]; rw [hc_eq]
        rw [hMk_eq] at hmul
        have hterm1 : (β_seq k 0 - β_seq k (K k)) / Δ₁ * (2 * Real.log 2) ≤
            (β_seq k 0 - β_UV) / (κ * b₀) + (β_UV - β_min) / (κ * b₀) := by
          have heq : (β_seq k 0 - β_seq k (K k)) / Δ₁ * (2 * Real.log 2) =
              (β_seq k 0 - β_seq k (K k)) / (κ * b₀) := by
            dsimp only [Δ₁]; field_simp [hκ.ne', hb₀.ne', hlog2.ne']
          rw [heq]
          have hdiv := div_le_div_of_nonneg_right hdiff_le (mul_pos hκ hb₀).le
          linarith [add_div (β_seq k 0 - β_UV) (β_UV - β_min) (κ * b₀)]
        have hterm2 : (Δ₂ / Δ₁ ^ 2) * Real.log ((β_seq k 0 + M_k) / (β_seq k (K k) + M_k)) *
            (2 * Real.log 2) =
            ((102 : ℝ) / 121) * Real.log ((β_seq k 0 + M_k) / (β_seq k (K k) + M_k)) := by
          calc (Δ₂ / Δ₁ ^ 2) * Real.log ((β_seq k 0 + M_k) / (β_seq k (K k) + M_k)) * (2 * Real.log 2)
              = (2 * (Δ₂ / Δ₁ ^ 2) * Real.log 2) *
                Real.log ((β_seq k 0 + M_k) / (β_seq k (K k) + M_k)) := by ring
            _ = ((102 : ℝ) / 121) * Real.log ((β_seq k 0 + M_k) / (β_seq k (K k) + M_k)) := by
                rw [h2α]
        have hlog_inv : Real.log (β_UV / β_seq k 0) = -Real.log (β_seq k 0 / β_UV) := by
          rw [Real.log_div hβUV.ne' hβ0_pos.ne', Real.log_div hβ0_pos.ne' hβUV.ne']; ring
        rw [sub_mul] at hmul
        rw [hterm2] at hmul
        have hmul_log := mul_le_mul_of_nonneg_left hlog_ge (by norm_num : (0 : ℝ) ≤ (102 : ℝ) / 121)
        linarith
      rw [h4eq]
      have hexp_rhs :
          Real.exp (((β_seq k 0 - β_UV) / (κ * b₀) + (β_UV - β_min) / (κ * b₀)) +
            ((102 : ℝ) / 121) * Real.log (1 + M_shift / β_UV) +
            ((102 : ℝ) / 121) * Real.log (β_UV / β_seq k 0)) =
          R₂ * (β_UV / β_seq k 0) ^ ((102 : ℝ) / 121) *
            Real.exp ((β_seq k 0 - β_UV) / (κ * b₀)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
        have hp1 : Real.exp (((102 : ℝ) / 121) * Real.log (1 + M_shift / β_UV)) =
            (1 + M_shift / β_UV) ^ ((102 : ℝ) / 121) := by
          rw [Real.rpow_def_of_pos h1c_pos, mul_comm]
        have hp2 : Real.exp (((102 : ℝ) / 121) * Real.log (β_UV / β_seq k 0)) =
            (β_UV / β_seq k 0) ^ ((102 : ℝ) / 121) := by
          rw [Real.rpow_def_of_pos (div_pos hβUV hβ0_pos), mul_comm]
        rw [hp1, hp2]
        dsimp only [R₂]
        ring
      exact (Real.exp_le_exp.mpr hK_mul).trans_eq hexp_rhs
    have hBC_le : β_seq k 0 * C k 0 ≤
        (R₂ * M_eff) * (β_UV / β_seq k 0) ^ ((102 : ℝ) / 121) *
          Real.exp ((β_seq k 0 - β_UV) / (κ * b₀)) := by
      calc β_seq k 0 * C k 0 ≤ (4 : ℝ) ^ (K k) * M_eff := hrec
        _ ≤ (R₂ * (β_UV / β_seq k 0) ^ ((102 : ℝ) / 121) *
            Real.exp ((β_seq k 0 - β_UV) / (κ * b₀))) * M_eff :=
            mul_le_mul_of_nonneg_right h4K hMeff_pos.le
        _ = (R₂ * M_eff) * (β_UV / β_seq k 0) ^ ((102 : ℝ) / 121) *
            Real.exp ((β_seq k 0 - β_UV) / (κ * b₀)) := by ring
    have hBC_pos : 0 < β_seq k 0 * C k 0 := mul_pos hβ0_pos (hC0_pos k)
    have hinv_rpow : ((β_UV / β_seq k 0) ^ ((102 : ℝ) / 121))⁻¹ =
        (β_seq k 0 / β_UV) ^ ((102 : ℝ) / 121) := by
      rw [← Real.inv_rpow (div_pos hβUV hβ0_pos).le, inv_div]
    have hinv_le : c_eff * (β_seq k 0 / β_UV) ^ ((102 : ℝ) / 121) *
        Real.exp (-((β_seq k 0 - β_UV) / (κ * b₀))) ≤ 1 / (β_seq k 0 * C k 0) := by
      have h1 := one_div_le_one_div_of_le hBC_pos hBC_le
      have hlhs : c_eff * (β_seq k 0 / β_UV) ^ ((102 : ℝ) / 121) *
          Real.exp (-((β_seq k 0 - β_UV) / (κ * b₀))) =
          1 / ((R₂ * M_eff) * (β_UV / β_seq k 0) ^ ((102 : ℝ) / 121) *
            Real.exp ((β_seq k 0 - β_UV) / (κ * b₀))) := by
        dsimp only [c_eff]
        rw [← hinv_rpow, Real.exp_neg]
        have hr_ne : (β_UV / β_seq k 0) ^ ((102 : ℝ) / 121) ≠ 0 :=
          (Real.rpow_pos_of_pos (div_pos hβUV hβ0_pos) _).ne'
        field_simp [hR₂_pos.ne', hMeff_pos.ne', hr_ne, (Real.exp_pos _).ne']
      rwa [hlhs]
    have hsqrt_le : Real.sqrt c_eff * (β_seq k 0 / β_UV) ^ ((51 : ℝ) / 121) *
        Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * b₀))) ≤
        Real.sqrt (1 / (β_seq k 0 * C k 0)) := by
      have hrp_sq : ((β_seq k 0 / β_UV) ^ ((51 : ℝ) / 121)) ^ 2 =
          (β_seq k 0 / β_UV) ^ ((102 : ℝ) / 121) := by
        rw [sq, ← Real.rpow_add (div_pos hβ0_pos hβUV)]
        congr 1; norm_num
      have hexp_sq : (Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * b₀)))) ^ 2 =
          Real.exp (-((β_seq k 0 - β_UV) / (κ * b₀))) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hsq : (Real.sqrt c_eff * (β_seq k 0 / β_UV) ^ ((51 : ℝ) / 121) *
          Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * b₀)))) ^ 2 =
          c_eff * (β_seq k 0 / β_UV) ^ ((102 : ℝ) / 121) *
            Real.exp (-((β_seq k 0 - β_UV) / (κ * b₀))) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hceff_pos.le, hrp_sq, hexp_sq]
      have hnn : 0 ≤ Real.sqrt c_eff * (β_seq k 0 / β_UV) ^ ((51 : ℝ) / 121) *
          Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * b₀))) := by
        have hp : 0 ≤ (β_seq k 0 / β_UV) ^ ((51 : ℝ) / 121) :=
          Real.rpow_nonneg (div_pos hβ0_pos hβUV).le _
        positivity
      rw [← Real.sqrt_sq hnn, hsq]
      exact Real.sqrt_le_sqrt hinv_le
    have ha_mul : (Real.sqrt c_eff / a₀) * a k ≤
        Real.sqrt c_eff * (β_seq k 0 / β_UV) ^ ((51 : ℝ) / 121) *
          Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * b₀))) := by
      have h1 := mul_le_mul_of_nonneg_left (hTune2Loop k) hΔ_pos.le
      have h2 : (Real.sqrt c_eff / a₀) *
          (a₀ * (β_seq k 0 / β_UV) ^ ((51 : ℝ) / 121) *
            Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * b₀)))) =
          Real.sqrt c_eff * (β_seq k 0 / β_UV) ^ ((51 : ℝ) / 121) *
            Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * b₀))) := by
        field_simp [ha₀.ne']
      linarith
    exact (ha_mul.trans hsqrt_le).trans (hMassExact k)
  have hCont := Survival.of_frequent hScale hTransfer hΔ_pos (Frequently.of_forall hBound)
  refine ⟨hΔ_pos, hCont, fun S₀ hvac horth => ?_⟩
  have hsm := hasContinuousGap_paddedOpReal_smallMean hCont S₀ hvac horth
  exact ⟨hsm.1, fun L₀ hL₀ => (hsm.2 L₀ hL₀).2⟩

end TwoLoopQuantumGKMaster

end YMMassGap.ScaleAnomaly
