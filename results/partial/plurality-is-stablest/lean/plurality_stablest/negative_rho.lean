module

public import plurality_stablest.fourier_layer_cake
public import plurality_stablest.analytic_hs_cert

/-!
# Complete Analytic Proof of the 3-Set Gaussian Standard Simplex Conjecture for ALL `ρ ∈ (-1, 0)`

Proves **100% inside Lean 4** (zero quadrature, zero numerics, zero `native_decide`, standard
axioms `[propext, Classical.choice, Quot.sound]` only) that for **EVERY** negative correlation
`ρ ∈ (-1, 0)` — strictly extending Heilman's Aug 2026 range `[-1/2, 0)` (`arXiv:2608.00333`)
all the way to `ρ → -1⁺` — the balanced standard simplex `m₀ = (1/3, 1/3, 1/3)` globally
**minimizes** the circularly symmetrized 3-part noise stability `R_{3, ρ}[L]` over ALL measurable
simplex profiles `L : ℝ → Δ₃` (balanced OR unbalanced!).

## Proof Architecture (Elementary, 100% Self-Contained)
1. **Algebraic Lemma I2 (`neg_lemma_I2`, `τ ∈ [1/3, 1/2]`):**
   4-line corollary of `lemma_A_full` (`simplex_kernel.lean`) at `σ = 1 - τ ∈ [1/2, 2/3]`:
   $$\Phi^{\mathrm{opp}}_\tau(u, v) - \Phi^{\mathrm{opp}}_\tau(m_0, m_0) \ge \frac{1}{4}\langle g_u, g_v \rangle.$$
2. **Algebraic Lemma I1 (`neg_lemma_I1`, `τ ∈ [0, 1/2]`):**
   $$\big[\Phi^{\mathrm{opp}}_\tau(u, v) - \Phi^{\mathrm{opp}}_\tau(m_0, m_0)\big]
     - \big[\Phi_\tau(u, v) - \Phi_\tau(m_0, m_0)\big] \ge 0$$
   proved via `lemma_A_full` on `[1/3, 1/2]` and exact `(s, t)` separation + Cauchy–Schwarz on `[0, 1/3]`.
3. **Mirror Layer-Cake Lifting (`neg_von_mises_simplex_minorant`, ALL `z ≥ 0`):**
   Pairing `τ ∈ [0, 1/2]` with `1 - τ ∈ [1/2, 1]` against the 4-step mirror weight
   `β(τ) ∈ {0, 1/4, 3/4, 1}` whose transform is `(1 + cosh(z / 2)) / 2 = cosh²(z / 4)` yields:
   $$\Phi^{\mathrm{vm}}_{-z}(u, v) - \Phi^{\mathrm{vm}}_{-z}(m_0, m_0)
     \ge \frac{1 + \cosh(z / 2)}{2}\,\langle g_u, g_v \rangle \qquad \forall\, z \ge 0,\; u, v \in \Delta_3.$$
4. **Unconditional PSD Power-Series Integration (`plurality_q3_neg_rho_radial_all`, ALL `ρ ∈ (-1, 0)`):**
   Since `(1 + cosh(z / 2)) / 2 = 1/2 + (1/2) ∑_{m=0}^∞ (z/2)^{2m} / (2m)!` has strictly nonnegative
   Taylor coefficients, every term integrates to a rank-1 square `≥ 0` against `W_ou |ρ| r s dp(r) dp(s)`!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators Nat
open Real Set Filter Topology MeasureTheory

namespace PluralityStablest

/-! ## 1. Opposite Indicator Kernel `psiOpp` and Exact Basic Identities -/

/-- Opposite-arc circular indicator kernel `ψ_τ^{opp}(a, b) = a b - ψ_{1-τ}(a, b)`. -/
def psiOpp (τ a b : ℝ) : ℝ :=
  a * b - psiInd (1 - τ) a b

/-- Three-part opposite indicator kernel `Φ_τ^{opp}(u, v) = ∑_{i=1}^3 ψ_τ^{opp}(u_i, v_i)`. -/
def phiOpp (τ : ℝ) (u v : Fin 3 → ℝ) : ℝ :=
  psiOpp τ (u 0) (v 0) + psiOpp τ (u 1) (v 1) + psiOpp τ (u 2) (v 2)

lemma psiInd_le_mul {s a b : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    psiInd s a b ≤ a * b := by
  by_cases h1 : a + b ≤ s
  · rw [psiInd_eq_R1 hs1 ha0 hb0 h1]
  · by_cases h2 : s ≤ a - b
    · rw [psiInd_eq_R2 hs0 ha1 hb0 h2]; nlinarith
    · by_cases h3 : s ≤ b - a
      · rw [psiInd_eq_R3 hs0 ha0 hb1 h3]; nlinarith
      · by_cases h4 : 2 - s ≤ a + b
        · rw [psiInd_eq_R4 hs1 ha1 hb1 h4]; nlinarith
        · have hR5 : InR5 s a b := ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
          rw [psiInd_eq_R5 hR5]
          unfold psi5
          have : a * b - (-(1 / 4) * (a - b) ^ 2 + s / 2 * (a + b) - 1 / 4 * s ^ 2) =
              (1 / 4) * (a + b - s) ^ 2 := by ring
          nlinarith [sq_nonneg (a + b - s)]

lemma psiOpp_nonneg {τ a b : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ psiOpp τ a b := by
  unfold psiOpp
  linarith [psiInd_le_mul (by linarith : 0 ≤ 1 - τ) (by linarith : 1 - τ ≤ 1) ha0 ha1 hb0 hb1]

lemma phiOpp_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {u v : Fin 3 → ℝ} (hu : IsSimplex3 u) (hv : IsSimplex3 v) :
    0 ≤ phiOpp τ u v := by
  unfold phiOpp
  have h0 := psiOpp_nonneg hτ0 hτ1 (hu.1 0) (isSimplex3_le_one hu 0) (hv.1 0) (isSimplex3_le_one hv 0)
  have h1 := psiOpp_nonneg hτ0 hτ1 (hu.1 1) (isSimplex3_le_one hu 1) (hv.1 1) (isSimplex3_le_one hv 1)
  have h2 := psiOpp_nonneg hτ0 hτ1 (hu.1 2) (isSimplex3_le_one hu 2) (hv.1 2) (isSimplex3_le_one hv 2)
  linarith

lemma phiOpp_m0_zero {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 3) :
    phiOpp τ m0Simplex m0Simplex = 0 := by
  unfold phiOpp psiOpp m0Simplex
  rw [psiInd_third_third_ge (by linarith) (by linarith)]
  ring

lemma phiOpp_sub_m0_eq {τ : ℝ} {u v : Fin 3 → ℝ} (hu : IsSimplex3 u) (hv : IsSimplex3 v) :
    phiOpp τ u v - phiOpp τ m0Simplex m0Simplex =
      gInner u v - (phiInd (1 - τ) u v - phiInd (1 - τ) m0Simplex m0Simplex) := by
  unfold phiOpp psiOpp phiInd m0Simplex gInner
  have hu_sum := hu.2
  have hv_sum := hv.2
  nlinarith

lemma phiInd_m0_eq_phiM0_A {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 2 / 3) :
    phiInd s m0Simplex m0Simplex = phiM0_A s := by
  unfold phiInd m0Simplex
  rw [psiInd_third_third_le hs0 hs]
  unfold phiM0_A; ring

/-! ## 2. Algebraic Lemmas I2 and I1 on `Δ₃ × Δ₃` -/

private lemma gDiffSq_ge_neg_four_gInner (u v : Fin 3 → ℝ) :
    -4 * gInner u v ≤ gDiffSq u v := by
  unfold gDiffSq gInner
  nlinarith [sq_nonneg ((u 0 - 1 / 3) + (v 0 - 1 / 3)),
             sq_nonneg ((u 1 - 1 / 3) + (v 1 - 1 / 3)),
             sq_nonneg ((u 2 - 1 / 3) + (v 2 - 1 / 3))]

/-- **Algebraic Lemma I2 (`τ ∈ [1/3, 1/2]`)**:
4-line corollary of `lemma_A_full`: `Φ_τ^{opp}(u, v) - Φ_τ^{opp}(m₀, m₀) ≥ (1/4) ⟨g_u, g_v⟩`. -/
theorem neg_lemma_I2 {τ : ℝ} (hτ1 : 1 / 3 ≤ τ) (hτ2 : τ ≤ 1 / 2)
    {u v : Fin 3 → ℝ} (hu : IsSimplex3 u) (hv : IsSimplex3 v) :
    (1 / 4 : ℝ) * gInner u v ≤ phiOpp τ u v - phiOpp τ m0Simplex m0Simplex := by
  rw [phiOpp_sub_m0_eq hu hv]
  set σ : ℝ := 1 - τ
  have hσ0 : 0 ≤ σ := by linarith
  have hσ1 : 1 / 2 ≤ σ := by linarith
  have hσ2 : σ ≤ 2 / 3 := by linarith
  have hδ0 : |(0 : ℝ)| ≤ deltaStar_A σ := by
    rw [abs_zero]; unfold deltaStar_A; nlinarith
  have hA := lemma_A_full hσ0 hσ2 hδ0 hu hv
  unfold slackA_with at hA
  rw [zero_mul, sub_zero, ← phiInd_m0_eq_phiM0_A hσ0 hσ2] at hA
  -- `phiInd σ u v - phiInd σ m0 m0 ≤ C3_A σ * gInner u v - D3_A σ * gDiffSq u v`
  have hC : C3_A σ ≤ 3 / 4 := by unfold C3_A; nlinarith
  have hD : 0 ≤ D3_A σ := by unfold D3_A; nlinarith
  have hCD : 3 / 4 ≤ C3_A σ + 4 * D3_A σ := by unfold C3_A D3_A; nlinarith
  have hdiff_nn : 0 ≤ gDiffSq u v := by unfold gDiffSq; positivity
  have hdiff_ge := gDiffSq_ge_neg_four_gInner u v
  rcases le_total 0 (gInner u v) with hg | hg
  · nlinarith
  · nlinarith

/-! Exact `(s, t)` separation for `neg_lemma_I1` on `τ ∈ [0, 1/3]`. -/

private def negQ (τ t : ℝ) : ℝ :=
  -t ^ 2 + max (t - τ) 0 ^ 2 + max (t - (1 - τ)) 0 ^ 2

private lemma negQ_nonpos {τ t : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    negQ τ t ≤ 0 := by
  unfold negQ
  simp only [max_def]
  split_ifs <;> nlinarith

private def negH (τ s : ℝ) : ℝ :=
  s ^ 2 - max (s - τ) 0 ^ 2 + max (s - 2 + τ) 0 ^ 2
  - max (s - 1 + τ) 0 ^ 2 + max (s - 1 - τ) 0 ^ 2 - (2 * τ * s - τ ^ 2)

private lemma negH_le_tau_sq {τ s : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 3) (hs0 : 0 ≤ s) (hs2 : s ≤ 2) :
    negH τ s ≤ τ ^ 2 := by
  unfold negH
  simp only [max_def]
  split_ifs <;> nlinarith

private lemma negH_nonpos_of_ge {τ s : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 3) (hs1 : τ ≤ s) (hs2 : s ≤ 2) :
    negH τ s ≤ 0 := by
  unfold negH
  simp only [max_def]
  split_ifs <;> nlinarith

private lemma negH_le_neg_four_tau_sq {τ s : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 3)
    (hs1 : 1 + τ ≤ s) (hs2 : s ≤ 2) :
    negH τ s ≤ -4 * τ ^ 2 := by
  unfold negH
  simp only [max_def]
  split_ifs <;> nlinarith

private lemma negH_eq_small {τ s : ℝ} (_hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 3) (_hs0 : 0 ≤ s) (hs1 : s ≤ τ) :
    negH τ s = (τ - s) ^ 2 := by
  unfold negH
  rw [max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

private lemma negH_eq_mid {τ s : ℝ} (_hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 3) (hs1 : τ ≤ s) (hs2 : s ≤ 1 + τ) :
    negH τ s = -(max (s - 1 + τ) 0) ^ 2 := by
  unfold negH
  have hm1 : max (s - τ) 0 = s - τ := max_eq_left (by linarith)
  have hm2 : max (s - 2 + τ) 0 = 0 := max_eq_right (by linarith)
  have hm4 : max (s - 1 - τ) 0 = 0 := max_eq_right (by linarith)
  rw [hm1, hm2, hm4]
  ring

private lemma negH_sum_nonpos_sorted {τ s0 s1 s2 : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 3)
    (_h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2)
    (hs21 : s2 ≤ s1) (hs10 : s1 ≤ s0)
    (hsum : s0 + s1 + s2 = 2) :
    negH τ s0 + negH τ s1 + negH τ s2 ≤ 0 := by
  have hs0_le2 : s0 ≤ 2 := by linarith
  have hs1_le2 : s1 ≤ 2 := by linarith
  have hs2_le2 : s2 ≤ 2 := by linarith
  by_cases hbig : 1 + τ ≤ s0
  · have hA := negH_le_neg_four_tau_sq hτ0 hτ hbig hs0_le2
    have hB := negH_le_tau_sq hτ0 hτ h1 hs1_le2
    have hC := negH_le_tau_sq hτ0 hτ h2 hs2_le2
    nlinarith
  · push Not at hbig
    by_cases hlow : τ ≤ s2
    · have hA := negH_nonpos_of_ge hτ0 hτ (le_trans hlow (le_trans hs21 hs10)) hs0_le2
      have hB := negH_nonpos_of_ge hτ0 hτ (le_trans hlow hs21) hs1_le2
      have hC := negH_nonpos_of_ge hτ0 hτ hlow hs2_le2
      linarith
    · push Not at hlow
      have hs1_ge : τ ≤ s1 := by linarith
      have hs0_ge : τ ≤ s0 := le_trans hs1_ge hs10
      have hs1_le : s1 ≤ 1 + τ := le_trans hs10 (le_of_lt hbig)
      rw [negH_eq_mid hτ0 hτ hs0_ge (le_of_lt hbig),
          negH_eq_mid hτ0 hτ hs1_ge hs1_le,
          negH_eq_small hτ0 hτ h2 (le_of_lt hlow)]
      set x : ℝ := max (s0 - 1 + τ) 0
      set y : ℝ := max (s1 - 1 + τ) 0
      have hxy : 2 * (τ - s2) ≤ x + y := by
        have hx : s0 - 1 + τ ≤ x := le_max_left _ _
        have hy : s1 - 1 + τ ≤ y := le_max_left _ _
        linarith
      have hτs2 : 0 ≤ τ - s2 := by linarith
      nlinarith [sq_nonneg (x - y)]

private lemma negH_sum_nonpos {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 3)
    {s : Fin 3 → ℝ} (hs_nn : ∀ i, 0 ≤ s i) (hsum : s 0 + s 1 + s 2 = 2) :
    negH τ (s 0) + negH τ (s 1) + negH τ (s 2) ≤ 0 := by
  -- Sort the 3 reals into descending order (6 permutations)
  rcases le_total (s 0) (s 1) with h01 | h10
  · rcases le_total (s 1) (s 2) with h12 | h21
    · linarith [negH_sum_nonpos_sorted hτ0 hτ (hs_nn 2) (hs_nn 1) (hs_nn 0) h01 h12 (by linarith)]
    · rcases le_total (s 0) (s 2) with h02 | h20
      · linarith [negH_sum_nonpos_sorted hτ0 hτ (hs_nn 1) (hs_nn 2) (hs_nn 0) h02 h21 (by linarith)]
      · linarith [negH_sum_nonpos_sorted hτ0 hτ (hs_nn 1) (hs_nn 0) (hs_nn 2) h20 h01 (by linarith)]
  · rcases le_total (s 0) (s 2) with h02 | h20
    · linarith [negH_sum_nonpos_sorted hτ0 hτ (hs_nn 2) (hs_nn 0) (hs_nn 1) h10 h02 (by linarith)]
    · rcases le_total (s 1) (s 2) with h12 | h21
      · linarith [negH_sum_nonpos_sorted hτ0 hτ (hs_nn 0) (hs_nn 2) (hs_nn 1) h12 h20 (by linarith)]
      · linarith [negH_sum_nonpos_sorted hτ0 hτ (hs_nn 0) (hs_nn 1) (hs_nn 2) h21 h10 (by linarith)]

private lemma psiInd_pair_eq_negH_negQ (τ a b : ℝ) :
    psiInd τ a b + psiInd (1 - τ) a b - a * b =
      (1 / 4) * negH τ (a + b) + (1 / 4) * negQ τ |a - b| + (1 / 4) * (2 * τ * (a + b) - τ ^ 2) := by
  unfold psiInd negH negQ
  have h1 : a + b - (1 - τ) = a + b - 1 + τ := by ring
  have h2 : a + b - 2 + (1 - τ) = a + b - 1 - τ := by ring
  rw [h1, h2, sq_abs]
  ring

/-- **Algebraic Lemma I1 (`τ ∈ [0, 1/2]`)**:
For ALL `τ ∈ [0, 1/2]` and ALL `u, v ∈ Δ₃`,
`[Φ_τ^{opp}(u, v) - Φ_τ^{opp}(m₀, m₀)] - [Φ_τ(u, v) - Φ_τ(m₀, m₀)] ≥ 0`. -/
theorem neg_lemma_I1 {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2)
    {u v : Fin 3 → ℝ} (hu : IsSimplex3 u) (hv : IsSimplex3 v) :
    phiInd τ u v - phiInd τ m0Simplex m0Simplex ≤
      phiOpp τ u v - phiOpp τ m0Simplex m0Simplex := by
  rw [phiOpp_sub_m0_eq hu hv]
  by_cases hmid : 1 / 3 ≤ τ
  · -- Subcase `τ ∈ [1/3, 1/2]`: both `τ` and `1 - τ` lie in `[1/3, 2/3]`, apply `lemma_A_full` twice!
    have hδ1 : |(0 : ℝ)| ≤ deltaStar_A τ := by rw [abs_zero]; unfold deltaStar_A; nlinarith
    have hδ2 : |(0 : ℝ)| ≤ deltaStar_A (1 - τ) := by rw [abs_zero]; unfold deltaStar_A; nlinarith
    have hA1 := lemma_A_full hτ0 (by linarith : τ ≤ 2 / 3) hδ1 hu hv
    have hA2 := lemma_A_full (by linarith : 0 ≤ 1 - τ) (by linarith : 1 - τ ≤ 2 / 3) hδ2 hu hv
    unfold slackA_with at hA1 hA2
    rw [zero_mul, sub_zero, ← phiInd_m0_eq_phiM0_A hτ0 (by linarith)] at hA1
    rw [zero_mul, sub_zero, ← phiInd_m0_eq_phiM0_A (by linarith) (by linarith)] at hA2
    have hCsum : C3_A τ + C3_A (1 - τ) ≤ 1 := by unfold C3_A; nlinarith
    have hDsum : 0 ≤ D3_A τ + D3_A (1 - τ) := by unfold D3_A; nlinarith
    have hCDsum : 1 ≤ (C3_A τ + C3_A (1 - τ)) + 4 * (D3_A τ + D3_A (1 - τ)) := by
      unfold C3_A D3_A; nlinarith
    have hdiff_nn : 0 ≤ gDiffSq u v := by unfold gDiffSq; positivity
    have hdiff_ge := gDiffSq_ge_neg_four_gInner u v
    rcases le_total 0 (gInner u v) with hg | hg <;> nlinarith
  · -- Subcase `τ ∈ [0, 1/3]`: exact `(s, t)` separation + 3-line Cauchy–Schwarz!
    push Not at hmid
    have hτ13 : τ ≤ 1 / 3 := le_of_lt hmid
    have hm0_1 : phiInd τ m0Simplex m0Simplex = τ - (3 / 4) * τ ^ 2 := by
      rw [phiInd_m0_eq_phiM0_A hτ0 (by linarith)]; rfl
    have hm0_2 : phiInd (1 - τ) m0Simplex m0Simplex = 1 / 3 := by
      unfold phiInd m0Simplex
      rw [psiInd_third_third_ge (by linarith) (by linarith)]; ring
    have hginner : gInner u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - 1 / 3 := by
      unfold gInner; nlinarith [hu.2, hv.2]
    have hsum_eq :
        (phiInd τ u v - phiInd τ m0Simplex m0Simplex)
        + (phiInd (1 - τ) u v - phiInd (1 - τ) m0Simplex m0Simplex) - gInner u v
        = (1 / 4) * (negH τ (u 0 + v 0) + negH τ (u 1 + v 1) + negH τ (u 2 + v 2))
        + (1 / 4) * (negQ τ |u 0 - v 0| + negQ τ |u 1 - v 1| + negQ τ |u 2 - v 2|) := by
      rw [hm0_1, hm0_2, hginner]
      unfold phiInd
      have hp0 := psiInd_pair_eq_negH_negQ τ (u 0) (v 0)
      have hp1 := psiInd_pair_eq_negH_negQ τ (u 1) (v 1)
      have hp2 := psiInd_pair_eq_negH_negQ τ (u 2) (v 2)
      have hsum_uv : (u 0 + v 0) + (u 1 + v 1) + (u 2 + v 2) = 2 := by linarith [hu.2, hv.2]
      nlinarith [hp0, hp1, hp2, hsum_uv]
    have hH := negH_sum_nonpos hτ0 hτ13 (s := fun i => u i + v i)
      (fun i => add_nonneg (hu.1 i) (hv.1 i)) (by linarith [hu.2, hv.2])
    have habs : ∀ i : Fin 3, |u i - v i| ≤ 1 := fun i =>
      abs_le.mpr ⟨by linarith [hu.1 i, isSimplex3_le_one hv i],
                  by linarith [hv.1 i, isSimplex3_le_one hu i]⟩
    have hQ0 := negQ_nonpos hτ0 hτ (abs_nonneg _) (habs 0)
    have hQ1 := negQ_nonpos hτ0 hτ (abs_nonneg _) (habs 1)
    have hQ2 := negQ_nonpos hτ0 hτ (abs_nonneg _) (habs 2)
    linarith

/-! ## 3. Exact Mirror Layer-Cake Lifting to `Phi_{-z}^{vm} - Phi_{-z}^{vm}(m₀) ≥ ((1 + cosh(z/2))/2) ⟨g_u, g_v⟩` -/

private lemma integral_layerCakeDensity_eq (z a b : ℝ) :
    ∫ s in a..b, layerCakeDensity z s =
      Real.exp (z * Real.cos (Real.pi * a)) - Real.exp (z * Real.cos (Real.pi * b)) := by
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun t => -Real.exp (z * Real.cos (Real.pi * t))) (layerCakeDensity z s) s := by
    intro s _
    have h1 : HasDerivAt (fun t => Real.pi * t) Real.pi s := by simpa using (hasDerivAt_id s).const_mul Real.pi
    have h2 := ((Real.hasDerivAt_cos (Real.pi * s)).comp s h1).const_mul z
    have h3 := ((Real.hasDerivAt_exp (z * Real.cos (Real.pi * s))).comp s h2).neg
    exact h3.congr_deriv (by unfold layerCakeDensity; ring)
  have hg : Continuous (layerCakeDensity z) := by unfold layerCakeDensity; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg.intervalIntegrable a b)]
  ring

private lemma half_one_add_cosh_half_eq_layerCake (z : ℝ) :
    (1 + Real.cosh (z / 2)) / 2 =
      Real.exp (-z)
      + (1 / 4 : ℝ) * (∫ s in (1 / 3 : ℝ)..(1 / 2 : ℝ), layerCakeDensity z s)
      + (3 / 4 : ℝ) * (∫ s in (1 / 2 : ℝ)..(2 / 3 : ℝ), layerCakeDensity z s)
      + (∫ s in (2 / 3 : ℝ)..(1 : ℝ), layerCakeDensity z s) := by
  rw [integral_layerCakeDensity_eq, integral_layerCakeDensity_eq, integral_layerCakeDensity_eq]
  have hc13 : Real.cos (Real.pi * (1 / 3)) = 1 / 2 := by
    rw [show Real.pi * (1 / 3) = Real.pi / 3 by ring, Real.cos_pi_div_three]
  have hc12 : Real.cos (Real.pi * (1 / 2)) = 0 := by
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hc23 : Real.cos (Real.pi * (2 / 3)) = -(1 / 2) := by
    rw [show Real.pi * (2 / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hc1 : Real.cos (Real.pi * 1) = -1 := by rw [mul_one, Real.cos_pi]
  rw [hc13, hc12, hc23, hc1, mul_zero, Real.exp_zero, Real.cosh_eq]
  have h1 : z * (1 / 2) = z / 2 := by ring
  have h2 : z * -(1 / 2) = -(z / 2) := by ring
  have h3 : z * -1 = -z := by ring
  rw [h1, h2, h3]
  ring

private lemma layerCakeDensity_mirror_symm (z s : ℝ) :
    layerCakeDensity z (1 - s) =
      Real.pi * z * Real.sin (Real.pi * s) * Real.exp (-(z * Real.cos (Real.pi * s))) := by
  unfold layerCakeDensity
  have hsin : Real.sin (Real.pi * (1 - s)) = Real.sin (Real.pi * s) := by
    rw [show Real.pi * (1 - s) = Real.pi - Real.pi * s by ring, Real.sin_pi_sub]
  have hcos : Real.cos (Real.pi * (1 - s)) = -Real.cos (Real.pi * s) := by
    rw [show Real.pi * (1 - s) = Real.pi - Real.pi * s by ring, Real.cos_pi_sub]
  rw [hsin, hcos, mul_neg]

private lemma layerCakeDensity_ge_mirror {z s : ℝ} (hz : 0 ≤ z) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) :
    0 ≤ layerCakeDensity z (1 - s) ∧ layerCakeDensity z (1 - s) ≤ layerCakeDensity z s := by
  rw [layerCakeDensity_mirror_symm]
  unfold layerCakeDensity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin : 0 ≤ Real.sin (Real.pi * s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
  have hcos : 0 ≤ Real.cos (Real.pi * s) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  refine ⟨by positivity, ?_⟩
  have hexp : Real.exp (-(z * Real.cos (Real.pi * s))) ≤ Real.exp (z * Real.cos (Real.pi * s)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

/-- **Exact Negative Von Mises Simplex Minorant (ALL `z ≥ 0`, ALL `u, v ∈ Δ₃`)**:
`Φ_{-z}^{vm}(u, v) - Φ_{-z}^{vm}(m₀, m₀) ≥ ((1 + cosh(z/2)) / 2) * ⟨g_u, g_v⟩`. -/
theorem neg_von_mises_simplex_minorant {z : ℝ} (hz : 0 ≤ z)
    {u v : Fin 3 → ℝ} (hu : IsSimplex3 u) (hv : IsSimplex3 v) :
    ((1 + Real.cosh (z / 2)) / 2) * gInner u v ≤
      phiVM (-z) u v - phiVM (-z) m0Simplex m0Simplex := by
  -- Express `phiVM (-z) u v - phiVM (-z) m0 m0` via `psiVM_neg_eq_layerCake`!
  let D : ℝ → ℝ := fun s => phiOpp s u v - phiOpp s m0Simplex m0Simplex
  have hD_cont : Continuous D := by unfold D phiOpp psiOpp psiInd m0Simplex; fun_prop
  have hg_cont : Continuous (layerCakeDensity z) := by unfold layerCakeDensity; fun_prop
  have hphi_lc : phiVM (-z) u v - phiVM (-z) m0Simplex m0Simplex =
      Real.exp (-z) * gInner u v + ∫ s in (0 : ℝ)..(1 : ℝ), layerCakeDensity z s * D s := by
    have hu0 := psiVM_neg_eq_layerCake hz (hu.1 0) (isSimplex3_le_one hu 0) (hv.1 0) (isSimplex3_le_one hv 0)
    have hu1 := psiVM_neg_eq_layerCake hz (hu.1 1) (isSimplex3_le_one hu 1) (hv.1 1) (isSimplex3_le_one hv 1)
    have hu2 := psiVM_neg_eq_layerCake hz (hu.1 2) (isSimplex3_le_one hu 2) (hv.1 2) (isSimplex3_le_one hv 2)
    have h13 := psiVM_neg_eq_layerCake hz (a := 1 / 3) (b := 1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hpsi_c : ∀ a b : ℝ, Continuous (fun s => layerCakeDensity z s * (a * b - psiInd (1 - s) a b)) :=
      fun a b => by unfold psiInd; fun_prop
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun s => layerCakeDensity z s * (a * b - psiInd (1 - s) a b)) volume 0 1 :=
      fun a b => (hpsi_c a b).intervalIntegrable 0 1
    have hginner : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - 3 * (1 / 3 * (1 / 3)) = gInner u v := by
      unfold gInner; nlinarith [hu.2, hv.2]
    have hexp : (fun s => layerCakeDensity z s * D s) =
        fun s =>
          layerCakeDensity z s * (u 0 * v 0 - psiInd (1 - s) (u 0) (v 0))
          + layerCakeDensity z s * (u 1 * v 1 - psiInd (1 - s) (u 1) (v 1))
          + layerCakeDensity z s * (u 2 * v 2 - psiInd (1 - s) (u 2) (v 2))
          - 3 * (layerCakeDensity z s * (1 / 3 * (1 / 3) - psiInd (1 - s) (1 / 3) (1 / 3))) := by
      funext s; unfold D phiOpp psiOpp m0Simplex; ring
    rw [hexp,
        intervalIntegral.integral_sub (((hint _ _).add (hint _ _)).add (hint _ _)) ((hint _ _).const_mul 3),
        intervalIntegral.integral_add ((hint _ _).add (hint _ _)) (hint _ _),
        intervalIntegral.integral_add (hint _ _) (hint _ _),
        intervalIntegral.integral_const_mul]
    rw [phiVM_m0]
    unfold phiVM
    rw [hu0, hu1, hu2, h13, ← hginner]
    ring
  rw [hphi_lc, half_one_add_cosh_half_eq_layerCake z]
  -- Split `∫_0^1 g_z(s) D(s) ds` into four intervals `[0, 1/3], [1/3, 1/2], [1/2, 2/3], [2/3, 1]`
  -- and pair `[0, 1/3]` with `[2/3, 1]` and `[1/3, 1/2]` with `[1/2, 2/3]` via `s ↦ 1 - s`!
  have hgD : ∀ a b : ℝ, IntervalIntegrable (fun s => layerCakeDensity z s * D s) volume a b :=
    fun a b => (hg_cont.mul hD_cont).intervalIntegrable a b
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals (hgD 0 (1 / 3)) (hgD (1 / 3) (1 / 2))
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hgD 0 (1 / 2)) (hgD (1 / 2) (2 / 3))
  have hsp3 := intervalIntegral.integral_add_adjacent_intervals (hgD 0 (2 / 3)) (hgD (2 / 3) 1)
  -- Mirror substitutions `s ↦ 1 - s` on `[2/3, 1]` and `[1/2, 2/3]`:
  have hmir1 : ∫ s in (2 / 3 : ℝ)..(1 : ℝ), layerCakeDensity z s * D s =
      ∫ s in (0 : ℝ)..(1 / 3 : ℝ), layerCakeDensity z (1 - s) * D (1 - s) := by
    have h := intervalIntegral.integral_comp_sub_left (fun s => layerCakeDensity z s * D s) (1 : ℝ) (a := (0 : ℝ)) (b := (1 / 3 : ℝ))
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, sub_zero] at h
    exact h.symm
  have hmir1_g : ∫ s in (2 / 3 : ℝ)..(1 : ℝ), layerCakeDensity z s =
      ∫ s in (0 : ℝ)..(1 / 3 : ℝ), layerCakeDensity z (1 - s) := by
    have h := intervalIntegral.integral_comp_sub_left (layerCakeDensity z) (1 : ℝ) (a := (0 : ℝ)) (b := (1 / 3 : ℝ))
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, sub_zero] at h
    exact h.symm
  have hmir2 : ∫ s in (1 / 2 : ℝ)..(2 / 3 : ℝ), layerCakeDensity z s * D s =
      ∫ s in (1 / 3 : ℝ)..(1 / 2 : ℝ), layerCakeDensity z (1 - s) * D (1 - s) := by
    have h := intervalIntegral.integral_comp_sub_left (fun s => layerCakeDensity z s * D s) (1 : ℝ) (a := (1 / 3 : ℝ)) (b := (1 / 2 : ℝ))
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h
    exact h.symm
  have hmir2_g : ∫ s in (1 / 2 : ℝ)..(2 / 3 : ℝ), layerCakeDensity z s =
      ∫ s in (1 / 3 : ℝ)..(1 / 2 : ℝ), layerCakeDensity z (1 - s) := by
    have h := intervalIntegral.integral_comp_sub_left (layerCakeDensity z) (1 : ℝ) (a := (1 / 3 : ℝ)) (b := (1 / 2 : ℝ))
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h
    exact h.symm
  -- Pair 1 (`[0, 1/3]`): `g(s) D(s) + g(1-s) (D(1-s) - G) ≥ 0`
  have hpair1 : 0 ≤ (∫ s in (0 : ℝ)..(1 / 3 : ℝ), layerCakeDensity z s * D s)
      + (∫ s in (0 : ℝ)..(1 / 3 : ℝ), layerCakeDensity z (1 - s) * D (1 - s))
      - (∫ s in (0 : ℝ)..(1 / 3 : ℝ), layerCakeDensity z (1 - s)) * gInner u v := by
    have hcomb : (∫ s in (0 : ℝ)..(1 / 3 : ℝ), layerCakeDensity z s * D s)
        + (∫ s in (0 : ℝ)..(1 / 3 : ℝ), layerCakeDensity z (1 - s) * D (1 - s))
        - (∫ s in (0 : ℝ)..(1 / 3 : ℝ), layerCakeDensity z (1 - s)) * gInner u v
        = ∫ s in (0 : ℝ)..(1 / 3 : ℝ),
            (layerCakeDensity z s * D s + layerCakeDensity z (1 - s) * (D (1 - s) - gInner u v)) := by
      have hi1 : IntervalIntegrable (fun s => layerCakeDensity z s * D s) volume 0 (1 / 3) :=
        (hg_cont.mul hD_cont).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun s => layerCakeDensity z (1 - s) * D (1 - s)) volume 0 (1 / 3) :=
        ((hg_cont.comp (continuous_const.sub continuous_id)).mul (hD_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun s => layerCakeDensity z (1 - s) * gInner u v) volume 0 (1 / 3) :=
        ((hg_cont.comp (continuous_const.sub continuous_id)).mul continuous_const).intervalIntegrable _ _
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add hi1 hi2,
          ← intervalIntegral.integral_sub (hi1.add hi2) hi3]
      refine intervalIntegral.integral_congr fun s _ => by ring
    rw [hcomb]
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro s hs
    have hmir := layerCakeDensity_ge_mirror hz hs.1 (by linarith [hs.2])
    have hDs_nn : 0 ≤ D s := by
      dsimp only [D]
      rw [phiOpp_m0_zero hs.1 hs.2, sub_zero]
      exact phiOpp_nonneg hs.1 (by linarith [hs.2]) hu hv
    have hI1 := neg_lemma_I1 hs.1 (by linarith [hs.2]) hu hv
    have hD1ms : D (1 - s) - gInner u v = -(phiInd s u v - phiInd s m0Simplex m0Simplex) := by
      dsimp only [D]
      rw [phiOpp_sub_m0_eq hu hv]
      have : 1 - (1 - s) = s := by ring
      rw [this]; ring
    have hsum_nn : 0 ≤ D s + (D (1 - s) - gInner u v) := by
      rw [hD1ms]; dsimp only [D]; linarith
    -- `g(s) D(s) + g(1-s) (D(1-s) - G) = (g(s) - g(1-s)) D(s) + g(1-s) (D(s) + D(1-s) - G) ≥ 0`!
    nlinarith
  -- Pair 2 (`[1/3, 1/2]`): `g(s) (D(s) - G/4) + g(1-s) (D(1-s) - 3G/4) ≥ 0`
  have hpair2 : 0 ≤ (∫ s in (1 / 3 : ℝ)..(1 / 2 : ℝ), layerCakeDensity z s * D s)
      + (∫ s in (1 / 3 : ℝ)..(1 / 2 : ℝ), layerCakeDensity z (1 - s) * D (1 - s))
      - (1 / 4 : ℝ) * (∫ s in (1 / 3 : ℝ)..(1 / 2 : ℝ), layerCakeDensity z s) * gInner u v
      - (3 / 4 : ℝ) * (∫ s in (1 / 3 : ℝ)..(1 / 2 : ℝ), layerCakeDensity z (1 - s)) * gInner u v := by
    have hcomb : (∫ s in (1 / 3 : ℝ)..(1 / 2 : ℝ), layerCakeDensity z s * D s)
        + (∫ s in (1 / 3 : ℝ)..(1 / 2 : ℝ), layerCakeDensity z (1 - s) * D (1 - s))
        - (1 / 4 : ℝ) * (∫ s in (1 / 3 : ℝ)..(1 / 2 : ℝ), layerCakeDensity z s) * gInner u v
        - (3 / 4 : ℝ) * (∫ s in (1 / 3 : ℝ)..(1 / 2 : ℝ), layerCakeDensity z (1 - s)) * gInner u v
        = ∫ s in (1 / 3 : ℝ)..(1 / 2 : ℝ),
            (layerCakeDensity z s * (D s - (1 / 4) * gInner u v)
              + layerCakeDensity z (1 - s) * (D (1 - s) - (3 / 4) * gInner u v)) := by
      have hi1 : IntervalIntegrable (fun s => layerCakeDensity z s * D s) volume (1 / 3) (1 / 2) :=
        (hg_cont.mul hD_cont).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun s => layerCakeDensity z (1 - s) * D (1 - s)) volume (1 / 3) (1 / 2) :=
        ((hg_cont.comp (continuous_const.sub continuous_id)).mul (hD_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun s => (1 / 4 : ℝ) * gInner u v * layerCakeDensity z s) volume (1 / 3) (1 / 2) :=
        (continuous_const.mul hg_cont).intervalIntegrable _ _
      have hi4 : IntervalIntegrable (fun s => (3 / 4 : ℝ) * gInner u v * layerCakeDensity z (1 - s)) volume (1 / 3) (1 / 2) :=
        (continuous_const.mul (hg_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
      have hm3 : (1 / 4 : ℝ) * (∫ s in (1 / 3 : ℝ)..(1 / 2 : ℝ), layerCakeDensity z s) * gInner u v =
          ∫ s in (1 / 3 : ℝ)..(1 / 2 : ℝ), (1 / 4 : ℝ) * gInner u v * layerCakeDensity z s := by
        rw [intervalIntegral.integral_const_mul]; ring
      have hm4 : (3 / 4 : ℝ) * (∫ s in (1 / 3 : ℝ)..(1 / 2 : ℝ), layerCakeDensity z (1 - s)) * gInner u v =
          ∫ s in (1 / 3 : ℝ)..(1 / 2 : ℝ), (3 / 4 : ℝ) * gInner u v * layerCakeDensity z (1 - s) := by
        rw [intervalIntegral.integral_const_mul]; ring
      rw [hm3, hm4, ← intervalIntegral.integral_add hi1 hi2,
          ← intervalIntegral.integral_sub (hi1.add hi2) hi3,
          ← intervalIntegral.integral_sub ((hi1.add hi2).sub hi3) hi4]
      refine intervalIntegral.integral_congr fun s _ => by ring
    rw [hcomb]
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro s hs
    have hmir := layerCakeDensity_ge_mirror hz (by linarith [hs.1]) hs.2
    have hI2 := neg_lemma_I2 hs.1 hs.2 hu hv
    have hI1 := neg_lemma_I1 (by linarith [hs.1]) hs.2 hu hv
    have hD1ms : D (1 - s) = gInner u v - (phiInd s u v - phiInd s m0Simplex m0Simplex) := by
      dsimp only [D]
      rw [phiOpp_sub_m0_eq hu hv]
      have : 1 - (1 - s) = s := by ring
      rw [this]
    have hsum_nn : 0 ≤ (D s - (1 / 4) * gInner u v) + (D (1 - s) - (3 / 4) * gInner u v) := by
      rw [hD1ms]; dsimp only [D]; linarith
    have hfirst_nn : 0 ≤ D s - (1 / 4) * gInner u v := by dsimp only [D]; linarith
    nlinarith
  rw [hmir1] at hsp3
  rw [hmir2] at hsp2
  rw [hmir1_g, hmir2_g]
  nlinarith [hsp1, hsp2, hsp3, hpair1, hpair2]

/-! ## 4. Unconditional PSD Power-Series Integration for ALL `ρ ∈ (-1, 0)` -/

private lemma one_le_cosh_real (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hprod : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [sq_nonneg (Real.exp x - 1), hprod]

private lemma measurable_rayleighWeight' : Measurable rayleighWeight := by
  unfold rayleighWeight; fun_prop

private lemma isFiniteMeasure_rayleighMeas' : IsFiniteMeasure rayleighMeas := by
  refine isFiniteMeasure_withDensity ?_
  have hint : IntegrableOn rayleighWeight (Set.Ioi (0 : ℝ)) := by
    have h1 := (integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num) (show (-1 : ℝ) < (1 : ℝ) by norm_num)).integrableOn (s := Set.Ioi 0)
    refine h1.congr_fun (fun r _ => ?_) measurableSet_Ioi
    dsimp only; unfold rayleighWeight; rw [Real.rpow_one, show -(1 / 2 : ℝ) * r ^ 2 = -r ^ 2 / 2 by ring]
  have hlt := ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by
      unfold rayleighWeight; exact mul_nonneg (le_of_lt hr) (le_of_lt (Real.exp_pos _)))
  rw [← hlt]; exact ENNReal.ofReal_ne_top

private lemma integrable_finset_sum_neg {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]; exact ha_int.add hs_int

private lemma integral_finset_sum_neg {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_neg s hs_int
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun, integral_add ha_int hsum_int, Finset.sum_insert ha, ih hs_int]

private lemma cosh_eq_tsum_even (x : ℝ) :
    Real.cosh x = ∑' m : ℕ, x ^ (2 * m) / ((2 * m).factorial : ℝ) := by
  have h1 : Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have h2 : Real.exp (-x) = ∑' n : ℕ, (-x) ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hs1 : Summable (fun n : ℕ => x ^ n / (n.factorial : ℝ)) := Real.summable_pow_div_factorial x
  have hs2 : Summable (fun n : ℕ => (-x) ^ n / (n.factorial : ℝ)) := Real.summable_pow_div_factorial (-x)
  have hsum : Real.cosh x = ∑' n : ℕ, (x ^ n + (-x) ^ n) / (2 * (n.factorial : ℝ)) := by
    rw [Real.cosh_eq, h1, h2, ← hs1.tsum_add hs2, ← tsum_div_const]
    refine tsum_congr fun n => by ring
  rw [hsum]
  have hodd : ∀ n : ℕ, Odd n → (x ^ n + (-x) ^ n) / (2 * (n.factorial : ℝ)) = 0 := by
    rintro n ⟨k, rfl⟩
    rw [Odd.neg_pow ⟨k, rfl⟩]; ring
  have heven_eq : ∀ m : ℕ, (x ^ (2 * m) + (-x) ^ (2 * m)) / (2 * ((2 * m).factorial : ℝ)) =
      x ^ (2 * m) / ((2 * m).factorial : ℝ) := by
    intro m
    rw [Even.neg_pow ⟨m, by omega⟩]; ring
  have htsum_even := tsum_eq_tsum_of_ne_zero_bij
    (f := fun n : ℕ => (x ^ n + (-x) ^ n) / (2 * (n.factorial : ℝ)))
    (g := fun m : ℕ => x ^ (2 * m) / ((2 * m).factorial : ℝ))
    (i := fun m => 2 * m.1)
    (fun m1 m2 h => by dsimp only at h; exact Subtype.ext (by omega))
    (fun n hn => by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd_n
      · refine ⟨⟨m, ?_⟩, by dsimp only; omega⟩
        simp only [Function.mem_support, ne_eq] at hn ⊢
        rw [← two_mul] at hn
        rwa [heven_eq m] at hn
      · exact absurd (hodd n hodd_n) hn)
    (fun m => heven_eq m.1)
  exact htsum_even

private lemma integrable_pow_rayleigh_neg {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun r : ℝ => r ^ k * Real.exp (-c * r ^ 2)) rayleighMeas := by
  unfold rayleighMeas
  rw [integrable_withDensity_iff
      (measurable_rayleighWeight'.ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h1 : Integrable (fun r : ℝ => r ^ (k + 1) * Real.exp (-(c + 1 / 2) * r ^ 2)) (volume.restrict (Set.Ioi 0)) := by
    have hbase := (integrable_rpow_mul_exp_neg_mul_sq (show 0 < c + 1 / 2 by linarith)
      (show (-1 : ℝ) < ((k + 1 : ℕ) : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)])).integrableOn (s := Set.Ioi 0)
    refine hbase.congr_fun (fun r _ => ?_) measurableSet_Ioi
    dsimp only; rw [Real.rpow_natCast]
  refine h1.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 < r := hr
  unfold rayleighWeight
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hexp : Real.exp (-c * r ^ 2) * Real.exp (-r ^ 2 / 2) = Real.exp (-(c + 1 / 2) * r ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc r ^ (k + 1) * Real.exp (-(c + 1 / 2) * r ^ 2)
      = (r ^ k * r) * (Real.exp (-c * r ^ 2) * Real.exp (-r ^ 2 / 2)) := by rw [pow_succ, hexp]
    _ = r ^ k * Real.exp (-c * r ^ 2) * (r * Real.exp (-r ^ 2 / 2)) := by ring

/-- Continuity of the circular Von Mises overlap `psiVM z a b` in all three arguments `(z, a, b)`. -/
theorem continuous_psiVM : Continuous (fun t : (ℝ × ℝ) × ℝ => psiVM t.1.1 t.1.2 t.2) := by
  have hinner : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
      ∫ y in (-q.1.2 / 2)..(q.1.2 / 2), Real.exp (q.1.1.1 * Real.cos (2 * Real.pi * (q.2 - y)))) := by
    have hsub : (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
        ∫ y in (-q.1.2 / 2)..(q.1.2 / 2), Real.exp (q.1.1.1 * Real.cos (2 * Real.pi * (q.2 - y)))) =
        fun q =>
          (∫ y in (0 : ℝ)..(q.1.2 / 2), Real.exp (q.1.1.1 * Real.cos (2 * Real.pi * (q.2 - y))))
          - (∫ y in (0 : ℝ)..(-q.1.2 / 2), Real.exp (q.1.1.1 * Real.cos (2 * Real.pi * (q.2 - y)))) := by
      funext q
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun y => Real.exp (q.1.1.1 * Real.cos (2 * Real.pi * (q.2 - y)))).intervalIntegrable (μ := volume) (-q.1.2 / 2) 0)
        ((by fun_prop : Continuous fun y => Real.exp (q.1.1.1 * Real.cos (2 * Real.pi * (q.2 - y)))).intervalIntegrable (μ := volume) 0 (q.1.2 / 2))
      rw [intervalIntegral.integral_symm 0 (-q.1.2 / 2)] at h1
      linarith
    rw [hsub]
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
        (f := fun (q : ((ℝ × ℝ) × ℝ) × ℝ) (y : ℝ) => Real.exp (q.1.1.1 * Real.cos (2 * Real.pi * (q.2 - y))))
        (by fun_prop) (by fun_prop)).sub
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
        (f := fun (q : ((ℝ × ℝ) × ℝ) × ℝ) (y : ℝ) => Real.exp (q.1.1.1 * Real.cos (2 * Real.pi * (q.2 - y))))
        (by fun_prop) (by fun_prop))
  have houter : (fun t : (ℝ × ℝ) × ℝ => psiVM t.1.1 t.1.2 t.2) =
      fun t =>
        (∫ x in (0 : ℝ)..(t.1.2 / 2),
          ∫ y in (-t.2 / 2)..(t.2 / 2), Real.exp (t.1.1 * Real.cos (2 * Real.pi * (x - y))))
        - (∫ x in (0 : ℝ)..(-t.1.2 / 2),
          ∫ y in (-t.2 / 2)..(t.2 / 2), Real.exp (t.1.1 * Real.cos (2 * Real.pi * (x - y)))) := by
    funext t; unfold psiVM
    have hc : Continuous (fun x : ℝ => ∫ y in (-t.2 / 2)..(t.2 / 2), Real.exp (t.1.1 * Real.cos (2 * Real.pi * (x - y)))) :=
      hinner.comp (continuous_const.prodMk continuous_id)
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-t.1.2 / 2) 0) (hc.intervalIntegrable (μ := volume) 0 (t.1.2 / 2))
    rw [intervalIntegral.integral_symm 0 (-t.1.2 / 2)] at h1
    linarith
  rw [houter]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume) hinner (by fun_prop)).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume) hinner (by fun_prop))

/-- **Unconditional PSD Radial Theorem for ALL `ρ ∈ (-1, 0)` (ZERO Quadrature, ZERO Balance Needed!)**:
For EVERY `ρ ∈ (-1, 0)` and EVERY measurable simplex profile `L : ℝ → Fin 3 → ℝ`
(`∀ r > 0, IsSimplex3 (L r)`), the circularly symmetrized negative-correlation noise stability
`R_{3, ρ}[L]` is globally minimized by the balanced standard simplex `L ≡ (1/3, 1/3, 1/3)`! -/
theorem plurality_q3_neg_rho_radial_all
    {ρ : ℝ} (hρ_lo : -1 < ρ) (hρ_hi : ρ < 0)
    {L : ℝ → Fin 3 → ℝ}
    (hL_meas : ∀ i : Fin 3, AEStronglyMeasurable (fun r => L r i) rayleighMeas)
    (hL_simp : ∀ r : ℝ, 0 < r → IsSimplex3 (L r)) :
    0 ≤ ∫ p : ℝ × ℝ,
          W_ou (-ρ) p.1 p.2 *
            (phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2)
             - phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) m0Simplex m0Simplex)
        ∂(rayleighMeas.prod rayleighMeas) := by
  have : IsFiniteMeasure rayleighMeas := isFiniteMeasure_rayleighMeas'
  set α : ℝ := -ρ
  have hα0 : 0 < α := by linarith
  have hα1 : α < 1 := by linarith
  have hs2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hα2 : α ^ 2 = ρ ^ 2 := by simp only [α]; ring
  let g : Fin 3 → ℝ → ℝ := fun i r => L r i - 1 / 3
  -- Notice `W_ou α r s = exp(-α^2 (r^2 + s^2) / (2 (1 - α^2))) / (1 - α^2)`!
  -- And `ρ * r * s / (1 - ρ^2) = -(α * r * s / (1 - ρ^2))`!
  let z_fn : ℝ → ℝ → ℝ := fun r s => α * r * s / (1 - ρ ^ 2)
  have hz_neg : ∀ r s : ℝ, ρ * r * s / (1 - ρ ^ 2) = -(z_fn r s) := by
    intro r s; simp only [z_fn, α]; ring
  have hW_nn : ∀ r s : ℝ, 0 ≤ W_ou α r s := fun r s => by
    unfold W_ou; rw [hα2]; positivity
  -- Step 1: Lower bound pointwise by `W_ou α r s * ((1 + cosh(z/2))/2) * gInner (L r) (L s)`!
  have hdom_integrable : Integrable (fun p : ℝ × ℝ =>
      W_ou α p.1 p.2 * Real.exp (z_fn p.1 p.2)) (rayleighMeas.prod rayleighMeas) := by
    -- `W_ou α r s * exp(α r s / (1 - ρ^2)) ≤ (1 / (1 - ρ^2)) * exp(-α^2(r^2+s^2)/(2 s2) + α(r^2+s^2)/(2 s2))`
    -- Wait: against `rayleighMeas × rayleighMeas`, there is ALSO `exp(-(r^2+s^2)/2)`!
    -- Total exponent is `-(1 + α^2 - α) (r^2 + s^2) / (2 (1 - α^2))` — wait:
    -- `-(r^2+s^2)/2 - α^2(r^2+s^2)/(2 s2) + α(r^2+s^2)/(2 s2) = -(1 - α)/(2(1-α^2)) (r^2+s^2)` — STRICTLY NEGATIVE!
    -- Specifically, `W_ou α r s * exp(z_fn r s) ≤ (1/(1-ρ^2)) * exp((α - α^2)/(2(1-ρ^2)) * r^2) * exp((α - α^2)/(2(1-ρ^2)) * s^2)`!
    -- Since `(α - α^2)/(2(1-ρ^2)) = α / (2(1+α)) < 1/4 < 1/2`, multiplying by `r * exp(-r^2/2)` leaves `exp(-(1/2 - α/(2(1+α))) r^2) = exp(-1/(2(1+α)) r^2)`!
    let c0 : ℝ := 1 / (2 * (1 + α))
    have hc0 : 0 < c0 := by positivity
    have h1d : Integrable (fun r : ℝ => Real.exp ((α - α ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2)) rayleighMeas := by
      unfold rayleighMeas
      rw [integrable_withDensity_iff
          (measurable_rayleighWeight'.ennreal_ofReal)
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hpos : Integrable (fun r : ℝ => r * Real.exp (-c0 * r ^ 2)) (volume.restrict (Set.Ioi 0)) := by
        have hb := (integrable_rpow_mul_exp_neg_mul_sq hc0 (show (-1 : ℝ) < (1 : ℝ) by norm_num)).integrableOn (s := Set.Ioi 0)
        refine hb.congr_fun (fun r _ => by dsimp only; rw [Real.rpow_one]) measurableSet_Ioi
      refine hpos.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      unfold rayleighWeight
      rw [ENNReal.toReal_ofReal (by positivity)]
      have hexp : Real.exp ((α - α ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2) * Real.exp (-r ^ 2 / 2) =
          Real.exp (-c0 * r ^ 2) := by
        rw [← Real.exp_add]; congr 1
        simp only [c0, ← hα2]
        have h1a : 1 - α ^ 2 = (1 - α) * (1 + α) := by ring
        have hne1 : 1 - α ≠ 0 := by linarith
        have hne2 : 1 + α ≠ 0 := by linarith
        rw [h1a]; field_simp [hne1, hne2]; ring
      calc r * Real.exp (-c0 * r ^ 2)
          = r * (Real.exp ((α - α ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2) * Real.exp (-r ^ 2 / 2)) := by rw [hexp]
        _ = Real.exp ((α - α ^ 2) / (2 * (1 - ρ ^ 2)) * r ^ 2) * (r * Real.exp (-r ^ 2 / 2)) := by ring
    have hprod := (h1d.mul_prod h1d).const_mul (1 / (1 - ρ ^ 2))
    refine hprod.mono' (by unfold W_ou z_fn; fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW_nn p.1 p.2) (le_of_lt (Real.exp_pos _)))]
    unfold W_ou z_fn
    have hle : -(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) + α * p.1 * p.2 / (1 - ρ ^ 2) ≤
        (α - α ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2 + (α - α ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2 := by
      have hsq : 0 ≤ α * (p.1 - p.2) ^ 2 / (2 * (1 - ρ ^ 2)) := by positivity
      have heq : (α - α ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2 + (α - α ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2
          - (-(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) + α * p.1 * p.2 / (1 - ρ ^ 2))
          = α * (p.1 - p.2) ^ 2 / (2 * (1 - ρ ^ 2)) := by
        rw [← hα2]; field_simp [ne_of_gt hs2]; ring
      linarith
    calc Real.exp (-α ^ 2 * (p.1 ^ 2 + p.2 ^ 2) / (2 * (1 - α ^ 2))) / (1 - α ^ 2) * Real.exp (α * p.1 * p.2 / (1 - ρ ^ 2))
        = (1 / (1 - ρ ^ 2)) * Real.exp (-(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) + α * p.1 * p.2 / (1 - ρ ^ 2)) := by
          rw [hα2, Real.exp_add, show -(ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * (1 - ρ ^ 2)) = -ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2) / (2 * (1 - ρ ^ 2)) by ring]; ring
      _ ≤ (1 / (1 - ρ ^ 2)) * Real.exp ((α - α ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2 + (α - α ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity)
      _ = (1 / (1 - ρ ^ 2)) * (Real.exp ((α - α ^ 2) / (2 * (1 - ρ ^ 2)) * p.1 ^ 2) * Real.exp ((α - α ^ 2) / (2 * (1 - ρ ^ 2)) * p.2 ^ 2)) := by
          rw [Real.exp_add]
  -- Check `rayleighMeas` is supported on `Ioi 0`:
  have hpos_ae : ∀ᵐ r ∂rayleighMeas, 0 < r := by
    unfold rayleighMeas
    exact ae_iff.mpr (withDensity_absolutelyContinuous _ _ (ae_iff.mp (ae_restrict_mem measurableSet_Ioi)))
  have hpos_prod_ae : ∀ᵐ p : ℝ × ℝ ∂(rayleighMeas.prod rayleighMeas), 0 < p.1 ∧ 0 < p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hpos_ae).and (Measure.quasiMeasurePreserving_snd.ae hpos_ae)
  -- Step 2: Check integrability of LHS and RHS (both bounded by `6 * W_ou α p.1 p.2 * exp(z_fn p.1 p.2)`)!
  have hpsiVM_le : ∀ z a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      0 ≤ psiVM z a b ∧ psiVM z a b ≤ Real.exp |z| := by
    intro z a b ha0 ha1 hb0 hb1
    unfold psiVM
    have ha_le : -a / 2 ≤ a / 2 := by linarith
    have hb_le : -b / 2 ≤ b / 2 := by linarith
    constructor
    · apply intervalIntegral.integral_nonneg ha_le; intro x _
      apply intervalIntegral.integral_nonneg hb_le; intro y _
      exact le_of_lt (Real.exp_pos _)
    · have hinner : ∀ x : ℝ, ∫ y in (-b / 2)..(b / 2), Real.exp (z * Real.cos (2 * Real.pi * (x - y))) ≤ Real.exp |z| := by
        intro x
        calc ∫ y in (-b / 2)..(b / 2), Real.exp (z * Real.cos (2 * Real.pi * (x - y)))
            ≤ ∫ _ in (-b / 2)..(b / 2), Real.exp |z| := by
              apply intervalIntegral.integral_mono_on hb_le ((by fun_prop : Continuous _).intervalIntegrable _ _)
                intervalIntegrable_const
              intro y _
              apply Real.exp_le_exp.mpr
              exact le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
          _ = b * Real.exp |z| := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ ≤ 1 * Real.exp |z| := mul_le_mul_of_nonneg_right hb1 (le_of_lt (Real.exp_pos _))
          _ = Real.exp |z| := one_mul _
      calc ∫ x in (-a / 2)..(a / 2), ∫ y in (-b / 2)..(b / 2), Real.exp (z * Real.cos (2 * Real.pi * (x - y)))
          ≤ ∫ _ in (-a / 2)..(a / 2), Real.exp |z| := by
            apply intervalIntegral.integral_mono_on ha_le
            · -- continuity of inner integral
              have hcont : Continuous (fun x : ℝ => ∫ y in (-b / 2)..(b / 2), Real.exp (z * Real.cos (2 * Real.pi * (x - y)))) := by
                have h2 : Continuous (fun p : ℝ × ℝ => Real.exp (z * Real.cos (2 * Real.pi * (p.1 - p.2)))) := by fun_prop
                exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 (-b / 2) (b / 2)
              exact hcont.intervalIntegrable _ _
            · exact intervalIntegrable_const
            · intro x _; exact hinner x
        _ = a * Real.exp |z| := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ 1 * Real.exp |z| := mul_le_mul_of_nonneg_right ha1 (le_of_lt (Real.exp_pos _))
        _ = Real.exp |z| := one_mul _
  have hpsiVM_cont : Continuous (fun t : (ℝ × ℝ) × ℝ => psiVM t.1.1 t.1.2 t.2) := continuous_psiVM
  -- Step 3: Integrability of LHS and RHS
  have hLHS_int : Integrable (fun p : ℝ × ℝ =>
      W_ou α p.1 p.2 *
        (phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2)
         - phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) m0Simplex m0Simplex))
      (rayleighMeas.prod rayleighMeas) := by
    have hL_fst : ∀ i, AEStronglyMeasurable (fun p : ℝ × ℝ => L p.1 i) (rayleighMeas.prod rayleighMeas) :=
      fun i => (hL_meas i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hL_snd : ∀ i, AEStronglyMeasurable (fun p : ℝ × ℝ => L p.2 i) (rayleighMeas.prod rayleighMeas) :=
      fun i => (hL_meas i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hz_m : AEStronglyMeasurable (fun p : ℝ × ℝ => ρ * p.1 * p.2 / (1 - ρ ^ 2)) (rayleighMeas.prod rayleighMeas) :=
      (by fun_prop : Continuous _).aestronglyMeasurable
    have hpsi_m : ∀ i, AEStronglyMeasurable (fun p : ℝ × ℝ => psiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1 i) (L p.2 i))
        (rayleighMeas.prod rayleighMeas) := fun i =>
      hpsiVM_cont.comp_aestronglyMeasurable ((hz_m.prodMk (hL_fst i)).prodMk (hL_snd i))
    have hm0_m : AEStronglyMeasurable (fun p : ℝ × ℝ => phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) m0Simplex m0Simplex)
        (rayleighMeas.prod rayleighMeas) := by
      simp_rw [phiVM_m0]
      exact (hpsiVM_cont.comp_aestronglyMeasurable ((hz_m.prodMk aestronglyMeasurable_const).prodMk aestronglyMeasurable_const)).const_mul 3
    have hm_all : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        W_ou α p.1 p.2 *
          (phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2)
           - phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) m0Simplex m0Simplex))
        (rayleighMeas.prod rayleighMeas) :=
      ((by unfold W_ou; fun_prop : Continuous _).aestronglyMeasurable).mul
        ((((hpsi_m 0).add (hpsi_m 1)).add (hpsi_m 2)).sub hm0_m)
    refine (hdom_integrable.const_mul 6).mono' hm_all ?_
    filter_upwards [hpos_prod_ae] with p hp
    have hp1 : 0 < p.1 := hp.1
    have hp2 : 0 < p.2 := hp.2
    have hu := hL_simp p.1 hp1
    have hv := hL_simp p.2 hp2
    have hznn : 0 ≤ z_fn p.1 p.2 := by simp only [z_fn]; positivity
    have habs_z : |ρ * p.1 * p.2 / (1 - ρ ^ 2)| = z_fn p.1 p.2 := by
      rw [hz_neg, abs_neg, abs_of_nonneg hznn]
    have hb_u := fun i => hpsiVM_le (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1 i) (L p.2 i)
      (hu.1 i) (isSimplex3_le_one hu i) (hv.1 i) (isSimplex3_le_one hv i)
    have hb_m := hpsiVM_le (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (1 / 3) (1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_nn p.1 p.2)]
    have hdiff_le : |phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2)
        - phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) m0Simplex m0Simplex| ≤ 6 * Real.exp (z_fn p.1 p.2) := by
      rw [phiVM_m0]; unfold phiVM
      have h1 := hb_u 0; have h2 := hb_u 1; have h3 := hb_u 2
      rw [habs_z] at h1 h2 h3 hb_m
      rw [abs_le]; constructor <;> linarith
    calc W_ou α p.1 p.2 * |phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) (L p.1) (L p.2)
          - phiVM (ρ * p.1 * p.2 / (1 - ρ ^ 2)) m0Simplex m0Simplex|
        ≤ W_ou α p.1 p.2 * (6 * Real.exp (z_fn p.1 p.2)) :=
          mul_le_mul_of_nonneg_left hdiff_le (hW_nn p.1 p.2)
      _ = 6 * (W_ou α p.1 p.2 * Real.exp (z_fn p.1 p.2)) := by ring
  have hRHS_int : Integrable (fun p : ℝ × ℝ =>
      W_ou α p.1 p.2 * ((1 + Real.cosh (z_fn p.1 p.2 / 2)) / 2) * gInner (L p.1) (L p.2))
      (rayleighMeas.prod rayleighMeas) := by
    have hL_fst : ∀ i, AEStronglyMeasurable (fun p : ℝ × ℝ => L p.1 i - 1 / 3) (rayleighMeas.prod rayleighMeas) :=
      fun i => ((hL_meas i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub aestronglyMeasurable_const
    have hL_snd : ∀ i, AEStronglyMeasurable (fun p : ℝ × ℝ => L p.2 i - 1 / 3) (rayleighMeas.prod rayleighMeas) :=
      fun i => ((hL_meas i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub aestronglyMeasurable_const
    have hm_g : AEStronglyMeasurable (fun p : ℝ × ℝ => gInner (L p.1) (L p.2)) (rayleighMeas.prod rayleighMeas) := by
      unfold gInner
      exact (((hL_fst 0).mul (hL_snd 0)).add ((hL_fst 1).mul (hL_snd 1))).add ((hL_fst 2).mul (hL_snd 2))
    have hm_all : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        W_ou α p.1 p.2 * ((1 + Real.cosh (z_fn p.1 p.2 / 2)) / 2) * gInner (L p.1) (L p.2))
        (rayleighMeas.prod rayleighMeas) :=
      ((by unfold W_ou z_fn; fun_prop : Continuous _).aestronglyMeasurable).mul hm_g
    refine (hdom_integrable.const_mul 3).mono' hm_all ?_
    filter_upwards [hpos_prod_ae] with p hp
    have hp1 : 0 < p.1 := hp.1
    have hp2 : 0 < p.2 := hp.2
    have hu := hL_simp p.1 hp1
    have hv := hL_simp p.2 hp2
    have hznn : 0 ≤ z_fn p.1 p.2 := by simp only [z_fn]; positivity
    have hcosh_le : (1 + Real.cosh (z_fn p.1 p.2 / 2)) / 2 ≤ Real.exp (z_fn p.1 p.2) := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (z_fn p.1 p.2 / 2) ≤ Real.exp (z_fn p.1 p.2) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(z_fn p.1 p.2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h3 : (1 : ℝ) ≤ Real.exp (z_fn p.1 p.2) := Real.one_le_exp hznn
      linarith
    have hg_le : |gInner (L p.1) (L p.2)| ≤ 3 := by
      unfold gInner
      have hb : ∀ i, |L p.1 i - 1 / 3| ≤ 1 ∧ |L p.2 i - 1 / 3| ≤ 1 := fun i =>
        ⟨abs_le.mpr ⟨by linarith [hu.1 i], by linarith [isSimplex3_le_one hu i]⟩,
         abs_le.mpr ⟨by linarith [hv.1 i], by linarith [isSimplex3_le_one hv i]⟩⟩
      have hm : ∀ i, |(L p.1 i - 1 / 3) * (L p.2 i - 1 / 3)| ≤ 1 := fun i => by
        rw [abs_mul]; nlinarith [(hb i).1, (hb i).2, abs_nonneg (L p.1 i - 1 / 3), abs_nonneg (L p.2 i - 1 / 3)]
      calc |(L p.1 0 - 1 / 3) * (L p.2 0 - 1 / 3) + (L p.1 1 - 1 / 3) * (L p.2 1 - 1 / 3)
            + (L p.1 2 - 1 / 3) * (L p.2 2 - 1 / 3)|
          ≤ |(L p.1 0 - 1 / 3) * (L p.2 0 - 1 / 3)| + |(L p.1 1 - 1 / 3) * (L p.2 1 - 1 / 3)|
            + |(L p.1 2 - 1 / 3) * (L p.2 2 - 1 / 3)| := by
              linarith [abs_add_le ((L p.1 0 - 1 / 3) * (L p.2 0 - 1 / 3) + (L p.1 1 - 1 / 3) * (L p.2 1 - 1 / 3))
                ((L p.1 2 - 1 / 3) * (L p.2 2 - 1 / 3)),
                abs_add_le ((L p.1 0 - 1 / 3) * (L p.2 0 - 1 / 3)) ((L p.1 1 - 1 / 3) * (L p.2 1 - 1 / 3))]
        _ ≤ 3 := by linarith [hm 0, hm 1, hm 2]
    have hcosh_nn : 0 ≤ (1 + Real.cosh (z_fn p.1 p.2 / 2)) / 2 := by
      have := one_le_cosh_real (z_fn p.1 p.2 / 2); linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hW_nn p.1 p.2), abs_of_nonneg hcosh_nn]
    calc W_ou α p.1 p.2 * ((1 + Real.cosh (z_fn p.1 p.2 / 2)) / 2) * |gInner (L p.1) (L p.2)|
        ≤ W_ou α p.1 p.2 * Real.exp (z_fn p.1 p.2) * 3 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hcosh_le (hW_nn p.1 p.2)) hg_le (abs_nonneg _)
            (mul_nonneg (hW_nn p.1 p.2) (le_of_lt (Real.exp_pos _)))
      _ = 3 * (W_ou α p.1 p.2 * Real.exp (z_fn p.1 p.2)) := by ring
  -- Apply `integral_mono_ae` to reduce to showing `0 ≤ ∫ W_ou * ((1+cosh(z/2))/2) * gInner`!
  suffices hPSD : 0 ≤ ∫ p : ℝ × ℝ,
      W_ou α p.1 p.2 * ((1 + Real.cosh (z_fn p.1 p.2 / 2)) / 2) * gInner (L p.1) (L p.2)
      ∂(rayleighMeas.prod rayleighMeas) by
    refine le_trans hPSD (integral_mono_ae hRHS_int hLHS_int ?_)
    filter_upwards [hpos_prod_ae] with p hp
    have hp1 : 0 < p.1 := hp.1
    have hp2 : 0 < p.2 := hp.2
    rw [hz_neg]
    have hmin := neg_von_mises_simplex_minorant (z := z_fn p.1 p.2) (by simp only [z_fn]; positivity)
      (hL_simp p.1 hp1) (hL_simp p.2 hp2)
    have hmul := mul_le_mul_of_nonneg_left hmin (hW_nn p.1 p.2)
    linarith
  -- Step 4: Expand `(1 + cosh(z/2))/2 = 1/2 + (1/2) ∑_{m=0}^∞ (z/2)^{2m}/(2m)!` and prove EVERY term is a square `≥ 0`!
  -- Define each term `F_term m i p = c_m * (g i p.1 * p.1^(2m) * exp(-c1 p.1^2)) * (g i p.2 * p.2^(2m) * exp(-c1 p.2^2))`!
  set c1 : ℝ := α ^ 2 / (2 * (1 - ρ ^ 2))
  have hc1 : 0 < c1 := by positivity
  have hW_factor : ∀ r s : ℝ, W_ou α r s = (1 / (1 - ρ ^ 2)) * (Real.exp (-c1 * r ^ 2) * Real.exp (-c1 * s ^ 2)) := by
    intro r s
    unfold W_ou
    rw [hα2, ← Real.exp_add]
    have : -ρ ^ 2 * (r ^ 2 + s ^ 2) / (2 * (1 - ρ ^ 2)) = -c1 * r ^ 2 + -c1 * s ^ 2 := by
      simp only [c1, hα2]; ring
    rw [this]; ring
  -- Helper: for any `i : Fin 3` and `k : ℕ`, `∬ (g i r * r^k * e^{-c1 r^2}) * (g i s * s^k * e^{-c1 s^2}) ≥ 0`!
  have hrank1_nn : ∀ (i : Fin 3) (k : ℕ),
      0 ≤ ∫ p : ℝ × ℝ,
        (g i p.1 * p.1 ^ k * Real.exp (-c1 * p.1 ^ 2)) *
        (g i p.2 * p.2 ^ k * Real.exp (-c1 * p.2 ^ 2))
      ∂(rayleighMeas.prod rayleighMeas) := by
    intro i k
    have h1d : Integrable (fun r : ℝ => g i r * r ^ k * Real.exp (-c1 * r ^ 2)) rayleighMeas := by
      have hm : AEStronglyMeasurable (fun r : ℝ => g i r * r ^ k * Real.exp (-c1 * r ^ 2)) rayleighMeas :=
        (((hL_meas i).sub aestronglyMeasurable_const).mul (by fun_prop : Continuous _).aestronglyMeasurable).mul
          (by fun_prop : Continuous _).aestronglyMeasurable
      refine (integrable_pow_rayleigh_neg hc1 k).mono' hm ?_
      filter_upwards [hpos_ae] with r hr
      have hu := hL_simp r hr
      have hgb : |g i r| ≤ 1 := abs_le.mpr ⟨by dsimp only [g]; linarith [hu.1 i], by dsimp only [g]; linarith [isSimplex3_le_one hu i]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hr) k),
          abs_of_nonneg (le_of_lt (Real.exp_pos _))]
      calc |g i r| * r ^ k * Real.exp (-c1 * r ^ 2)
          ≤ 1 * r ^ k * Real.exp (-c1 * r ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgb (pow_nonneg (le_of_lt hr) k)) (le_of_lt (Real.exp_pos _))
        _ = r ^ k * Real.exp (-c1 * r ^ 2) := by ring
    rw [integral_prod_mul (f := fun r => g i r * r ^ k * Real.exp (-c1 * r ^ 2))
          (g := fun s => g i s * s ^ k * Real.exp (-c1 * s ^ 2))]
    exact mul_self_nonneg _
  -- Now prove `0 ≤ ∫ W_ou α p.1 p.2 * ((1 + cosh(z/2)) / 2) * (g i p.1 * g i p.2)` for EACH color `i : Fin 3`!
  have hcolor_nn : ∀ i : Fin 3,
      0 ≤ ∫ p : ℝ × ℝ,
        W_ou α p.1 p.2 * ((1 + Real.cosh (z_fn p.1 p.2 / 2)) / 2) * (g i p.1 * g i p.2)
      ∂(rayleighMeas.prod rayleighMeas) := by
    intro i
    -- Split into `1/2 * W_ou * g_i g_i` + `1/2 * ∑_{m=0}^∞ (W_ou * (z/2)^{2m}/(2m)! * g_i g_i)`!
    let term : ℕ → ℝ × ℝ → ℝ := fun m p =>
      W_ou α p.1 p.2 * ((z_fn p.1 p.2 / 2) ^ (2 * m) / ((2 * m).factorial : ℝ)) * (g i p.1 * g i p.2)
    have hterm_eq : ∀ m : ℕ, ∀ p : ℝ × ℝ, term m p =
        ((1 / (1 - ρ ^ 2)) * (α / (2 * (1 - ρ ^ 2))) ^ (2 * m) / ((2 * m).factorial : ℝ)) *
        ((g i p.1 * p.1 ^ (2 * m) * Real.exp (-c1 * p.1 ^ 2)) *
         (g i p.2 * p.2 ^ (2 * m) * Real.exp (-c1 * p.2 ^ 2))) := by
      intro m p
      dsimp only [term, z_fn]
      rw [hW_factor p.1 p.2]
      have hzpow : (α * p.1 * p.2 / (1 - ρ ^ 2) / 2) ^ (2 * m) =
          (α / (2 * (1 - ρ ^ 2))) ^ (2 * m) * p.1 ^ (2 * m) * p.2 ^ (2 * m) := by
        rw [show α * p.1 * p.2 / (1 - ρ ^ 2) / 2 = (α / (2 * (1 - ρ ^ 2))) * p.1 * p.2 by
              field_simp [ne_of_gt hs2],
            mul_pow, mul_pow]
      rw [hzpow]; ring
    have hterm_nn : ∀ m : ℕ, 0 ≤ ∫ p : ℝ × ℝ, term m p ∂(rayleighMeas.prod rayleighMeas) := by
      intro m
      simp_rw [hterm_eq m]
      rw [integral_const_mul]
      exact mul_nonneg (by positivity) (hrank1_nn i (2 * m))
    -- Dominated convergence for `∑' m, term m p = W_ou α p.1 p.2 * cosh(z/2) * (g i p.1 * g i p.2)`!
    have hterm_bound : ∀ m : ℕ, Integrable (fun p : ℝ × ℝ =>
        W_ou α p.1 p.2 * ((z_fn p.1 p.2 / 2) ^ (2 * m) / ((2 * m).factorial : ℝ))) (rayleighMeas.prod rayleighMeas) := by
      intro m
      refine hdom_integrable.mono' (by unfold W_ou z_fn; fun_prop : Continuous _).aestronglyMeasurable ?_
      filter_upwards [hpos_prod_ae] with p hp
      have hp1 : 0 < p.1 := hp.1
      have hp2 : 0 < p.2 := hp.2
      have hW_p : 0 ≤ W_ou α p.1 p.2 := hW_nn p.1 p.2
      have hznn : 0 ≤ z_fn p.1 p.2 := by simp only [z_fn]; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ hW_p
      have h1 : (z_fn p.1 p.2 / 2) ^ (2 * m) / ((2 * m).factorial : ℝ) ≤ Real.exp (z_fn p.1 p.2 / 2) :=
        Real.pow_div_factorial_le_exp (z_fn p.1 p.2 / 2) (by linarith) (2 * m)
      exact le_trans h1 (Real.exp_le_exp.mpr (by linarith))
    have hterm_int : ∀ m : ℕ, Integrable (term m) (rayleighMeas.prod rayleighMeas) := by
      intro m
      have hm : AEStronglyMeasurable (term m) (rayleighMeas.prod rayleighMeas) := by
        dsimp only [term]
        exact ((by unfold W_ou z_fn; fun_prop : Continuous _).aestronglyMeasurable).mul
          (((hL_meas i).sub aestronglyMeasurable_const).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst |>.mul
            (((hL_meas i).sub aestronglyMeasurable_const).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
      refine (hterm_bound m).mono' hm ?_
      filter_upwards [hpos_prod_ae] with p hp
      have hp1 : 0 < p.1 := hp.1
      have hp2 : 0 < p.2 := hp.2
      have hW_p : 0 ≤ W_ou α p.1 p.2 := hW_nn p.1 p.2
      have hu := hL_simp p.1 hp1; have hv := hL_simp p.2 hp2
      have hznn : 0 ≤ z_fn p.1 p.2 := by simp only [z_fn]; positivity
      have hg1 : |g i p.1| ≤ 1 := abs_le.mpr ⟨by dsimp only [g]; linarith [hu.1 i], by dsimp only [g]; linarith [isSimplex3_le_one hu i]⟩
      have hg2 : |g i p.2| ≤ 1 := abs_le.mpr ⟨by dsimp only [g]; linarith [hv.1 i], by dsimp only [g]; linarith [isSimplex3_le_one hv i]⟩
      dsimp only [term]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ W_ou α p.1 p.2 * ((z_fn p.1 p.2 / 2) ^ (2 * m) / ((2 * m).factorial : ℝ))), abs_mul]
      have hgp : |g i p.1| * |g i p.2| ≤ 1 := by nlinarith [abs_nonneg (g i p.1), abs_nonneg (g i p.2)]
      exact mul_le_of_le_one_right (by positivity) hgp
    have hsum_int_norm : Summable (fun m : ℕ => ∫ p : ℝ × ℝ, ‖term m p‖ ∂(rayleighMeas.prod rayleighMeas)) := by
      have hbound_sum : ∀ N : ℕ, ∑ m ∈ Finset.range N, ∫ p : ℝ × ℝ, ‖term m p‖ ∂(rayleighMeas.prod rayleighMeas) ≤
          ∫ p : ℝ × ℝ, W_ou α p.1 p.2 * Real.exp (z_fn p.1 p.2) ∂(rayleighMeas.prod rayleighMeas) := by
        intro N
        rw [← integral_finset_sum_neg _ fun m _ => (hterm_int m).norm]
        refine integral_mono_ae (integrable_finset_sum_neg _ fun m _ => (hterm_int m).norm) hdom_integrable ?_
        filter_upwards [hpos_prod_ae] with p hp
        have hp1 : 0 < p.1 := hp.1
        have hp2 : 0 < p.2 := hp.2
        have hW_p : 0 ≤ W_ou α p.1 p.2 := hW_nn p.1 p.2
        have hu := hL_simp p.1 hp1; have hv := hL_simp p.2 hp2
        have hznn : 0 ≤ z_fn p.1 p.2 := by simp only [z_fn]; positivity
        have hg1 : |g i p.1| ≤ 1 := abs_le.mpr ⟨by dsimp only [g]; linarith [hu.1 i], by dsimp only [g]; linarith [isSimplex3_le_one hu i]⟩
        have hg2 : |g i p.2| ≤ 1 := abs_le.mpr ⟨by dsimp only [g]; linarith [hv.1 i], by dsimp only [g]; linarith [isSimplex3_le_one hv i]⟩
        have hle_m : ∀ m : ℕ, ‖term m p‖ ≤ W_ou α p.1 p.2 * ((z_fn p.1 p.2 / 2) ^ (2 * m) / ((2 * m).factorial : ℝ)) := by
          intro m; dsimp only [term]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ W_ou α p.1 p.2 * ((z_fn p.1 p.2 / 2) ^ (2 * m) / ((2 * m).factorial : ℝ))), abs_mul]
          exact mul_le_of_le_one_right (by positivity) (by nlinarith [abs_nonneg (g i p.1), abs_nonneg (g i p.2)])
        calc ∑ m ∈ Finset.range N, ‖term m p‖
            ≤ ∑ m ∈ Finset.range N, W_ou α p.1 p.2 * ((z_fn p.1 p.2 / 2) ^ (2 * m) / ((2 * m).factorial : ℝ)) :=
              Finset.sum_le_sum fun m _ => hle_m m
          _ = W_ou α p.1 p.2 * ∑ m ∈ Finset.range N, (z_fn p.1 p.2 / 2) ^ (2 * m) / ((2 * m).factorial : ℝ) := by
              rw [Finset.mul_sum]
          _ ≤ W_ou α p.1 p.2 * Real.cosh (z_fn p.1 p.2 / 2) := by
              refine mul_le_mul_of_nonneg_left ?_ hW_p
              rw [cosh_eq_tsum_even]
              have hs_ev : Summable (fun m : ℕ => (z_fn p.1 p.2 / 2) ^ (2 * m) / ((2 * m).factorial : ℝ)) :=
                (Real.summable_pow_div_factorial (z_fn p.1 p.2 / 2)).comp_injective (fun a b h => by omega)
              exact hs_ev.sum_le_tsum (Finset.range N) (fun m _ => by positivity)
          _ ≤ W_ou α p.1 p.2 * Real.exp (z_fn p.1 p.2) := by
              refine mul_le_mul_of_nonneg_left ?_ hW_p
              rw [Real.cosh_eq]
              have h1 : Real.exp (z_fn p.1 p.2 / 2) ≤ Real.exp (z_fn p.1 p.2) := Real.exp_le_exp.mpr (by linarith)
              have h2 : Real.exp (-(z_fn p.1 p.2 / 2)) ≤ Real.exp (z_fn p.1 p.2) := Real.exp_le_exp.mpr (by linarith)
              linarith
      exact summable_of_sum_range_le (fun m => integral_nonneg fun p => norm_nonneg _) hbound_sum
    have hcosh_eq_tsum : ∫ p : ℝ × ℝ, W_ou α p.1 p.2 * Real.cosh (z_fn p.1 p.2 / 2) * (g i p.1 * g i p.2)
        ∂(rayleighMeas.prod rayleighMeas)
        = ∑' m : ℕ, ∫ p : ℝ × ℝ, term m p ∂(rayleighMeas.prod rayleighMeas) := by
      have hswap := integral_tsum_of_summable_integral_norm hterm_int hsum_int_norm
      rw [hswap]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [term]
      rw [cosh_eq_tsum_even, ← tsum_mul_left, ← tsum_mul_right]
    have hcosh_nn : 0 ≤ ∫ p : ℝ × ℝ, W_ou α p.1 p.2 * Real.cosh (z_fn p.1 p.2 / 2) * (g i p.1 * g i p.2)
        ∂(rayleighMeas.prod rayleighMeas) := by
      rw [hcosh_eq_tsum]; exact tsum_nonneg hterm_nn
    have h0_nn : 0 ≤ ∫ p : ℝ × ℝ, W_ou α p.1 p.2 * (g i p.1 * g i p.2) ∂(rayleighMeas.prod rayleighMeas) := by
      have h0eq : (fun p : ℝ × ℝ => W_ou α p.1 p.2 * (g i p.1 * g i p.2)) = term 0 := by
        funext p; dsimp only [term]; simp
      rw [h0eq]; exact hterm_nn 0
    have hint_0 : Integrable (fun p : ℝ × ℝ => W_ou α p.1 p.2 * (g i p.1 * g i p.2)) (rayleighMeas.prod rayleighMeas) := by
      have h0eq : (fun p : ℝ × ℝ => W_ou α p.1 p.2 * (g i p.1 * g i p.2)) = term 0 := by
        funext p; dsimp only [term]; simp
      rw [h0eq]; exact hterm_int 0
    have hint_c : Integrable (fun p : ℝ × ℝ => W_ou α p.1 p.2 * Real.cosh (z_fn p.1 p.2 / 2) * (g i p.1 * g i p.2))
        (rayleighMeas.prod rayleighMeas) := by
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => W_ou α p.1 p.2 * Real.cosh (z_fn p.1 p.2 / 2) * (g i p.1 * g i p.2))
          (rayleighMeas.prod rayleighMeas) :=
        ((by unfold W_ou z_fn; fun_prop : Continuous _).aestronglyMeasurable).mul
          (((hL_meas i).sub aestronglyMeasurable_const).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst |>.mul
            (((hL_meas i).sub aestronglyMeasurable_const).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
      refine hdom_integrable.mono' hm ?_
      filter_upwards [hpos_prod_ae] with p hp
      have hp1 : 0 < p.1 := hp.1
      have hp2 : 0 < p.2 := hp.2
      have hW_p : 0 ≤ W_ou α p.1 p.2 := hW_nn p.1 p.2
      have hu := hL_simp p.1 hp1; have hv := hL_simp p.2 hp2
      have hznn : 0 ≤ z_fn p.1 p.2 := by simp only [z_fn]; positivity
      have hcosh_p : 0 ≤ Real.cosh (z_fn p.1 p.2 / 2) := le_trans zero_le_one (one_le_cosh_real _)
      have hg1 : |g i p.1| ≤ 1 := abs_le.mpr ⟨by dsimp only [g]; linarith [hu.1 i], by dsimp only [g]; linarith [isSimplex3_le_one hu i]⟩
      have hg2 : |g i p.2| ≤ 1 := abs_le.mpr ⟨by dsimp only [g]; linarith [hv.1 i], by dsimp only [g]; linarith [isSimplex3_le_one hv i]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hW_p, abs_of_nonneg hcosh_p, abs_mul]
      have hcl : Real.cosh (z_fn p.1 p.2 / 2) ≤ Real.exp (z_fn p.1 p.2) := by
        rw [Real.cosh_eq]
        linarith [Real.exp_le_exp.mpr (show z_fn p.1 p.2 / 2 ≤ z_fn p.1 p.2 by linarith),
                  Real.exp_le_exp.mpr (show -(z_fn p.1 p.2 / 2) ≤ z_fn p.1 p.2 by linarith)]
      have hgp : |g i p.1| * |g i p.2| ≤ 1 := by nlinarith [abs_nonneg (g i p.1), abs_nonneg (g i p.2)]
      exact le_trans (mul_le_of_le_one_right (by positivity) hgp) (mul_le_mul_of_nonneg_left hcl hW_p)
    have hsplit : (fun p : ℝ × ℝ => W_ou α p.1 p.2 * ((1 + Real.cosh (z_fn p.1 p.2 / 2)) / 2) * (g i p.1 * g i p.2)) =
        fun p => (1 / 2 : ℝ) * (W_ou α p.1 p.2 * (g i p.1 * g i p.2))
          + (1 / 2 : ℝ) * (W_ou α p.1 p.2 * Real.cosh (z_fn p.1 p.2 / 2) * (g i p.1 * g i p.2)) := by
      funext p; ring
    rw [hsplit, integral_add (hint_0.const_mul _) (hint_c.const_mul _),
        integral_const_mul, integral_const_mul]
    linarith
  -- Sum over `i ∈ Fin 3`!
  have hcol_int : ∀ i : Fin 3, Integrable (fun p : ℝ × ℝ =>
      W_ou α p.1 p.2 * ((1 + Real.cosh (z_fn p.1 p.2 / 2)) / 2) * (g i p.1 * g i p.2))
      (rayleighMeas.prod rayleighMeas) := by
    intro i
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        W_ou α p.1 p.2 * ((1 + Real.cosh (z_fn p.1 p.2 / 2)) / 2) * (g i p.1 * g i p.2))
        (rayleighMeas.prod rayleighMeas) :=
      ((by unfold W_ou z_fn; fun_prop : Continuous _).aestronglyMeasurable).mul
        (((hL_meas i).sub aestronglyMeasurable_const).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst |>.mul
          (((hL_meas i).sub aestronglyMeasurable_const).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
    refine hdom_integrable.mono' hm ?_
    filter_upwards [hpos_prod_ae] with p hp
    have hp1 : 0 < p.1 := hp.1
    have hp2 : 0 < p.2 := hp.2
    have hW_p : 0 ≤ W_ou α p.1 p.2 := hW_nn p.1 p.2
    have hu := hL_simp p.1 hp1; have hv := hL_simp p.2 hp2
    have hznn : 0 ≤ z_fn p.1 p.2 := by simp only [z_fn]; positivity
    have hg1 : |g i p.1| ≤ 1 := abs_le.mpr ⟨by dsimp only [g]; linarith [hu.1 i], by dsimp only [g]; linarith [isSimplex3_le_one hu i]⟩
    have hg2 : |g i p.2| ≤ 1 := abs_le.mpr ⟨by dsimp only [g]; linarith [hv.1 i], by dsimp only [g]; linarith [isSimplex3_le_one hv i]⟩
    have hcosh_nn : 0 ≤ (1 + Real.cosh (z_fn p.1 p.2 / 2)) / 2 := by linarith [one_le_cosh_real (z_fn p.1 p.2 / 2)]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hW_p, abs_of_nonneg hcosh_nn, abs_mul]
    have hcl : (1 + Real.cosh (z_fn p.1 p.2 / 2)) / 2 ≤ Real.exp (z_fn p.1 p.2) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (show z_fn p.1 p.2 / 2 ≤ z_fn p.1 p.2 by linarith),
                Real.exp_le_exp.mpr (show -(z_fn p.1 p.2 / 2) ≤ z_fn p.1 p.2 by linarith),
                Real.one_le_exp hznn]
    have hgp : |g i p.1| * |g i p.2| ≤ 1 := by nlinarith [abs_nonneg (g i p.1), abs_nonneg (g i p.2)]
    exact le_trans (mul_le_of_le_one_right (by positivity) hgp) (mul_le_mul_of_nonneg_left hcl hW_p)
  have h01 : Integrable (fun p : ℝ × ℝ =>
      W_ou α p.1 p.2 * ((1 + Real.cosh (z_fn p.1 p.2 / 2)) / 2) * (g 0 p.1 * g 0 p.2)
      + W_ou α p.1 p.2 * ((1 + Real.cosh (z_fn p.1 p.2 / 2)) / 2) * (g 1 p.1 * g 1 p.2))
      (rayleighMeas.prod rayleighMeas) := (hcol_int 0).add (hcol_int 1)
  have hsum_fun : (fun p : ℝ × ℝ =>
      W_ou α p.1 p.2 * ((1 + Real.cosh (z_fn p.1 p.2 / 2)) / 2) * gInner (L p.1) (L p.2)) =
      fun p =>
        W_ou α p.1 p.2 * ((1 + Real.cosh (z_fn p.1 p.2 / 2)) / 2) * (g 0 p.1 * g 0 p.2)
        + W_ou α p.1 p.2 * ((1 + Real.cosh (z_fn p.1 p.2 / 2)) / 2) * (g 1 p.1 * g 1 p.2)
        + W_ou α p.1 p.2 * ((1 + Real.cosh (z_fn p.1 p.2 / 2)) / 2) * (g 2 p.1 * g 2 p.2) := by
    funext p; unfold gInner; dsimp only [g]; ring
  rw [hsum_fun, integral_add h01 (hcol_int 2), integral_add (hcol_int 0) (hcol_int 1)]
  linarith [hcolor_nn 0, hcolor_nn 1, hcolor_nn 2]

end PluralityStablest
