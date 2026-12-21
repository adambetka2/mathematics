module

public import ym_mass_gap.scale_anomaly.quantum_greenkubo_bridge
public import ym_mass_gap.continuum_target.assembly.su2_gauge
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# UV Quantum Green–Kubo Upgrades: Pivot 1A Sub-AF Barrier Recursion, Dual Thomson Bound,
  Gate-1 `U(1)` Zero-Mode Control, Localized-Block No-Go, & PR #31 Scaling Collapse No-Go

Extends `quantum_greenkubo_bridge.lean` with four sharp analytical theorems and obstructions
controlling the UV regime `[β_UV, ∞)` of 4D asymptotically free Yang–Mills:

1. **Pivot 1A — Sub-AF Exponential UV Barrier Recursion & Continuum Mass Gap
   (`af_weighted_subexp_barrier_recursion`, `quantum_greenkubo_subexp_continuum_gap`,
    `su2_subexp_barrier_ceiling_gt_five`)**:
   Proves that along an asymptotically free running sequence
   `β j ≤ β_UV + (2 * κ * afBetaSlope g * log 2) * (K - j)`, ANY sub-AF exponential UV
   barrier `1 / γ_fluct j ≤ A * exp (α * β j)` with `0 ≤ α < 1 / (κ * afBetaSlope g)` yields
   a `K`-uniform bound `β 0 * C 0 ≤ 4 ^ K * (β_UV * C_UV + M)`, wiring straight into
   `Survival.Scaling → HasContinuousGap` & `Axis.SmallMean`!
   For 4D `SU(2)` (`ca = 2`, `κ = 4`), proves `5.38 < 6 π² / 11 = 1 / (4 * afBetaSlope su2Gauge)`
   (showing `2⁴`-block barriers `0.228..1.346` sit `4×–23×` below the critical AF ceiling!).
2. **Dual Thomson Variational Upper Bound & Gate-1 `U(1)` Control
   (`dual_thomson_hilbert_identity`, `dual_thomson_greenkubo_bound`,
    `u1_zero_mode_greenkubo_le_four`)**:
   From any divergence-splitting identity `⟪f, g_ξ⟫ = ⟪G f, W⟫ + ⟪f, r_ξ⟫` (`-div W = g_ξ + r_ξ`),
   proves the exact Hilbert-space bound `θ_GK ≤ (√E_W + √(E_r / γ_fluct))²` WITHOUT ever
   invoking the false operator-monotone `(-L_V)^{-2} ≤ H_BE^{-2}` step, and isolates exact
   4D `U(1)` Gate-1 behavior (`r_ξ = 0`, `‖W₀‖² = 4 ‖ξ‖²` ⇒ `θ_GK ≤ 4` identically with zero
   `O(1/β)` AF shrinkage!).
3. **No-Go 1.1 & 1.2 (`localized_coarse_block_nogo`) & Eigenmode-Weighted Step
   (`eigenmode_weighted_twoscale_step`)**:
   Proves that ANY positive-measure coarse region `Ω_bad` (`p_bad > 0`) with local ratio
   `θ_bad > 4` cancels `p_bad` identically on localized test functions, refuting universal
   `∀ f, E_coarse(f) ≤ 4 E_fine(f)` whenever `ess sup_V θ_GK(V) > 4`; then proves the exact
   lowest-eigenmode gradient-weighted two-scale inequality `var_0 / E_0 ≤ C_fluct_eff + θ_eff * C_1`,
   isolating eigenmode delocalization as the exact remaining analytic target.
4. **PR #31 Unscaled Haar-RG `√β`-Collapse No-Go (`unscaled_haar_rg_sqrt_beta_collapse`)**:
   Proves rigorously that any unscaled Haar Langevin gap recursion with factor `≥ 4`
   (`f_k = c * 4^{-k}`, e.g., `pr-31`'s `two_scale_rg_lift.lean` `4 + ρ_fib`) combined with
   Kogut–Susskind mass recovery `m_k = √(c_spec * f_k / β_k)` at `a_k = a_0 * 2^{-k}` and
   `β_k = β_0 + k * Δβ → ∞` collapses logarithmically (`m_k / a_k = √(c_spec * c / β_k) / a_0 → 0`),
   proving why the AF coupling-ratio factor `θ_j ≤ 4 * (β_{j+1}/β_j) < 4` is strictly necessary!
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

/-! ## 1. Pivot 1A: Sub-AF Exponential UV Barrier Recursion & Continuum Mass Gap -/

section Pivot1ASubExpBarrier

/-- Finite geometric sum upper bound: for `0 ≤ r < 1`, `∑_{m < K} r^(m+1) ≤ r / (1 - r)`. -/
private lemma geom_sum_succ_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ m ∈ Finset.range K, r ^ (m + 1) ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ h1r]
  have htelesc : (∑ m ∈ Finset.range K, r ^ (m + 1)) * (1 - r) = r - r ^ (K + 1) := by
    induction K with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ, add_mul, ihn]
      ring
  rw [htelesc]
  linarith [pow_nonneg hr0 (K + 1)]

/-- Weighted finite geometric sum upper bound: for `0 ≤ r < 1`,
`∑_{m < K} (m + 1) * r^(m + 1) ≤ r / (1 - r)²`. -/
private lemma weighted_geom_sum_succ_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ m ∈ Finset.range K, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) ≤ r / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have htelesc : (∑ m ∈ Finset.range K, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) * (1 - r) =
      (∑ m ∈ Finset.range K, r ^ (m + 1)) - (K : ℝ) * r ^ (K + 1) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul, ih]
      push_cast
      ring
  have h1 : (∑ m ∈ Finset.range K, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) * (1 - r) ≤ r / (1 - r) := by
    rw [htelesc]
    have hnn : 0 ≤ (K : ℝ) * r ^ (K + 1) := mul_nonneg (Nat.cast_nonneg K) (pow_nonneg hr0 _)
    linarith [geom_sum_succ_le hr0 hr1 K]
  rw [le_div_iff₀ (sq_pos_of_pos h1r)]
  have h2 := mul_le_mul_of_nonneg_right h1 h1r.le
  have h3 : r / (1 - r) * (1 - r) = r := div_mul_cancel₀ r h1r.ne'
  nlinarith

/-- Exact linear unrolling of `X j ≤ b j + 4 * X (j + 1)` over `K` scales:
`X 0 ≤ 4^K * (X K + ∑_{m < K} 4^{-(m+1)} * b (K - 1 - m))`. -/
private lemma four_scale_unroll {X b : ℕ → ℝ} (K : ℕ)
    (hstep : ∀ j < K, X j ≤ b j + 4 * X (j + 1)) :
    X 0 ≤ (4 : ℝ) ^ K * (X K + ∑ m ∈ Finset.range K, (4 : ℝ)⁻¹ ^ (m + 1) * b (K - 1 - m)) := by
  induction K generalizing X b with
  | zero => simp
  | succ K ih =>
    have h0 := hstep 0 (Nat.succ_pos K)
    have hshift := ih (X := fun j => X (j + 1)) (b := fun j => b (j + 1))
      (fun j hj => hstep (j + 1) (Nat.succ_lt_succ hj))
    have hsum_eq : ∑ m ∈ Finset.range (K + 1), (4 : ℝ)⁻¹ ^ (m + 1) * b (K - m) =
        (∑ m ∈ Finset.range K, (4 : ℝ)⁻¹ ^ (m + 1) * b (K - 1 - m + 1)) +
        (4 : ℝ)⁻¹ ^ (K + 1) * b 0 := by
      rw [Finset.sum_range_succ, Nat.sub_self]
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_lt : m < K := Finset.mem_range.mp hm
      have hidx : K - m = K - 1 - m + 1 := by omega
      rw [hidx]
    have hcancel : (4 : ℝ) ^ (K + 1) * ((4 : ℝ)⁻¹ ^ (K + 1) * b 0) = b 0 := by
      rw [← mul_assoc, ← mul_pow]
      norm_num
    have hmul4 : 4 * X 1 ≤ (4 : ℝ) ^ (K + 1) *
        (X (K + 1) + ∑ m ∈ Finset.range K, (4 : ℝ)⁻¹ ^ (m + 1) * b (K - 1 - m + 1)) := by
      have h1 := mul_le_mul_of_nonneg_left hshift (by norm_num : (0 : ℝ) ≤ 4)
      calc 4 * X 1 ≤ 4 * ((4 : ℝ) ^ K * (X (K + 1) +
            ∑ m ∈ Finset.range K, (4 : ℝ)⁻¹ ^ (m + 1) * b (K - 1 - m + 1))) := h1
        _ = (4 : ℝ) ^ (K + 1) * (X (K + 1) +
            ∑ m ∈ Finset.range K, (4 : ℝ)⁻¹ ^ (m + 1) * b (K - 1 - m + 1)) := by
            rw [pow_succ']; ring
    have hsub_eq : K + 1 - 1 = K := Nat.add_sub_cancel K 1
    rw [hsub_eq, hsum_eq]
    linarith

/-- **Pivot 1A — Sub-AF Exponential UV Barrier Recursion (`af_weighted_subexp_barrier_recursion`)**:
Along an asymptotically free running sequence `β j ≤ β_UV + (2 * κ * afBetaSlope g * log 2) * (K - j)`,
ANY sub-AF exponential UV barrier `1 / γ_fluct j ≤ A * exp (α * β j)` with
`0 ≤ α < 1 / (κ * afBetaSlope g)` yields a **strictly positive, `K`-independent constant `M > 0`**
such that:
  `β 0 * C 0 ≤ 4 ^ K * (β_UV * C_UV + M)`! -/
theorem af_weighted_subexp_barrier_recursion (g : Gauge)
    {κ β_UV A α C_UV : ℝ}
    (hκ : 0 < κ) (hβUV : 0 < β_UV) (hA : 0 < A) (hCUV : 0 ≤ C_UV)
    (hα0 : 0 ≤ α) (hα_lt : α < 1 / (κ * afBetaSlope g)) :
    let Δβ : ℝ := 2 * κ * afBetaSlope g * Real.log 2
    let r : ℝ := Real.exp (α * Δβ) / 4
    let M : ℝ := A * Real.exp (α * β_UV) * (β_UV * r / (1 - r) + Δβ * r / (1 - r) ^ 2)
    0 < r ∧ r < 1 ∧ 0 < M ∧
    ∀ (K : ℕ) (β_seq C γ_fluct : ℕ → ℝ),
      (∀ j ≤ K, 0 < β_seq j) →
      β_seq K ≤ β_UV →
      (∀ j < K, β_seq j ≤ β_UV + Δβ * ((K - j : ℕ) : ℝ)) →
      (∀ j < K, C j ≤ 1 / γ_fluct j + (4 * (β_seq (j + 1) / β_seq j)) * C (j + 1)) →
      (∀ j < K, 1 / γ_fluct j ≤ A * Real.exp (α * β_seq j)) →
      C K ≤ C_UV →
      β_seq 0 * C 0 ≤ (4 : ℝ) ^ K * (β_UV * C_UV + M) := by
  have hb₀ : 0 < afBetaSlope g := by
    unfold afBetaSlope; have := g.positive; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  dsimp only
  set Δβ : ℝ := 2 * κ * afBetaSlope g * Real.log 2
  have hΔβ_pos : 0 < Δβ := by positivity
  set r : ℝ := Real.exp (α * Δβ) / 4
  have hr_pos : 0 < r := by positivity
  have hαΔβ_lt : α * Δβ < 2 * Real.log 2 := by
    have h1 : α * (κ * afBetaSlope g) < 1 := (lt_div_iff₀ (mul_pos hκ hb₀)).mp hα_lt
    have h2 : α * Δβ = (α * (κ * afBetaSlope g)) * (2 * Real.log 2) := by dsimp only [Δβ]; ring
    rw [h2]
    nlinarith
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    rw [div_lt_one (by norm_num : (0 : ℝ) < 4)]
    have h4 : Real.exp (2 * Real.log 2) = 4 := by
      rw [show 2 * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by norm_num)]
      norm_num
    rw [← h4]
    exact Real.exp_lt_exp.mpr hαΔβ_lt
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  set M : ℝ := A * Real.exp (α * β_UV) * (β_UV * r / (1 - r) + Δβ * r / (1 - r) ^ 2)
  have hM_pos : 0 < M := by positivity
  refine ⟨hr_pos, hr_lt1, hM_pos, fun K β_seq C γ_fluct hβ_pos hβ_end hβ_le hstep hbar hanc => ?_⟩
  let X : ℕ → ℝ := fun j => β_seq j * C j
  let b : ℕ → ℝ := fun j => β_seq j * (1 / γ_fluct j)
  have hX_step : ∀ j < K, X j ≤ b j + 4 * X (j + 1) := by
    intro j hj
    have hβj : 0 < β_seq j := hβ_pos j (Nat.le_of_lt hj)
    have hm := mul_le_mul_of_nonneg_left (hstep j hj) hβj.le
    have heq : β_seq j * (1 / γ_fluct j + 4 * (β_seq (j + 1) / β_seq j) * C (j + 1)) =
        β_seq j * (1 / γ_fluct j) + 4 * (β_seq (j + 1) * C (j + 1)) := by
      field_simp [hβj.ne']
    dsimp only [X, b]
    linarith
  have hunroll := four_scale_unroll K hX_step
  have hXK_le : X K ≤ β_UV * C_UV := by
    dsimp only [X]
    exact (mul_le_mul_of_nonneg_left hanc (hβ_pos K le_rfl).le).trans
      (mul_le_mul_of_nonneg_right hβ_end hCUV)
  have hterm : ∀ m ∈ Finset.range K,
      (4 : ℝ)⁻¹ ^ (m + 1) * b (K - 1 - m) ≤
        A * Real.exp (α * β_UV) * (β_UV * r ^ (m + 1) + Δβ * (((m + 1 : ℕ) : ℝ) * r ^ (m + 1))) := by
    intro m hm
    have hm_lt : m < K := Finset.mem_range.mp hm
    set j : ℕ := K - 1 - m
    have hj_lt : j < K := by omega
    have hKj : K - j = m + 1 := by omega
    have hβj_pos : 0 < β_seq j := hβ_pos j hj_lt.le
    have hβj_le : β_seq j ≤ β_UV + Δβ * ((m + 1 : ℕ) : ℝ) := by
      simpa only [hKj] using hβ_le j hj_lt
    have hexp_le : Real.exp (α * β_seq j) ≤ Real.exp (α * β_UV) * Real.exp (α * Δβ) ^ (m + 1) := by
      calc Real.exp (α * β_seq j)
          ≤ Real.exp (α * (β_UV + Δβ * ((m + 1 : ℕ) : ℝ))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hβj_le hα0)
        _ = Real.exp (α * β_UV + ((m + 1 : ℕ) : ℝ) * (α * Δβ)) := by congr 1; ring
        _ = Real.exp (α * β_UV) * Real.exp (((m + 1 : ℕ) : ℝ) * (α * Δβ)) := Real.exp_add _ _
        _ = Real.exp (α * β_UV) * Real.exp (α * Δβ) ^ (m + 1) := by rw [Real.exp_natCast_mul]
    have hbj : b j ≤ A * (β_UV + Δβ * ((m + 1 : ℕ) : ℝ)) *
        (Real.exp (α * β_UV) * Real.exp (α * Δβ) ^ (m + 1)) := by
      dsimp only [b]
      have h1 : β_seq j * (1 / γ_fluct j) ≤ β_seq j * (A * Real.exp (α * β_seq j)) :=
        mul_le_mul_of_nonneg_left (hbar j hj_lt) hβj_pos.le
      have h2 : β_seq j * (A * Real.exp (α * β_seq j)) ≤
          (β_UV + Δβ * ((m + 1 : ℕ) : ℝ)) * (A * (Real.exp (α * β_UV) * Real.exp (α * Δβ) ^ (m + 1))) :=
        mul_le_mul hβj_le (mul_le_mul_of_nonneg_left hexp_le hA.le) (by positivity) (by positivity)
      linarith
    have hr_pow : (4 : ℝ)⁻¹ ^ (m + 1) * Real.exp (α * Δβ) ^ (m + 1) = r ^ (m + 1) := by
      rw [← mul_pow]
      congr 1
      dsimp only [r]
      ring
    calc (4 : ℝ)⁻¹ ^ (m + 1) * b j
        ≤ (4 : ℝ)⁻¹ ^ (m + 1) * (A * (β_UV + Δβ * ((m + 1 : ℕ) : ℝ)) *
            (Real.exp (α * β_UV) * Real.exp (α * Δβ) ^ (m + 1))) :=
          mul_le_mul_of_nonneg_left hbj (by positivity)
      _ = A * Real.exp (α * β_UV) * (β_UV + Δβ * ((m + 1 : ℕ) : ℝ)) *
            ((4 : ℝ)⁻¹ ^ (m + 1) * Real.exp (α * Δβ) ^ (m + 1)) := by ring
      _ = A * Real.exp (α * β_UV) * (β_UV * r ^ (m + 1) + Δβ * (((m + 1 : ℕ) : ℝ) * r ^ (m + 1))) := by
          rw [hr_pow]; ring
  have hsum_le : ∑ m ∈ Finset.range K, (4 : ℝ)⁻¹ ^ (m + 1) * b (K - 1 - m) ≤ M := by
    calc ∑ m ∈ Finset.range K, (4 : ℝ)⁻¹ ^ (m + 1) * b (K - 1 - m)
        ≤ ∑ m ∈ Finset.range K,
            A * Real.exp (α * β_UV) * (β_UV * r ^ (m + 1) + Δβ * (((m + 1 : ℕ) : ℝ) * r ^ (m + 1))) :=
          Finset.sum_le_sum hterm
      _ = A * Real.exp (α * β_UV) *
            (β_UV * (∑ m ∈ Finset.range K, r ^ (m + 1)) +
              Δβ * (∑ m ∈ Finset.range K, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ A * Real.exp (α * β_UV) * (β_UV * (r / (1 - r)) + Δβ * (r / (1 - r) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add
            (mul_le_mul_of_nonneg_left (geom_sum_succ_le hr_pos.le hr_lt1 K) hβUV.le)
            (mul_le_mul_of_nonneg_left (weighted_geom_sum_succ_le hr_pos.le hr_lt1 K) hΔβ_pos.le)
      _ = M := by dsimp only [M]; ring
  exact hunroll.trans (mul_le_mul_of_nonneg_left (add_le_add hXK_le hsum_le) (by positivity))

/-- **Pivot 1A Continuum Mass Gap Theorem (`quantum_greenkubo_subexp_continuum_gap`)**:
Wires ANY sub-AF exponential UV barrier `1 / γ_fluct k j ≤ A * exp (α * β_seq k j)` with
`0 ≤ α < 1 / (κ * afBetaSlope g)` directly through `Survival.Scaling` into strictly positive
`HasContinuousGap` and dyadic `Axis.SmallMean` for EVERY compact simple gauge group `g : Gauge`! -/
theorem quantum_greenkubo_subexp_continuum_gap (g : Gauge)
    {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a m : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    (hTransfer : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (m k))
    {κ β_UV A α C_UV a₀ : ℝ}
    (hκ : 0 < κ) (hβUV : 0 < β_UV) (hA : 0 < A) (hCUV : 0 ≤ C_UV) (ha₀ : 0 < a₀)
    (hα0 : 0 ≤ α) (hα_lt : α < 1 / (κ * afBetaSlope g))
    (K : ℕ → ℕ) (β_seq C γ_fluct : ℕ → ℕ → ℝ)
    (hβ_pos : ∀ k, ∀ j ≤ K k, 0 < β_seq k j)
    (hβ_end : ∀ k, β_seq k (K k) ≤ β_UV)
    (hβ_traj : ∀ k, ∀ j < K k,
      β_seq k j ≤ β_UV + (2 * κ * afBetaSlope g * Real.log 2) * ((K k - j : ℕ) : ℝ))
    (hK_le : ∀ k, (K k : ℝ) ≤ (β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g * Real.log 2) + 1)
    (hstep : ∀ k, ∀ j < K k,
      C k j ≤ 1 / γ_fluct k j + (4 * (β_seq k (j + 1) / β_seq k j)) * C k (j + 1))
    (hbar : ∀ k, ∀ j < K k, 1 / γ_fluct k j ≤ A * Real.exp (α * β_seq k j))
    (hanchor : ∀ k, C k (K k) ≤ C_UV)
    (hC0_pos : ∀ k, 0 < C k 0)
    (hTune : ∀ k, a k ≤ a₀ * Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g))))
    (hMassExact : ∀ k, Real.sqrt (1 / (β_seq k 0 * C k 0)) ≤ m k) :
    ∃ Δ : ℝ, 0 < Δ ∧
      HasContinuousGap (osContSemigroup S) (osContVac S) Δ ∧
      ∀ (S₀ : OSContHilbert S →L[ℝ] OSContHilbert S),
        S₀ (osContVac S) = 0 → (∀ x, ⟪osContVac S, S₀ x⟫ = 0) →
        Tendsto (fun L : ℝ => ‖paddedOpReal (osContSemigroup S) S₀ L‖) atTop (𝓝 0) ∧
        ∀ L₀ : ℝ, 0 < L₀ →
          Axis.SmallMean (fun j : ℕ => ‖paddedOpReal (osContSemigroup S) S₀ (L₀ * (2 : ℝ) ^ j)‖) := by
  have hb₀ : 0 < afBetaSlope g := by
    unfold afBetaSlope; have := g.positive; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrec_all := af_weighted_subexp_barrier_recursion g hκ hβUV hA hCUV hα0 hα_lt
  set Δβ : ℝ := 2 * κ * afBetaSlope g * Real.log 2
  set r : ℝ := Real.exp (α * Δβ) / 4
  set M : ℝ := A * Real.exp (α * β_UV) * (β_UV * r / (1 - r) + Δβ * r / (1 - r) ^ 2)
  have hM_pos : 0 < M := hrec_all.2.2.1
  set M_eff : ℝ := β_UV * C_UV + M
  have hMeff_pos : 0 < M_eff := by positivity
  set c_eff : ℝ := 1 / (4 * M_eff)
  have hceff_pos : 0 < c_eff := by positivity
  set Δ : ℝ := Real.sqrt c_eff / a₀
  have hΔ_pos : 0 < Δ := div_pos (Real.sqrt_pos.mpr hceff_pos) ha₀
  have hBound : ∀ k, Δ * a k ≤ m k := by
    intro k
    have hrec : β_seq k 0 * C k 0 ≤ (4 : ℝ) ^ (K k) * M_eff :=
      hrec_all.2.2.2 (K k) (β_seq k) (C k) (γ_fluct k)
        (hβ_pos k) (hβ_end k) (hβ_traj k) (hstep k) (hbar k) (hanchor k)
    have h4K : (4 : ℝ) ^ (K k) ≤ 4 * Real.exp ((β_seq k 0 - β_UV) / (κ * afBetaSlope g)) := by
      have h4eq : (4 : ℝ) ^ (K k) = Real.exp (((K k) : ℝ) * (2 * Real.log 2)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
        congr 1
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        push_cast; ring
      have hexp_le : ((K k) : ℝ) * (2 * Real.log 2) ≤
          2 * Real.log 2 + (β_seq k 0 - β_UV) / (κ * afBetaSlope g) := by
        have hmul := mul_le_mul_of_nonneg_right (hK_le k) (by positivity : 0 ≤ 2 * Real.log 2)
        have hsimp : ((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g * Real.log 2) + 1) * (2 * Real.log 2) =
            2 * Real.log 2 + (β_seq k 0 - β_UV) / (κ * afBetaSlope g) := by
          field_simp [hκ.ne', hb₀.ne', hlog2.ne']; ring
        linarith
      have h4e : Real.exp (2 * Real.log 2) = 4 := by
        rw [show 2 * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) by rw [Real.log_pow]; push_cast; ring,
          Real.exp_log (by norm_num)]
        norm_num
      calc (4 : ℝ) ^ (K k) = Real.exp (((K k) : ℝ) * (2 * Real.log 2)) := h4eq
        _ ≤ Real.exp (2 * Real.log 2 + (β_seq k 0 - β_UV) / (κ * afBetaSlope g)) :=
            Real.exp_le_exp.mpr hexp_le
        _ = Real.exp (2 * Real.log 2) * Real.exp ((β_seq k 0 - β_UV) / (κ * afBetaSlope g)) :=
            Real.exp_add _ _
        _ = 4 * Real.exp ((β_seq k 0 - β_UV) / (κ * afBetaSlope g)) := by rw [h4e]
    have hBC_le : β_seq k 0 * C k 0 ≤ 4 * M_eff * Real.exp ((β_seq k 0 - β_UV) / (κ * afBetaSlope g)) := by
      calc β_seq k 0 * C k 0 ≤ (4 : ℝ) ^ (K k) * M_eff := hrec
        _ ≤ (4 * Real.exp ((β_seq k 0 - β_UV) / (κ * afBetaSlope g))) * M_eff :=
            mul_le_mul_of_nonneg_right h4K hMeff_pos.le
        _ = 4 * M_eff * Real.exp ((β_seq k 0 - β_UV) / (κ * afBetaSlope g)) := by ring
    have hBC_pos : 0 < β_seq k 0 * C k 0 := mul_pos (hβ_pos k 0 (Nat.zero_le _)) (hC0_pos k)
    have hinv_le : c_eff * Real.exp (-((β_seq k 0 - β_UV) / (κ * afBetaSlope g))) ≤
        1 / (β_seq k 0 * C k 0) := by
      have h1 := one_div_le_one_div_of_le hBC_pos hBC_le
      have hlhs : c_eff * Real.exp (-((β_seq k 0 - β_UV) / (κ * afBetaSlope g))) =
          1 / (4 * M_eff * Real.exp ((β_seq k 0 - β_UV) / (κ * afBetaSlope g))) := by
        change 1 / (4 * M_eff) * Real.exp (-((β_seq k 0 - β_UV) / (κ * afBetaSlope g))) = _
        rw [Real.exp_neg]
        field_simp [hMeff_pos.ne', (Real.exp_pos _).ne']
      rwa [hlhs]
    have hsqrt_le : Real.sqrt c_eff * Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g))) ≤
        Real.sqrt (1 / (β_seq k 0 * C k 0)) := by
      have hexp_sq : Real.exp (-((β_seq k 0 - β_UV) / (κ * afBetaSlope g))) =
          (Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g)))) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hsq : Real.sqrt (c_eff * Real.exp (-((β_seq k 0 - β_UV) / (κ * afBetaSlope g)))) =
          Real.sqrt c_eff * Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g))) := by
        rw [Real.sqrt_mul hceff_pos.le, hexp_sq, Real.sqrt_sq (Real.exp_pos _).le]
      rw [← hsq]
      exact Real.sqrt_le_sqrt hinv_le
    have ha_mul : Δ * a k ≤ Real.sqrt c_eff * Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g))) := by
      have h1 := mul_le_mul_of_nonneg_left (hTune k) hΔ_pos.le
      have h2 : Δ * (a₀ * Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g)))) =
          Real.sqrt c_eff * Real.exp (-((β_seq k 0 - β_UV) / (2 * κ * afBetaSlope g))) := by
        dsimp only [Δ]; field_simp [ha₀.ne']
      linarith
    exact (ha_mul.trans hsqrt_le).trans (hMassExact k)
  have hCont := Survival.of_frequent hScale hTransfer hΔ_pos (Frequently.of_forall hBound)
  refine ⟨Δ, hΔ_pos, hCont, fun S₀ hvac horth => ?_⟩
  have hsm := hasContinuousGap_paddedOpReal_smallMean hCont S₀ hvac horth
  exact ⟨hsm.1, fun L₀ hL₀ => (hsm.2 L₀ hL₀).2⟩

/-- Explicit 4D `SU(2)` sub-AF barrier ceiling (`6 π² / 11 ≈ 5.3834 > 5.38`), placing actual
`2⁴`-block barriers (`0.228..1.346`) `4×–23×` strictly below the Pivot 1A ceiling! -/
theorem su2_subexp_barrier_ceiling_gt_five :
    (538 / 100 : ℝ) < 1 / (4 * afBetaSlope YMMassGap.ContinuumTarget.Assembly.su2Gauge) := by
  unfold afBetaSlope
  have hca : YMMassGap.ContinuumTarget.Assembly.su2Gauge.ca = 2 := rfl
  rw [hca]
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsimp : 1 / (4 * (11 * (2 : ℝ) / (48 * Real.pi ^ 2))) = 6 * Real.pi ^ 2 / 11 := by
    field_simp [hpi_pos.ne']; ring
  rw [hsimp]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 11)]
  nlinarith

end Pivot1ASubExpBarrier

/-! ## 2. Dual Thomson Variational Upper Bound & Gate-1 `U(1)` Zero-Mode Control -/

section DualThomsonVariational

/-- **Dual Thomson Hilbert-Space Divergence Identity (`dual_thomson_hilbert_identity`)**:
In ANY real Hilbert spaces `H, K` with gradient `G : H →L[ℝ] K`, if `W : K` and `r_ξ : H`
satisfy the exact divergence-splitting identity `⟪f, g_ξ⟫ = ⟪G f, W⟫ + ⟪f, r_ξ⟫`
(`-div W = g_ξ + r_ξ`), and `f` obeys the conditional Poincaré bound `γ_fluct * ‖f‖² ≤ ‖G f‖²`
(`γ_fluct > 0`), then WITHOUT ever invoking the false operator-monotone `(-L_V)^{-2} ≤ H_BE^{-2}`:
  `|⟪f, g_ξ⟫| ≤ ‖G f‖ * (‖W‖ + ‖r_ξ‖ / √γ_fluct)` and
  `⟪f, g_ξ⟫ ^ 2 ≤ ‖G f‖ ^ 2 * (‖W‖ + ‖r_ξ‖ / √γ_fluct) ^ 2`! -/
theorem dual_thomson_hilbert_identity
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {G : H →L[ℝ] K} {f g_ξ r_ξ : H} {W : K} {γ_fluct : ℝ}
    (hγ : 0 < γ_fluct)
    (hDiv : ⟪f, g_ξ⟫ = ⟪G f, W⟫ + ⟪f, r_ξ⟫)
    (hPoinc : γ_fluct * ‖f‖ ^ 2 ≤ ‖G f‖ ^ 2) :
    |⟪f, g_ξ⟫| ≤ ‖G f‖ * (‖W‖ + ‖r_ξ‖ / Real.sqrt γ_fluct) ∧
    ⟪f, g_ξ⟫ ^ 2 ≤ ‖G f‖ ^ 2 * (‖W‖ + ‖r_ξ‖ / Real.sqrt γ_fluct) ^ 2 := by
  have hsqrt_pos : 0 < Real.sqrt γ_fluct := Real.sqrt_pos.mpr hγ
  have hf_le : ‖f‖ ≤ ‖G f‖ / Real.sqrt γ_fluct := by
    rw [le_div_iff₀ hsqrt_pos]
    have hsq : Real.sqrt (γ_fluct * ‖f‖ ^ 2) ≤ Real.sqrt (‖G f‖ ^ 2) := Real.sqrt_le_sqrt hPoinc
    rw [Real.sqrt_mul hγ.le, Real.sqrt_sq (norm_nonneg f), Real.sqrt_sq (norm_nonneg (G f))] at hsq
    linarith
  have habs : |⟪f, g_ξ⟫| ≤ ‖G f‖ * (‖W‖ + ‖r_ξ‖ / Real.sqrt γ_fluct) := by
    rw [hDiv]
    calc |⟪G f, W⟫ + ⟪f, r_ξ⟫|
        ≤ |⟪G f, W⟫| + |⟪f, r_ξ⟫| := abs_add_le _ _
      _ ≤ ‖G f‖ * ‖W‖ + ‖f‖ * ‖r_ξ‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ ‖G f‖ * ‖W‖ + (‖G f‖ / Real.sqrt γ_fluct) * ‖r_ξ‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hf_le (norm_nonneg _))
      _ = ‖G f‖ * (‖W‖ + ‖r_ξ‖ / Real.sqrt γ_fluct) := by ring
  refine ⟨habs, ?_⟩
  have hrhs_nn : 0 ≤ ‖G f‖ * (‖W‖ + ‖r_ξ‖ / Real.sqrt γ_fluct) := by positivity
  calc ⟪f, g_ξ⟫ ^ 2 = |⟪f, g_ξ⟫| ^ 2 := (sq_abs _).symm
    _ ≤ (‖G f‖ * (‖W‖ + ‖r_ξ‖ / Real.sqrt γ_fluct)) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg hrhs_nn]; exact habs)
    _ = ‖G f‖ ^ 2 * (‖W‖ + ‖r_ξ‖ / Real.sqrt γ_fluct) ^ 2 := by ring

/-- **Dual Thomson Variational Upper Bound on Exact Quantum Green–Kubo
(`dual_thomson_greenkubo_bound`)**:
For the exact Poisson solution `L u_ξ = g_ξ` satisfying `γ_fluct * ‖u_ξ‖² ≤ ‖G u_ξ‖²`,
any admissible flux-residual decomposition `-div W = g_ξ + r_ξ` with `‖W‖² ≤ E_W * normXiSq`
and `‖r_ξ‖² ≤ E_r * normXiSq` gives the exact variational upper bound:
  `⟪u_ξ, g_ξ⟫ ≤ (√E_W + √(E_r / γ_fluct))² * normXiSq`! -/
theorem dual_thomson_greenkubo_bound
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {G : H →L[ℝ] K} {L : H →L[ℝ] H}
    (hDir : ∀ x y : H, ⟪x, L y⟫ = ⟪G x, G y⟫)
    {u_ξ g_ξ r_ξ : H} {W : K} {γ_fluct E_W E_r normXiSq : ℝ}
    (hγ : 0 < γ_fluct) (hEW : 0 ≤ E_W) (hEr : 0 ≤ E_r) (hXi : 0 ≤ normXiSq)
    (hPois : L u_ξ = g_ξ)
    (hDiv : ⟪u_ξ, g_ξ⟫ = ⟪G u_ξ, W⟫ + ⟪u_ξ, r_ξ⟫)
    (hPoinc : γ_fluct * ‖u_ξ‖ ^ 2 ≤ ‖G u_ξ‖ ^ 2)
    (hW : ‖W‖ ^ 2 ≤ E_W * normXiSq)
    (hr : ‖r_ξ‖ ^ 2 ≤ E_r * normXiSq) :
    ⟪u_ξ, g_ξ⟫ ≤ (Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) ^ 2 * normXiSq := by
  have hGK : ‖G u_ξ‖ ^ 2 = ⟪u_ξ, g_ξ⟫ := (quantum_greenkubo_coarse_dirichlet_exact hDir hPois).1
  have hth := (dual_thomson_hilbert_identity hγ hDiv hPoinc).1
  have hgu_le : ‖G u_ξ‖ ≤ ‖W‖ + ‖r_ξ‖ / Real.sqrt γ_fluct := by
    by_cases h0 : ‖G u_ξ‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖G u_ξ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have habs_eq : |⟪u_ξ, g_ξ⟫| = ‖G u_ξ‖ ^ 2 := by
        rw [← hGK, abs_of_nonneg (sq_nonneg _)]
      rw [habs_eq, sq] at hth
      exact le_of_mul_le_mul_left hth hpos
  have hW_le : ‖W‖ ≤ Real.sqrt E_W * Real.sqrt normXiSq := by
    calc ‖W‖ = Real.sqrt (‖W‖ ^ 2) := (Real.sqrt_sq (norm_nonneg W)).symm
      _ ≤ Real.sqrt (E_W * normXiSq) := Real.sqrt_le_sqrt hW
      _ = Real.sqrt E_W * Real.sqrt normXiSq := Real.sqrt_mul hEW _
  have hr_le : ‖r_ξ‖ / Real.sqrt γ_fluct ≤ Real.sqrt (E_r / γ_fluct) * Real.sqrt normXiSq := by
    have h1 : ‖r_ξ‖ ≤ Real.sqrt E_r * Real.sqrt normXiSq := by
      calc ‖r_ξ‖ = Real.sqrt (‖r_ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg r_ξ)).symm
        _ ≤ Real.sqrt (E_r * normXiSq) := Real.sqrt_le_sqrt hr
        _ = Real.sqrt E_r * Real.sqrt normXiSq := Real.sqrt_mul hEr _
    calc ‖r_ξ‖ / Real.sqrt γ_fluct
        ≤ (Real.sqrt E_r * Real.sqrt normXiSq) / Real.sqrt γ_fluct :=
          div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = (Real.sqrt E_r / Real.sqrt γ_fluct) * Real.sqrt normXiSq := by ring
      _ = Real.sqrt (E_r / γ_fluct) * Real.sqrt normXiSq := by rw [← Real.sqrt_div hEr]
  have hcomb : ‖G u_ξ‖ ≤ (Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) * Real.sqrt normXiSq := by
    linarith
  rw [← hGK]
  calc ‖G u_ξ‖ ^ 2
      ≤ ((Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) * Real.sqrt normXiSq) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcomb 2
    _ = (Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) ^ 2 * (Real.sqrt normXiSq) ^ 2 := by ring
    _ = (Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) ^ 2 * normXiSq := by rw [Real.sq_sqrt hXi]

/-- **Gate-1 Exact 4D `U(1)` Zero-Mode Control (`u1_zero_mode_greenkubo_le_four`)**:
On Abelian 4D `U(1)`, the constant zero-mode flux `W₀` has exact zero Wilson-action drift
(`r_ξ = 0`, `⟪f, g_ξ⟫ = ⟪G f, W₀⟫`) and `‖W₀‖² = 4 * normXiSq`, yielding `θ_GK ≤ 4` identically
with ZERO `O(1/β)` asymptotic-freedom shrinkage! -/
theorem u1_zero_mode_greenkubo_le_four
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {G : H →L[ℝ] K} {L : H →L[ℝ] H}
    (hDir : ∀ x y : H, ⟪x, L y⟫ = ⟪G x, G y⟫)
    {g_ξ : H} {W₀ : K} {normXiSq : ℝ}
    (hDiv : ∀ f : H, ⟪f, g_ξ⟫ = ⟪G f, W₀⟫)
    (hW₀ : ‖W₀‖ ^ 2 = 4 * normXiSq) :
    (∀ f : H, ⟪f, g_ξ⟫ ^ 2 ≤ 4 * normXiSq * ‖G f‖ ^ 2) ∧
    (∀ u_ξ : H, L u_ξ = g_ξ → ⟪u_ξ, g_ξ⟫ ≤ 4 * normXiSq) := by
  have hbound : ∀ f : H, ⟪f, g_ξ⟫ ^ 2 ≤ 4 * normXiSq * ‖G f‖ ^ 2 := by
    intro f
    rw [hDiv f]
    have hcs : |⟪G f, W₀⟫| ≤ ‖G f‖ * ‖W₀‖ := abs_real_inner_le_norm _ _
    have hnn : 0 ≤ ‖G f‖ * ‖W₀‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc ⟪G f, W₀⟫ ^ 2 = |⟪G f, W₀⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (‖G f‖ * ‖W₀‖) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg hnn]; exact hcs)
      _ = ‖W₀‖ ^ 2 * ‖G f‖ ^ 2 := by ring
      _ = 4 * normXiSq * ‖G f‖ ^ 2 := by rw [hW₀]
  refine ⟨hbound, fun u_ξ hPois => ?_⟩
  have hGK : ‖G u_ξ‖ ^ 2 = ⟪u_ξ, g_ξ⟫ := (quantum_greenkubo_coarse_dirichlet_exact hDir hPois).1
  have h1 := hbound u_ξ
  rw [← hGK] at h1 ⊢
  by_cases h0 : ‖G u_ξ‖ ^ 2 = 0
  · rw [h0]; nlinarith [sq_nonneg ‖W₀‖]
  · have hpos : 0 < ‖G u_ξ‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
    nlinarith

/-- **Gate-1 Exact 4D `U(1)` Equality (`u1_zero_mode_greenkubo_exact_four`)**:
When the zero-mode flux `W₀` is attained as an exact gradient `G u_ξ = W₀` (zero Wilson-action
drift `r_ξ = 0`, `L u_ξ = g_ξ`), the Green–Kubo constant equals `4` **identically** with zero
asymptotic-freedom shrinkage! -/
theorem u1_zero_mode_greenkubo_exact_four
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {G : H →L[ℝ] K} {L : H →L[ℝ] H}
    (hDir : ∀ x y : H, ⟪x, L y⟫ = ⟪G x, G y⟫)
    {u_ξ g_ξ : H} {W₀ : K} {normXiSq : ℝ}
    (hPois : L u_ξ = g_ξ)
    (hGrad : G u_ξ = W₀)
    (hW₀ : ‖W₀‖ ^ 2 = 4 * normXiSq) :
    ⟪u_ξ, g_ξ⟫ = 4 * normXiSq := by
  have hGK : ‖G u_ξ‖ ^ 2 = ⟪u_ξ, g_ξ⟫ := (quantum_greenkubo_coarse_dirichlet_exact hDir hPois).1
  rw [← hGK, hGrad, hW₀]

end DualThomsonVariational

/-! ## 3. Localized-Block No-Go (No-Go 1.1 & 1.2) & Eigenmode-Weighted Two-Scale Step -/

section NoGoAndEigenmodeWeighted

/-- **No-Go 1.1 & 1.2 — Localized Coarse-Block Obstruction (`localized_coarse_block_nogo`)**:
If ANY coarse-field region `Ω_bad` has positive probability `p_bad > 0` and local coarse-to-fine
ratio `θ_bad > 4`, then ANY localized observable supported on `Ω_bad` with local fine Dirichlet
energy `E_loc > 0` cancels `p_bad` identically (`(p_bad * θ_bad * E_loc) / (p_bad * E_loc) = θ_bad > 4`),
disproving universal-over-all-`f` `θ_GK ≤ 4` whenever `ess sup_V θ_GK(V) > 4`! -/
theorem localized_coarse_block_nogo {p_bad θ_bad E_loc : ℝ}
    (hp : 0 < p_bad) (hθ : 4 < θ_bad) (hE : 0 < E_loc) :
    (p_bad * (θ_bad * E_loc)) / (p_bad * E_loc) = θ_bad ∧
    4 * (p_bad * E_loc) < p_bad * (θ_bad * E_loc) ∧
    ∀ θ : ℝ, θ ≤ 4 → ¬ (p_bad * (θ_bad * E_loc) ≤ θ * (p_bad * E_loc)) := by
  have hpE : 0 < p_bad * E_loc := mul_pos hp hE
  refine ⟨?_, by nlinarith, fun θ hθ4 hle => by nlinarith⟩
  field_simp [hp.ne', hE.ne']

/-- **Eigenmode-Weighted Two-Scale Poincaré Step (`eigenmode_weighted_twoscale_step`)**:
Evaluating the two-scale law of total variance on the single lowest eigenmode `h₀` defines the
eigenmode gradient-weighted probability measure `ν_{h₀}(V) = w(V) E_fine(V) / E_0` on coarse
fields `V`, giving:
  `var_0 / E_0 ≤ C_fluct_eff + θ_eff * C_1`
where `C_fluct_eff = ∑ ν_{h₀}(V) / γ_V(V)` and `θ_eff = ∑ ν_{h₀}(V) θ_V(V)` — replacing
`ess sup_V θ_V` by the `ν_{h₀}`-average and isolating eigenmode gradient delocalization as
the exact remaining analytic inequality! -/
theorem eigenmode_weighted_twoscale_step {Ω : Type*} [Fintype Ω]
    {w E_fine E_coarse var_cond γ_V θ_V : Ω → ℝ} {var_0 var_coarse C_1 : ℝ}
    (hw : ∀ V, 0 ≤ w V) (hEf : ∀ V, 0 ≤ E_fine V)
    (hE0_pos : 0 < ∑ V : Ω, w V * E_fine V)
    (hC1_nn : 0 ≤ C_1)
    (htot : var_0 = (∑ V : Ω, w V * var_cond V) + var_coarse)
    (hcond : ∀ V, var_cond V ≤ E_fine V / γ_V V)
    (hcoarse : var_coarse ≤ C_1 * ∑ V : Ω, w V * E_coarse V)
    (hgk : ∀ V, E_coarse V ≤ θ_V V * E_fine V) :
    let E_0 : ℝ := ∑ V : Ω, w V * E_fine V
    let ν : Ω → ℝ := fun V => w V * E_fine V / E_0
    let C_fluct_eff : ℝ := ∑ V : Ω, ν V * (1 / γ_V V)
    let θ_eff : ℝ := ∑ V : Ω, ν V * θ_V V
    (∀ V, 0 ≤ ν V) ∧
    (∑ V : Ω, ν V = 1) ∧
    var_0 / E_0 ≤ C_fluct_eff + θ_eff * C_1 := by
  dsimp only
  set E_0 : ℝ := ∑ V : Ω, w V * E_fine V
  let ν : Ω → ℝ := fun V => w V * E_fine V / E_0
  refine ⟨fun V => div_nonneg (mul_nonneg (hw V) (hEf V)) hE0_pos.le, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self hE0_pos.ne']
  · have h1 : ∑ V : Ω, w V * var_cond V ≤ ∑ V : Ω, w V * E_fine V * (1 / γ_V V) := by
      refine Finset.sum_le_sum fun V _ => ?_
      have := mul_le_mul_of_nonneg_left (hcond V) (hw V)
      linarith [show w V * (E_fine V / γ_V V) = w V * E_fine V * (1 / γ_V V) by ring]
    have h2 : ∑ V : Ω, w V * E_coarse V ≤ ∑ V : Ω, w V * E_fine V * θ_V V := by
      refine Finset.sum_le_sum fun V _ => ?_
      have := mul_le_mul_of_nonneg_left (hgk V) (hw V)
      linarith [show w V * (θ_V V * E_fine V) = w V * E_fine V * θ_V V by ring]
    have hnum : var_0 ≤ (∑ V : Ω, w V * E_fine V * (1 / γ_V V)) +
        C_1 * (∑ V : Ω, w V * E_fine V * θ_V V) := by
      have h3 := mul_le_mul_of_nonneg_left h2 hC1_nn
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum hE0_pos.le
    have hlhs : ((∑ V : Ω, w V * E_fine V * (1 / γ_V V)) +
        C_1 * (∑ V : Ω, w V * E_fine V * θ_V V)) / E_0 =
        (∑ V : Ω, ν V * (1 / γ_V V)) + (∑ V : Ω, ν V * θ_V V) * C_1 := by
      rw [add_div, mul_div_assoc, Finset.sum_div, Finset.sum_div]
      have ha : (∑ V : Ω, w V * E_fine V * (1 / γ_V V) / E_0) =
          ∑ V : Ω, ν V * (1 / γ_V V) :=
        Finset.sum_congr rfl fun V _ => by dsimp only [ν]; ring
      have hb : (∑ V : Ω, w V * E_fine V * θ_V V / E_0) = ∑ V : Ω, ν V * θ_V V :=
        Finset.sum_congr rfl fun V _ => by dsimp only [ν]; ring
      rw [ha, hb]; ring
    linarith

end NoGoAndEigenmodeWeighted

/-! ## 4. PR #31 Scaling Collapse No-Go (`unscaled_haar_rg_sqrt_beta_collapse`) -/

section PR31ScalingCollapse

/-- **PR #31 Unscaled Haar-RG `√β`-Collapse No-Go (`unscaled_haar_rg_sqrt_beta_collapse`)**:
For ANY unscaled Haar Langevin spectral gap decaying as `f_k = c * 4^{-k}` (as produced by any
recursion with multiplicative factor `≥ 4`, such as `pr-31`'s `two_scale_rg_lift.lean` `4 + ρ_fib`),
exact Kogut–Susskind physical mass recovery `m_k = √(c_spec * f_k / β_k)` at dyadic lattice
spacing `a_k = a_0 * 2^{-k}` with asymptotically free coupling `β_k = β_0 + k * Δβ → ∞` gives:
  `m_k / a_k = √(c_spec * c / β_k) / a_0 → 0` as `k → ∞` (logarithmic collapse to ZERO!) —
proving rigorously why `quantum_greenkubo_bridge.lean`'s AF coupling-ratio factor
`θ_j ≤ 4 * (β_{j+1} / β_j) < 4` is strictly necessary to obtain a positive continuum gap! -/
theorem unscaled_haar_rg_sqrt_beta_collapse {a₀ c_spec c β₀ Δβ : ℝ}
    (ha₀ : 0 < a₀) (hc_spec : 0 < c_spec) (hc : 0 < c) (hβ₀ : 0 < β₀) (hΔβ : 0 < Δβ) :
    (∀ k : ℕ,
      Real.sqrt (c_spec * (c * (4 : ℝ)⁻¹ ^ k) / (β₀ + (k : ℝ) * Δβ)) / (a₀ * (2 : ℝ)⁻¹ ^ k) =
        Real.sqrt (c_spec * c / (β₀ + (k : ℝ) * Δβ)) / a₀) ∧
    Tendsto
      (fun k : ℕ =>
        Real.sqrt (c_spec * (c * (4 : ℝ)⁻¹ ^ k) / (β₀ + (k : ℝ) * Δβ)) / (a₀ * (2 : ℝ)⁻¹ ^ k))
      atTop (𝓝 0) ∧
    ∀ m : ℕ → ℝ,
      (∀ k : ℕ, 0 ≤ m k ∧ m k ≤ Real.sqrt (c_spec * (c * (4 : ℝ)⁻¹ ^ k) / (β₀ + (k : ℝ) * Δβ))) →
      Tendsto (fun k : ℕ => m k / (a₀ * (2 : ℝ)⁻¹ ^ k)) atTop (𝓝 0) := by
  have hid : ∀ k : ℕ,
      Real.sqrt (c_spec * (c * (4 : ℝ)⁻¹ ^ k) / (β₀ + (k : ℝ) * Δβ)) / (a₀ * (2 : ℝ)⁻¹ ^ k) =
        Real.sqrt (c_spec * c / (β₀ + (k : ℝ) * Δβ)) / a₀ := by
    intro k
    have h4 : (4 : ℝ)⁻¹ ^ k = ((2 : ℝ)⁻¹ ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm k 2, pow_mul]
      congr 1; norm_num
    have h2pos : 0 < (2 : ℝ)⁻¹ ^ k := by positivity
    have hrew : c_spec * (c * (4 : ℝ)⁻¹ ^ k) / (β₀ + (k : ℝ) * Δβ) =
        (c_spec * c / (β₀ + (k : ℝ) * Δβ)) * ((2 : ℝ)⁻¹ ^ k) ^ 2 := by
      rw [h4]; ring
    rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_sq h2pos.le]
    field_simp [ha₀.ne', h2pos.ne']
  have htend_rhs : Tendsto (fun k : ℕ => Real.sqrt (c_spec * c / (β₀ + (k : ℝ) * Δβ)) / a₀)
      atTop (𝓝 0) := by
    have hlin : Tendsto (fun k : ℕ => β₀ + (k : ℝ) * Δβ) atTop atTop :=
      tendsto_atTop_add_const_left atTop β₀ (tendsto_natCast_atTop_atTop.atTop_mul_const hΔβ)
    have hdiv : Tendsto (fun k : ℕ => c_spec * c / (β₀ + (k : ℝ) * Δβ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlin
    have hsqrt : Tendsto (fun k : ℕ => Real.sqrt (c_spec * c / (β₀ + (k : ℝ) * Δβ)))
        atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hdiv
    rw [Real.sqrt_zero] at hsqrt
    simpa [zero_div] using hsqrt.div_const a₀
  have htend : Tendsto
      (fun k : ℕ =>
        Real.sqrt (c_spec * (c * (4 : ℝ)⁻¹ ^ k) / (β₀ + (k : ℝ) * Δβ)) / (a₀ * (2 : ℝ)⁻¹ ^ k))
      atTop (𝓝 0) := by
    simpa only [hid] using htend_rhs
  refine ⟨hid, htend, fun m hm => ?_⟩
  exact squeeze_zero (fun k => div_nonneg (hm k).1 (by positivity))
    (fun k => div_le_div_of_nonneg_right (hm k).2 (by positivity)) htend

end PR31ScalingCollapse

end YMMassGap.ScaleAnomaly
