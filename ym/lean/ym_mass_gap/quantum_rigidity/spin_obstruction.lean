module

public import ym_mass_gap.quantum_rigidity.spin_coins
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The independent signs obstruct exponential decay (shift-bits.md §5)

The volume limit is taken at each fixed time. Even with positivity, monotonicity
and all tilted squares, the limiting correlation defeats every late exponential
bound and admits no fixed fractional drop arbitrarily far out.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Filter Set
open scoped Topology
namespace YMMassGap.SpinCoins

theorem infinite_antitone : Antitone infinite := by
  intro i j hij
  simp only [identification, SpinControl.integral_form]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hi (s : ℝ) : IntegrableOn
      (fun θ : ℝ => sin (θ/2)^2 * exp (-4*s*sin (θ/2)^2)) (Icc (-π) π) :=
    (show Continuous _ by fun_prop).integrableOn_Icc
  apply integral_mono (hi j) (hi i)
  intro θ
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hij) (by norm_num)) (sq_nonneg _)

theorem infinite_pos (k : ℕ) : 0 < infinite k := by
  obtain ⟨j,hj,h⟩ := ((eventually_ge_atTop k).and
    (power_law.eventually (lt_mem_nhds (by positivity : 0 < 1/(16*√π))))).exists
  exact lt_of_lt_of_le (pos_of_mul_pos_right h (by positivity)) (infinite_antitone hj)

theorem infinite_tends_zero : Tendsto infinite atTop (𝓝 0) := by
  have grow : Tendsto (fun k : ℕ => (√(k:ℝ))^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply (power_law.div_atTop grow).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact mul_div_cancel_left₀ _ (by positivity)

theorem no_contraction {q : ℝ} (hq : q < 1) :
    ¬ ∃ᶠ k in atTop, infinite (k+1) ≤ q * infinite k := by
  intro drops
  obtain ⟨k,hk,h⟩ := (drops.and_eventually (ratio.eventually (lt_mem_nhds hq))).exists
  exact hk.not_gt ((lt_div_iff₀ (infinite_pos k)).mp h)

theorem no_late_drops {γ : ℝ} (hγ : 0 < γ) :
    ¬ ∃ᶠ k in atTop, exp γ * infinite (k+1) ≤ infinite k := by
  intro drops
  apply no_contraction (exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
  apply drops.mono
  intro k hk
  rw [exp_neg, ← div_eq_inv_mul, le_div_iff₀ (exp_pos γ), mul_comm]
  exact hk

theorem no_exponential (C : ℝ) {m : ℝ} (hm : 0 < m) :
    ¬ ∀ᶠ k in atTop, infinite k ≤ C * exp (-m * k) := by
  intro bound
  have decay := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (1/2 * (↑(3 : ℕ) : ℝ)) m hm).comp tendsto_natCast_atTop_atTop).const_mul C
  have impossible := le_of_tendsto_of_tendsto power_law decay (by
    filter_upwards [bound] with k hk
    simp only [Function.comp_apply, Real.rpow_mul_natCast (Nat.cast_nonneg k),
      ← Real.sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (√(k:ℝ))^3)).trans_eq
      (mul_left_comm _ _ _))
  rw [mul_zero] at impossible
  exact (by positivity : 0 < 1/(16*√π)).not_ge impossible

/-- A counterexample among positive decreasing sequences to deriving either
conclusion from the tilted squares, even when the sequence tends to zero. -/
theorem squares_insufficient :
    ¬ (∀ D : ℕ → ℝ, (∀ k, 0 < D k) → Antitone D → Tendsto D atTop (𝓝 0) →
      (∀ k γ, 0 ≤ D k - 2*exp γ*D (k+1) + (exp γ)^2*D (k+2)) →
      (∃ C m : ℝ, 0 < m ∧ ∀ᶠ k in atTop, D k ≤ C * exp (-m * k)) ∨
      (∃ γ : ℝ, 0 < γ ∧ ∃ᶠ k in atTop, exp γ * D (k+1) ≤ D k)) := by
  intro claim
  rcases claim infinite infinite_pos infinite_antitone infinite_tends_zero squares with
    ⟨C,m,hm,h⟩ | ⟨γ,hγ,h⟩
  · exact no_exponential C hm h
  · exact no_late_drops hγ h

end YMMassGap.SpinCoins
