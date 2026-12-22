module

public import MassGap.QuantumRigidity.MinimalContinuum
public import MassGap.QuantumRigidity.SUNAlgebra

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators
open Real Filter Topology
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.ReciprocalRigidity
open YMMassGap.QuantumRigidity.MinimalBridge

namespace YMMassGap.QuantumRigidity.ScalingFormula

def suNBeta0 (N : ℕ) : ℝ :=
  11 * (N : ℝ) / (48 * Real.pi ^ 2)

def suNAsympRate (N : ℕ) : ℝ :=
  12 * Real.pi ^ 2 / (11 * (N : ℝ) ^ 2)

def latSpacing (Λ c β : ℝ) : ℝ :=
  Λ⁻¹ * Real.exp (-c * β)

lemma suNBeta0_pos {N : ℕ} (hN : 1 ≤ N) : 0 < suNBeta0 N := by
  unfold suNBeta0
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  positivity

lemma suNAsympRate_pos {N : ℕ} (hN : 1 ≤ N) : 0 < suNAsympRate N := by
  unfold suNAsympRate
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  positivity

lemma suNAsympRate_eq_inv_four_N_b0 {N : ℕ} (hN : 1 ≤ N) :
    suNAsympRate N = 1 / (4 * (N : ℝ) * suNBeta0 N) := by
  unfold suNAsympRate suNBeta0
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN))
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hNne, hpi]
  ring

lemma latSpacing_pos {Λ c : ℝ} (hΛ : 0 < Λ) (β : ℝ) : 0 < latSpacing Λ c β := by
  unfold latSpacing
  exact mul_pos (inv_pos.mpr hΛ) (Real.exp_pos _)

lemma pow_mul_exp_neg_le {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) (p : ℕ) :
    β ^ p * Real.exp (-c * β) ≤ (((p + 1).factorial : ℝ) / c ^ (p + 1)) / β := by
  have hx : 0 ≤ c * β := mul_nonneg hc.le hβ.le
  have hsum := Real.pow_div_factorial_le_exp (c * β) hx (p + 1)
  have hfac : (0 : ℝ) < ((p + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hexp_pos : 0 < Real.exp (c * β) := Real.exp_pos _
  have hmul : (c * β) ^ (p + 1) ≤ ((p + 1).factorial : ℝ) * Real.exp (c * β) := by
    have := mul_le_mul_of_nonneg_right hsum hfac.le
    rw [div_mul_cancel₀ _ hfac.ne'] at this
    linarith
  have hmul2 : (c * β) ^ (p + 1) * Real.exp (-c * β) ≤ ((p + 1).factorial : ℝ) := by
    have := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-c * β)).le
    have hcancel : Real.exp (c * β) * Real.exp (-c * β) = 1 := by
      rw [← Real.exp_add]; simp
    rw [mul_assoc, hcancel, mul_one] at this
    exact this
  have hpow : (c * β) ^ (p + 1) = (c ^ (p + 1) * β) * β ^ p := by
    rw [mul_pow, pow_succ']; ring
  rw [hpow, mul_assoc] at hmul2
  have hden_pos : 0 < c ^ (p + 1) * β := mul_pos (pow_pos hc (p + 1)) hβ
  have hdiv : β ^ p * Real.exp (-c * β) ≤ ((p + 1).factorial : ℝ) / (c ^ (p + 1) * β) :=
    (le_div_iff₀' hden_pos).mpr hmul2
  simpa [div_div] using hdiv

theorem exp_scale_superpolynomial_decay {Λ c : ℝ} (hΛ : 0 < Λ) (hc : 0 < c) (p : ℕ) :
    (∀ β : ℝ, 0 < β →
      β ^ p * latSpacing Λ c β ≤ Λ⁻¹ * (((p + 1).factorial : ℝ) / c ^ (p + 1)) / β) ∧
    Tendsto (fun β : ℝ => β ^ p * latSpacing Λ c β) atTop (nhds 0) := by
  have hbd : ∀ β : ℝ, 0 < β →
      β ^ p * latSpacing Λ c β ≤ Λ⁻¹ * (((p + 1).factorial : ℝ) / c ^ (p + 1)) / β := by
    intro β hβ
    unfold latSpacing
    have h := pow_mul_exp_neg_le hc hβ p
    have h1 := mul_le_mul_of_nonneg_left h (inv_pos.mpr hΛ).le
    calc
      β ^ p * (Λ⁻¹ * Real.exp (-c * β)) = Λ⁻¹ * (β ^ p * Real.exp (-c * β)) := by ring
      _ ≤ Λ⁻¹ * (((p + 1).factorial : ℝ) / c ^ (p + 1) / β) := h1
      _ = Λ⁻¹ * (((p + 1).factorial : ℝ) / c ^ (p + 1)) / β := by ring
  refine ⟨hbd, ?_⟩
  set C : ℝ := Λ⁻¹ * (((p + 1).factorial : ℝ) / c ^ (p + 1))
  have hlimC : Tendsto (fun β : ℝ => C / β) atTop (nhds 0) := by
    simpa [div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero.const_mul C)
  refine squeeze_zero' ?_ ?_ hlimC
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact mul_nonneg (pow_nonneg hβ.le p) (latSpacing_pos hΛ β).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact hbd β hβ

lemma latSpacing_tendsto_zero {Λ c : ℝ} (hΛ : 0 < Λ) (hc : 0 < c) :
    Tendsto (fun β : ℝ => latSpacing Λ c β) atTop (nhds 0) := by
  simpa using (exp_scale_superpolynomial_decay hΛ hc 0).2

lemma one_sub_le_neg_log {lam : ℝ} (hlam : 0 < lam) : 1 - lam ≤ -Real.log lam := by
  have h := Real.add_one_le_exp (-Real.log lam)
  rw [Real.exp_neg, Real.exp_log hlam] at h

  linarith [Real.log_le_sub_one_of_pos hlam]

theorem log_rate_diverges_of_power_floor {Λ c K : ℝ} (hΛ : 0 < Λ) (hc : 0 < c)
    (hK : 0 < K) (p : ℕ) {lam : ℝ → ℝ}
    (hlam_pos : ∀ᶠ β in atTop, 0 < lam β)
    (hpert : ∀ᶠ β in atTop, K / β ^ p ≤ 1 - lam β) :
    Tendsto (fun β : ℝ => -Real.log (lam β) / latSpacing Λ c β) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  set ε : ℝ := K / (max M 0 + 1)
  have hε : 0 < ε := by positivity
  have hlim := (exp_scale_superpolynomial_decay hΛ hc p).2
  have hev : ∀ᶠ β in atTop, β ^ p * latSpacing Λ c β < ε :=
    (tendsto_order.mp hlim).2 ε hε
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ), hlam_pos, hpert] with β hsmall hβ hpos hdef
  have hlog : K / β ^ p ≤ -Real.log (lam β) := hdef.trans (one_sub_le_neg_log hpos)
  have ha_pos : 0 < latSpacing Λ c β := latSpacing_pos hΛ β
  have hbp_pos : 0 < β ^ p := pow_pos hβ p
  have hprod_pos : 0 < β ^ p * latSpacing Λ c β := mul_pos hbp_pos ha_pos
  have h1 : K / (β ^ p * latSpacing Λ c β) ≤ -Real.log (lam β) / latSpacing Λ c β := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hlog ha_pos.le
  have h2 : max M 0 + 1 ≤ K / (β ^ p * latSpacing Λ c β) := by
    rw [le_div_iff₀ hprod_pos]
    have hmul := mul_lt_mul_of_pos_left hsmall (by positivity : 0 < max M 0 + 1)
    have hcancel : (max M 0 + 1) * ε = K := by
      dsimp only [ε]; field_simp [show max M 0 + 1 ≠ 0 by positivity]
    linarith
  have h3 : M ≤ max M 0 + 1 := by linarith [le_max_left M 0]
  linarith

def blockingSteps (Λ c τ β : ℝ) : ℕ :=
  Nat.floor (τ / latSpacing Λ c β)

theorem physical_scale_blocking_amplification {Λ c δ τ : ℝ}
    (hΛ : 0 < Λ) (hc : 0 < c) (hδ : 0 < δ) (_hτ : 0 < τ) {lam : ℝ → ℝ}
    (hlam_nn : ∀ β, 0 ≤ lam β)
    (hres : ∀ β, δ * latSpacing Λ c β ≤ 1 - lam β) :
    (∀ β : ℝ, lam β ^ blockingSteps Λ c τ β ≤
      Real.exp (-δ * τ + δ * latSpacing Λ c β)) ∧
    (∀ ε > 0, ∀ᶠ β in atTop, lam β ^ blockingSteps Λ c τ β ≤ Real.exp (-δ * τ) + ε) := by
  have hbound : ∀ β : ℝ,
      lam β ^ blockingSteps Λ c τ β ≤ Real.exp (-δ * τ + δ * latSpacing Λ c β) := by
    intro β
    set a := latSpacing Λ c β
    have ha : 0 < a := latSpacing_pos hΛ β
    set k : ℕ := blockingSteps Λ c τ β
    have hlam_exp : lam β ≤ Real.exp (-(δ * a)) := by
      have h1 : lam β ≤ 1 - δ * a := by linarith [hres β]
      have h2 := Real.add_one_le_exp (-(δ * a))
      linarith
    have hpow : lam β ^ k ≤ Real.exp (-(δ * a)) ^ k :=
      pow_le_pow_left₀ (hlam_nn β) hlam_exp k
    rw [← Real.exp_natCast_mul] at hpow
    have hfloor : τ / a - 1 < (k : ℝ) := by
      have hlt := Nat.lt_floor_add_one (τ / a)
      dsimp only [k, blockingSteps, a] at hlt ⊢
      linarith
    have hka : τ - a ≤ (k : ℝ) * a := by
      have := mul_lt_mul_of_pos_right hfloor ha
      rw [sub_mul, div_mul_cancel₀ _ ha.ne', one_mul] at this
      exact this.le
    refine hpow.trans (Real.exp_le_exp.mpr ?_)
    have hneg : (k : ℝ) * (-(δ * a)) = -δ * ((k : ℝ) * a) := by ring
    rw [hneg]
    nlinarith
  refine ⟨hbound, ?_⟩
  intro ε hε
  have hlim : Tendsto (fun β : ℝ => Real.exp (-δ * τ + δ * latSpacing Λ c β)) atTop
      (nhds (Real.exp (-δ * τ))) := by
    have harg : Tendsto (fun β : ℝ => -δ * τ + δ * latSpacing Λ c β) atTop (nhds (-δ * τ)) := by
      simpa [mul_zero, add_zero] using
        tendsto_const_nhds.add ((latSpacing_tendsto_zero hΛ hc).const_mul δ)
    exact (Real.continuous_exp.tendsto _).comp harg
  have hev : ∀ᶠ β in atTop,
      Real.exp (-δ * τ + δ * latSpacing Λ c β) < Real.exp (-δ * τ) + ε :=
    (tendsto_order.mp hlim).2 (Real.exp (-δ * τ) + ε) (by linarith)
  filter_upwards [hev] with β hβ
  exact (hbound β).trans hβ.le

theorem physical_scale_blocking_crosses_thermal_threshold {Λ c δ τ : ℝ}
    (hΛ : 0 < Λ) (hc : 0 < c) (hδ : 0 < δ) (hτ : Real.log 1000 / δ < τ) {lam : ℝ → ℝ}
    (hlam_nn : ∀ β, 0 ≤ lam β)
    (hres : ∀ β, δ * latSpacing Λ c β ≤ 1 - lam β) :
    ∀ᶠ β in atTop, lam β ^ blockingSteps Λ c τ β ≤ 1 / 1000 := by
  have hlog_pos : 0 < Real.log 1000 := Real.log_pos (by norm_num)
  have hτ_pos : 0 < τ := lt_trans (div_pos hlog_pos hδ) hτ
  have hlt_exp : Real.exp (-δ * τ) < 1 / 1000 := by
    have hmul : Real.log 1000 < δ * τ := by
      have h := (div_lt_iff₀ hδ).mp hτ
      linarith
    have hneg : -δ * τ < -Real.log 1000 := by linarith
    calc
      Real.exp (-δ * τ) < Real.exp (-Real.log 1000) := Real.exp_lt_exp.mpr hneg
      _ = 1 / 1000 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 1000), one_div]
  set ε : ℝ := (1 / 1000 : ℝ) - Real.exp (-δ * τ)
  have hε : 0 < ε := sub_pos.mpr hlt_exp
  have hev := (physical_scale_blocking_amplification hΛ hc hδ hτ_pos hlam_nn hres).2 ε hε
  filter_upwards [hev] with β hβ
  dsimp only [ε] at hβ
  linarith

end YMMassGap.QuantumRigidity.ScalingFormula
end
