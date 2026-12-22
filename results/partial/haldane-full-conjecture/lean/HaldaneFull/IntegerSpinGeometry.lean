module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators
open Finset Real

namespace HaldaneFull.AllIntegerSGeometry

section IntegerSpinParityAndAKLT

theorem integer_spin_d2_parity_iff (twoS : ℕ) :
    ((-1 : ℝ) ^ twoS = 1 ↔ Even twoS) ∧
    (Odd twoS → (-1 : ℝ) ^ twoS = -1) := by
  constructor
  · constructor
    · intro h
      by_contra hne
      have hodd : Odd twoS := Nat.not_even_iff_odd.mp hne
      have hneg : (-1 : ℝ) ^ twoS = -1 := hodd.neg_one_pow
      linarith
    · intro hev
      exact hev.neg_one_pow
  · intro hodd
    exact hodd.neg_one_pow

def heisBondEig (S J : ℕ) : ℝ :=
  ((J : ℝ) * ((J : ℝ) + 1)) / 2 - (S : ℝ) * ((S : ℝ) + 1)

theorem heisenberg_aklt_dominance_all_S (S : ℕ) (p : Fin (2 * S + 1) → ℝ)
    (hp_nn : ∀ J, 0 ≤ p J) (hsum : ∑ J : Fin (2 * S + 1), p J = 1) :
    (∑ J : Fin (2 * S + 1), heisBondEig S J.val * p J) + ((S : ℝ) * ((S : ℝ) + 1)) / 2 =
      (∑ J ∈ Finset.univ.filter (fun J : Fin (2 * S + 1) => S < J.val),
          (((J.val : ℝ) * ((J.val : ℝ) + 1) - (S : ℝ) * ((S : ℝ) + 1)) / 2) * p J) -
      (∑ J ∈ Finset.univ.filter (fun J : Fin (2 * S + 1) => J.val < S),
          (((S : ℝ) * ((S : ℝ) + 1) - (J.val : ℝ) * ((J.val : ℝ) + 1)) / 2) * p J) ∧
    ((S : ℝ) + 1) * (∑ J ∈ Finset.univ.filter (fun J : Fin (2 * S + 1) => S < J.val), p J) -
      (((S : ℝ) * ((S : ℝ) + 1)) / 2) *
        (∑ J ∈ Finset.univ.filter (fun J : Fin (2 * S + 1) => J.val < S), p J) ≤
      (∑ J : Fin (2 * S + 1), heisBondEig S J.val * p J) + ((S : ℝ) * ((S : ℝ) + 1)) / 2 := by
  let f : Fin (2 * S + 1) → ℝ := fun J =>
    (((J.val : ℝ) * ((J.val : ℝ) + 1) - (S : ℝ) * ((S : ℝ) + 1)) / 2) * p J
  have hlhs : (∑ J : Fin (2 * S + 1), heisBondEig S J.val * p J) +
      ((S : ℝ) * ((S : ℝ) + 1)) / 2 = ∑ J : Fin (2 * S + 1), f J := by
    have hconst : ((S : ℝ) * ((S : ℝ) + 1)) / 2 =
        ∑ J : Fin (2 * S + 1), (((S : ℝ) * ((S : ℝ) + 1)) / 2) * p J := by
      rw [← Finset.mul_sum, hsum, mul_one]
    rw [hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    dsimp only [f, heisBondEig]; ring
  have hsplit : (∑ J : Fin (2 * S + 1), f J) =
      (∑ J ∈ Finset.univ.filter (fun J : Fin (2 * S + 1) => S < J.val), f J) +
      (∑ J ∈ Finset.univ.filter (fun J : Fin (2 * S + 1) => J.val < S), f J) := by

    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 * S + 1)))
      (fun J => S < J.val) f).symm
    rw [h1]
    congr 1
    have h2 := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun J : Fin (2 * S + 1) => ¬ S < J.val))
      (fun J => J.val < S) f).symm
    rw [h2]
    have hfil1 : (Finset.univ.filter (fun J : Fin (2 * S + 1) => ¬ S < J.val)).filter
        (fun J => J.val < S) = Finset.univ.filter (fun J : Fin (2 * S + 1) => J.val < S) := by
      ext J; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hzero : (∑ J ∈ (Finset.univ.filter (fun J : Fin (2 * S + 1) => ¬ S < J.val)).filter
        (fun J => ¬ J.val < S), f J) = 0 := by
      refine Finset.sum_eq_zero fun J hJ => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
      have heq : J.val = S := by omega
      dsimp only [f]; rw [heq]; ring
    rw [hfil1, hzero, add_zero]
  have hneg : (∑ J ∈ Finset.univ.filter (fun J : Fin (2 * S + 1) => J.val < S), f J) =
      -(∑ J ∈ Finset.univ.filter (fun J : Fin (2 * S + 1) => J.val < S),
          (((S : ℝ) * ((S : ℝ) + 1) - (J.val : ℝ) * ((J.val : ℝ) + 1)) / 2) * p J) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    dsimp only [f]; ring
  have hid : (∑ J : Fin (2 * S + 1), heisBondEig S J.val * p J) +
      ((S : ℝ) * ((S : ℝ) + 1)) / 2 =
      (∑ J ∈ Finset.univ.filter (fun J : Fin (2 * S + 1) => S < J.val),
          (((J.val : ℝ) * ((J.val : ℝ) + 1) - (S : ℝ) * ((S : ℝ) + 1)) / 2) * p J) -
      (∑ J ∈ Finset.univ.filter (fun J : Fin (2 * S + 1) => J.val < S),
          (((S : ℝ) * ((S : ℝ) + 1) - (J.val : ℝ) * ((J.val : ℝ) + 1)) / 2) * p J) := by
    rw [hlhs, hsplit, hneg]; ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hpos_ge : ((S : ℝ) + 1) * (∑ J ∈ Finset.univ.filter (fun J : Fin (2 * S + 1) => S < J.val), p J) ≤
      ∑ J ∈ Finset.univ.filter (fun J : Fin (2 * S + 1) => S < J.val),
        (((J.val : ℝ) * ((J.val : ℝ) + 1) - (S : ℝ) * ((S : ℝ) + 1)) / 2) * p J := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun J hJ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
    have hJge : (S : ℝ) + 1 ≤ (J.val : ℝ) := by exact_mod_cast (show S + 1 ≤ J.val by omega)
    have hcoeff : (S : ℝ) + 1 ≤ ((J.val : ℝ) * ((J.val : ℝ) + 1) - (S : ℝ) * ((S : ℝ) + 1)) / 2 := by
      nlinarith
    exact mul_le_mul_of_nonneg_right hcoeff (hp_nn J)
  have hneg_le : (∑ J ∈ Finset.univ.filter (fun J : Fin (2 * S + 1) => J.val < S),
        (((S : ℝ) * ((S : ℝ) + 1) - (J.val : ℝ) * ((J.val : ℝ) + 1)) / 2) * p J) ≤
      (((S : ℝ) * ((S : ℝ) + 1)) / 2) *
        (∑ J ∈ Finset.univ.filter (fun J : Fin (2 * S + 1) => J.val < S), p J) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun J _ => ?_
    have hcoeff : ((S : ℝ) * ((S : ℝ) + 1) - (J.val : ℝ) * ((J.val : ℝ) + 1)) / 2 ≤
        ((S : ℝ) * ((S : ℝ) + 1)) / 2 := by
      have : 0 ≤ (J.val : ℝ) * ((J.val : ℝ) + 1) := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff (hp_nn J)
  linarith

end IntegerSpinParityAndAKLT

section ConvexityVsTB

def tbBondEig (S J : ℕ) : ℝ :=
  (∑ k ∈ Finset.range J, (1 : ℝ) / ((k : ℝ) + 1)) -
    (∑ k ∈ Finset.range (2 * S), (1 : ℝ) / ((k : ℝ) + 1))

theorem heisenberg_bond_strict_convex_all_S (S : ℕ) {J : ℕ} (hJ : 1 ≤ J) :
    heisBondEig S (J + 1) - 2 * heisBondEig S J + heisBondEig S (J - 1) = 1 := by
  unfold heisBondEig
  have hcast : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
    rw [Nat.cast_sub hJ]; simp
  rw [hcast]
  push_cast
  ring

theorem takhtajan_babujian_bond_strict_concave_all_S (S : ℕ) {J : ℕ} (hJ : 1 ≤ J) :
    tbBondEig S (J + 1) - 2 * tbBondEig S J + tbBondEig S (J - 1) =
      -(1 : ℝ) / ((J : ℝ) * ((J : ℝ) + 1)) ∧
    tbBondEig S (J + 1) - 2 * tbBondEig S J + tbBondEig S (J - 1) < 0 := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hJ1_pos : (0 : ℝ) < (J : ℝ) + 1 := by linarith
  have hsub : J = (J - 1) + 1 := by omega
  have hdiff1 : tbBondEig S (J + 1) - tbBondEig S J = 1 / ((J : ℝ) + 1) := by
    unfold tbBondEig
    rw [Finset.sum_range_succ]
    ring
  have hdiff2 : tbBondEig S J - tbBondEig S (J - 1) = 1 / (J : ℝ) := by
    unfold tbBondEig
    have hsum_step : (∑ k ∈ Finset.range J, (1 : ℝ) / ((k : ℝ) + 1)) =
        (∑ k ∈ Finset.range (J - 1), (1 : ℝ) / ((k : ℝ) + 1)) + 1 / (J : ℝ) := by
      conv_lhs => rw [hsub, Finset.sum_range_succ]
      have hcast : ((J - 1 : ℕ) : ℝ) + 1 = (J : ℝ) := by
        rw [Nat.cast_sub hJ]; simp
      rw [hcast]
    linarith
  have heq : tbBondEig S (J + 1) - 2 * tbBondEig S J + tbBondEig S (J - 1) =
      -(1 : ℝ) / ((J : ℝ) * ((J : ℝ) + 1)) := by
    have h1 : tbBondEig S (J + 1) - 2 * tbBondEig S J + tbBondEig S (J - 1) =
        (tbBondEig S (J + 1) - tbBondEig S J) - (tbBondEig S J - tbBondEig S (J - 1)) := by ring
    rw [h1, hdiff1, hdiff2]
    field_simp [hJ_pos.ne', hJ1_pos.ne']
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact div_neg_of_neg_of_pos (by norm_num) (mul_pos hJ_pos hJ1_pos)

def spin2TBPoly (x : ℝ) : ℝ :=
  -3 + (13 / 4 : ℝ) * x + (43 / 72 : ℝ) * x ^ 2 - (5 / 36 : ℝ) * x ^ 3 - (1 / 24 : ℝ) * x ^ 4

def spin2TBRPEig : Fin 5 → ℝ
  | ⟨0, _⟩ => 24
  | ⟨1, _⟩ => 15
  | ⟨2, _⟩ => 5
  | ⟨3, _⟩ => 5 / 2
  | ⟨4, _⟩ => 3 / 2

theorem spin2_takhtajan_babujian_polynomial_and_rp_spectrum (p : Fin 5 → ℝ)
    (hp : ∀ K, 0 ≤ p K) :
    (spin2TBPoly (-6) = 12 * tbBondEig 2 0 ∧
     spin2TBPoly (-5) = 12 * tbBondEig 2 1 ∧
     spin2TBPoly (-3) = 12 * tbBondEig 2 2 ∧
     spin2TBPoly 0 = 12 * tbBondEig 2 3 ∧
     spin2TBPoly 4 = 12 * tbBondEig 2 4) ∧
    (3 / 2 : ℝ) * (∑ K : Fin 5, p K) ≤ ∑ K : Fin 5, spin2TBRPEig K * p K := by
  refine ⟨?_, ?_⟩
  · simp [spin2TBPoly, tbBondEig, Finset.sum_range_succ]; norm_num
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun K _ => ?_
    have hge : (3 / 2 : ℝ) ≤ spin2TBRPEig K := by
      fin_cases K <;> simp [spin2TBRPEig] <;> norm_num
    exact mul_le_mul_of_nonneg_right hge (hp K)

end ConvexityVsTB

section S2ShieldAndHaldaneAF

def sphereShieldS2 (x a b : ℝ) : ℝ :=
  (4 + 16 * b * x + a * (24 * x + (32 * b - 24) * x ^ 2) + a ^ 2 * (16 * b - 4) * x ^ 3) /
    (16 * (1 + a * x) ^ 3)

theorem s2_vs_s1_liouville_curvature_bound :
    (∀ x : ℝ, 0 < x → x ≤ 1 → ∀ a : ℝ, 0 < a →
      sphereShieldS2 x a 1 =
        (4 + 16 * x + a * (24 * x + 8 * x ^ 2) + 12 * a ^ 2 * x ^ 3) / (16 * (1 + a * x) ^ 3) ∧
      0 < sphereShieldS2 x a 1) ∧
    (∀ a : ℝ, 1 < a →
      sphereShieldS2 1 a 0 = (1 - a ^ 2) / (4 * (1 + a) ^ 3) ∧
      sphereShieldS2 1 a 0 < 0) := by
  constructor
  · intro x hx0 _ a ha
    have heq : sphereShieldS2 x a 1 =
        (4 + 16 * x + a * (24 * x + 8 * x ^ 2) + 12 * a ^ 2 * x ^ 3) / (16 * (1 + a * x) ^ 3) := by
      unfold sphereShieldS2; ring
    refine ⟨heq, ?_⟩
    rw [heq]
    exact div_pos (by positivity) (by positivity)
  · intro a ha
    have heq : sphereShieldS2 1 a 0 = (1 - a ^ 2) / (4 * (1 + a) ^ 3) := by
      unfold sphereShieldS2
      have hne : (1 + a) ^ 3 ≠ 0 := by positivity
      field_simp [hne]; ring
    refine ⟨heq, ?_⟩
    rw [heq]
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

theorem haldane_o3_multiscale_stiffness_af_scaling
    (S : ℕ) (ρ : ℕ → ℝ) (ρ_star c₀ γ_star Δ_S : ℝ)
    (hc₀ : 0 < c₀) (hγ : 0 < γ_star)
    (hinit : ρ 0 = (S : ℝ) / 2)
    (hstep : ∀ k : ℕ, ρ_star < ρ k → ρ (k + 1) ≤ ρ k - c₀)
    (hbasin : ∀ k : ℕ, ρ k ≤ ρ_star → γ_star / (2 : ℝ) ^ k ≤ Δ_S) :
    (∃ k : ℕ, ρ k ≤ ρ_star ∧
      (2 : ℝ) ^ k ≤ 2 * exp ((log 2 / c₀) * max 0 ((S : ℝ) / 2 - ρ_star))) ∧
    (γ_star / 2) * exp (-((log 2 / c₀) * max 0 ((S : ℝ) / 2 - ρ_star))) ≤ Δ_S ∧
    0 < (γ_star / 2) * exp (-((log 2 / c₀) * max 0 ((S : ℝ) / 2 - ρ_star))) ∧
    (c₀ = log 2 / (2 * π) → 0 ≤ ρ_star → (γ_star / 2) * exp (-(π * (S : ℝ))) ≤ Δ_S) := by
  let K : ℕ := Nat.ceil (max 0 ((S : ℝ) / 2 - ρ_star) / c₀)

  have hex : ∃ k ≤ K, ρ k ≤ ρ_star := by
    by_contra hno
    push Not at hno

    have hlin : ∀ k ≤ K, ρ k ≤ (S : ℝ) / 2 - (k : ℝ) * c₀ := by
      intro k hk
      induction k with
      | zero => simp [hinit]
      | succ k ih =>
        have hprev := ih (Nat.le_of_succ_le hk)
        have hgt := hno k (Nat.le_of_succ_le hk)
        have hst := hstep k hgt
        push_cast; linarith
    have hK := hlin K le_rfl
    have hK_gt := hno K le_rfl
    have hceil : max 0 ((S : ℝ) / 2 - ρ_star) / c₀ ≤ (K : ℝ) := Nat.le_ceil _
    have hKc : max 0 ((S : ℝ) / 2 - ρ_star) ≤ (K : ℝ) * c₀ := (div_le_iff₀ hc₀).mp hceil
    have hle_max : (S : ℝ) / 2 - ρ_star ≤ max 0 ((S : ℝ) / 2 - ρ_star) := le_max_right _ _
    linarith
  obtain ⟨k, hk_le, hk_basin⟩ := hex
  have hK_lt : (K : ℝ) ≤ max 0 ((S : ℝ) / 2 - ρ_star) / c₀ + 1 := by
    have hnn : 0 ≤ max 0 ((S : ℝ) / 2 - ρ_star) / c₀ := div_nonneg (le_max_left _ _) hc₀.le
    exact (Nat.ceil_lt_add_one hnn).le
  have hk_real : (k : ℝ) ≤ max 0 ((S : ℝ) / 2 - ρ_star) / c₀ + 1 :=
    (by exact_mod_cast hk_le : (k : ℝ) ≤ (K : ℝ)).trans hK_lt
  have hlog2_pos : 0 < log 2 := log_pos (by norm_num)
  have h2k_eq : (2 : ℝ) ^ k = exp ((k : ℝ) * log 2) := by
    rw [← rpow_natCast (2 : ℝ) k, rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have h2k_le : (2 : ℝ) ^ k ≤ 2 * exp ((log 2 / c₀) * max 0 ((S : ℝ) / 2 - ρ_star)) := by
    rw [h2k_eq]
    have hexp_le : (k : ℝ) * log 2 ≤ (log 2 / c₀) * max 0 ((S : ℝ) / 2 - ρ_star) + log 2 := by
      have hmul := mul_le_mul_of_nonneg_right hk_real hlog2_pos.le
      have hrhs : (max 0 ((S : ℝ) / 2 - ρ_star) / c₀ + 1) * log 2 =
          (log 2 / c₀) * max 0 ((S : ℝ) / 2 - ρ_star) + log 2 := by ring
      linarith
    calc exp ((k : ℝ) * log 2)
        ≤ exp ((log 2 / c₀) * max 0 ((S : ℝ) / 2 - ρ_star) + log 2) := exp_le_exp.mpr hexp_le
      _ = exp ((log 2 / c₀) * max 0 ((S : ℝ) / 2 - ρ_star)) * exp (log 2) := exp_add _ _
      _ = 2 * exp ((log 2 / c₀) * max 0 ((S : ℝ) / 2 - ρ_star)) := by
          rw [exp_log (by norm_num : (0 : ℝ) < 2)]; ring
  have hgap_ge : (γ_star / 2) * exp (-((log 2 / c₀) * max 0 ((S : ℝ) / 2 - ρ_star))) ≤ Δ_S := by
    have hbas := hbasin k hk_basin
    have hinv : γ_star / (2 * exp ((log 2 / c₀) * max 0 ((S : ℝ) / 2 - ρ_star))) ≤
        γ_star / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_left hγ.le (by positivity) h2k_le
    have heq : (γ_star / 2) * exp (-((log 2 / c₀) * max 0 ((S : ℝ) / 2 - ρ_star))) =
        γ_star / (2 * exp ((log 2 / c₀) * max 0 ((S : ℝ) / 2 - ρ_star))) := by
      rw [exp_neg]; field_simp [(exp_pos _).ne']
    linarith
  refine ⟨⟨k, hk_basin, h2k_le⟩, hgap_ge, by positivity, ?_⟩
  intro hc0_eq hρ_nn
  have hpi_pos : 0 < π := pi_pos
  have hratio : log 2 / c₀ = 2 * π := by
    rw [hc0_eq]
    field_simp [hlog2_pos.ne', hpi_pos.ne']
  have hmax_le : max 0 ((S : ℝ) / 2 - ρ_star) ≤ (S : ℝ) / 2 := by
    exact max_le (by positivity) (by linarith)
  have hexp_mon : exp (-(π * (S : ℝ))) ≤ exp (-((log 2 / c₀) * max 0 ((S : ℝ) / 2 - ρ_star))) := by
    rw [hratio]
    apply exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hmax_le (show 0 ≤ 2 * π by positivity)
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hexp_mon (show 0 ≤ γ_star / 2 by positivity)
  exact hscaled.trans hgap_ge

theorem xxz_s1_frozen_stiffness_no_af_exit (ρ : ℕ → ℝ) (ρ₀ ρ_star : ℝ)
    (hgt : ρ_star < ρ₀) (hinit : ρ 0 = ρ₀) (hfrozen : ∀ k, ρ (k + 1) = ρ k) :
    ∀ k : ℕ, ρ_star < ρ k := by
  intro k
  induction k with
  | zero => rw [hinit]; exact hgt
  | succ k ih => rw [hfrozen k]; exact ih

end S2ShieldAndHaldaneAF

end HaldaneFull.AllIntegerSGeometry
