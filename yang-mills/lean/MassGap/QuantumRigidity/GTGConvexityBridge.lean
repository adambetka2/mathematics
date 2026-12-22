module

public import MassGap.QuantumRigidity.GaugeTensorGeometry
public import MassGap.QuantumRigidity.VacuumConvexity
public import MassGap.QuantumRigidity.SU4LocalRigidity
public import MassGap.QuantumRigidity.ScalingFormula

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Set Real Filter Topology
open scoped BigOperators
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.Vacuum.Magnetic
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.CouplingFlowStrain
open YMMassGap.QuantumRigidity.VacuumConvexityCeiling
open YMMassGap.QuantumRigidity.ScalingFormula

namespace YMMassGap.QuantumRigidity.GTGConvexityBridge

section RiccatiCommutatorTax

variable {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]

private lemma core_X_one {d : ℕ} (C : Core (LieAxis Link d) A) (i : LieAxis Link d) :
    C.X i (1 : A) = 0 := by
  have hp := C.product i (1 : A) (1 : A)
  simp only [mul_one, one_mul] at hp
  have h0 : C.X i 1 + C.X i 1 - C.X i 1 = C.X i 1 - C.X i 1 := by rw [← hp]
  simpa using h0

private lemma core_X_algebraMap {d : ℕ} (C : Core (LieAxis Link d) A) (i : LieAxis Link d)
    (r : ℝ) : C.X i (algebraMap ℝ A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, core_X_one, smul_zero]

theorem lieFrame_comm_lap_zero {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (f : A) (i : LieAxis Link d) :
    C.X i (lap C.X f) = lap C.X (C.X i f) := by
  unfold lap
  rw [map_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hterm : ∀ j : LieAxis Link d,
      C.X i (C.X j (C.X j f)) - C.X j (C.X j (C.X i f)) =
        lieComm C (C.X j f) i j + C.X j (lieComm C f i j) := by
    intro j
    unfold lieComm
    rw [map_sub]
    abel
  simp_rw [hterm]

  have hsplit :
      ∑ j : LieAxis Link d, (lieComm C (C.X j f) i j + C.X j (lieComm C f i j)) =
      ∑ a : Fin d, (lieComm C (C.X (i.1, a) f) (i.1, i.2) (i.1, a) +
        C.X (i.1, a) (lieComm C f (i.1, i.2) (i.1, a))) := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i.1]
    · intro e _ he
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hF.separate (C.X (e, a) f) i (e, a) (Ne.symm he),
          hF.separate f i (e, a) (Ne.symm he), map_zero, add_zero]
    · intro hmem; exact absurd (Finset.mem_univ i.1) hmem
  rw [hsplit]
  have hexp :
      ∑ a : Fin d, (lieComm C (C.X (i.1, a) f) (i.1, i.2) (i.1, a) +
        C.X (i.1, a) (lieComm C f (i.1, i.2) (i.1, a))) =
      ∑ a : Fin d, ∑ c : Fin d,
        (L.bracket (eVec i.2) (eVec a) c) •
          (C.X (i.1, c) (C.X (i.1, a) f) + C.X (i.1, a) (C.X (i.1, c) f)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hF.bracket (C.X (i.1, a) f) i.1 i.2 a, hF.bracket f i.1 i.2 a, map_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, smul_add]
  rw [hexp]
  have hanti : ∀ a c : Fin d,
      L.bracket (eVec i.2) (eVec a) c = -L.bracket (eVec i.2) (eVec c) a := by
    intro a c
    have had := L.ad_invariant (eVec i.2) (eVec a) (eVec c)
    have h1 : euclInner (L.bracket (eVec i.2) (eVec a)) (eVec c) =
        L.bracket (eVec i.2) (eVec a) c := by
      unfold euclInner eVec
      rw [Finset.sum_eq_single c]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · simp
    have h2 : euclInner (eVec a) (L.bracket (eVec i.2) (eVec c)) =
        L.bracket (eVec i.2) (eVec c) a := by
      unfold euclInner eVec
      rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · simp
    rw [h1, h2] at had; linarith
  set S : A := ∑ a : Fin d, ∑ c : Fin d,
    (L.bracket (eVec i.2) (eVec a) c) •
      (C.X (i.1, c) (C.X (i.1, a) f) + C.X (i.1, a) (C.X (i.1, c) f))
  have hS_neg : S = -S := by
    calc S = ∑ a : Fin d, ∑ c : Fin d,
            (-(L.bracket (eVec i.2) (eVec c) a)) •
              (C.X (i.1, a) (C.X (i.1, c) f) + C.X (i.1, c) (C.X (i.1, a) f)) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
          rw [hanti a c, add_comm]
      _ = -(∑ c : Fin d, ∑ a : Fin d,
            (L.bracket (eVec i.2) (eVec c) a) •
              (C.X (i.1, a) (C.X (i.1, c) f) + C.X (i.1, c) (C.X (i.1, a) f))) := by
          rw [Finset.sum_comm]
          simp only [neg_smul, Finset.sum_neg_distrib]
      _ = -S := rfl
  have h2S : (2 : ℝ) • S = 0 := by
    rw [two_smul]
    calc S + S = S + (-S) := by nth_rw 2 [hS_neg]
      _ = 0 := add_neg_cancel S
  have hinv : ((1 / 2 : ℝ) • ((2 : ℝ) • S)) = S := by
    rw [smul_smul]; norm_num
  rw [← hinv, h2S, smul_zero]

theorem lieFrame_riccati_gradient_eq {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) {V_B : A} {E₀ : ℝ}
    (hric : lap C.X C.ℓ + grad C.X C.ℓ C.ℓ = V_B - algebraMap ℝ A E₀)
    (i : LieAxis Link d) :
    C.H (C.X i C.ℓ) = -C.X i V_B := by
  have hgrad : C.X i (grad C.X C.ℓ C.ℓ) = (2 : ℝ) • grad C.X C.ℓ (C.X i C.ℓ) := by
    unfold grad
    rw [map_sum, Finset.smul_sum]
    have hcomm := lieFrame_comm_quad_zero hF C.ℓ i
    have hsplit : ∑ j : LieAxis Link d, C.X i (C.X j C.ℓ * C.X j C.ℓ) =
        ∑ j : LieAxis Link d, (2 : ℝ) • (C.X j C.ℓ * C.X j (C.X i C.ℓ)) +
        (2 : ℝ) • ∑ j : LieAxis Link d, C.X j C.ℓ * lieComm C C.ℓ i j := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [C.product]
      unfold lieComm
      rw [two_smul, two_smul]
      ring
    rw [hsplit, hcomm, smul_zero, add_zero]
  have hX := congrArg (C.X i) hric
  rw [map_add, map_sub, core_X_algebraMap, sub_zero, lieFrame_comm_lap_zero hF C.ℓ i, hgrad] at hX
  unfold Core.H
  rw [← two_smul ℝ (grad C.X C.ℓ (C.X i C.ℓ))]
  have hneg : -(lap C.X (C.X i C.ℓ) + (2 : ℝ) • grad C.X C.ℓ (C.X i C.ℓ)) = -C.X i V_B := by
    rw [hX]
  calc -lap C.X (C.X i C.ℓ) - (2 : ℝ) • grad C.X C.ℓ (C.X i C.ℓ)
      = -(lap C.X (C.X i C.ℓ) + (2 : ℝ) • grad C.X C.ℓ (C.X i C.ℓ)) := by abel
    _ = -C.X i V_B := hneg

theorem lieFrame_riccati_commutator_tax {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    {V_B : A} {E₀ : ℝ}
    (hric : lap C.X C.ℓ + grad C.X C.ℓ C.ℓ = V_B - algebraMap ℝ A E₀) :
    lieBending C C.ℓ + (cA / 4) * C.avg (grad C.X C.ℓ C.ℓ) =
      (1 / 2 : ℝ) * C.avg (lap C.X V_B) := by
  have hord := LieFrame.ordered hF hcas C.ℓ
  have hlhs : ∑ i : LieAxis Link d, C.raw C.ℓ i = (1 / 2 : ℝ) * C.avg (lap C.X V_B) := by
    unfold Core.raw lap
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdir := core_H_dirichlet C (C.X i C.ℓ) (C.X i C.ℓ)
    have hric_i := lieFrame_riccati_gradient_eq hF hric i
    have hparts := C.parts i (C.X i V_B)
    rw [← hdir, hric_i, mul_neg, map_neg]
    linarith
  linarith

theorem riccati_tax_caps_hessian_budget {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    {V_B : A} {E₀ : ℝ}
    (hric : lap C.X C.ℓ + grad C.X C.ℓ C.ℓ = V_B - algebraMap ℝ A E₀) :
    lieBending C C.ℓ = (1 / 2 : ℝ) * C.avg (lap C.X V_B) - (cA / 4) * C.avg (grad C.X C.ℓ C.ℓ) ∧
    (0 < cA → 0 < C.avg (grad C.X C.ℓ C.ℓ) →
      lieBending C C.ℓ < (1 / 2 : ℝ) * C.avg (lap C.X V_B)) ∧
    (cA = 0 → lieBending C C.ℓ = (1 / 2 : ℝ) * C.avg (lap C.X V_B)) := by
  have htax := lieFrame_riccati_commutator_tax hF hcas hric
  refine ⟨by linarith, fun hcA hg => by nlinarith, fun hc0 => by rw [hc0] at htax; linarith⟩

theorem margin_negative_of_volume
    {cA B M₁ K₄ c_vol Vol H_sym : ℝ}
    (hK : 0 < K₄) (hc : 0 < c_vol)
    (hext : c_vol * Vol ≤ H_sym)
    (hlarge : ((cA / 4 + B / M₁) / (2 * K₄)) ^ 2 / c_vol < Vol) :
    cA / 4 + B / M₁ - 2 * K₄ * Real.sqrt H_sym < 0 := by
  have h1 : ((cA / 4 + B / M₁) / (2 * K₄)) ^ 2 < c_vol * Vol := by
    have := (div_lt_iff₀ hc).mp hlarge
    linarith
  have h2 : ((cA / 4 + B / M₁) / (2 * K₄)) ^ 2 < H_sym := lt_of_lt_of_le h1 hext
  have h3 : (cA / 4 + B / M₁) / (2 * K₄) < Real.sqrt H_sym := by
    by_cases hpos : 0 ≤ (cA / 4 + B / M₁) / (2 * K₄)
    · rw [← Real.sqrt_sq hpos]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h2
    · push Not at hpos
      exact lt_of_lt_of_le hpos (Real.sqrt_nonneg H_sym)
  have h4 : cA / 4 + B / M₁ < 2 * K₄ * Real.sqrt H_sym := by
    have h2K : 0 < 2 * K₄ := by linarith
    have := (div_lt_iff₀ h2K).mp h3
    linarith
  linarith

theorem schur_quadratic_bound {ι : Type*} [Fintype ι]
    (M Q : ι → ι → ℝ) (g : ι → ℝ) {Λ_row : ℝ}
    (hMsym : ∀ i j, M i j = M j i)
    (hMnn : ∀ i j, 0 ≤ M i j)
    (hrow : ∀ i, ∑ j : ι, M i j ≤ Λ_row)
    (hQ : ∀ i j, |Q i j| ≤ M i j * g i * g j) :
    |∑ i : ι, ∑ j : ι, Q i j| ≤ Λ_row * ∑ i : ι, (g i) ^ 2 := by
  have habs : |∑ i : ι, ∑ j : ι, Q i j| ≤ ∑ i : ι, ∑ j : ι, |Q i j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
  have hQle : ∑ i : ι, ∑ j : ι, |Q i j| ≤
      ∑ i : ι, ∑ j : ι, M i j * (((g i) ^ 2 + (g j) ^ 2) / 2) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hamgm : g i * g j ≤ ((g i) ^ 2 + (g j) ^ 2) / 2 := by
      nlinarith [sq_nonneg (g i - g j)]
    calc |Q i j| ≤ M i j * g i * g j := hQ i j
      _ = M i j * (g i * g j) := by ring
      _ ≤ M i j * (((g i) ^ 2 + (g j) ^ 2) / 2) := mul_le_mul_of_nonneg_left hamgm (hMnn i j)
  have hsplit : ∑ i : ι, ∑ j : ι, M i j * (((g i) ^ 2 + (g j) ^ 2) / 2) =
      ∑ i : ι, (∑ j : ι, M i j) * (g i) ^ 2 := by
    have h1 : ∀ i j : ι, M i j * (((g i) ^ 2 + (g j) ^ 2) / 2) =
        (M i j * (g i) ^ 2) / 2 + (M i j * (g j) ^ 2) / 2 := fun i j => by ring
    simp_rw [h1, Finset.sum_add_distrib]
    have hswap : (∑ i : ι, ∑ j : ι, M i j * (g j) ^ 2 / 2) =
        ∑ i : ι, ∑ j : ι, M i j * (g i) ^ 2 / 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hMsym i j]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    have h2 : ∀ j : ι, M i j * (g i) ^ 2 / 2 + M i j * (g i) ^ 2 / 2 =
        M i j * (g i) ^ 2 := fun j => by ring
    simp_rw [h2, ← Finset.sum_mul]
  have hcap : ∑ i : ι, (∑ j : ι, M i j) * (g i) ^ 2 ≤ Λ_row * ∑ i : ι, (g i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg (g i))
  exact habs.trans (hQle.trans (hsplit.le.trans hcap))

end RiccatiCommutatorTax

theorem inverse_sqrt_descent
    {C : ℕ → ℝ} {Cstar γ : ℝ} (hCpos : ∀ k, 0 < C k) (_hCstar : 0 < Cstar) (hγ : 0 < γ)
    (hstep : ∀ k, C k < Cstar → 1 / Real.sqrt (C (k + 1)) ≤ 1 / Real.sqrt (C k) - γ) :
    ∃ k : ℕ,
      Cstar ≤ C k ∧
      (k : ℝ) ≤ max 0 (1 / Real.sqrt (C 0) - 1 / Real.sqrt Cstar) / γ + 1 ∧
      (2 : ℝ) ^ k ≤ 2 * Real.exp ((Real.log 2 / γ) * max 0 (1 / Real.sqrt (C 0) - 1 / Real.sqrt Cstar)) := by

  set gap0 : ℝ := max 0 (1 / Real.sqrt (C 0) - 1 / Real.sqrt Cstar)
  set N : ℕ := Nat.ceil (gap0 / γ)
  have h_exists : ∃ k ≤ N, Cstar ≤ C k := by
    by_contra hall
    push Not at hall

    have hrec : ∀ m ≤ N + 1, 1 / Real.sqrt (C m) ≤ 1 / Real.sqrt (C 0) - (m : ℝ) * γ := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hmN : m ≤ N := by omega
        have hlt : C m < Cstar := hall m hmN
        have hst := hstep m hlt
        have ihm := ih (by omega)
        push_cast
        linarith
    have hN1 := hrec (N + 1) le_rfl

    have hN_lt : C N < Cstar := hall N le_rfl
    have hinv_lt : 1 / Real.sqrt Cstar < 1 / Real.sqrt (C N) :=
      one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (hCpos N)) (Real.sqrt_lt_sqrt (hCpos N).le hN_lt)
    have hN_le := hrec N (by omega)
    have hceil : gap0 / γ ≤ (N : ℝ) := Nat.le_ceil (gap0 / γ)
    have hmul : gap0 ≤ (N : ℝ) * γ := (div_le_iff₀ hγ).mp hceil
    have hgap_ge : 1 / Real.sqrt (C 0) - 1 / Real.sqrt Cstar ≤ gap0 := le_max_right _ _
    linarith
  obtain ⟨k, hkN, hCk⟩ := h_exists
  have hN_lt : (N : ℝ) < gap0 / γ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk_le : (k : ℝ) ≤ gap0 / γ + 1 := le_trans (by exact_mod_cast hkN) hN_lt.le
  have hpow : (2 : ℝ) ^ k ≤ 2 * Real.exp ((Real.log 2 / γ) * gap0) := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hl2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h1 : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos h2pos, mul_comm]
    have h2 : (k : ℝ) * Real.log 2 ≤ (gap0 / γ + 1) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hk_le hl2_nonneg
    have h3 : (gap0 / γ + 1) * Real.log 2 = Real.log 2 + (Real.log 2 / γ) * gap0 := by ring
    calc (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := h1
      _ ≤ Real.exp (Real.log 2 + (Real.log 2 / γ) * gap0) := Real.exp_le_exp.mpr (h3 ▸ h2)
      _ = Real.exp (Real.log 2) * Real.exp ((Real.log 2 / γ) * gap0) := Real.exp_add _ _
      _ = 2 * Real.exp ((Real.log 2 / γ) * gap0) := by rw [Real.exp_log h2pos]
  exact ⟨k, hCk, hk_le, hpow⟩

end YMMassGap.QuantumRigidity.GTGConvexityBridge
