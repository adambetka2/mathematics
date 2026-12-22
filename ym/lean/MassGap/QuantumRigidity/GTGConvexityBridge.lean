module

public import MassGap.QuantumRigidity.GaugeTensorGeometry
public import MassGap.QuantumRigidity.VacuumConvexity
public import MassGap.QuantumRigidity.SU4LocalRigidity
public import MassGap.QuantumRigidity.WeakCouplingScaling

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
open YMMassGap.QuantumRigidity.WeakCouplingScaling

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

theorem riccati_budget_to_convexity_ceiling_and_gap
    {cA H_sym B M₁ V_conv Δ K₄ δ : ℝ}
    (hM : 0 < M₁)
    (hbal : Δ = B / M₁ + cA / 4 - V_conv)
    (hcs : |V_conv| ≤ 2 * K₄ * Real.sqrt H_sym) :
    (2 * K₄ * Real.sqrt H_sym ≤ cA / 4 + B / M₁ - δ →
      V_conv ≤ cA / 4 + B / M₁ - δ ∧ δ ≤ Δ) ∧
    (0 ≤ B → Δ < cA / 4 → cA / 4 - Δ ≤ 2 * K₄ * Real.sqrt H_sym) := by
  have hVle : V_conv ≤ 2 * K₄ * Real.sqrt H_sym := (le_abs_self V_conv).trans hcs
  refine ⟨fun hbd => ⟨hVle.trans hbd, by linarith⟩, fun hB hlt => ?_⟩
  have hBM : 0 ≤ B / M₁ := div_nonneg hB hM.le
  linarith

theorem global_hessian_volume_collapse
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

theorem schur_local_hessian_volume_uniform_bound {ι : Type*} [Fintype ι]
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

theorem localized_riccati_convexity_ceiling_and_gap {ι : Type*} [Fintype ι]
    (M Q : ι → ι → ℝ) (g : ι → ℝ)
    {cA B M₁ V_conv Δ K₄_loc H_link_max Λ_row δ : ℝ}
    (hM : 0 < M₁)
    (hM_eq : M₁ = ∑ i : ι, (g i) ^ 2)
    (hV_eq : V_conv = (∑ i : ι, ∑ j : ι, Q i j) / M₁)
    (hMsym : ∀ i j, M i j = M j i)
    (hMnn : ∀ i j, 0 ≤ M i j)
    (hrow : ∀ i, ∑ j : ι, M i j ≤ Λ_row)
    (hQ : ∀ i j, |Q i j| ≤ M i j * g i * g j)
    (hloc : Λ_row ≤ 2 * K₄_loc * Real.sqrt H_link_max)
    (hbal : Δ = B / M₁ + cA / 4 - V_conv) :
    |V_conv| ≤ 2 * K₄_loc * Real.sqrt H_link_max ∧
    (2 * K₄_loc * Real.sqrt H_link_max ≤ cA / 4 + B / M₁ - δ →
      V_conv ≤ cA / 4 + B / M₁ - δ ∧ δ ≤ Δ) := by
  have hschur := schur_local_hessian_volume_uniform_bound M Q g hMsym hMnn hrow hQ
  rw [← hM_eq] at hschur
  have hVabs : |V_conv| ≤ Λ_row := by
    rw [hV_eq, abs_div, abs_of_pos hM]
    exact (div_le_iff₀ hM).mpr hschur
  have hVcap : |V_conv| ≤ 2 * K₄_loc * Real.sqrt H_link_max := hVabs.trans hloc
  refine ⟨hVcap, fun hbd => ?_⟩
  have hVle : V_conv ≤ 2 * K₄_loc * Real.sqrt H_link_max := (le_abs_self V_conv).trans hVcap
  exact ⟨hVle.trans hbd, by linarith⟩

end RiccatiCommutatorTax

theorem gtg_commutator_doubling_descent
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

theorem su4_local_floor_gives_linear_rg_depth {β C₀ : ℝ} (hβ : 0 ≤ β) (hC₀ : 0 < C₀)
    (hfloor : 240 ≤ su4Loss β ^ 2 * C₀) :
    1 / Real.sqrt C₀ ≤ su4Loss β / Real.sqrt 240 ∧
    su4Loss β = 1 + 15 * (1 + 6 * β) * (2 + 4 * Real.exp 1) := by
  have hLpos : 0 < su4Loss β := by
    unfold su4Loss
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have h240 : (0 : ℝ) < 240 := by norm_num
  have hsq240 : 0 < Real.sqrt 240 := Real.sqrt_pos.mpr h240
  have hsqC : 0 < Real.sqrt C₀ := Real.sqrt_pos.mpr hC₀
  have hsq_le : Real.sqrt 240 ≤ su4Loss β * Real.sqrt C₀ := by
    have h1 : Real.sqrt 240 ≤ Real.sqrt (su4Loss β ^ 2 * C₀) := Real.sqrt_le_sqrt hfloor
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hLpos.le] at h1
  refine ⟨?_, rfl⟩
  rw [div_le_div_iff₀ hsqC hsq240]
  linarith

theorem gtg_scale_crossing_to_physical_gap
    {cN α B Cstar μstar β Δ_lat : ℝ} {C : ℕ → ℝ}
    (hcN : 0 < cN) (hα : 0 < α) (hCstar : 0 < Cstar) (hμ : 0 < μstar) (hβ : 0 ≤ β)
    (hCpos : ∀ k, 0 < C k)
    (huv : 1 / Real.sqrt (C 0) ≤ α * β + B)
    (hstep : ∀ k, C k < Cstar →
      1 / Real.sqrt (C (k + 1)) ≤ 1 / Real.sqrt (C k) - (α * Real.log 2) / cN)
    (hcross : ∀ k : ℕ, Cstar ≤ C k → μstar / (2 : ℝ) ^ k ≤ Δ_lat) :
    let τ₀ : ℝ := 2 * Real.exp (cN * max 0 B / α)
    0 < μstar / τ₀ ∧
    (∃ k : ℕ, Cstar ≤ C k ∧ (2 : ℝ) ^ k * Real.exp (-cN * β) ≤ τ₀) ∧
    μstar / τ₀ ≤ Δ_lat / Real.exp (-cN * β) := by
  intro τ₀
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ : 0 < (α * Real.log 2) / cN := by positivity
  obtain ⟨k, hCk, _hk, hpow⟩ := gtg_commutator_doubling_descent hCpos hCstar hγ hstep
  have hgap_le : max 0 (1 / Real.sqrt (C 0) - 1 / Real.sqrt Cstar) ≤ α * β + max 0 B := by
    have hinv_pos : 0 < 1 / Real.sqrt Cstar := by positivity
    have hB : B ≤ max 0 B := le_max_right 0 B
    have h0 : 0 ≤ α * β + max 0 B := by
      have : 0 ≤ max 0 B := le_max_left 0 B
      nlinarith
    exact max_le h0 (by linarith)
  have hcoeff : Real.log 2 / ((α * Real.log 2) / cN) = cN / α := by
    field_simp [hl2.ne', hα.ne', hcN.ne']
  have hexp_le : (2 : ℝ) ^ k ≤ 2 * Real.exp (cN * β + cN * max 0 B / α) := by
    have hmul : (cN / α) * max 0 (1 / Real.sqrt (C 0) - 1 / Real.sqrt Cstar) ≤
        cN * β + cN * max 0 B / α := by
      have h1 := mul_le_mul_of_nonneg_left hgap_le (div_nonneg hcN.le hα.le)
      have h2 : (cN / α) * (α * β + max 0 B) = cN * β + cN * max 0 B / α := by
        field_simp [hα.ne']
      linarith
    rw [hcoeff] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul) (by norm_num))
  have hscale : (2 : ℝ) ^ k * Real.exp (-cN * β) ≤ τ₀ := by
    have h1 := mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos (-cN * β)).le
    have h2 : 2 * Real.exp (cN * β + cN * max 0 B / α) * Real.exp (-cN * β) = τ₀ := by
      rw [mul_assoc, ← Real.exp_add]
      have : cN * β + cN * max 0 B / α + -cN * β = cN * max 0 B / α := by ring
      rw [this]
    linarith
  have hτ_pos : 0 < τ₀ := by positivity
  have hΔ_ge : μstar / (2 : ℝ) ^ k ≤ Δ_lat := hcross k hCk
  have hphys : μstar / τ₀ ≤ Δ_lat / Real.exp (-cN * β) := by
    have he_pos : 0 < Real.exp (-cN * β) := Real.exp_pos _
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc μstar / τ₀ ≤ μstar / ((2 : ℝ) ^ k * Real.exp (-cN * β)) :=
          div_le_div_of_nonneg_left hμ.le (mul_pos h2k_pos he_pos) hscale
      _ = (μstar / (2 : ℝ) ^ k) / Real.exp (-cN * β) := (div_div _ _ _).symm
      _ ≤ Δ_lat / Real.exp (-cN * β) := div_le_div_of_nonneg_right hΔ_ge he_pos.le
  exact ⟨div_pos hμ hτ_pos, ⟨k, hCk, hscale⟩, hphys⟩

theorem gtg_doubling_to_vacuum_convexity_and_final_atMass
    {g : YMMassGap.ContinuumTarget.Gauge} {Ref : YMMassGap.ContinuumTarget.Reference g}
    (Q : YMMassGap.ContinuumTarget.Theory Ref)
    {cA : ℝ} (F : GeneralFamily cA Q.sector)
    {cN α B Cstar μstar : ℝ}
    (hcN : 0 < cN) (hα : 0 < α) (hCstar : 0 < Cstar) (hμ : 0 < μstar)
    (hgtg : ∀ x, ∀ hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
      let S := YMMassGap.Vacuum.detector Q.sector h
      let E := F.read x hx h
      ∀ T₀ : ℝ, ∃ t > max S.cut T₀, ∀ N₀ : ℕ, ∃ n ≥ N₀,
        (E.cutoff n).cut < t ∧
        0 < E.κ n ∧
        0 < (E.cutoff n).M t ∧
        ∃ β : ℝ, 0 ≤ β ∧
        ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
        1 / Real.sqrt (C 0) ≤ α * β + B ∧
        (∀ k, C k < Cstar →
          1 / Real.sqrt (C (k + 1)) ≤ 1 / Real.sqrt (C k) - (α * Real.log 2) / cN) ∧
        (∀ k : ℕ, Cstar ≤ C k →
          (-(E.split.vacuum n t) / (E.κ n * (E.cutoff n).M t)) ≤
            cA / 4 + E.split.bend n t / (E.κ n * (E.cutoff n).M t) -
            (μstar / ((2 : ℝ) ^ k * Real.exp (-cN * β))) / E.κ n)) :
    let δ : ℝ := μstar / (2 * Real.exp (cN * max 0 B / α))
    (∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ δ ≤ m) ∧
    (∀ C_u1 : ℕ → ℝ, (∀ k, C_u1 k = 0) → ¬ (∀ k, 0 < C_u1 k)) := by
  intro δ
  have hτ_pos : 0 < 2 * Real.exp (cN * max 0 B / α) := by positivity
  have hδ : 0 < δ := div_pos hμ hτ_pos
  refine ⟨convexity_ceiling_to_final_atMass Q F hδ ?_, ?_⟩
  · intro x hx h S E T₀
    obtain ⟨t, ht, hn⟩ := hgtg x hx h T₀
    refine ⟨t, ht, fun N₀ => ?_⟩
    obtain ⟨n, hnN, hcut, hκ, hM, β, hβ, C, hCpos, huv, hstep, hcross⟩ := hn N₀
    have hsc := gtg_scale_crossing_to_physical_gap hcN hα hCstar hμ hβ hCpos huv hstep
      (Δ_lat := μstar) (fun k _ => by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        exact div_le_self hμ.le h1)
    obtain ⟨k, hCk, hscale⟩ := hsc.2.1
    have hVceil := hcross k hCk
    have hδ_le : δ ≤ μstar / ((2 : ℝ) ^ k * Real.exp (-cN * β)) :=
      div_le_div_of_nonneg_left hμ.le (by positivity) hscale
    have hdiv_le : δ / E.κ n ≤ (μstar / ((2 : ℝ) ^ k * Real.exp (-cN * β))) / E.κ n :=
      div_le_div_of_nonneg_right hδ_le hκ.le
    exact ⟨n, hnN, hcut, hκ, hM, by linarith⟩
  · intro C_u1 hzero hpos
    have h0 := hpos 0
    rw [hzero 0] at h0
    exact lt_irrefl 0 h0

theorem gtg_gaussian_ratio_exact_suN :
    (∀ N : ℝ, 2 ≤ N → 4 < 4 * N ^ 2 / (N ^ 2 - 1)) ∧
    (4 * (2 : ℝ) ^ 2 / ((2 : ℝ) ^ 2 - 1) = 16 / 3) ∧
    (4 * (3 : ℝ) ^ 2 / ((3 : ℝ) ^ 2 - 1) = 9 / 2) ∧
    (4 * (4 : ℝ) ^ 2 / ((4 : ℝ) ^ 2 - 1) = 64 / 15) ∧
    Tendsto (fun N : ℝ => 4 * N ^ 2 / (N ^ 2 - 1)) atTop (nhds 4) ∧
    (∀ N : ℝ, 2 ≤ N → (3 / 4 : ℝ) ≤ 1 - 1 / N ^ 2 ∧ 1 - 1 / N ^ 2 < 1) ∧
    (1 - 1 / (2 : ℝ) ^ 2 = 3 / 4 ∧ 1 - 1 / (3 : ℝ) ^ 2 = 8 / 9 ∧ 1 - 1 / (4 : ℝ) ^ 2 = 15 / 16) ∧
    Tendsto (fun N : ℝ => 1 - 1 / N ^ 2) atTop (nhds 1) := by
  have hinv2 : Tendsto (fun N : ℝ => (1 : ℝ) / N ^ 2) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  refine ⟨?_, by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num, ?_⟩
  · intro N hN
    have h1 : 0 < N ^ 2 - 1 := by nlinarith
    rw [lt_div_iff₀ h1]; linarith
  · have heq : ∀ᶠ N : ℝ in atTop, 4 * N ^ 2 / (N ^ 2 - 1) = 4 / (1 - 1 / N ^ 2) := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with N hN
      have hN0 : N ≠ 0 := by linarith
      have h1 : N ^ 2 - 1 ≠ 0 := by nlinarith
      have hdenR : 1 - 1 / N ^ 2 ≠ 0 := by
        intro h0
        have : (1 - 1 / N ^ 2) * N ^ 2 = N ^ 2 - 1 := by field_simp [hN0]
        rw [h0, zero_mul] at this; exact h1 this.symm
      rw [div_eq_div_iff h1 hdenR]; field_simp [hN0]
    have hlim : Tendsto (fun N : ℝ => 4 / (1 - 1 / N ^ 2)) atTop (nhds 4) := by
      have hq : Tendsto (fun N : ℝ => (4 : ℝ) / (1 - 1 / N ^ 2)) atTop (nhds (4 / (1 - 0))) :=
        (tendsto_const_nhds (x := (4 : ℝ))).div (tendsto_const_nhds.sub hinv2) (by norm_num)
      simpa using hq
    exact hlim.congr' (heq.mono fun _ h => h.symm)
  · intro N hN
    have h4 : (4 : ℝ) ≤ N ^ 2 := by nlinarith
    have hinv : 1 / N ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    have hpos : 0 < 1 / N ^ 2 := by positivity
    exact ⟨by linarith, by linarith⟩
  · simpa using tendsto_const_nhds.sub hinv2

end YMMassGap.QuantumRigidity.GTGConvexityBridge
