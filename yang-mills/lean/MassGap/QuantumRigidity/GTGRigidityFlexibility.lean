module

public import MassGap.QuantumRigidity.FlowRigidity
public import MassGap.QuantumRigidity.GaugeTensorGeometry
public import MassGap.QuantumRigidity.ReciprocalRigidity

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators
open Set Real Filter Topology
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.Vacuum.Magnetic
open YMMassGap.Bending
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.CouplingFlowStrain
open YMMassGap.QuantumRigidity.UnifiedFlowRigidity
open YMMassGap.QuantumRigidity.ReciprocalRigidity

namespace YMMassGap.QuantumRigidity.GTGRigidityFlexibility

section BianchiQuarticWall

def bianchiObstruction {d k : ℕ} (L : MetricLieAlg d) (Z : Fin k → Vec d) : Vec d :=
  ∑ r : Fin k, ∑ m : Fin k, if r < m then L.bracket (Z r) (Z m) else 0

def vecSqNorm {d : ℕ} (v : Vec d) : ℝ := euclInner v v

theorem vecSqNorm_nonneg {d : ℕ} (v : Vec d) : 0 ≤ vecSqNorm v := by
  unfold vecSqNorm euclInner
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem bianchiObstruction_abelian_zero {d k : ℕ} {L : MetricLieAlg d}
    (hab : ∀ x y : Vec d, L.bracket x y = 0) (Z : Fin k → Vec d) :
    bianchiObstruction L Z = 0 := by
  unfold bianchiObstruction
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun m _ => ?_
  split_ifs
  · exact hab (Z r) (Z m)
  · rfl

theorem bianchiObstruction_u1_zero {k : ℕ} (Z : Fin k → Vec 1) :
    bianchiObstruction u1Alg Z = 0 :=
  bianchiObstruction_abelian_zero (fun _ _ => rfl) Z

private lemma bracket_self_zero {d : ℕ} (L : MetricLieAlg d) (x : Vec d) :
    L.bracket x x = 0 := by
  have h := L.bracket_antisymm x x
  ext i
  have hi := congrFun h i
  simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢
  linarith

private lemma bracket_add_right {d : ℕ} (L : MetricLieAlg d) (x y z : Vec d) :
    L.bracket x (y + z) = L.bracket x y + L.bracket x z := by
  rw [L.bracket_antisymm x (y + z), L.bracket_add_left y z x, neg_add,
    ← L.bracket_antisymm x y, ← L.bracket_antisymm x z]

private lemma bracket_neg_right {d : ℕ} (L : MetricLieAlg d) (x y : Vec d) :
    L.bracket x (-y) = -L.bracket x y := by
  have h1 : (-y : Vec d) = (-1 : ℝ) • y := by ext i; simp
  rw [L.bracket_antisymm x (-y), h1, L.bracket_smul_left (-1) y x, L.bracket_antisymm x y]
  ext i; simp

theorem bianchiObstruction_two_leg_zero {d : ℕ} (L : MetricLieAlg d)
    (Z : Fin 2 → Vec d) (hlin : Z 0 + Z 1 = 0) :
    bianchiObstruction L Z = 0 := by
  have hZ1 : Z 1 = -Z 0 := eq_neg_of_add_eq_zero_right hlin
  unfold bianchiObstruction
  rw [Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, lt_self_iff_false, ↓reduceIte, add_zero, zero_add]
  have h01 : ((0 : Fin 2) < (1 : Fin 2)) := by decide
  have h10 : ¬ ((1 : Fin 2) < (0 : Fin 2)) := by decide
  simp only [h01, h10, ↓reduceIte, add_zero, hZ1, bracket_neg_right, bracket_self_zero, neg_zero]

theorem bianchiObstruction_three_leg_eq_bracket {d : ℕ} (L : MetricLieAlg d)
    (Z : Fin 3 → Vec d) (hlin : Z 0 + Z 1 + Z 2 = 0) :
    bianchiObstruction L Z = L.bracket (Z 0) (Z 1) := by
  have hZ2 : Z 2 = -(Z 0 + Z 1) := eq_neg_of_add_eq_zero_right hlin
  unfold bianchiObstruction
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three]
  have h00 : ¬ ((0 : Fin 3) < 0) := by decide
  have h01 : (0 : Fin 3) < 1 := by decide
  have h02 : (0 : Fin 3) < 2 := by decide
  have h10 : ¬ ((1 : Fin 3) < 0) := by decide
  have h11 : ¬ ((1 : Fin 3) < 1) := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  have h20 : ¬ ((2 : Fin 3) < 0) := by decide
  have h21 : ¬ ((2 : Fin 3) < 1) := by decide
  have h22 : ¬ ((2 : Fin 3) < 2) := by decide
  simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22, ↓reduceIte, zero_add, add_zero, hZ2,
    bracket_neg_right, bracket_add_right, bracket_self_zero]
  rw [L.bracket_antisymm (Z 1) (Z 0)]
  ext i
  simp only [Pi.add_apply, Pi.neg_apply]
  ring

theorem bianchiObstruction_four_leg_eq {d : ℕ} (L : MetricLieAlg d)
    (Z : Fin 4 → Vec d) (hlin : Z 0 + Z 1 + Z 2 + Z 3 = 0) :
    bianchiObstruction L Z = L.bracket (Z 0) (Z 1) + L.bracket (Z 0 + Z 1) (Z 2) := by
  have hZ3 : Z 3 = -(Z 0 + Z 1 + Z 2) := eq_neg_of_add_eq_zero_right hlin
  unfold bianchiObstruction
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four]
  have h00 : ¬ ((0 : Fin 4) < 0) := by decide
  have h01 : (0 : Fin 4) < 1 := by decide
  have h02 : (0 : Fin 4) < 2 := by decide
  have h03 : (0 : Fin 4) < 3 := by decide
  have h10 : ¬ ((1 : Fin 4) < 0) := by decide
  have h11 : ¬ ((1 : Fin 4) < 1) := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h13 : (1 : Fin 4) < 3 := by decide
  have h20 : ¬ ((2 : Fin 4) < 0) := by decide
  have h21 : ¬ ((2 : Fin 4) < 1) := by decide
  have h22 : ¬ ((2 : Fin 4) < 2) := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  have h30 : ¬ ((3 : Fin 4) < 0) := by decide
  have h31 : ¬ ((3 : Fin 4) < 1) := by decide
  have h32 : ¬ ((3 : Fin 4) < 2) := by decide
  have h33 : ¬ ((3 : Fin 4) < 3) := by decide
  simp only [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33,
    ↓reduceIte, zero_add, add_zero, hZ3, bracket_neg_right, bracket_add_right, bracket_self_zero]
  rw [L.bracket_add_left (Z 0) (Z 1) (Z 2),
      L.bracket_antisymm (Z 1) (Z 0),
      L.bracket_antisymm (Z 2) (Z 0),
      L.bracket_antisymm (Z 2) (Z 1)]
  ext i
  simp only [Pi.add_apply, Pi.neg_apply]
  ring

theorem exists_noncommuting_closed_triple (N : ℕ) (hN : 2 ≤ N) :
    (∃ Z : Fin 3 → Vec (N ^ 2 - 1),
      Z 0 + Z 1 + Z 2 = 0 ∧
      0 < (1 / (8 * (N : ℝ))) * vecSqNorm (bianchiObstruction (suN N hN) Z)) ∧
    (∀ Z : Fin 3 → Vec 1,
      (1 / (8 : ℝ)) * vecSqNorm (bianchiObstruction u1Alg Z) = 0) ∧
    (∀ Z : Fin 2 → Vec (N ^ 2 - 1), Z 0 + Z 1 = 0 →
      (1 / (8 * (N : ℝ))) * vecSqNorm (bianchiObstruction (suN N hN) Z) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  ·
    have hcas := suN_hasAdjointCasimir N hN
    have hd : 0 < N ^ 2 - 1 := by
      have : 4 ≤ N ^ 2 := by nlinarith
      omega
    let i0 : Fin (N ^ 2 - 1) := ⟨0, hd⟩
    have hsum_pos :
        0 < ∑ a : Fin (N ^ 2 - 1), ∑ b : Fin (N ^ 2 - 1),
          (suN N hN).bracket (eVec a) (eVec b) i0 *
          (suN N hN).bracket (eVec a) (eVec b) i0 := by
      rw [structure_const_casimir_sum hcas i0 i0]
      simp only [↓reduceIte]
      exact_mod_cast (show 0 < N by omega)
    have hex : ∃ a b : Fin (N ^ 2 - 1),
        0 < (suN N hN).bracket (eVec a) (eVec b) i0 *
            (suN N hN).bracket (eVec a) (eVec b) i0 := by
      by_contra hall
      push Not at hall
      have hle :
          ∑ a : Fin (N ^ 2 - 1), ∑ b : Fin (N ^ 2 - 1),
            (suN N hN).bracket (eVec a) (eVec b) i0 *
            (suN N hN).bracket (eVec a) (eVec b) i0 ≤ 0 :=
        Finset.sum_nonpos fun a _ => Finset.sum_nonpos fun b _ => hall a b
      linarith
    obtain ⟨a, b, hab⟩ := hex
    let Z : Fin 3 → Vec (N ^ 2 - 1) := fun r =>
      if r = 0 then eVec a else if r = 1 then eVec b else -(eVec a + eVec b)
    have hlin : Z 0 + Z 1 + Z 2 = 0 := by
      dsimp [Z]; ext j; simp
    refine ⟨Z, hlin, ?_⟩
    rw [bianchiObstruction_three_leg_eq_bracket (suN N hN) Z hlin]
    have hZ0 : Z 0 = eVec a := rfl
    have hZ1 : Z 1 = eVec b := rfl
    rw [hZ0, hZ1]
    have hnorm_pos : 0 < vecSqNorm ((suN N hN).bracket (eVec a) (eVec b)) := by
      unfold vecSqNorm euclInner
      refine lt_of_lt_of_le hab ?_
      exact Finset.single_le_sum (f := fun j => (suN N hN).bracket (eVec a) (eVec b) j *
        (suN N hN).bracket (eVec a) (eVec b) j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i0)
    have hNpos : (0 : ℝ) < 8 * (N : ℝ) := by
      have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      positivity
    exact mul_pos (one_div_pos.mpr hNpos) hnorm_pos
  · intro Z
    rw [bianchiObstruction_u1_zero Z]
    unfold vecSqNorm euclInner
    simp
  · intro Z hlin
    rw [bianchiObstruction_two_leg_zero (suN N hN) Z hlin]
    unfold vecSqNorm euclInner
    simp

end BianchiQuarticWall

section WilsonBudget

variable {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]

theorem gibbs_korn_bochner_strain_law {d : ℕ} {L : MetricLieAlg d} {cA β : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    (P : A) (hgibbs : ∀ i : LieAxis Link d, C.X i C.ℓ = (β / 2) • C.X i P) :
    symStrainNormSq C (fun i => C.X i P) + (cA / 4) * vecNormSq C (fun i => C.X i P) -
      (β / 2) * strainForm C (fun i => C.X i P) P =
    C.avg (C.H P * C.H P) := by
  have hkb := korn_bochner_of_grad hF hcas P
  have hvac :
      vacConcavityForm C (fun i => C.X i P) =
      -(β / 2) * strainForm C (fun i => C.X i P) P := by
    unfold vacConcavityForm
    rw [strainForm_eq_two_mul]
    have hsum :
        ∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
          C.avg (C.X i (C.X j C.ℓ) * (C.X i P * C.X j P)) =
        (β / 2) * ∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
          C.avg (C.X i (C.X j P) * (C.X i P * C.X j P)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hgibbs j, map_smul, smul_mul_assoc, map_smul, smul_eq_mul]
    rw [hsum]; ring
  rw [hvac] at hkb
  linarith

theorem normalized_strain_budget_sum_one {d : ℕ} {L : MetricLieAlg d} {cA β : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    (P : A) (hgibbs : ∀ i : LieAxis Link d, C.X i C.ℓ = (β / 2) • C.X i P)
    (hvL : 0 < C.avg (C.H P * C.H P)) :
    let vL := C.avg (C.H P * C.H P)
    let c1 := vecNormSq C (fun i => C.X i P) / vL
    let σ_WF := strainForm C (fun i => C.X i P) P / (2 * vL)
    symStrainNormSq C (fun i => C.X i P) / vL + (cA / 4) * c1 + (-β * σ_WF) = 1 ∧
    (cA / 4) * c1 + (-β * σ_WF) ≤ 1 := by
  dsimp only
  have hlaw := gibbs_korn_bochner_strain_law hF hcas P hgibbs
  have hhess : 0 ≤ symStrainNormSq C (fun i => C.X i P) / C.avg (C.H P * C.H P) :=
    div_nonneg (symStrainNormSq_nonneg C _) hvL.le
  have hsum :
      symStrainNormSq C (fun i => C.X i P) / C.avg (C.H P * C.H P) +
        (cA / 4) * (vecNormSq C (fun i => C.X i P) / C.avg (C.H P * C.H P)) +
        (-β * (strainForm C (fun i => C.X i P) P / (2 * C.avg (C.H P * C.H P)))) = 1 := by
    have hvL_ne : C.avg (C.H P * C.H P) ≠ 0 := hvL.ne'
    field_simp [hvL_ne]
    linarith
  exact ⟨hsum, by linarith⟩

end WilsonBudget

section CooledAndFlowedGTG

end CooledAndFlowedGTG

end YMMassGap.QuantumRigidity.GTGRigidityFlexibility
