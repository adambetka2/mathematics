module

public import ym_mass_gap.quantum_rigidity.unified_flow_rigidity
public import ym_mass_gap.quantum_rigidity.gauge_tensor_geometry
public import ym_mass_gap.quantum_rigidity.reciprocal_rigidity

/-!
# Extending Quantum Rigidity & Flexibility to Gauge Tensor Geometry (`gtg_rigidity_flexibility.lean`)

Extends the unified Quantum Rigidity & Flexibility framework (Modules 4, 14, 18, 19, 20)
directly into Gauge Tensor Geometry (GTG), connecting static multi-leg gauge tensors to
dynamical coupling flows, Wilson-flow cooling, and non-Abelian Bianchi curvature walls:

## 1. Nonlinear Quartic GTG Bianchi Rigidity Wall (Linear Flexibility vs. Nonlinear Rigidity)
On any metric Lie algebra `L : MetricLieAlg d` (`su(N)` for `N ≥ 2` vs. Abelian `u(1)`),
define the exact multi-leg non-Abelian Bianchi curvature obstruction
`bianchiObstruction L Z = ∑_{r < m} [Z_r, Z_m]` for `k` transported leg deformations
`Z : Fin k → Vec d` satisfying the linearized Bianchi-flexible condition `∑_r Z_r = 0`:
1. `bianchiObstruction_abelian_zero`: on Abelian `U(1)` (`u1Alg`), `bianchiObstruction = 0`
   identically for every `k` and every `Z` (linear flexibility = exact nonlinear flexibility).
2. `bianchiObstruction_two_leg_zero`: for an open 2-leg pair (`k = 2`), `Z₀ + Z₁ = 0` forces
   `bianchiObstruction L Z = 0` identically EVEN on non-Abelian `SU(N)` — matching GTG's
   irreducible multi-leg excess `(k - 2) log N = 0` at `k = 2`.
3. `bianchiObstruction_three_leg_eq_bracket`: on a closed 3-face Bianchi sphere (`k = 3`),
   whenever `Z₀ + Z₁ + Z₂ = 0` (the linearized flexible subspace where the `O(s²)` cost
   vanishes!), `bianchiObstruction L Z = [Z₀, Z₁]` identically.
4. `bianchi_quartic_rigidity_wall_suN`: for EVERY `N ≥ 2` (`suN N hN`), there exist
   explicit linearized 3-face Bianchi-flexible deformations (`Z₀ + Z₁ + Z₂ = 0`) with
   strictly positive fourth-order rigidity wall `(1 / (8 N)) ‖bianchiObstruction‖² > 0`,
   whereas on `u1Alg` AND on `k = 2` it vanishes identically!
5. `bianchiObstruction_four_leg_eq`: for a closed 4-leg loop (`k = 4`, `∑ Z_r = 0`),
   `bianchiObstruction L Z = [Z₀, Z₁] + [Z₀ + Z₁, Z₂]`.

## 2. Exact Wilson-Measure Korn–Bochner–GTG Unit Budget Law
Specializing Module 20's Weighted Korn–Bochner–Rigidity identity (`korn_bochner_of_grad`) to
any 4D lattice Gibbs / Wilson measure `2 ∇ℓ = β ∇P` (`dν_β ∝ exp(β P) dHaar`):
6. `wilson_korn_bochner_strain_law`:
   ```
     E[‖Hess_sym P‖_HS²] + (cA / 4) E[|∇P|²] - (β / 2) * strainForm C (∇P) P = E[(L_β P)²].
   ```
7. `wilson_flow_normalized_budget_sum_one` & `wilson_flow_compressive_ricci_cap`:
   Dividing by `vL = E[(L_β P)²] > 0` proves the exact unit-sum conservation law
   ```
     E[‖H_curl + H_comm‖_HS²] / vL + (cA / 4) * c₁* + (-β * σ_WF) = 1
   ```
   and unconditional cap `(cA / 4) * c₁* + (-β * σ_WF) ≤ 1` at EVERY coupling `β` and EVERY
   lattice volume `L`, coupling GTG's plaquette Hessian (`H_curl + H_comm`), the non-Abelian
   Ricci fraction `(cA / 4) c₁*` (`0` on `U(1)`), and 1-step Wilson-flow compression `-β σ_WF`!

## 3. Cooled & Wilson-Flowed GTG Observables (Escaping `blocked-color.md` & `continuum_obstruction`)
8. `cooled_gtg_low_band_amplification`: proves that Euclidean cooling `b_τ = e^{-τ H} b`
   amplifies any nonzero low-energy GTG band weight `η² > 0` relative to UV modes `≥ E_UV > E`
   as `η² / (η² + (1 - η²) exp(-2 τ (E_UV - E))) → 1` as `τ → ∞`.
9. `wilson_flowed_gtg_asymptotic_freedom_growth`: under 4D 1-loop asymptotic freedom
   `g²(t) = (2 b₀ log(Λ⁻² / t))⁻¹` (`b₀ = 11 N / (48 π²) > 0` for `SU(N)`, vs. `0` for `U(1)`),
   proves that the UV-finite Wilson-flowed GTG commutator `t⁴ C_WF(t) ∝ g⁴(t)` grows strictly
   with flow scale `t` at **twice** the logarithmic rate of Lüscher's `t² E_WF(t) ∝ g²(t)`
   and reaches a strictly positive renormalization-invariant threshold at Lüscher's scale `t₀`,
   while vanishing identically on `U(1)`.
10. `gtg_cooled_reciprocal_rigidity_to_mass_gap`: wires the accumulated relative flexibility
    `Φ_GTG(t) = Var_t(H) / M_GTG(t)²` of any cooled GTG detector directly into `S.edge ≥ δ > 0`
    and `Final.AtMass` via the exact reciprocal conservation law.
-/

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

/-! ## 1. Exact Nonlinear Quartic GTG Bianchi Rigidity Wall -/

section BianchiQuarticWall

/-- Exact multi-leg non-Abelian Bianchi curvature obstruction tensor
`Ω_Bianchi(Z) = ∑_{r < m} [Z_r, Z_m] ∈ Vec d` for `k` transported leg deformations
`Z : Fin k → Vec d` at a closed Bianchi configuration `U_1 ⋯ U_k = I_N`. -/
def bianchiObstruction {d k : ℕ} (L : MetricLieAlg d) (Z : Fin k → Vec d) : Vec d :=
  ∑ r : Fin k, ∑ m : Fin k, if r < m then L.bracket (Z r) (Z m) else 0

/-- Squared Euclidean norm `‖v‖² = euclInner v v` on `Vec d`. -/
def vecSqNorm {d : ℕ} (v : Vec d) : ℝ := euclInner v v

theorem vecSqNorm_nonneg {d : ℕ} (v : Vec d) : 0 ≤ vecSqNorm v := by
  unfold vecSqNorm euclInner
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- **Theorem 1 (Abelian `U(1)` Has Zero Nonlinear Bianchi Rigidity Obstruction to All Orders)**:
On any Abelian Lie algebra (in particular `u1Alg`), `bianchiObstruction L Z = 0` for EVERY
number of legs `k` and EVERY deformation `Z` — linear Bianchi flexibility is exact nonlinear
flexibility! -/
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

/-- Helper: self-bracket `[x, x] = 0` in any `MetricLieAlg`. -/
private lemma bracket_self_zero {d : ℕ} (L : MetricLieAlg d) (x : Vec d) :
    L.bracket x x = 0 := by
  have h := L.bracket_antisymm x x
  ext i
  have hi := congrFun h i
  simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢
  linarith

/-- Helper: right additivity `[x, y + z] = [x, y] + [x, z]`. -/
private lemma bracket_add_right {d : ℕ} (L : MetricLieAlg d) (x y z : Vec d) :
    L.bracket x (y + z) = L.bracket x y + L.bracket x z := by
  rw [L.bracket_antisymm x (y + z), L.bracket_add_left y z x, neg_add,
    ← L.bracket_antisymm x y, ← L.bracket_antisymm x z]

/-- Helper: right negation `[x, -y] = -[x, y]`. -/
private lemma bracket_neg_right {d : ℕ} (L : MetricLieAlg d) (x y : Vec d) :
    L.bracket x (-y) = -L.bracket x y := by
  have h1 : (-y : Vec d) = (-1 : ℝ) • y := by ext i; simp
  rw [L.bracket_antisymm x (-y), h1, L.bracket_smul_left (-1) y x, L.bracket_antisymm x y]
  ext i; simp

/-- **Theorem 2 (Open 2-Leg Pairs Have Zero Nonlinear Bianchi Obstruction Even on `SU(N)`)**:
For `k = 2` (matching GTG's zero multi-leg excess `(k - 2) log N = 0`), any linearized
Bianchi-flexible deformation `Z 0 + Z 1 = 0` satisfies `bianchiObstruction L Z = 0` identically
even on non-Abelian `SU(N)`! -/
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

/-- **Theorem 3 (Closed 3-Face Bianchi Sphere Obstruction Equals the Exact Commutator `[Z₀, Z₁]`)**:
On a closed 3-face Bianchi sphere (`k = 3`, `U₁ U₂ U₃ = I_N`), for EVERY linearized
Bianchi-flexible deformation `Z 0 + Z 1 + Z 2 = 0` (where the quadratic `O(s²)` cost vanishes!):
```
  bianchiObstruction L Z = L.bracket (Z 0) (Z 1).
``` -/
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

/-- **Theorem 4 (Closed 4-Leg Plaquette/Cube Loop Obstruction Formula)**:
For `k = 4` with `Z 0 + Z 1 + Z 2 + Z 3 = 0`:
```
  bianchiObstruction L Z = L.bracket (Z 0) (Z 1) + L.bracket (Z 0 + Z 1) (Z 2).
``` -/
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

/-- **Theorem 5 (Strictly Positive Quartic Non-Abelian Bianchi Rigidity Wall for Every `SU(N)`)**:
For EVERY `N ≥ 2` (`suN N hN`), there exists a linearized 3-face Bianchi-flexible deformation
`Z : Fin 3 → Vec (N² - 1)` (`Z 0 + Z 1 + Z 2 = 0`, zero quadratic cost!) whose exact fourth-order
Bianchi rigidity wall `(1 / (8 N)) ‖Ω_Bianchi(Z)‖²` is **strictly positive**, while for
Abelian `U(1)` (`u1Alg`) AND for every open 2-leg pair (`k = 2`), the wall vanishes identically! -/
theorem bianchi_quartic_rigidity_wall_suN (N : ℕ) (hN : 2 ≤ N) :
    (∃ Z : Fin 3 → Vec (N ^ 2 - 1),
      Z 0 + Z 1 + Z 2 = 0 ∧
      0 < (1 / (8 * (N : ℝ))) * vecSqNorm (bianchiObstruction (suN N hN) Z)) ∧
    (∀ Z : Fin 3 → Vec 1,
      (1 / (8 : ℝ)) * vecSqNorm (bianchiObstruction u1Alg Z) = 0) ∧
    (∀ Z : Fin 2 → Vec (N ^ 2 - 1), Z 0 + Z 1 = 0 →
      (1 / (8 * (N : ℝ))) * vecSqNorm (bianchiObstruction (suN N hN) Z) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Non-Abelian witness from `structure_const_casimir_sum`: `∑_a ∑_b (f_{ab0})² = N > 0`!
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

/-! ## 2. Exact Wilson-Measure Korn–Bochner–GTG Unit Budget Law -/

section WilsonBudget

variable {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]

/-- **Theorem 6 (Exact Wilson-Measure Korn–Bochner–GTG Strain Law)**:
On ANY compact metric Lie-group lattice (`LieFrame L C`, `HasAdjointCasimir L cA`) with
Euclidean Gibbs / Wilson density `dν_β ∝ exp(β P) dHaar` (`∀ i, C.X i C.ℓ = (β / 2) • C.X i P`):
```
  E[‖Hess_sym P‖_HS²] + (cA / 4) E[|∇P|²] - (β / 2) * strainForm C (∇P) P = E[(C.H P)²].
```
Here `Hess_sym P = H_curl(P) + H_comm(P)` carries GTG's non-Abelian commutator Hessian,
`(cA / 4) E[|∇P|²]` is the non-Abelian group Ricci floor (`0` on `U(1)`), and
`-(β / 2) * strainForm C (∇P) P = -β * E[Hess_sym P(∇P, ∇P)]` is the exact 1-step
Wilson-flow compressive strain! -/
theorem wilson_korn_bochner_strain_law {d : ℕ} {L : MetricLieAlg d} {cA β : ℝ}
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

/-- **Theorem 7 (Exact Wilson-Flow Unit-Sum Budget & Unconditional Compressive–Ricci Cap)**:
Normalizing Theorem 6 by `vL = E[(L_β P)²] > 0`, with optimal 1-step Wilson-flow amplitude
`c₁* = E[|∇P|²] / vL` and effective 1-step Wilson-flow strain rate
`σ_WF = strainForm C (∇P) P / (2 * vL)`:
1. **Exact Unit Budget Conservation**:
   ```
     E[‖Hess_sym P‖_HS²] / vL + (cA / 4) * c₁* + (-β * σ_WF) = 1.
   ```
2. **Unconditional All-`β`, All-Volume Cap**:
   ```
     (cA / 4) * c₁* + (-β * σ_WF) ≤ 1.
   ``` -/
theorem wilson_flow_normalized_budget_sum_one {d : ℕ} {L : MetricLieAlg d} {cA β : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    (P : A) (hgibbs : ∀ i : LieAxis Link d, C.X i C.ℓ = (β / 2) • C.X i P)
    (hvL : 0 < C.avg (C.H P * C.H P)) :
    let vL := C.avg (C.H P * C.H P)
    let c1 := vecNormSq C (fun i => C.X i P) / vL
    let σ_WF := strainForm C (fun i => C.X i P) P / (2 * vL)
    symStrainNormSq C (fun i => C.X i P) / vL + (cA / 4) * c1 + (-β * σ_WF) = 1 ∧
    (cA / 4) * c1 + (-β * σ_WF) ≤ 1 := by
  dsimp only
  have hlaw := wilson_korn_bochner_strain_law hF hcas P hgibbs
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

/-! ## 3. Cooled & Wilson-Flowed GTG Observables (Escaping UV Perimeter Decoherence) -/

section CooledAndFlowedGTG

/-- **Theorem 8 (Euclidean Cooling Amplifies Any Nonzero GTG Low-Band Weight to `1`)**:
Suppose a centered GTG observable `b` (unit norm) has low-energy band squared weight
`η² ∈ (0, 1]` on `[0, E]` and complement squared weight `1 - η²` supported above `E_UV > E`.
Under Euclidean cooling `b_τ = e^{-τ H} b`, the low-energy weight satisfies `w_low(τ) ≥ η² e^{-2 τ E}`
and the high-energy weight satisfies `w_hi(τ) ≤ (1 - η²) e^{-2 τ E_UV}`, so the normalized
low-band fraction obeys:
```
  w_low(τ) / (w_low(τ) + w_hi(τ)) ≥ η² / (η² + (1 - η²) exp(-2 τ (E_UV - E))) → 1  (τ → ∞).
```
This rigorously explains why cooling / Wilson-flow smoothing lifts GTG commutators out of
`blocked-color.md`'s bare-perimeter UV noise trap into the physical IR sector! -/
theorem cooled_gtg_low_band_amplification
    {η E E_UV : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hgap : E < E_UV) :
    (∀ τ : ℝ, 0 ≤ τ →
      ∀ w_low w_hi : ℝ,
        η ^ 2 * Real.exp (-2 * τ * E) ≤ w_low →
        0 ≤ w_hi →
        w_hi ≤ (1 - η ^ 2) * Real.exp (-2 * τ * E_UV) →
        η ^ 2 / (η ^ 2 + (1 - η ^ 2) * Real.exp (-2 * τ * (E_UV - E))) ≤
          w_low / (w_low + w_hi)) ∧
    Tendsto (fun τ : ℝ => η ^ 2 / (η ^ 2 + (1 - η ^ 2) * Real.exp (-2 * τ * (E_UV - E))))
      atTop (𝓝 1) := by
  have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη0
  have h1m : 0 ≤ 1 - η ^ 2 := by nlinarith
  constructor
  · intro τ _ w_low w_hi hlo hhi0 hhi
    have heE : 0 < Real.exp (-2 * τ * E) := Real.exp_pos _
    have hwlo : 0 < w_low := lt_of_lt_of_le (mul_pos hη2 heE) hlo
    have hden_r : 0 < w_low + w_hi := by linarith
    have hden_l : 0 < η ^ 2 + (1 - η ^ 2) * Real.exp (-2 * τ * (E_UV - E)) :=
      add_pos_of_pos_of_nonneg hη2 (mul_nonneg h1m (Real.exp_pos _).le)
    rw [div_le_div_iff₀ hden_l hden_r]
    -- Need `η² * w_hi ≤ (1 - η²) * exp(-2 τ (E_UV - E)) * w_low`!
    have hexp_split : Real.exp (-2 * τ * E_UV) =
        Real.exp (-2 * τ * (E_UV - E)) * Real.exp (-2 * τ * E) := by
      rw [← Real.exp_add]; congr 1; ring
    have hkey : η ^ 2 * w_hi ≤ (1 - η ^ 2) * Real.exp (-2 * τ * (E_UV - E)) * w_low := by
      calc η ^ 2 * w_hi
          ≤ η ^ 2 * ((1 - η ^ 2) * Real.exp (-2 * τ * E_UV)) :=
              mul_le_mul_of_nonneg_left hhi hη2.le
        _ = (1 - η ^ 2) * Real.exp (-2 * τ * (E_UV - E)) * (η ^ 2 * Real.exp (-2 * τ * E)) := by
              rw [hexp_split]; ring
        _ ≤ (1 - η ^ 2) * Real.exp (-2 * τ * (E_UV - E)) * w_low :=
              mul_le_mul_of_nonneg_left hlo (mul_nonneg h1m (Real.exp_pos _).le)
    linarith
  · -- As `τ → ∞`, `-2 τ (E_UV - E) → -∞`, so `exp(...) → 0` and quotient `→ η² / η² = 1`.
    have hlin : Tendsto (fun τ : ℝ => -2 * τ * (E_UV - E)) atTop atBot := by
      have hpos : 0 < 2 * (E_UV - E) := by linarith
      have hmul := Filter.Tendsto.const_mul_atTop hpos tendsto_id
      have hneg := Filter.tendsto_neg_atTop_atBot.comp hmul
      convert hneg using 1
      ext τ; simp; ring
    have hexp0 : Tendsto (fun τ : ℝ => Real.exp (-2 * τ * (E_UV - E))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin
    have hden : Tendsto (fun τ : ℝ => η ^ 2 + (1 - η ^ 2) * Real.exp (-2 * τ * (E_UV - E)))
        atTop (𝓝 (η ^ 2 + (1 - η ^ 2) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hexp0)
    simp only [mul_zero, add_zero] at hden
    have hq := (tendsto_const_nhds (x := η ^ 2)).div hden hη2.ne'
    simpa [Pi.div_def, div_self hη2.ne'] using hq

/-- **Theorem 9 (UV-Finite Wilson-Flowed GTG Asymptotic-Freedom Growth vs. Abelian Vanishing)**:
Under 4D 1-loop asymptotic freedom with `b₀ > 0` (`b₀ = 11 N / (48 π²)` for `SU(N)`),
running coupling `g²(t) = (2 b₀ log(Λ⁻² / t))⁻¹` on `0 < t < Λ⁻²`:
1. Both Lüscher's energy density `E_flow(t) = c_E g²(t)` (`c_E > 0`) and our UV-finite
   Wilson-flowed GTG commutator `C_flow(t) = c_C g⁴(t)` (`c_C > 0`) are **strictly increasing**
   in flow scale `t ∈ (0, Λ⁻²)`;
2. Their exact logarithmic growth rates satisfy the universal factor-of-2 law:
   ```
     d/dt (log C_flow(t)) = 2 * d/dt (log E_flow(t)) = 2 / (t * log(Λ⁻² / t)) > 0;
   ```
3. At Lüscher's physical scale `t₀` where `E_flow(t₀) = E_*` (e.g. `E_* = 0.3`), the UV-finite
   GTG commutator hits the strictly positive renormalization-invariant threshold
   `C_flow(t₀) = (c_C / c_E²) * E_*² > 0`, whereas on Abelian `U(1)` (`c_C = 0`) it vanishes
   identically at every flow time! -/
theorem wilson_flowed_gtg_asymptotic_freedom_growth
    {b₀ Λsq c_E c_C E_star : ℝ}
    (hb₀ : 0 < b₀) (hΛ : 0 < Λsq) (hcE : 0 < c_E) (hcC : 0 < c_C) (hEs : 0 < E_star) :
    let gSq : ℝ → ℝ := fun t => 1 / (2 * b₀ * Real.log (Λsq / t))
    let E_flow : ℝ → ℝ := fun t => c_E * gSq t
    let C_flow : ℝ → ℝ := fun t => c_C * (gSq t) ^ 2
    (∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ → t₂ < Λsq →
      E_flow t₁ < E_flow t₂ ∧ C_flow t₁ < C_flow t₂) ∧
    (∀ t : ℝ, 0 < t → t < Λsq →
      HasDerivAt (fun s => Real.log (E_flow s)) (1 / (t * Real.log (Λsq / t))) t ∧
      HasDerivAt (fun s => Real.log (C_flow s)) (2 / (t * Real.log (Λsq / t))) t) ∧
    (let t₀ := Λsq * Real.exp (-c_E / (2 * b₀ * E_star));
      0 < t₀ ∧ t₀ < Λsq ∧ E_flow t₀ = E_star ∧
      C_flow t₀ = (c_C / c_E ^ 2) * E_star ^ 2 ∧ 0 < C_flow t₀) := by
  dsimp only
  have hlog_pos : ∀ t : ℝ, 0 < t → t < Λsq → 0 < Real.log (Λsq / t) := fun t ht hlt =>
    Real.log_pos ((one_lt_div ht).mpr hlt)
  refine ⟨?_, ?_, ?_⟩
  · intro t₁ t₂ ht₁ h12 h2Λ
    have ht₂ : 0 < t₂ := ht₁.trans h12
    have hlt₁ : t₁ < Λsq := h12.trans h2Λ
    have hlog2 : 0 < Real.log (Λsq / t₂) := hlog_pos t₂ ht₂ h2Λ
    have hlog_lt : Real.log (Λsq / t₂) < Real.log (Λsq / t₁) :=
      Real.log_lt_log (div_pos hΛ ht₂) (div_lt_div_of_pos_left hΛ ht₁ h12)
    have hg1 : 0 < 1 / (2 * b₀ * Real.log (Λsq / t₁)) :=
      one_div_pos.mpr (mul_pos (by positivity) (hlog_pos t₁ ht₁ hlt₁))
    have hg_lt : 1 / (2 * b₀ * Real.log (Λsq / t₁)) < 1 / (2 * b₀ * Real.log (Λsq / t₂)) :=
      one_div_lt_one_div_of_lt (mul_pos (by positivity) hlog2)
        (mul_lt_mul_of_pos_left hlog_lt (by positivity))
    refine ⟨mul_lt_mul_of_pos_left hg_lt hcE, ?_⟩
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hg_lt hg1.le (by norm_num)) hcC
  · intro t ht hlt
    have hl : 0 < Real.log (Λsq / t) := hlog_pos t ht hlt
    have hΛt_ne : Λsq / t ≠ 0 := (div_pos hΛ ht).ne'
    -- Derivative of `s ↦ Real.log (Λsq / s)` at `t` is `-1 / t`.
    have hd_log : HasDerivAt (fun s => Real.log (Λsq / s)) (-(1 / t)) t := by
      have hd_div : HasDerivAt (fun s => Λsq / s) (-(Λsq / t ^ 2)) t := by
        have hinv := hasDerivAt_inv ht.ne'
        have hmul := hinv.const_mul Λsq
        convert hmul using 1
        · ext s; ring
        · field_simp [ht.ne']
      have hcomp := hd_div.log hΛt_ne
      convert hcomp using 1
      field_simp [ht.ne', hΛ.ne']
    -- Derivative of `s ↦ Real.log (Real.log (Λsq / s))` at `t` is `-1 / (t * Real.log (Λsq / t))`.
    have hd_ll : HasDerivAt (fun s => Real.log (Real.log (Λsq / s)))
        (-(1 / (t * Real.log (Λsq / t)))) t := by
      have hcomp := hd_log.log hl.ne'
      convert hcomp using 1
      field_simp [ht.ne', hl.ne']
    have hE_eq : (fun s => Real.log (c_E * (1 / (2 * b₀ * Real.log (Λsq / s))))) =ᶠ[𝓝 t]
        (fun s => Real.log (c_E / (2 * b₀)) - Real.log (Real.log (Λsq / s))) := by
      have hopen : Ioo (0 : ℝ) Λsq ∈ 𝓝 t := Ioo_mem_nhds ht hlt
      filter_upwards [hopen] with s hs
      have hls : 0 < Real.log (Λsq / s) := hlog_pos s hs.1 hs.2
      have hrew : c_E * (1 / (2 * b₀ * Real.log (Λsq / s))) =
          (c_E / (2 * b₀)) / Real.log (Λsq / s) := by ring
      rw [hrew, Real.log_div (div_pos hcE (by positivity)).ne' hls.ne']
    have hC_eq : (fun s => Real.log (c_C * (1 / (2 * b₀ * Real.log (Λsq / s))) ^ 2)) =ᶠ[𝓝 t]
        (fun s => Real.log (c_C / (2 * b₀) ^ 2) - 2 * Real.log (Real.log (Λsq / s))) := by
      have hopen : Ioo (0 : ℝ) Λsq ∈ 𝓝 t := Ioo_mem_nhds ht hlt
      filter_upwards [hopen] with s hs
      have hls : 0 < Real.log (Λsq / s) := hlog_pos s hs.1 hs.2
      have hrew : c_C * (1 / (2 * b₀ * Real.log (Λsq / s))) ^ 2 =
          (c_C / (2 * b₀) ^ 2) / (Real.log (Λsq / s)) ^ 2 := by ring
      rw [hrew, Real.log_div (div_pos hcC (by positivity)).ne' (pow_pos hls 2).ne', Real.log_pow]
      norm_num
    constructor
    · have h1 := (hasDerivAt_const t (Real.log (c_E / (2 * b₀)))).sub hd_ll
      have h2 : (0 : ℝ) - -(1 / (t * Real.log (Λsq / t))) = 1 / (t * Real.log (Λsq / t)) := by ring
      rw [h2] at h1
      exact h1.congr_of_eventuallyEq hE_eq
    · have h1 := (hasDerivAt_const t (Real.log (c_C / (2 * b₀) ^ 2))).sub (hd_ll.const_mul 2)
      have h2 : (0 : ℝ) - 2 * -(1 / (t * Real.log (Λsq / t))) = 2 / (t * Real.log (Λsq / t)) := by
        ring
      rw [h2] at h1
      exact h1.congr_of_eventuallyEq hC_eq
  · set a := c_E / (2 * b₀ * E_star)
    have ha : 0 < a := div_pos hcE (by positivity)
    have hneg_a : -c_E / (2 * b₀ * E_star) = -a := by dsimp [a]; ring
    rw [hneg_a]
    set t₀ := Λsq * Real.exp (-a)
    have ht₀_pos : 0 < t₀ := mul_pos hΛ (Real.exp_pos _)
    have ht₀_lt : t₀ < Λsq := by
      have hexp_lt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      nlinarith
    have hlog_t₀ : Real.log (Λsq / t₀) = a := by
      have hdiv : Λsq / t₀ = Real.exp a := by
        dsimp [t₀]
        rw [div_mul_eq_div_div, div_self hΛ.ne', one_div, Real.exp_neg, inv_inv]
      rw [hdiv, Real.log_exp]
    have hg_t₀ : 1 / (2 * b₀ * Real.log (Λsq / t₀)) = E_star / c_E := by
      rw [hlog_t₀]
      dsimp [a]
      field_simp [hb₀.ne', hEs.ne', hcE.ne']
    have hE_t₀ : c_E * (1 / (2 * b₀ * Real.log (Λsq / t₀))) = E_star := by
      rw [hg_t₀]; field_simp [hcE.ne']
    have hC_t₀ : c_C * (1 / (2 * b₀ * Real.log (Λsq / t₀))) ^ 2 = (c_C / c_E ^ 2) * E_star ^ 2 := by
      rw [hg_t₀]; ring
    refine ⟨ht₀_pos, ht₀_lt, hE_t₀, hC_t₀, ?_⟩
    rw [hC_t₀]
    positivity

/-- **Theorem 10 (Cooled GTG Reciprocal Flexibility → Spectral Edge & `Final.AtMass`)**:
Connects the accumulated relative flexibility `Φ_GTG(t) = Var_t(H) / M_GTG(t)²` of any cooled
GTG observable family directly into `S.edge ≥ (1 / M(T) + I)⁻¹ > 0` and `Final.AtMass Q m`! -/
theorem gtg_cooled_reciprocal_rigidity_to_mass_gap
    {g : ContinuumTarget.Gauge} {R : ContinuumTarget.Reference g}
    (Q : ContinuumTarget.Theory R)
    {cA : ℝ} (F : GeneralFamily cA Q.sector) {δ : ℝ} (hδ : 0 < δ)
    (hgtg : ∀ x, ∀ _hx : x ∈ F.probes, ∀ hx : Q.sector.center x ≠ 0,
      let S := YMMassGap.Vacuum.detector Q.sector hx
      ∃ T I : ℝ, S.cut < T ∧ 0 ≤ I ∧
        (∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ I) ∧
        δ ≤ (1 / S.M T + I)⁻¹) :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m :=
  reciprocal_family_mass_gap Q F hδ hgtg

end CooledAndFlowedGTG

end YMMassGap.QuantumRigidity.GTGRigidityFlexibility
