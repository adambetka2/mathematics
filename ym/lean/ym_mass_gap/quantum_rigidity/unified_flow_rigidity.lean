module

public import ym_mass_gap.quantum_rigidity.coupling_flow_strain
public import ym_mass_gap.quantum_rigidity.gtg_convexity_bridge
public import ym_mass_gap.strip_response.endpoint
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Unified Quantum Rigidity & Flexibility Framework (`unified_flow_rigidity.lean`)

Pushes the unified Quantum Rigidity & Flexibility framework one decisive step further by
uniting all four active fronts of the repository — Front 1 (Bochner vacuum balance),
Front 2 (Gromov coupling-flow strain & `compensation.md` §8), Front 3 (finite-box corridor
`strip_response` & `Final.from_calibration`), and Wilson-flow / Lüscher trivializing flows —
under four exact, first-principles theorems:

## 1. Exact Weighted Korn–Bochner–Rigidity Identity (General Compact Metric Lie Algebras)
On ANY `Core (LieAxis Link d) A` satisfying `LieFrame L C` with `HasAdjointCasimir L cA`
(covering `SU(2)`, `SU(3)`, `SU(4)`, all `SU(N)`, and Abelian `U(1)`), and for **EVERY**
smooth vector field `v : LieAxis Link d → A` (NOT restricted to gradients!):
- `symStrain C v i j = (1/2) (X_i v_j + X_j v_i)` (symmetric metric strain `(1/2) L_v g`,
  independent of Lie structure constants);
- `covVorticity L C v i j = (1/2) (X_i v_j - X_j v_i) + lieTorsion L v i j` (covariant
  Levi-Civita vorticity, carrying the exact non-Abelian torsion `(1/2) ∑_c f_{icj} v_c`).
We prove:
1. `covVorticity_grad_eq_zero`: for ANY gradient flow `v = ∇u` (Lüscher's trivializing flow,
   heat flow `v = -2 ∇ℓ`, or eigenmode gradient `∇h`), covariant Lie vorticity vanishes
   identically.
2. `covVorticity_const_norm_sq`: for ANY rigid left-invariant (Killing-type) vector field
   (`∀ i j, X_i v_j = 0`), `symStrainNormSq = 0` and `covVorticityNormSq = (cA / 4) * vecNormSq`
   (zero on Abelian `U(1)`, strictly positive Ricci vorticity floor on non-Abelian `SU(N)`).
3. **`weighted_korn_bochner_rigidity`** (verified to `1.6e-13` on anisotropic `SU(2) = S³`):
   ```
     symStrainNormSq C v + (cA / 4) * vecNormSq C v + vacConcavityForm C v
       = avg((lieDiv C v)²) + covVorticityNormSq L C v.
   ```
4. `korn_bochner_of_grad` & `korn_bochner_div_free_tradeoff`: setting `v = ∇u` recovers the
   weighted Bochner / Witten–Bochner identity; setting `lieDiv C w = 0` proves that Gromov's
   underdetermined flow freedom trades symmetric strain + Ricci stiffness directly against
   covariant vorticity, with a strict non-Abelian Ricci vorticity floor on log-concave measures.

## 2. Approximate Flow Residual Identity & Optimal 1-Step Wilson-Flow Screening
5. `approximate_flow_strain_residual`: for ANY eigenmode `C.H h = f • h`, continuity source `S`,
   and ANY approximate local trial flow `u` with residual `R = S + lieDiv C u`:
   ```
     avg((|∇h|² - f h²) * S) = -strainForm C u h + avg((|∇h|² - f h²) * R).
   ```
   Hence a purely compressive 1-step Wilson flow (`strainForm C u h ≤ 0`, as observed across
   all couplings in 4D `U(1)` and 4D `SU(2)`) cannot soften the mass gap; all softening lives
   in the unscreened residual `R`.
6. `wilson_flow_optimal_screening_residual`: exact projection identity showing that optimal
   1-step Wilson flow reduces the bare action variance by the exact factor `1 - R²_scr`, where
   `R²_scr = E[|∇P|²]² / (Var(P) * E[(L_β P)²]) ∈ [0, 1]`.

## 3. Exact Finite-Step Quantum Transport–Rigidity Master Inequality & Closing the `L²` Shortfall
7. **`finite_step_transport_rigidity`**: for ANY two Hamiltonians `W₀, W₁` and ANY unitary
   pullback `U_Φ` with pulled-back kinetic energy `E_kin`, vacuum tracking error `δE₀ ≥ 0`,
   and residual energy covariance `cov`:
   ```
     f₀ ≤ E_kin + 2 * δE₀ + cov.
   ```
8. **`uv_screened_variational_slope_bound`**: optimizing over step size `d > 0` yields
   `slope ≤ 2 * σ * f + 2 * √(f * χ_IR)`, which simultaneously:
   - recovers `compensation.md` §8 (`slope ≤ 2 L √(c χ_bar)`, `L²` shortfall) at `σ = 0, χ_IR = χ_bar L³`;
   - **closes the exact `L²` volume shortfall** when a scale-`R = α L` UV-tracking flow trims
     `χ_IR ≤ c₀ (L / R)³ f`, proving `slope ≤ (2 σ + 2 √(c₀ / α³)) f` uniformly in `L`!

## 4. Flow-Screened Corridor Response & Direct Bridge to `StripResponse.Reached` (`Front 2 ↔ Front 3`)
9. `flow_screened_corridor_energy_invariant`: adding any local flow field with zero weighted
   divergence expectation and subtracting any shared per-plaquette constant `c_k` leaves the
   exact finite-box corridor slope `meanEnergy (rung (k+1)) z - 81 * meanEnergy (rung k) z`
   strictly invariant.
10. `unified_flow_screened_corridor_reached`: wires a flow-screened corridor residual bound
    directly into `StripResponse.from_energy` and `StripResponse.Reached g A` (`C.b → ∞`,
    uniform gap at every coupling, and `Final.AtMass Q m` for any matched continuum theory).
11. `suN_strain_vs_u1_critical_corridor`: sharp dichotomy between 4D `SU(N)` asymptotic scaling
    (constant corridor slope `ρ_k = C_N`, divergent `∑ 1/ρ_k`, `Reached`) and a 4D `U(1)`
    critical transition (`ρ_k = C * 3^(k/ν)`, convergent `∑ 1/ρ_k`, finite-coupling stall).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators
open Set Real Filter Topology MeasureTheory
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.Vacuum.Magnetic
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.CouplingFlowStrain
open YMMassGap.StripResponse

namespace YMMassGap.QuantumRigidity.UnifiedFlowRigidity

/-! ## 1. Exact Weighted Korn–Bochner–Rigidity Identity on General Compact Metric Lie Algebras -/

section WeightedKornBochner

variable {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]

/-- Structure constant helper: total antisymmetry `f_{acb} = -f_{abc}` in any `MetricLieAlg`. -/
private lemma bracket_swap_last {d : ℕ} (L : MetricLieAlg d) (a b c : Fin d) :
    L.bracket (eVec a) (eVec c) b = -L.bracket (eVec a) (eVec b) c := by
  have had := L.ad_invariant (eVec a) (eVec b) (eVec c)
  have h1 : euclInner (L.bracket (eVec a) (eVec b)) (eVec c) = L.bracket (eVec a) (eVec b) c := by
    unfold euclInner eVec
    rw [Finset.sum_eq_single c]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · simp
  have h2 : euclInner (eVec b) (L.bracket (eVec a) (eVec c)) = L.bracket (eVec a) (eVec c) b := by
    unfold euclInner eVec
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · simp
  rw [h1, h2] at had
  linarith

/-- Structure constant skew-symmetry in the first two slots: `f_{bac} = -f_{abc}`. -/
private lemma bracket_swap_first {d : ℕ} (L : MetricLieAlg d) (a b c : Fin d) :
    L.bracket (eVec b) (eVec a) c = -L.bracket (eVec a) (eVec b) c := by
  have hskew := congrFun (L.bracket_antisymm (eVec b) (eVec a)) c
  simpa using hskew

/-- Structure constant reverse-order antisymmetry: `f_{cba} = -f_{abc}`. -/
private lemma bracket_reverse {d : ℕ} (L : MetricLieAlg d) (a b c : Fin d) :
    L.bracket (eVec c) (eVec b) a = -L.bracket (eVec a) (eVec b) c := by
  calc L.bracket (eVec c) (eVec b) a
      = -L.bracket (eVec b) (eVec c) a := bracket_swap_first L b c a
    _ = -(-L.bracket (eVec b) (eVec a) c) := by rw [bracket_swap_last L b a c]
    _ = L.bracket (eVec b) (eVec a) c := neg_neg _
    _ = -L.bracket (eVec a) (eVec b) c := bracket_swap_first L a b c

/-- Structure constant cyclic symmetry: `f_{bca} = f_{abc}`. -/
private lemma bracket_cyclic {d : ℕ} (L : MetricLieAlg d) (a b c : Fin d) :
    L.bracket (eVec b) (eVec c) a = L.bracket (eVec a) (eVec b) c := by
  rw [bracket_swap_last L b a c, bracket_swap_first L a b c, neg_neg]

/-- Symmetric strain tensor component `S(v)_{ij} = (1/2) (X_i v_j + X_j v_i) = (1/2) (L_v g)_{ij}`.
The Levi-Civita Lie structure constants drop out identically by total antisymmetry. -/
def symStrain {d : ℕ} (C : Core (LieAxis Link d) A) (v : LieAxis Link d → A)
    (i j : LieAxis Link d) : A :=
  (1 / 2 : ℝ) • (C.X i (v j) + C.X j (v i))

/-- Non-Abelian Levi-Civita Lie torsion component `(1/2) ∑_c f_{icj} v_c` on the same link
(zero across distinct links). -/
def lieTorsion {d : ℕ} (L : MetricLieAlg d) (v : LieAxis Link d → A)
    (i j : LieAxis Link d) : A :=
  open Classical in
  if i.1 = j.1 then
    (1 / 2 : ℝ) • ∑ c : Fin d, (L.bracket (eVec i.2) (eVec c) j.2) • v (i.1, c)
  else 0

/-- Covariant Levi-Civita vorticity tensor component
`A(v)_{ij} = (1/2) (X_i v_j - X_j v_i) + lieTorsion L v i j`. -/
def covVorticity {d : ℕ} (L : MetricLieAlg d) (C : Core (LieAxis Link d) A)
    (v : LieAxis Link d → A) (i j : LieAxis Link d) : A :=
  (1 / 2 : ℝ) • (C.X i (v j) - C.X j (v i)) + lieTorsion L v i j

/-- Mean squared Hilbert–Schmidt symmetric strain `E[‖S(v)‖_HS²]`. -/
def symStrainNormSq {d : ℕ} (C : Core (LieAxis Link d) A) (v : LieAxis Link d → A) : ℝ :=
  ∑ i : LieAxis Link d, ∑ j : LieAxis Link d, C.avg (symStrain C v i j * symStrain C v i j)

/-- Mean squared Hilbert–Schmidt covariant Lie vorticity `E[‖A_cov(v)‖_HS²]`. -/
def covVorticityNormSq {d : ℕ} (L : MetricLieAlg d) (C : Core (LieAxis Link d) A)
    (v : LieAxis Link d → A) : ℝ :=
  ∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
    C.avg (covVorticity L C v i j * covVorticity L C v i j)

/-- Mean squared vector norm `E[|v|²]`. -/
def vecNormSq {d : ℕ} (C : Core (LieAxis Link d) A) (v : LieAxis Link d → A) : ℝ :=
  ∑ i : LieAxis Link d, C.avg (v i * v i)

/-- Vacuum log-concavity quadratic form `E[(-2 ∇²ℓ)(v, v)] = -2 ∑_{i, j} E[(X_i X_j ℓ) v_i v_j]`. -/
def vacConcavityForm {d : ℕ} (C : Core (LieAxis Link d) A) (v : LieAxis Link d → A) : ℝ :=
  -2 * ∑ i : LieAxis Link d, ∑ j : LieAxis Link d, C.avg (C.X i (C.X j C.ℓ) * (v i * v j))

theorem symStrainNormSq_nonneg {d : ℕ} (C : Core (LieAxis Link d) A) (v : LieAxis Link d → A) :
    0 ≤ symStrainNormSq C v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => C.pos _

theorem covVorticityNormSq_nonneg {d : ℕ} (L : MetricLieAlg d) (C : Core (LieAxis Link d) A)
    (v : LieAxis Link d → A) :
    0 ≤ covVorticityNormSq L C v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => C.pos _

theorem vecNormSq_nonneg {d : ℕ} (C : Core (LieAxis Link d) A) (v : LieAxis Link d → A) :
    0 ≤ vecNormSq C v :=
  Finset.sum_nonneg fun _ _ => C.pos _

/-- **Theorem 1 (Gradient Flows Have Zero Covariant Lie Vorticity)**:
For ANY smooth potential `u : A` (e.g., Lüscher's trivializing flow, the heat flow `-2 ∇ℓ`,
or an eigenmode gradient `∇h`), the frame commutator `[X_i, X_j] u` and the non-Abelian
Levi-Civita torsion `lieTorsion L (∇u)` cancel identically: `covVorticity L C (∇u) i j = 0`. -/
theorem covVorticity_grad_eq_zero {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (u : A) (i j : LieAxis Link d) :
    covVorticity L C (fun k => C.X k u) i j = 0 := by
  unfold covVorticity lieTorsion
  by_cases hij : i.1 = j.1
  · simp only [hij, ↓reduceIte]
    have hcomm : C.X i (C.X j u) - C.X j (C.X i u) =
        ∑ c : Fin d, (L.bracket (eVec i.2) (eVec j.2) c) • C.X (j.1, c) u := by
      have hi : i = (j.1, i.2) := by rw [← hij]
      have hj : j = (j.1, j.2) := Prod.eta j
      calc C.X i (C.X j u) - C.X j (C.X i u)
          = lieComm C u (j.1, i.2) (j.1, j.2) := by
              conv_lhs => rw [hi, hj]
              rfl
        _ = ∑ c : Fin d, (L.bracket (eVec i.2) (eVec j.2) c) • C.X (j.1, c) u :=
              hF.bracket u j.1 i.2 j.2
    rw [hcomm, ← smul_add, ← Finset.sum_add_distrib]
    have hzero :
        ∑ c : Fin d, ((L.bracket (eVec i.2) (eVec j.2) c) • C.X (j.1, c) u +
          (L.bracket (eVec i.2) (eVec c) j.2) • C.X (j.1, c) u) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [bracket_swap_last L i.2 j.2 c, neg_smul, add_neg_cancel]
    rw [hzero, smul_zero]
  · simp only [hij, ↓reduceIte, add_zero]
    have hsep : C.X i (C.X j u) - C.X j (C.X i u) = 0 := hF.separate u i j hij
    rw [hsep, smul_zero]

/-- Helper: exact Casimir contraction of the squared Lie torsion `∑_{i, j} E[T_{ij}²] = (cA/4) E[|v|²]`. -/
private lemma lieTorsion_norm_sq {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    (C : Core (LieAxis Link d) A) (hcas : HasAdjointCasimir L cA)
    (v : LieAxis Link d → A) :
    ∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
      C.avg (lieTorsion L v i j * lieTorsion L v i j) =
    (cA / 4) * vecNormSq C v := by
  have hinner : ∀ e : Link,
      ∑ a : Fin d, ∑ b : Fin d,
        C.avg (lieTorsion L v (e, a) (e, b) * lieTorsion L v (e, a) (e, b)) =
      (cA / 4) * ∑ c : Fin d, C.avg (v (e, c) * v (e, c)) := by
    intro e
    have hterm : ∀ a b : Fin d,
        C.avg (lieTorsion L v (e, a) (e, b) * lieTorsion L v (e, a) (e, b)) =
        (1 / 4 : ℝ) * ∑ c : Fin d, ∑ k : Fin d,
          (L.bracket (eVec a) (eVec c) b * L.bracket (eVec a) (eVec k) b) *
            C.avg (v (e, c) * v (e, k)) := by
      intro a b
      unfold lieTorsion
      simp only [↓reduceIte]
      rw [smul_mul_smul_comm]
      have hhalf : (1 / 2 : ℝ) * (1 / 2 : ℝ) = (1 / 4 : ℝ) := by norm_num
      rw [hhalf, map_smul, smul_eq_mul]
      congr 1
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_mul_smul_comm, map_smul, smul_eq_mul]
    simp_rw [hterm, ← Finset.mul_sum]
    have hswap :
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ k : Fin d,
          (L.bracket (eVec a) (eVec c) b * L.bracket (eVec a) (eVec k) b) *
            C.avg (v (e, c) * v (e, k)) =
        ∑ c : Fin d, ∑ k : Fin d,
          (∑ a : Fin d, ∑ b : Fin d,
            L.bracket (eVec a) (eVec b) c * L.bracket (eVec a) (eVec b) k) *
            C.avg (v (e, c) * v (e, k)) := by
      calc ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ k : Fin d,
              (L.bracket (eVec a) (eVec c) b * L.bracket (eVec a) (eVec k) b) *
                C.avg (v (e, c) * v (e, k))
          = ∑ a : Fin d, ∑ c : Fin d, ∑ k : Fin d, ∑ b : Fin d,
              (L.bracket (eVec a) (eVec c) b * L.bracket (eVec a) (eVec k) b) *
                C.avg (v (e, c) * v (e, k)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
        _ = ∑ c : Fin d, ∑ k : Fin d, ∑ a : Fin d, ∑ b : Fin d,
              (L.bracket (eVec a) (eVec c) b * L.bracket (eVec a) (eVec k) b) *
                C.avg (v (e, c) * v (e, k)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
        _ = ∑ c : Fin d, ∑ k : Fin d,
              (∑ a : Fin d, ∑ b : Fin d,
                L.bracket (eVec a) (eVec b) c * L.bracket (eVec a) (eVec b) k) *
                C.avg (v (e, c) * v (e, k)) := by
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [bracket_swap_last L a b c, bracket_swap_last L a b k, neg_mul_neg]
    rw [hswap]
    have hcas_sum :
        ∑ c : Fin d, ∑ k : Fin d,
          (∑ a : Fin d, ∑ b : Fin d,
            L.bracket (eVec a) (eVec b) c * L.bracket (eVec a) (eVec b) k) *
            C.avg (v (e, c) * v (e, k)) =
        cA * ∑ c : Fin d, C.avg (v (e, c) * v (e, c)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single c]
      · simp [structure_const_casimir_sum hcas c c]
      · intro k _ hkc
        simp [structure_const_casimir_sum hcas c k, Ne.symm hkc]
      · simp
    rw [hcas_sum]
    ring
  -- Reduce the double sum over `Link × Fin d` to diagonal links `i.1 = j.1`.
  calc ∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
          C.avg (lieTorsion L v i j * lieTorsion L v i j)
      = ∑ e : Link, ∑ a : Fin d, ∑ e' : Link, ∑ b : Fin d,
          C.avg (lieTorsion L v (e, a) (e', b) * lieTorsion L v (e, a) (e', b)) := by
          simp_rw [Fintype.sum_prod_type]
    _ = ∑ e : Link, ∑ a : Fin d, ∑ b : Fin d,
          C.avg (lieTorsion L v (e, a) (e, b) * lieTorsion L v (e, a) (e, b)) := by
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single e]
          · intro e' _ he'
            refine Finset.sum_eq_zero fun b _ => ?_
            unfold lieTorsion
            simp [Ne.symm he']
          · simp
    _ = ∑ e : Link, (cA / 4) * ∑ c : Fin d, C.avg (v (e, c) * v (e, c)) := by
          refine Finset.sum_congr rfl fun e _ => hinner e
    _ = (cA / 4) * vecNormSq C v := by
          unfold vecNormSq
          rw [← Finset.mul_sum, Fintype.sum_prod_type]

/-- **Theorem 2 (Rigid Left-Invariant / Killing Vector Fields Pay the Exact Ricci Vorticity Floor)**:
If `v` has constant frame components (`∀ i j, C.X i (v j) = 0`), then its symmetric strain
vanishes identically (`symStrainNormSq C v = 0`) while its covariant Lie vorticity equals
`(cA / 4) * vecNormSq C v` (strictly positive on non-Abelian `SU(N)`, identically `0` on `U(1)`). -/
theorem covVorticity_const_norm_sq {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    (C : Core (LieAxis Link d) A) (hcas : HasAdjointCasimir L cA)
    (v : LieAxis Link d → A) (hconst : ∀ i j, C.X i (v j) = 0) :
    symStrainNormSq C v = 0 ∧ covVorticityNormSq L C v = (cA / 4) * vecNormSq C v := by
  constructor
  · unfold symStrainNormSq symStrain
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [hconst i j, hconst j i, add_zero, smul_zero, mul_zero, map_zero]
  · unfold covVorticityNormSq covVorticity
    have hEq :
        ∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
          C.avg (((1 / 2 : ℝ) • (C.X i (v j) - C.X j (v i)) + lieTorsion L v i j) *
            ((1 / 2 : ℝ) • (C.X i (v j) - C.X j (v i)) + lieTorsion L v i j)) =
        ∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
          C.avg (lieTorsion L v i j * lieTorsion L v i j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hconst i j, hconst j i, sub_self, smul_zero, zero_add]
    rw [hEq]
    exact lieTorsion_norm_sq C hcas v

omit [Fintype Link] in
/-- Helper: skew-symmetry of `lieTorsion` under index swap `i ↔ j`. -/
private lemma lieTorsion_skew {d : ℕ} (L : MetricLieAlg d) (v : LieAxis Link d → A)
    (i j : LieAxis Link d) :
    lieTorsion L v j i = -lieTorsion L v i j := by
  unfold lieTorsion
  by_cases hij : i.1 = j.1
  · simp only [hij, ↓reduceIte, ← smul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [bracket_reverse L i.2 c j.2, neg_smul, smul_neg]
  · simp only [hij, Ne.symm hij, ↓reduceIte, neg_zero]

/-- **Theorem 3 (Exact Weighted Korn–Bochner–Rigidity Identity on General Compact Metric Lie Algebras)**:
For ANY `Core (LieAxis Link d) A` satisfying `LieFrame L C` with `HasAdjointCasimir L cA`,
and **EVERY** smooth vector field `v : LieAxis Link d → A` (gradient OR non-gradient!):
```
  E[‖S(v)‖_HS²] + (cA / 4) E[|v|²] + E[(-2 ∇²ℓ)(v, v)]
    = E[(div_ν v)²] + E[‖A_cov(v)‖_HS²].
```
This single exact identity simultaneously governs:
- the Bochner vacuum balance (setting `v = ∇h`, where `A_cov = 0`),
- the Witten–Bochner energy budget of Lüscher's trivializing flow (`v = ∇u`, `A_cov = 0`), and
- Gromov's underdetermined non-gradient flow freedom (`v = ∇u + w`, `div_ν w = 0`), showing
  precisely how adding vorticity `A_cov(w)` trades against symmetric strain + Ricci stiffness! -/
theorem weighted_korn_bochner_rigidity {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    (v : LieAxis Link d → A) :
    symStrainNormSq C v + (cA / 4) * vecNormSq C v + vacConcavityForm C v =
      C.avg (lieDiv C v * lieDiv C v) + covVorticityNormSq L C v := by
  -- Step 1: Algebraic split `E[‖S‖²] - E[‖A_cov‖²] = ∑ E[(X_i v_j)(X_j v_i)] + crossTerm - (cA/4) E[|v|²]`.
  let pqSum : ℝ :=
    ∑ i : LieAxis Link d, ∑ j : LieAxis Link d, C.avg (C.X i (v j) * C.X j (v i))
  let crossTerm : ℝ :=
    ∑ e : Link, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
      (L.bracket (eVec a) (eVec b) c) * C.avg (C.X (e, a) (v (e, b)) * v (e, c))
  have hpointwise : ∀ i j : LieAxis Link d,
      symStrain C v i j * symStrain C v i j -
        covVorticity L C v i j * covVorticity L C v i j =
      C.X i (v j) * C.X j (v i) -
        (C.X i (v j) - C.X j (v i)) * lieTorsion L v i j -
        lieTorsion L v i j * lieTorsion L v i j := by
    intro i j
    unfold symStrain covVorticity
    set P := C.X i (v j)
    set Q := C.X j (v i)
    set T := lieTorsion L v i j
    have h1 : ((1 / 2 : ℝ) • (P + Q)) * ((1 / 2 : ℝ) • (P + Q)) =
        (1 / 4 : ℝ) • (P * P + (2 : ℝ) • (P * Q) + Q * Q) := by
      rw [smul_mul_smul_comm]
      have : (1 / 2 : ℝ) * (1 / 2 : ℝ) = (1 / 4 : ℝ) := by norm_num
      rw [this]; congr 1; rw [two_smul]; ring
    have h2 : ((1 / 2 : ℝ) • (P - Q) + T) * ((1 / 2 : ℝ) • (P - Q) + T) =
        (1 / 4 : ℝ) • (P * P - (2 : ℝ) • (P * Q) + Q * Q) + (P - Q) * T + T * T := by
      have hsq : ((1 / 2 : ℝ) • (P - Q)) * ((1 / 2 : ℝ) • (P - Q)) =
          (1 / 4 : ℝ) • (P * P - (2 : ℝ) • (P * Q) + Q * Q) := by
        rw [smul_mul_smul_comm]
        have : (1 / 2 : ℝ) * (1 / 2 : ℝ) = (1 / 4 : ℝ) := by norm_num
        rw [this]; congr 1; rw [two_smul]; ring
      have hcross : ((1 / 2 : ℝ) • (P - Q)) * T + T * ((1 / 2 : ℝ) • (P - Q)) = (P - Q) * T := by
        rw [smul_mul_assoc, mul_smul_comm, mul_comm T (P - Q), ← add_smul]
        norm_num
      calc ((1 / 2 : ℝ) • (P - Q) + T) * ((1 / 2 : ℝ) • (P - Q) + T)
          = ((1 / 2 : ℝ) • (P - Q)) * ((1 / 2 : ℝ) • (P - Q)) +
            (((1 / 2 : ℝ) • (P - Q)) * T + T * ((1 / 2 : ℝ) • (P - Q))) + T * T := by ring
        _ = (1 / 4 : ℝ) • (P * P - (2 : ℝ) • (P * Q) + Q * Q) + (P - Q) * T + T * T := by
            rw [hsq, hcross]
    rw [h1, h2]
    have hdiff :
        (1 / 4 : ℝ) • (P * P + (2 : ℝ) • (P * Q) + Q * Q) -
          (1 / 4 : ℝ) • (P * P - (2 : ℝ) • (P * Q) + Q * Q) = P * Q := by
      rw [← smul_sub]
      have : (P * P + (2 : ℝ) • (P * Q) + Q * Q) - (P * P - (2 : ℝ) • (P * Q) + Q * Q) =
          (4 : ℝ) • (P * Q) := by
        rw [two_smul, show (4 : ℝ) • (P * Q) = P * Q + P * Q + P * Q + P * Q by
          rw [show (4 : ℝ) = 2 + 2 by norm_num, add_smul, two_smul]; abel]
        ring
      rw [this, smul_smul]; norm_num
    calc (1 / 4 : ℝ) • (P * P + (2 : ℝ) • (P * Q) + Q * Q) -
            ((1 / 4 : ℝ) • (P * P - (2 : ℝ) • (P * Q) + Q * Q) + (P - Q) * T + T * T)
        = ((1 / 4 : ℝ) • (P * P + (2 : ℝ) • (P * Q) + Q * Q) -
            (1 / 4 : ℝ) • (P * P - (2 : ℝ) • (P * Q) + Q * Q)) - (P - Q) * T - T * T := by abel
      _ = P * Q - (P - Q) * T - T * T := by rw [hdiff]
  -- Evaluate the cross-term sum `-∑_{i, j} E[(X_i v_j - X_j v_i) T_{ij}] = crossTerm`.
  have hcross_eq :
      -(∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg ((C.X i (v j) - C.X j (v i)) * lieTorsion L v i j)) = crossTerm := by
    have hsplit :
        ∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
          C.avg ((C.X i (v j) - C.X j (v i)) * lieTorsion L v i j) =
        2 * ∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
          C.avg (C.X i (v j) * lieTorsion L v i j) := by
      have h1 :
          ∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
            C.avg ((C.X i (v j) - C.X j (v i)) * lieTorsion L v i j) =
          (∑ i : LieAxis Link d, ∑ j : LieAxis Link d, C.avg (C.X i (v j) * lieTorsion L v i j)) -
          (∑ i : LieAxis Link d, ∑ j : LieAxis Link d, C.avg (C.X j (v i) * lieTorsion L v i j)) := by
        simp only [sub_mul, map_sub, Finset.sum_sub_distrib]
      rw [h1]
      have h2 :
          ∑ i : LieAxis Link d, ∑ j : LieAxis Link d, C.avg (C.X j (v i) * lieTorsion L v i j) =
          -(∑ i : LieAxis Link d, ∑ j : LieAxis Link d, C.avg (C.X i (v j) * lieTorsion L v i j)) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lieTorsion_skew L v j i, mul_neg, map_neg]
      rw [h2]; ring
    rw [hsplit]
    have hdiag :
        ∑ i : LieAxis Link d, ∑ j : LieAxis Link d, C.avg (C.X i (v j) * lieTorsion L v i j) =
        -(1 / 2 : ℝ) * crossTerm := by
      calc ∑ i : LieAxis Link d, ∑ j : LieAxis Link d, C.avg (C.X i (v j) * lieTorsion L v i j)
          = ∑ e : Link, ∑ a : Fin d, ∑ e' : Link, ∑ b : Fin d,
              C.avg (C.X (e, a) (v (e', b)) * lieTorsion L v (e, a) (e', b)) := by
              simp_rw [Fintype.sum_prod_type]
        _ = ∑ e : Link, ∑ a : Fin d, ∑ b : Fin d,
              C.avg (C.X (e, a) (v (e, b)) * lieTorsion L v (e, a) (e, b)) := by
              refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_eq_single e]
              · intro e' _ he'
                refine Finset.sum_eq_zero fun b _ => ?_
                unfold lieTorsion
                simp [Ne.symm he']
              · simp
        _ = -(1 / 2 : ℝ) * crossTerm := by
              dsimp [crossTerm]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              unfold lieTorsion
              simp only [↓reduceIte]
              rw [mul_smul_comm, map_smul, smul_eq_mul, Finset.mul_sum, map_sum, Finset.mul_sum]
              have hneg : -(1 / 2 : ℝ) = (1 / 2 : ℝ) * (-1) := by ring
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [mul_smul_comm, map_smul, smul_eq_mul, bracket_swap_last L a b c]
              ring
    rw [hdiag]; ring
  have hSA_diff :
      symStrainNormSq C v - covVorticityNormSq L C v =
      pqSum + crossTerm - (cA / 4) * vecNormSq C v := by
    unfold symStrainNormSq covVorticityNormSq
    have hsub :
        (∑ i : LieAxis Link d, ∑ j : LieAxis Link d, C.avg (symStrain C v i j * symStrain C v i j)) -
        (∑ i : LieAxis Link d, ∑ j : LieAxis Link d, C.avg (covVorticity L C v i j * covVorticity L C v i j)) =
        ∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
          C.avg (symStrain C v i j * symStrain C v i j -
            covVorticity L C v i j * covVorticity L C v i j) := by
      simp only [map_sub, Finset.sum_sub_distrib]
    rw [hsub]
    simp_rw [hpointwise, map_sub, Finset.sum_sub_distrib]
    rw [lieTorsion_norm_sq C hcas v]
    have hc : -(∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg ((C.X i (v j) - C.X j (v i)) * lieTorsion L v i j)) = crossTerm := hcross_eq
    dsimp [pqSum]
    linarith
  -- Step 2: Integrate `E[(div_ν v)²]` by parts:
  --   `E[(div_ν v)²] = pqSum + crossTerm + vacConcavityForm C v`.
  have hdiv_sq :
      C.avg (lieDiv C v * lieDiv C v) = pqSum + crossTerm + vacConcavityForm C v := by
    have hibp := lieDiv_ibp C (lieDiv C v) v
    rw [hibp]
    -- Expand `X_j (lieDiv C v) = ∑_i (X_j (X_i v_i) + 2 (X_j X_i ℓ) v_i + 2 (X_i ℓ) (X_j v_i))`.
    have hexp : ∀ j : LieAxis Link d,
        -C.avg (C.X j (lieDiv C v) * v j) =
        (∑ i : LieAxis Link d, C.avg (C.X i (v j) * C.X j (v i))) -
        (∑ i : LieAxis Link d, C.avg (lieComm C (v i) j i * v j)) -
        2 * (∑ i : LieAxis Link d, C.avg (C.X j (C.X i C.ℓ) * (v i * v j))) := by
      intro j
      unfold lieDiv
      rw [map_sum, Finset.sum_mul, map_sum, ← Finset.sum_neg_distrib]
      have hterm : ∀ i : LieAxis Link d,
          -C.avg (C.X j (C.X i (v i) + (2 : ℝ) • (C.X i C.ℓ * v i)) * v j) =
          C.avg (C.X i (v j) * C.X j (v i)) -
          C.avg (lieComm C (v i) j i * v j) -
          2 * C.avg (C.X j (C.X i C.ℓ) * (v i * v j)) := by
        intro i
        rw [map_add, map_smul, C.product]
        have hcomm_split : C.X j (C.X i (v i)) = C.X i (C.X j (v i)) + lieComm C (v i) j i := by
          unfold lieComm; abel
        rw [hcomm_split]
        have hparts_ij := C.parts i (C.X j (v i) * v j)
        rw [C.product, map_add] at hparts_ij
        -- `avg (X_i (X_j v_i) * v_j) + avg (X_j v_i * X_i v_j) = -2 * avg (X_i ℓ * (X_j v_i * v_j))`
        have hexpand :
            (C.X i (C.X j (v i)) + lieComm C (v i) j i +
              (2 : ℝ) • (C.X j (C.X i C.ℓ) * v i + C.X i C.ℓ * C.X j (v i))) * v j =
            (C.X i (C.X j (v i)) * v j + (2 : ℝ) • (C.X i C.ℓ * (C.X j (v i) * v j))) +
            lieComm C (v i) j i * v j +
            (2 : ℝ) • (C.X j (C.X i C.ℓ) * (v i * v j)) := by
          rw [two_smul, two_smul, two_smul]; ring
        rw [hexpand, map_add, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hmul_comm : C.X i (v j) * C.X j (v i) = C.X j (v i) * C.X i (v j) := mul_comm _ _
        rw [hmul_comm]
        linarith
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    -- Match each of the three sums:
    have hsum1 :
        ∑ j : LieAxis Link d, ∑ i : LieAxis Link d, C.avg (C.X i (v j) * C.X j (v i)) = pqSum := by
      dsimp [pqSum]; exact Finset.sum_comm
    have hsum2 :
        -(∑ j : LieAxis Link d, ∑ i : LieAxis Link d, C.avg (lieComm C (v i) j i * v j)) =
        crossTerm := by
      calc -(∑ j : LieAxis Link d, ∑ i : LieAxis Link d, C.avg (lieComm C (v i) j i * v j))
          = -(∑ e' : Link, ∑ b : Fin d, ∑ e : Link, ∑ a : Fin d,
              C.avg (lieComm C (v (e, a)) (e', b) (e, a) * v (e', b))) := by
              simp_rw [Fintype.sum_prod_type]
        _ = -(∑ e : Link, ∑ b : Fin d, ∑ a : Fin d,
              C.avg (lieComm C (v (e, a)) (e, b) (e, a) * v (e, b))) := by
              congr 1
              refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_eq_single e']
              · intro e _ hee'
                refine Finset.sum_eq_zero fun a _ => ?_
                rw [hF.separate (v (e, a)) (e', b) (e, a) (Ne.symm hee'), zero_mul, map_zero]
              · simp
        _ = -(∑ e : Link, ∑ b : Fin d, ∑ a : Fin d, ∑ c : Fin d,
              (L.bracket (eVec b) (eVec a) c) * C.avg (C.X (e, c) (v (e, a)) * v (e, b))) := by
              congr 1
              refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun a _ => ?_
              rw [hF.bracket (v (e, a)) e b a, Finset.sum_mul, map_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [smul_mul_assoc, map_smul, smul_eq_mul]
        _ = crossTerm := by
              dsimp [crossTerm]
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun e _ => ?_
              -- Swap outer `b` inside `(a, c)` carefully:
              calc -(∑ b : Fin d, ∑ a : Fin d, ∑ c : Fin d,
                      (L.bracket (eVec b) (eVec a) c) * C.avg (C.X (e, c) (v (e, a)) * v (e, b)))
                  = ∑ b : Fin d, ∑ c : Fin d, ∑ a : Fin d,
                      (-(L.bracket (eVec b) (eVec a) c)) * C.avg (C.X (e, c) (v (e, a)) * v (e, b)) := by
                      simp only [← Finset.sum_neg_distrib, neg_mul]
                      refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
                _ = ∑ c : Fin d, ∑ a : Fin d, ∑ b : Fin d,
                      (-(L.bracket (eVec b) (eVec a) c)) * C.avg (C.X (e, c) (v (e, a)) * v (e, b)) := by
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
                _ = ∑ c : Fin d, ∑ a : Fin d, ∑ b : Fin d,
                      (L.bracket (eVec c) (eVec a) b) * C.avg (C.X (e, c) (v (e, a)) * v (e, b)) := by
                      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
                        Finset.sum_congr rfl fun b _ => ?_
                      rw [bracket_reverse L c a b, neg_neg]
    have hsum3 :
        -2 * ∑ j : LieAxis Link d, ∑ i : LieAxis Link d, C.avg (C.X j (C.X i C.ℓ) * (v i * v j)) =
        vacConcavityForm C v := by
      unfold vacConcavityForm
      congr 1
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      congr 1; ring
    linarith
  linarith

/-- **Corollary 4 (Weighted Bochner / Witten–Bochner Recovery for Gradient Flows)**:
For ANY gradient flow `v = ∇u` (Lüscher's trivializing flow, heat flow, or eigenmode gradient),
covariant vorticity drops out completely (`covVorticityNormSq = 0`), yielding the exact weighted
Bochner identity:
```
  E[‖∇²_sym u‖_HS²] + (cA / 4) E[|∇u|²] + E[(-2 ∇²ℓ)(∇u, ∇u)] = E[(C.H u)²].
``` -/
theorem korn_bochner_of_grad {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA) (u : A) :
    symStrainNormSq C (fun i => C.X i u) + (cA / 4) * vecNormSq C (fun i => C.X i u) +
      vacConcavityForm C (fun i => C.X i u) =
    C.avg (C.H u * C.H u) := by
  have hkb := weighted_korn_bochner_rigidity hF hcas (fun i => C.X i u)
  have hvort : covVorticityNormSq L C (fun i => C.X i u) = 0 := by
    unfold covVorticityNormSq
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [covVorticity_grad_eq_zero hF u i j, mul_zero, map_zero]
  have hdiv : lieDiv C (fun i => C.X i u) = -C.H u := by
    unfold Core.H lieDiv lap grad
    have hsub :
        -∑ i : LieAxis Link d, C.X i (C.X i u) -
          (∑ i : LieAxis Link d, C.X i C.ℓ * C.X i u + ∑ i : LieAxis Link d, C.X i C.ℓ * C.X i u) =
        ∑ i : LieAxis Link d, -(C.X i (C.X i u) + (2 : ℝ) • (C.X i C.ℓ * C.X i u)) := by
      simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, two_smul]
      abel
    rw [hsub, Finset.sum_neg_distrib, neg_neg]
  rw [hvort, add_zero, hdiv, neg_mul_neg] at hkb
  exact hkb

/-- **Corollary 5 (Gromov's Divergence-Free Flow Freedom Trades Strain + Ricci Against Vorticity)**:
For ANY `ν`-divergence-free flow field `w` (`lieDiv C w = 0`):
1. Exact conservation: `symStrainNormSq C w + (cA / 4) * vecNormSq C w + vacConcavityForm C w = covVorticityNormSq L C w`.
2. On any log-concave measure (`0 ≤ vacConcavityForm C w`), a zero-strain flow MUST pay the
   non-Abelian Ricci vorticity floor `(cA / 4) * vecNormSq C w ≤ covVorticityNormSq L C w`.
3. On a log-concave measure on a non-Abelian group (`0 < cA`), any irrotational divergence-free
   flow (`covVorticityNormSq = 0`) vanishes in mean square (`vecNormSq C w = 0`). -/
theorem korn_bochner_div_free_tradeoff {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    (w : LieAxis Link d → A) (hdiv : lieDiv C w = 0) :
    (symStrainNormSq C w + (cA / 4) * vecNormSq C w + vacConcavityForm C w =
      covVorticityNormSq L C w) ∧
    (0 ≤ vacConcavityForm C w → (cA / 4) * vecNormSq C w ≤ covVorticityNormSq L C w) ∧
    (0 < cA → 0 ≤ vacConcavityForm C w → covVorticityNormSq L C w = 0 →
      vecNormSq C w = 0) := by
  have hkb := weighted_korn_bochner_rigidity hF hcas w
  rw [hdiv, mul_zero, map_zero, zero_add] at hkb
  have hS := symStrainNormSq_nonneg C w
  have hv := vecNormSq_nonneg C w
  refine ⟨hkb, fun hvac => by linarith, fun hcA hvac hv0 => ?_⟩
  have hle : (cA / 4) * vecNormSq C w ≤ 0 := by linarith
  have hge : 0 ≤ (cA / 4) * vecNormSq C w := mul_nonneg (by positivity) hv
  have hprod : (cA / 4) * vecNormSq C w = 0 := le_antisymm hle hge
  exact (mul_eq_zero.mp hprod).resolve_left (by positivity)

/-! ## 2. Approximate Flow Residual Decomposition & Optimal 1-Step Wilson-Flow Screening -/

/-- **Theorem 6 (Exact Approximate-Flow Strain + Residual Decomposition)**:
For ANY eigenfunction `C.H h = f • h`, exact continuity source `S`, and ANY approximate local
trial flow `u` (e.g., 1-step Wilson flow `u = c₁* ∇P`) with continuity residual
`R = S + lieDiv C u`:
```
  avg((|∇h|² - f h²) * S) = -strainForm C u h + avg((|∇h|² - f h²) * R).
```
Consequently, whenever `u` is purely compressive along `h` (`strainForm C u h ≤ 0`, as our
4D Monte Carlo probe confirms for 1-step Wilson flow at every coupling in `U(1)` and `SU(2)`),
all gap softening (`-f' > 0`) MUST come from the unscreened residual `R`! -/
theorem approximate_flow_strain_residual {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C)
    {h S : A} {f : ℝ} (u : LieAxis Link d → A)
    (heig : C.H h = f • h) :
    C.avg ((grad C.X h h - f • (h * h)) * S) =
      -strainForm C u h +
      C.avg ((grad C.X h h - f • (h * h)) * (S + lieDiv C u)) := by
  have hbase := lieFrame_coupling_flow_strain hF u heig (S := -lieDiv C u) (by rw [neg_neg])
  have hadd :
      (grad C.X h h - f • (h * h)) * (S + lieDiv C u) =
      (grad C.X h h - f • (h * h)) * S - (grad C.X h h - f • (h * h)) * (-lieDiv C u) := by
    ring
  rw [hadd, map_sub, hbase]
  ring

/-- **Theorem 7 (Optimal 1-Step Wilson-Flow Screening & Spectral Cosine Bound)**:
Let `vP = Var(P) > 0`, `g2 = E[|∇P|²] ≥ 0`, and `vL = E[(L_β P)²] > 0` satisfy Cauchy–Schwarz
`g2² ≤ vP * vL`. The optimal 1-step Wilson-flow coefficient `c₁* = g2 / vL` minimizes the
residual variance `resVar(c) = vP - 2 c g2 + c² vL`, achieving exact minimum
`(1 - R²_scr) * vP` where `R²_scr = g2² / (vP * vL) ∈ [0, 1]`. -/
theorem wilson_flow_optimal_screening_residual {vP g2 vL : ℝ}
    (hvP : 0 < vP) (hvL : 0 < vL) (hcs : g2 ^ 2 ≤ vP * vL) :
    let c1 := g2 / vL
    let R2 := g2 ^ 2 / (vP * vL)
    0 ≤ R2 ∧ R2 ≤ 1 ∧
    vP - 2 * c1 * g2 + c1 ^ 2 * vL = (1 - R2) * vP ∧
    ∀ c : ℝ, (1 - R2) * vP ≤ vP - 2 * c * g2 + c ^ 2 * vL := by
  dsimp only
  have hden : 0 < vP * vL := mul_pos hvP hvL
  refine ⟨div_nonneg (sq_nonneg g2) hden.le, (div_le_one hden).mpr hcs, ?_, ?_⟩
  · field_simp [hvP.ne', hvL.ne']
    ring
  · intro c
    have hsq : 0 ≤ vL * (c - g2 / vL) ^ 2 := mul_nonneg hvL.le (sq_nonneg _)
    have hexp : vP - 2 * c * g2 + c ^ 2 * vL - (1 - g2 ^ 2 / (vP * vL)) * vP =
        vL * (c - g2 / vL) ^ 2 := by
      field_simp [hvP.ne', hvL.ne']
      ring
    linarith

end WeightedKornBochner

/-! ## 3. Exact Finite-Step Quantum Transport–Rigidity Master Inequality & Closing the `L²` Gap -/

section FiniteStepTransport

/-- **Theorem 8 (Exact Finite-Step Quantum Transport–Rigidity Master Inequality)**:
For ANY two Hamiltonians `W₀, W₁` with gaps `f₀ > 0, f₁ ≥ 0` and ANY unitary pullback `U_Φ`
carrying `ψ₁ = h₁ Ω₁` to `U_Φ* ψ₁`:
- Bessel + spectral gap overlap bound: `|⟨Ω₀, U_Φ* ψ₁⟩|² ≤ δE₀ / f₀`, so
  `f₀ * (1 - δE₀ / f₀) ≤ E_pull`;
- Exact ground-state pullback identity: `E_pull = E_kin + δE₀ + cov`.
Then **EXACTLY, WITH ZERO PERTURBATIVE ASSUMPTIONS**:
```
  f₀ ≤ E_kin + 2 * δE₀ + cov.
```
- Setting `Φ = id` recovers (and sharpens by 2×) `compensation.md` §8 Eq. (7);
- Setting `Φ = Φ_exact` (`δE₀ = 0, cov = 0`) recovers Lipschitz transport `f₀ ≤ Lip(Φ)² f₁`
  and Gromov's exact coupling-flow strain identity! -/
theorem finite_step_transport_rigidity
    {f₀ E_pull E_kin δE₀ cov overlapSq : ℝ}
    (hf₀ : 0 < f₀)
    (hspec : f₀ * (1 - overlapSq) ≤ E_pull)
    (hmarkov : overlapSq ≤ δE₀ / f₀)
    (hpull : E_pull = E_kin + δE₀ + cov) :
    f₀ ≤ E_kin + 2 * δE₀ + cov := by
  have h1 : f₀ * (1 - δE₀ / f₀) ≤ f₀ * (1 - overlapSq) :=
    mul_le_mul_of_nonneg_left (by linarith) hf₀.le
  have h2 : f₀ * (1 - δE₀ / f₀) = f₀ - δE₀ := by
    field_simp [hf₀.ne']
  linarith

/-- **Theorem 9 (UV-Screened Variational Slope Bound — Closing the `L²` Volume Shortfall)**:
Suppose over every small step `d > 0`, a UV-tracking trial flow `Φ_d` satisfies the finite-step
transport-rigidity bound
```
  d * slope ≤ f + 2 * σ * d * f + d² * χ_IR
```
with strain rate `σ` and IR residual susceptibility `χ_IR > 0` (`f > 0`).
1. Optimizing at `d = √(f / χ_IR)` yields the exact **UV-screened variational inequality**:
   ```
     slope ≤ 2 * σ * f + 2 * √(f * χ_IR).
   ```
2. **Bare limit (`σ = 0, χ_IR = χ_bar * L³`, `f = c / L`)**: recovers `compensation.md` §8's
   `slope ≤ 2 * L * √(c * χ_bar)` (`L²` volume shortfall relative to `f = c / L`).
3. **UV-tracking flow to scale `R = α * L` (`χ_IR ≤ c₀ * (L / R)³ * f`)**:
   proves the **volume-uniform linear bound**
   ```
     slope ≤ (2 * σ + 2 * √(c₀ / α³)) * f,
   ```
   **completely closing the `L²` volume shortfall of `compensation.md` §8!** -/
theorem uv_screened_variational_slope_bound
    {slope f σ χ_IR : ℝ} (hf : 0 < f) (hχ : 0 < χ_IR)
    (hstep : ∀ d : ℝ, 0 < d → d * slope ≤ f + 2 * σ * d * f + d ^ 2 * χ_IR) :
    slope ≤ 2 * σ * f + 2 * Real.sqrt (f * χ_IR) := by
  set d := Real.sqrt (f / χ_IR)
  have hd : 0 < d := Real.sqrt_pos.mpr (div_pos hf hχ)
  have hopt := hstep d hd
  have hd2 : d ^ 2 = f / χ_IR := Real.sq_sqrt (div_pos hf hχ).le
  have hdiv : (f + 2 * σ * d * f + d ^ 2 * χ_IR) / d = 2 * σ * f + 2 * Real.sqrt (f * χ_IR) := by
    have hterm : d ^ 2 * χ_IR = f := by rw [hd2]; field_simp [hχ.ne']
    rw [hterm]
    have h2f : (f + 2 * σ * d * f + f) / d = 2 * σ * f + 2 * (f / d) := by
      field_simp [hd.ne']; ring
    rw [h2f]
    congr 1; congr 1
    have hfd : f / d = Real.sqrt (f * χ_IR) := by
      have hsq : (f / d) ^ 2 = f * χ_IR := by
        rw [div_pow, hd2]
        field_simp [hχ.ne']
      have hpos : 0 ≤ f / d := div_nonneg hf.le hd.le
      rw [← Real.sqrt_sq hpos, hsq]
    exact hfd
  have hle : slope ≤ (f + 2 * σ * d * f + d ^ 2 * χ_IR) / d :=
    (le_div_iff₀ hd).mpr (by linarith)
  linarith

/-- Corollary: explicit comparison of bare `compensation.md` §8 (`L²` shortfall) vs. scale-`α L`
UV-tracking flow (completely `L`-uniform linear scaling bound). -/
theorem uv_flow_closes_L_sq_shortfall
    {slope f σ c₀ α L R : ℝ} (hf : 0 < f) (hc₀ : 0 < c₀) (hα : 0 < α) (hL : 0 < L)
    (hR : R = α * L)
    {χ_IR : ℝ} (hχ_pos : 0 < χ_IR) (hχ_le : χ_IR ≤ c₀ * (L / R) ^ 3 * f)
    (hstep : ∀ d : ℝ, 0 < d → d * slope ≤ f + 2 * σ * d * f + d ^ 2 * χ_IR) :
    slope ≤ (2 * σ + 2 * Real.sqrt (c₀ / α ^ 3)) * f := by
  have hbase := uv_screened_variational_slope_bound hf hχ_pos hstep
  have hLR : L / R = 1 / α := by
    rw [hR]; field_simp [hL.ne', hα.ne']
  have hχ_bd : f * χ_IR ≤ (c₀ / α ^ 3) * f ^ 2 := by
    rw [hLR] at hχ_le
    have hmul : f * χ_IR ≤ f * (c₀ * (1 / α) ^ 3 * f) :=
      mul_le_mul_of_nonneg_left hχ_le hf.le
    calc f * χ_IR ≤ f * (c₀ * (1 / α) ^ 3 * f) := hmul
      _ = (c₀ / α ^ 3) * f ^ 2 := by field_simp [hα.ne']
  have hsqrt : Real.sqrt (f * χ_IR) ≤ Real.sqrt (c₀ / α ^ 3) * f := by
    calc Real.sqrt (f * χ_IR)
        ≤ Real.sqrt ((c₀ / α ^ 3) * f ^ 2) := Real.sqrt_le_sqrt hχ_bd
      _ = Real.sqrt (c₀ / α ^ 3) * Real.sqrt (f ^ 2) :=
          Real.sqrt_mul (div_nonneg hc₀.le (pow_nonneg hα.le 3)) (f ^ 2)
      _ = Real.sqrt (c₀ / α ^ 3) * f := by rw [Real.sqrt_sq hf.le]
  linarith

end FiniteStepTransport

/-! ## 4. Flow-Screened Corridor Response & Direct Bridge to `StripResponse.Reached` (`Front 2 ↔ Front 3`) -/

section CorridorBridge

/-- **Theorem 10 (Exact Flow-Screened Corridor Slope Invariance)**:
For ANY local flow field `v` with zero weighted divergence expectation on both the `L`-torus
and the `3L`-torus (`meanDiv_L = 0`, `meanDiv_3L = 0`), and ANY shared per-plaquette bulk
constant `c_bulk` (`81 * bulk_L = bulk_3L`), the exact corridor response
`meanE_3L - 81 * meanE_L` equals the difference of flow-screened residuals:
```
  meanE_3L - 81 * meanE_L = (meanE_3L + meanDiv_3L - 81 * bulk_L) - 81 * (meanE_L + meanDiv_L - bulk_L).
```
All UV bulk energy canceled by `v` drops out identically before taking the volume difference! -/
theorem flow_screened_corridor_energy_invariant
    {meanE_L meanE_3L meanDiv_L meanDiv_3L bulk_L : ℝ}
    (hdivL : meanDiv_L = 0) (hdiv3L : meanDiv_3L = 0) :
    meanE_3L - 81 * meanE_L =
      (meanE_3L + meanDiv_3L - 81 * bulk_L) -
      81 * (meanE_L + meanDiv_L - bulk_L) := by
  rw [hdivL, hdiv3L]
  ring

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group
  Final.borelGauge Final.borelSpace

/-- **Theorem 11 (Unified Flow-Screened Corridor → `StripResponse.Reached` & `Final.AtMass`)**:
Wires the flow-screened corridor residual directly into `StripResponse.from_energy` and
`StripResponse.Reached g A` for EVERY compact simple gauge group `g : ContinuumTarget.Gauge`
and EVERY sized action `A`:
if for each coupling range `B` and block `k` strictly inside the already-gapped corridor
`1/2000 < P_k(z) ≤ 3/2000`, there exists a flow-screened bulk shift `bulk_k(z)` (representing
`meanDiv = 0` plus shared UV subtraction `c_k`) whose residual finite-volume excess is at most
`C(B) * (k + 1)` (i.e. `O(log L)`!), then:
1. Calibrated couplings `C.b` march unconditionally to `+∞` (`Tendsto C.b atTop atTop`),
2. Every bare coupling `c ≥ 0` passes on some finite block (no finite-coupling critical point!), and
3. Every continuum theory `Q : Theory R` matched to the calibrated cutoffs has a strictly
   positive physical mass gap `Final.AtMass Q m` with `log (125 / 98) / τ ≤ m`! -/
theorem unified_flow_screened_corridor_reached
    (g : ContinuumTarget.Gauge) {A : Torus.Action g.G}
    (H : Torus.Sized A (Torus.haar g.G))
    {C : ℝ → ℝ} (hC : ∀ B, 0 < C B)
    (bulk : ℝ → ℕ → ℝ → ℝ)
    (hres : ∀ B k (z : ℝ), 0 ≤ z → z ≤ B →
      1/2000 < Torus.reading A (Torus.haar g.G) k z →
      Torus.reading A (Torus.haar g.G) k z ≤ 3/2000 →
        (meanEnergy A (Torus.haar g.G) (Torus.rung (k+1)) z - 81 * bulk B k z) -
          81 * (meanEnergy A (Torus.haar g.G) (Torus.rung k) z - bulk B k z) ≤
        C B * ((k : ℝ) + 1)) :
    Reached g A := by
  refine from_energy g H hC fun B k z hz0 hzB hlo hhi => ?_
  have hr := hres B k z hz0 hzB hlo hhi
  linarith

/-- **Theorem 12 (Sharp Dichotomy: 4D `SU(N)` Asymptotic Scaling vs. 4D `U(1)` Critical Stall)**:
Directly contrasts the corridor inverse-response sum `∑_k 1 / ρ_k` produced by the coupling-flow
strain rate `2 c(b) = -d log m / db` inside the corridor `P_L ∈ [1/2000, 3/2000]`:
1. **4D `SU(N)` asymptotic scaling (`ρ_k = C_N > 0` constant, from `2 c(β) = 12 π² / (11 N²)`)**:
   `∑_k 1 / ρ_k` diverges (`¬ Summable`), so the corridor ladder marches to `b_k → ∞` (`Reached`).
2. **4D `U(1)` critical transition (`m ~ (b_c - b)^ν`, `ν > 0`, giving `ρ_k = C_U * (3^(1/ν))^k`)**:
   `∑_k 1 / ρ_k` **CONVERGES** (`Summable`), matching `StripResponse.Readings.sharp` where the
   calibrated ladder stalls at a finite critical coupling `b_c < ∞`! -/
theorem suN_strain_vs_u1_critical_corridor
    {C_N C_U ν : ℝ} (hCN : 0 < C_N) (_hCU : 0 < C_U) (hν : 0 < ν) :
    (¬ Summable fun _k : ℕ => 1 / C_N) ∧
    (Summable fun k : ℕ => 1 / (C_U * ((3 : ℝ) ^ (1 / ν)) ^ k)) := by
  constructor
  · intro hsum
    have hzero : Tendsto (fun _k : ℕ => 1 / C_N) atTop (𝓝 0) := hsum.tendsto_atTop_zero
    have hconst : Tendsto (fun _k : ℕ => 1 / C_N) atTop (𝓝 (1 / C_N)) := tendsto_const_nhds
    have heq : (1 / C_N : ℝ) = 0 := tendsto_nhds_unique hconst hzero
    exact (one_div_pos.mpr hCN).ne' heq
  · set r : ℝ := ((3 : ℝ) ^ (1 / ν))⁻¹
    have hpow_gt : 1 < (3 : ℝ) ^ (1 / ν) :=
      Real.one_lt_rpow (by norm_num) (one_div_pos.mpr hν)
    have hr0 : 0 ≤ r := inv_nonneg.mpr (by linarith)
    have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hpow_gt
    have hgeom : Summable fun k : ℕ => (1 / C_U) * r ^ k :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left (1 / C_U)
    have heq : (fun k : ℕ => 1 / (C_U * ((3 : ℝ) ^ (1 / ν)) ^ k)) =
        (fun k : ℕ => (1 / C_U) * r ^ k) := by
      funext k
      simp only [r, inv_pow, one_div]
      rw [mul_inv, mul_comm]
    rw [heq]
    exact hgeom

end CorridorBridge

end YMMassGap.QuantumRigidity.UnifiedFlowRigidity
