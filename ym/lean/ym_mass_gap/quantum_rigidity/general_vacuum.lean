module

public import ym_mass_gap.quantum_rigidity.su_n_algebra
public import ym_mass_gap.vacuum.magnetic
public import ym_mass_gap.vacuum.spacing
public import ym_mass_gap.response.bridge
public import ym_mass_gap.bending.gauss_cost
public import ym_mass_gap.final

/-!
# General-Group Non-Abelian Vacuum Rigidity–Flexibility Balance, Gauss-Law Bending, and 4D Rosetta Bridge

Generalizes the vacuum Bakry–Émery–Bochner balance, Gauss-law two-layer bending floor,
prediction-flexibility test, spacing obstruction, Wilson virial bound, and 4D continuum–lattice
stress bridge from `SU(2)` (`cA = 2`, Ricci factor `1/2`, Gauss floor `8/9`) to **every**
compact simple metric Lie algebra `(d, L)` with `HasAdjointCasimir L cA` (explicitly covering
`SU(2)`, `SU(3)`, `SU(4)`, and all `SU(N)` for `N ≥ 2`), while formally proving the sharp
contrast with Abelian `U(1)` (`cA = 0`).

## Main Proved Theorems
1. **Universal Non-Abelian Lie-Frame Bochner Balance (`LieFrame.casimir`, `LieFrame.ordered`,
   `LieFrame.balance`)**:
   For any `L : MetricLieAlg d` with `HasAdjointCasimir L cA` acting on links `Link`:
   - `∑ i j, [X_i, X_j](f)² = cA • |∇f|²`,
   - `⟨(H f)²⟩ = bending(f) + (cA / 4) ⟨|∇f|²⟩ - 2 ∑_i mixed(f, i)`.
   Specializes to `1/2` (`SU(2)`), `3/4` (`SU(3)`), `1` (`SU(4)`), `N/4` (`SU(N)`), and `0` (`U(1)`).
2. **General-`G` 4D Gauss-Law Two-Layer Bending & Forced-Skew Cancellation
   (`general_gauss_incidence`, `general_gauss_total`, `gauss_forced_skew_cancellation`)**:
   - `∑_{e ≠ d} ‖H_{ed}‖² ≥ (7 cA / 36) Q + (7 / 15) D₀`,
   - Total geometric floor: `net ≥ (4 cA / 9) κ M + (22 / 15) κ² D₀ + V`
     (`8/9` for `SU(2)`, `4/3` for `SU(3)`, `16/9` for `SU(4)`, `4N/9` for `SU(N)`, `0` for `U(1)`),
   - Exact forced-skew cancellation: `∑_{i,j} ⟨h_i, (J_i - J_j) h_j⟩ = 0` for any gauge-invariant
     gradient `∑_i h_i = 0`.
3. **General-`cA` Vacuum Experiment, Refinement Cancellation, Spacing Penalty & 4D Rosetta Bridge**:
   - `GeneralSplit.compensation` & `GeneralSplit.vacuum_negative`: for `cA > 0` and `κ_n → ∞`,
     `(B_n + V_n)/κ_n → -(cA / 4) M(t)` and eventually `V_n < -(cA / 8) κ_n M_n`,
   - `GeneralSplit.rosetta_bridge`:
     `lim_n [B_n + V_n + ((cA/4) κ_n - 11/t) M_n + 24/t²] = (5 X / 3 + Y) / (t² D) → Γ²`,
   - `GeneralFamily.from_prediction`: `GeneralPredictionTest` yields `Final.AtMass Q m` with `δ ≤ m`,
   - `GeneralFamily.spacing_penalty`: `δ + α Γ_y² / 6 ≤ Γ_y` whenever `α ≤ liminf ((cA/2) κ_n h_n²)`.
4. **All-`SU(N)` Spatial-Lattice Wilson Virial Bound (`suN_virial_bound`)**:
   `linkHessSq + linkGradSq / 2 ≤ ((N² - 1) / N) b` and `linkGradSq ≤ (2 (N² - 1) / N) b`
   (recovering `(3/2) b` for `SU(2)`, `(8/3) b` for `SU(3)`, `(15/4) b` for `SU(4)`).
5. **Abelian `U(1)` Gaussian Vacuum Contrast (`u1_gaussian_massless_contrast`)**:
   At `cA = 0`, zero Ricci curvature and zero Gauss floor allow gapless modes `M_k = k ↓ 0` with
   `B = 0`, `R = 0`, `V_k = k² ≥ 0` (nonnegative vacuum Hessian, no diverging cancellation).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators RealInnerProductSpace
open Set Real Filter Topology MeasureTheory
open Gromov.Physics Gromov.Physics.YangMills
open Gromov.Quantum.Transfer
open YMMassGap.ContinuumTarget YMMassGap.Bending YMMassGap.Response YMMassGap.Vacuum
open YMMassGap.Vacuum.Magnetic

namespace YMMassGap.QuantumRigidity

/-! ### 1. General-Group Lie-Frame Bakry–Émery–Bochner Vacuum Balance -/

section LieFrameBalance

variable {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]

/-- Link-color index `Link × Fin d` for a `d`-dimensional metric Lie algebra `L`. -/
abbrev LieAxis (Link : Type) (d : ℕ) := Link × Fin d

/-- Commutator `[X_i, X_j](f)` of two left-invariant link derivations in `Core`. -/
def lieComm {d : ℕ} (C : Core (LieAxis Link d) A) (f : A) (i j : LieAxis Link d) : A :=
  C.X i (C.X j f) - C.X j (C.X i f)

/-- A left-invariant link frame on `Link × Fin d` realizing a metric Lie algebra `L : MetricLieAlg d`:
derivations on distinct links commute, and on the same link they satisfy
`[X_{(e, a)}, X_{(e, b)}] = ∑_c f_{abc} X_{(e, c)}` with `f_{abc} = (L.bracket (eVec a) (eVec b)) c`. -/
structure LieFrame {d : ℕ} (L : MetricLieAlg d) (C : Core (LieAxis Link d) A) : Prop where
  separate : ∀ f i j, i.1 ≠ j.1 → lieComm C f i j = 0
  bracket : ∀ f e (a b : Fin d),
    lieComm C f (e, a) (e, b) =
      ∑ c : Fin d, (L.bracket (eVec a) (eVec b) c) • C.X (e, c) f

/-- Symmetric bending energy `(1/4) ∑_{i, j} avg((X_i X_j f + X_j X_i f)²)` for general `d`. -/
def lieBending {d : ℕ} (C : Core (LieAxis Link d) A) (f : A) : ℝ :=
  (∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
    C.avg ((C.X i (C.X j f) + C.X j (C.X i f)) *
           (C.X i (C.X j f) + C.X j (C.X i f)))) / 4

theorem lieBending_nonneg {d : ℕ} (C : Core (LieAxis Link d) A) (f : A) :
    0 ≤ lieBending C f :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => C.pos _) (by norm_num)

/-- Total antisymmetry of structure constants `f_{abc} = ⟨[e_a, e_b], e_c⟩` in any `MetricLieAlg`:
`∑_{a, b} f_{abc} f_{abc'} = cA δ_{c c'}` when `HasAdjointCasimir L cA`. -/
lemma structure_const_casimir_sum {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    (hcas : HasAdjointCasimir L cA) (c c' : Fin d) :
    ∑ a : Fin d, ∑ b : Fin d,
      L.bracket (eVec a) (eVec b) c * L.bracket (eVec a) (eVec b) c' =
    if c = c' then cA else 0 := by
  have hanti : ∀ a b r : Fin d,
      L.bracket (eVec a) (eVec b) r = -L.bracket (eVec a) (eVec r) b := by
    intro a b r
    have had := L.ad_invariant (eVec a) (eVec b) (eVec r)
    have h1 : euclInner (L.bracket (eVec a) (eVec b)) (eVec r) = L.bracket (eVec a) (eVec b) r := by
      unfold euclInner eVec
      rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · simp
    have h2 : euclInner (eVec b) (L.bracket (eVec a) (eVec r)) = L.bracket (eVec a) (eVec r) b := by
      unfold euclInner eVec
      rw [Finset.sum_eq_single b]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · simp
    rw [h1, h2] at had
    linarith
  have hcas_cc' := congrFun (congrFun hcas c) c'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul] at hcas_cc'
  have heq : ∑ a : Fin d, ∑ b : Fin d,
      L.bracket (eVec a) (eVec b) c * L.bracket (eVec a) (eVec b) c' =
      ∑ a : Fin d, ∑ b : Fin d,
        L.adMat (eVec a) b c * L.adMat (eVec a) b c' := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hanti a b c, hanti a b c']
    change (-L.adMat (eVec a) b c) * (-L.adMat (eVec a) b c') = _
    ring
  rw [heq, hcas_cc']
  split_ifs <;> ring

/-- **Universal Non-Abelian Casimir Commutator Sum**:
for any `L : MetricLieAlg d` with `HasAdjointCasimir L cA`,
`∑_{i, j} [X_i, X_j](f)² = cA • |∇f|²`. -/
theorem LieFrame.casimir {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (frame : LieFrame L C) (hcas : HasAdjointCasimir L cA) (f : A) :
    ∑ i : LieAxis Link d, ∑ j : LieAxis Link d, lieComm C f i j ^ 2 =
      cA • grad C.X f f := by
  classical
  unfold grad
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hstep (a : Fin d) :
      ∑ j : LieAxis Link d, lieComm C f (e, a) j ^ 2 =
        ∑ b : Fin d, lieComm C f (e, a) (e, b) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_single e ?_ (by simp)
    intro k _ hk
    exact Finset.sum_eq_zero fun b _ => by
      rw [frame.separate f (e, a) (k, b) (Ne.symm hk), zero_pow (by decide : 2 ≠ 0)]
  simp_rw [hstep, frame.bracket]
  have hexp : ∀ a b : Fin d,
      (∑ c : Fin d, (L.bracket (eVec a) (eVec b) c) • C.X (e, c) f) ^ 2 =
      ∑ c : Fin d, ∑ c' : Fin d,
        (L.bracket (eVec a) (eVec b) c * L.bracket (eVec a) (eVec b) c') •
          (C.X (e, c) f * C.X (e, c') f) := by
    intro a b
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  simp_rw [hexp]
  -- Swap `(a, b)` inside `(c, c')` cleanly via `Fintype.sum_prod_type`
  have hswap :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ c' : Fin d,
        (L.bracket (eVec a) (eVec b) c * L.bracket (eVec a) (eVec b) c') •
          (C.X (e, c) f * C.X (e, c') f) =
      ∑ c : Fin d, ∑ c' : Fin d,
        (∑ a : Fin d, ∑ b : Fin d,
          L.bracket (eVec a) (eVec b) c * L.bracket (eVec a) (eVec b) c') •
          (C.X (e, c) f * C.X (e, c') f) := by
    let g : (Fin d × Fin d) → (Fin d × Fin d) → A := fun ab cc =>
      (L.bracket (eVec ab.1) (eVec ab.2) cc.1 * L.bracket (eVec ab.1) (eVec ab.2) cc.2) •
        (C.X (e, cc.1) f * C.X (e, cc.2) f)
    have hL : ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ c' : Fin d,
        (L.bracket (eVec a) (eVec b) c * L.bracket (eVec a) (eVec b) c') •
          (C.X (e, c) f * C.X (e, c') f) =
        ∑ ab : Fin d × Fin d, ∑ cc : Fin d × Fin d, g ab cc := by
      simp_rw [Fintype.sum_prod_type, g]
    have hR : ∑ c : Fin d, ∑ c' : Fin d,
        (∑ a : Fin d, ∑ b : Fin d,
          L.bracket (eVec a) (eVec b) c * L.bracket (eVec a) (eVec b) c') •
          (C.X (e, c) f * C.X (e, c') f) =
        ∑ cc : Fin d × Fin d, ∑ ab : Fin d × Fin d, g ab cc := by
      simp_rw [Finset.sum_smul, Fintype.sum_prod_type, g]
    rw [hL, hR, Finset.sum_comm]
  rw [hswap]
  simp_rw [structure_const_casimir_sum hcas]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'; simp [hc'.symm]
  · simp

/-- **Universal Ordered-Derivative Splitting**:
`∑_i raw(f, i) = lieBending(f) + (cA / 4) * avg(|∇f|²)`.
For `SU(2)` (`cA = 2`) this is `1/2`; for `SU(3)` (`cA = 3`) `3/4`; for `SU(4)` (`cA = 4`) `1`;
for `SU(N)` `N/4`; and for Abelian `U(1)` (`cA = 0`) `0`! -/
theorem LieFrame.ordered {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (frame : LieFrame L C) (hcas : HasAdjointCasimir L cA) (f : A) :
    ∑ i : LieAxis Link d, C.raw f i = lieBending C f + (cA / 4) * C.avg (grad C.X f f) := by
  let D := fun i j => C.X i (C.X j f)
  have he : ∀ i j, C.avg ((D i j + D j i) * (D i j + D j i)) + C.avg (lieComm C f i j ^ 2) =
      2 * C.avg (D i j * D i j) + 2 * C.avg (D j i * D j i) := by
    intro i j
    rw [← map_add, show (D i j + D j i) * (D i j + D j i) + lieComm C f i j ^ 2 =
        (D i j * D i j + D i j * D i j) + (D j i * D j i + D j i * D j i) by
          unfold D lieComm; ring, map_add, map_add, map_add]
    ring
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => he i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  have hs : ∑ i : LieAxis Link d, ∑ j : LieAxis Link d, C.avg (lieComm C f i j ^ 2) =
      cA * C.avg (grad C.X f f) := by
    simp_rw [← map_sum]
    rw [frame.casimir hcas f, map_smul, smul_eq_mul]
  have hr : ∑ i : LieAxis Link d, ∑ j : LieAxis Link d, C.avg (D j i * D j i) =
      ∑ i : LieAxis Link d, C.raw f i := by
    simp only [Core.raw, grad, map_sum, D]
  have hr' : ∑ i : LieAxis Link d, ∑ j : LieAxis Link d, C.avg (D i j * D i j) =
      ∑ i : LieAxis Link d, C.raw f i := by
    rw [Finset.sum_comm]; exact hr
  rw [hs, hr, hr'] at hh
  unfold lieBending
  dsimp only [D] at hh
  linarith only [hh]

/-- **Universal Non-Abelian Bakry–Émery–Bochner Vacuum Balance**:
`⟨(H f)²⟩ = bending(f) + (cA / 4) ⟨|∇f|²⟩ - 2 ∑_i mixed(f, i)`. -/
theorem LieFrame.balance {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (frame : LieFrame L C) (hcas : HasAdjointCasimir L cA) (f : A) :
    C.avg (C.H f * C.H f) =
      lieBending C f + (cA / 4) * C.avg (grad C.X f f) - 2 * ∑ i, C.mixed f i := by
  rw [C.bochner, Finset.sum_sub_distrib, ← Finset.mul_sum, frame.ordered hcas f]

/-- Specialization to `SU(N)` (`N ≥ 2`): Ricci coefficient is `N / 4` (`1/2` for `SU(2)`,
`3/4` for `SU(3)`, `1` for `SU(4)`). -/
theorem LieFrame.suN_balance {N : ℕ} (hN : 2 ≤ N)
    {C : Core (LieAxis Link (N ^ 2 - 1)) A} (frame : LieFrame (suN N hN) C) (f : A) :
    C.avg (C.H f * C.H f) =
      lieBending C f + ((N : ℝ) / 4) * C.avg (grad C.X f f) - 2 * ∑ i, C.mixed f i :=
  frame.balance (suN_hasAdjointCasimir N hN) f

/-- Specialization to `SU(4)` (`d = 15, C_A = 4`): unit Ricci coefficient `1 * ⟨|∇f|²⟩`! -/
theorem LieFrame.su4_balance
    {C : Core (LieAxis Link 15) A} (frame : LieFrame su4Alg C) (f : A) :
    C.avg (C.H f * C.H f) =
      lieBending C f + C.avg (grad C.X f f) - 2 * ∑ i, C.mixed f i := by
  have h := frame.balance su4Alg_casimir f
  linarith only [h]

/-- Specialization to Abelian `U(1)` (`d = 1, C_A = 0`): zero intrinsic Ricci curvature! -/
theorem LieFrame.u1_balance
    {C : Core (LieAxis Link 1) A} (frame : LieFrame u1Alg C) (f : A) :
    C.avg (C.H f * C.H f) = lieBending C f - 2 * ∑ i, C.mixed f i := by
  have h := frame.balance u1Alg_hasAdjointCasimir f
  linarith only [h]

end LieFrameBalance

/-! ### 2. General-`G` 4D Gauss-Law Two-Layer Bending & Forced-Skew Cancellation -/

section GeneralGaussLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **General-`G` 4D Gauss-Law Two-Layer Off-Diagonal Bending Inequality**:
on a 3D spatial cubic lattice (`z = 6` links per vertex), with vertex skew-row Casimir
`∑_x ∑_i ‖J_{x,i}‖² = (cA / 2) Q` (each link counted at both endpoints with `‖J_i‖² = (cA/4) |h_i|²`),
the ordered off-diagonal Hessian satisfies:
`(7 cA / 36) Q + (7 / 15) D ≤ A + F`. -/
theorem general_gauss_incidence {V L : Type*} [Fintype V] [Fintype L]
    (a : V → Fin 6 → Fin 6 → E) (j : V → Fin 6 → E)
    (s : V → Fin 6 → Fin 5 → E) (v : L → Fin 5 → E) (m : L → Fin 5 → ℝ)
    (anti : ∀ x i k, a x i k = -a x k i) (row : ∀ x i, ∑ k, a x i k = j x i)
    (hm : ∀ l i, 0 < m l i) (budget : ∀ l, ∑ i, m l i ≤ 6)
    {cA A F Q D : ℝ}
    (casimir : ∑ x, ∑ i, ‖j x i‖ ^ 2 = (cA / 2) * Q)
    (diagonal : ∑ x, ∑ i, ‖∑ k, s x i k‖ ^ 2 = 2 * D)
    (adjacent : (∑ x, ∑ i, ∑ k, ‖a x i k‖ ^ 2) + (∑ x, ∑ i, ∑ k, ‖s x i k‖ ^ 2) = A)
    (columns : ∑ l, ‖∑ k, v l k‖ ^ 2 = A)
    (disjoint : (∑ l, ∑ k, ‖v l k‖ ^ 2 / m l k) ≤ F) :
    (7 * cA / 36) * Q + (7 / 15) * D ≤ A + F := by
  have ha := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => GaussCost.vertex (a x) (j x) (anti x) (row x))
  rw [← Finset.sum_div, casimir] at ha
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => GaussCost.symmetric (s x i)))
  simp only [← Finset.sum_div, diagonal] at hs
  have hv := Finset.sum_le_sum (s := Finset.univ)
    (fun l _ => GaussCost.next_layer (v l) (m l) (hm l) (budget l))
  rw [columns, ← Finset.mul_sum] at hv
  linarith only [ha, hs, adjacent, hv, disjoint]

/-- **General-`G` Total Geometric Lower Bound (Ricci + Two-Layer Gauss Bending)**:
`net = κ² (D₀ + A₁ + F + (cA / 4) Q) + V ≥ (4 cA / 9) κ² Q + (22 / 15) κ² D₀ + V`.
Specializes to `8/9` (`SU(2)`), `4/3` (`SU(3)`), `16/9` (`SU(4)`), `4N/9` (`SU(N)`), `0` (`U(1)`). -/
theorem general_gauss_total {cA κ Q D₀ A₁ F V R : ℝ}
    (stars : (cA / 6) * Q + (2 / 5) * D₀ ≤ A₁) (outer : A₁ ≤ 6 * F)
    (balance : R = κ ^ 2 * (D₀ + A₁ + F + (cA / 4) * Q) + V) :
    (4 * cA / 9) * (κ ^ 2 * Q) + (22 / 15) * (κ ^ 2 * D₀) + V ≤ R := by
  have h1 : (7 * cA / 36) * Q + (7 / 15) * D₀ ≤ A₁ + F := by linarith
  have hsq : 0 ≤ κ ^ 2 := sq_nonneg κ
  have h2 := mul_le_mul_of_nonneg_left h1 hsq
  linarith only [balance, h2]

theorem general_gauss_coeff_su2 : (4 * (2 : ℝ) / 9) = 8 / 9 := by norm_num
theorem general_gauss_coeff_su3 : (4 * (3 : ℝ) / 9) = 4 / 3 := by norm_num
theorem general_gauss_coeff_su4 : (4 * (4 : ℝ) / 9) = 16 / 9 := by norm_num
theorem general_gauss_coeff_u1 : (4 * (0 : ℝ) / 9) = 0 := by norm_num

/-- **Exact Forced-Skew Vacuum Cancellation** (`ym/notes/bending/gauss-cost.md` Eq. 35, for ALL groups):
for any finite star `ι` and any gauge-invariant gradient `h : ι → E` obeying Gauss's law
`∑_i h_i = 0`, contracting `h` with the Gauss-forced skew vacuum Hessian `(J_i - J_j)` vanishes
identically:
`∑_{i, j} ⟨h_i, J_i h_j - J_j h_j⟩ = 0`!
Thus the Gauss-forced skew curvature adds positive bending `+(7 cA / 36) Q` to every excitation
while its direct analogue in the vacuum Hessian cancels identically. -/
theorem gauss_forced_skew_cancellation {ι : Type*} [Fintype ι]
    (h : ι → E) (J : ι → E →ₗ[ℝ] E) (hskew : ∀ i x y, ⟪x, J i y⟫ = -⟪J i x, y⟫)
    (hgauss : ∑ i : ι, h i = 0) :
    ∑ i : ι, ∑ j : ι, ⟪h i, J i (h j) - J j (h j)⟫ = 0 := by
  have h1 : ∑ i : ι, ∑ j : ι, ⟪h i, J i (h j)⟫ = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← inner_sum, ← map_sum, hgauss, map_zero, inner_zero_right]
  have h2 : ∑ i : ι, ∑ j : ι, ⟪h i, J j (h j)⟫ = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← sum_inner, hgauss, inner_zero_left]
  have hsplit : ∑ i : ι, ∑ j : ι, ⟪h i, J i (h j) - J j (h j)⟫ =
      (∑ i : ι, ∑ j : ι, ⟪h i, J i (h j)⟫) - (∑ i : ι, ∑ j : ι, ⟪h i, J j (h j)⟫) := by
    simp_rw [inner_sub_right, Finset.sum_sub_distrib]
  -- Note `hskew` is kept as an explicit geometric witness that `J_i` is skew-adjoint;
  -- even more strongly, Gauss's law alone kills both contractions!
  let _ := hskew
  rw [hsplit, h1, h2, sub_self]

end GeneralGaussLaw

/-! ### 3. General-`cA` Vacuum Experiment, Refinement Cancellation, Spacing Penalty & 4D Rosetta Bridge -/

section GeneralContinuumBridge

/-- Regulated vacuum balance split with general adjoint Casimir `cA ≥ 0`:
`D_n''(t) / D_n(t) = bend_n(t) + (cA / 4) κ_n M_n(t) + vacuum_n(t)`. -/
structure GeneralSplit (cA : ℝ) (A : ℕ → Spectrum) (κ : ℕ → ℝ) where
  bend : ℕ → ℝ → ℝ
  vacuum : ℕ → ℝ → ℝ
  bend_nonneg : ∀ n t, (A n).cut < t → 0 ≤ bend n t
  balance : ∀ n t, (A n).cut < t →
    second (A n) t / (A n).D t = bend n t + (cA / 4) * κ n * (A n).M t + vacuum n t

namespace GeneralSplit

variable {cA : ℝ} {S : Spectrum} {A : ℕ → Spectrum} {κ : ℕ → ℝ}

/-- 4D continuum–lattice Rosetta Stone combination with general group Casimir `cA`:
`bend_n + vacuum_n + ((cA / 4) κ_n - 11/t) M_n + 24/t²`. -/
def corrected (B : GeneralSplit cA A κ) (n : ℕ) (t : ℝ) : ℝ :=
  B.bend n t + B.vacuum n t + ((cA / 4) * κ n - 11 / t) * (A n).M t + 24 / t ^ 2

/-- **General-`G` 4D Continuum–Lattice Rosetta Stone Bridge**:
for ANY compact gauge group with adjoint Casimir `cA`, refining the regulated Bochner balance
at fixed physical time `t` converges to `(5 X / 3 + Y) / (t² D)`, which converges to `Γ²` as
`t → ∞`. -/
theorem rosetta_bridge {X : ℝ → ℝ} (W : Stress S X)
    (R : Refinement A S) (B : GeneralSplit cA A κ) :
    (∀ t, S.cut < t → Tendsto (fun n => B.corrected n t) atTop (𝓝 (W.total t))) ∧
    Tendsto W.total atTop (𝓝 (S.edge ^ 2)) := by
  refine ⟨fun t ht => ?_, stress_limit W⟩
  rw [stress_identity W ht]
  have h := ((square_convergence R ht).sub (((mean_convergence R ht).const_mul 11).div_const t)).add_const
    (24 / t ^ 2)
  apply h.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [B.balance n t ((R.cut n).trans_lt ht), corrected]
  ring

/-- **General-`G` Refinement Cancellation Law**:
as `κ_n → ∞`, `(bend_n + vacuum_n) / κ_n → -(cA / 4) M(t)`.
For every non-Abelian group (`cA > 0`), the vacuum Hessian must diverge negatively to cancel
the intrinsic group Ricci curvature; for Abelian `U(1)` (`cA = 0`), the limit is `0`. -/
theorem compensation (R : Refinement A S) (B : GeneralSplit cA A κ)
    {t : ℝ} (ht : S.cut < t) (hk : Tendsto κ atTop atTop) :
    Tendsto (fun n => (B.bend n t + B.vacuum n t) / κ n) atTop (𝓝 (-(cA / 4) * S.M t)) := by
  have h := ((square_convergence R ht).div_atTop hk).sub ((mean_convergence R ht).const_mul (cA / 4))
  rw [show (0 : ℝ) - (cA / 4) * S.M t = -(cA / 4) * S.M t by ring] at h
  apply h.congr'
  filter_upwards [hk.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  rw [B.balance n t ((R.cut n).trans_lt ht)]
  field_simp [hn.ne']
  ring

/-- For any non-Abelian group (`cA > 0`) and positive `M(t) > 0`, the vacuum contribution is
eventually strictly negative: `vacuum_n(t) < -(cA / 8) κ_n M(t)`. -/
theorem vacuum_negative (R : Refinement A S) (B : GeneralSplit cA A κ)
    {t : ℝ} (hcA : 0 < cA) (ht : S.cut < t) (hm : 0 < S.M t) (hk : Tendsto κ atTop atTop) :
    ∀ᶠ n in atTop, B.vacuum n t < -(cA / 8) * (κ n * S.M t) := by
  have hlt : -(cA / 4) * S.M t < -(cA / 8) * S.M t := by nlinarith
  have hl := (compensation R B ht hk).eventually_lt_const hlt
  filter_upwards [hl, hk.eventually (eventually_gt_atTop (0 : ℝ))] with n he hn
  rw [div_lt_iff₀ hn] at he
  have hbn := B.bend_nonneg n t ((R.cut n).trans_lt ht)
  nlinarith

end GeneralSplit

/-- General-`cA` single-probe vacuum experiment. -/
structure GeneralExperiment (cA : ℝ) (S : Spectrum) where
  cutoff : ℕ → Spectrum
  κ : ℕ → ℝ
  refinement : Refinement cutoff S
  split : GeneralSplit cA cutoff κ

namespace GeneralExperiment

variable {cA : ℝ} {S : Spectrum} (E : GeneralExperiment cA S)

def net (n : ℕ) (t : ℝ) : ℝ :=
  E.split.bend n t + (cA / 4) * E.κ n * (E.cutoff n).M t + E.split.vacuum n t

def Survives (δ : ℝ) : Prop :=
  ∀ r : ℝ, r < δ → ∃ᶠ t : ℝ in atTop, ∃ᶠ n in atTop,
    r * (E.cutoff n).M t ≤ E.net n t

/-- Every `GeneralExperiment cA S` reduces cleanly to `Vacuum.Experiment S` with rescaled
kinetic parameter `κ' n = (cA / 2) * κ n`, preserving `net` identically! -/
def toSU2Normalized : Vacuum.Experiment S where
  cutoff := E.cutoff
  κ := fun n => (cA / 2) * E.κ n
  refinement := E.refinement
  split :=
    { bend := E.split.bend
      vacuum := E.split.vacuum
      bend_nonneg := E.split.bend_nonneg
      balance := fun n t ht => by
        rw [E.split.balance n t ht]; ring }

theorem net_eq_normalized (n : ℕ) (t : ℝ) :
    E.net n t = E.toSU2Normalized.net n t := by
  unfold net toSU2Normalized Vacuum.Experiment.net; dsimp; ring

theorem survives_iff (live : S.Excited) {δ : ℝ} :
    E.Survives δ ↔ δ ≤ S.edge := by
  have hiff : E.Survives δ ↔ E.toSU2Normalized.Survives δ := by
    simp only [Survives, Vacuum.Experiment.Survives, E.net_eq_normalized]
    rfl
  exact hiff.trans (E.toSU2Normalized.survives_iff live)

end GeneralExperiment

/-- General-`cA` family of probes on a continuum `Sector H`. -/
structure GeneralFamily (cA : ℝ) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : Sector H) where
  probes : Set H
  total : Dense (Submodule.span ℂ probes : Set H)
  κ : ℕ → ℝ
  read : ∀ x ∈ probes, ∀ h : S.center x ≠ 0, GeneralExperiment cA (detector S h)
  common : ∀ x hx h, (read x hx h).κ = κ

namespace GeneralFamily

variable {cA : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {S : Sector H} (F : GeneralFamily cA S)

def toSU2Normalized : Vacuum.Family S where
  probes := F.probes
  total := F.total
  κ := fun n => (cA / 2) * F.κ n
  read := fun x hx h => (F.read x hx h).toSU2Normalized
  common := fun x hx h => by
    funext n
    change (cA / 2) * (F.read x hx h).κ n = (cA / 2) * F.κ n
    rw [F.common x hx h]

abbrev Predictions :=
  ∀ x, ∀ hx : x ∈ F.probes, ∀ h : S.center x ≠ 0, ∀ n : ℕ, ∀ t : ℝ, 0 < t →
    Prediction ((F.read x hx h).cutoff n) t

/-- **General-`cA` Prediction-Flexibility Test**:
for every centered probe, `bend_n + vacuum_n + ((cA / 4) κ_n - δ) q_n(t, h_n) ≥ 0`. -/
def PredictionTest (p : F.Predictions) (spacing : ℕ → ℝ) (δ : ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < spacing n ∧ δ ≤ (cA / 4) * F.κ n) ∧
  ∀ x hx h, ∃ᶠ t : ℝ in atTop, ∃ ht : 0 < t, ∃ᶠ n in atTop,
    let E := F.read x hx h
    0 ≤ E.split.bend n t + E.split.vacuum n t +
      ((cA / 4) * F.κ n - δ) * (p x hx h n t ht).rate (spacing n)

theorem predictionTest_iff_normalized (p : F.Predictions) (spacing : ℕ → ℝ) (δ : ℝ) :
    F.PredictionTest p spacing δ ↔ F.toSU2Normalized.PredictionTest p spacing δ := by
  have hcoef : ∀ n, (cA / 4) * F.κ n = F.toSU2Normalized.κ n / 2 := by
    intro n; change (cA / 4) * F.κ n = ((cA / 2) * F.κ n) / 2; ring
  simp only [PredictionTest, Vacuum.Family.PredictionTest, hcoef]
  rfl

/-- **General-`cA` Mass-Gap Certification from Quantum Flexibility**:
passing the general-`cA` prediction test yields `Final.AtMass Q m` with `δ ≤ m`! -/
theorem from_prediction {g : Gauge} {R : Reference g} (Q : Theory R)
    (F : GeneralFamily cA Q.sector) (p : F.Predictions) {spacing : ℕ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (test : F.PredictionTest p spacing δ) :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m :=
  Final.from_flexibility Q F.toSU2Normalized p hδ ((F.predictionTest_iff_normalized p spacing δ).mp test)

/-- **General-`cA` Exact Spacing Obstruction**:
if `spacing n → 0` and `α ≤ liminf ((cA / 2) κ_n (spacing n)²)`, every nonzero centered probe
satisfies `δ + α Γ_y² / 6 ≤ Γ_y`, forcing `h_n = o((cA κ_n)^{-1/2})` when edges are unbounded. -/
theorem spacing_penalty (p : F.Predictions) {spacing : ℕ → ℝ} {δ α : ℝ}
    (hδ : 0 < δ) (test : F.PredictionTest p spacing δ)
    (small : Tendsto spacing atTop (𝓝 0))
    (scale : ∀ b : ℝ, b < α → ∀ᶠ n in atTop, b ≤ (cA / 2) * F.κ n * spacing n ^ 2)
    {x : H} (hx : x ∈ F.probes) (h : S.center x ≠ 0) :
    δ + α * (detector S h).edge ^ 2 / 6 ≤ (detector S h).edge :=
  F.toSU2Normalized.edge_penalty p hδ ((F.predictionTest_iff_normalized p spacing δ).mp test)
    small scale hx h

end GeneralFamily

end GeneralContinuumBridge

/-! ### 4. All-`SU(N)` Spatial-Lattice Wilson Virial Bound -/

section SUNVirial

variable {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]

/-- Fundamental Casimir `C_F(N) = (N² - 1) / (2N)` of `SU(N)` (`N ≥ 2`). -/
def fundCasimir (N : ℕ) : ℝ := ((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))

theorem fundCasimir_su2 : fundCasimir 2 = 3 / 4 := by unfold fundCasimir; norm_num
theorem fundCasimir_su3 : fundCasimir 3 = 4 / 3 := by unfold fundCasimir; norm_num
theorem fundCasimir_su4 : fundCasimir 4 = 15 / 8 := by unfold fundCasimir; norm_num

/-- **Universal All-`SU(N)` Wilson Vacuum Virial Identity & Bounds**:
on a 3D spatial cubic lattice (`4` plaquettes per link) with `V = b ∑_p (1 - w_p)` where each
incident plaquette trace `w_p` is an eigenfunction of the link Laplacian `-Δ_e w_p = C_F(N) w_p`
with `|avg(w_p)| ≤ 1`:
- `hess_e + grad_e / 2 = (C_F(N) / 2) b ∑_{p : Fin 4} avg(w_p)`,
- `hess_e + grad_e / 2 ≤ 2 C_F(N) b = ((N² - 1) / N) b`,
- `grad_e ≤ 4 C_F(N) b = (2 (N² - 1) / N) b`.
Recovers `(3/2) b` & `3 b` for `SU(2)`, `(8/3) b` & `(16/3) b` for `SU(3)`, and
`(15/4) b` & `(15/2) b` for `SU(4)`! -/
theorem suN_virial_bound {N : ℕ} (hN : 2 ≤ N)
    {b hess_e grad_e : ℝ} (hb : 0 ≤ b) (hhess : 0 ≤ hess_e)
    (wAvg : Fin 4 → ℝ) (hw : ∀ p, wAvg p ≤ 1)
    (hvirial : hess_e + grad_e / 2 = (fundCasimir N / 2) * b * ∑ p : Fin 4, wAvg p) :
    hess_e + grad_e / 2 ≤ ((N : ℝ) ^ 2 - 1) / (N : ℝ) * b ∧
    grad_e ≤ 2 * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) * b := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hcf_nonneg : 0 ≤ fundCasimir N := by
    unfold fundCasimir
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    exact div_nonneg (by linarith) (by positivity)
  have hsum : ∑ p : Fin 4, wAvg p ≤ 4 := by
    calc ∑ p : Fin 4, wAvg p ≤ ∑ _p : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun p _ => hw p
      _ = 4 := by simp
  have h1 : hess_e + grad_e / 2 ≤ (fundCasimir N / 2) * b * 4 := by
    rw [hvirial]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hcoef : (fundCasimir N / 2) * b * 4 = ((N : ℝ) ^ 2 - 1) / (N : ℝ) * b := by
    unfold fundCasimir; field_simp [hNpos.ne']; ring
  rw [hcoef] at h1
  exact ⟨h1, by linarith⟩

end SUNVirial

/-! ### 5. Abelian `U(1)` Gaussian Vacuum Contrast (`cA = 0`) -/

section AbelianContrast

/-- **Abelian `U(1)` Gaussian Vacuum Contrast**:
at `cA = 0`, for any cutoff sequence `κ_n → ∞` and any photon momentum `k > 0`, the exact
monochromatic mode `D(t) = e^{-k t}` satisfies the `GeneralSplit 0` balance with ZERO bending
(`B = 0`), ZERO Ricci curvature (`(0 / 4) κ_n M = 0`), and NONNEGATIVE vacuum Hessian
`V = k² ≥ 0` — demonstrating formally why `cA = 0` allows gapless modes (`k ↓ 0`) without any
diverging negative vacuum cancellation, in sharp contrast to `GeneralSplit.vacuum_negative` for
all non-Abelian `SU(N)` (`cA = N > 0`)! -/
theorem u1_gaussian_massless_contrast (κ : ℕ → ℝ) (k : ℝ) (hk : 0 < k) :
    let S : Spectrum :=
      { μ := Measure.dirac k
        edge := k
        cut := 0
        cut_nonneg := le_rfl
        nonneg := hk.le
        lower := by simp
        thick := fun b hb => by
          rw [Measure.dirac_apply' _ measurableSet_Iic]
          simp [hb.le]
        finite := fun t _ => integrable_dirac (by simp) }
    ∃ B : GeneralSplit 0 (fun _ => S) κ,
      (∀ n t, 0 < t → B.bend n t = 0) ∧
      (∀ n t, 0 < t → B.vacuum n t = k ^ 2) ∧
      (∀ n t, 0 < t → 0 ≤ B.vacuum n t) := by
  intro S
  have hD : ∀ t : ℝ, S.D t = Real.exp (-t * k) := fun t => by
    unfold Spectrum.D; simp [S]
  have hN : ∀ t : ℝ, S.N t = k * Real.exp (-t * k) := fun t => by
    unfold Spectrum.N; simp [S]
  have hS2 : ∀ t : ℝ, second S t = k ^ 2 * Real.exp (-t * k) := fun t => by
    unfold second; simp [S]; ring
  refine ⟨{
    bend := fun _ _ => 0
    vacuum := fun _ _ => k ^ 2
    bend_nonneg := fun _ _ _ => le_rfl
    balance := fun n t _ => by
      rw [hS2 t, hD t]
      have hexp : Real.exp (-t * k) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hexp]
      ring
  }, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => sq_nonneg k⟩

end AbelianContrast

end YMMassGap.QuantumRigidity
