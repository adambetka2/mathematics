module

public import ym_mass_gap.scale_anomaly.nonlocal_strain_revisit

/-!
# Exact Non-Abelian Divergence-Free Swirling Flows on Compact Metric Lie-Group Lattices

Formalizes the Phase 1 differential-geometric swirling-flow theorems for **every** compact
metric Lie algebra `L : MetricLieAlg d` (`SU(N), SO(N), Sp(N), G₂, F₄, E₆, E₇, E₈`, contrasted
with Abelian `U(1)` where `L.bracket = 0`):

1. **Linkwise Non-Abelian Lie-Bracket Swirling Field (`swirlBracketField`)**:
   For any two smooth observables `f, g : A` on `G^Links`,
   `w(f, g)_{(e, c)} = ∑_{a, b} f_{a b c} • (X_{(e, a)} f * X_{(e, b)} g)`.
2. **Exact Pointwise Orthogonality (`swirlBracketField_orth_right`, `swirlBracketField_orth_left`)**:
   `∑_i (X_i g) * w(f, g)_i = 0` and `∑_i (X_i f) * w(f, g)_i = 0` identically.
3. **Exact Haar Divergence-Free Identity (`swirlBracketField_haar_div_zero`)**:
   On any `LieFrame L C` with bi-invariant metric (`L.ad_invariant`),
   `∑_i X_i (w(f, g)_i) = 0` identically for ALL `f, g : A` (using only total antisymmetry of
   `f_{a b c}`, with zero Casimir or simplicity hypothesis!).
4. **Exact Weighted Divergence-Free Identity (`swirlBracketField_lieDiv_zero`)**:
   For `X_i ℓ = (β / 2) • X_i P`, `lieDiv C (swirlBracketField L C f P) = 0` identically for
   EVERY observable `f : A` and EVERY coupling `β : ℝ` — while vanishing identically on Abelian
   groups (`swirlBracketField_abelian_zero`).
5. **Continuity & Eigenmode-Strain Invariance (`swirlBracketField_preserves_continuity_and_strain`)**:
   Adding `α • swirlBracketField L C f P` to any continuity flow `v` (such as Integrated Wilson
   Flow `∇u_T`) preserves `-lieDiv C (v + α • w) = -lieDiv C v` and `strainForm C (v + α • w) h =
   strainForm C v h` on every eigenmode `C.H h = λ • h`, opening Gromov's horizontal strain
   redistribution freedom purely via non-Abelian twisting.
6. **General Antisymmetric Link-Bivector Levi-Civita Codifferential (`bivectorSwirl_lieDiv_zero`)**:
   For ANY antisymmetric link-bivector `B e a b = -B e b a`, the Levi-Civita weighted codifferential
   `w_{(e, c)} = ∑_a (X_{(e, a)} (B e a c) + 2 • (X_{(e, a)} ℓ * B e a c)) + (1/2) • ∑_{a, b} f_{a b c} • B e a b`
   satisfies `lieDiv C w = 0` identically!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.Vacuum.Magnetic
open YMMassGap.QuantumRigidity YMMassGap.QuantumRigidity.CouplingFlowStrain

namespace YMMassGap.ScaleAnomaly

section NonAbelianSwirlFlow

variable {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]

/-- Structure constant `f_{a b c} = ⟨[e_a, e_b], e_c⟩` of a compact metric Lie algebra `L`. -/
def structConst {d : ℕ} (L : MetricLieAlg d) (a b c : Fin d) : ℝ :=
  L.bracket (eVec a) (eVec b) c

lemma structConst_antisymm_ab {d : ℕ} (L : MetricLieAlg d) (a b c : Fin d) :
    structConst L a b c = -structConst L b a c := by
  unfold structConst
  have h := congrFun (L.bracket_antisymm (eVec a) (eVec b)) c
  simpa using h

lemma structConst_antisymm_bc {d : ℕ} (L : MetricLieAlg d) (a b c : Fin d) :
    structConst L a b c = -structConst L a c b := by
  unfold structConst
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

lemma structConst_antisymm_ac {d : ℕ} (L : MetricLieAlg d) (a b c : Fin d) :
    structConst L a b c = -structConst L c b a := by
  calc structConst L a b c
      = -structConst L b a c := structConst_antisymm_ab L a b c
    _ = -(-structConst L b c a) := by rw [structConst_antisymm_bc L b a c]
    _ = structConst L b c a := neg_neg _
    _ = -structConst L c b a := structConst_antisymm_ab L b c a

lemma structConst_cyclic {d : ℕ} (L : MetricLieAlg d) (a b c : Fin d) :
    structConst L a b c = structConst L c a b := by
  calc structConst L a b c
      = -structConst L a c b := structConst_antisymm_bc L a b c
    _ = -(-structConst L c a b) := by rw [structConst_antisymm_ab L a c b]
    _ = structConst L c a b := neg_neg _

/-- Helper: in any `ℝ`-algebra `A`, if `T = -T`, then `T = 0`. -/
lemma eq_zero_of_eq_neg_realAlg {T : A} (h : T = -T) : T = 0 := by
  have h2 : (2 : ℝ) • T = 0 := by
    rw [two_smul]
    calc T + T = T + (-T) := by conv_rhs => rw [← h]
      _ = 0 := add_neg_cancel T
  have h1 := congrArg ((2 : ℝ)⁻¹ • ·) h2
  simp only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul, smul_zero] at h1
  exact h1

/-- **Linkwise Non-Abelian Lie-Bracket Swirling Vector Field (`swirlBracketField`)**:
`w(f, g)_{(e, c)} = ∑_{a, b} f_{a b c} • (X_{(e, a)} f * X_{(e, b)} g)`. -/
def swirlBracketField {d : ℕ} (L : MetricLieAlg d)
    (C : Core (LieAxis Link d) A) (f g : A) : LieAxis Link d → A :=
  fun i => ∑ a : Fin d, ∑ b : Fin d,
    (structConst L a b i.2) • (C.X (i.1, a) f * C.X (i.1, b) g)

/-- **Abelian Vanishing (`swirlBracketField_abelian_zero`)**:
On any Abelian Lie algebra (`L.bracket = 0`, such as `U(1)`), `swirlBracketField` vanishes identically. -/
theorem swirlBracketField_abelian_zero {d : ℕ} {L : MetricLieAlg d}
    (hab : ∀ x y : Fin d → ℝ, L.bracket x y = 0)
    (C : Core (LieAxis Link d) A) (f g : A) (i : LieAxis Link d) :
    swirlBracketField L C f g i = 0 := by
  unfold swirlBracketField structConst
  simp [hab]

/-- **Exact Pointwise Orthogonality to `∇g` (`swirlBracketField_orth_right`)**:
At every link `e`, `∑_c (X_{(e, c)} g) * w(f, g)_{(e, c)} = 0` identically. -/
theorem swirlBracketField_orth_right {d : ℕ} (L : MetricLieAlg d)
    (C : Core (LieAxis Link d) A) (f g : A) :
    ∑ i : LieAxis Link d, C.X i g * swirlBracketField L C f g i = 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun e _ => ?_
  unfold swirlBracketField
  set T : A := ∑ c : Fin d, C.X (e, c) g *
      ∑ a : Fin d, ∑ b : Fin d, (structConst L a b c) • (C.X (e, a) f * C.X (e, b) g)
  refine eq_zero_of_eq_neg_realAlg ?_
  have h1 : T = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
      (structConst L a b c) • (C.X (e, a) f * (C.X (e, b) g * C.X (e, c) g)) := by
    dsimp only [T]
    simp_rw [Finset.mul_sum, Algebra.mul_smul_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1; ring
  rw [h1]
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [structConst_antisymm_bc L a c b, neg_smul]
  congr 2; ring

/-- **Exact Pointwise Orthogonality to `∇f` (`swirlBracketField_orth_left`)**:
At every link `e`, `∑_c (X_{(e, c)} f) * w(f, g)_{(e, c)} = 0` identically. -/
theorem swirlBracketField_orth_left {d : ℕ} (L : MetricLieAlg d)
    (C : Core (LieAxis Link d) A) (f g : A) :
    ∑ i : LieAxis Link d, C.X i f * swirlBracketField L C f g i = 0 := by
  have hswap : ∀ i : LieAxis Link d,
      swirlBracketField L C f g i = -swirlBracketField L C g f i := fun i => by
    unfold swirlBracketField
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [structConst_antisymm_ab L a b i.2, neg_smul]
    congr 2; ring
  simp_rw [hswap, mul_neg, Finset.sum_neg_distrib]
  rw [swirlBracketField_orth_right L C g f, neg_zero]

/-- **Exact Non-Abelian Haar Divergence-Free Theorem (`swirlBracketField_haar_div_zero`)**:
On EVERY compact metric Lie-group lattice `LieFrame L C` (zero Casimir or simplicity needed!)
and for EVERY pair of smooth functions `f, g : A`,
`∑_i X_i (w(f, g)_i) = 0` identically! -/
theorem swirlBracketField_haar_div_zero {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (f g : A) :
    ∑ i : LieAxis Link d, C.X i (swirlBracketField L C f g i) = 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun e _ => ?_
  unfold swirlBracketField
  -- Expand `X_{(e, c)}` across the double sum using linearity and the Leibniz rule `C.product`.
  have hexp :
      ∑ c : Fin d, C.X (e, c) (∑ a : Fin d, ∑ b : Fin d,
        (structConst L a b c) • (C.X (e, a) f * C.X (e, b) g)) =
      (∑ b : Fin d, ∑ c : Fin d, ∑ a : Fin d,
        (structConst L a b c) • (C.X (e, c) (C.X (e, a) f) * C.X (e, b) g)) +
      (∑ a : Fin d, ∑ c : Fin d, ∑ b : Fin d,
        (structConst L a b c) • (C.X (e, a) f * C.X (e, c) (C.X (e, b) g))) := by
    have hstep : ∀ c : Fin d,
        C.X (e, c) (∑ a : Fin d, ∑ b : Fin d,
          (structConst L a b c) • (C.X (e, a) f * C.X (e, b) g)) =
        (∑ a : Fin d, ∑ b : Fin d,
          (structConst L a b c) • (C.X (e, c) (C.X (e, a) f) * C.X (e, b) g)) +
        (∑ a : Fin d, ∑ b : Fin d,
          (structConst L a b c) • (C.X (e, a) f * C.X (e, c) (C.X (e, b) g))) := fun c => by
      simp only [map_sum, map_smul, C.product, smul_add, Finset.sum_add_distrib]
    simp_rw [hstep, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    · rw [Finset.sum_comm]
  rw [hexp]
  -- Antisymmetrize Term 1 in `(c, a)` using `structConst L a b c = -structConst L c b a`.
  have hT1 :
      (2 : ℝ) • (∑ b : Fin d, ∑ c : Fin d, ∑ a : Fin d,
        (structConst L a b c) • (C.X (e, c) (C.X (e, a) f) * C.X (e, b) g)) =
      ∑ b : Fin d, ∑ k : Fin d,
        (∑ c : Fin d, ∑ a : Fin d, structConst L a b c * structConst L c a k) •
          (C.X (e, k) f * C.X (e, b) g) := by
    rw [two_smul]
    have hswap1 :
        ∑ b : Fin d, ∑ c : Fin d, ∑ a : Fin d,
          (structConst L a b c) • (C.X (e, c) (C.X (e, a) f) * C.X (e, b) g) =
        ∑ b : Fin d, ∑ c : Fin d, ∑ a : Fin d,
          (-structConst L a b c) • (C.X (e, a) (C.X (e, c) f) * C.X (e, b) g) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
      rw [structConst_antisymm_ac L c b a]
    conv_lhs => arg 2; rw [hswap1]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcomm1 :
        ∑ c : Fin d, ∑ a : Fin d,
          ((structConst L a b c) • (C.X (e, c) (C.X (e, a) f) * C.X (e, b) g) +
           (-structConst L a b c) • (C.X (e, a) (C.X (e, c) f) * C.X (e, b) g)) =
        ∑ c : Fin d, ∑ a : Fin d, ∑ k : Fin d,
          (structConst L a b c * structConst L c a k) • (C.X (e, k) f * C.X (e, b) g) := by
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
      rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, ← sub_mul]
      change (structConst L a b c) • (lieComm C f (e, c) (e, a) * C.X (e, b) g) = _
      rw [hF.bracket f e c a, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_mul_assoc, smul_smul]; rfl
    rw [hcomm1]
    -- Push `∑ k` to the outside
    conv_lhs =>
      arg 2; ext c; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← Finset.sum_smul]
  -- Antisymmetrize Term 2 in `(c, b)` using `structConst L a b c = -structConst L a c b`.
  have hT2 :
      (2 : ℝ) • (∑ a : Fin d, ∑ c : Fin d, ∑ b : Fin d,
        (structConst L a b c) • (C.X (e, a) f * C.X (e, c) (C.X (e, b) g))) =
      ∑ a : Fin d, ∑ k : Fin d,
        (∑ c : Fin d, ∑ b : Fin d, structConst L a b c * structConst L c b k) •
          (C.X (e, a) f * C.X (e, k) g) := by
    rw [two_smul]
    have hswap2 :
        ∑ a : Fin d, ∑ c : Fin d, ∑ b : Fin d,
          (structConst L a b c) • (C.X (e, a) f * C.X (e, c) (C.X (e, b) g)) =
        ∑ a : Fin d, ∑ c : Fin d, ∑ b : Fin d,
          (-structConst L a b c) • (C.X (e, a) f * C.X (e, b) (C.X (e, c) g)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
      rw [structConst_antisymm_bc L a c b]
    conv_lhs => arg 2; rw [hswap2]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hcomm2 :
        ∑ c : Fin d, ∑ b : Fin d,
          ((structConst L a b c) • (C.X (e, a) f * C.X (e, c) (C.X (e, b) g)) +
           (-structConst L a b c) • (C.X (e, a) f * C.X (e, b) (C.X (e, c) g))) =
        ∑ c : Fin d, ∑ b : Fin d, ∑ k : Fin d,
          (structConst L a b c * structConst L c b k) • (C.X (e, a) f * C.X (e, k) g) := by
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
      rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, ← mul_sub]
      change (structConst L a b c) • (C.X (e, a) f * lieComm C g (e, c) (e, b)) = _
      rw [hF.bracket g e c b, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.mul_smul_comm, smul_smul]; rfl
    rw [hcomm2]
    conv_lhs =>
      arg 2; ext c; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← Finset.sum_smul]
  -- Show `2 • (T1 + T2) = 0`, hence `T1 + T2 = 0`!
  set T1 : A := ∑ b : Fin d, ∑ c : Fin d, ∑ a : Fin d,
      (structConst L a b c) • (C.X (e, c) (C.X (e, a) f) * C.X (e, b) g)
  set T2 : A := ∑ a : Fin d, ∑ c : Fin d, ∑ b : Fin d,
      (structConst L a b c) • (C.X (e, a) f * C.X (e, c) (C.X (e, b) g))
  have h2zero : (2 : ℝ) • (T1 + T2) = 0 := by
    rw [smul_add, hT1, hT2]
    -- Swap outer sums of the second term so both index `(b, k)` as `(k_g, k_f)`!
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← add_smul]
    suffices hcoef :
        (∑ c : Fin d, ∑ a : Fin d, structConst L a b c * structConst L c a k) +
        (∑ c : Fin d, ∑ a : Fin d, structConst L k a c * structConst L c a b) = 0 by
      rw [hcoef, zero_smul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h1 : structConst L a b c = structConst L c a b := structConst_cyclic L a b c
    have h2 : structConst L k a c = -structConst L c a k := structConst_antisymm_ac L k a c
    rw [h1, h2]
    ring
  have h1 := congrArg ((2 : ℝ)⁻¹ • ·) h2zero
  simp only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul, smul_zero] at h1
  exact h1

/-- **Exact Weighted Divergence-Free Swirling Theorem (`swirlBracketField_lieDiv_zero`)**:
For `X_i ℓ = (β / 2) • X_i P` (any coupling `β : ℝ`) and ANY smooth observable `f : A`,
`lieDiv C (swirlBracketField L C f P) = 0` identically! -/
theorem swirlBracketField_lieDiv_zero {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C)
    {P : A} {β : ℝ}
    (hscore : ∀ i : LieAxis Link d, C.X i C.ℓ = (β / 2) • C.X i P)
    (f : A) :
    lieDiv C (swirlBracketField L C f P) = 0 := by
  unfold lieDiv
  rw [Finset.sum_add_distrib]
  have hdrift :
      ∑ i : LieAxis Link d, (2 : ℝ) • (C.X i C.ℓ * swirlBracketField L C f P i) = 0 := by
    have hrew : ∀ i : LieAxis Link d,
        (2 : ℝ) • (C.X i C.ℓ * swirlBracketField L C f P i) =
        β • (C.X i P * swirlBracketField L C f P i) := fun i => by
      rw [hscore i, smul_mul_assoc, smul_smul]
      congr 1; ring
    simp_rw [hrew, ← Finset.smul_sum]
    rw [swirlBracketField_orth_right L C f P, smul_zero]
  rw [swirlBracketField_haar_div_zero hF f P, hdrift, add_zero]

/-- **Continuity & Eigenmode-Strain Invariance Under Non-Abelian Swirling
(`swirlBracketField_preserves_continuity_and_strain`)**:
Adding `α • swirlBracketField L C f P` to ANY flow `v` (for example, the nonlocal Integrated
Wilson Flow `v_T = ∇u_T`) preserves BOTH the continuity source `-lieDiv C (v + α • w) = -lieDiv C v`
and the exact eigenmode-averaged strain `strainForm C (v + α • w) h = strainForm C v h`! -/
theorem swirlBracketField_preserves_continuity_and_strain {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C)
    {P : A} {β : ℝ}
    (hscore : ∀ i : LieAxis Link d, C.X i C.ℓ = (β / 2) • C.X i P)
    (v : LieAxis Link d → A) (f : A) (α : ℝ) :
    let w : LieAxis Link d → A := swirlBracketField L C f P
    let v' : LieAxis Link d → A := fun i => v i + α • w i
    (-lieDiv C v' = -lieDiv C v) ∧
    (∀ {h : A} {lam : ℝ}, C.H h = lam • h → strainForm C v' h = strainForm C v h) := by
  intro w v'
  have hdiv_w : lieDiv C (fun i => α • w i) = 0 := by
    have hlin : lieDiv C (fun i => α • w i) = α • lieDiv C w := by
      unfold lieDiv
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_add, Algebra.mul_smul_comm, smul_comm (2 : ℝ) α]
    rw [hlin, swirlBracketField_lieDiv_zero hF hscore f, smul_zero]
  have hdiv_v' : lieDiv C v' = lieDiv C v := by
    have hadd : lieDiv C v' = lieDiv C v + lieDiv C (fun i => α • w i) := by
      unfold lieDiv v'
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_add, mul_add, smul_add]; abel
    rw [hadd, hdiv_w, add_zero]
  refine ⟨congrArg Neg.neg hdiv_v', fun {h lam} heig => ?_⟩
  exact (strain_invariant_under_div_free hF v (fun i => α • w i) heig hdiv_w).2

/-- **General Antisymmetric Link-Bivector Levi-Civita Weighted Codifferential (`bivectorSwirl`)**:
For ANY antisymmetric link-bivector `B e a b = -B e b a`, defines
`w_{(e, c)} = ∑_a (X_{(e, a)} (B e a c) + 2 • (X_{(e, a)} ℓ * B e a c)) + (1/2) • ∑_{a, b} f_{a b c} • B e a b`. -/
def bivectorSwirl {d : ℕ} (L : MetricLieAlg d) (C : Core (LieAxis Link d) A)
    (B : Link → Fin d → Fin d → A) : LieAxis Link d → A :=
  fun i =>
    (∑ a : Fin d, (C.X (i.1, a) (B i.1 a i.2) + (2 : ℝ) • (C.X (i.1, a) C.ℓ * B i.1 a i.2))) +
    (1 / 2 : ℝ) • (∑ a : Fin d, ∑ b : Fin d, (structConst L a b i.2) • B i.1 a b)

/-- **General Link-Bivector Weighted Divergence-Free Theorem (`bivectorSwirl_lieDiv_zero`)**:
On EVERY compact metric Lie-group lattice `LieFrame L C` with ANY density `e^{2ℓ}`, for EVERY
antisymmetric link-bivector `B e a b = -B e b a`, the Levi-Civita weighted codifferential
`bivectorSwirl L C B` satisfies `lieDiv C (bivectorSwirl L C B) = 0` identically! -/
theorem bivectorSwirl_lieDiv_zero {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C)
    (B : Link → Fin d → Fin d → A)
    (hanti : ∀ e a b, B e a b = -B e b a) :
    lieDiv C (bivectorSwirl L C B) = 0 := by
  -- Define weighted derivative operator `D i x = X_i x + 2 (X_i ℓ) x`.
  let D : LieAxis Link d → A → A := fun i x => C.X i x + (2 : ℝ) • (C.X i C.ℓ * x)
  have hD_add : ∀ i x y, D i (x + y) = D i x + D i y := fun i x y => by
    dsimp only [D]; rw [map_add, mul_add, smul_add]; abel
  have hD_smul : ∀ i (r : ℝ) x, D i (r • x) = r • D i x := fun i r x => by
    dsimp only [D]; rw [map_smul, Algebra.mul_smul_comm, smul_comm (2 : ℝ) r, smul_add]
  have hD_sum : ∀ (i : LieAxis Link d) (f : Fin d → A),
      D i (∑ k : Fin d, f k) = ∑ k : Fin d, D i (f k) := by
    intro i f
    dsimp only [D]
    rw [map_sum, Finset.mul_sum, Finset.smul_sum, Finset.sum_add_distrib]
  -- Exact commutator `[D_(e,c), D_(e,a)] x = ∑_k f_{c a k} • D_(e,k) x`!
  have hD_comm : ∀ (e : Link) (c a : Fin d) (x : A),
      D (e, c) (D (e, a) x) - D (e, a) (D (e, c) x) =
        ∑ k : Fin d, (structConst L c a k) • D (e, k) x := by
    intro e c a x
    dsimp only [D]
    have hexp1 :
        C.X (e, c) (C.X (e, a) x + (2 : ℝ) • (C.X (e, a) C.ℓ * x)) +
        (2 : ℝ) • (C.X (e, c) C.ℓ * (C.X (e, a) x + (2 : ℝ) • (C.X (e, a) C.ℓ * x))) -
        (C.X (e, a) (C.X (e, c) x + (2 : ℝ) • (C.X (e, c) C.ℓ * x)) +
        (2 : ℝ) • (C.X (e, a) C.ℓ * (C.X (e, c) x + (2 : ℝ) • (C.X (e, c) C.ℓ * x)))) =
        lieComm C x (e, c) (e, a) + (2 : ℝ) • (lieComm C C.ℓ (e, c) (e, a) * x) := by
      simp only [map_add, map_smul, C.product, mul_add, smul_add, Algebra.mul_smul_comm]
      unfold lieComm
      rw [sub_mul, smul_sub]
      have hcomm_mul1 : C.X (e, c) C.ℓ * (C.X (e, a) C.ℓ * x) =
          C.X (e, a) C.ℓ * (C.X (e, c) C.ℓ * x) := by ring
      have hcomm_mul2 : C.X (e, a) C.ℓ * C.X (e, c) x = C.X (e, c) x * C.X (e, a) C.ℓ := by ring
      have hcomm_mul3 : C.X (e, c) C.ℓ * C.X (e, a) x = C.X (e, a) x * C.X (e, c) C.ℓ := by ring
      rw [hcomm_mul1, hcomm_mul2, hcomm_mul3]
      abel
    rw [hexp1, hF.bracket x e c a, hF.bracket C.ℓ e c a, Finset.sum_mul, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, smul_comm (2 : ℝ), ← smul_add]
    rfl
  unfold lieDiv bivectorSwirl
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun e _ => ?_
  change ∑ c : Fin d, D (e, c)
    ((∑ a : Fin d, D (e, a) (B e a c)) +
     (1 / 2 : ℝ) • ∑ a : Fin d, ∑ b : Fin d, (structConst L a b c) • B e a b) = 0
  have hsplit_D :
      ∑ c : Fin d, D (e, c)
        ((∑ a : Fin d, D (e, a) (B e a c)) +
         (1 / 2 : ℝ) • ∑ a : Fin d, ∑ b : Fin d, (structConst L a b c) • B e a b) =
      (∑ c : Fin d, ∑ a : Fin d, D (e, c) (D (e, a) (B e a c))) +
      (∑ c : Fin d, (1 / 2 : ℝ) • ∑ a : Fin d, ∑ b : Fin d,
        (structConst L a b c) • D (e, c) (B e a b)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hD_add, hD_sum, hD_smul, hD_sum]
    congr 2
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hD_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact hD_smul _ _ _
  rw [hsplit_D]
  -- Antisymmetrize first double sum using `B e a c = -B e c a`
  set S1 : A := ∑ c : Fin d, ∑ a : Fin d, D (e, c) (D (e, a) (B e a c))
  set S2 : A := ∑ c : Fin d, (1 / 2 : ℝ) • ∑ a : Fin d, ∑ b : Fin d,
      (structConst L a b c) • D (e, c) (B e a b)
  have h2S1 : (2 : ℝ) • S1 =
      ∑ c : Fin d, ∑ a : Fin d, ∑ k : Fin d, (structConst L c a k) • D (e, k) (B e a c) := by
    rw [two_smul]
    have hswap : S1 = ∑ c : Fin d, ∑ a : Fin d, -(D (e, a) (D (e, c) (B e a c))) := by
      dsimp only [S1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
      rw [hanti e c a]
      have hneg : ∀ i x, D i (-x) = -D i x := fun i x => by
        dsimp only [D]; rw [map_neg, mul_neg, smul_neg]; abel
      rw [hneg, hneg]
    conv_lhs => arg 2; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sub_eq_add_neg, hD_comm e c a (B e a c)]
  have h2S2 : (2 : ℝ) • S2 =
      ∑ c : Fin d, ∑ a : Fin d, ∑ b : Fin d, (structConst L a b c) • D (e, c) (B e a b) := by
    dsimp only [S2]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  have h2tot : (2 : ℝ) • (S1 + S2) = 0 := by
    rw [smul_add, h2S1, h2S2]
    -- Re-index `(c, a, k) -> (k, a, c)` in the first triple sum to match `(c, a, b)` in the second!
    conv_lhs =>
      arg 1
      arg 2; ext c; rw [Finset.sum_comm]
    conv_lhs =>
      arg 1; rw [Finset.sum_comm]
    -- Now first sum is `∑ k, ∑ c, ∑ a, f_{c a k} • D (e, k) (B e a c)`
    -- Swap inner `(c, a)` to `(a, c)` and rename `(k, a, c) <-> (c, a, b)`!
    conv_lhs =>
      arg 1
      arg 2; ext k; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← add_smul]
    have hsign : structConst L b a k + structConst L a b k = 0 := by
      rw [structConst_antisymm_ab L b a k]; ring
    rw [hsign, zero_smul]
  have h1 := congrArg ((2 : ℝ)⁻¹ • ·) h2tot
  simp only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul, smul_zero] at h1
  exact h1

end NonAbelianSwirlFlow

end YMMassGap.ScaleAnomaly
