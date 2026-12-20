import higher_order_pde.higher_isometric.all_dimensions.statement

/-!
Independent statement audit for `HigherOrderPDE.HigherIsometric.AllDimensions.Statement`
against existing `HigherOrderPDE` definitions and Mathlib, verified BEFORE proving
the main theorems.

Run with:
  `lake env lean --root=higher-pde/lean -DwarningAsError=true higher-pde/lean/higher_order_pde/higher_isometric/all_dimensions/statement_audit.lean`

Audits:
1. Exact dimension thresholds (`symDim 2 2 = 3`, `symDim 2 4 = 5`, `qThreshold 2 = 8 < 9`).
2. Explicit formulas for all 3 metric components `(0,0), (0,1), (1,1)` and all 5 quartic
   components `(0,0,0,0), (0,0,0,1), (0,0,1,1), (0,1,1,1), (1,1,1,1)` of `Psi2` and
   their exact symmetrization against Mathlib `iteratedFDeriv ℝ 1` / `iteratedFDeriv ℝ 2`.
3. Quantifier ordering, domain, regularity, support (`Off L u`), and signs of
   `AllPointsOpen` and `UniformCompactOpen`.
4. Implication from `HasRegularCover n q` to `AllPointsOpen n q`, and from
   `AllPointsOpen n q` to the fixed-point openness statement of `openness.lean`.
5. Nonvacuous concrete smooth example `sampleMap29 : R 2 → R 9` with explicitly computed
   3 metric and 5 quartic components satisfying `ValidTarget2 (Psi2 sampleMap29 x)`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Filter Metric Set Topology
open Gromov.Targets Gromov.Nash
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.HigherIsometric
open HigherOrderPDE.HigherIsometric.AllDimensions

namespace HigherOrderPDE.HigherIsometric.AllDimensions.StatementAudit

-- ============================================================================
-- 1. Dimension Thresholds and Slot Counts for n = 2, q = 9
-- ============================================================================

theorem threshold_two :
    symDim 2 2 = 3 ∧ symDim 2 4 = 5 ∧ qThreshold 2 = 8 ∧ qThreshold 2 < 9 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · unfold qThreshold; decide
  · unfold qThreshold; decide

theorem slot2_card_two : Fintype.card (Slot2 2) = 8 := by
  rw [Fintype.card_sum, HigherOrderPDE.Waring.symSlotP_card,
    HigherOrderPDE.Waring.symSlotP_card]
  decide

-- ============================================================================
-- 2. Explicit 3 Metric Components & 5 Quartic Components vs Mathlib iteratedFDeriv
-- ============================================================================

private lemma d1_eq_iter1 {n q : ℕ} (f : R n → R q) (x : R n) (i : Fin n) (r : Fin q) :
    d1 i f x r = iteratedFDeriv ℝ 1 f x ![basisVector i] r := by
  rw [iteratedFDeriv_one_apply]
  rfl

private lemma d2_eq_iter2 {n q : ℕ} {f : R n → R q} {x : R n} (hf : ContDiffAt ℝ ∞ f x)
    (i j : Fin n) (r : Fin q) :
    d2 i j f x r = iteratedFDeriv ℝ 2 f x ![basisVector i, basisVector j] r := by
  have hiter : iteratedFDeriv ℝ 2 f x ![basisVector i, basisVector j] =
      fderiv ℝ (fderiv ℝ f) x (basisVector i) (basisVector j) := by
    rw [iteratedFDeriv_two_apply]
    rfl
  rw [hiter]
  have h1 : d2 i j f x = fderiv ℝ (fun y => fderiv ℝ f y (basisVector j)) x (basisVector i) := rfl
  have h2 : fderiv ℝ (fun y => fderiv ℝ f y (basisVector j)) x =
      (ContinuousLinearMap.apply ℝ (R q) (basisVector j)).comp (fderiv ℝ (fderiv ℝ f) x) := by
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    exact ((ContinuousLinearMap.apply ℝ (R q) (basisVector j)).hasFDerivAt.comp x
      hd.hasFDerivAt).fderiv
  rw [h1, h2]
  rfl

/-- All 3 independent metric components `(0,0), (0,1), (1,1)` of `Psi2 f x` in terms of
Mathlib's `iteratedFDeriv ℝ 1`, plus symmetry `(1,0) = (0,1)`. -/
theorem psi2_three_metric_components {q : ℕ} (f : R 2 → R q) (x : R 2) :
    (Psi2 f x).1 0 0 =
      ∑ r : Fin q, (iteratedFDeriv ℝ 1 f x ![basisVector (0 : Fin 2)] r) ^ 2 ∧
    (Psi2 f x).1 0 1 =
      ∑ r : Fin q, iteratedFDeriv ℝ 1 f x ![basisVector (0 : Fin 2)] r *
        iteratedFDeriv ℝ 1 f x ![basisVector (1 : Fin 2)] r ∧
    (Psi2 f x).1 1 1 =
      ∑ r : Fin q, (iteratedFDeriv ℝ 1 f x ![basisVector (1 : Fin 2)] r) ^ 2 ∧
    (Psi2 f x).1 1 0 = (Psi2 f x).1 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ∑ r : Fin q, d1 0 f x r * d1 0 f x r = _
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [d1_eq_iter1, sq]
  · change ∑ r : Fin q, d1 0 f x r * d1 1 f x r = _
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [d1_eq_iter1, d1_eq_iter1]
  · change ∑ r : Fin q, d1 1 f x r * d1 1 f x r = _
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [d1_eq_iter1, sq]
  · change ∑ r : Fin q, d1 1 f x r * d1 0 f x r = ∑ r : Fin q, d1 0 f x r * d1 1 f x r
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- All 5 independent quartic components `(0,0,0,0)`, `(0,0,0,1)`, `(0,0,1,1)`,
`(0,1,1,1)`, `(1,1,1,1)` of `(Psi2 f x).2 = extrinsic4 f x` in terms of Mathlib's
`iteratedFDeriv ℝ 2`, checking the exact `1/3` symmetrization weights
(including the `(1/3)(H_{00}·H_{11} + 2 H_{01}^2)` mixed component!). -/
theorem psi2_five_quartic_components {q : ℕ} {f : R 2 → R q} {x : R 2}
    (hf : ContDiffAt ℝ ∞ f x) :
    let H (i j : Fin 2) (r : Fin q) := iteratedFDeriv ℝ 2 f x ![basisVector i, basisVector j] r
    (Psi2 f x).2 ![0, 0, 0, 0] = ∑ r : Fin q, H 0 0 r ^ 2 ∧
    (Psi2 f x).2 ![0, 0, 0, 1] = ∑ r : Fin q, H 0 0 r * H 0 1 r ∧
    (Psi2 f x).2 ![0, 0, 1, 1] =
      (1 / 3 : ℝ) * ∑ r : Fin q, (H 0 0 r * H 1 1 r + 2 * H 0 1 r ^ 2) ∧
    (Psi2 f x).2 ![0, 1, 1, 1] = ∑ r : Fin q, H 0 1 r * H 1 1 r ∧
    (Psi2 f x).2 ![1, 1, 1, 1] = ∑ r : Fin q, H 1 1 r ^ 2 := by
  intro H
  have hH (i j : Fin 2) (r : Fin q) : d2 i j f x r = H i j r := d2_eq_iter2 hf i j r
  have hsym (r : Fin q) : H 1 0 r = H 0 1 r := by
    rw [← hH 1 0 r, ← hH 0 1 r]
    exact congrFun (HigherOrderPDE.MongeAmpere.d2_comm hf 1 0) r
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (1 / 3 : ℝ) *
      ((∑ r : Fin q, d2 0 0 f x r * d2 0 0 f x r) +
       (∑ r : Fin q, d2 0 0 f x r * d2 0 0 f x r) +
       (∑ r : Fin q, d2 0 0 f x r * d2 0 0 f x r)) = _
    simp_rw [hH, ← sq]; ring
  · change (1 / 3 : ℝ) *
      ((∑ r : Fin q, d2 0 0 f x r * d2 0 1 f x r) +
       (∑ r : Fin q, d2 0 0 f x r * d2 0 1 f x r) +
       (∑ r : Fin q, d2 0 1 f x r * d2 0 0 f x r)) = _
    simp_rw [hH]
    have hcomm : ∑ r : Fin q, H 0 1 r * H 0 0 r = ∑ r : Fin q, H 0 0 r * H 0 1 r :=
      Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [hcomm]; ring
  · change (1 / 3 : ℝ) *
      ((∑ r : Fin q, d2 0 0 f x r * d2 1 1 f x r) +
       (∑ r : Fin q, d2 0 1 f x r * d2 0 1 f x r) +
       (∑ r : Fin q, d2 0 1 f x r * d2 0 1 f x r)) = _
    simp_rw [hH]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by ring
  · change (1 / 3 : ℝ) *
      ((∑ r : Fin q, d2 0 1 f x r * d2 1 1 f x r) +
       (∑ r : Fin q, d2 0 1 f x r * d2 1 1 f x r) +
       (∑ r : Fin q, d2 0 1 f x r * d2 1 1 f x r)) = _
    simp_rw [hH]; ring
  · change (1 / 3 : ℝ) *
      ((∑ r : Fin q, d2 1 1 f x r * d2 1 1 f x r) +
       (∑ r : Fin q, d2 1 1 f x r * d2 1 1 f x r) +
       (∑ r : Fin q, d2 1 1 f x r * d2 1 1 f x r)) = _
    simp_rw [hH, ← sq]; ring

/-- Total symmetry of the quartic part of `Psi2 f x` matches full `Equiv.Perm (Fin 4)`
symmetrization `symTen (gram2 f x)`. -/
theorem psi2_quartic_full_symmetrization {n q : ℕ} {f : R n → R q} {x : R n}
    (hf : ContDiffAt ℝ ∞ f x) :
    (Psi2 f x).2 = symTen (gram2 f x) ∧ ValidTarget2 (Psi2 f x) :=
  ⟨extrinsic4_eq_symTen hf, psi2_valid hf⟩

-- ============================================================================
-- 3. Quantifier Order, Support, Regularity, Signs, and Reductions
-- ============================================================================

/-- `AllPointsOpen n q` strictly implies the fixed-point openness statement of
`higher_isometric_sharp_openness` at EVERY point `x₀ : R n`, with the SAME
`d, S, U` independent of `x₀`. -/
theorem allPointsOpen_implies_fixed_point {n q : ℕ} (h : AllPointsOpen n q) (x₀ : R n) :
    ∃ (d : ℕ) (S : GenMachine (psi2Op n q) d) (U : Set (R n → R q)),
      StrongGeneric n q U ∧
      ∀ X ∈ U,
        ∃ L : Set (R n), IsCompact L ∧ x₀ ∈ interior L ∧
          (∀ x ∈ L, jet d X x ∈ S.domain) ∧
          ∀ K : Set (R n), IsCompact K → K ⊆ interior L →
            UniformCompactOpen (Psi2 (n := n) (q := q)) ValidTarget2 X K L := by
  obtain ⟨d, S, U, hgen, hU⟩ := h
  refine ⟨d, S, U, hgen, fun X hX => ?_⟩
  obtain ⟨hdom, hopen⟩ := hU X hX
  let L : Set (R n) := closedBall x₀ 1
  have hLcomp : IsCompact L := isCompact_closedBall x₀ 1
  have hx₀L : x₀ ∈ interior L :=
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)
  exact ⟨L, hLcomp, hx₀L, fun x _ => hdom x, fun K hK hKL => hopen K L hK hLcomp hKL⟩

/-- Unpacking `AllPointsOpen n q` exhibits the exact quantifier order, regularity,
compact support (`Off L u`), `C^m`-smallness, and additive sign `Psi2 (X + u) = Psi2 X + h`. -/
theorem allPointsOpen_unpack {n q : ℕ} (h : AllPointsOpen n q) :
    ∃ (d : ℕ) (S : GenMachine (psi2Op n q) d) (U : Set (R n → R q)),
      StrongGeneric n q U ∧
      ∀ X ∈ U, ContDiff ℝ ∞ X ∧
        (∀ x : R n, jet d X x ∈ S.domain) ∧
        ∀ (K L : Set (R n)), IsCompact K → IsCompact L → K ⊆ interior L →
          ∀ (m : ℕ) (r : ℝ), 0 < r →
            ∃ (s : ℕ) (ε : ℝ), 0 < ε ∧
              ∀ (h : R n → Target2 n), ContDiff ℝ ∞ h → (∀ x, ValidTarget2 (h x)) →
                Off K h → Gromov.Nash.Small s h ε →
                ∃ u : R n → R q, ContDiff ℝ ∞ u ∧ Off L u ∧ Gromov.Nash.Small m u r ∧
                  Psi2 (X + u) = Psi2 X + h := by
  obtain ⟨d, S, U, hgen, hU⟩ := h
  refine ⟨d, S, U, hgen, fun X hX => ?_⟩
  have hXsm : ContDiff ℝ ∞ X := hgen.1 X hX
  obtain ⟨hdom, hopen⟩ := hU X hX
  refine ⟨hXsm, hdom, fun K L hK hL hKL m r hr => ?_⟩
  obtain ⟨s, ε, hε, hsol⟩ := hopen K L hK hL hKL m r hr
  refine ⟨s, ε, hε, fun h hh hval hoff hsm => ?_⟩
  have hzero : ∀ x ∈ L, Control s (X - X) x ε := by
    intro x _ i _
    rw [sub_self, show iteratedFDeriv ℝ i (0 : R n → R q) x = 0 from by
      rw [iteratedFDeriv_zero]; rfl]
    simpa using hε.le
  exact hsol (fun x _ => Reg.of_global hXsm) hzero hh hval hoff hsm

/-- Any `HasRegularCover n q` certificate implies `AllPointsOpen n q`. -/
theorem hasRegularCover_implies_allPointsOpen {n q : ℕ} (h : HasRegularCover n q) :
    AllPointsOpen n q := by
  obtain ⟨b, S, G, hne, hb, hcov⟩ := h
  exact higher_isometric_global_openness_of_cover hne hb hcov

/-- Any `IdealAvoids n q` witness (for `0 < q`) implies `HasRegularCover n q` and hence
`AllPointsOpen n q`. -/
theorem idealAvoids_implies_allPointsOpen {n q : ℕ} (hq : 0 < q) (h : IdealAvoids n q) :
    AllPointsOpen n q := by
  obtain ⟨b, hb, S, G, hne, _, hcov⟩ := Gromov.Curved.Poly.certificate_of hq (idealPsi2 n q) h
  exact higher_isometric_global_openness_of_cover hne hb hcov

-- ============================================================================
-- 4. Nonvacuous Concrete Smooth Example on ℝ² → ℝ⁹
-- ============================================================================

/-- Explicit quadratic smooth map `ℝ² → ℝ⁹`:
`x ↦ (x₀, x₁, ½ x₀², x₀ x₁, ½ x₁², 0, 0, 0, 0)` (the standard free 2-jet map). -/
def sampleMap29 (x : R 2) : R 9 :=
  ![x 0, x 1, (1 / 2 : ℝ) * x 0 ^ 2, x 0 * x 1, (1 / 2 : ℝ) * x 1 ^ 2, 0, 0, 0, 0]

lemma sampleMap29_smooth : ContDiff ℝ ∞ sampleMap29 := by
  refine contDiff_pi.mpr fun r => ?_
  fin_cases r <;> dsimp [sampleMap29]
  · exact contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0
  · exact contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1
  · exact contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).pow 2)
  · exact (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).mul (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1)
  · exact contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).pow 2)
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

private lemma d1_sampleMap29 (x : R 2) (i : Fin 2) :
    d1 i sampleMap29 x =
      if i = 0 then ![1, 0, x 0, x 1, 0, 0, 0, 0, 0]
      else ![0, 1, 0, x 0, x 1, 0, 0, 0, 0] := by
  have hproj (j : Fin 2) : HasFDerivAt (fun y : R 2 => y j) (ContinuousLinearMap.proj j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).hasFDerivAt
  have hpi : ∀ r : Fin 9,
      d1 i sampleMap29 x r =
        (if i = 0 then (![1, 0, x 0, x 1, 0, 0, 0, 0, 0] : R 9)
         else ![0, 1, 0, x 0, x 1, 0, 0, 0, 0]) r := by
    intro r
    have hcomp : d1 i sampleMap29 x r = fderiv ℝ (fun y => sampleMap29 y r) x (basisVector i) :=
      (HigherOrderPDE.MongeAmpere.d1_eval_coord
        (sampleMap29_smooth.differentiable (by simp) x) i r).symm
    rw [hcomp]
    fin_cases r <;> fin_cases i <;> dsimp [sampleMap29]
    · rw [(hproj 0).fderiv]; simp [basisVector]
    · rw [(hproj 0).fderiv]; simp [basisVector]
    · rw [(hproj 1).fderiv]; simp [basisVector]
    · rw [(hproj 1).fderiv]; simp [basisVector]
    · have h2 := ((hproj 0).pow 2).const_mul (1 / 2 : ℝ)
      rw [h2.fderiv]; simp [basisVector]
    · have h2 := ((hproj 0).pow 2).const_mul (1 / 2 : ℝ)
      rw [h2.fderiv]; simp [basisVector]
    · have h3 : HasFDerivAt (fun y : R 2 => y 0 * y 1) _ x := (hproj 0).mul (hproj 1)
      rw [h3.fderiv]; simp [basisVector]
    · have h3 : HasFDerivAt (fun y : R 2 => y 0 * y 1) _ x := (hproj 0).mul (hproj 1)
      rw [h3.fderiv]; simp [basisVector]
    · have h4 := ((hproj 1).pow 2).const_mul (1 / 2 : ℝ)
      rw [h4.fderiv]; simp [basisVector]
    · have h4 := ((hproj 1).pow 2).const_mul (1 / 2 : ℝ)
      rw [h4.fderiv]; simp [basisVector]
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
  exact funext hpi

private lemma d2_sampleMap29 (x : R 2) (i j : Fin 2) :
    d2 i j sampleMap29 x =
      if i = 0 ∧ j = 0 then ![0, 0, 1, 0, 0, 0, 0, 0, 0]
      else if i = 1 ∧ j = 1 then ![0, 0, 0, 0, 1, 0, 0, 0, 0]
      else ![0, 0, 0, 1, 0, 0, 0, 0, 0] := by
  have hproj (k : Fin 2) : HasFDerivAt (fun y : R 2 => y k) (ContinuousLinearMap.proj k) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) k).hasFDerivAt
  have hd1fn : d1 j sampleMap29 = fun y =>
      if j = 0 then ![1, 0, y 0, y 1, 0, 0, 0, 0, 0]
      else ![0, 1, 0, y 0, y 1, 0, 0, 0, 0] := funext fun y => d1_sampleMap29 y j
  have hd1sm : DifferentiableAt ℝ (d1 j sampleMap29) x :=
    ((HigherOrderPDE.Engine.reg_d1 (Reg.of_global sampleMap29_smooth (x := x)) j).atPt).differentiableAt
      (by simp)
  funext r
  have hcomp : d2 i j sampleMap29 x r =
      fderiv ℝ (fun y => d1 j sampleMap29 y r) x (basisVector i) :=
    (HigherOrderPDE.MongeAmpere.d1_eval_coord hd1sm i r).symm
  rw [hcomp, hd1fn]
  fin_cases i <;> fin_cases j <;> fin_cases r <;> dsimp
  all_goals first
    | (rw [(hproj 0).fderiv]; simp [basisVector])
    | (rw [(hproj 1).fderiv]; simp [basisVector])
    | simp

/-- Nonvacuous verification on `sampleMap29 : ℝ² → ℝ⁹`: at the origin `0`,
`Psi2 sampleMap29 0` has metric `I₂`, diagonal quartics `1`, mixed quartic `(0,0,1,1)`
equal to `2/3` (from `(1/3)(0 + 2·1²)`), odd mixed quartics `0`, and satisfies `ValidTarget2`. -/
theorem sampleMap29_psi2_at_zero :
    ContDiff ℝ ∞ sampleMap29 ∧
    ValidTarget2 (Psi2 sampleMap29 0) ∧
    (Psi2 sampleMap29 0).1 0 0 = 1 ∧
    (Psi2 sampleMap29 0).1 0 1 = 0 ∧
    (Psi2 sampleMap29 0).1 1 1 = 1 ∧
    (Psi2 sampleMap29 0).2 ![0, 0, 0, 0] = 1 ∧
    (Psi2 sampleMap29 0).2 ![0, 0, 0, 1] = 0 ∧
    (Psi2 sampleMap29 0).2 ![0, 0, 1, 1] = 2 / 3 ∧
    (Psi2 sampleMap29 0).2 ![0, 1, 1, 1] = 0 ∧
    (Psi2 sampleMap29 0).2 ![1, 1, 1, 1] = 1 := by
  refine ⟨sampleMap29_smooth, psi2_valid sampleMap29_smooth.contDiffAt,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ∑ r : Fin 9, d1 0 sampleMap29 0 r * d1 0 sampleMap29 0 r = 1
    simp [d1_sampleMap29, Fin.sum_univ_succ]
  · change ∑ r : Fin 9, d1 0 sampleMap29 0 r * d1 1 sampleMap29 0 r = 0
    simp [d1_sampleMap29, Fin.sum_univ_succ]
  · change ∑ r : Fin 9, d1 1 sampleMap29 0 r * d1 1 sampleMap29 0 r = 1
    simp [d1_sampleMap29, Fin.sum_univ_succ]
  · change (1 / 3 : ℝ) *
      ((∑ r : Fin 9, d2 0 0 sampleMap29 0 r * d2 0 0 sampleMap29 0 r) +
       (∑ r : Fin 9, d2 0 0 sampleMap29 0 r * d2 0 0 sampleMap29 0 r) +
       (∑ r : Fin 9, d2 0 0 sampleMap29 0 r * d2 0 0 sampleMap29 0 r)) = 1
    simp [d2_sampleMap29, Fin.sum_univ_succ]; norm_num
  · change (1 / 3 : ℝ) *
      ((∑ r : Fin 9, d2 0 0 sampleMap29 0 r * d2 0 1 sampleMap29 0 r) +
       (∑ r : Fin 9, d2 0 0 sampleMap29 0 r * d2 0 1 sampleMap29 0 r) +
       (∑ r : Fin 9, d2 0 1 sampleMap29 0 r * d2 0 0 sampleMap29 0 r)) = 0
    simp [d2_sampleMap29, Fin.sum_univ_succ]
  · change (1 / 3 : ℝ) *
      ((∑ r : Fin 9, d2 0 0 sampleMap29 0 r * d2 1 1 sampleMap29 0 r) +
       (∑ r : Fin 9, d2 0 1 sampleMap29 0 r * d2 0 1 sampleMap29 0 r) +
       (∑ r : Fin 9, d2 0 1 sampleMap29 0 r * d2 0 1 sampleMap29 0 r)) = 2 / 3
    simp [d2_sampleMap29, Fin.sum_univ_succ]; norm_num
  · change (1 / 3 : ℝ) *
      ((∑ r : Fin 9, d2 0 1 sampleMap29 0 r * d2 1 1 sampleMap29 0 r) +
       (∑ r : Fin 9, d2 0 1 sampleMap29 0 r * d2 1 1 sampleMap29 0 r) +
       (∑ r : Fin 9, d2 0 1 sampleMap29 0 r * d2 1 1 sampleMap29 0 r)) = 0
    simp [d2_sampleMap29, Fin.sum_univ_succ]
  · change (1 / 3 : ℝ) *
      ((∑ r : Fin 9, d2 1 1 sampleMap29 0 r * d2 1 1 sampleMap29 0 r) +
       (∑ r : Fin 9, d2 1 1 sampleMap29 0 r * d2 1 1 sampleMap29 0 r) +
       (∑ r : Fin 9, d2 1 1 sampleMap29 0 r * d2 1 1 sampleMap29 0 r)) = 1
    simp [d2_sampleMap29, Fin.sum_univ_succ]; norm_num

#print axioms threshold_two
#print axioms slot2_card_two
#print axioms psi2_three_metric_components
#print axioms psi2_five_quartic_components
#print axioms psi2_quartic_full_symmetrization
#print axioms allPointsOpen_implies_fixed_point
#print axioms allPointsOpen_unpack
#print axioms hasRegularCover_implies_allPointsOpen
#print axioms idealAvoids_implies_allPointsOpen
#print axioms sampleMap29_psi2_at_zero

end HigherOrderPDE.HigherIsometric.AllDimensions.StatementAudit
end
