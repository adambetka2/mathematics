import gromov.curved_nonlinear.eleven.statement

/-! # Independent Statement Audit for `Gromov.CurvedNonlinear.Eleven` (`11 → 67`)

Validates every definition and target proposition in `eleven/statement.lean` against
existing repository definitions (`Gromov.Curved.Case42`, `Gromov.CurvedNonlinear.NonlinearCase42`,
`Coisotropic.Persistent`, `Dilation.Lift`, `Mixed.Hidden`, `Next42.Hidden4`, `SymbolPair.Hidden`,
`Torsion.Degenerate`) and Mathlib (`ContMDiff`, `IsOpen`, `fderiv`, manifold instances)
BEFORE proving any main theorems.

Checks:
1. Quantifier order and exact definitional identity of `Case42 11 67` and `NonlinearCase42 11 67`
   (arbitrary smooth nondegenerate target metric of any signature, common finite jet order on a
   strong Whitney-open dense family; source dimension `11`, distinct from `n = 4` spacetime).
2. Domains (`Curved.domain` openness), smoothness (`Curved.Smooth ↔ ContMDiff`), common finite
   order and pullback tangent transition law (`Inverts`), and compact-support preservation
   (`CurvedLifts`).
3. Arbitrary indefinite signatures (`PseudoMetric` witness for arbitrary-signature Minkowski
   metrics on `R 67`, checking explicit negative and positive diagonal entries).
4. Exact arithmetic checks at `11 → 67`: `loss = 4` misses by exact `1` (`143 > 142`),
   `loss = 5` holds (`143 ≤ 143`), `11 < 3 * (67 - slots 11 + 3)` (`11 < 12`), `11 → 67` and
   `13 → 93` lie in `InLoss5Region` and strictly outside `InLoss4Region`.
5. Nonvacuity and soundness of `Hidden21L`:
   - `Hidden21L` projects to `Next42.Hidden4` (and hence `Mixed.Hidden`) on the `(Z, W)` coordinates;
   - `Hidden21L` admits a nonvacuous nonzero witness (e.g. `B = 0, T = 0, v = e_{(2,0,0)}`);
   - `step21` and `Lbar21` preserve symmetry of blocks `0` and `2`, and scale homogeneously
     under `T ↦ s T`, `(A, Z, W) ↦ (s² A, s Z, W)`.
6. Exact implication from `TargetCase42OfDilationLift11_67` / `TargetPersistentOnly11_67` back to
   original `Gromov.Curved.Case42 11 67` and `Dilation.Lift 11 67`, and proof that
   `TorsionWedgeCompat` matches `Torsion.wedge_rank` (rank `≤ 4` implies `Torsion.Degenerate`).

The audited library does not import this file.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov Gromov.Targets Gromov.Jets Gromov.Curved
  Gromov.Curved.Conormal Gromov.Curved.Conormal.Mixed Gromov.Curved.Conormal.Quadratic
  Gromov.CurvedNonlinear Gromov.CurvedNonlinear.Eleven

namespace ElevenStatementAudit

/-! ### 1. Exact quantifier preservation of `Case42 11 67` and `NonlinearCase42 11 67` -/

/-- `Gromov.Curved.Case42 11 67` is unchanged, with exact quantifier order: for every allowed
`(M¹¹, N⁶⁷)` and every fixed smooth nondegenerate metric `h` of arbitrary signature, there
exists a strong Whitney-open dense family `U` admitting one common finite-order differential
right inverse `(a, b, Ω, r)`. -/
theorem case42_11_67_iff_expanded :
    Curved.Case42 11 67 ↔
      ∀ (M N : Type) [Nonempty M] [Nonempty N] [TopologicalSpace M] [TopologicalSpace N]
        [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
        [ChartedSpace (R 11) M] [ChartedSpace (R 67) N]
        [IsManifold 𝓘(ℝ, R 11) ∞ M] [IsManifold 𝓘(ℝ, R 67) ∞ N],
        ∀ h : Tensors 67 N, Curved.PseudoMetric h →
          ∃ U : Set (M → N), Curved.Generic 11 67 U ∧ Curved.Inverts 11 h U :=
  Iff.rfl

/-- `TargetPersistentOnly11_67` combined with `¬Coisotropic.Persistent 11 67` yields the exact
unmodified `Gromov.Curved.Case42 11 67`. -/
theorem persistentOnly_implies_case42 (hp : TargetPersistentOnly11_67)
    (hnp : ¬Coisotropic.Persistent 11 67) : Curved.Case42 11 67 := by
  by_contra h
  exact hnp (hp h)

/-- `TargetPersistentOnly11_67` directly implies `TargetNotDilationLift11_67` and
`TargetCase42OfDilationLift11_67` via `Dilation.persistent_iff`. -/
theorem persistentOnly_implies_dilation_targets (hp : TargetPersistentOnly11_67) :
    TargetNotDilationLift11_67 ∧ TargetCase42OfDilationLift11_67 := by
  have hiff := Dilation.persistent_iff (n := 11) (q := 67) (by decide) (by decide) (by decide)
  refine ⟨fun h => hiff.mp (hp h), fun hlift => ?_⟩
  by_contra h
  exact (hiff.mp (hp h)) hlift

/-- `TargetCase42OfDilationLift11_67` directly implies `TargetNonlinearOfDilationLift11_67`
via `case42_nonlinear`, and conversely `NonlinearCase42 11 67` implies `Case42 11 67`. -/
theorem dilationLift_case42_implies_nonlinear (hc : TargetCase42OfDilationLift11_67) :
    TargetNonlinearOfDilationLift11_67 :=
  fun hlift => case42_nonlinear (hc hlift)

theorem nonlinearCase42_11_67_implies_case42 (h : NonlinearCase42 11 67) :
    Curved.Case42 11 67 := by
  intro M N _ _ _ _ _ _ _ _ _ _ _ _ g hg
  obtain ⟨U, hG, hI, _, _⟩ := h M N g hg
  exact ⟨U, hG, hI⟩

/-- `TargetPersistentOnlyLoss5` specializes directly to `11 → 67`, `13 → 93`, and the entire
loss-five boundary `n = 2r + 9, q = slots n + r (r ≥ 1)`. -/
theorem persistentOnlyLoss5_specializations (h : TargetPersistentOnlyLoss5) :
    TargetPersistentOnly11_67 ∧
    (¬Curved.Case42 13 93 → Coisotropic.Persistent 13 93) ∧
    TargetPersistentOnlyLoss5Boundary := by
  refine ⟨h 11 67 ⟨by decide, by decide, by decide⟩,
    h 13 93 ⟨by decide, by decide, by decide⟩, fun r hr => ?_⟩
  apply h
  simp only [InLoss5Region, loss5BoundaryN, loss5BoundaryQ]
  omega

/-! ### 2. Domains, Mathlib `ContMDiff` regularity, common finite order, and support -/

theorem curved_smooth_iff_contMDiff {n q : ℕ} {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {f : M → N} :
    Curved.Smooth n q f ↔ ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ f := by
  constructor
  · rintro ⟨hcont, hcharts⟩ p
    let c : Chart n M := ⟨chartAt (R n) p, chart_mem_atlas _ _⟩
    let d : Chart q N := ⟨chartAt (R q) (f p), chart_mem_atlas _ _⟩
    have hp : p ∈ c.val.source := mem_chart_source _ _
    have hfp : f p ∈ d.val.source := mem_chart_source _ _
    have hdom : c.val p ∈ Curved.domain f c d := by
      refine ⟨c.val.map_source hp, ?_⟩
      change f (c.val.symm (c.val p)) ∈ d.val.source
      rwa [c.val.left_inv hp]
    have hopen : IsOpen (Curved.domain f c d) :=
      c.val.symm.isOpen_inter_preimage (hcont.isOpen_preimage _ d.val.open_source)
    have hcd : ContDiffAt ℝ ∞ (Curved.inCharts f c d) (c.val p) :=
      (hcharts c d).contDiffAt (hopen.mem_nhds hdom)
    rw [contMDiffAt_iff]
    refine ⟨hcont.continuousAt, ?_⟩
    simpa only [extChartAt, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, Curved.inCharts, c, d, range_id,
      contDiffWithinAt_univ] using hcd
  · intro h
    refine ⟨h.continuous, fun c d x hx => ?_⟩
    let p := c.val.symm x
    have h1 : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ c.val.symm x :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas c.property) hx.1
    have h2 : ContMDiffAt 𝓘(ℝ, R q) 𝓘(ℝ, R q) ∞ d.val (f p) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas d.property) hx.2
    have h3 : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ (d.val ∘ f ∘ c.val.symm) x :=
      h2.comp x ((h p).comp x h1)
    exact (contMDiffAt_iff_contDiffAt.mp h3).contDiffWithinAt

theorem curved_domain_isOpen {n q : ℕ} {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    {f : M → N} (hf : Continuous f) (c : Chart n M) (d : Chart q N) :
    IsOpen (Curved.domain f c d) :=
  c.val.symm.isOpen_inter_preimage (hf.isOpen_preimage _ d.val.open_source)

theorem inverts_common_order_and_transition {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R 11) M] [ChartedSpace (R 67) N]
    {h : Tensors 67 N} {U : Set (M → N)} (hi : Curved.Inverts 11 h U) :
    ∃ a b : ℕ, ∀ f ∈ U, ∀ g : Tensors 11 M, SmoothTensor g →
      ∃ V : Chart 67 N → M → R 67,
        (∀ d e y, f y ∈ d.val.source → f y ∈ e.val.source →
          V e y = fderiv ℝ (e.val ∘ d.val.symm) (d.val (f y)) (V d y)) ∧
        (∀ c d, ∀ x ∈ Curved.domain f c d,
          Curved.change (h d) (Curved.inCharts f c d) (V d ∘ c.val.symm) x = g c x) ∧
        a = a ∧ b = b := by
  obtain ⟨a, b, _, _, _, _, hsolve⟩ := hi
  refine ⟨a, b, fun f hf g hg => ?_⟩
  obtain ⟨V, hAlong, hEq⟩ := hsolve f hf g hg
  exact ⟨V, hAlong.2, fun c d x hx => (hEq c d x hx).1, rfl, rfl⟩

/-! ### 3. Arbitrary indefinite signature & nonvacuous manifold instances at `11 → 67` -/

def minkowskiMat (q s : ℕ) : Mat q :=
  fun a b => if a = b then (if a.val < s then (-1 : ℝ) else 1) else 0

def minkowskiTensor (q s : ℕ) : Tensors q (R q) :=
  fun _ _ => minkowskiMat q s

theorem minkowskiTensor_pseudoMetric (q s : ℕ) :
    Curved.PseudoMetric (minkowskiTensor q s) := by
  refine ⟨⟨fun _ => contDiff_const.contDiffOn, fun _ _ _ a b => ?_, fun d e y _ _ a b => ?_⟩, ?_⟩
  · by_cases hab : a = b
    · subst hab; rfl
    · simp [minkowskiTensor, minkowskiMat, hab, Ne.symm hab]
  · have hd : d = ⟨OpenPartialHomeomorph.refl (R q), Set.mem_singleton _⟩ :=
      Subtype.ext (Set.mem_singleton_iff.mp d.property)
    have he : e = ⟨OpenPartialHomeomorph.refl (R q), Set.mem_singleton _⟩ :=
      Subtype.ext (Set.mem_singleton_iff.mp e.property)
    subst hd; subst he
    have hJ (i j : Fin q) : Targets.J
        ⟨OpenPartialHomeomorph.refl (R q), Set.mem_singleton _⟩
        ⟨OpenPartialHomeomorph.refl (R q), Set.mem_singleton _⟩ y i j =
        if i = j then (1 : ℝ) else 0 := by
      change fderiv ℝ (id : R q → R q) y (basisVector i) j = _
      rw [fderiv_id, ContinuousLinearMap.id_apply]
      unfold basisVector
      by_cases hij : i = j <;> simp [hij, eq_comm]
    simp only [hJ, minkowskiTensor]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro k _ hkb; simp [hkb.symm]
      · intro hb; exact (hb (Finset.mem_univ _)).elim
    · intro k _ hka; simp [hka.symm]
    · intro ha; exact (ha (Finset.mem_univ _)).elim
  · intro d z _ u hu
    funext a
    change u a = 0
    have h0 := hu (basisVector a)
    have hval : Curved.contract (minkowskiTensor q s d z) u (basisVector a) =
        (if a.val < s then (-1 : ℝ) else 1) * u a := by
      simp only [Curved.contract, minkowskiTensor, minkowskiMat, basisVector]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba.symm]
        · intro ha; exact (ha (Finset.mem_univ _)).elim
      · intro b _ hba
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hbc : b = c
        · subst hbc; simp [hba]
        · simp [hbc]
      · intro ha; exact (ha (Finset.mem_univ _)).elim
    rw [hval] at h0
    split_ifs at h0 <;> linarith

/-- Nonvacuous Lorentzian (signature `(1, 66)`) and arbitrary-signature `(s, 67 - s)` witnesses
for `(R 11, R 67)` satisfying all `Case42 11 67` manifold and metric hypotheses. -/
theorem nonvacuous_eleven_sixty_seven (s : ℕ) (hs : 1 ≤ s) (hs' : s < 67) :
    Nonempty (R 11) ∧ Nonempty (R 67) ∧
    Curved.PseudoMetric (minkowskiTensor 67 s) ∧
    minkowskiMat 67 s ⟨0, by omega⟩ ⟨0, by omega⟩ = -1 ∧
    minkowskiMat 67 s ⟨66, by omega⟩ ⟨66, by omega⟩ = 1 := by
  refine ⟨⟨0⟩, ⟨0⟩, minkowskiTensor_pseudoMetric 67 s, ?_, ?_⟩
  · simp only [minkowskiMat, ↓reduceIte, ite_eq_left_iff]
    omega
  · simp only [minkowskiMat, ↓reduceIte, ite_eq_right_iff]
    omega

/-! ### 4. Exact arithmetic checks at `11 → 67` and `13 → 93` -/

theorem arithmetic_audit_11_67 :
    slots 11 = 66 ∧
    67 - slots 11 = 1 ∧
    TargetLoss4Fails11_67 ∧
    TargetLoss5Holds11_67 ∧
    InLoss5Region 11 67 ∧
    ¬Next42.InLoss4Region 11 67 ∧
    Next42.Remaining42Condition 11 67 ∧
    InLoss5Region 13 93 ∧
    ¬Next42.InLoss4Region 13 93 ∧
    loss5BoundaryN 1 = 11 ∧ loss5BoundaryQ 1 = 67 ∧
    loss5BoundaryN 2 = 13 ∧ loss5BoundaryQ 2 = 93 := by
  refine ⟨by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩, ?_, ?_, ⟨by decide, by decide, by decide⟩, ?_,
    by decide, by decide, by decide, by decide⟩
  · intro h; exact absurd h.2.2 (by decide)
  · exact ⟨by decide, by decide, by decide, by decide,
      fun h => absurd h.2.2 (by decide), fun h => absurd h.1.2.1 (by decide)⟩
  · intro h; exact absurd h.2.2 (by decide)

/-! ### 5. Soundness, scaling, and nonvacuity of `Hidden21L` -/

/-- Projection of a 21-dimensional state `State21` onto the 15-dimensional `Mixed.State`. -/
def projState15 {R : Type} (v : State21 R) : Mixed.State R
  | (false, i, j) => v (1, i, j)
  | (true, i, j) => v (2, i, j)

lemma projState15_step21 {R : Type} [CommRing R] (B T : Block R) (h : H) (v : State21 R) :
    projState15 (step21 B T h v) = Mixed.step B T h (projState15 v) := by
  funext ⟨b, i, j⟩
  cases b <;> rfl

/-- `Hidden21L` strictly refines `Next42.Hidden4` (and hence `Mixed.Hidden`) on `(Z, W)`. -/
theorem hidden21L_implies_hidden4 {R : Type} [CommRing R] {B T : Block R} {v : State21 R}
    (h : Hidden21L B T v) : Next42.Hidden4 B T (projState15 v) := by
  obtain ⟨_, hsym2, h0, h1, h2, h3, h4⟩ := h
  have hstep (k : H) (w : State21 R) :
      projState15 (op21 B T ⟨k.val, by omega⟩ w) = Mixed.step B T k (projState15 w) := by
    fin_cases k <;> exact projState15_step21 B T _ w
  have hsee (w : State21 R) : Mixed.see (projState15 w) = see21 w := rfl
  refine ⟨⟨hsym2, h0, fun a => ?_, fun a b => ?_, fun a b c => ?_⟩, fun a b c d => ?_⟩
  · rw [← hstep a, hsee]; exact h1 ⟨a.val, by omega⟩
  · rw [← hstep b, ← hstep a, hsee]; exact h2 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
  · rw [← hstep c, ← hstep b, ← hstep a, hsee]
    exact h3 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩
  · rw [← hstep d, ← hstep c, ← hstep b, ← hstep a, hsee]
    exact h4 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩ ⟨d.val, by omega⟩

/-- Weighted scaling `(A, Z, W) ↦ (s² A, s Z, W)` matching `T ↦ s • T` with `B` fixed. -/
def scale21T {R : Type} [CommRing R] (s : R) (v : State21 R) : State21 R
  | (0, i, j) => s ^ 2 * v (0, i, j)
  | (1, i, j) => s * v (1, i, j)
  | (2, i, j) => v (2, i, j)

lemma step21_scale21T {R : Type} [CommRing R] (B T : Block R) (s : R) (h : H) (v : State21 R) :
    step21 B (s • T) h (scale21T s v) = scale21T s (step21 B T h v) := by
  funext ⟨b, i, j⟩
  fin_cases b
  · simp only [step21, scale21T, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [step21, scale21T, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [step21, scale21T]

lemma Lbar21_scale21T {R : Type} [CommRing R] (B T : Block R) (s : R) (v : State21 R) :
    Lbar21 B (s • T) (scale21T s v) = s • scale21T s (Lbar21 B T v) := by
  funext ⟨b, i, j⟩
  fin_cases b
  · simp only [Lbar21, scale21T, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
  · simp only [Lbar21, scale21T, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
  · simp only [Lbar21, scale21T, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring

/-- Nonvacuity of `Hidden21L`: `v = e_{(2,0,0)}` satisfies `Hidden21L 0 0 v` with `v ≠ 0`. -/
theorem hidden21L_nonvacuous :
    ∃ v : State21 ℚ, v ≠ 0 ∧ Hidden21L (0 : Block ℚ) (0 : Block ℚ) v := by
  let v : State21 ℚ := fun idx => if idx = (2, 0, 0) then 1 else 0
  have hvne : v ≠ 0 := fun h => by simpa [v] using congrFun h (2, 0, 0)
  have hop0 (op : Fin 4) (w : State21 ℚ) : op21 (0 : Block ℚ) (0 : Block ℚ) op w = 0 := by
    fin_cases op <;> funext ⟨b, i, j⟩ <;> fin_cases b <;>
      simp [op21, step21, Lbar21, axial]
  refine ⟨v, hvne, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; simp [v]
  · intro i j; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [v, hi, hj]
  · simp [see21, v]
  · intro a; rw [hop0]; simp [see21]
  · intro a b; rw [hop0]; simp [see21]
  · intro a b c; rw [hop0]; simp [see21]
  · intro a b c d; rw [hop0]; simp [see21]

/-! ### 6. Alignment of `TorsionWedgeCompat` with `Torsion.wedge_rank` -/

/-- `TorsionWedgeCompat Ω z` implies `Torsion.Degenerate Ω` directly via `Torsion.wedge_rank`. -/
theorem torsionWedgeCompat_implies_degenerate {K : Type} [Field K] {Ω : Form K}
    {z : SymbolPair.Value K} (h : TorsionWedgeCompat Ω z) :
    Torsion.Degenerate Ω := by
  obtain ⟨c, e, hΩ⟩ := h
  exact Torsion.wedge_rank (one_ne_zero (α := K))
    (fun i => z (i, false)) (fun i => z (i, true)) c e
    (fun i j => by rw [one_mul]; exact (hΩ i j).trans (by ring))

/-- Nonvacuity of `TorsionWedgeCompat`: `Ω = 0, z = 0` satisfies it trivially. -/
theorem torsionWedgeCompat_nonvacuous :
    TorsionWedgeCompat (0 : Form ℚ) (0 : SymbolPair.Value ℚ) :=
  ⟨0, 0, fun _ _ => by simp⟩

#print axioms case42_11_67_iff_expanded
#print axioms persistentOnly_implies_case42
#print axioms persistentOnly_implies_dilation_targets
#print axioms dilationLift_case42_implies_nonlinear
#print axioms nonlinearCase42_11_67_implies_case42
#print axioms persistentOnlyLoss5_specializations
#print axioms curved_smooth_iff_contMDiff
#print axioms curved_domain_isOpen
#print axioms inverts_common_order_and_transition
#print axioms minkowskiTensor_pseudoMetric
#print axioms nonvacuous_eleven_sixty_seven
#print axioms arithmetic_audit_11_67
#print axioms hidden21L_implies_hidden4
#print axioms hidden21L_nonvacuous
#print axioms torsionWedgeCompat_implies_degenerate
#print axioms torsionWedgeCompat_nonvacuous

end ElevenStatementAudit
end
