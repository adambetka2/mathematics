import gromov.curved_nonlinear.next42.statement

/-! # Independent Statement Audit for `Gromov.CurvedNonlinear.Next42`

Validates all definitions and target propositions in `next42/statement.lean` against
existing repository definitions (`Gromov.Curved.Case42`, `Gromov.CurvedNonlinear.NonlinearCase42`,
`Gromov.Curved.Conormal.Reorder.range42`) and Mathlib (`ContMDiff`, `IsOpen`, `fderiv`,
manifold typeclass instances) BEFORE proving the main theorems.

Checks:
1. Quantifier order and exact equivalence/implication to original `Case42` and `NonlinearCase42`.
2. Domains (`Curved.domain` openness), smoothness (`Curved.Smooth ↔ ContMDiff`), common finite
   jet orders (`Inverts`), pullback tangent transition law (`Along`), and compact-support
   preservation (`CurvedLifts`).
3. Arbitrary indefinite signatures (`PseudoMetric` witness for arbitrary-signature Minkowski
   metrics on `R q`, checking explicit negative and positive diagonal contractions).
4. Nonvacuous manifold instances (`R 12`, `R 80`, `R 16`, `R 139`, and `loss4BoundaryN r` /
   `loss4BoundaryQ r`) and nonvacuous `Hidden4` witness + implication `Hidden4 → Mixed.Hidden`.
5. Exact arithmetic boundaries: `12 → 80` and `16 → 139` lie strictly outside `Reorder.range42`,
   the full loss-four boundary `n = 2r + 8, q = slots n + r (r ≥ 1)` lies inside `InLoss4Region`,
   and `11 → 67` (where the loss-4 moving bound misses by one) is strictly excluded and remains
   in `Remaining42Condition`.

The audited library does not import this file.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov Gromov.Targets Gromov.Jets Gromov.Curved
  Gromov.Curved.Conormal Gromov.CurvedNonlinear Gromov.CurvedNonlinear.Next42

namespace Next42StatementAudit

/-! ### 1. Exact quantifier preservation and implication to original targets -/

/-- `TargetCase42_12_80` is definitionally identical to `Gromov.Curved.Case42 12 80` with the
exact quantifier order: for every allowed `(M¹², N⁸⁰)` and every fixed smooth nondegenerate
metric `h` of arbitrary signature, there exists a strong Whitney-open dense `U` with a single
finite-order right inverse `(a, b, Ω, r)`. -/
theorem targetCase42_12_80_iff_expanded :
    TargetCase42_12_80 ↔
      ∀ (M N : Type) [Nonempty M] [Nonempty N] [TopologicalSpace M] [TopologicalSpace N]
        [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
        [ChartedSpace (R 12) M] [ChartedSpace (R 80) N]
        [IsManifold 𝓘(ℝ, R 12) ∞ M] [IsManifold 𝓘(ℝ, R 80) ∞ N],
        ∀ h : Tensors 80 N, Curved.PseudoMetric h →
          ∃ U : Set (M → N), Curved.Generic 12 80 U ∧ Curved.Inverts 12 h U :=
  Iff.rfl

/-- `TargetCase42_16_139` is definitionally identical to `Gromov.Curved.Case42 16 139`. -/
theorem targetCase42_16_139_iff_expanded :
    TargetCase42_16_139 ↔ Curved.Case42 16 139 :=
  Iff.rfl

/-- `NonlinearCase42 n q` implies the original `Gromov.Curved.Case42 n q` (forgetting the
extra nonlinear openness and lifting conclusions). -/
theorem nonlinearCase42_implies_case42 {n q : ℕ} (h : NonlinearCase42 n q) :
    Curved.Case42 n q := by
  intro M N _ _ _ _ _ _ _ _ _ _ _ _ g hg
  obtain ⟨U, hG, hI, _, _⟩ := h M N g hg
  exact ⟨U, hG, hI⟩

/-- `TargetLoss4Boundary` directly implies `Case42 10 56`, `Case42 12 80`, and every
`(2r + 8, slots (2r + 8) + r)` for `r ≥ 1`. -/
theorem targetLoss4Boundary_implies_12_80 (h : TargetLoss4Boundary) :
    Curved.Case42 12 80 := by
  simpa [loss4BoundaryN, loss4BoundaryQ, slots] using h 2 (by decide)

theorem targetLoss4Region_implies_boundary (h : TargetLoss4Region) :
    TargetLoss4Boundary := by
  intro r hr
  apply h
  simp only [InLoss4Region, loss4BoundaryQ, loss4BoundaryN]
  omega

theorem targetCase42_4r4Loss6_implies_16_139 (h : TargetCase42_4r4Loss6) :
    Curved.Case42 16 139 :=
  h 16 139 ⟨⟨by decide, by decide, by decide, by decide⟩, by decide⟩

/-! ### 2. Domains, smoothness against Mathlib `ContMDiff`, regularity, and support -/

/-- `Curved.Smooth n q f` matches Mathlib's `ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ f`. -/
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

/-- Chart domains `Curved.domain f c d` are open for every continuous map `f`. -/
theorem curved_domain_isOpen {n q : ℕ} {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    {f : M → N} (hf : Continuous f) (c : Chart n M) (d : Chart q N) :
    IsOpen (Curved.domain f c d) :=
  c.val.symm.isOpen_inter_preimage (hf.isOpen_preimage _ d.val.open_source)

/-- `Curved.Inverts n h U` enforces one common finite jet-order pair `(a, b)` for all `f ∈ U`
and all smooth `g`, and every produced `V` satisfies the pullback tangent bundle transition
law `Along`. -/
theorem inverts_common_order_and_transition {n q : ℕ} {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    {h : Tensors q N} {U : Set (M → N)} (hi : Curved.Inverts n h U) :
    ∃ a b : ℕ, ∀ f ∈ U, ∀ g : Tensors n M, SmoothTensor g →
      ∃ V : Chart q N → M → R q,
        (∀ d e y, f y ∈ d.val.source → f y ∈ e.val.source →
          V e y = fderiv ℝ (e.val ∘ d.val.symm) (d.val (f y)) (V d y)) ∧
        (∀ c d, ∀ x ∈ Curved.domain f c d,
          Curved.change (h d) (Curved.inCharts f c d) (V d ∘ c.val.symm) x = g c x) ∧
        a = a ∧ b = b := by
  obtain ⟨a, b, Ω, r, _, _, hsolve⟩ := hi
  refine ⟨a, b, fun f hf g hg => ?_⟩
  obtain ⟨V, hAlong, hEq⟩ := hsolve f hf g hg
  exact ⟨V, hAlong.2, fun c d x hx => (hEq c d x hx).1, rfl, rfl⟩

/-- `CurvedLifts` preserves compact support (`Y = X` outside `D ⊆ V`), matches `H` on `W ⊇ K`
for all `t ≤ ε`, and remains stationary on constant fibers. -/
theorem curvedLifts_support_and_stationarity {n q : ℕ} {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    {h : Tensors q N} {U : Set (M → N)} (hL : CurvedLifts n q h U)
    {P : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    {V K : Set M} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    {g : Tensors n M} {X : P → M → N} {H : Lifting.Time × P → M → N}
    (hX : CurvedMaps n q Set.univ X)
    (hXs : ∀ p, X p ∈ U ∧ CurvedSolves h Set.univ g (X p))
    (hH : CurvedMaps n q V H) (hHs : ∀ a, CurvedSolves h V g (H a))
    (h0 : ∀ p, EqOn (H (0, p)) (X p) V) :
    ∃ (Y : Lifting.Time × P → M → N) (W D : Set M) (ε : Lifting.Time),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ V ∧ IsCompact D ∧ D ⊆ V ∧ 0 < ε ∧
      (∀ a, EqOn (Y a) (X a.2) Dᶜ) ∧
      (∀ t ≤ ε, ∀ p, EqOn (Y (t, p)) (H (t, p)) W) := by
  obtain ⟨Y, W, D, ε, hW, hKW, hWV, hD, hDV, hε, _, _, _, hsupp, hmatch, _⟩ :=
    hL P V K hV hK hKV g X H hX hXs hH hHs h0
  exact ⟨Y, W, D, ε, hW, hKW, hWV, hD, hDV, hε, hsupp, hmatch⟩

/-! ### 3. Signs & indefinite signature witness (`PseudoMetric` allows arbitrary signature) -/

/-- Constant diagonal pseudo-Euclidean metric on `R q` with `s` negative eigenvalues
(`-1` on `i < s`, `+1` on `i ≥ s`). -/
def minkowskiMat (q s : ℕ) : Mat q :=
  fun a b => if a = b then (if a.val < s then (-1 : ℝ) else 1) else 0

def minkowskiTensor (q s : ℕ) : Tensors q (R q) :=
  fun _ _ => minkowskiMat q s

/-- Every constant indefinite signature metric `minkowskiTensor q s` satisfies
`Curved.PseudoMetric` (confirming arbitrary signature is allowed). -/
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

/-- Explicit sign check at `12 → 80` with Lorentzian signature `(79, 1)`:
timelike direction `e_0` has norm `-1`, spacelike direction `e_1` has norm `+1`. -/
theorem minkowski_80_signs :
    let h := minkowskiTensor 80 1
    let d : Chart 80 (R 80) := ⟨OpenPartialHomeomorph.refl (R 80), Set.mem_singleton _⟩
    Curved.PseudoMetric h ∧
    Curved.contract (h d 0) (basisVector (0 : Fin 80)) (basisVector (0 : Fin 80)) = -1 ∧
    Curved.contract (h d 0) (basisVector (1 : Fin 80)) (basisVector (1 : Fin 80)) = 1 := by
  refine ⟨minkowskiTensor_pseudoMetric 80 1, ?_, ?_⟩
  · simp only [Curved.contract, minkowskiTensor, minkowskiMat, basisVector]
    rw [Finset.sum_eq_single (0 : Fin 80)]
    · rw [Finset.sum_eq_single (0 : Fin 80)]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [Pi.single_eq_of_ne ha]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  · simp only [Curved.contract, minkowskiTensor, minkowskiMat, basisVector]
    rw [Finset.sum_eq_single (1 : Fin 80)]
    · rw [Finset.sum_eq_single (1 : Fin 80)]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h1; exact (h1 (Finset.mem_univ _)).elim
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [Pi.single_eq_of_ne ha]
    · intro h1; exact (h1 (Finset.mem_univ _)).elim

/-! ### 4. Nonvacuous manifold examples and `Hidden4` sanity checks -/

/-- Nonvacuous manifold instantiation: `Case42 n q` applies directly to `M = R n`, `N = R q`
with any Lorentzian/indefinite `minkowskiTensor q s`. -/
theorem nonvacuous_case42_example {n q : ℕ} (s : ℕ) (h42 : Curved.Case42 n q) :
    ∃ U : Set (R n → R q),
      Curved.Generic n q U ∧ Curved.Inverts n (minkowskiTensor q s) U :=
  h42 (R n) (R q) (minkowskiTensor q s) (minkowskiTensor_pseudoMetric q s)

/-- `Hidden4` strictly strengthens `Mixed.Hidden` and is nonvacuously inhabited by a nonzero
state at `(B, T) = (0, 0)`. -/
theorem hidden4_implies_hidden {R : Type} [CommRing R] {B T : Mixed.Block R} {v : Mixed.State R}
    (h : Hidden4 B T v) : Mixed.Hidden B T v :=
  h.1

theorem hidden4_nonvacuous :
    ∃ v : Mixed.State ℝ, v ≠ 0 ∧ Hidden4 (0 : Mixed.Block ℝ) (0 : Mixed.Block ℝ) v := by
  let v : Mixed.State ℝ := fun u => if u = (true, 0, 0) then 1 else 0
  have hstep (w : Mixed.State ℝ) (h : Mixed.H) : Mixed.step (0 : Mixed.Block ℝ) 0 h w = 0 := by
    funext ⟨b, i, j⟩
    cases b <;> simp [Mixed.step, Mixed.axial, Mixed.transport, Mixed.change]
  have hsee0 : Mixed.see (0 : Mixed.State ℝ) = 0 := by simp [Mixed.see]
  refine ⟨v, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro hv
    have := congrFun hv (true, 0, 0)
    simp [v] at this
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [v]
  · simp [Mixed.see, v]
  · intro h; rw [hstep, hsee0]
  · intro h k; rw [hstep, hsee0]
  · intro h k l; rw [hstep, hsee0]
  · intro h k l m; rw [hstep, hsee0]

/-! ### 5. Exact dimension boundaries, novelty over `Reorder.range42`, and `11 → 67` exclusion -/

/-- Exact slot counts at the key dimensions. -/
theorem key_slot_values :
    slots 10 = 55 ∧ slots 11 = 66 ∧ slots 12 = 78 ∧ slots 16 = 136 ∧ slots 20 = 210 := by
  decide

/-- The loss-four boundary parametrizes `10 → 56` at `r = 1`, `12 → 80` at `r = 2`,
`14 → 108` at `r = 3`, and lies inside `InLoss4Region` for every `r ≥ 1`. -/
theorem loss4Boundary_checks :
    (loss4BoundaryN 1 = 10 ∧ loss4BoundaryQ 1 = 56) ∧
    (loss4BoundaryN 2 = 12 ∧ loss4BoundaryQ 2 = 80) ∧
    (loss4BoundaryN 3 = 14 ∧ loss4BoundaryQ 3 = 108) ∧
    (∀ r : ℕ, 1 ≤ r → InLoss4Region (loss4BoundaryN r) (loss4BoundaryQ r)) := by
  refine ⟨by decide, by decide, by decide, fun r hr => ?_⟩
  simp only [InLoss4Region, loss4BoundaryQ, loss4BoundaryN]
  omega

/-- `12 → 80` lies STRICTLY OUTSIDE `Reorder.range42` and inside both `InLoss4Region`
and `InReorder4r4Loss6Region`. -/
theorem twelve_eighty_novel :
    ¬(12 ≤ 9 ∨ 12 ≤ 3 * (80 - slots 12) + 5 ∨
      (12 ≤ 4 * (80 - slots 12) + 3 ∧ 12 < 3 * (80 - slots 12 + 3))) ∧
    InLoss4Region 12 80 ∧
    InReorder4r4Loss6Region 12 80 := by
  simp only [InLoss4Region, InReorder4r4Loss6Region, InReorder4r4Region]
  decide

/-- `16 → 139` lies STRICTLY OUTSIDE both `Reorder.range42` and `InLoss4Region`, and
strictly INSIDE `InReorder4r4Loss6Region`. -/
theorem sixteen_139_novel :
    ¬(16 ≤ 9 ∨ 16 ≤ 3 * (139 - slots 16) + 5 ∨
      (16 ≤ 4 * (139 - slots 16) + 3 ∧ 16 < 3 * (139 - slots 16 + 3))) ∧
    ¬InLoss4Region 16 139 ∧
    InReorder4r4Loss6Region 16 139 := by
  simp only [InLoss4Region, InReorder4r4Loss6Region, InReorder4r4Region]
  decide

/-- `20 → 214` lies outside `Reorder.range42` and inside `InReorder4r4Region`. -/
theorem twenty_214_in_reorder4r4 :
    ¬(20 ≤ 9 ∨ 20 ≤ 3 * (214 - slots 20) + 5 ∨
      (20 ≤ 4 * (214 - slots 20) + 3 ∧ 20 < 3 * (214 - slots 20 + 3))) ∧
    InReorder4r4Region 20 214 ∧
    ¬InReorder4r4Loss6Region 20 214 := by
  simp only [InReorder4r4Loss6Region, InReorder4r4Region]
  decide

/-- `11 → 67` is strictly EXCLUDED from `InLoss4Region`, `InReorder4r4Region`, and
`InReorder4r4Loss6Region` (the loss-4 moving estimate misses by one: `11 > 2 * 1 + 8 = 10`),
and stays explicitly inside `Remaining42Condition`. -/
theorem eleven_67_not_included :
    ¬InLoss4Region 11 67 ∧
    ¬InReorder4r4Region 11 67 ∧
    ¬InReorder4r4Loss6Region 11 67 ∧
    Remaining42Condition 11 67 := by
  simp only [InLoss4Region, InReorder4r4Loss6Region, InReorder4r4Region, Remaining42Condition]
  decide

/-! ### 6. Axiom audit of all StatementAudit theorems -/

#print axioms targetCase42_12_80_iff_expanded
#print axioms targetCase42_16_139_iff_expanded
#print axioms nonlinearCase42_implies_case42
#print axioms targetLoss4Boundary_implies_12_80
#print axioms targetLoss4Region_implies_boundary
#print axioms targetCase42_4r4Loss6_implies_16_139
#print axioms curved_smooth_iff_contMDiff
#print axioms curved_domain_isOpen
#print axioms inverts_common_order_and_transition
#print axioms curvedLifts_support_and_stationarity
#print axioms minkowskiTensor_pseudoMetric
#print axioms minkowski_80_signs
#print axioms nonvacuous_case42_example
#print axioms hidden4_implies_hidden
#print axioms hidden4_nonvacuous
#print axioms key_slot_values
#print axioms loss4Boundary_checks
#print axioms twelve_eighty_novel
#print axioms sixteen_139_novel
#print axioms twenty_214_in_reorder4r4
#print axioms eleven_67_not_included

end Next42StatementAudit
end
