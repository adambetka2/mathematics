module
public import equal_metrics.proof
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section
noncomputable section
namespace Wave3.Equal
open scoped ContDiff Manifold unitInterval
open Set Filter Topology Gromov Gromov.Targets Gromov.EqualMetrics

/-! ### 1. General smooth manifold structure on regular zero loci in `R 3` -/

section RegularSurface
open Classical

/-- Coordinate projection `R 3 →L[ℝ] R 2` dropping coordinate `j : Fin 3`. -/
def dropCoord (j : Fin 3) : R 3 →L[ℝ] R 2 :=
  ContinuousLinearMap.pi fun i : Fin 2 => ContinuousLinearMap.proj (j.succAbove i)

/-- Coordinate insertion `R 2 →L[ℝ] R 3` placing `0` in slot `j` and `u` in the other two slots. -/
def insertCoord (j : Fin 3) : R 2 →L[ℝ] R 3 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight
      (basisVector (j.succAbove 0)) +
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight
      (basisVector (j.succAbove 1))

lemma dropCoord_apply (j : Fin 3) (v : R 3) (i : Fin 2) :
    dropCoord j v i = v (j.succAbove i) := rfl

lemma insertCoord_succAbove (j : Fin 3) (u : R 2) (i : Fin 2) :
    insertCoord j u (j.succAbove i) = u i := by
  fin_cases j <;> fin_cases i <;> simp [insertCoord, basisVector, Fin.succAbove]

lemma insertCoord_self (j : Fin 3) (u : R 2) : insertCoord j u j = 0 := by
  fin_cases j <;> simp [insertCoord, basisVector]

lemma dropCoord_insertCoord (j : Fin 3) (u : R 2) :
    dropCoord j (insertCoord j u) = u := by
  funext i
  exact insertCoord_succAbove j u i

lemma dropCoord_basisVector_self (j : Fin 3) :
    dropCoord j (basisVector j) = 0 := by
  funext i
  change basisVector j (j.succAbove i) = 0
  exact Pi.single_eq_of_ne (Fin.succAbove_ne j i) _

lemma decomp_coord (j : Fin 3) (v : R 3) :
    insertCoord j (dropCoord j v) + v j • basisVector j = v := by
  funext k
  by_cases hkj : k = j
  · subst hkj
    simp [insertCoord_self, basisVector]
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkj
    simp [insertCoord_succAbove, dropCoord_apply, basisVector]

/-- When `∂_j F(p) ≠ 0`, the linearized map `v ↦ (dropCoord j v, fderiv ℝ F p v)` is a
continuous linear equivalence `R 3 ≃L[ℝ] R 2 × ℝ`. -/
def regularDerivEquiv {F : R 3 → ℝ} {p : R 3} {j : Fin 3}
    (hc : fderiv ℝ F p (basisVector j) ≠ 0) : R 3 ≃L[ℝ] (R 2 × ℝ) :=
  let L : R 3 →L[ℝ] (R 2 × ℝ) := (dropCoord j).prod (fderiv ℝ F p)
  let c : ℝ := fderiv ℝ F p (basisVector j)
  let Linv : (R 2 × ℝ) →L[ℝ] R 3 :=
    (insertCoord j).comp (ContinuousLinearMap.fst ℝ (R 2) ℝ) +
    (c⁻¹ • (ContinuousLinearMap.snd ℝ (R 2) ℝ -
      (fderiv ℝ F p).comp ((insertCoord j).comp (ContinuousLinearMap.fst ℝ (R 2) ℝ)))).smulRight
      (basisVector j)
  ContinuousLinearEquiv.ofContinuousLinearMap L Linv
    (by
      apply ContinuousLinearMap.ext
      rintro ⟨u, t⟩
      apply Prod.ext
      · change dropCoord j (insertCoord j u +
          (c⁻¹ * (t - fderiv ℝ F p (insertCoord j u))) • basisVector j) = u
        rw [map_add, map_smul, dropCoord_insertCoord, dropCoord_basisVector_self, smul_zero,
          add_zero]
      · change fderiv ℝ F p (insertCoord j u +
          (c⁻¹ * (t - fderiv ℝ F p (insertCoord j u))) • basisVector j) = t
        rw [map_add, map_smul, smul_eq_mul]
        have hcalc : c⁻¹ * (t - fderiv ℝ F p (insertCoord j u)) * c =
            t - fderiv ℝ F p (insertCoord j u) := by
          have hc' : c ≠ 0 := hc
          field_simp [hc']
        change fderiv ℝ F p (insertCoord j u) +
          c⁻¹ * (t - fderiv ℝ F p (insertCoord j u)) * c = t
        rw [hcalc]
        ring)
    (by
      apply ContinuousLinearMap.ext
      intro v
      have hsub : fderiv ℝ F p v - fderiv ℝ F p (insertCoord j (dropCoord j v)) = v j * c := by
        have hv : v - insertCoord j (dropCoord j v) = v j • basisVector j := by
          have := decomp_coord j v
          exact sub_eq_of_eq_add' this.symm
        rw [← map_sub, hv, map_smul, smul_eq_mul]
      change insertCoord j (dropCoord j v) +
        (c⁻¹ * (fderiv ℝ F p v - fderiv ℝ F p (insertCoord j (dropCoord j v)))) •
          basisVector j = v
      rw [hsub]
      have hcalc : c⁻¹ * (v j * c) = v j := by
        have hc' : c ≠ 0 := hc
        field_simp [hc']
      rw [hcalc]
      exact decomp_coord j v)

/-- Local straightening map `q ↦ (dropCoord j q, F q)` restricted to the open neighborhood
where `∂_j F ≠ 0`, yielding a `C^∞` diffeomorphism on its open source and target. -/
def localStraighten (F : R 3 → ℝ) (hF : ContDiff ℝ ∞ F) (p : R 3) (j : Fin 3)
    (hc : fderiv ℝ F p (basisVector j) ≠ 0) : OpenPartialHomeomorph (R 3) (R 2 × ℝ) :=
  let Ψ : R 3 → R 2 × ℝ := fun q => (dropCoord j q, F q)
  have hΨ : ContDiff ℝ ∞ Ψ := (dropCoord j).contDiff.prodMk hF
  have hderiv : HasFDerivAt Ψ ((regularDerivEquiv hc : R 3 ≃L[ℝ] (R 2 × ℝ)) : R 3 →L[ℝ] (R 2 × ℝ)) p :=
    (dropCoord j).hasFDerivAt.prodMk (hF.differentiable (by simp) p).hasFDerivAt
  let e₀ := hΨ.contDiffAt.toOpenPartialHomeomorph Ψ hderiv (by simp)
  let W : Set (R 3) := {q : R 3 | fderiv ℝ F q (basisVector j) ≠ 0}
  have hW_open : IsOpen W := by
    have hcont : Continuous (fun q : R 3 => fderiv ℝ F q (basisVector j)) :=
      ((hF.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact isOpen_ne.preimage hcont
  e₀.restrOpen W hW_open

lemma localStraighten_apply (F : R 3 → ℝ) (hF : ContDiff ℝ ∞ F) (p : R 3) (j : Fin 3)
    (hc : fderiv ℝ F p (basisVector j) ≠ 0) (q : R 3) :
    localStraighten F hF p j hc q = (dropCoord j q, F q) := rfl

lemma mem_localStraighten_source (F : R 3 → ℝ) (hF : ContDiff ℝ ∞ F) (p : R 3) (j : Fin 3)
    (hc : fderiv ℝ F p (basisVector j) ≠ 0) :
    p ∈ (localStraighten F hF p j hc).source :=
  ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, hc⟩

lemma localStraighten_symm_contDiffOn (F : R 3 → ℝ) (hF : ContDiff ℝ ∞ F) (p : R 3) (j : Fin 3)
    (hc : fderiv ℝ F p (basisVector j) ≠ 0) :
    ContDiffOn ℝ ∞ (localStraighten F hF p j hc).symm
      (localStraighten F hF p j hc).target := by
  let e := localStraighten F hF p j hc
  intro y hy
  have hsymm_src : e.symm y ∈ e.source := e.map_target hy
  have hcj : fderiv ℝ F (e.symm y) (basisVector j) ≠ 0 := hsymm_src.2
  have hΨ : ContDiff ℝ ∞ (fun q : R 3 => (dropCoord j q, F q)) :=
    (dropCoord j).contDiff.prodMk hF
  have hderiv : HasFDerivAt (fun q : R 3 => (dropCoord j q, F q))
      ((regularDerivEquiv hcj : R 3 ≃L[ℝ] (R 2 × ℝ)) : R 3 →L[ℝ] (R 2 × ℝ)) (e.symm y) :=
    (dropCoord j).hasFDerivAt.prodMk (hF.differentiable (by simp) (e.symm y)).hasFDerivAt
  have hat : ContDiffAt ℝ ∞ e.symm y :=
    e.contDiffAt_symm hy hderiv hΨ.contDiffAt
  exact hat.contDiffWithinAt

/-- Slice chart on the zero locus `{q | F q = 0}` induced by `localStraighten`. -/
def regularSliceChart (F : R 3 → ℝ) (hF : ContDiff ℝ ∞ F)
    (p : {q : R 3 | F q = 0}) (j : Fin 3)
    (hc : fderiv ℝ F p.1 (basisVector j) ≠ 0) :
    OpenPartialHomeomorph {q : R 3 | F q = 0} (R 2) :=
  let e := localStraighten F hF p.1 j hc
  let src : Set {q : R 3 | F q = 0} := Subtype.val ⁻¹' e.source
  let tgt : Set (R 2) := (fun u : R 2 => (u, (0 : ℝ))) ⁻¹' e.target
  have hsrc_open : IsOpen src := e.open_source.preimage continuous_subtypeVal
  have htgt_open : IsOpen tgt := e.open_target.preimage (continuous_id.prodMk continuous_const)
  have hF_symm : ∀ u ∈ tgt, F (e.symm (u, 0)) = 0 := fun u hu => by
    have hright : e (e.symm (u, 0)) = (u, 0) := e.right_inv hu
    rw [localStraighten_apply] at hright
    exact congrArg Prod.snd hright
  { toFun := fun x => dropCoord j x.1
    invFun := fun u => if hu : u ∈ tgt then ⟨e.symm (u, 0), hF_symm u hu⟩ else p
    source := src
    target := tgt
    map_source' := fun x hx => by
      have hmap : e x.1 ∈ e.target := e.map_source hx
      have heq : (dropCoord j x.1, (0 : ℝ)) = e x.1 := by
        rw [localStraighten_apply, x.2]
      change (dropCoord j x.1, (0 : ℝ)) ∈ e.target
      rw [heq]
      exact hmap
    map_target' := fun u hu => by
      simp only [hu, ↓reduceDIte, src, mem_preimage]
      exact e.map_target hu
    left_inv' := fun x hx => by
      have hmap : dropCoord j x.1 ∈ tgt := by
        have heq : (dropCoord j x.1, (0 : ℝ)) = e x.1 := by
          rw [localStraighten_apply, x.2]
        change (dropCoord j x.1, (0 : ℝ)) ∈ e.target
        rw [heq]
        exact e.map_source hx
      simp only [hmap, ↓reduceDIte]
      apply Subtype.ext
      change e.symm (dropCoord j x.1, 0) = x.1
      have heq : (dropCoord j x.1, (0 : ℝ)) = e x.1 := by
        rw [localStraighten_apply, x.2]
      rw [heq]
      exact e.left_inv hx
    right_inv' := fun u hu => by
      simp only [hu, ↓reduceDIte]
      have hright : e (e.symm (u, 0)) = (u, 0) := e.right_inv hu
      rw [localStraighten_apply] at hright
      exact congrArg Prod.fst hright
    open_source := hsrc_open
    open_target := htgt_open
    continuousOn_toFun := ((dropCoord j).continuous.comp continuous_subtypeVal).continuousOn
    continuousOn_invFun := by
      have hval : ContinuousOn (fun u : R 2 =>
          (if hu : u ∈ tgt then (⟨e.symm (u, 0), hF_symm u hu⟩ : {q : R 3 | F q = 0}) else p).1) tgt := by
        refine (e.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun u hu => hu)).congr (fun u hu => ?_)
        simp [hu]
      exact Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hval }

lemma mem_regularSliceChart_source (F : R 3 → ℝ) (hF : ContDiff ℝ ∞ F)
    (p : {q : R 3 | F q = 0}) (j : Fin 3) (hc : fderiv ℝ F p.1 (basisVector j) ≠ 0) :
    p ∈ (regularSliceChart F hF p j hc).source :=
  mem_localStraighten_source F hF p.1 j hc

lemma regularSliceChart_val_symm_eqOn (F : R 3 → ℝ) (hF : ContDiff ℝ ∞ F)
    (p : {q : R 3 | F q = 0}) (j : Fin 3) (hc : fderiv ℝ F p.1 (basisVector j) ≠ 0) :
    EqOn (Subtype.val ∘ (regularSliceChart F hF p j hc).symm)
      (fun u => (localStraighten F hF p.1 j hc).symm (u, 0))
      (regularSliceChart F hF p j hc).target := by
  intro u hu
  change (if h : u ∈ (regularSliceChart F hF p j hc).target then _ else p).1 = _
  simp [hu]

lemma regularSliceChart_val_symm_contDiffOn (F : R 3 → ℝ) (hF : ContDiff ℝ ∞ F)
    (p : {q : R 3 | F q = 0}) (j : Fin 3) (hc : fderiv ℝ F p.1 (basisVector j) ≠ 0) :
    ContDiffOn ℝ ∞ (Subtype.val ∘ (regularSliceChart F hF p j hc).symm)
      (regularSliceChart F hF p j hc).target := by
  have h1 : ContDiffOn ℝ ∞ (fun u : R 2 => (localStraighten F hF p.1 j hc).symm (u, 0))
      (regularSliceChart F hF p j hc).target :=
    (localStraighten_symm_contDiffOn F hF p.1 j hc).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun u hu => hu)
  exact h1.congr (regularSliceChart_val_symm_eqOn F hF p j hc)

lemma regularSliceChart_drop_comp_val_symm (F : R 3 → ℝ) (hF : ContDiff ℝ ∞ F)
    (p : {q : R 3 | F q = 0}) (j : Fin 3) (hc : fderiv ℝ F p.1 (basisVector j) ≠ 0)
    {u : R 2} (hu : u ∈ (regularSliceChart F hF p j hc).target) :
    dropCoord j (Subtype.val ((regularSliceChart F hF p j hc).symm u)) = u :=
  (regularSliceChart F hF p j hc).right_inv hu

end RegularSurface

/-! ### 2. Explicit compact connected orientable genus-`g` surfaces in `R 3` -/

/-- Outer disk radius `R_g = 4g + 2` containing all `g` inner disks strictly inside. -/
def bigRadius (g : ℕ) : ℝ := 4 * (g : ℝ) + 2

/-- Center `(4k, 0)` of the `k`-th inner disk (`k : Fin g`). -/
def holeCenter {g : ℕ} (k : Fin g) : ℝ := 4 * (k.val : ℝ)

/-- Defining polynomial of the `k`-th inner unit disk `{(x, y) | (x - 4k)² + y² ≤ 1}`. -/
def holePoly {g : ℕ} (k : Fin g) (x y : ℝ) : ℝ :=
  (x - holeCenter k) ^ 2 + y ^ 2 - 1

/-- Defining polynomial of the outer disk `{(x, y) | x² + y² ≤ R_g²}`. -/
def outerPoly (g : ℕ) (x y : ℝ) : ℝ :=
  x ^ 2 + y ^ 2 - (bigRadius g) ^ 2

/-- Planar defining polynomial `P_g(x, y) = (x² + y² - R_g²) · ∏_{k < g} ((x - 4k)² + y² - 1)`. -/
def basePoly (g : ℕ) (x y : ℝ) : ℝ :=
  outerPoly g x y * ∏ k : Fin g, holePoly k x y

/-- Smooth defining equation `z² + P_g(x, y) = 0` of the genus-`g` surface in `R 3`. -/
def surfaceEq (g : ℕ) (p : R 3) : ℝ :=
  (p 2) ^ 2 + basePoly g (p 0) (p 1)

/-- The embedded genus-`g` surface as a subset of `R 3`. -/
def surfaceSet (g : ℕ) : Set (R 3) := {p : R 3 | surfaceEq g p = 0}

/-- The explicit compact connected orientable smooth surface of genus `g` in `R 3`. -/
abbrev Surface (g : ℕ) : Type := ↥(surfaceSet g)

/-- Canonical inclusion of `Surface g` into `R 3`. -/
def surfaceEmbed (g : ℕ) : Surface g → R 3 := Subtype.val

lemma surfaceEmbed_injective (g : ℕ) : Function.Injective (surfaceEmbed g) :=
  Subtype.val_injective

lemma bigRadius_pos (g : ℕ) : 0 < bigRadius g := by
  unfold bigRadius; positivity

lemma bigRadius_ge_two (g : ℕ) : 2 ≤ bigRadius g := by
  unfold bigRadius
  have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  linarith

lemma hole_inside_outer {g : ℕ} (k : Fin g) {x y : ℝ} (h : holePoly k x y ≤ 0) :
    outerPoly g x y < 0 := by
  unfold holePoly holeCenter outerPoly bigRadius at *
  have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  have hkg : (k.val : ℝ) + 1 ≤ g := by exact_mod_cast k.isLt
  have hu : (x - 4 * (k.val : ℝ)) ^ 2 ≤ 1 := by nlinarith
  have hu1 : x - 4 * (k.val : ℝ) ≤ 1 := by nlinarith
  have hxy : x ^ 2 + y ^ 2 ≤ (4 * (k.val : ℝ) + 1) ^ 2 := by
    have hid : x ^ 2 + y ^ 2 =
        ((x - 4 * (k.val : ℝ)) ^ 2 + y ^ 2) + 8 * (k.val : ℝ) * (x - 4 * (k.val : ℝ)) +
          16 * (k.val : ℝ) ^ 2 := by ring
    nlinarith
  nlinarith

lemma holes_disjoint {g : ℕ} {j k : Fin g} (hjk : j ≠ k) {x y : ℝ}
    (hj : holePoly j x y ≤ 0) : 0 < holePoly k x y := by
  unfold holePoly holeCenter at *
  have hval : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  have hu : (x - 4 * (j.val : ℝ)) ^ 2 ≤ 1 := by nlinarith
  have hlo : -1 ≤ x - 4 * (j.val : ℝ) := by nlinarith
  have hhi : x - 4 * (j.val : ℝ) ≤ 1 := by nlinarith
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hstep : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast hlt
    have hxk : x - 4 * (k.val : ℝ) ≤ -3 := by linarith
    nlinarith
  · have hstep : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hgt
    have hxk : 3 ≤ x - 4 * (k.val : ℝ) := by linarith
    nlinarith

/-- Points of `Surface g` project into the closed planar disk of radius `R_g`
with the `g` open unit disks removed. -/
lemma surface_region {g : ℕ} {p : R 3} (hp : p ∈ surfaceSet g) :
    outerPoly g (p 0) (p 1) ≤ 0 ∧
    (∀ k : Fin g, 0 ≤ holePoly k (p 0) (p 1)) ∧
    basePoly g (p 0) (p 1) ≤ 0 ∧
    (p 2) ^ 2 = -basePoly g (p 0) (p 1) := by
  have heq : (p 2) ^ 2 + basePoly g (p 0) (p 1) = 0 := hp
  have hbase_le : basePoly g (p 0) (p 1) ≤ 0 := by nlinarith
  have hout : outerPoly g (p 0) (p 1) ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have hall : ∀ k : Fin g, 0 < holePoly k (p 0) (p 1) := fun k => by
      by_contra hle
      push Not at hle
      linarith [hole_inside_outer k hle]
    have hprod : 0 < ∏ k : Fin g, holePoly k (p 0) (p 1) :=
      Finset.prod_pos fun k _ => hall k
    have : 0 < basePoly g (p 0) (p 1) := mul_pos hgt hprod
    linarith
  have hholes : ∀ k : Fin g, 0 ≤ holePoly k (p 0) (p 1) := by
    intro j
    by_contra hj
    push Not at hj
    have hout_lt : outerPoly g (p 0) (p 1) < 0 := hole_inside_outer j hj.le
    have hrest : 0 < ∏ k ∈ Finset.univ.erase j, holePoly k (p 0) (p 1) :=
      Finset.prod_pos fun k hk => holes_disjoint (Finset.ne_of_mem_erase hk).symm hj.le
    have hprod_eq : ∏ k : Fin g, holePoly k (p 0) (p 1) =
        holePoly j (p 0) (p 1) * ∏ k ∈ Finset.univ.erase j, holePoly k (p 0) (p 1) :=
      (Finset.mul_prod_erase Finset.univ (fun k => holePoly k (p 0) (p 1)) (Finset.mem_univ j)).symm
    have hprod_neg : ∏ k : Fin g, holePoly k (p 0) (p 1) < 0 := by
      rw [hprod_eq]
      exact mul_neg_of_neg_of_pos hj hrest
    have : 0 < basePoly g (p 0) (p 1) := mul_pos_of_neg_of_neg hout_lt hprod_neg
    linarith
  exact ⟨hout, hholes, hbase_le, by linarith⟩

/-- The `z = 0` slice of `Surface g` consists of the outer circle of radius `R_g`
together with the `g` pairwise disjoint inner unit circles around `(4k, 0)`. -/
theorem surface_equator_circles (g : ℕ) (p : R 3) :
    (p ∈ surfaceSet g ∧ p 2 = 0) ↔
      p 2 = 0 ∧
        ((p 0) ^ 2 + (p 1) ^ 2 = (bigRadius g) ^ 2 ∨
          ∃ k : Fin g, (p 0 - holeCenter k) ^ 2 + (p 1) ^ 2 = 1) := by
  constructor
  · rintro ⟨hp, hz⟩
    refine ⟨hz, ?_⟩
    have hbase : basePoly g (p 0) (p 1) = 0 := by
      have : (p 2) ^ 2 + basePoly g (p 0) (p 1) = 0 := hp
      rw [hz] at this; linarith
    rcases mul_eq_zero.mp hbase with hout | hprod
    · left; unfold outerPoly at hout; linarith
    · right
      obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hprod
      exact ⟨k, by unfold holePoly at hk; linarith⟩
  · rintro ⟨hz, hcirc⟩
    refine ⟨?_, hz⟩
    change (p 2) ^ 2 + basePoly g (p 0) (p 1) = 0
    rw [hz, zero_pow (by norm_num), zero_add]
    rcases hcirc with hout | ⟨k, hk⟩
    · unfold basePoly outerPoly
      rw [show (p 0) ^ 2 + (p 1) ^ 2 - (bigRadius g) ^ 2 = 0 by linarith, zero_mul]
    · unfold basePoly
      have hk0 : holePoly k (p 0) (p 1) = 0 := by unfold holePoly; linarith
      rw [Finset.prod_eq_zero (Finset.mem_univ k) hk0, mul_zero]

/-! ### 3. Smoothness, compactness, connectedness, and regularity of `Surface g` -/

lemma surfaceEq_contDiff (g : ℕ) : ContDiff ℝ ∞ (surfaceEq g) := by
  have hc0 : ContDiff ℝ ∞ (fun p : R 3 => p 0) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0
  have hc1 : ContDiff ℝ ∞ (fun p : R 3 => p 1) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1
  have hc2 : ContDiff ℝ ∞ (fun p : R 3 => p 2) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2
  unfold surfaceEq basePoly outerPoly holePoly
  refine (hc2.pow 2).add ?_
  refine (((hc0.pow 2).add (hc1.pow 2)).sub contDiff_const).mul ?_
  exact contDiff_prod fun k _ => (((hc0.sub contDiff_const).pow 2).add (hc1.pow 2)).sub contDiff_const

lemma surfaceSet_isClosed (g : ℕ) : IsClosed (surfaceSet g) :=
  isClosed_eq (surfaceEq_contDiff g).continuous continuous_const

lemma surfaceSet_isCompact (g : ℕ) : IsCompact (surfaceSet g) := by
  let rad := bigRadius g
  have hR : 0 < rad := bigRadius_pos g
  let B : ℝ := max rad (Real.sqrt (rad ^ 2 * (5 * rad ^ 2 + 1) ^ g))
  have hsub : surfaceSet g ⊆ Metric.closedBall (0 : R 3) B := by
    intro p hp
    obtain ⟨hout, hholes, _, hzsq⟩ := surface_region hp
    have hxy : (p 0) ^ 2 + (p 1) ^ 2 ≤ rad ^ 2 := by unfold outerPoly at hout; linarith
    have hp0 : |p 0| ≤ rad := by
      have : (p 0) ^ 2 ≤ rad ^ 2 := by nlinarith
      exact abs_le_of_sq_le_sq this hR.le
    have hp1 : |p 1| ≤ rad := by
      have : (p 1) ^ 2 ≤ rad ^ 2 := by nlinarith
      exact abs_le_of_sq_le_sq this hR.le
    have hhole_bd : ∀ k : Fin g, holePoly k (p 0) (p 1) ≤ 5 * rad ^ 2 + 1 := fun k => by
      have hk0 : (0 : ℝ) ≤ holeCenter k := by unfold holeCenter; positivity
      have hkR : holeCenter k ≤ rad := by
        unfold holeCenter rad bigRadius
        have : (k.val : ℝ) ≤ g := by exact_mod_cast k.isLt.le
        linarith
      have hdiff : |p 0 - holeCenter k| ≤ 2 * rad := by
        calc |p 0 - holeCenter k| ≤ |p 0| + |holeCenter k| := abs_sub _ _
          _ = |p 0| + holeCenter k := by rw [abs_of_nonneg hk0]
          _ ≤ rad + rad := add_le_add hp0 hkR
          _ = 2 * rad := by ring
      have hdiff_sq : (p 0 - holeCenter k) ^ 2 ≤ 4 * rad ^ 2 := by
        have habs : (p 0 - holeCenter k) ^ 2 = |p 0 - holeCenter k| ^ 2 := (sq_abs _).symm
        nlinarith [abs_nonneg (p 0 - holeCenter k)]
      unfold holePoly
      nlinarith
    have hprod_bd : ∏ k : Fin g, holePoly k (p 0) (p 1) ≤ (5 * rad ^ 2 + 1) ^ g := by
      have hgen : ∀ s : Finset (Fin g), ∏ k ∈ s, holePoly k (p 0) (p 1) ≤ ∏ _k ∈ s, (5 * rad ^ 2 + 1) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert k s hk ih =>
          rw [Finset.prod_insert hk, Finset.prod_insert hk]
          exact mul_le_mul (hhole_bd k) ih (Finset.prod_nonneg fun j _ => hholes j) (by positivity)
      simpa using hgen Finset.univ
    have hneg_out : -outerPoly g (p 0) (p 1) ≤ rad ^ 2 := by
      unfold outerPoly; nlinarith
    have hzsq_bd : (p 2) ^ 2 ≤ rad ^ 2 * (5 * rad ^ 2 + 1) ^ g := by
      rw [hzsq]
      unfold basePoly
      have hprod_nonneg : 0 ≤ ∏ k : Fin g, holePoly k (p 0) (p 1) :=
        Finset.prod_nonneg fun k _ => hholes k
      have h1 : -(outerPoly g (p 0) (p 1) * ∏ k : Fin g, holePoly k (p 0) (p 1)) =
          (-outerPoly g (p 0) (p 1)) * ∏ k : Fin g, holePoly k (p 0) (p 1) := by ring
      rw [h1]
      exact mul_le_mul hneg_out hprod_bd hprod_nonneg (by positivity)
    have hp2 : |p 2| ≤ Real.sqrt (rad ^ 2 * (5 * rad ^ 2 + 1) ^ g) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hzsq_bd
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_trans hR.le (le_max_left _ _))]
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact hp0.trans (le_max_left _ _)
    · exact hp1.trans (le_max_left _ _)
    · exact hp2.trans (le_max_right _ _)
  exact (isCompact_closedBall (0 : R 3) B).of_isClosed_subset (surfaceSet_isClosed g) hsub

instance (g : ℕ) : CompactSpace (Surface g) :=
  isCompact_iff_compactSpace.mp (surfaceSet_isCompact g)

/-- Distinguished basepoint `(0, R_g, 0)` on the outer equator of `Surface g`. -/
def surfaceBasePt (g : ℕ) : Surface g :=
  ⟨![0, bigRadius g, 0], by
    change (0 : ℝ) ^ 2 + basePoly g 0 (bigRadius g) = 0
    unfold basePoly outerPoly
    ring⟩

instance (g : ℕ) : Nonempty (Surface g) := ⟨surfaceBasePt g⟩

instance (g : ℕ) : PathConnectedSpace (Surface g) := by
  refine pathConnectedSpace_iff_univ.mpr ⟨surfaceBasePt g, trivial, fun p _ => ?_⟩
  let R := bigRadius g
  have hR : 0 < R := bigRadius_pos g
  obtain ⟨hout, hholes, hbase_le, hzsq⟩ := surface_region p.2
  have hxy : (p.1 0) ^ 2 + (p.1 1) ^ 2 ≤ R ^ 2 := by unfold outerPoly at hout; linarith
  have hrad_nonneg : 0 ≤ R ^ 2 - (p.1 0) ^ 2 := by nlinarith
  let sy : ℝ := if 0 ≤ p.1 1 then 1 else -1
  let sz : ℝ := if 0 ≤ p.1 2 then 1 else -1
  have hsy_sq : sy ^ 2 = 1 := by dsimp only [sy]; split_ifs <;> norm_num
  have hsz_sq : sz ^ 2 = 1 := by dsimp only [sz]; split_ifs <;> norm_num
  let yTop : ℝ := sy * Real.sqrt (R ^ 2 - (p.1 0) ^ 2)
  have hyTop_sq : yTop ^ 2 = R ^ 2 - (p.1 0) ^ 2 := by
    dsimp only [yTop]
    rw [mul_pow, hsy_sq, one_mul, Real.sq_sqrt hrad_nonneg]
  have hy_to_yTop : ∀ t : I, ((p.1 1) ^ 2 ≤ ((1 - (t : ℝ)) * p.1 1 + (t : ℝ) * yTop) ^ 2 ∧
      ((1 - (t : ℝ)) * p.1 1 + (t : ℝ) * yTop) ^ 2 ≤ R ^ 2 - (p.1 0) ^ 2) := by
    intro t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hsqrt_ge : |p.1 1| ≤ Real.sqrt (R ^ 2 - (p.1 0) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    dsimp only [yTop, sy]
    by_cases hy : 0 ≤ p.1 1
    · simp only [hy, ↓reduceIte, one_mul]
      rw [abs_of_nonneg hy] at hsqrt_ge
      have hlo : p.1 1 ≤ (1 - (t : ℝ)) * p.1 1 + (t : ℝ) * Real.sqrt (R ^ 2 - (p.1 0) ^ 2) := by
        nlinarith
      have hhi : (1 - (t : ℝ)) * p.1 1 + (t : ℝ) * Real.sqrt (R ^ 2 - (p.1 0) ^ 2) ≤
          Real.sqrt (R ^ 2 - (p.1 0) ^ 2) := by nlinarith
      constructor
      · nlinarith
      · have hsq : ((1 - (t : ℝ)) * p.1 1 + (t : ℝ) * Real.sqrt (R ^ 2 - (p.1 0) ^ 2)) ^ 2 ≤
            (Real.sqrt (R ^ 2 - (p.1 0) ^ 2)) ^ 2 := by nlinarith
        rwa [Real.sq_sqrt hrad_nonneg] at hsq
    · simp only [hy, ↓reduceIte, neg_mul, one_mul]
      push Not at hy
      rw [abs_of_neg hy] at hsqrt_ge
      have hhi : (1 - (t : ℝ)) * p.1 1 + (t : ℝ) * -Real.sqrt (R ^ 2 - (p.1 0) ^ 2) ≤ p.1 1 := by
        nlinarith
      have hlo : -Real.sqrt (R ^ 2 - (p.1 0) ^ 2) ≤
          (1 - (t : ℝ)) * p.1 1 + (t : ℝ) * -Real.sqrt (R ^ 2 - (p.1 0) ^ 2) := by nlinarith
      constructor
      · nlinarith
      · have hsq : ((1 - (t : ℝ)) * p.1 1 + (t : ℝ) * -Real.sqrt (R ^ 2 - (p.1 0) ^ 2)) ^ 2 ≤
            (Real.sqrt (R ^ 2 - (p.1 0) ^ 2)) ^ 2 := by nlinarith
        rwa [Real.sq_sqrt hrad_nonneg] at hsq
  let yPath : I → ℝ := fun t => (1 - (t : ℝ)) * p.1 1 + (t : ℝ) * yTop
  have hbase_path : ∀ t : I, basePoly g (p.1 0) (yPath t) ≤ 0 := fun t => by
    obtain ⟨hge, hle⟩ := hy_to_yTop t
    have hout_t : outerPoly g (p.1 0) (yPath t) ≤ 0 := by unfold outerPoly; linarith
    have hprod_t : 0 ≤ ∏ k : Fin g, holePoly k (p.1 0) (yPath t) :=
      Finset.prod_nonneg fun k _ => by
        have hk := hholes k
        unfold holePoly at hk ⊢
        linarith
    exact mul_nonpos_of_nonpos_of_nonneg hout_t hprod_t
  let eqPt : Surface g := ⟨![p.1 0, yTop, 0], by
    change (0 : ℝ) ^ 2 + basePoly g (p.1 0) yTop = 0
    unfold basePoly outerPoly
    rw [hyTop_sq]; ring⟩
  let γ₁ : Path p eqPt :=
    { toFun := fun t =>
        ⟨![p.1 0, yPath t, sz * Real.sqrt (-basePoly g (p.1 0) (yPath t))], by
          change (sz * Real.sqrt (-basePoly g (p.1 0) (yPath t))) ^ 2 +
            basePoly g (p.1 0) (yPath t) = 0
          rw [mul_pow, hsz_sq, one_mul, Real.sq_sqrt (neg_nonneg.mpr (hbase_path t))]
          ring⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        refine continuous_pi fun i => ?_
        have hy_cont : Continuous yPath := by unfold yPath; fun_prop
        have hb_cont : Continuous (fun t : I => basePoly g (p.1 0) (yPath t)) := by
          unfold basePoly outerPoly holePoly
          have hprod_cont : Continuous (fun t : I =>
              ∏ k : Fin g, ((p.1 0 - holeCenter k) ^ 2 + yPath t ^ 2 - 1)) := by
            fun_prop
          exact (((continuous_const.add (hy_cont.pow 2)).sub continuous_const).mul hprod_cont)
        fin_cases i
        · exact continuous_const
        · exact hy_cont
        · exact continuous_const.mul (Real.continuous_sqrt.comp hb_cont.neg)
      source' := by
        apply Subtype.ext
        funext i
        fin_cases i
        · simp
        · simp [yPath]
        · change sz * Real.sqrt (-basePoly g (p.1 0) (yPath 0)) = p.1 2
          have hy0 : yPath 0 = p.1 1 := by simp [yPath]
          rw [hy0, ← hzsq, Real.sqrt_sq_eq_abs]
          dsimp only [sz]
          by_cases hz : 0 ≤ p.1 2
          · simp [hz, abs_of_nonneg hz]
          · push Not at hz
            simp [hz.not_ge, abs_of_neg hz]
      target' := by
        apply Subtype.ext
        funext i
        fin_cases i
        · simp [eqPt]
        · simp [eqPt, yPath]
        · change sz * Real.sqrt (-basePoly g (p.1 0) (yPath 1)) = 0
          have hy1 : yPath 1 = yTop := by simp [yPath]
          rw [hy1]
          have hb0 : basePoly g (p.1 0) yTop = 0 := by
            unfold basePoly outerPoly; rw [hyTop_sq]; ring
          simp [hb0] }
  -- Connect `eqPt` along the outer equator `x² + y² = R², z = 0` to `surfaceBasePt g = (0, R, 0)`.
  let w : ℂ := ⟨p.1 0, yTop⟩
  have hw_norm : ‖w‖ = R := by
    have hnsq : Complex.normSq w = R ^ 2 := by
      rw [Complex.normSq_apply]
      change p.1 0 * p.1 0 + yTop * yTop = R ^ 2
      nlinarith [hyTop_sq]
    rw [Complex.norm_def, hnsq, Real.sqrt_sq hR.le]
  let θ₀ : ℝ := Complex.arg w
  have hw_re : R * Real.cos θ₀ = p.1 0 := by
    have h := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I w)
    rw [hw_norm] at h
    simpa [w, θ₀, Complex.exp_ofReal_mul_I_re] using h
  have hw_im : R * Real.sin θ₀ = yTop := by
    have h := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I w)
    rw [hw_norm] at h
    simpa [w, θ₀, Complex.exp_ofReal_mul_I_im] using h
  let θPath : I → ℝ := fun t => (1 - (t : ℝ)) * θ₀ + (t : ℝ) * (Real.pi / 2)
  let γ₂ : Path eqPt (surfaceBasePt g) :=
    { toFun := fun t =>
        ⟨![R * Real.cos (θPath t), R * Real.sin (θPath t), 0], by
          change (0 : ℝ) ^ 2 + basePoly g (R * Real.cos (θPath t)) (R * Real.sin (θPath t)) = 0
          unfold basePoly outerPoly
          have hcs : (R * Real.cos (θPath t)) ^ 2 + (R * Real.sin (θPath t)) ^ 2 = R ^ 2 := by
            have := Real.cos_sq_add_sin_sq (θPath t)
            linear_combination R ^ 2 * this
          change (0 : ℝ) ^ 2 + (((R * Real.cos (θPath t)) ^ 2 + (R * Real.sin (θPath t)) ^ 2) - R ^ 2) * _ = 0
          rw [hcs]; ring⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        refine continuous_pi fun i => ?_
        have hθ : Continuous θPath := by unfold θPath; fun_prop
        fin_cases i
        · exact continuous_const.mul (Real.continuous_cos.comp hθ)
        · exact continuous_const.mul (Real.continuous_sin.comp hθ)
        · exact continuous_const
      source' := by
        apply Subtype.ext
        funext i
        fin_cases i
        · change R * Real.cos (θPath 0) = p.1 0
          simpa [θPath] using hw_re
        · change R * Real.sin (θPath 0) = yTop
          simpa [θPath] using hw_im
        · rfl
      target' := by
        apply Subtype.ext
        funext i
        fin_cases i
        · change R * Real.cos (θPath 1) = 0
          simp [θPath, Real.cos_pi_div_two]
        · change R * Real.sin (θPath 1) = R
          simp [θPath, Real.sin_pi_div_two]
        · rfl }
  exact ⟨(γ₁.trans γ₂).symm, fun _ => trivial⟩

instance (g : ℕ) : ConnectedSpace (Surface g) :=
  inferInstance

/-- `0` is a regular value of `surfaceEq g`: at every point of `Surface g`,
at least one coordinate partial derivative of `surfaceEq g` is nonzero. -/
theorem surfaceEq_regular (g : ℕ) (p : R 3) (hp : p ∈ surfaceSet g) :
    ∃ j : Fin 3, fderiv ℝ (surfaceEq g) p (basisVector j) ≠ 0 := by
  let pr : Fin 3 → (R 3 →L[ℝ] ℝ) :=
    fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
  have hproj0 : HasFDerivAt (fun q : R 3 => q 0) (pr 0) p := (pr 0).hasFDerivAt
  have hproj1 : HasFDerivAt (fun q : R 3 => q 1) (pr 1) p := (pr 1).hasFDerivAt
  have hproj2 : HasFDerivAt (fun q : R 3 => q 2) (pr 2) p := (pr 2).hasFDerivAt
  have hbase_contDiff : ContDiff ℝ ∞ (fun q : R 3 => basePoly g (q 0) (q 1)) := by
    have hc0 : ContDiff ℝ ∞ (fun q : R 3 => q 0) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0
    have hc1 : ContDiff ℝ ∞ (fun q : R 3 => q 1) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1
    unfold basePoly outerPoly holePoly
    refine (((hc0.pow 2).add (hc1.pow 2)).sub contDiff_const).mul ?_
    exact contDiff_prod fun k _ => (((hc0.sub contDiff_const).pow 2).add (hc1.pow 2)).sub contDiff_const
  have hz2 : HasFDerivAt (fun q : R 3 => (q 2) ^ 2) ((2 * p 2) • pr 2) p := by
    have := hproj2.mul hproj2
    convert this using 1
    · funext q; simp [sq]
    · ext v; simp [pr]; ring
  by_cases hz : p 2 ≠ 0
  · refine ⟨2, ?_⟩
    -- Differentiating along `e₂`: `basePoly g (q 0) (q 1)` is constant along `t ↦ p + t • e₂`.
    have hbase_e2 : fderiv ℝ (fun q : R 3 => basePoly g (q 0) (q 1)) p (basisVector 2) = 0 := by
      let line : ℝ → R 3 := fun t => p + t • basisVector (n := 3) 2
      have hline0 : line 0 = p := by simp [line]
      have hline : HasDerivAt line (basisVector (n := 3) 2) 0 := by
        simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVector (n := 3) 2)).const_add p
      have hcomp : HasDerivAt (fun t : ℝ => basePoly g (line t 0) (line t 1))
          (fderiv ℝ (fun q : R 3 => basePoly g (q 0) (q 1)) p (basisVector 2)) 0 := by
        have h1 := ((hbase_contDiff.differentiable (by simp) (line 0)).hasFDerivAt).comp_hasDerivAt 0 hline
        rw [hline0] at h1
        exact h1
      have hconst : (fun t : ℝ => basePoly g (line t 0) (line t 1)) =
          fun _ => basePoly g (p 0) (p 1) := by
        funext t
        simp [line, basisVector]
      rw [hconst] at hcomp
      exact hcomp.unique (hasDerivAt_const 0 _)
    have hsum : fderiv ℝ (surfaceEq g) p (basisVector 2) =
        2 * p 2 + fderiv ℝ (fun q : R 3 => basePoly g (q 0) (q 1)) p (basisVector 2) := by
      have hadd : HasFDerivAt (surfaceEq g)
          ((2 * p 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2 +
            fderiv ℝ (fun q : R 3 => basePoly g (q 0) (q 1)) p) p :=
        hz2.add (hbase_contDiff.differentiable (by simp) p).hasFDerivAt
      have heq := congrArg (fun L : R 3 →L[ℝ] ℝ => L (basisVector 2)) hadd.fderiv
      simpa [basisVector] using heq
    rw [hsum, hbase_e2, add_zero]
    exact mul_ne_zero two_ne_zero hz
  · push Not at hz
    have hbase0 : basePoly g (p 0) (p 1) = 0 := by
      have : (p 2) ^ 2 + basePoly g (p 0) (p 1) = 0 := hp
      rw [hz] at this; linarith
    have hz2_zero : HasFDerivAt (fun q : R 3 => (q 2) ^ 2) (0 : R 3 →L[ℝ] ℝ) p := by
      simpa [hz] using hz2
    rcases mul_eq_zero.mp hbase0 with hout0 | hprod0
    · -- On the outer circle `outerPoly g (p 0) (p 1) = 0`:
      -- `fderiv (outerPoly * prod) p = (prod p) • fderiv outerPoly p`.
      have hprod_pos : 0 < ∏ k : Fin g, holePoly k (p 0) (p 1) :=
        Finset.prod_pos fun k _ => by
          by_contra hle
          push Not at hle
          linarith [hole_inside_outer k hle]
      have hprod_diff : DifferentiableAt ℝ (fun q : R 3 => ∏ k : Fin g, holePoly k (q 0) (q 1)) p := by
        have hc0 : ContDiff ℝ ∞ (fun q : R 3 => q 0) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0
        have hc1 : ContDiff ℝ ∞ (fun q : R 3 => q 1) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1
        have hcd : ContDiff ℝ ∞ (fun q : R 3 => ∏ k : Fin g, holePoly k (q 0) (q 1)) :=
          contDiff_prod fun k _ => (((hc0.sub contDiff_const).pow 2).add (hc1.pow 2)).sub contDiff_const
        exact hcd.differentiable (by simp) p
      have hout_deriv : HasFDerivAt (fun q : R 3 => outerPoly g (q 0) (q 1))
          ((2 * p 0) • pr 0 + (2 * p 1) • pr 1) p := by
        have h0 := hproj0.mul hproj0
        have h1 := hproj1.mul hproj1
        have h := (h0.add h1).sub (hasFDerivAt_const ((bigRadius g) ^ 2) p)
        convert h using 1
        · funext q; unfold outerPoly; simp [sq]
        · ext v; simp [pr]; ring
      have hmul := hout_deriv.mul hprod_diff.hasFDerivAt
      have htot := hz2_zero.add hmul
      have hfd : fderiv ℝ (surfaceEq g) p =
          (∏ k : Fin g, holePoly k (p 0) (p 1)) •
            ((2 * p 0) • pr 0 + (2 * p 1) • pr 1) := by
        have htot' : HasFDerivAt (surfaceEq g)
            (0 + (outerPoly g (p 0) (p 1) • fderiv ℝ (fun q : R 3 => ∏ k : Fin g, holePoly k (q 0) (q 1)) p +
              (∏ k : Fin g, holePoly k (p 0) (p 1)) • ((2 * p 0) • pr 0 + (2 * p 1) • pr 1))) p := by
          convert htot using 1
          funext q; simp [surfaceEq, basePoly]
        simpa [hout0] using htot'.fderiv
      have hcirc : (p 0) ^ 2 + (p 1) ^ 2 = (bigRadius g) ^ 2 := by
        unfold outerPoly at hout0; linarith
      have hRpos : 0 < (bigRadius g) ^ 2 := pow_pos (bigRadius_pos g) 2
      by_cases hx0 : p 0 ≠ 0
      · refine ⟨0, ?_⟩
        rw [hfd]
        simp only [pr, basisVector]
        simp [mul_ne_zero hprod_pos.ne', hx0]
      · push Not at hx0
        have hy0 : p 1 ≠ 0 := by intro hy; rw [hx0, hy] at hcirc; linarith
        refine ⟨1, ?_⟩
        rw [hfd]
        simp only [pr, basisVector]
        simp [mul_ne_zero hprod_pos.ne', hy0]
    · -- On the `j`-th inner circle `holePoly j (p 0) (p 1) = 0`:
      obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hprod0
      have hout_neg : outerPoly g (p 0) (p 1) < 0 := hole_inside_outer j hj0.le
      have hrest_pos : 0 < ∏ k ∈ Finset.univ.erase j, holePoly k (p 0) (p 1) :=
        Finset.prod_pos fun k hk => holes_disjoint (Finset.ne_of_mem_erase hk).symm hj0.le
      let Q : R 3 → ℝ := fun q =>
        outerPoly g (q 0) (q 1) * ∏ k ∈ Finset.univ.erase j, holePoly k (q 0) (q 1)
      have hQp_ne : Q p ≠ 0 := (mul_neg_of_neg_of_pos hout_neg hrest_pos).ne
      have hQ_diff : DifferentiableAt ℝ Q p := by
        have hc0 : ContDiff ℝ ∞ (fun q : R 3 => q 0) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0
        have hc1 : ContDiff ℝ ∞ (fun q : R 3 => q 1) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1
        have hcd : ContDiff ℝ ∞ Q := by
          unfold Q outerPoly holePoly
          refine (((hc0.pow 2).add (hc1.pow 2)).sub contDiff_const).mul ?_
          exact contDiff_prod fun k _ => (((hc0.sub contDiff_const).pow 2).add (hc1.pow 2)).sub contDiff_const
        exact hcd.differentiable (by simp) p
      have hbase_eq : (fun q : R 3 => basePoly g (q 0) (q 1)) =
          fun q => holePoly j (q 0) (q 1) * Q q := by
        funext q
        unfold basePoly Q
        rw [← Finset.mul_prod_erase Finset.univ (fun k => holePoly k (q 0) (q 1)) (Finset.mem_univ j)]
        ring
      have hhole_deriv : HasFDerivAt (fun q : R 3 => holePoly j (q 0) (q 1))
          ((2 * (p 0 - holeCenter j)) • pr 0 + (2 * p 1) • pr 1) p := by
        have hx := hproj0.sub (hasFDerivAt_const (holeCenter j) p)
        have h0 := hx.mul hx
        have h1 := hproj1.mul hproj1
        have h := (h0.add h1).sub (hasFDerivAt_const (1 : ℝ) p)
        convert h using 1
        · funext q; unfold holePoly; simp [sq]
        · ext v; simp [pr]; ring
      have hmul := hhole_deriv.mul hQ_diff.hasFDerivAt
      have htot := hz2_zero.add hmul
      have hfd : fderiv ℝ (surfaceEq g) p =
          Q p • ((2 * (p 0 - holeCenter j)) • pr 0 + (2 * p 1) • pr 1) := by
        have htot' : HasFDerivAt (surfaceEq g)
            (0 + (holePoly j (p 0) (p 1) • fderiv ℝ Q p +
              Q p • ((2 * (p 0 - holeCenter j)) • pr 0 + (2 * p 1) • pr 1))) p := by
          convert htot using 1
          funext q
          change q 2 ^ 2 + basePoly g (q 0) (q 1) = q 2 ^ 2 + holePoly j (q 0) (q 1) * Q q
          rw [congrFun hbase_eq q]
        simpa [hj0] using htot'.fderiv
      have hcirc : (p 0 - holeCenter j) ^ 2 + (p 1) ^ 2 = 1 := by
        unfold holePoly at hj0; linarith
      by_cases hx0 : p 0 - holeCenter j ≠ 0
      · refine ⟨0, ?_⟩
        rw [hfd]
        simp only [pr, basisVector]
        simp [hQp_ne, hx0]
      · push Not at hx0
        have hy0 : p 1 ≠ 0 := by intro hy; rw [hx0, hy] at hcirc; linarith
        refine ⟨1, ?_⟩
        rw [hfd]
        simp only [pr, basisVector]
        simp [hQp_ne, hy0]

/-! ### 4. Smooth manifold structure, orientability, and immersion into `R 3` -/

/-- Chosen regular coordinate direction at each point `p : Surface g`. -/
def regularCoord (g : ℕ) (p : Surface g) : Fin 3 :=
  Classical.choose (surfaceEq_regular g p.1 p.2)

lemma regularCoord_spec (g : ℕ) (p : Surface g) :
    fderiv ℝ (surfaceEq g) p.1 (basisVector (regularCoord g p)) ≠ 0 :=
  Classical.choose_spec (surfaceEq_regular g p.1 p.2)

/-- Smooth slice chart around `p : Surface g`. -/
def surfaceChart (g : ℕ) (p : Surface g) : OpenPartialHomeomorph (Surface g) (R 2) :=
  regularSliceChart (surfaceEq g) (surfaceEq_contDiff g) p (regularCoord g p) (regularCoord_spec g p)

instance (g : ℕ) : ChartedSpace (R 2) (Surface g) where
  atlas := Set.range (surfaceChart g)
  chartAt := surfaceChart g
  mem_chart_source p := mem_regularSliceChart_source _ _ p _ _
  chart_mem_atlas p := ⟨p, rfl⟩

instance (g : ℕ) : IsManifold 𝓘(ℝ, R 2) ∞ (Surface g) := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, R 2) ∞ (Surface g) ?_
  rintro e e' ⟨p, rfl⟩ ⟨q, rfl⟩
  have he : ContDiffOn ℝ ∞ (Subtype.val ∘ (surfaceChart g p).symm) (surfaceChart g p).target :=
    regularSliceChart_val_symm_contDiffOn (surfaceEq g) (surfaceEq_contDiff g) p
      (regularCoord g p) (regularCoord_spec g p)
  have hcomp : ContDiffOn ℝ ∞ (dropCoord (regularCoord g q) ∘ (Subtype.val ∘ (surfaceChart g p).symm))
      ((surfaceChart g p).symm ≫ₕ surfaceChart g q).source :=
    ((dropCoord (regularCoord g q)).contDiff.comp_contDiffOn he).mono
      (by
        intro u hu
        exact hu.1)
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, preimage_id_eq, range_id,
    inter_univ, Function.comp_id, Function.id_comp, id_eq]
  exact hcomp.congr fun u _ => rfl

/-- The canonical embedding `Surface g → R 3` is a smooth immersion. -/
theorem surfaceEmbed_immersion (g : ℕ) : Immersion 2 (surfaceEmbed g) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, p, rfl⟩
    exact regularSliceChart_val_symm_contDiffOn (surfaceEq g) (surfaceEq_contDiff g) p
      (regularCoord g p) (regularCoord_spec g p)
  · rintro ⟨c, p, rfl⟩ x hx
    change Function.Injective (fderiv ℝ (Subtype.val ∘ (surfaceChart g p).symm) x)
    have hcd : ContDiffOn ℝ ∞ (Subtype.val ∘ (surfaceChart g p).symm) (surfaceChart g p).target :=
      regularSliceChart_val_symm_contDiffOn (surfaceEq g) (surfaceEq_contDiff g) p
        (regularCoord g p) (regularCoord_spec g p)
    have hdiff : DifferentiableAt ℝ (Subtype.val ∘ (surfaceChart g p).symm) x :=
      (hcd.contDiffAt ((surfaceChart g p).open_target.mem_nhds hx)).differentiableAt (by simp)
    have hleft_ev : (dropCoord (regularCoord g p) ∘ (Subtype.val ∘ (surfaceChart g p).symm)) =ᶠ[𝓝 x] id := by
      filter_upwards [(surfaceChart g p).open_target.mem_nhds hx] with u hu
      exact regularSliceChart_drop_comp_val_symm (surfaceEq g) (surfaceEq_contDiff g) p
        (regularCoord g p) (regularCoord_spec g p) hu
    have hfd_comp : (dropCoord (regularCoord g p)).comp
        (fderiv ℝ (Subtype.val ∘ (surfaceChart g p).symm) x) =
        ContinuousLinearMap.id ℝ (R 2) := by
      have h1 : fderiv ℝ (dropCoord (regularCoord g p) ∘ (Subtype.val ∘ (surfaceChart g p).symm)) x =
          (dropCoord (regularCoord g p)).comp (fderiv ℝ (Subtype.val ∘ (surfaceChart g p).symm) x) := by
        rw [fderiv_comp x (dropCoord (regularCoord g p)).differentiableAt hdiff,
          (dropCoord (regularCoord g p)).fderiv]
      rw [← h1, hleft_ev.fderiv_eq, fderiv_id]
    intro v w hvw
    have hdrop := congrArg (fun u => dropCoord (regularCoord g p) u) hvw
    have hv : dropCoord (regularCoord g p) (fderiv ℝ (Subtype.val ∘ (surfaceChart g p).symm) x v) = v :=
      DFunLike.congr_fun hfd_comp v
    have hw : dropCoord (regularCoord g p) (fderiv ℝ (Subtype.val ∘ (surfaceChart g p).symm) x w) = w :=
      DFunLike.congr_fun hfd_comp w
    rw [← hv, ← hw, hdrop]

/-- Gradient vector field of `surfaceEq g` in `R 3`. -/
def surfaceGrad (g : ℕ) (p : R 3) : R 3 :=
  fun j => fderiv ℝ (surfaceEq g) p (basisVector j)

lemma surfaceGrad_sq_pos (g : ℕ) (p : Surface g) :
    0 < ∑ j : Fin 3, (surfaceGrad g p.1 j) ^ 2 := by
  obtain ⟨j, hj⟩ := surfaceEq_regular g p.1 p.2
  have hterm : 0 < (surfaceGrad g p.1 j) ^ 2 := sq_pos_of_ne_zero hj
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun i : Fin 3 => (surfaceGrad g p.1 i) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j))

/-- Global smooth unit normal vector field on `Surface g` (certifying orientability). -/
def surfaceUnitNormal (g : ℕ) (p : Surface g) : R 3 :=
  (Real.sqrt (∑ j : Fin 3, (surfaceGrad g p.1 j) ^ 2))⁻¹ • surfaceGrad g p.1

theorem surfaceUnitNormal_unit (g : ℕ) (p : Surface g) :
    surfaceUnitNormal g p ⬝ᵥ surfaceUnitNormal g p = 1 := by
  have hpos := surfaceGrad_sq_pos g p
  unfold surfaceUnitNormal
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  change (Real.sqrt (∑ j : Fin 3, (surfaceGrad g p.1 j) ^ 2))⁻¹ *
      ((Real.sqrt (∑ j : Fin 3, (surfaceGrad g p.1 j) ^ 2))⁻¹ *
        ∑ j : Fin 3, surfaceGrad g p.1 j * surfaceGrad g p.1 j) = 1
  simp_rw [← sq]
  have hs : Real.sqrt (∑ j : Fin 3, (surfaceGrad g p.1 j) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

theorem surfaceUnitNormal_smooth (g : ℕ) : SmoothMap 2 (surfaceUnitNormal g) := by
  intro c
  have he : ContDiffOn ℝ ∞ (localMap (surfaceEmbed g) c) c.val.target :=
    (surfaceEmbed_immersion g).1 c
  have hgrad_cd : ContDiff ℝ ∞ (surfaceGrad g) := by
    refine contDiff_pi.mpr fun j => ?_
    exact ((surfaceEq_contDiff g).fderiv_right (by simp)).clm_apply contDiff_const
  have hgrad_local : ContDiffOn ℝ ∞ (fun x => surfaceGrad g (localMap (surfaceEmbed g) c x))
      c.val.target := hgrad_cd.comp_contDiffOn he
  have hsum_cd : ContDiffOn ℝ ∞ (fun x => ∑ j : Fin 3, (surfaceGrad g (localMap (surfaceEmbed g) c x) j) ^ 2)
      c.val.target := ContDiffOn.sum fun j _ => ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) j).comp_contDiffOn hgrad_local).pow 2
  have hinv_cd : ContDiffOn ℝ ∞ (fun x => (Real.sqrt (∑ j : Fin 3, (surfaceGrad g (localMap (surfaceEmbed g) c x) j) ^ 2))⁻¹)
      c.val.target := by
    intro x hx
    have hpos : 0 < ∑ j : Fin 3, (surfaceGrad g (localMap (surfaceEmbed g) c x) j) ^ 2 :=
      surfaceGrad_sq_pos g (c.val.symm x)
    have hsqrt : ContDiffWithinAt ℝ ∞
        (fun y => Real.sqrt (∑ j : Fin 3, (surfaceGrad g (localMap (surfaceEmbed g) c y) j) ^ 2))
        c.val.target x :=
      (Real.contDiffAt_sqrt hpos.ne').comp_contDiffWithinAt x (hsum_cd x hx)
    exact hsqrt.inv (Real.sqrt_pos.mpr hpos).ne'
  exact hinv_cd.smul hgrad_local

theorem surfaceUnitNormal_ortho (g : ℕ) (c : Chart 2 (Surface g)) {x : R 2}
    (hx : x ∈ c.val.target) (v : R 2) :
    surfaceUnitNormal g (c.val.symm x) ⬝ᵥ fderiv ℝ (localMap (surfaceEmbed g) c) x v = 0 := by
  have he : ContDiffOn ℝ ∞ (localMap (surfaceEmbed g) c) c.val.target :=
    (surfaceEmbed_immersion g).1 c
  have hdiff : DifferentiableAt ℝ (localMap (surfaceEmbed g) c) x :=
    (he.contDiffAt (c.val.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hzero : (surfaceEq g ∘ localMap (surfaceEmbed g) c) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [c.val.open_target.mem_nhds hx] with y hy
    exact (c.val.symm y).2
  have hfd0 : fderiv ℝ (surfaceEq g) (localMap (surfaceEmbed g) c x)
      (fderiv ℝ (localMap (surfaceEmbed g) c) x v) = 0 := by
    have h1 := fderiv_comp x ((surfaceEq_contDiff g).differentiable (by simp) _) hdiff
    have h2 : fderiv ℝ (surfaceEq g ∘ localMap (surfaceEmbed g) c) x = 0 := by
      rw [hzero.fderiv_eq, fderiv_const_apply]
    have h3 := congrArg (fun L : R 2 →L[ℝ] ℝ => L v) (h1.symm.trans h2)
    simpa using h3
  have hdot : surfaceGrad g (c.val.symm x).1 ⬝ᵥ fderiv ℝ (localMap (surfaceEmbed g) c) x v =
      fderiv ℝ (surfaceEq g) (c.val.symm x).1 (fderiv ℝ (localMap (surfaceEmbed g) c) x v) := by
    set w := fderiv ℝ (localMap (surfaceEmbed g) c) x v
    conv_rhs => rw [← basis_sum w]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, surfaceGrad]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  unfold surfaceUnitNormal
  rw [smul_dotProduct, smul_eq_mul, hdot, show (c.val.symm x).1 = localMap (surfaceEmbed g) c x from rfl,
    hfd0, mul_zero]

/-! ### 5. Unconditional Gromov 78 equal-metrics approximation for every genus `g : ℕ` -/

/-- For every genus `g : ℕ`, the explicit compact connected orientable embedded surface
`Surface g ⊆ ℝ³` unconditionally satisfies Gromov 78 finite-tuple approximation in `ℝ⁷`. -/
theorem gromov78_surface_genus (g : ℕ) : Density 2 (Surface g) 7 :=
  gromov78_embedded_surfaces (Surface g)
    ⟨surfaceEmbed g, surfaceEmbed_injective g, surfaceEmbed_immersion g⟩

end Wave3.Equal
