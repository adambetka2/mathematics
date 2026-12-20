import higher_order_pde.higher_isometric.all_points.statement

/-!
Independent statement audit for `HigherOrderPDE.HigherIsometric.AllPoints.Statement`
against existing `HigherOrderPDE` definitions and Mathlib, verified BEFORE proving the main
theorems.

Checks performed:
1. Exact dimensions and thresholds (`qThreshold 2 = 8`, `symDim 2 2 = 3`, `symDim 2 4 = 5`,
   `Fintype.card (Slot2 2) = 8`).
2. Explicit formulas for all 3 metric components `(0,0), (0,1), (1,1)` and all 5 quartic
   components `0000, 0001, 0011, 0111, 1111` of `Psi2` for `n = 2`, plus agreement of the
   3-term symmetrization with full `S₄` averaging `symTen` and coordinate derivatives `d1`/`d2`.
3. Domains, support (`Off K ↔ tsupport ⊆ K`, `HasCompactSupport`), regularity
   (`Reg ↔ ∃ O, IsOpen O ∧ x ∈ O ∧ ContDiffOn`), signs (exact first variation and formal
   adjoint sign), and exact quantifier-order preservation (showing `AllPointsOpenness2`
   and `HasRegularCoverPsi2` imply the exact expanded target statement).
4. A concrete nonvacuous smooth example `f₀ : R 2 → R 9` with nontrivial induced metric
   `metric2 f₀ 0 = I₂` and nontrivial quartic `extrinsic4 f₀ 0` (`K⁺₀₀₀₀ = 1`, `K⁺₀₀₁₁ = 2/3`,
   `K⁺₁₁₁₁ = 1`), plus a nonvacuous compact pair `K ⊆ interior L`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Manifold
open Filter Topology Set Metric
open Gromov Gromov.Jets Gromov.Universal Gromov.Nash Gromov.Targets
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.MongeAmpere HigherOrderPDE.HigherIsometric
open HigherOrderPDE.HigherIsometric.AllPoints

namespace HigherOrderPDE.HigherIsometric.AllPoints.StatementAudit

/-! ### 1. Dimensions, Thresholds, and Slot Cardinalities -/

theorem threshold_values :
    symDim 1 2 = 1 ∧ symDim 1 4 = 1 ∧ qThreshold 1 = 2 ∧
    symDim 2 2 = 3 ∧ symDim 2 4 = 5 ∧ qThreshold 2 = 8 ∧
    symDim 3 2 = 6 ∧ symDim 3 4 = 15 ∧ qThreshold 3 = 21 := by
  decide

theorem slot_cards_n2 :
    Fintype.card (SymSlotP 2 2) = 3 ∧
    Fintype.card (SymSlotP 2 4) = 5 ∧
    Fintype.card (Slot2 2) = 8 := by
  have h2 : Fintype.card (SymSlotP 2 2) = 3 := by
    rw [Sym.card_sym_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]; decide
  have h4 : Fintype.card (SymSlotP 2 4) = 5 := by
    rw [Sym.card_sym_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]; decide
  refine ⟨h2, h4, ?_⟩
  rw [Fintype.card_sum, h2, h4]

/-! ### 2. Exact 3 Metric and 5 Quartic Components of `Psi2` (`n = 2`) and Symmetrization -/

section ComponentsN2

variable {q : ℕ} (f : R 2 → R q) (x : R 2)

/-- Explicit formulas for all 3 independent metric components `(0,0), (0,1), (1,1)` of `Psi2`,
plus symmetry `(1,0) = (0,1)`. -/
theorem metric2_three_components :
    (Psi2 f x).1 0 0 = ∑ r : Fin q, d1 0 f x r ^ 2 ∧
    (Psi2 f x).1 0 1 = ∑ r : Fin q, d1 0 f x r * d1 1 f x r ∧
    (Psi2 f x).1 1 0 = (Psi2 f x).1 0 1 ∧
    (Psi2 f x).1 1 1 = ∑ r : Fin q, d1 1 f x r ^ 2 := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · change (∑ r : Fin q, d1 0 f x r * d1 0 f x r) = ∑ r : Fin q, d1 0 f x r ^ 2
    exact Finset.sum_congr rfl fun _ _ => (sq _).symm
  · change (∑ r : Fin q, d1 1 f x r * d1 0 f x r) = ∑ r : Fin q, d1 0 f x r * d1 1 f x r
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · change (∑ r : Fin q, d1 1 f x r * d1 1 f x r) = ∑ r : Fin q, d1 1 f x r ^ 2
    exact Finset.sum_congr rfl fun _ _ => (sq _).symm

/-- Explicit formulas for all 5 independent quartic components `0000, 0001, 0011, 0111, 1111`
of `Psi2` for smooth `f` in `n = 2`, checking the exact `(1/3, 2/3)` symmetrization on `0011`
and Schwarz symmetry `d2 1 0 = d2 0 1`. -/
theorem extrinsic4_five_components (hf : ContDiffAt ℝ ∞ f x) :
    (Psi2 f x).2 ![0, 0, 0, 0] = ∑ r : Fin q, d2 0 0 f x r ^ 2 ∧
    (Psi2 f x).2 ![0, 0, 0, 1] = ∑ r : Fin q, d2 0 0 f x r * d2 0 1 f x r ∧
    (Psi2 f x).2 ![0, 0, 1, 1] =
      (1 / 3 : ℝ) * ∑ r : Fin q, (d2 0 0 f x r * d2 1 1 f x r + 2 * d2 0 1 f x r ^ 2) ∧
    (Psi2 f x).2 ![0, 1, 1, 1] = ∑ r : Fin q, d2 0 1 f x r * d2 1 1 f x r ∧
    (Psi2 f x).2 ![1, 1, 1, 1] = ∑ r : Fin q, d2 1 1 f x r ^ 2 := by
  have _ := hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Psi2, extrinsic4, gram2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  · simp only [Psi2, extrinsic4, gram2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  · simp only [Psi2, extrinsic4, gram2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => by ring
  · simp only [Psi2, extrinsic4, gram2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  · simp only [Psi2, extrinsic4, gram2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring

/-- Exact agreement of `extrinsic4` with the full `S₄` symmetrization `symTen (gram2 f x)`
and with Mathlib's `iteratedFDeriv ℝ 2`, plus Schwarz symmetry `d2 1 0 = d2 0 1`. -/
theorem extrinsic4_symmetrization_and_iteratedFDeriv (hf : ContDiffAt ℝ ∞ f x) :
    (Psi2 f x).2 = symTen (gram2 f x) ∧
    ValidTarget2 (Psi2 f x) ∧
    d2 1 0 f x = d2 0 1 f x ∧
    ∀ i j : Fin 2, d2 i j f x = iteratedFDeriv ℝ 2 f x ![basisVector i, basisVector j] := by
  refine ⟨extrinsic4_eq_symTen hf, psi2_valid hf, d2_comm hf 1 0, fun i j => ?_⟩
  rw [d2_eq_fderiv2 hf, iteratedFDeriv_two_apply]
  rfl

end ComponentsN2

/-! ### 3. Domains, Support, Regularity, Signs, and Quantifier-Order Audit -/

section SemanticsAudit

variable {n q : ℕ}

/-- `Reg f x` matches smoothness on an open neighborhood of `x`. -/
theorem reg_iff_open_contDiffOn {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R n → F} {x : R n} :
    Reg f x ↔ ∃ O, IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ ∞ f O := by
  constructor
  · exact Reg.openSet
  · rintro ⟨O, hO, hx, hf⟩
    filter_upwards [hO.eventually_mem hx] with y hy
    exact hf.contDiffAt (hO.mem_nhds hy)

/-- Support check: for closed `K`, `Off K u` is equivalent to `tsupport u ⊆ K`,
and for compact `K`, it implies Mathlib's `HasCompactSupport u`. -/
theorem support_audit {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (R n)} (hK : IsCompact K) {u : R n → F} :
    (Off K u ↔ tsupport u ⊆ K) ∧ (Off K u → HasCompactSupport u) := by
  have hiff : Off K u ↔ tsupport u ⊆ K := by
    constructor
    · intro h
      refine closure_minimal (fun x hx => ?_) hK.isClosed
      by_contra hxK
      exact hx (h x hxK)
    · intro h x hxK
      by_contra hne
      exact hxK (h (subset_closure hne))
  exact ⟨hiff, fun h => hK.of_isClosed_subset isClosed_closure (hiff.mp h)⟩

private lemma d1_smul_real {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R n → F} {x : R n} (hf : DifferentiableAt ℝ f x) (c : ℝ) (i : Fin n) :
    d1 i (c • f) x = c • d1 i f x := by
  unfold d1
  rw [fderiv_const_smul hf]
  rfl

/-- Sign check: `linPsi2 f u x` is the exact Mathlib first derivative of `t ↦ Psi2 (f + t • u) x`
at `t = 0` on both the metric and quartic components. -/
theorem psi2_first_variation_signs {f u : R n → R q} {x : R n}
    (hf : Reg f x) (hu : Reg u x) :
    (∀ i j : Fin n,
      HasDerivAt (fun t : ℝ => (Psi2 (f + t • u) x).1 i j) ((linPsi2 f u x).1 i j) 0) ∧
    (∀ I : Fin 4 → Fin n,
      HasDerivAt (fun t : ℝ => (Psi2 (f + t • u) x).2 I) ((linPsi2 f u x).2 I) 0) := by
  have hlin (t : ℝ) :
      Psi2 (f + t • u) x = Psi2 f x + t • linPsi2 f u x + (t * t) • Psi2 u x := by
    have htu : Reg (t • u) x := hu.mono fun _ hy => hy.const_smul t
    rw [psi2_exact_quadratic hf htu]
    apply Prod.ext
    · ext i j
      simp only [Psi2, linPsi2, metric2, linMetric2, Prod.fst_add, Prod.smul_fst,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        d1_smul_real (hu.atPt.differentiableAt (by simp)) t]
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
      · refine Finset.sum_congr rfl fun _ _ => by ring
    · ext I
      have hd2 (a b : Fin n) : d2 a b (t • u) x = t • d2 a b u x := by
        have he : d1 b (t • u) =ᶠ[𝓝 x] t • d1 b u :=
          hu.mono fun _ hy => d1_smul_real (hy.differentiableAt (by simp)) t b
        rw [d2, d1_congr he a]
        exact d1_smul_real ((reg_d1 hu b).atPt.differentiableAt (by simp)) t a
      have hLG (J : Fin 4 → Fin n) : linGram2 f (t • u) x J = t * linGram2 f u x J := by
        unfold linGram2; simp only [hd2, Pi.smul_apply, smul_eq_mul]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
      have hGG (J : Fin 4 → Fin n) : gram2 (t • u) x J = (t * t) * gram2 u x J := by
        unfold gram2; simp only [hd2, Pi.smul_apply, smul_eq_mul]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
      simp only [Psi2, linPsi2, extrinsic4, linExtrinsic4, Prod.snd_add, Prod.smul_snd,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hLG, hGG]
      ring
  have hpoly (a b c : ℝ) : HasDerivAt (fun t : ℝ => a + t * b + (t * t) * c) b 0 := by
    have ht := hasDerivAt_id' (0 : ℝ)
    simpa using ((hasDerivAt_const (0 : ℝ) a).fun_add (ht.mul_const b)).fun_add
      ((ht.fun_mul ht).mul_const c)
  refine ⟨fun i j =>
      (hpoly ((Psi2 f x).1 i j) ((linPsi2 f u x).1 i j) ((Psi2 u x).1 i j)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_),
    fun I =>
      (hpoly ((Psi2 f x).2 I) ((linPsi2 f u x).2 I) ((Psi2 u x).2 I)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)⟩
  · have := congrFun (congrFun (congrArg Prod.fst (hlin t)) i) j
    simpa [smul_eq_mul] using this
  · have := congrFun (congrArg Prod.snd (hlin t)) I
    simpa [smul_eq_mul] using this

/-- Sign check on the formal adjoint polynomial system: `F_Psi2` decomposes as `div2 flux2 + div flux1`
and transposes to `linPsi2_op` with the exact sign `-h` required by `right_inverseT`. -/
theorem formal_adjoint_sign_audit {S : Type} [CommRing S] [Algebra ℝ S]
    (P : Realization n q S) (s : Slot2 n) (h : S) (r : Fin q) :
    F_Psi2 n q r = div2 (nextT q) (flux2Psi2 n q r) + Gromov.div (nextT q) (flux1Psi2 n q r) ∧
    adjT P s h (F_Psi2 n q r) = linPsi2_op P s (Pi.single r (-h)) :=
  ⟨F_Psi2_eq_div2_add_div r, adjT_F_Psi2 P s h r⟩

/-- Nonemptiness of any strong Whitney open-dense set `U` (`StrongGeneric n q U`). -/
theorem strongGeneric_nonempty {U : Set (R n → R q)} (hU : StrongGeneric n q U) :
    U.Nonempty := by
  let c₀ : Chart n (R n) := ⟨OpenPartialHomeomorph.refl (R n), by simp [atlas]⟩
  let K : ℕ → Set (R n) := fun _ => ∅
  have hKcomp : ∀ i, IsCompact (K i) := fun _ => isCompact_empty
  have hKin : ∀ i, K i ⊆ c₀.val.source := fun _ _ hx => hx.elim
  have hKlf : LocallyFinite K := fun _ =>
    ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset fun _ ⟨_, hx, _⟩ => hx⟩
  let w : Window n (R n) := ⟨0, fun _ => c₀, K, hKcomp, hKin, hKlf, fun _ => 1, fun _ => zero_lt_one⟩
  obtain ⟨Y, hYU, _⟩ := hU.2.2 0 contDiff_const w
  exact ⟨Y, hYU⟩

/-- Explicit quantifier-order and implication audit: `AllPointsOpenness2 n q` is definitionally
identical to the exact requested target proposition (and `HasRegularCoverPsi2 n q` implies it
directly with zero intermediate weakening). -/
theorem exact_target_implication_audit :
    (AllPointsOpenness2 n q ↔
      ∃ (d : ℕ) (M : GenMachine (psi2Op n q) d) (U : Set (R n → R q)),
        StrongGeneric n q U ∧
        ∀ X ∈ U,
          (∀ x : R n, jet d X x ∈ M.domain) ∧
          ∀ K L : Set (R n), IsCompact K → IsCompact L → K ⊆ interior L →
            UniformCompactOpen (Psi2 (n := n) (q := q)) ValidTarget2 X K L) ∧
    (HasRegularCoverPsi2 n q →
      ∃ (d : ℕ) (M : GenMachine (psi2Op n q) d) (U : Set (R n → R q)),
        StrongGeneric n q U ∧
        ∀ X ∈ U,
          (∀ x : R n, jet d X x ∈ M.domain) ∧
          ∀ K L : Set (R n), IsCompact K → IsCompact L → K ⊆ interior L →
            UniformCompactOpen (Psi2 (n := n) (q := q)) ValidTarget2 X K L) :=
  ⟨Iff.rfl, allPointsOpenness2_of_cover⟩

end SemanticsAudit

/-! ### 4. Concrete Nonvacuous Example (`n = 2, q = 9`) -/

section NonvacuousExample

/-- Explicit smooth test map `f₀ : ℝ² → ℝ⁹`,
`f₀(x₀, x₁) = (x₀, x₁, x₀²/2, x₀ x₁, x₁²/2, 0, 0, 0, 0)`. -/
def exampleMap : R 2 → R 9 := fun x r =>
  match r.val with
  | 0 => x 0
  | 1 => x 1
  | 2 => (1 / 2 : ℝ) * (x 0 * x 0)
  | 3 => x 0 * x 1
  | 4 => (1 / 2 : ℝ) * (x 1 * x 1)
  | _ => 0

private lemma contDiff_coord2 (k : Fin 2) : ContDiff ℝ ∞ (fun x : R 2 => x k) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) k).contDiff

lemma exampleMap_smooth : ContDiff ℝ ∞ exampleMap := by
  refine contDiff_pi.mpr fun r => ?_
  fin_cases r
  · exact contDiff_coord2 0
  · exact contDiff_coord2 1
  · exact contDiff_const.mul ((contDiff_coord2 0).mul (contDiff_coord2 0))
  · exact (contDiff_coord2 0).mul (contDiff_coord2 1)
  · exact contDiff_const.mul ((contDiff_coord2 1).mul (contDiff_coord2 1))
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

private lemma d1_coord_proj (i k : Fin 2) (x : R 2) :
    d1 i (fun y : R 2 => y k) x = if k = i then 1 else 0 := by
  unfold d1
  have h : (fun y : R 2 => y k) = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) k) := rfl
  rw [h, ContinuousLinearMap.fderiv]
  simp [basisVector, Pi.single_apply]

private lemma d1_coord_mul (i a b : Fin 2) (x : R 2) :
    d1 i (fun y : R 2 => y a * y b) x =
      (if a = i then 1 else 0) * x b + x a * (if b = i then 1 else 0) := by
  have ha : DifferentiableAt ℝ (fun y : R 2 => y a) x :=
    (contDiff_coord2 a).differentiable (by simp) x
  have hb : DifferentiableAt ℝ (fun y : R 2 => y b) x :=
    (contDiff_coord2 b).differentiable (by simp) x
  unfold d1
  rw [fderiv_fun_mul ha hb]
  change x a * d1 i (fun y : R 2 => y b) x + x b * d1 i (fun y : R 2 => y a) x = _
  rw [d1_coord_proj, d1_coord_proj]
  ring

private lemma d1_exampleMap_coord (i : Fin 2) (r : Fin 9) (x : R 2) :
    d1 i exampleMap x r =
      match r.val with
      | 0 => if (0 : Fin 2) = i then 1 else 0
      | 1 => if (1 : Fin 2) = i then 1 else 0
      | 2 => (if (0 : Fin 2) = i then 1 else 0) * x 0
      | 3 => (if (0 : Fin 2) = i then 1 else 0) * x 1 + x 0 * (if (1 : Fin 2) = i then 1 else 0)
      | 4 => (if (1 : Fin 2) = i then 1 else 0) * x 1
      | _ => 0 := by
  have hproj : d1 i exampleMap x r = d1 i (fun y => exampleMap y r) x := by
    let p : R 9 →L[ℝ] ℝ := ContinuousLinearMap.proj r
    have hc : (fun y => exampleMap y r) = p ∘ exampleMap := rfl
    unfold d1
    rw [hc, fderiv_comp x p.differentiableAt (exampleMap_smooth.differentiable (by simp) x),
      p.fderiv]
    rfl
  rw [hproj]
  fin_cases r
  · exact d1_coord_proj i 0 x
  · exact d1_coord_proj i 1 x
  · have hmul : (fun y : R 2 => exampleMap y ⟨2, by decide⟩) =
        (1 / 2 : ℝ) • (fun y : R 2 => y 0 * y 0) := rfl
    change d1 i (fun y : R 2 => exampleMap y ⟨2, by decide⟩) x = (if (0 : Fin 2) = i then 1 else 0) * x 0
    rw [hmul, d1_smul_real
      (((contDiff_coord2 0).mul (contDiff_coord2 0)).differentiable (by simp) x),
      smul_eq_mul, d1_coord_mul]
    ring
  · exact d1_coord_mul i 0 1 x
  · have hmul : (fun y : R 2 => exampleMap y ⟨4, by decide⟩) =
        (1 / 2 : ℝ) • (fun y : R 2 => y 1 * y 1) := rfl
    change d1 i (fun y : R 2 => exampleMap y ⟨4, by decide⟩) x = (if (1 : Fin 2) = i then 1 else 0) * x 1
    rw [hmul, d1_smul_real
      (((contDiff_coord2 1).mul (contDiff_coord2 1)).differentiable (by simp) x),
      smul_eq_mul, d1_coord_mul]
    ring
  · change d1 i (fun _ : R 2 => (0 : ℝ)) x = 0; unfold d1; simp
  · change d1 i (fun _ : R 2 => (0 : ℝ)) x = 0; unfold d1; simp
  · change d1 i (fun _ : R 2 => (0 : ℝ)) x = 0; unfold d1; simp
  · change d1 i (fun _ : R 2 => (0 : ℝ)) x = 0; unfold d1; simp

private lemma d2_exampleMap_coord (i j : Fin 2) (r : Fin 9) (x : R 2) :
    d2 i j exampleMap x r =
      match r.val with
      | 2 => if (0 : Fin 2) = j ∧ (0 : Fin 2) = i then 1 else 0
      | 3 => (if (0 : Fin 2) = j ∧ (1 : Fin 2) = i then 1 else 0) +
             (if (0 : Fin 2) = i ∧ (1 : Fin 2) = j then 1 else 0)
      | 4 => if (1 : Fin 2) = j ∧ (1 : Fin 2) = i then 1 else 0
      | _ => 0 := by
  have hd1sm : ContDiff ℝ ∞ (d1 j exampleMap) :=
    (exampleMap_smooth.fderiv_right (by simp)).clm_apply contDiff_const
  have hproj : d2 i j exampleMap x r = d1 i (fun y => d1 j exampleMap y r) x := by
    let p : R 9 →L[ℝ] ℝ := ContinuousLinearMap.proj r
    have hcomp := fderiv_comp x p.differentiableAt (hd1sm.differentiable (by simp) x)
    rw [p.fderiv] at hcomp
    exact (congrArg (fun L : R 2 →L[ℝ] ℝ => L (basisVector i)) hcomp).symm
  rw [hproj]
  have hfn : (fun y => d1 j exampleMap y r) = fun y =>
      match r.val with
      | 0 => if (0 : Fin 2) = j then 1 else 0
      | 1 => if (1 : Fin 2) = j then 1 else 0
      | 2 => (if (0 : Fin 2) = j then 1 else 0) * y 0
      | 3 => (if (0 : Fin 2) = j then 1 else 0) * y 1 + y 0 * (if (1 : Fin 2) = j then 1 else 0)
      | 4 => (if (1 : Fin 2) = j then 1 else 0) * y 1
      | _ => 0 := funext fun y => d1_exampleMap_coord j r y
  rw [hfn]
  fin_cases r
  · change d1 i (fun _ : R 2 => _) x = 0; unfold d1; simp
  · change d1 i (fun _ : R 2 => _) x = 0; unfold d1; simp
  · change d1 i ((if (0 : Fin 2) = j then (1 : ℝ) else 0) • (fun y : R 2 => y 0)) x = _
    rw [d1_smul_real ((contDiff_coord2 0).differentiable (by simp) x), smul_eq_mul, d1_coord_proj]
    fin_cases i <;> fin_cases j <;> norm_num
  · have h3 : (fun y : R 2 => (if (0 : Fin 2) = j then (1 : ℝ) else 0) * y 1 +
          y 0 * (if (1 : Fin 2) = j then (1 : ℝ) else 0)) =
        ((if (0 : Fin 2) = j then (1 : ℝ) else 0) • (fun y : R 2 => y 1)) +
        ((if (1 : Fin 2) = j then (1 : ℝ) else 0) • (fun y : R 2 => y 0)) := by
      ext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    change d1 i (fun y : R 2 => (if (0 : Fin 2) = j then (1 : ℝ) else 0) * y 1 +
      y 0 * (if (1 : Fin 2) = j then (1 : ℝ) else 0)) x = _
    rw [h3, d1_add
        (((contDiff_coord2 1).differentiable (by simp) x).const_smul _)
        (((contDiff_coord2 0).differentiable (by simp) x).const_smul _),
      d1_smul_real ((contDiff_coord2 1).differentiable (by simp) x),
      d1_smul_real ((contDiff_coord2 0).differentiable (by simp) x),
      smul_eq_mul, smul_eq_mul, d1_coord_proj, d1_coord_proj]
    fin_cases i <;> fin_cases j <;> norm_num
  · change d1 i ((if (1 : Fin 2) = j then (1 : ℝ) else 0) • (fun y : R 2 => y 1)) x = _
    rw [d1_smul_real ((contDiff_coord2 1).differentiable (by simp) x), smul_eq_mul, d1_coord_proj]
    fin_cases i <;> fin_cases j <;> norm_num
  · change d1 i (fun _ : R 2 => (0 : ℝ)) x = 0; unfold d1; simp
  · change d1 i (fun _ : R 2 => (0 : ℝ)) x = 0; unfold d1; simp
  · change d1 i (fun _ : R 2 => (0 : ℝ)) x = 0; unfold d1; simp
  · change d1 i (fun _ : R 2 => (0 : ℝ)) x = 0; unfold d1; simp

/-- Nonvacuous concrete audit for `n = 2, q = 9`: `exampleMap` is smooth, lands in `ValidTarget2`,
induces the standard Euclidean metric `I₂` at `0`, induces the nontrivial quartic
`(K⁺₀₀₀₀, K⁺₀₀₀₁, K⁺₀₀₁₁, K⁺₀₁₁₁, K⁺₁₁₁₁) = (1, 0, 2/3, 0, 1)` at `0`, and admits an explicit
compact nested pair `K ⊆ interior L`. -/
theorem nonvacuous_example_2_9 :
    ContDiff ℝ ∞ exampleMap ∧
    (∀ x : R 2, ValidTarget2 (Psi2 exampleMap x)) ∧
    (Psi2 exampleMap 0).1 0 0 = 1 ∧
    (Psi2 exampleMap 0).1 0 1 = 0 ∧
    (Psi2 exampleMap 0).1 1 1 = 1 ∧
    (Psi2 exampleMap 0).2 ![0, 0, 0, 0] = 1 ∧
    (Psi2 exampleMap 0).2 ![0, 0, 0, 1] = 0 ∧
    (Psi2 exampleMap 0).2 ![0, 0, 1, 1] = (2 / 3 : ℝ) ∧
    (Psi2 exampleMap 0).2 ![0, 1, 1, 1] = 0 ∧
    (Psi2 exampleMap 0).2 ![1, 1, 1, 1] = 1 ∧
    ∃ K L : Set (R 2), K.Nonempty ∧ IsCompact K ∧ IsCompact L ∧ K ⊆ interior L := by
  have hm := metric2_three_components exampleMap 0
  have hq := extrinsic4_five_components exampleMap 0 exampleMap_smooth.contDiffAt
  refine ⟨exampleMap_smooth, fun x => psi2_valid exampleMap_smooth.contDiffAt,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm.1, Fin.sum_univ_succ]; simp [d1_exampleMap_coord, Fin.sum_univ_succ]
  · rw [hm.2.1, Fin.sum_univ_succ]; simp [d1_exampleMap_coord, Fin.sum_univ_succ]
  · rw [hm.2.2.2, Fin.sum_univ_succ]; simp [d1_exampleMap_coord, Fin.sum_univ_succ]
  · rw [hq.1, Fin.sum_univ_succ]; simp [d2_exampleMap_coord, Fin.sum_univ_succ]
  · rw [hq.2.1, Fin.sum_univ_succ]; simp [d2_exampleMap_coord, Fin.sum_univ_succ]
  · rw [hq.2.2.1, Fin.sum_univ_succ]; simp [d2_exampleMap_coord, Fin.sum_univ_succ]; norm_num
  · rw [hq.2.2.2.1, Fin.sum_univ_succ]; simp [d2_exampleMap_coord, Fin.sum_univ_succ]
  · rw [hq.2.2.2.2, Fin.sum_univ_succ]; simp [d2_exampleMap_coord, Fin.sum_univ_succ]
  · refine ⟨Metric.closedBall 0 1, Metric.closedBall 0 2,
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
      isCompact_closedBall 0 1, isCompact_closedBall 0 2, ?_⟩
    exact (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)).trans
      (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)

end NonvacuousExample

end HigherOrderPDE.HigherIsometric.AllPoints.StatementAudit
end

#print axioms HigherOrderPDE.HigherIsometric.AllPoints.StatementAudit.threshold_values
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.StatementAudit.slot_cards_n2
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.StatementAudit.metric2_three_components
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.StatementAudit.extrinsic4_five_components
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.StatementAudit.extrinsic4_symmetrization_and_iteratedFDeriv
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.StatementAudit.reg_iff_open_contDiffOn
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.StatementAudit.support_audit
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.StatementAudit.psi2_first_variation_signs
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.StatementAudit.formal_adjoint_sign_audit
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.StatementAudit.strongGeneric_nonempty
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.StatementAudit.exact_target_implication_audit
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.StatementAudit.nonvacuous_example_2_9
