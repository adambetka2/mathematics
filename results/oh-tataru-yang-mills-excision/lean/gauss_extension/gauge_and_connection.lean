module

public import gauss_extension.annulus

@[expose] public section

/-!
# Canonical Minimal-Norm Solver, Dual-Hardy Bound, Gauge Equivariance, and Pair Extension

This module resolves all four structural limitations noted in the base Oh–Tataru §4.2
exterior Gauss-law formalization (`gauss_extension`):

1. **Canonical Linear Minimal-Norm Solution Operator (`canonical_radial_solver`)**:
   Replaces non-canonical Hahn–Banach choice with the unique minimal-`L²`-norm solution
   `T_A(h) ∈ closure(range D_A)` constructed via continuous extension on the closed subspace
   and Hilbert-space Riesz adjoint, proving linearity in `h`, operator norm `≤ 1`, Pythagorean
   optimality, and strict uniqueness.
2. **Negative-Sobolev / Dual-Hardy Source Bound (`dual_source_solver`)**:
   Extends the radial solver from `w h ∈ L²` to ANY linear functional `Λ : tests E →ₗ[ℝ] ℝ`
   bounded by `C ‖D_A φ‖₂` (the exact dual Hardy space `(Ḣ¹_w)*`), producing the unique
   minimal-norm solution with `‖u‖₂ ≤ C`, linear in `Λ`, and specializing to `w h ∈ L²`.
3. **Exact Gauge Equivariance (`canonical_solver_gauge_equivariant` &
   `canonical_electric_extension_gauge_equivariant`)**:
   Defines smooth orthogonal gauge transformations `g : ℝ⁴ → (E ≃ₗᵢ[ℝ] E)` with connection
   transformation `A^g_v = g A_v g⁻¹ - (∂_v g) g⁻¹`, proves skewness, local `L²`, exact
   covariant-derivative equivariance `D_{A^g}(g φ) = g (D_A φ)`, Hardy invariance, and
   strict gauge equivariance of both the canonical radial solver and the canonical electric
   extension operator.
4. **Exterior Connection + Electric Pair Extension (`annular_pair_extension`)**:
   Given ANY connection `A` that is only locally `L²` and skew on the shell `R < |x| < 4R`
   together with an `L²` electric field `U` solving the Gauss law on `R < |x| < 4R`, constructs
   a jointly extended pair `(Ã, V)` on the entire exterior `|x| > R` agreeing with `(A, U)`
   on `R < |x| < 2R`, solving `D_{Ã} · V = 0` weakly on `|x| > R`, and satisfying the
   universal `L²` bound `‖V‖₂ ≤ K ‖U‖_{shell}`.
-/

set_option autoImplicit false
noncomputable section

namespace Wave3.Gauss

open MeasureTheory Set Filter Metric
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 1. Abstract Hilbert-Space Minimal-Norm & Dual Solvers -/

section AbstractHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Codomain restriction of `D : V →ₗ[ℝ] H` into its closed range `closure(range D)`. -/
def rangeClosureMap (D : V →ₗ[ℝ] H) : V →ₗ[ℝ] (LinearMap.range D).topologicalClosure :=
  D.codRestrict (LinearMap.range D).topologicalClosure
    (fun φ => subset_closure (LinearMap.mem_range_self D φ))

/-- Inclusion of `range D` into `closure(range D)`. -/
def rangeToClosure (D : V →ₗ[ℝ] H) :
    LinearMap.range D → (LinearMap.range D).topologicalClosure :=
  fun z => ⟨z.1, subset_closure z.2⟩

omit [CompleteSpace H] in
lemma rangeToClosure_isUniformInducing (D : V →ₗ[ℝ] H) :
    IsUniformInducing (rangeToClosure D) :=
  isUniformInducing_iff_uniformSpace.mpr <| by
    rw [instUniformSpaceSubtype, instUniformSpaceSubtype, ← UniformSpace.comap_comap]
    rfl

omit [CompleteSpace H] in
lemma rangeToClosure_denseRange (D : V →ₗ[ℝ] H) :
    DenseRange (rangeToClosure D) := by
  intro y
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨z, ⟨φ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp y.property ε hε
  exact ⟨rangeToClosure D ⟨D φ, ⟨φ, rfl⟩⟩, ⟨⟨D φ, ⟨φ, rfl⟩⟩, rfl⟩, hdist⟩

open scoped Classical in
/-- Factor `f : V →ₗ[ℝ] F` through `range D` as a bounded linear map when `∃ C, ∀ φ, ‖f φ‖ ≤ C ‖D φ‖`. -/
def factorOnRange (D : V →ₗ[ℝ] H) (f : V →ₗ[ℝ] F) : LinearMap.range D →L[ℝ] F :=
  if h : ∃ C : ℝ, ∀ φ : V, ‖f φ‖ ≤ C * ‖D φ‖ then
    have hker : ∀ φ : V, D φ = 0 → f φ = 0 := fun φ hφ => by
      obtain ⟨C, hC⟩ := h
      have h1 := hC φ
      rw [hφ, norm_zero, mul_zero] at h1
      exact norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _))
    let g : LinearMap.range D →ₗ[ℝ] F :=
      ((LinearMap.ker D).liftQ f (fun φ hφ => hker φ hφ)).comp
        D.quotKerEquivRange.symm.toLinearMap
    g.mkContinuousOfExistsBound <| by
      obtain ⟨C, hC⟩ := h
      refine ⟨C, fun ⟨y, φ, hφ⟩ => ?_⟩
      have hval : g ⟨y, φ, hφ⟩ = f φ := by
        subst hφ
        change ((LinearMap.ker D).liftQ f (fun ψ hψ => hker ψ hψ))
          (D.quotKerEquivRange.symm (D.rangeRestrict φ)) = f φ
        have hq : D.quotKerEquivRange (Submodule.Quotient.mk φ) = D.rangeRestrict φ := rfl
        rw [← hq, LinearEquiv.symm_apply_apply]
        rfl
      rw [hval]
      change ‖f φ‖ ≤ C * ‖y‖
      rw [← hφ]
      exact hC φ
  else 0

omit [CompleteSpace H] [CompleteSpace F] in
lemma factorOnRange_apply (D : V →ₗ[ℝ] H) (f : V →ₗ[ℝ] F)
    (h : ∃ C : ℝ, ∀ φ : V, ‖f φ‖ ≤ C * ‖D φ‖) (φ : V) :
    factorOnRange D f ⟨D φ, ⟨φ, rfl⟩⟩ = f φ := by
  have hker : ∀ ψ : V, D ψ = 0 → f ψ = 0 := fun ψ hψ => by
    obtain ⟨C, hC⟩ := h
    have h1 := hC ψ
    rw [hψ, norm_zero, mul_zero] at h1
    exact norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _))
  unfold factorOnRange
  rw [dite_eq_left_of_eq_true (eq_true h)]
  change ((LinearMap.ker D).liftQ f (fun ψ hψ => hker ψ hψ))
    (D.quotKerEquivRange.symm (D.rangeRestrict φ)) = f φ
  have hq : D.quotKerEquivRange (Submodule.Quotient.mk φ) = D.rangeRestrict φ := rfl
  rw [← hq, LinearEquiv.symm_apply_apply]
  rfl

/-- Canonical continuous linear extension of `f : V →ₗ[ℝ] F` along `D : V →ₗ[ℝ] H` to the closed
subspace `closure(range D)` via uniform dense extension (no Hahn–Banach choice!). -/
def extendToClosure (D : V →ₗ[ℝ] H) (f : V →ₗ[ℝ] F) :
    (LinearMap.range D).topologicalClosure →L[ℝ] F :=
  let g := factorOnRange D f
  let ι := rangeToClosure D
  let hU := rangeToClosure_isUniformInducing D
  let hD := rangeToClosure_denseRange D
  have hcont : Continuous ((hU.isDenseInducing hD).extend g) :=
    (uniformContinuous_uniformly_extend hU hD g.uniformContinuous).continuous
  have heq : ∀ z, (hU.isDenseInducing hD).extend g (ι z) = g z :=
    uniformly_extend_of_ind hU hD g.uniformContinuous
  { toFun := (hU.isDenseInducing hD).extend g
    map_add' := by
      refine hD.induction_on₂ ?_ ?_
      · exact isClosed_eq (hcont.comp continuous_add)
          ((hcont.comp continuous_fst).add (hcont.comp continuous_snd))
      · intro x y
        have hadd : ι x + ι y = ι (x + y) := rfl
        rw [hadd, heq, heq, heq, map_add]
    map_smul' := fun r => by
      refine fun b => hD.induction_on b ?_ ?_
      · exact isClosed_eq (hcont.comp (continuous_const_smul r))
          ((continuous_const_smul r).comp hcont)
      · intro x
        have hsm : r • ι x = ι (r • x) := rfl
        rw [hsm, heq, heq, map_smul, RingHom.id_apply]
    cont := hcont }

omit [CompleteSpace H] in
lemma extendToClosure_apply (D : V →ₗ[ℝ] H) (f : V →ₗ[ℝ] F)
    (h : ∃ C : ℝ, ∀ φ : V, ‖f φ‖ ≤ C * ‖D φ‖) (φ : V) :
    extendToClosure D f (rangeClosureMap D φ) = f φ := by
  have heq := uniformly_extend_of_ind (rangeToClosure_isUniformInducing D)
    (rangeToClosure_denseRange D) (factorOnRange D f).uniformContinuous ⟨D φ, ⟨φ, rfl⟩⟩
  exact heq.trans (factorOnRange_apply D f h φ)

omit [CompleteSpace H] in
lemma extendToClosure_norm_apply_le (D : V →ₗ[ℝ] H) (f : V →ₗ[ℝ] F) {C : ℝ}
    (h : ∀ φ : V, ‖f φ‖ ≤ C * ‖D φ‖) (z : (LinearMap.range D).topologicalClosure) :
    ‖extendToClosure D f z‖ ≤ C * ‖z‖ := by
  refine (rangeToClosure_denseRange D).induction_on z
    (isClosed_le (extendToClosure D f).continuous.norm (continuous_const.mul continuous_norm)) ?_
  rintro ⟨y, φ, rfl⟩
  have hval : extendToClosure D f (rangeToClosure D ⟨D φ, ⟨φ, rfl⟩⟩) = f φ :=
    extendToClosure_apply D f ⟨C, h⟩ φ
  rw [hval]
  exact h φ

local instance completeSpace_rangeClosure (D : V →ₗ[ℝ] H) :
    CompleteSpace (LinearMap.range D).topologicalClosure :=
  (LinearMap.range D).isClosed_topologicalClosure.completeSpace_coe

/-- Hilbert-space adjoint `P† : H₂ →L[ℝ] H₁` via Riesz representation. -/
def rieszAdjoint {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (P : H₁ →L[ℝ] H₂) : H₂ →L[ℝ] H₁ :=
  (InnerProductSpace.toDual ℝ H₁).symm.toLinearIsometry.toContinuousLinearMap.comp
    (((ContinuousLinearMap.compL ℝ H₁ H₂ ℝ).flip P).comp
      (InnerProductSpace.toDual ℝ H₂).toLinearIsometry.toContinuousLinearMap)

lemma rieszAdjoint_inner_left {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (P : H₁ →L[ℝ] H₂) (y : H₂) (x : H₁) :
    ⟪rieszAdjoint P y, x⟫ = ⟪y, P x⟫ := by
  change ⟪(InnerProductSpace.toDual ℝ H₁).symm ((InnerProductSpace.toDual ℝ H₂ y).comp P), x⟫ = _
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

lemma rieszAdjoint_norm_apply_le {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (P : H₁ →L[ℝ] H₂) (y : H₂) :
    ‖rieszAdjoint P y‖ ≤ ‖P‖ * ‖y‖ := by
  change ‖(InnerProductSpace.toDual ℝ H₁).symm ((InnerProductSpace.toDual ℝ H₂ y).comp P)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  calc
    ‖(InnerProductSpace.toDual ℝ H₂ y).comp P‖ ≤ ‖InnerProductSpace.toDual ℝ H₂ y‖ * ‖P‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖y‖ * ‖P‖ := by rw [LinearIsometryEquiv.norm_map]
    _ = ‖P‖ * ‖y‖ := mul_comm _ _

lemma rieszAdjoint_opNorm_le {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (P : H₁ →L[ℝ] H₂) :
    ‖rieszAdjoint P‖ ≤ ‖P‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) (rieszAdjoint_norm_apply_le P)

/-- Canonical minimal-norm solution operator `T : H →L[ℝ] H` satisfying
`⟪T h, D φ⟫ = -⟪h, S φ⟫` with `T h ∈ closure(range D)` and `‖T‖ ≤ 1`,
constructed via dense extension on `closure(range D)` and Riesz adjoint. -/
def canonicalOp (D S : V →ₗ[ℝ] H) : H →L[ℝ] H :=
  -((LinearMap.range D).topologicalClosure.subtypeL.comp (rieszAdjoint (extendToClosure D S)))

lemma canonicalOp_mem (D S : V →ₗ[ℝ] H) (h : H) :
    canonicalOp D S h ∈ (LinearMap.range D).topologicalClosure :=
  (LinearMap.range D).topologicalClosure.neg_mem
    (rieszAdjoint (extendToClosure D S) h).property

lemma canonicalOp_opNorm_le (D S : V →ₗ[ℝ] H) (hd : ∀ φ, ‖S φ‖ ≤ ‖D φ‖) :
    ‖canonicalOp D S‖ ≤ 1 := by
  let P := extendToClosure D S
  have hP_norm : ‖P‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound P zero_le_one fun z =>
      extendToClosure_norm_apply_le D S (C := 1) (fun φ => by rw [one_mul]; exact hd φ) z
  refine ContinuousLinearMap.opNorm_le_bound (canonicalOp D S) zero_le_one fun h => ?_
  have hval : ‖canonicalOp D S h‖ = ‖rieszAdjoint P h‖ := by
    change ‖-((rieszAdjoint P h : (LinearMap.range D).topologicalClosure) : H)‖ = ‖rieszAdjoint P h‖
    rw [norm_neg]
    rfl
  rw [hval, one_mul]
  exact (rieszAdjoint_norm_apply_le P h).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hP_norm (norm_nonneg h))

lemma canonicalOp_norm_le (D S : V →ₗ[ℝ] H) (hd : ∀ φ, ‖S φ‖ ≤ ‖D φ‖) (h : H) :
    ‖canonicalOp D S h‖ ≤ ‖h‖ := by
  have h1 := (canonicalOp D S).le_opNorm h
  have h2 := mul_le_mul_of_nonneg_right (canonicalOp_opNorm_le D S hd) (norm_nonneg h)
  linarith

lemma canonicalOp_solves (D S : V →ₗ[ℝ] H) (hd : ∀ φ, ‖S φ‖ ≤ ‖D φ‖) (h : H) (φ : V) :
    ⟪canonicalOp D S h, D φ⟫ = -⟪h, S φ⟫ := by
  let P := extendToClosure D S
  have hnorm : ∃ C : ℝ, ∀ ψ : V, ‖S ψ‖ ≤ C * ‖D ψ‖ := ⟨1, fun ψ => by rw [one_mul]; exact hd ψ⟩
  change ⟪-((rieszAdjoint P h : (LinearMap.range D).topologicalClosure) : H), D φ⟫ = -⟪h, S φ⟫
  rw [inner_neg_left]
  congr 1
  have hsub : ⟪((rieszAdjoint P h : (LinearMap.range D).topologicalClosure) : H), D φ⟫ =
      ⟪rieszAdjoint P h, rangeClosureMap D φ⟫ := rfl
  rw [hsub, rieszAdjoint_inner_left, extendToClosure_apply D S hnorm φ]

omit [CompleteSpace H] in
private lemma inner_eq_zero_of_mem_closure {D : V →ₗ[ℝ] H} {w : H}
    (hw : ∀ φ : V, ⟪w, D φ⟫ = 0) {m : H} (hm : m ∈ (LinearMap.range D).topologicalClosure) :
    ⟪w, m⟫ = 0 := by
  have hclosed : IsClosed {x : H | ⟪w, x⟫ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hsub : (LinearMap.range D : Set H) ⊆ {x : H | ⟪w, x⟫ = 0} := by
    rintro x ⟨φ, rfl⟩
    exact hw φ
  exact closure_minimal hsub hclosed hm

omit [CompleteSpace H] in
lemma pythagoras_of_mem_closure {D : V →ₗ[ℝ] H} {u d : H}
    (hu : u ∈ (LinearMap.range D).topologicalClosure)
    (heq : ∀ φ : V, ⟪d, D φ⟫ = ⟪u, D φ⟫) :
    ‖d‖ ^ 2 = ‖u‖ ^ 2 + ‖d - u‖ ^ 2 := by
  have horth : ⟪d - u, u⟫ = 0 :=
    inner_eq_zero_of_mem_closure (fun φ => by rw [inner_sub_left, heq φ, sub_self]) hu
  have hsplit : d = u + (d - u) := by abel
  conv_lhs => rw [hsplit]
  rw [norm_add_sq_real, real_inner_comm, horth]
  ring

omit [CompleteSpace H] in
lemma unique_of_mem_closure {D : V →ₗ[ℝ] H} {u d : H}
    (hu : u ∈ (LinearMap.range D).topologicalClosure)
    (hd : d ∈ (LinearMap.range D).topologicalClosure)
    (heq : ∀ φ : V, ⟪d, D φ⟫ = ⟪u, D φ⟫) : d = u := by
  have h0 : ⟪d - u, d - u⟫ = 0 :=
    inner_eq_zero_of_mem_closure (fun φ => by rw [inner_sub_left, heq φ, sub_self])
      ((LinearMap.range D).topologicalClosure.sub_mem hd hu)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

lemma canonicalOp_pythagoras (D S : V →ₗ[ℝ] H) (hd : ∀ φ, ‖S φ‖ ≤ ‖D φ‖)
    {h d : H} (hsol : ∀ φ, ⟪d, D φ⟫ = -⟪h, S φ⟫) :
    ‖d‖ ^ 2 = ‖canonicalOp D S h‖ ^ 2 + ‖d - canonicalOp D S h‖ ^ 2 :=
  pythagoras_of_mem_closure (canonicalOp_mem D S h)
    (fun φ => (hsol φ).trans (canonicalOp_solves D S hd h φ).symm)

lemma canonicalOp_norm_min (D S : V →ₗ[ℝ] H) (hd : ∀ φ, ‖S φ‖ ≤ ‖D φ‖)
    {h d : H} (hsol : ∀ φ, ⟪d, D φ⟫ = -⟪h, S φ⟫) :
    ‖canonicalOp D S h‖ ≤ ‖d‖ := by
  have hpy := canonicalOp_pythagoras D S hd hsol
  have hsq : ‖canonicalOp D S h‖ ^ 2 ≤ ‖d‖ ^ 2 := by nlinarith [sq_nonneg ‖d - canonicalOp D S h‖]
  exact le_of_sq_le_sq hsq (norm_nonneg d)

lemma canonicalOp_unique_of_norm_le (D S : V →ₗ[ℝ] H) (hd : ∀ φ, ‖S φ‖ ≤ ‖D φ‖)
    {h d : H} (hsol : ∀ φ, ⟪d, D φ⟫ = -⟪h, S φ⟫) (hle : ‖d‖ ≤ ‖canonicalOp D S h‖) :
    d = canonicalOp D S h := by
  have hpy := canonicalOp_pythagoras D S hd hsol
  have hsq : ‖d‖ ^ 2 ≤ ‖canonicalOp D S h‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg d) hle 2
  have hdiff0 : ‖d - canonicalOp D S h‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖d - canonicalOp D S h‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))

lemma canonicalOp_unique_of_mem_closure (D S : V →ₗ[ℝ] H) (hd : ∀ φ, ‖S φ‖ ≤ ‖D φ‖)
    {h d : H} (hsol : ∀ φ, ⟪d, D φ⟫ = -⟪h, S φ⟫)
    (hmem : d ∈ (LinearMap.range D).topologicalClosure) :
    d = canonicalOp D S h :=
  unique_of_mem_closure (canonicalOp_mem D S h) hmem
    (fun φ => (hsol φ).trans (canonicalOp_solves D S hd h φ).symm)

/-- Canonical minimal-norm Riesz representative in `closure(range D)` for ANY continuous
linear functional `Λ : V →ₗ[ℝ] ℝ` bounded in the `D`-seminorm. -/
def dualOp (D : V →ₗ[ℝ] H) (Λ : V →ₗ[ℝ] ℝ) : H :=
  ((InnerProductSpace.toDual ℝ (LinearMap.range D).topologicalClosure).symm
    (extendToClosure D (-Λ)) : H)

lemma dualOp_mem (D : V →ₗ[ℝ] H) (Λ : V →ₗ[ℝ] ℝ) :
    dualOp D Λ ∈ (LinearMap.range D).topologicalClosure :=
  ((InnerProductSpace.toDual ℝ (LinearMap.range D).topologicalClosure).symm
    (extendToClosure D (-Λ))).property

lemma dualOp_norm_le (D : V →ₗ[ℝ] H) (Λ : V →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hΛ : ∀ φ, |Λ φ| ≤ C * ‖D φ‖) : ‖dualOp D Λ‖ ≤ C := by
  let L := extendToClosure D (-Λ)
  have hL : ‖L‖ ≤ C :=
    ContinuousLinearMap.opNorm_le_bound L hC fun z =>
      extendToClosure_norm_apply_le D (-Λ) (C := C)
        (fun φ => by simpa only [LinearMap.neg_apply, norm_neg, Real.norm_eq_abs] using hΛ φ) z
  have hval : ‖dualOp D Λ‖ =
      ‖(InnerProductSpace.toDual ℝ (LinearMap.range D).topologicalClosure).symm L‖ := rfl
  rw [hval, LinearIsometryEquiv.norm_map]
  exact hL

lemma dualOp_solves (D : V →ₗ[ℝ] H) (Λ : V →ₗ[ℝ] ℝ) {C : ℝ}
    (hΛ : ∀ φ, |Λ φ| ≤ C * ‖D φ‖) (φ : V) :
    ⟪dualOp D Λ, D φ⟫ = -Λ φ := by
  let L := extendToClosure D (-Λ)
  have hnorm : ∃ C' : ℝ, ∀ ψ : V, ‖(-Λ) ψ‖ ≤ C' * ‖D ψ‖ :=
    ⟨C, fun ψ => by simpa only [LinearMap.neg_apply, norm_neg, Real.norm_eq_abs] using hΛ ψ⟩
  have hsub : ⟪dualOp D Λ, D φ⟫ =
      ⟪(InnerProductSpace.toDual ℝ (LinearMap.range D).topologicalClosure).symm L,
        rangeClosureMap D φ⟫ := rfl
  rw [hsub, InnerProductSpace.toDual_symm_apply]
  exact extendToClosure_apply D (-Λ) hnorm φ

lemma dualOp_pythagoras (D : V →ₗ[ℝ] H) (Λ : V →ₗ[ℝ] ℝ) {C : ℝ}
    (hΛ : ∀ φ, |Λ φ| ≤ C * ‖D φ‖) {d : H} (hsol : ∀ φ, ⟪d, D φ⟫ = -Λ φ) :
    ‖d‖ ^ 2 = ‖dualOp D Λ‖ ^ 2 + ‖d - dualOp D Λ‖ ^ 2 :=
  pythagoras_of_mem_closure (dualOp_mem D Λ)
    (fun φ => (hsol φ).trans (dualOp_solves D Λ hΛ φ).symm)

lemma dualOp_unique_of_norm_le (D : V →ₗ[ℝ] H) (Λ : V →ₗ[ℝ] ℝ) {C : ℝ}
    (hΛ : ∀ φ, |Λ φ| ≤ C * ‖D φ‖) {d : H} (hsol : ∀ φ, ⟪d, D φ⟫ = -Λ φ)
    (hle : ‖d‖ ≤ ‖dualOp D Λ‖) : d = dualOp D Λ := by
  have hpy := dualOp_pythagoras D Λ hΛ hsol
  have hsq : ‖d‖ ^ 2 ≤ ‖dualOp D Λ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg d) hle 2
  have hdiff0 : ‖d - dualOp D Λ‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖d - dualOp D Λ‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))

lemma dualOp_unique_of_mem_closure (D : V →ₗ[ℝ] H) (Λ : V →ₗ[ℝ] ℝ) {C : ℝ}
    (hΛ : ∀ φ, |Λ φ| ≤ C * ‖D φ‖) {d : H} (hsol : ∀ φ, ⟪d, D φ⟫ = -Λ φ)
    (hmem : d ∈ (LinearMap.range D).topologicalClosure) : d = dualOp D Λ :=
  unique_of_mem_closure (dualOp_mem D Λ) hmem
    (fun φ => (hsol φ).trans (dualOp_solves D Λ hΛ φ).symm)

lemma dualOp_add (D : V →ₗ[ℝ] H) {Λ₁ Λ₂ : V →ₗ[ℝ] ℝ} {C₁ C₂ : ℝ}
    (h₁ : ∀ φ, |Λ₁ φ| ≤ C₁ * ‖D φ‖) (h₂ : ∀ φ, |Λ₂ φ| ≤ C₂ * ‖D φ‖) :
    dualOp D (Λ₁ + Λ₂) = dualOp D Λ₁ + dualOp D Λ₂ := by
  have hsum : ∀ φ, |(Λ₁ + Λ₂) φ| ≤ (C₁ + C₂) * ‖D φ‖ := fun φ => by
    rw [LinearMap.add_apply, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h₁ φ) (h₂ φ))
  symm
  refine dualOp_unique_of_mem_closure D (Λ₁ + Λ₂) hsum (fun φ => ?_)
    ((LinearMap.range D).topologicalClosure.add_mem (dualOp_mem D Λ₁) (dualOp_mem D Λ₂))
  rw [inner_add_left, dualOp_solves D Λ₁ h₁ φ, dualOp_solves D Λ₂ h₂ φ, LinearMap.add_apply]
  ring

lemma dualOp_smul (D : V →ₗ[ℝ] H) {Λ : V →ₗ[ℝ] ℝ} {C : ℝ}
    (hΛ : ∀ φ, |Λ φ| ≤ C * ‖D φ‖) (c : ℝ) :
    dualOp D (c • Λ) = c • dualOp D Λ := by
  have hsc : ∀ φ, |(c • Λ) φ| ≤ (|c| * C) * ‖D φ‖ := fun φ => by
    rw [LinearMap.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hΛ φ) (abs_nonneg c)
  symm
  refine dualOp_unique_of_mem_closure D (c • Λ) hsc (fun φ => ?_)
    ((LinearMap.range D).topologicalClosure.smul_mem c (dualOp_mem D Λ))
  rw [real_inner_smul_left, dualOp_solves D Λ hΛ φ, LinearMap.smul_apply, smul_eq_mul]
  ring

end AbstractHilbert

/-! ### 2. Canonical Linear Minimal-Norm Radial Solver & Dual-Hardy Solver -/

section CanonicalAndDual

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Ω : Set X} {R : ℝ} {A : Field E}

omit [CompleteSpace E] in
private lemma inner_Dmap_eq_integral
    (hi : ∀ φ : X → E, Test φ → MemLp (radial R A φ) 2 (volume.restrict Ω))
    (d : Lp E 2 (volume.restrict Ω)) (φ : X → E) (hφ : Test φ) :
    ⟪d, Dmap hi ⟨φ, hφ⟩⟫ = ∫ x in Ω, ⟪d x, radial R A φ x⟫ := by
  change ⟪d, (hi φ hφ).toLp _⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hi φ hφ).coeFn_toLp] with x hx
  rw [hx]

omit [CompleteSpace E] in
private lemma inner_Smap_eq_integral (hR : 0 < R) {h : X → E}
    (hh : MemLp (weight R • h) 2 (volume.restrict Ω)) (φ : X → E) (hφ : Test φ) :
    ⟪hh.toLp _, Smap (volume.restrict Ω) hR ⟨φ, hφ⟩⟫ = ∫ x in Ω, ⟪h x, φ x⟫ := by
  change ⟪hh.toLp _, (hφ.scaled_mem hR (volume.restrict Ω)).toLp _⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hh.coeFn_toLp, (hφ.scaled_mem hR (volume.restrict Ω)).coeFn_toLp] with x hx hy
  rw [hx, hy, scaled, Pi.smul_apply', real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, mul_inv_cancel₀ (weight_pos hR x).ne', one_mul]

/-- The canonical linear minimal-`L²`-norm radial Gauss-law solution operator
`T_A : L²(Ω; E) →L[ℝ] L²(Ω; E)` acting on weighted sources `w • h`. -/
def canonicalRadialOp (hR : 0 < R)
    (hi : ∀ φ : X → E, Test φ → MemLp (radial R A φ) 2 (volume.restrict Ω)) :
    Lp E 2 (volume.restrict Ω) →L[ℝ] Lp E 2 (volume.restrict Ω) :=
  canonicalOp (Dmap hi) (Smap (volume.restrict Ω) hR)

/-- **Canonical Linear Minimal-Norm Radial Solver**:
Replaces non-canonical Hahn–Banach choice with a single bounded linear operator
`T := canonicalRadialOp hR hi : L²(Ω) →L[ℝ] L²(Ω)` of operator norm `≤ 1` such that
for EVERY weighted source `w h ∈ L²(Ω)`:
- `u = T (w h)` solves `Solves Ω R A h u` with `‖u‖₂ ≤ ‖w h‖₂`,
- `u ∈ closure(range D_A)` and satisfies the exact Pythagorean identity
  `‖d‖² = ‖u‖² + ‖d - u‖²` for every radial solution `d`,
- `u` is the unique minimal-norm solution and the unique solution in `closure(range D_A)`. -/
theorem canonical_radial_solver (ho : Exterior Ω) (hR : 0 < R) (ha : Skew A)
    (hi : ∀ φ : X → E, Test φ → MemLp (radial R A φ) 2 (volume.restrict Ω)) :
    let T := canonicalRadialOp hR hi
    ‖T‖ ≤ 1 ∧
    ∀ (h : X → E) (hh : MemLp (weight R • h) 2 (volume.restrict Ω)),
      let u := T (hh.toLp _)
      u ∈ (LinearMap.range (Dmap hi)).topologicalClosure ∧
      ‖u‖ ≤ ‖hh.toLp _‖ ∧
      Solves Ω R A h u ∧
      ∀ d : Lp E 2 (volume.restrict Ω), Solves Ω R A h d →
        ‖d‖ ^ 2 = ‖u‖ ^ 2 + ‖d - u‖ ^ 2 ∧
        ‖u‖ ≤ ‖d‖ ∧
        (‖d‖ ≤ ‖u‖ → d = u) ∧
        (d ∈ (LinearMap.range (Dmap hi)).topologicalClosure → d = u) := by
  have hd : ∀ φ : tests E, ‖Smap (volume.restrict Ω) hR φ‖ ≤ ‖Dmap hi φ‖ :=
    fun φ => hardy ho hR ha (test_ok φ) (hi _ (test_ok φ))
  refine ⟨canonicalOp_opNorm_le _ _ hd, fun h hh => ?_⟩
  have hsol_inner : ∀ φ : tests E, ⟪canonicalRadialOp hR hi (hh.toLp _), Dmap hi φ⟫ =
      -⟪hh.toLp _, Smap (volume.restrict Ω) hR φ⟫ :=
    canonicalOp_solves _ _ hd (hh.toLp _)
  have hsol : Solves Ω R A h (canonicalRadialOp hR hi (hh.toLp _)) := by
    intro φ hφ
    rw [← inner_Dmap_eq_integral hi _ φ hφ, hsol_inner ⟨φ, hφ⟩,
        inner_Smap_eq_integral hR hh φ hφ]
  refine ⟨canonicalOp_mem _ _ _, canonicalOp_norm_le _ _ hd _, hsol, fun d hd_sol => ?_⟩
  have hd_inner : ∀ φ : tests E, ⟪d, Dmap hi φ⟫ = -⟪hh.toLp _, Smap (volume.restrict Ω) hR φ⟫ :=
    fun φ => by
      rw [inner_Dmap_eq_integral hi d φ.val (test_ok φ), hd_sol φ.val (test_ok φ),
          inner_Smap_eq_integral hR hh φ.val (test_ok φ)]
  exact ⟨canonicalOp_pythagoras _ _ hd hd_inner,
    canonicalOp_norm_min _ _ hd hd_inner,
    canonicalOp_unique_of_norm_le _ _ hd hd_inner,
    canonicalOp_unique_of_mem_closure _ _ hd hd_inner⟩

/-- Weak radial Gauss equation for an abstract distributional source `Λ : tests E →ₗ[ℝ] ℝ`. -/
def SolvesDual (Ω : Set X) (R : ℝ) (A : Field E) (Λ : tests E →ₗ[ℝ] ℝ) (d : X → E) : Prop :=
  ∀ (φ : X → E) (hφ : Test φ), (∫ x in Ω, ⟪d x, radial R A φ x⟫) = -Λ ⟨φ, hφ⟩

/-- Canonical minimal-norm solution in `closure(range D_A)` for a dual-Hardy source `Λ ∈ (Ḣ¹_w)*`. -/
def dualRadialSolution
    (hi : ∀ φ : X → E, Test φ → MemLp (radial R A φ) 2 (volume.restrict Ω))
    (Λ : tests E →ₗ[ℝ] ℝ) : Lp E 2 (volume.restrict Ω) :=
  dualOp (Dmap hi) Λ

/-- **Negative-Sobolev / Dual-Hardy Source Solver (`(Ḣ¹_w)* → L²`)**:
For ANY linear functional `Λ : tests E →ₗ[ℝ] ℝ` bounded by `|Λ φ| ≤ C ‖D_A φ‖₂` (`C ≥ 0`),
`u := dualRadialSolution hi Λ` is the unique minimal-`L²`-norm solution of
`∫_Ω ⟪u, w⁻¹ D_x φ⟫ = -Λ φ`, satisfies `‖u‖₂ ≤ C` and Pythagoras, and depends linearly on `Λ`. -/
theorem dual_source_solver
    (hi : ∀ φ : X → E, Test φ → MemLp (radial R A φ) 2 (volume.restrict Ω))
    (Λ : tests E →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hΛ : ∀ φ : tests E, |Λ φ| ≤ C * ‖Dmap hi φ‖) :
    let u := dualRadialSolution hi Λ
    u ∈ (LinearMap.range (Dmap hi)).topologicalClosure ∧
    ‖u‖ ≤ C ∧
    SolvesDual Ω R A Λ u ∧
    ∀ d : Lp E 2 (volume.restrict Ω), SolvesDual Ω R A Λ d →
      ‖d‖ ^ 2 = ‖u‖ ^ 2 + ‖d - u‖ ^ 2 ∧
      ‖u‖ ≤ ‖d‖ ∧
      (‖d‖ ≤ ‖u‖ → d = u) ∧
      (d ∈ (LinearMap.range (Dmap hi)).topologicalClosure → d = u) := by
  have hsol : SolvesDual Ω R A Λ (dualRadialSolution hi Λ) := fun φ hφ => by
    rw [← inner_Dmap_eq_integral hi _ φ hφ]
    exact dualOp_solves (Dmap hi) Λ hΛ ⟨φ, hφ⟩
  refine ⟨dualOp_mem _ _, dualOp_norm_le _ _ hC hΛ, hsol, fun d hd_sol => ?_⟩
  have hd_inner : ∀ φ : tests E, ⟪d, Dmap hi φ⟫ = -Λ φ := fun φ => by
    rw [inner_Dmap_eq_integral hi d φ.val (test_ok φ)]
    exact hd_sol φ.val (test_ok φ)
  have hpy : ‖d‖ ^ 2 = ‖dualRadialSolution hi Λ‖ ^ 2 + ‖d - dualRadialSolution hi Λ‖ ^ 2 :=
    dualOp_pythagoras (Dmap hi) Λ hΛ hd_inner
  refine ⟨hpy, ?_, dualOp_unique_of_norm_le _ _ hΛ hd_inner,
    dualOp_unique_of_mem_closure _ _ hΛ hd_inner⟩
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖d - dualRadialSolution hi Λ‖]) (norm_nonneg d)

lemma dualRadialSolution_add
    (hi : ∀ φ : X → E, Test φ → MemLp (radial R A φ) 2 (volume.restrict Ω))
    {Λ₁ Λ₂ : tests E →ₗ[ℝ] ℝ} {C₁ C₂ : ℝ}
    (h₁ : ∀ φ : tests E, |Λ₁ φ| ≤ C₁ * ‖Dmap hi φ‖)
    (h₂ : ∀ φ : tests E, |Λ₂ φ| ≤ C₂ * ‖Dmap hi φ‖) :
    dualRadialSolution hi (Λ₁ + Λ₂) = dualRadialSolution hi Λ₁ + dualRadialSolution hi Λ₂ :=
  dualOp_add (Dmap hi) h₁ h₂

lemma dualRadialSolution_smul
    (hi : ∀ φ : X → E, Test φ → MemLp (radial R A φ) 2 (volume.restrict Ω))
    {Λ : tests E →ₗ[ℝ] ℝ} {C : ℝ}
    (hΛ : ∀ φ : tests E, |Λ φ| ≤ C * ‖Dmap hi φ‖) (c : ℝ) :
    dualRadialSolution hi (c • Λ) = c • dualRadialSolution hi Λ :=
  dualOp_smul (Dmap hi) hΛ c

/-- Functional `φ ↦ ∫_Ω ⟪h, φ⟫` associated to a weighted `L²` source `w • h ∈ L²(Ω)`. -/
def weightedSourceFunctional (hR : 0 < R) {h : X → E}
    (hh : MemLp (weight R • h) 2 (volume.restrict Ω)) : tests E →ₗ[ℝ] ℝ where
  toFun := fun φ => ⟪hh.toLp _, Smap (volume.restrict Ω) hR φ⟫
  map_add' := fun f g => by rw [map_add, inner_add_right]
  map_smul' := fun r f => by rw [map_smul, real_inner_smul_right]; rfl

omit [CompleteSpace E] in
lemma weightedSourceFunctional_apply (hR : 0 < R) {h : X → E}
    (hh : MemLp (weight R • h) 2 (volume.restrict Ω)) (φ : X → E) (hφ : Test φ) :
    weightedSourceFunctional hR hh ⟨φ, hφ⟩ = ∫ x in Ω, ⟪h x, φ x⟫ :=
  inner_Smap_eq_integral hR hh φ hφ

/-- Every weighted `L²` source `w h ∈ L²(Ω)` embeds into the dual-Hardy space `(Ḣ¹_w)*`
with dual norm `≤ ‖w h‖₂`, and its `dualRadialSolution` agrees identically with `canonicalRadialOp`. -/
theorem weighted_source_dual_bound (ho : Exterior Ω) (hR : 0 < R) (ha : Skew A)
    (hi : ∀ φ : X → E, Test φ → MemLp (radial R A φ) 2 (volume.restrict Ω))
    {h : X → E} (hh : MemLp (weight R • h) 2 (volume.restrict Ω)) :
    (∀ φ : tests E, |weightedSourceFunctional hR hh φ| ≤ ‖hh.toLp _‖ * ‖Dmap hi φ‖) ∧
    dualRadialSolution hi (weightedSourceFunctional hR hh) = canonicalRadialOp hR hi (hh.toLp _) := by
  have hbd : ∀ φ : tests E, |weightedSourceFunctional hR hh φ| ≤ ‖hh.toLp _‖ * ‖Dmap hi φ‖ := by
    intro φ
    change |⟪hh.toLp _, Smap (volume.restrict Ω) hR φ⟫| ≤ _
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hardy ho hR ha (test_ok φ) (hi _ (test_ok φ))) (norm_nonneg _))
  refine ⟨hbd, ?_⟩
  have hhd : ∀ φ : tests E, ‖Smap (volume.restrict Ω) hR φ‖ ≤ ‖Dmap hi φ‖ :=
    fun φ => hardy ho hR ha (test_ok φ) (hi _ (test_ok φ))
  exact canonicalOp_unique_of_mem_closure (Dmap hi) (Smap (volume.restrict Ω) hR) hhd
    (fun φ => dualOp_solves (Dmap hi) (weightedSourceFunctional hR hh) hbd φ)
    (dualOp_mem (Dmap hi) _)

end CanonicalAndDual

/-! ### 3. Smooth Orthogonal Gauge Transformations & Exact Gauge Equivariance -/

section GaugeEquivariance

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise orthogonal gauge transformation `g : ℝ⁴ → O(E)`. -/
abbrev Gauge (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  X → (E ≃ₗᵢ[ℝ] E)

/-- Continuous linear map underlying a linear isometry equivalence `E ≃ₗᵢ[ℝ] E`. -/
abbrev isoCLM (e : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E :=
  e.toLinearIsometry.toContinuousLinearMap

/-- Smoothness of a gauge transformation in the operator-norm topology on `E →L[ℝ] E`. -/
def SmoothGauge (g : Gauge E) : Prop :=
  ContDiff ℝ ∞ (fun x => isoCLM (g x))

/-- Pointwise inverse gauge transformation `g⁻¹`. -/
def gaugeInv (g : Gauge E) : Gauge E := fun x => (g x).symm

/-- Gauge action on sections, sources, and radial solutions: `(g · u)(x) = g(x)(u(x))`. -/
def gaugeAct (g : Gauge E) (u : X → E) (x : X) : E := g x (u x)

/-- Gauge action on electric fields: `(g · U)(x, i) = g(x)(U(x, i))`. -/
def gaugeElectric (g : Gauge E) (U : Electric E) (x : X) (i : Fin 4) : E := g x (U x i)

/-- Gauge-transformed connection `A^g_v(u) = g A_v (g⁻¹ u) - (∂_v g)(g⁻¹ u)`. -/
def gaugeConn (g : Gauge E) (A : Field E) : Field E := fun x =>
  let G : E →L[ℝ] E := isoCLM (g x)
  let Ginv : E →L[ℝ] E := isoCLM (g x).symm
  let compL := ContinuousLinearMap.compL ℝ E E E
  ((compL G).comp (compL.flip Ginv)).comp (A x) -
    (compL.flip Ginv).comp (fderiv ℝ (fun y => isoCLM (g y)) x)

lemma gaugeConn_apply (g : Gauge E) (A : Field E) (x v : X) (u : E) :
    gaugeConn g A x v u =
      g x (A x v ((g x).symm u)) -
        (fderiv ℝ (fun y => isoCLM (g y)) x v) ((g x).symm u) :=
  rfl

/-- Continuous linear map `A ↦ A†` on `E →L[ℝ] E` via Riesz representation. -/
def hilbertAdjointCLM [CompleteSpace E] : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.mkContinuous
    { toFun := rieszAdjoint
      map_add' := fun A B => by
        ext u
        refine ext_inner_right ℝ fun v => ?_
        rw [rieszAdjoint_inner_left]
        change ⟪u, A v + B v⟫ = ⟪rieszAdjoint A u + rieszAdjoint B u, v⟫
        rw [inner_add_right, inner_add_left, rieszAdjoint_inner_left, rieszAdjoint_inner_left]
      map_smul' := fun r A => by
        ext u
        refine ext_inner_right ℝ fun v => ?_
        rw [rieszAdjoint_inner_left]
        change ⟪u, r • A v⟫ = ⟪r • rieszAdjoint A u, v⟫
        rw [real_inner_smul_right, real_inner_smul_left, rieszAdjoint_inner_left] }
    1 (fun A => by
      change ‖rieszAdjoint A‖ ≤ 1 * ‖A‖
      rw [one_mul]; exact rieszAdjoint_opNorm_le A)

lemma hilbertAdjointCLM_isoCLM [CompleteSpace E] (e : E ≃ₗᵢ[ℝ] E) :
    hilbertAdjointCLM (isoCLM e) = isoCLM e.symm := by
  ext u
  refine ext_inner_right ℝ fun v => ?_
  change ⟪rieszAdjoint (isoCLM e) u, v⟫ = ⟪e.symm u, v⟫
  rw [rieszAdjoint_inner_left]
  change ⟪u, e v⟫ = ⟪e.symm u, v⟫
  rw [← e.inner_map_map (e.symm u) v, e.apply_symm_apply]

lemma SmoothGauge.inv [CompleteSpace E] {g : Gauge E} (hg : SmoothGauge g) :
    SmoothGauge (gaugeInv g) := by
  have heq : (fun x => isoCLM (gaugeInv g x)) = fun x => hilbertAdjointCLM (isoCLM (g x)) :=
    funext fun x => (hilbertAdjointCLM_isoCLM (g x)).symm
  rw [SmoothGauge, heq]
  exact hilbertAdjointCLM.contDiff.comp hg

lemma gaugeAct_inv_left (g : Gauge E) (u : X → E) :
    gaugeAct (gaugeInv g) (gaugeAct g u) = u := by
  funext x; exact (g x).symm_apply_apply (u x)

lemma gaugeAct_inv_right (g : Gauge E) (u : X → E) :
    gaugeAct g (gaugeAct (gaugeInv g) u) = u := by
  funext x; exact (g x).apply_symm_apply (u x)

lemma gaugeElectric_inv_left (g : Gauge E) (U : Electric E) :
    gaugeElectric (gaugeInv g) (gaugeElectric g U) = U := by
  funext x i; exact (g x).symm_apply_apply (U x i)

/-- Skewness of the Maurer–Cartan term `(∂_v g) g⁻¹`: differentiating `‖g(x + t v) w‖² = ‖w‖²`
yields `⟪g(x) w, (∂_v g(x)) w⟫ = 0`. -/
lemma gauge_deriv_skew {g : Gauge E} (hg : SmoothGauge g) (x v : X) (w : E) :
    ⟪g x w, (fderiv ℝ (fun y => isoCLM (g y)) x v) w⟫ = 0 := by
  let G : X → (E →L[ℝ] E) := fun y => isoCLM (g y)
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [zero_add, one_smul] using
      (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const v)
  have hG : HasFDerivAt G (fderiv ℝ G x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using (hg.differentiable (by simp) x).hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => G (x + t • v)) (fderiv ℝ G x v) 0 := by
    simpa only [Function.comp_def] using hG.comp_hasDerivAt 0 hline
  have heval : HasDerivAt (fun t : ℝ => (G (x + t • v)) w) ((fderiv ℝ G x v) w) 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp_hasDerivAt 0 hcomp
  have hnorm_d := heval.norm_sq
  have hconst : (fun t : ℝ => ‖(G (x + t • v)) w‖ ^ 2) = fun _ => ‖w‖ ^ 2 :=
    funext fun t => by
      change ‖g (x + t • v) w‖ ^ 2 = ‖w‖ ^ 2
      rw [(g (x + t • v)).norm_map]
  have hzero : HasDerivAt (fun t : ℝ => ‖(G (x + t • v)) w‖ ^ 2) 0 0 := by
    rw [hconst]; exact hasDerivAt_const 0 _
  have heq := hnorm_d.unique hzero
  simp only [zero_smul, add_zero] at heq
  change 2 * ⟪g x w, (fderiv ℝ (fun y => isoCLM (g y)) x v) w⟫ = 0 at heq
  linarith

/-- Smooth orthogonal gauge transformations preserve metric compatibility (`Skew`). -/
theorem gaugeConn_skew {g : Gauge E} {A : Field E} (hg : SmoothGauge g) (ha : Skew A) :
    Skew (gaugeConn g A) := by
  intro x v u
  let w : E := (g x).symm u
  have hu : u = g x w := ((g x).apply_symm_apply u).symm
  rw [gaugeConn_apply, inner_sub_right]
  have h1 : ⟪u, g x (A x v ((g x).symm u))⟫ = 0 := by
    rw [hu, (g x).symm_apply_apply, (g x).inner_map_map, ha x v w]
  have h2 : ⟪u, (fderiv ℝ (fun y => isoCLM (g y)) x v) ((g x).symm u)⟫ = 0 := by
    rw [hu, (g x).symm_apply_apply, gauge_deriv_skew hg x v w]
  rw [h1, h2, sub_self]

omit [InnerProductSpace ℝ E] in
private lemma memLp_comp_aux_E {Y : Type*} [NormedAddCommGroup Y]
    {μ : Measure X} (a : X → Y) (F : X × Y → E) (C : ℝ) (ha : MemLp a 2 μ) (hc : Continuous F)
    (h : ∀ x, ‖F (x, a x)‖ ≤ C * ‖a x‖) : MemLp (fun x => F (x, a x)) 2 μ := by
  have he : AEStronglyMeasurable (fun x => F (x, a x)) μ :=
    hc.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk ha.aestronglyMeasurable)
  exact ha.of_le_mul (c := C) he (Eventually.of_forall h)

private lemma memLp_comp_aux_norm {Y Z : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    {μ : Measure X} (a : X → Y) (F : X × Y → Z) (C : ℝ) (ha : MemLp a 2 μ)
    (hcont : ∀ (x : X) (y : Y), ∀ ε > 0, ∃ δ > 0,
      ∀ (x' : X) (y' : Y), dist x' x < δ → ‖y' - y‖ < δ → ‖F (x', y') - F (x, y)‖ < ε)
    (h : ∀ x, ‖F (x, a x)‖ ≤ C * ‖a x‖) : MemLp (fun x => F (x, a x)) 2 μ := by
  have hc : Continuous F := Metric.continuous_iff.mpr fun p ε hε => by
    obtain ⟨δ, hδ, h⟩ := hcont p.1 p.2 ε hε
    refine ⟨δ, hδ, fun q hq => ?_⟩
    rw [dist_eq_norm]
    exact h q.1 q.2 ((le_max_left _ _).trans_lt hq)
      (by rw [← dist_eq_norm]; exact (le_max_right _ _).trans_lt hq)
  have he : AEStronglyMeasurable (fun x => F (x, a x)) μ :=
    hc.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk ha.aestronglyMeasurable)
  exact ha.of_le_mul (c := C) he (Eventually.of_forall h)

private lemma locallySquare_of_norm_continuous {Y : Type*} [NormedAddCommGroup Y] (f : X → Y)
    (hcont : ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ y : X, dist y x < δ → ‖f y - f x‖ < ε) :
    ∀ K : Set X, IsCompact K → MemLp f 2 (volume.restrict K) := by
  have hc : Continuous f := Metric.continuous_iff.mpr fun x ε hε => by
    obtain ⟨δ, hδ, h⟩ := hcont x ε hε
    exact ⟨δ, hδ, fun y hy => by rw [dist_eq_norm]; exact h y hy⟩
  intro K hK
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  apply MemLp.of_bound hc.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx using hC x hx

private lemma norm_continuous_of_contDiff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : X → Y} (hG : ContDiff ℝ ∞ G) :
    ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ y : X, dist y x < δ → ‖G y - G x‖ < ε := fun x ε hε => by
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp hG.continuous x ε hε
  exact ⟨δ, hδ, fun y hy => by rw [← dist_eq_norm]; exact h y hy⟩

private lemma norm_continuous_fderiv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : X → Y} (hG : ContDiff ℝ ∞ G) :
    ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ y : X, dist y x < δ → ‖fderiv ℝ G y - fderiv ℝ G x‖ < ε :=
  fun x ε hε => by
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp (hG.continuous_fderiv (by simp)) x ε hε
    exact ⟨δ, hδ, fun y hy => by rw [← dist_eq_norm]; exact h y hy⟩

private lemma memLp_sub_generic {Y : Type*} [NormedAddCommGroup Y] {μ : Measure X}
    {f g : X → Y} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : MemLp (f - g) 2 μ :=
  hf.sub hg

private lemma memLp_indicator_generic {Y : Type*} [NormedAddCommGroup Y] {s : Set X}
    (hs : MeasurableSet s) {f : X → Y} :
    MemLp (s.indicator f) 2 volume ↔ MemLp f 2 (volume.restrict s) :=
  memLp_indicator_iff_restrict hs.nullMeasurableSet

/-- Smooth orthogonal gauge transformations preserve local `L²` regularity of connections. -/
theorem gaugeConn_locallySquare [CompleteSpace E] {g : Gauge E} {A : Field E}
    (hg : SmoothGauge g) (ha : LocallySquare A) : LocallySquare (gaugeConn g A) := by
  let G : X → (E →L[ℝ] E) := fun x => isoCLM (g x)
  let Ginv : X → (E →L[ℝ] E) := fun x => isoCLM (g x).symm
  let compL := ContinuousLinearMap.compL ℝ E E E
  have hG_m : ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ y : X, dist y x < δ → ‖G y - G x‖ < ε :=
    norm_continuous_of_contDiff hg
  have hGinv_m : ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ y : X, dist y x < δ → ‖Ginv y - Ginv x‖ < ε :=
    norm_continuous_of_contDiff hg.inv
  have hdG_m : ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ y : X, dist y x < δ → ‖fderiv ℝ G y - fderiv ℝ G x‖ < ε :=
    norm_continuous_fderiv hg
  let T1 : Field E := fun x => ((compL (G x)).comp (compL.flip (Ginv x))).comp (A x)
  let T2 : Field E := fun x => (compL.flip (Ginv x)).comp (fderiv ℝ G x)
  have hT2_ls : LocallySquare T2 := by
    refine @locallySquare_of_norm_continuous (X →L[ℝ] E →L[ℝ] E)
      ContinuousLinearMap.toNormedAddCommGroup T2 fun x ε hε => ?_
    obtain ⟨δ₁, hδ₁, hd₁⟩ := hdG_m x (ε / 2) (by linarith)
    let M : ℝ := ‖fderiv ℝ G x‖ + 1
    have hdGx_nn : 0 ≤ ‖fderiv ℝ G x‖ := ContinuousLinearMap.opNorm_nonneg _
    have hM_pos : 0 < M := by linarith
    obtain ⟨δ₂, hδ₂, hd₂⟩ := hGinv_m x (ε / (2 * M)) (div_pos hε (by positivity))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy => ?_⟩
    have hy₁ : ‖fderiv ℝ G y - fderiv ℝ G x‖ < ε / 2 := hd₁ y (lt_of_lt_of_le hy (min_le_left _ _))
    have hy₂ : ‖Ginv y - Ginv x‖ < ε / (2 * M) := hd₂ y (lt_of_lt_of_le hy (min_le_right _ _))
    have hd_nn : 0 ≤ ‖fderiv ℝ G y - fderiv ℝ G x‖ := ContinuousLinearMap.opNorm_nonneg _
    have hGi_nn : 0 ≤ ‖Ginv y - Ginv x‖ := ContinuousLinearMap.opNorm_nonneg _
    have hbound : ‖(compL.flip (Ginv y)).comp (fderiv ℝ G y) -
        (compL.flip (Ginv x)).comp (fderiv ℝ G x)‖ ≤
        ‖fderiv ℝ G y - fderiv ℝ G x‖ + ‖fderiv ℝ G x‖ * ‖Ginv y - Ginv x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      change ‖(fderiv ℝ G y v) (Ginv y u) - (fderiv ℝ G x v) (Ginv x u)‖ ≤ _
      have hsplit : (fderiv ℝ G y v) (Ginv y u) - (fderiv ℝ G x v) (Ginv x u) =
          ((fderiv ℝ G y - fderiv ℝ G x) v) (Ginv y u) +
            (fderiv ℝ G x v) ((Ginv y - Ginv x) u) := by
        have h1 : ((fderiv ℝ G y - fderiv ℝ G x) v) (Ginv y u) =
            (fderiv ℝ G y v) (Ginv y u) - (fderiv ℝ G x v) (Ginv y u) := rfl
        have h2 : (fderiv ℝ G x v) ((Ginv y - Ginv x) u) =
            (fderiv ℝ G x v) (Ginv y u) - (fderiv ℝ G x v) (Ginv x u) := map_sub _ _ _
        rw [h1, h2]; abel
      rw [hsplit]
      have h1 : ‖((fderiv ℝ G y - fderiv ℝ G x) v) (Ginv y u)‖ ≤
          ‖fderiv ℝ G y - fderiv ℝ G x‖ * ‖v‖ * ‖u‖ := by
        calc
          _ ≤ ‖(fderiv ℝ G y - fderiv ℝ G x) v‖ * ‖Ginv y u‖ :=
              ((fderiv ℝ G y - fderiv ℝ G x) v).le_opNorm _
          _ = ‖(fderiv ℝ G y - fderiv ℝ G x) v‖ * ‖u‖ := by
              change ‖(fderiv ℝ G y - fderiv ℝ G x) v‖ * ‖(g y).symm u‖ = _; rw [(g y).symm.norm_map]
          _ ≤ (‖fderiv ℝ G y - fderiv ℝ G x‖ * ‖v‖) * ‖u‖ :=
              mul_le_mul_of_nonneg_right ((fderiv ℝ G y - fderiv ℝ G x).le_opNorm v) (norm_nonneg u)
      have h2 : ‖(fderiv ℝ G x v) ((Ginv y - Ginv x) u)‖ ≤
          ‖fderiv ℝ G x‖ * ‖Ginv y - Ginv x‖ * ‖v‖ * ‖u‖ := by
        calc
          _ ≤ ‖fderiv ℝ G x v‖ * ‖(Ginv y - Ginv x) u‖ := (fderiv ℝ G x v).le_opNorm _
          _ ≤ (‖fderiv ℝ G x‖ * ‖v‖) * (‖Ginv y - Ginv x‖ * ‖u‖) :=
              mul_le_mul ((fderiv ℝ G x).le_opNorm v) ((Ginv y - Ginv x).le_opNorm u)
                (norm_nonneg _) (mul_nonneg hdGx_nn (norm_nonneg v))
          _ = ‖fderiv ℝ G x‖ * ‖Ginv y - Ginv x‖ * ‖v‖ * ‖u‖ := by ring
      calc
        ‖((fderiv ℝ G y - fderiv ℝ G x) v) (Ginv y u) + (fderiv ℝ G x v) ((Ginv y - Ginv x) u)‖
            ≤ ‖((fderiv ℝ G y - fderiv ℝ G x) v) (Ginv y u)‖ +
              ‖(fderiv ℝ G x v) ((Ginv y - Ginv x) u)‖ := norm_add_le _ _
        _ ≤ ‖fderiv ℝ G y - fderiv ℝ G x‖ * ‖v‖ * ‖u‖ +
              ‖fderiv ℝ G x‖ * ‖Ginv y - Ginv x‖ * ‖v‖ * ‖u‖ := add_le_add h1 h2
        _ = (‖fderiv ℝ G y - fderiv ℝ G x‖ + ‖fderiv ℝ G x‖ * ‖Ginv y - Ginv x‖) * ‖v‖ * ‖u‖ := by ring
    have hmul : ‖fderiv ℝ G x‖ * ‖Ginv y - Ginv x‖ < ε / 2 := by
      have hle : ‖fderiv ℝ G x‖ ≤ M := by linarith
      have h1 : ‖fderiv ℝ G x‖ * ‖Ginv y - Ginv x‖ ≤ M * ‖Ginv y - Ginv x‖ :=
        mul_le_mul_of_nonneg_right hle hGi_nn
      have h2 : M * ‖Ginv y - Ginv x‖ < M * (ε / (2 * M)) :=
        mul_lt_mul_of_pos_left hy₂ hM_pos
      have h3 : M * (ε / (2 * M)) = ε / 2 := by field_simp
      linarith
    linarith
  intro K hK
  have hA_K : MemLp A 2 (volume.restrict K) := ha K hK
  have hT1_K : MemLp T1 2 (volume.restrict K) := by
    let F : X × (X →L[ℝ] E →L[ℝ] E) → (X →L[ℝ] E →L[ℝ] E) := fun p =>
      ((compL (G p.1)).comp (compL.flip (Ginv p.1))).comp p.2
    refine @memLp_comp_aux_norm (X →L[ℝ] E →L[ℝ] E) (X →L[ℝ] E →L[ℝ] E)
      ContinuousLinearMap.toNormedAddCommGroup ContinuousLinearMap.toNormedAddCommGroup
      (volume.restrict K) A F 1 hA_K (fun x B ε hε => ?_) (fun x => ?_)
    · have hB_nn : 0 ≤ ‖B‖ := ContinuousLinearMap.opNorm_nonneg B
      let M : ℝ := ‖B‖ + 1
      have hM_pos : 0 < M := by linarith
      obtain ⟨δ₁, hδ₁, hd₁⟩ := hG_m x (ε / (3 * M)) (div_pos hε (by positivity))
      obtain ⟨δ₂, hδ₂, hd₂⟩ := hGinv_m x (ε / (3 * M)) (div_pos hε (by positivity))
      refine ⟨min (ε / 3) (min δ₁ δ₂), lt_min (by linarith) (lt_min hδ₁ hδ₂), fun x' B' hx' hB' => ?_⟩
      have hG_lt : ‖G x' - G x‖ < ε / (3 * M) :=
        hd₁ x' (hx'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have hGi_lt : ‖Ginv x' - Ginv x‖ < ε / (3 * M) :=
        hd₂ x' (hx'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have hB_lt : ‖B' - B‖ < ε / 3 := hB'.trans_le (min_le_left _ _)
      have hG_nn : 0 ≤ ‖G x' - G x‖ := ContinuousLinearMap.opNorm_nonneg _
      have hGi_nn : 0 ≤ ‖Ginv x' - Ginv x‖ := ContinuousLinearMap.opNorm_nonneg _
      have hB'_nn : 0 ≤ ‖B' - B‖ := ContinuousLinearMap.opNorm_nonneg _
      have hbound : ‖F (x', B') - F (x, B)‖ ≤
          ‖B' - B‖ + ‖G x' - G x‖ * ‖B‖ + ‖B‖ * ‖Ginv x' - Ginv x‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
        change ‖G x' (B' v (Ginv x' u)) - G x (B v (Ginv x u))‖ ≤ _
        have hsplit : G x' (B' v (Ginv x' u)) - G x (B v (Ginv x u)) =
            G x' ((B' - B) v (Ginv x' u)) +
            (G x' - G x) (B v (Ginv x' u)) +
            G x (B v ((Ginv x' - Ginv x) u)) := by
          have ha1 : G x' ((B' - B) v (Ginv x' u)) =
              G x' (B' v (Ginv x' u)) - G x' (B v (Ginv x' u)) := map_sub _ _ _
          have ha2 : (G x' - G x) (B v (Ginv x' u)) =
              G x' (B v (Ginv x' u)) - G x (B v (Ginv x' u)) := rfl
          have ha3 : G x (B v ((Ginv x' - Ginv x) u)) =
              G x (B v (Ginv x' u)) - G x (B v (Ginv x u)) := by
            change G x (B v (Ginv x' u - Ginv x u)) = _
            rw [map_sub, map_sub]
          rw [ha1, ha2, ha3]; abel
        rw [hsplit]
        have h1 : ‖G x' ((B' - B) v (Ginv x' u))‖ ≤ ‖B' - B‖ * ‖v‖ * ‖u‖ := by
          change ‖g x' ((B' - B) v ((g x').symm u))‖ ≤ _
          rw [(g x').norm_map]
          calc
            _ ≤ ‖(B' - B) v‖ * ‖(g x').symm u‖ := ((B' - B) v).le_opNorm _
            _ = ‖(B' - B) v‖ * ‖u‖ := by rw [(g x').symm.norm_map]
            _ ≤ (‖B' - B‖ * ‖v‖) * ‖u‖ :=
                mul_le_mul_of_nonneg_right ((B' - B).le_opNorm v) (norm_nonneg u)
        have h2 : ‖(G x' - G x) (B v (Ginv x' u))‖ ≤ ‖G x' - G x‖ * ‖B‖ * ‖v‖ * ‖u‖ := by
          calc
            _ ≤ ‖G x' - G x‖ * ‖B v ((g x').symm u)‖ := (G x' - G x).le_opNorm _
            _ ≤ ‖G x' - G x‖ * (‖B v‖ * ‖(g x').symm u‖) :=
                mul_le_mul_of_nonneg_left ((B v).le_opNorm _) hG_nn
            _ = ‖G x' - G x‖ * (‖B v‖ * ‖u‖) := by rw [(g x').symm.norm_map]
            _ ≤ ‖G x' - G x‖ * ((‖B‖ * ‖v‖) * ‖u‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (B.le_opNorm v) (norm_nonneg u)) hG_nn
            _ = ‖G x' - G x‖ * ‖B‖ * ‖v‖ * ‖u‖ := by ring
        have h3 : ‖G x (B v ((Ginv x' - Ginv x) u))‖ ≤
            ‖B‖ * ‖Ginv x' - Ginv x‖ * ‖v‖ * ‖u‖ := by
          change ‖g x (B v ((Ginv x' - Ginv x) u))‖ ≤ _
          rw [(g x).norm_map]
          calc
            _ ≤ ‖B v‖ * ‖(Ginv x' - Ginv x) u‖ := (B v).le_opNorm _
            _ ≤ (‖B‖ * ‖v‖) * (‖Ginv x' - Ginv x‖ * ‖u‖) :=
                mul_le_mul (B.le_opNorm v) ((Ginv x' - Ginv x).le_opNorm u)
                  (norm_nonneg _) (mul_nonneg hB_nn (norm_nonneg v))
            _ = ‖B‖ * ‖Ginv x' - Ginv x‖ * ‖v‖ * ‖u‖ := by ring
        calc
          ‖G x' ((B' - B) v (Ginv x' u)) + (G x' - G x) (B v (Ginv x' u)) +
              G x (B v ((Ginv x' - Ginv x) u))‖
              ≤ ‖G x' ((B' - B) v (Ginv x' u)) + (G x' - G x) (B v (Ginv x' u))‖ +
                ‖G x (B v ((Ginv x' - Ginv x) u))‖ := norm_add_le _ _
          _ ≤ (‖G x' ((B' - B) v (Ginv x' u))‖ + ‖(G x' - G x) (B v (Ginv x' u))‖) +
                ‖G x (B v ((Ginv x' - Ginv x) u))‖ :=
                add_le_add (norm_add_le _ _) le_rfl
          _ ≤ (‖B' - B‖ * ‖v‖ * ‖u‖ + ‖G x' - G x‖ * ‖B‖ * ‖v‖ * ‖u‖) +
                ‖B‖ * ‖Ginv x' - Ginv x‖ * ‖v‖ * ‖u‖ :=
                add_le_add (add_le_add h1 h2) h3
          _ = (‖B' - B‖ + ‖G x' - G x‖ * ‖B‖ + ‖B‖ * ‖Ginv x' - Ginv x‖) * ‖v‖ * ‖u‖ := by ring
      have hm1 : ‖G x' - G x‖ * ‖B‖ < ε / 3 := by
        have hle : ‖B‖ ≤ M := by linarith
        have h1 : ‖G x' - G x‖ * ‖B‖ ≤ ‖G x' - G x‖ * M :=
          mul_le_mul_of_nonneg_left hle hG_nn
        have h2 : ‖G x' - G x‖ * M < (ε / (3 * M)) * M :=
          mul_lt_mul_of_pos_right hG_lt hM_pos
        have h3 : (ε / (3 * M)) * M = ε / 3 := by field_simp
        linarith
      have hm2 : ‖B‖ * ‖Ginv x' - Ginv x‖ < ε / 3 := by
        have hle : ‖B‖ ≤ M := by linarith
        have h1 : ‖B‖ * ‖Ginv x' - Ginv x‖ ≤ M * ‖Ginv x' - Ginv x‖ :=
          mul_le_mul_of_nonneg_right hle hGi_nn
        have h2 : M * ‖Ginv x' - Ginv x‖ < M * (ε / (3 * M)) :=
          mul_lt_mul_of_pos_left hGi_lt hM_pos
        have h3 : M * (ε / (3 * M)) = ε / 3 := by field_simp
        linarith
      linarith
    · rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg (A x)) fun v => ?_
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (ContinuousLinearMap.opNorm_nonneg (A x)) (norm_nonneg v)) fun u => ?_
      change ‖g x (A x v ((g x).symm u))‖ ≤ ‖A x‖ * ‖v‖ * ‖u‖
      rw [(g x).norm_map]
      calc
        ‖A x v ((g x).symm u)‖ ≤ ‖A x v‖ * ‖(g x).symm u‖ := (A x v).le_opNorm _
        _ = ‖A x v‖ * ‖u‖ := by rw [(g x).symm.norm_map]
        _ ≤ (‖A x‖ * ‖v‖) * ‖u‖ := mul_le_mul_of_nonneg_right ((A x).le_opNorm v) (norm_nonneg u)
  have heq : gaugeConn g A = T1 - T2 := rfl
  rw [heq]
  exact @memLp_sub_generic (X →L[ℝ] E →L[ℝ] E) ContinuousLinearMap.toNormedAddCommGroup
    (volume.restrict K) T1 T2 hT1_K (hT2_ls K hK)

/-- Pointwise covariant derivative equivariance: `D_{A^g}(g φ) = g (D_A φ)` along every direction `v`. -/
theorem covDeriv_gauge_equivariant {g : Gauge E} (hg : SmoothGauge g) (A : Field E)
    {φ : X → E} {x : X} (hφ : DifferentiableAt ℝ φ x) (v : X) :
    fderiv ℝ (gaugeAct g φ) x v + gaugeConn g A x v (gaugeAct g φ x) =
      g x (fderiv ℝ φ x v + A x v (φ x)) := by
  let G : X → (E →L[ℝ] E) := fun y => isoCLM (g y)
  have hG : DifferentiableAt ℝ G x := hg.differentiable (by simp) x
  have hfd : fderiv ℝ (fun y => (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) (G y) (φ y)) x =
      (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).precompR X (G x) (fderiv ℝ φ x) +
      (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).precompL X (fderiv ℝ G x) (φ x) :=
    (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).fderiv_of_bilinear hG hφ
  have hact : (fun y => (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) (G y) (φ y)) = gaugeAct g φ := rfl
  rw [hact] at hfd
  have hfdv : fderiv ℝ (gaugeAct g φ) x v = g x (fderiv ℝ φ x v) + (fderiv ℝ G x v) (φ x) := by
    rw [hfd]; rfl
  rw [hfdv, gaugeConn_apply, gaugeAct, (g x).symm_apply_apply (φ x), map_add]
  abel

/-- Pointwise radial covariant derivative equivariance: `radial R A^g (g φ) = g (radial R A φ)`. -/
theorem radial_gauge_equivariant {g : Gauge E} (hg : SmoothGauge g) (R : ℝ) (A : Field E)
    {φ : X → E} {x : X} (hφ : DifferentiableAt ℝ φ x) :
    radial R (gaugeConn g A) (gaugeAct g φ) x = g x (radial R A φ x) := by
  unfold radial
  rw [covDeriv_gauge_equivariant hg A hφ x, map_smul]

/-- Weak Gauss-law pairing invariance: `⟪g U, D_{A^g}(g φ)⟫ = ⟪U, D_A φ⟫`. -/
theorem pairing_gauge_equivariant {g : Gauge E} (hg : SmoothGauge g) (A : Field E)
    (U : Electric E) {φ : X → E} {x : X} (hφ : DifferentiableAt ℝ φ x) :
    pairing (gaugeConn g A) (gaugeElectric g U) (gaugeAct g φ) x = pairing A U φ x := by
  unfold pairing
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covDeriv_gauge_equivariant hg A hφ (basis i), gaugeElectric, (g x).inner_map_map]

lemma support_gaugeAct (g : Gauge E) (φ : X → E) :
    Function.support (gaugeAct g φ) = Function.support φ := by
  ext x
  simp only [Function.mem_support, gaugeAct, ne_eq, LinearIsometryEquiv.map_eq_zero_iff]

lemma tsupport_gaugeAct (g : Gauge E) (φ : X → E) :
    tsupport (gaugeAct g φ) = tsupport φ := by
  simp only [tsupport, support_gaugeAct]

lemma test_gaugeAct {g : Gauge E} (hg : SmoothGauge g) {φ : X → E} (hφ : Test φ) :
    Test (gaugeAct g φ) := by
  refine ⟨?_, ?_⟩
  · exact (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).isBoundedBilinearMap.contDiff.comp (hg.prodMk hφ.1)
  · simpa only [HasCompactSupport, tsupport_gaugeAct] using hφ.2

/-- Exact gauge invariance of the weak Gauss law on any domain `Ω`. -/
theorem gaussOn_gauge_iff [CompleteSpace E] {g : Gauge E} (hg : SmoothGauge g)
    (A : Field E) (U : Electric E) (Ω : Set X) :
    GaussOn (gaugeConn g A) (gaugeElectric g U) Ω ↔ GaussOn A U Ω := by
  constructor
  · intro h φ hφ hsupp
    have hψ : Test (gaugeAct g φ) := test_gaugeAct hg hφ
    have hψs : tsupport (gaugeAct g φ) ⊆ Ω := by rwa [tsupport_gaugeAct]
    have heq : pairing (gaugeConn g A) (gaugeElectric g U) (gaugeAct g φ) = pairing A U φ :=
      funext fun x => pairing_gauge_equivariant hg A U (hφ.1.differentiable (by simp) x)
    simpa only [heq] using h (gaugeAct g φ) hψ hψs
  · intro h ψ hψ hsupp
    let φ := gaugeAct (gaugeInv g) ψ
    have hφ : Test φ := test_gaugeAct hg.inv hψ
    have hφs : tsupport φ ⊆ Ω := by simpa only [φ, tsupport_gaugeAct] using hsupp
    have hψ_eq : gaugeAct g φ = ψ := gaugeAct_inv_right g ψ
    have heq : pairing (gaugeConn g A) (gaugeElectric g U) ψ = pairing A U φ := by
      rw [← hψ_eq]
      exact funext fun x => pairing_gauge_equivariant hg A U (hφ.1.differentiable (by simp) x)
    rw [heq]
    exact h φ hφ hφs

/-- Smooth gauge transformation acting as a linear automorphism of `tests E`. -/
def gaugeTests {g : Gauge E} (hg : SmoothGauge g) : tests E →ₗ[ℝ] tests E where
  toFun := fun φ => ⟨gaugeAct g φ.val, test_gaugeAct hg (test_ok φ)⟩
  map_add' := fun f g' => Subtype.ext (funext fun x => map_add (g x) (f.val x) (g'.val x))
  map_smul' := fun r f => Subtype.ext (funext fun x => map_smul (g x) r (f.val x))

lemma memLp_gaugeAct {g : Gauge E} (hg : SmoothGauge g) {μ : Measure X} {f : X → E}
    (hf : MemLp f 2 μ) : MemLp (gaugeAct g f) 2 μ := by
  let F : X × E → E := fun p => isoCLM (g p.1) p.2
  have hF : Continuous F := (hg.continuous.comp continuous_fst).clm_apply continuous_snd
  have hmeas : AEStronglyMeasurable (gaugeAct g f) μ :=
    hF.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hf.aestronglyMeasurable)
  refine hf.of_le_mul (c := 1) hmeas (Eventually.of_forall fun x => ?_)
  rw [one_mul, gaugeAct, (g x).norm_map]

lemma eLpNorm_gaugeAct {g : Gauge E} (hg : SmoothGauge g) {μ : Measure X} {f : X → E}
    (hf : MemLp f 2 μ) : eLpNorm (gaugeAct g f) 2 μ = eLpNorm f 2 μ :=
  eLpNorm_congr_norm_ae (memLp_gaugeAct hg hf).aestronglyMeasurable hf.aestronglyMeasurable
    (Eventually.of_forall fun x => (g x).norm_map (f x))

/-- Linear gauge action `u ↦ g u` on `Lp E 2 μ`. -/
def gaugeLpLinear {g : Gauge E} (hg : SmoothGauge g) (μ : Measure X) :
    Lp E 2 μ →ₗ[ℝ] Lp E 2 μ where
  toFun := fun u => (memLp_gaugeAct hg (Lp.memLp u)).toLp (gaugeAct g u)
  map_add' := fun u v => by
    apply Lp.ext
    filter_upwards [(memLp_gaugeAct hg (Lp.memLp (u + v))).coeFn_toLp,
      (memLp_gaugeAct hg (Lp.memLp u)).coeFn_toLp,
      (memLp_gaugeAct hg (Lp.memLp v)).coeFn_toLp,
      Lp.coeFn_add u v,
      Lp.coeFn_add ((memLp_gaugeAct hg (Lp.memLp u)).toLp _)
        ((memLp_gaugeAct hg (Lp.memLp v)).toLp _)] with x huv hu hv hadd1 hadd2
    rw [huv, hadd2, Pi.add_apply, hu, hv, gaugeAct, hadd1, Pi.add_apply, map_add]
    rfl
  map_smul' := fun r u => by
    apply Lp.ext
    filter_upwards [(memLp_gaugeAct hg (Lp.memLp (r • u))).coeFn_toLp,
      (memLp_gaugeAct hg (Lp.memLp u)).coeFn_toLp,
      Lp.coeFn_smul r u,
      Lp.coeFn_smul r ((memLp_gaugeAct hg (Lp.memLp u)).toLp _)] with x hru hu hsm1 hsm2
    rw [RingHom.id_apply, hru, hsm2, Pi.smul_apply, hu, gaugeAct, hsm1, Pi.smul_apply, map_smul]
    rfl

lemma gaugeLpLinear_norm {g : Gauge E} (hg : SmoothGauge g) (μ : Measure X)
    (u : Lp E 2 μ) : ‖gaugeLpLinear hg μ u‖ = ‖u‖ := by
  change ‖(memLp_gaugeAct hg (Lp.memLp u)).toLp (gaugeAct g u)‖ = ‖u‖
  rw [Lp.norm_toLp, eLpNorm_gaugeAct hg (Lp.memLp u), Lp.norm_def]

lemma gaugeLpLinear_inv [CompleteSpace E] {g : Gauge E} (hg : SmoothGauge g)
    (μ : Measure X) (u : Lp E 2 μ) :
    gaugeLpLinear hg.inv μ (gaugeLpLinear hg μ u) = u := by
  apply Lp.ext
  filter_upwards [(memLp_gaugeAct hg.inv (Lp.memLp (gaugeLpLinear hg μ u))).coeFn_toLp,
    (memLp_gaugeAct hg (Lp.memLp u)).coeFn_toLp] with x h1 h2
  change ((memLp_gaugeAct hg.inv (Lp.memLp (gaugeLpLinear hg μ u))).toLp _ : X → E) x = u x
  rw [h1, gaugeAct]
  change (gaugeInv g x) (((memLp_gaugeAct hg (Lp.memLp u)).toLp (gaugeAct g u) : X → E) x) = u x
  rw [h2, gaugeAct, gaugeInv, (g x).symm_apply_apply]

/-- Unitary gauge action `u ↦ g u` on `L²(μ; E)` as a linear isometry equivalence. -/
def gaugeLp [CompleteSpace E] {g : Gauge E} (hg : SmoothGauge g) (μ : Measure X) :
    Lp E 2 μ ≃ₗᵢ[ℝ] Lp E 2 μ where
  toLinearMap := gaugeLpLinear hg μ
  invFun := gaugeLpLinear hg.inv μ
  left_inv := gaugeLpLinear_inv hg μ
  right_inv := fun u => by
    have hinv := gaugeLpLinear_inv hg.inv μ u
    have heq : gaugeInv (gaugeInv g) = g := funext fun x => (g x).symm_symm
    have hsame : ∀ v : Lp E 2 μ, gaugeLpLinear hg.inv.inv μ v = gaugeLpLinear hg μ v := fun v => by
      apply Lp.ext
      filter_upwards [(memLp_gaugeAct hg.inv.inv (Lp.memLp v)).coeFn_toLp,
        (memLp_gaugeAct hg (Lp.memLp v)).coeFn_toLp] with x h1 h2
      change ((memLp_gaugeAct hg.inv.inv (Lp.memLp v)).toLp _ : X → E) x =
        ((memLp_gaugeAct hg (Lp.memLp v)).toLp _ : X → E) x
      rw [h1, h2, gaugeAct, gaugeAct, heq]
    rwa [hsame] at hinv
  norm_map' := gaugeLpLinear_norm hg μ

lemma gaugeLp_coeFn [CompleteSpace E] {g : Gauge E} (hg : SmoothGauge g) (μ : Measure X)
    (u : Lp E 2 μ) : (gaugeLp hg μ u : X → E) =ᵐ[μ] fun x => g x (u x) :=
  (memLp_gaugeAct hg (Lp.memLp u)).coeFn_toLp

lemma gaugeLp_toLp [CompleteSpace E] {g : Gauge E} (hg : SmoothGauge g) (μ : Measure X)
    {f : X → E} (hf : MemLp f 2 μ) :
    gaugeLp hg μ (hf.toLp f) = (memLp_gaugeAct hg hf).toLp (gaugeAct g f) := by
  apply Lp.ext
  filter_upwards [gaugeLp_coeFn hg μ (hf.toLp f), hf.coeFn_toLp,
    (memLp_gaugeAct hg hf).coeFn_toLp] with x h1 h2 h3
  rw [h1, h2, h3, gaugeAct]

lemma radial_mem_gaugeConn [CompleteSpace E] {g : Gauge E} (hg : SmoothGauge g)
    {Ω : Set X} {R : ℝ} {A : Field E}
    (hi : ∀ φ : X → E, Test φ → MemLp (radial R A φ) 2 (volume.restrict Ω))
    (ψ : X → E) (hψ : Test ψ) :
    MemLp (radial R (gaugeConn g A) ψ) 2 (volume.restrict Ω) := by
  let φ := gaugeAct (gaugeInv g) ψ
  have hφ : Test φ := test_gaugeAct hg.inv hψ
  have heq : radial R (gaugeConn g A) ψ = gaugeAct g (radial R A φ) := by
    funext x
    have hψ_eq : gaugeAct g φ = ψ := gaugeAct_inv_right g ψ
    rw [← hψ_eq, radial_gauge_equivariant hg R A (hφ.1.differentiable (by simp) x), gaugeAct]
  rw [heq]
  exact memLp_gaugeAct hg (hi φ hφ)

lemma Dmap_gauge_equivariant [CompleteSpace E] {g : Gauge E} (hg : SmoothGauge g)
    {Ω : Set X} {R : ℝ} {A : Field E}
    (hi : ∀ φ : X → E, Test φ → MemLp (radial R A φ) 2 (volume.restrict Ω))
    (hi_g : ∀ φ : X → E, Test φ → MemLp (radial R (gaugeConn g A) φ) 2 (volume.restrict Ω))
    (φ : tests E) :
    Dmap hi_g (gaugeTests hg φ) = gaugeLp hg (volume.restrict Ω) (Dmap hi φ) := by
  apply Lp.ext
  filter_upwards [(hi_g _ (test_ok (gaugeTests hg φ))).coeFn_toLp,
    gaugeLp_coeFn hg (volume.restrict Ω) (Dmap hi φ),
    (hi _ (test_ok φ)).coeFn_toLp] with x h1 h2 h3
  rw [h2]
  change ((hi_g _ (test_ok (gaugeTests hg φ))).toLp _ : X → E) x =
    g x (((hi _ (test_ok φ)).toLp _ : X → E) x)
  rw [h1, h3]
  exact radial_gauge_equivariant hg R A ((test_ok φ).1.differentiable (by simp) x)

lemma Smap_gauge_equivariant [CompleteSpace E] {g : Gauge E} (hg : SmoothGauge g)
    {Ω : Set X} {R : ℝ} (hR : 0 < R) (φ : tests E) :
    Smap (volume.restrict Ω) hR (gaugeTests hg φ) =
      gaugeLp hg (volume.restrict Ω) (Smap (volume.restrict Ω) hR φ) := by
  apply Lp.ext
  filter_upwards [((test_ok (gaugeTests hg φ)).scaled_mem hR (volume.restrict Ω)).coeFn_toLp,
    gaugeLp_coeFn hg (volume.restrict Ω) (Smap (volume.restrict Ω) hR φ),
    ((test_ok φ).scaled_mem hR (volume.restrict Ω)).coeFn_toLp] with x h1 h2 h3
  rw [h2]
  change (((test_ok (gaugeTests hg φ)).scaled_mem hR (volume.restrict Ω)).toLp _ : X → E) x =
    g x ((((test_ok φ).scaled_mem hR (volume.restrict Ω)).toLp _ : X → E) x)
  rw [h1, h3, scaled, scaled, map_smul]
  rfl

/-- Gauge invariance of the covariant Hardy inequality: both sides of `hardy` are preserved
identically under smooth orthogonal gauge transformations `g`. -/
theorem hardy_gauge_invariant [CompleteSpace E] {g : Gauge E} (hg : SmoothGauge g)
    {Ω : Set X} {R : ℝ} {A : Field E} (hR : 0 < R)
    (hi : ∀ φ : X → E, Test φ → MemLp (radial R A φ) 2 (volume.restrict Ω))
    (hi_g : ∀ φ : X → E, Test φ → MemLp (radial R (gaugeConn g A) φ) 2 (volume.restrict Ω))
    (φ : tests E) :
    ‖Dmap hi_g (gaugeTests hg φ)‖ = ‖Dmap hi φ‖ ∧
    ‖Smap (volume.restrict Ω) hR (gaugeTests hg φ)‖ = ‖Smap (volume.restrict Ω) hR φ‖ := by
  rw [Dmap_gauge_equivariant hg hi hi_g φ, Smap_gauge_equivariant hg hR φ,
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  exact ⟨rfl, rfl⟩

/-- **Exact Gauge Equivariance of the Canonical Radial Solver**:
`T_{A^g}(g v) = g (T_A(v))` identically in `L²(Ω; E)` (and hence a.e. pointwise). -/
theorem canonical_solver_gauge_equivariant [CompleteSpace E] {g : Gauge E} (hg : SmoothGauge g)
    {Ω : Set X} {R : ℝ} {A : Field E} (ho : Exterior Ω) (hR : 0 < R) (ha : Skew A)
    (hi : ∀ φ : X → E, Test φ → MemLp (radial R A φ) 2 (volume.restrict Ω))
    (hi_g : ∀ φ : X → E, Test φ → MemLp (radial R (gaugeConn g A) φ) 2 (volume.restrict Ω))
    (v : Lp E 2 (volume.restrict Ω)) :
    canonicalRadialOp hR hi_g (gaugeLp hg (volume.restrict Ω) v) =
      gaugeLp hg (volume.restrict Ω) (canonicalRadialOp hR hi v) := by
  let μ := volume.restrict Ω
  let U : Lp E 2 μ ≃ₗᵢ[ℝ] Lp E 2 μ := gaugeLp hg μ
  let u := canonicalRadialOp hR hi v
  have hd_A : ∀ φ : tests E, ‖Smap μ hR φ‖ ≤ ‖Dmap hi φ‖ :=
    fun φ => hardy ho hR ha (test_ok φ) (hi _ (test_ok φ))
  have hd_Ag : ∀ φ : tests E, ‖Smap μ hR φ‖ ≤ ‖Dmap hi_g φ‖ :=
    fun φ => hardy ho hR (gaugeConn_skew hg ha) (test_ok φ) (hi_g _ (test_ok φ))
  have hmem_Uu : U u ∈ (LinearMap.range (Dmap hi_g)).topologicalClosure := by
    have hu_mem : u ∈ closure (LinearMap.range (Dmap hi) : Set (Lp E 2 μ)) :=
      canonicalOp_mem _ _ v
    have hcont : Continuous U := U.continuous
    have himg : U '' (LinearMap.range (Dmap hi) : Set (Lp E 2 μ)) ⊆
        (LinearMap.range (Dmap hi_g) : Set (Lp E 2 μ)) := by
      rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
      exact ⟨gaugeTests hg φ, Dmap_gauge_equivariant hg hi hi_g φ⟩
    have h1 : U u ∈ U '' closure (LinearMap.range (Dmap hi) : Set (Lp E 2 μ)) := ⟨u, hu_mem, rfl⟩
    exact closure_mono himg (image_closure_subset_closure_image hcont h1)
  have hsol_Uu : ∀ ψ : tests E, ⟪U u, Dmap hi_g ψ⟫ = -⟪U v, Smap μ hR ψ⟫ := by
    intro ψ
    let φ : tests E := gaugeTests hg.inv ψ
    have hψ_eq : gaugeTests hg φ = ψ := Subtype.ext (gaugeAct_inv_right g ψ.val)
    rw [← hψ_eq, Dmap_gauge_equivariant hg hi hi_g φ, Smap_gauge_equivariant hg hR φ,
        U.inner_map_map, U.inner_map_map]
    exact canonicalOp_solves _ _ hd_A v φ
  exact (canonicalOp_unique_of_mem_closure (Dmap hi_g) (Smap μ hR) hd_Ag hsol_Uu hmem_Uu).symm

/-- Pointwise a.e. form of `canonical_solver_gauge_equivariant` for weighted sources `w • h`. -/
theorem canonical_solver_gauge_equivariant_ae [CompleteSpace E] {g : Gauge E} (hg : SmoothGauge g)
    {Ω : Set X} {R : ℝ} {A : Field E} (ho : Exterior Ω) (hR : 0 < R) (ha : Skew A)
    (hi : ∀ φ : X → E, Test φ → MemLp (radial R A φ) 2 (volume.restrict Ω))
    (hi_g : ∀ φ : X → E, Test φ → MemLp (radial R (gaugeConn g A) φ) 2 (volume.restrict Ω))
    {h : X → E} (hh : MemLp (weight R • h) 2 (volume.restrict Ω))
    (hh_g : MemLp (weight R • gaugeAct g h) 2 (volume.restrict Ω)) :
    (canonicalRadialOp hR hi_g (hh_g.toLp _) : X → E) =ᵐ[volume.restrict Ω]
      gaugeAct g (canonicalRadialOp hR hi (hh.toLp _)) := by
  have hsrc : hh_g.toLp _ = gaugeLp hg (volume.restrict Ω) (hh.toLp _) := by
    rw [gaugeLp_toLp hg (volume.restrict Ω) hh]
    apply Lp.ext
    filter_upwards [hh_g.coeFn_toLp, (memLp_gaugeAct hg hh).coeFn_toLp] with x h1 h2
    rw [h1, h2, Pi.smul_apply', gaugeAct, gaugeAct, Pi.smul_apply', map_smul]
  rw [hsrc, canonical_solver_gauge_equivariant hg ho hR ha hi hi_g (hh.toLp _)]
  exact gaugeLp_coeFn hg (volume.restrict Ω) _

/-! #### Canonical Electric Extension Operator & Its Exact Gauge Equivariance -/

/-- Fixed canonical bump function `1` on `|x| ≤ 2` and `0` on `|x| ≥ 3`. -/
def canonicalBump : ContDiffBump (0 : X) := ⟨2, 3, by norm_num, by norm_num⟩

/-- Canonical radial cutoff `χ_R(x) = canonicalBump (R⁻¹ • x)` (`1` on `|x| ≤ 2R`, `0` on `|x| ≥ 3R`). -/
def canonicalCutoff (R : ℝ) (x : X) : ℝ := canonicalBump (R⁻¹ • x)

lemma canonicalCutoff_props :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ContDiff ℝ ∞ (canonicalCutoff R) ∧
      (∀ x, |canonicalCutoff R x| ≤ 1) ∧
      (∀ x, ‖x‖ ≤ 2 * R → canonicalCutoff R x = 1) ∧
      (∀ x, 3 * R ≤ ‖x‖ → canonicalCutoff R x = 0) ∧
      (∀ x, ‖fderiv ℝ (canonicalCutoff R) x‖ ≤ C / R) := by
  have hf : ContDiff ℝ ∞ (canonicalBump : X → ℝ) := canonicalBump.contDiff
  obtain ⟨C, hC⟩ := (canonicalBump.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hf.continuous_fderiv (by simp))
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun R hR =>
    ⟨hf.comp (f := fun x : X => R⁻¹ • x) (by fun_prop),
      fun x => (abs_of_nonneg canonicalBump.nonneg).trans_le canonicalBump.le_one,
      ?_, ?_, ?_⟩⟩
  · intro x hx
    apply canonicalBump.one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (inv_mul_le_iff₀ hR).mpr (by change ‖x‖ ≤ R * 2; linarith)
  · intro x hx
    apply canonicalBump.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (le_inv_mul_iff₀ hR).mpr (by change R * 3 ≤ ‖x‖; linarith)
  · intro x
    change ‖fderiv ℝ (fun y : X => canonicalBump (R⁻¹ • y)) x‖ ≤ C / R
    rw [fderiv_comp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (by positivity)

lemma canonicalCutoff_contDiff {R : ℝ} (hR : 0 < R) : ContDiff ℝ ∞ (canonicalCutoff R) := by
  obtain ⟨_, _, H⟩ := canonicalCutoff_props
  exact (H R hR).1

lemma canonicalCutoff_abs_le_one {R : ℝ} (hR : 0 < R) (x : X) : |canonicalCutoff R x| ≤ 1 := by
  obtain ⟨_, _, H⟩ := canonicalCutoff_props
  exact (H R hR).2.1 x

lemma canonicalCutoff_one {R : ℝ} (hR : 0 < R) {x : X} (hx : ‖x‖ ≤ 2 * R) :
    canonicalCutoff R x = 1 := by
  obtain ⟨_, _, H⟩ := canonicalCutoff_props
  exact (H R hR).2.2.1 x hx

lemma canonicalCutoff_zero {R : ℝ} (hR : 0 < R) {x : X} (hx : 3 * R ≤ ‖x‖) :
    canonicalCutoff R x = 0 := by
  obtain ⟨_, _, H⟩ := canonicalCutoff_props
  exact (H R hR).2.2.2.1 x hx

lemma measurableSet_shell (R : ℝ) : MeasurableSet (shell R) :=
  ((isOpen_lt continuous_const continuous_norm).inter isOpen_ball).measurableSet

lemma canonical_error_memLp {R : ℝ} (hR : 0 < R) {U : Electric E}
    (hU : MemLp U 2 (volume.restrict (shell R))) :
    MemLp (weight R • error (canonicalCutoff R) ((shell R).indicator U)) 2
      (volume.restrict (ball (0 : X) (2 * R))ᶜ) := by
  obtain ⟨C, _, H⟩ := canonicalCutoff_props
  obtain ⟨hχ, _, _, hz, hD⟩ := H R hR
  have hU_vol : MemLp ((shell R).indicator U) 2 volume :=
    (memLp_indicator_iff_restrict (measurableSet_shell R).nullMeasurableSet).mpr hU
  exact (error_estimate hR hχ hz hD hU_vol).1

/-- Canonical electric extension operator using the fixed cutoff `canonicalCutoff R` and the
canonical minimal-norm radial solver `canonicalRadialOp`. -/
def canonicalElectricExtension [CompleteSpace E] (R : ℝ) (hR : 0 < R) {A : Field E}
    (hi : ∀ φ : X → E, Test φ → MemLp (radial R A φ) 2 (volume.restrict (ball (0 : X) (2 * R))ᶜ))
    (U : Electric E) (hU : MemLp U 2 (volume.restrict (shell R))) : Electric E :=
  let U_ext := (shell R).indicator U
  let he := canonical_error_memLp hR hU
  let d := canonicalRadialOp hR hi (he.toLp _)
  canonicalCutoff R • U_ext - lift R ((ball (0 : X) (2 * R))ᶜ.indicator d)

lemma memLp_gaugeElectric {g : Gauge E} (hg : SmoothGauge g) {μ : Measure X} {U : Electric E}
    (hU : MemLp U 2 μ) : MemLp (gaugeElectric g U) 2 μ := by
  let F : X × (Fin 4 → E) → (Fin 4 → E) := fun p i => isoCLM (g p.1) (p.2 i)
  have hF : Continuous F :=
    continuous_pi fun i => (hg.continuous.comp continuous_fst).clm_apply
      ((continuous_apply i).comp continuous_snd)
  have hmeas : AEStronglyMeasurable (gaugeElectric g U) μ :=
    hF.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hU.aestronglyMeasurable)
  refine hU.of_le_mul (c := 1) hmeas (Eventually.of_forall fun x => ?_)
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (U x))).mpr fun i => ?_
  rw [gaugeElectric, (g x).norm_map]
  exact norm_le_pi_norm (U x) i

/-- **Exact Gauge Equivariance of the Canonical Electric Extension Operator**:
`E_{A^g}(g U) = g (E_A(U))` a.e. on `ℝ⁴`. -/
theorem canonical_electric_extension_gauge_equivariant [CompleteSpace E]
    {g : Gauge E} (hg : SmoothGauge g) {R : ℝ} (hR : 0 < R) {A : Field E} (ha : Skew A)
    (hi : ∀ φ : X → E, Test φ → MemLp (radial R A φ) 2 (volume.restrict (ball (0 : X) (2 * R))ᶜ))
    (hi_g : ∀ φ : X → E, Test φ →
      MemLp (radial R (gaugeConn g A) φ) 2 (volume.restrict (ball (0 : X) (2 * R))ᶜ))
    (U : Electric E) (hU : MemLp U 2 (volume.restrict (shell R))) :
    canonicalElectricExtension R hR hi_g (gaugeElectric g U) (memLp_gaugeElectric hg hU) =ᵐ[volume]
      gaugeElectric g (canonicalElectricExtension R hR hi U hU) := by
  let Ω := (ball (0 : X) (2 * R))ᶜ
  have hΩ_meas : MeasurableSet Ω := measurableSet_ball.compl
  let U_ext := (shell R).indicator U
  let Ug_ext := (shell R).indicator (gaugeElectric g U)
  have hU_ind : Ug_ext = gaugeElectric g U_ext := by
    funext x i
    by_cases hx : x ∈ shell R
    · simp [Ug_ext, U_ext, hx, gaugeElectric]
    · simp [Ug_ext, U_ext, hx, gaugeElectric]
  have herr_eq : error (canonicalCutoff R) Ug_ext = gaugeAct g (error (canonicalCutoff R) U_ext) := by
    funext x
    rw [hU_ind]
    unfold error gaugeAct gaugeElectric
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul]
  have he := canonical_error_memLp hR hU
  have he_g := canonical_error_memLp hR (memLp_gaugeElectric hg hU)
  have he_g' : MemLp (weight R • gaugeAct g (error (canonicalCutoff R) U_ext)) 2 (volume.restrict Ω) := by
    rwa [← herr_eq]
  have hd_ae : (canonicalRadialOp hR hi_g (he_g.toLp _) : X → E) =ᵐ[volume.restrict Ω]
      gaugeAct g (canonicalRadialOp hR hi (he.toLp _)) := by
    have hsame : he_g.toLp _ = he_g'.toLp _ := by
      apply Lp.ext
      filter_upwards [he_g.coeFn_toLp, he_g'.coeFn_toLp] with x h1 h2
      rw [h1, h2, herr_eq]
    rw [hsame]
    exact canonical_solver_gauge_equivariant_ae hg (exterior_ball (2 * R)) hR ha hi hi_g he he_g'
  have hd_ind : Ω.indicator (canonicalRadialOp hR hi_g (he_g.toLp _)) =ᵐ[volume]
      Ω.indicator (gaugeAct g (canonicalRadialOp hR hi (he.toLp _))) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hΩ_meas] at hd_ae
    filter_upwards [hd_ae] with x hx
    by_cases hmem : x ∈ Ω
    · simp [hmem, hx hmem]
    · simp [hmem]
  filter_upwards [hd_ind] with x hx
  funext i
  dsimp only [canonicalElectricExtension, gaugeElectric, lift, Pi.sub_apply, Pi.smul_apply', Pi.smul_apply]
  rw [show ((ball (0 : X) (2 * R))ᶜ).indicator
        (canonicalRadialOp hR hi_g ((canonical_error_memLp hR (memLp_gaugeElectric hg hU)).toLp _)) x =
      Ω.indicator (gaugeAct g (canonicalRadialOp hR hi (he.toLp _))) x from hx]
  have hUi : ((shell R).indicator (gaugeElectric g U)) x i = g x (U_ext x i) :=
    congrFun (congrFun hU_ind x) i
  rw [hUi, map_sub, map_smul, map_smul]
  congr 1
  by_cases hmem : x ∈ Ω
  · simp [Ω, hmem, gaugeAct]
  · simp [Ω, hmem]

end GaugeEquivariance

/-! ### 4. Exterior Connection + Electric Pair Extension (`annular_pair_extension`) -/

section PairExtension

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Local `L²` regularity of a connection restricted to a subset `U ⊆ ℝ⁴`. -/
def LocallySquareOn (A : Field E) (U : Set X) : Prop :=
  ∀ K : Set X, IsCompact K → K ⊆ U → MemLp A 2 (volume.restrict K)

/-- Pointwise skewness of a connection restricted to a subset `U ⊆ ℝ⁴`. -/
def SkewOn (A : Field E) (U : Set X) : Prop :=
  ∀ x ∈ U, ∀ v u, ⟪u, A x v u⟫ = 0

lemma LocallySquare.on {A : Field E} (h : LocallySquare A) (U : Set X) : LocallySquareOn A U :=
  fun K hK _ => h K hK

lemma Skew.on {A : Field E} (h : Skew A) (U : Set X) : SkewOn A U :=
  fun x _ => h x

/-- Smooth radial bump for extending the connection: `1` on `|x| ≤ 3`, `0` on `|x| ≥ 7/2`. -/
def connBump : ContDiffBump (0 : X) := ⟨3, 7 / 2, by norm_num, by norm_num⟩

/-- Rescaled smooth radial connection cutoff `χ_A(x) = connBump(R⁻¹ • x)`. -/
def connCutoff (R : ℝ) (x : X) : ℝ := connBump (R⁻¹ • x)

/-- Extended exterior connection `Ã = 1_{shell R} · (χ_A • A)`, agreeing with `A` on
`R < |x| ≤ 3R` and vanishing for `|x| ≥ (7/2)R`. -/
def connExt (R : ℝ) (A : Field E) : Field E :=
  (shell R).indicator (connCutoff R • A)

lemma connCutoff_contDiff (R : ℝ) : ContDiff ℝ ∞ (connCutoff R) :=
  connBump.contDiff.comp (f := fun x : X => R⁻¹ • x) (by fun_prop)

lemma connCutoff_abs_le_one (R : ℝ) (x : X) : |connCutoff R x| ≤ 1 :=
  (abs_of_nonneg connBump.nonneg).trans_le connBump.le_one

lemma connCutoff_one {R : ℝ} (hR : 0 < R) {x : X} (hx : ‖x‖ ≤ 3 * R) : connCutoff R x = 1 := by
  apply connBump.one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact (inv_mul_le_iff₀ hR).mpr (by change ‖x‖ ≤ R * 3; linarith)

lemma connCutoff_zero {R : ℝ} (hR : 0 < R) {x : X} (hx : (7 / 2 : ℝ) * R ≤ ‖x‖) :
    connCutoff R x = 0 := by
  apply connBump.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact (le_inv_mul_iff₀ hR).mpr (by change R * (7 / 2) ≤ ‖x‖; linarith)

/-- `connExt R A` is globally skew-symmetric on all of `ℝ⁴` assuming only `SkewOn A (shell R)`. -/
theorem connExt_skew {R : ℝ} {A : Field E} (hs : SkewOn A (shell R)) : Skew (connExt R A) := by
  intro x v u
  unfold connExt
  by_cases hx : x ∈ shell R
  · rw [indicator_of_mem hx]
    change ⟪u, connCutoff R x • A x v u⟫ = 0
    rw [real_inner_smul_right, hs x hx v u, mul_zero]
  · rw [indicator_of_notMem hx]
    simp

/-- `connExt R A` agrees identically with `A` on `R < |x| ≤ 3R` (hence on `R < |x| < 2R`). -/
theorem connExt_eqOn_three {R : ℝ} (hR : 0 < R) (A : Field E) :
    EqOn (connExt R A) A (out R ∩ closedBall 0 (3 * R)) := by
  intro x hx
  have hsh : x ∈ shell R :=
    ⟨hx.1, closedBall_subset_ball (by linarith : 3 * R < 4 * R) hx.2⟩
  have h1 : connCutoff R x = 1 := connCutoff_one hR (by simpa [mem_closedBall] using hx.2)
  rw [connExt, indicator_of_mem hsh, Pi.smul_apply', h1, one_smul]

theorem connExt_eqOn {R : ℝ} (hR : 0 < R) (A : Field E) :
    EqOn (connExt R A) A (out R ∩ ball 0 (2 * R)) :=
  (connExt_eqOn_three hR A).mono (inter_subset_inter_right _
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))))

/-- `connExt R A` vanishes identically outside `|x| < (7/2) R`. -/
theorem connExt_zero_outer {R : ℝ} (hR : 0 < R) (A : Field E) {x : X}
    (hx : (7 / 2 : ℝ) * R ≤ ‖x‖) : connExt R A x = 0 := by
  unfold connExt
  by_cases hsh : x ∈ shell R
  · rw [indicator_of_mem hsh]
    ext v u
    change connCutoff R x • A x v u = 0
    rw [connCutoff_zero hR hx, zero_smul]
  · exact indicator_of_notMem hsh _

private lemma field_norm_smul_le (c : ℝ) (L : X →L[ℝ] E →L[ℝ] E) : ‖c • L‖ ≤ |c| * ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (abs_nonneg c) (norm_nonneg L)) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (abs_nonneg c) (norm_nonneg L)) (norm_nonneg v)) fun u => ?_
  change ‖c • L v u‖ ≤ |c| * ‖L‖ * ‖v‖ * ‖u‖
  rw [norm_smul, Real.norm_eq_abs]
  calc
    |c| * ‖L v u‖ ≤ |c| * (‖L v‖ * ‖u‖) := mul_le_mul_of_nonneg_left ((L v).le_opNorm u) (abs_nonneg c)
    _ ≤ |c| * ((‖L‖ * ‖v‖) * ‖u‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (L.le_opNorm v) (norm_nonneg u)) (abs_nonneg c)
    _ = |c| * ‖L‖ * ‖v‖ * ‖u‖ := by ring

private lemma contDiffAt_smul_generic {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {c : X → ℝ} {f : X → Y} {x : X} (hc : ContDiffAt ℝ ∞ c x) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (c • f) x :=
  hc.smul hf

/-- `connExt R A` is locally `L²` on the ENTIRE exterior `|x| > R`, assuming only
`LocallySquareOn A (shell R)`. -/
theorem connExt_locallySquareOn {R : ℝ} (hR : 0 < R) {A : Field E}
    (ha : LocallySquareOn A (shell R)) : LocallySquareOn (connExt R A) (out R) := by
  intro K hK hKsub
  let K₁ : Set X := K ∩ closedBall (0 : X) ((7 / 2 : ℝ) * R)
  have hK₁_comp : IsCompact K₁ := hK.inter_right isClosed_closedBall
  have hK₁_sub : K₁ ⊆ shell R := fun x hx =>
    ⟨hKsub hx.1, closedBall_subset_ball (by linarith : (7 / 2 : ℝ) * R < 4 * R) hx.2⟩
  have hA_K₁ : MemLp A 2 (volume.restrict K₁) := ha K₁ hK₁_comp hK₁_sub
  have hcut_K₁ : MemLp (connCutoff R • A) 2 (volume.restrict K₁) := by
    refine @memLp_comp_aux_norm (X →L[ℝ] E →L[ℝ] E) (X →L[ℝ] E →L[ℝ] E)
      ContinuousLinearMap.toNormedAddCommGroup ContinuousLinearMap.toNormedAddCommGroup
      (volume.restrict K₁) A (fun p => connCutoff R p.1 • p.2) 1 hA_K₁ (fun x B ε hε => ?_) (fun x => ?_)
    · have hB_nn : 0 ≤ ‖B‖ := ContinuousLinearMap.opNorm_nonneg B
      let M : ℝ := ‖B‖ + 1
      have hM_pos : 0 < M := by linarith
      obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.continuous_iff.mp (connCutoff_contDiff R).continuous x
        (ε / (2 * M)) (div_pos hε (by positivity))
      refine ⟨min (ε / 2) δ₁, lt_min (by linarith) hδ₁, fun x' B' hx' hB' => ?_⟩
      have hc_lt : |connCutoff R x' - connCutoff R x| < ε / (2 * M) := by
        simpa [Real.dist_eq] using hd₁ x' (hx'.trans_le (min_le_right _ _))
      have hB_lt : ‖B' - B‖ < ε / 2 := hB'.trans_le (min_le_left _ _)
      have hsplit : connCutoff R x' • B' - connCutoff R x • B =
          connCutoff R x' • (B' - B) + (connCutoff R x' - connCutoff R x) • B := by
        ext v u; simp [sub_smul, smul_sub]
      rw [hsplit]
      have h1 : ‖connCutoff R x' • (B' - B)‖ ≤ ‖B' - B‖ :=
        (field_norm_smul_le _ _).trans
          (mul_le_of_le_one_left (ContinuousLinearMap.opNorm_nonneg _) (connCutoff_abs_le_one R x'))
      have h2 : ‖(connCutoff R x' - connCutoff R x) • B‖ ≤
          |connCutoff R x' - connCutoff R x| * ‖B‖ := field_norm_smul_le _ _
      have hm : |connCutoff R x' - connCutoff R x| * ‖B‖ < ε / 2 := by
        have hle : ‖B‖ ≤ M := by linarith
        have ha1 : |connCutoff R x' - connCutoff R x| * ‖B‖ ≤
            |connCutoff R x' - connCutoff R x| * M :=
          mul_le_mul_of_nonneg_left hle (abs_nonneg _)
        have ha2 : |connCutoff R x' - connCutoff R x| * M < (ε / (2 * M)) * M :=
          mul_lt_mul_of_pos_right hc_lt hM_pos
        have ha3 : (ε / (2 * M)) * M = ε / 2 := by field_simp
        linarith
      linarith [norm_add_le (connCutoff R x' • (B' - B)) ((connCutoff R x' - connCutoff R x) • B)]
    · rw [one_mul]
      exact (field_norm_smul_le (connCutoff R x) (A x)).trans
        (mul_le_of_le_one_left (ContinuousLinearMap.opNorm_nonneg (A x)) (connCutoff_abs_le_one R x))
  have hind_K₁ : MemLp (K₁.indicator (connCutoff R • A)) 2 volume :=
    (@memLp_indicator_generic (X →L[ℝ] E →L[ℝ] E) ContinuousLinearMap.toNormedAddCommGroup
      K₁ hK₁_comp.measurableSet (connCutoff R • A)).mpr hcut_K₁
  have hind_eq : K.indicator (connExt R A) = K₁.indicator (connCutoff R • A) := by
    funext x
    by_cases hxK : x ∈ K
    · by_cases hxb : x ∈ closedBall (0 : X) ((7 / 2 : ℝ) * R)
      · have hx1 : x ∈ K₁ := ⟨hxK, hxb⟩
        have hsh : x ∈ shell R := hK₁_sub hx1
        rw [indicator_of_mem hxK, indicator_of_mem hx1, connExt, indicator_of_mem hsh]
      · have hx1 : x ∉ K₁ := fun h => hxb h.2
        have hgt : (7 / 2 : ℝ) * R ≤ ‖x‖ := by
          rw [mem_closedBall, dist_zero_right, not_le] at hxb
          exact hxb.le
        rw [indicator_of_mem hxK, indicator_of_notMem hx1, connExt_zero_outer hR A hgt]
    · have hx1 : x ∉ K₁ := fun h => hxK h.1
      rw [indicator_of_notMem hxK, indicator_of_notMem hx1]
  rw [← hind_eq] at hind_K₁
  exact (@memLp_indicator_generic (X →L[ℝ] E →L[ℝ] E) ContinuousLinearMap.toNormedAddCommGroup
    K hK.measurableSet (connExt R A)).mp hind_K₁

/-- If `A` is smooth on `shell R`, then `connExt R A` is smooth on the entire exterior `out R`. -/
theorem connExt_contDiffOn {R : ℝ} (hR : 0 < R) {A : Field E}
    (hs : ContDiffOn ℝ ∞ A (shell R)) : ContDiffOn ℝ ∞ (connExt R A) (out R) := by
  intro x hx
  by_cases hlt : ‖x‖ < 4 * R
  · have hsh : x ∈ shell R := ⟨hx, by simpa [mem_ball] using hlt⟩
    have hopen : IsOpen (shell R) := (isOpen_lt continuous_const continuous_norm).inter isOpen_ball
    have hcd : ContDiffAt ℝ ∞ (connCutoff R • A) x :=
      contDiffAt_smul_generic (connCutoff_contDiff R).contDiffAt (hs.contDiffAt (hopen.mem_nhds hsh))
    have hev : connExt R A =ᶠ[𝓝 x] connCutoff R • A := by
      filter_upwards [hopen.mem_nhds hsh] with y hy
      exact indicator_of_mem hy _
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hge : (7 / 2 : ℝ) * R < ‖x‖ := by linarith
    have hev : connExt R A =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hge)] with y hy
      exact connExt_zero_outer hR A hy.le
    exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Crucial `L²` integrability of `radial R (connExt R A) φ` on `Ω = (ball 0 (2R))ᶜ` for EVERY
global test function `φ`, using ONLY `LocallySquareOn A (shell R)`. -/
lemma radial_mem_connExt {R : ℝ} (hR : 0 < R) {A : Field E}
    (ha : LocallySquareOn A (shell R)) (φ : X → E) (hφ : Test φ) :
    MemLp (radial R (connExt R A) φ) 2 (volume.restrict (ball (0 : X) (2 * R))ᶜ) := by
  let Ω := (ball (0 : X) (2 * R))ᶜ
  let S : Set X := closedBall (0 : X) ((7 / 2 : ℝ) * R) \ ball (0 : X) (2 * R)
  have hS_comp : IsCompact S := (isCompact_closedBall (0 : X) ((7 / 2 : ℝ) * R)).diff isOpen_ball
  have hS_sub : S ⊆ out R := fun x hx => by
    have h2 : 2 * R ≤ ‖x‖ := by simpa [mem_ball, not_lt] using hx.2
    show R < ‖x‖; linarith
  have hA_S : MemLp (connExt R A) 2 (volume.restrict S) :=
    connExt_locallySquareOn hR ha S hS_comp hS_sub
  let B (x : X) := (weight R x)⁻¹ • connExt R A x x (φ x)
  obtain ⟨C, hC⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  have hB (x) : ‖B x‖ ≤ C * ‖connExt R A x‖ := by
    have hh : ‖x‖ ≤ weight R x :=
      (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith [sq_nonneg R])
    unfold B
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (weight_pos hR x)),
      inv_mul_le_iff₀ (weight_pos hR x)]
    calc
      ‖(connExt R A x x) (φ x)‖ ≤ ‖connExt R A x x‖ * ‖φ x‖ := (connExt R A x x).le_opNorm _
      _ ≤ (‖connExt R A x‖ * weight R x) * C := mul_le_mul
        (((connExt R A x).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hh (norm_nonneg (connExt R A x))))
        (hC x) (norm_nonneg (φ x)) (mul_nonneg (norm_nonneg (connExt R A x)) (weight_pos hR x).le)
      _ = weight R x * (C * ‖connExt R A x‖) := by ring
  have hB_S : MemLp B 2 (volume.restrict S) := by
    let F (p : X × (X →L[ℝ] E →L[ℝ] E)) := (weight R p.1)⁻¹ • p.2 p.1 (φ p.1)
    have hc : Continuous F :=
      (((weight_cont R).inv₀ (fun x => (weight_pos hR x).ne')).comp continuous_fst).smul
        ((continuous_snd.clm_apply continuous_fst).clm_apply (hφ.1.continuous.comp continuous_fst))
    exact memLp_comp_aux_E (connExt R A) F C hA_S hc hB
  have hB_ind : MemLp (S.indicator B) 2 volume :=
    (memLp_indicator_iff_restrict hS_comp.measurableSet.nullMeasurableSet).mpr hB_S
  have hB_Ω_ind : MemLp (S.indicator B) 2 (volume.restrict Ω) :=
    hB_ind.mono_measure Measure.restrict_le_self
  have hB_Ω : MemLp B 2 (volume.restrict Ω) := by
    refine hB_Ω_ind.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    by_cases hxb : x ∈ closedBall (0 : X) ((7 / 2 : ℝ) * R)
    · have hxS : x ∈ S := ⟨hxb, hx⟩
      rw [indicator_of_mem hxS]
    · have hgt : (7 / 2 : ℝ) * R ≤ ‖x‖ := by
        rw [mem_closedBall, dist_zero_right, not_le] at hxb; exact hxb.le
      have hxS : x ∉ S := fun h => hxb h.1
      rw [indicator_of_notMem hxS]
      simp [B, connExt_zero_outer hR A hgt]
  have heq : radial R (connExt R A) φ = radial R (0 : Field E) φ + B := by
    funext x; simp [radial, B, smul_add]
  rw [heq]
  exact ((radial_mem hR continuous_zero volume φ hφ).mono_measure Measure.restrict_le_self).add hB_Ω

private lemma pair_int_ext {μ : Measure X} {f g : X → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp _) (hg.toLp _)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

/-- Variant of `corrected` for the extended connection `connExt R A` requiring ONLY
`LocallySquareOn A (shell R)` and `GaussOn A U (shell R)`. -/
private lemma corrected_connExt {R : ℝ} (hR : 0 < R) {A : Field E} {U : Electric E}
    (ha : LocallySquareOn A (shell R)) (hg : GaussOn A U (shell R))
    (he : MemLp (weight R • error (canonicalCutoff R) U) 2 (volume.restrict (ball (0 : X) (2 * R))ᶜ))
    {d : Lp E 2 (volume.restrict (ball (0 : X) (2 * R))ᶜ)}
    (hd : Solves (ball (0 : X) (2 * R))ᶜ R (connExt R A) (error (canonicalCutoff R) U) d) :
    GaussOn (connExt R A)
      (canonicalCutoff R • U - lift R ((ball (0 : X) (2 * R))ᶜ.indicator d)) (out R) := by
  let Ω := (ball (0 : X) (2 * R))ᶜ
  let χ := canonicalCutoff R
  have hχ : ContDiff ℝ ∞ χ := canonicalCutoff_contDiff hR
  have hs : MeasurableSet Ω := measurableSet_ball.compl
  intro φ ht hp
  have ht' : Test (χ • φ) := ⟨hχ.smul ht.1, ht.2.smul_left⟩
  have hp_three : tsupport (χ • φ) ⊆ out R ∩ closedBall 0 (3 * R) := by
    refine subset_inter ((tsupport_smul_subset_right _ _).trans hp) ?_
    apply (tsupport_smul_subset_left _ _).trans
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun h => hx (canonicalCutoff_zero hR h.le)
  have hp' : tsupport (χ • φ) ⊆ shell R :=
    hp_three.trans (inter_subset_inter_right _ (closedBall_subset_ball (by linarith)))
  obtain ⟨h₁, h₂⟩ := hg _ ht' hp'
  have hpair_eq : pairing (connExt R A) U (χ • φ) = pairing A U (χ • φ) := by
    funext x
    by_cases hx : x ∈ out R ∩ closedBall 0 (3 * R)
    · simp only [pairing, connExt_eqOn_three hR A hx]
    · have hz : χ • φ =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun hm => hx (hp_three hm)
      simp [pairing, hz.fderiv_eq (𝕜 := ℝ), hz.eq_of_nhds]
  let a := fun x => ⟪error χ U x, φ x⟫
  let b := fun x => ⟪d x, radial R (connExt R A) φ x⟫
  have ha' : Integrable a (volume.restrict Ω) := by
    apply (pair_int_ext he (ht.scaled_mem hR _)).congr
    filter_upwards with x
    rw [Pi.smul_apply', scaled, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, mul_inv_cancel₀ (weight_pos hR x).ne', one_mul]
  have hb : Integrable b (volume.restrict Ω) :=
    pair_int_ext (Lp.memLp d) (radial_mem_connExt hR ha _ ht)
  have heq : pairing (connExt R A) (χ • U - lift R (Ω.indicator d)) φ =
      pairing A U (χ • φ) - Ω.indicator (a + b) := by
    funext x
    rw [Pi.sub_apply, ← hpair_eq, pairing_cut hχ ht]
    have hsub : pairing (connExt R A) (χ • U - lift R (Ω.indicator d)) φ x =
        pairing (connExt R A) (χ • U) φ x - pairing (connExt R A) (lift R (Ω.indicator d)) φ x := by
      simp only [pairing, Pi.sub_apply, inner_sub_left, Finset.sum_sub_distrib]
    rw [hsub, pairing_lift]
    by_cases hx : x ∈ Ω
    · simp [hx, a, b]; ring
    · have hx' : ‖x‖ < 2 * R := by simpa [Ω] using hx
      have hf : χ =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx')] with y hy
        exact canonicalCutoff_one hR hy.le
      simp [hx, error, hf.fderiv_eq (𝕜 := ℝ)]
  have hi' := (integrable_indicator_iff hs).mpr (ha'.add hb)
  rw [heq]
  refine ⟨h₁.sub hi', ?_⟩
  rw [integral_sub' h₁ hi', h₂, integral_indicator hs, integral_add' ha' hb]
  have hh : (∫ x in Ω, b x) = -(∫ x in Ω, a x) := hd φ ht
  rw [hh, add_neg_cancel, sub_zero]

/-- **Exterior Connection + Electric Pair Extension**:
There exists a universal constant `K > 0` such that for EVERY `R > 0`, EVERY connection `A`
defined/regular ONLY on the shell `R < |x| < 4R` (`LocallySquareOn A (shell R)` and
`SkewOn A (shell R)`), and EVERY `L²` electric field `U` satisfying `GaussOn A U (shell R)`,
the jointly extended pair `(Ã, V)` with `Ã = connExt R A` satisfies:
1. `Skew Ã` globally on `ℝ⁴`,
2. `LocallySquareOn Ã (out R)` on the entire exterior `|x| > R`,
3. `EqOn Ã A (out R ∩ ball 0 (2*R))` (in fact on `out R ∩ closedBall 0 (3*R)`),
4. `Ã x = 0` for all `‖x‖ ≥ (7/2) R`,
5. `hV : MemLp V 2 volume` with universal `L²` bound `‖hV.toLp _‖ ≤ K * ‖hU.toLp _‖`,
6. `EqOn V U (out R ∩ ball 0 (2*R))`,
7. `GaussOn Ã V (out R)` weakly on the entire exterior `|x| > R`! -/
theorem annular_pair_extension [CompleteSpace E] :
    ∃ K : ℝ, 0 < K ∧
      ∀ (R : ℝ), 0 < R →
      ∀ (A : Field E), LocallySquareOn A (shell R) → SkewOn A (shell R) →
      ∀ (U : Electric E) (hU : MemLp U 2 (volume.restrict (shell R))),
        GaussOn A U (shell R) →
        ∃ (A_ext : Field E) (V : Electric E) (hV : MemLp V 2 volume),
          Skew A_ext ∧
          LocallySquareOn A_ext (out R) ∧
          EqOn A_ext A (out R ∩ ball 0 (2 * R)) ∧
          (∀ x, (7 / 2 : ℝ) * R ≤ ‖x‖ → A_ext x = 0) ∧
          ‖hV.toLp _‖ ≤ K * ‖hU.toLp _‖ ∧
          EqOn V U (out R ∩ ball 0 (2 * R)) ∧
          GaussOn A_ext V (out R) := by
  obtain ⟨C, hC, H⟩ := canonicalCutoff_props
  refine ⟨1 + 16 * C, by positivity, fun R hR A ha hs U hU hg => ?_⟩
  obtain ⟨hχ, hχ_bd, hχ_one, hχ_zero, hχ_D⟩ := H R hR
  let A_ext := connExt R A
  have hA_skew : Skew A_ext := connExt_skew hs
  have hA_ls : LocallySquareOn A_ext (out R) := connExt_locallySquareOn hR ha
  have hA_rad := radial_mem_connExt hR ha
  have hme : MeasurableSet (shell R) := measurableSet_shell R
  let U_ext := (shell R).indicator U
  have hU_vol : MemLp U_ext 2 volume :=
    (memLp_indicator_iff_restrict hme.nullMeasurableSet).mpr hU
  obtain ⟨he, he_bd⟩ := error_estimate hR hχ hχ_zero hχ_D hU_vol
  let d := canonicalRadialOp hR hA_rad (he.toLp _)
  have hcan := (canonical_radial_solver (exterior_ball (2 * R)) hR hA_skew hA_rad).2
    (error (canonicalCutoff R) U_ext) he
  have hd_norm : ‖d‖ ≤ ‖he.toLp _‖ := hcan.2.1
  have hd_sol : Solves (ball (0 : X) (2 * R))ᶜ R A_ext (error (canonicalCutoff R) U_ext) d :=
    hcan.2.2.1
  obtain ⟨hl, hl_bd⟩ := lift_estimate hR d
  have hcut_bd (x) : ‖(canonicalCutoff R • U_ext) x‖ ≤ 1 * ‖U_ext x‖ := by
    rw [Pi.smul_apply', norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hχ_bd x) (norm_nonneg _)
  have hm : MemLp (canonicalCutoff R • U_ext) 2 volume :=
    hU_vol.of_le_mul (hχ.continuous.aestronglyMeasurable.smul hU_vol.aestronglyMeasurable)
      (Eventually.of_forall hcut_bd)
  let V := canonicalCutoff R • U_ext - lift R ((ball (0 : X) (2 * R))ᶜ.indicator d)
  have hV : MemLp V 2 volume := hm.sub hl
  refine ⟨A_ext, V, hV, hA_skew, hA_ls, connExt_eqOn hR A, fun x => connExt_zero_outer hR A, ?_, ?_, ?_⟩
  · have hnorm_eq : ‖hU_vol.toLp _‖ = ‖hU.toLp _‖ := by
      rw [Lp.norm_toLp _ hU_vol, eLpNorm_indicator_eq_eLpNorm_restrict hme.nullMeasurableSet,
          Lp.norm_toLp _ hU]
    rw [← hnorm_eq, MemLp.toLp_sub hm hl, add_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add (lp_bound hm hU_vol hcut_bd) (hl_bd.trans (hd_norm.trans he_bd)))
  · intro x hx
    have hn : x ∉ (ball (0 : X) (2 * R))ᶜ := not_not.mpr hx.2
    have hsh : x ∈ shell R := ⟨hx.1, ball_subset_ball (by linarith : 2 * R ≤ 4 * R) hx.2⟩
    funext i
    simp [V, U_ext, Pi.smul_apply', lift, hn, hsh, hχ_one x (by simpa using (mem_ball.mp hx.2).le)]
  · exact corrected_connExt hR ha hg.restrict he hd_sol

end PairExtension

end Wave3.Gauss
end
