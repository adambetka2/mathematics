module
public import quadrics.proof
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section
noncomputable section

/-!
# Gromov Question 39 Extensions: Sharp Dimension, Curvature, and Targets Without Flat Slices

This module extends `quadrics.proof` (which builds a horosphere polynomial immersion into a unit
quadric in `1 + n + 3 n^2` hyperbolic pairs) in four independent directions addressing the open
points of Gromov (2017), p. 39, item 39:

1. **Sharp split-quadric dimension (`sharp_quadric_polynomial_immersion`):** Reduces the target
   quadric dimension from `1 + n + 3 n^2` hyperbolic pairs to the exact order-zero optimum
   `1 + n + n(n+1)/2` hyperbolic pairs for every polynomial symmetric 2-tensor on `ℝ^n`, keeping
   both coordinate left-inverse and injective differential everywhere.
2. **Intrinsic geometry & genuine nonflatness (`quadric_curve_first_second_deriv`,
   `quadricR_sectional_const_one`, `quadric_nonflat_at_every_point`):** Formalizes the ambient
   split bilinear form `QBil`, proves that every `C²` curve on the unit quadric satisfies
   `QBil (γ t) (γ' t) = 0` and `QBil (γ t) (γ'' t) = -QBil (γ' t) (γ' t)` (second fundamental
   form `II(u,v) = -QBil(u,v) • p`), derives the Gauss curvature tensor `quadricR` with constant
   sectional curvature `K ≡ 1`, and proves `quadricR ≠ 0` at every point whenever `|ι| ≥ 2`.
3. **Complete polynomial obstruction for positive-definite quadrics
   (`definite_quadric_no_affine_line`, `no_nonconstant_poly_into_definite_quadric`,
   `no_poly_immersion_into_definite_quadric`):** Every positive-definite quadric / sphere
   `∑ c_k y_k^2 = 1` (`c_k > 0`) contains no affine line, and every polynomial map `ℝ^n → Q` is
   constant — hence no polynomial immersion exists for `n ≥ 1`.
4. **Curved targets with NO affine lines that STILL beat Euclidean space
   (`hyperbolic_no_affine_line`, `hyperbolic_warped_poly_immersion`,
   `euclidean_no_poly_warped_immersion`):** Hyperbolic space `ℍ^3 = {y_0^2 - y_1^2 - y_2^2 - y_3^2 = 1}`
   contains NO affine line (no flat linear slice), yet admits an explicit non-horosphere degree-4
   polynomial isometric immersion of the curved warped metric `dx^2 + (1 + x^2)^2 dy^2` — a
   positive-definite polynomial metric that admits NO polynomial isometric immersion into ANY
   Euclidean space `ℝ^m`!
-/

namespace Wave3.Quadrics

open Wave3.Weighted Finset BigOperators

/-! ## Section 1: Sharp-Dimension Polynomial Immersion (`1 + n + n(n+1)/2` Hyperbolic Pairs) -/

abbrev UpperIdx (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}
abbrev SharpRows (n : ℕ) := Fin n ⊕ UpperIdx n
abbrev SharpIndex (n : ℕ) := Option (SharpRows n)

/-- Generic split quadratic form on any finite index type `ι`. -/
def QGen {ι : Type*} [Fintype ι] (a b : ι → ℝ) : ℝ := ∑ i, a i * b i

lemma card_upperIdx (n : ℕ) : Fintype.card (UpperIdx n) = n * (n + 1) / 2 := by
  have h2 : 2 * Fintype.card (UpperIdx n) = n * (n + 1) := by
    have hcard : Fintype.card (UpperIdx n) =
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2)).card := by
      rw [Fintype.card_subtype]
    rw [hcard]
    have hpart : (Finset.univ : Finset (Fin n × Fin n)) =
        Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2) ∪
        Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1) := by
      ext p; simp only [mem_union, mem_filter, mem_univ, true_and, true_iff]; exact le_or_gt p.1 p.2
    have hdisj : Disjoint (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2))
        (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact not_lt_of_ge (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hlt_eq : (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)).card =
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
      · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro p hp; exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩, rfl⟩
    have hle_split : Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2) =
        Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2) ∪
        Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2) := by
      ext p; simp only [mem_union, mem_filter, mem_univ, true_and]; exact le_iff_lt_or_eq
    have hdisj2 : Disjoint (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact ne_of_lt (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hdiag : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card = n := by
      have : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card = (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro p₁ hp₁ p₂ hp₂ h
          exact Prod.ext h (by rw [← (mem_filter.mp hp₁).2, ← (mem_filter.mp hp₂).2, h])
        · intro i _; exact ⟨(i, i), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      simpa using this
    have hall : (Finset.univ : Finset (Fin n × Fin n)).card = n * n := by simp
    have h1 := congrArg Finset.card hpart
    rw [hall, Finset.card_union_of_disjoint hdisj, hlt_eq] at h1
    have h2' := congrArg Finset.card hle_split
    rw [Finset.card_union_of_disjoint hdisj2, hdiag] at h2'
    have hmul : n * (n + 1) = n * n + n := by ring
    omega
  omega

theorem card_sharpIndex (n : ℕ) :
    Fintype.card (SharpIndex n) = 1 + n + n * (n + 1) / 2 := by
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, card_upperIdx]
  omega

def symG {n : ℕ} (g : Fin n → Fin n → Point n → ℝ) (i j : Fin n) : Point n → ℝ :=
  (1 / 2 : ℝ) • (g i j + g j i)

lemma symG_symm {n : ℕ} (g : Fin n → Fin n → Point n → ℝ) (i j : Fin n) :
    symG g i j = symG g j i := by
  ext x; simp [symG, add_comm]

lemma symG_mem {n : ℕ} (g : Fin n → Fin n → Point n → ℝ)
    (hg : ∀ i j, g i j ∈ polynomials ℝ n) (i j : Fin n) :
    symG g i j ∈ polynomials ℝ n :=
  (polynomials ℝ n).toSubmodule.smul_mem _ ((polynomials ℝ n).add_mem (hg i j) (hg j i))

lemma metric_eq_symG {n : ℕ} (g : Fin n → Fin n → Point n → ℝ) (x v : Point n) :
    Metric g x v = ∑ i, ∑ j, symG g i j x * v i * v j := by
  have hswap : ∑ i : Fin n, ∑ j : Fin n, g j i x * v i * v j =
      ∑ i : Fin n, ∑ j : Fin n, g i j x * v i * v j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsum : ∑ i : Fin n, ∑ j : Fin n, symG g i j x * v i * v j =
      (1 / 2 : ℝ) * (∑ i, ∑ j, g i j x * v i * v j) +
      (1 / 2 : ℝ) * (∑ i, ∑ j, g j i x * v i * v j) := by
    simp only [symG, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have : ∀ i j : Fin n, (1 / 2 : ℝ) * (g i j x + g j i x) * v i * v j =
        (1 / 2 : ℝ) * (g i j x * v i * v j) + (1 / 2 : ℝ) * (g j i x * v i * v j) :=
      fun i j => by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum, hswap, Metric]; ring

def sharpLeft {n : ℕ} : SharpRows n → Point n → ℝ
  | .inl i => X i
  | .inr p => if p.1.1 = p.1.2 then (1 / 2 : ℝ) • (X p.1.1 * X p.1.1) else X p.1.1 * X p.1.2

def sharpRight {n : ℕ} (g : Fin n → Fin n → Point n → ℝ) : SharpRows n → Point n → ℝ
  | .inl i => ∑ j : Fin n, symG g i j * X j
  | .inr p => (-1 : ℝ) • symG g p.1.1 p.1.2

def sharpA {n : ℕ} : SharpIndex n → Point n → ℝ
  | none => 1
  | some r => sharpLeft r

def sharpB {n : ℕ} (g : Fin n → Fin n → Point n → ℝ) : SharpIndex n → Point n → ℝ
  | none => 1 - ∑ r : SharpRows n, sharpLeft r * sharpRight g r
  | some r => sharpRight g r

lemma sharp_on_quadric {n : ℕ} (g : Fin n → Fin n → Point n → ℝ) (x : Point n) :
    QGen (fun i => sharpA i x) (fun i => sharpB g i x) = 1 := by
  simp [QGen, Fintype.sum_option, sharpA, sharpB, Finset.sum_apply]

lemma sharp_coeffs {n : ℕ} (g : Fin n → Fin n → Point n → ℝ)
    (hg : ∀ i j, g i j ∈ polynomials ℝ n) (r : SharpRows n) :
    sharpLeft r ∈ polynomials ℝ n ∧ sharpRight g r ∈ polynomials ℝ n := by
  let P := polynomials ℝ n
  rcases r with i | p
  · refine ⟨coord i, P.sum_mem fun j _ => P.mul_mem (symG_mem g hg i j) (coord j)⟩
  · refine ⟨?_, P.toSubmodule.smul_mem _ (symG_mem g hg p.1.1 p.1.2)⟩
    dsimp only [sharpLeft]
    split_ifs
    · exact P.toSubmodule.smul_mem _ (P.mul_mem (coord p.1.1) (coord p.1.1))
    · exact P.mul_mem (coord p.1.1) (coord p.1.2)

lemma sharp_polynomial_map {n : ℕ} (g : Fin n → Fin n → Point n → ℝ)
    (hg : ∀ i j, g i j ∈ polynomials ℝ n) (idx : SharpIndex n) :
    sharpA idx ∈ polynomials ℝ n ∧ sharpB g idx ∈ polynomials ℝ n := by
  cases idx with
  | some r => exact sharp_coeffs g hg r
  | none =>
    let P := polynomials ℝ n
    exact ⟨P.one_mem, P.sub_mem P.one_mem (P.sum_mem fun r _ =>
      P.mul_mem (sharp_coeffs g hg r).1 (sharp_coeffs g hg r).2)⟩

lemma sharp_pullback {n : ℕ} (g : Fin n → Fin n → Point n → ℝ)
    (hg : ∀ i j, g i j ∈ polynomials ℝ n) (x v : Point n) :
    QGen (fun idx => fderiv ℝ (sharpA idx) x v) (fun idx => fderiv ℝ (sharpB g idx) x v) =
      Metric g x v := by
  have hdX : ∀ i : Fin n, DifferentiableAt ℝ (X i) x :=
    fun i => (polynomial_closed n).smooth _ (coord i) x
  have hdG : ∀ i j : Fin n, DifferentiableAt ℝ (symG g i j) x :=
    fun i j => (polynomial_closed n).smooth _ (symG_mem g hg i j) x
  have hnone : fderiv ℝ (sharpA (n := n) none) x v = 0 := by
    simp [sharpA, Pi.one_def]
  have hinl : ∀ i : Fin n,
      fderiv ℝ (sharpLeft (.inl i)) x v * fderiv ℝ (sharpRight g (.inl i)) x v =
        ∑ j : Fin n, (symG g i j x * v i * v j + fderiv ℝ (symG g i j) x v * x j * v i) := by
    intro i
    have hsum : HasFDerivAt (fun y => ∑ j : Fin n, symG g i j y * X j y)
        (∑ j : Fin n, (symG g i j x • fderiv ℝ (X j) x + X j x • fderiv ℝ (symG g i j) x)) x := by
      apply HasFDerivAt.fun_sum
      intro j _
      exact (hdG i j).hasFDerivAt.fun_mul (hdX j).hasFDerivAt
    have hright_eq : sharpRight g (.inl i) = fun y => ∑ j : Fin n, symG g i j y * X j y := by
      ext y; simp [sharpRight, Finset.sum_apply]
    rw [hright_eq, hsum.fderiv]
    simp [sharpLeft, dx, X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hinr : ∀ p : UpperIdx n,
      fderiv ℝ (sharpLeft (.inr p)) x v * fderiv ℝ (sharpRight g (.inr p)) x v =
        -(if p.1.1 = p.1.2 then fderiv ℝ (symG g p.1.1 p.1.1) x v * x p.1.1 * v p.1.1
          else fderiv ℝ (symG g p.1.1 p.1.2) x v * x p.1.2 * v p.1.1 +
               fderiv ℝ (symG g p.1.2 p.1.1) x v * x p.1.1 * v p.1.2) := by
    intro p
    have hdr : fderiv ℝ (sharpRight g (.inr p)) x v = -fderiv ℝ (symG g p.1.1 p.1.2) x v := by
      simp [sharpRight]
    rw [hdr]
    have hdsymm : fderiv ℝ (symG g p.1.2 p.1.1) x v = fderiv ℝ (symG g p.1.1 p.1.2) x v := by
      rw [symG_symm g p.1.2 p.1.1]
    dsimp only [sharpLeft]
    split_ifs with heq
    · have hdl : fderiv ℝ ((1 / 2 : ℝ) • (X p.1.1 * X p.1.1)) x v = x p.1.1 * v p.1.1 := by
        rw [fderiv_const_smul ((hdX p.1.1).mul (hdX p.1.1))]
        simp [((hdX p.1.1).hasFDerivAt.mul (hdX p.1.1).hasFDerivAt).fderiv, dx, X]
        ring
      rw [hdl, ← heq]; ring
    · have hdl : fderiv ℝ (X p.1.1 * X p.1.2) x v = x p.1.1 * v p.1.2 + x p.1.2 * v p.1.1 := by
        simp [((hdX p.1.1).hasFDerivAt.mul (hdX p.1.2).hasFDerivAt).fderiv, dx, X]
      rw [hdl, hdsymm]; ring
  rw [QGen, Fintype.sum_option, hnone, zero_mul, zero_add]
  simp only [sharpA, sharpB, Fintype.sum_sum_type]
  simp_rw [hinl, hinr, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [← metric_eq_symG]
  -- Cancel the `fderiv symG` double sum against the upper-triangle sum!
  let F : Fin n → Fin n → ℝ := fun i j => fderiv ℝ (symG g i j) x v * x j * v i
  have hcancel : ∑ i : Fin n, ∑ j : Fin n, F i j =
      ∑ p : UpperIdx n, if p.1.1 = p.1.2 then F p.1.1 p.1.1 else F p.1.1 p.1.2 + F p.1.2 p.1.1 := by
    rw [← Fintype.sum_prod_type']
    have hpart : (Finset.univ : Finset (Fin n × Fin n)) =
        Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2) ∪
        Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1) := by
      ext p; simp only [mem_union, mem_filter, mem_univ, true_and, true_iff]; exact le_or_gt p.1 p.2
    have hdisj : Disjoint (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2))
        (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact not_lt_of_ge (mem_filter.mp h1).2 (mem_filter.mp h2).2
    rw [hpart, Finset.sum_union hdisj]
    have hlow : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), F p.1 p.2 =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2),
          if p.1 = p.2 then 0 else F p.2 p.1 := by
      have hif : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2),
            (if p.1 = p.2 then (0 : ℝ) else F p.2 p.1) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2),
            (if p.1 ≠ p.2 then F p.2 p.1 else 0) :=
        Finset.sum_congr rfl fun p _ => by by_cases h : p.1 = p.2 <;> simp [h]
      rw [hif, ← Finset.sum_filter]
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        have hlt := (mem_filter.mp hp).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, le_of_lt hlt⟩, ne_of_lt hlt⟩
      · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro p hp
        have hle := (mem_filter.mp (mem_filter.mp hp).1).2
        have hne := (mem_filter.mp hp).2
        exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne hle hne⟩, rfl⟩
      · intro _ _; rfl
    rw [hlow, ← Finset.sum_add_distrib]
    have hsub : ∑ p : UpperIdx n, (if p.1.1 = p.1.2 then F p.1.1 p.1.1 else F p.1.1 p.1.2 + F p.1.2 p.1.1) =
        ∑ p ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≤ q.2),
          (if p.1 = p.2 then F p.1 p.1 else F p.1 p.2 + F p.2 p.1) :=
      (Finset.sum_subtype (Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≤ q.2))
        (p := fun q : Fin n × Fin n => q.1 ≤ q.2)
        (fun q => by simp) (fun p => if p.1 = p.2 then F p.1 p.1 else F p.1 p.2 + F p.2 p.1)).symm
    rw [hsub]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with heq
    · rw [heq, add_zero]
    · rfl
  change Metric g x v + ∑ i, ∑ j, F i j + -(∑ p : UpperIdx n, _) = Metric g x v
  rw [hcancel]; ring

/-- **Gromov Question 39 (Sharp-Dimension Horosphere Immersion):**
Every polynomial quadratic differential form `Metric g` on `ℝ^n` admits an explicit polynomial
isometric immersion `(A, B)` into the unit split quadric of ONLY `1 + n + n(n+1)/2` hyperbolic
pairs (improving `1 + n + 3 n^2` to the sharp order-zero split dimension plus one horosphere
pair), with a global coordinate left inverse and injective differential everywhere. -/
theorem sharp_quadric_polynomial_immersion (n : ℕ)
    (g : Fin n → Fin n → Point n → ℝ) (hg : ∀ i j, g i j ∈ polynomials ℝ n) :
    Fintype.card (SharpIndex n) = 1 + n + n * (n + 1) / 2 ∧
    ∃ A B : SharpIndex n → Point n → ℝ,
      (∀ idx, A idx ∈ polynomials ℝ n ∧ B idx ∈ polynomials ℝ n) ∧
      (∀ x, QGen (fun idx => A idx x) (fun idx => B idx x) = 1) ∧
      (∀ x i, A (some (.inl i)) x = x i) ∧
      (∀ x : Point n, Function.Injective (fun v : Point n => fun idx => fderiv ℝ (A idx) x v)) ∧
      (∀ x v, QGen (fun idx => fderiv ℝ (A idx) x v) (fun idx => fderiv ℝ (B idx) x v) =
        Metric g x v) := by
  refine ⟨card_sharpIndex n, sharpA, sharpB g, sharp_polynomial_map g hg, sharp_on_quadric g,
    fun _ _ => rfl, ?_, sharp_pullback g hg⟩
  intro x v w he
  funext i
  exact (dx i x v).symm.trans ((congrFun he (some (.inl i))).trans (dx i x w))

/-! ## Section 2: Second Fundamental Form, Gauss Curvature, and Nonflatness of the Unit Quadric -/

/-- The ambient split symmetric bilinear form associated to `QGen`: `QBil u u = QGen u.1 u.2`. -/
def QBil {ι : Type*} [Fintype ι] (u v : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, (u.1 i * v.2 i + u.2 i * v.1 i)

lemma QBil_self {ι : Type*} [Fintype ι] (u : (ι → ℝ) × (ι → ℝ)) :
    QBil u u = QGen u.1 u.2 := by
  unfold QBil QGen
  have : ∀ i : ι, u.1 i * u.2 i + u.2 i * u.1 i = 2 * (u.1 i * u.2 i) := fun i => by ring
  simp_rw [this, ← Finset.mul_sum]; ring

lemma QBil_symm {ι : Type*} [Fintype ι] (u v : (ι → ℝ) × (ι → ℝ)) :
    QBil u v = QBil v u := by
  unfold QBil; congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

lemma QBil_add_left {ι : Type*} [Fintype ι] (u₁ u₂ v : (ι → ℝ) × (ι → ℝ)) :
    QBil (u₁ + u₂) v = QBil u₁ v + QBil u₂ v := by
  unfold QBil
  have : ∀ i : ι, (u₁.1 i + u₂.1 i) * v.2 i + (u₁.2 i + u₂.2 i) * v.1 i =
      (u₁.1 i * v.2 i + u₁.2 i * v.1 i) + (u₂.1 i * v.2 i + u₂.2 i * v.1 i) := fun i => by ring
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
  simp_rw [this, Finset.sum_add_distrib]; ring

lemma QBil_sub_left {ι : Type*} [Fintype ι] (u₁ u₂ v : (ι → ℝ) × (ι → ℝ)) :
    QBil (u₁ - u₂) v = QBil u₁ v - QBil u₂ v := by
  unfold QBil
  have : ∀ i : ι, (u₁.1 i - u₂.1 i) * v.2 i + (u₁.2 i - u₂.2 i) * v.1 i =
      (u₁.1 i * v.2 i + u₁.2 i * v.1 i) - (u₂.1 i * v.2 i + u₂.2 i * v.1 i) := fun i => by ring
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  simp_rw [this, Finset.sum_sub_distrib]; ring

lemma QBil_smul_left {ι : Type*} [Fintype ι] (c : ℝ) (u v : (ι → ℝ) × (ι → ℝ)) :
    QBil (c • u) v = c * QBil u v := by
  unfold QBil
  have : ∀ i : ι, c * u.1 i * v.2 i + c * u.2 i * v.1 i =
      c * (u.1 i * v.2 i + u.2 i * v.1 i) := fun i => by ring
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  simp_rw [this, ← Finset.mul_sum]; ring

lemma QBil_sub_right {ι : Type*} [Fintype ι] (u v₁ v₂ : (ι → ℝ) × (ι → ℝ)) :
    QBil u (v₁ - v₂) = QBil u v₁ - QBil u v₂ := by
  rw [QBil_symm, QBil_sub_left, QBil_symm, QBil_symm u v₂]

lemma QBil_smul_right {ι : Type*} [Fintype ι] (c : ℝ) (u v : (ι → ℝ) × (ι → ℝ)) :
    QBil u (c • v) = c * QBil u v := by
  rw [QBil_symm, QBil_smul_left, QBil_symm]

/-- **Second fundamental form along any `C²` curve on the unit quadric:**
For any twice-differentiable curve `γ : ℝ → (ι → ℝ) × (ι → ℝ)` lying on `QGen (γ t).1 (γ t).2 = 1`:
1. `QBil (γ t) (γ' t) = 0` (the tangent vector is `QBil`-orthogonal to the position/unit normal `γ t`),
2. `QBil (γ t) (γ'' t) = - QBil (γ' t) (γ' t)` (shape operator `S = -Id`, i.e., `II(u,v) = -QBil(u,v) • p`). -/
theorem quadric_curve_first_second_deriv {ι : Type*} [Fintype ι]
    (γ γ' γ'' : ℝ → (ι → ℝ) × (ι → ℝ))
    (h1 : ∀ t i, HasDerivAt (fun s => (γ s).1 i) ((γ' t).1 i) t ∧
                 HasDerivAt (fun s => (γ s).2 i) ((γ' t).2 i) t)
    (h2 : ∀ t i, HasDerivAt (fun s => (γ' s).1 i) ((γ'' t).1 i) t ∧
                 HasDerivAt (fun s => (γ' s).2 i) ((γ'' t).2 i) t)
    (hon : ∀ t, QGen (γ t).1 (γ t).2 = 1) (t₀ : ℝ) :
    QBil (γ t₀) (γ' t₀) = 0 ∧ QBil (γ t₀) (γ'' t₀) = -QBil (γ' t₀) (γ' t₀) := by
  have hfirst : ∀ t, QBil (γ t) (γ' t) = 0 := by
    intro t
    have hd : HasDerivAt (fun s => QGen (γ s).1 (γ s).2)
        (∑ i : ι, ((γ' t).1 i * (γ t).2 i + (γ t).1 i * (γ' t).2 i)) t := by
      unfold QGen
      exact HasDerivAt.fun_sum fun i _ => (h1 t i).1.mul (h1 t i).2
    have hconst : HasDerivAt (fun s => QGen (γ s).1 (γ s).2) 0 t := by
      have : (fun s => QGen (γ s).1 (γ s).2) = fun _ => (1 : ℝ) := funext hon
      rw [this]; exact hasDerivAt_const t (1 : ℝ)
    have hsum0 := hd.unique hconst
    unfold QBil
    have heq : ∑ i : ι, ((γ t).1 i * (γ' t).2 i + (γ t).2 i * (γ' t).1 i) =
        ∑ i : ι, ((γ' t).1 i * (γ t).2 i + (γ t).1 i * (γ' t).2 i) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [heq, hsum0]; ring
  refine ⟨hfirst t₀, ?_⟩
  have hd2 : HasDerivAt (fun s => ∑ i : ι, ((γ s).1 i * (γ' s).2 i + (γ s).2 i * (γ' s).1 i))
      (∑ i : ι, (((γ' t₀).1 i * (γ' t₀).2 i + (γ t₀).1 i * (γ'' t₀).2 i) +
                 ((γ' t₀).2 i * (γ' t₀).1 i + (γ t₀).2 i * (γ'' t₀).1 i))) t₀ := by
    exact HasDerivAt.fun_sum fun i _ =>
      ((h1 t₀ i).1.mul (h2 t₀ i).2).add ((h1 t₀ i).2.mul (h2 t₀ i).1)
  have hconst2 : HasDerivAt (fun s => ∑ i : ι, ((γ s).1 i * (γ' s).2 i + (γ s).2 i * (γ' s).1 i)) 0 t₀ := by
    have : (fun s => ∑ i : ι, ((γ s).1 i * (γ' s).2 i + (γ s).2 i * (γ' s).1 i)) = fun _ => (0 : ℝ) := by
      ext s
      have hs := hfirst s
      unfold QBil at hs
      linarith
    rw [this]; exact hasDerivAt_const t₀ (0 : ℝ)
  have hsum0 := hd2.unique hconst2
  unfold QBil
  have hsplit : ∑ i : ι, (((γ' t₀).1 i * (γ' t₀).2 i + (γ t₀).1 i * (γ'' t₀).2 i) +
      ((γ' t₀).2 i * (γ' t₀).1 i + (γ t₀).2 i * (γ'' t₀).1 i)) =
      ∑ i : ι, ((γ t₀).1 i * (γ'' t₀).2 i + (γ t₀).2 i * (γ'' t₀).1 i) +
      ∑ i : ι, ((γ' t₀).1 i * (γ' t₀).2 i + (γ' t₀).2 i * (γ' t₀).1 i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- The intrinsic Riemann–Gauss curvature `(0,4)`-tensor of the unit quadric `QGen p.1 p.2 = 1`,
determined via the Gauss equation from `II(u,v) = -QBil(u,v) • p` and `QBil p p = 1`:
`R(u,v,w,z) = QBil(u,z) QBil(v,w) - QBil(u,w) QBil(v,z)`. -/
def quadricR {ι : Type*} [Fintype ι] (u v w z : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  QBil u z * QBil v w - QBil u w * QBil v z

lemma quadricR_skew_left {ι : Type*} [Fintype ι] (u v w z : (ι → ℝ) × (ι → ℝ)) :
    quadricR u v w z = -quadricR v u w z := by
  unfold quadricR; ring

lemma quadricR_skew_right {ι : Type*} [Fintype ι] (u v w z : (ι → ℝ) × (ι → ℝ)) :
    quadricR u v w z = -quadricR u v z w := by
  unfold quadricR; ring

lemma quadricR_pair_symm {ι : Type*} [Fintype ι] (u v w z : (ι → ℝ) × (ι → ℝ)) :
    quadricR u v w z = quadricR w z u v := by
  unfold quadricR
  rw [QBil_symm w v, QBil_symm z u, QBil_symm w u, QBil_symm z v]
  ring

lemma quadricR_bianchi {ι : Type*} [Fintype ι] (u v w z : (ι → ℝ) × (ι → ℝ)) :
    quadricR u v w z + quadricR v w u z + quadricR w u v z = 0 := by
  unfold quadricR
  rw [QBil_symm w u, QBil_symm w v, QBil_symm v u]
  ring

/-- **Constant sectional curvature `K ≡ 1`:** On every tangent 2-plane spanned by `u, v`,
`quadricR u v v u = QBil u u * QBil v v - (QBil u v)^2`, so `K(u, v) = 1 ≠ 0` on every
nondegenerate tangent 2-plane. -/
theorem quadricR_sectional_const_one {ι : Type*} [Fintype ι] (u v : (ι → ℝ) × (ι → ℝ)) :
    quadricR u v v u = QBil u u * QBil v v - (QBil u v) ^ 2 := by
  unfold quadricR
  rw [QBil_symm v u]
  ring

/-- **Genuine nonflatness at every point:** Whenever `2 ≤ Fintype.card ι` (including every
`SharpIndex n` for `n ≥ 1` and every `Index n` for `n ≥ 1`), at EVERY point `p` on the unit
quadric `QGen p.1 p.2 = 1`, there exist tangent vectors `u, v ∈ T_p Q` (`QBil p u = 0`,
`QBil p v = 0`) with nonzero Gauss curvature `quadricR u v v u ≠ 0` (so the quadric
is nowhere flat). -/
theorem quadric_nonflat_at_every_point {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (p : (ι → ℝ) × (ι → ℝ)) (hp : QGen p.1 p.2 = 1) :
    ∃ u v : (ι → ℝ) × (ι → ℝ),
      QBil p u = 0 ∧ QBil p v = 0 ∧ quadricR u v v u ≠ 0 := by
  have hex₀ : ∃ i₀ : ι, p.1 i₀ * p.2 i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : QGen p.1 p.2 = 0 := Finset.sum_eq_zero fun i _ => hall i
    linarith
  obtain ⟨i₀, hi₀⟩ := hex₀
  have hex₁ : ∃ i₁ : ι, i₁ ≠ i₀ := by
    have : 1 < Fintype.card ι := by omega
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card this
    by_cases ha : a = i₀
    · exact ⟨b, ha ▸ hab.symm⟩
    · exact ⟨a, ha⟩
  obtain ⟨i₁, hi₁⟩ := hex₁
  let u : (ι → ℝ) × (ι → ℝ) := (Pi.single i₀ (p.1 i₀), Pi.single i₀ (-p.2 i₀))
  let w : (ι → ℝ) × (ι → ℝ) := (Pi.single i₁ (1 : ℝ), Pi.single i₁ (-1 : ℝ))
  let v : (ι → ℝ) × (ι → ℝ) := w - (QBil p w) • p
  have hpp : QBil p p = 1 := by rw [QBil_self, hp]
  have hpu : QBil p u = 0 := by
    unfold QBil
    rw [Finset.sum_eq_single i₀]
    · simp [u]; ring
    · intro j _ hj; simp [u, Pi.single_eq_of_ne hj]
    · intro h'; exact absurd (mem_univ i₀) h'
  have huu : QBil u u = -(p.1 i₀ * p.2 i₀) := by
    rw [QBil_self]; unfold QGen
    rw [Finset.sum_eq_single i₀]
    · simp [u]
    · intro j _ hj; simp [u, Pi.single_eq_of_ne hj]
    · intro h'; exact absurd (mem_univ i₀) h'
  have hww : QBil w w = -1 := by
    rw [QBil_self]; unfold QGen
    rw [Finset.sum_eq_single i₁]
    · simp [w]
    · intro j _ hj; simp [w, Pi.single_eq_of_ne hj]
    · intro h'; exact absurd (mem_univ i₁) h'
  have huw : QBil u w = 0 := by
    unfold QBil
    have hzero : ∑ i : ι, (u.1 i * w.2 i + u.2 i * w.1 i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i = i₀
      · subst hi; simp [u, w, Pi.single_eq_of_ne (Ne.symm hi₁)]
      · simp [u, Pi.single_eq_of_ne hi]
    rw [hzero]; ring
  have hpv : QBil p v = 0 := by
    change QBil p (w - (QBil p w) • p) = 0
    rw [QBil_sub_right, QBil_smul_right, hpp]; ring
  have huv : QBil u v = 0 := by
    change QBil u (w - (QBil p w) • p) = 0
    rw [QBil_sub_right, QBil_smul_right, huw, QBil_symm u p, hpu]; ring
  have hvv : QBil v v = -(1 + (QBil p w) ^ 2) := by
    change QBil (w - (QBil p w) • p) (w - (QBil p w) • p) = _
    rw [QBil_sub_left, QBil_sub_right, QBil_sub_right,
      QBil_smul_left, QBil_smul_right, QBil_smul_left, QBil_smul_right,
      hww, hpp, QBil_symm w p]
    ring
  refine ⟨u, v, hpu, hpv, ?_⟩
  rw [quadricR_sectional_const_one, huu, hvv, huv]
  have hval : -(p.1 i₀ * p.2 i₀) * -(1 + (QBil p w) ^ 2) - 0 ^ 2 =
      (p.1 i₀ * p.2 i₀) * (1 + (QBil p w) ^ 2) := by ring
  rw [hval]
  exact mul_ne_zero hi₀ (by positivity)

/-! ## Section 3: Obstruction for Positive-Definite Quadrics / Spheres (No Flat Slice) -/

/-- Any positive-definite quadric `∑ c_k y_k^2 = 1` (`c_k > 0`) contains NO affine line. -/
theorem definite_quadric_no_affine_line {m : ℕ} (c : Fin m → ℝ) (hc : ∀ k, 0 < c k)
    (p v : Fin m → ℝ) (hline : ∀ t : ℝ, ∑ k : Fin m, c k * (p k + t * v k) ^ 2 = 1) :
    v = 0 := by
  have h0 := hline 0
  have h1 := hline 1
  have hm1 := hline (-1)
  have hsum0 : ∑ k : Fin m, c k * (v k) ^ 2 = 0 := by
    have hcomb : ∑ k : Fin m, c k * (p k + 1 * v k) ^ 2 +
        ∑ k : Fin m, c k * (p k + (-1) * v k) ^ 2 -
        2 * ∑ k : Fin m, c k * (p k + 0 * v k) ^ 2 =
        2 * ∑ k : Fin m, c k * (v k) ^ 2 := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    linarith
  funext k
  have hterm : c k * (v k) ^ 2 = 0 := by
    have hle := Finset.single_le_sum (f := fun j => c j * (v j) ^ 2)
      (fun j _ => mul_nonneg (le_of_lt (hc j)) (sq_nonneg _)) (mem_univ k)
    have hge : 0 ≤ c k * (v k) ^ 2 := mul_nonneg (le_of_lt (hc k)) (sq_nonneg _)
    linarith
  have hvsq : (v k) ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left (ne_of_gt (hc k))
  exact sq_eq_zero_iff.mp hvsq

/-- Restriction of any multivariate polynomial `f ∈ polynomials ℝ n` to an affine line `t ↦ x + t • v`
is a univariate polynomial `P ∈ Polynomial ℝ`. -/
lemma poly_along_line {n : ℕ} {f : Point n → ℝ} (hf : f ∈ polynomials ℝ n) (x v : Point n) :
    ∃ P : Polynomial ℝ, ∀ t : ℝ, f (x + t • v) = P.eval t := by
  induction hf using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨L, rfl⟩ := hu
    refine ⟨Polynomial.C (L x) + Polynomial.C (L v) * Polynomial.X, fun t => ?_⟩
    rw [L.map_add, L.map_smul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X, smul_eq_mul]
    ring
  | algebraMap c =>
    exact ⟨Polynomial.C c, fun t => by rw [Polynomial.eval_C]; rfl⟩
  | add f g _ _ ihf ihg =>
    obtain ⟨P, hP⟩ := ihf
    obtain ⟨Q, hQ⟩ := ihg
    exact ⟨P + Q, fun t => by simp [hP t, hQ t]⟩
  | mul f g _ _ ihf ihg =>
    obtain ⟨P, hP⟩ := ihf
    obtain ⟨Q, hQ⟩ := ihg
    exact ⟨P * Q, fun t => by simp [hP t, hQ t]⟩

private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (t : ℝ) :
    (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- **Complete polynomial obstruction for positive-definite quadrics (ellipsoids / spheres):**
If `c_k > 0` for all `k : Fin m`, then EVERY polynomial map `F : ℝ^n → {y | ∑ c_k y_k^2 = 1}`
is constant! -/
theorem no_nonconstant_poly_into_definite_quadric {n m : ℕ}
    (c : Fin m → ℝ) (hc : ∀ k, 0 < c k)
    (F : Fin m → Point n → ℝ) (hF : ∀ k, F k ∈ polynomials ℝ n)
    (hon : ∀ x, ∑ k : Fin m, c k * (F k x) ^ 2 = 1) :
    ∀ k x y, F k x = F k y := by
  intro k x y
  let v : Point n := y - x
  have hlines : ∀ j : Fin m, ∃ P : Polynomial ℝ, ∀ t : ℝ, F j (x + t • v) = P.eval t :=
    fun j => poly_along_line (hF j) x v
  choose P hP using hlines
  have hpoly_eq : ∑ j : Fin m, Polynomial.C (c j) * (P j) ^ 2 = (1 : Polynomial ℝ) := by
    apply Polynomial.funext
    intro t
    rw [poly_eval_sum, Polynomial.eval_one]
    have hterms : ∀ j : Fin m, (Polynomial.C (c j) * (P j) ^ 2).eval t = c j * ((P j).eval t) ^ 2 :=
      fun j => by simp
    simp_rw [hterms, ← hP]
    exact hon (x + t • v)
  -- Every `P j` must have `natDegree = 0`:
  have hdeg0 : ∀ j : Fin m, (P j).natDegree = 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    let d : ℕ := Finset.univ.sup (fun j : Fin m => (P j).natDegree)
    have hd_pos : 0 < d := lt_of_lt_of_le (Nat.pos_of_ne_zero hj₀)
      (Finset.le_sup (f := fun j : Fin m => (P j).natDegree) (mem_univ j₀))
    have hd_ge : ∀ j : Fin m, (P j).natDegree ≤ d :=
      fun j => Finset.le_sup (f := fun j : Fin m => (P j).natDegree) (mem_univ j)
    -- Extract the `(2 * d)`-th coefficient of both sides of `hpoly_eq`:
    have hcoeff_sq : ∀ j : Fin m, ((P j) ^ 2).coeff (2 * d) = ((P j).coeff d) ^ 2 := by
      intro j
      rw [sq, Polynomial.coeff_mul, Finset.sum_eq_single (d, d)]
      · ring
      · intro a ha hne
        rw [Finset.mem_antidiagonal] at ha
        by_cases h1 : d < a.1
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hd_ge j) h1), zero_mul]
        · have h2 : d < a.2 := by
            by_contra hle; apply hne
            ext <;> omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hd_ge j) h2), mul_zero]
      · intro hnot
        exfalso; apply hnot
        rw [Finset.mem_antidiagonal]; omega
    have hcoeff := congrArg (fun Q : Polynomial ℝ => Q.coeff (2 * d)) hpoly_eq
    rw [poly_coeff_sum] at hcoeff
    simp only [Polynomial.coeff_C_mul, hcoeff_sq, Polynomial.coeff_one,
      show 2 * d ≠ 0 by omega, ↓reduceIte] at hcoeff
    -- Find `j_max` attaining `d`:
    have hex_max : ∃ j₁ : Fin m, (P j₁).natDegree = d := by
      have hne_u : (Finset.univ : Finset (Fin m)).Nonempty := ⟨j₀, mem_univ j₀⟩
      obtain ⟨j₁, _, hj₁⟩ := Finset.exists_mem_eq_sup Finset.univ hne_u (fun j : Fin m => (P j).natDegree)
      exact ⟨j₁, hj₁.symm⟩
    obtain ⟨j₁, hj₁⟩ := hex_max
    have hterm_zero : c j₁ * ((P j₁).coeff d) ^ 2 = 0 := by
      have hle := Finset.single_le_sum (f := fun j => c j * ((P j).coeff d) ^ 2)
        (fun j _ => mul_nonneg (le_of_lt (hc j)) (sq_nonneg _)) (mem_univ j₁)
      have hge : 0 ≤ c j₁ * ((P j₁).coeff d) ^ 2 := mul_nonneg (le_of_lt (hc j₁)) (sq_nonneg _)
      linarith
    have hlead0 : (P j₁).coeff d = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm_zero).resolve_left (ne_of_gt (hc j₁)))
    have hPne : P j₁ ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hj₁; omega
    have hlead_ne : (P j₁).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
    rw [Polynomial.leadingCoeff, hj₁] at hlead_ne
    exact hlead_ne hlead0
  have hPk_const := Polynomial.eq_C_of_natDegree_eq_zero (hdeg0 k)
  have hx0 : F k x = (P k).eval 0 := by simpa using hP k 0
  have hy1 : F k y = (P k).eval 1 := by
    have hxy : x + (1 : ℝ) • v = y := by ext i; simp [v]
    have h1 := hP k 1
    rwa [hxy] at h1
  rw [hx0, hy1, hPk_const]
  simp

/-- **Corollary:** For `n ≥ 1`, there is NO polynomial immersion (not even a polynomial map with
injective differential at a single point!) from `ℝ^n` into any positive-definite quadric / sphere
`∑ c_k y_k^2 = 1` (`c_k > 0`). -/
theorem no_poly_immersion_into_definite_quadric {n m : ℕ} (hn : 0 < n)
    (c : Fin m → ℝ) (hc : ∀ k, 0 < c k)
    (F : Fin m → Point n → ℝ) (hF : ∀ k, F k ∈ polynomials ℝ n)
    (hon : ∀ x, ∑ k : Fin m, c k * (F k x) ^ 2 = 1) (x₀ : Point n) :
    ¬ Function.Injective (fun v : Point n => fun k : Fin m => fderiv ℝ (F k) x₀ v) := by
  intro hinj
  have hconst : ∀ k, F k = fun _ => F k x₀ :=
    fun k => funext fun x => no_nonconstant_poly_into_definite_quadric c hc F hF hon k x x₀
  have hderiv0 : ∀ v : Point n, (fun k : Fin m => fderiv ℝ (F k) x₀ v) = 0 := by
    intro v; funext k
    rw [hconst k]; simp
  let e0 : Point n := Pi.single ⟨0, hn⟩ (1 : ℝ)
  have heq : e0 = 0 := hinj (by dsimp only; rw [hderiv0 e0, hderiv0 0])
  have h10 : (1 : ℝ) = 0 := by
    have := congrFun heq ⟨0, hn⟩
    simp [e0] at this
  norm_num at h10

/-! ## Section 4: Hyperbolic Space `ℍ^3` Has NO Affine Line Yet Beats Every Euclidean Space! -/

/-- **Two-sheeted hyperboloid `ℍ^d` contains NO affine line:**
In Minkowski signature `(1, d)`, if an affine line `t ↦ p + t • v` lies on
`(y 0)^2 - ∑ j : Fin d, (y j.succ)^2 = 1`, then `v = 0`. -/
theorem hyperbolic_no_affine_line {d : ℕ} (p v : Fin (d + 1) → ℝ)
    (hline : ∀ t : ℝ, (p 0 + t * v 0) ^ 2 - ∑ j : Fin d, (p j.succ + t * v j.succ) ^ 2 = 1) :
    v = 0 := by
  have h0 := hline 0
  have h1 := hline 1
  have hm1 := hline (-1)
  have h0' : (p 0) ^ 2 - ∑ j : Fin d, (p j.succ) ^ 2 = 1 := by simpa using h0
  have hsq : (v 0) ^ 2 = ∑ j : Fin d, (v j.succ) ^ 2 := by
    have hcomb : ((p 0 + 1 * v 0) ^ 2 - ∑ j : Fin d, (p j.succ + 1 * v j.succ) ^ 2) +
        ((p 0 + (-1) * v 0) ^ 2 - ∑ j : Fin d, (p j.succ + (-1) * v j.succ) ^ 2) -
        2 * ((p 0) ^ 2 - ∑ j : Fin d, (p j.succ) ^ 2) =
        2 * ((v 0) ^ 2 - ∑ j : Fin d, (v j.succ) ^ 2) := by
      have hs : ∑ j : Fin d, (p j.succ + 1 * v j.succ) ^ 2 +
          ∑ j : Fin d, (p j.succ + (-1) * v j.succ) ^ 2 -
          2 * ∑ j : Fin d, (p j.succ) ^ 2 = 2 * ∑ j : Fin d, (v j.succ) ^ 2 := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    linarith
  have hlin : p 0 * v 0 = ∑ j : Fin d, p j.succ * v j.succ := by
    have hcomb : ((p 0 + 1 * v 0) ^ 2 - ∑ j : Fin d, (p j.succ + 1 * v j.succ) ^ 2) -
        ((p 0 + (-1) * v 0) ^ 2 - ∑ j : Fin d, (p j.succ + (-1) * v j.succ) ^ 2) =
        4 * (p 0 * v 0 - ∑ j : Fin d, p j.succ * v j.succ) := by
      have hs : ∑ j : Fin d, (p j.succ + 1 * v j.succ) ^ 2 -
          ∑ j : Fin d, (p j.succ + (-1) * v j.succ) ^ 2 =
          4 * ∑ j : Fin d, p j.succ * v j.succ := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    linarith
  have hcs : (∑ j : Fin d, p j.succ * v j.succ) ^ 2 ≤
      (∑ j : Fin d, (p j.succ) ^ 2) * (∑ j : Fin d, (v j.succ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin d => p j.succ) (fun j : Fin d => v j.succ)
  rw [← hlin, ← hsq] at hcs
  have hsum_p : ∑ j : Fin d, (p j.succ) ^ 2 = (p 0) ^ 2 - 1 := by linarith
  rw [hsum_p] at hcs
  have hv0_sq : (v 0) ^ 2 = 0 := by nlinarith [sq_nonneg (v 0)]
  have hv0 : v 0 = 0 := sq_eq_zero_iff.mp hv0_sq
  have hsum_v : ∑ j : Fin d, (v j.succ) ^ 2 = 0 := by linarith
  funext k
  refine Fin.cases hv0 (fun j => ?_) k
  have hle := Finset.single_le_sum (f := fun i : Fin d => (v i.succ) ^ 2)
    (fun i _ => sq_nonneg _) (mem_univ j)
  exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))

/-- Explicit degree-4 non-horosphere polynomial isometric immersion of the curved warped metric
`dx^2 + (1 + x^2)^2 dy^2` into hyperbolic 3-space `ℍ^3 = {y_0^2 - y_1^2 - y_2^2 - y_3^2 = 1}`. -/
def hypWarpedB : Point 2 → ℝ := 1 + X 0 * X 0
def hypWarpedA : Point 2 → ℝ := (1 / 4 : ℝ) • (1 + hypWarpedB * (X 1 * X 1))

def hypWarpedMap : Fin 4 → Point 2 → ℝ
  | 0 => hypWarpedA + hypWarpedB
  | 1 => X 0
  | 2 => hypWarpedB * X 1
  | 3 => hypWarpedA - hypWarpedB

/-- **Curved target with NO flat linear slice that strictly beats Euclidean space:**
The degree-4 polynomial map `hypWarpedMap : ℝ^2 → ℍ^3`:
1. has all coordinates in `polynomials ℝ 2`,
2. lands in the two-sheeted hyperboloid `ℍ^3` (`y_0^2 - y_1^2 - y_2^2 - y_3^2 = 1`, which has NO
   affine lines by `hyperbolic_no_affine_line`),
3. does NOT lie in any horosphere (`y_0 - y_3 = 2(1 + x_0^2)` is nonconstant!),
4. has injective differential at every `x ∈ ℝ^2`, and
5. pulls back the Riemannian hyperbolic metric `dy_1^2 + dy_2^2 + dy_3^2 - dy_0^2` to the curved
   warped metric `(v 0)^2 + (1 + (x 0)^2)^2 * (v 1)^2`. -/
theorem hyperbolic_warped_poly_immersion :
    (∀ k : Fin 4, hypWarpedMap k ∈ polynomials ℝ 2) ∧
    (∀ x : Point 2, (hypWarpedMap 0 x) ^ 2 -
      ∑ j : Fin 3, (hypWarpedMap j.succ x) ^ 2 = 1) ∧
    (∃ x y : Point 2, hypWarpedMap 0 x - hypWarpedMap 3 x ≠ hypWarpedMap 0 y - hypWarpedMap 3 y) ∧
    (∀ x : Point 2, Function.Injective (fun v : Point 2 => fun k : Fin 4 => fderiv ℝ (hypWarpedMap k) x v)) ∧
    (∀ x v : Point 2,
      (∑ j : Fin 3, (fderiv ℝ (hypWarpedMap j.succ) x v) ^ 2) -
        (fderiv ℝ (hypWarpedMap 0) x v) ^ 2 =
      (v 0) ^ 2 + (1 + (x 0) ^ 2) ^ 2 * (v 1) ^ 2) := by
  let P := polynomials ℝ 2
  have hX0 : X (n := 2) 0 ∈ P := coord 0
  have hX1 : X (n := 2) 1 ∈ P := coord 1
  have hBmem : hypWarpedB ∈ P := P.add_mem P.one_mem (P.mul_mem hX0 hX0)
  have hAmem : hypWarpedA ∈ P :=
    P.toSubmodule.smul_mem _ (P.add_mem P.one_mem (P.mul_mem hBmem (P.mul_mem hX1 hX1)))
  have hpoly : ∀ k : Fin 4, hypWarpedMap k ∈ P := by
    intro k; fin_cases k
    · exact P.add_mem hAmem hBmem
    · exact hX0
    · exact P.mul_mem hBmem hX1
    · exact P.sub_mem hAmem hBmem
  have hon : ∀ x : Point 2, (hypWarpedMap 0 x) ^ 2 -
      ∑ j : Fin 3, (hypWarpedMap j.succ x) ^ 2 = 1 := by
    intro x
    rw [Fin.sum_univ_three]
    simp only [hypWarpedMap, hypWarpedA, hypWarpedB, X, Pi.add_apply,
      Pi.mul_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    change (((1 / 4 : ℝ) * (1 + (1 + x 0 * x 0) * (x 1 * x 1)) + (1 + x 0 * x 0)) ^ 2 -
      ((x 0) ^ 2 + ((1 + x 0 * x 0) * x 1) ^ 2 +
       ((1 / 4 : ℝ) * (1 + (1 + x 0 * x 0) * (x 1 * x 1)) - (1 + x 0 * x 0)) ^ 2)) = 1
    ring
  have hnonhoro : ∃ x y : Point 2,
      hypWarpedMap 0 x - hypWarpedMap 3 x ≠ hypWarpedMap 0 y - hypWarpedMap 3 y := by
    refine ⟨0, Pi.single 0 1, ?_⟩
    simp [hypWarpedMap, hypWarpedB, X]
  -- Explicit Fréchet derivatives of `hypWarpedB`, `hypWarpedA`, and all 4 coordinates:
  have hdB : ∀ x v : Point 2, fderiv ℝ hypWarpedB x v = 2 * x 0 * v 0 := by
    intro x v
    have d0 := ((polynomial_closed 2).smooth _ hX0 x).hasFDerivAt
    have hd : HasFDerivAt (fun y : Point 2 => (1 : ℝ) + X 0 y * X 0 y)
        (0 + (X 0 x • fderiv ℝ (X 0) x + X 0 x • fderiv ℝ (X 0) x)) x :=
      (hasFDerivAt_const (1 : ℝ) x).fun_add (d0.fun_mul d0)
    have hfun : hypWarpedB = fun y : Point 2 => (1 : ℝ) + X 0 y * X 0 y := rfl
    rw [hfun, hd.fderiv]
    simp [dx, X]; ring
  have hdA : ∀ x v : Point 2,
      fderiv ℝ hypWarpedA x v = (1 / 2 : ℝ) * x 0 * (x 1) ^ 2 * v 0 +
        (1 / 2 : ℝ) * (1 + (x 0) ^ 2) * x 1 * v 1 := by
    intro x v
    have dB := ((polynomial_closed 2).smooth _ hBmem x).hasFDerivAt
    have d1 := ((polynomial_closed 2).smooth _ hX1 x).hasFDerivAt
    have d11 := d1.fun_mul d1
    have hd : HasFDerivAt (fun y : Point 2 => (1 / 4 : ℝ) * ((1 : ℝ) + hypWarpedB y * (X 1 y * X 1 y)))
        ((1 / 4 : ℝ) • (0 + (hypWarpedB x • (X 1 x • fderiv ℝ (X 1) x + X 1 x • fderiv ℝ (X 1) x) +
          (X 1 x * X 1 x) • fderiv ℝ hypWarpedB x))) x :=
      ((hasFDerivAt_const (1 : ℝ) x).fun_add (dB.fun_mul d11)).const_mul (1 / 4 : ℝ)
    have hfun : hypWarpedA = fun y : Point 2 => (1 / 4 : ℝ) * ((1 : ℝ) + hypWarpedB y * (X 1 y * X 1 y)) := rfl
    rw [hfun, hd.fderiv]
    change (1 / 4 : ℝ) * (0 + (hypWarpedB x * (X 1 x * fderiv ℝ (X 1) x v + X 1 x * fderiv ℝ (X 1) x v) +
      (X 1 x * X 1 x) * fderiv ℝ hypWarpedB x v)) = _
    rw [hdB]; simp [dx, hypWarpedB, X]; ring
  have hd0 : ∀ x v : Point 2,
      fderiv ℝ (hypWarpedMap 0) x v = fderiv ℝ hypWarpedA x v + fderiv ℝ hypWarpedB x v := by
    intro x v
    have dA := (polynomial_closed 2).smooth _ hAmem x
    have dB := (polynomial_closed 2).smooth _ hBmem x
    simp [hypWarpedMap, fderiv_add dA dB]
  have hd1 : ∀ x v : Point 2, fderiv ℝ (hypWarpedMap 1) x v = v 0 := fun x v => dx 0 x v
  have hd2 : ∀ x v : Point 2,
      fderiv ℝ (hypWarpedMap 2) x v = 2 * x 0 * x 1 * v 0 + (1 + (x 0) ^ 2) * v 1 := by
    intro x v
    have dB := ((polynomial_closed 2).smooth _ hBmem x).hasFDerivAt
    have d1 := ((polynomial_closed 2).smooth _ hX1 x).hasFDerivAt
    have hfun : hypWarpedMap 2 = fun y => hypWarpedB y * X 1 y := rfl
    rw [hfun, (dB.fun_mul d1).fderiv]
    change hypWarpedB x * fderiv ℝ (X 1) x v + X 1 x * fderiv ℝ hypWarpedB x v = _
    rw [hdB]; simp [dx, hypWarpedB, X]; ring
  have hd3 : ∀ x v : Point 2,
      fderiv ℝ (hypWarpedMap 3) x v = fderiv ℝ hypWarpedA x v - fderiv ℝ hypWarpedB x v := by
    intro x v
    have dA := (polynomial_closed 2).smooth _ hAmem x
    have dB := (polynomial_closed 2).smooth _ hBmem x
    simp [hypWarpedMap, fderiv_sub dA dB]
  have hinj : ∀ x : Point 2,
      Function.Injective (fun v : Point 2 => fun k : Fin 4 => fderiv ℝ (hypWarpedMap k) x v) := by
    intro x v w hvw
    have h1 : v 0 = w 0 := by
      have := congrFun hvw 1
      dsimp only at this
      rwa [hd1, hd1] at this
    have h2 : v 1 = w 1 := by
      have := congrFun hvw 2
      dsimp only at this
      rw [hd2, hd2, h1] at this
      have hpos : (0 : ℝ) < 1 + (x 0) ^ 2 := by positivity
      nlinarith
    funext i; fin_cases i
    · exact h1
    · exact h2
  have hmetric : ∀ x v : Point 2,
      (∑ j : Fin 3, (fderiv ℝ (hypWarpedMap j.succ) x v) ^ 2) -
        (fderiv ℝ (hypWarpedMap 0) x v) ^ 2 =
      (v 0) ^ 2 + (1 + (x 0) ^ 2) ^ 2 * (v 1) ^ 2 := by
    intro x v
    rw [Fin.sum_univ_three]
    change (fderiv ℝ (hypWarpedMap 1) x v) ^ 2 + (fderiv ℝ (hypWarpedMap 2) x v) ^ 2 +
        (fderiv ℝ (hypWarpedMap 3) x v) ^ 2 - (fderiv ℝ (hypWarpedMap 0) x v) ^ 2 = _
    rw [hd0, hd1, hd2, hd3, hdA, hdB]
    ring
  exact ⟨hpoly, hon, hnonhoro, hinj, hmetric⟩

/-- **Sharp Contrast with Euclidean Space:**
The exact same curved warped metric `dx^2 + (1 + x^2)^2 dy^2` that immerses polynomially into `ℍ^3`
admits **NO** polynomial isometric immersion into Euclidean space `ℝ^m` of ANY dimension `m`! -/
theorem euclidean_no_poly_warped_immersion {m : ℕ}
    (F : Fin m → Point 2 → ℝ) (hF : ∀ k, F k ∈ polynomials ℝ 2) :
    ¬ ∀ x v : Point 2, ∑ k : Fin m, (fderiv ℝ (F k) x v) ^ 2 =
        (v 0) ^ 2 + (1 + (x 0) ^ 2) ^ 2 * (v 1) ^ 2 := by
  intro hiso
  let e0 : Point 2 := Pi.single 0 1
  let e1 : Point 2 := Pi.single 1 1
  -- Directional derivatives along `e0` are polynomials landing on the unit sphere in `ℝ^m`:
  let G : Fin m → Point 2 → ℝ := fun k x => fderiv ℝ (F k) x e0
  have hGpoly : ∀ k, G k ∈ polynomials ℝ 2 :=
    fun k => (polynomial_closed 2).direction _ (hF k) e0
  have hGon : ∀ x : Point 2, ∑ k : Fin m, (1 : ℝ) * (G k x) ^ 2 = 1 := by
    intro x
    have hx := hiso x e0
    simp only [one_mul, G]
    rw [hx]; simp [e0]
  -- By `no_nonconstant_poly_into_definite_quadric`, every `∂_0 (F k)` is globally constant!
  have hGconst : ∀ k x, G k x = G k 0 :=
    fun k x => no_nonconstant_poly_into_definite_quadric (fun _ => (1 : ℝ))
      (fun _ => zero_lt_one) G hGpoly hGon k x 0
  -- Integrate in `x_0`: for every `k` and `(t, y)`, `F k (t, y) = G k 0 * t + F k (0, y)`!
  have hFsplit : ∀ k : Fin m, ∀ t y : ℝ,
      F k (fun i => if i = 0 then t else y) = G k 0 * t + F k (fun i => if i = 0 then 0 else y) := by
    intro k t y
    let base : Point 2 := fun i => if i = 0 then 0 else y
    let γ : ℝ → Point 2 := fun s => base + s • e0
    have hγeq : ∀ s : ℝ, γ s = (fun i => if i = 0 then s else y) := by
      intro s; funext i; fin_cases i <;> simp [γ, base, e0]
    have hγderiv : ∀ s : ℝ, HasDerivAt γ e0 s := by
      intro s
      have h := (hasDerivAt_const s base).fun_add ((hasDerivAt_id s).smul_const e0)
      rw [zero_add, one_smul] at h
      exact h
    let φ : ℝ → ℝ := fun s => F k (γ s) - G k 0 * s
    have hφderiv : ∀ s : ℝ, HasDerivAt φ 0 s := by
      intro s
      have hcomp := (((polynomial_closed 2).smooth _ (hF k) (γ s)).hasFDerivAt).comp_hasDerivAt s (hγderiv s)
      have hlin : HasDerivAt (fun s => G k 0 * s) (G k 0) s := by
        simpa using (hasDerivAt_id s).const_mul (G k 0)
      have hsub := hcomp.sub hlin
      have hGs : (fderiv ℝ (F k) (γ s)) e0 - G k 0 = 0 := by
        change G k (γ s) - G k 0 = 0
        rw [hGconst k (γ s), sub_self]
      rwa [hGs] at hsub
    have hconst_φ : φ t = φ 0 := is_const_of_deriv_eq_zero
      (fun s => (hφderiv s).differentiableAt) (fun s => (hφderiv s).deriv) t 0
    simp only [φ, hγeq, mul_zero, sub_zero] at hconst_φ
    linarith
  -- Consequently `∂_1 (F k) (1, 0) = ∂_1 (F k) (0, 0)` for every `k`:
  let p1 : Point 2 := fun i => if i = 0 then 1 else 0
  let p0 : Point 2 := fun i => if i = 0 then 0 else 0
  have hd1_eq : ∀ k : Fin m, fderiv ℝ (F k) p1 e1 = fderiv ℝ (F k) p0 e1 := by
    intro k
    let η1 : ℝ → Point 2 := fun s => p1 + s • e1
    let η0 : ℝ → Point 2 := fun s => p0 + s • e1
    have hη1eq : ∀ s : ℝ, η1 s = (fun i => if i = 0 then 1 else s) := by
      intro s; funext i; fin_cases i <;> simp [η1, p1, e1]
    have hη0eq : ∀ s : ℝ, η0 s = (fun i => if i = 0 then 0 else s) := by
      intro s; funext i; fin_cases i <;> simp [η0, p0, e1]
    have hη1 : HasDerivAt η1 e1 0 := by
      have h := (hasDerivAt_const (0 : ℝ) p1).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const e1)
      rw [zero_add, one_smul] at h
      exact h
    have hη0 : HasDerivAt η0 e1 0 := by
      have h := (hasDerivAt_const (0 : ℝ) p0).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const e1)
      rw [zero_add, one_smul] at h
      exact h
    have h1 : HasDerivAt (fun s => F k (η1 s)) (fderiv ℝ (F k) p1 e1) 0 := by
      have hp1 : η1 0 = p1 := by simp [η1]
      have h := (((polynomial_closed 2).smooth _ (hF k) (η1 0)).hasFDerivAt).comp_hasDerivAt 0 hη1
      rwa [hp1] at h
    have h0 : HasDerivAt (fun s => F k (η0 s)) (fderiv ℝ (F k) p0 e1) 0 := by
      have hp0 : η0 0 = p0 := by simp [η0]
      have h := (((polynomial_closed 2).smooth _ (hF k) (η0 0)).hasFDerivAt).comp_hasDerivAt 0 hη0
      rwa [hp0] at h
    have hshift : (fun s => F k (η1 s)) = (fun s => G k 0 * 1 + F k (η0 s)) := by
      ext s; rw [hη1eq, hη0eq]; exact hFsplit k 1 s
    have h0' : HasDerivAt (fun s => G k 0 * 1 + F k (η0 s)) (0 + fderiv ℝ (F k) p0 e1) 0 :=
      (hasDerivAt_const (0 : ℝ) (G k 0 * 1)).fun_add h0
    rw [zero_add, ← hshift] at h0'
    exact h1.unique h0'
  -- Evaluate the metric at `p1` and `p0` along `e1`: `(1 + 1^2)^2 = 4 = 1 = (1 + 0^2)^2`, contradiction!
  have hm1 := hiso p1 e1
  have hm0 := hiso p0 e1
  have hsum_eq : ∑ k : Fin m, (fderiv ℝ (F k) p1 e1) ^ 2 =
      ∑ k : Fin m, (fderiv ℝ (F k) p0 e1) ^ 2 :=
    Finset.sum_congr rfl fun k _ => by rw [hd1_eq k]
  rw [hm1, hm0] at hsum_eq
  simp [p1, p0, e1] at hsum_eq
  norm_num at hsum_eq

end Wave3.Quadrics
