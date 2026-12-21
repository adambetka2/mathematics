module
public import local_embedding.proof
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pow
@[expose] public section
noncomputable section

/-!
# Arbitrary-Curvature 4D Second Fundamental Forms, Real Principal Type Margin,
# and Infinite Higher-Dimensional Janet–Cartan Gram Lifts (Long 40)

Extending `local_embedding/proof.lean` (`Wave3.Long.certificate`) in three directions:

1. **Unconditional Arbitrary-Curvature 4D Codimension-6 Realization
   (`every_curvature_realized_by_long_sff`)**:
   For **EVERY** prescribed 4D algebraic Riemann curvature tensor `R : Fin 20 → ℝ`
   (zero smallness or sign restriction!), there exists an explicit strictly positive
   definite `6 × 6` metric `S` (`S.PosDef`) and a codimension-6 second fundamental form
   `H : Mat 6 10 ℝ` (`Hᵀ * H = (cast basis)ᵀ * S * cast basis`) realizing `R` via the
   exact Gauss equation (`cast gauss *ᵥ packSym6 S = R`), preserving rank `6`, the exact
   4-dimensional annihilating quadric space `quadrics`, AND Long's smooth complex
   characteristic regularity `Regular`!
2. **Real Principal Type & Uniform Quantitative Gradient Lower Bound
   (`real_principal_type_sphere_lower_bound`)**:
   On the real characteristic space `ℝ⁴`, the quartic `p₄(ξ) = (jacobian ξ).det` has
   a quantitative uniform lower bound `∃ c₀ > 0, ∀ ξ : Fin 4 → ℝ, c₀ * ‖ξ‖^3 ≤ ‖fderiv ℂ (det ∘ jacobian) (ofReal ξ)‖`,
   establishing real principal type with explicit perturbation stability margin!
3. **Complete Infinite Family of Higher-Dimensional Janet–Cartan Optimal Flat Gram Lifts
   for ALL `n = 4 + m ≥ 4` (`higher_dim_gram_certificate`, `liftedJacobian_det`)**:
   For EVERY `m : ℕ` (`n = 4 + m`), pull back Long's flat rank-6 seed along linear coordinate
   maps `φ₀(x) = (x, 0)`, `φ_a(x) = (x, x₃ e_a)`, and `φ_{ab}(x) = (x, x₃(e_a + e_b))`,
   forming `liftedGram m` on `S²(ℝ^{4+m})` with `4 + m` quadrics `liftedQuadrics m`
   (`q_0..q_3` plus `u_a² - x₃ u_a`) satisfying:
   - exact 4-index flat Gauss symmetry `S (i, j) (k, l) = S (i, k) (j, l)`,
   - `(liftedGram m).PosSemidef`,
   - exact kernel `ker(liftedGram m) = im((liftedQuadrics m)ᵀ)` and injectivity of `(liftedQuadrics m)ᵀ`,
   - exact Janet–Cartan optimal rank `(liftedGram m).rank = (4 + m) * (3 + m) / 2 = s_n - n`,
   - exact block-triangular characteristic polynomial factorization
     `(liftedJacobian m x).det = (jacobian x_old).det * ∏ a : Fin m, (2 * x_{4+a} - x_3)`.
-/

namespace Wave3.Long
open Matrix
open scoped MatrixOrder

/-! ### 1. Arbitrary-Curvature 4D Codimension-6 Realization via `ker(gauss) = ℝ · weights` -/

/-- Pack a `6 × 6` matrix into the `21` upper-triangular coordinates ordered by `slot`. -/
def packSym6 (S : Mat 6 6 ℝ) : Fin 21 → ℝ := fun t => S (slot t).1 (slot t).2

/-- Unpack `21` symmetric coordinates into a symmetric `6 × 6` real matrix. -/
def unpackSym6 (w : Fin 21 → ℝ) : Mat 6 6 ℝ :=
  Matrix.of fun a b =>
    if a ≤ b then ∑ t : Fin 21, if slot t = (a, b) then w t else 0
    else ∑ t : Fin 21, if slot t = (b, a) then w t else 0

private lemma unpackSym6_symm (w : Fin 21 → ℝ) : (unpackSym6 w)ᵀ = unpackSym6 w := by
  ext a b
  simp only [Matrix.transpose_apply, unpackSym6, Matrix.of_apply]
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h.le, not_le.mpr h]
  · simp
  · simp [h.le, not_le.mpr h]

private lemma pack_unpackSym6 (w : Fin 21 → ℝ) : packSym6 (unpackSym6 w) = w := by
  funext t
  fin_cases t <;> simp [packSym6, unpackSym6, slot, Fin.sum_univ_succ]

private lemma packSym6_add (A B : Mat 6 6 ℝ) : packSym6 (A + B) = packSym6 A + packSym6 B := rfl

private lemma packSym6_smul (c : ℝ) (A : Mat 6 6 ℝ) : packSym6 (c • A) = c • packSym6 A := rfl

private lemma packSym6_metric : packSym6 (cast metric) = weights := rfl

/-- Explicit strictly positive lower bound `x ⬝ᵥ (cast metric *ᵥ x) ≥ ∑ i, x i ^ 2`
directly from `positive.lean`. -/
lemma metric_ge_one (x : Fin 6 → ℝ) : ∑ i : Fin 6, x i ^ 2 ≤ x ⬝ᵥ (cast metric *ᵥ x) := by
  have he : x ⬝ᵥ (cast metric *ᵥ x) = (∑ i : Fin 6, (x i) ^ 2) + (
      (1 / 36 : ℝ) * ((36) * x 0 + (-11) * x 1 + (48) * x 2 + (-11) * x 3 + (24) * x 4) ^ 2 +
      (1 / 42300 : ℝ) * ((1175) * x 1 + (1392) * x 2 + (-517) * x 3 + (264) * x 4 + (1728) * x 5) ^ 2 +
      (1 / 476581175 : ℝ) * ((405601) * x 2 + (37224) * x 3 + (-19608) * x 4 + (-38616) * x 5) ^ 2 +
      (2 / 1925826401681 : ℝ) * ((4748081) * x 3 + (12186588) * x 4 + (9762036) * x 5) ^ 2 +
      (18529 / 343490423783 : ℝ) * ((72343) * x 4 + (-28680) * x 5) ^ 2 +
      (17213441 / 72343 : ℝ) * ((1) * x 5) ^ 2) := by
    simp [dotProduct, mulVec, Fin.sum_univ_succ, cast, metric]
    ring
  rw [he]
  have hnn : 0 ≤ (1 / 36 : ℝ) * ((36) * x 0 + (-11) * x 1 + (48) * x 2 + (-11) * x 3 + (24) * x 4) ^ 2 +
      (1 / 42300 : ℝ) * ((1175) * x 1 + (1392) * x 2 + (-517) * x 3 + (264) * x 4 + (1728) * x 5) ^ 2 +
      (1 / 476581175 : ℝ) * ((405601) * x 2 + (37224) * x 3 + (-19608) * x 4 + (-38616) * x 5) ^ 2 +
      (2 / 1925826401681 : ℝ) * ((4748081) * x 3 + (12186588) * x 4 + (9762036) * x 5) ^ 2 +
      (18529 / 343490423783 : ℝ) * ((72343) * x 4 + (-28680) * x 5) ^ 2 +
      (17213441 / 72343 : ℝ) * ((1) * x 5) ^ 2 := by positivity
  linarith

private lemma quad_bound_six (W : Mat 6 6 ℝ) (x : Fin 6 → ℝ) :
    |x ⬝ᵥ (W *ᵥ x)| ≤ (∑ a : Fin 6, ∑ b : Fin 6, |W a b|) * ∑ i : Fin 6, x i ^ 2 := by
  have h1 : x ⬝ᵥ (W *ᵥ x) = ∑ a : Fin 6, ∑ b : Fin 6, W a b * (x a * x b) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h1]
  have h2 : |∑ a : Fin 6, ∑ b : Fin 6, W a b * (x a * x b)| ≤
      ∑ a : Fin 6, ∑ b : Fin 6, |W a b| * (|x a| * |x b|) := by
    calc |∑ a : Fin 6, ∑ b : Fin 6, W a b * (x a * x b)|
        ≤ ∑ a : Fin 6, |∑ b : Fin 6, W a b * (x a * x b)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin 6, ∑ b : Fin 6, |W a b * (x a * x b)| :=
          Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : Fin 6, ∑ b : Fin 6, |W a b| * (|x a| * |x b|) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [abs_mul, abs_mul]
  have h3 : ∀ a b : Fin 6, |x a| * |x b| ≤ ∑ i : Fin 6, x i ^ 2 := fun a b => by
    have hsq : |x a| * |x b| ≤ (x a ^ 2 + x b ^ 2) / 2 := by
      have h0 : 0 ≤ (|x a| - |x b|) ^ 2 := sq_nonneg _
      have hsqa : |x a| ^ 2 = x a ^ 2 := sq_abs _
      have hsqb : |x b| ^ 2 = x b ^ 2 := sq_abs _
      nlinarith
    have ha : x a ^ 2 ≤ ∑ i : Fin 6, x i ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin 6 => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    have hb : x b ^ 2 ≤ ∑ i : Fin 6, x i ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin 6 => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    linarith
  calc |∑ a : Fin 6, ∑ b : Fin 6, W a b * (x a * x b)|
      ≤ ∑ a : Fin 6, ∑ b : Fin 6, |W a b| * (|x a| * |x b|) := h2
    _ ≤ ∑ a : Fin 6, ∑ b : Fin 6, |W a b| * (∑ i : Fin 6, x i ^ 2) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (h3 a b) (abs_nonneg _)
    _ = (∑ a : Fin 6, ∑ b : Fin 6, |W a b|) * ∑ i : Fin 6, x i ^ 2 := by
        simp_rw [← Finset.sum_mul]

/-- Every positive definite real `6 × 6` matrix factors as `Aᵀ * A` via its symmetric
spectral square root. -/
private lemma posDef_cholesky_like {S : Mat 6 6 ℝ} (hS : S.PosDef) :
    ∃ A : Mat 6 6 ℝ, Aᵀ * A = S := by
  have hH : S.IsHermitian := hS.isHermitian
  let U : Mat 6 6 ℝ := (hH.eigenvectorUnitary : Mat 6 6 ℝ)
  let D : Mat 6 6 ℝ := Matrix.diagonal fun i => Real.sqrt (hH.eigenvalues i)
  let A : Mat 6 6 ℝ := D * Uᵀ
  refine ⟨A, ?_⟩
  have hDD : Dᵀ * D = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    ext i j
    simp only [D, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
      exact Real.mul_self_sqrt (hS.eigenvalues_pos i).le
    · simp [hij]
  have hspec := hH.spectral_theorem
  have hspec' : S = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
  calc Aᵀ * A = (Uᵀ)ᵀ * Dᵀ * (D * Uᵀ) := by simp [A, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = U * (Dᵀ * D) * Uᵀ := by simp [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᵀ := by rw [hDD]
    _ = S := hspec'.symm

/-- **Unconditional Arbitrary-Curvature 4D Codimension-6 Realization (Long Theorem 2.1)**:
For **EVERY** prescribed 4D algebraic Riemann curvature tensor `R : Fin 20 → ℝ` (no smallness
or sign assumption!), there exists a strictly positive definite `6 × 6` Gram matrix `S` and
a codimension-6 second fundamental form `H : Mat 6 10 ℝ` (`H = A * cast basis`) such that:
1. `Hᵀ * H = (cast basis)ᵀ * S * cast basis` is positive semidefinite of **exact rank 6**;
2. The **exact 4D Gauss curvature equation** holds: `cast gauss *ᵥ packSym6 S = R`;
3. The annihilating quadric space is **identically** Long's `quadrics` (`ker(Hᵀ H) = im(quadricsᵀ)`),
   hence the characteristic quartic is Long's smooth regular quartic (`Regular`). -/
theorem every_curvature_realized_by_long_sff (R : Fin 20 → ℝ) :
    ∃ (S : Mat 6 6 ℝ) (H : Mat 6 10 ℝ),
      S.PosDef ∧
      Hᵀ * H = (cast basis)ᵀ * S * cast basis ∧
      (Hᵀ * H).PosSemidef ∧
      (Hᵀ * H).rank = 6 ∧
      cast gauss *ᵥ packSym6 S = R ∧
      (∀ u, (Hᵀ * H) *ᵥ u = 0 ↔ ∃ z, (cast quadrics)ᵀ *ᵥ z = u) ∧
      Regular := by
  obtain ⟨w₀, hw₀⟩ := onto R
  let W : Mat 6 6 ℝ := unpackSym6 w₀
  let C : ℝ := ∑ a : Fin 6, ∑ b : Fin 6, |W a b|
  let t : ℝ := C + 1
  let S : Mat 6 6 ℝ := t • cast metric + W
  have hS_pd : S.PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · have hm : (cast metric)ᵀ = cast metric := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using pd.isHermitian
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [S, Matrix.transpose_add, Matrix.transpose_smul, hm]
      rw [unpackSym6_symm]
    · intro x hx
      obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      have hsum_pos : 0 < ∑ i : Fin 6, x i ^ 2 :=
        (sq_pos_of_ne_zero hi₀).trans_le
          (Finset.single_le_sum (f := fun i : Fin 6 => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀))
      have hge := metric_ge_one x
      have hW := quad_bound_six W x
      have hW_ge : -(C * ∑ i : Fin 6, x i ^ 2) ≤ x ⬝ᵥ (W *ᵥ x) := (abs_le.mp hW).1
      have ht_pos : 0 < t := by
        have hC : 0 ≤ C := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
        linarith
      have hdot : star x ⬝ᵥ (S *ᵥ x) = t * (x ⬝ᵥ (cast metric *ᵥ x)) + x ⬝ᵥ (W *ᵥ x) := by
        simp only [star_trivial, S, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
          dotProduct_smul, smul_eq_mul]
      rw [hdot]
      nlinarith
  obtain ⟨A, hA⟩ := posDef_cholesky_like hS_pd
  let H : Mat 6 10 ℝ := A * cast basis
  have hHH : Hᵀ * H = (cast basis)ᵀ * S * cast basis := by
    simp only [H, Matrix.transpose_mul, ← hA, Matrix.mul_assoc]
  have hpsd : (Hᵀ * H).PosSemidef := by
    rw [hHH]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS_pd.posSemidef.conjTranspose_mul_mul_same (cast basis)
  have hrank : (Hᵀ * H).rank = 6 := by
    have hSrank : S.rank = 6 := by
      rw [Matrix.rank_of_isUnit _ hS_pd.isUnit, Fintype.card_fin]
    have hrestr : (cast incl)ᵀ * (Hᵀ * H) * cast incl = S := by
      rw [hHH, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
        restrict, Matrix.transpose_one, one_mul, Matrix.mul_assoc, restrict, mul_one]
    have hle1 : (Hᵀ * H).rank ≤ 6 := by
      rw [hHH]
      exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans hSrank.le
    have hle2 : 6 ≤ (Hᵀ * H).rank := by
      calc 6 = S.rank := hSrank.symm
        _ = ((cast incl)ᵀ * (Hᵀ * H) * cast incl).rank := by rw [hrestr]
        _ ≤ (Hᵀ * H).rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    omega
  have hgauss : cast gauss *ᵥ packSym6 S = R := by
    rw [show packSym6 S = t • weights + w₀ by
      simp only [S, packSym6_add, packSym6_smul, packSym6_metric, W, pack_unpackSym6]]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, gauss_zero, smul_zero, zero_add, hw₀]
  have hker : ∀ u, (Hᵀ * H) *ᵥ u = 0 ↔ ∃ z, (cast quadrics)ᵀ *ᵥ z = u := by
    intro u
    have hiff1 : (Hᵀ * H) *ᵥ u = 0 ↔ cast basis *ᵥ u = 0 := by
      constructor
      · intro h0
        have hdot : star (cast basis *ᵥ u) ⬝ᵥ (S *ᵥ (cast basis *ᵥ u)) = 0 := by
          have h1 : u ⬝ᵥ ((Hᵀ * H) *ᵥ u) = 0 := by rw [h0, dotProduct_zero]
          rw [hHH, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h1
          simpa [star_trivial] using h1
        by_contra hne
        exact ((posDef_iff_dotProduct_mulVec.mp hS_pd).2 hne).ne' hdot
      · intro hb0
        rw [hHH, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hb0,
          Matrix.mulVec_zero, Matrix.mulVec_zero]
    have hiff2 : cast seed *ᵥ u = 0 ↔ cast basis *ᵥ u = 0 := by
      constructor
      · intro h0
        have hdot : star (cast basis *ᵥ u) ⬝ᵥ (cast metric *ᵥ (cast basis *ᵥ u)) = 0 := by
          have h1 : u ⬝ᵥ (cast seed *ᵥ u) = 0 := by rw [h0, dotProduct_zero]
          rw [real_factor, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h1
          simpa [star_trivial] using h1
        by_contra hne
        exact ((posDef_iff_dotProduct_mulVec.mp pd).2 hne).ne' hdot
      · intro hb0
        rw [real_factor, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hb0,
          Matrix.mulVec_zero, Matrix.mulVec_zero]
    rw [hiff1, ← hiff2, nullspace]
  exact ⟨S, H, hS_pd, hHH, hpsd, hrank, hgauss, hker, regular⟩

/-! ### 2. Real Principal Type & Uniform Quantitative Gradient Lower Bound on `S³` -/

/-- Characteristic quartic polynomial `p₄(x) = det(jacobian x)`. -/
def charQuartic (x : Fin 4 → ℂ) : ℂ := (jacobian x).det

private lemma charQuartic_homog (c : ℂ) (x : Fin 4 → ℂ) :
    charQuartic (c • x) = c ^ 4 * charQuartic x := by
  have hj : jacobian (c • x) = c • jacobian x := by
    ext i j
    simp only [jacobian, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  simp only [charQuartic, hj, Matrix.det_smul, Fintype.card_fin]

private lemma contDiff_charQuartic : ContDiff ℂ (⊤ : ℕ∞) charQuartic := by
  unfold charQuartic
  simp_rw [Matrix.det_apply]
  refine ContDiff.sum fun σ _ => ?_
  have hprod : ContDiff ℂ (⊤ : ℕ∞) (fun x : Fin 4 → ℂ => ∏ i : Fin 4, jacobian x (σ i) i) := by
    have hfin : ∀ s : Finset (Fin 4), ContDiff ℂ (⊤ : ℕ∞) (fun x : Fin 4 → ℂ => ∏ i ∈ s, jacobian x (σ i) i) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [contDiff_const]
      | insert a s ha ih =>
        have hfun : (fun x : Fin 4 → ℂ => ∏ i ∈ insert a s, jacobian x (σ i) i) =
            fun x => jacobian x (σ a) a * ∏ i ∈ s, jacobian x (σ i) i := by
          funext x; exact Finset.prod_insert ha
        rw [hfun]
        have hent : ContDiff ℂ (⊤ : ℕ∞) (fun x : Fin 4 → ℂ => jacobian x (σ a) a) := by
          unfold jacobian
          simp only [Matrix.of_apply]
          exact ContDiff.sum fun r _ =>
            contDiff_const.mul (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) r).contDiff
        exact hent.mul ih
    exact hfin Finset.univ
  have hsmul : (fun x : Fin 4 → ℂ => Equiv.Perm.sign σ • ∏ i : Fin 4, jacobian x (σ i) i) =
      fun x => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 4, jacobian x (σ i) i := by
    funext x; rw [Units.smul_def, zsmul_eq_mul]
  rw [hsmul]
  exact contDiff_const.mul hprod

/-- **Real Principal Type & Uniform Quantitative Gradient Lower Bound**:
There exists a strictly positive constant `c₀ > 0` such that at EVERY real covector
`ξ : Fin 4 → ℝ` (with complex embedding `fun i => (ξ i : ℂ)`), the differential of Long's
characteristic quartic satisfies `c₀ * ‖ξ‖^3 ≤ ‖fderiv ℂ charQuartic (fun i => (ξ i : ℂ))‖`.
In particular, every real characteristic covector `ξ ≠ 0` is simple (`dp₄(ξ) ≠ 0`),
giving uniform stability of real principal type under small 2-jet perturbations. -/
theorem real_principal_type_sphere_lower_bound :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ξ : Fin 4 → ℝ,
      c₀ * ‖ξ‖ ^ 3 ≤ ‖fderiv ℂ charQuartic (fun i => (ξ i : ℂ))‖ := by
  let emb : (Fin 4 → ℝ) → (Fin 4 → ℂ) := fun ξ i => (ξ i : ℂ)
  have hemb_cont : Continuous emb :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have hgrad_cont : Continuous (fun ξ : Fin 4 → ℝ => ‖fderiv ℂ charQuartic (emb ξ)‖) :=
    continuous_norm.comp ((contDiff_charQuartic.continuous_fderiv (by simp)).comp hemb_cont)
  let S3 : Set (Fin 4 → ℝ) := Metric.sphere (0 : Fin 4 → ℝ) 1
  have hS3_comp : IsCompact S3 := isCompact_sphere 0 1
  have hS3_ne : S3.Nonempty := ⟨Pi.single 0 1, by
    simp only [S3, Metric.mem_sphere, dist_zero_right]
    have hle : ‖(Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => by
        by_cases hi : i = 0 <;> simp [hi]
    have hge : 1 ≤ ‖(Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)‖ := by
      have := norm_le_pi_norm (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) 0
      simpa using this
    linarith⟩
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_min⟩ := hS3_comp.exists_isMinOn hS3_ne hgrad_cont.continuousOn
  let c₀ : ℝ := ‖fderiv ℂ charQuartic (emb ξ₀)‖
  have hc₀_pos : 0 < c₀ := by
    rw [norm_pos_iff]
    intro h0
    have hzero := regular (emb ξ₀) h0
    have hξ0 : ξ₀ = 0 := by
      ext i
      have := congrFun hzero i
      exact Complex.ofReal_eq_zero.mp this
    simp only [S3, Metric.mem_sphere, dist_zero_right, hξ0, norm_zero] at hξ₀_mem
    norm_num at hξ₀_mem
  refine ⟨c₀, hc₀_pos, fun ξ => ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ; simp
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let u : Fin 4 → ℝ := ‖ξ‖⁻¹ • ξ
  have hu_mem : u ∈ S3 := by
    simp only [S3, Metric.mem_sphere, dist_zero_right, u, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hnorm_pos.ne']
  have hmin : c₀ ≤ ‖fderiv ℂ charQuartic (emb u)‖ := hξ₀_min hu_mem
  have hhom_fd : ∀ (t : ℝ) (v : Fin 4 → ℂ),
      fderiv ℂ charQuartic ((t : ℂ) • v) = (t : ℂ) ^ 3 • fderiv ℂ charQuartic v := by
    intro t v
    by_cases ht : t = 0
    · subst ht
      have h0 : fderiv ℂ charQuartic 0 = 0 := by
        ext w
        have hcomp : HasDerivAt (fun s : ℂ => charQuartic (s • w)) (fderiv ℂ charQuartic 0 w) 0 := by
          have hl : HasDerivAt (fun s : ℂ => s • w) w 0 := by
            simpa using (hasDerivAt_id (0 : ℂ)).smul_const w
          have hfd : HasFDerivAt charQuartic (fderiv ℂ charQuartic 0) ((0 : ℂ) • w) := by
            rw [zero_smul]
            exact (contDiff_charQuartic.differentiable (by simp) 0).hasFDerivAt
          exact hfd.comp_hasDerivAt 0 hl
        have hpow : HasDerivAt (fun s : ℂ => charQuartic (s • w)) 0 0 := by
          have hfun : (fun s : ℂ => charQuartic (s • w)) = fun s : ℂ => s ^ 4 * charQuartic w := by
            funext s; exact charQuartic_homog s w
          rw [hfun]
          have h := (hasDerivAt_pow 4 (0 : ℂ)).mul_const (charQuartic w)
          exact h.congr_deriv (by simp)
        exact hcomp.unique hpow
      rw [Complex.ofReal_zero, zero_smul, h0, zero_pow (by norm_num)]
      exact (zero_smul ℂ (fderiv ℂ charQuartic v)).symm
    · have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
      ext w
      have hl : HasDerivAt (fun s : ℂ => (t : ℂ) • v + s • w) w 0 := by
        have h := (hasDerivAt_const (0 : ℂ) ((t : ℂ) • v)).fun_add ((hasDerivAt_id (0 : ℂ)).smul_const w)
        exact h.congr_deriv (by simp)
      have hfd1 : HasFDerivAt charQuartic (fderiv ℂ charQuartic ((t : ℂ) • v)) ((t : ℂ) • v + (0 : ℂ) • w) := by
        rw [zero_smul, add_zero]
        exact (contDiff_charQuartic.differentiable (by simp) _).hasFDerivAt
      have h1 : HasDerivAt (fun s : ℂ => charQuartic ((t : ℂ) • v + s • w))
          (fderiv ℂ charQuartic ((t : ℂ) • v) w) 0 := by
        simpa [Function.comp_def] using hfd1.comp_hasDerivAt 0 hl
      have hfun : (fun s : ℂ => charQuartic ((t : ℂ) • v + s • w)) =
          fun s : ℂ => (t : ℂ) ^ 4 * charQuartic (v + (s * (t : ℂ)⁻¹) • w) := by
        funext s
        rw [← charQuartic_homog (t : ℂ)]
        congr 1; ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [htC]
      have hl2 : HasDerivAt (fun s : ℂ => v + (s * (t : ℂ)⁻¹) • w) ((t : ℂ)⁻¹ • w) 0 := by
        have h := (hasDerivAt_const (0 : ℂ) v).fun_add
          (((hasDerivAt_id (0 : ℂ)).mul_const (t : ℂ)⁻¹).smul_const w)
        exact h.congr_deriv (by simp)
      have hfd2 : HasFDerivAt charQuartic (fderiv ℂ charQuartic v) (v + ((0 : ℂ) * (t : ℂ)⁻¹) • w) := by
        simp only [zero_mul, zero_smul, add_zero]
        exact (contDiff_charQuartic.differentiable (by simp) _).hasFDerivAt
      have h2 : HasDerivAt (fun s : ℂ => (t : ℂ) ^ 4 * charQuartic (v + (s * (t : ℂ)⁻¹) • w))
          ((t : ℂ) ^ 4 * fderiv ℂ charQuartic v ((t : ℂ)⁻¹ • w)) 0 :=
        (hfd2.comp_hasDerivAt 0 hl2).const_mul ((t : ℂ) ^ 4)
      rw [← hfun] at h2
      have heq := h1.unique h2
      rw [heq, map_smul, smul_eq_mul]
      change (t : ℂ) ^ 4 * ((t : ℂ)⁻¹ * fderiv ℂ charQuartic v w) =
        (t : ℂ) ^ 3 * fderiv ℂ charQuartic v w
      field_simp [htC]
  have hemb_eq : emb ξ = (‖ξ‖ : ℂ) • emb u := by
    ext i
    simp only [emb, u, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
    have hne : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    field_simp [hne]
  change c₀ * ‖ξ‖ ^ 3 ≤ ‖fderiv ℂ charQuartic (emb ξ)‖
  rw [hemb_eq, hhom_fd ‖ξ‖ (emb u), norm_smul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hnorm_pos.le, mul_comm]
  exact mul_le_mul_of_nonneg_left hmin (by positivity)

/-! ### 3. Infinite Higher-Dimensional Janet–Cartan Optimal Flat Gram Lifts (`∀ n = 4 + m ≥ 4`) -/

/-- Symmetric pair index set `SymPair n = {(i, j) : Fin n × Fin n | i ≤ j}` of cardinality `n(n+1)/2`. -/
abbrev SymPair (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

def mkPair {n : ℕ} (i j : Fin n) : SymPair n :=
  if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩

lemma mkPair_symm {n : ℕ} (i j : Fin n) : mkPair i j = mkPair j i := by
  unfold mkPair
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h.le, not_le.mpr h]
  · simp
  · simp [h.le, not_le.mpr h]

lemma card_symPair (n : ℕ) : Fintype.card (SymPair n) = n * (n + 1) / 2 := by
  let S_le := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2)
  let S_gt := Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)
  let S_lt := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  let S_eq := Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)
  have hcard : Fintype.card (SymPair n) = S_le.card := Fintype.card_subtype _
  have hdisj1 : Disjoint S_lt S_eq := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S_lt, S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact ne_of_lt h1 h2
  have hle_eq : S_le = S_lt ∪ S_eq := by
    ext p
    simp only [S_le, S_lt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_iff_lt_or_eq
  have hlt_gt : S_lt.card = S_gt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      refine ⟨(q.2, q.1), ?_, by simp⟩
      simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
  have heq_card : S_eq.card = n := by
    have h1 : S_eq.card = (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
      · intro i _; exact ⟨(i, i), by simp [S_eq], rfl⟩
    simpa using h1
  have hdisj2 : Disjoint S_le S_gt := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S_le, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact not_lt.mpr h1 h2
  have huniv : S_le ∪ S_gt = Finset.univ := by
    ext p
    simp only [S_le, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt p.1 p.2
  have htot : S_le.card + S_gt.card = n * n := by
    rw [← Finset.card_union_of_disjoint hdisj2, huniv, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  have hle_c : S_le.card = S_lt.card + n := by
    rw [hle_eq, Finset.card_union_of_disjoint hdisj1, heq_card]
  have h2 : 2 * S_le.card = n * (n + 1) := by
    have : n * (n + 1) = n * n + n := by ring
    omega
  rw [hcard, ← h2, Nat.mul_div_cancel_left _ (by omega)]

/-- Standard map `Fin 10 → Fin 4 × Fin 4` matching `face`. -/
def oldPair4 : Fin 10 → Fin 4 × Fin 4 :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)]

private lemma face_oldPair4 (t : Fin 10) : face (oldPair4 t).1 (oldPair4 t).2 = t := by
  fin_cases t <;> rfl

private lemma oldPair4_le (t : Fin 10) : (oldPair4 t).1 ≤ (oldPair4 t).2 := by
  fin_cases t <;> decide

private lemma face_symm (i j : Fin 4) : face i j = face j i := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma oldPair4_face {i j : Fin 4} (h : i ≤ j) : oldPair4 (face i j) = (i, j) := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

def toOldTen {m : ℕ} (p : SymPair (4 + m)) : Option (Fin 10) :=
  if h1 : p.1.1.1 < 4 then
    if h2 : p.1.2.1 < 4 then some (face ⟨p.1.1.1, h1⟩ ⟨p.1.2.1, h2⟩)
    else none
  else none

def fromOldTen (m : ℕ) (t : Fin 10) : SymPair (4 + m) :=
  ⟨(Fin.castAdd m (oldPair4 t).1, Fin.castAdd m (oldPair4 t).2),
    by show (oldPair4 t).1.1 ≤ (oldPair4 t).2.1; exact oldPair4_le t⟩

private lemma toOldTen_fromOldTen (m : ℕ) (t : Fin 10) : toOldTen (fromOldTen m t) = some t := by
  unfold toOldTen fromOldTen
  have h1 : (oldPair4 t).1.1 < 4 := (oldPair4 t).1.isLt
  have h2 : (oldPair4 t).2.1 < 4 := (oldPair4 t).2.isLt
  simp [h1, h2, face_oldPair4]

private lemma fromOldTen_toOldTen {m : ℕ} {p : SymPair (4 + m)} {t : Fin 10}
    (h : toOldTen p = some t) : fromOldTen m t = p := by
  unfold toOldTen at h
  split_ifs at h with h1 h2
  · have ht : face ⟨p.1.1.1, h1⟩ ⟨p.1.2.1, h2⟩ = t := Option.some.inj h
    subst ht
    have hle : (⟨p.1.1.1, h1⟩ : Fin 4) ≤ ⟨p.1.2.1, h2⟩ := p.2
    have hpair := oldPair4_face hle
    apply Subtype.ext
    apply Prod.ext <;> ext
    · have := congrArg (fun q => q.1.1) hpair; simpa [fromOldTen] using this
    · have := congrArg (fun q => q.2.1) hpair; simpa [fromOldTen] using this

/-- Given any index-substitution map `π : Fin (4 + m) → Option (Fin 4)` (representing the
linear map `φ(x)_i = x_{π i}` if `π i = some α`, else `0`), form the pullback Gram matrix
`pullbackGram π = T_πᵀ * (cast seed) * T_π` on `SymPair (4 + m)`! -/
def substMat {m : ℕ} (π : Fin (4 + m) → Option (Fin 4)) :
    Matrix (Fin 10) (SymPair (4 + m)) ℝ :=
  Matrix.of fun t p =>
    match π p.1.1, π p.1.2 with
    | some α, some β => if face α β = t then 1 else 0
    | _, _ => 0

def pullbackGram {m : ℕ} (π : Fin (4 + m) → Option (Fin 4)) :
    Matrix (SymPair (4 + m)) (SymPair (4 + m)) ℝ :=
  (substMat π)ᵀ * cast seed * substMat π

private lemma pullbackGram_posSemidef {m : ℕ} (π : Fin (4 + m) → Option (Fin 4)) :
    (pullbackGram π).PosSemidef := by
  unfold pullbackGram
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    gram.2.2.1.conjTranspose_mul_mul_same (substMat π)

private lemma pullbackGram_entry {m : ℕ} (π : Fin (4 + m) → Option (Fin 4))
    (i j k l : Fin (4 + m)) :
    pullbackGram π (mkPair i j) (mkPair k l) =
      match π i, π j, π k, π l with
      | some α, some β, some γ, some δ => cast seed (face α β) (face γ δ)
      | _, _, _, _ => 0 := by
  have hcol : ∀ (a b : Fin (4 + m)) (t : Fin 10),
      substMat π t (mkPair a b) =
        match π a, π b with
        | some α, some β => if face α β = t then 1 else 0
        | _, _ => 0 := by
    intro a b t
    unfold substMat mkPair
    by_cases hle : a ≤ b
    · simp only [hle, ↓reduceDIte, Matrix.of_apply]
      rfl
    · simp only [hle, ↓reduceDIte, Matrix.of_apply]
      cases π a <;> cases π b <;> simp [face_symm]
  simp only [pullbackGram, Matrix.mul_apply, Matrix.transpose_apply, hcol]
  cases π i <;> cases π j <;> cases π k <;> cases π l <;> simp only [mul_zero, zero_mul,
    Finset.sum_const_zero]
  rename_i α β γ δ
  rw [Finset.sum_eq_single (face γ δ)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (face α β)]
    · simp
    · intro t _ ht; simp [ht.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro s _ hs; simp [hs.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma pullbackGram_flat {m : ℕ} (π : Fin (4 + m) → Option (Fin 4))
    (i j k l : Fin (4 + m)) :
    pullbackGram π (mkPair i j) (mkPair k l) = pullbackGram π (mkPair i k) (mkPair j l) := by
  rw [pullbackGram_entry, pullbackGram_entry]
  cases π i <;> cases π j <;> cases π k <;> cases π l <;> try rfl
  rename_i α β γ δ
  have hfl := gram.2.1 α β γ δ
  simp only [cast, Matrix.map_apply]
  exact congrArg (Int.cast : ℤ → ℝ) hfl

private lemma pullbackGram_quad {m : ℕ} (π : Fin (4 + m) → Option (Fin 4))
    (u : SymPair (4 + m) → ℝ) :
    u ⬝ᵥ (pullbackGram π *ᵥ u) = (substMat π *ᵥ u) ⬝ᵥ (cast seed *ᵥ (substMat π *ᵥ u)) := by
  unfold pullbackGram
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Coordinate substitution maps:
- `π₀`: `(x, 0)` (`castAdd m i ↦ some i`, `natAdd 4 a ↦ none`);
- `π₁ a`: `(x, x₃ e_a)` (`castAdd m i ↦ some i`, `natAdd 4 a ↦ some 3`, else `none`);
- `π₂ a b`: `(x, x₃ (e_a + e_b))` (`castAdd m i ↦ some i`, `natAdd 4 a, b ↦ some 3`, else `none`). -/
def piZero (m : ℕ) : Fin (4 + m) → Option (Fin 4) :=
  Fin.addCases (fun i => some i) (fun _ => none)

def piOne (m : ℕ) (a : Fin m) : Fin (4 + m) → Option (Fin 4) :=
  Fin.addCases (fun i => some i) (fun b => if b = a then some 3 else none)

def piTwo (m : ℕ) (a b : Fin m) : Fin (4 + m) → Option (Fin 4) :=
  Fin.addCases (fun i => some i) (fun c => if c = a ∨ c = b then some 3 else none)

/-- **Lifted Janet–Cartan Optimal Flat Gram Matrix** in dimension `n = 4 + m` (`∀ m : ℕ`):
sum of Long's flat seed pulled back along `π₀`, `π₁ a`, and `π₂ a b`. -/
def liftedGram (m : ℕ) : Matrix (SymPair (4 + m)) (SymPair (4 + m)) ℝ :=
  pullbackGram (piZero m) +
  (∑ a : Fin m, pullbackGram (piOne m a)) +
  ∑ p : {p : Fin m × Fin m // p.1 < p.2}, pullbackGram (piTwo m p.1.1 p.1.2)

/-- **Lifted Quadrics** in dimension `n = 4 + m`: Long's 4 quadrics on the first 4
coordinates plus `q_{4+a}(x, u) = u_a² - x_3 u_a` for each `a : Fin m`. -/
def liftedQuadrics (m : ℕ) : Matrix (Fin (4 + m)) (SymPair (4 + m)) ℝ :=
  Matrix.of fun row p =>
    Fin.addCases
      (fun i4 =>
        match toOldTen p with
        | some t => cast quadrics i4 t
        | none => 0)
      (fun a =>
        if p = mkPair (Fin.natAdd 4 a) (Fin.natAdd 4 a) then 1
        else if p = mkPair (Fin.castAdd m 3) (Fin.natAdd 4 a) then -1
        else 0)
      row

private lemma quadrics_support_zero {c : Fin 4 → ℝ}
    (h0 : ((cast quadrics)ᵀ *ᵥ c) 0 = 0)
    (h1 : ((cast quadrics)ᵀ *ᵥ c) 1 = 0)
    (h4 : ((cast quadrics)ᵀ *ᵥ c) 4 = 0)
    (h7 : ((cast quadrics)ᵀ *ᵥ c) 7 = 0) : c = 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four,
    cast, quadrics, Matrix.of_apply, Matrix.map_apply] at h0 h1 h4 h7
  norm_num at h0 h1 h4 h7
  ext i
  fin_cases i <;> simp <;> linarith

private lemma substMat_liftedQuadrics {m : ℕ} (π : Fin (4 + m) → Option (Fin 4))
    (h4 : ∀ i : Fin 4, π (Fin.castAdd m i) = some i)
    (hnew : ∀ a : Fin m, π (Fin.natAdd 4 a) = none ∨ π (Fin.natAdd 4 a) = some 3)
    (z : Fin (4 + m) → ℝ) :
    substMat π *ᵥ ((liftedQuadrics m)ᵀ *ᵥ z) =
      (cast quadrics)ᵀ *ᵥ (fun i : Fin 4 => z (Fin.castAdd m i)) := by
  ext t
  have hrow_old : ∀ i : Fin 4,
      (substMat π *ᵥ (fun p => liftedQuadrics m (Fin.castAdd m i) p)) t = cast quadrics i t := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    let S_old := Finset.univ.filter (fun p : SymPair (4 + m) => (toOldTen p).isSome)
    rw [← Finset.sum_subset (Finset.subset_univ S_old)]
    · have hbij : ∑ p ∈ S_old, substMat π t p * liftedQuadrics m (Fin.castAdd m i) p =
          ∑ s : Fin 10, substMat π t (fromOldTen m s) * liftedQuadrics m (Fin.castAdd m i) (fromOldTen m s) := by
        refine (Finset.sum_bij (fun s _ => fromOldTen m s) ?_ ?_ ?_ ?_).symm
        · intro s _; simp [S_old, toOldTen_fromOldTen]
        · intro s₁ _ s₂ _ heq
          have := congrArg toOldTen heq
          rw [toOldTen_fromOldTen, toOldTen_fromOldTen] at this
          exact Option.some.inj this
        · intro p hp
          simp only [S_old, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hp
          obtain ⟨s, hs⟩ := hp
          exact ⟨s, Finset.mem_univ s, fromOldTen_toOldTen hs⟩
        · intro s _; rfl
      rw [hbij, Finset.sum_eq_single t]
      · simp only [liftedQuadrics, Matrix.of_apply, Fin.addCases_left, toOldTen_fromOldTen]
        simp [substMat, fromOldTen, h4, face_oldPair4]
      · intro s _ hst
        simp [substMat, fromOldTen, h4, face_oldPair4, hst]
      · intro h; exact (h (Finset.mem_univ t)).elim
    · intro p _ hp
      simp only [S_old, Finset.mem_filter, Finset.mem_univ, true_and, Option.not_isSome_iff_eq_none] at hp
      simp [liftedQuadrics, hp]
  have hrow_new : ∀ a : Fin m,
      (substMat π *ᵥ (fun p => liftedQuadrics m (Fin.natAdd 4 a) p)) t = 0 := by
    intro a
    let p1 := mkPair (Fin.natAdd 4 a) (Fin.natAdd 4 a)
    let p2 := mkPair (Fin.castAdd m 3) (Fin.natAdd 4 a)
    have hne12 : p1 ≠ p2 := by
      intro heq
      have hle : Fin.castAdd m (3 : Fin 4) ≤ Fin.natAdd 4 a := by
        simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]; omega
      have h1 : p1.1.1.1 = 4 + a.1 := by simp [p1, mkPair]
      have h2 : p2.1.1.1 = 3 := by simp [p2, mkPair, hle]
      have := congrArg (fun p : SymPair (4 + m) => p.1.1.1) heq
      rw [h1, h2] at this; omega
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p1)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ p2⟩)]
    have hrest : ∑ p ∈ (Finset.univ.erase p1).erase p2,
        substMat π t p * liftedQuadrics m (Fin.natAdd 4 a) p = 0 :=
      Finset.sum_eq_zero fun p hp => by
        have hp2 : p ≠ p2 := (Finset.mem_erase.mp hp).1
        have hp1 : p ≠ p1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
        simp [liftedQuadrics, p1, p2, hp1, hp2]
    rw [hrest, add_zero]
    have h1 : liftedQuadrics m (Fin.natAdd 4 a) p1 = 1 := by simp [liftedQuadrics, p1]
    have h2 : liftedQuadrics m (Fin.natAdd 4 a) p2 = -1 := by simp [liftedQuadrics, p1, p2, hne12.symm]
    rw [h1, h2]
    have hs12 : substMat π t p1 = substMat π t p2 := by
      have hle : Fin.castAdd m (3 : Fin 4) ≤ Fin.natAdd 4 a := by
        simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]; omega
      simp only [substMat, Matrix.of_apply, p1, p2, mkPair, le_refl, hle, ↓reduceDIte, h4 3]
      rcases hnew a with ha | ha <;> rw [ha]
    rw [hs12]; ring
  have hlin : (substMat π *ᵥ ((liftedQuadrics m)ᵀ *ᵥ z)) t =
      ∑ row : Fin (4 + m), (substMat π *ᵥ (fun p => liftedQuadrics m row p)) t * z row := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun row _ => Finset.sum_congr rfl fun p _ => by ring
  rw [hlin, Fin.sum_univ_add]
  have hnew_sum : ∑ a : Fin m, (substMat π *ᵥ (fun p => liftedQuadrics m (Fin.natAdd 4 a) p)) t * z (Fin.natAdd 4 a) = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [hrow_new a, zero_mul]
  rw [hnew_sum, add_zero]
  change ∑ i : Fin 4, (substMat π *ᵥ fun p => liftedQuadrics m (Fin.castAdd m i) p) t * z (Fin.castAdd m i) =
    ∑ i : Fin 4, cast quadrics i t * z (Fin.castAdd m i)
  refine Finset.sum_congr rfl fun i _ => by rw [hrow_old i]

private lemma liftedQuadrics_inj (m : ℕ) :
    Function.Injective ((liftedQuadrics m)ᵀ).mulVec := by
  intro z₁ z₂ heq
  have hsub : ((liftedQuadrics m)ᵀ) *ᵥ (z₁ - z₂) = 0 := by
    rw [Matrix.mulVec_sub, heq, sub_self]
  suffices h0 : z₁ - z₂ = 0 from sub_eq_zero.mp h0
  let w := z₁ - z₂
  have hw_old : ∀ i : Fin 4, w (Fin.castAdd m i) = 0 := by
    have hq0 : (cast quadrics)ᵀ *ᵥ (fun i : Fin 4 => w (Fin.castAdd m i)) = 0 := by
      have h := substMat_liftedQuadrics (piZero m) (fun i => by simp [piZero])
        (fun a => Or.inl (by simp [piZero])) w
      rw [show (liftedQuadrics m)ᵀ *ᵥ w = 0 from hsub, Matrix.mulVec_zero] at h
      exact h.symm
    have hz := q_inj (hq0.trans (Matrix.mulVec_zero _).symm)
    intro i; exact congrFun hz i
  have hw_new : ∀ a : Fin m, w (Fin.natAdd 4 a) = 0 := by
    intro a
    let pa := mkPair (Fin.natAdd 4 a) (Fin.natAdd 4 a)
    have hpa : ((liftedQuadrics m)ᵀ *ᵥ w) pa = 0 := congrFun hsub pa
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_add] at hpa
    have hold0 : ∑ i : Fin 4, liftedQuadrics m (Fin.castAdd m i) pa * w (Fin.castAdd m i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hw_old i, mul_zero]
    rw [hold0, zero_add] at hpa
    rw [Finset.sum_eq_single a] at hpa
    · have h1 : liftedQuadrics m (Fin.natAdd 4 a) pa = 1 := by simp [liftedQuadrics, pa]
      rw [h1, one_mul] at hpa
      exact hpa
    · intro b _ hba
      have hne1 : pa ≠ mkPair (Fin.natAdd 4 b) (Fin.natAdd 4 b) := by
        intro h
        have := congrArg (fun p : SymPair (4 + m) => p.1.1.1) h
        simp [pa, mkPair] at this
        exact hba (Fin.ext this.symm)
      have hne2 : pa ≠ mkPair (Fin.castAdd m 3) (Fin.natAdd 4 b) := by
        intro h
        have hle : Fin.castAdd m (3 : Fin 4) ≤ Fin.natAdd 4 b := by
          simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]; omega
        have := congrArg (fun p : SymPair (4 + m) => p.1.1.1) h
        simp [pa, mkPair, hle] at this
        omega
      simp [liftedQuadrics, hne1, hne2]
    · intro h; exact (h (Finset.mem_univ a)).elim
  ext i
  refine Fin.addCases hw_old hw_new i

/-- **Higher-Dimensional Janet–Cartan Optimal Flat Gram Certificate (`∀ m : ℕ`, all `n = 4 + m ≥ 4`)**:
1. Exact 4-index flat Gauss symmetry `S (i, j) (k, l) = S (i, k) (j, l)`;
2. Positive semidefiniteness `(liftedGram m).PosSemidef`;
3. Exact kernel equality `ker(liftedGram m) = im((liftedQuadrics m)ᵀ)` & injectivity of `(liftedQuadrics m)ᵀ`;
4. Exact Janet–Cartan optimal rank `(liftedGram m).rank = (4 + m) * (3 + m) / 2 = s_n - n`. -/
theorem higher_dim_gram_certificate (m : ℕ) :
    (∀ i j k l : Fin (4 + m),
      liftedGram m (mkPair i j) (mkPair k l) = liftedGram m (mkPair i k) (mkPair j l)) ∧
    (liftedGram m).PosSemidef ∧
    Function.Injective ((liftedQuadrics m)ᵀ).mulVec ∧
    (∀ u, liftedGram m *ᵥ u = 0 ↔ ∃ z, (liftedQuadrics m)ᵀ *ᵥ z = u) ∧
    (liftedGram m).rank = (4 + m) * (3 + m) / 2 := by
  have hflat : ∀ i j k l : Fin (4 + m),
      liftedGram m (mkPair i j) (mkPair k l) = liftedGram m (mkPair i k) (mkPair j l) := by
    intro i j k l
    simp only [liftedGram, Matrix.add_apply, Matrix.sum_apply, pullbackGram_flat]
  have hpsd_sum : ∀ {ι : Type} (s : Finset ι) (M : ι → Matrix (SymPair (4 + m)) (SymPair (4 + m)) ℝ),
      (∀ i ∈ s, (M i).PosSemidef) → (∑ i ∈ s, M i).PosSemidef := by
    intro ι s M hM
    classical
    induction s using Finset.induction_on with
    | empty => simp [Matrix.PosSemidef.zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hM a (Finset.mem_insert_self a s)).add (ih fun i hi => hM i (Finset.mem_insert_of_mem hi))
  have hpsd1 : (∑ a : Fin m, pullbackGram (piOne m a)).PosSemidef :=
    hpsd_sum _ _ fun a _ => pullbackGram_posSemidef _
  have hpsd2 : (∑ p : {p : Fin m × Fin m // p.1 < p.2}, pullbackGram (piTwo m p.1.1 p.1.2)).PosSemidef :=
    hpsd_sum _ _ fun p _ => pullbackGram_posSemidef _
  have hpsd : (liftedGram m).PosSemidef := ((pullbackGram_posSemidef (piZero m)).add hpsd1).add hpsd2
  have hdot_expand : ∀ u : SymPair (4 + m) → ℝ,
      u ⬝ᵥ (liftedGram m *ᵥ u) =
        (substMat (piZero m) *ᵥ u) ⬝ᵥ (cast seed *ᵥ (substMat (piZero m) *ᵥ u)) +
        (∑ a : Fin m, (substMat (piOne m a) *ᵥ u) ⬝ᵥ (cast seed *ᵥ (substMat (piOne m a) *ᵥ u))) +
        ∑ p : {p : Fin m × Fin m // p.1 < p.2},
          (substMat (piTwo m p.1.1 p.1.2) *ᵥ u) ⬝ᵥ (cast seed *ᵥ (substMat (piTwo m p.1.1 p.1.2) *ᵥ u)) := by
    intro u
    simp only [liftedGram, Matrix.add_mulVec, Matrix.sum_mulVec, dotProduct_add, dotProduct_sum,
      pullbackGram_quad]
  have hpi0_4 : ∀ i : Fin 4, piZero m (Fin.castAdd m i) = some i := fun i => by simp [piZero]
  have hpi0_new : ∀ a : Fin m, piZero m (Fin.natAdd 4 a) = none ∨ piZero m (Fin.natAdd 4 a) = some 3 :=
    fun a => Or.inl (by simp [piZero])
  have hpi1_4 : ∀ (a : Fin m) (i : Fin 4), piOne m a (Fin.castAdd m i) = some i := fun _ _ => by simp [piOne]
  have hpi1_new : ∀ (a b : Fin m), piOne m a (Fin.natAdd 4 b) = none ∨ piOne m a (Fin.natAdd 4 b) = some 3 :=
    fun a b => by simp only [piOne, Fin.addCases_right]; split_ifs <;> simp
  have hpi2_4 : ∀ (a b : Fin m) (i : Fin 4), piTwo m a b (Fin.castAdd m i) = some i := fun _ _ _ => by simp [piTwo]
  have hpi2_new : ∀ (a b c : Fin m), piTwo m a b (Fin.natAdd 4 c) = none ∨ piTwo m a b (Fin.natAdd 4 c) = some 3 :=
    fun a b c => by simp only [piTwo, Fin.addCases_right]; split_ifs <;> simp
  -- Annihilation: every column of `(liftedQuadrics m)ᵀ` lies in `ker(liftedGram m)`
  have hann : ∀ z : Fin (4 + m) → ℝ, liftedGram m *ᵥ ((liftedQuadrics m)ᵀ *ᵥ z) = 0 := by
    intro z
    let u := (liftedQuadrics m)ᵀ *ᵥ z
    change liftedGram m *ᵥ u = 0
    suffices hq0 : u ⬝ᵥ (liftedGram m *ᵥ u) = 0 by
      exact (Matrix.PosSemidef.dotProduct_mulVec_zero_iff hpsd).mp (by simpa only [star_trivial] using hq0)
    rw [hdot_expand u]
    have hkill : ∀ π : Fin (4 + m) → Option (Fin 4),
        (∀ i : Fin 4, π (Fin.castAdd m i) = some i) →
        (∀ a : Fin m, π (Fin.natAdd 4 a) = none ∨ π (Fin.natAdd 4 a) = some 3) →
        (substMat π *ᵥ u) ⬝ᵥ (cast seed *ᵥ (substMat π *ᵥ u)) = 0 := by
      intro π h4 hn
      rw [substMat_liftedQuadrics π h4 hn z, Matrix.mulVec_mulVec, annihilate,
        Matrix.zero_mulVec, dotProduct_zero]
    rw [hkill _ hpi0_4 hpi0_new,
      Finset.sum_eq_zero fun a _ => hkill _ (hpi1_4 a) (hpi1_new a),
      Finset.sum_eq_zero fun p _ => hkill _ (hpi2_4 p.1.1 p.1.2) (hpi2_new p.1.1 p.1.2)]
    ring
  -- Exact kernel characterization:
  have hker : ∀ u, liftedGram m *ᵥ u = 0 ↔ ∃ z, (liftedQuadrics m)ᵀ *ᵥ z = u := by
    intro u
    constructor
    · intro hu0
      have hdot0 : u ⬝ᵥ (liftedGram m *ᵥ u) = 0 := by rw [hu0, dotProduct_zero]
      rw [hdot_expand] at hdot0
      have hnn : ∀ v : Fin 10 → ℝ, 0 ≤ v ⬝ᵥ (cast seed *ᵥ v) := fun v =>
        (posSemidef_iff_dotProduct_mulVec.mp gram.2.2.1).2 v
      have h0_zero : (substMat (piZero m) *ᵥ u) ⬝ᵥ (cast seed *ᵥ (substMat (piZero m) *ᵥ u)) = 0 := by
        have h1nn : 0 ≤ ∑ a : Fin m, (substMat (piOne m a) *ᵥ u) ⬝ᵥ (cast seed *ᵥ (substMat (piOne m a) *ᵥ u)) :=
          Finset.sum_nonneg fun a _ => hnn _
        have h2nn : 0 ≤ ∑ p : {p : Fin m × Fin m // p.1 < p.2},
            (substMat (piTwo m p.1.1 p.1.2) *ᵥ u) ⬝ᵥ (cast seed *ᵥ (substMat (piTwo m p.1.1 p.1.2) *ᵥ u)) :=
          Finset.sum_nonneg fun p _ => hnn _
        linarith [hnn (substMat (piZero m) *ᵥ u)]
      have hseed_ker : cast seed *ᵥ (substMat (piZero m) *ᵥ u) = 0 :=
        (Matrix.PosSemidef.dotProduct_mulVec_zero_iff gram.2.2.1).mp (by simpa using h0_zero)
      obtain ⟨z₀, hz₀⟩ := (nullspace _).mp hseed_ker
      let z : Fin (4 + m) → ℝ :=
        Fin.addCases z₀ (fun a => u (mkPair (Fin.natAdd 4 a) (Fin.natAdd 4 a)))
      refine ⟨z, ?_⟩
      let η : SymPair (4 + m) → ℝ := u - (liftedQuadrics m)ᵀ *ᵥ z
      have hη_ker : liftedGram m *ᵥ η = 0 := by
        rw [Matrix.mulVec_sub, hu0, hann z, sub_zero]
      have hη_dot : η ⬝ᵥ (liftedGram m *ᵥ η) = 0 := by rw [hη_ker, dotProduct_zero]
      rw [hdot_expand] at hη_dot
      -- Every `substMat π *ᵥ η` lies in `ker(cast seed) = im((cast quadrics)ᵀ)`!
      have hη_pi1 : ∀ a : Fin m, ∃ c : Fin 4 → ℝ, substMat (piOne m a) *ᵥ η = (cast quadrics)ᵀ *ᵥ c := by
        intro a
        have hsum0 : ∑ a : Fin m, (substMat (piOne m a) *ᵥ η) ⬝ᵥ (cast seed *ᵥ (substMat (piOne m a) *ᵥ η)) = 0 := by
          have h1' : 0 ≤ ∑ a : Fin m, (substMat (piOne m a) *ᵥ η) ⬝ᵥ (cast seed *ᵥ (substMat (piOne m a) *ᵥ η)) :=
            Finset.sum_nonneg fun _ _ => hnn _
          have h2' : 0 ≤ ∑ p : {p : Fin m × Fin m // p.1 < p.2},
              (substMat (piTwo m p.1.1 p.1.2) *ᵥ η) ⬝ᵥ (cast seed *ᵥ (substMat (piTwo m p.1.1 p.1.2) *ᵥ η)) :=
            Finset.sum_nonneg fun _ _ => hnn _
          linarith [hnn (substMat (piZero m) *ᵥ η)]
        have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => hnn _).mp hsum0 a (Finset.mem_univ a)
        have hker_a : cast seed *ᵥ (substMat (piOne m a) *ᵥ η) = 0 :=
          (Matrix.PosSemidef.dotProduct_mulVec_zero_iff gram.2.2.1).mp (by simpa using ha0)
        obtain ⟨c, hc⟩ := (nullspace _).mp hker_a
        exact ⟨c, hc.symm⟩
      have hη_pi2 : ∀ (a b : Fin m), a < b →
          ∃ c : Fin 4 → ℝ, substMat (piTwo m a b) *ᵥ η = (cast quadrics)ᵀ *ᵥ c := by
        intro a b hab
        have hsum0 : ∑ p : {p : Fin m × Fin m // p.1 < p.2},
            (substMat (piTwo m p.1.1 p.1.2) *ᵥ η) ⬝ᵥ (cast seed *ᵥ (substMat (piTwo m p.1.1 p.1.2) *ᵥ η)) = 0 := by
          have h1' : 0 ≤ ∑ a : Fin m, (substMat (piOne m a) *ᵥ η) ⬝ᵥ (cast seed *ᵥ (substMat (piOne m a) *ᵥ η)) :=
            Finset.sum_nonneg fun _ _ => hnn _
          have h2' : 0 ≤ ∑ p : {p : Fin m × Fin m // p.1 < p.2},
              (substMat (piTwo m p.1.1 p.1.2) *ᵥ η) ⬝ᵥ (cast seed *ᵥ (substMat (piTwo m p.1.1 p.1.2) *ᵥ η)) :=
            Finset.sum_nonneg fun _ _ => hnn _
          linarith [hnn (substMat (piZero m) *ᵥ η)]
        have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => hnn _).mp hsum0 ⟨(a, b), hab⟩ (Finset.mem_univ _)
        have hker_p : cast seed *ᵥ (substMat (piTwo m a b) *ᵥ η) = 0 :=
          (Matrix.PosSemidef.dotProduct_mulVec_zero_iff gram.2.2.1).mp (by simpa using hp0)
        obtain ⟨c, hc⟩ := (nullspace _).mp hker_p
        exact ⟨c, hc.symm⟩
      -- Helper: `substMat (piZero m) *ᵥ v` is literally `fun t => v (fromOldTen m t)`!
      have hpi0_apply : ∀ (v : SymPair (4 + m) → ℝ) (t : Fin 10),
          (substMat (piZero m) *ᵥ v) t = v (fromOldTen m t) := by
        intro v t
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single (fromOldTen m t)]
        · simp [substMat, fromOldTen, piZero, face_oldPair4]
        · intro p _ hp
          rcases lt_or_ge p.1.1.1 4 with h1 | h1
          · rcases lt_or_ge p.1.2.1 4 with h2 | h2
            · have h1eq : p.1.1 = Fin.castAdd m ⟨p.1.1.1, h1⟩ := by ext; simp
              have h2eq : p.1.2 = Fin.castAdd m ⟨p.1.2.1, h2⟩ := by ext; simp
              have hne : face ⟨p.1.1.1, h1⟩ ⟨p.1.2.1, h2⟩ ≠ t := by
                intro hft
                apply hp
                have hto : toOldTen p = some t := by simp [toOldTen, h1, h2, hft]
                exact (fromOldTen_toOldTen hto).symm
              suffices hs0 : substMat (piZero m) t p = 0 by rw [hs0, zero_mul]
              simp only [substMat, Matrix.of_apply]
              rw [h1eq, h2eq]
              simp only [piZero, Fin.addCases_left, hne, ↓reduceIte]
            · let b : Fin m := ⟨p.1.2.1 - 4, by omega⟩
              have h2eq : p.1.2 = Fin.natAdd 4 b := by ext; simp [b]; omega
              simp only [substMat, Matrix.of_apply]
              rw [h2eq]
              simp [piZero]
          · let b : Fin m := ⟨p.1.1.1 - 4, by omega⟩
            have h1eq : p.1.1 = Fin.natAdd 4 b := by ext; simp [b]; omega
            simp only [substMat, Matrix.of_apply]
            rw [h1eq]
            simp [piZero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      -- Step 1: `η = 0` on all old pairs!
      have hη_old : ∀ t : Fin 10, η (fromOldTen m t) = 0 := by
        intro t
        rw [← hpi0_apply η t]
        have hsub_eq : substMat (piZero m) *ᵥ η =
            substMat (piZero m) *ᵥ u - (cast quadrics)ᵀ *ᵥ z₀ := by
          simp only [η, Matrix.mulVec_sub]
          congr 1
          have := substMat_liftedQuadrics (piZero m) hpi0_4 hpi0_new z
          simpa [z] using this
        rw [hsub_eq, Pi.sub_apply, congrFun hz₀ t, sub_self]
      have hη_oldPair : ∀ i j : Fin 4, η (mkPair (Fin.castAdd m i) (Fin.castAdd m j)) = 0 := by
        intro i j
        have hto : toOldTen (mkPair (Fin.castAdd m i) (Fin.castAdd m j)) =
            some (if i ≤ j then face i j else face j i) := by
          unfold toOldTen mkPair
          by_cases hij : i ≤ j
          · have hle : Fin.castAdd m i ≤ Fin.castAdd m j := by
              show (Fin.castAdd m i).1 ≤ (Fin.castAdd m j).1; exact hij
            simp [hij, hle, i.isLt, j.isLt]
          · have hle : ¬ (Fin.castAdd m i ≤ Fin.castAdd m j) := fun h => hij h
            simp [hij, hle, i.isLt, j.isLt]
        rw [← fromOldTen_toOldTen hto]
        exact hη_old _
      -- Step 2: `η = 0` on all new diagonal pairs `(4 + a, 4 + a)`!
      have hη_diag : ∀ a : Fin m, η (mkPair (Fin.natAdd 4 a) (Fin.natAdd 4 a)) = 0 := by
        intro a
        let pa := mkPair (Fin.natAdd 4 a) (Fin.natAdd 4 a)
        have hpa : ((liftedQuadrics m)ᵀ *ᵥ z) pa = z (Fin.natAdd 4 a) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_add]
          have hold0 : ∑ i : Fin 4, liftedQuadrics m (Fin.castAdd m i) pa * z (Fin.castAdd m i) = 0 :=
            Finset.sum_eq_zero fun i _ => by
              have hnone : toOldTen pa = none := by unfold toOldTen pa mkPair; simp
              simp [liftedQuadrics, hnone]
          rw [hold0, zero_add, Finset.sum_eq_single a]
          · simp [liftedQuadrics, pa]
          · intro b _ hba
            have hne1 : pa ≠ mkPair (Fin.natAdd 4 b) (Fin.natAdd 4 b) := by
              intro h; have := congrArg (fun p : SymPair (4 + m) => p.1.1.1) h
              simp [pa, mkPair] at this; exact hba (Fin.ext this.symm)
            have hne2 : pa ≠ mkPair (Fin.castAdd m 3) (Fin.natAdd 4 b) := by
              intro h
              have hle : Fin.castAdd m (3 : Fin 4) ≤ Fin.natAdd 4 b := by
                simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]; omega
              have := congrArg (fun p : SymPair (4 + m) => p.1.1.1) h
              simp [pa, mkPair, hle] at this; omega
            simp [liftedQuadrics, hne1, hne2]
          · intro h; exact (h (Finset.mem_univ a)).elim
        simp only [η, Pi.sub_apply, hpa, z, Fin.addCases_right, pa, sub_self]
      -- Step 3: `η = 0` on all mixed pairs `(i, 4 + a)` via `substMat (piOne m a) *ᵥ η`!
      have hη_mixed : ∀ (i : Fin 4) (a : Fin m), η (mkPair (Fin.castAdd m i) (Fin.natAdd 4 a)) = 0 := by
        intro i a
        obtain ⟨c, hc⟩ := hη_pi1 a
        have hpi1_eval : ∀ t : Fin 10,
            (substMat (piOne m a) *ᵥ η) t =
              ∑ j : Fin 4, (if face j 3 = t then 1 else 0) * η (mkPair (Fin.castAdd m j) (Fin.natAdd 4 a)) := by
          intro t
          let S_mix : Finset (SymPair (4 + m)) :=
            Finset.univ.image fun j : Fin 4 => mkPair (Fin.castAdd m j) (Fin.natAdd 4 a)
          simp only [Matrix.mulVec, dotProduct]
          rw [← Finset.sum_subset (Finset.subset_univ S_mix)]
          · rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun j _ => ?_
              have hle : Fin.castAdd m j ≤ Fin.natAdd 4 a := by
                simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]; omega
              simp [substMat, mkPair, hle, piOne]
            · intro j₁ _ j₂ _ h
              have hle1 : Fin.castAdd m j₁ ≤ Fin.natAdd 4 a := by simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]; omega
              have hle2 : Fin.castAdd m j₂ ≤ Fin.natAdd 4 a := by simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]; omega
              have := congrArg (fun p : SymPair (4 + m) => p.1.1.1) h
              simp [mkPair, hle1, hle2] at this
              exact Fin.ext this
          · intro p _ hp
            rcases lt_or_ge p.1.1.1 4 with h1 | h1
            · rcases lt_or_ge p.1.2.1 4 with h2 | h2
              · have hp_eq : p = mkPair (Fin.castAdd m ⟨p.1.1.1, h1⟩) (Fin.castAdd m ⟨p.1.2.1, h2⟩) := by
                  have h1eq : p.1.1 = Fin.castAdd m ⟨p.1.1.1, h1⟩ := by ext; simp
                  have h2eq : p.1.2 = Fin.castAdd m ⟨p.1.2.1, h2⟩ := by ext; simp
                  apply Subtype.ext; unfold mkPair
                  have hle : Fin.castAdd m (⟨p.1.1.1, h1⟩ : Fin 4) ≤ Fin.castAdd m ⟨p.1.2.1, h2⟩ := p.2
                  simp only [hle, ↓reduceDIte]; exact Prod.ext h1eq h2eq
                rw [hp_eq, hη_oldPair, mul_zero]
              · let b : Fin m := ⟨p.1.2.1 - 4, by omega⟩
                have h2eq : p.1.2 = Fin.natAdd 4 b := by ext; simp [b]; omega
                have h1eq : p.1.1 = Fin.castAdd m ⟨p.1.1.1, h1⟩ := by ext; simp
                by_cases hba : b = a
                · exfalso; apply hp
                  rw [Finset.mem_image]
                  refine ⟨⟨p.1.1.1, h1⟩, Finset.mem_univ _, ?_⟩
                  apply Subtype.ext; unfold mkPair
                  have hle : Fin.castAdd m (⟨p.1.1.1, h1⟩ : Fin 4) ≤ Fin.natAdd 4 a := by
                    simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]; omega
                  simp only [hle, ↓reduceDIte]
                  exact Prod.ext h1eq.symm (h2eq.trans (congrArg (Fin.natAdd 4) hba)).symm
                · simp only [substMat, Matrix.of_apply]; rw [h2eq]; simp [piOne, hba]
            · have h2 : 4 ≤ p.1.2.1 := le_trans h1 p.2
              let b₁ : Fin m := ⟨p.1.1.1 - 4, by omega⟩
              let b₂ : Fin m := ⟨p.1.2.1 - 4, by omega⟩
              have hb1 : p.1.1 = Fin.natAdd 4 b₁ := by ext; simp [b₁]; omega
              have hb2 : p.1.2 = Fin.natAdd 4 b₂ := by ext; simp [b₂]; omega
              by_cases h1a : b₁ = a
              · by_cases h2a : b₂ = a
                · have hp_eq : p = mkPair (Fin.natAdd 4 a) (Fin.natAdd 4 a) := by
                    apply Subtype.ext; unfold mkPair; simp only [le_refl, ↓reduceDIte]
                    exact Prod.ext (hb1.trans (congrArg _ h1a)) (hb2.trans (congrArg _ h2a))
                  rw [hp_eq, hη_diag, mul_zero]
                · simp only [substMat, Matrix.of_apply]; rw [hb2]; simp [piOne, h2a]
              · simp only [substMat, Matrix.of_apply]; rw [hb1]; simp [piOne, h1a]
        have hzero_t : ∀ t : Fin 10, (∀ j : Fin 4, face j 3 ≠ t) → ((cast quadrics)ᵀ *ᵥ c) t = 0 := by
          intro t ht
          rw [← congrFun hc t, hpi1_eval t]
          exact Finset.sum_eq_zero fun j _ => by simp [ht j]
        have hc0 : c = 0 := quadrics_support_zero
          (hzero_t 0 fun j => by fin_cases j <;> decide)
          (hzero_t 1 fun j => by fin_cases j <;> decide)
          (hzero_t 4 fun j => by fin_cases j <;> decide)
          (hzero_t 7 fun j => by fin_cases j <;> decide)
        have hti : (substMat (piOne m a) *ᵥ η) (face i 3) = 0 := by
          rw [hc, hc0, Matrix.mulVec_zero]; rfl
        rw [hpi1_eval (face i 3), Finset.sum_eq_single i] at hti
        · simpa using hti
        · intro j _ hji
          have hne : face j 3 ≠ face i 3 := by
            fin_cases i <;> fin_cases j <;> first | exact absurd rfl hji | decide
          simp [hne]
        · intro h; exact (h (Finset.mem_univ i)).elim
      -- Step 4: `η = 0` on all off-diagonal new pairs `(4 + a, 4 + b)` (`a < b`) via `substMat (piTwo m a b) *ᵥ η`!
      have hη_newOff : ∀ (a b : Fin m), a < b → η (mkPair (Fin.natAdd 4 a) (Fin.natAdd 4 b)) = 0 := by
        intro a b hab
        obtain ⟨c, hc⟩ := hη_pi2 a b hab
        let pab := mkPair (Fin.natAdd 4 a) (Fin.natAdd 4 b)
        have hpi2_eval : ∀ t : Fin 10,
            (substMat (piTwo m a b) *ᵥ η) t = (if t = 9 then 1 else 0) * η pab := by
          intro t
          simp only [Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single pab]
          · have hle : Fin.natAdd 4 a ≤ Fin.natAdd 4 b := by
              show 4 + a.1 ≤ 4 + b.1; exact Nat.add_le_add_left hab.le 4
            have hf : face (3 : Fin 4) 3 = 9 := rfl
            simp [substMat, pab, mkPair, hle, piTwo, hf, eq_comm]
          · intro p _ hp
            rcases lt_or_ge p.1.1.1 4 with h1 | h1
            · rcases lt_or_ge p.1.2.1 4 with h2 | h2
              · have hp_eq : p = mkPair (Fin.castAdd m ⟨p.1.1.1, h1⟩) (Fin.castAdd m ⟨p.1.2.1, h2⟩) := by
                  have h1eq : p.1.1 = Fin.castAdd m ⟨p.1.1.1, h1⟩ := by ext; simp
                  have h2eq : p.1.2 = Fin.castAdd m ⟨p.1.2.1, h2⟩ := by ext; simp
                  apply Subtype.ext; unfold mkPair
                  have hle : Fin.castAdd m (⟨p.1.1.1, h1⟩ : Fin 4) ≤ Fin.castAdd m ⟨p.1.2.1, h2⟩ := p.2
                  simp only [hle, ↓reduceDIte]; exact Prod.ext h1eq h2eq
                rw [hp_eq, hη_oldPair, mul_zero]
              · let d : Fin m := ⟨p.1.2.1 - 4, by omega⟩
                have hp_eq : p = mkPair (Fin.castAdd m ⟨p.1.1.1, h1⟩) (Fin.natAdd 4 d) := by
                  apply Subtype.ext; unfold mkPair
                  have hle : Fin.castAdd m (⟨p.1.1.1, h1⟩ : Fin 4) ≤ Fin.natAdd 4 d := by
                    simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]; omega
                  simp only [hle, ↓reduceDIte]
                  apply Prod.ext
                  · ext; simp
                  · ext; simp [d]; omega
                rw [hp_eq, hη_mixed, mul_zero]
            · have h2 : 4 ≤ p.1.2.1 := le_trans h1 p.2
              let c₁ : Fin m := ⟨p.1.1.1 - 4, by omega⟩
              let c₂ : Fin m := ⟨p.1.2.1 - 4, by omega⟩
              have hc1 : p.1.1 = Fin.natAdd 4 c₁ := by ext; simp [c₁]; omega
              have hc2 : p.1.2 = Fin.natAdd 4 c₂ := by ext; simp [c₂]; omega
              have hc_le : c₁ ≤ c₂ := by
                have := p.2; simp only [Fin.le_def, c₁, c₂] at this ⊢; omega
              by_cases hceq : c₁ = c₂
              · have hp_eq : p = mkPair (Fin.natAdd 4 c₁) (Fin.natAdd 4 c₁) := by
                  apply Subtype.ext; unfold mkPair; simp only [le_refl, ↓reduceDIte]
                  exact Prod.ext hc1 (hc2.trans (congrArg _ hceq.symm))
                rw [hp_eq, hη_diag, mul_zero]
              · have hclt : c₁ < c₂ := lt_of_le_of_ne hc_le hceq
                by_cases hmem1 : c₁ = a ∨ c₁ = b
                · by_cases hmem2 : c₂ = a ∨ c₂ = b
                  · have hpair : c₁ = a ∧ c₂ = b := by
                      rcases hmem1 with h1' | h1' <;> rcases hmem2 with h2' | h2'
                      · rw [h1', h2'] at hclt; exact absurd hclt (lt_irrefl _)
                      · exact ⟨h1', h2'⟩
                      · rw [h1', h2'] at hclt; exact absurd (lt_trans hclt hab) (lt_irrefl _)
                      · rw [h1', h2'] at hclt; exact absurd hclt (lt_irrefl _)
                    exfalso; apply hp
                    apply Subtype.ext; unfold pab mkPair
                    have hle : Fin.natAdd 4 a ≤ Fin.natAdd 4 b := by
                      show 4 + a.1 ≤ 4 + b.1; exact Nat.add_le_add_left hab.le 4
                    simp only [hle, ↓reduceDIte]
                    exact Prod.ext (hc1.trans (congrArg _ hpair.1)) (hc2.trans (congrArg _ hpair.2))
                  · simp only [substMat, Matrix.of_apply]; rw [hc2]; simp [piTwo, hmem2]
                · simp only [substMat, Matrix.of_apply]; rw [hc1]; simp [piTwo, hmem1]
          · intro h; exact (h (Finset.mem_univ pab)).elim
        have hzero_t : ∀ t : Fin 10, t ≠ 9 → ((cast quadrics)ᵀ *ᵥ c) t = 0 := by
          intro t ht
          rw [← congrFun hc t, hpi2_eval t]; simp [ht]
        have hc0 : c = 0 := quadrics_support_zero
          (hzero_t 0 (by decide)) (hzero_t 1 (by decide))
          (hzero_t 4 (by decide)) (hzero_t 7 (by decide))
        have h9 : (substMat (piTwo m a b) *ᵥ η) 9 = 0 := by
          rw [hc, hc0, Matrix.mulVec_zero]; rfl
        rw [hpi2_eval 9] at h9
        simpa [pab] using h9
      have hη_zero : η = 0 := by
        ext p
        rcases lt_or_ge p.1.1.1 4 with h1 | h1
        · rcases lt_or_ge p.1.2.1 4 with h2 | h2
          · have hp_eq : p = mkPair (Fin.castAdd m ⟨p.1.1.1, h1⟩) (Fin.castAdd m ⟨p.1.2.1, h2⟩) := by
              have h1eq : p.1.1 = Fin.castAdd m ⟨p.1.1.1, h1⟩ := by ext; simp
              have h2eq : p.1.2 = Fin.castAdd m ⟨p.1.2.1, h2⟩ := by ext; simp
              apply Subtype.ext; unfold mkPair
              have hle : Fin.castAdd m (⟨p.1.1.1, h1⟩ : Fin 4) ≤ Fin.castAdd m ⟨p.1.2.1, h2⟩ := p.2
              simp only [hle, ↓reduceDIte]; exact Prod.ext h1eq h2eq
            rw [hp_eq, hη_oldPair]; rfl
          · let d : Fin m := ⟨p.1.2.1 - 4, by omega⟩
            have hp_eq : p = mkPair (Fin.castAdd m ⟨p.1.1.1, h1⟩) (Fin.natAdd 4 d) := by
              apply Subtype.ext; unfold mkPair
              have hle : Fin.castAdd m (⟨p.1.1.1, h1⟩ : Fin 4) ≤ Fin.natAdd 4 d := by
                simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]; omega
              simp only [hle, ↓reduceDIte]
              apply Prod.ext
              · ext; simp
              · ext; simp [d]; omega
            rw [hp_eq, hη_mixed]; rfl
        · have h2 : 4 ≤ p.1.2.1 := le_trans h1 p.2
          let c₁ : Fin m := ⟨p.1.1.1 - 4, by omega⟩
          let c₂ : Fin m := ⟨p.1.2.1 - 4, by omega⟩
          have hc1 : p.1.1 = Fin.natAdd 4 c₁ := by ext; simp [c₁]; omega
          have hc2 : p.1.2 = Fin.natAdd 4 c₂ := by ext; simp [c₂]; omega
          have hc_le : c₁ ≤ c₂ := by
            have := p.2; simp only [Fin.le_def, c₁, c₂] at this ⊢; omega
          by_cases hceq : c₁ = c₂
          · have hp_eq : p = mkPair (Fin.natAdd 4 c₁) (Fin.natAdd 4 c₁) := by
              apply Subtype.ext; unfold mkPair; simp only [le_refl, ↓reduceDIte]
              exact Prod.ext hc1 (hc2.trans (congrArg _ hceq.symm))
            rw [hp_eq, hη_diag]; rfl
          · have hclt : c₁ < c₂ := lt_of_le_of_ne hc_le hceq
            have hp_eq : p = mkPair (Fin.natAdd 4 c₁) (Fin.natAdd 4 c₂) := by
              apply Subtype.ext; unfold mkPair
              have hle : Fin.natAdd 4 c₁ ≤ Fin.natAdd 4 c₂ := by
                show 4 + c₁.1 ≤ 4 + c₂.1; exact Nat.add_le_add_left hclt.le 4
              simp only [hle, ↓reduceDIte]; exact Prod.ext hc1 hc2
            rw [hp_eq, hη_newOff c₁ c₂ hclt]; rfl
      exact (sub_eq_zero.mp hη_zero).symm
    · rintro ⟨z, rfl⟩
      exact hann z
  -- Rank-nullity gives exact Janet–Cartan optimal rank `(4 + m) * (3 + m) / 2`!
  have hrank : (liftedGram m).rank = (4 + m) * (3 + m) / 2 := by
    have hbd := (liftedGram m).mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi, card_symPair] at hbd
    have hker_eq : LinearMap.ker (liftedGram m).mulVecLin =
        LinearMap.range ((liftedQuadrics m)ᵀ).mulVecLin := by
      ext u; exact hker u
    rw [hker_eq, LinearMap.finrank_range_of_inj (liftedQuadrics_inj m),
      Module.finrank_pi, Fintype.card_fin] at hbd
    have h2 : 2 * ((4 + m) * (4 + m + 1) / 2) = (4 + m) * (4 + m + 1) := by
      have hev : 2 ∣ (4 + m) * (4 + m + 1) := by
        simpa [mul_comm] using Nat.even_mul_succ_self (4 + m) |>.two_dvd
      exact Nat.mul_div_cancel' hev
    have h3 : 2 * ((4 + m) * (3 + m) / 2) = (4 + m) * (3 + m) := by
      have hev : 2 ∣ (4 + m) * (3 + m) := by
        simpa [show 4 + m = (3 + m) + 1 by omega, mul_comm] using
          Nat.even_mul_succ_self (3 + m) |>.two_dvd
      exact Nat.mul_div_cancel' hev
    have harith : (4 + m) * (4 + m + 1) = (4 + m) * (3 + m) + 2 * (4 + m) := by ring
    omega
  exact ⟨hflat, hpsd, liftedQuadrics_inj m, hker, hrank⟩

/-- Complex Jacobian matrix of the `4 + m` lifted quadrics (`q_0..q_3` plus `u_a² - x_3 u_a`). -/
def liftedJacobian (m : ℕ) (x : Fin (4 + m) → ℂ) : Mat (4 + m) (4 + m) ℂ :=
  Matrix.of fun i j =>
    ∑ r : Fin (4 + m), (if r = j then (2 : ℂ) else 1) *
      (liftedQuadrics m i (mkPair j r) : ℂ) * x r

/-- **Exact Block-Triangular Characteristic Polynomial Factorization** for ALL `n = 4 + m ≥ 4`:
`det(liftedJacobian m x) = det(jacobian x_old) * ∏ a : Fin m, (2 * x_{4+a} - x_3)`. -/
theorem liftedJacobian_det (m : ℕ) (x : Fin (4 + m) → ℂ) :
    (liftedJacobian m x).det =
      (jacobian (fun i : Fin 4 => x (Fin.castAdd m i))).det *
        ∏ a : Fin m, (2 * x (Fin.natAdd 4 a) - x (Fin.castAdd m 3)) := by
  let e : Fin (4 + m) ≃ Fin 4 ⊕ Fin m := finSumFinEquiv.symm
  let A : Matrix (Fin 4) (Fin 4) ℂ := jacobian (fun i => x (Fin.castAdd m i))
  let C : Matrix (Fin m) (Fin 4) ℂ := Matrix.of fun a j =>
    liftedJacobian m x (Fin.natAdd 4 a) (Fin.castAdd m j)
  let D : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.diagonal fun a => 2 * x (Fin.natAdd 4 a) - x (Fin.castAdd m 3)
  have hreindex : Matrix.reindex e e (liftedJacobian m x) = Matrix.fromBlocks A 0 C D := by
    ext r c
    rcases r with i | a <;> rcases c with j | b
    · -- Top-left `4 × 4` block = Long's `jacobian`
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.symm_symm,
        finSumFinEquiv_apply_left, Matrix.fromBlocks_apply₁₁, A, liftedJacobian, jacobian,
        Matrix.of_apply, Fin.sum_univ_add]
      have hnew0 : ∑ c : Fin m,
          (if Fin.natAdd 4 c = Fin.castAdd m j then (2 : ℂ) else 1) *
            (liftedQuadrics m (Fin.castAdd m i) (mkPair (Fin.castAdd m j) (Fin.natAdd 4 c)) : ℂ) *
            x (Fin.natAdd 4 c) = 0 :=
        Finset.sum_eq_zero fun c _ => by
          have hnone : toOldTen (mkPair (Fin.castAdd m j) (Fin.natAdd 4 c)) = none := by
            have hle : Fin.castAdd m j ≤ Fin.natAdd 4 c := by
              simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]; omega
            unfold toOldTen mkPair
            simp [hle, show ¬ (4 + c.1 < 4) by omega]
          simp [liftedQuadrics, hnone]
      rw [hnew0, add_zero]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hto : toOldTen (mkPair (Fin.castAdd m j) (Fin.castAdd m r)) = some (face j r) := by
        unfold toOldTen mkPair
        by_cases hjr : j ≤ r
        · have hle : Fin.castAdd m j ≤ Fin.castAdd m r := by
            show (Fin.castAdd m j).1 ≤ (Fin.castAdd m r).1; exact hjr
          simp [hle, j.isLt, r.isLt]
        · have hle : ¬ (Fin.castAdd m j ≤ Fin.castAdd m r) := fun h => hjr h
          simp [hle, j.isLt, r.isLt, face_symm]
      have hq : (liftedQuadrics m (Fin.castAdd m i) (mkPair (Fin.castAdd m j) (Fin.castAdd m r)) : ℂ) =
          (quadrics i (face j r) : ℂ) := by
        simp [liftedQuadrics, hto, cast]
      have heq_idx : (Fin.castAdd m r = Fin.castAdd m j) ↔ (r = j) :=
        ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => by rw [h]⟩
      simp only [hq, heq_idx]
    · -- Top-right `4 × m` block = `0`
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.symm_symm,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, liftedJacobian, Matrix.of_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hnone : toOldTen (mkPair (Fin.natAdd 4 b) r) = none := by
        unfold toOldTen mkPair
        by_cases hle : Fin.natAdd 4 b ≤ r
        · simp [hle, show ¬ (4 + b.1 < 4) by omega]
        · simp [hle, show ¬ (4 + b.1 < 4) by omega]
      simp [liftedQuadrics, hnone]
    · -- Bottom-left `m × 4` block = `C`
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, e, C]
    · -- Bottom-right `m × m` block = diagonal `2 * x_{4+a} - x_3`
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.symm_symm,
        finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₂, D, liftedJacobian, Matrix.of_apply]
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.diagonal_apply_eq, Fin.sum_univ_add]
        have h1 : ∑ r : Fin 4,
            (if Fin.castAdd m r = Fin.natAdd 4 a then (2 : ℂ) else 1) *
              (liftedQuadrics m (Fin.natAdd 4 a) (mkPair (Fin.natAdd 4 a) (Fin.castAdd m r)) : ℂ) *
              x (Fin.castAdd m r) = -x (Fin.castAdd m 3) := by
          rw [Finset.sum_eq_single (3 : Fin 4)]
          · have hne : Fin.castAdd m (3 : Fin 4) ≠ Fin.natAdd 4 a := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            have hne1' : mkPair (Fin.castAdd m 3) (Fin.natAdd 4 a) ≠ mkPair (Fin.natAdd 4 a) (Fin.natAdd 4 a) := by
              intro h
              have hle : Fin.castAdd m (3 : Fin 4) ≤ Fin.natAdd 4 a := by
                simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]; omega
              have := congrArg (fun p : SymPair (4 + m) => p.1.1.1) h
              simp [mkPair, hle] at this; omega
            rw [mkPair_symm (Fin.natAdd 4 a) (Fin.castAdd m 3)]
            simp [hne, liftedQuadrics, hne1']
          · intro r _ hr3
            have hne1 : mkPair (Fin.natAdd 4 a) (Fin.castAdd m r) ≠ mkPair (Fin.natAdd 4 a) (Fin.natAdd 4 a) := by
              intro h
              have hle : Fin.castAdd m r ≤ Fin.natAdd 4 a := by
                simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]; omega
              rw [mkPair_symm] at h
              have := congrArg (fun p : SymPair (4 + m) => p.1.1.1) h
              simp [mkPair, hle] at this; omega
            have hne2 : mkPair (Fin.natAdd 4 a) (Fin.castAdd m r) ≠ mkPair (Fin.castAdd m 3) (Fin.natAdd 4 a) := by
              intro h
              have hle1 : Fin.castAdd m r ≤ Fin.natAdd 4 a := by
                simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]; omega
              have hle2 : Fin.castAdd m (3 : Fin 4) ≤ Fin.natAdd 4 a := by
                simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]; omega
              rw [mkPair_symm (Fin.natAdd 4 a)] at h
              have := congrArg (fun p : SymPair (4 + m) => p.1.1.1) h
              simp [mkPair, hle1, hle2] at this
              exact hr3 (Fin.ext this)
            simp [liftedQuadrics, hne1, hne2]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h2 : ∑ c : Fin m,
            (if Fin.natAdd 4 c = Fin.natAdd 4 a then (2 : ℂ) else 1) *
              (liftedQuadrics m (Fin.natAdd 4 a) (mkPair (Fin.natAdd 4 a) (Fin.natAdd 4 c)) : ℂ) *
              x (Fin.natAdd 4 c) = 2 * x (Fin.natAdd 4 a) := by
          rw [Finset.sum_eq_single a]
          · simp [liftedQuadrics]
          · intro c _ hca
            have hne1 : mkPair (Fin.natAdd 4 a) (Fin.natAdd 4 c) ≠ mkPair (Fin.natAdd 4 a) (Fin.natAdd 4 a) := by
              intro h
              rcases lt_or_gt_of_ne hca with hlt | hlt
              · have hle : Fin.natAdd 4 c ≤ Fin.natAdd 4 a := by
                  show 4 + c.1 ≤ 4 + a.1; exact Nat.add_le_add_left hlt.le 4
                rw [mkPair_symm] at h
                have := congrArg (fun p : SymPair (4 + m) => p.1.1.1) h
                simp [mkPair, hle] at this; exact hca (Fin.ext this)
              · have hle : Fin.natAdd 4 a ≤ Fin.natAdd 4 c := by
                  show 4 + a.1 ≤ 4 + c.1; exact Nat.add_le_add_left hlt.le 4
                have := congrArg (fun p : SymPair (4 + m) => p.1.2.1) h
                simp [mkPair, hle] at this; exact hca (Fin.ext this)
            have hne2 : mkPair (Fin.natAdd 4 a) (Fin.natAdd 4 c) ≠ mkPair (Fin.castAdd m 3) (Fin.natAdd 4 a) := by
              intro h
              have hle2 : Fin.castAdd m (3 : Fin 4) ≤ Fin.natAdd 4 a := by
                simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]; omega
              have h1 : 4 ≤ (mkPair (Fin.natAdd 4 a) (Fin.natAdd 4 c)).1.1.1 := by
                unfold mkPair; split_ifs <;> simp
              have h2 : (mkPair (Fin.castAdd m 3) (Fin.natAdd 4 a)).1.1.1 = 3 := by simp [mkPair, hle2]
              rw [h, h2] at h1; omega
            simp [liftedQuadrics, hne1, hne2]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [h1, h2]; ring
      · simp only [Matrix.diagonal_apply_ne _ hab]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hne1 : mkPair (Fin.natAdd 4 b) r ≠ mkPair (Fin.natAdd 4 a) (Fin.natAdd 4 a) := by
          intro h
          have hmem : Fin.natAdd 4 b = (mkPair (Fin.natAdd 4 b) r).1.1 ∨
              Fin.natAdd 4 b = (mkPair (Fin.natAdd 4 b) r).1.2 := by
            unfold mkPair; split_ifs <;> simp
          rw [h] at hmem
          simp only [mkPair, le_refl, ↓reduceDIte] at hmem
          rcases hmem with h1 | h1 <;>
            exact hab (Fin.ext (by have := congrArg Fin.val h1; simp at this; omega))
        have hne2 : mkPair (Fin.natAdd 4 b) r ≠ mkPair (Fin.castAdd m 3) (Fin.natAdd 4 a) := by
          intro h
          have hle : Fin.castAdd m (3 : Fin 4) ≤ Fin.natAdd 4 a := by
            simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]; omega
          have hmem : Fin.natAdd 4 b = (mkPair (Fin.natAdd 4 b) r).1.1 ∨
              Fin.natAdd 4 b = (mkPair (Fin.natAdd 4 b) r).1.2 := by
            unfold mkPair; split_ifs <;> simp
          rw [h] at hmem
          simp only [mkPair, hle, ↓reduceDIte] at hmem
          rcases hmem with h1 | h1
          · have := congrArg Fin.val h1; simp at this; omega
          · exact hab (Fin.ext (by have := congrArg Fin.val h1; simp at this; omega))
        simp [liftedQuadrics, hne1, hne2]
  have hdet := Matrix.det_reindex_self e (liftedJacobian m x)
  rw [← hdet, hreindex, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal]

end Wave3.Long
