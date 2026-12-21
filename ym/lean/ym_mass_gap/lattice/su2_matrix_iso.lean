module

public import ym_mass_gap.lattice.wilson4_d
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

@[expose] public section

/-!
# Canonical Lie-Group & Haar-Measure Isomorphism `SU2 ≃ₜ* SU(2) ⊂ U(2)`

Establishes the exact topological-group, Lie-algebra, trace, and normalized Haar-measure
equivalence between the repository's unit-quaternion model `YMMassGap.SU2` (`S³ ⊂ ℝ⁴`) and
the standard `2 × 2` complex special unitary matrix group `SU(2) ⊂ U(2)` (matching the
`YangMills.GaugeGroup` interface of `OpenAI-YM-20261104`):

1. `su2ToMat (q : SU2) : Matrix (Fin 2) (Fin 2) ℂ`:
   `!![q₀ + i q₁, q₂ + i q₃; -q₂ + i q₃, q₀ - i q₁]`, proving exact multiplicativity,
   `su2ToMat q⁻¹ = (su2ToMat q)ᴴ`, unitarity, `det = 1`, and normalized trace
   `((su2ToMat q).trace).re / 2 = SU2.normTrace q`.
2. `su2EquivSpecialUnitary : SU2 ≃ₜ* Matrix.specialUnitaryGroup (Fin 2) ℂ` and
   `su2EquivSubgroup : SU2 ≃ₜ* su2Subgroup` (as a closed subgroup of `Matrix.unitaryGroup (Fin 2) ℂ`).
3. `su2LieAlgebra : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)` (traceless skew-Hermitian `2 × 2`
   matrices), proving:
   - `mem_su2LieAlgebra_iff_exp`: `X ∈ su2LieAlgebra ↔ ∀ t : ℝ, NormedSpace.exp (t • X) ∈ range su2Subgroup`,
   - `su2LieAlgebra_isSimple` (nonabelian real simplicity of `su(2)`).
4. `map_su2Haar_eq_haar`: for ANY Borel `[MeasurableSpace su2Subgroup] [BorelSpace su2Subgroup]`
   and ANY normalized Haar probability measure `haar` on `su2Subgroup`,
   `Measure.map su2EquivSubgroup su2Haar = haar` (and `MeasurePreserving su2EquivSubgroup su2Haar haar`).
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators Topology Matrix Matrix.Norms.Frobenius
open MeasureTheory Set Filter TopologicalSpace

namespace YMMassGap.SU2Matrix

private lemma mat2_ext {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  exact Fin.cases (Fin.cases h00 (fun j' => Fin.cases h01 (fun k => k.elim0) j') j)
    (fun i' => Fin.cases (Fin.cases h10 (fun j' => Fin.cases h11 (fun k => k.elim0) j') j)
      (fun k => k.elim0) i') i

/-! ## 1. Explicit Matrix Map `SU2 → Matrix (Fin 2) (Fin 2) ℂ` -/

/-- Canonical embedding of a unit quaternion `q : SU2` into `2 × 2` complex matrices:
`q ↦ !![q₀ + i q₁, q₂ + i q₃; -q₂ + i q₃, q₀ - i q₁]`. -/
def su2ToMat (q : SU2) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.1 0, q.1 1⟩, ⟨q.1 2, q.1 3⟩;
     ⟨-q.1 2, q.1 3⟩, ⟨q.1 0, -q.1 1⟩]

lemma su2ToMat_one : su2ToMat 1 = 1 := by
  have h0 : (1 : SU2).1 0 = 1 := rfl
  have h1 : (1 : SU2).1 1 = 0 := rfl
  have h2 : (1 : SU2).1 2 = 0 := rfl
  have h3 : (1 : SU2).1 3 = 0 := rfl
  apply mat2_ext <;> apply Complex.ext <;> simp [su2ToMat, h0, h1, h2, h3]

lemma su2ToMat_mul (p q : SU2) : su2ToMat (p * q) = su2ToMat p * su2ToMat q := by
  have h0 : (p * q).1 0 = p.1 0 * q.1 0 - p.1 1 * q.1 1 - p.1 2 * q.1 2 - p.1 3 * q.1 3 := rfl
  have h1 : (p * q).1 1 = p.1 0 * q.1 1 + p.1 1 * q.1 0 + p.1 2 * q.1 3 - p.1 3 * q.1 2 := rfl
  have h2 : (p * q).1 2 = p.1 0 * q.1 2 - p.1 1 * q.1 3 + p.1 2 * q.1 0 + p.1 3 * q.1 1 := rfl
  have h3 : (p * q).1 3 = p.1 0 * q.1 3 + p.1 1 * q.1 2 - p.1 2 * q.1 1 + p.1 3 * q.1 0 := rfl
  apply mat2_ext <;> apply Complex.ext <;>
    simp only [su2ToMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, h0, h1, h2, h3] <;>
    ring

lemma su2ToMat_inv (q : SU2) : su2ToMat q⁻¹ = (su2ToMat q)ᴴ := by
  have h0 : (q⁻¹).1 0 = q.1 0 := rfl
  have h1 : (q⁻¹).1 1 = -q.1 1 := rfl
  have h2 : (q⁻¹).1 2 = -q.1 2 := rfl
  have h3 : (q⁻¹).1 3 = -q.1 3 := rfl
  apply mat2_ext <;> apply Complex.ext <;>
    simp [su2ToMat, Matrix.conjTranspose_apply, h0, h1, h2, h3]

lemma su2ToMat_mem_unitaryGroup (q : SU2) : su2ToMat q ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change su2ToMat q * (su2ToMat q)ᴴ = 1
  rw [← su2ToMat_inv, ← su2ToMat_mul, mul_inv_cancel, su2ToMat_one]

lemma su2ToMat_det (q : SU2) : (su2ToMat q).det = 1 := by
  rw [Matrix.det_fin_two]
  have hq := q.2
  apply Complex.ext <;> simp [su2ToMat] <;> linarith

lemma su2ToMat_mem_specialUnitaryGroup (q : SU2) :
    su2ToMat q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  Matrix.mem_specialUnitaryGroup_iff.mpr ⟨su2ToMat_mem_unitaryGroup q, su2ToMat_det q⟩

lemma su2ToMat_trace (q : SU2) :
    (su2ToMat q).trace = ((2 * SU2.normTrace q : ℝ) : ℂ) := by
  rw [Matrix.trace_fin_two]
  apply Complex.ext
  · simp [su2ToMat, SU2.normTrace]; ring
  · simp [su2ToMat]

lemma su2ToMat_trace_re_div_two (q : SU2) :
    ((su2ToMat q).trace).re / 2 = SU2.normTrace q := by
  rw [su2ToMat_trace, Complex.ofReal_re]
  ring

private lemma continuous_complex_mk {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => (⟨f x, g x⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

lemma continuous_su2ToMat : Continuous su2ToMat := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hc : ∀ k : Fin 4, Continuous (fun q : SU2 => q.1 k) := continuous_su2_coord
  fin_cases i <;> fin_cases j
  · exact continuous_complex_mk (hc 0) (hc 1)
  · exact continuous_complex_mk (hc 2) (hc 3)
  · exact continuous_complex_mk (hc 2).neg (hc 3)
  · exact continuous_complex_mk (hc 0) (hc 1).neg

/-! ## 2. Exact Inverse on `SU(2)` Matrices & Topological Group Isomorphism -/

lemma specialUnitary_fin_two_entries {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : A.det = 1) :
    A 1 1 = star (A 0 0) ∧ A 1 0 = -star (A 0 1) ∧
    (A 0 0).re ^ 2 + (A 0 0).im ^ 2 + (A 0 1).re ^ 2 + (A 0 1).im ^ 2 = 1 := by
  have hright : A * Aᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hleft : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  let adjA : Matrix (Fin 2) (Fin 2) ℂ := !![A 1 1, -A 0 1; -A 1 0, A 0 0]
  have hadj_mul : A * adjA = 1 := by
    have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
    apply mat2_ext <;>
      simp only [adjA, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    · linear_combination hd
    · ring
    · ring
    · linear_combination hd
  have hH_eq : Aᴴ = adjA := by
    calc Aᴴ = Aᴴ * 1 := (Matrix.mul_one _).symm
      _ = Aᴴ * (A * adjA) := by rw [hadj_mul]
      _ = (Aᴴ * A) * adjA := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * adjA := by rw [hleft]
      _ = adjA := Matrix.one_mul _
  have h11 : A 1 1 = star (A 0 0) := by
    have h00 := congrFun (congrFun hH_eq 0) 0
    simpa [adjA, Matrix.conjTranspose_apply] using h00.symm
  have h10 : A 1 0 = -star (A 0 1) := by
    have h10' := congrFun (congrFun hH_eq 1) 0
    have h10'' : star (A 0 1) = -A 1 0 := by simpa [adjA, Matrix.conjTranspose_apply] using h10'
    linear_combination h10''
  have hnorm : (A 0 0).re ^ 2 + (A 0 0).im ^ 2 + (A 0 1).re ^ 2 + (A 0 1).im ^ 2 = 1 := by
    have h00 := congrArg Complex.re (congrFun (congrFun hright 0) 0)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, Complex.one_re, Complex.add_re, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im] at h00
    nlinarith
  exact ⟨h11, h10, hnorm⟩

/-- Extract the unit quaternion `SU2` from any `2 × 2` special unitary matrix. -/
def matToSU2 (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : A.det = 1) : SU2 :=
  ⟨fun
    | 0 => (A 0 0).re
    | 1 => (A 0 0).im
    | 2 => (A 0 1).re
    | 3 => (A 0 1).im,
    (specialUnitary_fin_two_entries hU hdet).2.2⟩

lemma su2ToMat_matToSU2 (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : A.det = 1) :
    su2ToMat (matToSU2 A hU hdet) = A := by
  obtain ⟨h11, h10, _⟩ := specialUnitary_fin_two_entries hU hdet
  apply mat2_ext <;> apply Complex.ext <;>
    simp [su2ToMat, matToSU2, h11, h10]

lemma matToSU2_su2ToMat (q : SU2) :
    matToSU2 (su2ToMat q) (su2ToMat_mem_unitaryGroup q) (su2ToMat_det q) = q := by
  apply Subtype.ext
  funext k
  fin_cases k <;> simp [matToSU2, su2ToMat]

/-- Closed subgroup `SU(2) ≤ U(2)` matching `YangMills.GaugeGroup.image` for `n = 1`. -/
def su2Subgroup : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) where
  carrier := {U | U.1.det = 1}
  mul_mem' {A B} hA hB := by
    change (A.1 * B.1).det = 1
    rw [Matrix.det_mul, hA, hB, mul_one]
  one_mem' := by
    change (1 : Matrix (Fin 2) (Fin 2) ℂ).det = 1
    exact Matrix.det_one
  inv_mem' {A} hA := by
    have hmul : (A⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ).1 * A.1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel A)
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, hA, mul_one, Matrix.det_one] at hdet
    exact hdet

private lemma continuous_mat_entry (i j : Fin 2) :
    Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) :=
  (continuous_apply j).comp (continuous_apply i)

lemma isClosed_su2Subgroup :
    IsClosed (su2Subgroup : Set (Matrix.unitaryGroup (Fin 2) ℂ)) := by
  have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin 2) ℂ => U.1.det) :=
    (continuous_id.matrix_det).comp continuous_subtypeVal
  exact isClosed_eq hcont continuous_const

/-- Continuous group isomorphism `SU2 ≃ₜ* Matrix.specialUnitaryGroup (Fin 2) ℂ`. -/
def su2EquivSpecialUnitary : SU2 ≃ₜ* Matrix.specialUnitaryGroup (Fin 2) ℂ where
  toFun q := ⟨su2ToMat q, su2ToMat_mem_specialUnitaryGroup q⟩
  invFun U := matToSU2 U.1 (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
    (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2
  left_inv q := matToSU2_su2ToMat q
  right_inv U := Subtype.ext (su2ToMat_matToSU2 U.1
    (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
    (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2)
  map_mul' p q := Subtype.ext (su2ToMat_mul p q)
  continuous_toFun := continuous_su2ToMat.subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    have h00 : Continuous (fun U : Matrix.specialUnitaryGroup (Fin 2) ℂ => U.1 0 0) :=
      (continuous_mat_entry 0 0).comp continuous_subtypeVal
    have h01 : Continuous (fun U : Matrix.specialUnitaryGroup (Fin 2) ℂ => U.1 0 1) :=
      (continuous_mat_entry 0 1).comp continuous_subtypeVal
    fin_cases k
    · exact Complex.continuous_re.comp h00
    · exact Complex.continuous_im.comp h00
    · exact Complex.continuous_re.comp h01
    · exact Complex.continuous_im.comp h01

/-- Continuous group isomorphism `SU2 ≃ₜ* su2Subgroup` (into the subgroup of `U(2)`). -/
def su2EquivSubgroup : SU2 ≃ₜ* su2Subgroup where
  toFun q := ⟨⟨su2ToMat q, su2ToMat_mem_unitaryGroup q⟩, su2ToMat_det q⟩
  invFun U := matToSU2 U.1.1 U.1.2 U.2
  left_inv q := matToSU2_su2ToMat q
  right_inv U := Subtype.ext (Subtype.ext (su2ToMat_matToSU2 U.1.1 U.1.2 U.2))
  map_mul' p q := Subtype.ext (Subtype.ext (su2ToMat_mul p q))
  continuous_toFun := (continuous_su2ToMat.subtype_mk _).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    have hval : Continuous (fun U : su2Subgroup => U.1.1) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    have h00 : Continuous (fun U : su2Subgroup => U.1.1 0 0) :=
      (continuous_mat_entry 0 0).comp hval
    have h01 : Continuous (fun U : su2Subgroup => U.1.1 0 1) :=
      (continuous_mat_entry 0 1).comp hval
    fin_cases k
    · exact Complex.continuous_re.comp h00
    · exact Complex.continuous_im.comp h00
    · exact Complex.continuous_re.comp h01
    · exact Complex.continuous_im.comp h01

@[simp]
lemma su2EquivSubgroup_val (q : SU2) :
    ((su2EquivSubgroup q).1 : Matrix (Fin 2) (Fin 2) ℂ) = su2ToMat q := rfl

lemma su2EquivSubgroup_trace_re_div_two (q : SU2) :
    (((su2EquivSubgroup q).1.1.trace).re) / 2 = SU2.normTrace q :=
  su2ToMat_trace_re_div_two q

instance : CompactSpace su2Subgroup :=
  su2EquivSubgroup.toHomeomorph.compactSpace

instance : SecondCountableTopology su2Subgroup :=
  su2EquivSubgroup.symm.toHomeomorph.isInducing.secondCountableTopology

/-! ## 3. Lie Algebra `su(2)`, Matrix Exponential Generation, and Simplicity -/

/-- The real Lie algebra `su(2)` of traceless skew-Hermitian `2 × 2` complex matrices. -/
def su2LieAlgebra : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {X | Xᴴ = -X ∧ X.trace = 0}
  add_mem' {X Y} hX hY := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_add, hX.1, hY.1, neg_add]
    · rw [Matrix.trace_add, hX.2, hY.2, add_zero]
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c {X} hX := by
    refine ⟨?_, ?_⟩
    · ext i j
      have hij := congrFun (congrFun hX.1 i) j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply,
        Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal] at hij ⊢
      rw [hij]; ring
    · rw [Matrix.trace_smul, hX.2, smul_zero]

private lemma mem_su2LieAlgebra_entries {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ su2LieAlgebra) :
    (X 0 0).re = 0 ∧ X 1 1 = -X 0 0 ∧ X 1 0 = -star (X 0 1) := by
  have hskew : Xᴴ = -X := hX.1
  have htr : X 0 0 + X 1 1 = 0 := by simpa [Matrix.trace_fin_two] using hX.2
  have h00 := congrArg Complex.re (congrFun (congrFun hskew 0) 0)
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply,
    Complex.star_def, Complex.conj_re, Complex.neg_re] at h00
  have h11 : X 1 1 = -X 0 0 := eq_neg_of_add_eq_zero_right htr
  have h10' := congrFun (congrFun hskew 0) 1
  have h10 : X 1 0 = -star (X 0 1) := by
    have h' : star (X 1 0) = -X 0 1 := by simpa [Matrix.conjTranspose_apply] using h10'
    have hs := congrArg star h'
    simpa [star_neg] using hs
  exact ⟨by linarith, h11, h10⟩

private lemma su2LieAlgebra_sq {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2LieAlgebra) :
    let x1 := (X 0 0).im
    let x2 := (X 0 1).re
    let x3 := (X 0 1).im
    X * X = (-(x1 ^ 2 + x2 ^ 2 + x3 ^ 2) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨h00re, h11, h10⟩ := mem_su2LieAlgebra_entries hX
  apply mat2_ext <;> apply Complex.ext <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      h11, h10, Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im, h00re] <;>
    ring

/-- Polymorphic Rodrigues formula in any complete real normed algebra:
if `X² = -r² · 1` with `r > 0`, then `exp (t • X) = cos (t r) • 1 + (sin (t r) / r) • X`. -/
private lemma exp_smul_eq_cos_sin_of_sq {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {X : 𝔸} {r : ℝ} (hr : 0 < r)
    (hXsq : X * X = (-(r ^ 2) : ℝ) • (1 : 𝔸)) (t : ℝ) :
    NormedSpace.exp (t • X) = Real.cos (t * r) • (1 : 𝔸) + (Real.sin (t * r) / r) • X := by
  let γ : ℝ → 𝔸 := fun u => Real.cos (u * r) • (1 : 𝔸) + (Real.sin (u * r) / r) • X
  have hγ_deriv : ∀ u : ℝ, HasDerivAt γ (γ u * X) u := fun u => by
    have hlin : HasDerivAt (fun s : ℝ => s * r) r u := by
      simpa using (hasDerivAt_id u).mul_const r
    have h1 : HasDerivAt (fun s : ℝ => Real.cos (s * r)) (-Real.sin (u * r) * r) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (u * r)).comp u hlin
    have h2 : HasDerivAt (fun s : ℝ => Real.sin (s * r) / r) (Real.cos (u * r)) u := by
      have hs : HasDerivAt (fun s : ℝ => Real.sin (s * r) / r) (Real.cos (u * r) * r / r) u := by
        simpa [Function.comp_def] using ((Real.hasDerivAt_sin (u * r)).comp u hlin).div_const r
      have hcoef : Real.cos (u * r) * r / r = Real.cos (u * r) := by field_simp [hr.ne']
      rwa [hcoef] at hs
    have hsum := (h1.smul_const (1 : 𝔸)).add (h2.smul_const X)
    have hrhs : (-Real.sin (u * r) * r) • (1 : 𝔸) + Real.cos (u * r) • X = γ u * X := by
      dsimp only [γ]
      rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hXsq, smul_smul, add_comm]
      congr 1; congr 1; field_simp [hr.ne']
    rwa [hrhs] at hsum
  let ψ : ℝ → 𝔸 := fun u => NormedSpace.exp ((-u) • X) * γ u
  have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ 0 u := fun u => by
    have hexp0 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • (-X)))
        (NormedSpace.exp (u • (-X)) * (-X)) u := hasDerivAt_exp_smul_const (-X) u
    have hfun : (fun s : ℝ => NormedSpace.exp (s • (-X))) =
        (fun s : ℝ => NormedSpace.exp ((-s) • X)) := by funext s; rw [smul_neg, neg_smul]
    have hval : NormedSpace.exp (u • (-X)) * (-X) = -(NormedSpace.exp ((-u) • X) * X) := by
      rw [smul_neg, ← neg_smul, mul_neg]
    rw [hfun, hval] at hexp0
    have hprod := hexp0.mul (hγ_deriv u)
    have hcomm : X * γ u = γ u * X := by
      dsimp only [γ]
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
        mul_smul_comm, smul_mul_assoc]
    have hzero : -(NormedSpace.exp ((-u) • X) * X) * γ u +
        NormedSpace.exp ((-u) • X) * (γ u * X) = 0 := by
      rw [neg_mul, mul_assoc, hcomm, ← mul_assoc, neg_add_cancel]
    rwa [hzero] at hprod
  have hψ_const : ψ t = ψ 0 :=
    is_const_of_deriv_eq_zero (fun u => (hψ_deriv u).differentiableAt)
      (fun u => (hψ_deriv u).deriv) t 0
  have hψ0 : ψ 0 = 1 := by simp [ψ, γ, NormedSpace.exp_zero]
  have hcomm : Commute (t • X) ((-t) • X) := by
    rw [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_comm]
  have hadd := NormedSpace.exp_add_of_commute hcomm
  calc NormedSpace.exp (t • X) = NormedSpace.exp (t • X) * 1 := (mul_one _).symm
    _ = NormedSpace.exp (t • X) * ψ t := by rw [hψ_const, hψ0]
    _ = (NormedSpace.exp (t • X) * NormedSpace.exp ((-t) • X)) * γ t := by
          dsimp only [ψ]; rw [mul_assoc]
    _ = NormedSpace.exp (t • X + (-t) • X) * γ t := by rw [← hadd]
    _ = γ t := by rw [← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, one_mul]

private lemma linear_hasDerivAt_exp {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] (L : 𝔸 →ₗ[ℝ] ℂ) (X : 𝔸) :
    HasDerivAt (fun t : ℝ => L (NormedSpace.exp (t • X))) (L X) 0 := by
  have hexp : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa [zero_smul, NormedSpace.exp_zero] using hasDerivAt_exp_smul_const X (0 : ℝ)
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hexp

private lemma entry_hasDerivAt_exp (X : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) i j) (X i j) 0 :=
  linear_hasDerivAt_exp
    { toFun := fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } X

private lemma su2LieAlgebra_exp_mem_range {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ su2LieAlgebra) (t : ℝ) :
    NormedSpace.exp (t • X) ∈
      Set.range (fun u : su2Subgroup => (u.1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  obtain ⟨h00re, h11, h10⟩ := mem_su2LieAlgebra_entries hX
  set x1 : ℝ := (X 0 0).im
  set x2 : ℝ := (X 0 1).re
  set x3 : ℝ := (X 0 1).im
  set rsq : ℝ := x1 ^ 2 + x2 ^ 2 + x3 ^ 2
  set r : ℝ := Real.sqrt rsq
  have hrsq_nn : 0 ≤ rsq := by positivity
  by_cases hr : r = 0
  · have hrsq0 : rsq = 0 := by
      have := Real.sq_sqrt hrsq_nn
      nlinarith
    have hx1 : x1 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]
    have hx2 : x2 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]
    have hx3 : x3 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]
    have hX0 : X = 0 := by
      apply mat2_ext <;> apply Complex.ext <;>
        simp [h11, h10, h00re, x1, x2, x3] at hx1 hx2 hx3 ⊢ <;> linarith
    refine ⟨1, ?_⟩
    simp [hX0, NormedSpace.exp_zero]
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    have hr_sq : r ^ 2 = rsq := Real.sq_sqrt hrsq_nn
    have hXsq : X * X = (-(r ^ 2) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hr_sq]; exact su2LieAlgebra_sq hX
    have hexp_eq : NormedSpace.exp (t • X) =
        Real.cos (t * r) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sin (t * r) / r) • X :=
      exp_smul_eq_cos_sin_of_sq hr_pos hXsq t
    let q : SU2 :=
      ⟨fun
        | 0 => Real.cos (t * r)
        | 1 => (Real.sin (t * r) / r) * x1
        | 2 => (Real.sin (t * r) / r) * x2
        | 3 => (Real.sin (t * r) / r) * x3, by
        have hcs := Real.cos_sq_add_sin_sq (t * r)
        have hsum : ((Real.sin (t * r) / r) * x1) ^ 2 + ((Real.sin (t * r) / r) * x2) ^ 2 +
            ((Real.sin (t * r) / r) * x3) ^ 2 = Real.sin (t * r) ^ 2 := by
          have hfac : ((Real.sin (t * r) / r) * x1) ^ 2 + ((Real.sin (t * r) / r) * x2) ^ 2 +
              ((Real.sin (t * r) / r) * x3) ^ 2 = (Real.sin (t * r) ^ 2 / r ^ 2) * rsq := by
            dsimp only [rsq]; ring
          rw [hfac, ← hr_sq]
          field_simp [hr_pos.ne']
        linarith⟩
    refine ⟨su2EquivSubgroup q, ?_⟩
    change su2ToMat q = NormedSpace.exp (t • X)
    refine Eq.trans ?_ hexp_eq.symm
    apply mat2_ext <;> apply Complex.ext <;>
      simp only [su2ToMat, q, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        h11, h10, Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
        Complex.zero_re, Complex.zero_im, h00re, x1, x2, x3] <;>
      ring

/-- Exact Lie-algebra generation characterization matching `YangMills.GaugeGroup.generates`. -/
theorem mem_su2LieAlgebra_iff_exp (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X ∈ su2LieAlgebra ↔
      ∀ t : ℝ, NormedSpace.exp (t • X) ∈
        Set.range (fun u : su2Subgroup => (u.1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  constructor
  · exact su2LieAlgebra_exp_mem_range
  · intro hgen
    have hunit : ∀ t : ℝ, (NormedSpace.exp (t • X))ᴴ * NormedSpace.exp (t • X) = 1 := fun t => by
      obtain ⟨u, hu⟩ := hgen t
      rw [← hu]
      exact Matrix.mem_unitaryGroup_iff'.mp u.1.2
    have hdet : ∀ t : ℝ, (NormedSpace.exp (t • X)).det = 1 := fun t => by
      obtain ⟨u, hu⟩ := hgen t
      rw [← hu]
      exact u.2
    have hA0 : ∀ i j : Fin 2, NormedSpace.exp ((0 : ℝ) • X) i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j :=
      fun i j => by simp [NormedSpace.exp_zero]
    have htr : X.trace = 0 := by
      have hsub := ((entry_hasDerivAt_exp X 0 0).mul (entry_hasDerivAt_exp X 1 1)).sub
        ((entry_hasDerivAt_exp X 0 1).mul (entry_hasDerivAt_exp X 1 0))
      have hconst := (hasDerivAt_const (0 : ℝ) (1 : ℂ)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by
          change NormedSpace.exp (t • X) 0 0 * NormedSpace.exp (t • X) 1 1 -
            NormedSpace.exp (t • X) 0 1 * NormedSpace.exp (t • X) 1 0 = 1
          simpa [Matrix.det_fin_two] using hdet t)
      have huniq := hsub.unique hconst
      rw [hA0 0 0, hA0 1 1, hA0 0 1, hA0 1 0] at huniq
      simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        mul_one, one_mul, mul_zero, zero_mul, add_zero, sub_zero] at huniq
      simpa [Matrix.trace_fin_two] using huniq
    have hskew_at : ∀ i j : Fin 2,
        star (X 0 i) * (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 j +
          star ((1 : Matrix (Fin 2) (Fin 2) ℂ) 0 i) * X 0 j +
        (star (X 1 i) * (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 j +
          star ((1 : Matrix (Fin 2) (Fin 2) ℂ) 1 i) * X 1 j) = 0 := fun i j => by
      have hconj : ∀ k : Fin 2,
          HasDerivAt (fun t : ℝ => star (NormedSpace.exp (t • X) k i)) (star (X k i)) 0 := fun k =>
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
          (entry_hasDerivAt_exp X k i)
      have hsum := ((hconj 0).mul (entry_hasDerivAt_exp X 0 j)).add
        ((hconj 1).mul (entry_hasDerivAt_exp X 1 j))
      have hconst := (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by
          change star (NormedSpace.exp (t • X) 0 i) * NormedSpace.exp (t • X) 0 j +
            star (NormedSpace.exp (t • X) 1 i) * NormedSpace.exp (t • X) 1 j =
            (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
          have hij := congrFun (congrFun (hunit t) i) j
          simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using hij)
      have huniq := hsum.unique hconst
      rw [hA0 0 i, hA0 0 j, hA0 1 i, hA0 1 j] at huniq
      exact huniq
    have hskew : Xᴴ = -X := by
      have h01_ne : (0 : Fin 2) ≠ 1 := by decide
      have h10_ne : (1 : Fin 2) ≠ 0 := by decide
      apply mat2_ext
      · have h := hskew_at 0 0
        simp only [Matrix.one_apply_eq, Matrix.one_apply_ne h10_ne,
          star_one, star_zero, mul_one, one_mul, mul_zero, zero_mul, add_zero] at h
        exact eq_neg_of_add_eq_zero_left h
      · have h := hskew_at 0 1
        simp only [Matrix.one_apply_eq, Matrix.one_apply_ne h01_ne, Matrix.one_apply_ne h10_ne,
          star_one, star_zero, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add] at h
        exact eq_neg_of_add_eq_zero_right h
      · have h := hskew_at 1 0
        simp only [Matrix.one_apply_eq, Matrix.one_apply_ne h01_ne, Matrix.one_apply_ne h10_ne,
          star_one, star_zero, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add] at h
        exact eq_neg_of_add_eq_zero_left h
      · have h := hskew_at 1 1
        simp only [Matrix.one_apply_eq, Matrix.one_apply_ne h01_ne,
          star_one, star_zero, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add] at h
        exact eq_neg_of_add_eq_zero_left h
    exact ⟨hskew, htr⟩

/-- Standard basis generators `E₁, E₂, E₃ ∈ su2LieAlgebra` satisfying `[E₁, E₂] = 2 E₃`, etc. -/
def su2Gen1 : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
def su2Gen2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
def su2Gen3 : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]

lemma su2Gen1_mem : su2Gen1 ∈ su2LieAlgebra := by
  refine ⟨?_, ?_⟩
  · apply mat2_ext <;> apply Complex.ext <;> simp [su2Gen1]
  · rw [Matrix.trace_fin_two]; simp [su2Gen1]

lemma su2Gen2_mem : su2Gen2 ∈ su2LieAlgebra := by
  refine ⟨?_, ?_⟩
  · apply mat2_ext <;> apply Complex.ext <;> simp [su2Gen2]
  · rw [Matrix.trace_fin_two]; simp [su2Gen2]

lemma su2Gen3_mem : su2Gen3 ∈ su2LieAlgebra := by
  refine ⟨?_, ?_⟩
  · apply mat2_ext <;> apply Complex.ext <;> simp [su2Gen3]
  · rw [Matrix.trace_fin_two]; simp [su2Gen3]

private lemma bracket_gen1_gen2 : su2Gen1 * su2Gen2 - su2Gen2 * su2Gen1 = (2 : ℝ) • su2Gen3 := by
  apply mat2_ext <;> apply Complex.ext <;>
    simp [su2Gen1, su2Gen2, su2Gen3, Complex.real_smul] <;> ring

private lemma bracket_gen2_gen3 : su2Gen2 * su2Gen3 - su2Gen3 * su2Gen2 = (2 : ℝ) • su2Gen1 := by
  apply mat2_ext <;> apply Complex.ext <;>
    simp [su2Gen1, su2Gen2, su2Gen3, Complex.real_smul] <;> ring

private lemma bracket_gen3_gen1 : su2Gen3 * su2Gen1 - su2Gen1 * su2Gen3 = (2 : ℝ) • su2Gen2 := by
  apply mat2_ext <;> apply Complex.ext <;>
    simp [su2Gen1, su2Gen2, su2Gen3, Complex.real_smul] <;> ring

private lemma ad_sq_gen1 {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Y ∈ su2LieAlgebra) :
    (4 : ℝ) • Y + (su2Gen1 * (su2Gen1 * Y - Y * su2Gen1) -
      (su2Gen1 * Y - Y * su2Gen1) * su2Gen1) = (4 * (Y 0 0).im) • su2Gen1 := by
  obtain ⟨h00re, h11, h10⟩ := mem_su2LieAlgebra_entries hY
  apply mat2_ext <;> apply Complex.ext <;>
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, su2Gen1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, h11, h10, Complex.real_smul,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, h00re] <;>
    ring

private lemma ad_sq_gen2 {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Y ∈ su2LieAlgebra) :
    (4 : ℝ) • Y + (su2Gen2 * (su2Gen2 * Y - Y * su2Gen2) -
      (su2Gen2 * Y - Y * su2Gen2) * su2Gen2) = (4 * (Y 0 1).re) • su2Gen2 := by
  obtain ⟨h00re, h11, h10⟩ := mem_su2LieAlgebra_entries hY
  apply mat2_ext <;> apply Complex.ext <;>
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, su2Gen2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, h11, h10, Complex.real_smul,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im, h00re] <;>
    ring

private lemma ad_sq_gen3 {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Y ∈ su2LieAlgebra) :
    (4 : ℝ) • Y + (su2Gen3 * (su2Gen3 * Y - Y * su2Gen3) -
      (su2Gen3 * Y - Y * su2Gen3) * su2Gen3) = (4 * (Y 0 1).im) • su2Gen3 := by
  obtain ⟨h00re, h11, h10⟩ := mem_su2LieAlgebra_entries hY
  apply mat2_ext <;> apply Complex.ext <;>
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, su2Gen3, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, h11, h10, Complex.real_smul,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, h00re] <;>
    ring

/-- Real simplicity (including nonabelianness) of `su2LieAlgebra`, matching
`YangMills.GaugeGroup.IsSimple`. -/
theorem su2LieAlgebra_isSimple :
    (∃ X ∈ su2LieAlgebra, ∃ Y ∈ su2LieAlgebra, X * Y - Y * X ≠ 0) ∧
    ∀ ideal : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ),
      ideal ≤ su2LieAlgebra →
      (∀ X ∈ su2LieAlgebra, ∀ Y ∈ ideal, X * Y - Y * X ∈ ideal) →
      ideal = ⊥ ∨ ideal = su2LieAlgebra := by
  constructor
  · refine ⟨su2Gen1, su2Gen1_mem, su2Gen2, su2Gen2_mem, fun h => ?_⟩
    rw [bracket_gen1_gen2] at h
    have h01 := congrArg Complex.im (congrFun (congrFun h 0) 1)
    simp [su2Gen3, Complex.real_smul] at h01
  · intro ideal hle hideal
    by_cases hbot : ideal = ⊥
    · exact Or.inl hbot
    · right
      have hex : ∃ Y ∈ ideal, Y ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hbot
        ext Y
        simp only [Submodule.mem_bot]
        exact ⟨hall Y, fun hY => hY ▸ ideal.zero_mem⟩
      obtain ⟨Y, hY_mem, hY_ne⟩ := hex
      have hY_lie : Y ∈ su2LieAlgebra := hle hY_mem
      have hdecomp : ∀ Z ∈ su2LieAlgebra,
          Z = (Z 0 0).im • su2Gen1 + (Z 0 1).re • su2Gen2 + (Z 0 1).im • su2Gen3 := fun Z hZ => by
        obtain ⟨hz00, hz11, hz10⟩ := mem_su2LieAlgebra_entries hZ
        apply mat2_ext <;> apply Complex.ext <;>
          simp [su2Gen1, su2Gen2, su2Gen3, hz00, hz11, hz10, Complex.real_smul]
      have htop_of_g1 : su2Gen1 ∈ ideal → ideal = su2LieAlgebra := fun hg1 => by
        have hg2 : su2Gen2 ∈ ideal := by
          have h := hideal su2Gen3 su2Gen3_mem su2Gen1 hg1
          rw [bracket_gen3_gen1] at h
          simpa [smul_smul] using ideal.smul_mem ((2 : ℝ)⁻¹) h
        have hg3 : su2Gen3 ∈ ideal := by
          have h := hideal su2Gen1 su2Gen1_mem su2Gen2 hg2
          rw [bracket_gen1_gen2] at h
          simpa [smul_smul] using ideal.smul_mem ((2 : ℝ)⁻¹) h
        apply le_antisymm hle
        intro Z hZ
        rw [hdecomp Z hZ]
        exact ideal.add_mem (ideal.add_mem (ideal.smul_mem _ hg1) (ideal.smul_mem _ hg2))
          (ideal.smul_mem _ hg3)
      have htop_of_g2 : su2Gen2 ∈ ideal → ideal = su2LieAlgebra := fun hg2 => by
        have hg3 : su2Gen3 ∈ ideal := by
          have h := hideal su2Gen1 su2Gen1_mem su2Gen2 hg2
          rw [bracket_gen1_gen2] at h
          simpa [smul_smul] using ideal.smul_mem ((2 : ℝ)⁻¹) h
        have hg1 : su2Gen1 ∈ ideal := by
          have h := hideal su2Gen2 su2Gen2_mem su2Gen3 hg3
          rw [bracket_gen2_gen3] at h
          simpa [smul_smul] using ideal.smul_mem ((2 : ℝ)⁻¹) h
        exact htop_of_g1 hg1
      have htop_of_g3 : su2Gen3 ∈ ideal → ideal = su2LieAlgebra := fun hg3 => by
        have hg2 : su2Gen2 ∈ ideal := by
          have h := hideal su2Gen1 su2Gen1_mem su2Gen3 hg3
          have hneg : su2Gen1 * su2Gen3 - su2Gen3 * su2Gen1 = (-2 : ℝ) • su2Gen2 := by
            have := bracket_gen3_gen1
            rw [← neg_sub, this, neg_smul]
          rw [hneg] at h
          simpa [smul_smul] using ideal.smul_mem ((-2 : ℝ)⁻¹) h
        exact htop_of_g2 hg2
      have hne_coord : (Y 0 0).im ≠ 0 ∨ (Y 0 1).re ≠ 0 ∨ (Y 0 1).im ≠ 0 := by
        by_contra h
        push Not at h
        apply hY_ne
        rw [hdecomp Y hY_lie, h.1, h.2.1, h.2.2]
        simp
      have hstep : ∀ G ∈ su2LieAlgebra, G * (G * Y - Y * G) - (G * Y - Y * G) * G ∈ ideal :=
        fun G hG => hideal G hG _ (hideal G hG Y hY_mem)
      rcases hne_coord with hc1 | hc2 | hc3
      · have hproj : (4 * (Y 0 0).im) • su2Gen1 ∈ ideal := by
          have h4 := ideal.add_mem (ideal.smul_mem (4 : ℝ) hY_mem) (hstep su2Gen1 su2Gen1_mem)
          rwa [ad_sq_gen1 hY_lie] at h4
        have hg1 : su2Gen1 ∈ ideal := by
          have hne : (4 * (Y 0 0).im : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hc1
          have h := ideal.smul_mem (4 * (Y 0 0).im)⁻¹ hproj
          rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h
        exact htop_of_g1 hg1
      · have hproj : (4 * (Y 0 1).re) • su2Gen2 ∈ ideal := by
          have h4 := ideal.add_mem (ideal.smul_mem (4 : ℝ) hY_mem) (hstep su2Gen2 su2Gen2_mem)
          rwa [ad_sq_gen2 hY_lie] at h4
        have hg2 : su2Gen2 ∈ ideal := by
          have hne : (4 * (Y 0 1).re : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hc2
          have h := ideal.smul_mem (4 * (Y 0 1).re)⁻¹ hproj
          rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h
        exact htop_of_g2 hg2
      · have hproj : (4 * (Y 0 1).im) • su2Gen3 ∈ ideal := by
          have h4 := ideal.add_mem (ideal.smul_mem (4 : ℝ) hY_mem) (hstep su2Gen3 su2Gen3_mem)
          rwa [ad_sq_gen3 hY_lie] at h4
        have hg3 : su2Gen3 ∈ ideal := by
          have hne : (4 * (Y 0 1).im : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hc3
          have h := ideal.smul_mem (4 * (Y 0 1).im)⁻¹ hproj
          rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h
        exact htop_of_g3 hg3

/-! ## 4. Exact Uniqueness & Pushforward of Normalized Haar Measure on `su2Subgroup` -/

set_option linter.concreteInstances false in
/-- Measurable equivalence `SU2 ≃ᵐ su2Subgroup` for any Borel σ-algebra on `su2Subgroup`. -/
def su2MeasEquivSubgroup [MeasurableSpace su2Subgroup] [BorelSpace su2Subgroup] :
    SU2 ≃ᵐ su2Subgroup :=
  su2EquivSubgroup.toHomeomorph.toMeasurableEquiv

set_option linter.concreteInstances false in
/-- For ANY Borel measurable space structure on `su2Subgroup` (including OpenAI's `borel _`)
and ANY normalized left-invariant Haar probability measure `haar`, the pushforward of `su2Haar`
across `su2EquivSubgroup` equals `haar` identically! -/
theorem map_su2Haar_eq_haar [MeasurableSpace su2Subgroup] [BorelSpace su2Subgroup]
    (haar : Measure su2Subgroup) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    Measure.map (su2EquivSubgroup : SU2 → su2Subgroup) su2Haar = haar := by
  have hmeas : Measurable (su2EquivSubgroup : SU2 → su2Subgroup) :=
    su2EquivSubgroup.continuous.measurable
  let μ : Measure su2Subgroup := Measure.map (su2EquivSubgroup : SU2 → su2Subgroup) su2Haar
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    dsimp only [μ]
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hμ_left : μ.IsMulLeftInvariant := by
    constructor
    intro a
    dsimp only [μ]
    rw [Measure.map_map (measurable_const_mul a) hmeas]
    have hcomp : ((fun x : su2Subgroup => a * x) ∘ (su2EquivSubgroup : SU2 → su2Subgroup)) =
        ((su2EquivSubgroup : SU2 → su2Subgroup) ∘ fun g : SU2 => su2EquivSubgroup.symm a * g) := by
      funext g
      simp only [Function.comp_apply, map_mul, ContinuousMulEquiv.apply_symm_apply]
    rw [hcomp, ← Measure.map_map hmeas
      (measurable_const_mul (su2EquivSubgroup.symm a)), map_mul_left_eq_self su2Haar]
  let K₀ : PositiveCompacts su2Subgroup :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp [interior_univ]⟩
  have h1 := Measure.haarMeasure_unique μ K₀
  have h2 := Measure.haarMeasure_unique haar K₀
  have hμ_K : μ (K₀ : Set su2Subgroup) = 1 := measure_univ
  have hh_K : haar (K₀ : Set su2Subgroup) = 1 := measure_univ
  rw [hμ_K, one_smul] at h1
  rw [hh_K, one_smul] at h2
  exact h1.trans h2.symm

set_option linter.concreteInstances false in
theorem measurePreserving_su2MeasEquivSubgroup [MeasurableSpace su2Subgroup] [BorelSpace su2Subgroup]
    (haar : Measure su2Subgroup) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    MeasurePreserving su2MeasEquivSubgroup su2Haar haar :=
  ⟨su2MeasEquivSubgroup.measurable, map_su2Haar_eq_haar haar⟩

end YMMassGap.SU2Matrix
