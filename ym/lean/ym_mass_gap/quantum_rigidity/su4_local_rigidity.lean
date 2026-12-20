module

public import ym_mass_gap.lattice.wilson4_d
public import ym_mass_gap.torus.limit
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# 4D `SU(4)` Local Quantum Rigidity, 15-Element Pauli-Tensor Rotations, and Low-Energy Band Floor

Extends Astra's local 4D `SU(2)` Wilson-measure quantum rigidity theorems (`ym_mass_gap.entropy`)
to the concrete 4D `SU(4)` ("4SU") Wilson lattice gauge theory on `(ℤ/Lℤ)³ × (ℤ/Tℤ)`, and
formalizes Astra's §7 infinite-time transfer-operator low-energy band commutator floor for both
`SU(2)` and `SU(4)`.

## Main Proved Theorems
1. **Concrete Compact Lie Group `SU4` & 4D `SU(4)` Wilson Measure**:
   Constructs `SU4 = {U : M₄(ℂ) // Uᴴ * U = 1 ∧ det U = 1}` as a compact second-countable
   topological group with normalized Haar measure `haarSU4`, product Haar measure
   `configHaar4SU4 L T`, and 4D Wilson Gibbs expectation `wilsonExpect4SU4 L T β`.
2. **Exact 15-Element Involutory Pauli-Tensor Rotation Family (`su4Inv`, `su4RotPath`)**:
   Constructs `E_α = i (σ_a ⊗ σ_b)` (`α : Fin 15`) in `SU4`, proving `E_αᴴ = -E_α`, `E_α² = -I₄`,
   `Tr(E_α) = 0`, `det(E_α) = 1`, and `exp(s E_α) = cos s · I₄ + sin s · E_α ∈ SU4`.
3. **Exact `SU(4)` Schur / Parseval Identities (`su4_comm_sum`, `su4_traceless_sum`,
   `su4_commutator_eq_hs`)**:
   For any unitary `P, Q` and any `V : M₄(ℂ)`:
   - `‖[P, V]‖_HS² + ∑_α ‖[E_α P, V]‖_HS² = 32 ‖V_tl‖_HS²`,
   - `‖Q_tl‖_HS² + ∑_α ‖(E_α Q)_tl‖_HS² = 60`,
   - `M₄(P, Q) := 1 - (1/4) Re Tr(P Q P⁻¹ Q⁻¹) = (1/8) ‖[P, Q]‖_HS² ∈ [0, 2]`.
4. **4D `SU(4)` Local Quantum Rigidity Theorems (`D_β^(4) = 1 + 15(1 + 6β)(2 + 4e)`)**:
   - `su4_prediction_rigidity`:
     `𝔼‖V_tl‖_HS² ≤ (D_β^(4) / 8) 𝔼‖[P, V]‖_HS² + (D_β^(4) / 2 + 2) 𝔼‖(V - A)_tl‖_HS²`,
   - `su4_commutator_floor`:
     `240 · 𝔼[W] ≤ (D_β^(4))² · 𝔼[W · M₄(P, Q)]`,
   - `su4_spatial_form`:
     `120 · 𝔼[H²] ≤ (D_β^(4))² · 𝔼[M_s^(4) · F² + 2 (H - F)²]`.
5. **Infinite-Time Transfer-Operator Low-Energy Band Floor (Astra §7)**:
   `low_energy_band_commutator_floor` and `low_energy_band_noncommutation_lower_bound`,
   instantiated for both 4D `SU(2)` (`c = 6`) and 4D `SU(4)` (`c = 120`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory Real

namespace YMMassGap.QuantumRigidity

/-! ### 1. Matrix Helpers, Hilbert–Schmidt Norm, and Concrete `SU4` Group -/

/-- Squared Hilbert–Schmidt (Frobenius) norm on `4 × 4` complex matrices. -/
def hsNormSq (A : Matrix (Fin 4) (Fin 4) ℂ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, Complex.normSq (A i j)

/-- Traceless part `V - (Tr(V)/4) I₄` of a `4 × 4` complex matrix. -/
def tracelessPart (V : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  V - ((Matrix.trace V) / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ)

/-- Normalized real trace `(1/4) Re Tr(A)` on `4 × 4` complex matrices. -/
def su4NormTraceMat (A : Matrix (Fin 4) (Fin 4) ℂ) : ℝ :=
  (1 / 4 : ℝ) * (Matrix.trace A).re

lemma hsNormSq_nonneg (A : Matrix (Fin 4) (Fin 4) ℂ) : 0 ≤ hsNormSq A := by
  unfold hsNormSq
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma hsNormSq_eq_trace_conjTranspose_mul (A : Matrix (Fin 4) (Fin 4) ℂ) :
    hsNormSq A = (Matrix.trace (Aᴴ * A)).re := by
  unfold hsNormSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]

lemma hsNormSq_eq_trace_mul_conjTranspose (A : Matrix (Fin 4) (Fin 4) ℂ) :
    hsNormSq A = (Matrix.trace (A * Aᴴ)).re := by
  rw [hsNormSq_eq_trace_conjTranspose_mul, Matrix.trace_mul_comm]

lemma hsNormSq_smul_I (A : Matrix (Fin 4) (Fin 4) ℂ) :
    hsNormSq (Complex.I • A) = hsNormSq A := by
  unfold hsNormSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.smul_apply, Complex.normSq_mul, Complex.normSq_I]

lemma hsNormSq_mul_left_unitary {U : Matrix (Fin 4) (Fin 4) ℂ} (hU : Uᴴ * U = 1)
    (A : Matrix (Fin 4) (Fin 4) ℂ) :
    hsNormSq (U * A) = hsNormSq A := by
  rw [hsNormSq_eq_trace_conjTranspose_mul, hsNormSq_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hU, Matrix.one_mul]

lemma hsNormSq_mul_right_unitary {U : Matrix (Fin 4) (Fin 4) ℂ} (hU : U * Uᴴ = 1)
    (A : Matrix (Fin 4) (Fin 4) ℂ) :
    hsNormSq (A * U) = hsNormSq A := by
  rw [hsNormSq_eq_trace_mul_conjTranspose, hsNormSq_eq_trace_mul_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hU, Matrix.one_mul]

lemma hsNormSq_of_unitary {U : Matrix (Fin 4) (Fin 4) ℂ} (hU : Uᴴ * U = 1) :
    hsNormSq U = 4 := by
  rw [hsNormSq_eq_trace_conjTranspose_mul, hU]
  simp [Matrix.trace, Matrix.diag]

lemma trace_one_fin4 : Matrix.trace (1 : Matrix (Fin 4) (Fin 4) ℂ) = 4 := by
  simp [Matrix.trace, Matrix.diag]

lemma trace_tracelessPart (V : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix.trace (tracelessPart V) = 0 := by
  unfold tracelessPart
  rw [Matrix.trace_sub, Matrix.trace_smul, trace_one_fin4]
  simp [smul_eq_mul]

lemma tracelessPart_add (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    tracelessPart (A + B) = tracelessPart A + tracelessPart B := by
  unfold tracelessPart
  rw [Matrix.trace_add, add_div, add_smul]
  abel

lemma tracelessPart_sub (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    tracelessPart (A - B) = tracelessPart A - tracelessPart B := by
  unfold tracelessPart
  rw [Matrix.trace_sub, sub_div, sub_smul]
  abel

lemma tracelessPart_smul (c : ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    tracelessPart (c • A) = c • tracelessPart A := by
  unfold tracelessPart
  rw [Matrix.trace_smul, smul_eq_mul, mul_div_assoc, smul_sub, smul_smul]

lemma hsNormSq_tracelessPart (V : Matrix (Fin 4) (Fin 4) ℂ) :
    hsNormSq (tracelessPart V) = hsNormSq V - Complex.normSq (Matrix.trace V) / 4 := by
  set c : ℂ := Matrix.trace V / 4
  rw [hsNormSq_eq_trace_conjTranspose_mul, hsNormSq_eq_trace_conjTranspose_mul]
  have hexp : (tracelessPart V)ᴴ * tracelessPart V =
      Vᴴ * V - c • Vᴴ - (star c) • V + (star c * c) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    unfold tracelessPart
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_sub, smul_smul, c]
    rw [mul_comm (Matrix.trace V / 4) (star (Matrix.trace V / 4))]
    abel
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, trace_one_fin4,
    Matrix.trace_conjTranspose]
  have hmul : (star c * c) • (4 : ℂ) = (Complex.normSq (Matrix.trace V) / 4 : ℂ) := by
    simp only [c, smul_eq_mul, Complex.star_def, map_div₀, map_ofNat]
    have hns : (starRingEnd ℂ) (Matrix.trace V) * Matrix.trace V =
        (Complex.normSq (Matrix.trace V) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    calc
      (starRingEnd ℂ) (Matrix.trace V) / 4 * (Matrix.trace V / 4) * 4
          = ((starRingEnd ℂ) (Matrix.trace V) * Matrix.trace V) / 4 := by ring
      _ = (Complex.normSq (Matrix.trace V) : ℂ) / 4 := by rw [hns]
  have hc1 : c • (starRingEnd ℂ) (Matrix.trace V) = (Complex.normSq (Matrix.trace V) / 4 : ℂ) := by
    simp only [c, smul_eq_mul]
    rw [div_mul_eq_mul_div, Complex.mul_conj]
  have hc2 : (star c) • Matrix.trace V = (Complex.normSq (Matrix.trace V) / 4 : ℂ) := by
    simp only [c, smul_eq_mul, Complex.star_def, map_div₀, map_ofNat]
    rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj]
  have htr : Matrix.trace (Vᴴ * V) - c • star (Matrix.trace V) - star c • Matrix.trace V +
      (star c * c) • (4 : ℂ) =
      Matrix.trace (Vᴴ * V) - (Complex.normSq (Matrix.trace V) / 4 : ℂ) := by
    have hs1 : star (Matrix.trace V) = (starRingEnd ℂ) (Matrix.trace V) := rfl
    rw [hs1, hc1, hc2, hmul]
    ring
  rw [htr, Complex.sub_re]
  simp

lemma hsNormSq_add_le (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    hsNormSq (A + B) ≤ 2 * hsNormSq A + 2 * hsNormSq B := by
  have h0 : 0 ≤ hsNormSq (A - B) := hsNormSq_nonneg (A - B)
  have hpar : hsNormSq (A + B) + hsNormSq (A - B) = 2 * hsNormSq A + 2 * hsNormSq B := by
    unfold hsNormSq
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.add_apply, Matrix.sub_apply, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  linarith

lemma hsNormSq_sub_le (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    hsNormSq (A - B) ≤ 2 * hsNormSq A + 2 * hsNormSq B := by
  have h := hsNormSq_add_le A (-B)
  have hneg : hsNormSq (-B) = hsNormSq B := by
    unfold hsNormSq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.neg_apply]
  rw [sub_eq_add_neg]
  rw [hneg] at h
  exact h

lemma normSq_entry_le_one_of_unitary {U : Matrix (Fin 4) (Fin 4) ℂ} (hU : Uᴴ * U = 1)
    (i j : Fin 4) :
    Complex.normSq (U i j) ≤ 1 := by
  have hcol : ∑ k : Fin 4, Complex.normSq (U k j) = 1 := by
    have hjj := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => (M j j).re) hU
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.re_sum] at hjj
    rw [← hjj]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hle : Complex.normSq (U i j) ≤ ∑ k : Fin 4, Complex.normSq (U k j) :=
    Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (U k j)) (Finset.mem_univ i)
  linarith

lemma abs_re_trace_le_four_of_unitary {U : Matrix (Fin 4) (Fin 4) ℂ} (hU : Uᴴ * U = 1) :
    |(Matrix.trace U).re| ≤ 4 := by
  have hdiag : ∀ i : Fin 4, |(U i i).re| ≤ 1 := by
    intro i
    have h1 := normSq_entry_le_one_of_unitary hU i i
    have h2 : (U i i).re ^ 2 ≤ Complex.normSq (U i i) := by
      simp only [Complex.normSq_apply]
      nlinarith [sq_nonneg (U i i).im]
    have h3 : (U i i).re ^ 2 ≤ 1 := h2.trans h1
    nlinarith [abs_nonneg (U i i).re, sq_abs (U i i).re]
  calc
    |(Matrix.trace U).re| = |∑ i : Fin 4, (U i i).re| := by
      simp [Matrix.trace, Matrix.diag, Complex.re_sum]
    _ ≤ ∑ i : Fin 4, |(U i i).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun i _ => hdiag i
    _ = 4 := by simp

/-- The concrete special unitary group `SU(4) = {U ∈ M₄(ℂ) | Uᴴ U = I₄ ∧ det U = 1}`. -/
abbrev SU4 : Type :=
  {U : Matrix (Fin 4) (Fin 4) ℂ // Uᴴ * U = 1 ∧ Matrix.det U = 1}

namespace SU4

lemma mul_conjTranspose (U : SU4) : U.1 * U.1ᴴ = 1 :=
  mul_eq_one_comm.mp U.2.1

instance : One SU4 where
  one := ⟨1, by simp, by simp⟩

instance : Mul SU4 where
  mul U V :=
    ⟨U.1 * V.1,
      by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.1ᴴ,
        U.2.1, Matrix.one_mul, V.2.1],
      by rw [Matrix.det_mul, U.2.2, V.2.2, mul_one]⟩

instance : Inv SU4 where
  inv U :=
    ⟨U.1ᴴ,
      by rw [Matrix.conjTranspose_conjTranspose]; exact mul_conjTranspose U,
      by rw [Matrix.det_conjTranspose, U.2.2, star_one]⟩

@[simp] lemma one_val : (1 : SU4).1 = 1 := rfl
@[simp] lemma mul_val (U V : SU4) : (U * V).1 = U.1 * V.1 := rfl
@[simp] lemma inv_val (U : SU4) : (U⁻¹).1 = U.1ᴴ := rfl

instance : Group SU4 where
  mul_assoc a b c := Subtype.ext (Matrix.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (Matrix.one_mul a.1)
  mul_one a := Subtype.ext (Matrix.mul_one a.1)
  inv_mul_cancel a := Subtype.ext a.2.1

instance : MeasurableSpace SU4 := borel SU4

instance : BorelSpace SU4 := ⟨rfl⟩

instance : SecondCountableTopology SU4 := by
  have : SecondCountableTopology (Matrix (Fin 4) (Fin 4) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 4 → Fin 4 → ℂ))
  exact (⟨rfl⟩ : Topology.IsInducing (Subtype.val : SU4 → Matrix (Fin 4) (Fin 4) ℂ)).secondCountableTopology

lemma continuous_val : Continuous (fun U : SU4 => U.1) := continuous_subtypeVal

lemma continuous_entry (i j : Fin 4) : Continuous (fun U : SU4 => U.1 i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_val)

private lemma continuous_conjTranspose_mat :
    Continuous (fun M : Matrix (Fin 4) (Fin 4) ℂ => Mᴴ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))

instance : IsTopologicalGroup SU4 where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_val.comp continuous_fst).matrix_mul (continuous_val.comp continuous_snd)
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_conjTranspose_mat.comp continuous_val

instance : CompactSpace SU4 := by
  have hsub : {U : Matrix (Fin 4) (Fin 4) ℂ | Uᴴ * U = 1 ∧ Matrix.det U = 1} ⊆
      Set.pi Set.univ fun _ : Fin 4 => Set.pi Set.univ fun _ : Fin 4 =>
        Metric.closedBall (0 : ℂ) 1 := by
    intro U hU i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hns := normSq_entry_le_one_of_unitary hU.1 i j
    rw [Complex.normSq_eq_norm_sq] at hns
    nlinarith [norm_nonneg (U i j)]
  have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin 4 =>
      Set.pi Set.univ fun _ : Fin 4 => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hclosed : IsClosed {U : Matrix (Fin 4) (Fin 4) ℂ | Uᴴ * U = 1 ∧ Matrix.det U = 1} := by
    have hc1 : Continuous (fun U : Matrix (Fin 4) (Fin 4) ℂ => Uᴴ * U) :=
      continuous_conjTranspose_mat.matrix_mul continuous_id
    have hc2 : Continuous (fun U : Matrix (Fin 4) (Fin 4) ℂ => Matrix.det U) :=
      continuous_id.matrix_det
    exact (isClosed_eq hc1 continuous_const).inter (isClosed_eq hc2 continuous_const)
  exact isCompact_iff_compactSpace.mp (hcomp.of_isClosed_subset hclosed hsub)

/-- Normalized real trace `(1/4) Re Tr(U)` on `SU4`. -/
def normTrace (U : SU4) : ℝ := su4NormTraceMat U.1

lemma abs_normTrace_le_one (U : SU4) : |normTrace U| ≤ 1 := by
  unfold normTrace su4NormTraceMat
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 4)]
  have h := abs_re_trace_le_four_of_unitary U.2.1
  linarith

lemma normTrace_inv (U : SU4) : normTrace U⁻¹ = normTrace U := by
  unfold normTrace su4NormTraceMat
  rw [inv_val, Matrix.trace_conjTranspose]
  simp

lemma normTrace_mul_comm (U V : SU4) : normTrace (U * V) = normTrace (V * U) := by
  unfold normTrace su4NormTraceMat
  rw [mul_val, mul_val, Matrix.trace_mul_comm]

lemma continuous_normTrace : Continuous normTrace := by
  unfold normTrace su4NormTraceMat
  refine continuous_const.mul (Complex.continuous_re.comp ?_)
  simp only [Matrix.trace, Matrix.diag]
  exact continuous_finsetSum _ fun i _ => continuous_entry i i

end SU4

/-- Normalized Haar probability measure on `SU(4)`. -/
def haarSU4 : Measure SU4 := YMMassGap.Torus.haar SU4

instance : IsProbabilityMeasure haarSU4 := YMMassGap.Torus.haar_prob SU4
instance : Measure.IsMulLeftInvariant haarSU4 := YMMassGap.Torus.haar_left SU4
instance : Measure.IsMulRightInvariant haarSU4 := YMMassGap.Torus.haar_right SU4

/-! ### 2. The 15-Element Pauli-Tensor Involutory Rotation Family in `SU(4)` -/

/-- Standard `2 × 2` Pauli matrices `σ₀ = I₂, σ₁ = X, σ₂ = Y, σ₃ = Z`. -/
def pauli2 (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match a.1 with
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | _ => !![1, 0; 0, -1]

/-- The 16 Kronecker-product `4 × 4` Hermitian Pauli-tensor matrices `σ_a ⊗ σ_b`. -/
def pauli4 (a b : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun r s =>
    pauli2 a ⟨r.1 / 2, by omega⟩ ⟨s.1 / 2, by omega⟩ *
    pauli2 b ⟨r.1 % 2, by omega⟩ ⟨s.1 % 2, by omega⟩

/-- The 15 non-identity involutory skew-Hermitian `SU(4)` generators `E_α = i (σ_a ⊗ σ_b)`. -/
def su4InvMat (α : Fin 15) : Matrix (Fin 4) (Fin 4) ℂ :=
  let k := α.1 + 1
  Complex.I • pauli4 ⟨k / 4, by omega⟩ ⟨k % 4, by omega⟩

/-- One-parameter exact geodesic rotation path `exp(s E_α) = cos s · I₄ + sin s · E_α`. -/
def su4RotPathMat (α : Fin 15) (s : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Real.cos s : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (Real.sin s : ℂ) • su4InvMat α

lemma pauli2_herm (a : Fin 4) : (pauli2 a)ᴴ = pauli2 a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli2]

lemma pauli2_sq (a : Fin 4) : pauli2 a * pauli2 a = 1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [pauli2, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauli2_completeness (i j r s : Fin 2) :
    ∑ a : Fin 4, pauli2 a i j * pauli2 a s r =
      (if i = r ∧ j = s then (2 : ℂ) else 0) := by
  rw [Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
    simp [pauli2] <;> ring

lemma pauli4_herm (a b : Fin 4) : (pauli4 a b)ᴴ = pauli4 a b := by
  ext i j
  simp only [Matrix.conjTranspose_apply, pauli4, Matrix.of_apply, star_mul']
  have ha := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ =>
    M ⟨i.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩) (pauli2_herm a)
  have hb := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ =>
    M ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩) (pauli2_herm b)
  simp only [Matrix.conjTranspose_apply] at ha hb
  rw [ha, hb, mul_comm]

lemma pauli4_sq (a b : Fin 4) : pauli4 a b * pauli4 a b = 1 := by
  ext i j
  simp only [Matrix.mul_apply, pauli4, Matrix.of_apply, Fin.sum_univ_four]
  have ha := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ =>
    M ⟨i.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩) (pauli2_sq a)
  have hb := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ =>
    M ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩) (pauli2_sq b)
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at ha hb
  have hfac :
      pauli2 a ⟨i.1 / 2, by omega⟩ 0 * pauli2 b ⟨i.1 % 2, by omega⟩ 0 *
          (pauli2 a 0 ⟨j.1 / 2, by omega⟩ * pauli2 b 0 ⟨j.1 % 2, by omega⟩) +
      pauli2 a ⟨i.1 / 2, by omega⟩ 0 * pauli2 b ⟨i.1 % 2, by omega⟩ 1 *
          (pauli2 a 0 ⟨j.1 / 2, by omega⟩ * pauli2 b 1 ⟨j.1 % 2, by omega⟩) +
      pauli2 a ⟨i.1 / 2, by omega⟩ 1 * pauli2 b ⟨i.1 % 2, by omega⟩ 0 *
          (pauli2 a 1 ⟨j.1 / 2, by omega⟩ * pauli2 b 0 ⟨j.1 % 2, by omega⟩) +
      pauli2 a ⟨i.1 / 2, by omega⟩ 1 * pauli2 b ⟨i.1 % 2, by omega⟩ 1 *
          (pauli2 a 1 ⟨j.1 / 2, by omega⟩ * pauli2 b 1 ⟨j.1 % 2, by omega⟩) =
      (pauli2 a ⟨i.1 / 2, by omega⟩ 0 * pauli2 a 0 ⟨j.1 / 2, by omega⟩ +
        pauli2 a ⟨i.1 / 2, by omega⟩ 1 * pauli2 a 1 ⟨j.1 / 2, by omega⟩) *
      (pauli2 b ⟨i.1 % 2, by omega⟩ 0 * pauli2 b 0 ⟨j.1 % 2, by omega⟩ +
        pauli2 b ⟨i.1 % 2, by omega⟩ 1 * pauli2 b 1 ⟨j.1 % 2, by omega⟩) := by ring
  change pauli2 a ⟨i.1 / 2, by omega⟩ 0 * pauli2 b ⟨i.1 % 2, by omega⟩ 0 *
      (pauli2 a 0 ⟨j.1 / 2, by omega⟩ * pauli2 b 0 ⟨j.1 % 2, by omega⟩) +
    pauli2 a ⟨i.1 / 2, by omega⟩ 0 * pauli2 b ⟨i.1 % 2, by omega⟩ 1 *
      (pauli2 a 0 ⟨j.1 / 2, by omega⟩ * pauli2 b 1 ⟨j.1 % 2, by omega⟩) +
    pauli2 a ⟨i.1 / 2, by omega⟩ 1 * pauli2 b ⟨i.1 % 2, by omega⟩ 0 *
      (pauli2 a 1 ⟨j.1 / 2, by omega⟩ * pauli2 b 0 ⟨j.1 % 2, by omega⟩) +
    pauli2 a ⟨i.1 / 2, by omega⟩ 1 * pauli2 b ⟨i.1 % 2, by omega⟩ 1 *
      (pauli2 a 1 ⟨j.1 / 2, by omega⟩ * pauli2 b 1 ⟨j.1 % 2, by omega⟩) =
    (1 : Matrix (Fin 4) (Fin 4) ℂ) i j
  rw [hfac, ha, hb]
  fin_cases i <;> fin_cases j <;> simp

lemma pauli4_zero_zero : pauli4 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli4, pauli2]

/-- Exact 16-element Pauli-tensor completeness in `M₄(ℂ)`:
`∑_{a,b} (σ_a ⊗ σ_b)_{ij} (σ_a ⊗ σ_b)_{sr} = 4 δ_{ir} δ_{js}`. -/
lemma pauli4_completeness (i j r s : Fin 4) :
    ∑ a : Fin 4, ∑ b : Fin 4, pauli4 a b i j * pauli4 a b s r =
      (if i = r ∧ j = s then (4 : ℂ) else 0) := by
  have hfac :
      (∑ a : Fin 4, ∑ b : Fin 4, pauli4 a b i j * pauli4 a b s r) =
      (∑ a : Fin 4, pauli2 a ⟨i.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩ *
        pauli2 a ⟨s.1 / 2, by omega⟩ ⟨r.1 / 2, by omega⟩) *
      (∑ b : Fin 4, pauli2 b ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩ *
        pauli2 b ⟨s.1 % 2, by omega⟩ ⟨r.1 % 2, by omega⟩) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [pauli4, Matrix.of_apply]
    ring
  rw [hfac, pauli2_completeness, pauli2_completeness]
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;> norm_num

private lemma sum_swap_2_4 {α β γ δ ε ζ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] [Fintype ζ] (f : α → β → γ → δ → ε → ζ → ℂ) :
    (∑ a, ∑ b, ∑ i, ∑ j, ∑ s, ∑ r, f a b i j s r) =
      ∑ i, ∑ j, ∑ s, ∑ r, ∑ a, ∑ b, f a b i j s r := by
  have h1 : (∑ a, ∑ b, ∑ i, ∑ j, ∑ s, ∑ r, f a b i j s r) =
      ∑ p : α × β, ∑ q : (γ × δ) × (ε × ζ), f p.1 p.2 q.1.1 q.1.2 q.2.1 q.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : (∑ i, ∑ j, ∑ s, ∑ r, ∑ a, ∑ b, f a b i j s r) =
      ∑ q : (γ × δ) × (ε × ζ), ∑ p : α × β, f p.1 p.2 q.1.1 q.1.2 q.2.1 q.2.2 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2, Finset.sum_comm]

/-- **Master `SU(4)` Pauli-Tensor Schur Identity**:
for arbitrary `X, Y ∈ M₄(ℂ)`, `∑_{a,b} Tr(P_{ab} X P_{ab} Y) = 4 Tr(X) Tr(Y)`. -/
theorem pauli4_schur_trace (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ a : Fin 4, ∑ b : Fin 4, Matrix.trace (pauli4 a b * X * pauli4 a b * Y) =
      4 * Matrix.trace X * Matrix.trace Y := by
  have hterm' (a b : Fin 4) :
      Matrix.trace (pauli4 a b * X * pauli4 a b * Y) =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ s : Fin 4, ∑ r : Fin 4,
          (pauli4 a b i j * pauli4 a b s r) * (X j s * Y r i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hstep1 :
        (∑ r : Fin 4, (∑ s : Fin 4, (∑ j : Fin 4, pauli4 a b i j * X j s) * pauli4 a b s r) * Y r i) =
        ∑ r : Fin 4, ∑ s : Fin 4, ∑ j : Fin 4,
          (pauli4 a b i j * pauli4 a b s r) * (X j s * Y r i) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hstep1, Finset.sum_comm]
    have hstep2 :
        (∑ s : Fin 4, ∑ r : Fin 4, ∑ j : Fin 4,
          (pauli4 a b i j * pauli4 a b s r) * (X j s * Y r i)) =
        ∑ s : Fin 4, ∑ j : Fin 4, ∑ r : Fin 4,
          (pauli4 a b i j * pauli4 a b s r) * (X j s * Y r i) :=
      Finset.sum_congr rfl fun s _ => Finset.sum_comm
    rw [hstep2, Finset.sum_comm]
  simp_rw [hterm']
  rw [sum_swap_2_4]
  have hpull :
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ s : Fin 4, ∑ r : Fin 4,
        ∑ a : Fin 4, ∑ b : Fin 4, (pauli4 a b i j * pauli4 a b s r) * (X j s * Y r i)) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ s : Fin 4, ∑ r : Fin 4,
        (∑ a : Fin 4, ∑ b : Fin 4, pauli4 a b i j * pauli4 a b s r) * (X j s * Y r i) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
  rw [hpull]
  simp_rw [pauli4_completeness]
  have hred :
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ s : Fin 4, ∑ r : Fin 4,
        (if i = r ∧ j = s then (4 : ℂ) else 0) * (X j s * Y r i)) =
      ∑ i : Fin 4, ∑ j : Fin 4, 4 * (X j j * Y i i) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hri; simp [Ne.symm hri]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro s _ hsj
      refine Finset.sum_eq_zero fun r _ => ?_
      simp [Ne.symm hsj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hred]
  simp only [Matrix.trace, Matrix.diag, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma su4InvMat_skewHerm (α : Fin 15) : (su4InvMat α)ᴴ = -su4InvMat α := by
  unfold su4InvMat
  rw [Matrix.conjTranspose_smul, pauli4_herm]
  simp

lemma su4InvMat_sq (α : Fin 15) : su4InvMat α * su4InvMat α = -1 := by
  unfold su4InvMat
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauli4_sq, Complex.I_mul_I]
  simp

lemma su4InvMat_unitary (α : Fin 15) : (su4InvMat α)ᴴ * su4InvMat α = 1 := by
  rw [su4InvMat_skewHerm, Matrix.neg_mul, su4InvMat_sq, neg_neg]

lemma su4InvMat_trace (α : Fin 15) : Matrix.trace (su4InvMat α) = 0 := by
  fin_cases α <;>
    simp [su4InvMat, pauli4, pauli2, Matrix.trace, Matrix.diag, Fin.sum_univ_four]

lemma su4RotPathMat_unitary (α : Fin 15) (s : ℝ) :
    (su4RotPathMat α s)ᴴ * su4RotPathMat α s = 1 := by
  unfold su4RotPathMat
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, su4InvMat_skewHerm]
  simp only [Complex.star_def, Complex.conj_ofReal, smul_neg]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, su4InvMat_sq,
    smul_add, smul_neg, smul_smul, neg_neg]
  have h1 : (Real.cos s : ℂ) * (Real.sin s : ℂ) = (Real.sin s : ℂ) * (Real.cos s : ℂ) := mul_comm _ _
  rw [h1]
  have hadd : ((Real.cos s : ℂ) * (Real.cos s : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
      -(((Real.sin s : ℂ) * (Real.cos s : ℂ)) • su4InvMat α) +
      (((Real.sin s : ℂ) * (Real.cos s : ℂ)) • su4InvMat α +
        ((Real.sin s : ℂ) * (Real.sin s : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) =
      (((Real.cos s : ℂ) * (Real.cos s : ℂ) + (Real.sin s : ℂ) * (Real.sin s : ℂ)) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    rw [add_smul]; abel
  rw [hadd]
  have hcs : (Real.cos s : ℂ) * (Real.cos s : ℂ) + (Real.sin s : ℂ) * (Real.sin s : ℂ) = 1 := by
    exact_mod_cast (show Real.cos s * Real.cos s + Real.sin s * Real.sin s = 1 by
      nlinarith [Real.sin_sq_add_cos_sq s])
  rw [hcs, one_smul]

lemma su4RotPathMat_det (α : Fin 15) (s : ℝ) :
    Matrix.det (su4RotPathMat α s) = 1 := by
  have hcs : Complex.cos (s : ℂ) ^ 2 + Complex.sin (s : ℂ) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq (s : ℂ)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hI2]; norm_num
  fin_cases α <;>
    (rw [Matrix.det_succ_row_zero, Fin.sum_univ_four];
     simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
       su4RotPathMat, su4InvMat, pauli4, pauli2, Matrix.add_apply, Matrix.smul_apply,
       Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.isValue];
     norm_num [Fin.mk.injEq, Fin.lt_def, Fin.succ, Fin.castSucc];
     ring_nf;
     try simp only [hI2, hI4];
     linear_combination hcs * (Complex.cos (s : ℂ) ^ 2 + Complex.sin (s : ℂ) ^ 2 + 1))

lemma su4InvMat_det (α : Fin 15) : Matrix.det (su4InvMat α) = 1 := by
  have h := su4RotPathMat_det α (Real.pi / 2)
  have heq : su4RotPathMat α (Real.pi / 2) = su4InvMat α := by
    simp [su4RotPathMat, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rwa [heq] at h

/-- Each of the 15 Pauli-tensor involutory generators `E_α` packaged as an element of `SU4`. -/
def su4Inv (α : Fin 15) : SU4 :=
  ⟨su4InvMat α, su4InvMat_unitary α, su4InvMat_det α⟩

/-- Each geodesic rotation `exp(s E_α)` packaged as an element of `SU4`. -/
def su4RotPath (α : Fin 15) (s : ℝ) : SU4 :=
  ⟨su4RotPathMat α s, su4RotPathMat_unitary α s, su4RotPathMat_det α s⟩

@[simp] lemma su4Inv_val (α : Fin 15) : (su4Inv α).1 = su4InvMat α := rfl
@[simp] lemma su4RotPath_val (α : Fin 15) (s : ℝ) : (su4RotPath α s).1 = su4RotPathMat α s := rfl

/-! ### 3. Exact `SU(4)` Parseval Commutator & Traceless Sums -/

/-- Helper splitting `∑_{a,b : Fin 4} f (pauli4 a b)` into `(0,0)` plus the 15 `su4InvMat α`. -/
private lemma sum_pauli4_split {M : Type*} [AddCommMonoid M]
    (f : Matrix (Fin 4) (Fin 4) ℂ → M)
    (hI : ∀ A, f (Complex.I • A) = f A) :
    f 1 + ∑ α : Fin 15, f (su4InvMat α) = ∑ a : Fin 4, ∑ b : Fin 4, f (pauli4 a b) := by
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four]
  have h15 :
      (∑ α : Fin 15, f (su4InvMat α)) =
        f (su4InvMat 0) + f (su4InvMat 1) + f (su4InvMat 2) +
        f (su4InvMat 3) + f (su4InvMat 4) + f (su4InvMat 5) + f (su4InvMat 6) +
        f (su4InvMat 7) + f (su4InvMat 8) + f (su4InvMat 9) + f (su4InvMat 10) +
        f (su4InvMat 11) + f (su4InvMat 12) + f (su4InvMat 13) + f (su4InvMat 14) := by
    simp [Fin.sum_univ_succ]
    abel
  rw [h15]
  simp only [su4InvMat, hI, ← pauli4_zero_zero]
  norm_num [Fin.isValue]
  abel

/-- **Exact `SU(4)` Traceless Parseval Identity**:
for every unitary `Q ∈ U(4)`, `‖Q_tl‖_HS² + ∑_{α=1}^{15} ‖(E_α Q)_tl‖_HS² = 60`. -/
theorem su4_traceless_sum {Q : Matrix (Fin 4) (Fin 4) ℂ} (hQ : Qᴴ * Q = 1) :
    hsNormSq (tracelessPart Q) + ∑ α : Fin 15, hsNormSq (tracelessPart (su4InvMat α * Q)) = 60 := by
  have hsplit :
      hsNormSq (tracelessPart Q) + ∑ α : Fin 15, hsNormSq (tracelessPart (su4InvMat α * Q)) =
        ∑ a : Fin 4, ∑ b : Fin 4, hsNormSq (tracelessPart (pauli4 a b * Q)) := by
    have h := sum_pauli4_split (fun A => hsNormSq (tracelessPart (A * Q))) (fun A => by
      rw [Matrix.smul_mul, tracelessPart_smul, hsNormSq_smul_I])
    simpa [Matrix.one_mul] using h
  rw [hsplit]
  have hunit (a b : Fin 4) : (pauli4 a b * Q)ᴴ * (pauli4 a b * Q) = 1 := by
    rw [Matrix.conjTranspose_mul, pauli4_herm, Matrix.mul_assoc,
      ← Matrix.mul_assoc (pauli4 a b), pauli4_sq, Matrix.one_mul, hQ]
  have hterm (a b : Fin 4) :
      hsNormSq (tracelessPart (pauli4 a b * Q)) =
        4 - (1 / 4 : ℝ) * Complex.normSq (Matrix.trace (pauli4 a b * Q)) := by
    rw [hsNormSq_tracelessPart, hsNormSq_of_unitary (hunit a b)]
    ring
  simp_rw [hterm]
  have htr_sum :
      (∑ a : Fin 4, ∑ b : Fin 4, Complex.normSq (Matrix.trace (pauli4 a b * Q))) = 16 := by
    have hC :
        (∑ a : Fin 4, ∑ b : Fin 4, (Complex.normSq (Matrix.trace (pauli4 a b * Q)) : ℂ)) = 16 := by
      have htermC (a b : Fin 4) :
          (Complex.normSq (Matrix.trace (pauli4 a b * Q)) : ℂ) =
            ∑ i : Fin 4, ∑ j : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
              (pauli4 a b i j * pauli4 a b s r) * (Q j i * star (Q s r)) := by
        rw [← Complex.mul_conj]
        have hconj : (starRingEnd ℂ) (Matrix.trace (pauli4 a b * Q)) =
            ∑ r : Fin 4, ∑ s : Fin 4, pauli4 a b s r * star (Q s r) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum, map_mul]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          have hh := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M s r) (pauli4_herm a b)
          simp only [Matrix.conjTranspose_apply, Complex.star_def] at hh
          rw [hh, Complex.star_def]
        rw [hconj]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      simp_rw [htermC]
      rw [sum_swap_2_4]
      have hpull :
          (∑ i : Fin 4, ∑ j : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
            ∑ a : Fin 4, ∑ b : Fin 4, (pauli4 a b i j * pauli4 a b s r) * (Q j i * star (Q s r))) =
          ∑ i : Fin 4, ∑ j : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
            (∑ a : Fin 4, ∑ b : Fin 4, pauli4 a b i j * pauli4 a b s r) * (Q j i * star (Q s r)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
      rw [hpull]
      simp_rw [pauli4_completeness]
      have hred :
          (∑ i : Fin 4, ∑ j : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
            (if i = r ∧ j = s then (4 : ℂ) else 0) * (Q j i * star (Q s r))) =
          4 * ∑ i : Fin 4, ∑ j : Fin 4, (Complex.normSq (Q j i) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp only [and_self, ↓reduceIte, Complex.star_def, Complex.mul_conj]
          · intro s _ hsj; simp [Ne.symm hsj]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        · intro r _ hri
          refine Finset.sum_eq_zero fun s _ => ?_
          simp [Ne.symm hri]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hred]
      have hhs : ∑ i : Fin 4, ∑ j : Fin 4, (Complex.normSq (Q j i) : ℂ) = (4 : ℂ) := by
        rw [Finset.sum_comm]
        have h4 := hsNormSq_of_unitary hQ
        unfold hsNormSq at h4
        exact_mod_cast h4
      rw [hhs]; norm_num
    exact_mod_cast hC
  have hsum :
      (∑ a : Fin 4, ∑ b : Fin 4, (4 - (1 / 4 : ℝ) * Complex.normSq (Matrix.trace (pauli4 a b * Q)))) =
        (∑ _a : Fin 4, ∑ _b : Fin 4, (4 : ℝ)) -
        (1 / 4 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, Complex.normSq (Matrix.trace (pauli4 a b * Q)) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum, htr_sum]
  norm_num

lemma hsNormSq_comm_unitary {U : Matrix (Fin 4) (Fin 4) ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (V : Matrix (Fin 4) (Fin 4) ℂ) :
    hsNormSq (U * V - V * U) =
      2 * hsNormSq V - 2 * (Matrix.trace (Uᴴ * Vᴴ * U * V)).re := by
  rw [hsNormSq_eq_trace_conjTranspose_mul]
  have hexp : (U * V - V * U)ᴴ * (U * V - V * U) =
      Vᴴ * V + Uᴴ * Vᴴ * V * U - Vᴴ * Uᴴ * V * U - Uᴴ * Vᴴ * U * V := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub]
    have h1 : Vᴴ * Uᴴ * (U * V) = Vᴴ * V := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U V, hU, Matrix.one_mul]
    rw [h1]
    simp only [Matrix.mul_assoc]
    abel
  rw [hexp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add]
  have htr2 : Matrix.trace (Uᴴ * Vᴴ * V * U) = Matrix.trace (Vᴴ * V) := by
    calc
      Matrix.trace (Uᴴ * Vᴴ * V * U) = Matrix.trace (U * (Uᴴ * Vᴴ * V)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((U * Uᴴ) * (Vᴴ * V)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Vᴴ * V) := by rw [hU', Matrix.one_mul]
  have htr3 : (Matrix.trace (Vᴴ * Uᴴ * V * U)).re = (Matrix.trace (Uᴴ * Vᴴ * U * V)).re := by
    have hconj : (Uᴴ * Vᴴ * U * V)ᴴ = Vᴴ * Uᴴ * V * U := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← hconj, Matrix.trace_conjTranspose]
    simp
  rw [htr2, Complex.sub_re, Complex.sub_re, Complex.add_re, htr3,
    ← hsNormSq_eq_trace_conjTranspose_mul]
  ring

/-- **Exact `SU(4)` Commutator Parseval Identity**:
for every unitary `P ∈ U(4)` and every `V ∈ M₄(ℂ)`,
`‖[P, V]‖_HS² + ∑_{α=1}^{15} ‖[E_α P, V]‖_HS² = 32 ‖V_tl‖_HS²`. -/
theorem su4_comm_sum {P : Matrix (Fin 4) (Fin 4) ℂ} (hP : Pᴴ * P = 1)
    (V : Matrix (Fin 4) (Fin 4) ℂ) :
    hsNormSq (P * V - V * P) +
      ∑ α : Fin 15, hsNormSq ((su4InvMat α * P) * V - V * (su4InvMat α * P)) =
        32 * hsNormSq (tracelessPart V) := by
  have hsplit :
      hsNormSq (P * V - V * P) +
        ∑ α : Fin 15, hsNormSq ((su4InvMat α * P) * V - V * (su4InvMat α * P)) =
      ∑ a : Fin 4, ∑ b : Fin 4, hsNormSq ((pauli4 a b * P) * V - V * (pauli4 a b * P)) := by
    have h := sum_pauli4_split (fun A => hsNormSq ((A * P) * V - V * (A * P))) (fun A => by
      have heq : ((Complex.I • A) * P) * V - V * ((Complex.I • A) * P) =
          Complex.I • ((A * P) * V - V * (A * P)) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      rw [heq, hsNormSq_smul_I])
    simpa [Matrix.one_mul] using h
  rw [hsplit]
  have hterm (a b : Fin 4) :
      hsNormSq ((pauli4 a b * P) * V - V * (pauli4 a b * P)) =
        2 * hsNormSq V - 2 * (Matrix.trace (pauli4 a b * Vᴴ * pauli4 a b * (P * V * Pᴴ))).re := by
    have hU : (pauli4 a b * P)ᴴ * (pauli4 a b * P) = 1 := by
      rw [Matrix.conjTranspose_mul, pauli4_herm, Matrix.mul_assoc,
        ← Matrix.mul_assoc (pauli4 a b), pauli4_sq, Matrix.one_mul, hP]
    have hU' : (pauli4 a b * P) * (pauli4 a b * P)ᴴ = 1 := mul_eq_one_comm.mp hU
    rw [hsNormSq_comm_unitary hU hU' V]
    congr 2
    have hcyc : Matrix.trace ((pauli4 a b * P)ᴴ * Vᴴ * (pauli4 a b * P) * V) =
        Matrix.trace (pauli4 a b * Vᴴ * pauli4 a b * (P * V * Pᴴ)) := by
      rw [Matrix.conjTranspose_mul, pauli4_herm]
      calc
        Matrix.trace (Pᴴ * pauli4 a b * Vᴴ * (pauli4 a b * P) * V)
            = Matrix.trace (Pᴴ * (pauli4 a b * Vᴴ * pauli4 a b * (P * V))) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((pauli4 a b * Vᴴ * pauli4 a b * (P * V)) * Pᴴ) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace (pauli4 a b * Vᴴ * pauli4 a b * (P * V * Pᴴ)) := by
              simp only [Matrix.mul_assoc]
    rw [hcyc]
  simp_rw [hterm]
  have hsum :
      (∑ a : Fin 4, ∑ b : Fin 4,
        (2 * hsNormSq V - 2 * (Matrix.trace (pauli4 a b * Vᴴ * pauli4 a b * (P * V * Pᴴ))).re)) =
      32 * hsNormSq V -
        2 * (∑ a : Fin 4, ∑ b : Fin 4,
          Matrix.trace (pauli4 a b * Vᴴ * pauli4 a b * (P * V * Pᴴ))).re := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Complex.re_sum]
    norm_num [Finset.sum_const]
    ring
  rw [hsum, pauli4_schur_trace Vᴴ (P * V * Pᴴ)]
  have htrP : Matrix.trace (P * V * Pᴴ) = Matrix.trace V := by
    calc
      Matrix.trace (P * V * Pᴴ) = Matrix.trace (Pᴴ * (P * V)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Pᴴ * P) * V) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace V := by rw [hP, Matrix.one_mul]
  rw [htrP, Matrix.trace_conjTranspose]
  have hprod : (4 * star (Matrix.trace V) * Matrix.trace V).re =
      4 * Complex.normSq (Matrix.trace V) := by
    have hmul : star (Matrix.trace V) * Matrix.trace V = (Complex.normSq (Matrix.trace V) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [mul_assoc, hmul]
    simp
  rw [hprod, hsNormSq_tracelessPart]
  ring

/-- Gauge-invariant `SU(4)` plaquette commutator observable
`M₄(P, Q) = 1 - (1/4) Re Tr(P Q P⁻¹ Q⁻¹)`. -/
def su4CommObs (P Q : SU4) : ℝ :=
  1 - SU4.normTrace (P * Q * P⁻¹ * Q⁻¹)

/-- Exact identity `M₄(P, Q) = (1/8) ‖[P, Q]‖_HS²`. -/
theorem su4_commutator_eq_hs (P Q : SU4) :
    su4CommObs P Q = (1 / 8 : ℝ) * hsNormSq (P.1 * Q.1 - Q.1 * P.1) := by
  rw [hsNormSq_comm_unitary P.2.1 (SU4.mul_conjTranspose P) Q.1, hsNormSq_of_unitary Q.2.1]
  have htr : Matrix.trace (P.1ᴴ * Q.1ᴴ * P.1 * Q.1) =
      Matrix.trace ((P * Q * P⁻¹ * Q⁻¹).1) := by
    calc
      Matrix.trace (P.1ᴴ * Q.1ᴴ * P.1 * Q.1)
          = Matrix.trace ((P.1ᴴ * Q.1ᴴ) * (P.1 * Q.1)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((P.1 * Q.1) * (P.1ᴴ * Q.1ᴴ)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((P * Q * P⁻¹ * Q⁻¹).1) := by
            simp only [SU4.mul_val, SU4.inv_val, Matrix.mul_assoc]
  unfold su4CommObs SU4.normTrace su4NormTraceMat
  rw [htr]
  ring

/-- Range bound `0 ≤ M₄(P, Q) ≤ 2` for every `P, Q ∈ SU4`. -/
theorem su4CommObs_range (P Q : SU4) : 0 ≤ su4CommObs P Q ∧ su4CommObs P Q ≤ 2 := by
  unfold su4CommObs
  have h := abs_le.mp (SU4.abs_normTrace_le_one (P * Q * P⁻¹ * Q⁻¹))
  constructor <;> linarith

/-- Pointwise quadratic rotation bound for Hilbert–Schmidt norm:
`sin² s · ‖Y‖_HS² ≤ 2 ‖X‖_HS² + 2 ‖cos s · X + sin s · Y‖_HS²`. -/
lemma hsNormSq_rot_quad (X Y : Matrix (Fin 4) (Fin 4) ℂ) (s : ℝ) :
    Real.sin s ^ 2 * hsNormSq Y ≤
      2 * hsNormSq X + 2 * hsNormSq ((Real.cos s : ℂ) • X + (Real.sin s : ℂ) • Y) := by
  have hcomp : ∀ x y : ℝ, Real.sin s ^ 2 * y ^ 2 ≤
      2 * x ^ 2 + 2 * (Real.cos s * x + Real.sin s * y) ^ 2 := by
    intro x y
    have hcos : Real.cos s ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq s, sq_nonneg (Real.sin s)]
    have h1 := mul_le_mul_of_nonneg_right hcos (sq_nonneg x)
    nlinarith [sq_nonneg (2 * Real.cos s * x + Real.sin s * y)]
  unfold hsNormSq
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  have hre := hcomp (X i j).re (Y i j).re
  have him := hcomp (X i j).im (Y i j).im
  linarith

lemma hsNormSq_comm_le_four_traceless {P : Matrix (Fin 4) (Fin 4) ℂ}
    (hP : Pᴴ * P = 1) (hP' : P * Pᴴ = 1) (W : Matrix (Fin 4) (Fin 4) ℂ) :
    hsNormSq (P * W - W * P) ≤ 4 * hsNormSq (tracelessPart W) := by
  have hcomm : P * W - W * P = P * tracelessPart W - tracelessPart W * P := by
    unfold tracelessPart
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
    abel
  rw [hcomm]
  calc
    hsNormSq (P * tracelessPart W - tracelessPart W * P)
        ≤ 2 * hsNormSq (P * tracelessPart W) + 2 * hsNormSq (tracelessPart W * P) :=
          hsNormSq_sub_le _ _
    _ = 4 * hsNormSq (tracelessPart W) := by
          rw [hsNormSq_mul_left_unitary hP, hsNormSq_mul_right_unitary hP']; ring

/-! ### 4. Concrete 4D `SU(4)` Wilson Lattice Gauge Theory on `(ℤ/Lℤ)³ × (ℤ/Tℤ)` -/

section Lattice4DSU4

variable {L T : ℕ} [NeZero L] [NeZero T]

/-- 4D `SU(4)` gauge link configuration on the periodic 4-torus `(ℤ/Lℤ)³ × (ℤ/Tℤ)`. -/
abbrev Config4SU4 (L T : ℕ) := Link4 L T → SU4

/-- Product Haar probability measure on `Config4SU4 L T`. -/
def configHaar4SU4 (L T : ℕ) : Measure (Config4SU4 L T) :=
  Measure.pi fun _ : Link4 L T => haarSU4

instance configHaar4SU4_prob (L T : ℕ) : IsProbabilityMeasure (configHaar4SU4 L T) := by
  unfold configHaar4SU4; infer_instance

/-- Left-multiply a single link `e₀` by `h ∈ SU4`, leaving all other links unchanged. -/
def singleLinkMulSU4 (e₀ : Link4 L T) (h : SU4) (U : Config4SU4 L T) : Config4SU4 L T :=
  fun e => if e = e₀ then h * U e else U e

/-- Oriented elementary `SU(4)` plaquette holonomy `U_p(x, μ, ν)`. -/
def plaquetteHol4SU4 (U : Config4SU4 L T) (x : Site4 L T) (μ ν : Fin 4) : SU4 :=
  U (x, μ) * U (stepSite4 x μ, ν) * (U (stepSite4 x ν, μ))⁻¹ * (U (x, ν))⁻¹

/-- Forward `SU(4)` staple around link `(x, μ)` in orthogonal direction `ν`. -/
def fwdStaple4SU4 (U : Config4SU4 L T) (x : Site4 L T) (μ ν : Fin 4) : SU4 :=
  U (x, ν) * U (stepSite4 x ν, μ) * (U (stepSite4 x μ, ν))⁻¹

/-- Backward `SU(4)` staple around link `(x, μ)` in orthogonal direction `ν`. -/
def bwdStaple4SU4 (U : Config4SU4 L T) (x : Site4 L T) (μ ν : Fin 4) : SU4 :=
  (U (backSite4 x ν, ν))⁻¹ * U (backSite4 x ν, μ) * U (stepSite4 (backSite4 x ν) μ, ν)

/-- Sum of the 6 `SU(4)` staple matrices touching link `e = (x, μ)` in `M₄(ℂ)`. -/
def stapleSum4SU4 (U : Config4SU4 L T) (e : Link4 L T) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
    ((fwdStaple4SU4 U e.1 e.2 ν).1 + (bwdStaple4SU4 U e.1 e.2 ν).1)

/-- Normalized trace pairing of link `e` with its 6 staples: `(1/4) Re Tr(U_e H_eᴴ)`. -/
def linkPlaqSum4SU4 (U : Config4SU4 L T) (e : Link4 L T) : ℝ :=
  su4NormTraceMat ((U e).1 * (stapleSum4SU4 U e)ᴴ)

/-- 4D `SU(4)` Wilson action `S_W(β, U) = β ∑_x ∑_{μ < ν} (1/4) Re Tr(U_p(x, μ, ν))`. -/
def wilsonAction4SU4 (β : ℝ) (U : Config4SU4 L T) : ℝ :=
  β * ∑ x : Site4 L T, ∑ p ∈ plaqPairs4, SU4.normTrace (plaquetteHol4SU4 U x p.1 p.2)

/-- Unnormalized 4D `SU(4)` Wilson Boltzmann weight `exp(S_W(β, U))`. -/
def wilsonWeight4SU4 (β : ℝ) (U : Config4SU4 L T) : ℝ :=
  Real.exp (wilsonAction4SU4 β U)

/-- 4D `SU(4)` Wilson partition function `Z_{L,T}^{(4)}(β)`. -/
def wilsonPartition4SU4 (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) : ℝ :=
  ∫ U, wilsonWeight4SU4 β U ∂configHaar4SU4 L T

/-- 4D `SU(4)` Wilson Gibbs expectation `⟨F⟩_{L,T,β}^{(4)}`. -/
def wilsonExpect4SU4 (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) (F : Config4SU4 L T → ℝ) : ℝ :=
  (wilsonPartition4SU4 L T β)⁻¹ * ∫ U, F U * wilsonWeight4SU4 β U ∂configHaar4SU4 L T

/-- Exact `SU(4)` 4D link-rotation loss factor `D_β^(4) = 1 + 15(1 + 6β)(2 + 4e)`. -/
def su4Loss (β : ℝ) : ℝ := 1 + 15 * (1 + 6 * β) * (2 + 4 * Real.exp 1)

lemma continuous_plaquetteHol4SU4 (x : Site4 L T) (μ ν : Fin 4) :
    Continuous (fun U : Config4SU4 L T => plaquetteHol4SU4 U x μ ν) := by
  unfold plaquetteHol4SU4
  exact (((continuous_apply (x, μ)).mul (continuous_apply (stepSite4 x μ, ν))).mul
    (continuous_apply (stepSite4 x ν, μ)).inv).mul (continuous_apply (x, ν)).inv

lemma continuous_wilsonAction4SU4 (β : ℝ) : Continuous (wilsonAction4SU4 (L := L) (T := T) β) := by
  unfold wilsonAction4SU4
  refine continuous_const.mul (continuous_finsetSum _ fun x _ =>
    continuous_finsetSum _ fun p _ => SU4.continuous_normTrace.comp (continuous_plaquetteHol4SU4 x p.1 p.2))

lemma wilsonAction4SU4_abs_le (β : ℝ) (U : Config4SU4 L T) :
    |wilsonAction4SU4 β U| ≤ |β| * ((Fintype.card (Site4 L T) * plaqPairs4.card : ℕ) : ℝ) := by
  unfold wilsonAction4SU4
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
  calc
    |∑ x : Site4 L T, ∑ p ∈ plaqPairs4, SU4.normTrace (plaquetteHol4SU4 U x p.1 p.2)|
        ≤ ∑ x : Site4 L T, |∑ p ∈ plaqPairs4, SU4.normTrace (plaquetteHol4SU4 U x p.1 p.2)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : Site4 L T, ∑ _p ∈ plaqPairs4, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun p _ => SU4.abs_normTrace_le_one _
    _ = ((Fintype.card (Site4 L T) * plaqPairs4.card : ℕ) : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]

theorem wilsonPartition4SU4_pos (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) :
    0 < wilsonPartition4SU4 L T β := by
  unfold wilsonPartition4SU4 wilsonWeight4SU4
  set M : ℝ := |β| * ((Fintype.card (Site4 L T) * plaqPairs4.card : ℕ) : ℝ)
  have hlow : ∀ U : Config4SU4 L T, Real.exp (-M) ≤ Real.exp (wilsonAction4SU4 β U) := fun U =>
    Real.exp_le_exp.mpr (neg_le_of_abs_le (wilsonAction4SU4_abs_le β U))
  have hint : Integrable (fun U : Config4SU4 L T => Real.exp (wilsonAction4SU4 β U))
      (configHaar4SU4 L T) :=
    (Real.continuous_exp.comp (continuous_wilsonAction4SU4 β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono : ∫ _U : Config4SU4 L T, Real.exp (-M) ∂configHaar4SU4 L T ≤
      ∫ U : Config4SU4 L T, Real.exp (wilsonAction4SU4 β U) ∂configHaar4SU4 L T :=
    integral_mono (integrable_const _) hint hlow
  have hconst : ∫ _U : Config4SU4 L T, Real.exp (-M) ∂configHaar4SU4 L T = Real.exp (-M) := by
    simp
  linarith [Real.exp_pos (-M)]

omit [NeZero L] [NeZero T] in
lemma continuous_singleLinkMulSU4 (e₀ : Link4 L T) (h : SU4) :
    Continuous (singleLinkMulSU4 e₀ h) := by
  refine continuous_pi fun k => ?_
  by_cases hk : k = e₀
  · simp only [singleLinkMulSU4, hk, ↓reduceIte]
    exact continuous_const.mul (continuous_apply _)
  · simp only [singleLinkMulSU4, hk, ↓reduceIte]
    exact continuous_apply _

omit [NeZero L] [NeZero T] in
lemma measurePreserving_singleLinkMulSU4 (e₀ : Link4 L T) (h : SU4) :
    MeasurePreserving (singleLinkMulSU4 e₀ h) (configHaar4SU4 L T) (configHaar4SU4 L T) := by
  have heq : singleLinkMulSU4 e₀ h = fun (U : Config4SU4 L T) (e : Link4 L T) =>
      (if e = e₀ then h else 1) * U e := by
    funext U e
    by_cases he : e = e₀ <;> simp [singleLinkMulSU4, he]
  rw [heq]
  unfold configHaar4SU4
  exact MeasureTheory.measurePreserving_pi _ _ fun e =>
    MeasureTheory.measurePreserving_mul_left haarSU4 (if e = e₀ then h else 1)

omit [NeZero L] [NeZero T] in
lemma integral_singleLinkMulSU4 (e₀ : Link4 L T) (h : SU4) (F : Config4SU4 L T → ℝ) :
    ∫ U, F (singleLinkMulSU4 e₀ h U) ∂configHaar4SU4 L T = ∫ U, F U ∂configHaar4SU4 L T := by
  let eEquiv : Config4SU4 L T ≃ᵐ Config4SU4 L T :=
    { toFun := singleLinkMulSU4 e₀ h
      invFun := singleLinkMulSU4 e₀ h⁻¹
      left_inv := fun U => by
        funext e; by_cases he : e = e₀ <;> simp [singleLinkMulSU4, he]
      right_inv := fun U => by
        funext e; by_cases he : e = e₀ <;> simp [singleLinkMulSU4, he]
      measurable_toFun := (continuous_singleLinkMulSU4 e₀ h).measurable
      measurable_invFun := (continuous_singleLinkMulSU4 e₀ h⁻¹).measurable }
  exact (measurePreserving_singleLinkMulSU4 e₀ h).integral_comp' (f := eEquiv) F

lemma normTrace_fwdStaple4SU4 (U : Config4SU4 L T) (x : Site4 L T) (μ ν : Fin 4) :
    su4NormTraceMat ((U (x, μ)).1 * (fwdStaple4SU4 U x μ ν).1ᴴ) =
      SU4.normTrace (plaquetteHol4SU4 U x μ ν) := by
  change SU4.normTrace (U (x, μ) * (fwdStaple4SU4 U x μ ν)⁻¹) = _
  unfold fwdStaple4SU4 plaquetteHol4SU4
  congr 1; group

lemma normTrace_bwdStaple4SU4 (U : Config4SU4 L T) (x : Site4 L T) (μ ν : Fin 4) :
    su4NormTraceMat ((U (x, μ)).1 * (bwdStaple4SU4 U x μ ν).1ᴴ) =
      SU4.normTrace (plaquetteHol4SU4 U (backSite4 x ν) μ ν) := by
  change SU4.normTrace (U (x, μ) * (bwdStaple4SU4 U x μ ν)⁻¹) = _
  unfold bwdStaple4SU4 plaquetteHol4SU4
  rw [stepSite4_backSite4 x ν, ← SU4.normTrace_inv]
  have h1 :
      (U (x, μ) * ((U (backSite4 x ν, ν))⁻¹ * U (backSite4 x ν, μ) *
        U (stepSite4 (backSite4 x ν) μ, ν))⁻¹)⁻¹ =
      (U (backSite4 x ν, ν))⁻¹ * (U (backSite4 x ν, μ) *
        U (stepSite4 (backSite4 x ν) μ, ν) * (U (x, μ))⁻¹) := by group
  rw [h1, SU4.normTrace_mul_comm]

lemma linkPlaqSum4SU4_le_six (U : Config4SU4 L T) (e : Link4 L T) :
    linkPlaqSum4SU4 U e ≤ 6 := by
  unfold linkPlaqSum4SU4 stapleSum4SU4 su4NormTraceMat
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_add, Matrix.mul_add,
    Matrix.trace_sum, Matrix.trace_add, Complex.re_sum, Complex.add_re, Finset.mul_sum]
  have hterm : ∀ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
      (1 / 4 : ℝ) * ((Matrix.trace ((U e).1 * (fwdStaple4SU4 U e.1 e.2 ν).1ᴴ)).re +
        (Matrix.trace ((U e).1 * (bwdStaple4SU4 U e.1 e.2 ν).1ᴴ)).re) ≤ 2 := by
    intro ν _
    have h1 := (abs_le.mp (SU4.abs_normTrace_le_one (U e * (fwdStaple4SU4 U e.1 e.2 ν)⁻¹))).2
    have h2 := (abs_le.mp (SU4.abs_normTrace_le_one (U e * (bwdStaple4SU4 U e.1 e.2 ν)⁻¹))).2
    unfold SU4.normTrace su4NormTraceMat at h1 h2
    simp only [SU4.mul_val, SU4.inv_val] at h1 h2
    linarith
  have hcard_μ : ∀ μ : Fin 4, (Finset.univ.filter (fun ν : Fin 4 => ν ≠ μ)).card = 3 := by
    intro μ; fin_cases μ <;> decide
  have hcard : (Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)).card = 3 := hcard_μ e.2
  calc
    (∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
      (1 / 4 : ℝ) * ((Matrix.trace ((U e).1 * (fwdStaple4SU4 U e.1 e.2 ν).1ᴴ)).re +
        (Matrix.trace ((U e).1 * (bwdStaple4SU4 U e.1 e.2 ν).1ᴴ)).re))
        ≤ ∑ _ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2), (2 : ℝ) :=
          Finset.sum_le_sum hterm
    _ = 6 := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num

/-- Exact single-link action variation on the 4D periodic `SU(4)` lattice (`L, T ≥ 2`). -/
theorem wilsonAction4SU4_singleLinkMul (hL : 2 ≤ L) (hT : 2 ≤ T)
    (e₀ : Link4 L T) (h : SU4) (U : Config4SU4 L T) :
    wilsonAction4SU4 1 (singleLinkMulSU4 e₀ h U) =
      wilsonAction4SU4 1 U - linkPlaqSum4SU4 U e₀ +
        su4NormTraceMat ((h * U e₀).1 * (stapleSum4SU4 U e₀)ᴴ) := by
  have hdiff :
      wilsonAction4SU4 1 (singleLinkMulSU4 e₀ h U) - wilsonAction4SU4 1 U =
        su4NormTraceMat ((h * U e₀).1 * (stapleSum4SU4 U e₀)ᴴ) - linkPlaqSum4SU4 U e₀ := by
    unfold wilsonAction4SU4
    rw [one_mul, one_mul, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    -- Helper: for any plaquette `(x, μ, ν)` with `μ ≠ ν`, only 4 sites touch `e₀ = (x₀, μ₀)`.
    have hplaq_ne : ∀ (x : Site4 L T) (μ ν : Fin 4),
        (x, μ) ≠ e₀ → (stepSite4 x μ, ν) ≠ e₀ → (stepSite4 x ν, μ) ≠ e₀ → (x, ν) ≠ e₀ →
        plaquetteHol4SU4 (singleLinkMulSU4 e₀ h U) x μ ν = plaquetteHol4SU4 U x μ ν := by
      intro x μ ν h1 h2 h3 h4
      simp only [plaquetteHol4SU4, singleLinkMulSU4, h1, h2, h3, h4, ↓reduceIte]
    have hpair : ∀ p ∈ plaqPairs4,
        (∑ x : Site4 L T,
          (SU4.normTrace (plaquetteHol4SU4 (singleLinkMulSU4 e₀ h U) x p.1 p.2) -
            SU4.normTrace (plaquetteHol4SU4 U x p.1 p.2))) =
        (if p.1 = e₀.2 then
            (su4NormTraceMat ((h * U e₀).1 * (fwdStaple4SU4 U e₀.1 e₀.2 p.2).1ᴴ) -
              su4NormTraceMat ((U e₀).1 * (fwdStaple4SU4 U e₀.1 e₀.2 p.2).1ᴴ)) +
            (su4NormTraceMat ((h * U e₀).1 * (bwdStaple4SU4 U e₀.1 e₀.2 p.2).1ᴴ) -
              su4NormTraceMat ((U e₀).1 * (bwdStaple4SU4 U e₀.1 e₀.2 p.2).1ᴴ))
          else if p.2 = e₀.2 then
            (su4NormTraceMat ((h * U e₀).1 * (fwdStaple4SU4 U e₀.1 e₀.2 p.1).1ᴴ) -
              su4NormTraceMat ((U e₀).1 * (fwdStaple4SU4 U e₀.1 e₀.2 p.1).1ᴴ)) +
            (su4NormTraceMat ((h * U e₀).1 * (bwdStaple4SU4 U e₀.1 e₀.2 p.1).1ᴴ) -
              su4NormTraceMat ((U e₀).1 * (bwdStaple4SU4 U e₀.1 e₀.2 p.1).1ᴴ))
          else 0) := by
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hpne : p.1 ≠ p.2 := ne_of_lt hlt
      by_cases h1 : p.1 = e₀.2
      · simp only [h1, ↓reduceIte]
        have h2ne : p.2 ≠ e₀.2 := by rw [← h1]; exact hpne.symm
        have hbk_ne : backSite4 e₀.1 p.2 ≠ e₀.1 := fun heq => by
          have hs := congrArg (fun y => stepSite4 y p.2) heq
          rw [stepSite4_backSite4] at hs
          exact stepSite4_ne_self hL hT e₀.1 p.2 hs.symm
        have hzero : ∀ x : Site4 L T, x ≠ e₀.1 → x ≠ backSite4 e₀.1 p.2 →
            SU4.normTrace (plaquetteHol4SU4 (singleLinkMulSU4 e₀ h U) x e₀.2 p.2) -
              SU4.normTrace (plaquetteHol4SU4 U x e₀.2 p.2) = 0 := by
          intro x hx1 hx2
          rw [hplaq_ne x e₀.2 p.2]
          · ring
          · intro heq; exact hx1 (congrArg Prod.fst heq)
          · intro heq; exact h2ne (congrArg Prod.snd heq)
          · intro heq
            have hf : stepSite4 x p.2 = e₀.1 := congrArg Prod.fst heq
            have hb := congrArg (fun y => backSite4 y p.2) hf
            rw [backSite4_stepSite4] at hb
            exact hx2 hb
          · intro heq; exact h2ne (congrArg Prod.snd heq)
        have hsum2 :
            (∑ x : Site4 L T,
              (SU4.normTrace (plaquetteHol4SU4 (singleLinkMulSU4 e₀ h U) x e₀.2 p.2) -
                SU4.normTrace (plaquetteHol4SU4 U x e₀.2 p.2))) =
            (SU4.normTrace (plaquetteHol4SU4 (singleLinkMulSU4 e₀ h U) e₀.1 e₀.2 p.2) -
              SU4.normTrace (plaquetteHol4SU4 U e₀.1 e₀.2 p.2)) +
            (SU4.normTrace (plaquetteHol4SU4 (singleLinkMulSU4 e₀ h U) (backSite4 e₀.1 p.2) e₀.2 p.2) -
              SU4.normTrace (plaquetteHol4SU4 U (backSite4 e₀.1 p.2) e₀.2 p.2)) := by
          rw [← Finset.sum_subset (Finset.subset_univ ({e₀.1, backSite4 e₀.1 p.2} : Finset (Site4 L T)))]
          · rw [Finset.sum_pair hbk_ne.symm]
          · intro x _ hx
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            exact hzero x hx.1 hx.2
        rw [hsum2]
        have hfwd_eq :
            SU4.normTrace (plaquetteHol4SU4 (singleLinkMulSU4 e₀ h U) e₀.1 e₀.2 p.2) =
              su4NormTraceMat ((h * U e₀).1 * (fwdStaple4SU4 U e₀.1 e₀.2 p.2).1ᴴ) := by
          have ha := normTrace_fwdStaple4SU4 (singleLinkMulSU4 e₀ h U) e₀.1 e₀.2 p.2
          rw [← ha]
          have hst : fwdStaple4SU4 (singleLinkMulSU4 e₀ h U) e₀.1 e₀.2 p.2 =
              fwdStaple4SU4 U e₀.1 e₀.2 p.2 := by
            unfold fwdStaple4SU4 singleLinkMulSU4
            have ha1 : (e₀.1, p.2) ≠ e₀ := fun heq => h2ne (congrArg Prod.snd heq)
            have ha2 : (stepSite4 e₀.1 p.2, e₀.2) ≠ e₀ := fun heq =>
              stepSite4_ne_self hL hT e₀.1 p.2 (congrArg Prod.fst heq)
            have ha3 : (stepSite4 e₀.1 e₀.2, p.2) ≠ e₀ := fun heq => h2ne (congrArg Prod.snd heq)
            simp only [ha1, ha2, ha3, ↓reduceIte]
          rw [hst]
          simp [singleLinkMulSU4]
        have hbwd_eq :
            SU4.normTrace (plaquetteHol4SU4 (singleLinkMulSU4 e₀ h U) (backSite4 e₀.1 p.2) e₀.2 p.2) =
              su4NormTraceMat ((h * U e₀).1 * (bwdStaple4SU4 U e₀.1 e₀.2 p.2).1ᴴ) := by
          have hb := normTrace_bwdStaple4SU4 (singleLinkMulSU4 e₀ h U) e₀.1 e₀.2 p.2
          rw [← hb]
          have hst : bwdStaple4SU4 (singleLinkMulSU4 e₀ h U) e₀.1 e₀.2 p.2 =
              bwdStaple4SU4 U e₀.1 e₀.2 p.2 := by
            unfold bwdStaple4SU4 singleLinkMulSU4
            have hb1 : (backSite4 e₀.1 p.2, p.2) ≠ e₀ := fun heq => h2ne (congrArg Prod.snd heq)
            have hb2 : (backSite4 e₀.1 p.2, e₀.2) ≠ e₀ := fun heq => hbk_ne (congrArg Prod.fst heq)
            have hb3 : (stepSite4 (backSite4 e₀.1 p.2) e₀.2, p.2) ≠ e₀ := fun heq =>
              h2ne (congrArg Prod.snd heq)
            simp only [hb1, hb2, hb3, ↓reduceIte]
          rw [hst]
          simp [singleLinkMulSU4]
        rw [hfwd_eq, hbwd_eq, ← normTrace_fwdStaple4SU4 U e₀.1 e₀.2 p.2,
          ← normTrace_bwdStaple4SU4 U e₀.1 e₀.2 p.2]
      · by_cases h2 : p.2 = e₀.2
        · simp only [h1, h2, ↓reduceIte]
          have h1ne : p.1 ≠ e₀.2 := h1
          have hbk_ne : backSite4 e₀.1 p.1 ≠ e₀.1 := fun heq => by
            have hs := congrArg (fun y => stepSite4 y p.1) heq
            rw [stepSite4_backSite4] at hs
            exact stepSite4_ne_self hL hT e₀.1 p.1 hs.symm
          have hsym : ∀ V : Config4SU4 L T, ∀ x : Site4 L T,
              SU4.normTrace (plaquetteHol4SU4 V x p.1 e₀.2) =
                SU4.normTrace (plaquetteHol4SU4 V x e₀.2 p.1) := by
            intro V x
            unfold plaquetteHol4SU4
            rw [← SU4.normTrace_inv]
            congr 1; group
          simp_rw [hsym]
          have hzero : ∀ x : Site4 L T, x ≠ e₀.1 → x ≠ backSite4 e₀.1 p.1 →
              SU4.normTrace (plaquetteHol4SU4 (singleLinkMulSU4 e₀ h U) x e₀.2 p.1) -
                SU4.normTrace (plaquetteHol4SU4 U x e₀.2 p.1) = 0 := by
            intro x hx1 hx2
            rw [hplaq_ne x e₀.2 p.1]
            · ring
            · intro heq; exact hx1 (congrArg Prod.fst heq)
            · intro heq; exact h1ne (congrArg Prod.snd heq)
            · intro heq
              have hf : stepSite4 x p.1 = e₀.1 := congrArg Prod.fst heq
              have hb := congrArg (fun y => backSite4 y p.1) hf
              rw [backSite4_stepSite4] at hb
              exact hx2 hb
            · intro heq; exact h1ne (congrArg Prod.snd heq)
          have hsum2 :
              (∑ x : Site4 L T,
                (SU4.normTrace (plaquetteHol4SU4 (singleLinkMulSU4 e₀ h U) x e₀.2 p.1) -
                  SU4.normTrace (plaquetteHol4SU4 U x e₀.2 p.1))) =
              (SU4.normTrace (plaquetteHol4SU4 (singleLinkMulSU4 e₀ h U) e₀.1 e₀.2 p.1) -
                SU4.normTrace (plaquetteHol4SU4 U e₀.1 e₀.2 p.1)) +
              (SU4.normTrace (plaquetteHol4SU4 (singleLinkMulSU4 e₀ h U) (backSite4 e₀.1 p.1) e₀.2 p.1) -
                SU4.normTrace (plaquetteHol4SU4 U (backSite4 e₀.1 p.1) e₀.2 p.1)) := by
            rw [← Finset.sum_subset (Finset.subset_univ ({e₀.1, backSite4 e₀.1 p.1} : Finset (Site4 L T)))]
            · rw [Finset.sum_pair hbk_ne.symm]
            · intro x _ hx
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
              exact hzero x hx.1 hx.2
          rw [hsum2]
          have hfwd_eq :
              SU4.normTrace (plaquetteHol4SU4 (singleLinkMulSU4 e₀ h U) e₀.1 e₀.2 p.1) =
                su4NormTraceMat ((h * U e₀).1 * (fwdStaple4SU4 U e₀.1 e₀.2 p.1).1ᴴ) := by
            have ha := normTrace_fwdStaple4SU4 (singleLinkMulSU4 e₀ h U) e₀.1 e₀.2 p.1
            rw [← ha]
            have hst : fwdStaple4SU4 (singleLinkMulSU4 e₀ h U) e₀.1 e₀.2 p.1 =
                fwdStaple4SU4 U e₀.1 e₀.2 p.1 := by
              unfold fwdStaple4SU4 singleLinkMulSU4
              have ha1 : (e₀.1, p.1) ≠ e₀ := fun heq => h1ne (congrArg Prod.snd heq)
              have ha2 : (stepSite4 e₀.1 p.1, e₀.2) ≠ e₀ := fun heq =>
                stepSite4_ne_self hL hT e₀.1 p.1 (congrArg Prod.fst heq)
              have ha3 : (stepSite4 e₀.1 e₀.2, p.1) ≠ e₀ := fun heq => h1ne (congrArg Prod.snd heq)
              simp only [ha1, ha2, ha3, ↓reduceIte]
            rw [hst]
            simp [singleLinkMulSU4]
          have hbwd_eq :
              SU4.normTrace (plaquetteHol4SU4 (singleLinkMulSU4 e₀ h U) (backSite4 e₀.1 p.1) e₀.2 p.1) =
                su4NormTraceMat ((h * U e₀).1 * (bwdStaple4SU4 U e₀.1 e₀.2 p.1).1ᴴ) := by
            have hb := normTrace_bwdStaple4SU4 (singleLinkMulSU4 e₀ h U) e₀.1 e₀.2 p.1
            rw [← hb]
            have hst : bwdStaple4SU4 (singleLinkMulSU4 e₀ h U) e₀.1 e₀.2 p.1 =
                bwdStaple4SU4 U e₀.1 e₀.2 p.1 := by
              unfold bwdStaple4SU4 singleLinkMulSU4
              have hb1 : (backSite4 e₀.1 p.1, p.1) ≠ e₀ := fun heq => h1ne (congrArg Prod.snd heq)
              have hb2 : (backSite4 e₀.1 p.1, e₀.2) ≠ e₀ := fun heq => hbk_ne (congrArg Prod.fst heq)
              have hb3 : (stepSite4 (backSite4 e₀.1 p.1) e₀.2, p.1) ≠ e₀ := fun heq =>
                h1ne (congrArg Prod.snd heq)
              simp only [hb1, hb2, hb3, ↓reduceIte]
            rw [hst]
            simp [singleLinkMulSU4]
          rw [hfwd_eq, hbwd_eq, ← normTrace_fwdStaple4SU4 U e₀.1 e₀.2 p.1,
            ← normTrace_bwdStaple4SU4 U e₀.1 e₀.2 p.1]
        · simp only [h1, h2, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [hplaq_ne x p.1 p.2]
          · ring
          · intro heq; exact h1 (congrArg Prod.snd heq)
          · intro heq; exact h2 (congrArg Prod.snd heq)
          · intro heq; exact h1 (congrArg Prod.snd heq)
          · intro heq; exact h2 (congrArg Prod.snd heq)
    rw [Finset.sum_congr rfl hpair]
    -- Match the sum over `plaqPairs4` with the 3 orthogonal directions `ν ≠ e₀.2`.
    have hp6 : plaqPairs4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
    have hexpand_rhs :
        su4NormTraceMat ((h * U e₀).1 * (stapleSum4SU4 U e₀)ᴴ) - linkPlaqSum4SU4 U e₀ =
          ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e₀.2),
            ((su4NormTraceMat ((h * U e₀).1 * (fwdStaple4SU4 U e₀.1 e₀.2 ν).1ᴴ) -
                su4NormTraceMat ((U e₀).1 * (fwdStaple4SU4 U e₀.1 e₀.2 ν).1ᴴ)) +
             (su4NormTraceMat ((h * U e₀).1 * (bwdStaple4SU4 U e₀.1 e₀.2 ν).1ᴴ) -
                su4NormTraceMat ((U e₀).1 * (bwdStaple4SU4 U e₀.1 e₀.2 ν).1ᴴ))) := by
      unfold linkPlaqSum4SU4 stapleSum4SU4 su4NormTraceMat
      simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_add, Matrix.mul_add,
        Matrix.trace_sum, Matrix.trace_add, Complex.re_sum, Complex.add_re, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν _ => by ring
    rw [hexpand_rhs, hp6]
    rcases e₀ with ⟨x₀, μ₀⟩
    fin_cases μ₀
    · have f0 : Finset.univ.filter (fun ν : Fin 4 => ν ≠ (0 : Fin 4)) = {1, 2, 3} := by decide
      rw [show (⟨0, by omega⟩ : Fin 4) = 0 from rfl, f0]
      simp [Finset.sum_insert, Finset.sum_singleton]
    · have f1 : Finset.univ.filter (fun ν : Fin 4 => ν ≠ (1 : Fin 4)) = {0, 2, 3} := by decide
      rw [show (⟨1, by omega⟩ : Fin 4) = 1 from rfl, f1]
      simp [Finset.sum_insert, Finset.sum_singleton]
    · have f2 : Finset.univ.filter (fun ν : Fin 4 => ν ≠ (2 : Fin 4)) = {0, 1, 3} := by decide
      rw [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, f2]
      simp [Finset.sum_insert, Finset.sum_singleton]
    · have f3 : Finset.univ.filter (fun ν : Fin 4 => ν ≠ (3 : Fin 4)) = {0, 1, 2} := by decide
      rw [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, f3]
      simp [Finset.sum_insert, Finset.sum_singleton]
  linarith

/-! ### 5. 4D `SU(4)` Local Quantum Rigidity Theorems -/

lemma su4_angle {β : ℝ} (hβ : 0 ≤ β) :
    ∃ t : ℝ, 6 * β * (1 - Real.cos t) ≤ 1 ∧ 1 ≤ (1 + 6 * β) * Real.sin t ^ 2 := by
  let d := 1 + 6 * β
  have hd : 1 ≤ d := by unfold d; linarith
  have dp : 0 < d := by linarith
  have p : 0 < 1 / d := by positivity
  have q : 1 / d ≤ 1 := (div_le_one dp).mpr hd
  refine ⟨Real.arccos (1 - 1 / d), ?_⟩
  rw [Real.sin_sq, Real.cos_arccos (by linarith) (by linarith)]
  have e : d * (1 / d) = 1 := by field_simp
  have f : d * (1 / d) ^ 2 = 1 / d := by field_simp
  unfold d at *
  constructor <;> linarith

lemma su4_favorable (hL : 2 ≤ L) (hT : 2 ≤ T) {β t : ℝ} (hβ : 0 ≤ β)
    (ht : 6 * β * (1 - Real.cos t) ≤ 1) (e : Link4 L T) (α : Fin 15) (U : Config4SU4 L T) :
    ∃ s ∈ ({t, -t} : Set ℝ), wilsonWeight4SU4 β U ≤
      Real.exp 1 * wilsonWeight4SU4 β (singleLinkMulSU4 e (su4RotPath α s) U) := by
  have ub : linkPlaqSum4SU4 U e ≤ 6 := linkPlaqSum4SU4_le_six U e
  have cost := mul_le_mul_of_nonneg_left ub
    (mul_nonneg hβ (sub_nonneg.mpr (Real.cos_le_one t)))
  set term : ℝ := su4NormTraceMat ((su4Inv α * U e).1 * (stapleSum4SU4 U e)ᴴ)
  obtain ⟨s, hs, hc, hy⟩ : ∃ s ∈ ({t, -t} : Set ℝ), Real.cos s = Real.cos t ∧
      0 ≤ Real.sin s * term := by
    rcases le_total 0 (Real.sin t * term) with h | h
    · exact ⟨t, by simp, rfl, h⟩
    · exact ⟨-t, by simp, Real.cos_neg _, by rw [Real.sin_neg, neg_mul]; exact neg_nonneg.mpr h⟩
  refine ⟨s, hs, ?_⟩
  have wt (V : Config4SU4 L T) : wilsonWeight4SU4 β V = Real.exp (β * wilsonAction4SU4 1 V) := by
    simp [wilsonWeight4SU4, wilsonAction4SU4]
  have hrot : su4NormTraceMat ((su4RotPath α s * U e).1 * (stapleSum4SU4 U e)ᴴ) =
      Real.cos s * linkPlaqSum4SU4 U e + Real.sin s * term := by
    unfold linkPlaqSum4SU4 term su4NormTraceMat
    simp only [SU4.mul_val, su4RotPath_val, su4Inv_val, su4RotPathMat,
      Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_add, Matrix.trace_smul, Complex.add_re, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [wt, wt, ← Real.exp_add, Real.exp_le_exp, wilsonAction4SU4_singleLinkMul hL hT, hrot, hc]
  linarith only [cost, ht, mul_nonneg hβ hy]

/-- Single Pauli-tensor direction fluctuation bound in 4D `SU(4)` Wilson theory. -/
theorem su4_direction (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β) (e : Link4 L T)
    (α : Fin 15) {F : Config4SU4 L T → ℝ} (hc : Continuous F) (hp : ∀ U, 0 ≤ F U)
    (quad : ∀ U s, Real.sin s ^ 2 * F (singleLinkMulSU4 e (su4Inv α) U) ≤
      2 * F U + 2 * F (singleLinkMulSU4 e (su4RotPath α s) U)) :
    wilsonExpect4SU4 L T β (fun U => F (singleLinkMulSU4 e (su4Inv α) U)) ≤
      (1 + 6 * β) * (2 + 4 * Real.exp 1) * wilsonExpect4SU4 L T β F := by
  obtain ⟨t, ht, st⟩ := su4_angle hβ
  let μ := configHaar4SU4 L T
  let W := fun U : Config4SU4 L T => wilsonWeight4SU4 β U
  let f := fun U => F U * W U
  let g := fun s U => f (singleLinkMulSU4 e (su4RotPath α s) U)
  have cw : Continuous W := (continuous_wilsonAction4SU4 β).rexp
  have cf : Continuous f := hc.mul cw
  have wp (U) : 0 < W U := Real.exp_pos _
  have gp (s U) : 0 ≤ g s U := mul_nonneg (hp _) (wp _).le
  have ig (s) : Integrable (g s) μ :=
    (cf.comp (continuous_singleLinkMulSU4 _ _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ff : Integrable f μ :=
    cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have p : 0 ≤ 1 + 6 * β := by positivity
  have bound : ∫ U, F (singleLinkMulSU4 e (su4Inv α) U) * W U ∂μ ≤
      ∫ U, (1 + 6 * β) * (2 * f U + (2 * Real.exp 1) * (g t U + g (-t) U)) ∂μ := by
    refine integral_mono (((hc.comp (continuous_singleLinkMulSU4 _ _)).mul cw).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (((ff.const_mul _).add
      (((ig t).add (ig (-t))).const_mul _)).const_mul _) fun U => ?_
    obtain ⟨s, hs, w⟩ := su4_favorable hL hT hβ ht e α U
    have ge : g s U ≤ g t U + g (-t) U := by
      rcases hs with rfl | hs
      · exact le_add_of_nonneg_right (gp _ _)
      · rw [Set.mem_singleton_iff.mp hs]
        exact le_add_of_nonneg_left (gp _ _)
    have m : F (singleLinkMulSU4 e (su4RotPath α s) U) * W U ≤
        Real.exp 1 * (g t U + g (-t) U) := by
      refine (mul_le_mul_of_nonneg_left w (hp _)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ge (Real.exp_pos _).le
    have ss : Real.sin s ^ 2 = Real.sin t ^ 2 := by
      rcases hs with rfl | hs
      · rfl
      · rw [Set.mem_singleton_iff.mp hs, Real.sin_neg, neg_sq]
    have a := mul_le_mul_of_nonneg_right (quad U s) (wp U).le
    rw [ss] at a
    have h := mul_le_mul_of_nonneg_right st (mul_nonneg (hp (singleLinkMulSU4 e (su4Inv α) U))
      (wp U).le)
    rw [one_mul] at h
    refine h.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ p
    unfold f
    linarith only [a, m]
  have eq (s) : ∫ U, g s U ∂μ = ∫ U, f U ∂μ := integral_singleLinkMulSU4 _ _ f
  have ia : Integrable (fun U => g t U + g (-t) U) μ := (ig t).add (ig (-t))
  rw [integral_const_mul, integral_add (ff.const_mul _) (ia.const_mul _),
    integral_const_mul, integral_const_mul, integral_add (ig t) (ig (-t)), eq, eq] at bound
  unfold wilsonExpect4SU4
  rw [mul_left_comm ((1 + 6 * β) * (2 + 4 * Real.exp 1))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (wilsonPartition4SU4_pos L T β).le)
  refine bound.trans_eq ?_
  change _ = _ * ∫ U, f U ∂μ
  ring

/-- **15-Direction `SU(4)` Link-Rotation Averaging Bound** with exact loss `D_β^(4) = su4Loss β`. -/
theorem su4_average (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β) (e : Link4 L T)
    {F G : Config4SU4 L T → ℝ} (hc : Continuous F) (hp : ∀ U, 0 ≤ F U)
    (quad : ∀ α U s, Real.sin s ^ 2 * F (singleLinkMulSU4 e (su4Inv α) U) ≤
      2 * F U + 2 * F (singleLinkMulSU4 e (su4RotPath α s) U))
    (trace : ∀ U, F U + ∑ α : Fin 15, F (singleLinkMulSU4 e (su4Inv α) U) = G U) :
    wilsonExpect4SU4 L T β G ≤ su4Loss β * wilsonExpect4SU4 L T β F := by
  let f := fun α U => F (singleLinkMulSU4 e (su4Inv α) U)
  have cw : Continuous (fun U : Config4SU4 L T => wilsonWeight4SU4 β U) :=
    (continuous_wilsonAction4SU4 β).rexp
  have ig (α) : Integrable (fun U => f α U * wilsonWeight4SU4 β U) (configHaar4SU4 L T) :=
    ((hc.comp (continuous_singleLinkMulSU4 _ _)).mul cw).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have eq : wilsonExpect4SU4 L T β G = wilsonExpect4SU4 L T β F +
      ∑ α : Fin 15, wilsonExpect4SU4 L T β (f α) := by
    unfold wilsonExpect4SU4
    have gh (U) : G U * wilsonWeight4SU4 β U = F U * wilsonWeight4SU4 β U +
        ∑ α : Fin 15, f α U * wilsonWeight4SU4 β U := by
      rw [← trace, add_mul, Finset.sum_mul]
    simp_rw [gh]
    have ij : Integrable (fun U => F U * wilsonWeight4SU4 β U) (configHaar4SU4 L T) :=
      (hc.mul cw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add ij (integrable_finsetSum Finset.univ (fun α _ => ig α)),
      integral_finsetSum _ (fun α _ => ig α), mul_add, Finset.mul_sum]
  rw [eq]
  have hsum : ∑ α : Fin 15, wilsonExpect4SU4 L T β (f α) ≤
      15 * ((1 + 6 * β) * (2 + 4 * Real.exp 1) * wilsonExpect4SU4 L T β F) := by
    calc
      ∑ α : Fin 15, wilsonExpect4SU4 L T β (f α)
          ≤ ∑ _α : Fin 15, ((1 + 6 * β) * (2 + 4 * Real.exp 1) * wilsonExpect4SU4 L T β F) :=
            Finset.sum_le_sum fun α _ => su4_direction hL hT hβ e α hc hp (quad α)
      _ = 15 * ((1 + 6 * β) * (2 + 4 * Real.exp 1) * wilsonExpect4SU4 L T β F) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  unfold su4Loss
  linarith

private lemma continuous_hsNormSq {X : Type*} [TopologicalSpace X]
    {M : X → Matrix (Fin 4) (Fin 4) ℂ} (hM : Continuous M) :
    Continuous (fun x => hsNormSq (M x)) := by
  unfold hsNormSq
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact Complex.continuous_normSq.comp ((continuous_apply j).comp ((continuous_apply i).comp hM))

private lemma continuous_tracelessPart {X : Type*} [TopologicalSpace X]
    {M : X → Matrix (Fin 4) (Fin 4) ℂ} (hM : Continuous M) :
    Continuous (fun x => tracelessPart (M x)) := by
  unfold tracelessPart
  have htr : Continuous (fun x => Matrix.trace (M x)) := by
    simp only [Matrix.trace, Matrix.diag]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp hM)
  exact hM.sub ((htr.div_const 4).smul continuous_const)

private lemma su4_trade (P : SU4) (V A : Matrix (Fin 4) (Fin 4) ℂ) {D : ℝ} (hD : 0 ≤ D) :
    hsNormSq (tracelessPart V) + (D / 16) * hsNormSq (P.1 * A - A * P.1) ≤
      2 * hsNormSq (tracelessPart A) +
        ((D / 8) * hsNormSq (P.1 * V - V * P.1) +
          (D / 2 + 2) * hsNormSq (tracelessPart (V - A))) := by
  have hu : hsNormSq (tracelessPart V) ≤
      2 * hsNormSq (tracelessPart A) + 2 * hsNormSq (tracelessPart (V - A)) := by
    have h := hsNormSq_add_le (tracelessPart A) (tracelessPart (V - A))
    rw [← tracelessPart_add, add_sub_cancel] at h
    exact h
  have hc : hsNormSq (P.1 * A - A * P.1) ≤
      2 * hsNormSq (P.1 * V - V * P.1) + 2 * hsNormSq (P.1 * (V - A) - (V - A) * P.1) := by
    have h := hsNormSq_sub_le (P.1 * V - V * P.1) (P.1 * (V - A) - (V - A) * P.1)
    have heq : (P.1 * V - V * P.1) - (P.1 * (V - A) - (V - A) * P.1) = P.1 * A - A * P.1 := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rwa [heq] at h
  have hle := hsNormSq_comm_le_four_traceless P.2.1 (SU4.mul_conjTranspose P) (V - A)
  have hD16 : 0 ≤ D / 16 := by positivity
  linarith [mul_le_mul_of_nonneg_left hc hD16, mul_le_mul_of_nonneg_left hle hD16]

/-- **Theorem 1 (4D `SU(4)` Local Rigidity vs. Flexibility — Prediction–Noncommutation Tradeoff)**:
For any continuous `M₄(ℂ)` color deformation `V` and any continuous predictor `A` blind to
link `(x, 0)`, in the 4D `SU(4)` Wilson measure:
`𝔼‖V_tl‖_HS² ≤ (D_β^(4) / 8) 𝔼‖[P, V]‖_HS² + (D_β^(4) / 2 + 2) 𝔼‖(V - A)_tl‖_HS²`. -/
theorem su4_prediction_rigidity (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β)
    (x : Site4 L T) (V A : Config4SU4 L T → Matrix (Fin 4) (Fin 4) ℂ)
    (cV : Continuous V) (cA : Continuous A)
    (blind : ∀ h U, A (singleLinkMulSU4 (x, 0) h U) = A U) :
    wilsonExpect4SU4 L T β (fun U => hsNormSq (tracelessPart (V U))) ≤
      wilsonExpect4SU4 L T β (fun U =>
        (su4Loss β / 8) * hsNormSq ((plaquetteHol4SU4 U x 0 1).1 * V U -
          V U * (plaquetteHol4SU4 U x 0 1).1) +
        (su4Loss β / 2 + 2) * hsNormSq (tracelessPart (V U - A U))) := by
  let P := fun U : Config4SU4 L T => plaquetteHol4SU4 U x 0 1
  have cP : Continuous (fun U => (P U).1) := SU4.continuous_val.comp (continuous_plaquetteHol4SU4 x 0 1)
  have pe (h U) : P (singleLinkMulSU4 (x, 0) h U) = h * P U := by
    simp [P, plaquetteHol4SU4, singleLinkMulSU4, stepSite4_ne_self hL hT, mul_assoc]
  have cComm {M : Config4SU4 L T → Matrix (Fin 4) (Fin 4) ℂ} (cM : Continuous M) :
      Continuous (fun U => hsNormSq ((P U).1 * M U - M U * (P U).1)) :=
    continuous_hsNormSq ((cP.matrix_mul cM).sub (cM.matrix_mul cP))
  have bound := su4_average hL hT hβ (x, 0)
    (F := fun U => hsNormSq ((P U).1 * A U - A U * (P U).1))
    (G := fun U => 32 * hsNormSq (tracelessPart (A U)))
    (cComm cA) (fun _ => hsNormSq_nonneg _)
    (fun α U s => by
      simp only [blind, pe, SU4.mul_val]
      have hlin : (su4RotPath α s).1 * (P U).1 * A U - A U * ((su4RotPath α s).1 * (P U).1) =
          (Real.cos s : ℂ) • ((P U).1 * A U - A U * (P U).1) +
          (Real.sin s : ℂ) • ((su4Inv α).1 * (P U).1 * A U - A U * ((su4Inv α).1 * (P U).1)) := by
        simp only [su4RotPath, su4RotPathMat, su4Inv, Matrix.add_mul, Matrix.mul_add,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_sub]
        abel
      rw [hlin]
      exact hsNormSq_rot_quad _ _ s)
    (fun U => by
      simp only [blind, pe, SU4.mul_val]
      exact su4_comm_sum (P U).2.1 (A U))
  have hscale32 : wilsonExpect4SU4 L T β (fun U => 32 * hsNormSq (tracelessPart (A U))) =
      32 * wilsonExpect4SU4 L T β (fun U => hsNormSq (tracelessPart (A U))) := by
    unfold wilsonExpect4SU4
    simp_rw [mul_assoc]
    rw [integral_const_mul]; ring
  rw [hscale32] at bound
  let cost := fun U => (su4Loss β / 8) * hsNormSq ((P U).1 * V U - V U * (P U).1) +
    (su4Loss β / 2 + 2) * hsNormSq (tracelessPart (V U - A U))
  have cCost : Continuous cost :=
    (continuous_const.mul (cComm cV)).add
      (continuous_const.mul (continuous_hsNormSq (continuous_tracelessPart (cV.sub cA))))
  let w := fun U : Config4SU4 L T => wilsonWeight4SU4 β U
  have iw {f : Config4SU4 L T → ℝ} (c : Continuous f) :
      Integrable (fun U => f U * w U) (configHaar4SU4 L T) :=
    (c.mul (continuous_wilsonAction4SU4 β).rexp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have cVtl : Continuous (fun U => hsNormSq (tracelessPart (V U))) :=
    continuous_hsNormSq (continuous_tracelessPart cV)
  have cAtl : Continuous (fun U => hsNormSq (tracelessPart (A U))) :=
    continuous_hsNormSq (continuous_tracelessPart cA)
  have hD0 : 0 ≤ su4Loss β := by unfold su4Loss; positivity
  have ine :
      (∫ U, hsNormSq (tracelessPart (V U)) * w U +
          (su4Loss β / 16) * (hsNormSq ((P U).1 * A U - A U * (P U).1) * w U)
        ∂configHaar4SU4 L T) ≤
      ∫ U, 2 * (hsNormSq (tracelessPart (A U)) * w U) + cost U * w U ∂configHaar4SU4 L T := by
    refine integral_mono ((iw cVtl).add ((iw (cComm cA)).const_mul _))
      (((iw cAtl).const_mul _).add (iw cCost)) fun U => ?_
    have h := mul_le_mul_of_nonneg_right (su4_trade (P U) (V U) (A U) hD0)
      (show 0 ≤ w U from (Real.exp_pos _).le)
    unfold cost
    linarith only [h]
  rw [integral_add (iw cVtl) ((iw (cComm cA)).const_mul _), integral_const_mul,
    integral_add ((iw cAtl).const_mul _) (iw cCost), integral_const_mul] at ine
  have z := mul_le_mul_of_nonneg_left ine (inv_nonneg.mpr (wilsonPartition4SU4_pos L T β).le)
  change wilsonExpect4SU4 L T β _ ≤ wilsonExpect4SU4 L T β cost
  unfold wilsonExpect4SU4 at bound ⊢
  unfold w at z
  linarith only [z, bound]

/-- **Theorem 2 (4D `SU(4)` Weighted Gauge-Invariant Commutator Floor)**:
For any two loops `P, Q` with separate leading links `e, f` and any nonnegative continuous weight
`W` blind to `e, f`:
`240 · 𝔼[W] ≤ (D_β^(4))² · 𝔼[W · (1 - (1/4) Re Tr(P Q P⁻¹ Q⁻¹))]`. -/
theorem su4_weighted_loop_floor (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β)
    (e f : Link4 L T) (P Q : Config4SU4 L T → SU4)
    (cP : Continuous P) (cQ : Continuous Q)
    (pe : ∀ h U, P (singleLinkMulSU4 e h U) = h * P U)
    (qe : ∀ h U, Q (singleLinkMulSU4 e h U) = Q U)
    (qf : ∀ h U, Q (singleLinkMulSU4 f h U) = h * Q U)
    (W : Config4SU4 L T → ℝ) (cW : Continuous W) (hW : ∀ U, 0 ≤ W U)
    (we : ∀ h U, W (singleLinkMulSU4 e h U) = W U)
    (wf : ∀ h U, W (singleLinkMulSU4 f h U) = W U) :
    240 * wilsonExpect4SU4 L T β W ≤
      su4Loss β ^ 2 * wilsonExpect4SU4 L T β (fun U => W U * su4CommObs (P U) (Q U)) := by
  have cPm : Continuous (fun U => (P U).1) := SU4.continuous_val.comp cP
  have cQm : Continuous (fun U => (Q U).1) := SU4.continuous_val.comp cQ
  have h1 := su4_average hL hT hβ f
    (F := fun U => W U * hsNormSq (tracelessPart (Q U).1))
    (G := fun U => 60 * W U)
    (cW.mul (continuous_hsNormSq (continuous_tracelessPart cQm)))
    (fun U => mul_nonneg (hW U) (hsNormSq_nonneg _))
    (fun α U s => by
      simp only [wf, qf, SU4.mul_val]
      have hlin : tracelessPart ((su4RotPath α s).1 * (Q U).1) =
          (Real.cos s : ℂ) • tracelessPart (Q U).1 +
          (Real.sin s : ℂ) • tracelessPart ((su4Inv α).1 * (Q U).1) := by
        simp only [su4RotPath, su4RotPathMat, su4Inv, Matrix.add_mul, Matrix.smul_mul,
          Matrix.one_mul, tracelessPart_add, tracelessPart_smul]
      rw [hlin]
      have hq := mul_le_mul_of_nonneg_left
        (hsNormSq_rot_quad (tracelessPart (Q U).1) (tracelessPart ((su4Inv α).1 * (Q U).1)) s)
        (hW U)
      linarith only [hq])
    (fun U => by
      simp only [wf, qf, SU4.mul_val, su4Inv_val, ← Finset.mul_sum, ← mul_add,
        su4_traceless_sum (Q U).2.1]
      ring)
  have h2 := su4_average hL hT hβ e
    (F := fun U => W U * hsNormSq ((P U).1 * (Q U).1 - (Q U).1 * (P U).1))
    (G := fun U => 32 * (W U * hsNormSq (tracelessPart (Q U).1)))
    (cW.mul (continuous_hsNormSq ((cPm.matrix_mul cQm).sub (cQm.matrix_mul cPm))))
    (fun U => mul_nonneg (hW U) (hsNormSq_nonneg _))
    (fun α U s => by
      simp only [we, pe, qe, SU4.mul_val]
      have hlin : (su4RotPath α s).1 * (P U).1 * (Q U).1 - (Q U).1 * ((su4RotPath α s).1 * (P U).1) =
          (Real.cos s : ℂ) • ((P U).1 * (Q U).1 - (Q U).1 * (P U).1) +
          (Real.sin s : ℂ) • ((su4Inv α).1 * (P U).1 * (Q U).1 - (Q U).1 * ((su4Inv α).1 * (P U).1)) := by
        simp only [su4RotPath_val, su4RotPathMat, su4Inv_val, Matrix.add_mul, Matrix.mul_add,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_sub]
        abel
      rw [hlin]
      have hq := mul_le_mul_of_nonneg_left
        (hsNormSq_rot_quad ((P U).1 * (Q U).1 - (Q U).1 * (P U).1)
          ((su4Inv α).1 * (P U).1 * (Q U).1 - (Q U).1 * ((su4Inv α).1 * (P U).1)) s)
        (hW U)
      linarith only [hq])
    (fun U => by
      simp only [we, pe, qe, SU4.mul_val, su4Inv_val, ← Finset.mul_sum, ← mul_add,
        su4_comm_sum (P U).2.1 (Q U).1]
      ring)
  have hscale (k : ℝ) (G : Config4SU4 L T → ℝ) :
      wilsonExpect4SU4 L T β (fun U => k * G U) = k * wilsonExpect4SU4 L T β G := by
    unfold wilsonExpect4SU4
    simp_rw [mul_assoc]
    rw [integral_const_mul]; ring
  rw [hscale] at h1 h2
  have hobs :
      wilsonExpect4SU4 L T β (fun U => W U * hsNormSq ((P U).1 * (Q U).1 - (Q U).1 * (P U).1)) =
        8 * wilsonExpect4SU4 L T β (fun U => W U * su4CommObs (P U) (Q U)) := by
    rw [← hscale]
    congr 1; funext U
    rw [su4_commutator_eq_hs]; ring
  rw [hobs] at h2
  have hD0 : 0 ≤ su4Loss β := by unfold su4Loss; positivity
  have hchain := mul_le_mul_of_nonneg_left h2 hD0
  nlinarith

/-- Spatial `SU(4)` plaquette commutator observable at site `x`:
two spatial faces `(0, 1)` and `(2, 1)` sharing a side with distinct leading links `(x, 0), (x, 2)`. -/
def su4SpatialComm (x : Site4 L T) (U : Config4SU4 L T) : ℝ :=
  su4CommObs (plaquetteHol4SU4 U x 0 1) (plaquetteHol4SU4 U x 2 1)

/-- **Theorem 3 (4D `SU(4)` Spatial Commutator Floor for Arbitrary Amplitudes)**:
For any continuous observables `F, H` with `H` blind to spatial links `(x, 0)` and `(x, 2)`:
`120 · 𝔼[H²] ≤ (D_β^(4))² · 𝔼[M_s^(4)(x) · F² + 2 (H - F)²]`. -/
theorem su4_spatial_form (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β)
    (x : Site4 L T) (F H : Config4SU4 L T → ℝ) (cF : Continuous F) (cH : Continuous H)
    (he : ∀ h U, H (singleLinkMulSU4 (x, 0) h U) = H U)
    (hf : ∀ h U, H (singleLinkMulSU4 (x, 2) h U) = H U) :
    120 * wilsonExpect4SU4 L T β (fun U => H U ^ 2) ≤
      su4Loss β ^ 2 * wilsonExpect4SU4 L T β (fun U =>
        su4SpatialComm x U * F U ^ 2 + 2 * (H U - F U) ^ 2) := by
  have bound : 240 * wilsonExpect4SU4 L T β (fun U => H U ^ 2) ≤
      su4Loss β ^ 2 * wilsonExpect4SU4 L T β (fun U => H U ^ 2 * su4SpatialComm x U) := by
    refine su4_weighted_loop_floor hL hT hβ (x, 0) (x, 2)
      (fun U => plaquetteHol4SU4 U x 0 1) (fun U => plaquetteHol4SU4 U x 2 1)
      (continuous_plaquetteHol4SU4 x 0 1) (continuous_plaquetteHol4SU4 x 2 1)
      ?_ ?_ ?_ (fun U => H U ^ 2) (cH.pow 2) (fun _ => sq_nonneg _)
      (fun h U => by rw [he]) (fun h U => by rw [hf])
    · intro h U; simp [plaquetteHol4SU4, singleLinkMulSU4, stepSite4_ne_self hL hT, mul_assoc]
    · intro h U; simp [plaquetteHol4SU4, singleLinkMulSU4]
    · intro h U; simp [plaquetteHol4SU4, singleLinkMulSU4, stepSite4_ne_self hL hT, mul_assoc]
  let J := fun U => su4SpatialComm x U * F U ^ 2 + 2 * (H U - F U) ^ 2
  have cM : Continuous (su4SpatialComm x) := by
    unfold su4SpatialComm su4CommObs
    have p := continuous_plaquetteHol4SU4 (L := L) (T := T) x 0 1
    have q := continuous_plaquetteHol4SU4 (L := L) (T := T) x 2 1
    exact continuous_const.sub (SU4.continuous_normTrace.comp (((p.mul q).mul p.inv).mul q.inv))
  have cJ : Continuous J := (cM.mul (cF.pow 2)).add (continuous_const.mul ((cH.sub cF).pow 2))
  have iw {f : Config4SU4 L T → ℝ} (c : Continuous f) :
      Integrable (fun U => f U * wilsonWeight4SU4 β U) (configHaar4SU4 L T) :=
    (c.mul (continuous_wilsonAction4SU4 β).rexp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have comp : wilsonExpect4SU4 L T β (fun U => H U ^ 2 * su4SpatialComm x U) ≤
      2 * wilsonExpect4SU4 L T β J := by
    unfold wilsonExpect4SU4
    rw [mul_left_comm (2 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (wilsonPartition4SU4_pos L T β).le)
    rw [← integral_const_mul]
    refine integral_mono (iw ((cH.pow 2).mul cM)) ((iw cJ).const_mul _) fun U => ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    obtain ⟨hp, hq⟩ := su4CommObs_range (plaquetteHol4SU4 U x 0 1) (plaquetteHol4SU4 U x 2 1)
    change H U ^ 2 * su4SpatialComm x U ≤ 2 * (su4SpatialComm x U * F U ^ 2 + 2 * (H U - F U) ^ 2)
    unfold su4SpatialComm
    have h1 := mul_nonneg hp (sq_nonneg (H U - 2 * F U))
    have h2 := mul_nonneg (show 0 ≤ 2 - su4CommObs (plaquetteHol4SU4 U x 0 1)
      (plaquetteHol4SU4 U x 2 1) by linarith) (sq_nonneg (H U - F U))
    linarith only [h1, h2]
  change _ ≤ su4Loss β ^ 2 * wilsonExpect4SU4 L T β J
  linarith only [bound, mul_le_mul_of_nonneg_left comp (sq_nonneg (su4Loss β))]

end Lattice4DSU4

/-! ### 6. Infinite-Time Transfer-Operator Low-Energy Band Floor (Astra §7) -/

/-- **Theorem 4 (Astra §7 Infinite-Time Transfer-Operator Low-Energy Band Commutator Floor)**:
Whenever a stationary two-slice gauge observable `f` satisfies a local spatial floor
`c · ‖f‖² ≤ D² · (⟨f, M_s f⟩ + 2 · 𝔼[(f(X) - f(Y))²])` with stationary transfer Dirichlet identity
`𝔼[(f(X) - f(Y))²] = 2 ⟨f, (I - T) f⟩`, the commutator expectation and transfer gap obey
`⟨f, M_s f⟩ + 4 ⟨f, (I - T) f⟩ ≥ (c / D²) ‖f‖²`. -/
theorem low_energy_band_commutator_floor
    {c D normSq commExp dirichlet diffSq : ℝ}
    (hD : 0 < D)
    (hstat : diffSq = 2 * dirichlet)
    (hfloor : c * normSq ≤ D ^ 2 * (commExp + 2 * diffSq)) :
    (c / D ^ 2) * normSq ≤ commExp + 4 * dirichlet := by
  have hD2 : 0 < D ^ 2 := sq_pos_of_pos hD
  rw [hstat] at hfloor
  have hdiv : (c * normSq) / D ^ 2 ≤ (D ^ 2 * (commExp + 2 * (2 * dirichlet))) / D ^ 2 :=
    div_le_div_of_nonneg_right hfloor hD2.le
  rw [mul_div_cancel_left₀ _ hD2.ne'] at hdiv
  linarith [show (c / D ^ 2) * normSq = (c * normSq) / D ^ 2 by ring]

/-- **Corollary (Low-Energy Spectral Band Noncommutation Lower Bound)**:
Any excitation in the low-energy transfer band `⟨f, (I - T) f⟩ ≤ ε ‖f‖²` with `ε < c / (4 D²)`
must carry strictly positive local noncommutation:
`⟨f, M_s f⟩ ≥ (c / D² - 4 ε) ‖f‖²`. In particular, no nonzero low-energy mode can be supported on
commuting plaquettes. -/
theorem low_energy_band_noncommutation_lower_bound
    {c D normSq commExp dirichlet diffSq ε : ℝ}
    (hD : 0 < D)
    (hstat : diffSq = 2 * dirichlet)
    (hfloor : c * normSq ≤ D ^ 2 * (commExp + 2 * diffSq))
    (hband : dirichlet ≤ ε * normSq) :
    (c / D ^ 2 - 4 * ε) * normSq ≤ commExp := by
  have h := low_energy_band_commutator_floor hD hstat hfloor
  linarith

/-- Concrete 4D `SU(4)` instantiation of the low-energy band commutator floor (`c = 120`). -/
theorem su4_low_energy_band_floor
    {β normSq commExp dirichlet diffSq : ℝ} (hβ : 0 ≤ β)
    (hstat : diffSq = 2 * dirichlet)
    (hfloor : 120 * normSq ≤ su4Loss β ^ 2 * (commExp + 2 * diffSq)) :
    (120 / su4Loss β ^ 2) * normSq ≤ commExp + 4 * dirichlet :=
  low_energy_band_commutator_floor (by unfold su4Loss; positivity) hstat hfloor

/-- Concrete 4D `SU(2)` instantiation of Astra §7's low-energy band commutator floor (`c = 6`). -/
theorem su2_low_energy_band_floor
    {β normSq commExp dirichlet diffSq : ℝ} (hβ : 0 ≤ β)
    (hstat : diffSq = 2 * dirichlet)
    (hfloor : 6 * normSq ≤ (1 + 3 * (1 + 6 * β) * (2 + 4 * Real.exp 1)) ^ 2 *
      (commExp + 2 * diffSq)) :
    (6 / (1 + 3 * (1 + 6 * β) * (2 + 4 * Real.exp 1)) ^ 2) * normSq ≤
      commExp + 4 * dirichlet :=
  low_energy_band_commutator_floor (by positivity) hstat hfloor

end YMMassGap.QuantumRigidity
