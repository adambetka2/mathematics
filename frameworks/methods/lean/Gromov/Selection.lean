module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Nonsingular

@[expose] public section

set_option autoImplicit false
noncomputable section

open Matrix Module

namespace Gromov

variable {K R ι σ : Type*} [Field K] [CommRing R] [Fintype ι] [Fintype σ]
  [DecidableEq σ]

theorem select_rows (A : Matrix ι σ K) (hi : Function.Injective A.mulVec) :
    ∃ r : σ → ι, (A.submatrix r id).det ≠ 0 := by
  classical
  have dim : A.rank = Fintype.card σ := by
    have hh : Function.Injective A.mulVecLin := hi
    rw [← A.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hh, Module.finrank_pi]
  obtain ⟨B,hB,he,hind⟩ := exists_linearIndependent K (Set.range A.row)
  have hf : B.Finite := (Set.finite_range A.row).subset hB
  let _ := hf.fintype
  have card : Fintype.card σ = Fintype.card B := by
    rw [← dim, ← A.finrank_span_range_row, ← he, ← finrank_span_eq_card hind]
    rw [Subtype.range_val]
  let e : σ ≃ B := Fintype.equivOfCardEq card
  choose r hr using fun s : σ => hB (e s).property
  refine ⟨r, ?_⟩
  rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_row_iff]
  have eq : (A.submatrix r id).row = (Subtype.val : B → σ → K) ∘ e :=
    funext hr
  rw [eq]
  exact hind.comp e e.injective

variable [DecidableEq ι]

def picker (R : Type*) [CommRing R] (r : σ → ι) : Matrix σ ι R :=
  (1 : Matrix ι ι R).submatrix r id

omit [Fintype σ] [DecidableEq σ] in
lemma picker_mul (r : σ → ι) (A : Matrix ι σ R) :
    picker R r * A = A.submatrix r id := by
  ext i j
  simp [picker, Matrix.mul_apply, Matrix.one_apply]

theorem annihilator (p : R →+* K) (U : Matrix ι σ R)
    (hi : Function.Injective (U.map p).mulVec) :
    ∃ P : Matrix ι ι R, P * U = 0 ∧
      ∀ v, P.map p *ᵥ v = 0 → ∃ y, U.map p *ᵥ y = v := by
  obtain ⟨r,hr⟩ := select_rows _ hi
  let A := U.submatrix r id
  let B := A.adjugate * picker R r
  let P := A.det • (1 : Matrix ι ι R) - U * B
  have hB : B * U = A.det • (1 : Matrix σ σ R) := by
    rw [show B = A.adjugate * _ from rfl, Matrix.mul_assoc, picker_mul]
    exact Matrix.adjugate_mul A
  refine ⟨P,?_,?_⟩
  · simp [P, Matrix.sub_mul,Matrix.mul_assoc,hB, Matrix.mul_smul,Matrix.smul_mul]
  intro v hv
  have ha : p A.det ≠ 0 := by
    rw [RingHom.map_det]
    exact hr
  have eq : P.map p =
      p A.det • (1 : Matrix ι ι K) - U.map p * B.map p := by
    ext i j
    by_cases e : i = j <;> simp [P, Matrix.mul_apply,e]
  rw [eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    sub_eq_zero] at hv
  refine ⟨(p A.det)⁻¹ • (B.map p *ᵥ v), ?_⟩
  rw [Matrix.mulVec_smul, ← hv,inv_smul_smul₀ ha]

end Gromov
end
