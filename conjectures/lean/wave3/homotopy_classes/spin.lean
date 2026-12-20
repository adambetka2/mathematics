module
public import wave3.homotopy_classes.statement
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori Real Matrix
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def givens (j k : J) (c s : ℝ) : Mat J :=
  Matrix.of fun r u => if r = j then c*(1 : Mat J) j u - s*(1 : Mat J) k u
    else if r = k then s*(1 : Mat J) j u + c*(1 : Mat J) k u else (1 : Mat J) r u

def rot (j k : J) (θ : ℝ) := givens j k (cos θ) (sin θ)

namespace Spin
/-- Conjugation by the quaternion a + c i + b k, without dividing
by its squared norm. -/
def q (a b c : ℝ) : Mat (Fin 3) :=
  Matrix.of ![![a^2+c^2-b^2,-(2*a*b),2*b*c],
    ![2*a*b,a^2-c^2-b^2,-(2*a*c)],![2*b*c,2*a*c,a^2-c^2+b^2]]

lemma det_q (a b c : ℝ) : (q a b c).det = (a^2+b^2+c^2)^3 := by
  rw [det_fin_three]
  simp [q]
  ring

def block (j k l : J) (A : Mat (Fin 3)) : Mat J :=
  Matrix.of fun r =>
    let f (i : Fin 3) := A i 0 • (1 : Mat J) j + A i 1 • (1 : Mat J) k + A i 2 • (1 : Mat J) l
    if r = j then f 0 else if r = k then f 1 else if r = l then f 2 else (1 : Mat J) r

lemma row (i : J) (x : Space J) : (1 : Mat J) i ⬝ᵥ x = x i :=
  congrFun (one_mulVec x) i

variable {j k l : J}
theorem det_block (hjk : j ≠ k) (hlj : l ≠ j) (hlk : l ≠ k)
    {A : Mat (Fin 3)} (ha : A.det ≠ 0) : (block j k l A).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  let sub (x : Space J) := ![x j,x k,x l]
  have he (x : Space J) : sub ((block j k l A) *ᵥ x) = A *ᵥ sub x := by
    ext i
    have hu (i : Fin 3) : (A i 0 • (1 : Mat J) j + A i 1 • (1 : Mat J) k +
        A i 2 • (1 : Mat J) l) ⬝ᵥ x = (A *ᵥ sub x) i := by
      rw [add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_dotProduct,row,row,row]
      simp only [smul_eq_mul,sub,mulVec,dotProduct,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]
      rfl
    fin_cases i <;> simp only [sub,mulVec,block,Matrix.of_apply,hjk.symm,hlj,hlk,ite_false,ite_true]
      <;> first | exact hu 0 | exact hu 1 | exact hu 2
  intro x y h
  have hh := congrArg sub h
  rw [he,he] at hh
  have hu := mulVec_injective_iff_isUnit.mpr (A.isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr ha)) hh
  ext i
  by_cases hi : i = j
  · subst i; exact congrFun hu 0
  by_cases hk : i = k
  · subst i; exact congrFun hu 1
  by_cases hl : i = l
  · subst i; exact congrFun hu 2
  simpa [block,mulVec,hi,hk,hl,row] using congrFun h i

lemma third (hcard : 3 ≤ Fintype.card J) (j k : J) : ∃ l : J, l ≠ j ∧ l ≠ k := by
  by_contra! h
  have he : (Finset.univ : Finset J) ⊆ {j,k} := by
    intro l _
    by_cases hl : l = j
    · simp [hl]
    · simp [h l hl]
  have hn := Finset.card_le_card he
  rw [Finset.card_univ] at hn
  have := Finset.card_insert_le j ({k} : Finset J)
  simp only [Finset.card_singleton] at this
  omega

end Spin
end Wave3.Classes
