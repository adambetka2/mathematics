module

public import gromov.rigidity.tests

@[expose] public section

/-! Recover a rigid motion from finite Gram tests over a ring of functions. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Rigidity
open Gromov.Jets

open MvPolynomial Gromov.Theory Gromov.Curved.Conormal
namespace Paired
variable {n q : ℕ}

open Matrix
variable {L : Type} [CommRing L] (a : Orders n q) (x y : Theory.Stream n q L)

def col (a : MI n) : Fin q → L := fun r => x r a

lemma match_frame (hx : IsUnit (a.matrix x).det)
    (he : ∀ r j, gram y (a.a r) (a.tag j) = gram x (a.a r) (a.tag j)) :
    ∃ B : Matrix (Fin q) (Fin q) L, Bᵀ * B = 1 ∧
      ∀ j, col y (a.tag j) = B *ᵥ col x (a.tag j) := by
  let M := a.matrix x
  let N := a.matrix y
  let B := N * M⁻¹
  have hb : B * M = N := by rw [show B = N * M⁻¹ from rfl, mul_assoc,nonsing_inv_mul M hx,mul_one]
  have hg : Nᵀ * N = Mᵀ * M := Matrix.ext fun r s => he r (.inl s)
  have hu : IsUnit M := (isUnit_iff_isUnit_det M).mpr hx
  have ht : IsUnit Mᵀ := (isUnit_transpose M).mpr hu
  have ho : Bᵀ * B = 1 := by
    apply ht.mul_right_inj.mp
    apply hu.mul_left_inj.mp
    rw [mul_one,mul_assoc,mul_assoc, hb, ← mul_assoc, ← transpose_mul, hb, hg]
  refine ⟨B,ho,fun j => ?_⟩
  have hf : Nᵀ *ᵥ col y (a.tag j) = Mᵀ *ᵥ col x (a.tag j) := funext fun r => he r j
  rw [← hb,transpose_mul,← mulVec_mulVec] at hf
  have hc := mulVec_injective_of_isUnit ht hf
  rw [← hc,mulVec_mulVec,mul_eq_one_comm.mp ho,one_mulVec]


variable [Algebra ℝ L] (d : Fin n → Derivation ℝ L L)

def Follows := ∀ i r t, d i (x r t) = x r (t + unitMI i)

theorem motion (hx : IsUnit (a.matrix x).det)
    (he : ∀ r j, gram y (a.a r) (a.tag j) = gram x (a.a r) (a.tag j))
    (hX : Follows x d) (hY : Follows y d) :
    ∃ (B : Matrix (Fin q) (Fin q) L) (c : Fin q → L), Bᵀ * B = 1 ∧
      (∀ i r s, d i (B r s) = 0) ∧ (∀ i r, d i (c r) = 0) ∧
      col y 0 = B *ᵥ col x 0 + c := by
  unfold Follows at hX hY
  obtain ⟨B,hB,h⟩ := match_frame a x y hx he
  have shift (i r j) (j' : Entry n q) (hj : a.tag j + unitMI i = a.tag j') :
      ∑ s, d i (B r s) * x s (a.tag j) = 0 := by
    have e := congrArg (d i) (congrFun (h j) r)
    simp only [col,mulVec,dotProduct,map_sum,Derivation.leibniz,smul_eq_mul,hX,hY,
      hj,Finset.sum_add_distrib] at e
    have e' := congrFun (h j') r
    simp only [col,mulVec,dotProduct] at e'
    rw [e',eq_comm,add_eq_left] at e
    exact (Finset.sum_congr rfl fun s _ => mul_comm _ _).trans e
  have hD (i) : B.map (d i) = 0 := by
    apply ((isUnit_iff_isUnit_det _).mpr hx).mul_left_inj.mp
    rw [zero_mul]
    exact Matrix.ext fun r s => shift i r (.inl s) (.inr (.inr (s,i))) rfl
  have h0 (i r s) : d i (B r s) = 0 := congrFun (congrFun (hD i) r) s
  refine ⟨B, col y 0 - B *ᵥ col x 0,hB,h0,fun i r => ?_,by abel⟩
  have e := congrFun (h (.inr (.inl i))) r
  simp only [Orders.tag,col,mulVec,dotProduct] at e
  simp only [Pi.sub_apply,col,mulVec,dotProduct,map_sub,map_sum,Derivation.leibniz,
    smul_eq_mul,h0,hX,hY,zero_add,mul_zero,add_zero,e,sub_self]

end Paired
end Gromov.Rigidity
end
