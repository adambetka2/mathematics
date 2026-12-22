module

public import Gromov.TheoryResult.Rules

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Theory
open Gromov.Jets

open MvPolynomial
variable {n k q : ℕ} {S R J K V : Type} [Field K] [AddCommGroup V] [Module K V]

open Matrix
namespace System
variable [CharZero K] [Fintype S] [Fintype J] [Fintype R]
    {A : System n (S ⊕ J) K V} {ξ : Fin n → K}
    {j : J → S ⊕ J} {p : R → ((S ⊕ J) → K) → K}

theorem compare (h : ∀ i, A.Gives ξ 0 (p i)) (hj : A.Free j)
    (hi : ∀ z : S → K, (∀ i, p i (Sum.elim z 0) = 0) → z = 0) (t : S ⊕ J) [DecidableEq (S ⊕ J)] :
    ∃ z : S → K, ∀ i, p i (Sum.elim z 0) = p i (Pi.single t 1) := by
  choose f hf he using h
  let M := pencil f ξ
  have hh : A.Supports ξ M := fun i => ⟨_,hf i,fun _ => rfl⟩
  let c : S → S ⊕ J := Sum.inl
  have hu (z : S → K) (i : R) : (M.submatrix id c *ᵥ z) i = p i (Sum.elim z 0) := by
    rw [← he]
    simp [Fintype.sum_sum_type,mulVec,dotProduct,M,c,pencil]
  have hx : Function.Injective (M.submatrix id c).mulVec := by
    refine (injective_iff_map_eq_zero (M.submatrix id c).mulVecLin).mpr ?_
    intro z hz
    exact hi z (fun i => (hu z i).symm.trans (congrFun hz i))
  obtain ⟨z,hz⟩ := contains hh hj hx (Fintype.card_sum).symm t
  refine ⟨z,fun i => ?_⟩
  rw [← hu,hz,← he i]
  simp [M,pencil,Pi.single_apply,mul_ite]

end System

end Gromov.Theory
end
