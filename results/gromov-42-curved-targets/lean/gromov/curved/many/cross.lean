module

public import gromov.curved.many.board

@[expose] public section

/-! Changing an omitted coordinate used by only one triple leaves every other bracket matrix unchanged. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Many

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget loss : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

open Quadratic.Board
variable (C : Board A ξ d) (i : Cut) (u : Fin n → Pol n q)
    (hr : B.P.row = C.P.row) (ha : ∀ j, B.P.axis i ≠ C.P.axis j)
include hr

lemma fixedZ {m : ℕ} (hm : m = 0 ∨ m = 1) (a s : SymSlot n) :
    dx (B.V i u m) (C.Z a s) = 0 := by
  obtain ⟨j,rfl⟩ := C.e.surjective a
  rw [C.entry]
  have hv (r : Fin n ⊕ ν) (hr : r ≠ .inr (B.P.axis i)) :
      dx (B.V i u m) (A.bundle r s) = 0 := by
    rcases hm with rfl|rfl
    · rw [B.at_zero,A.miss _ _ hr,map_zero,zero_mul]
    exact B.at_one i u r s
  rcases j with j|j|k
  · exact hv _ (by simp)
  · exact hv _ (by simp [Ne.symm (show B.P.axis i ≠ C.P.row j by rw [← hr]; exact B.P.omit_row j i)])
  · rw [pick,Pi.single_apply]
    split
    · rw [← C_1,dx_C,Derivation.map_one_eq_zero,map_zero]
    exact dx_zero _

lemma fixedCol {m : ℕ} (hm : m = 0 ∨ m = 1) (k : Bool) (s : SymSlot n) :
    dx (B.V i u m) (C.col k s) = 0 := by
  rw [Board.col,adjugate_apply]
  apply fixed_det
  intro a j
  rw [updateRow_apply]
  split
  · rw [Pi.single_apply]
    split
    · rw [← C_1,dx_C,Derivation.map_one_eq_zero,map_zero]
    exact dx_zero _
  exact fixedZ B C i u hr hm a j

lemma still_out (j k) : dx (B.V i u 1) (C.out j k) = 0 := by
  rw [out,mulVec,dotProduct,← deriv_apply,map_sum]
  simp only [deriv_apply,dx_mul,B.at_one,fixedCol B C i u hr (.inr rfl),zero_mul,mul_zero,
    add_zero,Finset.sum_const_zero]

lemma still_six (a) : dx (B.V i u 1) (C.six a) = 0 := by
  obtain ⟨j,rfl|rfl⟩ := columns a <;> simp only [six,join_fst,join_snd,still_out B C i u hr]

include ha

lemma outside (j k) : dx (B.V i u 0) (C.out j k) = 0 := by
  have he (s) : dx (B.V i u 0) (A.bundle (.inr (C.P.axis j)) s) = 0 := by
    rw [B.at_zero,A.miss _ _ (by simpa using Ne.symm (ha j)),map_zero,zero_mul]
  rw [out,mulVec,dotProduct,← deriv_apply,map_sum]
  simp only [deriv_apply,dx_mul,he,fixedCol B C i u hr (.inl rfl),zero_mul,mul_zero,
    add_zero,Finset.sum_const_zero]

lemma outside_six (a) : dx (B.V i u 0) (C.six a) = 0 := by
  obtain ⟨j,rfl|rfl⟩ := columns a <;> simp only [six,join_fst,join_snd,outside B C i u hr ha]

open Gromov.Curved.Conormal.Pencil (reads atSymbol brackets atSymbol_push)
lemma silent (hu : Integral u) : reads C (p ∘ B.V i u 1) = 0 := by
  funext a b
  have he : Shift (horizontal q) (B.V i u) u := shifts _ hu
  change atSymbol ξ (brackets C a b) _ = 0
  rw [atSymbol_push,brackets,leading (k := 0) he (still_six B C i u hr a)
    (still_six B C i u hr b),outside_six B C i u hr ha,outside_six B C i u hr ha,
    mul_zero,mul_zero,sub_zero,map_zero]

end Gromov.Curved.Conormal.Many
end
