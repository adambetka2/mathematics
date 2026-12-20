module

public import higher_order_pde.higher_isometric.axis.omission
public import higher_order_pde.higher_isometric.axis.minor

@[expose] public section

/-! Two differential constraints complete the frozen map rows.
The cubic block is contracted twice, the quartic block once. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Descent
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring
open HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.Axis

variable {n q d : ℕ} {L : Type} [Field L] [Algebra ℝ L] [CharZero L]

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

def times (t : SymSlotP n d) (i : Fin n) : ℕ := miOfSlot t i + 1

def c3 (t : SymSlotP n 1) (i j : Fin n) : Col n :=
  .inr (.inl (j ::ₛ i ::ₛ t))

def c4 (t : SymSlotP n 3) (i : Fin n) : Col n :=
  .inr (.inr (i ::ₛ t))

def twice (t : SymSlotP n 1) (i j : Fin n) := times t i * times (i ::ₛ t) j

def cubic (ξ : Fin n → A) (t : SymSlotP n 1) : Col n → A :=
  ∑ i, ∑ j, Pi.single (c3 t i j) ((twice t i j : A) * (ξ i * ξ j))

def quartic (ξ : Fin n → A) (t : SymSlotP n 3) : Col n → A :=
  ∑ i, Pi.single (c4 t i) ((times t i : A) * ξ i)

def stack {R : Type} (Z : Matrix R (Col n) A) (ξ : Fin n → A) :
    Matrix (R ⊕ Eqn n) (Col n) A :=
  Matrix.of (Sum.elim Z.row (Sum.elim (cubic ξ) (quartic ξ)))

theorem cubic_action (ξ : Fin n → A) (t : SymSlotP n 1) (w : Col n → M) :
    ∑ k, cubic ξ t k • w k =
      ∑ i, ∑ j, ((twice t i j : A) * (ξ i * ξ j)) • w (c3 t i j) := by
  simp only [cubic,Finset.sum_apply,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [Pi.single_apply,ite_smul]

theorem quartic_action (ξ : Fin n → A) (t : SymSlotP n 3) (w : Col n → M) :
    ∑ k, quartic ξ t k • w k = ∑ i, ((times t i : A) * ξ i) • w (c4 t i) := by
  simp only [quartic,Finset.sum_apply,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.single_apply,ite_smul]

def axis (L : Type) [Field L] (a : Fin n) : Fin n → L := Pi.single a 1

lemma times_pos (t : SymSlotP n d) (i : Fin n) : 0 < times t i := Nat.succ_pos _

omit [Algebra ℝ L] in
lemma stack_axis {R : Type} {Z : Matrix R (Col n) L} {a : Fin n}
    (hi : ∀ v, (∀ j, j ∉ keep a → v j = 0) → Z.mulVec v = 0 → v = 0) :
    ∀ v, (stack Z (axis L a)).mulVec v = 0 → v = 0 := by
  intro v hv
  refine hi v (fun j hj => ?_) (funext fun r => congrFun hv (.inl r))
  obtain ⟨(t|t),rfl⟩ := (lost_iff a j).mp hj
  · have e : ∑ k, cubic (axis L a) t k • v k = (0 : L) := congrFun hv (.inr (.inl t))
    rw [cubic_action] at e
    have hn : (twice t a a : L) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_pos (times_pos _ _) (times_pos _ _)).ne'
    simpa [axis,Pi.single_apply,ite_mul,mul_ite,hn,removeAt,c3] using e
  · have e : ∑ k, quartic (axis L a) t k • v k = (0 : L) := congrFun hv (.inr (.inr t))
    rw [quartic_action] at e
    have hn : (times t a : L) ≠ 0 := Nat.cast_ne_zero.mpr (times_pos _ _).ne'
    simpa [axis,Pi.single_apply,ite_mul,mul_ite,hn,removeAt,c4] using e

lemma map_stack {A' R : Type} [CommRing A'] (p : A →+* A') (Z : Matrix R (Col n) A)
    (ξ : Fin n → A) :
    (stack Z ξ).map p = stack (Z.map p) (p ∘ ξ) := by
  ext i j
  rcases i with r|(t|t) <;>
    simp [stack,cubic,quartic,Pi.single_apply,Finset.sum_apply,apply_ite p]

end HigherOrderPDE.HigherIsometric.Axis
