module

public import higher_order_pde.higher_isometric.axis.divergence

@[expose] public section

/-! Expansion of a differentiated map letter against a value row.
Two derivatives commute on the value rows, including repeated derivatives. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Descent
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring
open HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.Axis

variable {n q d : ℕ}

lemma slot_scale (t : Slot2 n) (u : RingX n q) :
    Finsupp.single (t,(0 : MI n)) u = u • valueRowT q t := by
  simp [valueRowT,Finsupp.smul_single]

lemma next_letter (i : Fin n) (r : Fin q) (a : MI n) (w : W n q) :
    nextT q i ((X (r,a) : RingX n q) • w) =
      (X (r,a+unitMI i) : RingX n q) • w + (X (r,a) : RingX n q) • nextT q i w := by
  rw [nextT_product,rationalTotal,Derivation.restrictScalars_apply,total_X]

lemma next_slot (t : Slot2 n) (i : Fin n) (r : Fin q) (a : MI n) :
    nextT q i (Finsupp.single (t,0) (X (r,a))) =
      (X (r,a+unitMI i) : RingX n q) • valueRowT q t +
      (X (r,a) : RingX n q) • nextT q i (valueRowT q t) := by
  rw [slot_scale,next_letter]

lemma next_next (t : Slot2 n) (i j : Fin n) (r : Fin q) (a : MI n) :
    nextT q i (nextT q j (Finsupp.single (t,0) (X (r,a)))) =
      (X (r,a+unitMI j+unitMI i) : RingX n q) • valueRowT q t +
      (X (r,a+unitMI j) : RingX n q) • nextT q i (valueRowT q t) +
      ((X (r,a+unitMI i) : RingX n q) • nextT q j (valueRowT q t) +
      (X (r,a) : RingX n q) • nextT q i (nextT q j (valueRowT q t))) := by
  rw [next_slot,map_add,next_letter,next_letter]

lemma next_swap (q : ℕ) (t : Slot2 n) (i j : Fin n) :
    nextT q i (nextT q j (valueRowT q t)) = nextT q j (nextT q i (valueRowT q t)) := by
  simp [valueRowT,nextT_single,incT,add_comm]

def metricTerm (r : Fin q) (t : SymSlotP n 2) : W n q :=
  nextT q (repT t 1) (Finsupp.single (.inl t,0) (U r (repT t 0))) +
  nextT q (repT t 0) (Finsupp.single (.inl t,0) (U r (repT t 1)))

theorem metric_eq (r : Fin q) (t : SymSlotP n 2) :
    metricTerm r t = first r (miOfSlot t) (metricSlots n q t) +
      (2 : ℕ) • ((X (r,miOfSlot t) : RingX n q) • metricSlots n q t) := by
  simp only [metricTerm,metricSlots,U,next_slot,miOfSlot_two,first,drop_two]
  rw [add_comm (unitMI (repT t 1))]
  abel

def highTerm (r : Fin q) (t : SymSlotP n 4) : W n q :=
  let I := repT t
  gramRow t r I + gramRow t r ![I 0, I 2, I 1, I 3] +
    gramRow t r ![I 0, I 3, I 1, I 2]

lemma sixth (w : W n q) :
    (6 : ℕ) • ((MvPolynomial.C (-(1 / 3 : ℝ)) : RingX n q) • w) = - ((2 : ℕ) • w) := by
  rw [← Nat.cast_smul_eq_nsmul (RingX n q),← Nat.cast_smul_eq_nsmul (RingX n q) 2,
    smul_smul,← neg_smul]
  congr 1
  have e : (6 : ℝ) * -(1/3) = -2 := by norm_num
  have he := congrArg (MvPolynomial.C : ℝ →+* RingX n q) e
  simpa only [map_mul,map_neg,map_ofNat,Nat.cast_ofNat] using he

end HigherOrderPDE.HigherIsometric.Axis
