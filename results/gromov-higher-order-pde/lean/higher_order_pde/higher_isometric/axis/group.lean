module

public import higher_order_pde.higher_isometric.axis.expansion

@[expose] public section

/-! Regrouping all six pairings of second derivatives gives the four blocks.
This equality takes place in the original free differential row module. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Descent
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring
open HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.Axis

variable {n q d : ℕ}

set_option maxHeartbeats 2000000 in
theorem high_eq (r : Fin q) (t : SymSlotP n 4) :
    (2 : ℕ) • highTerm r t =
      second r (miOfSlot t) (highSlots n q t) +
      (6 : ℕ) • first r (miOfSlot t) (highSlots n q t) +
      (12 : ℕ) • ((X (r,miOfSlot t) : RingX n q) • highSlots n q t) := by
  have e₀ (a b c d : Fin n) : ![a,b,c,d] (0 : Fin 4) = a := rfl
  have e₁ (a b c d : Fin n) : ![a,b,c,d] (1 : Fin 4) = b := rfl
  have e₂ (a b c d : Fin n) : ![a,b,c,d] (2 : Fin 4) = c := rfl
  have e₃ (a b c d : Fin n) : ![a,b,c,d] (3 : Fin 4) = d := rfl
  simp only [highTerm,gramRow,highSlots,next_next,miOfSlot_four,second,first,
    drop_four,drop_three,e₀,e₁,e₂,e₃]
  have ha (a b c : MI n) : a+b+c = a+(b+c) := add_assoc a b c
  have hc (a b : MI n) : a+b = b+a := add_comm a b
  have hl (a b c : MI n) : a+(b+c) = b+(a+c) := add_left_comm a b c
  simp only [next_swap,ha,hc,hl]
  abel

theorem grouped (n : ℕ) (r : Fin q) :
    pair r (A1 n q) + pair r (A2 n q) + (pair r (A3 n q) + pair r (A4 n q)) =
      (6 : ℕ) • F_Psi2 n q r := by
  have h₁ : ∑ t, metricTerm (n := n) r t =
      pair r (div (metricSlots n q)) + (2 : ℕ) • pair r (metricSlots n q) := by
    rw [pair_div]
    simp only [pair,metric_eq,Finset.sum_add_distrib,Finset.smul_sum]
  have h₂ : (2 : ℕ) • (∑ t, highTerm (n := n) r t) =
      pair r (div (div (highSlots n q))) + (6 : ℕ) • pair r (div (highSlots n q)) +
        (12 : ℕ) • pair r (highSlots n q) := by
    rw [pair_div_div,pair_div]
    simp only [pair,Finset.smul_sum,high_eq,Finset.sum_add_distrib]
  have hh : F_Psi2 n q r = (∑ t, metricTerm (n := n) r t) +
      (MvPolynomial.C (-(1/3 : ℝ)) : RingX n q) • ∑ t, highTerm (n := n) r t := rfl
  rw [A1,A2,A3,A4,pair_nsmul,pair_sub,pair_nsmul,pair_neg,pair_nsmul,pair_neg,
    pair_nsmul,hh,smul_add,sixth,h₁,h₂]
  abel

theorem row_identity (n : ℕ) (r : Fin q) :
    ∑ j : Col n, (X (r,letter j) : RingX n q) • unknown n q j =
      (6 : ℕ) • F_Psi2 n q r := by
  rw [← grouped,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  rfl

end HigherOrderPDE.HigherIsometric.Axis
