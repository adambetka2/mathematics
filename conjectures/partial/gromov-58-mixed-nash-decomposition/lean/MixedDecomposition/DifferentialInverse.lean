module

public import MixedDecomposition.Realization

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Mixed.Adjoint

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Wave3.Pullbacks Module LinearMap
open scoped ContDiff
variable {n a b d k : ℕ}

open Gromov.Universal

variable {O : Set (Space n)} {p : O} (hO : IsOpen O)
    (X : Fin (a+b) → O → ℝ) (hX : ∀ i, Smooth p (X i)) (U : Fin a → Direction n)

def toPair (s : SymSlot n) := Wave3.Mixed.slotOf s.out.1 s.out.2

def toTerm (t : Term p) : ChartTerm p (SymSlotP n 2) :=
  ⟨t.coeff,t.regular,t.indices,toPair t.component⟩

lemma translate_row (R : List (Term p)) (h : SymSlotP n 2 → O → ℝ) (x : O) :
    evalRow p (R.map toTerm) h x = row p R (fun s => h (toPair s)) x := by
  simp only [evalRow,row,List.map_map]
  rfl

lemma toPair_slot (t : SymSlotP n 2) :
    toPair (Sym2.mk (repT t 0) (repT t 1)) = t := by
  unfold toPair
  apply Eq.trans _ (Wave3.Mixed.repT_slotOf t)
  exact (Wave3.Mixed.symOfTuple_pair_eq_iff _ _ _ _).mpr (out_two _ _)

include hX in
theorem inverse_of_relations {D : RingX n (a+b)}
    (hD : ∀ t, D • valueRow (a+b) t ∈ relations U b k)
    (hx : ∀ x : O, evaluate p X x D ≠ 0) :
    Inverse p (assign a b) (weights a b X) (potentials hO p U X) := by
  obtain ⟨Y,hY,he⟩ := realize hO X hX U hD hx
  choose R hR using rescale_ordinary hO X hX hY
  refine ⟨fun r => (R r).map toTerm,?_⟩
  intro h hh x t
  let g : Input p := fun s => ⟨h (toPair s),hh _⟩
  let V := rescale (model hO X hX) (Y g)
  have hv (r : Vars a (a+b)) : evalRow p ((R r).map toTerm) h = (V r).val := by
    have hr : V r = series hO (R r) g := hR r g
    rw [hr]
    exact funext fun y => (translate_row (R r) h y).trans (series_val hO _ g y).symm
  simp_rw [hv]
  let i := repT t 0
  let j := repT t 1
  let s := Sym2.mk i j
  have ht := read_metric hO X hX U s x (Y g)
  rw [he] at ht
  change h (toPair (Sym2.mk (repT t 0) (repT t 1))) x =
    linear p _ _ _ (fun r => (V r).val) x s.out.1 s.out.2 at ht
  rw [toPair_slot] at ht
  rcases out_two i j with ⟨hi,hj⟩|⟨hi,hj⟩
  · rw [show s.out.1 = i from hi,show s.out.2 = j from hj] at ht
    exact ht.symm
  · rw [show s.out.1 = j from hi,show s.out.2 = i from hj,linear_symm] at ht
    exact ht.symm

end Wave3.Mixed.Adjoint
end
