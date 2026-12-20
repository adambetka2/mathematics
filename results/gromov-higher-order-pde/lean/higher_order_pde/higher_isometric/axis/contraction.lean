module

public import higher_order_pde.higher_isometric.axis.symbol

@[expose] public section

/-! Multiplicity-weighted divergence on the dual of the unordered slot basis.
Removing an index counts every occurrence, including repeated ones. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Descent
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring
open HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.Axis

variable {n q d : ℕ} {M : Type} [AddCommMonoid M]

lemma mi_sub_right (a b : MI n) : a+b-b = a := by
  ext i
  exact Nat.add_sub_cancel (a i) (b i)

lemma mi_sub_left (a b : MI n) : a+b-a = b := by rw [add_comm,mi_sub_right]

def dropSum (a : MI n) (F : MI n → Fin n → M) : M :=
  ∑ i, a i • F (a - unitMI i) i

theorem reindex (F : MI n → Fin n → SymSlotP n (d+1) → M) :
    ∑ t : SymSlotP n d, ∑ i, times t i • F (miOfSlot t) i (i ::ₛ t) =
      ∑ t : SymSlotP n (d+1), dropSum (miOfSlot t) (fun a i => F a i t) := by
  classical
  unfold dropSum
  rw [Finset.sum_comm,Finset.sum_comm (s := (Finset.univ : Finset (SymSlotP n (d+1))))]
  apply Finset.sum_congr rfl
  intro i _
  let f : SymSlotP n d → SymSlotP n (d+1) := Sym.cons i
  have hh : Function.Injective f := fun _ _ h => (Sym.cons_inj_right _ _ _).mp h
  let g (t : SymSlotP n (d+1)) := miOfSlot t i • F (miOfSlot t - unitMI i) i t
  have he : ∑ t ∈ Finset.univ.image f, g t = ∑ t, g t := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro t _ ht
    have hu : i ∉ t := fun h =>
      ht (Finset.mem_image.mpr ⟨t.erase i h,Finset.mem_univ _,Sym.cons_erase h⟩)
    have hz : miOfSlot t i = 0 := Multiset.count_eq_zero.mpr hu
    simp [g,hz]
  rw [← he,Finset.sum_image hh.injOn]
  apply Finset.sum_congr rfl
  intro t _
  simp [g,f,cons_mi,mi_sub_right,times,unitMI]

lemma pick_unit (i : Fin n) (F : Fin n → M) :
    ∑ j, unitMI i j • F j = F i := by simp [unitMI,ite_smul]

lemma drop_two (i j : Fin n) (F : MI n → Fin n → M) :
    dropSum (unitMI i + unitMI j) F = F (unitMI j) i + F (unitMI i) j := by
  simp only [dropSum,Pi.add_apply,add_nsmul,Finset.sum_add_distrib,pick_unit,
    mi_sub_left,mi_sub_right]

lemma drop_three (i j k : Fin n) (F : MI n → Fin n → M) :
    dropSum (unitMI i + unitMI j + unitMI k) F =
      F (unitMI j + unitMI k) i + F (unitMI i + unitMI k) j + F (unitMI i + unitMI j) k := by
  let a := unitMI i
  let b := unitMI j
  let c := unitMI k
  have e₁ : a+b+c-a = b+c := by rw [add_assoc,mi_sub_left]
  have e₂ : a+b+c-b = a+c := by rw [add_comm a b,add_assoc,mi_sub_left]
  simp only [dropSum,Pi.add_apply,add_nsmul,Finset.sum_add_distrib,pick_unit]
  rw [e₁,e₂,mi_sub_right]

lemma drop_four (i j k l : Fin n) (F : MI n → Fin n → M) :
    dropSum (unitMI i + unitMI j + unitMI k + unitMI l) F =
      F (unitMI j + unitMI k + unitMI l) i + F (unitMI i + unitMI k + unitMI l) j +
      F (unitMI i + unitMI j + unitMI l) k + F (unitMI i + unitMI j + unitMI k) l := by
  let a := unitMI i
  let b := unitMI j
  let c := unitMI k
  let d := unitMI l
  have e₁ : a+b+c+d-a = b+c+d := by rw [add_assoc,add_assoc,mi_sub_left,add_assoc]
  have e₂ : a+b+c+d-b = a+c+d := by rw [add_comm a b,add_assoc,add_assoc,mi_sub_left,add_assoc]
  have e₃ : a+b+c+d-c = a+b+d := by rw [add_comm (a+b) c,add_assoc,mi_sub_left]
  simp only [dropSum,Pi.add_apply,add_nsmul,Finset.sum_add_distrib,pick_unit]
  rw [e₁,e₂,e₃,mi_sub_right]

end HigherOrderPDE.HigherIsometric.Axis
