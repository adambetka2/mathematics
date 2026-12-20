module

public import gromov.curved.graded_poisson

@[expose] public section

/-! The value rows and first derivative rows of the filtered system have the advertised symbols. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

namespace Graded


def Match (w : Row n q) (u : Vec n q) := ∀ s a, w (s,a) = (u s).coeff (idx a)

def Degree (u : Vec n q) (d : ℕ) := ∀ s a, deg a ≠ d → (u s).coeff (idx a) = 0

def liftVec (v : SymSlot n → Pol n q) : Vec n q := fun s => C (v s)

lemma lift_match (v : SymSlot n → Pol n q) :
    Match (Fintype.linearCombination (Pol n q) (valueRow q) v) (liftVec v) := by
  intro s a
  rw [Fintype.linearCombination_apply,sum_apply]
  simp only [smul_apply,smul_eq_mul,valueRow,Finsupp.single_apply,Prod.mk.injEq,liftVec,coeff_C]
  have hh : idx a = 0 ↔ a = 0 := by rw [← idx_zero,idx_inj.eq_iff]
  simp [hh,ite_and,mul_ite]

lemma lift_deg (v : SymSlot n → Pol n q) : Degree (liftVec v) 0 := by
  intro s a ha
  have hh : idx a ≠ 0 := by
    rw [← idx_zero,Ne,idx_inj.eq_iff]
    intro h
    simp [h,deg] at ha
  simp [liftVec,coeff_C,hh]

def linear (v : Fin n → SymSlot n → Pol n q) : Vec n q :=
  fun s => ∑ i, X i * C (v i s)

def directs (v : Fin n → SymSlot n → Pol n q) : Row n q :=
  ∑ i, Fintype.linearCombination (Pol n q) (fun s => next q i (valueRow q s)) (v i)

lemma variable_coeff (i : Fin n) (r : Pol n q) (a : MI n) :
    (X i * C r).coeff (idx a) = if a = unitMI i then r else 0 := by
  rw [mul_comm,coeff_C_mul,coeff_X,← idx_unit]
  simp only [idx_inj.eq_iff,mul_ite,mul_one,mul_zero]

lemma linear_deg (v : Fin n → SymSlot n → Pol n q) : Degree (linear v) 1 := by
  intro s a ha
  rw [linear,coeff_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [variable_coeff,ite_eq_right]
    intro h
    simp [h,deg,unitMI] at ha

lemma linear_match (v : Fin n → SymSlot n → Pol n q) : Match (directs v) (linear v) := by
  intro s a
  rw [directs,sum_apply,linear,coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [variable_coeff,Fintype.linearCombination_apply,sum_apply]
  simp only [smul_apply,smul_eq_mul,valueRow,next_single,Derivation.map_one_eq_zero,
    Finsupp.single_zero,zero_add,Universal.inc,Finsupp.single_apply,Prod.mk.injEq]
  simp [ite_and,mul_ite]

lemma add_match {w z : Row n q} {u v : Vec n q} (h : Match w u) (g : Match z v) :
    Match (w+z) (u+v) := by
  intro s a
  simp [h s a,g s a]

lemma first_of {u v : Vec n q} {w : Row n q} (d : ℕ) (hw : w ∈ equations row)
    (hu : Degree u d) (hv : ∀ s a, d ≤ deg a → (v s).coeff (idx a) = 0)
    (he : Match w (u+v)) : u ∈ leading n q := by
  apply First.lead
  intro k
  by_cases hk : k = d
  · subst k
    refine ⟨w,hw,fun s a ha => ?_⟩
    rw [he]
    simp only [Pi.add_apply,AddMonoidAlgebra.coeff_add,add_apply,hv s a ha,add_zero]
    split
    · rfl
    · exact hu _ _ (by assumption)
  refine ⟨0,Submodule.zero_mem _,fun s a _ => ?_⟩
  split
  · exact (hu s a (by omega)).symm
  rfl

end Graded

end Ambient

end Gromov.Curved.Conormal
end
