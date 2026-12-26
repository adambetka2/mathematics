module

public import JetDimension.HigherJets

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}

variable {T : Type}

structure Pattern (R : T → Splits n) (m : ℕ) where
  power : T → MI n
  unique : Function.Injective power
  degree : T → ℕ
  bound : ∀ t, degree t ≤ m
  exists_pair : ∀ t, R t ≠ []
  combine : ∀ t, ∀ s ∈ R t, s.1+s.2 = power t
  degrees : ∀ t, ∀ s ∈ R t, deg s.1 = degree t ∧ deg s.2 = degree t

lemma deg_indices (u : Fin d → Fin n) : deg (indices u) = d := by
  simp only [deg,indices,List.count_ofFn]
  have he (i : Fin n) :
      (Finset.univ.filter fun j => u j = i).card = ∑ j : Fin d, if u j = i then 1 else 0 := by
    rw [Finset.sum_boole,Nat.cast_id]
  simp only [he]
  rw [Finset.sum_comm]
  simp

lemma indices_tuple (t : SymSlotP n d) :
    indices (repT t) = fun i => slotFinsupp t i := by
  have ht : t.val = Multiset.ofList (List.ofFn (repT t)) :=
    (congrArg Subtype.val (symOfTuple_repT t)).symm
  funext i
  rw [slotFinsupp_apply,ht,Multiset.coe_count]
  rfl

lemma tuple_inj {s t : SymSlotP n d} (he : indices (repT s) = indices (repT t)) : s = t := by
  apply slotFinsupp_injective
  rw [indices_tuple,indices_tuple] at he
  exact DFunLike.ext _ _ (fun i => congrFun he i)

lemma sum_indices (t : SymSlotP n (d+d)) (σ : Equiv.Perm (Fin (d+d))) :
    indices (fun i : Fin d => repT t (σ (Fin.castAdd d i))) +
    indices (fun i : Fin d => repT t (σ (Fin.natAdd d i))) =
      indices (repT t) := by
  funext i
  have he := (σ.ofFn_comp_perm (repT t)).count_eq i
  rw [List.ofFn_add,List.count_append] at he
  exact he

def allPattern (n m : ℕ) : Pattern (components (n := n) (m := m)) m where
  power t := indices (repT t.2)
  unique := by
    rintro ⟨i,s⟩ ⟨j,t⟩ he
    have hh := congrArg deg he
    simp only [deg_indices] at hh
    have h : i = j := Fin.ext (by omega)
    subst j
    exact congrArg (Sigma.mk i) (tuple_inj he)
  degree t := t.1.val+1
  bound t := t.1.isLt
  exists_pair t := by simp [components,symmetrize]
  combine t s hs := by
    obtain ⟨σ,_,rfl⟩ := List.mem_map.mp hs
    exact sum_indices t.2 σ
  degrees t s hs := by
    obtain ⟨σ,_,rfl⟩ := List.mem_map.mp hs
    exact ⟨deg_indices _,deg_indices _⟩

lemma cardinal (n m : ℕ) : Fintype.card (Labels n m) = count n m := by
  unfold Labels
  rw [Fintype.card_sigma,count]
  simp only [symSlotP_card,two_mul]

end Wave3.JetDimension.Graded
end
