module

public import gromov.curved.degeneration.free_target

@[expose] public section

/-! Maximal sets of independent target coordinates outside a finite list give relations with a single additional variable. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Degeneration

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Coisotropic
variable {n q : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {P Q : Ideal (Pol n q)} {J : Ideal (Symb n q)}

variable (E : Finset (Address n q))

def Eligible (P : Ideal (Pol n q)) (S : Set (Address n q)) : Prop :=
  Background S ∧ (∀ a ∈ S, a ∉ E) ∧ Independent P S

lemma chain_cover {c : Set (Set (Address n q))} (hc : IsChain (· ⊆ ·) c)
    (hn : c.Nonempty) (s : Finset (Address n q)) (h : ∀ a ∈ s, a ∈ ⋃₀ c) :
    ∃ B ∈ c, ∀ a ∈ s, a ∈ B := by
  induction s using Finset.induction_on with
  | empty => obtain ⟨B,hB⟩ := hn; exact ⟨B,hB,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨B,hB,ha⟩ := Set.mem_sUnion.mp (h a (Finset.mem_insert_self _ _))
    obtain ⟨C,hC,hc'⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨D,hD,h1,h2⟩ := hc.directedOn B hB C hC
    refine ⟨D,hD,fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact h1 ha
    exact h2 (hc' _ hi)

theorem maximal (hp : P.IsPrime) : ∃ S, Maximal (Eligible E P) S := by
  have he : Eligible E P ∅ := by
    refine ⟨by intro a h; contradiction,by simp,fun f hf hm => ?_⟩
    have hz : f.vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => hf i hi
    have hh := vars_eq_empty_iff_eq_C.mp hz
    rw [hh] at hm ⊢
    by_cases h : f.coeff 0 = 0
    · rw [h,map_zero]
    exact (hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hm ((isUnit_iff_ne_zero.mpr h).map C))).elim
  suffices hh : ∃ S, ∅ ⊆ S ∧ Maximal (Eligible E P) S by
    obtain ⟨S,_,hS⟩ := hh
    exact ⟨S,hS⟩
  apply zorn_subset_nonempty {S | Eligible E P S} _ _ he
  intro c hc ht hn
  refine ⟨⋃₀ c,?_,fun B hB => Set.subset_sUnion_of_mem hB⟩
  have hv : ∀ B ∈ c, Eligible E P B := fun _ h => hc h
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain ⟨B,hB,hab⟩ := Set.mem_sUnion.mp ha
    exact (hv _ hB).1 _ hab
  · intro a ha
    obtain ⟨B,hB,hab⟩ := Set.mem_sUnion.mp ha
    exact (hv _ hB).2.1 _ hab
  intro f hf hm
  obtain ⟨B,hB,hv'⟩ := chain_cover ht hn f.vars hf
  exact (hv _ hB).2.2 _ hv' hm

lemma extra {S : Set (Address n q)} (hs : Maximal (Eligible E P) S)
    {j : Component q × MI q} (hj : Sum.inr j ∉ retain E S) :
    ¬ Independent P (insert (.inr j) S) := by
  intro hi
  apply hj
  apply Or.inr
  have ht : Eligible E P (insert (.inr j) S) := by
    refine ⟨?_,?_,hi⟩
    · intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl|h
      · exact ⟨j,rfl⟩
      exact hs.1.1 _ h
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl|h
    · exact fun h => hj (Or.inl h)
    exact hs.1.2.1 _ h
  exact hs.2 ht (Set.subset_insert _ _) (Set.mem_insert _ _)

end Gromov.Curved.Conormal.Degeneration
end
