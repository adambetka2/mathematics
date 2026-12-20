module

public import gromov.curved.degeneration.remote

@[expose] public section

/-! Keeping any target letters algebraically independent at the larger prime and finitely many others gives bounded order at the smaller prime. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Degeneration

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Coisotropic
variable {n q : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {P Q : Ideal (Pol n q)} {J : Ideal (Symb n q)}

variable (E : Finset (Address n q))

variable (S : Set (Address n q))
open Classical

def Independent (P : Ideal (Pol n q)) (S : Set (Address n q)) :=
  ∀ f : Pol n q, (∀ a ∈ f.vars, a ∈ S) → f ∈ P → f = 0

def trim : Address n q → Pol n q
  | .inl t => X (.inl t)
  | .inr j => if Sum.inr j ∈ S then X (.inr j) else 0

def truncate : Pol n q →+* Pol n q := eval₂Hom C (trim S)

lemma trim_diff (f : Pol n q) (t : Universal.Index n q) :
    Ambient.diff t (truncate S f) = truncate S (Ambient.diff t f) := by
  unfold Ambient.diff
  induction f using MvPolynomial.induction_on with
  | C a => simp [truncate]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | mul_X a i ha =>
    rw [map_mul,pderiv_mul,ha,pderiv_mul,map_add,map_mul,map_mul]
    suffices pderiv (.inl t) (truncate S (X i : Pol n q)) =
        truncate S (pderiv (.inl t) (X i : Pol n q)) by rw [this]
    cases i with
    | inl i => simp [truncate,trim,pderiv_X,Pi.single_apply,apply_ite]
    | inr j => by_cases h : Sum.inr j ∈ S <;> simp [truncate,trim,pderiv_X,h]

lemma trim_bound (hb : Bounded P) : Bounded (P.comap (truncate S)) := by
  obtain ⟨b,hb⟩ := hb
  refine ⟨b,fun t ht f hf => ?_⟩
  rw [Ideal.mem_comap,← trim_diff]
  exact hb t ht _ hf

lemma trim_partial (f : Pol n q) (j : Component q × MI q) :
    pderiv (.inr j) (truncate S f) =
      if Sum.inr j ∈ S then truncate S (pderiv (.inr j) f) else 0 := by
  by_cases hj : Sum.inr j ∈ S
  · rw [ite_eq_left hj]
    induction f using MvPolynomial.induction_on with
    | C a => simp [truncate]
    | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
    | mul_X a i ha =>
      rw [map_mul,pderiv_mul,ha,pderiv_mul,map_add,map_mul,map_mul]
      suffices pderiv (.inr j) (truncate S (X i : Pol n q)) =
          truncate S (pderiv (.inr j) (X i : Pol n q)) by rw [this]
      cases i with
      | inl t => simp [truncate,trim,pderiv_X]
      | inr k =>
        by_cases hk : Sum.inr k ∈ S
        · simp [truncate,trim,pderiv_X,hk,Pi.single_apply,apply_ite]
        have hn : k ≠ j := by rintro rfl; contradiction
        simp [truncate,trim,pderiv_X,hk,hn]
  rw [ite_eq_right hj]
  induction f using MvPolynomial.induction_on with
  | C a => simp [truncate]
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | mul_X a i ha =>
    rw [map_mul,pderiv_mul,ha]
    cases i with
    | inl t => simp [truncate,trim,pderiv_X]
    | inr k =>
      by_cases hk : Sum.inr k ∈ S
      · have hn : k ≠ j := by rintro rfl; contradiction
        simp [truncate,trim,pderiv_X,hk,hn]
      simp [truncate,trim,hk]

def retain (E : Finset (Address n q)) (S : Set (Address n q)) := (E : Set _) ∪ S

theorem over_independent (hP : P.IsPrime) (hQ : Q.IsPrime) (hb : Bounded P)
    (hl : Q ≤ P) (hs : Independent P S) : Bounded (Q.comap (truncate (retain E S))) := by
  by_contra hn
  let T := retain E S
  have hh := distant (hP.comap (truncate T)) (hQ.comap (truncate T))
    (trim_bound T hb) (Ideal.comap_mono hl) hn
  obtain ⟨f,hf,he,hv⟩ := hh E
  apply he
  rw [Ideal.mem_comap,hs _ _ hf]
  · exact Q.zero_mem
  intro a ha
  have hu := used ha
  rcases a with t|j
  · have hn : Sum.inl t ∉ f.vars := by
      intro hx
      obtain ⟨_,j,hj⟩ := hv _ hx
      contradiction
    change Ambient.diff t (truncate T f) ≠ 0 at hu
    exact (hu (by rw [trim_diff,Ambient.diff,pderiv_eq_zero_of_notMem_vars hn,map_zero])).elim
  rw [trim_partial] at hu
  split at hu
  · rename_i h
    have hj : Sum.inr j ∈ f.vars := by
      by_contra hh
      exact hu (by rw [pderiv_eq_zero_of_notMem_vars hh,map_zero])
    exact h.resolve_left (hv _ hj).1
  exact (hu rfl).elim

end Gromov.Curved.Conormal.Degeneration
end
