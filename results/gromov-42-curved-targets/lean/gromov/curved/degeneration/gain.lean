module

public import gromov.curved.degeneration.regular

@[expose] public section

/-! At the generic point the new relation can be varied over all earlier coordinates. At the special point its differential is nonzero. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Degeneration

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Coisotropic
variable {n q : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {P Q : Ideal (Pol n q)} {J : Ideal (Symb n q)}

variable (E : Finset (Address n q))

def NewRelation (p : Pol n q →+* K) (P : Ideal (Pol n q)) (f : Pol n q)
    (j : Component q × MI q) (δ : Derivation ℚ K K) :=
  f ∈ P ∧ pderiv (.inr j) f ∉ P ∧ (∀ a ∈ f.vars, a ∉ E ∧ ∃ k, a = Sum.inr k) ∧
    Holds (E : Set _) p δ ∧ δ (p f) ≠ 0

theorem gain (hP : P.IsPrime) (hb : Bounded P) (hl : RingHom.ker p ≤ P)
    (hu : ¬Bounded (RingHom.ker p)) : ∃ f j δ, NewRelation E p P f j δ := by
  obtain ⟨S,hs⟩ := maximal E hP
  obtain ⟨δ,hd,j,hj,hv⟩ := free_target E S hs.1.2.2 hs.1.1 hP hb hl hu
  obtain ⟨f,hf,ha,hk⟩ := regular hs.1.2.2 (extra E hs hj)
  have he : Holds S p δ := fun g hg => hd _ fun a h => Or.inr (hg a h)
  refine ⟨f,j,δ,hf,hk,?_,fun g hg => hd _ fun a h => Or.inl (hg a h),?_⟩
  · intro a h
    rcases Set.mem_insert_iff.mp (ha _ h) with rfl|hs'
    · exact ⟨fun h => hj (Or.inl h),j,rfl⟩
    exact ⟨hs.1.2.1 _ hs',hs.1.1 _ hs'⟩
  rw [one_rate he (fun h => hj (Or.inr h)) ha]
  exact mul_ne_zero (fun h => hk (hl h)) hv

lemma NewRelation.fresh {f : Pol n q} {j : Component q × MI q}
    {δ : Derivation ℚ K K} (h : NewRelation E p P f j δ) :
    Sum.inr j ∈ f.vars := by
  by_contra hn
  exact h.2.1 (by rw [pderiv_eq_zero_of_notMem_vars hn]; exact P.zero_mem)

end Gromov.Curved.Conormal.Degeneration
end
