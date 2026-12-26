module

public import MixedDecomposition.QuadraticForms

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Mixed.Adjoint

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Wave3.Pullbacks Module LinearMap
open scoped ContDiff
variable {n a b d k : ℕ}

variable (l : Fin n) (J : Finset (Fin a))

abbrev part (U : Fin a → Direction n) (S : Finset (Fin a)) : ↥S ⊕ ↥J → Stress n :=
  Sum.elim (fun i => quad (U i.val)) (fun j => link l (U j.val))

lemma start (hn : J.card < n) :
    ∃ U : Fin a → Direction n, LinearIndependent ℝ (part l J U J) := by
  let T := (Finset.univ : Finset (Fin n)).erase l
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := ↥J) (β := ↥T) (by simp [T]; omega)
  let j (r : J) := (e r).val
  have hj : Function.Injective j := fun r s h => e.injective (Subtype.ext h)
  have hn' (r : J) : j r ≠ l := (Finset.mem_erase.mp (e r).property).1
  let U : Fin a → Direction n := Function.extend (Subtype.val : ↥J → Fin a)
    (fun r => (Pi.single (j r) 1 : Direction n)) 0
  have hu (r : J) : U r.val = Pi.single (j r) (1 : ℝ) :=
    Subtype.val_injective.extend_apply _ _ r
  let f : ↥J ⊕ ↥J → SymSlot n :=
    Sum.elim (fun r => Sym2.mk (j r) (j r)) (fun r => Sym2.mk l (j r))
  have hi : Function.Injective f := by
    rintro (r|r) (s|s) h <;> simp only [f,Sum.elim_inl,Sum.elim_inr,Sym2.eq_iff] at h
    · exact congrArg Sum.inl (hj (h.elim And.left And.left))
    · exact (hn' r (h.elim And.left And.right)).elim
    · exact (hn' s (h.elim And.left And.left).symm).elim
    · rcases h with h | h
      · exact congrArg Sum.inr (hj h.2)
      · exact (hn' r h.2).elim
  have he : part l J U J = (fun t : SymSlot n => (Pi.single t 1 : Stress n)) ∘ f := by
    funext r
    cases r with
    | inl r => simp [part,hu,quad_single,f]
    | inr r => simp [part,hu,link_single (hn' r),f]
  exact ⟨U,he.symm ▸ (Pi.linearIndependent_single_one _ ℝ).comp f hi⟩

lemma enlarge (hn : J.card < n) (ha : a+J.card ≤ slots n)
    (S : Finset (Fin a)) (hS : J ⊆ S) :
    ∃ U : Fin a → Direction n, LinearIndependent ℝ (part l J U S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S ⊆ J
    · rw [Finset.Subset.antisymm h hS]
      exact start l J hn
    obtain ⟨i,hi,hij⟩ := Finset.not_subset.mp h
    let T := S.erase i
    have ht : J ⊆ T := fun j hj => Finset.mem_erase.mpr
      ⟨fun eq => hij (eq ▸ hj),hS hj⟩
    obtain ⟨U,hU⟩ := ih T (Finset.erase_ssubset hi) ht
    let B := Submodule.span ℝ (Set.range (part l J U T))
    have hb : finrank ℝ B = T.card + J.card := by
      rw [show B = _ from rfl,finrank_span_eq_card hU,Fintype.card_sum,Fintype.card_coe,
        Fintype.card_coe]
    have hcard : S.card ≤ a := by simpa using S.card_le_univ
    have hlt : T.card < S.card := Finset.card_lt_card (Finset.erase_ssubset hi)
    obtain ⟨u,hu⟩ := escape B (by omega)
    let V := Function.update U i u
    let C := Submodule.span ℝ (Set.range (part l J V S))
    have he (r : T) : V r.val = U r.val := Function.update_of_ne
      ((Finset.mem_erase.mp r.property).1) _ _
    have hbc : B < C := by
      apply lt_of_le_not_ge
      · apply Submodule.span_le.mpr
        rintro _ ⟨(r|r),rfl⟩
        · apply Submodule.subset_span
          exact ⟨.inl ⟨r.val,(Finset.mem_erase.mp r.property).2⟩,congrArg quad (he r)⟩
        · apply Submodule.subset_span
          exact ⟨.inr r,congrArg (link l) (he ⟨r.val,ht r.property⟩)⟩
      · intro hc
        apply hu
        apply hc
        apply Submodule.subset_span
        exact ⟨.inl ⟨i,hi⟩,congrArg quad (Function.update_self _ _ _)⟩
    have hdim := Submodule.finrank_lt_finrank_of_lt hbc
    have htcard : T.card = S.card - 1 := Finset.card_erase_of_mem hi
    refine ⟨V,linearIndependent_iff_card_eq_finrank_span.mpr ?_⟩
    apply le_antisymm _ (finrank_range_le_card _)
    change Fintype.card (↥S ⊕ ↥J) ≤ finrank ℝ C
    rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
    omega

lemma one_family (hn : J.card < n) (ha : a+J.card ≤ slots n) :
    ∃ U : Fin a → Direction n, LinearIndependent ℝ (family l U J) := by
  obtain ⟨U,hU⟩ := enlarge l J hn ha Finset.univ (Finset.subset_univ _)
  let f : Fin a ⊕ ↥J → (↥(Finset.univ : Finset (Fin a))) ⊕ ↥J :=
    Sum.map (fun i => ⟨i,Finset.mem_univ _⟩) (fun j => j)
  have hi : Function.Injective f := by
    rintro (r|r) (s|s) h <;> simp [f] at h ⊢ <;> exact h
  have he : family l U J = part l J U Finset.univ ∘ f := by
    funext r
    cases r <;> rfl
  exact ⟨U,he.symm ▸ hU.comp f hi⟩

end Wave3.Mixed.Adjoint
end
