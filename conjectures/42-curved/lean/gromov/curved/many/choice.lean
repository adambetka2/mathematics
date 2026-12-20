module

public import gromov.curved.many.loss

@[expose] public section

/-! Pick two labels carrying at most one element of a basis for the restrictions. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Many

open LinearMap Module
variable {K E W ι : Type} [Field K] [AddCommGroup E] [AddCommGroup W]
    [Module K E] [Module K W] [Module.Finite K W] [Fintype ι]

lemma two_labels {β : Type} [Fintype β] (r : β → ι) (h : Fintype.card β < Fintype.card ι)
    (ht : 2 ≤ Fintype.card ι) :
    ∃ i j : ι, i ≠ j ∧ (∀ b, r b ≠ i) ∧ ∀ a b, r a = j → r b = j → a = b := by
  classical
  have hn : ¬ Function.Surjective r := fun hs => h.not_ge (Fintype.card_le_of_surjective r hs)
  rw [Function.Surjective] at hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  let l : β → {x : ι // x ≠ i} := fun a => ⟨r a,hi a⟩
  have hc : Fintype.card {x : ι // x ≠ i} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl (fun x => x = i),Fintype.card_subtype_eq]
  by_cases hs : Function.Surjective l
  · have hh := Fintype.card_le_of_surjective _ hs
    have hu := ((Fintype.bijective_iff_surjective_and_card l).mpr ⟨hs,by omega⟩).1
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card {x : ι // x ≠ i} by omega)
    exact ⟨i,j.val,Ne.symm j.property,hi,fun a b ha hb => hu (Subtype.ext (ha.trans hb.symm))⟩
  rw [Function.Surjective] at hs
  push Not at hs
  obtain ⟨j,hj⟩ := hs
  exact ⟨i,j.val,Ne.symm j.property,hi,fun a _ ha _ => (hj a (Subtype.ext ha)).elim⟩

theorem choose_pair (S : ι → Submodule K E) (O : E →ₗ[K] W)
    (h : finrank K (range O) < Fintype.card ι) (ht : 2 ≤ Fintype.card ι) :
    ∃ i j : ι, i ≠ j ∧ ∀ T : Submodule K E, (∀ k, k ≠ i → k ≠ j → S k ≤ T) →
      ∃ w : W, (S i ⊔ S j).map O ≤ T.map O ⊔ Submodule.span K {w} := by
  classical
  let V : Set W := {x | ∃ k, x ∈ (S k).map O}
  obtain ⟨B,hB,he,hind⟩ := exists_linearIndependent K V
  have hf := hind.finite
  let _ := Fintype.ofFinite B
  have hl : Submodule.span K B ≤ range O := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨k,y,_,hy⟩ := hB hx
    exact ⟨y,hy⟩
  have hc := (Submodule.finrank_mono hl).trans_lt h
  rw [← Subtype.range_val (s := B),finrank_span_eq_card hind] at hc
  choose r hr using fun b : B => show ∃ k, b.val ∈ (S k).map O from hB b.property
  obtain ⟨i,j,hij,hi,hj⟩ := two_labels r hc ht
  refine ⟨i,j,hij,fun T hT => ?_⟩
  have hp : (S i ⊔ S j).map O ≤ Submodule.span K B := by
    rw [he,Submodule.map_sup]
    exact sup_le (fun _ hx => Submodule.subset_span (show _ ∈ V from ⟨i,hx⟩))
      (fun _ hx => Submodule.subset_span (show _ ∈ V from ⟨j,hx⟩))
  by_cases h0 : ∃ b, r b = j
  · obtain ⟨b,hb⟩ := h0
    refine ⟨b.val,hp.trans (Submodule.span_le.mpr ?_)⟩
    intro x hx
    let a : B := ⟨x,hx⟩
    by_cases ha : r a = j
    · have hxb : x = b.val := congrArg Subtype.val (hj a b ha hb)
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton_iff.mpr hxb))
    exact Submodule.mem_sup_left (Submodule.map_mono (hT _ (hi a) ha) (hr a))
  refine ⟨0,hp.trans (Submodule.span_le.mpr ?_)⟩
  intro x hx
  let a : B := ⟨x,hx⟩
  exact Submodule.mem_sup_left (Submodule.map_mono (hT _ (hi a) (fun ha => h0 ⟨a,ha⟩)) (hr a))

omit [Module.Finite K W] in
lemma cancel {V : Type} [AddCommGroup V] [Module K V]
    {S : Submodule K E} (O : E →ₗ[K] W) (R : E →ₗ[K] V)
    {w : W} (h : S.map O ≤ (ker R).map O ⊔ Submodule.span K {w})
    {x y : V} (hx : x ∈ S.map R) (hy : y ∈ S.map R) :
    ∃ (z : E) (a b : K), O z = 0 ∧ (a ≠ 0 ∨ b ≠ 0) ∧ R z = a • x + b • y := by
  have he (v : V) (hv : v ∈ S.map R) : ∃ (t : E) (c : K), R t = v ∧ O t = c • w := by
    obtain ⟨u,hu,rfl⟩ := hv
    obtain ⟨_,⟨r,hr,rfl⟩,s,hs,hh⟩ := Submodule.mem_sup.mp (h ⟨u,hu,rfl⟩)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hs
    exact ⟨u-r,c,by rw [map_sub,show R r = 0 from hr,sub_zero],by rw [map_sub,← hh,add_sub_cancel_left]⟩
  obtain ⟨u,c,hr,ho⟩ := he x hx
  obtain ⟨v,d,hs,hp⟩ := he y hy
  by_cases hc : c = 0
  · exact ⟨u,1,0,by rw [ho,hc,zero_smul],.inl one_ne_zero,by rw [hr,one_smul,zero_smul,add_zero]⟩
  refine ⟨d • u + (-c) • v,d,-c,?_,.inr (neg_ne_zero.mpr hc),by rw [map_add,map_smul,map_smul,hr,hs]⟩
  rw [map_add,map_smul,map_smul,ho,hp,neg_smul,smul_comm d c,add_neg_cancel]

end Gromov.Curved.Conormal.Many
end
