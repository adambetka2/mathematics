module

public import gromov.curved.degeneration.tail

@[expose] public section

/-! Deleting a finite set of letters does not bound the order at which a prime can impose conditions on the remaining map variables. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Degeneration

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Coisotropic
variable {n q : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {P Q : Ideal (Pol n q)} {J : Ideal (Symb n q)}

variable (E : Finset (Address n q))

theorem escape_field (hn : ¬Bounded (RingHom.ker p)) (b : ℕ) :
    ∃ t : Universal.Index n q, b ≤ deg t.2 ∧
      ∃ f ∈ tail E, p f = 0 ∧ p (Ambient.diff t f) ≠ 0 := by
  classical
  by_contra! h
  let v (F : RingHom.ker p) := gradList E p F.val
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := K)
    (Set.range v)).mp (IsNoetherian.noetherian _)
  have he' : ∀ a : ↥s, ∃ F, v F = a.val := fun a => hs a.property
  choose u hu using he'
  let r (a : s) := (u a).val.vars.sup Ambient.height
  apply hn
  refine ⟨max b (Finset.univ.sup r + 1),fun t ht => ?_⟩
  let d := Slice.partialAt t.1 t.2
  obtain ⟨δ,hδ⟩ := on_low (tail E) p d 0 0 (by
    intro f hf hp
    rw [zero_mul]
    exact h t (le_of_max_le_left ht) f hf hp)
  have hd : ∀ f ∈ tail E, δ (p f) = p (Ambient.diff t f) := by
    intro f hf
    rw [hδ f hf,zero_mul,sub_zero]
    rfl
  let w (i : ↥E) := δ (p (X i.val)) - p (Ambient.diff t (X i.val))
  have hv (z) (hz : z ∈ Submodule.span K (s : Set (↥E → K))) : ∑ i, z i * w i = 0 := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      let y : s := ⟨z,hz⟩
      change ∑ i, y.val i * w i = 0
      rw [← hu y]
      have hzero : Ambient.diff t (u y).val = 0 := by
        apply pderiv_eq_zero_of_notMem_vars
        intro hi
        have h1 : deg t.2 ≤ r y := Finset.le_sup (f := Ambient.height) hi
        have h2 := Finset.le_sup (f := r) (Finset.mem_univ y)
        omega
      have hh := split_rate E p δ t hd (u y).val
      rw [show p (u y).val = 0 from (u y).property,hzero,map_zero,map_zero,zero_add] at hh
      exact hh.symm
    | zero => simp
    | add z y _ _ h₁ h₂ => simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,h₁,h₂,add_zero]
    | smul a z _ h₁ => simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,h₁,mul_zero]
  intro f hf
  have hh := hv (v ⟨f,hf⟩) (by rw [← he]; exact Submodule.subset_span (Set.mem_range_self _))
  have hk := split_rate E p δ t hd f
  change δ (p f) = p (Ambient.diff t f) + ∑ i, v ⟨f,hf⟩ i * w i at hk
  rw [show p f = 0 from hf,hh,add_zero,map_zero] at hk
  exact hk.symm

theorem after_forgetting (hQ : Q.IsPrime) (hb : Bounded P) (hl : Q ≤ P)
    (hn : ¬Bounded Q) : ∃ f ∈ tail E, f ∈ P ∧ f ∉ Q := by
  obtain ⟨K,hK,p,rfl,_⟩ := fraction_at Q hQ
  have : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  obtain ⟨b,hb⟩ := hb
  obtain ⟨t,ht,f,hf,hz,he⟩ := escape_field E hn b
  exact ⟨_,tail_diff E hf t,hb t ht f (hl hz),he⟩

end Gromov.Curved.Conormal.Degeneration
end
