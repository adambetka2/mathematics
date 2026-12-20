module

public import gromov.curved.graded_minor
public import Mathlib.RingTheory.Finiteness.Nakayama

@[expose] public section

/-! Finite elimination at a prime. Both generation and vanishing modulo the prime are allowed to use arbitrary denominators outside the prime. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R] [Algebra ℚ R] {P Q : Ideal R}
    {D : ι → Derivation ℚ R R} {F G : MvPolynomial ι R}


namespace Local
open Descent Submodule
variable {W : Type} [AddCommGroup W] [Module R W] {S J L : Submodule R W}

omit [Algebra ℚ R] in
lemma through (hp : P.IsPrime) (h : J ≤ sat S hp) : sat J hp ≤ sat S hp := by
  rintro w ⟨a,ha,hw⟩
  exact cancel_sat hp ha (h hw)

omit [Algebra ℚ R] in
lemma restrict_span (hp : P.IsPrime) (h : L ≤ sat (S ⊔ J) hp) :
    sat (S ⊔ P • L) hp ≤ sat (S ⊔ P • J) hp := by
  apply through
  have hs : S ≤ sat (S ⊔ P • J) hp := le_sup_left.trans (le_sat _ hp)
  refine sup_le hs ?_
  intro w hw
  refine Submodule.smul_induction_on hw ?_ (fun _ _ => Submodule.add_mem _)
  intro r hr x hx
  obtain ⟨a,ha,hh⟩ := h hx
  obtain ⟨s,hs',v,hv,he⟩ := mem_sup.mp hh
  refine cancel_sat hp ha ?_
  rw [smul_comm,← he,smul_add]
  exact (sat _ hp).add_mem (hs (S.smul_mem r hs'))
    (le_sat _ hp (mem_sup_right (Submodule.smul_mem_smul hr hv)))

omit [Algebra ℚ R] in
theorem eliminate (hp : P.IsPrime) (hf : J.FG) (hj : J ≤ L)
    (h : L ≤ sat (S ⊔ J) hp) (hz : L ≤ sat (S ⊔ P • L) hp) : L ≤ sat S hp := by
  rw [fg_def] at hf
  obtain ⟨s,hf,rfl⟩ := hf
  induction s,hf using Set.Finite.induction_on with
  | empty => simpa only [span_empty,sup_bot_eq] using h
  | @insert i t _ _ ih =>
    rw [span_le,Set.insert_subset_iff] at hj
    have hu := hz.trans (restrict_span hp h)
    rw [← Set.singleton_union,span_union,smul_sup,← sup_assoc,sup_comm S] at hu
    have hi : i ∈ sat (S ⊔ span R t) hp := by
      obtain ⟨a,ha,hh⟩ := hu hj.1
      rw [sup_assoc] at hh
      obtain ⟨x,hx,y,hy,he⟩ := mem_sup.mp hh
      obtain ⟨c,hc,rfl⟩ := mem_smul_span_singleton.mp hx
      have hac : a-c ∉ P := fun e => ha (by simpa using P.add_mem e hc)
      refine ⟨a-c,hac,?_⟩
      rw [sub_smul,← he,add_sub_cancel_left]
      exact (sup_le_sup_left smul_le_right S) hy
    refine ih (span_le.mpr hj.2) (h.trans (through hp (sup_le
      (le_sup_left.trans (le_sat _ hp)) (span_le.mpr ?_))))
    exact Set.insert_subset_iff.mpr ⟨hi,fun _ hy => le_sat _ hp (mem_sup_right (subset_span hy))⟩

end Local

end Gromov.Curved.Conormal
end
