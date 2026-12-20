module

public import gromov.curved.mixed.gap

@[expose] public section

/-! A linear bound for the cost of lifting any compatible family, independently of the size of the family. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Many

open LinearMap Module
variable {K E T U V : Type} [Field K]
    [AddCommGroup E] [AddCommGroup T] [AddCommGroup U] [AddCommGroup V]
    [Module K E] [Module K T] [Module K U] [Module K V]
    [Module.Finite K E]

omit [Module.Finite K E] in
lemma cost {budget loss : ℕ} (obs : E →ₗ[K] (Fin budget → K))
    (g : E →ₗ[K] U) (hg : Function.Surjective g) (ho : ker obs ≤ ker g)
    (hd : budget ≤ finrank K U + loss) (P : T →ₗ[K] E) (hp : range P ≤ ker g) :
    finrank K (range (obs.comp P)) ≤ loss := by
  obtain ⟨l,hl⟩ := obs.rangeRestrict.exists_rightInverse_of_surjective obs.range_rangeRestrict
  let L := g.comp l
  have he (x) : L (obs.rangeRestrict x) = g x := by
    have hm : l (obs.rangeRestrict x) - x ∈ ker obs := by
      rw [mem_ker,map_sub,sub_eq_zero]
      exact congrArg Subtype.val (LinearMap.congr_fun hl (obs.rangeRestrict x))
    exact sub_eq_zero.mp ((map_sub g _ _).symm.trans (ho hm))
  have hs : Function.Surjective L := by
    intro x
    obtain ⟨y,rfl⟩ := hg x
    exact ⟨_,he y⟩
  have ha : range (obs.comp P) ≤ (ker L).map (range obs).subtype := by
    rintro _ ⟨x,rfl⟩
    exact ⟨obs.rangeRestrict (P x),(he _).trans (hp ⟨x,rfl⟩),rfl⟩
  have h₁ := (Submodule.finrank_mono ha).trans
    (Submodule.finrank_map_le (range obs).subtype (ker L))
  have h₂ := (range obs).finrank_le
  rw [finrank_pi,Fintype.card_fin] at h₂
  have h₃ := L.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hs,finrank_top] at h₃
  omega

lemma bound {loss : ℕ} (f : E →ₗ[K] T) (hf : finrank K (range f) ≤ loss)
    (L : E →ₗ[K] V) (S : Submodule K V) [Module.Finite K S]
    (hs : ∀ x, f x = 0 → L x ∈ S) : finrank K (range L) ≤ finrank K S + loss := by
  let J := L.domRestrict (ker f)
  have he : range J ≤ S := by
    rintro _ ⟨x,rfl⟩
    exact hs x x.property
  have h₁ := Submodule.finrank_mono he
  let i : ker J →ₗ[K] ker L :=
    ((ker f).subtype.comp (ker J).subtype).codRestrict (ker L) (fun x => x.property)
  have hi : Function.Injective i :=
    fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x : ker L => x.val) h))
  have h₂ := finrank_le_finrank_of_injective hi
  have h₃ := f.finrank_range_add_finrank_ker
  have h₄ := J.finrank_range_add_finrank_ker
  have h₅ := L.finrank_range_add_finrank_ker
  omega

end Gromov.Curved.Conormal.Many
end
