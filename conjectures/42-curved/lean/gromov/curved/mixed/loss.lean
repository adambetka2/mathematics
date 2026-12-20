module

public import gromov.curved.mixed.action

@[expose] public section

/-! Three proposed changes survive two extra linear restrictions in some nonzero combination. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open LinearMap Module
variable {E Y K : Type} [Field K] [AddCommGroup E] [AddCommGroup Y] [Module K E] [Module K Y]

def Trio (S T : Submodule K E) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∃ a b c : K, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
    a • x + b • y + c • z ∈ T

theorem Trio.cost {S T : Submodule K E} [Module.Finite K T] (h : Trio S T) :
    finrank K S ≤ finrank K T + 2 := by
  by_cases hh : S ≤ T
  · exact (Submodule.finrank_mono hh).trans (by omega)
  obtain ⟨z,hz,hn⟩ := Set.not_subset.mp hh
  let L : T × K →ₗ[K] E := T.subtype.coprod (LinearMap.id.smulRight z)
  have he : Pencil.Combo S (range L) := by
    intro x hx y hy
    obtain ⟨a,b,c,ha,hv⟩ := h x hx y hy z hz
    refine ⟨a,b,?_,(⟨_,hv⟩,-c),?_⟩
    · by_contra! h0
      obtain ⟨rfl,rfl⟩ := h0
      have hc : c ≠ 0 := by simpa using ha
      simp only [zero_smul,zero_add] at hv
      have ht := T.smul_mem c⁻¹ hv
      rw [inv_smul_smul₀ hc] at ht
      exact hn ht
    change a • x + b • y + c • z + -c • z = _
    rw [neg_smul,add_neg_cancel_right]
  have hu := he.cost.trans (Nat.add_le_add_right L.finrank_range_le _)
  rw [finrank_prod,finrank_self] at hu
  exact hu

theorem three_changes [Module.Finite K E] [Module.Finite K Y]
    {d : ℕ} (obs : E →ₗ[K] (Fin d → K)) (g : E →ₗ[K] Y)
    (hg : Function.Surjective g) (ho : ker obs ≤ ker g) (hd : d ≤ finrank K Y + 2) :
    Trio (ker g) (ker obs) := by
  intro x hx y hy w hw
  by_contra! h
  let P : ker obs × (K × K) × K →ₗ[K] E :=
    (ker obs).subtype.coprod (((LinearMap.id.smulRight x).coprod (LinearMap.id.smulRight y)).coprod (LinearMap.id.smulRight w))
  have hi : Function.Injective P := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨z,⟨a,b⟩,c⟩ he
    change z.val + (a • x + b • y + c • w) = 0 at he
    have hh : a • x + b • y + c • w ∈ ker obs := by
      rw [eq_neg_of_add_eq_zero_right he]
      exact (ker obs).neg_mem z.property
    have ha : a = 0 := by by_contra hn; exact h a b c (.inl hn) hh
    have hb : b = 0 := by by_contra hn; exact h a b c (.inr (.inl hn)) hh
    have hc : c = 0 := by by_contra hn; exact h a b c (.inr (.inr hn)) hh
    simp only [ha,hb,hc,zero_smul,add_zero] at he
    rw [ha,hb,hc,show z = 0 from Subtype.ext he]
    rfl
  have he : range P ≤ ker g := by
    rintro _ ⟨⟨z,⟨a,b⟩,c⟩,rfl⟩
    exact (ker g).add_mem (ho z.property)
      ((ker g).add_mem ((ker g).add_mem ((ker g).smul_mem a hx) ((ker g).smul_mem b hy)) ((ker g).smul_mem c hw))
  have hu := Submodule.finrank_mono he
  rw [finrank_range_of_inj hi,finrank_prod,finrank_prod,finrank_prod,finrank_self] at hu
  have hc := (range obs).finrank_le
  rw [finrank_pi,Fintype.card_fin] at hc
  have ha := obs.finrank_range_add_finrank_ker
  have hb := g.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hg,finrank_top] at hb
  omega
end Gromov.Curved.Conormal.Mixed
end
