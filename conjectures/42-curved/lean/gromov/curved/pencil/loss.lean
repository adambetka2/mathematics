module

public import gromov.curved.pencil.words

@[expose] public section

/-! One extra restriction. Some nonzero combination of any two compatible changes must lift. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Pencil


open LinearMap Module
variable {E Y K : Type} [Field K] [AddCommGroup E] [AddCommGroup Y] [Module K E] [Module K Y]

def Combo (S T : Submodule K E) :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y ∈ T

theorem Combo.cost {S T : Submodule K E} [Module.Finite K T] (h : Combo S T) :
    finrank K S ≤ finrank K T + 1 := by
  by_cases hh : S ≤ T
  · exact (Submodule.finrank_mono hh).trans (Nat.le_succ _)
  obtain ⟨y,hy,hny⟩ := Set.not_subset.mp hh
  let L : T × K →ₗ[K] E := T.subtype.coprod (LinearMap.id.smulRight y)
  have he : S ≤ range L := by
    intro x hx
    obtain ⟨a,b,hn,hv⟩ := h x hx y hy
    have ha : a ≠ 0 := by
      intro hz
      have hb := hn.resolve_left (not_not.mpr hz)
      rw [hz,zero_smul,zero_add] at hv
      have hh := T.smul_mem b⁻¹ hv
      rw [inv_smul_smul₀ hb] at hh
      exact hny hh
    refine ⟨(⟨a⁻¹ • (a • x + b • y),T.smul_mem _ hv⟩,-(a⁻¹*b)),?_⟩
    change a⁻¹ • (a • x + b • y) + -(a⁻¹*b) • y = x
    rw [smul_add,inv_smul_smul₀ ha,neg_smul,mul_smul,add_neg_cancel_right]
  have hu := (Submodule.finrank_mono he).trans L.finrank_range_le
  rwa [finrank_prod,finrank_self] at hu

theorem two_changes [Module.Finite K E] [Module.Finite K Y]
    {d : ℕ} (obs : E →ₗ[K] (Fin d → K)) (g : E →ₗ[K] Y)
    (hg : Function.Surjective g) (ho : ker obs ≤ ker g) (hd : d ≤ finrank K Y + 1) :
    Combo (ker g) (ker obs) := by
  intro x hx y hy
  by_contra! h
  let P : ker obs × K × K →ₗ[K] E :=
    (ker obs).subtype.coprod ((LinearMap.id.smulRight x).coprod (LinearMap.id.smulRight y))
  have hi : Function.Injective P := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨z,a,b⟩ he
    change z.val + (a • x + b • y) = 0 at he
    have hh : a • x + b • y ∈ ker obs := by
      rw [eq_neg_of_add_eq_zero_right he]
      exact (ker obs).neg_mem z.property
    have ha : a = 0 := by by_contra hn; exact h a b (.inl hn) hh
    have hb : b = 0 := by by_contra hn; exact h a b (.inr hn) hh
    rw [ha,hb,zero_smul,zero_smul,add_zero,add_zero] at he
    rw [ha,hb,show z = 0 from Subtype.ext he]
    rfl
  have he : range P ≤ ker g := by
    rintro _ ⟨⟨z,a,b⟩,rfl⟩
    exact (ker g).add_mem (ho z.property)
      ((ker g).add_mem ((ker g).smul_mem a hx) ((ker g).smul_mem b hy))
  have hu := Submodule.finrank_mono he
  rw [finrank_range_of_inj hi,finrank_prod,finrank_prod,finrank_self] at hu
  have hc := (range obs).finrank_le
  rw [finrank_pi,Fintype.card_fin] at hc
  have ha := obs.finrank_range_add_finrank_ker
  have hb := g.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hg,finrank_top] at hb
  omega

end Gromov.Curved.Conormal.Pencil
end
