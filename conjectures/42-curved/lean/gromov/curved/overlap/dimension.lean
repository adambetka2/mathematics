module

public import gromov.curved.many.choice

@[expose] public section

/-! An obstruction on a triple consumes at least two dimensions. An interaction generated from either end forces overlap of two images in the quotient. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Overlap

open LinearMap Module
variable {K E W : Type} [Field K] [AddCommGroup E] [AddCommGroup W]
    [Module K E] [Module K W] [Module.Finite K W]
    {D L U V : Submodule K W} {m : ℕ} {S : Fin m → Submodule K W}

def Separate (D U V : Submodule K W) : Prop :=
  ∀ w : W, ¬ U ⊔ V ≤ D ⊔ Submodule.span K {w}

def Shared (D U V : Submodule K W) : Prop :=
  ∃ x : W, x ∈ D ⊔ U ∧ x ∈ D ⊔ V ∧ x ∉ D

omit [Module.Finite K W] in
lemma Separate.shrink (h : Separate L U V) (hl : D ≤ L) : Separate D U V :=
  fun w hw => h w (hw.trans (sup_le_sup_right hl _))

lemma Separate.size (h : Separate D U V) :
    finrank K D + 2 ≤ finrank K ↥(D ⊔ (U ⊔ V)) := by
  obtain ⟨w,hw,hn⟩ := Set.not_subset.mp (h 0)
  let T := D ⊔ Submodule.span K {w}
  have hh : D < T :=
    lt_of_le_not_ge le_sup_left (fun ht => hn (Submodule.mem_sup_left (ht
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)))))
  have hk : T < D ⊔ (U ⊔ V) := by
    refine lt_of_le_not_ge (sup_le le_sup_left ?_) (fun he => h w (le_sup_right.trans he))
    exact (Submodule.span_singleton_le_iff_mem w _).mpr (Submodule.mem_sup_right hw)
  have := Submodule.finrank_lt_finrank_of_lt hh
  have := Submodule.finrank_lt_finrank_of_lt hk
  omega

lemma Separate.budget (h : Separate D U V) : finrank K D + 2 ≤ finrank K W :=
  h.size.trans (Submodule.finrank_le (D ⊔ (U ⊔ V)))

lemma one (hd : D ≤ L) (hu : finrank K ↥(D ⊔ U) ≤ finrank K D + 1) :
    finrank K ↥(L ⊔ U) ≤ finrank K L + 1 := by
  have ht := L.finrank_sup_add_finrank_inf_eq (D ⊔ U)
  rw [← sup_assoc,sup_eq_left.mpr hd] at ht
  have hi := Submodule.finrank_mono (show D ≤ L ⊓ (D ⊔ U) from le_inf hd le_sup_left)
  omega

lemma disjoint (h : Separate L U V)
    (hu : finrank K ↥(L ⊔ U) ≤ finrank K L + 1)
    (hv : finrank K ↥(L ⊔ V) ≤ finrank K L + 1) : ¬ Shared L U V := by
  rintro ⟨x,hx,hy,hz⟩
  have he : L < (L ⊔ U) ⊓ (L ⊔ V) :=
    lt_of_le_not_ge (le_inf le_sup_left le_sup_left) (fun hl => hz (hl ⟨hx,hy⟩))
  have hi := Submodule.finrank_lt_finrank_of_lt he
  have ht := (L ⊔ U).finrank_sup_add_finrank_inf_eq (L ⊔ V)
  rw [← sup_assoc,sup_eq_left.mpr (show L ≤ L ⊔ U from le_sup_left),sup_assoc] at ht
  have := h.size
  omega

end Gromov.Curved.Conormal.Overlap
end
