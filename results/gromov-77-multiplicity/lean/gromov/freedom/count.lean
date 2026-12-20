module

public import gromov.metric
public import gromov.expand
public import gromov.obstruction

@[expose] public section

/-! Finite truncations for a differential splitting. The error in the count lives only at the boundary of the box. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Freedom

open Jets Module LinearMap

variable {n q k b : ℕ} {S T U : Type}

abbrev ArrayAt (n k : ℕ) (S : Type) := (S × Box n k) → ℝ

def extend : ArrayAt n k S →ₗ[ℝ] Jet n S ℝ where
  toFun c s a := if h : ∀ i, a i < k then c (s, fun i => ⟨a i, h i⟩) else 0
  map_add' := by
    intro x y
    funext s a
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' := by
    intro r y
    funext s a
    simp only [Pi.smul_apply, RingHom.id_apply]
    split <;> simp

lemma truncate (w : ArrayAt n k S) : cut k (extend w) = w := by
  funext ⟨s,a⟩
  have ha : ∀ i, coord a i < k := fun i => (a i).isLt
  simp only [cut,extend,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left ha]
  rfl

lemma reads {A : Op n U S T ℝ} (ha : Loss A b) (x : U) (v : Jet n S ℝ) (k : ℕ) :
    cut k (A x (extend (cut (k+b) v))) = cut k (A x v) := by
  rw [← sub_eq_zero,← map_sub,← map_sub]
  funext ⟨t,a⟩
  apply ha x _ t (coord a)
  intro s c hc
  refine cut_zero (k := k+b) (z := extend (cut (k+b) v) - v) ?_ ?_ s
  · rw [map_sub,truncate,sub_self]
  intro i
  exact lt_of_le_of_lt (hc i) (Nat.add_lt_add_right (a i).isLt b)

lemma basis [Fintype S] {B : Submodule ℝ (ArrayAt n k S)}
    (h : ∀ s (a : Box n k), cut k (spike s (coord a)) ∈ B) : B = ⊤ := by
  classical
  refine top_unique (fun z _ => ?_)
  rw [← Finset.univ_sum_single z]
  apply Submodule.sum_mem
  rintro ⟨s,a⟩ _
  have he : (Pi.single (s,a) (z (s,a)) : ArrayAt n k S) = z (s,a) • cut k (spike s (coord a)) := by
    funext ⟨t,b⟩
    simp [Pi.single_apply,cut,spike,Prod.ext_iff,coord_injective.eq_iff]
  rw [he]
  exact B.smul_mem _ (h s a)

lemma count [Fintype S] [Fintype T] {A : Op n U T S ℝ} (ha : Loss A b) (x : U)
    (B : Submodule ℝ (ArrayAt n k S))
    (h : ∀ s (a : Box n k), ∃ y, cut k (spike s (coord a)) - cut k (A x y) ∈ B) :
    Fintype.card S * k^n ≤ finrank ℝ B + Fintype.card T * (k+b)^n := by
  let R : ArrayAt n (k+b) T →ₗ[ℝ] ArrayAt n k S := (cut k).comp ((A x).comp extend)
  have he : B ⊔ LinearMap.range R = ⊤ := by
    apply basis
    intro s a
    obtain ⟨y,hy⟩ := h s a
    refine Submodule.mem_sup.mpr ⟨_,hy,_,⟨cut (k+b) y,reads ha x y k⟩,sub_add_cancel _ _⟩
  have hb := (Submodule.finrank_add_le_finrank_add_finrank B (LinearMap.range R)).trans
    (Nat.add_le_add_left R.finrank_range_le _)
  rw [he,finrank_top] at hb
  simpa only [ArrayAt,finrank_fintype_fun_eq_card,Fintype.card_prod,Box,Fintype.card_fun,
    Fintype.card_fin] using hb

end Gromov.Freedom
end
