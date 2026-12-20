module

public import higher_order_pde.waring.exact_result

@[expose] public section

/-! Linear rank bookkeeping for finite families. The ambient vector
space can be infinite-dimensional. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Bounds
open Finset Module

variable {ι : Type} {X : Type}
variable {V : Type} [AddCommGroup V] [Module ℝ V]

def hull (u : ι → V) (s : Finset ι) := Submodule.span ℝ (u '' (s : Set ι))

instance hull_finite (u : ι → V) (s : Finset ι) : Module.Finite ℝ (hull u s) :=
  Module.Finite.span_of_finite _ (s.finite_toSet.image u)

def rk (u : ι → V) (s : Finset ι) := finrank ℝ (hull u s)

variable {s t : Finset ι} {i : ι}

lemma member (u : ι → V) (hi : i ∈ s) : u i ∈ hull u s :=
  Submodule.subset_span ⟨i,hi,rfl⟩

lemma hull_le (u : ι → V) {W : Submodule ℝ V} (h : ∀ i ∈ s, u i ∈ W) :
    hull u s ≤ W :=
  Submodule.span_le.mpr (by rintro _ ⟨i,hi,rfl⟩; exact h i hi)

lemma hull_mono (u : ι → V) (h : s ⊆ t) : hull u s ≤ hull u t :=
  hull_le u fun _ hi => member u (h hi)

lemma rk_mono (u : ι → V) (h : s ⊆ t) : rk u s ≤ rk u t :=
  Submodule.finrank_mono (hull_mono u h)

lemma rk_lt (u : ι → V) (h : s ⊆ t) (hi : i ∈ t) (he : u i ∉ hull u s) :
    rk u s < rk u t :=
  Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge (hull_mono u h) (fun hh => he (hh (member u hi))))

lemma hull_empty (u : ι → V) : hull u ∅ = ⊥ := by simp [hull]

lemma rk_single (u : ι → V) (hi : u i ≠ 0) : rk u {i} = 1 := by
  unfold rk hull
  rw [Finset.coe_singleton,Set.image_singleton,finrank_span_singleton hi]

lemma rk_card (u : ι → V) (s : Finset ι) : rk u s ≤ s.card := by
  classical
  unfold rk hull
  have hh := finrank_span_le_card (R := ℝ) (u '' (s : Set ι))
  simpa using hh.trans (by simpa using (card_image_le (s := s) (f := u)))

variable [DecidableEq ι]

lemma hull_union (u : ι → V) (s t : Finset ι) :
    hull u (s ∪ t) = hull u s ⊔ hull u t := by
  simp only [hull,coe_union,Set.image_union,Submodule.span_union]

lemma rk_subadd (u : ι → V) (s t : Finset ι) : rk u (s ∪ t) ≤ rk u s + rk u t := by
  unfold rk
  rw [hull_union]
  have := Submodule.finrank_sup_add_finrank_inf_eq (hull u s) (hull u t)
  omega

def Meet (u : ι → V) (s t : Finset ι) :=
  ∃ x : V, x ∈ hull u s ∧ x ∈ hull u t ∧ x ≠ 0

lemma rk_meet {u : ι → V} (h : Meet u s t) : rk u (s ∪ t) < rk u s + rk u t := by
  obtain ⟨x,hx,hy,hz⟩ := h
  have hn : finrank ℝ (hull u s ⊓ hull u t : Submodule ℝ V) ≠ 0 := by
    intro he
    have hh := Submodule.finrank_eq_zero.mp he
    have hm : x ∈ (hull u s ⊓ hull u t : Submodule ℝ V) := ⟨hx,hy⟩
    rw [hh] at hm
    exact hz hm
  unfold rk
  rw [hull_union]
  have := Submodule.finrank_sup_add_finrank_inf_eq (hull u s) (hull u t)
  omega

lemma hull_sum (u : ι → V) {x : V} (h : x ∈ hull u s) :
    ∃ c : ι → ℝ, ∑ i ∈ s, c i • u i = x := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℝ).mp h
  refine ⟨fun i => if hi : i ∈ s then a ⟨i,hi⟩ else 0,?_⟩
  rw [← sum_attach]
  simpa using ha

lemma avoid {x : V} {W : Submodule ℝ V} (h : x ∉ W) :
    ∃ f : V →ₗ[ℝ] ℝ, (∀ y ∈ W, f y = 0) ∧ f x ≠ 0 := by
  let B := Basis.ofVectorSpace ℝ (V ⧸ W)
  have hn : W.mkQ x ≠ 0 := fun h₀ => h ((Submodule.Quotient.mk_eq_zero W).mp h₀)
  obtain ⟨i,hi⟩ : ∃ i, B.repr (W.mkQ x) i ≠ 0 := by
    by_contra! h₀
    apply hn
    apply B.repr.injective
    ext i
    simpa only [map_zero,zero_apply] using h₀ i
  refine ⟨(B.coord i).comp W.mkQ,fun y hy => ?_,hi⟩
  simp [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero W).mpr hy]

end HigherOrderPDE.Waring.Bounds
