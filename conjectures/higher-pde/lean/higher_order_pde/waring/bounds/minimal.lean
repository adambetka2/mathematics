module

public import higher_order_pde.waring.bounds.span

@[expose] public section

/-! Smallest sets carrying a relation give all but one new dimension. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Bounds
open Finset Module

variable {ι : Type} [DecidableEq ι] {X : Type}
variable {V : Type} [AddCommGroup V] [Module ℝ V]

variable {s t : Finset ι}

omit [DecidableEq ι] in
lemma smallest (t : Finset ι) (P : Finset ι → Prop) (h : P t) :
    ∃ a ⊆ t, P a ∧ ∀ b ⊂ a, ¬ P b := by
  classical
  obtain ⟨a,ha,hm⟩ := exists_min_image (t.powerset.filter P) card
    (by exact ⟨t,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩)
  obtain ⟨ht,hp⟩ := mem_filter.mp ha
  have hs := mem_powerset.mp ht
  exact ⟨a,hs,hp,fun b hb h₀ => (card_lt_card hb).not_ge (hm b
    (mem_filter.mpr ⟨mem_powerset.mpr (hb.1.trans hs),h₀⟩))⟩

lemma eliminate (u : ι → V) (s : Finset ι) {j : ι} (h : u j ∈ hull u (s.erase j)) :
    hull u s ≤ hull u (s.erase j) := by
  apply hull_le
  intro i hi
  by_cases he : i = j
  · exact he.symm ▸ h
  · exact member u (mem_erase.mpr ⟨he,hi⟩)

lemma independent_count (u : ι → V) (t : Finset ι)
    (h : ∀ i ∈ t, u i ∉ hull u (t.erase i)) : t.card ≤ rk u t := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hh : u i ∉ hull u t := by simpa [hi] using h i (mem_insert_self _ _)
    have h₁ := rk_lt u (subset_insert i t) (mem_insert_self _ _) hh
    have h₂ := ih (fun j hj he => h j (mem_insert_of_mem hj)
      (hull_mono u (erase_subset_erase j (subset_insert i t)) he))
    rw [card_insert_of_notMem hi]
    omega

lemma no_meet_add {u : ι → V} (h : ¬ Meet u s t) :
    rk u (s ∪ t) = rk u s + rk u t := by
  have he : hull u s ⊓ hull u t = ⊥ := by
    refine le_bot_iff.mp ?_
    intro x hx
    by_contra hn
    exact h ⟨x,hx.1,hx.2,hn⟩
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (hull u s) (hull u t)
  unfold rk
  rw [hull_union]
  rw [he,finrank_bot,add_zero] at hh
  exact hh

structure Crossing (u : ι → V) (s t : Finset ι) : Prop where
  meet : Meet u s t
  small : ∀ a ⊂ t, ¬ Meet u s a

variable {u : ι → V}

omit [DecidableEq ι] in
lemma Crossing.nonempty (h : Crossing u s t) : t.Nonempty := by
  by_contra! hh
  obtain ⟨z,_,he,hz⟩ := h.meet
  rw [hh,hull_empty] at he
  exact hz he

lemma Crossing.free (h : Crossing u s t) : ∀ i ∈ t, u i ∉ hull u (t.erase i) := by
  intro i hi he
  obtain ⟨z,h₁,h₂,hz⟩ := h.meet
  exact h.small _ (erase_ssubset hi) ⟨z,h₁,eliminate u t he h₂,hz⟩

lemma Crossing.gain (h : Crossing u s t) : rk u s + t.card ≤ rk u (s ∪ t) + 1 := by
  obtain ⟨i,hi⟩ := h.nonempty
  have ha := no_meet_add (h.small _ (erase_ssubset hi))
  have hb := rk_mono u (union_subset_union (Subset.refl s) (erase_subset i t))
  have hc := independent_count u (t.erase i) (fun j hj he =>
    h.free j (mem_of_mem_erase hj) (hull_mono u (erase_subset_erase j (erase_subset _ _)) he))
  rw [card_erase_of_mem hi] at hc
  omega

lemma Crossing.representation (h : Crossing u s t) :
    ∃ (a b : ι → ℝ), (∑ i ∈ s, a i • u i) = ∑ i ∈ t, b i • u i ∧
      (∑ i ∈ t, b i • u i) ≠ 0 ∧ ∀ i ∈ t, b i ≠ 0 := by
  obtain ⟨z,hs,ht,hz⟩ := h.meet
  obtain ⟨a,ha⟩ := hull_sum u hs
  obtain ⟨b,hb⟩ := hull_sum u ht
  refine ⟨a,b,ha.trans hb.symm,hb.trans_ne hz,?_⟩
  intro i hi he
  apply h.small _ (erase_ssubset hi)
  refine ⟨z,hs,?_,hz⟩
  rw [← hb,← add_sum_erase t _ hi,he,zero_smul,zero_add]
  exact Submodule.sum_mem _ (fun j hj => Submodule.smul_mem _ _ (member u hj))

end HigherOrderPDE.Waring.Bounds
