module

public import higher_order_pde.waring.bounds.linked

@[expose] public section

/-! Vertical tangent vectors annihilate the (p−1)-st powers. Their
rank uses up target coordinates in addition to those powers. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Bounds
open Finset Module

variable {ι X Y : Type} {b : ι → Y → ℝ} {w : ι → X → ℝ} {t : Finset ι}

def Orth (b : ι → Y → ℝ) (w : ι → X → ℝ) (t : Finset ι) :=
  ∀ y, ∑ i ∈ t, b i y • w i = 0

lemma Orth.symm (h : Orth b w t) : Orth w b t := by
  intro x
  funext y
  have hh := congrFun (h y) x
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_comm (b _ _)] using hh

lemma Orth.apply (h : Orth b w t) (f : (X → ℝ) →ₗ[ℝ] ℝ) :
    ∑ i ∈ t, f (w i) • b i = 0 := by
  funext y
  have hh := congrArg f (h y)
  simpa only [Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,smul_eq_mul,map_zero,Pi.zero_apply,
    mul_comm (b _ _)] using hh

variable [DecidableEq ι]

lemma subset_basis {V : Type} [AddCommGroup V] [Module ℝ V] (w : ι → V) (t : Finset ι) :
    ∃ j ⊆ t, hull w t = hull w j ∧ (∀ i ∈ j, w i ∉ hull w (j.erase i)) ∧ rk w t = j.card := by
  obtain ⟨j,hj,he,hm⟩ := smallest t (fun j => hull w t = hull w j) rfl
  have hf (i : ι) (hi : i ∈ j) (hi' : w i ∈ hull w (j.erase i)) : False :=
    hm _ (erase_ssubset hi) (he.trans (le_antisymm (eliminate w j hi')
      (hull_mono w (erase_subset _ _))))
  refine ⟨j,hj,he,hf,?_⟩
  have hr : rk w t = rk w j := by rw [rk,rk,he]
  exact hr.trans (le_antisymm (rk_card _ _) (independent_count _ _ hf))

theorem Orth.bound (h : Orth b w t) : rk b t + rk w t ≤ t.card := by
  obtain ⟨j,hj,_,hf,hr⟩ := subset_basis w t
  have hd : hull b t ≤ hull b (t \ j) := by
    apply hull_le
    intro i hi
    by_cases hij : i ∈ j
    · obtain ⟨f,hf₀,hf₁⟩ := avoid (hf i hij)
      have hh := h.apply f
      rw [← add_sum_erase t _ hi,add_eq_zero_iff_eq_neg] at hh
      apply (Submodule.smul_mem_iff _ hf₁).mp
      rw [hh]
      apply Submodule.neg_mem
      apply Submodule.sum_mem
      intro l hl
      obtain ⟨hne,hlt⟩ := mem_erase.mp hl
      by_cases hlj : l ∈ j
      · rw [hf₀ _ (member w (mem_erase.mpr ⟨hne,hlj⟩)),zero_smul]
        exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (member b (mem_sdiff.mpr ⟨hlt,hlj⟩))
    exact member b (mem_sdiff.mpr ⟨hi,hij⟩)
  have he : rk b t ≤ rk b (t \ j) := Submodule.finrank_mono hd
  have hh := rk_card b (t \ j)
  rw [card_sdiff_of_subset hj] at hh
  have := card_le_card hj
  omega

lemma Orth.separate (h : Orth b w t) {s : Finset ι} (hs : s ⊆ t)
    (he : ¬ Meet w s (t \ s)) : Orth b w s ∧ Orth b w (t \ s) := by
  have hh (y : Y) : ∑ i ∈ s, b i y • w i = -(∑ i ∈ t \ s, b i y • w i) := by
    rw [← add_eq_zero_iff_eq_neg,add_comm, sum_sdiff hs]
    exact h y
  have hl : Orth b w s := by
    intro y
    by_contra hn
    refine he ⟨_,Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ (member w hi)),?_,hn⟩
    rw [hh]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ (fun i hi =>
      Submodule.smul_mem _ _ (member w hi)))
  refine ⟨hl,fun y => ?_⟩
  simpa [hl y] using (hh y).symm

end HigherOrderPDE.Waring.Bounds
