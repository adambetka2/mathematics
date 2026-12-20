module

public import higher_order_pde.waring.bounds.minimal

@[expose] public section

/-! Two-factor rank growth under a minimal relation. The product is
represented on a diagonal and the relation can be sliced in the first factor. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Bounds
open Finset Module

variable {ι X : Type} {u v w : ι → X → ℝ} {s t : Finset ι}

structure Factors (u v w : ι → X → ℝ) : Prop where
  diag : ∀ i x, w i x = u i x * v i x
  slice : ∀ {s t : Finset ι} (a b : ι → ℝ), (∑ i ∈ s, a i • w i) = ∑ i ∈ t, b i • w i →
    ∀ x : X, (∑ i ∈ s, (a i * u i x) • v i) = ∑ i ∈ t, (b i * u i x) • v i

lemma Factors.meet (h : Factors u v w) (hm : Meet w s t) : Meet v s t := by
  classical
  obtain ⟨z,hs,ht,hz⟩ := hm
  obtain ⟨a,ha⟩ := hull_sum w hs
  obtain ⟨b,hb⟩ := hull_sum w ht
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hz
  refine ⟨∑ i ∈ s, (a i * u i x) • v i,Submodule.sum_mem _ (fun i hi =>
    Submodule.smul_mem _ _ (member v hi)),?_,?_⟩
  · rw [h.slice a b (ha.trans hb.symm)]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (member v hi)
  · intro he
    apply hx
    rw [← ha,← he]
    simp [Finset.sum_apply,h.diag,mul_assoc]

lemma Factors.contract (h : Factors u v w) (a b : ι → ℝ)
    (he : (∑ i ∈ s, a i • w i) = ∑ i ∈ t, b i • w i)
    (f : (X → ℝ) →ₗ[ℝ] ℝ) :
    (∑ i ∈ s, (a i * f (v i)) • u i) = ∑ i ∈ t, (b i * f (v i)) • u i := by
  funext x
  have hh := congrArg f (h.slice a b he x)
  simp only [map_sum,map_smul,smul_eq_mul] at hh
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_right_comm (a _) _ (f _),
    mul_right_comm (b _) _ (f _)] using hh

variable [DecidableEq ι]

lemma supplement (u : ι → X → ℝ) (s t : Finset ι) :
    ∃ j ⊆ t, hull u (s ∪ t) = hull u (s ∪ j) ∧
      ∀ i ∈ j, u i ∉ hull u (s ∪ j.erase i) := by
  obtain ⟨j,hj,hg,hm⟩ := smallest t (fun j => hull u (s ∪ t) = hull u (s ∪ j)) rfl
  refine ⟨j,hj,hg,fun i hi he => hm _ (erase_ssubset hi) ?_⟩
  rw [hg]
  refine le_antisymm (hull_le u ?_) (hull_mono u
    (union_subset_union (Subset.refl s) (erase_subset _ _)))
  intro l hl
  by_cases hh : l = i
  · exact hh.symm ▸ he
  · exact member u (by simpa [hh] using hl)

lemma Factors.drop (h : Factors u v w) (hc : Crossing w s t)
    {j : Finset ι} (hj : j ⊆ t) (hf : ∀ i ∈ j, u i ∉ hull u (s ∪ j.erase i)) :
    hull v t ≤ hull v (t \ j) := by
  obtain ⟨a,b,he,_,hb⟩ := hc.representation
  apply hull_le
  intro i hi
  by_cases hi' : i ∉ j
  · exact member v (mem_sdiff.mpr ⟨hi,hi'⟩)
  have hij := not_not.mp hi'
  by_contra hn
  obtain ⟨f,hf₀,hf₁⟩ := avoid hn
  let W := hull u (s ∪ j.erase i)
  have h₁ : ∑ l ∈ t, (b l * f (v l)) • u l ∈ W := by
    rw [← h.contract a b he]
    exact Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ (member u (mem_union_left _ hl))
  have h₂ : ∑ l ∈ t.erase i, (b l * f (v l)) • u l ∈ W := by
    apply Submodule.sum_mem
    intro l hl
    obtain ⟨hne,hlt⟩ := mem_erase.mp hl
    by_cases hlj : l ∈ j
    · exact W.smul_mem _ (member u (mem_union_right _ (mem_erase.mpr ⟨hne,hlj⟩)))
    · rw [hf₀ _ (member v (mem_sdiff.mpr ⟨hlt,hlj⟩)),mul_zero,zero_smul]
      exact W.zero_mem
  apply hf i hij
  rw [← add_sum_erase t _ hi] at h₁
  exact (W.smul_mem_iff (mul_ne_zero (hb i (hj hij)) hf₁)).mp
    (by simpa only [add_sub_cancel_right] using W.sub_mem h₁ h₂)

lemma Factors.gain (h : Factors u v w) (hc : Crossing w s t) :
    rk u (s ∪ t) + rk v (s ∪ t) < rk u s + rk v s + t.card := by
  obtain ⟨j,hj,he,hf⟩ := supplement u s t
  have h₁ : rk u (s ∪ t) = rk u (s ∪ j) := by rw [rk,rk,he]
  have h₂ := rk_subadd u s j
  have h₃ := rk_card u j
  have h₄ := rk_meet (h.meet hc.meet)
  have h₅ : rk v t ≤ rk v (t \ j) := Submodule.finrank_mono (h.drop hc hj hf)
  have h₆ := rk_card v (t \ j)
  rw [card_sdiff_of_subset hj] at h₆
  have := card_le_card hj
  omega

end HigherOrderPDE.Waring.Bounds
