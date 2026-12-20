module

public import gromov.atlas

@[expose] public section

/-! Whitney neighborhoods preserve immersion. Two countable windows fit inside a single higher order window. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Rigidity
open Gromov.Jets
open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Matrix

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

lemma lower {a b : ℕ} {X Y : R n → R q} {x : R n} {ε : ℝ} (he : 0 < ε)
    (hab : a ≤ b) (h : ‖jet b X x - jet b Y x‖ < ε) : ‖jet a X x - jet a Y x‖ < ε :=
  (pi_norm_lt_iff he).mpr fun j =>
    (pi_norm_lt_iff he).mp h ⟨j.val, by omega⟩

theorem refine_windows (u v : Window n M) (X : M → R q) :
    ∃ w : Window n M, ∀ Y : M → R q, Close w (localMap X) (localMap Y) →
      Close u (localMap X) (localMap Y) ∧ Close v (localMap X) (localMap Y) := by
  let e := Equiv.natSumNatEquivNat
  let w : Window n M := {
    order := max u.order v.order
    chart := Sum.elim u.chart v.chart ∘ e.symm
    K := Sum.elim u.K v.K ∘ e.symm
    compact := by
      intro i
      simp only [Function.comp_apply]
      cases e.symm i
      · exact u.compact _
      · exact v.compact _
    inside := by
      intro i
      simp only [Function.comp_apply]
      cases e.symm i
      · exact u.inside _
      · exact v.inside _
    localFinite := e.symm.locallyFinite_comp_iff.mpr (u.localFinite.sumElim v.localFinite)
    eps := Sum.elim u.eps v.eps ∘ e.symm
    pos := by
      intro i
      simp only [Function.comp_apply]
      cases e.symm i
      · exact u.pos _
      · exact v.pos _ }
  refine ⟨w,fun Y h => ⟨fun i p hp => ?_,fun i p hp => ?_⟩⟩
  · have H := h (e (.inl i))
    simp [w] at H
    exact lower (u.pos i) (le_max_left _ _) (H p hp)
  · have H := h (e (.inr i))
    simp [w] at H
    exact lower (v.pos i) (le_max_right _ _) (H p hp)

lemma preserves {K : Set (R n)} (hK : IsCompact K) {X : R n → R q}
    (hX : OnPatch K X) (h : ∀ x ∈ K, Function.Injective (fderiv ℝ X x)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Y : R n → R q, OnPatch K Y →
      ∀ x ∈ K, ‖jet 1 X x - jet 1 Y x‖ < ε → Function.Injective (fderiv ℝ Y x) := by
  have hc : ContinuousOn (fderiv ℝ X) K := fun x hx =>
    ((hX ⟨x,hx⟩).continuousAt_fderiv (by simp)).continuousWithinAt
  have hi : fderiv ℝ X '' K ⊆ {f : R n →L[ℝ] R q | Function.Injective f} := by
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  obtain ⟨ε,hε,he⟩ := (hK.image_of_continuousOn hc).exists_thickening_subset_open
    ContinuousLinearMap.isOpen_injective hi
  refine ⟨ε,hε,fun Y hY x hx H => he (Metric.mem_thickening_iff.mpr ⟨_,⟨x,hx,rfl⟩,?_⟩)⟩
  have h₁ := hX ⟨x,hx⟩
  have h₂ := hY ⟨x,hx⟩
  rw [dist_comm,dist_eq_norm,← fderiv_sub (h₁.differentiableAt (by simp))
    (h₂.differentiableAt (by simp)),← norm_iteratedFDeriv_one,
    iteratedFDeriv_sub_apply (h₁.of_le (by simp)) (h₂.of_le (by simp))]
  exact (pi_norm_lt_iff hε).mp H ⟨1,by decide⟩

variable [IsManifold 𝓘(ℝ, R n) ∞ M]

theorem immersion_open (C : Cover n M) {X : M → R q} (h : Immersion n X) :
    ∃ w : Window n M, ∀ Y, SmoothMap n Y → Close w (localMap X) (localMap Y) → Immersion n Y := by
  have hd (i) : ∀ x ∈ (C.chart i).val '' C.K i, Function.Injective
      (fderiv ℝ (localMap X (C.chart i)) x) := by
    rintro _ ⟨y,hy,rfl⟩
    exact h.2 _ _ ((C.chart i).val.map_source (C.small_inside i hy))
  choose ε hp he using fun i => preserves (C.compact_image i) (C.patch_image h.1 i) (hd i)
  refine ⟨C.window 1 ε hp,fun Y hY H => ⟨hY,?_⟩⟩
  intro c x hx
  obtain ⟨i,hi⟩ := C.covers (c.val.symm x)
  have ho : x ∈ overlap c (C.chart i) := ⟨hx,C.small_inside i (interior_subset hi)⟩
  rw [deriv_change ho hY]
  exact (he i _ (C.patch_image hY i) _ ⟨_,interior_subset hi,rfl⟩
    (H _ _ (interior_subset hi))).comp (change_injective ho)

end Gromov.Rigidity
end
