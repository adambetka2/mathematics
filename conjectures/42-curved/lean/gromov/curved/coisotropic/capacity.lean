module

public import gromov.curved.quadratic.vertical

@[expose] public section

/-! A singular stack with surplus rows cannot be made surjective by adding just one direction. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coisotropic

open Matrix LinearMap Module
variable {σ κ ν K : Type} [Fintype σ] [Fintype κ] [Fintype ν] [Field K]

open Classical in
theorem capacity {M : Matrix (κ ⊕ ν) σ K} (hu : UpperOnto M)
    (hs : Fintype.card σ < Fintype.card κ + Fintype.card ν)
    {b : σ → K} (hb : M *ᵥ b = 0) (hn : b ≠ 0)
    {w : κ ⊕ ν → K} {e : K} (he : e ≠ 0)
    (hl : ∀ l : ν, ∃ a : K, e • Pi.single (.inr l) (1 : K) - a • w ∈ range M.mulVecLin) :
    False := by
  let W := range M.mulVecLin ⊔ K ∙ w
  have hw (l : ν) : Pi.single (.inr l) (1 : K) ∈ W := by
    obtain ⟨a,ha⟩ := hl l
    have hh := Submodule.add_mem_sup ha (Submodule.smul_mem (K ∙ w) a
      (Submodule.mem_span_singleton_self w))
    rw [sub_add_cancel] at hh
    simpa only [inv_smul_smul₀ he] using W.smul_mem e⁻¹ hh
  have ht : W = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨z,hz⟩ := hu (fun i => y (.inl i))
    let u := fun l => y (.inr l) - (M *ᵥ z) (.inr l)
    have h₁ : M *ᵥ z ∈ W := (le_sup_left : range M.mulVecLin ≤ W) ⟨z,rfl⟩
    have h₂ := W.add_mem h₁ (W.sum_mem fun l (_ : l ∈ Finset.univ) => W.smul_mem (u l) (hw l))
    have hh : M *ᵥ z + ∑ l, u l • Pi.single (.inr l) (1 : K) = y := by
      funext i
      rcases i with i|l
      · simp [Finset.sum_apply,hz]
      simp [Pi.single_apply,Finset.sum_apply,u,mul_ite]
    rwa [hh] at h₂
  have hm := one_loss M.mulVecLin b hn hb
  have hh := Submodule.finrank_add_le_finrank_add_finrank (range M.mulVecLin) (K ∙ w)
  have hc : finrank K (K ∙ w) ≤ 1 := by
    simpa using finrank_span_le_card (R := K) ({w} : Set (κ ⊕ ν → K))
  change finrank K W ≤ _ at hh
  rw [ht,finrank_top,finrank_pi,Fintype.card_sum] at hh
  rw [finrank_pi] at hm
  omega

end Gromov.Curved.Conormal.Coisotropic
end
