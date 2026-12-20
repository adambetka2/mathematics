module

public import gromov.curved.pencil.loss

@[expose] public section

/-! The dimension of the kernel is still exactly two one place beyond the equality case. Compatible motions lose at most a line. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Pencil

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

structure Almost (M : Matrix ν (SymSlot n) K) (ξ : Fin n → K)
    (b c : Sym n K) (t : SymSlot n) (budget : ℕ := n) : Prop where
  pair : Pairing M ξ b c t
  second : Adapter.contract ξ c = 0
  ne : ξ ≠ 0
  cost : 2 * (Fintype.card ν + n + 2) = 2 * slots n + (budget-1)
  fixed : FixedBudget budget M ξ

lemma Almost.constraint (h : Almost M ξ b c t budget) {B : Matrix ν (SymSlot n) K}
    (δ : Derivation ℚ K K) (hδ : ∀ i j, δ (M i j) = B i j)
    (hd : ∀ i, δ (ξ i) = 0) : Compatible M ξ b c B = 0 := by
  let S := imageS M ξ
  have hu (z : Sym n K) (hm : M *ᵥ z = 0) (hz : Adapter.contract ξ z = 0) :
      S.mkQ (B *ᵥ z) = 0 := by
    rw [differentiate δ hδ z hm]
    exact (Submodule.Quotient.mk_eq_zero S).mpr ⟨⟨_,(rankTangent_change hz δ hd).1⟩,rfl⟩
  exact Prod.ext (hu b h.pair.first h.pair.ker) (hu c h.pair.second h.second)

lemma Almost.sizes (h : Almost M ξ b c t budget) :
    2 * finrank K ((ν → K) ⧸ imageS M ξ) = budget-1 ∧
    finrank K (LinearMap.ker (restrictedMap M ξ)) = 2 := by
  let S := imageS M ξ
  obtain ⟨obs,ho⟩ := h.fixed
  have hh (B : Matrix ν (SymSlot n) K) (hB : obs B = 0) :
      outputs b c S S B ∈ (⊥ : Submodule K _) := by
    obtain ⟨δ,hδ,hd⟩ := ho B hB
    exact (Submodule.mem_bot _).mpr (h.constraint δ hδ hd)
  have hb := output_bound obs _ (outputs_onto h.pair.pivot h.pair.zero h.pair.live S S) _ hh
  rw [finrank_bot,add_zero,finrank_prod] at hb
  have ha : finrank K S + 2 ≤ finrank K (LinearMap.ker (Adapter.contract ξ)) :=
    two_loss (restrictedMap M ξ) ⟨b,h.pair.ker⟩ ⟨c,h.second⟩
      (fun he => h.pair.live (congrArg Subtype.val he))
      (fun a he => h.pair.independent a (congrArg Subtype.val he)) h.pair.first h.pair.second
  have hs := S.finrank_quotient_add_finrank
  rw [finrank_pi] at hs
  have := ker_size h.ne
  have hc := h.cost
  have hr := (restrictedMap M ξ).finrank_range_add_finrank_ker
  change finrank K S + _ = _ at hr
  change 2 * finrank K ((ν → K) ⧸ S) = budget-1 ∧ _
  have h2 : 2 ≤ finrank K (LinearMap.ker (restrictedMap M ξ)) := by
    rw [← hr] at ha
    exact Nat.le_of_add_le_add_left ha
  have ar (m k l s d j r a : ℕ) (e₁ : k+k ≤ a+1) (e₂ : k+j = m)
      (e₃ : l+d=s) (e₄ : 2*(m+l+2)=2*s+a) (e₅ : j+r=d) (e₆ : 2 ≤ r) :
      2*k = a ∧ r=2 := by omega
  have hn : budget ≤ budget - 1 + 1 := by omega
  exact ar _ _ _ _ _ _ _ _ (hb.trans hn) hs this hc hr h2

theorem Almost.span (h : Almost M ξ b c t budget) (z : Sym n K)
    (hz : Adapter.contract ξ z = 0) (hm : M *ᵥ z = 0) :
    ∃ a d : K, a • b + d • c = z := by
  let L := LinearMap.ker (restrictedMap M ξ)
  let x : L := ⟨⟨b,h.pair.ker⟩,h.pair.first⟩
  let y : L := ⟨⟨c,h.second⟩,h.pair.second⟩
  let w : L := ⟨⟨z,hz⟩,hm⟩
  obtain ⟨a,d,he⟩ := pair_spans (K := K) x y w h.sizes.2
    (fun he => h.pair.live (congrArg (fun z : L => z.val.val) he))
    (fun r he => h.pair.independent r (congrArg (fun z : L => z.val.val) he))
  exact ⟨a,d,congrArg (fun z : L => z.val.val) he⟩


variable {E : Type} [AddCommGroup E] [Module K E] [Module.Finite K E]

theorem Almost.combo (h : Almost M ξ b c t budget) (obs : E →ₗ[K] (Fin budget → K))
    (L : E →ₗ[K] Matrix ν (SymSlot n) K) (hs : Function.Surjective L)
    (ho : ∀ e, obs e = 0 → ∃ δ : Derivation ℚ K K,
      (∀ i j, δ (M i j) = L e i j) ∧ (∀ i, δ (ξ i) = 0)) :
    Combo (LinearMap.ker ((Compatible M ξ b c).comp L)) (LinearMap.ker obs) := by
  apply two_changes
  · exact (outputs_onto h.pair.pivot h.pair.zero h.pair.live _ _).comp hs
  · intro z hz
    obtain ⟨δ,hδ,hd⟩ := ho z hz
    exact h.constraint δ hδ hd
  rw [finrank_prod,← two_mul,h.sizes.1]
  omega

theorem Almost.realize (h : Almost M ξ b c t budget) (B C : Matrix ν (SymSlot n) K)
    (hB : Compatible M ξ b c B = 0) (hC : Compatible M ξ b c C = 0) :
    ∃ (x y : K) (δ : Derivation ℚ K K), (x ≠ 0 ∨ y ≠ 0) ∧
      rate δ M = x • B + y • C ∧ (∀ i, δ (ξ i) = 0) := by
  obtain ⟨obs,ho⟩ := h.fixed
  obtain ⟨x,y,hxy,he⟩ := h.combo obs LinearMap.id Function.surjective_id ho B hB C hC
  obtain ⟨δ,hδ,hd⟩ := ho _ he
  exact ⟨x,y,δ,hxy,Matrix.ext hδ,hd⟩

end Gromov.Curved.Conormal.Pencil
end
