module

public import gromov.curved.slice.range

@[expose] public section

/-! At equality every matrix variation compatible with the joint kernel is realized with fixed covector. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Quadratic


open Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}


structure Tight (M : Matrix ν (SymSlot n) K) (ξ : Fin n → K)
    (b c : Sym n K) (t : SymSlot n) (budget : ℕ := n) : Prop where
  pair : Pairing M ξ b c t
  second : Adapter.contract ξ c = 0
  ne : ξ ≠ 0
  cost : 2 * (Fintype.card ν + n + 2) = 2 * slots n + budget
  fixed : FixedBudget budget M ξ

abbrev imageS (M : Matrix ν (SymSlot n) K) (ξ : Fin n → K) :=
  range (restrictedMap M ξ)

def Compatible (M : Matrix ν (SymSlot n) K) (ξ : Fin n → K) (b c : Sym n K) :=
  outputs b c (imageS M ξ) (imageS M ξ)

lemma Tight.constraint (h : Tight M ξ b c t budget) {B : Matrix ν (SymSlot n) K}
    (δ : Derivation ℚ K K) (hδ : ∀ i j, δ (M i j) = B i j)
    (hd : ∀ i, δ (ξ i) = 0) : Compatible M ξ b c B = 0 := by
  let S := imageS M ξ
  have hu (z : Sym n K) (hm : M *ᵥ z = 0) (hz : Adapter.contract ξ z = 0) :
      S.mkQ (B *ᵥ z) = 0 := by
    rw [differentiate δ hδ z hm]
    exact (Submodule.Quotient.mk_eq_zero S).mpr ⟨⟨_,(rankTangent_change hz δ hd).1⟩,rfl⟩
  exact Prod.ext (hu b h.pair.first h.pair.ker) (hu c h.pair.second h.second)

lemma Tight.sizes (h : Tight M ξ b c t budget) :
    2 * finrank K ((ν → K) ⧸ imageS M ξ) = budget ∧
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
  change 2 * finrank K ((ν → K) ⧸ S) = budget ∧ _
  have h2 : 2 ≤ finrank K (LinearMap.ker (restrictedMap M ξ)) := by
    rw [← hr] at ha
    exact Nat.le_of_add_le_add_left ha
  have ar (m k l s d j r a : ℕ) (e₁ : k+k ≤ a) (e₂ : k+j = m)
      (e₃ : l+d=s) (e₄ : 2*(m+l+2)=2*s+a) (e₅ : j+r=d) (e₆ : 2 ≤ r) :
      2*k = a ∧ r=2 := by omega
  exact ar _ _ _ _ _ _ _ _ hb hs this hc hr h2

variable {E : Type} [AddCommGroup E] [Module K E] [Module.Finite K E]

theorem Tight.saturate (h : Tight M ξ b c t budget) (obs : E →ₗ[K] (Fin budget → K))
    (L : E →ₗ[K] Matrix ν (SymSlot n) K) (hs : Function.Surjective L)
    (ho : ∀ e, obs e = 0 → ∃ δ : Derivation ℚ K K,
      (∀ i j, δ (M i j) = L e i j) ∧ (∀ i, δ (ξ i) = 0))
    (x : E) (hx : Compatible M ξ b c (L x) = 0) : obs x = 0 := by
  let g := (Compatible M ξ b c).comp L
  have hg : Function.Surjective g :=
    (outputs_onto h.pair.pivot h.pair.zero h.pair.live _ _).comp hs
  have he : LinearMap.ker obs ≤ LinearMap.ker g := by
    intro z hz
    obtain ⟨δ,hδ,hd⟩ := ho z hz
    exact h.constraint δ hδ hd
  have ht := Submodule.finrank_mono he
  have ha := obs.finrank_range_add_finrank_ker
  have hb := g.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hg,finrank_top,finrank_prod,← two_mul,h.sizes.1] at hb
  have hc := (range obs).finrank_le
  rw [finrank_pi,Fintype.card_fin] at hc
  change x ∈ LinearMap.ker obs
  rw [Submodule.eq_of_le_of_finrank_eq he (by omega)]
  exact hx

theorem Tight.realize (h : Tight M ξ b c t budget) (B : Matrix ν (SymSlot n) K)
    (hb : B *ᵥ b ∈ imageS M ξ) (hc : B *ᵥ c ∈ imageS M ξ) :
    ∃ δ : Derivation ℚ K K, (∀ i j, δ (M i j) = B i j) ∧ (∀ i, δ (ξ i) = 0) := by
  obtain ⟨obs,ho⟩ := h.fixed
  apply ho
  exact h.saturate obs LinearMap.id Function.surjective_id ho B
    (Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr hb) ((Submodule.Quotient.mk_eq_zero _).mpr hc))

omit [CharZero K] [Module.Finite K E] in
lemma pair_spans (x y w : E) (hd : finrank K E = 2)
    (hy : y ≠ 0) (hx : ∀ a : K, a • y ≠ x) :
    ∃ a b : K, a • x + b • y = w := by
  have hl : LinearIndependent K ![x,y] := by
    rw [linearIndependent_fin2]
    exact ⟨hy,hx⟩
  have hw : w ∈ Submodule.span K (Set.range ![x,y]) := by
    rw [hl.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin]; exact hd.symm)]
    trivial
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hw
  rw [Fin.sum_univ_two] at ha
  exact ⟨a 0,a 1,ha⟩

theorem Tight.span (h : Tight M ξ b c t budget) (z : Sym n K)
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

end Gromov.Curved.Conormal.Quadratic
end
