module

public import gromov.curved.mixed.loss

@[expose] public section

/-! In the next even dimension the joint kernel still has dimension two. Every triple of compatible proposals has a nonzero combination that lifts. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}


structure Gap (M : Matrix ν (SymSlot n) K) (ξ : Fin n → K)
    (b c : Sym n K) (t : SymSlot n) : Prop where
  pair : Pairing M ξ b c t
  second : Adapter.contract ξ c = 0
  ne : ξ ≠ 0
  sizes : n ≤ 2 * finrank K ((ν → K) ⧸ imageS M ξ) + 2 ∧
    finrank K (LinearMap.ker (restrictedMap M ξ)) = 2
  fixed : FixedBudget n M ξ

theorem gap {A : Adapter p ν} (hq : slots n < q) (h2 : n + 2 * slots n ≤ 2 * (q+2) + 2)
    (h : Pairing A.mat ξ b c t) (hc : Adapter.contract ξ c = 0)
    (hz : ξ ≠ 0) (hf : FixedBudget n A.mat ξ) : Gap A.mat ξ b c t := by
  let U := LinearMap.ker (restrictedMap A.mat ξ)
  let W := LinearMap.ker (A.B ξ).mulVecLin
  have hh : finrank K W ≤ 2 := by
    by_contra! h3
    have hu : 3 * (q - slots n + 3) ≤ n :=
      (Nat.mul_le_mul h3 (Nat.add_le_add_left h3 _)).trans (Coisotropic.cost hq.le hf hz)
    omega
  let f : U →ₗ[K] W :=
    ((LinearMap.ker (Adapter.contract ξ)).subtype.comp U.subtype).codRestrict W (by
      intro x
      have ha : Adapter.contract ξ x.val.val = 0 := x.val.property
      have hb : A.mat *ᵥ x.val.val = 0 := x.property
      change A.B ξ *ᵥ x.val.val = 0
      funext i
      rcases i with i|i
      · simp [A.left,ha]
      rw [A.right,hb]; rfl)
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun w : W => w.val) he))
  have hk := (finrank_le_finrank_of_injective hi).trans hh
  have hs := two_loss (restrictedMap A.mat ξ) ⟨b,h.ker⟩ ⟨c,hc⟩
    (fun he => h.live (congrArg Subtype.val he))
    (fun a he => h.independent a (congrArg Subtype.val he)) h.first h.second
  have hr := (restrictedMap A.mat ξ).finrank_range_add_finrank_ker
  let S := imageS A.mat ξ
  have he := S.finrank_quotient_add_finrank
  rw [finrank_pi] at he
  change finrank K S + 2 ≤ _ at hs
  change finrank K S + finrank K U = _ at hr
  have hc' := A.count
  have ht := ker_size hz
  rw [← hr] at ht hs
  refine ⟨h,hc,hz,?_,hf⟩
  change n ≤ 2 * finrank K ((ν → K) ⧸ S) + 2 ∧ finrank K U = 2
  omega

omit [Fintype ν] in
lemma Gap.constraint (h : Gap M ξ b c t) {B : Matrix ν (SymSlot n) K}
    (δ : Derivation ℚ K K) (hδ : ∀ i j, δ (M i j) = B i j)
    (hd : ∀ i, δ (ξ i) = 0) : Compatible M ξ b c B = 0 := by
  let S := imageS M ξ
  have hu (z : Sym n K) (hm : M *ᵥ z = 0) (hz : Adapter.contract ξ z = 0) :
      S.mkQ (B *ᵥ z) = 0 := by
    rw [differentiate δ hδ z hm]
    exact (Submodule.Quotient.mk_eq_zero S).mpr ⟨⟨_,(rankTangent_change hz δ hd).1⟩,rfl⟩
  exact Prod.ext (hu b h.pair.first h.pair.ker) (hu c h.pair.second h.second)

omit [Fintype ν] in
theorem Gap.span (h : Gap M ξ b c t) (z : Sym n K)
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

theorem Gap.combo (h : Gap M ξ b c t) (obs : E →ₗ[K] (Fin n → K))
    (L : E →ₗ[K] Matrix ν (SymSlot n) K) (hs : Function.Surjective L)
    (ho : ∀ e, obs e = 0 → ∃ δ : Derivation ℚ K K,
      (∀ i j, δ (M i j) = L e i j) ∧ (∀ i, δ (ξ i) = 0)) :
    Trio (LinearMap.ker ((Compatible M ξ b c).comp L)) (LinearMap.ker obs) := by
  apply three_changes
  · exact (outputs_onto h.pair.pivot h.pair.zero h.pair.live _ _).comp hs
  · intro z hz
    obtain ⟨δ,hδ,hd⟩ := ho z hz
    exact h.constraint δ hδ hd
  rw [finrank_prod,← two_mul]
  exact h.sizes.1

theorem Gap.realize (h : Gap M ξ b c t) (B C D : Matrix ν (SymSlot n) K)
    (hB : Compatible M ξ b c B = 0) (hC : Compatible M ξ b c C = 0) (hD : Compatible M ξ b c D = 0) :
    ∃ (x y z : K) (δ : Derivation ℚ K K), (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      rate δ M = x • B + y • C + z • D ∧ (∀ i, δ (ξ i) = 0) := by
  obtain ⟨obs,ho⟩ := h.fixed
  obtain ⟨x,y,z,hxy,he⟩ := h.combo obs LinearMap.id Function.surjective_id ho B hB C hC D hD
  obtain ⟨δ,hδ,hd⟩ := ho _ he
  exact ⟨x,y,z,δ,hxy,Matrix.ext hδ,hd⟩

end Gromov.Curved.Conormal.Mixed
end
