module

public import gromov.curved.many.loss

@[expose] public section

/-! Keep all remaining conditions after charging for two independent kernel vectors. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Many

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget loss : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

structure Room (M : Matrix ν (SymSlot n) K) (ξ : Fin n → K)
    (b c : Sym n K) (t : SymSlot n) (loss : ℕ) : Prop where
  pair : Pairing M ξ b c t
  second : Adapter.contract ξ c = 0
  ne : ξ ≠ 0
  sizes : n ≤ 2 * finrank K ((ν → K) ⧸ imageS M ξ) + loss ∧
    finrank K (LinearMap.ker (restrictedMap M ξ)) = 2
  fixed : FixedBudget n M ξ

theorem room {A : Adapter p ν} (hq : slots n < q) (h2 : n + 2 * slots n ≤ 2 * (q+2) + loss)
    (h3 : n < 3 * (q - slots n + 3))
    (h : Pairing A.mat ξ b c t) (hc : Adapter.contract ξ c = 0)
    (hz : ξ ≠ 0) (hf : FixedBudget n A.mat ξ) : Room A.mat ξ b c t loss := by
  let U := LinearMap.ker (restrictedMap A.mat ξ)
  let W := LinearMap.ker (A.B ξ).mulVecLin
  have hh : finrank K W ≤ 2 := by
    by_contra! h4
    have hu : 3 * (q - slots n + 3) ≤ n :=
      (Nat.mul_le_mul h4 (Nat.add_le_add_left h4 _)).trans (Coisotropic.cost hq.le hf hz)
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
  change n ≤ 2 * finrank K ((ν → K) ⧸ S) + loss ∧ finrank K U = 2
  omega

omit [Fintype ν] in
lemma Room.constraint (h : Room M ξ b c t loss) {B : Matrix ν (SymSlot n) K}
    (δ : Derivation ℚ K K) (hδ : ∀ i j, δ (M i j) = B i j)
    (hd : ∀ i, δ (ξ i) = 0) : Compatible M ξ b c B = 0 := by
  let S := imageS M ξ
  have hu (z : Sym n K) (hm : M *ᵥ z = 0) (hz : Adapter.contract ξ z = 0) :
      S.mkQ (B *ᵥ z) = 0 := by
    rw [differentiate δ hδ z hm]
    exact (Submodule.Quotient.mk_eq_zero S).mpr ⟨⟨_,(rankTangent_change hz δ hd).1⟩,rfl⟩
  exact Prod.ext (hu b h.pair.first h.pair.ker) (hu c h.pair.second h.second)

omit [Fintype ν] in
theorem Room.span (h : Room M ξ b c t loss) (z : Sym n K)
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

omit [Module.Finite K E] in
theorem Room.count (h : Room M ξ b c t loss) (obs : E →ₗ[K] (Fin n → K))
    (L : E →ₗ[K] Matrix ν (SymSlot n) K) (hs : Function.Surjective L)
    (ho : ∀ e, obs e = 0 → ∃ δ : Derivation ℚ K K,
      (∀ i j, δ (M i j) = L e i j) ∧ (∀ i, δ (ξ i) = 0))
    {T : Type} [AddCommGroup T] [Module K T] (P : T →ₗ[K] E)
    (hp : ∀ x, Compatible M ξ b c (L (P x)) = 0) :
    finrank K (range (obs.comp P)) ≤ loss := by
  apply cost obs ((Compatible M ξ b c).comp L)
  · exact (outputs_onto h.pair.pivot h.pair.zero h.pair.live _ _).comp hs
  · intro z hz
    obtain ⟨δ,hδ,hd⟩ := ho z hz
    exact h.constraint δ hδ hd
  · rw [finrank_prod,← two_mul]
    exact h.sizes.1
  rintro _ ⟨x,rfl⟩
  exact hp x

theorem Room.transfer (h : Room M ξ b c t loss)
    {V : Type} [AddCommGroup V] [Module K V] (f : E →ₗ[K] V)
    (S : Submodule K V) [Module.Finite K S] (P : E →ₗ[K] Matrix ν (SymSlot n) K)
    (hp : ∀ x, Compatible M ξ b c (P x) = 0)
    (hs : ∀ x (δ : Derivation ℚ K K), rate δ M = P x → (∀ i, δ (ξ i) = 0) → f x ∈ S) :
    finrank K (range f) ≤ finrank K S + loss := by
  obtain ⟨obs,ho⟩ := h.fixed
  apply bound _ (h.count obs LinearMap.id Function.surjective_id ho P hp) f S
  intro x hx
  obtain ⟨δ,hδ,hi⟩ := ho _ hx
  exact hs x δ (Matrix.ext hδ) hi

end Gromov.Curved.Conormal.Many
end
