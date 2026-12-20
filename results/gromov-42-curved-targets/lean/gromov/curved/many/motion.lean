module

public import gromov.curved.many.room

@[expose] public section

/-! Move one member of the pair at a time. A dual vector chooses the column and the image of the motion stays inside the restricted image. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Many

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget loss : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open Gromov.Curved.Conormal.Pencil (ShiftPair)

omit [Fintype ν] in
lemma Room.drift_of (h : Room M ξ b c t loss) (δ : Derivation ℚ K K)
    (hd : ∀ i, δ (ξ i) = 0) {w y : Sym n K} (hw : Adapter.contract ξ w = 0)
    (hz : M *ᵥ w = 0) (hy : Adapter.contract ξ y = 0)
    (he : rate δ M *ᵥ w = M *ᵥ y) : drift b c ((fun i => -δ (w i)) - y) := by
  apply h.span
  · rw [map_sub,(rankTangent_change hw δ hd).1,hy,sub_self]
  · rw [mulVec_sub,← he,differentiate (B := rate δ M) δ (fun _ _ => rfl) w hz,sub_self]



abbrev Source (ξ : Vec n K) := LinearMap.ker (Adapter.contract ξ)

omit [Fintype ν] in
lemma Room.dual (h : Room M ξ b c t loss) (u v : K) :
    ∃ r : Sym n K, r ⬝ᵥ b = u ∧ r ⬝ᵥ c = v := by
  obtain ⟨B,hb,hc⟩ := independent_change h.pair.pivot h.pair.zero h.pair.live
    (fun _ : Unit => u) (fun _ : Unit => v)
  exact ⟨B (),congrFun hb (),congrFun hc ()⟩

theorem Room.motion (h : Room M ξ b c t loss)
    {V : Type} [AddCommGroup V] [Module K V] (f : Source ξ →ₗ[K] V)
    (S : Submodule K V) [Module.Finite K S] (u v : K)
    (hs : ∀ x : Source ξ, ShiftPair M ξ b c (u • x.val) (v • x.val) → f x ∈ S) :
    finrank K (range f) ≤ finrank K S + loss := by
  obtain ⟨r,hb,hc⟩ := h.dual u v
  let P : Source ξ →ₗ[K] Matrix ν (SymSlot n) K := {
    toFun := fun x => Matrix.of fun i j => (M *ᵥ x.val) i * r j
    map_add' := by intro x y; ext i j; simp [mulVec_add,add_mul]
    map_smul' := by intro a x; ext i j; simp [mulVec_smul,mul_assoc] }
  have he (x : Source ξ) (z : Sym n K) : P x *ᵥ z = M *ᵥ ((r ⬝ᵥ z) • x.val) := by
    funext i
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
    exact smul_dotProduct ((M *ᵥ x.val) i) r z
  have hm (x : Source ξ) (z : Sym n K) : P x *ᵥ z ∈ imageS M ξ :=
    ⟨(r ⬝ᵥ z) • x,(he x z).symm⟩
  apply h.transfer f S P
  · intro x
    exact Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr (hm x b))
      ((Submodule.Quotient.mk_eq_zero _).mpr (hm x c))
  intro x δ hd hi
  refine hs x ⟨δ,hi,by rw [hd]; exact hm x,
    h.drift_of δ hi h.pair.ker h.pair.first ((Source ξ).smul_mem _ x.property) ?_,
    h.drift_of δ hi h.second h.pair.second ((Source ξ).smul_mem _ x.property) ?_⟩
  · rw [hd,he,hb]
  · rw [hd,he,hc]

end Gromov.Curved.Conormal.Many
end
