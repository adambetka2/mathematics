module

public import gromov.curved.quadratic.tight

@[expose] public section

/-! Vary either vector arbitrarily in the contraction kernel modulo their span, keeping the restricted image stationary. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Quadratic


open Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

def rate (δ : Derivation ℚ K K) (M : Matrix ν (SymSlot n) K) : Matrix ν (SymSlot n) K :=
  Matrix.of fun i j => δ (M i j)

def drift (b c y : Sym n K) := ∃ a d : K, a • b + d • c = y

lemma Tight.drift_of (h : Tight M ξ b c t budget) (δ : Derivation ℚ K K)
    (hd : ∀ i, δ (ξ i) = 0) {w y : Sym n K} (hw : Adapter.contract ξ w = 0)
    (hz : M *ᵥ w = 0) (hy : Adapter.contract ξ y = 0)
    (he : rate δ M *ᵥ w = M *ᵥ y) : drift b c ((fun i => -δ (w i)) - y) := by
  apply h.span
  · rw [map_sub,(rankTangent_change hw δ hd).1,hy,sub_self]
  · rw [mulVec_sub,← he,differentiate (B := rate δ M) δ (fun _ _ => rfl) w hz,sub_self]

theorem Tight.move (h : Tight M ξ b c t budget) (y z : Sym n K)
    (hy : Adapter.contract ξ y = 0) (hz : Adapter.contract ξ z = 0) :
    ∃ δ : Derivation ℚ K K, (∀ i, δ (ξ i) = 0) ∧
      (∀ w, rate δ M *ᵥ w ∈ imageS M ξ) ∧
      drift b c ((fun i => -δ (b i)) - y) ∧ drift b c ((fun i => -δ (c i)) - z) := by
  obtain ⟨B,hb,hc⟩ := independent_change h.pair.pivot h.pair.zero h.pair.live y z
  let u := LinearMap.ker (Adapter.contract ξ)
  obtain ⟨π,hπ⟩ := u.subtype.exists_leftInverse_of_injective (ker_eq_bot.mpr u.subtype_injective)
  let L := (restrictedMap M ξ).comp (π.comp B.mulVecLin)
  let D := LinearMap.toMatrix' L
  have hd (w) : D *ᵥ w = restrictedMap M ξ (π (B *ᵥ w)) := by
    unfold D
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have ha (w) : D *ᵥ w ∈ imageS M ξ := ⟨_,(hd w).symm⟩
  obtain ⟨δ,hδ,hi⟩ := h.realize D (ha b) (ha c)
  have hr : rate δ M = D := Matrix.ext hδ
  refine ⟨δ,hi,fun w => hr.symm ▸ ha w,h.drift_of δ hi h.pair.ker h.pair.first hy ?_,
    h.drift_of δ hi h.second h.pair.second hz ?_⟩
  · rw [hr,hd,hb,show π y = ⟨y,hy⟩ from LinearMap.congr_fun hπ ⟨y,hy⟩]
    rfl
  · rw [hr,hd,hc,show π z = ⟨z,hz⟩ from LinearMap.congr_fun hπ ⟨z,hz⟩]
    rfl

end Gromov.Curved.Conormal.Quadratic
end
