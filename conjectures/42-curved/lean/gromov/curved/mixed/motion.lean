module

public import gromov.curved.mixed.gap

@[expose] public section

/-! Move both kernel vectors modulo their span with two spare restrictions. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open Gromov.Curved.Conormal.Pencil (ShiftPair)

omit [Fintype ν] in
lemma Gap.drift_of (h : Gap M ξ b c t) (δ : Derivation ℚ K K)
    (hd : ∀ i, δ (ξ i) = 0) {w y : Sym n K} (hw : Adapter.contract ξ w = 0)
    (hz : M *ᵥ w = 0) (hy : Adapter.contract ξ y = 0)
    (he : rate δ M *ᵥ w = M *ᵥ y) : drift b c ((fun i => -δ (w i)) - y) := by
  apply h.span
  · rw [map_sub,(rankTangent_change hw δ hd).1,hy,sub_self]
  · rw [mulVec_sub,← he,differentiate (B := rate δ M) δ (fun _ _ => rfl) w hz,sub_self]


omit [Fintype ν] in
lemma Gap.make (h : Gap M ξ b c t) (y z : Sym n K)
    (hy : Adapter.contract ξ y = 0) (hz : Adapter.contract ξ z = 0) :
    ∃ B : Matrix ν (SymSlot n) K, (∀ w, B *ᵥ w ∈ imageS M ξ) ∧
      B *ᵥ b = M *ᵥ y ∧ B *ᵥ c = M *ᵥ z := by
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
  refine ⟨D,ha,?_,?_⟩
  · rw [hd,hb,show π y = ⟨y,hy⟩ from LinearMap.congr_fun hπ ⟨y,hy⟩]
    rfl
  · rw [hd,hc,show π z = ⟨z,hz⟩ from LinearMap.congr_fun hπ ⟨z,hz⟩]
    rfl

theorem Gap.move (h : Gap M ξ b c t) (y z u v r s : Sym n K)
    (hy : Adapter.contract ξ y = 0) (hz : Adapter.contract ξ z = 0)
    (hu : Adapter.contract ξ u = 0) (hv : Adapter.contract ξ v = 0)
    (hr : Adapter.contract ξ r = 0) (hs : Adapter.contract ξ s = 0) :
    ∃ a d e : K, (a ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0) ∧ ShiftPair M ξ b c (a • y + d • u + e • r) (a • z + d • v + e • s) := by
  obtain ⟨B,hB,hb,hc⟩ := h.make y z hy hz
  obtain ⟨C,hC,hb',hc'⟩ := h.make u v hu hv
  obtain ⟨E,hE,hb'',hc''⟩ := h.make r s hr hs
  have he (D : Matrix ν (SymSlot n) K) (hd : ∀ w, D *ᵥ w ∈ imageS M ξ) :
      Compatible M ξ b c D = 0 :=
    Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr (hd b)) ((Submodule.Quotient.mk_eq_zero _).mpr (hd c))
  obtain ⟨a,d,e,δ,hn,hD,hi⟩ := h.realize B C E (he B hB) (he C hC) (he E hE)
  refine ⟨a,d,e,hn,δ,hi,fun w => ?_,h.drift_of δ hi h.pair.ker h.pair.first ?_ ?_,
    h.drift_of δ hi h.second h.pair.second ?_ ?_⟩
  · simp only [hD,add_mulVec,smul_mulVec]
    exact (imageS M ξ).add_mem ((imageS M ξ).add_mem ((imageS M ξ).smul_mem _ (hB w))
      ((imageS M ξ).smul_mem _ (hC w))) ((imageS M ξ).smul_mem _ (hE w))
  · simp [hy,hu,hr]
  · simp only [hD,add_mulVec,smul_mulVec,hb,hb',hb'',mulVec_add,mulVec_smul]
  · simp [hz,hv,hs]
  · simp only [hD,add_mulVec,smul_mulVec,hc,hc',hc'',mulVec_add,mulVec_smul]

end Gromov.Curved.Conormal.Mixed
end
