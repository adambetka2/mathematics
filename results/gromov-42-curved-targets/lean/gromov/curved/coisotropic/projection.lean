module

public import gromov.curved.coisotropic.capacity

@[expose] public section

/-! Choose coordinate projections on a kernel. A surviving determinant and a lower bound on nullity make them coordinates before specialization as well. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coisotropic

open Matrix LinearMap Module
variable {σ ι R K L : Type} [CommRing R] [Field K] [Field L]
    [Fintype σ] [DecidableEq σ] [Fintype ι] {d : ℕ}

omit [DecidableEq σ] in
lemma coordinates (S : Submodule K (σ → K)) (hd : finrank K S = d) :
    ∃ r : Fin d → σ, ∀ z ∈ S, (∀ i, z (r i) = 0) → z = 0 := by
  let e := LinearEquiv.ofFinrankEq (R := K) (Fin d → K) S
    (by rw [finrank_pi,Fintype.card_fin,hd])
  let D := S.subtype.comp e.toLinearMap
  let N := LinearMap.toMatrix' D
  have he (z) : N *ᵥ z = (e z).val := LinearMap.toMatrix'_mulVec D z
  have hi : Function.Injective N.mulVec := by
    intro x y h
    rw [he,he] at h
    exact e.injective (Subtype.ext h)
  obtain ⟨r,hr⟩ := select_rows _ hi
  refine ⟨r,fun z hz h => ?_⟩
  let v : S := ⟨z,hz⟩
  have hg : Function.Injective (N.submatrix r _root_.id).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hr))
  have hh : e.symm v = 0 := by
    apply hg
    rw [mulVec_zero]
    funext j
    change (N *ᵥ (e.symm v)) (r j) = 0
    rw [he,e.apply_symm_apply]
    exact h j
  have h0 : v = 0 := e.symm.injective (by rw [hh,map_zero])
  exact congrArg Subtype.val h0

def complete (B : Matrix ι σ R) (r : Fin d → σ) : Matrix (ι ⊕ Fin d) σ R :=
  Matrix.of (Sum.elim B (fun i => Pi.single (r i) 1))

omit [Fintype ι] in
lemma up (B : Matrix ι σ R) (r : Fin d → σ) (ψ : R →+* K) (z : σ → K) (i : ι) :
    ((complete B r).map ψ *ᵥ z) (.inl i) = (B.map ψ *ᵥ z) i := rfl

omit [Fintype ι] in
lemma down (B : Matrix ι σ R) (r : Fin d → σ) (ψ : R →+* K) (z : σ → K) (j : Fin d) :
    ((complete B r).map ψ *ᵥ z) (.inr j) = z (r j) := by
  change (∑ i, ψ ((Pi.single (r j) 1 : σ → R) i) * z i) = _
  simp [Pi.single_apply,apply_ite ψ,ite_mul]

def chart (B : Matrix ι σ R) (r : Fin d → σ) (s : σ → ι ⊕ Fin d) :=
  (complete B r).submatrix s _root_.id

abbrev nullity (M : Matrix ι σ K) := finrank K (ker M.mulVecLin)

theorem choose_chart (B : Matrix ι σ R) (ψ : R →+* K) (hd : nullity (B.map ψ) = d) :
    ∃ (r : Fin d → σ) (s : σ → ι ⊕ Fin d), ψ (chart B r s).det ≠ 0 := by
  obtain ⟨r,hr⟩ := coordinates _ hd
  have hi : Function.Injective ((complete B r).map ψ).mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    refine hr z ?_ (fun j => ?_)
    · exact funext fun i => congrFun hz (.inl i)
    · rw [← down B r ψ z j]
      exact congrFun hz (.inr j)
  obtain ⟨s,hs⟩ := select_rows _ hi
  exact ⟨r,s,by rw [RingHom.map_det]; exact hs⟩

omit [Fintype ι] in
lemma prescribe {B : Matrix ι σ R} {r : Fin d → σ} {s : σ → ι ⊕ Fin d}
    {ψ : R →+* K} (hd : d ≤ nullity (B.map ψ)) (hs : ψ (chart B r s).det ≠ 0)
    (v : Fin d → K) : ∃ z, B.map ψ *ᵥ z = 0 ∧ ∀ j, z (r j) = v j := by
  let S := ker (B.map ψ).mulVecLin
  let D := (LinearMap.funLeft K K r).comp S.subtype
  have hi : Function.Injective D := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    apply Subtype.ext
    rw [RingHom.map_det] at hs
    apply Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hs))
    change _ = _ *ᵥ (0 : σ → K)
    rw [mulVec_zero]
    funext i
    change ((complete B r).map ψ *ᵥ z.val) (s i) = 0
    cases s i with
    | inl a => exact congrFun (show B.map ψ *ᵥ z.val = 0 from z.property) a
    | inr j => rw [down]; exact congrFun hz j
  have ht : Function.Surjective D := by
    apply range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (D.range.finrank_le)
    rw [finrank_range_of_inj hi,finrank_pi,Fintype.card_fin]
    exact hd
  obtain ⟨z,hz⟩ := ht v
  exact ⟨z.val,z.property,fun j => congrFun hz j⟩

end Gromov.Curved.Conormal.Coisotropic
end
