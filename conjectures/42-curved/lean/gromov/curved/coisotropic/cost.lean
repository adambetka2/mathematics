module

public import gromov.curved.coisotropic.jump

@[expose] public section

/-! The entire joint kernel costs k(r+k) independent restrictions when the covector is held fixed. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coisotropic

open Ambient Ambient.Adapter Matrix MvPolynomial LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {b c : Sym n K} {t : SymSlot n} {A : Adapter p ν}

variable {d : ℕ}

def measure {σ : Type} [Fintype σ] (U : Submodule K (σ → K)) (S : Submodule K (ν → K)) :
    Matrix ν σ K →ₗ[K] (U →ₗ[K] ((ν → K) ⧸ S)) where
  toFun := fun N => S.mkQ.comp (N.mulVecLin.comp U.subtype)
  map_add' := by intros; refine LinearMap.ext fun _ => ?_; simp
  map_smul' := by intros; refine LinearMap.ext fun _ => ?_; simp

omit [CharZero K] [Fintype ν] in
lemma onto {σ : Type} [Fintype σ] (U : Submodule K (σ → K)) (S : Submodule K (ν → K)) :
    Function.Surjective (measure U S) := by
  classical
  intro z
  obtain ⟨R,hR⟩ := S.mkQ.exists_rightInverse_of_surjective (range_eq_top.mpr S.mkQ_surjective)
  obtain ⟨D,hD⟩ := (R.comp z).exists_extend
  obtain ⟨B,hB⟩ := (Matrix.toLin' (R := K) (m := ν) (n := σ)).surjective D
  refine ⟨B,LinearMap.ext fun x => ?_⟩
  have he : B *ᵥ x.val = D x.val := LinearMap.congr_fun hB x.val
  have hd : D x.val = R (z x) := LinearMap.congr_fun hD x
  change S.mkQ (B *ᵥ x.val) = z x
  rw [he,hd]
  exact LinearMap.congr_fun hR _

theorem cost (hq : slots n ≤ q) (hm : FixedBudget d A.mat ξ) (hξ : ξ ≠ 0) :
    nullity (A.B ξ) * (q - slots n + nullity (A.B ξ)) ≤ d := by
  let U := ker (A.B ξ).mulVecLin
  let S := range (restrictedMap A.mat ξ)
  obtain ⟨obs,ho⟩ := hm
  have hc (N) (he : obs N = 0) : measure U S N ∈ (⊥ : Submodule K _) := by
    obtain ⟨δ,hδ,hd⟩ := ho N he
    rw [Submodule.mem_bot]
    apply LinearMap.ext
    intro x
    obtain ⟨h₁,h₂⟩ := A.separate _ x.property
    change S.mkQ (N *ᵥ x.val) = 0
    rw [differentiate δ hδ x.val h₁]
    exact (Submodule.Quotient.mk_eq_zero S).mpr ⟨⟨_,(rankTangent_change h₂ δ hd).1⟩,rfl⟩
  have he := output_bound obs _ (onto U S) _ hc
  rw [finrank_bot,add_zero,finrank_linearMap] at he
  let f : U →ₗ[K] ker (restrictedMap A.mat ξ) :=
    (U.subtype.codRestrict (ker (Adapter.contract ξ))
      (fun x => (A.separate _ x.property).2)).codRestrict _ (fun x => (A.separate _ x.property).1)
  have hi : Function.Injective f := fun x y h => Subtype.ext
    (congrArg (fun z : ker (restrictedMap A.mat ξ) => z.val.val) h)
  have hh := finrank_le_finrank_of_injective hi
  have hr := (restrictedMap A.mat ξ).finrank_range_add_finrank_ker
  have ht := S.finrank_quotient_add_finrank
  rw [finrank_pi] at ht
  have := A.count
  have h := ker_size hξ
  change finrank K S + _ = _ at hr
  rw [← hr] at h
  change finrank K U * (q - slots n + finrank K U) ≤ d
  exact (Nat.mul_le_mul_left _ (by omega)).trans he

end Gromov.Curved.Conormal.Coisotropic
end
