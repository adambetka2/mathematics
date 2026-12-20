module

public import gromov.curved.conormal_count

@[expose] public section

/-! Simultaneously vary the distinguished characteristic vector and all remaining directions of the normal kernel. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

open Matrix Module
variable {σ ι ν κ R K : Type} [CommRing R] [Field K] [Fintype σ] [DecidableEq σ]


open LinearMap
variable [Fintype ν] {b : σ → K} {t : σ} {M : Matrix ν σ K}

def rest (M : Matrix ν σ K) (t : σ) : Submodule K (σ → K) :=
  ker M.mulVecLin ⊓ ker (LinearMap.proj t)

def restrictions (b : σ → K) (L : Submodule K (σ → K)) (S T : Submodule K (ν → K)) :
    Matrix ν σ K →ₗ[K] ((ν → K) ⧸ S) × (L →ₗ[K] ((ν → K) ⧸ T)) where
  toFun := fun B => (S.mkQ (B *ᵥ b),T.mkQ.comp (B.mulVecLin.comp L.subtype))
  map_add' := by intros; refine Prod.ext ?_ (LinearMap.ext fun _ => ?_) <;> simp [add_mulVec]
  map_smul' := by intros; refine Prod.ext ?_ (LinearMap.ext fun _ => ?_) <;> simp [smul_mulVec]

omit [DecidableEq σ] [Fintype ν] in
lemma restrictions_onto (hb : b t ≠ 0) (S T : Submodule K (ν → K)) :
    Function.Surjective (restrictions b (rest M t) S T) := by
  classical
  rintro ⟨y,z⟩
  obtain ⟨v,hv⟩ := S.mkQ_surjective y
  obtain ⟨R,hR⟩ := T.mkQ.exists_rightInverse_of_surjective (range_eq_top.mpr T.mkQ_surjective)
  obtain ⟨A,hA⟩ := (R.comp z).exists_extend
  let L := A + (LinearMap.proj t : (σ → K) →ₗ[K] K).smulRight ((b t)⁻¹ • (v - A b))
  obtain ⟨B,hB⟩ := (Matrix.toLin' (R := K) (m := ν) (n := σ)).surjective L
  have he (u) : B *ᵥ u = A u + u t • (b t)⁻¹ • (v - A b) := LinearMap.congr_fun hB u
  refine ⟨B,Prod.ext ?_ ?_⟩
  · change S.mkQ (B *ᵥ b) = y
    rw [he,smul_inv_smul₀ hb,add_sub_cancel,hv]
  · apply LinearMap.ext
    intro x
    have hu : x.val t = 0 := x.property.2
    have hx : A x.val = R (z x) := LinearMap.congr_fun hA x
    change T.mkQ (B *ᵥ x.val) = z x
    rw [he,hu,zero_smul,add_zero,hx]
    exact LinearMap.congr_fun hR (z x)

omit [DecidableEq σ] [Fintype ν] in
lemma rest_size (M : Matrix ν σ K) (t : σ) :
    finrank K (ker M.mulVecLin) ≤ finrank K (rest M t) + 1 := by
  let W := ker M.mulVecLin
  let L := (LinearMap.proj t : (σ → K) →ₗ[K] K).comp W.subtype
  let f : ker L →ₗ[K] rest M t :=
    (W.subtype.comp (ker L).subtype).codRestrict _ (fun u => ⟨u.val.property,u.property⟩)
  have he : Function.Injective f := fun u v h =>
    Subtype.ext (Subtype.ext (congrArg (fun w : rest M t => w.val) h))
  have := finrank_le_finrank_of_injective he
  have hr := (range L).finrank_le
  rw [finrank_self] at hr
  have h := L.finrank_range_add_finrank_ker
  change finrank K W ≤ _
  omega

variable [CharZero K]

omit [DecidableEq σ] in
theorem kernel_bound {d : ℕ} (hm : Budget d M) (hb : b t ≠ 0)
    (S : Submodule K (ν → K))
    (h : ∀ (δ : Derivation ℚ K K) (B : Matrix ν σ K),
      (∀ i j, δ (M i j) = B i j) → S.mkQ (B *ᵥ b) = 0) :
    finrank K ((ν → K) ⧸ S) +
      finrank K (rest M t) * finrank K ((ν → K) ⧸ range M.mulVecLin) ≤ d := by
  let T := range M.mulVecLin
  obtain ⟨obs,ho⟩ := hm
  have he (B) (hB : obs B = 0) :
      restrictions b (rest M t) S T B ∈ (⊥ : Submodule K _) := by
    obtain ⟨δ,hδ⟩ := ho B hB
    rw [Submodule.mem_bot]
    refine Prod.ext (h δ B hδ) (LinearMap.ext fun u => ?_)
    change T.mkQ (B *ᵥ u.val) = 0
    rw [differentiate δ hδ _ u.property.1]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
  have H := output_bound obs _ (restrictions_onto (M := M) hb S T) _ he
  rwa [finrank_bot,add_zero,finrank_prod,finrank_linearMap] at H

end Gromov.Curved.Conormal
end
