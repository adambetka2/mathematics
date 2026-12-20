module

public import gromov.curved.rank_tangent

@[expose] public section

/-! Count a family of lifts indexed by the image of b. All matrix outputs on b and those lifts can be prescribed jointly. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

open Matrix
variable {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} (A : Adapter p ν) {ξ : Fin n → K}
namespace Adapter

open LinearMap Module
variable {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}


abbrev Image (b : Sym n K) := range (vary b)

structure Family (M : Matrix ν (SymSlot n) K) (ξ : Fin n → K)
    (b : Sym n K) (t : SymSlot n) where
  pre : Image b →ₗ[K] (Fin n → K)
  row : Image b →ₗ[K] Sym n K
  source : ∀ u, contract (pre u) b = u.val
  target : ∀ u, contract ξ (row u) = u.val
  zero : ∀ u, row u t = 0
  rel : ∀ u, M *ᵥ row u = 0

omit [CharZero K] [Fintype ν] in
lemma Pairing.family (h : Pairing M ξ b c t) (hu : Lifts M ξ b) :
    Nonempty (Family M ξ b t) := by
  let V := Image b
  let C := (contract ξ).domRestrict (rest M t)
  have he : V ≤ range C := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨z,hz,hz'⟩ := hu x
    let w := z - (z t / b t) • b
    have hm : w ∈ rest M t := by
      exact ⟨show M *ᵥ w = 0 by simp [w,mulVec_sub,mulVec_smul,hz,h.first],
        show w t = 0 by simp [w,div_mul_cancel₀ _ h.pivot]⟩
    exact ⟨⟨w,hm⟩,show contract ξ w = contract x b by simp [w,hz',h.ker]⟩
  have inv {E : Type} [AddCommGroup E] [Module K E] (f : E →ₗ[K] (Fin n → K))
      (hs : V ≤ range f) : ∃ L : V →ₗ[K] E, ∀ u, f (L u) = u.val := by
    have hv : Function.Surjective f.rangeRestrict := by
      rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩
    obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective (range_eq_top.mpr hv)
    let i := Submodule.inclusion hs
    exact ⟨g.comp i,fun u => congrArg Subtype.val (LinearMap.congr_fun hg (i u))⟩
  obtain ⟨pre,hpre⟩ := inv (vary b) le_rfl
  obtain ⟨L,hL⟩ := inv C he
  exact ⟨pre,(rest M t).subtype.comp L,hpre,hL,
    fun u => (L u).property.2,fun u => (L u).property.1⟩

def Family.outputs (L : Family M ξ b t) (S : Submodule K (ν → K)) :
    Matrix ν (SymSlot n) K →ₗ[K] ((ν → K) × (Image b →ₗ[K] ((ν → K) ⧸ S))) where
  toFun := fun B => (B *ᵥ b,S.mkQ.comp (B.mulVecLin.comp L.row))
  map_add' := by intros; refine Prod.ext ?_ (LinearMap.ext fun _ => ?_) <;> simp [add_mulVec]
  map_smul' := by intros; refine Prod.ext ?_ (LinearMap.ext fun _ => ?_) <;> simp [smul_mulVec]

omit [CharZero K] [Fintype ν] in
lemma Family.onto (L : Family M ξ b t) (hs : b t ≠ 0) (hb : contract ξ b = 0)
    (S : Submodule K (ν → K)) : Function.Surjective (L.outputs S) := by
  rintro ⟨v,z⟩
  obtain ⟨R,hR⟩ := S.mkQ.exists_rightInverse_of_surjective (range_eq_top.mpr S.mkQ_surjective)
  obtain ⟨T,hT⟩ := (R.comp z).exists_extend
  let A := T.comp (contract ξ) + (LinearMap.proj t : Sym n K →ₗ[K] K).smulRight ((b t)⁻¹ • v)
  obtain ⟨B,hB⟩ := (Matrix.toLin' (R := K) (m := ν) (n := SymSlot n)).surjective A
  have he (u) : B *ᵥ u = T (contract ξ u) + u t • (b t)⁻¹ • v := LinearMap.congr_fun hB u
  refine ⟨B,Prod.ext ?_ (LinearMap.ext fun u => ?_)⟩
  · change B *ᵥ b = v
    rw [he,hb,map_zero,zero_add,smul_inv_smul₀ hs]
  · have hx : T u.val = R (z u) := LinearMap.congr_fun hT u
    change S.mkQ (B *ᵥ L.row u) = z u
    rw [he,L.target,L.zero,zero_smul,add_zero,hx]
    exact LinearMap.congr_fun hR (z u)

end Adapter

end Ambient

end Gromov.Curved.Conormal
end
