module

public import gromov.curved.quadratic.steer

@[expose] public section

/-! Use coordinate rows to identify the restricted image and select three unused normal directions. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Quadratic


open Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

variable {d : ℕ} {S : Submodule K (ν → K)}

structure Pivot (S : Submodule K (ν → K)) (d : ℕ) where
  row : Fin d → ν
  iso : S ≃ₗ[K] (Fin d → K)
  read : ∀ (z : S), iso z = z.val ∘ row
  axis : Cut ↪ ν
  omit_row : ∀ i j, axis j ≠ row i

omit [CharZero K] in
theorem pivot_exists (S : Submodule K (ν → K)) (hd : finrank K S = d)
    (hu : d+3 ≤ Fintype.card ν) : Nonempty (Pivot S d) := by
  classical
  let e := LinearEquiv.ofFinrankEq (R := K) (Fin d → K) S
    (by rw [finrank_pi,Fintype.card_fin,hd])
  let L := S.subtype.comp e.toLinearMap
  let N := LinearMap.toMatrix' L
  have he (z) : N *ᵥ z = (e z).val := LinearMap.toMatrix'_mulVec L z
  have hi : Function.Injective N.mulVec := by
    intro x y h
    rw [he,he] at h
    exact e.injective (Subtype.ext h)
  obtain ⟨r,hr⟩ := select_rows _ hi
  let P := (LinearMap.funLeft K K r).comp S.subtype
  have hh : Function.Injective P := by
    intro x y h
    have hg : Function.Injective (N.submatrix r _root_.id).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hr))
    apply e.symm.injective
    apply hg
    funext j
    change (N *ᵥ (e.symm x)) (r j) = (N *ᵥ (e.symm y)) (r j)
    rw [he,he,e.apply_symm_apply,e.apply_symm_apply]
    exact congrFun h j
  have hs : Function.Surjective P := by
    apply range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_range_of_inj hh,hd,finrank_pi,Fintype.card_fin]
  have ht := Fintype.card_subtype_compl (fun j => j ∈ Set.range r)
  change _ = Fintype.card ν - Fintype.card (Set.range r) at ht
  have hc := Fintype.card_range_le r
  rw [Fintype.card_fin] at hc
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Cut ≤ Fintype.card {j // j ∉ Set.range r} by
      rw [Fintype.card_fin,ht]
      omega)
  exact ⟨r,LinearEquiv.ofBijective P ⟨hh,hs⟩,fun _ => rfl,
    a.trans (Function.Embedding.subtype _),fun i j he => (a j).property ⟨i,he.symm⟩⟩

namespace Pivot
omit [Fintype ν] [CharZero K]
variable (P : Pivot S d)

def rebuild := S.subtype.comp (P.iso.symm.toLinearMap.comp (LinearMap.funLeft K K P.row))

lemma recover (z : S) : P.rebuild z.val = z.val := by
  change (P.iso.symm (z.val ∘ P.row)).val = z.val
  rw [← P.read,P.iso.symm_apply_apply]

lemma reads (z : ν → K) (i : Fin d) : P.rebuild z (P.row i) = z (P.row i) := by
  have he := P.read (P.iso.symm (z ∘ P.row))
  rw [P.iso.apply_symm_apply] at he
  exact congrFun he.symm i

lemma clear (z : ν → K) (hz : ∀ i, z (P.row i) = 0) : P.rebuild z = 0 := by
  change (P.iso.symm (z ∘ P.row)).val = 0
  rw [show z ∘ P.row = 0 from funext hz,map_zero]
  rfl

lemma detect (y : ν → K) (hy : y ∈ S) (hz : ∀ i, y (P.row i) = 0) : y = 0 :=
  (P.recover ⟨y,hy⟩).symm.trans (P.clear _ hz)

def residual (i : Cut) : Dual K (ν → K) := LinearMap.proj (P.axis i) -
  (LinearMap.proj (P.axis i)).comp P.rebuild

lemma residual_zero (i : Cut) (z : ν → K) (hz : ∀ i, z (P.row i) = 0) :
    P.residual i z = z (P.axis i) := by
  change z (P.axis i) - P.rebuild z (P.axis i) = _
  rw [P.clear z hz,Pi.zero_apply,sub_zero]

lemma residual_image (i : Cut) (z : ν → K) (hz : z ∈ S) : P.residual i z = 0 := by
  change z (P.axis i) - P.rebuild z (P.axis i) = _
  rw [show P.rebuild z = z from P.recover ⟨z,hz⟩,sub_self]

end Pivot

omit [CharZero K] in
lemma represent (L : Dual K (ν → K)) : ∃ w : ν → K, ∀ z, w ⬝ᵥ z = L z := by
  classical
  let e (i : ν) : ν → K := Pi.single i 1
  refine ⟨fun i => L (e i),fun z => ?_⟩
  have he : ∑ i, z i • e i = z := by
    funext j
    simp [e,Finset.sum_apply,Pi.single_apply,mul_ite]
  conv_rhs => rw [← he,map_sum]
  simp [dotProduct,mul_comm]

lemma Pivot.frame (P : Pivot (imageS M ξ) d) (hξ : ξ ≠ 0) :
    ∃ F : Frame M ξ, (∀ j, F.ax j = P.axis j) ∧
      ∀ i z, (∀ j, (M *ᵥ z) (P.row j) = 0) →
        (M *ᵥ z) (P.axis i) = F.u i ⬝ᵥ Adapter.contract ξ z := by
  classical
  obtain ⟨R,hR⟩ := (Adapter.contract ξ).exists_rightInverse_of_surjective
    (range_eq_top.mpr (contract_onto hξ))
  choose r hr using fun i => represent (P.residual i)
  choose u hu using fun i => represent ((P.residual i).comp (M.mulVecLin.comp R))
  have hs (i : Cut) (j : ν) (hj : ∀ k, j ≠ P.row k) :
      r i j = if P.axis i = j then 1 else 0 := by
    rw [← dotProduct_single_one (r i) j,hr,P.residual_zero,Pi.single_apply]
    intro k
    simp [Ne.symm (hj k)]
  have he (i z) : r i ⬝ᵥ (M *ᵥ z) = u i ⬝ᵥ Adapter.contract ξ z := by
    rw [hr,hu]
    change P.residual i (M *ᵥ z) = P.residual i (M *ᵥ R (Adapter.contract ξ z))
    rw [← sub_eq_zero,← map_sub,← mulVec_sub]
    apply P.residual_image
    refine ⟨⟨z - R (Adapter.contract ξ z),?_⟩,rfl⟩
    rw [mem_ker,map_sub,show Adapter.contract ξ (R (Adapter.contract ξ z)) =
      Adapter.contract ξ z from LinearMap.congr_fun hR _,sub_self]
  have hf (i) (δ : Derivation ℚ K K)
      (hd : ∀ y ∈ imageS M ξ, (δ ∘ r i) ⬝ᵥ y = 0) : δ ∘ r i = 0 := by
    apply dotProduct_eq_zero
    intro w
    have hh : (δ ∘ r i) ⬝ᵥ (w - P.rebuild w) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : ∃ k, j = P.row k
      · obtain ⟨k,rfl⟩ := hj
        rw [Pi.sub_apply,P.reads,sub_self,mul_zero]
      push Not at hj
      rw [Function.comp_apply,hs i j hj]
      split <;> simp
    rw [dotProduct_sub,hd (P.rebuild w) (P.iso.symm (w ∘ P.row)).property,sub_zero] at hh
    exact hh
  have hn (i j) : r i (P.axis j) = if i = j then 1 else 0 := by
    rw [hs i _ (fun k => P.omit_row k j),P.axis.injective.eq_iff]
    split <;> simp_all only
  refine ⟨⟨P.axis,r,u,hn,he,hf⟩,fun _ => rfl,fun i z hz => ?_⟩
  rw [← P.residual_zero i _ hz,← hr,he]

end Gromov.Curved.Conormal.Quadratic
end
