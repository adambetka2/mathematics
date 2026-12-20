module

public import gromov.curved.many.room

@[expose] public section

/-! A dependence would constrain every allowed change to the annihilator of the common perpendicular. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Many

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget loss : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}


variable (F : Frame M ξ)

theorem independent (h : Room M ξ b c t loss) (hn : loss + 5 ≤ n)
    {a : Cut → K} (ha : a ≠ 0) : ∃ x : Vec n K,
      ξ ⬝ᵥ x = 0 ∧ (∑ i, a i • F.u i) ⬝ᵥ x ≠ 0 := by
  classical
  by_contra! h0
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
  let L : Vec n K →ₗ[K] K × (Cut → K) :=
    (Adapter.scalar ξ).prod (LinearMap.pi (fun i => Adapter.scalar (F.u i)))
  let S := LinearMap.ker L
  let f : Vec n K →ₗ[K] Dual K S := {
    toFun := fun w => (Adapter.scalar w).domRestrict S
    map_add' := by intro x y; ext z; exact add_dotProduct x y z.val
    map_smul' := by intro a x; ext z; exact smul_dotProduct a x z.val }
  have hf : Function.Surjective f := by
    intro g
    obtain ⟨l,hl⟩ := g.exists_extend
    obtain ⟨w,hw⟩ := represent l
    exact ⟨w,LinearMap.ext fun z => (hw z.val).trans (LinearMap.congr_fun hl z)⟩
  let P : Vec n K →ₗ[K] Matrix ν (SymSlot n) K := {
    toFun := fun w => LinearMap.toMatrix'
      (((Adapter.scalar w).comp (Adapter.contract ξ)).smulRight (Pi.single (F.ax j) 1))
    map_add' := by
      intro x y
      rw [← map_add]
      congr 1
      ext z i
      simp [Adapter.scalar,add_dotProduct,add_mul]
    map_smul' := by
      intro a x
      simp only [RingHom.id_apply]
      rw [← map_smul]
      congr 1
      ext z i
      simp [Adapter.scalar,smul_dotProduct,mul_assoc] }
  have he (w z) : P w *ᵥ z = (w ⬝ᵥ Adapter.contract ξ z) • Pi.single (F.ax j) 1 :=
    LinearMap.toMatrix'_mulVec (((Adapter.scalar w).comp (Adapter.contract ξ)).smulRight (Pi.single (F.ax j) 1)) z
  have hp (w) : Compatible M ξ b c (P w) = 0 := by
    simp [Compatible,outputs,he,h.pair.ker,h.second]
  have hs : finrank K (range f) ≤ finrank K (⊥ : Submodule K (Dual K S)) + loss := by
    apply h.transfer f _ P hp
    intro w δ hr hi
    have hh (z) (hz : Adapter.contract ξ z = 0) : rate δ M *ᵥ z ∈ imageS M ξ := by
      rw [hr,he,hz,dotProduct_zero,zero_smul]
      exact Submodule.zero_mem _
    have hd (i) : δ ∘ F.u i = (if i = j then (1:K) else 0) • w := by
      apply sub_eq_zero.mp
      apply dotProduct_eq_zero
      intro y
      obtain ⟨z,rfl⟩ := contract_onto h.ne y
      rw [sub_dotProduct,← F.diff i δ hi,F.keep i δ hi hh,zero_dotProduct,zero_add,hr,he,
        dotProduct_smul,dotProduct_single_one,F.norm,smul_dotProduct,smul_eq_mul,smul_eq_mul,
        mul_comm,sub_self]
    rw [Submodule.mem_bot]
    apply LinearMap.ext
    intro z
    have hz : L z.val = 0 := z.property
    exact Pencil.vanish F (a := a) (j := j) hj δ hi hd h0 z.val (congrArg Prod.fst hz)
      (fun i => congrFun (congrArg Prod.snd hz) i)
  rw [range_eq_top.mpr hf,finrank_top,finrank_bot,zero_add] at hs
  change finrank K (S →ₗ[K] K) ≤ loss at hs
  rw [finrank_linearMap K K,finrank_self,mul_one] at hs
  have hh := L.finrank_range_add_finrank_ker
  have hc := (range L).finrank_le
  rw [finrank_prod,finrank_self,finrank_pi,Fintype.card_fin] at hc
  rw [finrank_pi,Fintype.card_fin] at hh
  unfold S at hs
  omega

end Gromov.Curved.Conormal.Many
end
