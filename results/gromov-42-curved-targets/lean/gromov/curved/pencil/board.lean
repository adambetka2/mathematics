module

public import gromov.curved.pencil.rank

@[expose] public section

/-! Choose the normalized pair of columns at a defect where one restriction remains unused. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Pencil

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}
open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

theorem Almost.board (h : Almost A.mat ξ b c t budget) (hn : 7 ≤ budget) :
    ∃ d, Nonempty (Board A ξ d) := by
  let S := imageS A.mat ξ
  let d := finrank K S
  have hc := S.finrank_quotient_add_finrank
  rw [finrank_pi] at hc
  have hu : 2 * finrank K ((ν → K) ⧸ S) = budget-1 := h.sizes.1
  obtain ⟨P⟩ := pivot_exists S (d := d) rfl (by unfold d; omega)
  obtain ⟨F,hF,hv⟩ := P.frame h.ne
  have hr := (restrictedMap A.mat ξ).finrank_range_add_finrank_ker
  rw [h.sizes.2] at hr
  change d + 2 = _ at hr
  have he : Fintype.card (addr n d) = Fintype.card (SymSlot n) := by
    rw [symSlot_card]
    simp only [addr,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
    rw [hr,ker_size h.ne]
  obtain ⟨s,hs⟩ := Function.ne_iff.mp h.pair.live
  change c s ≠ 0 at hs
  refine ⟨d,⟨⟨P,Fintype.equivOfCardEq he,(fun j => if j then s else t),F,hF,hv,?_⟩⟩⟩
  intro z hm hz ht hs'
  obtain ⟨x,y,rfl⟩ := h.span z hz hm
  change (x • b + y • c) t = 0 at ht
  change (x • b + y • c) s = 0 at hs'
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,h.pair.zero,smul_zero,add_zero] at ht
  obtain rfl := (smul_eq_zero.mp ht).resolve_right h.pair.pivot
  rw [zero_smul,zero_add,Pi.smul_apply] at hs'
  obtain rfl := (smul_eq_zero.mp hs').resolve_right hs
  simp

lemma change_basis (h : Almost A.mat ξ b c t budget) :
    Almost A.mat ξ (B.vec false) (B.vec true) (B.tag false) budget := by
  have hn (k : Bool) : B.vec k (B.tag k) ≠ 0 := by rw [B.tags,ite_eq_left rfl]; exact B.determinant
  exact ⟨⟨B.normal _,B.normal _,B.kills _,hn _,by rw [B.tags]; simp,
    fun he => hn true (congrFun he _),.inl (B.kills _)⟩,B.kills _,h.ne,h.cost,h.fixed⟩


end Gromov.Curved.Conormal.Pencil
end
