module

public import gromov.curved.many.room

@[expose] public section

/-! An arbitrary triple of omitted coordinates uses the same selected pivot rows. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Many

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget loss : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

theorem Room.board (h : Room A.mat ξ b c t loss) (hn : loss + 5 ≤ n) :
    ∃ d, d + (q - slots n + 2) ≤ Fintype.card ν ∧ Nonempty (Board A ξ d) := by
  let S := imageS A.mat ξ
  let d := finrank K S
  have hc := S.finrank_quotient_add_finrank
  rw [finrank_pi] at hc
  have hu : n ≤ 2 * finrank K ((ν → K) ⧸ S) + loss := h.sizes.1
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
  have hcard : d + (q - slots n + 2) ≤ Fintype.card ν := by
    have hcount := A.count
    have hk := ker_size h.ne
    rw [← hr] at hk
    omega
  refine ⟨d,hcard,⟨⟨P,Fintype.equivOfCardEq he,(fun j => if j then s else t),F,hF,hv,?_⟩⟩⟩
  intro z hm hz ht hs'
  obtain ⟨x,y,rfl⟩ := h.span z hz hm
  change (x • b + y • c) t = 0 at ht
  change (x • b + y • c) s = 0 at hs'
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,h.pair.zero,smul_zero,add_zero] at ht
  obtain rfl := (smul_eq_zero.mp ht).resolve_right h.pair.pivot
  rw [zero_smul,zero_add,Pi.smul_apply] at hs'
  obtain rfl := (smul_eq_zero.mp hs').resolve_right hs
  simp

lemma change_basis (h : Room A.mat ξ b c t loss) :
    Room A.mat ξ (B.vec false) (B.vec true) (B.tag false) loss := by
  have hn (k : Bool) : B.vec k (B.tag k) ≠ 0 := by rw [B.tags,ite_eq_left rfl]; exact B.determinant
  exact ⟨⟨B.normal _,B.normal _,B.kills _,hn _,by rw [B.tags]; simp,
    fun he => hn true (congrFun he _),.inl (B.kills _)⟩,B.kills _,h.ne,h.sizes,h.fixed⟩


lemma reselect (hz : ξ ≠ 0) (a : Cut ↪ ν) (ha : ∀ i j, a j ≠ B.P.row i) :
    ∃ B' : Board A ξ d, B'.P.row = B.P.row ∧ B'.P.axis = a := by
  let P := { B.P with axis := a, omit_row := ha }
  obtain ⟨F,hF,hv⟩ := P.frame hz
  exact ⟨⟨P,B.e,B.tag,F,hF,hv,B.detect⟩,rfl,rfl⟩

end Gromov.Curved.Conormal.Many
end
