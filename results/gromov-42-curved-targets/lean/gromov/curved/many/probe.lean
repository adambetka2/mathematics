module

public import gromov.curved.many.motion

@[expose] public section

/-! Independent changes to the cubic response from any one normal row. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Many

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget loss : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}


lemma detect_cost (hξ : ξ ≠ 0) (hn : 8 ≤ n) (hl : loss + 5 ≤ n) {v : Vec n K}
    (hs : finrank K (range ((products v).domRestrict (Source ξ))) ≤
      finrank K (range (pairForm b c)) + loss) : v = 0 := by
  by_contra hv
  let L := (products v).domRestrict (Source ξ)
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact Subtype.ext (detect hv (fun u => congrFun hx u))
  rw [finrank_range_of_inj hi] at hs
  have hb := (pairForm b c).finrank_range_le
  rw [finrank_prod,finrank_pi,Fintype.card_fin] at hb
  have hc := ker_size hξ
  have hd := Nat.mul_le_mul_left n (show 8 ≤ n+1 from by omega)
  rw [mul_comm n 8] at hd
  unfold slots at hc
  unfold Source at hs
  omega

theorem Room.no_relation (h : Room M ξ b c t loss) (hn : 8 ≤ n) (hl : loss + 5 ≤ n) {v w : Vec n K}
    (hh : ∀ u : Dir n K, quad b u.val * (u.val ⬝ᵥ v) +
      quad c u.val * (u.val ⬝ᵥ w) = 0) : v = 0 ∧ w = 0 := by
  constructor
  · apply detect_cost (b := b) (c := c) h.ne hn hl
    apply h.motion _ _ 1 0
    intro x hm
    simpa only [one_smul,zero_smul,map_zero,add_zero,LinearMap.domRestrict_apply] using
      Pencil.product_change hh hm
  · apply detect_cost (b := b) (c := c) h.ne hn hl
    apply h.motion _ _ 0 1
    intro x hm
    simpa only [one_smul,zero_smul,map_zero,zero_add,LinearMap.domRestrict_apply] using
      Pencil.product_change hh hm

end Gromov.Curved.Conormal.Many
end
