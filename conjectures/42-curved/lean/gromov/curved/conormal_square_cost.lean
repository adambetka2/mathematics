module

public import gromov.curved.conormal_rank_one

@[expose] public section

/-! When the normal equations kill a square, their possible variations lose at least m−n+1 dimensions. -/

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


def cross (v : Fin n → K) : (Fin n → K) →ₗ[K] Sym n K where
  toFun := fun w => Sym2.lift ⟨fun i j => v i * w j + v j * w i,fun _ _ => add_comm _ _⟩
  map_add' := by
    intro x y
    funext s
    induction s using Sym2.ind with
    | _ i j => simp; ring
  map_smul' := by
    intro a x
    funext s
    induction s using Sym2.ind with
    | _ i j => simp; ring

omit [CharZero K] in
lemma cross_self (v : Fin n → K) : cross v v = square v + square v := by
  funext s
  induction s using Sym2.ind with
  | _ i j => simp [cross,square,mul_comm]

lemma derivative_square (δ : Derivation ℚ K K) (v : Fin n → K) :
    (fun s => -δ (square v s)) = cross v (fun i => -δ (v i)) := by
  funext s
  induction s using Sym2.ind with
  | _ i j => simp [square,cross]; ring

theorem square_bound {d : ℕ} (hm : Budget d M) {v : Fin n → K}
    (hv : v ≠ 0) (h : M *ᵥ square v = 0) : Fintype.card ν + 1 ≤ n + d := by
  let L := M.mulVecLin.comp (cross v)
  have he (δ : Derivation ℚ K K) (B : Matrix ν (SymSlot n) K)
      (hδ : ∀ i j, δ (M i j) = B i j) : (range L).mkQ (B *ᵥ square v) = 0 := by
    rw [differentiate δ hδ _ h,derivative_square]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
  obtain ⟨t,ht⟩ := Function.ne_iff.mp (square_ne hv)
  have hb := kernel_bound hm ht (range L) he
  have hh : L v = 0 := by simp [L,cross_self,mulVec_add,h]
  have hr := one_loss L v hv hh
  have hs := (range L).finrank_quotient_add_finrank
  rw [finrank_pi] at hs
  rw [finrank_pi,Fintype.card_fin] at hr
  omega

theorem Pairing.simple_square (h : Pairing M ξ b c t)
    (hξ : ξ ≠ 0) (hm : Budget n M) (hs : slots n ≤ Fintype.card ν + 2)
    (h0 : contract ξ c ≠ 0) :
    M *ᵥ Adapter.square (contract ξ c) = 0 := by
  have hu : Lifts M ξ b := h.either.resolve_left h0
  obtain ⟨a,ha,he⟩ := h.square (h.rest_bound hξ hm hu hs) hu h0
  have hh := h.first
  rw [he,mulVec_smul] at hh
  exact (smul_eq_zero.mp hh).resolve_left ha

theorem Pairing.excludes (h : Pairing M ξ b c t)
    (hn : 4 ≤ n) (hξ : ξ ≠ 0) (hm : Budget n M)
    (hs : slots n ≤ Fintype.card ν + 2) : False := by
  by_cases hh : contract ξ c = 0
  · have := h.double_bounds hξ hm hh
    omega
  have := square_bound hm hh (h.simple_square hξ hm hs hh)
  have h4 : 4*n ≤ n*(n+1) - n := by
    have := Nat.mul_le_mul_right n hn
    rw [Nat.mul_add,Nat.mul_one]
    omega
  unfold slots at hs
  omega

end Adapter

end Ambient

end Gromov.Curved.Conormal
end
