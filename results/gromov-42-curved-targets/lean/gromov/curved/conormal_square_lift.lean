module

public import gromov.curved.conormal_hessian
public import gromov.curved.conormal_twice

@[expose] public section

/-! The second lift along a single coordinate gives 0 = 2 vᵢ². Choose the coordinate where v is nonzero. -/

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


lemma affine (i j : Fin n) (r : Fin n ⊕ ν) (s : SymSlot n) :
    pderiv j (pderiv i (A.bundle r s)) = 0 := by
  rcases r with r|l
  · simp [A.upper,pderiv_X,Pi.single_apply]
  · simp [A.lower]

lemma square_kernel (h : Pencil A.mat ξ c t) : A.B ξ *ᵥ square (contract ξ c) = 0 := by
  ext r
  rcases r with i|l
  · rw [A.left,square_contract,h.ortho,zero_smul,Pi.zero_apply,mul_zero,Pi.zero_apply]
  · rw [A.right,h.first]; rfl

lemma square_lift (h : Pencil A.mat ξ c t) (i : Fin n) :
    A.B ξ *ᵥ (contract ξ c i • c) = A.B' ξ i *ᵥ square (contract ξ c) := by
  ext r
  rcases r with j|l
  · rw [A.left,map_smul,A.left']
    rfl
  · rw [A.right,mulVec_smul,h.second,smul_zero,A.right']; rfl

lemma no_second (h : Pencil A.mat ξ c t)
    (hp : ∀ z, A.mat *ᵥ z = 0 → ∃ a : K, contract ξ z = a • contract ξ c)
    {i : Fin n} (hi : contract ξ c i ≠ 0) (z : Sym n K)
    (hz : A.B ξ *ᵥ z = A.B' ξ i *ᵥ (contract ξ c i • c) +
      A.B' ξ i *ᵥ (contract ξ c i • c)) : False := by
  have hm : A.mat *ᵥ z = 0 := by
    funext l
    rw [← A.right ξ,hz,Pi.add_apply,A.right',zero_add]; rfl
  obtain ⟨a,ha⟩ := hp z hm
  let v := contract ξ c
  have he (j) : contract ξ z j = v i * c (Sym2.mk j i) + v i * c (Sym2.mk j i) := by
    apply mul_left_cancel₀ A.unit
    rw [← A.left,hz,Pi.add_apply,A.left',mul_add,Sym2.eq_swap (a := j)]
    rfl
  have hzero : ξ ⬝ᵥ contract ξ z = 0 := by rw [ha,dotProduct_smul,h.ortho,smul_zero]
  have hw : ξ ⬝ᵥ contract ξ z = v i * v i + v i * v i := by
    change (∑ j, ξ j * contract ξ z j) = v i * (∑ j, ξ j * c (Sym2.mk j i)) +
      v i * (∑ j, ξ j * c (Sym2.mk j i))
    simp only [he,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm (ξ _)]
  rw [hw,← two_mul] at hzero
  exact mul_ne_zero two_ne_zero (mul_ne_zero hi hi) hzero

theorem square_impossible (h : Pencil A.mat ξ c t)
    (hp : ∀ z, A.mat *ᵥ z = 0 → ∃ a : K, contract ξ z = a • contract ξ c)
    (hξ : ξ ≠ 0) (hs : Slow p ξ) (hc : Cubic p ξ)
    (ht : ∀ F, Test (horizontal q) U H Sym2.mk F → eval₂Hom p ξ F = 0)
    (hs' : ∀ z, A.mat *ᵥ z = 0 → contract ξ z = 0 → z t = 0 → z = 0)
    (hq : slots n < q) : False := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h.live
  have hd : Fintype.card (SymSlot n) < Fintype.card (Fin n) + Fintype.card ν := by
    rw [symSlot_card,Fintype.card_fin]; exact lt_of_lt_of_le hq A.count
  have hu (z) (hz : A.B ξ *ᵥ z = 0) := hs' z (A.separate _ hz).1 (A.separate _ hz).2
  obtain ⟨z,hz⟩ := lift_twice (A.onto hξ) hd (A.vanish ht) (A.flat hs) (A.hessian hc hs ht)
    (A.square_kernel h) h.pivot hu i i (A.affine i i) _ _ (A.square_lift h i) (A.square_lift h i)
  exact A.no_second h hp hi z hz

end Adapter

end Ambient

end Gromov.Curved.Conormal
end
