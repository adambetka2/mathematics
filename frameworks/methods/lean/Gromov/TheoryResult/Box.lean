module

public import Gromov.TheoryResult.Independent

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Theory
open Gromov.Jets

open MvPolynomial
variable {n k q : ℕ} {S R J K V : Type} [Field K] [AddCommGroup V] [Module K V]

open Module
variable [Fintype S] [Fintype R] [Fintype J]

def InBox (k : ℕ) (w : Row n S K) := ∀ s a, (∃ i, k ≤ a i) → w (s,a) = 0

def restrict (k : ℕ) : Row n S K →ₗ[K] ((S × Box n k) → K) where
  toFun := fun w t => w (t.1,coord t.2)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

omit [Fintype S] in
lemma restrict_independent {w : R → Row n S K} (hi : LinearIndependent K w)
    (h : ∀ i, InBox k (w i)) :
    LinearIndependent K (restrict k ∘ w) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  change (∑ i, c i • restrict k (w i)) = 0 at hc
  have hc' : restrict k (∑ i, c i • w i) = 0 := by rw [map_sum]; simpa only [map_smul] using hc
  apply Fintype.linearIndependent_iff.mp hi c
  apply Finsupp.ext
  rintro ⟨s,a⟩
  rw [zero_apply]
  by_cases e : ∃ i, k ≤ a i
  · rw [sum_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [smul_apply,h i s a e,smul_zero]
  push Not at e
  exact congrFun hc' (s,fun i => ⟨a i,e i⟩)

omit [Fintype S] in
lemma independent_pair {x : J → Row n S K} {y : R → Row n S K} (L : Row n S K →ₗ[K] V)
    (hx : LinearIndependent K (L ∘ x)) (hy : LinearIndependent K y) (hz : ∀ i, L (y i) = 0) :
    LinearIndependent K (Sum.elim x y) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  have he := congrArg L hc
  simp only [map_add,map_sum,map_smul,Sum.elim_inl,Sum.elim_inr,hz,smul_zero,
    Finset.sum_const_zero,add_zero,map_zero] at he
  have h0 := Fintype.linearIndependent_iff.mp hx (c ∘ Sum.inl) he
  simp only [Function.comp_apply] at h0
  simp only [h0,zero_smul,Finset.sum_const_zero,zero_add,Sum.elim_inr] at hc
  exact fun i => Sum.rec h0 (Fintype.linearIndependent_iff.mp hy (c ∘ Sum.inr) hc) i

theorem count {x : J × Box n k → Row n S K} {y : R × Box n k → Row n S K}
    (L : Row n S K →ₗ[K] V) (hx : LinearIndependent K (L ∘ x)) (hy : LinearIndependent K y)
    (hz : ∀ i, L (y i) = 0) (bx : ∀ i, InBox (k+1) (x i)) (by' : ∀ i, InBox (k+1) (y i))
    (hk : (Fintype.card S + 1) * n < k) :
    Fintype.card R + Fintype.card J ≤ Fintype.card S := by
  have hb : ∀ i, InBox (k+1) (Sum.elim x y i) := by rintro (i|i); exact bx i; exact by' i
  have hh := (restrict_independent (independent_pair L hx hy hz) hb).fintype_card_le_finrank
  simp only [finrank_pi,Fintype.card_prod,Fintype.card_sum,Box,Fintype.card_fun,
    Fintype.card_fin,← add_mul] at hh
  have := box_gap (Fintype.card S) 1 n k (by omega)
  by_contra ht
  exact (not_lt_of_ge hh) (this.trans_le (Nat.mul_le_mul_right _ (by omega)))

end Gromov.Theory
end
