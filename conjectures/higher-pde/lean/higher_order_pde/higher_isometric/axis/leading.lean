module

public import higher_order_pde.higher_isometric.axis.variation

@[expose] public section

/-! Leading coefficients along a field derivation. The product rule
works with unequal degree bounds and with vanishing top coefficients. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Descent
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring
open HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.Axis

variable {L : Type} [Field L] [Algebra ℝ L]
  {δ : Derivation ℝ L L} {m n : ℕ} {u v a b : L}

def Leading (δ : Derivation ℝ L L) (n : ℕ) (u a : L) : Prop :=
  δ^[n] u = n.factorial * a ∧ δ a = 0

lemma lead_const (hu : δ u = 0) : Leading δ 0 u u := by simp [Leading,hu]

lemma lead_zero (δ : Derivation ℝ L L) (n : ℕ) : Leading δ n 0 0 := by
  refine ⟨?_,map_zero δ⟩
  rw [mul_zero]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,map_zero]

lemma Leading.add (h : Leading δ n u a) (g : Leading δ n v b) :
    Leading δ n (u+v) (a+b) := by
  have he : δ^[n] (u+v) = δ^[n] u + δ^[n] v := by
    clear h g
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]
  exact ⟨by rw [he,h.1,g.1,mul_add],by rw [map_add,h.2,g.2,zero_add]⟩

lemma Leading.down (h : Leading δ (n+1) u a) :
    Leading δ n (δ u) (((n+1 : ℕ) : L) * a) := by
  refine ⟨?_,by rw [Derivation.leibniz,h.2,δ.map_natCast]; simp⟩
  rw [← Function.iterate_succ_apply,h.1,Nat.factorial_succ,Nat.cast_mul]
  ring

lemma lead_up (h : Leading δ n (δ u) (((n+1 : ℕ) : L) * a)) (ha : δ a = 0) :
    Leading δ (n+1) u a := by
  refine ⟨?_,ha⟩
  rw [Function.iterate_succ_apply,h.1,Nat.factorial_succ,Nat.cast_mul]
  ring

lemma Leading.fixed (h : Leading δ 0 u a) : u = a := by simpa using h.1

lemma Leading.times_const (h : Leading δ m u a) (g : Leading δ 0 v b) :
    Leading δ m (u*v) (a*b) := by
  rw [g.fixed]
  have hb := g.2
  have he : δ^[m] (u*b) = δ^[m] u * b := by
    clear h
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',ih,Derivation.leibniz,hb,smul_zero,
        zero_add,smul_eq_mul,mul_comm,Function.iterate_succ_apply']
  exact ⟨by rw [he,h.1,mul_assoc],by rw [Derivation.leibniz,h.2,hb]; simp⟩

lemma Leading.mul {m n : ℕ} {u v a b : L} (h : Leading δ m u a) (g : Leading δ n v b) :
    Leading δ (m+n) (u*v) (a*b) := by
  match m,n with
  | m,0 => exact h.times_const g
  | 0,n+1 =>
    rw [zero_add,mul_comm u,mul_comm a]
    exact g.times_const h
  | m+1,n+1 =>
    have h₁ := Leading.mul h g.down
    have h₂ := Leading.mul g h.down
    rw [show n+1+m=m+1+n by omega] at h₂
    apply lead_up _ (by rw [Derivation.leibniz,h.2,g.2]; simp)
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    have he : a * (↑(n+1 : ℕ) * b) + b * (↑(m+1 : ℕ) * a) =
        (↑(m+1+n+1 : ℕ) : L) * (a*b) := by push_cast; ring
    have hh := h₁.add h₂
    rw [he] at hh
    exact hh
termination_by m+n

lemma lead_sum {I : Type} {x y : I → L} {s : Finset I}
    (h : ∀ i ∈ s, Leading δ n (x i) (y i)) :
    Leading δ n (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using lead_zero δ n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma lead_prod {I : Type} {x y : I → L} {s : Finset I} {d : I → ℕ}
    (h : ∀ i ∈ s, Leading δ (d i) (x i) (y i)) :
    Leading δ (∑ i ∈ s, d i) (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.prod_empty]
    exact lead_const δ.map_one_eq_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end HigherOrderPDE.HigherIsometric.Axis
