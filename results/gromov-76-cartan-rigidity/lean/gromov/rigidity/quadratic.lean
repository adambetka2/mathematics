module

public import gromov.rigidity.geometry
public import gromov.theory_result.constants

@[expose] public section

/-! No nonzero constant symmetric form vanishes on a generic first derivative. Consequently a horizontally constant change of frame preserving the metric is orthogonal. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Rigidity
open Gromov.Jets

open Gromov.Theory Matrix
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {F : Frame n K} {x y : Theory.Stream n q K}
    {ξ : Fin n → K}

lemma linear_zero (hx : Theory.Chain F x) (hm : Mobile x) (i : Fin n)
    (b : Space q K) (hb : ∀ r, F.D i (b r) = 0)
    (hh : (∑ r, b r * U x i r) = 0) : ∀ r, b r = 0 := by
  have he := congrArg (d (K := K)) hh
  simp only [map_sum,d_mul,Finset.sum_add_distrib,map_zero] at he
  exact independent_constants hx hm i b hb b (U x i) he

def quadratic (C : Matrix (Fin q) (Fin q) K) (v : Space q K) := ∑ r, ∑ s, C r s * (v r * v s)

lemma diff_quadratic (C : Matrix (Fin q) (Fin q) K) (v : Space q K)
    (hs : ∀ r s, C r s = C s r) :
    d (quadratic C v) =
      (∑ r, (2 * ∑ s, C r s * v s) • d (v r)) +
      (∑ t : Fin q × Fin q, (v t.1 * v t.2) • d (C t.1 t.2)) := by
  simp only [quadratic,map_sum,d_mul,smul_add,Finset.sum_add_distrib,Fintype.sum_prod_type,
    ← mul_smul]
  have h : (∑ r, ∑ s, (C r s * v r) • d (v s)) =
      ∑ r, ∑ s, (C r s * v s) • d (v r) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [hs s r]
  rw [h]
  simp only [mul_smul,two_smul,Finset.sum_smul,Finset.sum_add_distrib]

lemma quadratic_zero (hx : Theory.Chain F x) (hm : Mobile x) (i : Fin n)
    (C : Matrix (Fin q) (Fin q) K) (hs : ∀ r s, C r s = C s r)
    (hc : ∀ r s, F.D i (C r s) = 0) (hh : quadratic C (U x i) = 0) :
    ∀ r s, C r s = 0 := by
  have he := diff_quadratic C (U x i) hs
  rw [hh,map_zero] at he
  have hu := independent_constants hx hm i (fun t : Fin q × Fin q => C t.1 t.2)
    (fun t => hc _ _) (fun r => 2 * ∑ s, C r s * U x i s)
    (fun t => U x i t.1 * U x i t.2) he.symm
  exact fun r => linear_zero hx hm i (C r) (hc r) ((mul_eq_zero.mp (hu r)).resolve_left two_ne_zero)

omit [CharZero K] in
lemma stretch (B : Matrix (Fin q) (Fin q) K) (v : Space q K) :
    quadratic (Bᵀ * B - 1) v =
    (∑ t, (∑ r, B t r * v r) * (∑ s, B t s * v s)) - ∑ r, v r * v r := by
  simp only [quadratic,Matrix.sub_apply,Matrix.mul_apply,transpose_apply,Matrix.one_apply,
    sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  congr 1
  simp only [Finset.mul_sum]
  conv_lhs =>
    enter [2,r]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
  exact Finset.sum_congr rfl fun s _ => by ring

lemma orthogonal (hx : Theory.Chain F x) (hm : Mobile x) (h : Equal x y) (i : Fin n)
    (B : Matrix (Fin q) (Fin q) K) (hc : ∀ t r, F.D i (B t r) = 0)
    (hu : ∀ t, U y i t = ∑ r, B t r * U x i r) : Bᵀ * B = 1 := by
  apply sub_eq_zero.mp
  apply Matrix.ext
  apply quadratic_zero hx hm i
  · intro r s
    simp [Matrix.mul_apply,mul_comm,Matrix.one_apply,eq_comm]
  · intro r s
    simp [Matrix.mul_apply,Derivation.leibniz,hc,Matrix.one_apply,apply_ite (F.D i)]
  · rw [stretch,show (∑ t, (∑ r, B t r * U x i r) * (∑ s, B t s * U x i s)) = G y i i
      from by simp [G,hu]]
    exact sub_eq_zero.mpr (h i i).symm

end Gromov.Rigidity
end
