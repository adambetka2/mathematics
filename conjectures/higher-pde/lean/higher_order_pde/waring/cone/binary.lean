module

public import higher_order_pde.waring.exact_result

@[expose] public section

/-! A sum of at most p+1 powers of real binary forms can vanish only
by cancellation within the proportionality classes. Zero rows may belong
to several classes and contribute zero to each. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Cone
open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets
open HigherOrderPDE.Waring.Exact.Lower

variable {n p q : ℕ}

def Null (p : ℕ) (u v : R q) := ∀ t : ℝ, ∑ i, (u i + t * v i)^p = 0

def det (u v : R q) (i j : Fin q) := v i * u j - u i * v j

variable {u v : R q}

theorem Null.moments (h : Null p u v) (k l : ℕ) (he : k+l = p) :
    ∀ t : ℝ, ∑ i, (u i + t * v i)^k * v i ^ l = 0 := by
  induction l generalizing k with
  | zero =>
    simp only [add_zero] at he
    simpa [he,Null] using h
  | succ l ih =>
    intro t
    have hh := ih (k+1) (by omega)
    have hd (i : Fin q) : HasDerivAt (fun s : ℝ => (u i + s * v i)^(k+1) * v i ^ l)
        (((k:ℝ)+1) * ((u i + t * v i)^k * v i ^ (l+1))) t := by
      convert (((((hasDerivAt_id' t).mul_const (v i)).const_add (u i)).pow
        (k+1)).mul_const (v i ^ l)) using 1
      simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
      ring
    have ht := HasDerivAt.fun_sum (u := univ) (fun i _ => hd i)
    rw [show (fun s => ∑ i, (u i + s * v i)^(k+1) * v i ^ l) = fun _ => 0 from funext hh,
      ← mul_sum] at ht
    exact (mul_eq_zero.mp (ht.unique (hasDerivAt_const _ _))).resolve_left (by positivity)

theorem Null.product (h : Null p u v) (J : Finset (Fin q)) (k l : ℕ)
    (he : k+l+J.card = p) :
    ∑ i, (u i ^ k * v i ^ l) * ∏ j ∈ J, det u v i j = 0 := by
  classical
  induction J using Finset.induction_on generalizing k l with
  | empty => simpa using h.moments k l (by simpa using he) 0
  | @insert j J hj ih =>
    rw [card_insert_of_notMem hj] at he
    have hu := ih (k+1) l (by omega)
    have hv := ih k (l+1) (by omega)
    conv_rhs => rw [show (0:ℝ) = u j * 0 - v j * 0 by ring]
    nth_rw 1 [← hv]
    rw [← hu,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [prod_insert hj,det,pow_succ,pow_succ]
    ring

def block (u v : R q) (i : Fin q) := univ.filter fun j => det u v i j = 0

theorem Null.class_sum (h : Null p u v) (hq : q ≤ p + 1) {i : Fin q} (hi : v i ≠ 0) :
    ∑ j ∈ block u v i, v j ^ p = 0 := by
  classical
  let J := univ.filter (fun j => det u v i j ≠ 0)
  have hc : J.card ≤ p := by
    have hj : J ⊂ (univ : Finset (Fin q)) :=
      ⟨subset_univ _,fun he => (mem_filter.mp (he (mem_univ i))).2 (by simp [det,mul_comm])⟩
    have := card_lt_card hj
    rw [card_univ,Fintype.card_fin] at this
    omega
  let a := fun j => det u v i j / v i
  have ha : ∏ j ∈ J, a j ≠ 0 :=
    prod_ne_zero_iff.mpr fun j hj => div_ne_zero (mem_filter.mp hj).2 hi
  apply (mul_left_injective₀ ha)
  simp only [zero_mul]
  rw [sum_mul,block,sum_filter]
  refine Eq.trans ?_ (h.product J 0 (p - J.card) (by omega))
  apply sum_congr rfl
  intro b _
  rw [pow_zero,one_mul]
  split
  · rename_i hb
    have he (j) : det u v b j = v b * a j := by
      unfold a det
      unfold det at hb
      field_simp
      linear_combination -v j * hb
    simp_rw [he]
    rw [prod_mul_distrib,prod_const,← mul_assoc,← pow_add,Nat.sub_add_cancel hc]
  · rename_i hb
    have hJ : b ∈ J := mem_filter.mpr ⟨mem_univ _,hb⟩
    rw [Finset.prod_eq_zero hJ (by simp [det,mul_comm]),mul_zero]

end HigherOrderPDE.Waring.Cone
