module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace YMMassGap.Descent

variable {V : Type*} [NormedAddCommGroup V]

def diff (f : ℕ → V) (i : ℕ) := f (i+1) - f i
def bend (f : ℕ → V) := diff (diff f)

theorem primitive (f : ℕ → V) (a n : ℕ) :
    ∑ i ∈ range n, diff f (a+i) = f (a+n) - f a := by
  simpa only [diff,Nat.add_assoc,Nat.add_zero] using sum_range_sub (fun i => f (a+i)) n

theorem telescope (f : ℕ → V) (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, bend f (i+j) =
      (f (n+n)-f n) - (f n-f 0) := by
  simp_rw [bend, primitive (diff f)]
  rw [sum_sub_distrib]
  conv_lhs => lhs; arg 2; ext i; rw [Nat.add_comm i n]
  rw [primitive f n]
  have h := primitive f 0 n
  simp only [Nat.zero_add] at h
  rw [h]

theorem drift {f : ℕ → V} {G : ℝ} (hg : ∀ i, ‖diff f i‖ ≤ G) (m : ℕ) :
    ‖f m - f 0‖ ≤ m*G := by
  have h := primitive f 0 m
  simp only [Nat.zero_add] at h
  rw [← h]
  exact (norm_sum_le _ _).trans (by simpa only [card_range,nsmul_eq_mul] using sum_le_card_nsmul (range m) (fun i => ‖diff f i‖) G (fun i _ => hg i))

theorem endpoint {f : ℕ → V} {B : ℝ} (hf : ∀ i, ‖f i‖ ≤ B) (n : ℕ) :
    ‖(f (n+n)-f n)-(f n-f 0)‖ ≤ 4*B := by
  refine (norm_sub_le _ _).trans ?_
  linarith only [norm_sub_le (f (n+n)) (f n),norm_sub_le (f n) (f 0),hf (n+n),hf n,hf 0]

theorem bend_le {f : ℕ → V} {B : ℝ} (hf : ∀ i, ‖f i‖ ≤ B) :
    ‖bend f 0‖ ≤ 4*B := endpoint hf 1

variable [NormedSpace ℝ V]

theorem interpolate {f : ℕ → V} {B G : ℝ} (hf : ∀ i, ‖f i‖ ≤ B)
    (hg : ∀ i, ‖diff (bend f) i‖ ≤ G) (n : ℕ) :
    (n:ℝ)^2*‖bend f 0‖ ≤ 4*B + 2*(n:ℝ)^3*G := by
  have Gp := (norm_nonneg _).trans (hg 0)
  let e (i j : ℕ) := bend f 0 - bend f (i+j)
  have he (i : ℕ) (hi : i ∈ range n) (j : ℕ) (hj : j ∈ range n) : ‖e i j‖ ≤ 2*n*G := by
    unfold e
    rw [norm_sub_rev]
    refine (drift hg _).trans (mul_le_mul_of_nonneg_right ?_ Gp)
    push_cast
    have hi' : (i:ℝ) < n := by exact_mod_cast mem_range.mp hi
    have hj' : (j:ℝ) < n := by exact_mod_cast mem_range.mp hj
    linarith
  have he' : ‖∑ i ∈ range n, ∑ j ∈ range n, e i j‖ ≤ 2*(n:ℝ)^3*G := by
    refine (norm_sum_le _ _).trans ?_
    have ht (i : ℕ) (hi : i ∈ range n) : ‖∑ j ∈ range n, e i j‖ ≤ (n:ℝ)*(2*n*G) :=
      (norm_sum_le _ _).trans (by simpa only [card_range,nsmul_eq_mul] using sum_le_card_nsmul (range n) (fun j => ‖e i j‖) _ (he i hi))
    refine (sum_le_card_nsmul (range n) _ _ ht).trans ?_
    rw [card_range,nsmul_eq_mul]
    exact le_of_eq (by ring)
  simp only [e,sum_sub_distrib,sum_const,card_range] at he'
  rw [telescope] at he'
  have ht := norm_sub_norm_le (n • n • bend f 0) ((f (n+n)-f n)-(f n-f 0))
  have h := ht.trans he'
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),
      ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  linarith only [h,endpoint hf n]

theorem plateau (x : ℝ) :
    (x-2)^2/2 - 2*((x-1)^2/2) + x^2/2 = 1 := by ring

end YMMassGap.Descent
