module

public import Gromov.Quantum.Transfer

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Finset
namespace Gromov.Quantum.Interactions

theorem degree {ι : Type*} [Fintype ι] (hits : ι → ℕ)
    (pair : ∀ i, 2 ≤ hits i) {other k : ℕ} (budget : (∑ i, hits i) + other = k+2) :
    2 * Fintype.card ι + other ≤ k+2 ∧
    (k+2 = 2 * Fintype.card ι → other = 0 ∧ ∀ i, hits i = 2) := by
  have hh : ∑ _i : ι, 2 ≤ ∑ i, hits i := sum_le_sum fun i _ => pair i
  simp only [sum_const, card_univ, smul_eq_mul] at hh
  rw [Nat.mul_comm] at hh
  refine ⟨by omega, fun h => ⟨by omega, fun i => ?_⟩⟩
  by_contra hn
  have hp := pair i
  have hs : ∑ _i : ι, 2 < ∑ i, hits i := sum_lt_sum
    (fun j _ => pair j) ⟨i, mem_univ _, by omega⟩
  simp only [sum_const, card_univ, smul_eq_mul] at hs
  rw [Nat.mul_comm] at hs
  omega

theorem overlap {x : ℝ} (hx : 1 < x) :
    0 < (x^3 + 3/x)/4 - 1 := by
  have hp : 0 < x := by linarith
  have h : (x^3 + 3/x)/4 - 1 = (x-1)^2 * (x^2+2*x+3)/(4*x) := by
    field_simp
    ring
  rw [h]
  have h₁ : 0 < x-1 := by linarith
  positivity

def hinge (u : ℝ) : ℝ := Real.exp (-3*u) / 3

def joint (u v : ℝ) : ℝ :=
  Real.exp (-3 * max u v) * (2/9 + |u-v|/3)

theorem compensated {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 < joint u v - 2*hinge u*hinge v ∧
    joint u v - 2*hinge u*hinge v < joint u v := by
  have hm : max u v < u+v := max_lt (by linarith) (by linarith)
  have he : Real.exp (-3*u) * Real.exp (-3*v) < Real.exp (-3*max u v) := by
    rw [← Real.exp_add, Real.exp_lt_exp]
    linarith
  unfold joint hinge
  constructor
  · linarith only [he, mul_nonneg (Real.exp_pos (-3*max u v)).le (abs_nonneg (u-v))]
  · exact sub_lt_self _ (by positivity)

theorem first_cut (F P : ℕ → ℝ) (n : ℕ) :
    (∏ i ∈ range n, F i) = (∏ i ∈ range n, (F i-P i)) +
      ∑ i ∈ range n, (∏ j ∈ range i, (F j-P j)) * P i *
        ∏ j ∈ Ico (i+1) n, F j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, prod_range_succ, sum_range_succ, Ico_self, prod_empty,
      add_mul, sum_mul]
    have hs : (∑ i ∈ range n, ((∏ j ∈ range i, (F j-P j)) * P i *
        ∏ j ∈ Ico (i+1) n, F j) * F n) =
        ∑ i ∈ range n, (∏ j ∈ range i, (F j-P j)) * P i *
          ∏ j ∈ Ico (i+1) (n+1), F j := by
      exact sum_congr rfl fun i hi => by
        rw [prod_Ico_succ_top (show i+1 ≤ n from mem_range.mp hi), mul_assoc]
    rw [hs]
    ring

theorem path {u : ℕ → ℝ} (hp : ∀ i, 0 < u i) (n : ℕ) :
    let F := fun i => joint (u i) (u (i+1))
    let P := fun i => 2 * hinge (u i) * hinge (u (i+1))
    0 < (∏ i ∈ range (n+1), (F i-P i)) ∧
      (∏ i ∈ range (n+1), (F i-P i)) < ∏ i ∈ range (n+1), F i := by
  dsimp only
  have h (i : ℕ) := compensated (hp i) (hp (i+1))
  constructor
  · exact prod_pos fun i _ => (h i).1
  · induction n with
    | zero => simpa using (h 0).2
    | succ n ih =>
      rw [prod_range_succ, prod_range_succ (fun i => joint (u i) (u (i+1)))]
      exact mul_lt_mul ih (h (n+1)).2.le (h (n+1)).1
        (prod_nonneg fun i _ => ((h i).1.trans (h i).2).le)

theorem shared_link :
    ((1/4)/(9/2) + (3/4)/(13/2) - 1/6) / 36 = (1/8424 : ℝ) := by norm_num

theorem retained {x y : ℝ} (hx : x = 1/2106) (hy : y = 4909/1892367360) :
    y - 6*x^2 = 29/23362560 ∧ (y - 6*x^2)/y = 2349/4909 := by
  rw [hx,hy]
  norm_num

theorem majorant :
    6 * (8/3 * (Real.sqrt ((12/11)^3) + Real.sqrt ((12/13)^3) - 2)) < 1/2 := by
  have hx : Real.sqrt ((12/11)^3) < 1140/1000 := by
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hy : Real.sqrt ((12/13)^3) < 888/1000 := by
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  linarith

end Gromov.Quantum.Interactions
