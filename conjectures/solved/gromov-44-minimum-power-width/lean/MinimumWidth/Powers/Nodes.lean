module

public import MinimumWidth.Powers.MomentMatrix
public import HigherOrderPDE.Waring.Cone.Knots
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

open Matrix
open HigherOrderPDE.Waring.Exact (node node_injective moments)
open HigherOrderPDE.Waring.Cone (root root_pow)

structure Nodes (p : ℕ) where
  a : Vec p ℝ
  b : Vec p ℝ
  d : Vec p ℝ
  vanish : ∀ j k, j+k=p → moment a b j k = 0
  tangent : ∀ j k, j+k+1=p → j ≤ 1 → pair a b j k d = 0
  regular : IsUnit (basic a b).det
  corner : board a b (side b d 1) = basic a b

variable {p : ℕ}

lemma weights_live (w : Vec p ℝ) (hw : ∀ j : ℕ, j ≤ p+2 →
    ∑ i, w i * node i ^ j = if j = p+2-1 then 1 else 0) : ∀ i, w i ≠ 0 := by
  intro i hi
  let v : Fin (p+1) → ℝ := fun j => w (i.succAbove j)
  let r : Fin (p+1) → ℝ := fun j => node (i.succAbove j)
  have hr : Function.Injective r := node_injective.comp (Fin.succAbove_right_injective (p := i))
  have hz : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hr
    intro k
    have hh := hw k.val (by omega)
    rw [ite_eq_right (by omega), Fin.sum_univ_succAbove _ i, hi, zero_mul, zero_add] at hh
    exact hh
  have hh := hw (p+2-1) (by omega)
  rw [ite_eq_left rfl, Fin.sum_univ_succAbove _ i, hi, zero_mul, zero_add] at hh
  have hv (j : Fin (p+1)) : w (i.succAbove j) = 0 := congrFun hz j
  simp [hv] at hh

def abscissa (b : Vec p ℝ) : Vec p ℝ := fun i => node i * b i
def rim (b : Vec p ℝ) : Vec p ℝ := fun i => node i ^ (p-1) * b i

lemma nodes_injective (b : Vec p ℝ) (hb : ∀ i, b i ≠ 0) :
    Function.Injective (basic (abscissa b) b).mulVec := by
  intro x y he
  have ht (i : Slots p) (hi : p ≤ i.val) : x i = y i := by
    have h := congrFun he i
    rw [basic, board_end _ _ _ _ _ hi, board_end _ _ _ _ _ hi] at h
    exact h
  let r : Fin p → ℝ := fun i => node (i.castAdd 2)
  let v : Fin p → ℝ := fun i => b (i.castAdd 2) ^ (p-1) * (x (i.castAdd 2) - y (i.castAdd 2))
  have hr : Function.Injective r := by
    intro i j h
    have hx : i.castAdd 2 = j.castAdd 2 := node_injective h
    have heq := congrArg Fin.val hx
    exact Fin.ext heq
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hr
    intro j
    have h := congrFun he (j.castAdd 2)
    have hj : (j.castAdd 2).val < p := j.isLt
    rw [basic_pair _ _ _ _ hj, basic_pair _ _ _ _ hj] at h
    apply sub_eq_zero.mpr at h
    rw [pair, pair, ← Finset.sum_sub_distrib, Fin.sum_univ_add] at h
    have hzero (i : Fin 2) : x (i.natAdd p) = y (i.natAdd p) := ht _ (by simp)
    simp only [hzero, sub_self, Finset.sum_const_zero, add_zero] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    simp only [v,r,abscissa,Fin.val_castAdd, mul_pow]
    have hb' : (b (i.castAdd 2)) ^ (p-1) =
        b (i.castAdd 2) ^ j.val * b (i.castAdd 2) ^ (p-1-j.val) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hb']
    ring
  funext i
  by_cases hi : p ≤ i.val
  · exact ht i hi
  let j : Fin p := ⟨i.val,by omega⟩
  have h : b i ^ (p-1) * (x i - y i) = 0 := congrFun hv j
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (hb i)))

lemma rim_corner (hp : 3 ≤ p) (b : Vec p ℝ) :
    board (abscissa b) b (side b (rim b) 1) = basic (abscissa b) b := by
  have hh : side b (rim b) 1 = fun i => (abscissa b i) ^ (p-1) := by
    funext i
    rw [side, one_mul, rim, abscissa, mul_pow]
    have he : b i ^ (p-1) = b i ^ (p-2) * b i := by
      rw [← pow_succ, show p-2+1=p-1 by omega]
    rw [he]
    ring
  rw [hh]
  rfl

theorem nodes (hp : 3 ≤ p) (ho : Odd p) : Nonempty (Nodes p) := by
  obtain ⟨w, hw⟩ := moments (p := p+2) (by omega)
  let b : Vec p ℝ := fun i => root p (w i)
  have hb (i : Slots p) : b i ^ p = w i := root_pow ho _
  have hn (i) : b i ≠ 0 := by
    intro hz
    exact weights_live w hw i (by rw [← hb, hz, zero_pow ho.pos.ne'])
  refine ⟨abscissa b, b, rim b, ?_, ?_, (isUnit_iff_isUnit_det _).mp
    (mulVec_injective_iff_isUnit.mp (nodes_injective b hn)), rim_corner hp b⟩
  · intro j k hj
    have h := hw j (by omega)
    rw [ite_eq_right (by omega)] at h
    rw [moment, ← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [abscissa, mul_pow, mul_assoc, ← pow_add, hj, hb, mul_comm]
  intro j k hj hj'
  have h := hw (j + (p-1)) (by omega)
  rw [ite_eq_right (by omega)] at h
  rw [pair, ← h]
  apply Finset.sum_congr rfl
  intro i _
  rw [abscissa, rim, mul_pow, pow_add, ← hb]
  have he : b i ^ p = b i ^ j * b i ^ k * b i := by rw [← pow_add, ← pow_succ, hj]
  rw [he]
  ring

end Wave3.Width.Powers
end
