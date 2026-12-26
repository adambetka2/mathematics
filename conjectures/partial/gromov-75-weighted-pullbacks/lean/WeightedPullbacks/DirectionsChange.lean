module

public import WeightedPullbacks.Dilation

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}

abbrev Change (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def along (u : Vec n) : Module.End ℝ (Scalar n ℝ) where
  toFun x b := ∑ i, u i * delta i x b
  map_add' x y := by ext; simp [delta, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by ext; simp [delta, Finset.mul_sum,mul_left_comm]

lemma along_comm (u v : Vec n) (x : Scalar n ℝ) :
    along u (along v x) = along v (along u x) := by
  funext b
  simp only [along, LinearMap.coe_mk,AddHom.coe_mk,delta, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    by rw [add_right_comm, mul_left_comm]

def repeated (A : Change n) : List (Fin n) → Module.End ℝ (Scalar n ℝ)
  | [] => LinearMap.id
  | i :: l => (repeated A l).comp (along (A i))

lemma repeated_perm (A : Change n) {l m : List (Fin n)} (h : l.Perm m) :
    repeated A l = repeated A m := by
  induction h with
  | nil => rfl
  | cons i _ ih => rw [repeated,repeated,ih]
  | swap i j l =>
    apply LinearMap.ext
    intro x
    simp only [repeated,comp_apply]
    rw [along_comm]
  | trans _ _ h g => exact h.trans g

def coordinate (A : Change n) : Module.End ℝ (Scalar n ℝ) where
  toFun x b := repeated A (word_exists b).choose x 0
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

lemma coordinate_word (A : Change n) (x : Scalar n ℝ) (b : MI n) (l : List (Fin n))
    (h : ∀ i, l.count i = b i) :
    coordinate A x b = repeated A l x 0 := by
  have he := repeated_perm A (List.perm_iff_count.mpr fun i =>
    ((word_exists b).choose_spec i).trans (h i).symm)
  exact congrArg (fun F : Module.End ℝ (Scalar n ℝ) => F x 0) he

lemma coordinate_zero (A : Change n) (x : Scalar n ℝ) : coordinate A x 0 = x 0 :=
  coordinate_word A x 0 [] (by simp)

lemma delta_coordinate (A : Change n) (x : Scalar n ℝ) (i : Fin n) :
    delta i (coordinate A x) = coordinate A (along (A i) x) := by
  funext b
  exact coordinate_word A x (b+unitMI i) (i :: (word_exists b).choose) (by
    intro j
    by_cases h : i = j
    · subst j; simp [(word_exists b).choose_spec,unitMI]
    · simp [(word_exists b).choose_spec,unitMI,h,Ne.symm h])

lemma along_sum (u : Vec n) (x : Scalar n ℝ) : along u x = ∑ i, u i • delta i x := by
  funext b
  simp [along,Finset.sum_apply]

lemma times_sum {ι : Type} (s : Finset ι) (x : Scalar n ℝ) (g : ι → Scalar n ℝ) :
    times x (∑ i ∈ s, g i) = ∑ i ∈ s, times x (g i) := by
  classical
  funext b
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Pi.zero_apply]; exact times_local _ _ b (by simp)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,times_add,ih,Pi.add_apply]

lemma times_sum_left {ι : Type} (s : Finset ι) (x : Scalar n ℝ) (g : ι → Scalar n ℝ) :
    times (∑ i ∈ s, g i) x = ∑ i ∈ s, times (g i) x := by
  rw [show times (∑ i ∈ s, g i) x = times x (∑ i ∈ s, g i) from funext (times_symm _ _),times_sum]
  exact Finset.sum_congr rfl fun i _ => funext (times_symm _ _)

lemma along_product (u : Vec n) (x y : Scalar n ℝ) :
    along u (times x y) = times (along u x) y + times x (along u y) := by
  rw [along_sum,along_sum,along_sum,times_sum_left,times_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  funext b
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,delta_times,times_scale,times_scale_left,mul_add]

lemma coordinate_times (A : Change n) (x y : Scalar n ℝ) :
    coordinate A (times x y) = times (coordinate A x) (coordinate A y) := by
  funext b
  induction b using mi_induction generalizing x y with
  | base => simp only [coordinate_zero,times_zero]
  | step b i ih =>
    change delta i (coordinate A (times x y)) b = _
    rw [delta_coordinate,along_product,map_add,Pi.add_apply,ih,ih,times_next,
      delta_coordinate,delta_coordinate]

lemma along_coordinate (A : Change n) (u : Vec n) (x : Scalar n ℝ) :
    along u (coordinate A x) = coordinate A (along (Matrix.vecMul u A) x) := by
  rw [along_sum]
  simp_rw [delta_coordinate,←(coordinate A).map_smul,←map_sum (coordinate A)]
  congr 1
  funext b
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,along,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.vecMul,dotProduct,Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

lemma coordinate_mul (A B : Change n) (x : Scalar n ℝ) :
    coordinate A (coordinate B x) = coordinate (A*B) x := by
  funext b
  induction b using mi_induction generalizing x with
  | base => simp only [coordinate_zero]
  | step b i ih =>
    change delta i (coordinate A (coordinate B x)) b = delta i (coordinate (A*B) x) b
    rw [delta_coordinate,delta_coordinate,along_coordinate,ih]
    rfl

lemma coordinate_one (x : Scalar n ℝ) : coordinate 1 x = x := by
  funext b
  induction b using mi_induction generalizing x with
  | base => exact coordinate_zero _ _
  | step b i ih =>
    change delta i (coordinate 1 x) b = _
    rw [delta_coordinate,ih]
    simp [along,Matrix.one_apply,delta,ite_mul]

end Wave3.Pullbacks.Frame
end
