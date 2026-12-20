module

public import gromov.curved.projective

@[expose] public section

/-! The unit round metric in central projection coordinates on an open hemisphere. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved

variable {n q : ℕ}

namespace Round

def D (y : R q) := 1 + dot y y
def ρ (y : R q) := (D y)⁻¹
def form (y : R q) : Mat q := fun i j =>
  (if i = j then ρ y else 0) - ρ y ^ 2 * y i * y j
def tensor (q : ℕ) : Tensors q (R q) := fun _ => form
def T (y : R q) : R q →L[ℝ] R q :=
  ContinuousLinearMap.id ℝ _ +
    (∑ i, y i • (ContinuousLinearMap.proj i : R q →L[ℝ] ℝ)).smulRight y

lemma dot_symm (u v : R q) : dot u v = dot v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma pos (y : R q) : 0 < D y := add_pos_of_pos_of_nonneg zero_lt_one
  (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

lemma ρ_smooth : ContDiff ℝ ∞ (ρ (q := q)) := by
  apply ContDiff.inv (f := D) _ (fun y => (pos y).ne')
  unfold D dot
  fun_prop

lemma form_smooth : ContDiff ℝ ∞ (form (q := q)) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  have h := ρ_smooth (q := q)
  unfold form
  split <;> fun_prop

lemma symm (y : R q) (i j : Fin q) : form y i j = form y j i := by
  unfold form
  simp only [eq_comm (a := i) (b := j)]
  ring

lemma T_smooth : ContDiff ℝ ∞ (T (q := q)) := by
  unfold T
  apply ContDiff.add contDiff_const
  apply ContDiff.smulRight
  · fun_prop
  · exact contDiff_id

lemma act (y w : R q) : T y w = w + dot y w • y := by
  have he : (∑ i, y i • (ContinuousLinearMap.proj i : R q →L[ℝ] ℝ)) w = dot y w := by
    exact map_sum (ContinuousLinearMap.apply ℝ ℝ w) (fun i =>
      y i • (ContinuousLinearMap.proj i : R q →L[ℝ] ℝ)) Finset.univ
  change w + (∑ i, y i • (ContinuousLinearMap.proj i : R q →L[ℝ] ℝ)) w • y = _
  rw [he]

lemma act_dot (y w v : R q) : dot v (T y w) = dot v w + dot y w * dot v y := by
  rw [act]
  simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_add,
    Finset.sum_add_distrib]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

lemma radial (y w : R q) : dot y (T y w) = D y * dot y w := by
  rw [act_dot,D]
  ring

lemma lower_form (y v : R q) (i : Fin q) :
    lower (form y) v i = ρ y * v i - ρ y ^ 2 * y i * dot y v := by
  simp only [lower,form,sub_mul,Finset.sum_sub_distrib,dot,Finset.mul_sum,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _)

lemma eval (y u v : R q) :
    contract (form y) u v = ρ y * dot u v - ρ y ^ 2 * dot y u * dot y v := by
  rw [← contraction]
  simp only [lower_form,mul_sub,Finset.sum_sub_distrib]
  congr 1
  · conv_rhs => rw [dot,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [show ρ y ^ 2 * dot y u * dot y v = (ρ y ^ 2 * dot y v) * dot y u by ring]
    conv_rhs => arg 2; unfold dot
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma dual (y w : R q) : lower (form y) (T y w) = ρ y • w := by
  funext i
  rw [lower_form,radial,act]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,ρ]
  have h := pos y
  field_simp
  ring

lemma metric (q : ℕ) : PseudoMetric (tensor q) := by
  refine ⟨⟨fun _ => form_smooth.contDiffOn,fun _ y _ => symm y,?_⟩,?_⟩
  · intro c d y _ _ i j
    rw [Compare.only c,Compare.only d]
    simp only [Compare.jac_id]
    simp [tensor,Compare.std,ite_mul,mul_ite]
  · intro d y _ u hu
    have hz := hu (T y u)
    change contract (form y) u (T y u) = 0 at hz
    rw [← contraction,dual] at hz
    have he (i : Fin q) : 0 ≤ u i * (ρ y • u) i := by
      rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]
      exact mul_nonneg (inv_nonneg.mpr (pos y).le) (mul_self_nonneg _)
    funext i
    have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => he j)).mp hz i (Finset.mem_univ _)
    simp only [Pi.smul_apply,smul_eq_mul,ρ,mul_eq_zero,inv_eq_zero,(pos y).ne',false_or,
      or_self] at hr
    exact hr

end Round

end Gromov.Curved
end
