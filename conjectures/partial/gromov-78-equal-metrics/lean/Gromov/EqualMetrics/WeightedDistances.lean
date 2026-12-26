module

public import Gromov.EqualMetrics.GridProjection

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
variable {J : Type} [Fintype J]


variable {c d : J → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma zero_moment (hc : ∑ i, c i = 0) (hd : ∑ i, d i = 0) (v : J → E) :
    (∑ i, ∑ j, c i * d j * dist (v i) (v j) ^ 2) =
      -2 * inner ℝ (∑ i, c i • v i) (∑ j, d j • v j) := by
  calc
    _ = ∑ i, ∑ j, (c i * ‖v i‖ ^ 2 * d j + c i * (d j * ‖v j‖ ^ 2) +
        -2 * inner ℝ (c i • v i) (d j • v j)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [dist_eq_norm,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right]
          ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,hd,mul_zero,zero_add,← Finset.sum_mul,hc,
        zero_mul,inner_sum,sum_inner]
      rw [Finset.sum_comm]

lemma equal_moments {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (hc : ∑ i, c i = 0) (hd : ∑ i, d i = 0) {v : J → E} {w : J → F}
    (h : ∀ i j, c i ≠ 0 → d j ≠ 0 → dist (v i) (v j) = dist (w i) (w j)) :
    inner ℝ (∑ i, c i • v i) (∑ j, d j • v j) =
      inner ℝ (∑ i, c i • w i) (∑ j, d j • w j) := by
  apply mul_left_cancel₀ (show (-2:ℝ) ≠ 0 by norm_num)
  rw [← zero_moment hc hd,← zero_moment hc hd]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : c i = 0
  · simp [hi]
  by_cases hj : d j = 0
  · simp [hj]
  rw [h i j hi hj]

lemma close_mean {v : J → E} {y : E} {D : ℝ} (hc : ∑ i, c i = 1)
    (hp : ∀ i, 0 ≤ c i) (h : ∀ i, c i ≠ 0 → dist (v i) y ≤ D) :
    dist (∑ i, c i • v i) y ≤ D := by
  have he : (∑ i, c i • v i) - y = ∑ i, c i • (v i - y) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hc,one_smul]
  rw [dist_eq_norm,he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun i => c i * D) ?_).trans_eq ?_)
  · intro i _
    by_cases hi : c i = 0
    · simp [hi]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp i),← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (h i hi) (hp i)
  · rw [← Finset.sum_mul,hc,one_mul]

end Gromov.EqualMetrics.Folding
end
