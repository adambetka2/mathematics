module
public import wave3.free_tori.modulation
public import wave3.higher_freeness.scaling
@[expose] public section
noncomputable section
namespace Wave3.FreeTori.Mixed
open Matrix Filter
variable {n : ℕ} (U V : Fin n → ℝ → ℝ)

def M (z t : ℝ) :=
  fromBlocks
    (of fun i j : Fin n => -(1+z*U i t)*(if i=j then 1 else 0) - z*deriv (V i) t)
    (of fun i j : Fin n => -deriv (V i) t * (if i=j then 1 else 0) + deriv (deriv (U i)) t)
    (of fun i j : Fin n => z * (-V i t * (if i=j then 1 else 0) + deriv (U i) t))
    (of fun i j : Fin n => (if i=j then deriv (U i) t else 0)+deriv (deriv (V i)) t)

theorem large (hu : ∀ i, Loop (U i)) (hv : ∀ i, Loop (V i))
    (hd : ∀ t : ℝ, (Matrix.of fun i j : Fin n =>
      (if i = j then deriv (U i) t else 0) + deriv (deriv (V i)) t).det ≠ 0) :
    ∃ N : ℝ, N ≠ 0 ∧ ∀ t : ℝ, (M U V N⁻¹ t).det ≠ 0 := by
  let X := Set.Icc (0:ℝ) (2*Real.pi)
  let F := fun p : ℝ × X => M U V p.1 p.2
  have hc : Continuous F := by
    have hu0 (i) := (hu i).smooth.continuous
    have hu1 (i) := (hu i).d.smooth.continuous
    have hu2 (i) := (hu i).d.d.smooth.continuous
    have hv0 (i) := (hv i).smooth.continuous
    have hv1 (i) := (hv i).d.smooth.continuous
    have hv2 (i) := (hv i).d.d.smooth.continuous
    apply continuous_matrix
    rintro (i|i) (j|j) <;> simp only [F,M,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      fromBlocks_apply₂₁,fromBlocks_apply₂₂,of_apply] <;> by_cases he : i=j <;> simp [he] <;> fun_prop
  have hz (x : X) : (F (0,x)).det ≠ 0 := by
    have b : (of fun i j : Fin n => -(1+0*U i x)*(if i=j then 1 else 0) - 0*deriv (V i) x) = -1 := by
      ext i j
      by_cases h : i=j <;> simp [h]
    have c : (of fun i j : Fin n => 0 * (-V i x * (if i=j then 1 else 0) + deriv (U i) x)) = 0 := by
      ext
      simp
    simp only [F,M,b,c,det_fromBlocks_zero₂₁]
    exact mul_ne_zero (by simp [Matrix.det_neg]) (hd x)
  obtain ⟨N,hN,hn⟩ := ((HigherFreeness.Scaling.tube F hc hz).and (eventually_gt_atTop 0)).exists
  refine ⟨N,by positivity,fun t => ?_⟩
  have hp : Function.Periodic (M U V (N:ℝ)⁻¹) (2*Real.pi) := by
    intro a
    ext (i|i) (j|j) <;> simp [M,(hu i).period a,(hu i).d.period a,(hu i).d.d.period a,
      (hv i).period a,(hv i).d.period a,(hv i).d.d.period a]
  obtain ⟨y,hy,he⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos t
  rw [he]
  exact hN ⟨y,hy.1,hy.2.le⟩
end Wave3.FreeTori.Mixed
