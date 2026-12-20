module
public import wave3.mixed_hessian.construct
public import wave3.higher_freeness.scaling
public import Mathlib.Algebra.Field.Periodic
@[expose] public section
noncomputable section
namespace Wave3.MixedHessian
open Matrix Real Topology Filter

def adjusted (r t s : ℝ) : Matrix Block Block ℝ :=
  of fun i j => Sum.elim (fun l =>
      upper l (col j).1 (col j).2 + r * correction l.castSucc t s (col j).1 (col j).2)
    (fun l => lower l t s (col j).1 (col j).2) i

lemma perX (r s : ℝ) : Function.Periodic (fun t => adjusted r t s) (2*π) := by
  intro t
  have e (l) : theta l (t+2*π) s = theta l t s + (h l 0:ℝ)*(2*π) := by unfold theta; ring
  simp only [adjusted,correction,lower,e,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]

lemma perY (r t : ℝ) : Function.Periodic (adjusted r t) (2*π) := by
  intro s
  have e (l) : theta l t (s+2*π) = theta l t s + (h l 1:ℝ)*(2*π) := by unfold theta; ring
  simp only [adjusted,correction,lower,e,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]

theorem uniform (h : ∀ t s, (leading t s).det ≠ 0) :
    ∃ L : ℝ, 0 < L ∧ ∀ t s, (adjusted L⁻¹ t s).det ≠ 0 := by
  let T := Set.Icc (0:ℝ) (2*π)
  let A (z : ℝ × (↥T × ↥T)) := adjusted z.1 z.2.1.val z.2.2.val
  have hc : Continuous A := by
    apply continuous_matrix
    rintro (i|i) j <;> simp only [A,adjusted,of_apply,Sum.elim_inl,Sum.elim_inr,
      correction,lower,theta] <;> fun_prop
  have hn (z) : (A (0,z)).det ≠ 0 := by
    simpa [A,adjusted,leading] using h z.1.val z.2.val
  obtain ⟨N,hN,hpos⟩ := ((Wave3.HigherFreeness.Scaling.tube A hc hn).and
    (eventually_gt_atTop 0)).exists
  refine ⟨N,by positivity,fun t s => ?_⟩
  obtain ⟨x,hx,ex⟩ := (perX (N:ℝ)⁻¹ s).exists_mem_Ico₀ two_pi_pos t
  obtain ⟨y,hy,ey⟩ := (perY (N:ℝ)⁻¹ x).exists_mem_Ico₀ two_pi_pos s
  change adjusted (N:ℝ)⁻¹ t s = adjusted (N:ℝ)⁻¹ x s at ex
  rw [ex,ey]
  exact hN (⟨x,hx.1,hx.2.le⟩,⟨y,hy.1,hy.2.le⟩)
end Wave3.MixedHessian
