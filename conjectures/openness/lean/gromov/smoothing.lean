module

public import gromov.residual

@[expose] public section

/-! A finite propagation smoothing family with variable approximation order. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Convolution Topology
open Gromov.Targets Filter Metric Set MeasureTheory ContinuousLinearMap

namespace Gromov.Nash

variable {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : R n → F} {B : ℝ} {j : ℕ}

variable {t : ℝ} {p : ℕ}

def smooth (t : ℝ) (p : ℕ) (f : R n → F) : R n → F :=
  scale t (scale t⁻¹ f - rest p (scale t⁻¹ f))

theorem smooth_reg (hf : ContDiff ℝ ∞ f) (t : ℝ) (p : ℕ) :
    ContDiff ℝ ∞ (smooth t p f) :=
  scale_smooth ((scale_smooth hf t⁻¹).sub (rest_smooth (scale_smooth hf _) p)) t

theorem smooth_compact (hc : HasCompactSupport f) (ht : 0 < t) (p : ℕ) :
    HasCompactSupport (smooth t p f) := by
  have H := scale_compact hc (inv_ne_zero ht.ne')
  exact scale_compact (H.sub (rest_compact H p)) ht.ne'

theorem smooth_high (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : R n → F} {b t : ℝ}, ContDiff ℝ ∞ g →
      HasCompactSupport g → Bound 0 g b → 0 < t → ∀ p : ℕ,
      Bound j (smooth t p g) (C * t^j * 2^p * b) := by
  obtain ⟨C,hC,H⟩ := remove_high n F j
  refine ⟨C,hC,fun {g b t} hg hc hb ht p => ?_⟩
  have h := scale_smooth hg t⁻¹
  have hb' : Bound 0 (scale t⁻¹ g) b := bound_zero.mpr fun _ => bound_zero.mp hb _
  exact (scale_bound (h.sub (rest_smooth h p))
    (H h (scale_compact hc (inv_ne_zero ht.ne')) hb' p) ht.le).mono (le_of_eq (by ring))

theorem smooth_error [CompleteSpace F] (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ht : 0 < t) {r : ℕ} (hr : r ≤ p) (h : Bound (j+r) f B) :
    Bound j (f - smooth t p f) (2^p * B / t^r) := by
  have he : f - smooth t p f = scale t (rest p (scale t⁻¹ f)) := by
    funext x
    simp [smooth,scale,inv_smul_smul₀ ht.ne']
  rw [he]
  have hs := scale_smooth hf t⁻¹
  refine (scale_bound (rest_smooth hs p) (rest_gain hs (scale_compact hc (inv_ne_zero ht.ne'))
    hr (scale_bound hf h (inv_nonneg.mpr ht.le))) ht.le).mono (le_of_eq ?_)
  rw [pow_add,inv_pow,inv_pow]
  field_simp

theorem smooth_local [CompleteSpace F] (ht : 0 < t) (p : ℕ) (x : R n)
    (hz : ∀ y, dist y x ≤ p / t → f y = 0) : smooth t p f x = 0 := by
  have e : rest p (scale t⁻¹ f) (t • x) = 0 := by
    apply rest_local
    intro y hy
    apply hz
    calc
      dist (t⁻¹ • y) x = ‖t⁻¹ • (y - t • x)‖ := by
        rw [smul_sub,inv_smul_smul₀ ht.ne',dist_eq_norm_sub]
      _ ≤ p / t := by
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),← dist_eq_norm_sub,
          div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr ht.le)
  change scale t⁻¹ f (t • x) - rest p (scale t⁻¹ f) (t • x) = 0
  rw [e,sub_zero,scale,inv_smul_smul₀ ht.ne']
  exact hz x (by rw [dist_self]; positivity)

end Gromov.Nash
end
