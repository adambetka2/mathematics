module

public import ym_mass_gap.shift.halfplane
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Taking a tempered boundary without losing the exponential rate

If the regularized waves and their normal derivatives grow like
r⁻ᵐ, the Taylor polynomial back to height zero has uniformly bounded
derivative in r. Its extra terms have boundary value zero. Uniform
convergence on the real-time axis now suffices, by the maximum principle.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Complex Set Filter
open scoped Topology

namespace YMMassGap.Shift.Wave

def coef (n : ℕ) (r : ℝ) : ℂ := (-r:ℂ)^n / (n.factorial:ℂ)

theorem coef_deriv (n : ℕ) (r : ℝ) :
    HasDerivAt (coef (n+1)) (-coef n r) r := by
  have h : HasDerivAt (fun x : ℝ => -(x:ℂ)) (-1) r := by
    simpa using! (hasDerivAt_id' r).ofReal_comp.neg
  have np : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  convert (h.pow (n+1)).div_const ((n+1).factorial:ℂ) using 1
  · rfl
  · simp only [coef,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp

abbrev Jets := ℕ → ℝ → ℂ → ℂ

variable (F : Jets)

def back : ℕ → ℝ → ℂ → ℂ
  | 0 => F 0
  | n+1 => fun r => back n r + coef (n+1) r • F (n+1) r

theorem back_deriv {r : ℝ} {z : ℂ}
    (d : ∀ k, HasDerivAt (fun s => F k s z) (F (k+1) r z) r) (n : ℕ) :
    HasDerivAt (fun s => back F n s z) (coef n r * F (n+1) r z) r := by
  induction n with
  | zero => simpa [back,coef] using d 0
  | succ n ih =>
    have H := ih.add ((coef_deriv n r).mul (d (n+1)))
    convert H using 1
    · rfl
    · ring

theorem back_fast {γ r : ℝ} (h : ∀ k, Fast γ (F k r)) (n : ℕ) :
    Fast γ (back F n r) := by
  induction n with
  | zero => exact h _
  | succ n ih => exact ih.add ((h _).smul _)

theorem back_boundary {y : ℂ} {a : ℕ → ℂ}
    (l : ∀ k, Tendsto (fun r => F k r y) (𝓝[>] 0) (𝓝 (a k))) (n : ℕ) :
    Tendsto (fun r => back F n r y) (𝓝[>] 0) (𝓝 (a 0)) := by
  induction n with
  | zero => exact l 0
  | succ n ih =>
    have c : Continuous (coef (n+1)) := by unfold coef; fun_prop
    have d : Tendsto (coef (n+1)) (𝓝[>] 0) (𝓝 0) := by
      have e : coef (n+1) 0 = 0 := by simp [coef]
      rw [← e]
      exact c.continuousWithinAt.tendsto
    have u := ih.add (d.mul (l (n+1)))
    rw [zero_mul,add_zero] at u
    exact u

variable {F} {γ K C : ℝ} {m : ℕ} {φ : ℂ → ℂ}

/-- For each imaginary-axis point the boundary limit may depend on
the point. All these limits are reached at the same linear rate. -/
theorem boundary_error
    (d : ∀ k r, 0 < r → ∀ z ∈ closed, HasDerivAt (fun s => F k s z) (F (k+1) r z) r)
    (b : ∀ r ∈ Ioc (0:ℝ) 1, ∀ z ∈ closed, r^m * ‖F (m+1) r z‖ ≤ C)
    {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) {y : ℂ} (hy : y ∈ closed)
    {a : ℕ → ℂ} (l : ∀ k, Tendsto (fun r => F k r y) (𝓝[>] 0) (𝓝 (a k))) :
    ‖a 0 - back F m r y‖ ≤ C / m.factorial * r := by
  have deriv (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) := back_deriv F (fun k => d k s hs.1 y hy) m
  have bound (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
      ‖coef m s * F (m+1) s y‖ ≤ C / m.factorial := by
    rw [coef,norm_mul,norm_div,norm_pow,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hs.1,Complex.norm_natCast,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (b _ hs _ hy) (by positivity)
  have hc : Tendsto (fun s : ℝ => C / m.factorial * ‖s-r‖) (𝓝[>] 0)
      (𝓝 (C / m.factorial * r)) := by
    have cu : Continuous (fun s : ℝ => C / m.factorial * ‖s-r‖) := by fun_prop
    simpa [abs_of_pos hr.1] using (cu.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  refine le_of_tendsto_of_tendsto ((back_boundary F l m).sub_const _).norm hc ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (deriv x hx).hasDerivWithinAt) bound (convex_Ioc _ _) hr hs


theorem Fast.zero_rate (h : Fast γ φ) (hγ : 0 ≤ γ) : Fast 0 φ := by
  obtain ⟨d,M,hm⟩ := h
  refine ⟨d,M,fun z hz => ?_⟩
  apply le_trans _ (hm z hz)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hγ (show 0 ≤ z.re from hz))) (norm_nonneg _)

/-- It suffices to know the growth order for the last derivative,
and pointwise convergence of the real-time boundary readings. -/
theorem boundary_fast (hγ : 0 ≤ γ)
    (d : ∀ k r, 0 < r → ∀ z ∈ closed, HasDerivAt (fun s => F k s z) (F (k+1) r z) r)
    (b : ∀ r ∈ Ioc (0:ℝ) 1, ∀ z ∈ closed, r^m * ‖F (m+1) r z‖ ≤ C)
    (h : ∀ k r, 0 < r → Fast γ (F k r))
    (p : Fast 0 φ)
    (lim : ∀ x : ℝ, ∃ a : ℕ → ℂ, a 0 = φ (x*I) ∧
      ∀ k, Tendsto (fun r => F k r (x*I)) (𝓝[>] 0) (𝓝 (a k))) :
    Fast γ φ := by
  obtain ⟨K,hK⟩ := p.2
  have bφ : ∀ z ∈ closed, ‖φ z‖ ≤ K := by simpa using hK
  apply fast_limit hγ p.1 bφ
  intro ε he
  have t : Tendsto (fun r : ℝ => C / m.factorial * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (continuous_const.mul continuous_id' :
      Continuous (fun r : ℝ => C / m.factorial * r)).continuousWithinAt
        (x:=0) (s:=Ioi 0) |>.tendsto
  obtain ⟨r,hr,hr'⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
    (t.eventually (gt_mem_nhds he))).exists
  have good := back_fast F (fun k => h k r hr.1) m
  refine ⟨back F m r,good,fun z hz => ?_⟩
  have u (x : ℝ) : ‖(φ - back F m r) (x*I)‖ ≤ ε := by
    obtain ⟨a,ha,l⟩ := lim x
    rw [Pi.sub_apply,← ha]
    exact (boundary_error d b hr (by simp [closed]) l).trans hr'.le
  simpa using (p.sub (good.zero_rate hγ)).strong le_rfl u z hz

end YMMassGap.Shift.Wave
