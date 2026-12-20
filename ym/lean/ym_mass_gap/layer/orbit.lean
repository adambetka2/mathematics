module

public import ym_mass_gap.layer.precision
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Error estimates for the entire gauge orbit distance from a flat
slice. The optimization and rounding arguments are on paper. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset
namespace YMMassGap.Layer

/-- The arithmetic in normalizing correlated quaternion Gaussians.
u is the real part of their correlation, r its squared modulus. -/
theorem rounding {u r : ℝ} (hu : u^2 ≤ r) :
    (1-2*u+r) + 2*(1-r) ≤ 2*(2-2*u) := by
  nlinarith only [sq_nonneg (1-u),hu]

/-- Unequal lengths above the constraint cannot improve a chord
after both endpoint variances are normalized to one. -/
theorem unit_chord {s t u : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hu : u ≤ 1) :
    2-2*u ≤ s^2+t^2-2*s*t*u := by
  have p : 0 ≤ s*t-1 := by nlinarith
  linarith only [mul_nonneg p (sub_nonneg.mpr hu),sq_nonneg (s-t)]

/-- Compare the resolvent trace to its regularization at inverse volume.
The four-dimensional spin has four copies of the scalar diagonal bound. -/
theorem regularized {ι : Type*} (s : Finset ι) (l w : ι → ℝ)
    {μ a : ℝ} (hm : 0 < μ) (hl : ∀ i ∈ s, 0 < l i) (hw : ∀ i ∈ s, w i ≤ l i)
    (diag : ∑ i ∈ s, w i/(l i+μ) ≤ 8*a)
    (tr : ∑ i ∈ s, μ/(l i+μ) ≤ 8) :
    ∑ i ∈ s, w i/l i ≤ 8*(a+1) := by
  have h (i : ι) (hi : i ∈ s) : w i/l i ≤ w i/(l i+μ)+μ/(l i+μ) := by
    have d := hl i hi
    rw [← add_div,div_le_div_iff₀ d (by positivity)]
    nlinarith [hw i hi]
  refine le_trans (sum_le_sum h) ?_
  rw [sum_add_distrib]
  linarith

/-- Spread the log cost according to the leverage of each eigendirection. -/
theorem lever {b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) (hv : u ≤ 1) :
    -log (1-(1-b⁻¹)*u) ≤ u*log b := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr (inv_pos.mpr hb))
    (Set.mem_Ioi.mpr (show (0:ℝ) < 1 by norm_num)) hu (sub_nonneg.mpr hv)
    (show u+(1-u) = 1 by ring)
  simp only [smul_eq_mul,log_inv,log_one,mul_zero,add_zero] at h
  rw [show 1-(1-b⁻¹)*u = u*b⁻¹+(1-u)*1 by ring]
  linarith

theorem global_cost {b s τ Δ charge : ℝ}
    (hb : 1+8*log b ≤ b) (round : s ≤ τ)
    (trace : charge ≤ 4*(τ+1)*log b)
    (shift : (b-1)*τ/2 ≤ Δ+charge) :
    ((b-1)/2-4*log b)*s-4*log b ≤ Δ := by
  linarith only [trace,shift,mul_le_mul_of_nonneg_right round
    (show 0 ≤ (b-1)/2-4*log b by linarith)]

/-- The large-orbit comparison loses an additive 4 log b. Below
the indicated radius the small-current estimate takes over. -/
theorem patch {b s D Δ : ℝ} (hb : 1 ≤ b) (hd : 1 ≤ D) (hs : 0 ≤ s)
    (large : ((b-1)/2-4*log b)*s-4*log b ≤ Δ)
    (small : 2048*D^2*s ≤ 1 → (b-1600*D^2)*s ≤ Δ) :
    (b/2-10000*D^2*(1+log b))*s ≤ Δ := by
  have hl := log_nonneg hb
  have h : 0 ≤ (D^2-1)*s := mul_nonneg (by nlinarith) hs
  have k := mul_nonneg hl (mul_nonneg (sq_nonneg D) hs)
  rcases le_total (2048*D^2*s) 1 with q|q
  · linarith only [small q,k,mul_nonneg (by linarith : 0 ≤ b) hs,
      mul_nonneg (sq_nonneg D) hs]
  · linarith only [large,mul_le_mul_of_nonneg_left q hl,k,h,hs,mul_nonneg hl h]

end YMMassGap.Layer
