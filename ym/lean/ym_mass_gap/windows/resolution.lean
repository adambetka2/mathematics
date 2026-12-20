module

public import ym_mass_gap.windows.radial

/-! Two regimes for the number of exactly matched lags. The construction
uses a new pair at each refinement. It does not assert that fixed continuum
functions agree on a dense set. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Polynomial Polynomial.Chebyshev Finset Filter Topology
namespace YMMassGap.Windows
variable {n j : ℕ} {x h t : ℝ}

/-- Even when n²h is bounded away from zero, the massless part retains a
fixed fraction of the t⁻⁸ profile. -/
theorem visible (n : ℕ) (hh : 0 < h) (hs : h ≤ 1/2)
    {B : ℝ} (hb : (n:ℝ)^2 * h ≤ B) (ht : 0 < t) :
    line 0 t / (1 + (cosh (√(16*B))-1)/2) ≤ light n h t ∧ heavy n h t ≤ line 1 t := by
  obtain ⟨_,u,v,_⟩ := radial_bounds n hh ht
  refine ⟨le_trans ?_ v,u⟩
  have sm : |n * arcosh (point h)| ≤ √(16*B) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt ((price_estimate n hh hs).trans (mul_le_mul_of_nonneg_left hb (by norm_num)))
  have cmp := cosh_le_cosh.mpr (sm.trans (le_abs_self _))
  apply div_le_div_of_nonneg_left (by unfold line; positivity) (by linarith [cost_nn n h])
  unfold cost excess
  linarith only [cmp]

variable {N : ℕ → ℕ} {a : ℕ → ℝ}
theorem distinct_limits
    (ha : ∀ᶠ l in atTop, 0 < a l ∧ a l ≤ 1/2)
    (thin : Tendsto (fun l => (N l:ℝ)^2 * a l) atTop (𝓝 0)) (ht : 0 < t) :
    Tendsto (fun l => heavy (N l) (a l) t) atTop (𝓝 (exp (-t) / t^8)) ∧
    Tendsto (fun l => light (N l) (a l) t) atTop (𝓝 (1 / t^8)) := by
  have w (x : ℝ) : Tendsto (fun l => line x t / (1+cost (N l) (a l))) atTop (𝓝 (line x t)) := by
    simpa using! (tendsto_const_nhds (x:=line x t)).div
      ((cost_limit ha thin).const_add 1) (by norm_num)
  have f := tendsto_of_tendsto_of_tendsto_of_le_of_le' (w 1) tendsto_const_nhds
    (ha.mono fun l h => (radial_bounds (N l) h.1 ht).1)
    (ha.mono fun l h => (radial_bounds (N l) h.1 ht).2.1)
  have g := tendsto_of_tendsto_of_tendsto_of_le_of_le' (w 0) tendsto_const_nhds
    (ha.mono fun l h => (radial_bounds (N l) h.1 ht).2.2.1)
    (ha.mono fun l h => (radial_bounds (N l) h.1 ht).2.2.2)
  simpa only [line,neg_one_mul,neg_zero,zero_mul,exp_zero] using And.intro f g

/-- Adding a common high-energy atom with vanishing weight leaves the
macroscopic limits distinct. -/
theorem regular_limits {w : ℕ → ℝ}
    (ha : ∀ᶠ l in atTop, 0 < a l ∧ a l ≤ 1/2)
    (thin : Tendsto (fun l => (N l:ℝ)^2 * a l) atTop (𝓝 0))
    (hw : ∀ᶠ l in atTop, 0 ≤ w l) (small : Tendsto w atTop (𝓝 0)) (ht : 0 ≤ t) :
    Tendsto (fun l => hard (N l) (a l) (w l) t) atTop (𝓝 (exp (-t) / (1+t)^2)) ∧
    Tendsto (fun l => soft (N l) (a l) (w l) t) atTop (𝓝 (1 / (1+t)^2)) := by
  have w' (x : ℝ) : Tendsto (fun l => x / (1+cost (N l) (a l))) atTop (𝓝 x) := by
    simpa using! (tendsto_const_nhds (x:=x)).div ((cost_limit ha thin).const_add 1) (by norm_num)
  have f := tendsto_of_tendsto_of_tendsto_of_le_of_le' (w' (exp (-t))) tendsto_const_nhds
    (ha.mono fun l h => (upper_bounds (N l) h.1 ht).1)
    (ha.mono fun l h => (upper_bounds (N l) h.1 ht).2)
  have g := tendsto_of_tendsto_of_tendsto_of_le_of_le' (w' 1) tendsto_const_nhds
    (ha.mono fun l h => (lower_bounds (N l) h.1 ht).1)
    (ha.mono fun l h => (lower_bounds (N l) h.1 ht).2)
  have atom : Tendsto (fun l => w l * exp (-(1/a l)*t)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
      (hw.mono fun _ h => mul_nonneg h (exp_pos _).le) ?_
    filter_upwards [ha,hw] with l hl hl'
    exact mul_le_of_le_one_right hl' (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (one_div_nonneg.mpr hl.1.le)) ht))
  constructor
  · simpa only [sub_zero,one_mul,add_zero] using!
      (((small.const_sub 1).mul (f.div_const ((1+t)^2))).add atom)
  · simpa only [sub_zero,one_mul,add_zero] using!
      (((small.const_sub 1).mul (g.div_const ((1+t)^2))).add atom)

def noise (u : ℝ) := 1 / (1+u)

lemma noise_bounds {u : ℝ} (hu : 0 < u) : 0 < noise u ∧ noise u < 1 :=
  ⟨by unfold noise; positivity,(div_lt_iff₀ (by linarith : 0 < 1+u)).mpr (by linarith)⟩

lemma noise_vanish : Tendsto noise atTop (𝓝 0) := by
  unfold noise
  simpa only [one_div,id_eq] using!
    (tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_id).inv_tendsto_atTop

/-- With spacing exp(-u), even the common one-step loss times exp(εu)
diverges for every positive ε. -/
theorem large_loss (N : ℝ → ℕ) {ε : ℝ} (p : 0 < ε) :
    Tendsto (fun u : ℝ => exp (ε*u) *
      (1 - soft (N u) (exp (-u)) (noise u) (exp (-u)))) atTop atTop := by
  have small : Tendsto (fun u : ℝ => (1+u) * exp (-ε*u)) atTop (𝓝 0) := by
    have e := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 ε p)
    have f := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 ε p)
    simpa only [rpow_one,rpow_zero,one_mul,add_zero,add_mul] using f.add e
  have top : Tendsto (fun u : ℝ => ((1+u)*exp (-ε*u))⁻¹) atTop atTop := by
    apply Tendsto.inv_tendsto_nhdsGT_zero
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨small,(eventually_gt_atTop (0:ℝ)).mono fun u hu =>
      Set.mem_Ioi.mpr (by positivity)⟩
  have b := top.atTop_mul_const (show 0 < 1-exp (-1) by
    rw [sub_pos,exp_lt_one_iff]; norm_num)
  refine tendsto_atTop_mono' atTop ?_ b
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  have w := mul_le_mul_of_nonneg_left (common_loss (N u) (exp_pos (-u)) (noise_bounds hu).2.le)
    (exp_pos (ε*u)).le
  apply le_trans _ w
  simp only [noise,neg_mul,exp_neg,mul_inv,inv_inv]
  exact le_of_eq (by ring)

end YMMassGap.Windows
