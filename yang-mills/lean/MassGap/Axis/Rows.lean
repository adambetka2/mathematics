module

public import MassGap.Axis.Mean
public import Mathlib.Analysis.InnerProductSpace.Continuous

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace YMMassGap.Axis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {K : H →L[ℝ] H} {d : ℝ} {x : H}

structure Rows (K : H →L[ℝ] H) (Z : ℕ → ℝ) where
  Label : Type*
  v : Label → H
  dense : DenseRange v
  symm : ∀ a b, inner ℝ (K a) b = inner ℝ a (K b)
  reflect : ∀ i, ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n → ‖K^[n] (v i)‖^4 ≤ c * Z n

theorem growth (hs : ∀ a b, inner ℝ (K a) b = inner ℝ a (K b))
    {r : ℝ} (hr : 0 < r) (hx : r * ‖x‖ < ‖K x‖) (n : ℕ) :
    r^n * ‖x‖ ≤ ‖K^[n] x‖ := by
  have step (i : ℕ) : r * ‖K^[i] x‖ < ‖K^[i+1] x‖ := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      have hp : 0 < ‖K^[i+1] x‖ := lt_of_le_of_lt (by positivity) ih
      have cs : ‖K^[i+1] x‖^2 ≤ ‖K^[i] x‖ * ‖K^[i+1+1] x‖ := by
        rw [← real_inner_self_eq_norm_sq,Function.iterate_succ_apply' K (i+1),
          Function.iterate_succ_apply' K i,hs]
        exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      apply lt_of_mul_lt_mul_left _ (norm_nonneg (K^[i] x))
      linarith only [mul_lt_mul_of_pos_right ih hp,cs]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hr.le).trans (step n).le

theorem of_moments (hs : ∀ a b, inner ℝ (K a) b = inner ℝ a (K b))
    (hd : 0 ≤ d) {c : ℝ}
    (hu : ∃ᶠ n : ℕ in atTop, ‖K^[n] x‖^4 ≤ c * d^(4*n)) :
    ‖K x‖ ≤ d * ‖x‖ := by
  by_contra! h
  have hn : x ≠ 0 := by intro hx; simp [hx] at h
  have hp := norm_pos_iff.mpr hn
  obtain ⟨r,hdr,hr⟩ := exists_between ((lt_div_iff₀ hp).mpr h)
  have hrp := hd.trans_lt hdr
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hd hrp.le) ((div_lt_one hrp).mpr hdr)).pow 4
  have hlim : Tendsto (fun n : ℕ => c * ((d/r)^n)^4) atTop (𝓝 0) := by
    simpa using ht.const_mul c
  obtain ⟨n,hupper,hsmall⟩ := (hu.and_eventually (hlim.eventually
    (gt_mem_nhds (show 0 < ‖x‖^4 by positivity)))).exists
  have hbound := (pow_le_pow_left₀ (by positivity)
    (growth hs hrp ((lt_div_iff₀ hp).mp hr) n) 4).trans hupper
  rw [div_pow,div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity)] at hsmall
  rw [mul_pow,pow_mul' d] at hbound
  linarith only [hsmall,hbound]

variable {Z : ℕ → ℝ}

theorem Rows.bound (D : Rows K Z) (hd : 0 ≤ d)
    (hZ : ∃ᶠ n : ℕ in atTop, Z n ≤ d^(4*n)) : ‖K‖ ≤ d := by
  apply K.opNorm_le_bound hd
  intro x
  apply D.dense.induction_on x (p := fun y => ‖K y‖ ≤ d * ‖y‖)
    (isClosed_le K.continuous.norm (continuous_const.mul continuous_norm))
  intro i
  obtain ⟨c,hc,href⟩ := D.reflect i
  exact of_moments D.symm hd ((hZ.and_eventually (eventually_gt_atTop 0)).mono
    fun n hn => (href n hn.2).trans (mul_le_mul_of_nonneg_left hn.1 hc))

theorem rows_mean {V : ℕ → H →L[ℝ] H} {z : ℕ → ℕ → ℝ} {d : ℕ → ℝ}
    (R : ∀ i, Rows (V i) (z i)) (hd : ∀ i, 0 ≤ d i)
    (hz : ∀ i, ∃ᶠ n : ℕ in atTop, z i n ≤ d i ^ (4*n)) (hm : SmallMean d) :
    SmallMean (fun j => ‖V j‖) :=
  (show ∃ᶠ n : ℕ in atTop, ∑ j ∈ Finset.range n, d j ≤ (n:ℝ) / 10^25 from hm).mono
    fun _ hn => (Finset.sum_le_sum fun i _ => (R i).bound (hd i) (hz i)).trans hn

end YMMassGap.Axis
