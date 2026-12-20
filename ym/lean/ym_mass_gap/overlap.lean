module

public import ym_mass_gap.overlap.angle
public import ym_mass_gap.overlap.energy
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Loop angle tests and propagation with the positive Wilson transfer. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace YMMassGap.Overlap

private theorem half {a : ℝ} (h : 0 ≤ a) (l : a ≤ π/2) : a/2 ≤ sin a := by
  have p : 1/2 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four]
  linarith only [mul_le_mul_of_nonneg_right p h, mul_le_sin h l]

/-- Works also when a loop holonomy lands at a center element. -/
theorem angle_gap {x y d : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π) (hy : 0 ≤ y)
    (hy' : y ≤ π) (hd : 0 ≤ d) (sep : d ≤ |x-y|) :
    d*(sin x+d)/16 ≤ |cos x-cos y| := by
  let m := (x+y)/2
  have hm : 0 ≤ m := by unfold m; linarith
  have hm' : m ≤ π := by unfold m; linarith
  have h := sin_nonneg_of_nonneg_of_le_pi hm hm'
  have p : d/4 ≤ |sin ((x-y)/2)| := by
    have e : |(x-y)/2| = |x-y|/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have l : |(x-y)/2| ≤ π/2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have g := mul_abs_le_abs_sin l
    have k : 1/2 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four]
    linarith only [g,e,sep,mul_le_mul_of_nonneg_right k (abs_nonneg ((x-y)/2))]
  have q : sin x/2 ≤ sin m := by
    have hy₀ := sin_nonneg_of_nonneg_of_le_pi hy hy'
    have g : sin x+sin y = 2*sin m*cos ((x-y)/2) := sin_add_sin x y
    linarith only [g,hy₀,mul_le_mul_of_nonneg_left (cos_le_one ((x-y)/2)) h]
  have r : d/4 ≤ sin m := by
    have l : |x-y| ≤ 2*m := abs_le.mpr (by unfold m; constructor <;> linarith)
    have k : |x-y| ≤ 2*(π-m) := abs_le.mpr (by unfold m; constructor <;> linarith)
    rcases le_total m (π/2) with a|a
    · linarith only [half hm a,l,sep]
    · have e := half (show 0 ≤ π-m by linarith) (by linarith)
      rw [sin_pi_sub] at e
      linarith
  rw [cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg h]
  linarith only [gap (sin_nonneg_of_nonneg_of_le_pi hx hx') hd p q r]

/-- A positive self-adjoint step T ≤ 1 pays a quarter of the squared
distance between the two tested unit vectors. That payment controls
the skew part of a small exponential tilt. -/
theorem absorb {base skew rest dist z M : ℝ}
    (loss : base ≤ 1-dist^2/4)
    (odd : skew ≤ M*z*dist) (even : rest ≤ M*z^2) :
    base+skew+rest ≤ exp ((M^2+M)*z^2) := by
  linarith only [loss,odd,even,sq_nonneg (dist/2-M*z),add_one_le_exp ((M^2+M)*z^2)]

theorem optimize {c n h r : ℝ} (hc : 0 < c) (hn : 0 < n) (hh : 0 < h) :
    let t := r/(2*c*n*h)
    exp (n*c*h*t^2-t*r) = exp (-r^2/(4*c*n*h)) := by
  simp only
  congr 1
  field_simp
  ring

end YMMassGap.Overlap

namespace YMMassGap.Overlap

/-- Antisymmetric response and positive time loss for a common
nonnegative boundary amplitude. P is the polynomial-weighted vector
and Q is obtained by multiplying the holomorphic feature. -/
theorem innovation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P Q : H) (first second cost : ℝ)
    (same : inner ℝ Q P = first) (pair : ‖P‖^2 = second)
    (price : ‖Q‖^2 ≤ second+cost) :
    2*(first-second)+‖Q-P‖^2 ≤ cost := by
  rw [norm_sub_sq_real]
  linarith

/-- Geometric series bound for the terms of degree at least two.
The last two units in the budget allow the radial correction. -/
theorem tail_charge {u : ℝ} (hu : 0 ≤ u) (hs : u ≤ 1/4) (m : ℕ) :
    (∑ k ∈ Finset.range m, 2*u^2*(2*u)^k) + 2*u^2 ≤ 6*u^2 := by
  induction m with
  | zero => simp; nlinarith
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have h (k : ℕ) : 2*u^2*(2*u)^(k+1) = (2*u)*(2*u^2*(2*u)^k) := by
      rw [pow_succ]; ring
    simp_rw [h,← Finset.mul_sum,pow_zero]
    rw [← Finset.mul_sum] at ih
    linarith only [mul_le_mul_of_nonneg_left ih hu,
      mul_le_mul_of_nonneg_right hs (sq_nonneg u)]

end YMMassGap.Overlap
