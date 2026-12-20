module

public import ym_mass_gap.strand.cross
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A one-sided local approximation to the thermal action. The error is
integrated against the original measure, even on exceptional histories. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real
namespace YMMassGap.Strand

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A pinned row comparison controls the cost of minimizing a local
bond derivative over pins. Use the deficit, of range [0,2]. -/
theorem oscillation {f g h : X → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (low : ∀ x, 0 ≤ h x) (hi : ∀ x, h x ≤ 2)
    (fg : ∀ x, (1-w)*f x ≤ g x)
    (fp : ∀ x, 0 ≤ f x) (fn : ∫ x, f x ∂μ = 1) (fi : Integrable f μ)
    (fh : Integrable (fun x => f x*h x) μ) (gh : Integrable (fun x => g x*h x) μ) :
    (∫ x, f x*h x ∂μ) - (∫ x, g x*h x ∂μ) ≤ 2*w := by
  have a : (∫ x, f x*h x ∂μ) ≤ 2 := by
    have e := integral_mono fh (fi.mul_const 2) (fun x => mul_le_mul_of_nonneg_left (hi x) (fp x))
    simpa only [integral_mul_const,fn,one_mul] using e
  have b := integral_mono (fh.const_mul (1-w)) gh
    (show (fun x => (1-w)*(f x*h x)) ≤ (fun x => g x*h x) from fun x => by
      change (1-w)*(f x*h x) ≤ g x*h x
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (fg x) (low x))
  rw [integral_const_mul] at b
  linarith only [b,mul_le_mul_of_nonneg_left a hw]

/-- Tangency to exp bounds the log partition error directly, without
dividing by a possibly poor lower bound on the new normalizer. -/
theorem partition (z y e : X → ℝ)
    (iz : Integrable z μ) (iy : Integrable y μ) (ie : Integrable (fun x => z x*e x) μ)
    (pz : 0 < ∫ x, z x ∂μ) (py : 0 < ∫ x, y x ∂μ)
    (pos : ∀ x, 0 < y x) (below : ∀ x, y x ≤ z x)
    (cost : ∀ x, log (z x) - log (y x) ≤ e x) :
    0 ≤ log (∫ x, z x ∂μ) - log (∫ x, y x ∂μ) ∧
    log (∫ x, z x ∂μ) - log (∫ x, y x ∂μ) ≤
      (∫ x, z x*e x ∂μ) / (∫ x, z x ∂μ) := by
  refine ⟨sub_nonneg.mpr (log_le_log py (integral_mono iy iz below)), ?_⟩
  let Z := ∫ x, z x ∂μ
  let Y := ∫ x, y x ∂μ
  have a : 0 < Z/Y := div_pos pz py
  have pt (x : X) : z x*(log Z - log Y + 1) ≤ z x*e x + Z/Y*y x := by
    have hx := lt_of_lt_of_le (pos x) (below x)
    have h := log_le_sub_one_of_pos (div_pos (mul_pos a (pos x)) hx)
    rw [log_div (mul_pos a (pos x)).ne' hx.ne',log_mul a.ne' (pos x).ne',
      log_div pz.ne' py.ne'] at h
    have t := (le_div_iff₀ hx).mp (show log Z - log Y + log (y x) - log (z x) + 1 ≤
        Z/Y*y x / z x by linarith)
    linarith only [t,mul_le_mul_of_nonneg_left (cost x) hx.le]
  have v := integral_mono (iz.mul_const (log Z - log Y + 1))
    (ie.add (iy.const_mul (Z/Y))) pt
  simp only [Pi.add_apply, integral_mul_const,integral_add ie (iy.const_mul (Z/Y)),
    integral_const_mul] at v
  change Z * _ ≤ _ + Z/Y*Y at v
  rw [div_mul_cancel₀ _ py.ne'] at v
  rw [le_div_iff₀ pz]
  change (log Z - log Y)*Z ≤ _
  linarith only [v]

/-- The factor 2 in thermal doubling is charged only on the short box.
A positive error on the long box has the opposite sign. -/
theorem doubling {s l u v a b : ℝ}
    (hs : 0 ≤ s-u ∧ s-u ≤ a) (hl : 0 ≤ l-v ∧ l-v ≤ b) :
    2*u-v-b ≤ 2*s-l ∧ 2*s-l ≤ 2*u-v+2*a := by
  constructor <;> linarith [hs.1,hs.2,hl.1,hl.2]

end YMMassGap.Strand
