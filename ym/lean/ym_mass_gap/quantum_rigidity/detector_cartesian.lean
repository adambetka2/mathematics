module

public import ym_mass_gap.quantum_rigidity.detector_radial
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
For the matched detector trial the angular cross term cancels under k ↦ -k.
Thus the Cartesian integral on two copies of three-space has a common
positive conversion factor to the radii and relative cosine convention.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Set Metric
namespace YMMassGap.DetectorCartesian
open DetectorRadial
abbrev V := EuclideanSpace ℝ (Fin 3)

def area := 3 * volume.real (ball (0 : V) 1)
def cart (u : ℝ → ℝ) :=
  ∫ p : V, ∫ k : V, ‖p+k‖^2 * exp (u ‖p‖ + u ‖k‖)

theorem area_pos : 0 < area := by
  unfold area
  exact mul_pos (by norm_num) (ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne'
    measure_ball_lt_top.ne)

private theorem radial (u : ℝ → ℝ) (j : ℕ) :
    (∫ x : V, ‖x‖^j * exp (u ‖x‖)) = area * moment (2+j) u := by
  rw [integral_fun_norm_addHaar volume (fun r => r^j * exp (u r))]
  simp [V, area, moment, nsmul_eq_mul, pow_add, mul_assoc]

private theorem good {u : ℝ → ℝ} (hc : Continuous u)
    (hu : ∀ x : ℝ, 0 < x → u x ≤ -(x^2)) (j : ℕ) :
    Integrable (fun x : V => ‖x‖^j * exp (u ‖x‖)) := by
  apply (integrable_fun_norm_addHaar (volume : Measure V) (f := fun r => r^j * exp (u r))).mpr
  simpa [V, pow_add, mul_assoc] using finite (2+j) hc hu

theorem conversion {u : ℝ → ℝ} (hc : Continuous u)
    (hu : ∀ x : ℝ, 0 < x → u x ≤ -(x^2)) :
    cart u = (area^2/2) * pair u := by
  have i : Integrable (fun x : V => exp (u ‖x‖)) := by simpa using good hc hu 0
  have j := good hc hu 2
  have z : (∫ x : V, exp (u ‖x‖)) = area * moment 2 u := by simpa using radial u 0
  have w : (∫ x : V, ‖x‖^2 * exp (u ‖x‖)) = area * moment 4 u := radial u 2
  have inner (p : V) :
      (∫ k : V, ‖p+k‖^2 * exp (u ‖p‖ + u ‖k‖)) =
        (‖p‖^2 * exp (u ‖p‖)) * (area * moment 2 u) +
        exp (u ‖p‖) * (area * moment 4 u) := by
    let f := fun k : V => ‖p+k‖^2 * exp (u ‖p‖ + u ‖k‖)
    let g := fun k : V => (‖p‖^2 * exp (u ‖p‖)) * exp (u ‖k‖) +
        exp (u ‖p‖) * (‖k‖^2 * exp (u ‖k‖))
    have ig : Integrable g := (i.const_mul _).add (j.const_mul _)
    have e (k : V) : f k + f (-k) = 2*g k := by
      unfold f g
      rw [← sub_eq_add_neg, norm_neg, norm_add_sq_real, norm_sub_sq_real, exp_add]
      ring
    have hg : (∫ k, g k) = _ := integral_add (i.const_mul (‖p‖^2 * exp (u ‖p‖)))
        (j.const_mul (exp (u ‖p‖)))
    rw [integral_const_mul, integral_const_mul, z, w] at hg
    rw [← hg]
    have h : Integrable f := by
      apply (ig.const_mul 2).mono' (by unfold f; fun_prop)
      filter_upwards with k
      rw [← e, Real.norm_of_nonneg (by unfold f; positivity)]
      exact le_add_of_nonneg_right (by unfold f; positivity)
    have hn : Integrable (fun k => f (-k)) := by
      simp_rw [show (fun k => f (-k)) = fun k => 2*g k - f k from
        funext fun k => by linarith [e k]]
      exact (ig.const_mul 2).sub h
    have he := integral_add h hn
    simp only [e, integral_const_mul, integral_neg_eq_self] at he
    change (∫ k, f k) = ∫ k, g k
    linarith
  unfold cart
  simp_rw [inner]
  rw [integral_add (j.mul_const _) (i.mul_const _), integral_mul_const, integral_mul_const,
    w, z, factor hc hu]
  ring

/-- A common solid-angle factor cancels even with Lean's zero-denominator
convention. The four inputs are the predictor norm, loss, cross term
and trial loss, with differences formed before taking ratios. -/
theorem cancel (B F C T : ℝ) :
    let k := area^2/2
    (k*F)/(k*B) = F/B ∧ (k*C)^2/(k*B*(k*T)) = C^2/(B*T) := by
  have ha := area_pos
  dsimp only
  constructor
  · exact mul_div_mul_left _ _ (by positivity)
  · rw [mul_pow, mul_mul_mul_comm (area^2/2) B, ← sq,
      mul_div_mul_left _ _ (by positivity : (area^2/2)^2 ≠ 0)]

end YMMassGap.DetectorCartesian
