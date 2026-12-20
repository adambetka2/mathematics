module

public import ym_mass_gap.strand.walk
public import Mathlib.Analysis.SpecificLimits.Normed

/-! A multiplicative estimate valid at arbitrarily small frequencies.
A pointwise Taylor bound without a factor of the Dirichlet form would
lose the lowest modes. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace YMMassGap.Strand

def moment (n : ℕ) : ℝ := ((n:ℝ)+1)*(n+2)
def saving (b : ℝ) (n : ℕ) : ℝ := (6*b/(6*b+4+2*n))^(n+1)

theorem moment_sum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => moment n * x^n) (2*((1-x)⁻¹)^3) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one 2 (show ‖x‖ < 1 by
    simpa using hx)).mul_left 2
  have eq (n : ℕ) : moment n = 2*((n+2).choose 2 : ℝ) := by
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.two_mul_choose_two (n+2))
    rw [show n+2-1 = n+1 by omega] at e
    push_cast at e
    unfold moment
    linarith
  simp_rw [eq,mul_assoc]
  simpa only [one_div,inv_pow] using h

/-- At rho = 1 both sides are zero. No division by the frequency. -/
theorem frequency {ρ : ℝ} (hr : |ρ| ≤ 1) :
    ∃ a c : ℝ, HasSum (fun n : ℕ => (1/3:ℝ)^n*(1-ρ^n)) a ∧
      HasSum (fun n : ℕ => moment n*((1/3:ℝ)^n*(1-ρ^n))) c ∧ c ≤ 27/2*a := by
  have h : |(1/3:ℝ)*ρ| < 1 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/3)]; linarith
  have o : |(1/3:ℝ)| < 1 := by norm_num
  have f := (hasSum_geometric_of_abs_lt_one o).sub (hasSum_geometric_of_abs_lt_one h)
  have g := (moment_sum o).sub (moment_sum h)
  have e (n : ℕ) : (1/3:ℝ)^n*(1-ρ^n) = (1/3:ℝ)^n-((1/3:ℝ)*ρ)^n := by
    rw [mul_pow]; ring
  simp_rw [e,mul_sub]
  refine ⟨_,_,f,g,?_⟩
  let d := (1-(1/3:ℝ)*ρ)⁻¹
  have a : 0 < 1-(1/3:ℝ)*ρ := by linarith [(abs_le.mp hr).2]
  have dp : 0 < d := inv_pos.mpr a
  have du : d ≤ 3/2 := by
    unfold d
    rw [inv_le_iff_one_le_mul₀ a]
    linarith [(abs_le.mp hr).2]
  rw [show (1-(1/3:ℝ))⁻¹ = 3/2 by norm_num]
  change 2*(3/2:ℝ)^3-2*d^3 ≤ _
  have u : d^2 ≤ (3/2:ℝ)^2 := pow_le_pow_left₀ dp.le du 2
  linarith only [mul_nonneg (sub_nonneg.mpr du) (sub_nonneg.mpr u),
    sq_nonneg (3/2-d)]

theorem path_exp {b : ℝ} (hb : 0 < b) (n : ℕ) :
    exp (-(moment n)/(3*b)) ≤ saving b n := by
  let u := (4+2*(n:ℝ))/(6*b)
  have hp : 0 ≤ u := by unfold u; positivity
  have h : exp (-u) ≤ 6*b/(6*b+4+2*n) := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp u)
      (by positivity : 0 ≤ 6*b/(6*b+4+2*n)))
    unfold u
    field_simp
    linarith
  have e : -(moment n)/(3*b) = ((n+1:ℕ):ℝ)*(-u) := by
    unfold moment u
    push_cast
    ring
  rw [e,exp_natCast_mul]
  exact pow_le_pow_left₀ (exp_pos _).le h _

/-- Tangency to exp, using the signed moment calculation above. -/
theorem relative {b a c y : ℝ} {w : ℕ → ℝ} (hb : 0 < b)
    (hw : ∀ n, 0 ≤ w n) (ha : HasSum w a)
    (hc : HasSum (fun n => moment n * w n) c) (hca : c ≤ 27/2*a)
    (hy : HasSum (fun n => saving b n * w n) y) :
    exp (-(9/(2*b)))*a ≤ y := by
  let t := 9/(2*b)
  have he : 0 < exp (-t) := exp_pos _
  have h := ((ha.mul_left (1+t)).sub (hc.mul_left (1/(3*b)))).mul_left (exp (-t))
  apply le_trans _ (hasSum_le _ h hy)
  · apply mul_le_mul_of_nonneg_left _ he.le
    have m : (1/(3*b))*c ≤ t*a := by
      unfold t
      field_simp
      linarith
    linarith
  · intro n
    have k := mul_le_mul_of_nonneg_left (add_one_le_exp (t+ -(moment n)/(3*b))) he.le
    rw [← exp_add,neg_add_cancel_left] at k
    convert mul_le_mul_of_nonneg_right (k.trans (path_exp hb n)) (hw n) using 1
    ring

end YMMassGap.Strand
