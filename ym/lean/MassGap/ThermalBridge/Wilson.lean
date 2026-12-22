module

public import MassGap.ThermalBridge.Pressure
public import Gromov.Quantum.ThermalScale.Integral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Real MeasureTheory Set Filter Topology Gromov.Quantum.ThermalScale
open scoped Classical
namespace YMMassGap.ThermalBridge.Wilson

def free (n : ℕ) (b : ℝ) : ℝ :=
  if _ : NeZero n then log (wilsonPartition4 n n b) else 0

def mean (n : ℕ) (b : ℝ) : ℝ :=
  if _ : NeZero n then
    wilsonExpect4 n n b (wilsonAction4 1) / (6 * (n:ℝ)^4)
  else 0

def P (n : ℕ) (b : ℝ) := 81 * free n b - free (3*n) b

def response (n : ℕ) (b : ℝ) := 486 * (n:ℝ)^4 * (mean n b - mean (3*n) b)

theorem faces (n : ℕ) :
    Fintype.card (Site4 n n) * plaqPairs4.card = 6 * n^4 := by
  rw [show plaqPairs4.card = 6 by decide]
  simp only [Site4,Fintype.card_prod,Fintype.card_fin]
  ring

section Derivative
variable (n : ℕ) [NeZero n]

theorem weight (b : ℝ) (U : Config4 n n) :
    wilsonWeight4 b U = exp (b * wilsonAction4 1 U) := by
  simp only [wilsonWeight4,wilsonAction4,one_mul]

theorem log_deriv (b : ℝ) :
    HasDerivAt (fun x => log (wilsonPartition4 n n x))
      (wilsonExpect4 n n b (wilsonAction4 1)) b := by
  let S : Config4 n n → ℝ := wilsonAction4 1
  let F (z : ℝ) (U : Config4 n n) := exp (z * S U)
  let G (z : ℝ) (U : Config4 n n) := S U * F z U
  have hc : Continuous S := continuous_wilsonAction4 1
  have hf (x : ℝ) : Continuous (F x) := (continuous_const.mul hc).rexp
  let M := |b|+1
  let B (U : Config4 n n) := |S U| * exp (M * |S U|)
  have he : ∀ᵐ U ∂configHaar4 n n, ∀ x ∈ {x : ℝ | |x| < M}, ‖G x U‖ ≤ B U := by
    filter_upwards with U
    intro x hx
    unfold G F B
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (le_of_lt hx) (abs_nonneg _)))) (abs_nonneg _)
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=configHaar4 n n) (F:=F) (F':=G)
    (show {x : ℝ | |x| < M} ∈ 𝓝 b from
      (isOpen_lt continuous_abs continuous_const).mem_nhds (show |b| < |b|+1 by linarith))
    (Eventually.of_forall fun x => (hf x).aestronglyMeasurable)
    (ci (hf b)) (hc.mul (hf b)).aestronglyMeasurable (bound:=B) he
    (ci (hc.abs.mul ((continuous_const.mul hc.abs).rexp))) (Eventually.of_forall fun U x _ => by
      simpa only [G,F,one_mul,mul_comm] using ((hasDerivAt_id' x).mul_const (S U)).exp)
  unfold wilsonExpect4 wilsonPartition4
  have hh := hi.2.log (show (∫ U, F b U ∂configHaar4 n n) ≠ 0 by
    simpa only [wilsonPartition4,weight,F,S] using (wilsonPartition4_pos n n b).ne')
  simp only [weight]
  simpa only [G,F,S,div_eq_inv_mul] using! hh

theorem exp_cont : Continuous (fun b => wilsonExpect4 n n b (wilsonAction4 1)) := by
  have hc : Continuous (fun p : ℝ × Config4 n n => wilsonWeight4 p.1 p.2) := by
    simp only [weight]
    exact (continuous_fst.mul ((continuous_wilsonAction4 1).comp continuous_snd)).rexp
  exact ((cp hc).inv₀ (fun b => (wilsonPartition4_pos n n b).ne')).mul
    (cp (((continuous_wilsonAction4 1).comp continuous_snd).mul hc))

end Derivative

theorem free_deriv (n : ℕ) (b : ℝ) :
    HasDerivAt (free n) (6 * (n:ℝ)^4 * mean n b) b := by
  unfold free
  by_cases hn : NeZero n
  · have nz : (n:ℝ) ≠ 0 := by exact_mod_cast hn.out
    simp only [mean,dite_eq_left hn,mul_div_cancel₀ _ (show (6:ℝ)*n^4 ≠ 0 by positivity)]
    exact log_deriv n b
  · simp only [mean,dite_eq_right hn,mul_zero]
    exact hasDerivAt_const _ _

theorem mean_cont (n : ℕ) : Continuous (mean n) := by
  unfold mean
  by_cases hn : NeZero n
  · simp only [dite_eq_left hn]
    exact (exp_cont n).div_const _
  · simp only [dite_eq_right hn]
    exact continuous_const

theorem P_deriv (n : ℕ) (b : ℝ) : HasDerivAt (P n) (response n b) b := by
  have hh := ((free_deriv n b).const_mul 81).sub (free_deriv (3*n) b)
  convert hh using 1
  · rfl
  unfold response
  push_cast
  ring

theorem response_cont (n : ℕ) : Continuous (response n) :=
  continuous_const.mul ((mean_cont n).sub (mean_cont _))

theorem zero (n : ℕ) : P n 0 = 0 := by
  have hz (m : ℕ) : free m 0 = 0 := by
    unfold free
    split
    · simp [wilsonPartition4,weight]
    · rfl
  simp only [P,hz,mul_zero,sub_zero]

theorem increment (n : ℕ) (a b : ℝ) :
    (∫ x in a..b, response n x) = P n b - P n a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => P_deriv n x)
    ((response_cont n).intervalIntegrable _ _)

theorem identity (n : ℕ) (b : ℝ) :
    486 * (n:ℝ)^4 * (∫ x in (0:ℝ)..b, mean n x - mean (3*n) x) = P n b := by
  rw [← intervalIntegral.integral_const_mul]
  simpa only [zero,sub_zero] using! increment n 0 b

def Matches (Z : Table) (k : ℕ) (b : ℝ) :=
  0 < k ∧ ∃ c : ℝ, ∀ t : ℕ, 3 ≤ t → cube Z t = free (k*t) b + c * (t:ℝ)^4

theorem matches_pressure {Z : Table} {k t : ℕ} {b : ℝ}
    (h : Matches Z k b) (ht : 3 ≤ t) : pressure Z t = P (k*t) b := by
  obtain ⟨_,c,hc⟩ := h
  rw [pressure,hc t ht,hc _ (by omega),P,mul_left_comm k 3]
  push_cast
  ring

theorem response_test {Z : Table} {k t : ℕ} {b : ℝ}
    (h : Matches Z k b) (ht : 3 ≤ t) :
    pressure Z t ≤ 3/2000 ↔
      ((k*t:ℕ):ℝ)^4 * (∫ x in (0:ℝ)..b, mean (k*t) x - mean (3*(k*t)) x) ≤ 1/324000 := by
  rw [matches_pressure h ht,←identity,mul_assoc]
  constructor <;> intro hx <;> linarith only [hx]

end YMMassGap.ThermalBridge.Wilson
