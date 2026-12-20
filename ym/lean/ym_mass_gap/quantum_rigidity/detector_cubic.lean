module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Inverse cubic signal fraction in detector-coupling.md, Retests

For the squared-signal-biased ratio Z the acceptance condition
|r + σ Z| ≤ q cuts out an interval. Translate and rescale it to
[-q,q] before taking the limit. The limit constant is strictly positive.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter
open scoped Topology
namespace YMMassGap.DetectorCubic

def density (z : ℝ) := 2/(π * (1+z^2)^2)
def mass (q r σ : ℝ) := ∫ z in (-q-r)/σ..(q-r)/σ, density z
def kernel (r σ x : ℝ) := 2/(π*(σ^2+(x-r)^2)^2)
def coefficient (q : ℝ) := ∫ x in -q..q, kernel 1 0 x

theorem interval {q r σ z : ℝ} (hs : 0 < σ) :
    |r+σ*z| ≤ q ↔ z ∈ Icc ((-q-r)/σ) ((q-r)/σ) := by
  rw [abs_le,mem_Icc,div_le_iff₀ hs,le_div_iff₀ hs]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem rescale (q r : ℝ) {σ : ℝ} (hs : 0 < σ) :
    mass q r σ = σ^3 * ∫ x in -q..q, kernel r σ x := by
  have e (x : ℝ) : density ((x-r)/σ) = σ^4 * kernel r σ x := by
    unfold density kernel
    field_simp
  have h := intervalIntegral.integral_comp_div (a := -q-r) (b := q-r) density hs.ne'
  rw [← intervalIntegral.integral_comp_sub_right (fun x => density (x/σ)) r,
    smul_eq_mul] at h
  simp_rw [e] at h
  rw [intervalIntegral.integral_const_mul] at h
  unfold mass
  apply mul_left_cancel₀ hs.ne'
  rw [← h]
  ring

theorem coefficient_pos {q : ℝ} (hq : 0 < q) (hl : q < 1) : 0 < coefficient q := by
  apply intervalIntegral.integral_pos (by linarith : -q < q)
  · unfold kernel
    apply continuousOn_const.div
    · fun_prop
    · intro x hx
      have ne : x-1 ≠ 0 := by linarith [hx.2]
      positivity
  · intro x _
    unfold kernel
    positivity
  · refine ⟨0,⟨by linarith, hq.le⟩,?_⟩
    norm_num [kernel]
    positivity

theorem kernel_limit {q : ℝ} (hq : 0 < q) (hl : q < 1)
    {r σ : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1)) (hs : Tendsto σ atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in -q..q, kernel (r n) (σ n) x) atTop (𝓝 (coefficient q)) := by
  let d := (1-q)/2
  have hd : 0 < d := by unfold d; linarith
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => 2/(π*(d^2)^2))
  · exact Eventually.of_forall fun n =>
      (show Measurable (kernel (r n) (σ n)) by unfold kernel; fun_prop).aestronglyMeasurable
  · filter_upwards [hr.eventually_const_lt (show q+d < 1 by unfold d; linarith)] with n hn
    refine Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le (by linarith : -q ≤ q)] at hx
    have e : d^2 ≤ (σ n)^2 + (x-r n)^2 := by
      have h := pow_le_pow_left₀ hd.le (show d ≤ r n-x by linarith [hx.2]) 2
      nlinarith only [h,sq_nonneg (σ n)]
    unfold kernel
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) e 2) pi_pos.le)
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le (by linarith : -q ≤ q)] at hx
    have ne : x-1 ≠ 0 := by linarith [hx.2]
    exact tendsto_const_nhds.div ((((hs.pow 2).add
      ((tendsto_const_nhds.sub hr).pow 2)).pow 2).const_mul π) (by positivity)

theorem cubic {q : ℝ} (hq : 0 < q) (hl : q < 1)
    {r σ : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1))
    (hs : Tendsto (fun n : ℕ => (n:ℝ)*σ n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (n:ℝ)^3 * mass q (r n) (σ n)) atTop (𝓝 (coefficient q)) := by
  have nat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have s : Tendsto σ atTop (𝓝 0) := by
    apply (hs.div_atTop nat).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    field_simp
  have l := (hs.pow 3).mul (kernel_limit hq hl hr s)
  rw [one_pow,one_mul] at l
  apply l.congr'
  filter_upwards [hs.eventually_const_lt zero_lt_one] with n hn
  have pos := pos_of_mul_pos_right hn (Nat.cast_nonneg n)
  rw [rescale _ _ pos,mul_pow,mul_assoc]

theorem density_mass {q σ : ℝ} (hq : 0 ≤ q) (hs : 0 < σ) (r : ℝ) :
    (∫⁻ z in {z : ℝ | |r+σ*z| ≤ q}, ENNReal.ofReal (density z)).toReal = mass q r σ := by
  have e : {z : ℝ | |r+σ*z| ≤ q} = Icc ((-q-r)/σ) ((q-r)/σ) := by
    ext z
    exact interval hs
  have i : IntegrableOn density (Icc ((-q-r)/σ) ((q-r)/σ)) :=
    (show Continuous density by
      unfold density
      exact continuous_const.div (by fun_prop) (by intro x; positivity)).integrableOn_Icc
  have p (z : ℝ) : 0 ≤ density z := by unfold density; positivity
  have a : (-q-r)/σ ≤ (q-r)/σ := div_le_div_of_nonneg_right (by linarith) hs.le
  rw [e,← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall p),
    ENNReal.toReal_ofReal (integral_nonneg p),mass,
    intervalIntegral.integral_of_le a,integral_Icc_eq_integral_Ioc]

end YMMassGap.DetectorCubic
