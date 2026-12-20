module

public import ym_mass_gap.quantum_rigidity.spin_control

/-!
# Limit of discrete Fourier averages, shift-bits.md §5

For even N the frequencies starting at -π are the N characters of the
ring in centered order. Convergence holds for every fixed time.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Filter Set
open scoped Topology
namespace YMMassGap.SpinMesh

def angle (N j : ℕ) : ℝ := -π + j*(2*π/N)

theorem average (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, f (angle N j)) / (N:ℝ))
      atTop (𝓝 ((∫ x in Icc (-π) π, f x) / (2*π))) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-π) π) hf.continuousOn)
    (ε/2) (by positivity)
  have lim : Tendsto (fun N : ℕ => 2*π/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,lim.eventually_lt_const hd] with N hn hN
  let a := angle N
  have last : a N = π := by unfold a angle; field_simp; ring
  have first : a 0 = -π := by simp [a,angle]
  have mono : Monotone a := fun i j h => by
    unfold a angle
    gcongr
  have step (i : ℕ) : a (i+1) - a i = 2*π/N := by
    unfold a angle
    push_cast
    ring
  have est (i : ℕ) (hi : i < N) :
      ‖2*π/N * f (a i) - ∫ x in a i..a (i+1), f x‖ ≤ ε/2*(2*π/N) := by
    have d := intervalIntegral.integral_const (a := a i) (b := a (i+1)) (f (a i))
    rw [step,smul_eq_mul] at d
    rw [← d,← intervalIntegral.integral_sub intervalIntegrable_const
      (hf.intervalIntegrable _ _), ← step i,← abs_of_nonneg (sub_nonneg.mpr (mono (Nat.le_succ i)))]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le (mono (Nat.le_succ i))] at hx
    have l := mono (Nat.zero_le i)
    have r := mono (show i+1 ≤ N from hi)
    rw [first] at l
    rw [last] at r
    rw [← dist_eq_norm]
    apply le_of_lt
    apply hδ _ ⟨l,hx.1.le.trans (hx.2.trans r)⟩ _ ⟨l.trans hx.1.le,hx.2.trans r⟩
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hx.1)]
    linarith [step i,hx.2]
  have tot := intervalIntegral.sum_integral_adjacent_intervals
    (a := a) (n := N) (fun _ _ => hf.intervalIntegrable _ _ (μ := volume))
  rw [first,last,intervalIntegral.integral_of_le (by linarith [pi_pos]),integral_Icc_eq_integral_Ioc.symm] at tot
  have b := (norm_sum_le _ _).trans (Finset.sum_le_sum
    (s := Finset.range N) fun i hi => est i (Finset.mem_range.mp hi))
  rw [Finset.sum_sub_distrib,tot,← Finset.mul_sum,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul] at b
  rw [Real.norm_eq_abs] at b
  rw [Real.dist_eq,show (∑ j ∈ Finset.range N, f (angle N j)) / (N:ℝ) =
      (2*π/N * ∑ j ∈ Finset.range N, f (a j))/(2*π) by unfold a; field_simp,
      ← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*π),div_lt_iff₀ (by positivity)]
  apply b.trans_lt
  field_simp
  linarith

def spectrum (t : ℝ) (N : ℕ) :=
  (∑ j ∈ Finset.range N, sin (angle N j/2)^2 * exp (-4*t*sin (angle N j/2)^2)) / (N:ℝ)

theorem infinite_ring (t : ℝ) :
    Tendsto (spectrum t) atTop (𝓝 (SpinControl.rho t)) := by
  rw [SpinControl.integral_form]
  exact average (fun θ => sin (θ/2)^2 * exp (-4*t*sin (θ/2)^2)) (by fun_prop)

end YMMassGap.SpinMesh
