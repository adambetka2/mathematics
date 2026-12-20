import YangMills.Existence
import Mathlib.Tactic.Linarith

/-! A Wilson trajectory cannot enter the small-volume saddle regime
at any fixed positive physical length, even on a diagonal of periods. -/
set_option autoImplicit false
open YangMills YangMills.Wilson Filter

namespace YMMassGap

theorem trajectory_excludes_fast {g : GaugeGroup} {C : WilsonFamily g}
    {B : Maxwell.Reference g} (traj : WilsonTrajectory B C) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N in atTop, ∀ p : ℕ, C.beta N p < c * ((C.denominator N).val : ℝ)^4 := by
  obtain ⟨b,hb,_,h⟩ := traj.bare
  let k := |2 * wilsonOneLoop B|
  have grow : Tendsto (fun N => ((C.denominator N).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  filter_upwards [grow.eventually (eventually_gt_atTop (2*(b+k)/c))] with N hn
  intro p
  let D := ((C.denominator N).val : ℝ)
  have one : 1 ≤ D := by
    unfold D
    exact_mod_cast (show 1 ≤ (C.denominator N).val from (C.denominator N).pos)
  have pos : 0 < D := lt_of_lt_of_le zero_lt_one one
  have bd := (h N p).2
  unfold wilsonBareCenter at bd
  have lin : 2 * wilsonOneLoop B * Real.log D ≤ k * D :=
    mul_le_mul (le_abs_self _) (Real.log_le_self pos.le) (Real.log_nonneg one) (abs_nonneg _)
  have small : 2*(b+k) < D*c := (div_lt_iff₀ hc).mp hn
  calc
    C.beta N p ≤ 2*(b+2*wilsonOneLoop B*Real.log D) := bd
    _ ≤ 2*(b+k)*D := by nlinarith only [lin,mul_le_mul_of_nonneg_left one hb.le]
    _ < (D*c)*D := mul_lt_mul_of_pos_right small pos
    _ = c*D^2 := by ring
    _ ≤ c*D^4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by decide)) hc.le

end YMMassGap
#print axioms YMMassGap.trajectory_excludes_fast

namespace YMMassGap
open scoped Topology

/-- The bound is eventually uniform in periods, but the starting mesh
cannot be made uniform over trajectories with arbitrary bare reference.
We retain the original coupling on an entire tail. -/
theorem fast_prefix {g : GaugeGroup} {C : WilsonFamily g}
    {B : Maxwell.Reference g} (traj : WilsonTrajectory B C) (data : WilsonData B C)
    (K : ℕ) (H : ℝ) :
    ∃ β : ℕ → ℕ → ℝ, WilsonTrajectory B { C with beta := β } ∧
      (∀ N ≤ K, ∀ p, H < β N p) ∧ (∀ᶠ N in atTop, ∀ p, β N p = C.beta N p) := by
  let b := |H|+1
  have hb : 0 < b := by unfold b; positivity
  have hH : H < b := by unfold b; linarith [le_abs_self H]
  let a := wilsonOneLoop B
  have ha : 0 < a := data.positive
  let t (N : ℕ) := Real.log ((C.denominator N).val : ℝ)
  have grow : Tendsto t atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      C.denominatorStrict.tendsto_atTop)
  have tail : ∀ᶠ N in atTop, ∀ p, C.beta N p ∈
      Set.Icc (wilsonBareCenter B C b N / 2) (2 * wilsonBareCenter B C b N) := by
    filter_upwards [grow.eventually (eventually_gt_atTop (b/a)),
      data.running (a/2) (half_pos ha)] with N hn hr
    have big : b < t N * a := (div_lt_iff₀ ha).mp hn
    have ht : 0 < t N := lt_trans (div_pos hb ha) hn
    intro p
    have z := hr p
    simp only [WilsonFamily.mesh, inv_inv] at z
    change |C.beta N p / t N - 2*a| < a/2 at z
    obtain ⟨lo,hi⟩ := abs_lt.mp z
    have l := (lt_div_iff₀ ht).mp (lt_sub_iff_add_lt.mp lo)
    have u := (div_lt_iff₀ ht).mp (sub_lt_iff_lt_add.mp hi)
    change (b+2*a*t N)/2 ≤ C.beta N p ∧ C.beta N p ≤ 2*(b+2*a*t N)
    constructor <;> nlinarith only [big,l,u,hb]
  obtain ⟨M,hm⟩ := eventually_atTop.1 tail
  let β := fun N p => if max M K < N then C.beta N p else wilsonBareCenter B C b N
  have nonneg (N : ℕ) : b ≤ wilsonBareCenter B C b N := by
    have one : (1:ℝ) ≤ (C.denominator N).val := by
      exact_mod_cast (show 1 ≤ (C.denominator N).val from (C.denominator N).pos)
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.log_nonneg one))
  refine ⟨β,⟨traj.denominatorZero,traj.divides,traj.blockOdd,traj.blockLarge,
    traj.periodFour,traj.gentle,b,hb,?_,?_⟩,?_,?_⟩
  · intro p
    change β 0 p = b
    simp [β,wilsonBareCenter,traj.denominatorZero]
  · intro N p
    change β N p ∈ Set.Icc (wilsonBareCenter B C b N / 2) (2 * wilsonBareCenter B C b N)
    unfold β
    split
    · exact hm N (by omega) p
    · constructor <;> linarith [nonneg N]
  · intro N hn p
    unfold β
    rw [ite_eq_right (by omega)]
    exact hH.trans_le (nonneg N)
  · filter_upwards [eventually_gt_atTop (max M K)] with N hn p
    exact ite_eq_left hn

end YMMassGap
#print axioms YMMassGap.fast_prefix
