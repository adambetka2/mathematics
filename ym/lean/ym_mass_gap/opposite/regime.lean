module

public import ym_mass_gap.opposite.aggregate

/-! A realized macroscopic test in the direct link contraction range.
The threshold concerns the bare SU(2) coupling, not a renormalized coupling. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real Filter Topology
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite
open Torus Feedback
variable {b : ℝ} {t : ℕ}

theorem budget_eq (b : ℝ) (t : ℕ) :
    budget b (side t) t =
      2592 * (Feedback.load b + 2) * (t:ℝ)^3 * exp (-(rate b * ((t:ℝ)-1))) := by
  unfold budget side cap
  push_cast
  norm_num
  rw [show -(rate b * ((t:ℝ)-1)) = rate b + -rate b*t by ring,exp_add]
  ring_nf

theorem finite_pass (hb : Good b) (ht : 3 ≤ t)
    (size : log (10616832 * (Feedback.load b+2) * (t:ℝ)^3) ≤ rate b * ((t:ℝ)-1)) :
    AllScores (su2 b) su2Haar t (1/4096) ∧ Test (table (su2 b) su2Haar) t := by
  have a : AllScores (su2 b) su2Haar t (1/4096) := by
    intro I inst M
    apply (uniform_score hb (by omega : 0 < t) I M).trans
    rw [budget_eq,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    have l := hb.load_ge
    have p : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
    have h := exp_monotone size
    have z : 0 < Feedback.load b+2 := by linarith
    rw [exp_log (by positivity)] at h
    linarith only [h]
  exact ⟨a,test_of_resolved ht (all_resolved a)⟩

theorem small_eventually (hb : Good b) :
    ∀ᶠ t : ℕ in atTop, AllScores (su2 b) su2Haar t (1/4096) ∧
      Test (table (su2 b) su2Haar) t := by
  have g : 0 < rate b := gap_pos hb.pos
  have lim : Tendsto (fun t : ℕ => budget b (side t) t) atTop (𝓝 0) := by
    have base := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop g)).const_mul
        (1296*cap b 0/(rate b)^3)
    rw [mul_zero] at base
    refine base.congr fun t => ?_
    simp only [Function.comp_apply,budget,side]
    push_cast
    rw [neg_mul]
    field_simp
    ring
  filter_upwards [eventually_ge_atTop 3,lim.eventually (gt_mem_nhds (by norm_num :
    (0:ℝ) < 1/4096))] with t ht hu
  have a : AllScores (su2 b) su2Haar t (1/4096) := fun I inst M =>
    (uniform_score hb (by omega : 0 < t) I M).trans hu.le
  exact ⟨a,test_of_resolved ht (all_resolved a)⟩

/-- All larger boxes on the original SU(2) Wilson family, with no
assumption about the pressure, observables or spectral gaps. -/
theorem physical_small (hb : Good b) (D : ℕ → ℕ) (hD : Tendsto D atTop atTop) :
    AtSize D (fun _ _ => su2 b) (fun a t => Resolved a su2Haar t) := by
  refine ⟨6,by decide,by decide,fun p => ⟨p,le_rfl,?_⟩⟩
  have grow : Tendsto (fun n => 6*D n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left (D n) (by decide : 0 < 6)) hD
  intro n
  obtain ⟨m,hn,h₁,h₂⟩ := ((eventually_ge_atTop n).and
    ((grow.eventually (eventually_ge_atTop 2000)).and
      (grow.eventually (small_eventually hb)))).exists
  exact ⟨m,hn,h₁,all_resolved h₂.1⟩

/-- A common finite size throughout a coupling interval beyond the earlier
pressure estimate. This includes the upper endpoint. -/
theorem interval_pass (lo : 1/72 ≤ b) (hi : b ≤ 1/20) :
    AllScores (su2 b) su2Haar 48 (1/4096) ∧ Test (table (su2 b) su2Haar) 48 := by
  have hb : Good b := ⟨by linarith, by linarith⟩
  have pos := hb.1
  have l : Feedback.load b ≤ 11 := by
    rw [Feedback.load,div_le_iff₀ (by positivity)]
    linarith
  have s : 1 ≤ stiffness b := by
    rw [stiffness,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg b]
  have e : 2 ≤ exp (rate b) := by
    have p := hb.pos
    have a : 1 ≤ √(stiffness b*(stiffness b+4)) :=
      Real.le_sqrt (by norm_num) (by positivity) |>.mpr (by nlinarith)
    rw [rate,gap,exp_log (by positivity)]
    linarith
  apply finite_pass hb (by decide)
  have lp : 0 < Feedback.load b+2 := by linarith [hb.load_ge]
  rw [← exp_le_exp, exp_log (by positivity),
    show (↑(48:ℕ) : ℝ)-1 = ↑(47:ℕ) by norm_num,mul_comm (rate b),exp_natCast_mul]
  apply le_trans _ (pow_le_pow_left₀ (by norm_num) e 47)
  norm_num
  linarith

end YMMassGap.Opposite
