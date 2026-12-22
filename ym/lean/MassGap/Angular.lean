module

public import MassGap.Angular.Plane

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.Angular
open MasterAssembly.SU2SchwingerDyson Holonomy
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G : Config4 L T → ℝ} {e : Link4 L T} {b : ℝ}

open Filter Topology

theorem plane_obstruction {D : ℕ → ℕ} (mono : StrictMono D) {β : ℕ → ℝ}
    (run : Tendsto (fun n => β n / log (D n:ℝ)) atTop (𝓝 slope))
    (M : ℝ) :
    ∀ᶠ n in atTop, ∀ {L T : ℕ} [NeZero L] [NeZero T], 3 ≤ L → 2 ≤ T →
      ∀ (t : Fin T) (C : Site4 L T → Config4 L T → ℝ) (G : Config4 L T → ℝ),
      (∀ x ∈ slice L t, Observable (C x)) →
      (∀ x ∈ slice L t, ∀ e ∈ row L t, Blind e (C x)) →
      Observable G → (∀ e ∈ row L t, Blind e G) →
      1 ≤ ∑ x ∈ slice L t, pair (β n) (C x) (C x) →
      M < (D n:ℝ) * error (β n) (plane t C) G := by
  have den : Tendsto (fun n => (D n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp mono.tendsto_atTop
  have gr : Tendsto (fun n => exp (1/2*log (D n:ℝ))) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_log_atTop.comp den).const_mul_atTop (by norm_num))
  filter_upwards [plane_limit mono run (by norm_num : (0:ℝ) < 1/2),
    den.eventually (eventually_gt_atTop 0),gr.eventually (eventually_gt_atTop M)] with n p pos big
  intro L T _ _ hL hT t C G obs blind hg out H
  have w := H.trans (p hL hT t C G obs blind hg out)
  refine big.trans_le ?_
  have hi := mul_le_mul_of_nonneg_left w (exp_pos (1/2*log (D n:ℝ))).le
  rw [mul_one,← mul_assoc,← exp_add,show 1/2*log (D n:ℝ)+1/2*log (D n:ℝ) =
    log (D n:ℝ) by ring,exp_log pos] at hi
  exact hi

end YMMassGap.Angular
