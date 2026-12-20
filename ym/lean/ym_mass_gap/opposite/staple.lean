module

public import ym_mass_gap.opposite.chain

/-! Conditional reading of a fresh Wilson link, including after weighting
by earlier outcomes. An exact identity at finite volume. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep
open YMMassGap.MasterAssembly.SU2SchwingerDyson

namespace YMMassGap.Opposite.Field

variable {L T : ℕ} [NeZero L] [NeZero T]
  {I : Type} [Fintype I] (b : ℝ) (e : Link4 L T)

def external (U : Config4 L T) : Vec := fun i => b*stapleSum4 U e i

lemma cont_external : Continuous (external b e) :=
  continuous_pi fun i => (continuous_stapleSum4_coord e i).const_mul _

lemma link_change (hL : 2 ≤ L) (hT : 2 ≤ T) (U : Config4 L T) (u : SU2) :
    wilsonAction4 b (Function.update U e u) =
      b*(wilsonAction4 1 U-linkPlaqSum4 U e) + x (external b e U) u := by
  have eq : Function.update U e u = singleLinkMul e (u * (U e)⁻¹) U := by
    funext y
    by_cases h : y = e
    · subst y; simp [singleLinkMul]
    · simp [singleLinkMul,h]
  have s (W : Config4 L T) : wilsonAction4 b W = b * wilsonAction4 1 W := by
    simp [wilsonAction4]
  rw [eq,s,wilsonAction4_singleLinkMul hL hT,mul_assoc,inv_mul_cancel,mul_one]
  simp only [x,qdot,external]
  ring

lemma conditional (hL : 2 ≤ L) (hT : 2 ≤ T) (M : Observation SU2 I) (i : I)
    (U : Config4 L T) :
    singleLinkCond (wilsonAction4 b) e (fun W => M.mask i (W e)) U =
      reading M (external b e U) i := by
  let c := exp (b*(wilsonAction4 1 U-linkPlaqSum4 U e))
  have cp : 0 < c := exp_pos _
  let v := external b e U
  have hw (u) : exp (wilsonAction4 b (Function.update U e u)) = c*exp (x v u) := by
    rw [link_change b e hL hT,exp_add]
  unfold singleLinkCond singleLinkZ reading Observation.mix
  simp_rw [Function.update_self,hw,mul_left_comm (M.mask i _) c,integral_const_mul,
    amp_sq,← mul_div_assoc,integral_div]
  change (c*z v)⁻¹ * (c*_) = _ / z v
  field_simp
  ring

def Blind (e : Link4 L T) (F : Config4 L T → ℝ) : Prop :=
  ∀ U u, F (Function.update U e u) = F U

lemma fresh (hL : 2 ≤ L) (hT : 2 ≤ T) (M : Observation SU2 I)
    {F : Config4 L T → ℝ} (cf : Continuous F) (off : Blind e F) (i : I) :
    wilsonExpect4 L T b (fun U => M.mask i (U e)*F U) =
      wilsonExpect4 L T b (fun U => reading M (external b e U) i*F U) := by
  have hs := regular_cont (continuous_wilsonAction4 (L:=L) (T:=T) b)
  have hc : Continuous (fun U : Config4 L T => M.mask i (U e)) :=
    (M.cont i).comp (continuous_apply e)
  have hm := regular_cont hc
  have h := gibbsExpect_singleLinkCond_mul hs.1 hs.2 hm.1 hm.2
    (regular_cont cf).1 (regular_cont cf).2 e off
  simp_rw [conditional b e hL hT M i] at h
  exact h.symm

end YMMassGap.Opposite.Field
