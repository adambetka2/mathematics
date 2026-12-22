module

public import MassGap.Descent.Infrared
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Filter Topology
namespace YMMassGap.Descent.Infrared
variable {A : Type*} [NormedRing A] [StarRing A] [NormedStarGroup A]

structure Vacuum (P D Y : A) : Prop where
  proj : star P = P
  le : ‖P‖ ≤ 1
  fixed : P*(D*Y) = P*Y
  centered : P*Y*P = 0
  hermitian : star (D*Y) = D*Y

theorem Vacuum.bound {P D Y : A} (h : Vacuum P D Y) :
    ‖D*Y‖ ≤ 2 * ‖D-P‖ * ‖Y‖ := by
  have he : (D-P)*Y*P = D*Y*P := by
    rw [sub_mul,sub_mul,h.centered,sub_zero]
  have hv : P*(D*Y) = star ((D-P)*Y*P) := by
    rw [he,star_mul,h.proj,h.hermitian]
  have hn : ‖P*Y‖ ≤ ‖(D-P)*Y‖ := by
    rw [← h.fixed,hv,norm_star]
    exact right_contract h.le _
  have hx : D*Y = (D-P)*Y + P*Y := by rw [sub_mul,sub_add_cancel]
  exact (le_of_eq (congrArg norm hx)).trans ((norm_add_le _ _).trans
    (by linarith only [hn,norm_mul_le (D-P) Y]))

variable {s : ℕ → ℝ} {m g : ℝ}

theorem heat (hs : ∀ k, 0 < s k) (hm : 0 < m)
    (ht : Tendsto (fun k : ℕ => k * s k) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, exp (-(m/s k)) ≤ 1/(2:ℝ)^k := by
  have hu : Tendsto (fun k : ℕ => k * s k * log 2) atTop (𝓝 0) := by
    simpa using ht.mul_const (log 2)
  filter_upwards [hu.eventually (gt_mem_nhds hm)] with k hk
  rw [one_div,← exp_log (by norm_num : (0:ℝ) < 2),← exp_natCast_mul,← exp_neg,
    exp_le_exp,neg_le_neg_iff,le_div_iff₀ (hs k)]
  linarith only [hk]

variable [NormedSpace ℝ A] {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [Nontrivial V]

end YMMassGap.Descent.Infrared
