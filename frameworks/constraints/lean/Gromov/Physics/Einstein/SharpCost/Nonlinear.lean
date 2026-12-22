module

public import Gromov.Physics.Einstein.SharpCost.Repair
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace Gromov.Physics.Einstein.SharpCost
open scoped NNReal
open Metric

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ X] in

theorem half_fixed (F : X → X) {ρ : ℝ} (hρ : 0 ≤ ρ) (h0 : ‖F 0‖ ≤ ρ / 2)
    (hlip : ∀ x y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → ‖F x - F y‖ ≤ ‖x - y‖ / 2) :
    ∃ x, F x = x ∧ ‖x‖ ≤ ρ ∧ ‖x‖ ≤ 2 * ‖F 0‖ := by
  have hc (x : X) (hx : ‖x‖ ≤ ρ) : ‖F x‖ ≤ ‖x‖ / 2 + ‖F 0‖ := by
    have hu := hlip x 0 hx (by simpa using hρ)
    rw [sub_zero] at hu
    exact (norm_le_norm_sub_add (F x) (F 0)).trans (add_le_add_left hu _)
  have hm : Set.MapsTo F (closedBall 0 ρ) (closedBall 0 ρ) := by
    intro x hx
    rw [mem_closedBall, dist_zero_right] at hx ⊢
    linarith only [hc x hx, hx, h0]
  have hcon : ContractingWith (1 / 2 : ℝ≥0) (hm.restrict F _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (F x.val) (F y.val) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x.val y.val
    have hx := x.property
    have hy := y.property
    rw [mem_closedBall, dist_zero_right] at hx hy
    rw [dist_eq_norm, dist_eq_norm]
    push_cast
    linarith only [hlip _ _ hx hy]
  obtain ⟨x, hx, he, _⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hm
    hcon (mem_closedBall_self hρ) (edist_ne_top _ _)
  rw [mem_closedBall, dist_zero_right] at hx
  have hi := hc x hx
  rw [he.eq] at hi
  exact ⟨x, he, hx, by linarith only [hi]⟩

theorem nonlinear_repair {t r D A : ℝ} (ht : |t| ≤ 1) (hr : 0 < r) (hr' : r ≤ 1)
    (hD : 1 ≤ D) (hA : 1 ≤ A)
    (L : X →L[ℝ] Y) (R : Y →L[ℝ] X) (Q : X → Y) (f : Y)
    (hR : ∀ y, L (R y) = y) (hb : rate t r * ‖R‖ ≤ D) (h0 : Q 0 = 0)
    (hq : ∀ x y, Real.sqrt r * ‖x‖ ≤ 1 → Real.sqrt r * ‖y‖ ≤ 1 →
      ‖Q x - Q y‖ ≤ A * Real.sqrt r * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hf : 8 * A * Real.sqrt r * D^2 * ‖f‖ ≤ (rate t r)^2) :
    ∃ x, L x + Q x = f ∧ rate t r * ‖x‖ ≤ 2 * D * ‖f‖ ∧ Real.sqrt r * ‖x‖ ≤ 1 := by
  let d := rate t r
  let s := Real.sqrt r
  have hd : 0 < d := rate_pos t hr
  have hs : 0 < s := Real.sqrt_pos.mpr hr
  have ha : 0 < A := by linarith
  have hc : 0 < D := by linarith
  let ρ := d / (4 * A * s * D)
  have hp : 0 < ρ := by unfold ρ; positivity
  have hball : s * ρ ≤ 1 := by
    have hd' : d ≤ 2 := rate_le_two ht hr hr'
    have h1 : 1 ≤ A * D := one_le_mul_of_one_le_of_one_le hA hD
    unfold ρ
    field_simp
    linarith
  have hsize (x : X) (hx : ‖x‖ ≤ ρ) : s * ‖x‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hx hs.le).trans hball
  let F : X → X := fun x => R (f - Q x)
  have he : ‖R‖ ≤ D / d := (le_div_iff₀ hd).mpr (by rw [mul_comm]; exact hb)
  have hf0 : ‖F 0‖ ≤ D / d * ‖f‖ := by
    unfold F
    rw [h0, sub_zero]
    exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  have hcenter : ‖F 0‖ ≤ ρ / 2 := by
    apply hf0.trans
    unfold ρ
    field_simp
    change 8 * A * s * D^2 * ‖f‖ ≤ d^2 at hf
    linarith only [hf]
  have hhalf (x y : X) (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) :
      ‖F x - F y‖ ≤ ‖x-y‖ / 2 := by
    unfold F
    rw [← map_sub, sub_sub_sub_cancel_left, norm_sub_rev x y]
    have hdiff := hq y x (hsize y hy) (hsize x hx)
    change ‖Q y - Q x‖ ≤ A * s * (‖y‖ + ‖x‖) * ‖y - x‖ at hdiff
    calc
      _ ≤ ‖R‖ * ‖Q y - Q x‖ := R.le_opNorm _
      _ ≤ D / d * (A * s * (‖y‖ + ‖x‖) * ‖y - x‖) := by gcongr
      _ ≤ D / d * (A * s * (ρ + ρ) * ‖y - x‖) := by gcongr
      _ = _ := by unfold ρ; field_simp; ring
  obtain ⟨x, hx, hxr, hxc⟩ := half_fixed F hp.le hcenter hhalf
  refine ⟨x, ?_, ?_, hsize x hxr⟩
  · have hi : L x = f - Q x := (congrArg L hx.symm).trans (hR (f - Q x))
    rw [hi, sub_add_cancel]
  · change d * ‖x‖ ≤ _
    calc
      _ ≤ d * (2 * (D / d * ‖f‖)) :=
        mul_le_mul_of_nonneg_left (hxc.trans (by gcongr)) hd.le
      _ = _ := by field_simp

end Gromov.Physics.Einstein.SharpCost
