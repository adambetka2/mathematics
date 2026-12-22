import Bending
import MassGap.Bending.Power
import MassGap.Bending.Mixture

noncomputable section
set_option autoImplicit false
open Real Filter Topology MeasureTheory YMMassGap.Bending
open _root_.YM.Bending
namespace YMMassGap.Joint

def raw (u : ℝ) :=
  -3*(3*(-4:ℝ)/(dist2 u 0 0)^5 - 16/(dist2 u 0 0)^5)*2

theorem raw_eq (u : ℝ) : raw u = 168*Power.base 9 u := by
  rcases le_or_gt u 0 with hu|hu
  · simp only [raw,Power.base,dist2,zero_pow (by decide : 2 ≠ 0),add_zero]
    ring_nf
  · rw [raw,normal _ _ hu,Power.base]
    ring_nf

theorem stencil (k : ℕ) (u h : ℝ) :
    Power.diff h raw k u = 168*Power.diff h (Power.base 9) k u := by
  rw [show raw = fun x => 168*Power.base 9 x from funext raw_eq]
  exact Power.scale _ _ _

def check (k : ℕ) (h u : ℝ) :=
  u^k * Power.diff h raw k u ^ 2 / Power.diff h raw k (2*u)

theorem check_eq (k : ℕ) (u h : ℝ) :
    check k h u = 168*Power.signal 9 k h u := by
  rw [check,stencil,stencil,Power.signal]
  ring_nf

theorem order_ten {h : ℝ} (hh : 0 < h) (k : ℕ) :
    Tendsto (fun u => u^10*check k h u) atTop
      (𝓝 (168*(2^(10+k)*(Power.rising 9 k*h^k)))) := by
  refine ((Power.coefficient 9 k hh).const_mul 168).congr' (Eventually.of_forall fun u => ?_)
  simp only [check_eq]
  ring_nf

theorem fails {h : ℝ} (hh : 0 < h) (k : ℕ) :
    Tendsto (check k h) atTop (𝓝 0) := by
  simpa only [mul_zero] using ((Power.fades 9 k hh).const_mul 168).congr'
    (Eventually.of_forall fun u => (check_eq k u h).symm)

theorem response_curve : Radius.Curve _root_.YM.Bending.residual := by
  have hh (x : ℝ) (hx : 0 ≤ x) : HasDerivAt _root_.YM.Bending.residual (30*x/(1+x)^7) x := by
    have hg := ((hasDerivAt_id' x).const_mul 6).const_add 1
    have hf := ((hasDerivAt_id' x).const_add 1).pow 6
    have he := (hg.div hf (by dsimp;positivity)).const_sub 1
    unfold _root_.YM.Bending.residual
    convert he using 1
    simp only [Pi.pow_apply]
    norm_num
    field_simp
    ring
  have hc : ContinuousOn _root_.YM.Bending.residual (Set.Ici 0) :=
    fun x hx => (hh x hx).continuousAt.continuousWithinAt
  refine ⟨hc,strictMonoOn_of_deriv_pos (convex_Ici 0) hc ?_,by norm_num [_root_.YM.Bending.residual],?_⟩
  · intro x hx
    rw [interior_Ici,Set.mem_Ioi] at hx
    rw [(hh x hx.le).deriv]
    positivity
  · have hl := (tendsto_pow_atTop (n:=5) (by decide)).comp
      (tendsto_atTop_add_const_left _ (1:ℝ) tendsto_id)
    have hu := (tendsto_const_nhds (x:=(6:ℝ))).div_atTop hl
    have he : Tendsto (fun x : ℝ => (1+6*x)/(1+x)^6) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx using by positivity
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
        change (1+6*x)/(1+x)^6 ≤ 6/(1+x)^5
        field_simp
        linarith
    simpa only [sub_zero] using! he.const_sub 1

theorem uv_unique (ν : Measure Radius.Factor) [IsProbabilityMeasure ν] {p : ℝ}
    (hp : 0 < p) (hu : p < 1) :
    ∃! a, 0 < a ∧ Radius.mix ν _root_.YM.Bending.residual a = p :=
  (Radius.mix_curve ν response_curve).unique hp hu

end YMMassGap.Joint

#print axioms YMMassGap.Joint.raw_eq
#print axioms YMMassGap.Joint.stencil
#print axioms YMMassGap.Joint.check_eq
#print axioms YMMassGap.Joint.order_ten
#print axioms YMMassGap.Joint.fails
#print axioms YMMassGap.Joint.response_curve
#print axioms YMMassGap.Joint.uv_unique
