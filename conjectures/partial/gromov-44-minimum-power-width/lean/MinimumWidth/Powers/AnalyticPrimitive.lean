module

public import MinimumWidth.Powers.StripEvaluation
public import MinimumWidth.Powers.Weights
public import AnalyticImmersions.Primitive

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

open scoped ContDiff Interval
open Wave3.Width.GlobalFive MeasureTheory Topology

namespace StripData

variable {p : ℕ} (D : StripData p)

def trace (i : Fin (p+2)) (y : ℝ) : ℝ := vertical p y * value (0,sOfY y) (D.B i)

def base (i : Fin (p+2)) (y : ℝ) : ℝ := ∫ t in (0:ℝ)..y, D.trace i t

def primitive (i : Fin (p+2)) (x : ℝ × ℝ) : ℝ :=
  weight p x.2 * value (x.1,sOfY x.2) (along (D.A i)) + D.base i x.2

lemma analytic_trace (i : Fin (p+2)) : ContDiff ℝ ω (D.trace i) := by
  apply contDiff_omega_iff_analyticOnNhd.mpr
  intro t _
  have hb := D.validB (x := (0, sOfY t)) (by simpa using D.pos) (abs_sOfY_lt_one t) i
  have hc : AnalyticAt ℝ (fun y => ((0:ℝ),sOfY y)) t :=
    analyticAt_const.prod (analytic_s.analyticOnNhd t (Set.mem_univ _))
  exact ((analytic_vertical p).analyticOnNhd t (Set.mem_univ _)).mul
    (hb.analytic.comp_of_eq hc rfl)

lemma derivative_base (i : Fin (p+2)) (t : ℝ) :
    HasDerivAt (D.base i) (D.trace i t) t := by
  have h := (D.analytic_trace i).continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    (h.stronglyMeasurableAtFilter volume (𝓝 t)) h.continuousAt

lemma analytic_base (i : Fin (p+2)) : ContDiff ℝ ω (D.base i) :=
  Wave3.Warp.primitive (D.derivative_base i) (D.analytic_trace i)

variable {x : ℝ × ℝ}

lemma analytic_primitive (hx : |x.1| < D.ε) (i : Fin (p+2)) :
    AnalyticAt ℝ (D.primitive i) x := by
  have ha := D.validA (x := (x.1,sOfY x.2)) hx (abs_sOfY_lt_one x.2) i
  have hc : AnalyticAt ℝ (fun w : ℝ × ℝ => (w.1,sOfY w.2)) x :=
    analyticAt_fst.prod ((analytic_s.analyticOnNhd x.2 (Set.mem_univ _)).comp analyticAt_snd)
  have hw := (analytic_weight p).analyticOnNhd x.2 (Set.mem_univ _)
  have hb := (D.analytic_base i).analyticOnNhd x.2 (Set.mem_univ _)
  exact ((hw.comp analyticAt_snd).mul (ha.primitive.analytic.comp_of_eq hc rfl)).add
    (hb.comp analyticAt_snd)

lemma derivative_primitive (hx : |x.1| < D.ε) (i : Fin (p+2)) (u v : ℝ) :
    fderiv ℝ (D.primitive i) x (u,v) =
      u * weight p x.2 * value (x.1,sOfY x.2) (D.A i) +
      v * vertical p x.2 * value (x.1,sOfY x.2) (D.B i) := by
  have ha := D.validA (x := (x.1,sOfY x.2)) hx (abs_sOfY_lt_one x.2) i
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := x)
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := x)
  have hs := (hasDerivAt_sOfY x.2).comp_hasFDerivAt x hsnd
  have hw := (weight_derivative p x.2).comp_hasFDerivAt x hsnd
  have hb := (D.derivative_base i x.2).comp_hasFDerivAt x hsnd
  have he := ha.primitive.deriv_value.comp x (hfst.prodMk hs)
  have h := (hw.fun_mul he).add hb
  rw [show fderiv ℝ (D.primitive i) x = _ from h.fderiv]
  simp [smul_eq_mul, Dx_along, trace]
  have hid := D.along_relation (x := (x.1,sOfY x.2)) hx (abs_sOfY_lt_one x.2) i
  linear_combination
    v * value (x.1,sOfY x.2) (Ds (along (D.A i))) * weight_s p x.2 +
    v * vertical p x.2 * hid

lemma primitive_identity (hp : 0 < p) (hx : |x.1| < D.ε) (u v : ℝ) :
    ∑ i, (fderiv ℝ (D.primitive i) x (u,v)) ^ p = D.scale * x.2 * u^p := by
  simp_rw [D.derivative_primitive hx]
  rw [D.sum_power (x := (x.1,sOfY x.2)) hx (abs_sOfY_lt_one x.2), mul_pow]
  change D.scale * sOfY x.2 * (u^p * weight p x.2 ^ p) = _
  linear_combination D.scale * u^p * weight_p hp x.2

end StripData

end Wave3.Width.Powers
end
