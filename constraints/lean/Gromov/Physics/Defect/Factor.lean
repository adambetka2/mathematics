module

public import Gromov.Physics.Defect.Layers
public import Gromov.Physics.Defect.Second

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Defect
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Sensors Frames Obstruction

variable (F : Expansion) (t r : ℝ) (x : Vec 3) (i j : Fin 3)

def metricRem : ℝ :=
  rev (h₃ F t r x) i j + 2*n₁ F t r x*curvature (bg t r x).1 i j +
    2*F.n0 t*(polar (dK t r x) (bg t r x).1 i j + polar baseK (dK t r x) i j) +
    drift (v₁ F t r x) (z₂ F t r x) (bg t r x).1 (bg t r x).2 i j +
    drift (F.v0 t) (jac F.v1 t x) (dK t r x) (dD t r x) i j

def stressRem : ℝ :=
  stress (n₂ F t r x) (z₃ F t r x) (bg t r x).1 i j +
    stress (F.n1 t x) 0 (dK t r x) i j + stress (F.n0 t) 0 (eK t r x) i j

def remPair (w : Box) : SMat 3 × SMat 3 :=
  (metricRem F w.1 w.2.1 w.2.2,stressRem F w.1 w.2.1 w.2.2)

theorem at_zero : remPair F (t,0,x) = lead F (t,x) := by
  have hp : (0:ℝ) • x ∈ vacPatch3 := by simp [vacPatch3]
  apply Prod.ext <;> funext a b <;>
    simp [remPair,metricRem,stressRem,lead,a1,b2,expandK t hp,expandD t hp,
    zeroK,zeroD,zero2,n₁,n₂,v₁,h₃,z₂,z₃]

variable {r x}

lemma curvature_rem (hp : r • x ∈ vacPatch3) :
    curvature (bg t r x).1 i j = curvature baseK i j +
      r*(polar (dK t r x) (bg t r x).1 i j + polar baseK (dK t r x) i j) := by
  rw [expandK t hp]
  simp only [curvature,polar,Pi.add_apply,Pi.smul_apply,smul_eq_mul,tr_linear,Fin.sum_univ_three]
  ring

lemma stress_rem (a b c : ℝ) (Z U W : SMat 3) (hp : r • x ∈ vacPatch3) :
    stress (a + r*(b+r*c)) (r • (Z + r • (U+r • W))) (r • (bg t r x).1) i j =
      r*stress a Z baseK i j + r^2*(stress b U baseK i j + stress a 0 (firstK t x) i j) +
        r^3*(stress c W (bg t r x).1 i j +
          stress b 0 (dK t r x) i j + stress a 0 (eK t r x) i j) := by
  rw [expandK t hp,expand2 t hp]
  simp only [stress, tr_scale, tr_linear, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have h0 : tr 0 = 0 := by simp [tr]
  rw [h0]
  ring

lemma drift_rem (hp : r • x ∈ vacPatch3) :
    drift (V F t r x) (jac F.v1 t x + r • z₂ F t r x) (bg t r x).1 (bg t r x).2 i j =
      drift (F.v0 t) (jac F.v1 t x) baseK (baseD t) i j +
        r*drift (F.v0 t) (jac F.v1 t x) (dK t r x) (dD t r x) i j +
        r*drift (v₁ F t r x) (z₂ F t r x) (bg t r x).1 (bg t r x).2 i j := by
  change drift (F.v0 t + r • v₁ F t r x) _ _ _ i j = _
  rw [drift_first,expandK t hp,expandD t hp,drift_second]

variable {F}

theorem factor (h : Regular F) (hc : Cancels F) (hp : r • x ∈ vacPatch3)
    {A : Vec 3 → SMat 3} (ha : A x = r • (bg t r x).1)
    (hd : ∀ a i j, pderiv a (fun y => A y i j) x = r^2*(bg t r x).2 a i j) :
    adjEinstein flatMetric A (N F t r) (V F t r) x = r^3 • remPair F (t,r,x) := by
  have hn := derivative_n t r x h hc
  have hv := derivative_v t r x h
  have hd' : ∀ a i j, pderiv a (fun y => A y i j) x =
      (r^2 • (bg t r x).2) a i j := hd
  apply Prod.ext
  · funext a b
    change adjEinsteinH _ _ _ _ x a b = r^3 * metricRem F t r x a b
    rw [flat_h hn hv hd',ha,curvature_scale,drift_scale,rev_expand,drift_rem F t a b hp]
    have hm := hc.metric t x a b
    unfold a0 at hm
    have HN : N F t r x = F.n0 t + r*n₁ F t r x := rfl
    rw [HN,metricRem]
    rw [curvature_rem t a b hp]
    linear_combination r^2*hm
  · funext a b
    change adjEinsteinK _ _ _ _ x a b = r^3 * stressRem F t r x a b
    rw [flat_k _ _ hv,ha]
    exact (stress_rem t a b (F.n0 t) (F.n1 t x) (n₂ F t r x) (jac F.v1 t x)
      (jac F.v2 t x) (z₃ F t r x) hp).trans (by
        change r*b0 F t x a b + r^2*b1 F t x a b + r^3*stressRem F t r x a b = _
        rw [hc.stress₀,hc.stress₁,mul_zero,mul_zero,zero_add,zero_add])

theorem actual (h : Regular F) (hc : Cancels F) (hr : |r| ≤ 1/2) (hx : x ∈ ball) :
    adjEinstein flatMetric (second t r) (N F t r) (V F t r) x = r^3 • remPair F (t,r,x) :=
  factor t h hc (in_chart hr hx) rfl (second_pderiv t hr hx)

end Gromov.Physics.Defect
