module

public import Gromov.Physics.Frames.Fields
public import Gromov.Physics.Obstruction.Factor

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

def hes (n : Frames.Field ℝ) (t : ℝ) (x : Vec 3) (i j : Fin 3) : ℝ :=
  pderiv i (pderiv j (n t)) x

def jac (v : Frames.Field (Vec 3)) (t : ℝ) (x : Vec 3) (i j : Fin 3) : ℝ :=
  pderiv i (fun y => v t y j) x

def polar (P Q : SMat 3) (i j : Fin 3) : ℝ :=
  (∑ a, P i a * Q a j) - tr P * Q i j

def secondK (t : ℝ) (x : Vec 3) : SMat 3 :=
  ![![0,0,x 0*x 1],![0,0,-x 1^2/2],![x 0*x 1,-x 1^2/2,-(t^2+1)*x 2^2/2]]

variable (F : Expansion) (t : ℝ) (x : Vec 3) (i j : Fin 3)

def a0 : ℝ :=
  rev (hes F.n2 t x) i j + 2 * F.n0 t * curvature baseK i j +
    drift (F.v0 t) (jac F.v1 t x) baseK (baseD t) i j

def b0 : ℝ := stress (F.n0 t) (jac F.v1 t x) baseK i j

def b1 : ℝ := stress (F.n1 t x) (jac F.v2 t x) baseK i j +
  stress (F.n0 t) 0 (firstK t x) i j

def a1 : ℝ :=
  rev (hes F.n3 t x) i j + 2 * F.n1 t x * curvature baseK i j +
    2 * F.n0 t * (polar (firstK t x) baseK i j + polar baseK (firstK t x) i j) +
    drift (F.v1 t x) (jac F.v2 t x) baseK (baseD t) i j +
    drift (F.v0 t) (jac F.v1 t x) (firstK t x) (firstD t x) i j

def b2 : ℝ :=
  stress (F.n2 t x) (jac F.v3 t x) baseK i j +
    stress (F.n1 t x) 0 (firstK t x) i j + stress (F.n0 t) 0 (secondK t x) i j

structure Cancels : Prop where
  linear : ∀ t x i j, hes F.n1 t x i j = 0
  metric : ∀ t x i j, a0 F t x i j = 0
  stress₀ : ∀ t x i j, b0 F t x i j = 0
  stress₁ : ∀ t x i j, b1 F t x i j = 0

def lead (w : ℝ × Vec 3) : SMat 3 × SMat 3 :=
  (a1 F w.1 w.2, b2 F w.1 w.2)

def Weighted (k : Fin 10) : Prop :=
  ∃ g : ℝ × Vec 3 → SMat 3 × SMat 3, Continuous g ∧
    ∀ t x, lead F (t,x) = Projected.Channels.weights t k • g (t,x)

end Gromov.Physics.Defect
