module

public import Gromov.JetRule
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false
open Gromov.Targets Real
namespace YMMassGap.Bending.Helix

abbrev dx (i : Fin 4) : R 4 →L[ℝ] ℝ := ContinuousLinearMap.proj i

def X (a ω d : ℝ) (x : R 4) : R 11 :=
  ![x 0,a*cos (ω*x 1),a*sin (ω*x 1),d*x 1,x 2,x 3,0,0,0,0,0]

def Y (v : R 4 → ℝ) (ω : ℝ) (x : R 4) : R 11 :=
  ![0,-v x*cos (ω*x 1),-v x*sin (ω*x 1),0,0,0,0,0,0,0,0]

def GX (a ω d : ℝ) (x : R 4) : Fin 11 → R 4 →L[ℝ] ℝ :=
  ![dx 0,a • (-sin (ω*x 1) • (ω • dx 1)),a • (cos (ω*x 1) • (ω • dx 1)),
    d • dx 1,dx 2,dx 3,0,0,0,0,0]

def GY (v : R 4 → ℝ) (ω : ℝ) (x : R 4) : Fin 11 → R 4 →L[ℝ] ℝ :=
  ![0,(-v x) • (-sin (ω*x 1) • (ω • dx 1)) + cos (ω*x 1) • (-fderiv ℝ v x),
    (-v x) • (cos (ω*x 1) • (ω • dx 1)) + sin (ω*x 1) • (-fderiv ℝ v x),
    0,0,0,0,0,0,0,0]

theorem dX (a ω d : ℝ) (x : R 4) :
    fderiv ℝ (X a ω d) x = ContinuousLinearMap.pi (GX a ω d x) := by
  apply HasFDerivAt.fderiv
  have hc := ((dx 1).hasFDerivAt (x:=x)).const_mul ω
  rw [hasFDerivAt_pi (φ:=fun i y => X a ω d y i)]
  intro i
  fin_cases i
  · exact (dx 0).hasFDerivAt
  · exact hc.cos.const_mul a
  · exact hc.sin.const_mul a
  · exact (dx 1).hasFDerivAt.const_mul d
  · exact (dx 2).hasFDerivAt
  · exact (dx 3).hasFDerivAt
  all_goals exact hasFDerivAt_const _ _

theorem dY {v : R 4 → ℝ} (ω : ℝ) {x : R 4} (hv : DifferentiableAt ℝ v x) :
    fderiv ℝ (Y v ω) x = ContinuousLinearMap.pi (GY v ω x) := by
  apply HasFDerivAt.fderiv
  have hc := ((dx 1).hasFDerivAt (x:=x)).const_mul ω
  rw [hasFDerivAt_pi (φ:=fun i y => Y v ω y i)]
  intro i
  fin_cases i
  · exact hasFDerivAt_const _ _
  · exact hv.hasFDerivAt.neg.fun_mul hc.cos
  · exact hv.hasFDerivAt.neg.fun_mul hc.sin
  all_goals exact hasFDerivAt_const _ _

set_option maxHeartbeats 800000 in
theorem metric {a ω d : ℝ} (hs : (a*ω)^2+d^2=1) (x u v : R 4) :
    (∑ k, fderiv ℝ (X a ω d) x u k * fderiv ℝ (X a ω d) x v k) =
    ∑ i, u i * v i := by
  rw [dX]
  simp [GX,dx,Fin.sum_univ_succ]
  linarith only [congrArg (fun z : ℝ => z*(a*ω)^2*u 1*v 1) (sin_sq_add_cos_sq (ω*x 1)),
    congrArg (fun z : ℝ => z*u 1*v 1) hs]

set_option maxHeartbeats 800000 in
theorem bending (a ω d : ℝ) {v : R 4 → ℝ} {x : R 4} (hv : DifferentiableAt ℝ v x)
    (i j : Fin 4) :
    variation (X a ω d) (Y v ω) x i j =
      -2*(a*ω^2)*v x*basisVector i 1*basisVector j 1 := by
  rw [variation,dX,dY ω hv]
  simp [GX,GY,dx,Fin.sum_univ_succ]
  linarith only [congrArg (fun z : ℝ => z*a*ω^2*v x*basisVector i 1*basisVector j 1)
    (sin_sq_add_cos_sq (ω*x 1))]

def lift (a ω : ℝ) (w : R 4 → ℝ) (x : R 4) : ℝ := -(w x)/(2*(a*ω^2))

theorem right_inverse {a ω : ℝ} (d : ℝ) (ha : a ≠ 0) (ho : ω ≠ 0)
    {w : R 4 → ℝ} {x : R 4} (hw : DifferentiableAt ℝ w x) (i j : Fin 4) :
    variation (X a ω d) (Y (lift a ω w) ω) x i j =
      w x*basisVector i 1*basisVector j 1 := by
  have hv : DifferentiableAt ℝ (lift a ω w) x := by
    unfold lift
    fun_prop
  rw [bending a ω d hv]
  unfold lift
  field_simp

theorem local_support (a ω : ℝ) (w : R 4 → ℝ) :
    Function.support (Y (lift a ω w) ω) ⊆ Function.support w := by
  intro x hy hx
  apply hy
  funext i
  fin_cases i <;> simp [Y,lift,hx]

end YMMassGap.Bending.Helix
