module
public import wave3.free_surfaces.stability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)

open Real

def orbit (θ a b c : ℝ) : V :=
  ![a*cos θ,a*sin θ,b*cos (2*θ),b*sin (2*θ),c]
def turn (θ a b : ℝ) : V :=
  ![-(a*sin θ),a*cos θ,-(b*sin (2*θ)*2),b*cos (2*θ)*2,0]
def polar (a b c : ℝ → ℝ) (x : Plane) := orbit x.2 (a x.1) (b x.1) (c x.1)
def angular (a b : ℝ → ℝ) (x : Plane) := turn x.2 (a x.1) (b x.1)

variable {a b c : ℝ → ℝ}
lemma polar_smooth (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (polar a b c) := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp [polar,orbit] <;> fun_prop

lemma angular_smooth (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (angular a b) := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp [angular,turn] <;> fun_prop

lemma radial {F : Plane → V} (hf : ContDiff ℝ ∞ F) (x : Plane) {v : V}
    (h : HasDerivAt (fun t => F (t,x.2)) v x.1) : D (1,0) F x = v :=
  (((hf.differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt_of_eq _
    ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const _ x.2)) rfl).unique h

lemma angle {F : Plane → V} (hf : ContDiff ℝ ∞ F) (x : Plane) {v : V}
    (h : HasDerivAt (fun t => F (x.1,t)) v x.2) : D (0,1) F x = v :=
  (((hf.differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt_of_eq _
    ((hasDerivAt_const _ x.1).prodMk (hasDerivAt_id' x.2)) rfl).unique h

lemma du (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    D (1,0) (polar a b c) = polar (deriv a) (deriv b) (deriv c) := by
  funext x
  apply radial (polar_smooth ha hb hc)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (ha.differentiable (by simp) x.1).hasDerivAt.mul_const (cos x.2)
  · exact (ha.differentiable (by simp) x.1).hasDerivAt.mul_const (sin x.2)
  · exact (hb.differentiable (by simp) x.1).hasDerivAt.mul_const (cos (2*x.2))
  · exact (hb.differentiable (by simp) x.1).hasDerivAt.mul_const (sin (2*x.2))
  · exact (hc.differentiable (by simp) x.1).hasDerivAt

lemma dt (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    D (0,1) (polar a b c) = angular a b := by
  funext x
  apply angle (polar_smooth ha hb hc)
  have he := (hasDerivAt_id' x.2).const_mul 2
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [angular,turn,polar,orbit] using (hasDerivAt_cos x.2).const_mul (a x.1)
  · exact (hasDerivAt_sin x.2).const_mul (a x.1)
  · simpa [angular,turn,polar,orbit,mul_assoc] using he.cos.const_mul (b x.1)
  · simpa [angular,turn,polar,orbit,mul_assoc] using he.sin.const_mul (b x.1)
  · exact hasDerivAt_const x.2 (c x.1)
lemma dut (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    D (1,0) (angular a b) = angular (deriv a) (deriv b) := by
  funext x
  apply radial (angular_smooth ha hb)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact ((ha.differentiable (by simp) x.1).hasDerivAt.mul_const (sin x.2)).neg
  · exact (ha.differentiable (by simp) x.1).hasDerivAt.mul_const (cos x.2)
  · exact (((hb.differentiable (by simp) x.1).hasDerivAt.mul_const (sin (2*x.2))).mul_const 2).neg
  · exact ((hb.differentiable (by simp) x.1).hasDerivAt.mul_const (cos (2*x.2))).mul_const 2
  · exact hasDerivAt_const x.1 (0:ℝ)

lemma dtt (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (x : Plane) :
    D (0,1) (angular a b) x = orbit x.2 (-(a x.1)) (-(4*b x.1)) 0 := by
  apply angle (angular_smooth ha hb)
  have he := (hasDerivAt_id' x.2).const_mul 2
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [angular,turn,orbit]
  · exact ((hasDerivAt_sin x.2).const_mul (a x.1)).neg
  · simpa using (hasDerivAt_cos x.2).const_mul (a x.1)
  · convert ((he.sin.const_mul (b x.1)).mul_const 2).neg using 1; ring
  · convert ((he.cos.const_mul (b x.1)).mul_const 2) using 1; ring
  · exact hasDerivAt_const x.2 (0:ℝ)
end Wave3.FreeSurfaces
