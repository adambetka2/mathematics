module
public import wave3.free_surfaces.disk
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)


lemma model_smooth : ContDiff ℝ ∞ model := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp [model] <;> fun_prop

def X (z : Plane) : V := ![1,0,z.1,z.2,z.1]
def Y (z : Plane) : V := ![0,1,-z.2,z.1,z.2]

lemma mx : D (1,0) model = X := by
  funext z
  apply radial model_smooth
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [model,X]
  · exact hasDerivAt_id' _
  · exact hasDerivAt_const _ _
  · convert! (((hasDerivAt_id' z.1).pow 2).sub_const (z.2^2)).div_const 2 using 1
    ring
  · simpa using (hasDerivAt_id' z.1).mul_const z.2
  · convert! (((hasDerivAt_id' z.1).pow 2).add_const (z.2^2)).div_const 2 using 1
    ring

lemma my : D (0,1) model = Y := by
  funext z
  apply angle model_smooth
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [model,Y]
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_id' _
  · convert! (((hasDerivAt_id' z.2).pow 2).const_sub (z.1^2)).div_const 2 using 1
    ring
  · simpa using (hasDerivAt_id' z.2).const_mul z.1
  · convert! (((hasDerivAt_id' z.2).pow 2).const_add (z.1^2)).div_const 2 using 1
    ring

set_option maxHeartbeats 1500000 in
lemma model_det : (frame model 0).det ≠ 0 := by
  have hx : ContDiff ℝ ∞ X := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i <;> simp [X] <;> fun_prop
  have hy : ContDiff ℝ ∞ Y := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i <;> simp [Y] <;> fun_prop
  have hxx : D (1,0) X 0 = ![0,0,1,0,1] := by
    apply radial hx
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [X] <;> first | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _
  have hxy : D (1,0) Y 0 = ![0,0,0,1,0] := by
    apply radial hy
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [Y] <;> first | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _
  have hyy : D (0,1) Y 0 = ![0,0,-1,0,1] := by
    apply angle hy
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [Y] <;> first | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _ |
      exact (hasDerivAt_id' (0:ℝ)).neg
  unfold frame
  rw [mx,my,hxx,hxy,hyy,Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ,Matrix.det_succ_row_zero (n := 3),Matrix.det_fin_three,
    Matrix.submatrix_apply,Fin.succAbove,X,Y]
end Wave3.FreeSurfaces
