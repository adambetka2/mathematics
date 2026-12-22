module

public import Gromov.Physics.Dilation.Pointwise

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Dilation
open Finset MeasureTheory
open Gromov.Physics Einstein
open scoped ContDiff RealInnerProductSpace
open Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Gromov.Lifting ScalarCurvature
open Einstein.Augmented Einstein.FlatCorrection Shrinking

abbrev Tests := Test × Test

def insert (v : Tests) : Shrinking.X := test v.1 v.2
def pair (v : Tests) (x : Vec 3) : Pair 3 := (field v.1 x,field v.2 x)
def perturb (v : Tests) (x : Vec 3) : Data 3 := Gromov.Targets.jet 2 (pair v) x

theorem smooth_field (f : Test) : ContDiff ℝ ∞ (field f) :=
  Sym2Tensor.toSMatCLM.contDiff.comp (CcInfB.contDiff f)

theorem smooth_pair (v : Tests) : ContDiff ℝ ∞ (pair v) :=
  (smooth_field _).prodMk (smooth_field _)

theorem insert_sub (v w : Tests) : insert (v-w) = insert v - insert w := by
  simp [insert,test]

theorem perturb_sub (v w : Tests) (x : Vec 3) :
    perturb (v-w) x = perturb v x - perturb w x := by
  have he : pair (v-w) = pair v - pair w := by
    funext y
    change (Sym2Tensor.toSMatCLM (v.1.1 y - w.1.1 y),Sym2Tensor.toSMatCLM (v.2.1 y - w.2.1 y)) = _
    rw [map_sub,map_sub]
    rfl
  unfold perturb
  rw [he]
  funext i
  exact iteratedFDeriv_sub_apply ((smooth_pair v).contDiffAt.of_le (by simp))
    ((smooth_pair w).contDiffAt.of_le (by simp))

theorem layer_bound (v : Tests) (x : Vec 3) (a : ℝ) (i : Fin 3) {d : ℝ} (hd : 0 ≤ d)
    (hg : |a^i.val| * ‖iteratedFDeriv ℝ i.val (field v.1) x‖ ≤ d)
    (hk : i.val < 2 → |a^(i.val+1)| * ‖iteratedFDeriv ℝ i.val (field v.2) x‖ ≤ d) :
    ‖stretch a 2 (perturb v x) i‖ ≤ d := by
  refine ContinuousMultilinearMap.opNorm_le_bound hd fun w => ?_
  have he : (perturb v x i w).1 = iteratedFDeriv ℝ i.val (field v.1) x w :=
    congrArg (fun z : Gromov.Targets.Tower 3 2 (SMat 3) => z i w)
      (fstJet_jet 2 (smooth_field v.1).contDiffAt (smooth_field v.2).contDiffAt)
  have he' : (perturb v x i w).2 = iteratedFDeriv ℝ i.val (field v.2) x w :=
    congrArg (fun z : Gromov.Targets.Tower 3 2 (SMat 3) => z i w)
      (sndJet_jet 2 (smooth_field v.1).contDiffAt (smooth_field v.2).contDiffAt)
  rw [stretch_apply,Prod.norm_def,he,he']
  refine max_le ?_ ?_
  · rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ w) (abs_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hg (by positivity))
  · split
    · rename_i h
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ w) (abs_nonneg _)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hk h) (by positivity))
    · rw [zero_smul,norm_zero]
      positivity

theorem norm_bound (v : Tests) (x : Vec 3) {a d : ℝ} (ha : 0 ≤ a)
    (h0 : ‖field v.1 x‖ ≤ d)
    (h1 : a * ‖fderiv ℝ (field v.1) x‖ ≤ d) (k0 : a * ‖field v.2 x‖ ≤ d)
    (h2 : a^2 * ‖fderiv ℝ (fderiv ℝ (field v.1)) x‖ ≤ d)
    (k1 : a^2 * ‖fderiv ℝ (field v.2) x‖ ≤ d) :
    ‖stretch a 2 (perturb v x)‖ ≤ d := by
  have hd := (norm_nonneg _).trans h0
  apply (pi_norm_le_iff_of_nonneg hd).mpr
  intro i
  apply layer_bound v x a i hd
  · fin_cases i
    · simpa [norm_iteratedFDeriv_zero]
    · simpa [norm_iteratedFDeriv_one,abs_of_nonneg ha]
    · change |a^2| * ‖iteratedFDeriv ℝ (1+1) (field v.1) x‖ ≤ d
      rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one,abs_of_nonneg (sq_nonneg _)]
      exact h2
  · fin_cases i <;> simp [norm_iteratedFDeriv_zero,norm_iteratedFDeriv_one,abs_of_nonneg ha,
      abs_of_nonneg (sq_nonneg a),k0,k1]

end Gromov.Physics.Dilation
