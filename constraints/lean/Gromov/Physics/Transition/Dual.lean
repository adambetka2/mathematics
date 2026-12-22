module

public import Gromov.Physics.Transition.Compact

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Transition
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology

open Scaling Shrinking Obstruction

theorem separate {f g : Y} (h : ∀ (n : CcInfB ℝ) (v : CcInfB EuclVec),
    paired (embedL2B n) (embedL2B v) f = paired (embedL2B n) (embedL2B v) g) : f = g := by
  let T (a : CcInfB ℝ × CcInfB EuclVec) := source a.1 a.2
  have hd : DenseRange T :=
    (denseRange_embedL2B (V := ℝ)).prodMap (denseRange_embedL2B (V := EuclVec))
  let z := f - g
  have he : (paired z.1 z.2) ∘ T = (fun _ : Y => (0:ℝ)) ∘ T := by
    funext a
    have hh := sub_eq_zero.mpr (h a.1 a.2)
    rw [← map_sub,paired_eq] at hh
    change paired z.1 z.2 (source a.1 a.2) = 0
    rw [paired_eq, real_inner_comm z.1, real_inner_comm z.2]
    exact hh
  have hz : paired z.1 z.2 z = 0 :=
    congrFun (hd.equalizer (paired z.1 z.2).continuous continuous_const he) z
  rw [paired_eq] at hz
  have ⟨hl,hr⟩ := (add_eq_zero_iff_of_nonneg (real_inner_self_nonneg (x := z.1))
    (real_inner_self_nonneg (x := z.2))).mp hz
  exact sub_eq_zero.mp (Prod.ext (inner_self_eq_zero.mp hl) (inner_self_eq_zero.mp hr))

theorem test_integral (n : CcInfB ℝ) (v : CcInfB EuclVec) {f : Y} {a : Vec 3 → ℝ}
    {b : Vec 3 → Vec 3} (ha : (f.1 : Vec 3 → ℝ) =ᵐ[μB] a)
    (hb : (f.2 : Vec 3 → EuclVec) =ᵐ[μB] fun x => toE3 (b x)) :
    paired (embedL2B n) (embedL2B v) f =
      ∫ x in unitBall, (a x * n.1 x + euclInner (b x) (V v x)) := by
  rw [paired_integral]
  refine integral_congr_ae ?_
  filter_upwards [ha,hb,embedL2B_coeFn n,embedL2B_coeFn v] with x h₁ h₂ h₃ h₄
  have he : v.1 x = toE3 (V v x) := (toE3.apply_symm_apply _).symm
  rw [h₁,h₂,h₃,h₄,he,real_pair,RCLike.inner_apply,conj_trivial,mul_comm (n.1 x)]

theorem test_source (n : CcInfB ℝ) (v : CcInfB EuclVec) (ρ : CcInfB ℝ) (j : CcInfB EuclVec) :
    paired (embedL2B n) (embedL2B v) (source ρ j) =
      ∫ x in unitBall, (ρ.1 x * n.1 x + euclInner (V j x) (V v x)) := by
  apply test_integral n v (embedL2B_coeFn ρ)
  filter_upwards [embedL2B_coeFn j] with x hx
  exact hx.trans (toE3.apply_symm_apply _).symm

theorem dot_input (n : CcInfB ℝ) (v : CcInfB EuclVec) (ρ : CcInfB ℝ) (j : CcInfB EuclVec)
    (c : ℝ) (x : Vec 3) :
    (∑ b, (c • read (n.1 x) (V v x)) b * input ρ j x b) =
       c * (ρ.1 x * n.1 x + euclInner (V j x) (V v x)) := by
  rw [Fintype.sum_sum_type]
  simp only [Pi.smul_apply, smul_eq_mul, input, V, read, Fintype.sum_unique, euclInner,
    mul_add, mul_sum]
  congr 1
  · ring
  · exact sum_congr rfl fun i _ => by ring

end Gromov.Physics.Transition
