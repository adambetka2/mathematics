module

public import Gromov.Physics.Sensors.Bump

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Sensors
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Scaling Shrinking Projected.Channels Transition

open Obstruction

abbrev Scalar := Vec 3 → ℝ
abbrev Shift := Vec 3 → Vec 3
abbrev Bump := CcInfB ℝ

def avg (φ : Bump) (f : Scalar) : ℝ := ∫ x, f x * φ.1 x

variable (φ : Bump) {f g : Scalar}

lemma avg_int (h : Continuous f) : Integrable (fun x => f x * φ.1 x) volume :=
  (h.mul (CcInfB.contDiff φ).continuous).integrable_of_hasCompactSupport
    (CcInfB.hasCompactSupport φ).mul_left

lemma avg_sub (h : Continuous f) (hg : Continuous g) :
    avg φ (fun x => f x - g x) = avg φ f - avg φ g := by
  simp only [avg, sub_mul,integral_sub (avg_int φ h) (avg_int φ hg)]

lemma avg_mul (a : ℝ) (g : Scalar) :
    avg φ (fun x => a * g x) = a * avg φ g := by
  simp only [avg, mul_assoc, integral_const_mul]

lemma avg_sum {ι : Type} [Fintype ι] {F : ι → Scalar} (hc : ∀ i, Continuous (F i)) :
    avg φ (fun x => ∑ i, F i x) = ∑ i, avg φ (F i) := by
  simp only [avg, sum_mul]
  exact integral_finsetSum _ (fun i _ => avg_int φ (hc i))

theorem avg_parts (h : ContDiff ℝ ∞ f) (j : Fin 3) :
    avg (pderivCcInfB j φ) f = -avg φ (pderiv j f) := by
  have hc : HasCompactSupport (fun x => f x * φ.1 x) := (CcInfB.hasCompactSupport φ).mul_left
  have hφ := CcInfB.contDiff φ
  have hz := integral_pderiv_eq_zero j (h.mul hφ) hc
  have he : (fun x => pderiv j (fun y => f y * φ.1 y) x) =
      fun x => pderiv j f x * φ.1 x + f x * pderiv j φ.1 x :=
    funext fun x => pderiv_mul j (h.differentiable (by simp) x) (hφ.differentiable (by simp) x)
  have hi : Integrable (fun x => f x * pderiv j φ.1 x) volume :=
    avg_int (pderivCcInfB j φ) h.continuous
  rw [he, integral_add (avg_int φ (pderiv_contDiff j h).continuous) hi] at hz
  exact eq_neg_of_add_eq_zero_right hz

def measure (N : Scalar) (Y : Shift) : Shrinking.Y →L[ℝ] ℝ :=
  paired (onB N) (onB (fun x => toE3 (Y x)))

theorem measure_integral {N : Scalar} {Y : Shift} (hn : Continuous N) (hy : Continuous Y)
    {z : Shrinking.Y} {a : Scalar} {b : Shift} (ha : (z.1 : Vec 3 → ℝ) =ᵐ[μB] a)
    (hb : (z.2 : Vec 3 → EuclVec) =ᵐ[μB] fun x => toE3 (b x)) :
    measure N Y z = ∫ x in unitBall, (a x * N x + euclInner (b x) (Y x)) := by
  rw [measure,paired_integral]
  refine integral_congr_ae ?_
  have h : ContinuousOn (fun x => toE3 (Y x)) ball :=
    (toE3.continuous.comp hy).continuousOn
  filter_upwards [ha,hb,onB_ae hn.continuousOn,onB_ae h] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,real_pair,RCLike.inner_apply,conj_trivial,mul_comm (N x)]

theorem measure_test (n : Bump) (v : CcInfB EuclVec) :
    measure n.1 (V v) = paired (embedL2B n) (embedL2B v) := by
  change paired (onB n.1) (onB (fun x => toE3 (V v x))) = _
  congr 1
  · exact Lp.ext ((onB_ae (CcInfB.contDiff n).continuous.continuousOn).trans
      (embedL2B_coeFn n).symm)
  · apply Lp.ext
    have hc : ContinuousOn (fun x => toE3 (V v x)) ball :=
      (toE3.continuous.comp (V_smooth v).continuous).continuousOn
    filter_upwards [onB_ae hc,embedL2B_coeFn v] with x ha hb
    exact ha.trans ((toE3.apply_symm_apply _).trans hb.symm)

def loadH (φ : Bump) : Y := (embedL2B φ,0)

def loadV (φ : Bump) (i : Fin 3) : Y :=
  (0,onB (fun x => toE3 (Pi.single i (φ.1 x))))

theorem measure_H {N : Scalar} {Y : Shift} (hn : Continuous N) (hy : Continuous Y) :
    measure N Y (loadH φ) = avg φ N := by
  have h : ((loadH φ).2 : Vec 3 → EuclVec) =ᵐ[μB] fun _ => toE3 0 := by
    simp only [loadH,map_zero]
    exact Lp.coeFn_zero _ _ _
  rw [measure_integral hn hy (b := fun _ => 0) (embedL2B_coeFn φ) h]
  simp only [euclInner,Pi.zero_apply,zero_mul,sum_const_zero,add_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp [avg,mul_comm]
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (CcInfB.tsupport_subset φ hm)),zero_mul]

theorem measure_V {N : Scalar} {Y : Shift} (hn : Continuous N) (hy : Continuous Y) (i : Fin 3) :
    measure N Y (loadV φ i) = avg φ (fun x => Y x i) := by
  have ha : ((loadV φ i).1 : Vec 3 → ℝ) =ᵐ[μB] fun _ => 0 := Lp.coeFn_zero _ _ _
  have hb : ContinuousOn (fun x => toE3 (Pi.single i (φ.1 x))) ball := by
    apply Continuous.continuousOn
    apply toE3.continuous.comp
    exact continuous_pi fun l => by
      by_cases hl : l = i
      · subst l;simpa using (CcInfB.contDiff φ).continuous
      · simp [hl,continuous_const]
  rw [measure_integral hn hy (b := fun x => Pi.single i (φ.1 x)) ha (onB_ae hb)]
  simp [euclInner,Pi.single_apply,ite_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp [avg,mul_comm]
  · intro x hx
    simp [image_eq_zero_of_notMem_tsupport (fun hm => hx (CcInfB.tsupport_subset φ hm))]

end Gromov.Physics.Sensors
