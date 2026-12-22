module

public import MassGap.Bending.Square

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
namespace YMMassGap.Bending.Lens

def kernel (s : ℝ) := -72*s^7+192*s^5-216*s^3+96*s^2
def weight (s : ℝ) := 24/5*s^2*(1-s)^3*(3*s^2+9*s+8)
def multiplier (s : ℝ) := s*weight s/2
def lens (s x : ℝ) := 36*s^2*(1-x^2)*(1+5*((x-s)^2-s^2+(1-x^2)/2))

theorem density (s : ℝ) : (∫ x in s..1, lens s x) = kernel s := by
  let F := fun x => 90*s^3*x^4-180*s^3*x^2-18*s^2*x^5-12*s^2*x^3+126*s^2*x
  have hd (x : ℝ) : HasDerivAt F (lens s x) x := by
    have d := hasDerivAt_id' x
    convert ((((((d.pow 4).const_mul (90*s^3)).sub ((d.pow 2).const_mul (180*s^3))).sub
      ((d.pow 5).const_mul (18*s^2))).sub ((d.pow 3).const_mul (12*s^2))).add
      (d.const_mul (126*s^2))) using 1
    unfold lens;ring
  have hi : Continuous (lens s) := by unfold lens;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hi.intervalIntegrable _ _)]
  unfold F kernel
  ring

theorem unit : (∫ s in (0:ℝ)..1, weight s) = 1 := by
  let F := fun s : ℝ => -9/5*s^8+8*s^6-18*s^4+64/5*s^3
  have hd (s : ℝ) : HasDerivAt F (weight s) s := by
    have d := hasDerivAt_id' s
    convert (((((d.pow 8).const_mul (-9/5)).add ((d.pow 6).const_mul 8)).sub
      ((d.pow 4).const_mul 18)).add ((d.pow 3).const_mul (64/5))) using 1
    unfold weight;ring
  have hi : Continuous weight := by unfold weight;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hi.intervalIntegrable _ _)]
  norm_num [F]

theorem positive {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : 0 < weight s := by
  have hh := sub_pos.mpr hs.2
  have h₀ := hs.1
  unfold weight
  positivity

theorem dm (s : ℝ) : HasDerivAt multiplier (kernel s-weight s) s := by
  have d := hasDerivAt_id' s
  have hh := ((d.pow 2).const_mul 3).add (d.const_mul 9) |>.add_const 8
  have hw := (((d.pow 2).const_mul (24/5)).mul ((d.const_sub 1).pow 3)).mul hh
  convert (d.mul hw).div_const 2 using 1
  · rfl
  · simp only [kernel,weight,Pi.pow_apply,Pi.mul_apply,Pi.add_apply]
    ring

theorem identity {F D : ℝ → ℝ}
    (hd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt F (D s) s)
    (hc : ContinuousOn D (Icc 0 1)) :
    1-(∫ s in (0:ℝ)..1, kernel s*F s) =
      ∫ s in (0:ℝ)..1, weight s*(1-F s+s/2*D s) := by
  have hf : ContinuousOn F (Icc 0 1) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hw : Continuous weight := by unfold weight;fun_prop
  have hk : Continuous kernel := by unfold kernel;fun_prop
  let g := fun s => weight s*(1-F s+s/2*D s)
  have hg : ContinuousOn g (Icc 0 1) := hw.continuousOn.mul
    ((continuousOn_const.sub hf).add ((continuousOn_id.div_const 2).mul hc))
  have hi : ContinuousOn (fun s => kernel s*F s) (Icc 0 1) := hk.continuousOn.mul hf
  have hsum : ContinuousOn (fun s => kernel s*F s+g s) (Icc 0 1) := hi.add hg
  let P := fun s => multiplier s*F s
  let Q := fun s => kernel s*F s+g s-weight s
  have he (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt P (Q s) s := by
    convert (dm s).mul (hd s hs) using 1
    unfold Q g multiplier;ring
  rw [← uIcc_of_le zero_le_one] at hi hg hsum
  have ih := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=P) (f':=Q)
    (fun s hs => he s (by rwa [uIcc_of_le zero_le_one] at hs))
    ((hi.add hg).sub hw.continuousOn).intervalIntegrable
  unfold Q at ih
  rw [intervalIntegral.integral_sub hsum.intervalIntegrable (hw.intervalIntegrable _ _),
    intervalIntegral.integral_add hi.intervalIntegrable hg.intervalIntegrable,unit] at ih
  simp only [P,multiplier,weight,sub_self,zero_pow (by decide : 3 ≠ 0),zero_mul,mul_zero,
    zero_div] at ih
  change _ = ∫ s in (0:ℝ)..1, g s
  linarith

end YMMassGap.Bending.Lens
