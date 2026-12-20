module

public import higher_order_pde.waring.cone.product
public import higher_order_pde.waring.cone.line

@[expose] public section

/-! The radial variable changes without contributing to the induced tensor. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Cone
open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets
open HigherOrderPDE.Waring.Exact.Lower

variable {n p q : ℕ}

def exponent (p : ℕ) := ((p:ℝ) - 1) / p

def speed (p : ℕ) (t : ℝ) := exponent p * Real.exp t

lemma speed_ne (hp : 2 ≤ p) (t : ℝ) : speed p t ≠ 0 := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  unfold speed exponent
  exact mul_ne_zero (div_ne_zero (by linarith) (by linarith)) (Real.exp_pos _).ne'

lemma gap_deriv (i : Fin (p+1)) (t : ℝ) :
    HasDerivAt (fun s => gap s i) (Real.exp t) t := by
  exact ((Real.hasDerivAt_exp t).const_add _).sub_const _

variable (K : Knots p)

def Knots.curve (i : Fin (p+1)) (t : ℝ) :=
  K.c i * Real.exp (exponent p * Real.log (gap t i))

lemma Knots.curve_pow (hp : 0 < p) (i : Fin (p+1)) (t : ℝ) :
    K.curve i t ^ p = K.c i ^ p * gap t i ^ (p-1) := by
  have hh : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [curve,mul_pow,← Real.exp_natCast_mul,← mul_assoc,show (p:ℝ) * exponent p = ↑(p-1 : ℕ) by
        rw [Nat.cast_sub hp,Nat.cast_one,exponent,mul_div_cancel₀ _ hh],
      Real.exp_natCast_mul,Real.exp_log (gap_pos _ _)]

lemma Knots.curve_deriv (i : Fin (p+1)) (t : ℝ) :
    HasDerivAt (K.curve i) (K.curve i t * (gap t i)⁻¹ * speed p t) t := by
  convert (((((gap_deriv i t).log (gap_pos t i).ne').const_mul (exponent p)).exp).const_mul
    (K.c i)) using 1
  · rfl
  unfold curve speed
  ring

lemma Knots.curve_smooth (i : Fin (p+1)) : ContDiff ℝ ∞ (K.curve i) := by
  have hh : ContDiff ℝ ∞ (fun t => gap t i) := by unfold gap; fun_prop
  have hl := hh.log (fun t => (gap_pos t i).ne')
  unfold curve
  exact contDiff_const.mul (contDiff_const.mul hl).exp

def Knots.scale (t : ℝ) := K.rate t * speed p t ^ p

lemma Knots.scale_ne (hp : 2 ≤ p) (t : ℝ) : K.scale t ≠ 0 :=
  mul_ne_zero (K.rate_ne t) (pow_ne_zero _ (speed_ne hp t))

lemma Knots.scale_smooth : ContDiff ℝ ∞ K.scale := by
  have hh : ContDiff ℝ ∞ K.rate := by
    unfold rate
    apply ContDiff.sum
    intro i _
    exact contDiff_const.div (by unfold gap; fun_prop) (fun t => (gap_pos t i).ne')
  unfold scale speed
  fun_prop

def Knots.raw (z : Plane) (i : Fin (p+1)) := z.2 * K.curve i z.1

theorem Knots.raw_smooth : ContDiff ℝ ∞ K.raw :=
  contDiff_pi.mpr fun i => contDiff_snd.mul ((K.curve_smooth i).comp contDiff_fst)

lemma Knots.fderiv_raw (i : Fin (p+1)) (z w : Plane) :
    fderiv ℝ K.raw z w i =
      K.curve i z.1 * (w.2 + (gap z.1 i)⁻¹ * (speed p z.1 * z.2 * w.1)) := by
  have hh := (K.raw_smooth.differentiable (by simp) z).hasFDerivAt
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (p+1) => ℝ) i).hasFDerivAt.comp z hh
  have hf := (hasFDerivAt_id (𝕜 := ℝ) z).fst
  have hg := (hasFDerivAt_id (𝕜 := ℝ) z).snd
  have he := h.unique (hg.mul ((K.curve_deriv i z.1).comp_hasFDerivAt z hf))
  have hr := congrArg (fun L : Plane →L[ℝ] ℝ => L w) he
  simp at hr
  rw [hr]
  ring

theorem Knots.raw_identity (hp : 0 < p) (z : Plane) (w : Fin p → Plane) :
    (∑ i, ∏ j, fderiv ℝ K.raw z (w j) i) =
      K.scale z.1 * z.2 ^ p * ∏ j, (w j).1 := by
  simp_rw [K.fderiv_raw,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,K.curve_pow hp]
  rw [K.product hp z.1 (fun j => (w j).2) (fun j => speed p z.1 * z.2 * (w j).1),
    prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_pow,scale]
  ring

end HigherOrderPDE.Waring.Cone
