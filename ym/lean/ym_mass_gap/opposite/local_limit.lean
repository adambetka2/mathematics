module

public import ym_mass_gap.opposite.regime
public import ym_mass_gap.lattice.excitation.haar_moments
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! A limitation of worst-case contraction in the six-staple Wilson conditional law. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real

namespace YMMassGap.Opposite.Local
open Excitation

lemma tangent (x : ℝ) : sinh x * sinh x ≤ x * cosh x * sinh x := by
  let f := fun y : ℝ => y * cosh y - sinh y
  have der (y : ℝ) : HasDerivAt f (y * sinh y) y := by
    simpa [f] using (((hasDerivAt_id' y).fun_mul (hasDerivAt_cosh y)).fun_sub (hasDerivAt_sinh y))
  have m : Monotone f := by
    apply monotone_of_deriv_nonneg (fun y => (der y).differentiableAt)
    intro y
    rw [(der y).deriv]
    rcases le_total 0 y with h|h
    · exact mul_nonneg h (sinh_nonneg_iff.mpr h)
    · exact mul_nonneg_of_nonpos_of_nonpos h (sinh_nonpos_iff.mpr h)
  have z : f 0 = 0 := by simp [f]
  rw [← sub_nonneg, ← sub_mul]
  rcases le_total 0 x with h|h
  · exact mul_nonneg (z ▸ m h : 0 ≤ f x) (sinh_nonneg_iff.mpr h)
  · exact mul_nonneg_of_nonpos_of_nonpos ((m h).trans_eq z) (sinh_nonpos_iff.mpr h)

lemma lower (x : ℝ) :
    4*x^2-1 ≤ ((3*x-1)*exp (2*x) + (3*(-x)-1)*exp (2*(-x)))/2 := by
  have l : 2*x^2 ≤ x*sinh (2*x) := by
    rcases le_total 0 x with h|h
    · nlinarith [mul_le_mul_of_nonneg_left (self_le_sinh_iff.mpr (show 0 ≤ 2*x by linarith)) h]
    · nlinarith [mul_le_mul_of_nonpos_left (sinh_le_self_iff.mpr (show 2*x ≤ 0 by linarith)) h]
  have u : cosh (2*x) ≤ 1 + x*sinh (2*x) := by
    rw [cosh_two_mul,sinh_two_mul]
    nlinarith [cosh_sq_sub_sinh_sq x,tangent x]
  rw [mul_neg 2]
  rw [sinh_eq] at l
  rw [sinh_eq,cosh_eq] at u
  linarith only [l,u]

def Z (b : ℝ) := ∫ g : SU2, exp (b*SU2.normTrace g) ∂su2Haar
def J (b : ℝ) := ∫ g : SU2, SU2.normTrace g * exp (b*SU2.normTrace g) ∂su2Haar
def tilt (b : ℝ) := J b / Z b

lemma tilt_aux : Z 2 ≤ 3 * J 2 := by
  let a := SU2.normTrace
  let f := fun g => (3*a g-1)*exp (2*a g)
  have c := SU2.continuous_normTrace
  have ce : Continuous (fun g => exp (2*a g)) := Real.continuous_exp.comp (continuous_const.mul c)
  have i := ce.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := su2Haar)
  have j : Integrable (fun g => SU2.normTrace g * exp (2*SU2.normTrace g)) su2Haar := (c.mul ce).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := su2Haar)
  have cf : Continuous f := ((continuous_const.mul c).sub continuous_const).mul ce
  have R := integral_su2Haar_mul_left SU2.negOne f
  have v : (∫ g, f g ∂su2Haar) = 3*J 2-Z 2 := by
    unfold J Z
    rw [← integral_const_mul, ← integral_sub (j.const_mul _) i]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => by dsimp [f,a]; ring)
  have c1 : Continuous (fun g => 4*a g^2-1) :=
    (continuous_const.mul (c.pow 2)).sub continuous_const
  have c2 : Continuous (fun g => f (SU2.negOne * g)) := cf.comp (continuous_const.mul continuous_id')
  have e := integral_mono (μ := su2Haar)
    (c1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((show Continuous (fun g => (f g + f (SU2.negOne * g))/2) from (cf.add c2).div_const 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun g => by simpa only [Function.comp_apply,f,a,SU2.normTrace_negOne_mul] using lower (a g))
  have ci : Integrable (fun g => a g ^ 2) su2Haar := su2Coord_integrable_pow 0 2
  rw [integral_div,integral_add
    (cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (c2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),R,v,
    integral_sub (ci.const_mul _) (integrable_const _),
    integral_const_mul,integral_const] at e
  simp only [a,integral_su2Haar_normTrace_sq,probReal_univ,one_smul] at e
  linarith


lemma tilting (b : ℝ) :
    Integrable (fun g => exp (b*SU2.normTrace g)) su2Haar ∧
    Integrable (fun g => SU2.normTrace g * exp (b*SU2.normTrace g)) su2Haar := by
  have c := SU2.continuous_normTrace
  have ce : Continuous (fun g => exp (b*SU2.normTrace g)) :=
    Real.continuous_exp.comp (continuous_const.mul c)
  exact ⟨ce.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    (c.mul ce).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩

lemma tilt_lower {b : ℝ} (hb : 2 ≤ b) : 1/3 ≤ tilt b := by
  have pos : 0 < Z b := by
    have h := integral_mono (integrable_const (exp (-b))) (tilting b).1 (fun g =>
      exp_le_exp.mpr (show -b ≤ b * SU2.normTrace g by
        nlinarith [(abs_le.mp (SU2.abs_normTrace_le_one g)).1]))
    simpa [Z] using (exp_pos (-b)).trans_le (show exp (-b) ≤ Z b by simpa [Z] using h)
  let f := fun (t : ℝ) (g : SU2) => (3*SU2.normTrace g-1)*exp (t*SU2.normTrace g)
  have ic (t : ℝ) : Integrable (f t) su2Haar ∧
      (∫ g, f t g ∂su2Haar) = 3*J t-Z t := by
    obtain ⟨i,j⟩ := tilting t
    have e : f t = fun g => 3*(SU2.normTrace g * exp (t*SU2.normTrace g)) -
        exp (t*SU2.normTrace g) := funext fun g => by dsimp [f]; ring
    rw [e,integral_sub (j.const_mul _) i,integral_const_mul]
    exact ⟨(j.const_mul _).sub i,rfl⟩
  let k := exp ((b-2)/3)
  have mono : ∀ g, k * f 2 g ≤ f b g := by
    intro g
    dsimp [k,f]
    rw [mul_left_comm,← exp_add]
    rcases le_total (1/3) (SU2.normTrace g) with h|h
    · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by linarith)
    · exact mul_le_mul_of_nonpos_left (exp_le_exp.mpr (by nlinarith)) (by linarith)
  have e := integral_mono ((ic 2).1.const_mul k) (ic b).1 mono
  rw [integral_const_mul,(ic 2).2,(ic b).2] at e
  have q := (mul_nonneg (exp_pos _).le (sub_nonneg.mpr tilt_aux)).trans e
  rw [tilt,le_div_iff₀ pos]
  linarith

lemma tilt_neg (b : ℝ) : tilt (-b) = -tilt b := by
  have h := integral_su2Haar_mul_left SU2.negOne (fun g => exp (b*SU2.normTrace g))
  have j := integral_su2Haar_mul_left SU2.negOne
    (fun g => SU2.normTrace g * exp (b*SU2.normTrace g))
  simp only [SU2.normTrace_negOne_mul,mul_neg,neg_mul,integral_neg] at h j
  unfold tilt J Z
  simp only [neg_mul]
  rw [h,← j,neg_div,neg_neg]


/-- Each row contains the two oriented staples in one transverse direction.
Restrict to the center of SU(2), so each staple has sign ±1. -/
abbrev Star := Fin 3 → Fin 2 → ℝ
def meanAt (b : ℝ) (s : Star) := tilt (b * ∑ i, ∑ j, s i j)
def Center (s : Star) := ∀ i j, s i j = 1 ∨ s i j = -1
def Pattern (i : Fin 3) (z : ℝ) : Star :=
  fun k j => if k = i then z else if j = 0 then 1 else -1

lemma pattern_eq (b z : ℝ) (i : Fin 3) : meanAt b (Pattern i z) = tilt (b*(z+z)) := by
  unfold meanAt
  rw [Finset.sum_eq_single i]
  · simp [Pattern,two_mul]
  · intro k _ h
    simp [Pattern,h,Fin.sum_univ_two]
  · simp

/-- Even bounds for the normalized trace alone preclude a strictly
contractive worst-case row for this conditional distribution. -/
theorem row_floor {b : ℝ} (hb : 1 ≤ b) (C : Star)
    (control : ∀ s r, Center s → Center r →
      |meanAt b s - meanAt b r| ≤ 2 * ∑ i, ∑ j, if s i j = r i j then 0 else C i j) :
    1 ≤ ∑ i, ∑ j, C i j := by
  have pair (i : Fin 3) : 1/3 ≤ ∑ j, C i j := by
    have cp : Center (Pattern i 1) := by intro k j; unfold Pattern; split_ifs <;> simp
    have cm : Center (Pattern i (-1)) := by intro k j; unfold Pattern; split_ifs <;> simp
    have h := control _ _ cp cm
    rw [pattern_eq,pattern_eq,show b*(-1 + -1) = -(b*(1+1)) by ring,tilt_neg,
      Finset.sum_eq_single i] at h
    · simp only [Pattern,ite_true,show (1:ℝ) ≠ -1 by norm_num,ite_false] at h
      apply (tilt_lower (show 2 ≤ b*(1+1) by linarith)).trans
      rw [sub_neg_eq_add,← two_mul] at h
      exact le_of_mul_le_mul_left ((le_abs_self _).trans h) (by norm_num : (0:ℝ) < 2)
    · intro k _ hk
      simp [Pattern,hk]
    · simp
  rw [Fin.sum_univ_three]
  linarith [pair 0,pair 1,pair 2]

end YMMassGap.Opposite.Local
