module

public import Gromov.Physics.Freedom

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Prescribe
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology
open Filter
open Freedom WeakConstraint CostLaw
open scoped NNReal

variable {U : Submodule ℝ Out} {P : Out →L[ℝ] U} {t r s C D K ε δ A b : ℝ}
  {S : Y × U →L[ℝ] X} {x y : X}

def secondOrder (s : ℝ) (x : X) := s⁻¹ • rest (s • x)
def curvature (s : ℝ) (x : X) := s⁻¹ • actual (s • x)

def defect (t r s : ℝ) (P : Out →L[ℝ] U) (x : X) : Y × U :=
  (nonlinear t r s x,P (secondOrder s x))

def Realizes (t r s : ℝ) (x : X) (p : Y × U) : Prop :=
  Solves t r s x p.1 ∧ Known (s • x) (actual (s • x)) ∧
    ∀ z ∈ U, ⟪curvature s x - p.2.val,z⟫ = 0

theorem split_curvature (hs : 0 < s) (x : X) :
    curvature s x = tensor x + secondOrder s x := by
  rw [curvature,actual,map_smul,smul_add,inv_smul_smul₀ hs.ne']
  rfl

theorem scale_bound {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N : X → W} (hs : 0 < s)
    (hh : ‖N (s • x) - N (s • y)‖ ≤ A*max ‖s • x‖ ‖s • y‖ * ‖s • x - s • y‖) :
    ‖s⁻¹ • N (s • x) - s⁻¹ • N (s • y)‖ ≤ A*s*max ‖x‖ ‖y‖ * ‖x-y‖ := by
  rw [← smul_sub,norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hs,
    ← mul_max_of_nonneg _ _ hs.le] at hh
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
  exact (mul_le_mul_of_nonneg_left hh (inv_pos.mpr hs).le).trans (le_of_eq (by field_simp))

structure Safe (t r s δ A : ℝ) : Prop where
  pos : 0 < δ
  coeff : 0 < A
  scale : 0 < s
  zero : nonlinear t r s 0 = 0 ∧ secondOrder s 0 = 0
  known : ∀ x : X, s*‖x‖ < δ → Known (s • x) (actual (s • x))
  iff : ∀ x : X, s*‖x‖ < δ → ∀ f : Y, Solves t r s x f ↔ scaled t r s x = f
  bounds : ∀ x y : X, s*‖x‖ < δ → s*‖y‖ < δ →
    ‖nonlinear t r s x - nonlinear t r s y‖ ≤ A*s*max ‖x‖ ‖y‖ * ‖x-y‖ ∧
    ‖secondOrder s x - secondOrder s y‖ ≤ A*s*max ‖x‖ ‖y‖ * ‖x-y‖

theorem safe :
    ∃ δ A : ℝ, 0 < δ ∧ 0 < A ∧ ∀ t r s : ℝ, |t| ≤ 1 → 0 < r → r ≤ 1/2 → 0 < s →
      Safe t r s δ A := by
  obtain ⟨a,C,ha,hC,H⟩ := WeakConstraint.uniform
  obtain ⟨b,D,h⟩ := Curvature.valid
  have hb := h.pos
  have hD := h.coeff
  have h₀ : rest 0 = 0 := by simpa [actual] using h.zero
  refine ⟨min a b,max C D,by positivity,by positivity,fun t r s ht hr hr' hs => ?_⟩
  have g := H t r ht (by rwa [abs_of_pos hr])
  have he (x : X) (hx : s*‖x‖ < min a b) : ‖s • x‖ < a ∧ ‖s • x‖ < b := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact lt_min_iff.mp hx
  refine ⟨by positivity,by positivity,hs,by simp [nonlinear,g.zero,secondOrder,h₀],
    fun x hx => h.known (he x hx).2,fun x hx f => g.iff hs (he x hx).1,fun x y hx hy => ?_⟩
  have h₁ := scale_bound (N := remainder t r) hs (g.diff (he x hx).1 (he y hy).1)
  have h₂ := scale_bound (N := rest) hs (h.bound (he x hx).2 (he y hy).2)
  exact ⟨h₁.trans (by gcongr; exact le_max_left _ _),h₂.trans (by gcongr; exact le_max_right _ _)⟩

end Gromov.Physics.Prescribe
