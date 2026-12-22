module

public import Gromov.Physics.WeakConstraint.Equation

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.WeakConstraint
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Sobolev
open scoped NNReal ENNReal Topology

def nonlinear (t r s : ℝ) (x : X) := s⁻¹ • remainder t r (s • x)
def scaled (t r s : ℝ) (x : X) := s⁻¹ • constraint t r (s • x)
def factor (δ : ℝ) := 1 + 2/δ

variable {t r δ A s : ℝ}

theorem split (t r : ℝ) (hs : 0 < s) (x : X) :
    scaled t r s x = L t r x + nonlinear t r s x := by
  rw [scaled,constraint,map_smul,smul_add,inv_smul_smul₀ hs.ne']
  rfl

theorem factor_ge (hδ : 0 < δ) : 1 ≤ factor δ := le_add_of_nonneg_right (by positivity)

theorem inside (hδ : 0 < δ) (hs : 0 < s) {x : X} (hx : factor δ * s * ‖x‖ ≤ 1) :
    ‖s • x‖ < δ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  have hh : (2/δ) * (s*‖x‖) ≤ 1 := by
    refine le_trans ?_ hx
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ hδ] at hh
  linarith

namespace Regular

variable (h : Regular t r δ A)
include h

theorem strict : HasStrictFDerivAt (constraint t r) (L t r) 0 := by
  rw [hasStrictFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let d := min δ (ε/A)
  have hp := h.pos
  have ha := h.coeff
  have hd : (0 : ℝ) < d := by unfold d; positivity
  have hm : ∀ᶠ p : X × X in 𝓝 (0,0), max ‖p.1‖ ‖p.2‖ < d :=
    ((continuous_fst.norm.max continuous_snd.norm).continuousAt.eventually
      (gt_mem_nhds (by simpa using hd)))
  filter_upwards [hm] with p hp'
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hp'
  have he := h.diff (max_lt_iff.mp hl).1 (max_lt_iff.mp hl).2
  have hu : A * max ‖p.1‖ ‖p.2‖ ≤ ε := (lt_div_iff₀' ha).mp hr |>.le
  have hh : constraint t r p.1 - constraint t r p.2 - L t r (p.1 - p.2) =
      remainder t r p.1 - remainder t r p.2 := by rw [constraint,constraint,map_sub]; abel
  rw [hh]
  exact he.trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))

theorem quadratic (hs : 0 < s) :
    Projected.Quadratic (nonlinear t r s) A (factor δ * s) := by
  refine ⟨by simp [nonlinear,h.zero],fun x y hx hy => ?_⟩
  have hd := h.diff (inside h.pos hs hx) (inside h.pos hs hy)
  rw [← smul_sub,norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hs] at hd
  have h1 := add_nonneg (norm_nonneg x) (norm_nonneg y)
  have hl := h.coeff
  unfold nonlinear
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
  calc
    _ ≤ s⁻¹ * (A * (s*(‖x‖+‖y‖)) * (s*‖x-y‖)) := by
      refine mul_le_mul_of_nonneg_left (hd.trans ?_) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hl.le
      exact max_le (by gcongr; exact le_add_of_nonneg_right (norm_nonneg _))
        (by gcongr; exact le_add_of_nonneg_left (norm_nonneg _))
    _ = A * s * (‖x‖+‖y‖) * ‖x-y‖ := by field_simp
    _ ≤ _ := by gcongr; exact le_mul_of_one_le_left hs.le (factor_ge h.pos)

end Regular

end Gromov.Physics.WeakConstraint
