module

public import Gromov.Physics.Freedom.Kernel

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Freedom
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology
open Filter
open Modes Obstruction
open scoped NNReal

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : Out →L[ℝ] F} {U : Submodule ℝ Out} {B : U →L[ℝ] X}
  {t r C D M : ℝ} {R : Y →L[ℝ] X}

structure Window (A : Out →L[ℝ] F) (U : Submodule ℝ Out) (P : Out →L[ℝ] U) : Prop
    extends Projection U P where
  closed : IsClosed (U : Set Out)
  infinite : ¬FiniteDimensional ℝ U
  silent : ∀ u : U, A u.val = 0

theorem tolerance (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ‖tensor‖*b ≤ 1/2 ∧ 4*‖tensor‖*b ≤ ε := by
  let u := min 1 ε
  have hu : 0 < u := by unfold u; positivity
  have hn := norm_nonneg tensor
  let b := u/(4*(‖tensor‖+1))
  have hb : 0 < b := by unfold b; positivity
  have he : 4*(‖tensor‖+1)*b = u := by
    unfold b
    rw [mul_div_cancel₀ _ (by positivity)]
  have he' : ‖tensor‖*b ≤ u/4 := by linarith
  have ha : u ≤ 1 := min_le_left _ _
  exact ⟨b,hb,by nlinarith,by linarith,by linarith [show u ≤ ε from min_le_right _ _]⟩

theorem fixed_space :
    ∃ C D : ℝ, 1 ≤ C ∧ 0 < D ∧ ∀ ε : ℝ, 0 < ε →
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
      [FiniteDimensional ℝ F] (A : Out →L[ℝ] F), ∃ (U : Submodule ℝ Out) (P : Out →L[ℝ] U),
      Window A U P ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ η →
        ∃ (R : Y →L[ℝ] X) (J : U →L[ℝ] X),
          Projected.Transfer.Solves (L t r) (CostLaw.Q t r) R C ∧ Lift t r D ε P J := by
  obtain ⟨D,C,a,hD,hC,_,ha,h⟩ := small
  refine ⟨C,2*(D+1),hC,by positivity,fun ε hε => ?_⟩
  obtain ⟨b,hb,hb',hs,htol⟩ := tolerance _ hε
  obtain ⟨η,hη,hη',h'⟩ := h b hb
  refine ⟨η,hη,hη'.trans ha,fun F _ _ _ A => ?_⟩
  obtain ⟨U,B,g,H⟩ := h' F A
  obtain ⟨P,hP⟩ := projection g.closed
  refine ⟨U,P,⟨hP,g.closed,g.infinite,g.silent⟩,fun t r ht hr hr' => ?_⟩
  obtain ⟨R,hR,he⟩ := H t r ht hr hr'
  obtain ⟨J,hJ⟩ := correct g hD hP hR.right hb hb' hs he
  exact ⟨R,J,hR,hJ.kernel,hJ.exact,hJ.bound,fun u =>
    (hJ.approx u).trans (mul_le_mul_of_nonneg_right htol (norm_nonneg _))⟩

end Gromov.Physics.Freedom
