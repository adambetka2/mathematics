module

public import Gromov.Physics.Observation.Pairs

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Observation
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology
open Filter
open Freedom WeakConstraint CostLaw
open scoped NNReal
open Prescribe

variable {U : Submodule ℝ Out} {t r s c K ε ρ : ℝ} {σ : Y × U → X}
  {f : Y} {w u v : U} {m : ℕ}

def Guarantees (s ρ : ℝ) (σ : Y × U → X) (f : Y) (w : U)
    (F : Type) [NormedAddCommGroup F] (M : ℝ) : Prop :=
  ∃ (g : Data → F) (decode : F → U), Continuous g ∧
    ∀ u : U, ‖u‖ ≤ ρ → ‖(w+u) - decode (g (member s σ f w u))‖ ≤ M

namespace Slice
variable (h : Slice t r s c K ε ρ σ f w)
include h

theorem minimax (hi : ¬FiniteDimensional ℝ U)
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (M : ℝ) :
    Guarantees s ρ σ f w F M ↔ ρ ≤ M := by
  constructor
  · rintro ⟨g,b,hg,hb⟩
    obtain ⟨u,hu,he,_⟩ := h.measure hi g hg
    have hu' := hb u hu.le
    have hv := hb (-u) (by rw [norm_neg,hu])
    rw [← he] at hv
    have hh := norm_sub_le_norm_sub_add_norm_sub (w+u) (b (g (member s σ f w u))) (w+ -u)
    rw [add_sub_add_left_eq_sub,opposite,hu,norm_sub_rev (b _)] at hh
    linarith
  · intro hm
    exact ⟨fun _ => 0,fun _ => w,continuous_const,fun u hu => by simpa using hu.trans hm⟩

theorem full_upper (u : U) (hu : ‖u‖ ≤ ρ) :
    ‖(member s σ f w u).2 - (member s σ f w 0).2‖ ≤ (1+ε)*ρ := by
  have hh := h.curvature_upper hu (v := 0) (by rw [norm_zero]; exact h.positive.le)
  rw [sub_zero] at hh
  have hp := h.small
  exact hh.trans (mul_le_mul_of_nonneg_left hu (by positivity))

end Slice

end Gromov.Physics.Observation
