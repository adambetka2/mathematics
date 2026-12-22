module

public import Gromov.Physics.Observation.Minimax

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

theorem choices :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∃ (c η : ℝ) (U : Submodule ℝ Out),
      0 < c ∧ 0 < η ∧ IsClosed (U : Set Out) ∧ ¬FiniteDimensional ℝ U ∧
      ∀ t r s : ℝ, |t| ≤ 1 → 0 < r → r ≤ η → 0 < s →
        ∃ σ : Y × U → X, ∀ (f : Y) (w : U) (ρ : ℝ), 0 < ρ →
          s*(‖f‖+‖Q t r f‖+‖w‖+ρ) ≤ c*(r^3*(|t|+r)) → Slice t r s c K ε ρ σ f w := by
  obtain ⟨K,hK,H⟩ := prescribe
  refine ⟨K,hK,fun ε he => ?_⟩
  obtain ⟨c,η,hc,hη,_,h⟩ := H ε he
  obtain ⟨U,_,hu⟩ := h ℝ 0
  refine ⟨c,η,U,hc,hη,hu.closed,hu.infinite,fun t r s ht hr hr' hs => ?_⟩
  obtain ⟨σ,hσ⟩ := hu.choose t r s ht hr hr' hs
  exact ⟨σ,fun _ _ _ hp hfit => ⟨hσ,hK,he,hs,hp,hfit⟩⟩

theorem Slice.small_state (h : Slice t r s c K ε ρ σ f 0) (hc : 0 < c) (hr : 0 < r)
    (hu : ‖u‖ = ρ) :
    Solves t r s (member s σ f 0 u).1 f ∧
    Known (s • (member s σ f 0 u).1) (actual (s • (member s σ f 0 u).1)) ∧
    ‖(member s σ f 0 u).1‖ ≤ K*(profile t r f + ρ) := by
  have he := h.realizes hu.le
  refine ⟨he.1,he.2.1,?_⟩
  have hh := h.chart.size hc hr (h.admissible hu.le)
  simpa only [price,zero_add,hu,member] using hh

theorem indistinguishable :
    ∃ K c η : ℝ, 1 ≤ K ∧ 0 < c ∧ 0 < η ∧
    ∀ t r s : ℝ, |t| ≤ 1 → 0 < r → r ≤ η → 0 < s →
    ∀ (f : Y) (ρ : ℝ), 0 < ρ → s*(‖f‖+‖Q t r f‖+ρ) ≤ c*(r^3*(|t|+r)) →
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (g : Data → F), Continuous g →
      ∃ x y : X, Solves t r s x f ∧ Solves t r s y f ∧
        Known (s • x) (actual (s • x)) ∧ Known (s • y) (actual (s • y)) ∧
        ‖x‖ ≤ K*(profile t r f + ρ) ∧ ‖y‖ ≤ K*(profile t r f + ρ) ∧
        g (x,curvature s x) = g (y,curvature s y) ∧
        2*ρ ≤ K*‖x-y‖ ∧ 2*ρ ≤ ‖curvature s x - curvature s y‖ := by
  obtain ⟨K,hK,H⟩ := choices
  obtain ⟨c,η,U,hc,hη,_,hi,h⟩ := H 1 one_pos
  refine ⟨K,c,η,hK,hc,hη,fun t r s ht hr hr' hs f ρ hp hfit F _ _ _ g hg => ?_⟩
  obtain ⟨σ,hσ⟩ := h t r s ht hr hr' hs
  have hu := hσ f 0 ρ hp (by simpa using hfit)
  obtain ⟨z,hz,_⟩ := hu.collisions hi g (hg.comp_continuousOn
    (hu.continuous.mono (fun _ hx => le_of_eq hx)))
  obtain ⟨hn,he,_,_,hd,hl⟩ := hz 0
  obtain ⟨hx,hx',hb⟩ := hu.small_state hc hr hn
  obtain ⟨hy,hy',hb'⟩ := hu.small_state hc hr ((norm_neg _).trans hn)
  exact ⟨_,_,hx,hy,hx',hy',hb,hb',he,hd,hl⟩

end Gromov.Physics.Observation
