module

public import Gromov.Physics.Observation.Orthogonal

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
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

namespace Slice
variable (h : Slice t r s c K ε ρ σ f w)
include h

theorem collisions (hi : ¬FiniteDimensional ℝ U) (g : Data → F)
    (hg : ContinuousOn (g ∘ member s σ f w) {u : U | ‖u‖ = ρ}) :
    ∃ z : ℕ → U, (∀ n, ‖z n‖ = ρ ∧
      g (member s σ f w (z n)) = g (member s σ f w (-z n)) ∧
      Realizes t r s (member s σ f w (z n)).1 (f,w+z n) ∧
      Realizes t r s (member s σ f w (-z n)).1 (f,w+ -z n) ∧
      2*ρ ≤ K*‖(member s σ f w (z n)).1 - (member s σ f w (-z n)).1‖ ∧
      2*ρ ≤ ‖(member s σ f w (z n)).2 - (member s σ f w (-z n)).2‖) ∧
      ∀ n k, k < n → ⟪z n,z k⟫ = 0 := by
  obtain ⟨z,hz,ho⟩ := orthogonal h.positive hi hg
  refine ⟨z,fun n => ?_,ho⟩
  obtain ⟨hn,he⟩ := hz n
  have hn' : ‖-z n‖ ≤ ρ := by rw [norm_neg,hn]
  have ha := (h.data hn.le hn').1
  have hb := (h.curvature_diff hn.le hn').1
  rw [opposite,hn] at ha hb
  exact ⟨hn,he,h.realizes hn.le,h.realizes hn',ha,hb⟩

theorem measure (hi : ¬FiniteDimensional ℝ U) (g : Data → F) (hg : Continuous g) :
    ∃ u : U, ‖u‖ = ρ ∧ g (member s σ f w u) = g (member s σ f w (-u)) ∧
      2*ρ ≤ ‖(member s σ f w u).2 - (member s σ f w (-u)).2‖ := by
  obtain ⟨z,hz,_⟩ := h.collisions hi g (hg.comp_continuousOn
    (h.continuous.mono (fun _ hx => le_of_eq hx)))
  exact ⟨z 0,(hz 0).1,(hz 0).2.1,(hz 0).2.2.2.2.2⟩

theorem full_error (hi : ¬FiniteDimensional ℝ U) (g : Data → F) (hg : Continuous g)
    (decode : F → Out) :
    ∃ u : U, ‖u‖ = ρ ∧ ρ ≤ ‖(member s σ f w u).2 - decode (g (member s σ f w u))‖ := by
  obtain ⟨u,hu,he,hd⟩ := h.measure hi g hg
  let a := member s σ f w u
  let b := member s σ f w (-u)
  have hh := hd.trans (norm_sub_le_norm_sub_add_norm_sub _ (decode (g a)) _)
  rw [norm_sub_rev (decode (g a))] at hh
  by_cases hn : ρ ≤ ‖a.2 - decode (g a)‖
  · exact ⟨u,hu,hn⟩
  refine ⟨-u,by rw [norm_neg,hu],?_⟩
  change ρ ≤ ‖b.2 - decode (g b)‖
  have eq : g a = g b := he
  rw [← eq]
  change 2*ρ ≤ ‖a.2 - decode (g a)‖ + ‖b.2 - decode (g a)‖ at hh
  linarith

end Slice

end Gromov.Physics.Observation
