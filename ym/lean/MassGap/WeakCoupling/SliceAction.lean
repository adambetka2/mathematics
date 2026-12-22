module

public import MassGap.WeakCoupling.ActionAlgebra

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T]

def spaceAxes : Finset (Fin 4) := {0, 1, 2}

def spacePairs : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 2), (1, 2)}

def sliceEnergy (U : Config4 L T) : ℝ :=
  ∑ x : Site4 L T, (∑ p ∈ spacePairs, (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2)) +
    ∑ μ ∈ spaceAxes, 2 * (1 - SU2.normTrace (U (x, μ))) + 2 * (1 - SU2.normTrace (U (x, 3))))

def siteAction (x : Site4 L T) : SmoothAction L T :=
  ((SmoothAction.sum spacePairs fun p => plaquetteAction x p).add
    (SmoothAction.sum spaceAxes fun μ => (linkAction (x, μ)).scale 2)).add
      ((linkAction (x, 3)).scale 2)

variable (L T) in
def sliceAction : SmoothAction L T := SmoothAction.sum Finset.univ siteAction

lemma siteAction_S (x : Site4 L T) (U : Config4 L T) :
    (siteAction x).S U = ∑ p ∈ spacePairs, (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2)) +
      ∑ μ ∈ spaceAxes, 2 * (1 - SU2.normTrace (U (x, μ))) + 2 * (1 - SU2.normTrace (U (x, 3))) := by
  change ∑ p ∈ spacePairs, (plaquetteAction x p).S U + ∑ μ ∈ spaceAxes, 2 * (linkAction (x, μ)).S U +
    2 * (linkAction (x, 3)).S U = _
  simp only [plaquetteAction_S, linkAction_S]

theorem sliceAction_S : (sliceAction L T).S = sliceEnergy :=
  funext fun U => Finset.sum_congr rfl fun x _ => siteAction_S x U

lemma pair_axes {p : Fin 4 × Fin 4} (h : p ∈ spacePairs) : p.1 ∈ spaceAxes ∧ p.2 ∈ spaceAxes := by
  revert p; decide

lemma axis_ne {μ : Fin 4} (h : μ ∈ spaceAxes) : μ ≠ 3 := by
  revert μ; decide

lemma siteAction_free {x : Site4 L T} {e : Link4 L T} (h0 : x ≠ e.1)
    (h1 : ∀ μ ∈ spaceAxes, stepSite4 x μ ≠ e.1) : FreeOf e (siteAction x).S := by
  have own : ∀ μ, (x, μ) ≠ e := fun μ h => h0 (congrArg Prod.fst h)
  have next : ∀ μ ∈ spaceAxes, ∀ ν, (stepSite4 x μ, ν) ≠ e := fun μ hμ ν h =>
    h1 μ hμ (congrArg Prod.fst h)
  intro U g
  rw [siteAction_S, siteAction_S]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      have ax := pair_axes hp
      simp only [plaquetteHol4, Function.update_of_ne (own _),
        Function.update_of_ne (next _ ax.1 _), Function.update_of_ne (next _ ax.2 _)]
    · exact Finset.sum_congr rfl fun μ _ => by rw [Function.update_of_ne (own μ)]
  · rw [Function.update_of_ne (own 3)]

lemma time_free {x y : Site4 L T} {p : Fin 4 × Fin 4} (h : p ∈ spacePairs) :
    FreeOf (y, 3) (plaquetteAction x p).S := by
  have ax := pair_axes h
  refine plaquetteAction_free ?_
  simp only [links, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
  exact ⟨fun _ => (axis_ne ax.1).symm, fun _ => (axis_ne ax.2).symm, fun _ => (axis_ne ax.1).symm,
    fun _ => (axis_ne ax.2).symm⟩

lemma time_link_free {x y : Site4 L T} {μ : Fin 4} (h : μ ∈ spaceAxes) :
    FreeOf (y, 3) (linkAction (x, μ)).S :=
  linkAction_free fun e => axis_ne h (congrArg Prod.snd e).symm

lemma sliceAction_D1_time (y : Site4 L T) (a : Fin 3) (U : Config4 L T) :
    (sliceAction L T).D1 ((y, 3), a) U = 2 * (U (y, 3)).1 a.succ := by
  change ∑ x, (∑ p ∈ spacePairs, (plaquetteAction x p).D1 ((y, 3), a) U +
    ∑ μ ∈ spaceAxes, 2 * (linkAction (x, μ)).D1 ((y, 3), a) U +
      2 * (linkAction (x, 3)).D1 ((y, 3), a) U) = _
  have e : ∀ x, ∑ p ∈ spacePairs, (plaquetteAction x p).D1 ((y, 3), a) U +
      ∑ μ ∈ spaceAxes, 2 * (linkAction (x, μ)).D1 ((y, 3), a) U +
        2 * (linkAction (x, 3)).D1 ((y, 3), a) U = 2 * (linkAction (x, 3)).D1 ((y, 3), a) U := by
    intro x
    rw [Finset.sum_eq_zero fun p hp => congrFun (SmoothAction.free_D1 (time_free hp) a) U,
      Finset.sum_eq_zero fun μ hμ => by
        rw [congrFun (SmoothAction.free_D1 (time_link_free hμ) a) U, mul_zero]]
    ring
  simp_rw [e]
  rw [Finset.sum_eq_single y, linkAction_D1]
  · intro x _ ne
    rw [congrFun (SmoothAction.free_D1 (linkAction_free fun h => ne (congrArg Prod.fst h).symm) a) U,
      mul_zero]
  · exact fun h => absurd (Finset.mem_univ y) h

lemma sliceAction_D2_time (y : Site4 L T) (a : Fin 3) (U : Config4 L T) :
    (sliceAction L T).D2 ((y, 3), a) ((y, 3), a) U = 2 * SU2.normTrace (U (y, 3)) := by
  change ∑ x, (∑ p ∈ spacePairs, (plaquetteAction x p).D2 ((y, 3), a) ((y, 3), a) U +
    ∑ μ ∈ spaceAxes, 2 * (linkAction (x, μ)).D2 ((y, 3), a) ((y, 3), a) U +
      2 * (linkAction (x, 3)).D2 ((y, 3), a) ((y, 3), a) U) = _
  have e : ∀ x, ∑ p ∈ spacePairs, (plaquetteAction x p).D2 ((y, 3), a) ((y, 3), a) U +
      ∑ μ ∈ spaceAxes, 2 * (linkAction (x, μ)).D2 ((y, 3), a) ((y, 3), a) U +
        2 * (linkAction (x, 3)).D2 ((y, 3), a) ((y, 3), a) U =
      2 * (linkAction (x, 3)).D2 ((y, 3), a) ((y, 3), a) U := by
    intro x
    rw [Finset.sum_eq_zero fun p hp => SmoothAction.free_D2_right (time_free hp) _ a U,
      Finset.sum_eq_zero fun μ hμ => by
        rw [SmoothAction.free_D2_right (time_link_free hμ) _ a U, mul_zero]]
    ring
  simp_rw [e]
  rw [Finset.sum_eq_single y, linkAction_D2_self]
  · intro x _ ne
    rw [SmoothAction.free_D2_right (linkAction_free fun h => ne (congrArg Prod.fst h).symm) _ a U,
      mul_zero]
  · exact fun h => absurd (Finset.mem_univ y) h

theorem sliceAction_stiffness (U : Config4 L T) (v : Direction L T → ℝ) :
    (sliceAction L T).stiffness U v = ∑ x, (∑ p ∈ spacePairs, (plaquetteAction x p).stiffness U v +
      ∑ μ ∈ spaceAxes, 2 * (linkAction (x, μ)).stiffness U v +
        2 * (linkAction (x, 3)).stiffness U v) := by
  unfold sliceAction siteAction
  simp only [SmoothAction.stiffness_sum, SmoothAction.stiffness_add, SmoothAction.stiffness_scale]

end YMMassGap.WeakCoupling
