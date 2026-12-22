import Gromov.Physics.Sobolev
set_option autoImplicit false
noncomputable section

open Gromov.Physics.Sobolev
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation
open scoped NNReal ENNReal Topology
open Gromov.Nash Einstein.Augmented

example :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ t r : ℝ, |t| ≤ 1 → |r| ≤ 1/2 →
      ∀ v w : Tests, ‖Dilation.insert v‖ ≤ ε → ‖Dilation.insert w‖ ≤ ε →
        (∀ x ∈ ball, IsMetricAt (flatMetric + field v.1) x) ∧
        Represents (L t r (Dilation.insert v) + Sobolev.error t r v)
          (einsteinMap (flatMetric + field v.1) (second t r + field v.2)) ∧
        ‖Sobolev.error t r v - Sobolev.error t r w‖ ≤ A *
          max ‖Dilation.insert v‖ ‖Dilation.insert w‖ * ‖Dilation.insert v - Dilation.insert w‖ := by
  obtain ⟨ε,A,hε,hA,h⟩ := Sobolev.difference
  refine ⟨ε,A,hε,hA,fun t r ht hr v w hv hw => ?_⟩
  obtain ⟨ha,hb⟩ := h t r ht hr
  exact ⟨fun _ hx => Sobolev.metric hr (ha v hv) hx,Sobolev.classical hr (ha v hv),
    hb v w hv hw⟩
