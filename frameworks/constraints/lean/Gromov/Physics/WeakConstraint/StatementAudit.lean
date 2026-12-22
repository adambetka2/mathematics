import Gromov.Physics.WeakConstraint

set_option autoImplicit false
noncomputable section

open Gromov.Physics.WeakConstraint
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Sobolev
open scoped NNReal ENNReal Topology
open Filter

example {t r s : ℝ} {x : X} {f : Y} :
    Solves t r s x f ↔
      ∃ (v : ℕ → Test × Test) (y : ℕ → L2B ℝ × L2B EuclVec),
        Tendsto (fun n => (embedH02 (v n).1, embedH01 (v n).2)) atTop (𝓝 (s • x)) ∧
        Tendsto y atTop (𝓝 (s • f)) ∧ ∀ᶠ n in atTop,
        (∀ z ∈ ball, IsMetricAt (flatMetric + field (v n).1) z) ∧
        Represents (y n) (einsteinMap (flatMetric + field (v n).1)
          (second t r + field (v n).2)) := Iff.rfl

example :
    ∃ η D K c : ℝ, ∃ g : Y, 0 < η ∧ 0 < D ∧ 0 < K ∧ 0 < c ∧ ‖g‖ = 1 ∧
    (∃ j : CcInfB EuclVec, g = (0, embedL2B j) ∧ tsupport j.1 ⊆ closedBallE (1/2)) ∧
    ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ η →
    (∀ f : Y, D*Real.sqrt r*‖f‖ ≤ (r^3*(|t|+r))^2 →
      ∃ x : H02 Sym2Tensor × H01 Sym2Tensor, Solves t r (Real.sqrt r) x f ∧
        r^3*(|t|+r)*‖x‖ ≤ K*‖f‖) ∧
    ∀ ε : ℝ, 0 < ε → D*Real.sqrt r*ε ≤ (r^3*(|t|+r))^2 →
      ∀ x, Solves t r (Real.sqrt r) x (ε • g) → c*ε ≤ r^3*(|t|+r)*‖x‖ := weak_sharp

example :
    ∃ B η : ℝ, 0 < B ∧ 0 < η ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ η →
    ∃ R : Y →L[ℝ] X, (∀ f, L t r (R f) = f) ∧ ∀ s : ℝ, 0 < s →
    ∀ f k, L t r k = 0 → 2*‖k+R f‖ ≤ r^3*(|t|+r)/(B*s) →
      ∃! x, ‖x‖ ≤ r^3*(|t|+r)/(B*s) ∧ Solves t r s x f ∧ x - R (L t r x) = k := fibres
