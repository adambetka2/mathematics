module

public import MassGap.StripResponse.Guard
public import MassGap.Final.Boxes

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology
open YMMassGap.ContinuumTarget

namespace YMMassGap.StripResponse

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group
  Final.borelGauge Final.borelSpace

def Reached (g : Gauge) (A : Torus.Action g.G) : Prop :=
  ∃ C : Torus.Calibration A (Torus.haar g.G),
    Tendsto C.b atTop atTop ∧
    (∀ c, 0 ≤ c → ∃ k, Torus.reading A (Torus.haar g.G) k c ≤ 3/2000) ∧
    ∀ {R : Reference g} (Q : Theory R) {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ → ℕ)
      (hn : ∀ k, 3*Torus.rung k ≤ n k) {s τ : ℝ},
      Torus.Match Q.sector (Final.tests Q) (C.cutoff hℓ n hn) s τ →
      ∃ m : ℝ, Final.AtMass Q m ∧ Real.log (125/98) / τ ≤ m

variable (g : Gauge) {A : Torus.Action g.G}

end YMMassGap.StripResponse
