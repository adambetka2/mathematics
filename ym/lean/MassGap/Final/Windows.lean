module

public import MassGap.Thermal.Periods
public import MassGap.SelfRotor.Cumulant

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology
open YMMassGap.ContinuumTarget
open YMMassGap.SelfRotor

namespace YMMassGap.Periods

theorem of_windows {P : ℕ → Sample} (hs : Tendsto (fun n => (P n).size) atTop atTop)
    {a b c : ℝ}
    (h₀ : Matches (fun n => (P n).observed 0) a)
    (h₁ : Matches (fun n => (P n).observed 1) b)
    (h₂ : Matches (fun n => (P n).observed 2) c) :
    Linked (a-b) (b-c) :=
  of_observed hs (cumulant_limit h₀) (cumulant_limit h₁) (cumulant_limit h₂)

end YMMassGap.Periods
