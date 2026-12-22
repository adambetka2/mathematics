module

public import MassGap.RigidityStep.Wilson
public import MassGap.RigidityStep.WilsonData
public import MassGap.ContinuumTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Topology Filter
open Gromov.Quantum.ThermalScale

namespace YMMassGap.RigidityStep
open ContinuumTarget

structure Cutoff where
  r : ℕ
  n : ℕ
  [nz : NeZero n]
  b : ℝ
  a : ℝ
  ha : 0 < a
  hb : 0 < b
  hr : 2 ≤ r
  hn : 3*(r+1) ≤ n
  table : Table
  data : WilsonData b table
  test : defect r b ≤ 1/1000

attribute [instance] Cutoff.nz

namespace Cutoff
variable (R : Cutoff)
def vac := Classical.choose (R.data.all_volumes R.hr R.hn R.test)
def rate := Classical.choose (Classical.choose_spec (R.data.all_volumes R.hr R.hn R.test))
abbrev State := Space (2*R.n) → ℝ
def measures (u : R.State) := Continuous u ∧ dot (outside (2*R.n)) R.vac u = 0
def response (u : R.State) := signal (outside (2*R.n)) (wilson (2*R.n) R.r R.b) R.rate u

theorem growth (u : R.State) (hu : R.measures u) : Growth (R.response u) gain :=
  (Classical.choose_spec (Classical.choose_spec
    (R.data.all_volumes R.hr R.hn R.test))).2 u hu.1 hu.2

def ofDefect (r n : ℕ) [NeZero n] (b a : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : 2 ≤ r) (hn : 3 * (r + 1) ≤ n) (test : defect r b ≤ 1 / 1000) : Cutoff where
  r := r
  n := n
  b := b
  a := a
  ha := ha
  hb := hb
  hr := hr
  hn := hn
  table := wilsonTable b
  data := wilsonData b
  test := test
end Cutoff

variable {g : ContinuumTarget.Gauge} {R : Reference g} (Q : Theory R)
    (C : ℕ → Cutoff) (τ : ℝ)

end YMMassGap.RigidityStep
