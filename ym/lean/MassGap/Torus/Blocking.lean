module

public import MassGap.Torus.Zeros
public import MassGap.Torus.Limit

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Torus

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

structure Blocked (ν : Measure G) (r a C ℓ : ℝ) (t₀ : ℕ) where
  A : ℕ → Action G
  m : ℕ → ℕ
  hm : ∀ i, 0 < m i
  mesh : ℕ → ℝ
  pos : ∀ i, 0 < mesh i
  size : ∀ i, mesh i * m i = ℓ
  path : ℕ → Path r a C t₀
  e : ℕ → ℝ
  block : ∀ i x y z t, (path i).Z 1 x y z t =
    table (A i) ν (m i*x) (m i*y) (m i*z) (m i*t) + e i * ((x:ℝ)*y*z*t)

theorem blocked_passes (ν : Measure G) {r a C ℓ : ℝ} {t₀ : ℕ} (hr : 0 < r) (ha : 0 < a)
    (ha' : a ≤ 1) (hC : 0 < C) (ht : 3 ≤ t₀) :
    ∃ t : ℕ, 3 ≤ t ∧ ∀ (D : Blocked ν r a C ℓ t₀) (i : ℕ),
      Test (table (D.A i) ν) (D.m i*t) := by
  obtain ⟨t,h3,h⟩ := path_passes hr ha ha' hC ht
  refine ⟨t,h3,fun D i => ?_⟩
  have g := h (D.path i)
  unfold Test at g ⊢
  rw [D.block, D.block] at g
  rw [show 3*(D.m i*t) = D.m i*(3*t) by ring, show 2*(D.m i*t) = D.m i*(2*t) by ring]
  push_cast at g
  linarith only [g]

namespace Blocked
variable {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
  {r a C ℓ : ℝ} {t₀ : ℕ} (D : Blocked ν r a C ℓ t₀)

def cutoff {t : ℕ} (ht : 3 ≤ t) (test : ∀ i, Test (table (D.A i) ν) (D.m i*t)) (n : ℕ → ℕ)
    (hn : ∀ i, 3*(D.m i*t) ≤ n i) (i : ℕ) : Cutoff ν where
  A := D.A i
  t := D.m i*t
  n := n i
  a := D.mesh i
  ha := D.pos i
  ht := ht.trans (Nat.le_mul_of_pos_left _ (D.hm i))
  hn := hn i
  test := test i

theorem duration {t : ℕ} (ht : 3 ≤ t) (test : ∀ i, Test (table (D.A i) ν) (D.m i*t))
    (n : ℕ → ℕ) (hn : ∀ i, 3*(D.m i*t) ≤ n i) (i : ℕ) :
    (D.cutoff ht test n hn i).a * (2*(D.cutoff ht test n hn i).t) = 2*ℓ*t := by
  change D.mesh i * (2*((D.m i*t : ℕ):ℝ)) = _
  have s := D.size i
  push_cast
  linear_combination 2*(t:ℝ)*s

end Blocked
end YMMassGap.Torus
