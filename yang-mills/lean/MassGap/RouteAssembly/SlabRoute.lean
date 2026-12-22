module

public import MassGap.RouteAssembly.Contracts
public import MassGap.RouteAssembly.WilsonSlab

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology
open Gromov.Quantum.ThermalScale YMMassGap.ContinuumTarget YMMassGap.RigidityStep YMMassGap.Torus

namespace YMMassGap.MasterAssembly

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group

local instance borelGaugeSlab (g : Gauge) : MeasurableSpace g.G := borel g.G
local instance borelSpaceSlab (g : Gauge) : BorelSpace g.G := ⟨rfl⟩

structure BirkhoffCutoff (g : Gauge) where
  A : Torus.Action g.G
  t : ℕ
  n : ℕ
  a : ℝ
  ha : 0 < a
  ht : 3 ≤ t
  hn : 3 * t ≤ n
  D : ℝ
  hD : HasProjDiam
    (Torus.slab A (Torus.haar g.G) (shift₃ (2 * (3 * t)) (2 * (3 * t)) (2 * (3 * t))) t) D
  hD_le : D ≤ 1 / 1000

def BirkhoffCutoff.toCutoff {g : Gauge} (B : BirkhoffCutoff g) : Torus.Cutoff (Torus.haar g.G) where
  A := B.A
  t := B.t
  n := B.n
  a := B.a
  ha := B.ha
  ht := B.ht
  hn := B.hn
  test := torus_test_of_slab_projDiam B.A (by have := B.ht; omega : 1 ≤ B.t) B.hD B.hD_le

theorem BirkhoffCutoff.one_box_gap {g : Gauge} (B : BirkhoffCutoff g) {m : ℕ} (hm : 3 * B.t ≤ m) :
    ∃ w L, Level (links (Torus.haar g.G) (Cube (2 * m) (2 * m) (2 * m) × Fin 3))
        (slab B.A (Torus.haar g.G) (shift₃ (2 * m) (2 * m) (2 * m)) (2 * B.t)) w L ∧
      ∀ u, Continuous u → dot (links (Torus.haar g.G) _) w u = 0 →
        Growth (signal (links (Torus.haar g.G) _)
          (slab B.A (Torus.haar g.G) (shift₃ (2 * m) (2 * m) (2 * m)) (2 * B.t)) L u) gain :=
  Torus.one_box B.A B.ht hm B.toCutoff.test

structure SubslabOverlap (g : Gauge) where
  A : Torus.Action g.G
  t₀ : ℕ
  k : ℕ
  n : ℕ
  a : ℝ
  ha : 0 < a
  ht₀ : 1 ≤ t₀
  hk : 3 ≤ k
  hn : 3 * (k * t₀) ≤ n
  D₀ : ℝ
  hD₀ : HasProjDiam
    (Torus.slab A (Torus.haar g.G)
      (shift₃ (2 * (3 * (k * t₀))) (2 * (3 * (k * t₀))) (2 * (3 * (k * t₀)))) t₀) D₀
  hsmall : D₀ * (Real.tanh (D₀ / 4)) ^ (k - 1) ≤ 1 / 1000

def SubslabOverlap.toBirkhoffCutoff {g : Gauge} (S : SubslabOverlap g) : BirkhoffCutoff g where
  A := S.A
  t := S.k * S.t₀
  n := S.n
  a := S.a
  ha := S.ha
  ht := by nlinarith [S.ht₀, S.hk]
  hn := S.hn
  D := S.D₀ * (Real.tanh (S.D₀ / 4)) ^ (S.k - 1)
  hD := by
    unfold Torus.slab
    exact birkhoff_subslab_contraction S.ht₀ (by have := S.hk; omega : 1 ≤ S.k)
      (kern_cont S.A _) (kern_pos S.A _) S.hD₀
  hD_le := S.hsmall

def SubslabOverlap.toCutoff {g : Gauge} (S : SubslabOverlap g) : Torus.Cutoff (Torus.haar g.G) :=
  S.toBirkhoffCutoff.toCutoff

structure BirkhoffCubes (g : Gauge) (α β : ℝ) where
  A : ℕ → Torus.Action g.G
  p : ℕ → Torus.Plan
  B : ∀ i, Torus.Insertion g.G (p i).N
  D : ℕ → ℝ
  hD : ∀ i, HasProjDiam
    (Torus.slab (A i) (Torus.haar g.G)
      (shift₃ (2 * (3 * (p i).t)) (2 * (3 * (p i).t)) (2 * (3 * (p i).t))) (p i).t) (D i)
  hD_le : ∀ i, D i ≤ 1 / 1000
  large : Tendsto (fun i => ((p i).N : ℝ) / (6 * ((p i).t : ℝ))) atTop atTop
  bound : ℝ
  fourfold : ∀ i k, k ≤ 2 →
    (B i).fourfold (Torus.haar g.G) (A i) ((p i).s + k * (p i).step) ((p i).a k) ≤ bound
  first : Tendsto (fun i => (B i).reading (Torus.haar g.G) (A i) (p i).s (p i).E -
    (B i).reading (Torus.haar g.G) (A i) ((p i).s + (p i).step) ((p i).E - (p i).step)) atTop (𝓝 α)
  second : Tendsto (fun i => (B i).reading (Torus.haar g.G) (A i) ((p i).s + (p i).step) ((p i).E - (p i).step) -
    (B i).reading (Torus.haar g.G) (A i) ((p i).s + 2 * (p i).step) ((p i).E - 2 * (p i).step)) atTop (𝓝 β)

def BirkhoffCubes.toCubes {g : Gauge} {α β : ℝ} (C : BirkhoffCubes g α β) :
    Torus.Cubes (Torus.haar g.G) α β where
  A := C.A
  p := C.p
  B := C.B
  test := fun i => torus_test_of_slab_projDiam (C.A i) (by have := (C.p i).ht; omega) (C.hD i) (C.hD_le i)
  large := C.large
  bound := C.bound
  fourfold := C.fourfold
  first := C.first
  second := C.second

end YMMassGap.MasterAssembly
