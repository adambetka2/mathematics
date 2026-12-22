module

public import MassGap.Torus.Couplings
public import MassGap.Thermal.Slab
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Geometry.Manifold.Algebra.LieGroup

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Torus

section Haar
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

def whole : TopologicalSpace.PositiveCompacts G :=
  ⟨⟨univ,isCompact_univ⟩,by simp⟩

def haar : Measure G := Measure.haarMeasure (whole G)

instance haar_prob : IsProbabilityMeasure (haar G) := ⟨Measure.haarMeasure_self⟩
instance haar_haar : Measure.IsHaarMeasure (haar G) := Measure.isHaarMeasure_haarMeasure _
instance haar_left : Measure.IsMulLeftInvariant (haar G) := Measure.isMulLeftInvariant_haarMeasure _

omit [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] [Group G] [TopologicalSpace G] in
theorem map_prob {μ : Measure G} [IsProbabilityMeasure μ] {f : G → G} (m : Measurable f) :
    IsProbabilityMeasure (Measure.map f μ) :=
  ⟨by rw [Measure.map_apply m MeasurableSet.univ, preimage_univ, measure_univ]⟩

theorem haar_unique (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [SecondCountableTopology G] : haar G = μ :=
  (Measure.haarMeasure_eq_iff (whole G) μ).mpr measure_univ

variable [SecondCountableTopology G]

instance haar_right : Measure.IsMulRightInvariant (haar G) := by
  constructor
  intro a
  have m : Measurable (· * a : G → G) := measurable_mul_const a
  have p : IsProbabilityMeasure (Measure.map (· * a) (haar G)) :=
    map_prob G m
  have l : Measure.IsMulLeftInvariant (Measure.map (· * a) (haar G)) := by
    constructor
    intro g
    have c : (fun x : G => g * x) ∘ (· * a) = (· * a) ∘ (fun x : G => g * x) := by
      funext x
      simp [mul_assoc]
    rw [Measure.map_map (measurable_const_mul g) m, c,
      ← Measure.map_map m (measurable_const_mul g), map_mul_left_eq_self]
  exact (haar_unique G _).symm

instance haar_inv : Measure.IsInvInvariant (haar G) := by
  constructor
  have m : Measurable (Inv.inv : G → G) := continuous_inv.measurable
  have p : IsProbabilityMeasure (Measure.map Inv.inv (haar G)) :=
    map_prob G m
  have l : Measure.IsMulLeftInvariant (Measure.map Inv.inv (haar G)) := by
    constructor
    intro g
    have c : (fun x : G => g * x) ∘ Inv.inv = Inv.inv ∘ (· * g⁻¹) := by
      funext x
      simp [mul_inv_rev]
    rw [Measure.map_map (measurable_const_mul g) m, c,
      ← Measure.map_map m (measurable_mul_const g⁻¹), map_mul_right_eq_self]
  exact (haar_unique G (Measure.map Inv.inv (haar G))).symm

end Haar

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

structure Cutoff (ν : Measure G) where
  A : Action G
  t : ℕ
  n : ℕ
  a : ℝ
  ha : 0 < a
  ht : 3 ≤ t
  hn : 3*t ≤ n
  test : Test (table A ν) t

namespace Cutoff
variable (C : Cutoff ν)

abbrev Field (G : Type) (n : ℕ) := Slice G (Cube (2*n) (2*n) (2*n))
abbrev State := Field G C.n → ℝ
abbrev law : Measure (Field G C.n) := links ν (Cube (2*C.n) (2*C.n) (2*C.n) × Fin 3)

def block : Field G C.n → Field G C.n → ℝ :=
  slab C.A ν (shift₃ (2*C.n) (2*C.n) (2*C.n)) (2*C.t)

def vacuum : C.State := Classical.choose (one_box C.A C.ht C.hn C.test)
def rate : ℝ := Classical.choose (Classical.choose_spec (one_box C.A C.ht C.hn C.test))

theorem level : Level C.law C.block C.vacuum C.rate :=
  (Classical.choose_spec (Classical.choose_spec (one_box C.A C.ht C.hn C.test))).1

theorem drop (u : C.State) (hu : Continuous u) (ho : dot C.law C.vacuum u = 0) :
    Growth (signal C.law C.block C.rate u) gain :=
  (Classical.choose_spec (Classical.choose_spec (one_box C.A C.ht C.hn C.test))).2 u hu ho

def response (u : C.State) := signal C.law C.block C.rate u

theorem row (u : C.State) (hu : Continuous u) :
    C.response u 1 - C.response u 2 ≤
      (98/125)^2 * (C.response u 0 - C.response u 1) :=
  C.level.compare_uncentered hu C.drop

abbrev Kernel := Field G C.n → C.State
def regular (B : C.Kernel) := Continuous (fun p : Field G C.n × Field G C.n => B p.1 p.2)

def square (B : C.Kernel) (j : ℕ) := ∫ x, C.response (B x) j ∂C.law

theorem squares (B : C.Kernel) (hc : C.regular B) :
    C.square B 1 - C.square B 2 ≤
      (98/125)^2 * (C.square B 0 - C.square B 1) := by
  have hi (j : ℕ) : Integrable (fun x => C.response (B x) j) C.law :=
    ci (rows_cont C.level.cont hc j)
  unfold square
  rw [← integral_sub (hi 1) (hi 2),← integral_sub (hi 0) (hi 1),← integral_const_mul]
  exact integral_mono ((hi 1).sub (hi 2)) (((hi 0).sub (hi 1)).const_mul _)
    fun x => C.row _ (row_cont hc x)

structure Probe where
  re : C.Kernel
  im : C.Kernel
  rc : C.regular re
  ic : C.regular im

namespace Probe
variable {C} (B : C.Probe)
def read (j : ℕ) := C.square B.re j + C.square B.im j
def diff (j : ℕ) := B.read j - B.read (j+1)

theorem compare : B.diff 1 ≤ (98/125)^2 * B.diff 0 := by
  unfold diff read
  norm_num
  linarith only [C.squares _ B.rc, C.squares _ B.ic]

end Probe
end Cutoff

open ContinuumTarget

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Match (S : Sector H) (P : Set H) (C : ℕ → Cutoff ν) (s τ : ℝ) where
  start : 0 ≤ s
  time : 0 < τ
  duration : Tendsto (fun i => (C i).a * (2*(C i).t)) atTop (𝓝 τ)
  probe : H → ∀ i, (C i).Probe
  first : ∀ x ∈ P, Tendsto (fun i => (probe x i).diff 0) atTop (𝓝 (Periods.loss S x (2*τ) s))
  second : ∀ x ∈ P,
    Tendsto (fun i => (probe x i).diff 1) atTop (𝓝 (Periods.loss S x (2*τ) (s+2*τ)))

theorem Match.gap {S : Sector H} {P : Set H} {C : ℕ → Cutoff ν} {s τ : ℝ}
    (M : Match S P C s τ) (hd : Dense P) : S.OpenGap (log (125/98) / τ) := by
  have hτ := M.time
  apply (Periods.fixed_iff S hd M.start (show 0 < 2*τ by positivity)
    (div_pos (log_pos (by norm_num : (1:ℝ) < 125/98)) hτ)).mpr
  intro x hx
  rw [show -(log (125/98)/τ) * (2*τ) = -log (125/98) + -log (125/98) by
    field_simp; ring,exp_add,exp_neg,exp_log (by norm_num),
    show (125/98 : ℝ)⁻¹ * (125/98)⁻¹ = (98/125)^2 by norm_num]
  exact le_of_tendsto_of_tendsto (M.second x hx) ((M.first x hx).const_mul _)
    (Eventually.of_forall fun i => (M.probe x i).compare)

section Presentation
open Gromov.Physics
open scoped Manifold ContDiff
attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie

theorem gauge_second (g : ContinuumTarget.Gauge) : SecondCountableTopology g.G :=
  ChartedSpace.secondCountable_of_sigmaCompact (Vec g.d) g.G

theorem gauge_group (g : ContinuumTarget.Gauge) : IsTopologicalGroup g.G :=
  topologicalGroup_of_lieGroup 𝓘(ℝ, Vec g.d) ∞

end Presentation

end YMMassGap.Torus
