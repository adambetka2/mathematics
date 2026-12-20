module

public import gromov.curved.background.solver
public import gromov.curved.self

@[expose] public section

/-! The complete geometric conclusion for a target covered by charts with one common algebra of connection functions. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Background

open Gromov.Jets Ambient Ambient.Graded MvPolynomial
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {P Q J : Ideal (Pol n q)}

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {C₀ : Metrics q} {m : R q → Mat q} {O : Set (R n)} {F : R n → R q}

variable {N : Type} [TopologicalSpace N] [ChartedSpace (R q) N]
    {h : Tensors q N}

def Covered (C₀ : Metrics q) (h : Tensors q N) : Prop :=
  ∃ (D : Cover q N) (g : ℕ → R q → Mat q), (∀ j, g j ∈ C₀) ∧ (∀ j, Metric (g j)) ∧
    ∀ j, ∀ y ∈ D.K j, g j =ᶠ[𝓝 ((D.chart j).val y)] h (D.chart j)

variable (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M]
    [T2Space N] [SecondCountableTopology N] [IsManifold 𝓘(ℝ,R q) ∞ N]

theorem from_tests (hq : 0 < q)
    (hh : PseudoMetric h) (hc : Covered C₀ h) (ht : FiniteTests (laws n C₀)) :
    ∃ U : Set (M → N), Generic n q U ∧ Curved.Inverts n h U := by
  obtain ⟨D,g,hc,hm,ha⟩ := hc
  obtain ⟨k,hk⟩ := uniform hq ht
  exact Atlas.of_book M hh.1 (D := D) (n := n) (k := k)
    ⟨g,ha,fun j => (hk _ (hc j) (hm j)).some.restrictTo _⟩

theorem manifold (hn : 0 < n) (hq : slots n < q) (hh : PseudoMetric h)
    (hc : Covered C₀ h) (ha : FiniteAlgebra C₀) :
    ∃ U : Set (M → N), Generic n q U ∧ Curved.Inverts n h U :=
  from_tests M (by omega) hh hc (finite_algebra hn hq (twice hn hq) ha)

theorem generated (hn : 0 < n) (hq : slots n < q) (hh : PseudoMetric h)
    (hc : Covered C₀ h) (ha : Generated C₀) :
    ∃ U : Set (M → N), Generic n q U ∧ Curved.Inverts n h U :=
  manifold M hn hq hh hc ha.finite_algebra

theorem of_rates (hn : 0 < n) (hq : slots n < q) (hh : PseudoMetric h)
    (hc : Covered C₀ h) (ha : FiniteRates (laws n C₀)) :
    ∃ U : Set (M → N), Generic n q U ∧ Curved.Inverts n h U :=
  from_tests M (by omega) hh hc (finite hn hq (twice hn hq) (stable n C₀) ha)

open Gromov.Compare

lemma euclidean_chart {g : Tensors q (R q)} (hm : Metric (g (std q))) :
    Covered {g (std q)} g := by
  obtain ⟨D⟩ := Cover.exists_cover q (R q)
  refine ⟨D,fun _ => g (std q),fun _ => rfl,fun _ => hm,fun j y _ => ?_⟩
  rw [only (D.chart j)]

theorem global_chart (hn : 0 < n) (hq : slots n < q) {g : Tensors q (R q)}
    (hh : PseudoMetric g) (hm : Metric (g (std q))) (ha : Generated {g (std q)}) :
    ∃ U : Set (M → R q), Generic n q U ∧ Curved.Inverts n g U :=
  generated M hn hq hh (euclidean_chart hm) ha

end Gromov.Curved.Conormal.Background
end
