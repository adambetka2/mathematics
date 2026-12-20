import gromov.curved_nonlinear.analytic

set_option autoImplicit false

open scoped ContDiff Manifold
open Filter Topology Gromov Gromov.Targets Gromov.Jets Gromov.Curved Gromov.CurvedNonlinear
open Gromov.Curved.Conormal.Analytic

variable {n q : ℕ} {M N : Type} [Nonempty M] [Nonempty N]
    [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
    [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N]

-- The local solver is a genuine smooth finite-order formula for every
-- analytic center. No compactness or analyticity away from it is assumed.
example (hn : 0 < n) (hq : slots n < q) (m : R q → Mat q) (a : R q)
    (hm : Gromov.Curved.Metric m) (ha : AnalyticAt ℝ m a) :
    ∃ (W : Set (R q)) (k : ℕ), IsOpen W ∧ a ∈ W ∧
      ∀ L ⊆ W, IsClosed L → Nonempty (Atlas.ChartSolver n k m L) :=
  Gromov.Curved.Conormal.Analytic.chart hn hq hm ha

variable [CompactSpace N] (h : Tensors q N) (hh : PseudoMetric h)
    (ha : ∀ y : N, ∃ d : Chart q N, y ∈ d.val.source ∧ AnalyticAt ℝ (h d) (d.val y))

include hh ha in
example (hn : 0 < n) (hq : slots n < q) :
    ∃ U : Set (M → N), Generic n q U ∧ Inverts n h U ∧
      CurvedLocallyOpen n q h U ∧ CurvedLifts n q h U :=
  Gromov.CurvedNonlinear.analytic_target hn hq hh ha

include hh ha in
example (hn : 0 < n) (hq : slots n < q) :
    ∃ (U : Set (M → N)), Generic n q U ∧
      ∃ (a b : ℕ) (Ω : Chart n M → Chart q N → Set (Inputs n q a))
        (r : Chart n M → Chart q N → Rule n q a b),
        (∀ c d, IsOpen (Ω c d) ∧ ContDiffOn ℝ ∞ (r c d) (Ω c d)) ∧
        (∀ f ∈ U, ∀ c d, ∀ x ∈ domain f c d, (x,jet a (inCharts f c d) x) ∈ Ω c d) ∧
        ∀ f ∈ U, ∀ g : Tensors n M, SmoothTensor g →
          ∃ V : Chart q N → M → R q, Along f V n ∧
            ∀ c d, ∀ x ∈ domain f c d,
              change (h d) (inCharts f c d) (V d ∘ c.val.symm) x = g c x ∧
              V d (c.val.symm x) = r c d (x,jet a (inCharts f c d) x) (jet b (g c) x) :=
  compact_target hn hq M hh ha

include hh ha in
example (he : q = 67) (P : Type) [Nonempty P] [TopologicalSpace P] [T2Space P]
    [SecondCountableTopology P] [ChartedSpace (R 11) P] [IsManifold 𝓘(ℝ,R 11) ∞ P] :
    ∃ U : Set (P → N), Generic 11 q U ∧ Inverts 11 h U :=
  eleven he P hh ha
