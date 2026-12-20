import wave3.analytic_targets.arbitrary

open scoped ContDiff Manifold
open Filter Topology Gromov Gromov.Targets Gromov.Jets Gromov.Curved Gromov.CurvedNonlinear
open Wave3.AnalyticTargets

variable {n q : ℕ} {M N : Type} [Nonempty M] [Nonempty N]
    [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
    [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ω N]
    (h : Tensors q N) (hh : PseudoMetric h)
    (ha : ∀ y : N, ∃ d : Chart q N, y ∈ d.val.source ∧ AnalyticAt ℝ (h d) (d.val y))
    (K : Set N) (hk : IsCompact K)
    (hc : ∀ y : N, ∃ f : N ≃ₘ^ω⟮𝓘(ℝ,R q),𝓘(ℝ,R q)⟯ N,
      (∀ c d : Chart q N, ∀ x ∈ domain f c d, induced (h d) (inCharts f c d) x = h c x) ∧ f y ∈ K)

include hh ha hk hc in
example (hn : 0 < n) (hq : n*(n+1)/2 < q) :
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
  arbitrary_atlas hn hq hh ha ⟨K,hk,hc⟩

include hh ha hk hc in
example (hn : 0 < n) (hq : n*(n+1)/2 < q) :
    ∃ U : Set (M → N), Generic n q U ∧ Inverts n h U ∧
      CurvedLocallyOpen n q h U ∧ CurvedLifts n q h U :=
  arbitrary_openness hn hq hh ha ⟨K,hk,hc⟩

#print axioms Wave3.AnalyticTargets.arbitrary_atlas
#print axioms Wave3.AnalyticTargets.arbitrary_openness
#print axioms Wave3.AnalyticTargets.smooth_action
#print axioms Wave3.AnalyticTargets.smooth_openness
