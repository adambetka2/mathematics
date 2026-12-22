module

public import Gromov.Unification.Ambient
public import Gromov.Curved.Background.Metric

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Unification
open Gromov.Jets
open scoped ContDiff Manifold
open Gromov.Targets Curved Compare Jets.RealChart Curved.Conormal.Background

variable {n q : ℕ}

def Background42 (n q : ℕ) : Prop :=
  ∀ (M N : Type) [Nonempty M] [Nonempty N] [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N],
    ∀ h : Tensors q N, PseudoMetric h →
      ∀ C₀ : Metrics q, Covered C₀ h → FiniteAlgebra C₀ →
        ∃ U : Set (M → N), Curved.Generic n q U ∧ Curved.Inverts n h U

lemma identity_finite (q : ℕ) : FiniteMetric (identityMetric q (std q)) := by
  apply of_generators (s := ∅) Set.finite_empty (by simp) (by simp)
  intro i j
  by_cases h : i = j
  · rw [show entry (identityMetric q (std q)) i j = 1 by funext y; simp [entry,identityMetric,h]]
    exact one_mem _
  rw [show entry (identityMetric q (std q)) i j = 0 by funext y; simp [entry,identityMetric,h]]
  exact zero_mem _

theorem sharp_background (hn : 0 < n) : Background42 n q ↔ slots n < q := by
  refine ⟨fun h => ?_,fun hq M N _ _ _ _ _ _ _ _ _ _ _ _ h hh C₀ hc ha =>
    Curved.Conormal.Background.manifold M hn hq hh hc ha⟩
  have hm := at_standard (identity_ok (q := q))
  exact identity_necessary hn (h (R n) (R q) _ identity_ok _ (euclidean_chart hm)
    ((identity_finite q).generated hm).finite_algebra)

def Outside42 (n q : ℕ) : Prop :=
  ∀ (M N : Type) [Nonempty M] [Nonempty N] [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N],
    ∀ h : Tensors q N, PseudoMetric h →
      (∀ C₀ : Metrics q, Covered C₀ h → ¬ FiniteAlgebra C₀) →
        ∃ U : Set (M → N), Curved.Generic n q U ∧ Curved.Inverts n h U

theorem split42 : Case42 n q ↔ Background42 n q ∧ Outside42 n q := by
  refine ⟨fun h => ⟨fun M N _ _ _ _ _ _ _ _ _ _ _ _ g hg _ _ _ => h M N g hg,
    fun M N _ _ _ _ _ _ _ _ _ _ _ _ g hg _ => h M N g hg⟩,?_⟩
  rintro ⟨ha,hb⟩ M N _ _ _ _ _ _ _ _ _ _ _ _ g hg
  by_cases hc : ∃ C₀, Covered C₀ g ∧ FiniteAlgebra C₀
  · obtain ⟨C₀,hd,he⟩ := hc
    exact ha M N g hg C₀ hd he
  exact hb M N g hg fun C₀ hd he => hc ⟨C₀,hd,he⟩

theorem remaining42 : Conjecture42 ↔
    ∀ n q, 10 ≤ n → slots n < q → q - slots n ≤ (n-6)/3 →
      (4 * (q - slots n) + 4 ≤ n ∨ 3 * (q - slots n + 3) ≤ n) → Outside42 n q := by
  rw [Conormal.Reorder.reduced42]
  exact ⟨fun h n q hn hq h1 h2 => (split42.mp (h n q hn hq h1 h2)).2,
    fun h n q hn hq h1 h2 => split42.mpr
      ⟨(sharp_background (by omega)).mpr hq,h n q hn hq h1 h2⟩⟩

end Gromov.Unification
end
