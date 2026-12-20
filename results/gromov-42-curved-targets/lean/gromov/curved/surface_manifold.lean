module

public import gromov.curved.surface_solver
public import gromov.curved.curve_manifold
public import gromov.curved.minor_sharp

@[expose] public section

/-! Full dimension range of item 42 for surfaces. Separate the remaining dimension pairs in all dimensions. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved

variable {n q : ℕ}

theorem Surface.four (M N : Type)
    [Nonempty M] [Nonempty N] [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R 2) M] [ChartedSpace (R 4) N]
    [IsManifold 𝓘(ℝ,R 2) ∞ M] [IsManifold 𝓘(ℝ,R 4) ∞ N]
    {h : Tensors 4 N} (hh : PseudoMetric h) :
    ∃ U : Set (M → N), Generic 2 4 U ∧ Inverts 2 h U :=
  Atlas.local_to_global Surface.ChartRing.solver M N hh

theorem Surface.manifold (hq : slots 2 < q) (M N : Type)
    [Nonempty M] [Nonempty N] [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R 2) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ,R 2) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N]
    {h : Tensors q N} (hh : PseudoMetric h) :
    ∃ U : Set (M → N), Generic 2 q U ∧ Inverts 2 h U := by
  by_cases he : q = 4
  · subst q
    exact Surface.four M N hh
  exact Minor.improved_manifold (by decide : 0 < 2) (by change 3 < q at hq; change 5 ≤ q; omega) M N hh

def Case42 (n q : ℕ) :=
  ∀ (M N : Type) [Nonempty M] [Nonempty N] [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N],
    ∀ h : Tensors q N, PseudoMetric h → ∃ U : Set (M → N), Generic n q U ∧ Inverts n h U

theorem proved_range (hn : 0 < n) (hq : slots n < q)
    (h : n ≤ 2 ∨ slots n + n + (n-2)/2 ≤ q) : Case42 n q := by
  rcases h with h | h
  · have hh : n = 1 ∨ n = 2 := by omega
    rcases hh with rfl | rfl
    · exact fun M N _ _ _ _ _ _ _ _ _ _ _ _ _ ht => Curve.manifold hq M N ht
    · exact fun M N _ _ _ _ _ _ _ _ _ _ _ _ _ ht => Surface.manifold hq M N ht
  exact fun M N _ _ _ _ _ _ _ _ _ _ _ _ _ ht => Minor.sharp_manifold hn h M N ht

theorem remaining_iff : Conjecture42 ↔
    ∀ n q, 3 ≤ n → slots n < q → q < slots n + n + (n-2)/2 → Case42 n q := by
  refine ⟨fun h n q hn hq _ => h n q (by omega) hq,?_⟩
  intro h n q hn hq
  by_cases hr : n ≤ 2 ∨ slots n + n + (n-2)/2 ≤ q
  · exact proved_range hn hq hr
  exact h n q (by omega) hq (by omega)

end Gromov.Curved
end
