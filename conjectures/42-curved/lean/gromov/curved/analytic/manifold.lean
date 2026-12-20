module

public import gromov.curved.analytic.patch

@[expose] public section

/-! Item 42 for compact targets with locally analytic metric in every
admissible dimension and signature. The source can be noncompact.
The resulting order can depend on the target and the metric. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Analytic
open Gromov.Jets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {n q k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (R q) N]
    {h : Tensors q N}

variable [Nonempty N] [T2Space N] [SecondCountableTopology N]

/-- A uniform upper bound for the orders suffices even without compactness. -/
theorem of_bounded (P : ∀ p : N, Patch n h p) (s : N → N)
    (hs : ∀ y, y ∈ (P (s y)).W) (hk : ∀ y, (P (s y)).k ≤ k) :
    ∃ D : Cover q N, Nonempty (Atlas.Book n k D h) := by
  obtain ⟨C,u,_,hC⟩ := Atlas.adapted_chart q N (fun y => (P (s y)).W)
    (fun _ => (P _).opened) hs
  let Q (i : ℕ) := P (s (u i))
  let D : Cover q N :=
    { C with chart := fun i => (Q i).d
             inside := fun i => (hC i).trans (Q i).inside }
  have hw (i) : D.K i ⊆ (Q i).W := (fun _ hy => hC i (interior_subset (D.nested i hy)))
  refine ⟨D,⟨⟨fun i => (Q i).m,fun i y hy => (Q i).agrees y (hw i hy),?_⟩⟩⟩
  intro i
  exact raiseOrder (hk (u i)) ((Q i).solve _ (hw i) (D.compact i)).some

theorem finite_order [CompactSpace N] (P : ∀ p : N, Patch n h p) :
    ∃ (k : ℕ) (D : Cover q N), Nonempty (Atlas.Book n k D h) := by
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun p => (P p).W)
    (fun p => (P p).opened) (fun p _ => mem_iUnion.mpr ⟨p,(P p).contains⟩)
  choose s hs he using fun p => mem_iUnion₂.mp (hI (mem_univ p))
  exact ⟨I.sup (fun p => (P p).k),of_bounded P s he (fun y =>
    Finset.le_sup (f := fun p => (P p).k) (hs y))⟩

theorem compact_target [CompactSpace N] [IsManifold 𝓘(ℝ,R q) ∞ N]
    (hn : 0 < n) (hq : slots n < q)
    (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M]
    (hh : PseudoMetric h) (ha : LocallyAnalytic h) :
    ∃ U : Set (M → N), Generic n q U ∧ Inverts n h U := by
  obtain ⟨k,D,B⟩ := finite_order fun p => (patch_at hn hq hh ha p).some
  exact Atlas.of_book M hh.1 B.some

theorem eleven [CompactSpace N] [IsManifold 𝓘(ℝ,R q) ∞ N]
    (hq : q = 67) (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R 11) M] [IsManifold 𝓘(ℝ,R 11) ∞ M]
    (hh : PseudoMetric h) (ha : LocallyAnalytic h) :
    ∃ U : Set (M → N), Generic 11 q U ∧ Inverts 11 h U :=
  compact_target (by decide : 0 < 11) (hq.symm ▸ (by decide : slots 11 < 67)) M hh ha

end Gromov.Curved.Conormal.Analytic
