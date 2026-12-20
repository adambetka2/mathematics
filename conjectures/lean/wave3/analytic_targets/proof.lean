module
public import wave3.analytic_targets.transport
public import gromov.curved_nonlinear.curved_lifting
@[expose] public section
noncomputable section
namespace Wave3.AnalyticTargets
open Gromov Gromov.Jets Gromov.Targets Gromov.Curved Gromov.Curved.Conormal.Analytic Gromov.CurvedNonlinear
open scoped Manifold ContDiff
open Topology Set Filter
variable {n q : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (R q) N]
  {h : Tensors q N}

/-- The order bound is the maximum of finitely many local orders
from the compact set, unchanged by transport. -/
theorem uniform_order (hc : Covered h) (P : ∀ p : N, Patch n h p) :
    ∃ k : ℕ, ∀ y : N, ∃ Q : Patch n h y, Q.k ≤ k := by
  obtain ⟨K,hK,hs⟩ := hc
  obtain ⟨s,he⟩ := hK.elim_finite_subcover (fun p => (P p).W)
    (fun p => (P p).opened) (fun p _ => mem_iUnion.mpr ⟨p,(P p).contains⟩)
  refine ⟨s.sup (fun p => (P p).k),fun y => ?_⟩
  obtain ⟨f,hf,hy,ht⟩ := hs y
  obtain ⟨p,hp,hw⟩ := mem_iUnion₂.mp (he hy)
  obtain ⟨Q,hQ⟩ := pull_patch hf ht (P p) (y := y) hw
  exact ⟨Q,hQ.le.trans (Finset.le_sup (f := fun p => (P p).k) hp)⟩

variable [Nonempty N] [T2Space N] [SecondCountableTopology N]
    {M : Type} [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M]

theorem of_covered [IsManifold 𝓘(ℝ,R q) ∞ N]
    (hn : 0 < n) (hq : slots n < q) (hh : PseudoMetric h)
    (ha : LocallyAnalytic h) (hc : Covered h) :
    ∃ U : Set (M → N), Generic n q U ∧ Inverts n h U := by
  obtain ⟨k,hk⟩ := uniform_order hc (fun p => (patch_at hn hq hh ha p).some)
  choose P hP using hk
  obtain ⟨D,B⟩ := of_bounded P id (fun y => (P y).contains) hP
  exact Atlas.of_book M hh.1 B.some

variable [IsManifold 𝓘(ℝ,R q) ω N]

theorem cocompact_target (hn : 0 < n) (hq : slots n < q)
    (sat : atlas (R q) N = IsManifold.maximalAtlas 𝓘(ℝ,R q) ω N)
    (hh : PseudoMetric h) (ha : LocallyAnalytic h) (hc : Cocompact h) :
    ∃ U : Set (M → N), Generic n q U ∧ Inverts n h U :=
  of_covered hn hq hh ha (covered sat hc)

theorem openness (hn : 0 < n) (hq : slots n < q)
    (sat : atlas (R q) N = IsManifold.maximalAtlas 𝓘(ℝ,R q) ω N)
    (hh : PseudoMetric h) (ha : LocallyAnalytic h) (hc : Cocompact h) :
    ∃ U : Set (M → N), Generic n q U ∧ Inverts n h U ∧
      CurvedLocallyOpen n q h U ∧ CurvedLifts n q h U := by
  obtain ⟨U,hG,hI⟩ := cocompact_target (M := M) hn hq sat hh ha hc
  obtain ⟨V,_,hv⟩ := curved_open_and_lifts_of_generic_inverts hh.1 hG hI
  exact ⟨V,hv⟩
end Wave3.AnalyticTargets
