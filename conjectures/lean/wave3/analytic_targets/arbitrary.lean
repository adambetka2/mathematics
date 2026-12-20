module
public import wave3.analytic_targets.uniform
public import wave3.analytic_targets.generic
@[expose] public section
noncomputable section
namespace Wave3.AnalyticTargets
open Gromov Gromov.Targets Gromov.Curved Gromov.Curved.Conormal.Analytic Gromov.CurvedNonlinear
open scoped Manifold ContDiff
open Topology Set Filter
variable {n q : ℕ} {N : Type} [TopologicalSpace N] [A : ChartedSpace (R q) N]
    {h : Tensors q N} [Nonempty N] [T2Space N] [SecondCountableTopology N]
    {M : Type} [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M]
    [IsManifold 𝓘(ℝ,R q) ∞ N]

/-- The cocompact result for the supplied atlas, with no saturation
assumption. The Whitney windows and inverse are both returned in the
original chart labels. -/
theorem smooth_action (hn : 0 < n) (hq : slots n < q)
    (hh : PseudoMetric h) (ha : LocallyAnalytic h) (hc : SmoothCocompact h) :
    ∃ U : Set (M → N), Generic n q U ∧ Inverts n h U := by
  have hs : A.atlas ⊆ (bigger hh.1).atlas := subset hh.1
  have hB := bigger_manifold hh.1
  have ht : ∀ e : @Chart q N _ (bigger hh.1), ∃ d, Translation h e.val d := fun e => e.property
  have hD (d : Chart q N) := original hh.1 d
  have hO := translated_order hh.1 hc (fun p => (patch_at hn hq hh ha p).some)
  let B : ChartedSpace (R q) N := bigger hh.1
  have : IsManifold 𝓘(ℝ,R q) ∞ N := hB
  obtain ⟨H,hH,he⟩ := metric hs hh.1 ht
  obtain ⟨k,hk⟩ := hO H he
  choose P hP using hk
  obtain ⟨D,hbook⟩ := of_bounded P id (fun y => (P y).contains) hP
  obtain ⟨U,hg,hi⟩ := Atlas.of_book M hH hbook.some
  exact ⟨U,generic_small hs hg,restrict_inverse hs (fun d => he (up hs d) d (hD d)) hi⟩

theorem smooth_openness (hn : 0 < n) (hq : slots n < q)
    (hh : PseudoMetric h) (ha : LocallyAnalytic h) (hc : SmoothCocompact h) :
    ∃ U : Set (M → N), Generic n q U ∧ Inverts n h U ∧
      CurvedLocallyOpen n q h U ∧ CurvedLifts n q h U := by
  obtain ⟨U,hG,hI⟩ := smooth_action (M := M) hn hq hh ha hc
  obtain ⟨V,_,hv⟩ := curved_open_and_lifts_of_generic_inverts hh.1 hG hI
  exact ⟨V,hv⟩

theorem arbitrary_atlas (hn : 0 < n) (hq : slots n < q)
    (hh : PseudoMetric h) (ha : LocallyAnalytic h) (hc : Cocompact h) :
    ∃ U : Set (M → N), Generic n q U ∧ Inverts n h U :=
  smooth_action hn hq hh ha (weaken hc)

theorem arbitrary_openness (hn : 0 < n) (hq : slots n < q)
    (hh : PseudoMetric h) (ha : LocallyAnalytic h) (hc : Cocompact h) :
    ∃ U : Set (M → N), Generic n q U ∧ Inverts n h U ∧
      CurvedLocallyOpen n q h U ∧ CurvedLifts n q h U :=
  smooth_openness hn hq hh ha (weaken hc)
end Wave3.AnalyticTargets
