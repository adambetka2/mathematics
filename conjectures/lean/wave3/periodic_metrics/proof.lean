module
public import wave3.periodic_metrics.correction
public import wave3.periodic_metrics.density
@[expose] public section
noncomputable section
namespace Wave3.PeriodicMetrics
open Gromov.Targets Gromov.Nash HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.HigherIsometric
open Set Filter Topology Metric
open scoped ContDiff
variable {n q m d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma periodic_generic (D : Set (Tower n d (R q))) (hd : IsOpen D)
    (hg : StrongGeneric n q {X | ContDiff ℝ ∞ X ∧ ∀ x, jet d X x ∈ D}) :
    Generic {X | Torus X ∧ ∀ x, jet d X x ∈ D} := by
  refine ⟨fun _ h => h.1,?_,fun X hx m r hr => ?_⟩
  case refine_2 =>
    obtain ⟨Y,hy,h,hm⟩ := periodic_dense D hd hg X hx m r hr
    exact ⟨Y,⟨hy,h⟩,hm⟩
  rintro X ⟨hx,h⟩
  obtain ⟨s,hs⟩ := cover n
  have hc : IsCompact (⋃ a ∈ s, core a) :=
    s.finite_toSet.isCompact_biUnion (fun a _ => isCompact_closedBall _ _)
  obtain ⟨ε,hε,he⟩ := stable hd hc hx.1 (fun x _ => h x)
  refine ⟨d,ε,hε,fun Y hy hm => ⟨hy,fun x => ?_⟩⟩
  obtain ⟨z,a,ha,hx'⟩ := hs x
  rw [← hy.jets d x z]
  exact he Y hy.1 hm _ (mem_iUnion₂.mpr ⟨a,ha,hx'⟩)

theorem gromov73 (hn : 0 < n) (hq : qThreshold n < q) : G73 n q := by
  obtain ⟨b,_,_,hne,hb,_,hc⟩ := Axis.cover hn hq
  obtain ⟨d,S,hw,hdom⟩ := higher_isometric_machine_of_multiplier hb
  have hg : StrongGeneric n q {X | ContDiff ℝ ∞ X ∧ ∀ x, jet d X x ∈ S.domain} := by
    rw [hdom]
    exact strongGeneric_of_cover hne hc hw
  refine ⟨d,S,_,periodic_generic _ S.isOpen hg,?_⟩
  rintro Y ⟨hy,h⟩
  refine ⟨h,?_⟩
  have hu (a : R n) : UniformCompactOpen Psi2 ValidTarget2 Y (mid a) (outer a) :=
    uniformCompactOpen_of_machine S (isCompact_closedBall _ _) (isCompact_closedBall _ _)
      (nested a) (fun _ _ => Reg.of_global hy.1) (fun x _ => h x)
  obtain ⟨s,hs⟩ := cover n
  intro m r hr
  obtain ⟨j,ε,hε,H⟩ := successive hy hu s m r hr
  refine ⟨j,ε,hε,fun X hx hX e he hv sm => ?_⟩
  obtain ⟨u,h₁,h₂,eq⟩ := H X hx hX e he hv sm
  exact ⟨u,h₁,h₂,funext fun x => eq x (Or.inr (hs x))⟩
end Wave3.PeriodicMetrics
