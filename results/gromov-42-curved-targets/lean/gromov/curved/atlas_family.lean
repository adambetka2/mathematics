module

public import gromov.curved.atlas_reduction
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section

/-! Restriction of a fixed finite parameter family to arbitrary open patches, and extension of good germs. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Atlas

variable {n q : ℕ}

variable {k b : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    {C : Cover n M} {D : Cover q N} {f g : M → N}
    {c : Chart n M} {d : Chart q N} {x : M}
    {O : ℕ → Set (Tower n k (R q))}

open Gromov.Compare Gromov.Jets.RealChart

variable {ι : Type} [Fintype ι] {Y : ι → R n → R q} {X : R n → R q}
    {U : Set (R n)} {A : Set (Tower n k (R q))} {v : R n}

structure Family (A : Set (Tower n k (R q))) (Y : ι → R n → R q) : Prop where
  opened : IsOpen A
  smooth : ∀ i, ContDiff ℝ ∞ (Y i)
  dense : ∀ X, ContDiff ℝ ∞ X → Dense {u : Params ι | Whitney.Meets A (adjust X Y u) univ}

lemma family_open {K : Set (R n)} (hK : IsCompact K) (h : Family A Y)
    (hx : ContDiff ℝ ∞ X) : IsOpen {u : Params ι | Whitney.Meets A (adjust X Y u) K} := by
  let P := fun z : Params ι × R n => jet k (adjust X Y z.1) z.2
  have hc : Continuous P := by
    have H (F : R n → R q) (hF : ContDiff ℝ ∞ F) : Continuous (jet k F) :=
      continuous_iff_continuousAt.mpr fun _ => (jet_smooth hF.contDiffAt k).continuousAt
    have he : P = fun z : Params ι × R n =>
        jet k X z.2 + ∑ i, z.1 i • jet k (Y i) z.2 := funext fun z =>
      jet_adjust (Curve.smooth_self.mpr hx) (fun i => Curve.smooth_self.mpr (h.smooth i))
        (std n) k (mem_univ _) z.1
    rw [he]
    exact ((H _ hx).comp continuous_snd).add (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul ((H _ (h.smooth i)).comp continuous_snd))
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  change ∀ᶠ t in 𝓝 u, ∀ x ∈ K, P (t,x) ∈ A
  refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
  exact (h.opened.preimage hc).eventually_mem (show (u,x) ∈ P ⁻¹' A from hu x hx)

lemma extension {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : R n → E}
    (ho : IsOpen U) (hf : OnPatch U F) (hv : v ∈ U) :
    ∃ Z : R n → E, ContDiff ℝ ∞ Z ∧ Z =ᶠ[𝓝 v] F := by
  obtain ⟨G,hG,hs,he⟩ := compress ho hv
  exact ⟨F ∘ G,contDiff_iff_contDiffAt.mpr fun w =>
    (hf ⟨G w,hs w⟩).comp (f := G) w hG.contDiffAt,he.mono fun _ hy => congrArg F hy⟩

theorem Family.patches (h : Family A Y) : DenseOnPatches A := by
  intro U ho _ X hx
  refine ⟨ι,inferInstance,Y,fun i _ => (h.smooth i).contDiffAt,?_⟩
  choose F hf he using fun x : U => extension ho hx x.property
  choose K hk hm hs using fun x : U => exists_compact_subset
    (isOpen_interior (s := {w | F x w = X w}))
    (show x.val ∈ interior {w | F x w = X w} from mem_interior_iff_mem_nhds.mpr (he x))
  obtain ⟨S,hS,hc⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x => interior (K x))
    (fun _ => isOpen_interior)
  let T := fun x => {u : Params ι | Whitney.Meets A (adjust (F x) Y u) (K x)}
  have hd : Dense (⋂ x ∈ S, T x) := dense_biInter_of_isOpen (f := T)
    (fun x _ => family_open (hk x) h (hf x)) hS
    (fun x _ => by
      apply (h.dense (F x) (hf x)).mono
      intro u hu w _
      exact hu w (mem_univ _))
  apply hd.mono
  intro u hu v hv
  have hv' : v ∈ ⋃ x ∈ S, interior (K x) := hc.symm ▸
    (mem_iUnion.mpr ⟨⟨v,hv⟩,hm _⟩ : v ∈ ⋃ x, interior (K x))
  obtain ⟨x,hx⟩ := mem_iUnion.mp hv'
  obtain ⟨hxS,hvK⟩ := mem_iUnion.mp hx
  have eq : adjust (F x) Y u =ᶠ[𝓝 v] addFamily X Y u := by
    filter_upwards [mem_interior_iff_mem_nhds.mp (hs x (interior_subset hvK))] with y hy
    exact congrArg (· + ∑ i, u i • Y i y) (show F x y = X y from hy)
  rw [← jet_eq eq]
  exact mem_iInter₂.mp hu x hxS v (interior_subset hvK)

theorem Family.globalize (h : Family A Y) (ho : IsOpen U) (hx : OnPatch U X)
    (ht : Whitney.Meets A X U) (hv : v ∈ U) :
    ∃ F : R n → R q, ContDiff ℝ ∞ F ∧ Whitney.Meets A F univ ∧ F =ᶠ[𝓝 v] X := by
  obtain ⟨Z,hz,he⟩ := extension ho hx hv
  have hv' : jet k Z v ∈ A := by rw [jet_eq he]; exact ht _ hv
  have hs : ∀ᶠ w in 𝓝 v, jet k Z w ∈ A :=
    (jet_smooth hz.contDiffAt k).continuousAt.eventually (h.opened.eventually_mem hv')
  obtain ⟨r,hr,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  let χ : ContDiffBump v := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let W := fun i y => (1-χ y) • Y i y
  have hw : ∀ i, SmoothMap n (W i) := fun i =>
    Curve.smooth_self.mpr ((contDiff_const.sub χ.contDiff).smul (h.smooth i))
  have hz' := Curve.smooth_self.mpr hz
  have hk := isCompact_closedBall v r
  obtain ⟨ε,hε,ht'⟩ := Whitney.tolerance h.opened hz' hk (fun _ h => hK h)
  have hc := compact_control hz' hz' hw (std n) k hk (fun _ _ => mem_univ _)
    (fun _ _ => by simpa using hε)
  obtain ⟨u,hu,hu'⟩ := (h.dense Z hz).inter_nhds_nonempty hc
  refine ⟨adjust Z W u,Curve.smooth_self.mp (adjust_smooth hz' hw u),?_,?_⟩
  · intro w _
    by_cases hw' : w ∈ Metric.closedBall v r
    · exact ht' _ hu' w hw'
    · have eq : adjust Z W u =ᶠ[𝓝 w] adjust Z Y u := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.eventually_mem hw'] with y hy
        have h0 := χ.zero_of_le_dist (lt_of_not_ge (mt Metric.mem_closedBall.mpr hy)).le
        simp [adjust,W,h0]
      rw [jet_eq eq]
      exact hu w (mem_univ _)
  · refine EventuallyEq.trans ?_ he
    filter_upwards [Metric.ball_mem_nhds v (half_pos hr)] with w hw
    have he := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)
    simp [adjust,W,he]

end Gromov.Curved.Atlas
end
