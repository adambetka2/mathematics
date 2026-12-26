module

public import Gromov.EqualMetrics.SignedWeights
public import Gromov.EqualMetrics.CommonCover
public import Gromov.Atlas

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set Gromov.Targets
open scoped Manifold ContDiff
variable {T J : Type} [Fintype T] [Fintype J] {d : ℕ}
variable {B : Set (Set (A T))} {Z : Shift T → A T} {W : Set (Shift T)}
  (s : Scheme T J B Z W)
variable {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    {h : M → Shift T} {τ : M → R d} {p : Params T J d} {μ : ℝ} {f g : A T → A (Fin q)}


def FitsGrid (B : Set (Set (A T))) (Z : Shift T → A T) (W : Set (Shift T))
    (f : A T → A (Fin q)) : Prop :=
  ∀ w ∈ W, ∀ z z', Compatible B (Z w) z → Compatible B (Z w) z' →
    dist (f z) (f z') = dist z z'

def Scheme.output (h : M → Shift T) (τ : M → R d) (p : Params T J d) (μ : ℝ)
    (f : A T → A (Fin q)) : M → R q := realizeMap (f ∘ s.nodes) (s.weight h τ p μ)

lemma Scheme.output_smooth (hh : ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ,Shift T) ∞ h) (ht : SmoothMap n τ)
    (p : Params T J d) (μ : ℝ) (f : A T → A (Fin q)) :
    SmoothMap n (s.output h τ p μ f) := by
  intro c x hx
  have hh' := local_smooth le_rfl hh c hx
  have ht' := (ht c).contDiffAt (c.val.open_target.mem_nhds hx)
  have he (i : J ⊕ J) :=
    s.weight_smooth hh' ht' p μ i
  exact (ContDiffAt.sum (s := Finset.univ) (f := fun i y =>
    s.weight (h ∘ c.val.symm) (localMap τ c) p μ i y • (f (s.nodes i)).ofLp)
    (fun i _ => (he i).smul contDiffAt_const)).contDiffWithinAt

lemma Scheme.output_metric (hh : ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ,Shift T) ∞ h) (ht : SmoothMap n τ)
    (hp : ∀ x, h x + p.1 ∈ W) (μ : ℝ) (hf : FitsGrid B Z W f) (hg : FitsGrid B Z W g) :
    EqualMetric (n := n) (s.output h τ p μ f) (s.output h τ p μ g) := by
  intro c x hx
  have hh' := local_smooth le_rfl hh c hx
  have ht' := (ht c).contDiffAt (c.val.open_target.mem_nhds hx)
  have he (i : J ⊕ J) := (s.weight_smooth hh' ht' p μ i).differentiableAt (by simp)
  have hs (y : R n) : ∑ i, s.weight (h ∘ c.val.symm) (localMap τ c) p μ i y = μ :=
    s.weight_sum _ (hp _) _
  funext i j
  refine realize_gram he (Eventually.of_forall hs) (u := f ∘ s.nodes) (v := g ∘ s.nodes) (basisVector i) (basisVector j) ?_
  intro a b ha hb
  have ha' := s.slope_live hh' ht' ha
  have hb' := s.slope_live hh' ht' hb
  exact (hf _ (hp _) _ _ ha' hb').trans (hg _ (hp _) _ _ ha' hb').symm

lemma Scheme.output_local (hh : ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ,Shift T) ∞ h) (ht : SmoothMap n τ)
    (hp : ∀ x, h x + p.1 ∈ W) (hμ : 0 < μ) (hf : FitsGrid B Z W f)
    (c : Chart n M) (x : R n) (hx : x ∈ c.val.target)
    (hi : Function.Injective (fderiv ℝ (s.profile (h ∘ c.val.symm) (localMap τ c) p) x)) :
    Function.Injective (fderiv ℝ (localMap (s.output h τ p μ f) c) x) := by
  have hh' := local_smooth le_rfl hh c hx
  have ht' := (ht c).contDiffAt (c.val.open_target.mem_nhds hx)
  have he (i : J ⊕ J) := (s.weight_smooth hh' ht' p μ i).differentiableAt (by simp)
  have hs (y : R n) : ∑ i, s.weight (h ∘ c.val.symm) (localMap τ c) p μ i y = μ :=
    s.weight_sum _ (hp _) _
  refine realize_injective he (Eventually.of_forall hs) (v := f ∘ s.nodes) (s.source_injective hh' ht' hμ hi) ?_
  intro l a b ha hb
  exact (hf _ (hp _) _ _ (s.slope_live hh' ht' ha) (s.slope_live hh' ht' hb)).symm

lemma Scheme.immersive (hn : 2*n ≤ q) (hT : 0 < Fintype.card T)
    (hh : ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ,Shift T) ∞ h) (ht : Immersion n τ)
    (hz : ∀ w ∈ W, Incidence q w (Z w)) (hμ : 0 < μ) (C : Cover n M) :
    Dense {p : Params T J d | (∀ x, h x + p.1 ∈ W) → ∀ f : A T → A (Fin q),
      FitsGrid B Z W f → Immersion n (s.output h τ p μ f)} := by
  apply (s.avoid hn hT (fun i => h ∘ (C.chart i).val.symm) (fun i => localMap τ (C.chart i))).mono
  intro p ha hp f hf
  have hs := s.output_smooth hh ht.1 p μ f
  refine ⟨hs,?_⟩
  intro c x hx
  obtain ⟨i,hi⟩ := C.covers (c.val.symm x)
  let c' := C.chart i
  have ho : x ∈ overlap c c' := ⟨hx,C.small_inside i (interior_subset hi)⟩
  have hy := (switched ho).1
  rw [deriv_change ho hs]
  have hi' := ha i _ (local_smooth le_rfl hh c' hy)
    ((ht.1 c').contDiffAt (c'.val.open_target.mem_nhds hy)) (ht.2 c' _ hy) (hp _) (hz _ (hp _))
  have hd := s.output_local hh ht.1 hp hμ hf c' _ hy hi'
  exact fun _ _ he => change_injective ho (hd he)

end Gromov.EqualMetrics.Folding
end
