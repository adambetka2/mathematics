module
public import wave3.analytic_targets.align
@[expose] public section
noncomputable section
namespace Wave3.AnalyticTargets
open Gromov Gromov.Targets Gromov.Curved Gromov.Curved.Atlas
open scoped Manifold ContDiff
open Topology Set Filter
variable {n q k : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N]
    {f : M → N} {x : M}
    {c a : Chart n M} {d e : Chart q N}

def near (f : M → N) (c : Chart n M) (d : Chart q N) (w : M × Tower n k (R q)) :
    Inputs n q k := (c.val w.1,atPoint k f c d w.1 - w.2)

lemma rebase_at (hf : Curved.Smooth n q f) (hc : x ∈ c.val.source) (hd : f x ∈ d.val.source)
    (ha : x ∈ a.val.source) (he : f x ∈ e.val.source) :
    rebase c a d e (near f c d (x,(0:Tower n k (R q)))) = atPoint k f a e x := by
  have hs : c.val x ∈ overlap c a :=
    ⟨c.val.map_source hc,show c.val.symm (c.val x) ∈ _ by rw [c.val.left_inv hc];exact ha⟩
  have ht : f (c.val.symm (c.val x)) ∈ e.val.source := by rw [c.val.left_inv hc];exact he
  have hm := rebase_eq (k := k) hf (at_dom hc hd) hs ht
  rw [c.val.left_inv hc] at hm
  simpa only [near,sub_zero,input,atPoint] using hm

set_option maxHeartbeats 850000 in
lemma local_test (k : ℕ) (hf : Curved.Smooth n q f)
    (hc : x ∈ c.val.source) (hd : f x ∈ d.val.source) (ha : x ∈ a.val.source)
    (he : f x ∈ e.val.source) (ε : ℝ) (hp : 0 < ε) :
    ∀ᶠ w in 𝓝 (x,(0:Tower n k (R q))), ∀ g : M → N, Curved.Smooth n q g →
      g w.1 ∈ d.val.source → w.2 = atPoint k f c d w.1 - atPoint k g c d w.1 →
      g w.1 ∈ e.val.source ∧ ‖atPoint k f a e w.1 - atPoint k g a e w.1‖ < ε := by
  let W := M × Tower n k (R q)
  let p : W := (x,0)
  let F : W → Inputs n q k := near f c d
  have hF : ContinuousAt F p :=
    ((c.val.continuousAt hc).tendsto.comp (continuous_fst.tendsto p)).prodMk_nhds
      (((at_cont (k := k) hf hc hd).tendsto.comp (continuous_fst.tendsto p)).sub
        (continuous_snd.tendsto p))
  have hs : (F p).1 ∈ overlap c a :=
    ⟨c.val.map_source hc,show c.val.symm (c.val x) ∈ _ by rw [c.val.left_inv hc];exact ha⟩
  have ht : pos (F p) ∈ overlap d e := by
    simp only [F,p,near,sub_zero]
    exact to_target (at_dom hc hd) (by rw [c.val.left_inv hc];exact he)
  have ht' : ∀ᶠ w in 𝓝 p, pos (F w) ∈ overlap d e := by
    exact ((value n k (R q)).continuous.continuousAt.tendsto.comp hF.snd.tendsto).eventually
      ((overlap_open d e).eventually_mem ht)
  have heq : rebase c a d e (F p) = atPoint k f a e x := rebase_at hf hc hd ha he
  have hb : ∀ᶠ w in 𝓝 p, ‖atPoint k f a e w.1 - rebase c a d e (F w)‖ < ε := by
    have hh := (((at_cont (k := k) hf ha he).tendsto.comp (continuous_fst.tendsto p)).sub
      ((rebase_smooth hs ht).continuousAt.tendsto.comp hF.tendsto)).norm
    exact hh.eventually (gt_mem_nhds (by simpa [heq,show p.1 = x from rfl] using hp))
  filter_upwards [ht',hb,(continuous_fst.tendsto p) (c.val.open_source.mem_nhds hc),
    (continuous_fst.tendsto p) (a.val.open_source.mem_nhds ha)] with w hw hw' hwc hwa g hg hgd hwe
  have eq : F w = near g c d (w.1,(0:Tower n k (R q))) := by simp [F,near,hwe]
  change pos (F w) ∈ overlap d e at hw
  change ‖atPoint k f a e w.1 - rebase c a d e (F w)‖ < ε at hw'
  simp only [Set.mem_preimage] at hwc hwa
  rw [eq] at hw hw'
  have hg' : g w.1 ∈ e.val.source := by
    have ht'' : d.val.symm (pos (near g c d (w.1,(0:Tower n k (R q))))) ∈ e.val.source := hw.2
    simpa only [near,pos,sub_zero,value_at hwc,d.val.left_inv hgd] using ht''
  rw [rebase_at hg hwc hgd hwa hg'] at hw'
  exact ⟨hg',hw'⟩
end Wave3.AnalyticTargets
