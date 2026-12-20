module
public import wave3.free_surfaces.statement
public import Mathlib.Tactic.FinCases
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
set_option maxRecDepth 3000
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)

lemma patch {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : M → W} (hf : ContMDiff I 𝓘(ℝ,W) ∞ f)
    {c : Chart M} (hc : c ∈ IsManifold.maximalAtlas I ∞ M) {x : Plane} (hx : x ∈ c.target) :
    ContDiffAt ℝ ∞ (f ∘ c.symm) x :=
  contMDiffAt_iff_contDiffAt.mp ((hf _).comp x (contMDiffAt_symm_of_mem_maximalAtlas hc hx))

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {p : T × Plane}
  {F : T → Plane → V}
lemma vary (hF : ContDiffAt ℝ ∞ (Function.uncurry F) p) (u : Plane) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun t => D u (F t))) p := by
  have ha : ContDiffAt ℝ ∞
      (Function.uncurry fun z : T × Plane => F z.1) (p,p.2) :=
    hF.comp (f := fun z : (T × Plane) × Plane => (z.1.1,z.2)) (p,p.2) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  exact (ha.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)).clm_apply contDiffAt_const

lemma vary_det (hF : ContDiffAt ℝ ∞ (Function.uncurry F) p) :
    ContinuousAt (fun z : T × Plane => (frame (F z.1) z.2).det) p := by
  have H : ContinuousAt (fun z : T × Plane => frame (F z.1) z.2) p := by
    refine continuousAt_pi.mpr fun i => ?_
    fin_cases i
    · exact (vary hF (1,0)).continuousAt
    · exact (vary hF (0,1)).continuousAt
    · exact (vary (vary hF (1,0)) (1,0)).continuousAt
    · exact (vary (vary hF (0,1)) (1,0)).continuousAt
    · exact (vary (vary hF (0,1)) (0,1)).continuousAt
  have h : Continuous (fun A : Matrix (Fin 5) (Fin 5) ℝ => A.det) := continuous_id.matrix_det
  exact h.continuousAt.comp (f := fun z : T × Plane => frame (F z.1) z.2) H

def shift (f : M → V) (t : M → ℝ) (v : V) (x : M) := f x + t x • v

variable [CompactSpace M] {f : M → V} {t : M → ℝ}
theorem stable (hf : Free f) (ht : ContMDiff I 𝓘(ℝ,ℝ) ∞ t) :
    ∀ᶠ v in 𝓝 (0 : V), Free (shift f t v) := by
  let P (v : V) (x : M) := ∃ c : Chart M, c ∈ IsManifold.maximalAtlas I ∞ M ∧
    x ∈ c.source ∧ (frame (shift f t v ∘ c.symm) (c x)).det ≠ 0
  have hp : ∀ᶠ v in 𝓝 (0 : V), ∀ x ∈ (univ : Set M), P v x := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    obtain ⟨c,hc,hx,hdet⟩ := hf.2 x
    let G (v : V) := shift f t v ∘ c.symm
    have H : ContDiffAt ℝ ∞ (Function.uncurry G) (0,c x) :=
      ((patch hf.1 hc (c.map_source hx)).comp (f := Prod.snd) ((0:V),c x) contDiffAt_snd).add
        (((patch ht hc (c.map_source hx)).comp (f := Prod.snd) ((0:V),c x) contDiffAt_snd).smul contDiffAt_fst)
    have hC : ContinuousAt (fun z : V × M => (z.1,c z.2)) (0,x) :=
      continuousAt_fst.prodMk ((c.continuousAt hx).comp continuousAt_snd)
    have hd := (vary_det H).comp (f := fun z : V × M => (z.1,c z.2)) hC
    have hne : (frame (G 0) (c x)).det ≠ 0 := by simpa [G,shift,Function.comp_def] using hdet
    filter_upwards [hd.eventually (eventually_ne_nhds hne),
      continuousAt_snd.eventually (c.open_source.eventually_mem hx)] with z hz hs
    exact ⟨c,hc,hs,hz⟩
  filter_upwards [hp] with v hv
  exact ⟨hf.1.add (ht.smul (contMDiff_const (c := v))),fun x => hv x trivial⟩
end Wave3.FreeSurfaces
