module
public import wave3.free_surfaces.cutoff
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)


variable {a A c C : ℝ → ℝ} {p δ : ℝ}

lemma patch_out (a A : ℝ → ℝ) (p δ : ℝ) {u : ℝ} (h : (u-p)/δ ∉ Icc (-2:ℝ) 2) :
    patchAt a A p δ =ᶠ[𝓝 u] a := by
  have hc : Continuous (fun x : ℝ => (x-p)/δ) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (isClosed_Icc.isOpen_compl.eventually_mem
    (show (u-p)/δ ∈ (Icc (-2:ℝ) 2)ᶜ from h))] with x hx
  simp [patchAt,cut_out (t := (x-p)/δ) hx]

lemma patch_in (a A : ℝ → ℝ) (p : ℝ) (hd : 0 < δ) :
    patchAt a A p δ =ᶠ[𝓝 p] fun u => a u + (u-p)^3*A u := by
  have hc : Continuous (fun x : ℝ => (x-p)/δ) := by fun_prop
  have ht : Tendsto (fun x : ℝ => (x-p)/δ) (𝓝 p) (𝓝 0) := by
    simpa using hc.tendsto p
  filter_upwards [ht.eventually cut_germ] with x hx
  unfold patchAt
  rw [hx]
  field_simp

def test (a A c C : ℝ → ℝ) (δ : ℝ) (z : Plane) :=
  energy z.1 (val0 a A δ z.1 z.2) (val1 a A δ z.1 z.2) (val2 a A δ z.1 z.2)
    (val1 c C δ z.1 z.2) (val2 c C δ z.1 z.2)

lemma cder {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp h).2

set_option maxHeartbeats 600000 in
theorem patch_good (h : Good a c) (hA : ContDiff ℝ ∞ A) (hC : ContDiff ℝ ∞ C) (p : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Good (patchAt a A p δ) (patchAt c C p δ) := by
  have ha := h.left
  have hc := h.right
  have hc₀ : Continuous (Function.uncurry (test a A c C)) := by
    have := cut_smooth
    have := cder cut_smooth
    have := cder (cder cut_smooth)
    have := cder ha
    have := cder hc
    have := cder hA
    have := cder hC
    have := cder (cder ha)
    have := cder (cder hc)
    have := cder (cder hA)
    have := cder (cder hC)
    unfold Function.uncurry test energy val0 val1 val2
    fun_prop
  have H : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ z ∈ (Icc (0:ℝ) 1) ×ˢ (Icc (-2:ℝ) 2), 0 < test a A c C δ z := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro z hz
    have hpos : 0 < test a A c C 0 z := by
      simpa [test,val0,val1,val2] using h.pos _ hz.1
    exact hc₀.continuousAt.eventually (lt_mem_nhds hpos)
  filter_upwards [H.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with δ hh hd
  change 0 < δ at hd
  refine ⟨patch_smooth ha hA,patch_smooth hc hC,fun u hu => ?_⟩
  by_cases ht : (u-p)/δ ∈ Icc (-2:ℝ) 2
  · rw [val2_eq ha hA hd,val2_eq hc hC hd,val1_eq ha hA hd,val1_eq hc hC hd]
    exact hh (u,(u-p)/δ) ⟨hu,ht⟩
  · have ea := patch_out a A p δ ht
    have ec := patch_out c C p δ ht
    rw [ea.eq_of_nhds,ea.deriv.deriv_eq,ec.deriv.deriv_eq,ea.deriv_eq,ec.deriv_eq]
    exact h.pos _ hu
end Wave3.FreeSurfaces
