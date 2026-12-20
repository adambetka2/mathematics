module

public import gromov.curved.statement
public import gromov.joint
public import gromov.flat

@[expose] public section

/-! Comparison of the two Whitney window definitions for a target with its self atlas. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved

variable {n q : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  {f V : M → R q} {U : Set (M → R q)} {h : Tensors q (R q)} {g : Tensors n M}

open Gromov.Compare Gromov.Patching

lemma in_std (f : M → R q) (c : Chart n M) (d : Chart q (R q)) :
    inCharts f c d = localMap f c := by rw [only d]; rfl

lemma dom_std (f : M → R q) (c : Chart n M) (d : Chart q (R q)) :
    domain f c d = c.val.target := by
  rw [only d]
  exact inter_eq_left.mpr fun _ _ => mem_univ _

lemma smooth_std : Smooth n q f ↔ SmoothMap n f := by
  constructor
  · intro h c
    have hc := h.2 c (std q)
    rwa [in_std,dom_std] at hc
  intro hf
  constructor
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    let c : Chart n M := ⟨chartAt (R n) x,chart_mem_atlas _ _⟩
    have hx : x ∈ c.val.source := mem_chart_source (R n) x
    have hh := (patch_of_map hf c ⟨_,c.val.map_source hx⟩).continuousAt
    refine (hh.comp (f := c.val) (c.val.continuousAt hx)).congr ?_
    filter_upwards [c.val.open_source.eventually_mem hx] with y hy
    exact congrArg f (c.val.left_inv hy)
  · intro c d
    rw [in_std,dom_std]
    exact hf _

lemma along_std (f : M → R q) (hv : SmoothMap n V) : Along f (fun _ => V) n := by
  constructor
  · intro c d
    rw [dom_std]
    exact hv c
  · intro d e y _ _
    rw [only d,only e]
    change V y = fderiv ℝ (id : R q → R q) (f y) (V y)
    rw [fderiv_id]
    rfl

def expand (w : Targets.Window n M) (f : M → R q) : Window n q f :=
  ⟨w.order,w.chart,fun _ => std q,w.K,w.compact,w.localFinite,w.inside,
    fun _ _ _ => mem_univ _,w.eps,w.pos⟩

def shrink (w : Window n q f) : Targets.Window n M :=
  ⟨w.order,w.src,w.K,w.compact,w.source,w.localFinite,w.eps,w.pos⟩

lemma generic_std (hU : GoodSet n U) : Generic n q U := by
  refine ⟨fun f hf => smooth_std.mpr (hU.1 f hf).1,?_,?_⟩
  · intro f hf
    obtain ⟨w,hw⟩ := hU.2.1 _ hf
    exact ⟨expand w f,fun z hz hc =>
      hw _ (smooth_std.mp hz) (fun i y hy => (hc i y hy).2)⟩
  · intro f hf w
    obtain ⟨z,hz,hc⟩ := hU.2.2 _ (smooth_std.mp hf) (shrink w)
    refine ⟨z,hz,fun i y hy => ⟨?_,?_⟩⟩
    · rw [only (w.dst i)]
      exact mem_univ _
    · rw [in_std,in_std]
      exact hc i y hy

lemma tensor_scale {a : M → ℝ} (ha : ∀ c : Chart n M, ContDiffOn ℝ ∞
    (a ∘ c.val.symm) c.val.target) (hg : SmoothTensor g) :
    SmoothTensor (n := n) (M := M) (fun c y => a (c.val.symm y) • g c y) := by
  refine ⟨fun c => (ha c).smul (hg.1 c),?_,?_⟩
  · intro c x hx i j
    simp only [Pi.smul_apply,hg.2.1 c x hx i j]
  · intro c d x hx hy i j
    simp only [Pi.smul_apply,smul_eq_mul,hg.2.2 c d x hx hy i j,d.val.left_inv hy,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Gromov.Curved
end
