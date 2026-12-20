module

public import gromov.cover
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

@[expose] public section

/-! Chart transitions, germs, and transport of the immersion test. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Universal

namespace Gromov.Targets

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {c d : Chart n M} {x : R n}

def changeCoord (c d : Chart n M) := d.val ∘ c.val.symm

def overlap (c d : Chart n M) : Set (R n) := c.val.target ∩ c.val.symm ⁻¹' d.val.source

lemma overlap_open (c d : Chart n M) : IsOpen (overlap c d) :=
  (c.val.symm.trans d.val).open_source

lemma switched (hx : x ∈ overlap c d) : changeCoord c d x ∈ overlap d c :=
  (c.val.symm.trans d.val).map_source hx

lemma change_left (hx : x ∈ overlap c d) : changeCoord d c (changeCoord c d x) = x :=
  (c.val.symm.trans d.val).left_inv hx

lemma local_congr {F : Type} {X Y : M → F}
    (hx : x ∈ c.val.target) (h : X =ᶠ[𝓝 (c.val.symm x)] Y) :
    X ∘ c.val.symm =ᶠ[𝓝 x] Y ∘ c.val.symm :=
  h.comp_tendsto (c.val.symm.continuousAt hx)

lemma map_change (hx : x ∈ overlap c d) (X : M → R q) :
    localMap X c =ᶠ[𝓝 x] localMap X d ∘ changeCoord c d := by
  filter_upwards [(overlap_open c d).eventually_mem hx] with y hy
  exact congrArg X (d.val.left_inv hy.2).symm

lemma patch_of_map {X : M → R q} (hX : SmoothMap n X) (c : Chart n M) :
    OnPatch c.val.target (localMap X c) :=
  (onPatch_iff c.val.open_target _).mpr (hX c)

variable [IsManifold 𝓘(ℝ, R n) ∞ M]

lemma inv_chart (hx : x ∈ c.val.target) :
    ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ c.val.symm x :=
  contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas c.property) hx

lemma change_smooth (hx : x ∈ overlap c d) : ContDiffAt ℝ ∞ (changeCoord c d) x :=
  contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas d.property) hx.2).comp x
      (inv_chart (c := c) hx.1))

lemma change_injective (hx : x ∈ overlap c d) :
    Function.Injective (fderiv ℝ (changeCoord c d) x) := by
  have he : changeCoord d c ∘ changeCoord c d =ᶠ[𝓝 x] id := by
    filter_upwards [(overlap_open c d).eventually_mem hx] with y hy
    exact change_left hy
  have e := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ((change_smooth (switched hx)).differentiableAt (by simp))
    ((change_smooth hx).differentiableAt (by simp)), fderiv_id] at e
  intro u v huv
  have hh (w : R n) := DFunLike.congr_fun e w
  exact (hh u).symm.trans ((congrArg (fderiv ℝ (changeCoord d c)
    (changeCoord c d x)) huv).trans (hh v))

lemma deriv_change (hx : x ∈ overlap c d) {X : M → R q} (hX : SmoothMap n X) :
    fderiv ℝ (localMap X c) x = (fderiv ℝ (localMap X d) (changeCoord c d x)).comp
      (fderiv ℝ (changeCoord c d) x) := by
  rw [(map_change hx X).fderiv_eq]
  exact fderiv_comp _ ((patch_of_map hX d ⟨_,(switched hx).1⟩).differentiableAt (by simp))
    ((change_smooth hx).differentiableAt (by simp))

theorem Cover.immersive (C : Cover n M) {A : Plan.System n q} {b : RingX n q}
    (hA : Plan.Inverts A b) {X : M → R q} (hX : X ∈ C.admissible b (Expr.budget A b)) :
    Immersion n X := by
  refine ⟨hX.1,?_⟩
  intro c x hx
  obtain ⟨i,hi⟩ := C.covers (c.val.symm x)
  let d := C.chart i
  have ho : x ∈ overlap c d := ⟨hx,C.small_inside i (interior_subset hi)⟩
  let V := d.val '' interior (C.K i)
  have hv : IsOpen V := d.val.isOpen_image_of_subset_source isOpen_interior
    (interior_subset.trans (C.small_inside i))
  have hs : V ⊆ d.val.target := by
    rintro _ ⟨y,hy,rfl⟩
    exact d.val.map_source (C.small_inside i (interior_subset hy))
  have hf : Fits V (localMap X d) b (Expr.budget A b) :=
    fun y hy => hX.2 i y (Set.image_mono interior_subset hy)
  have hd := fits_immersion hA hv ((onPatch_iff hv _).mpr ((hX.1 d).mono hs))
    hf (changeCoord c d x) ⟨_,hi,rfl⟩
  rw [deriv_change ho hX.1]
  exact hd.comp (change_injective ho)

end Gromov.Targets
end
