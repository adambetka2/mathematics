module

public import gromov.curved.atlas_boxes

@[expose] public section

/-! The graphwise chart tests define a strong Whitney-open set. -/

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

lemma preserve_test (hf : Smooth n q f) {K : Set M} (hK : IsCompact K)
    (hc : K ⊆ c.val.source) (hd : MapsTo f K d.val.source)
    {A : Set (Tower n k (R q))} (ha : IsOpen A) (he : ∀ x ∈ K, atPoint k f c d x ∈ A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : M → N,
      (∀ x ∈ K, ‖atPoint k f c d x - atPoint k g c d x‖ < ε) →
      ∀ x ∈ K, atPoint k g c d x ∈ A := by
  have hh : ContinuousOn (atPoint k f c d) K :=
    fun _ hx => (at_cont hf (hc hx) (hd hx)).continuousWithinAt
  have hs : atPoint k f c d '' K ⊆ A := by rintro _ ⟨x,hx,rfl⟩; exact he _ hx
  obtain ⟨ε,hε,hu⟩ := (hK.image_of_continuousOn hh).exists_thickening_subset_open ha hs
  refine ⟨ε,hε,fun g hg x hx => hu (_root_.Metric.mem_thickening_iff.mpr ⟨_,⟨x,hx,rfl⟩,?_⟩)⟩
  rw [dist_comm,dist_eq_norm]
  exact hg x hx

namespace Plan

variable (P : Plan C D f)

def left (i : ℕ) := C.chart (P.src i)
def right (i : ℕ) := D.chart (P.dst i)

def safe (g : M → N) := ∀ i, MapsTo g (P.L i) (P.V i)

lemma safe_start : P.safe f := P.fits

lemma small (i : ℕ) : P.K i ⊆ P.L i := (P.nested i).trans interior_subset

lemma maps (h : P.safe g) (i : ℕ) : MapsTo g (P.L i) (P.right i).val.source :=
  fun _ hx => P.target i (h i hx)

lemma tolerance (hf : Smooth n q f) (ho : ∀ j, IsOpen (O j)) (i : ℕ)
    (hr : P.ready O f i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : M → N, (∀ x ∈ P.L i, g x ∈ (P.right i).val.source ∧
        ‖atPoint k f (P.left i) (P.right i) x - atPoint k g (P.left i) (P.right i) x‖ < ε) →
      MapsTo g (P.L i) (P.V i) ∧ P.ready O g i := by
  let d := P.right i
  have hc : P.L i ⊆ (P.left i).val.source := P.source i
  have hd := P.maps P.safe_start i
  let A := value n k (R q) ⁻¹' (d.val.target ∩ d.val.symm ⁻¹' P.V i)
  have ha : IsOpen A :=
    (d.val.symm.isOpen_inter_preimage (P.opened i)).preimage (value n k (R q)).continuous
  have he (x) (hx : x ∈ P.L i) : atPoint k f (P.left i) d x ∈ A := by
    change value n k (R q) (atPoint k f (P.left i) d x) ∈ d.val.target ∩ d.val.symm ⁻¹' P.V i
    rw [value_at (hc hx)]
    exact ⟨d.val.map_source (hd hx),show d.val.symm (d.val (f x)) ∈ P.V i by
      rw [d.val.left_inv (hd hx)]; exact P.fits i hx⟩
  obtain ⟨δ,hδ,ht⟩ := preserve_test hf (P.large i) hc hd ha he
  obtain ⟨ε,hε,hh⟩ := preserve_test hf (P.compact i) ((P.small i).trans hc)
    (hd.mono_left (P.small i)) (ho (P.dst i)) hr
  refine ⟨min δ ε,lt_min hδ hε,fun g hg => ⟨?_,?_⟩⟩
  · intro x hx
    have hu := ht g (fun z hz => (lt_min_iff.mp (hg z hz).2).1) x hx
    have hv : d.val.symm (value n k (R q) (atPoint k g (P.left i) d x)) ∈ P.V i := hu.2
    rwa [value_at (hc hx),d.val.left_inv (hg x hx).1] at hv
  · exact hh g (fun _ hz => (lt_min_iff.mp (hg _ (P.small i hz)).2).2)

end Plan

theorem strong_open [Nonempty M] [T2Space M] [SecondCountableTopology M] [T2Space N]
    (ho : ∀ j, IsOpen (O j)) (hf : f ∈ classOf C D O) :
    ∃ w : Curved.Window n q f, ∀ g, Smooth n q g → Curved.Close w g → g ∈ classOf C D O := by
  obtain ⟨P,hP⟩ := plan C D ho hf.1
  choose ε hε he using fun i => P.tolerance hf.1 ho i (hP hf i)
  let w : Curved.Window n q f := ⟨k,P.left,P.right,P.L,P.large,P.localFinite,P.source,
    P.maps P.safe_start,ε,hε⟩
  refine ⟨w,fun g hg hc => P.suffices_all hg (fun i => (he i g (hc i)).1)
    (fun i => (he i g (hc i)).2)⟩

end Gromov.Curved.Atlas
end
