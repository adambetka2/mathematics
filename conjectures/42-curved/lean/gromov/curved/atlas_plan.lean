module

public import gromov.curved.free_rule

@[expose] public section

/-! Compact chart tests on a graph. Assign a locally finite list of tasks to a fixed starting map. -/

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

def atPoint (k : ℕ) (f : M → N) (c : Chart n M) (d : Chart q N) (x : M) :=
  jet k (inCharts f c d) (c.val x)

def classOf (C : Cover n M) (D : Cover q N) (O : ℕ → Set (Tower n k (R q))) :=
  {f : M → N | Smooth n q f ∧ ∀ i j x, x ∈ C.K i → f x ∈ D.K j →
    atPoint k f (C.chart i) (D.chart j) x ∈ O j}

lemma dom_open (hf : Smooth n q f) (c : Chart n M) (d : Chart q N) :
    IsOpen (domain f c d) :=
  c.val.symm.isOpen_inter_preimage (hf.1.isOpen_preimage _ d.val.open_source)

lemma at_dom (hc : x ∈ c.val.source) (hd : f x ∈ d.val.source) :
    c.val x ∈ domain f c d :=
  ⟨c.val.map_source hc,show f (c.val.symm (c.val x)) ∈ _ by rw [c.val.left_inv hc]; exact hd⟩

lemma at_cont (hf : Smooth n q f) (hc : x ∈ c.val.source) (hd : f x ∈ d.val.source) :
    ContinuousAt (atPoint k f c d) x :=
  (jet_smooth ((hf.2 c d).contDiffAt ((dom_open hf c d).mem_nhds (at_dom hc hd))) k).continuousAt.comp
    (f := c.val) (c.val.continuousAt hc)

lemma at_germ (hc : x ∈ c.val.source) (he : f =ᶠ[𝓝 x] g) (d : Chart q N) :
    atPoint k f c d x = atPoint k g c d x := by
  have hh : inCharts f c d =ᶠ[𝓝 (c.val x)] inCharts g c d := by
    filter_upwards [he.filter_mono (c.val.tendsto_symm hc)] with y hy
    exact congrArg d.val hy
  exact funext fun a => ((hh.iteratedFDeriv ℝ a.val).eq_of_nhds)

lemma value_at (hc : x ∈ c.val.source) :
    value n k (R q) (atPoint k f c d x) = d.val (f x) := by
  rw [atPoint,value_jet,inCharts,Function.comp_apply,Function.comp_apply,c.val.left_inv hc]

def centerChart (q : ℕ) {N : Type} [TopologicalSpace N] [ChartedSpace (R q) N] (x : N) : Chart q N :=
  ⟨chartAt (R q) x,chart_mem_atlas _ _⟩

theorem adapted_chart (n : ℕ) (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R n) M]
    (W : M → Set M) (ho : ∀ y, IsOpen (W y)) (hw : ∀ y, y ∈ W y) :
    ∃ (E : Cover n M) (u : ℕ → M), (∀ i, E.chart i = centerChart n (u i)) ∧ ∀ i, E.L i ⊆ W (u i) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  choose D hd hx hs using fun x : M =>
    exists_compact_subset ((chartAt (R n) x).open_source.inter (ho x))
      (show x ∈ (chartAt (R n) x).source ∩ W x from ⟨mem_chart_source (R n) x,hw x⟩)
  obtain ⟨S,hS,he⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x => interior (D x)) (fun _ => isOpen_interior)
  have hc : ∀ p : M, ∃ x ∈ S, p ∈ interior (D x) := by
    intro p
    have hh := he ▸ (mem_iUnion.mpr ⟨p,hx p⟩ : p ∈ ⋃ i, interior (D i))
    obtain ⟨x,hx⟩ := mem_iUnion.mp hh
    obtain ⟨hxS,hpx⟩ := mem_iUnion.mp hx
    exact ⟨x,hxS,hpx⟩
  obtain ⟨w,hw,_⟩ := hc (Classical.arbitrary M)
  obtain ⟨u,hu⟩ := hS.exists_eq_range ⟨w,hw⟩
  have hcov : ⋃ i, interior (D (u i)) = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨x,hx',hp⟩ := hc p
    rw [hu] at hx'
    obtain ⟨i,rfl⟩ := hx'
    exact mem_iUnion.mpr ⟨i,hp⟩
  obtain ⟨V,ho,hv,hl,hsub⟩ := precise_refinement _ (fun _ => isOpen_interior) hcov
  obtain ⟨W,hwc,hwo,hws⟩ := exists_iUnion_eq_closure_subset ho hl.point_finite hv
  have hvd (i : ℕ) : closure (V i) ⊆ D (u i) :=
    closure_minimal ((hsub i).trans interior_subset) (hd _).isClosed
  have hvk (i : ℕ) := (hd _).of_isClosed_subset isClosed_closure (hvd i)
  refine ⟨⟨fun i => ⟨chartAt (R n) (u i),chart_mem_atlas _ _⟩,
    fun i => closure (W i),fun i => closure (V i),?_,hvk,?_,?_,hl.closure,?_⟩,u,fun _ => rfl,?_⟩
  · intro i
    exact (hvk i).of_isClosed_subset isClosed_closure ((hws i).trans subset_closure)
  · intro i
    exact (hws i).trans (interior_maximal subset_closure (ho i))
  · exact fun i => (hvd i).trans ((hs _).trans inter_subset_left)
  · intro p
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hwc.symm ▸ mem_univ p : p ∈ ⋃ i, W i)
    exact ⟨i,interior_maximal subset_closure (hwo i) hi⟩
  · exact fun i => (hvd i).trans ((hs _).trans inter_subset_right)

theorem adapted (n : ℕ) (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R n) M]
    (W : M → Set M) (ho : ∀ y, IsOpen (W y)) (hw : ∀ y, y ∈ W y) :
    ∃ (E : Cover n M) (u : ℕ → M), ∀ i, E.L i ⊆ W (u i) := by
  obtain ⟨E,u,_,he⟩ := adapted_chart n M W ho hw
  exact ⟨E,u,he⟩

/-- The extra target neighborhood prevents a perturbation from entering an
unchecked target compact. All nearby active chart pairs get a task. -/
structure Plan (C : Cover n M) (D : Cover q N) (f : M → N) where
  src : ℕ → ℕ
  dst : ℕ → ℕ
  K : ℕ → Set M
  L : ℕ → Set M
  V : ℕ → Set N
  compact : ∀ i, IsCompact (K i)
  large : ∀ i, IsCompact (L i)
  nested : ∀ i, K i ⊆ interior (L i)
  source : ∀ i, L i ⊆ (C.chart (src i)).val.source
  target : ∀ i, V i ⊆ (D.chart (dst i)).val.source
  opened : ∀ i, IsOpen (V i)
  fits : ∀ i, MapsTo f (L i) (V i)
  localFinite : LocallyFinite L
  enough : ∀ g : M → N, (∀ i, MapsTo g (L i) (V i)) →
    ∀ a b x, x ∈ C.K a → g x ∈ D.K b → ∃ i, src i = a ∧ dst i = b ∧ x ∈ K i

variable (P : Plan C D f)

def Plan.ready (O : ℕ → Set (Tower n k (R q))) (g : M → N) (i : ℕ) :=
  ∀ x ∈ P.K i, atPoint k g (C.chart (P.src i)) (D.chart (P.dst i)) x ∈ O (P.dst i)

theorem Plan.suffices_all (hg : Smooth n q g) (hv : ∀ i, MapsTo g (P.L i) (P.V i))
    (hr : ∀ i, P.ready O g i) : g ∈ classOf C D O := by
  refine ⟨hg,fun a b y ha hb => ?_⟩
  obtain ⟨i,rfl,rfl,hi⟩ := P.enough g hv a b y ha hb
  exact hr i y hi

end Gromov.Curved.Atlas
end
