module
public import wave3.multiplicity.assembly
@[expose] public section
noncomputable section
namespace Wave3.Multiplicity
open scoped ContDiff Manifold
open Set Filter Topology Gromov Gromov.Targets Gromov.Lifting Gromov.Freedom
open Gromov.Nash Gromov.Patching Gromov.Unification
variable {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  {C : Cover n M} {S : Machine n q k} {X : M → R q}

theorem embedded {Y : Box → M → R q} (h : Maps n univ Y)
    (hs : ∀ u v, Motion (Y u) (Y v) → u = v) : IsEmbedding Y := by
  have hc : Continuous Y := by
    apply continuous_pi
    intro p
    let d : Chart n M := ⟨chartAt (R n) p,chart_mem_atlas _ _⟩
    have hp : p ∈ d.val.source := mem_chart_source _ _
    apply continuous_iff_continuousAt.mpr
    intro u
    have hh := JointAt.zero.mp ((h d _ (d.val.map_source hp) trivial u).joint 0)
    have he := hh.comp (f := fun t : Box => (t,d.val p))
      (continuous_id.prodMk continuous_const).continuousAt
    simpa [Function.comp_def,Function.uncurry,localMap,d.val.left_inv hp] using he
  refine (hc.isClosedEmbedding ?_).isEmbedding
  intro u v he
  apply hs
  refine ⟨1,0,by simp,fun z => ?_⟩
  simp [he]

variable [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℝ,R n) ∞ M]

theorem infiniteMany (hq : 0 < q) (hl : Lifts C S) (hx : X ∈ ClassOf C S) :
    InfiniteMany n X := by
  classical
  rintro D hd ⟨p,hp⟩ ⟨a,ha⟩
  let d : Chart n M := ⟨chartAt (R n) p,chart_mem_atlas _ _⟩
  have hp' : p ∈ d.val.source := mem_chart_source _ _
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  obtain ⟨K,hK,hi,hsub⟩ := exists_compact_subset (hd.inter d.val.open_source) ⟨hp,hp'⟩
  have hinf : (interior K).Infinite := by
    intro hf
    have hu := IsClopen.eq_univ (s := interior K) ⟨hf.isClosed,isOpen_interior⟩ ⟨p,hi⟩
    exact ha (hsub (interior_subset (hu.symm ▸ mem_univ a))).1
  let : Infinite (interior K) := hinf.to_subtype
  obtain ⟨A,hai,hao,had⟩ := exists_seq_infinite_isOpen_pairwise_disjoint (interior K)
  let U := fun i => Subtype.val '' A i
  have hu (i) : U i ⊆ K := by
    rintro _ ⟨y,_,rfl⟩
    exact interior_subset y.property
  have hop (i) : IsOpen (U i) := isOpen_interior.isOpenMap_subtypeVal _ (hao i)
  have dis : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨y,hy,rfl⟩ ⟨z,hz,he⟩
    exact Set.disjoint_left.mp (had hij) hy ((Subtype.ext he : z = y) ▸ hz)
  have hkd := hsub.trans inter_subset_right
  exact assemble hq hx.1 hK (hsub.trans inter_subset_left) hkd ha hu dis
    (fun i => (patch hl hx (hop i) ((hai i).nonempty.image _) ((hu i).trans hkd) a).some)

theorem gromov77 [SecondCountableTopology M] (hn : 0 < n) (hq : slots n < q) :
    Typically n (InfiniteMany (M := M) (q := q) n) := by
  obtain ⟨_,_,_,hu,_,hl,_,_⟩ := flexible (M := M) hn hq
  refine ⟨_,⟨hu.1,?_,fun X hX => hu.2.2 X hX.1⟩,
    fun _ hf => infiniteMany (Nat.zero_le _ |>.trans_lt hq) hl hf⟩
  intro X hX
  obtain ⟨w,hw⟩ := hu.2.1 X hX
  exact ⟨w,fun Y hY => hw Y hY.1⟩
end Wave3.Multiplicity
