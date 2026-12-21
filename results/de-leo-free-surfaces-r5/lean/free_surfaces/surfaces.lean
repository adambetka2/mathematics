module
public import free_surfaces.connected_manifold

@[expose] public section
noncomputable section

namespace Wave3.FreeSurfaces

open scoped ContDiff Manifold
open Filter Topology Set

local notation "I" => 𝓘(ℝ, Plane)

/-!
# Complete Concrete Classification Realizations and Unconditional Free Embeddings

Using the concrete base surfaces `S2`, `RP2`, `T2` from `free_surfaces.models` and the general
smooth connected-sum manifold `ConnSum M N` with `connSum_sumCharts` from
`free_surfaces.connected_manifold`, we construct concrete compact Hausdorff `C^∞` 2-manifolds for:
1. General connected sums `ConnSum M N` (preserving `Model` and yielding `FreeEmbedding`),
2. The Klein bottle `KleinBottle := ConnSum RP2 RP2`,
3. Every closed orientable surface `OrientableSurface g` (`Σ_g` for all `g : ℕ`),
4. Every closed non-orientable surface `NonOrientableSurface k` (`#_{k+1} ℝP²` for all `k : ℕ`),
5. Arbitrary finite disjoint unions `DisjointUnion N` and `SurfaceUnion spec` of closed orientable
   and non-orientable surfaces (including the empty 2-manifold when `m = 0`),

and prove unconditionally that every one of them satisfies `Model` (for connected surfaces) or
`Presented` (for finite disjoint unions) and admits a smooth `FreeEmbedding` into `V = ℝ⁵`.
-/

/-! ### 1. Connected sums and the Klein bottle -/

/-- The smooth connected sum of two connected compact-ready `Model` surfaces with `HasFlip`
satisfies `Model`. -/
theorem connSum_model (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [Nonempty M] [Nonempty N]
    [ChartedSpace Plane M] [ChartedSpace Plane N]
    [IsManifold I ∞ M] [IsManifold I ∞ N]
    [ConnectedSpace M] [ConnectedSpace N] [HasFlip M] [HasFlip N]
    (hM : Model M) (hN : Model N) : Model (ConnSum M N) :=
  Model.sum hM hN (connSum_sumCharts M N)

/-- Unconditional free embedding of the smooth connected sum `ConnSum M N` into `ℝ⁵`. -/
theorem connSum_free_embedding (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [CompactSpace M] [CompactSpace N] [T2Space M] [T2Space N] [Nonempty M] [Nonempty N]
    [ChartedSpace Plane M] [ChartedSpace Plane N]
    [IsManifold I ∞ M] [IsManifold I ∞ N]
    [ConnectedSpace M] [ConnectedSpace N] [HasFlip M] [HasFlip N]
    (hM : Model M) (hN : Model N) : ∃ f : ConnSum M N → V, FreeEmbedding f :=
  model_embedding (connSum_model M N hM hN)

/-- Concrete smooth Klein bottle realized as the connected sum `ℝP² # ℝP²`. -/
abbrev KleinBottle : Type := ConnSum RP2 RP2

theorem kleinBottle_model : Model KleinBottle :=
  connSum_model RP2 RP2 rp2_model rp2_model

theorem kleinBottle_free_embedding : ∃ f : KleinBottle → V, FreeEmbedding f :=
  model_embedding kleinBottle_model

/-! ### 2. Bundled closed connected smooth surfaces and the full classification list -/

/-- A bundled concrete compact connected Hausdorff `C^∞` surface satisfying `Model` and `HasFlip`. -/
structure ClosedSurface where
  Carrier : Type
  top : TopologicalSpace Carrier
  compact : CompactSpace Carrier
  t2 : T2Space Carrier
  nonempty : Nonempty Carrier
  connected : ConnectedSpace Carrier
  charted : ChartedSpace Plane Carrier
  manifold : IsManifold I ∞ Carrier
  hasFlip : HasFlip Carrier
  model : Model Carrier

attribute [instance] ClosedSurface.top ClosedSurface.compact ClosedSurface.t2
  ClosedSurface.nonempty ClosedSurface.connected ClosedSurface.charted
  ClosedSurface.manifold ClosedSurface.hasFlip

/-- Bundled concrete 2-sphere `S²`. -/
def s2Surface : ClosedSurface where
  Carrier := S2
  top := inferInstance
  compact := inferInstance
  t2 := inferInstance
  nonempty := inferInstance
  connected := inferInstance
  charted := inferInstance
  manifold := inferInstance
  hasFlip := inferInstance
  model := s2_model

/-- Bundled concrete real projective plane `ℝP²`. -/
def rp2Surface : ClosedSurface where
  Carrier := RP2
  top := inferInstance
  compact := inferInstance
  t2 := inferInstance
  nonempty := inferInstance
  connected := inferInstance
  charted := inferInstance
  manifold := inferInstance
  hasFlip := inferInstance
  model := rp2_model

/-- Bundled concrete 2-torus `T²`. -/
def t2Surface : ClosedSurface where
  Carrier := T2
  top := inferInstance
  compact := inferInstance
  t2 := inferInstance
  nonempty := inferInstance
  connected := inferInstance
  charted := inferInstance
  manifold := inferInstance
  hasFlip := inferInstance
  model := t2_model

/-- Smooth connected sum of two bundled closed surfaces. -/
def connSumSurface (A B : ClosedSurface) : ClosedSurface where
  Carrier := ConnSum A.Carrier B.Carrier
  top := inferInstance
  compact := inferInstance
  t2 := inferInstance
  nonempty := inferInstance
  connected := inferInstance
  charted := inferInstance
  manifold := inferInstance
  hasFlip := inferInstance
  model := connSum_model A.Carrier B.Carrier A.model B.model

/-- Recursive family of bundled closed orientable surfaces `Σ_g` (`g : ℕ`). -/
def orientableClosedSurface : ℕ → ClosedSurface
  | 0 => s2Surface
  | 1 => t2Surface
  | g + 2 => connSumSurface (orientableClosedSurface (g + 1)) t2Surface

/-- Recursive family of bundled closed non-orientable surfaces `#_{k+1} ℝP²` (`k : ℕ`). -/
def nonOrientableClosedSurface : ℕ → ClosedSurface
  | 0 => rp2Surface
  | k + 1 => connSumSurface (nonOrientableClosedSurface k) rp2Surface

/-- Concrete smooth closed orientable surface `Σ_g` of genus `g : ℕ`:
`Σ_0 = S²`, `Σ_1 = T²`, `Σ_{g+2} = Σ_{g+1} # T²`. -/
def OrientableSurface (g : ℕ) : Type := (orientableClosedSurface g).Carrier

instance (g : ℕ) : TopologicalSpace (OrientableSurface g) := (orientableClosedSurface g).top
instance (g : ℕ) : CompactSpace (OrientableSurface g) := (orientableClosedSurface g).compact
instance (g : ℕ) : T2Space (OrientableSurface g) := (orientableClosedSurface g).t2
instance (g : ℕ) : Nonempty (OrientableSurface g) := (orientableClosedSurface g).nonempty
instance (g : ℕ) : ConnectedSpace (OrientableSurface g) := (orientableClosedSurface g).connected
instance (g : ℕ) : ChartedSpace Plane (OrientableSurface g) := (orientableClosedSurface g).charted
instance (g : ℕ) : IsManifold I ∞ (OrientableSurface g) := (orientableClosedSurface g).manifold
instance (g : ℕ) : HasFlip (OrientableSurface g) := (orientableClosedSurface g).hasFlip

theorem orientableSurface_model (g : ℕ) : Model (OrientableSurface g) :=
  (orientableClosedSurface g).model

theorem orientableSurface_free_embedding (g : ℕ) :
    ∃ f : OrientableSurface g → V, FreeEmbedding f :=
  model_embedding (orientableSurface_model g)

/-- Concrete smooth closed non-orientable surface `N_{k+1} = #_{k+1} ℝP²` for `k : ℕ`:
`k = 0 ↦ ℝP²`, `k = 1 ↦ ℝP² # ℝP² = KleinBottle`, `k + 1 ↦ N_{k+1} # ℝP²`. -/
def NonOrientableSurface (k : ℕ) : Type := (nonOrientableClosedSurface k).Carrier

instance (k : ℕ) : TopologicalSpace (NonOrientableSurface k) := (nonOrientableClosedSurface k).top
instance (k : ℕ) : CompactSpace (NonOrientableSurface k) := (nonOrientableClosedSurface k).compact
instance (k : ℕ) : T2Space (NonOrientableSurface k) := (nonOrientableClosedSurface k).t2
instance (k : ℕ) : Nonempty (NonOrientableSurface k) := (nonOrientableClosedSurface k).nonempty
instance (k : ℕ) : ConnectedSpace (NonOrientableSurface k) := (nonOrientableClosedSurface k).connected
instance (k : ℕ) : ChartedSpace Plane (NonOrientableSurface k) := (nonOrientableClosedSurface k).charted
instance (k : ℕ) : IsManifold I ∞ (NonOrientableSurface k) := (nonOrientableClosedSurface k).manifold
instance (k : ℕ) : HasFlip (NonOrientableSurface k) := (nonOrientableClosedSurface k).hasFlip

theorem nonOrientableSurface_model (k : ℕ) : Model (NonOrientableSurface k) :=
  (nonOrientableClosedSurface k).model

theorem nonOrientableSurface_free_embedding (k : ℕ) :
    ∃ f : NonOrientableSurface k → V, FreeEmbedding f :=
  model_embedding (nonOrientableSurface_model k)

/-! ### 3. General smooth disjoint unions of surfaces -/

/-- Concrete smooth disjoint union `∐ i : ι, N i` of a family of smooth surfaces. -/
def DisjointUnion {ι : Type} (N : ι → Type) : Type := Σ i : ι, N i

section DisjointUnion

variable {ι : Type} (N : ι → Type) [∀ i, TopologicalSpace (N i)]

instance : TopologicalSpace (DisjointUnion N) :=
  inferInstanceAs (TopologicalSpace (Σ i : ι, N i))

instance [Finite ι] [∀ i, CompactSpace (N i)] : CompactSpace (DisjointUnion N) :=
  inferInstanceAs (CompactSpace (Σ i : ι, N i))

instance [∀ i, T2Space (N i)] : T2Space (DisjointUnion N) :=
  inferInstanceAs (T2Space (Σ i : ι, N i))

/-- Open embedding of `↥(univ : Set (N i))` into `DisjointUnion N`. -/
def sigmaEmb (i : ι) : ↥(Set.univ : Set (N i)) → DisjointUnion N :=
  fun x => ⟨i, x.1⟩

lemma sigmaEmb_isOpenEmbedding (i : ι) : Topology.IsOpenEmbedding (sigmaEmb N i) :=
  Topology.IsOpenEmbedding.sigmaMk.comp isOpen_univ.isOpenEmbedding_subtypeVal

/-- Push a chart of `N i` forward into `DisjointUnion N`. -/
def pushSigmaChart (i : ι) (y₀ : N i) (c : Chart (N i)) : Chart (DisjointUnion N) :=
  pushOpenChart Set.univ isOpen_univ (sigmaEmb N i) (sigmaEmb_isOpenEmbedding N i) ⟨i, y₀⟩ c

lemma pushSigmaChart_apply_mk {i : ι} {y₀ : N i} {c : Chart (N i)} {y : N i} (hy : y ∈ c.source) :
    pushSigmaChart N i y₀ c ⟨i, y⟩ = c y :=
  pushOpenChart_apply_mk (x := ⟨y, trivial⟩) hy

lemma pushSigmaChart_symm_apply {i : ι} {y₀ : N i} {c : Chart (N i)} {z : Plane}
    (hz : z ∈ c.target) :
    (pushSigmaChart N i y₀ c).symm z = ⟨i, c.symm z⟩ :=
  pushOpenChart_symm_apply (U := Set.univ) ⟨hz, trivial⟩

variable [∀ i, ChartedSpace Plane (N i)]

instance : ChartedSpace Plane (DisjointUnion N) where
  atlas := {e | ∃ (i : ι) (y₀ : N i) (c : Chart (N i)),
    c ∈ atlas Plane (N i) ∧ e = pushSigmaChart N i y₀ c}
  chartAt s := pushSigmaChart N s.1 s.2 (chartAt Plane s.2)
  mem_chart_source s :=
    ⟨⟨s.2, trivial⟩, mem_chart_source Plane s.2, rfl⟩
  chart_mem_atlas s :=
    ⟨s.1, s.2, chartAt Plane s.2, chart_mem_atlas Plane s.2, rfl⟩

variable [∀ i, IsManifold I ∞ (N i)]

omit [∀ i, IsManifold I ∞ (N i)] in
lemma contDiffOn_pushSigmaChart {i₁ i₂ : ι} {y₁ : N i₁} {y₂ : N i₂}
    {c₁ : Chart (N i₁)} {c₂ : Chart (N i₂)}
    (hc₁ : c₁ ∈ IsManifold.maximalAtlas I ∞ (N i₁))
    (hc₂ : c₂ ∈ IsManifold.maximalAtlas I ∞ (N i₂)) :
    ContDiffOn ℝ ∞ ((pushSigmaChart N i₂ y₂ c₂) ∘ (pushSigmaChart N i₁ y₁ c₁).symm)
      ((pushSigmaChart N i₁ y₁ c₁).symm ≫ₕ pushSigmaChart N i₂ y₂ c₂).source := by
  intro z hz
  have hz1 : z ∈ c₁.target := hz.1.1
  have hz2 : (pushSigmaChart N i₁ y₁ c₁).symm z ∈ (pushSigmaChart N i₂ y₂ c₂).source := hz.2
  rw [pushSigmaChart_symm_apply N hz1] at hz2
  obtain ⟨x, hxsrc, hxeq⟩ := hz2
  have hi : i₂ = i₁ := congrArg Sigma.fst hxeq
  subst hi
  have hxe : x = ⟨c₁.symm z, trivial⟩ := (sigmaEmb_isOpenEmbedding N i₂).injective hxeq
  have hmem2 : c₁.symm z ∈ c₂.source := by simpa [hxe] using hxsrc
  have hcd : ContDiffAt ℝ ∞ (c₂ ∘ c₁.symm) z :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas hc₂ hmem2).comp z
        (contMDiffAt_symm_of_mem_maximalAtlas hc₁ hz1))
  refine (hcd.contDiffWithinAt).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds
      (((pushSigmaChart N i₂ y₁ c₁).symm ≫ₕ pushSigmaChart N i₂ y₂ c₂).open_source.mem_nhds hz)]
      with w hw
    have hw1 : w ∈ c₁.target := hw.1.1
    have hw2 : (pushSigmaChart N i₂ y₁ c₁).symm w ∈ (pushSigmaChart N i₂ y₂ c₂).source := hw.2
    simp only [Function.comp_apply]
    rw [pushSigmaChart_symm_apply N hw1] at hw2 ⊢
    obtain ⟨x', hx'src, hx'eq⟩ := hw2
    have hx'e : x' = ⟨c₁.symm w, trivial⟩ := (sigmaEmb_isOpenEmbedding N i₂).injective hx'eq
    have hmem2' : c₁.symm w ∈ c₂.source := by simpa [hx'e] using hx'src
    exact pushSigmaChart_apply_mk N hmem2'
  · change pushSigmaChart N i₂ y₂ c₂ ((pushSigmaChart N i₂ y₁ c₁).symm z) = c₂ (c₁.symm z)
    rw [pushSigmaChart_symm_apply N hz1]
    exact pushSigmaChart_apply_mk N hmem2

instance : IsManifold I ∞ (DisjointUnion N) := by
  refine isManifold_of_contDiffOn I ∞ (DisjointUnion N) ?_
  intro e₁ e₂ he₁ he₂
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, preimage_id_eq, range_id,
    inter_univ, Function.comp_id, Function.id_comp]
  rcases he₁ with ⟨i₁, y₁, c₁, hc₁, rfl⟩
  rcases he₂ with ⟨i₂, y₂, c₂, hc₂, rfl⟩
  exact contDiffOn_pushSigmaChart N (IsManifold.subset_maximalAtlas hc₁)
    (IsManifold.subset_maximalAtlas hc₂)

lemma pushSigmaChart_mem_maximalAtlas {i : ι} {y₀ : N i} {d : Chart (N i)}
    (hd : d ∈ IsManifold.maximalAtlas I ∞ (N i)) :
    pushSigmaChart N i y₀ d ∈ IsManifold.maximalAtlas I ∞ (DisjointUnion N) := by
  apply mem_maximalAtlas_of_contDiffOn
  · rintro _ ⟨j, y₁, c, hc, rfl⟩
    exact contDiffOn_pushSigmaChart N (IsManifold.subset_maximalAtlas hc) hd
  · rintro _ ⟨j, y₁, c, hc, rfl⟩
    exact contDiffOn_pushSigmaChart N hd (IsManifold.subset_maximalAtlas hc)

/-- Any disjoint union of smooth `Model` surfaces is `Presented`. -/
theorem disjointUnion_presented (hN : ∀ i, Model (N i)) :
    Presented (DisjointUnion N) := by
  refine ⟨ι, N, inferInstance, inferInstance, id, hN, ?_⟩
  rintro ⟨i, y⟩
  refine ⟨i, y, fun d hd hy => ?_⟩
  refine ⟨pushSigmaChart N i y d, pushSigmaChart_mem_maximalAtlas N hd,
    ⟨⟨y, trivial⟩, hy, rfl⟩, pushSigmaChart_apply_mk N hy, ?_⟩
  rw [pushSigmaChart_apply_mk N hy]
  filter_upwards [d.open_target.mem_nhds (d.map_source hy)] with z hz
  exact pushSigmaChart_symm_apply N hz

/-- Unconditional free embedding into `ℝ⁵` of any finite disjoint union of compact Hausdorff
`C^∞` `Model` surfaces. -/
theorem disjointUnion_free_embedding [Finite ι] [∀ i, CompactSpace (N i)] [∀ i, T2Space (N i)]
    (hN : ∀ i, Model (N i)) :
    ∃ f : DisjointUnion N → V, FreeEmbedding f :=
  presented_embedding (disjointUnion_presented N hN)

end DisjointUnion

/-! ### 4. Arbitrary finite disjoint unions of orientable and non-orientable closed surfaces -/

/-- A single connected component in the closed surface classification:
`Sum.inl g` represents the orientable surface `Σ_g` of genus `g : ℕ`, and
`Sum.inr k` represents the non-orientable surface `#_{k+1} ℝP²` (`k : ℕ`). -/
def componentClosedSurface : ℕ ⊕ ℕ → ClosedSurface
  | .inl g => orientableClosedSurface g
  | .inr k => nonOrientableClosedSurface k

/-- Underlying smooth surface type for a component specification `ℕ ⊕ ℕ`. -/
def ComponentSurface (s : ℕ ⊕ ℕ) : Type := (componentClosedSurface s).Carrier

instance (s : ℕ ⊕ ℕ) : TopologicalSpace (ComponentSurface s) := (componentClosedSurface s).top
instance (s : ℕ ⊕ ℕ) : CompactSpace (ComponentSurface s) := (componentClosedSurface s).compact
instance (s : ℕ ⊕ ℕ) : T2Space (ComponentSurface s) := (componentClosedSurface s).t2
instance (s : ℕ ⊕ ℕ) : Nonempty (ComponentSurface s) := (componentClosedSurface s).nonempty
instance (s : ℕ ⊕ ℕ) : ConnectedSpace (ComponentSurface s) := (componentClosedSurface s).connected
instance (s : ℕ ⊕ ℕ) : ChartedSpace Plane (ComponentSurface s) := (componentClosedSurface s).charted
instance (s : ℕ ⊕ ℕ) : IsManifold I ∞ (ComponentSurface s) := (componentClosedSurface s).manifold
instance (s : ℕ ⊕ ℕ) : HasFlip (ComponentSurface s) := (componentClosedSurface s).hasFlip

theorem componentSurface_model (s : ℕ ⊕ ℕ) : Model (ComponentSurface s) :=
  (componentClosedSurface s).model

/-- Arbitrary finite disjoint union of concrete closed orientable (`Σ_g`) and non-orientable
(`#_{k+1} ℝP²`) smooth surfaces indexed by `Fin m` (including `m = 0`). -/
abbrev SurfaceUnion {m : ℕ} (spec : Fin m → ℕ ⊕ ℕ) : Type :=
  DisjointUnion (fun i : Fin m => ComponentSurface (spec i))

theorem surfaceUnion_presented {m : ℕ} (spec : Fin m → ℕ ⊕ ℕ) :
    Presented (SurfaceUnion spec) :=
  disjointUnion_presented (fun i : Fin m => ComponentSurface (spec i))
    (fun i => componentSurface_model (spec i))

theorem surfaceUnion_free_embedding {m : ℕ} (spec : Fin m → ℕ ⊕ ℕ) :
    ∃ f : SurfaceUnion spec → V, FreeEmbedding f :=
  presented_embedding (surfaceUnion_presented spec)

end Wave3.FreeSurfaces
