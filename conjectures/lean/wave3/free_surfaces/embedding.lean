module
public import wave3.free_surfaces.stability
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]

variable [CompactSpace M] [IsManifold 𝓘(ℝ,Plane) ∞ M] {f : M → V}
set_option maxHeartbeats 500000 in
theorem separate (hf : Free f) {t : M → ℝ} (ht : ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) ∞ t) :
    ∃ g : M → V, Free g ∧ ∀ x y, g x = g y → f x = f y ∧ t x = t y := by
  classical
  let c := chartAt Plane (M := M)
  have hc (x : M) : c x ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ M :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas _ _)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x : M => (c x).source)
    (fun x => (c x).open_source) (fun x _ => mem_iUnion.mpr ⟨x,mem_chart_source Plane x⟩)
  let O (i j : s) := {z : Plane × Plane | z.1 ∈ (c i).target ∧ z.2 ∈ (c j).target ∧
    t ((c j).symm z.2) ≠ t ((c i).symm z.1)}
  let Φ (i j : s) (z : Plane × Plane) :=
    (t ((c j).symm z.2) - t ((c i).symm z.1))⁻¹ • (f ((c i).symm z.1) - f ((c j).symm z.2))
  let B := ⋃ i : s, ⋃ j : s, Φ i j '' O i j
  have hd : Dense Bᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    unfold B
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (b := (↑(4 : ℕ) : ENNReal)) (iSup_le fun i => ?_) ?_
    · rw [dimH_iUnion]
      apply iSup_le
      intro j
      have ha : DifferentiableOn ℝ (Φ i j) (O i j) := by
        intro z hz
        have h1 := ((patch ht (hc i) hz.1).differentiableAt (by simp)).comp z differentiableAt_fst
        have h2 := ((patch ht (hc j) hz.2.1).differentiableAt (by simp)).comp z differentiableAt_snd
        have h3 := ((patch hf.1 (hc i) hz.1).differentiableAt (by simp)).comp z differentiableAt_fst
        have h4 := ((patch hf.1 (hc j) hz.2.1).differentiableAt (by simp)).comp z differentiableAt_snd
        exact (((h2.sub h1).inv (sub_ne_zero.mpr hz.2.2)).smul (h3.sub h4)).differentiableWithinAt
      refine ha.dimH_image_le.trans ((dimH_mono (subset_univ _)).trans ?_)
      rw [Real.dimH_univ_eq_finrank]
      simp [Plane,finrank_prod]
    · norm_num [V]
  obtain ⟨v,hv,hg⟩ := hd.inter_nhds_nonempty (stable hf ht)
  refine ⟨shift f t v,hg,fun x y h => ?_⟩
  unfold shift at h
  have he : t x = t y := by
    by_contra hn
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    obtain ⟨j,hj,hy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    apply hv
    refine mem_iUnion₂.mpr ⟨⟨i,hi⟩,⟨j,hj⟩,((c i) x,(c j) y),?_,?_⟩
    · exact ⟨(c i).map_source hx,(c j).map_source hy,by
        simpa only [(c i).left_inv hx,(c j).left_inv hy] using (Ne.symm hn)⟩
    · simp only [Φ,(c i).left_inv hx,(c j).left_inv hy]
      rw [show f x - f y = (t y - t x) • v by rw [sub_smul]; exact sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _)),
        inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm hn))]
  exact ⟨add_right_cancel (he ▸ h),he⟩

theorem embed [T2Space M] (hf : Free f) : ∃ g : M → V, FreeEmbedding g := by
  classical
  obtain ⟨n,e,he,hinj,_⟩ := exists_embedding_euclidean_of_compact (M := M) (I := 𝓘(ℝ, Plane))
  have aux (s : Finset (Fin n)) :
      ∃ g : M → V, Free g ∧ ∀ x y, g x = g y → ∀ i ∈ s, e x i = e y i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨f,hf,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨g,hg,h⟩ := ih
      have hi : ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) ∞ (fun x => e x i) :=
        (EuclideanSpace.proj i).contDiff.contMDiff.comp he
      obtain ⟨g',hg',hs⟩ := separate hg hi
      refine ⟨g',hg',fun x y hxy j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hs x y hxy).2
      · exact h x y (hs x y hxy).1 j hj
  obtain ⟨g,hg,h⟩ := aux Finset.univ
  refine ⟨g,hg,(hg.1.continuous.isClosedEmbedding fun x y hxy => hinj.injective ?_).isEmbedding⟩
  exact PiLp.ext fun i => h x y hxy i (Finset.mem_univ _)
end Wave3.FreeSurfaces
