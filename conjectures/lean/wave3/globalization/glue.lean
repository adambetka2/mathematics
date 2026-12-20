module
public import wave3.globalization.algebra
@[expose] public section
noncomputable section
namespace Wave3.Global
open scoped ContDiff Manifold
open Set Filter Topology
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {p : ℕ}

lemma extend {K U : Set M} (hK : IsClosed K) (hU : IsOpen U) (sub : K ⊆ U)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ F ∧ ∀ x ∈ K, F =ᶠ[𝓝 x] f := by
  obtain ⟨b,hb,hb',_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := ⊤)
    hU.isClosed_compl hK (Set.disjoint_left.mpr fun _ h hK => h (sub hK))
  refine ⟨fun x => b x • f x,fun x => ?_,fun x hx => ?_⟩
  · by_cases hx : x ∈ U
    · exact (b.contMDiff x).smul (hf.contMDiffAt (hU.mem_nhds hx))
    · apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hb.filter_mono (nhds_le_nhdsSet (show x ∈ Uᶜ from hx))] with y hy
      simp [hy]
  · filter_upwards [hb'.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [hy]

theorem glue {g : TM I M → ℝ} (hp : 2 ≤ p) (h : Tensor I p g) :
    g ∈ powers (forms I M) p := by
  classical
  choose U ho hx m a z ha hz he using h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  have cover : (univ : Set M) ⊆ ⋃ i : ↥s, U i := by
    intro x h
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hs h)
    obtain ⟨hsi,hx'⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hsi⟩,hx'⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i : ↥s => U i) (fun i => ho i) cover
  have eq : g = ∑ i : ↥s, (fun w : TM I M => ρ i w.1 * g w) := by
    funext w
    have e := ρ.sum_eq_one (mem_univ w.1)
    rw [finsum_eq_sum_of_fintype] at e
    rw [Finset.sum_apply,← Finset.sum_mul,e,one_mul]
  rw [eq]
  apply Submodule.sum_mem
  intro i _
  choose Z hZ eZ using fun j k =>
    extend (isClosed_tsupport (ρ i)) (ho i) (hρ i) (hz i j k)
  have e : (fun w : TM I M => ρ i w.1 * g w) =
      ∑ j, (fun w : TM I M => (ρ i w.1 * a i j w.1) * ∏ k, d I (Z j k) w) := by
    funext w
    rw [Finset.sum_apply]
    by_cases hw : ρ i w.1 = 0
    · simp [hw]
    have hi : w.1 ∈ tsupport (ρ i) := subset_closure hw
    rw [he i _ (hρ i hi) w.2,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc]
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    have de := (eZ j k w.1 hi).mfderiv_eq (I := I) (I' := 𝓘(ℝ))
    unfold d mvfderiv
    rw [de]
    rfl
  rw [e]
  apply Submodule.sum_mem
  intro j _
  refine module_mul (a := fun x => ρ i x * a i j x) hp ?_ (monomial _ (hZ j))
  exact ρ.contMDiff_smul (i := i) (g := a i j)
    (fun x h => (ha i j).contMDiffAt ((ho i).mem_nhds (hρ i h)))
end Wave3.Global
