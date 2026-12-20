module
public import wave3.differential_waring.continuity
public import wave3.differential_waring.motion
@[expose] public section
noncomputable section
namespace Wave3.Waring.Patch
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact Gromov.Targets
open TopologicalSpace Topology Set Filter Function Strata Matrix
open scoped ContDiff Manifold
variable {n m p : ℕ} {M ι : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
variable (b : SmoothBumpCovering ι 𝓘(ℝ,R n) M)
variable [T2Space M] [IsManifold 𝓘(ℝ,R n) ∞ M]
local notation "I" => 𝓘(ℝ,R n)

def good (p : ℕ) (i : ι) (K : Set M) : Set (Family ι n (symDim n p + n)) :=
  {A | ∀ y ∈ K, Function.Surjective (Formal.powers p (fun j =>
      gradient (z b A j) (b.c i) (chartAt (R n) (b.c i) y))).mulVec}

set_option maxHeartbeats 1300000 in
lemma open_good (p : ℕ) (i : ι) (K : Set M) (hc : IsCompact K)
    (hk : ∀ y ∈ K, b i =ᶠ[𝓝 y] 1) : IsOpen (good b p i K) := by
  classical
  let m := symDim n p+n
  let c := chartAt (R n) (b.c i)
  have ht (y : K) : y.val ∈ c.source := b.mem_chartAt_source_of_eq_one (hk y y.property).eq_of_nhds
  let g (q : Family ι n m × K) (j : Fin m) :=
    gradient (z b q.1 j) (b.c i) (c q.2)
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun q => ?_
    have he : ContinuousAt (fun q : Family ι n m × K => (q.1,c q.2)) q :=
      continuousAt_fst.prodMk ((c.continuousAt (ht q.2)).tendsto.comp
        (continuous_subtypeVal.comp continuous_snd).continuousAt.tendsto)
    have hg := continuous_grad b (b.c i) (c q.2) (c.map_source (ht q.2)) q.1
    have hh := hg.tendsto.comp he.tendsto
    exact hh
  let B (q : Family ι n m × K) := Formal.powers p (g q)
  have hB : Continuous B := by
    apply continuous_matrix
    intro s j
    change Continuous (fun q => ∏ l, g q j (repT s l))
    fun_prop
  let S := {q | (B q * (B q)ᵀ).det = 0}
  have cl : IsClosed S := isClosed_eq (hB.matrix_mul hB.matrix_transpose).matrix_det continuous_const
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  suffices good b p i K = (Prod.fst '' S)ᶜ by
    rw [this]
    exact (isClosedMap_fst_of_compactSpace _ cl).isOpen_compl
  ext A
  constructor
  · intro h
    rintro ⟨⟨A,y⟩,he,rfl⟩
    exact (Formal.gram (h y y.property)).ne_zero he
  · intro h y hy
    let D := B (A,⟨y,hy⟩)
    have hd : (D * Dᵀ).det ≠ 0 := fun he => h ⟨(A,⟨y,hy⟩),he,rfl⟩
    intro w
    refine ⟨Dᵀ *ᵥ ((D * Dᵀ)⁻¹ *ᵥ w),?_⟩
    change D *ᵥ _ = _
    rw [mulVec_mulVec,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]

lemma dense_good (hn : 0 < n) (p : ℕ) (i : ι) (K : Set M)
    (hk : ∀ y ∈ K, b i =ᶠ[𝓝 y] 1) : Dense (good b p i K) := by
  classical
  rw [dense_iff_inter_open]
  rintro U hu ⟨A,hA⟩
  let m := symDim n p+n
  let c := chartAt (R n) (b.c i)
  let f (V : Param n m) := A + Pi.single i V
  have hf : Continuous f := by
    apply continuous_const.add
    apply continuous_pi
    intro l
    by_cases h : l=i
    · simp [h];exact continuous_id
    · simp [Pi.single_eq_of_ne h];exact continuous_const
  have hzero : (0 : Param n m) ∈ f ⁻¹' U := by simpa [f] using hA
  let u : R n → Param n m := fun x j => gradient (z b A j) (b.c i) x
  have hs : ∀ x ∈ c '' K, ContDiffAt ℝ ∞ u x := by
    rintro _ ⟨y,hy,rfl⟩
    have hc : y ∈ c.source := b.mem_chartAt_source_of_eq_one (hk y hy).eq_of_nhds
    exact contDiffAt_pi.mpr fun j => grad_ok (z_ok b A j) (c.map_source hc)
  obtain ⟨V,hV,hv⟩ := (perturb hn p u (c '' K) hs).inter_open_nonempty _ (hu.preimage hf) ⟨0,hzero⟩
  refine ⟨f V,hV,fun y hy => ?_⟩
  have eq : (fun j => gradient (z b (f V) j) (b.c i) (c y)) = u (c y) + V :=
    funext (move b A i V y (hk y hy))
  change Function.Surjective (Formal.powers p (fun j => gradient (z b (f V) j) (b.c i) (c y))).mulVec
  rw [eq]
  exact hv (c y) (mem_image_of_mem c hy)

end Wave3.Waring.Patch
