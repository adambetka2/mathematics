module

public import MassGap.VolumeGap.Statement
public import MassGap.VolumeGap.TransferKernel
public import MassGap.RigidityStep.Operator
public import MassGap.ThermalBridge.Crossing
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Real MeasureTheory Set Filter Topology
open scoped BigOperators Classical RealInnerProductSpace
open Gromov.Quantum.Thermal Gromov.Quantum.ThermalScale

namespace YMMassGap.VolumeGap

section ContinuousKernelL2

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]

lemma bddAbove_range_of_cont {Y Z : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Z] [CompactSpace Z] {g : Y → Z → ℝ}
    (hg : Continuous (fun p : Y × Z => g p.1 p.2)) :
    BddAbove {r : ℝ | ∃ x y, r = g x y} := by
  rcases isEmpty_or_nonempty (Y × Z) with h | _
  · exact ⟨0, by rintro r ⟨x, y, _⟩; exact (h.false (x, y)).elim⟩
  · obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hg.continuousOn
    exact ⟨g p₀.1 p₀.2, by rintro r ⟨x, y, rfl⟩; exact hp₀ (mem_univ (x, y))⟩

lemma exists_abs_bound_prod {Y Z : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Z] [CompactSpace Z] {g : Y → Z → ℝ}
    (hg : Continuous (fun p : Y × Z => g p.1 p.2)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, |g x y| ≤ M := by
  rcases isEmpty_or_nonempty (Y × Z) with h | _
  · exact ⟨0, le_rfl, fun x y => (h.false (x, y)).elim⟩
  · obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.abs.continuousOn
    exact ⟨|g p₀.1 p₀.2|, abs_nonneg _, fun x y => hp₀ (Set.mem_univ (x, y))⟩

lemma exists_abs_bound {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {g : Y → ℝ} (hg : Continuous g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |g y| ≤ M := by
  rcases isEmpty_or_nonempty Y with h | _
  · exact ⟨0, le_rfl, fun y => (h.false y).elim⟩
  · obtain ⟨y₀, _, hy₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.abs.continuousOn
    exact ⟨|g y₀|, abs_nonneg _, fun y => hy₀ (Set.mem_univ y)⟩

lemma bounds_of_cont_pos {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    {K : Y → Y → ℝ} (hK : Continuous (fun p : Y × Y => K p.1 p.2)) (hpos : ∀ x y, 0 < K x y) :
    ∃ lo hi : ℝ, RigidityStep.Bounds K lo hi := by
  obtain ⟨p_min, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hK.continuousOn
  obtain ⟨p_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hK.continuousOn
  exact ⟨K p_min.1 p_min.2, K p_max.1 p_max.2,
    ⟨hK, hpos p_min.1 p_min.2, hmin (Set.mem_univ p_max),
      fun x y => ⟨hmin (Set.mem_univ (x, y)), hmax (Set.mem_univ (x, y))⟩⟩⟩

def toLpCont (f : X → ℝ) (hf : Continuous f) : Lp ℝ 2 μ :=
  (hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)).toLp f

lemma toLpCont_coeFn (f : X → ℝ) (hf : Continuous f) :
    (toLpCont (μ := μ) f hf : X → ℝ) =ᵐ[μ] f :=
  MemLp.coeFn_toLp _

lemma toLpCont_zero : toLpCont (μ := μ) (fun _ => (0 : ℝ)) continuous_const = 0 := by
  apply Lp.ext_iff.mpr
  filter_upwards [toLpCont_coeFn (μ := μ) (fun _ => (0 : ℝ)) continuous_const,
    Lp.coeFn_zero ℝ 2 μ] with x h1 h2
  exact h1.trans h2.symm

lemma toLpCont_add (f g : X → ℝ) (hf : Continuous f) (hg : Continuous g) :
    toLpCont (μ := μ) (fun x => f x + g x) (hf.add hg) =
      toLpCont (μ := μ) f hf + toLpCont (μ := μ) g hg := by
  apply Lp.ext_iff.mpr
  filter_upwards [toLpCont_coeFn (μ := μ) (fun x => f x + g x) (hf.add hg),
    Lp.coeFn_add (toLpCont (μ := μ) f hf) (toLpCont (μ := μ) g hg),
    toLpCont_coeFn (μ := μ) f hf, toLpCont_coeFn (μ := μ) g hg] with x h1 h2 h3 h4
  dsimp only [Pi.add_apply] at h2
  rw [h1, h2, h3, h4]

lemma toLpCont_sub (f g : X → ℝ) (hf : Continuous f) (hg : Continuous g) :
    toLpCont (μ := μ) (fun x => f x - g x) (hf.sub hg) =
      toLpCont (μ := μ) f hf - toLpCont (μ := μ) g hg := by
  apply Lp.ext_iff.mpr
  filter_upwards [toLpCont_coeFn (μ := μ) (fun x => f x - g x) (hf.sub hg),
    Lp.coeFn_sub (toLpCont (μ := μ) f hf) (toLpCont (μ := μ) g hg),
    toLpCont_coeFn (μ := μ) f hf, toLpCont_coeFn (μ := μ) g hg] with x h1 h2 h3 h4
  dsimp only [Pi.sub_apply] at h2
  rw [h1, h2, h3, h4]

lemma toLpCont_smul (c : ℝ) (f : X → ℝ) (hf : Continuous f) :
    toLpCont (μ := μ) (fun x => c * f x) (continuous_const.mul hf) =
      c • toLpCont (μ := μ) f hf := by
  apply Lp.ext_iff.mpr
  filter_upwards [toLpCont_coeFn (μ := μ) (fun x => c * f x) (continuous_const.mul hf),
    Lp.coeFn_smul c (toLpCont (μ := μ) f hf), toLpCont_coeFn (μ := μ) f hf] with x h1 h2 h3
  dsimp only [Pi.smul_apply, smul_eq_mul] at h2
  rw [h1, h2, h3]

lemma toLpCont_congr {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ x, f x = g x) :
    toLpCont (μ := μ) f hf = toLpCont (μ := μ) g hg := by
  apply Lp.ext_iff.mpr
  filter_upwards [toLpCont_coeFn (μ := μ) f hf, toLpCont_coeFn (μ := μ) g hg] with x h1 h2
  rw [h1, h2, h]

lemma inner_toLpCont_left (f : X → ℝ) (hf : Continuous f) (g : Lp ℝ 2 μ) :
    inner ℝ (toLpCont (μ := μ) f hf) g = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toLpCont_coeFn (μ := μ) f hf] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]

lemma inner_toLpCont_right (f : Lp ℝ 2 μ) (g : X → ℝ) (hg : Continuous g) :
    inner ℝ f (toLpCont (μ := μ) g hg) = ∫ x, f x * g x ∂μ := by
  rw [real_inner_comm, inner_toLpCont_left]
  refine integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

lemma inner_toLpCont_toLpCont (f g : X → ℝ) (hf : Continuous f) (hg : Continuous g) :
    inner ℝ (toLpCont (μ := μ) f hf) (toLpCont (μ := μ) g hg) = ∫ x, f x * g x ∂μ := by
  rw [inner_toLpCont_left]
  refine integral_congr_ae ?_
  filter_upwards [toLpCont_coeFn (μ := μ) g hg] with x hx
  rw [hx]

lemma norm_sq_toLpCont (f : X → ℝ) (hf : Continuous f) :
    ‖toLpCont (μ := μ) f hf‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_toLpCont_toLpCont]
  refine integral_congr_ae (Eventually.of_forall fun x => (sq (f x)).symm)

lemma norm_toLpCont_le {f : X → ℝ} (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ x, |f x| ≤ C) : ‖toLpCont (μ := μ) f hf‖ ≤ C := by
  have hsq : ‖toLpCont (μ := μ) f hf‖ ^ 2 ≤ C ^ 2 := by
    rw [norm_sq_toLpCont]
    have h1 : (∫ x, (f x) ^ 2 ∂μ) ≤ ∫ _x, C ^ 2 ∂μ :=
      integral_mono (ci (hf.pow 2)) (integrable_const _) fun x => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbd x) 2
    simpa using h1
  nlinarith [norm_nonneg (toLpCont (μ := μ) f hf), sq_nonneg (‖toLpCont (μ := μ) f hf‖ - C)]

lemma continuous_eq_zero_of_toLpCont_eq_zero [μ.IsOpenPosMeasure] {f : X → ℝ} (hf : Continuous f)
    (h0 : toLpCont (μ := μ) f hf = 0) (x : X) : f x = 0 := by
  by_contra hne
  have hae : f =ᵐ[μ] (0 : X → ℝ) := by
    filter_upwards [toLpCont_coeFn (μ := μ) f hf, Lp.coeFn_zero ℝ 2 μ] with y hy1 hy2
    rw [h0] at hy1
    exact hy1.symm.trans hy2
  have hopen : IsOpen {y : X | f y ≠ 0} := isOpen_ne_fun hf continuous_const
  have hpos : 0 < μ {y : X | f y ≠ 0} := hopen.measure_pos μ ⟨x, hne⟩
  have hzero : μ {y : X | f y ≠ 0} = 0 := by
    simpa [Filter.EventuallyEq, ae_iff] using hae
  exact hpos.ne' hzero

lemma compMeasurePreserving_toLpCont {φ : X → X} (hφ_cont : Continuous φ)
    (hφ : MeasurePreserving φ μ μ) (f : X → ℝ) (hf : Continuous f) :
    Lp.compMeasurePreservingₗᵢ ℝ φ hφ (toLpCont (μ := μ) f hf) =
      toLpCont (μ := μ) (fun x => f (φ x)) (hf.comp hφ_cont) := by
  apply Lp.ext_iff.mpr
  have h1 := Lp.coeFn_compMeasurePreserving (toLpCont (μ := μ) f hf) hφ
  have h2 := hφ.quasiMeasurePreserving.ae_eq_comp (toLpCont_coeFn (μ := μ) f hf)
  have h3 := toLpCont_coeFn (μ := μ) (fun x => f (φ x)) (hf.comp hφ_cont)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  change (Lp.compMeasurePreserving φ hφ (toLpCont (μ := μ) f hf) : X → ℝ) x = _
  rw [hx1, hx3]
  exact hx2

def kRow (K : X → X → ℝ) (hK : Continuous (fun p : X × X => K p.1 p.2)) (x : X) : Lp ℝ 2 μ :=
  toLpCont (K x) (hK.comp (continuous_const.prodMk continuous_id))

lemma continuous_kRow (K : X → X → ℝ) (hK : Continuous (fun p : X × X => K p.1 p.2)) :
    Continuous (kRow (μ := μ) K hK) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have huc : ∀ y : X, ∃ U ∈ 𝓝 x₀, ∃ V ∈ 𝓝 y, ∀ x ∈ U, ∀ z ∈ V, |K x z - K x₀ z| < ε / 2 := by
    intro y
    have hcont : ContinuousAt (fun p : X × X => |K p.1 p.2 - K x₀ p.2|) (x₀, y) :=
      (hK.sub (hK.comp (continuous_const.prodMk continuous_snd))).abs.continuousAt
    have hopen : {r : ℝ | r < ε / 2} ∈ 𝓝 |K x₀ y - K x₀ y| := by
      rw [sub_self, abs_zero]
      exact (isOpen_lt continuous_id continuous_const).mem_nhds (half_pos hε)
    have hmem : {p : X × X | |K p.1 p.2 - K x₀ p.2| < ε / 2} ∈ 𝓝 (x₀, y) :=
      hcont.preimage_mem_nhds hopen
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    rcases hmem with ⟨U, hU, V, hV, hUV⟩
    exact ⟨U, hU, V, hV, fun x hx z hz => hUV (Set.mk_mem_prod hx hz)⟩
  choose U hU V hV hUV using huc
  have hcov : (Set.univ : Set X) ⊆ ⋃ y : X, interior (V y) := fun y _ =>
    Set.mem_iUnion.mpr ⟨y, mem_interior_iff_mem_nhds.mpr (hV y)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun y => interior (V y))
    (fun _ => isOpen_interior) hcov
  have hU_inter : (⋂ y ∈ s, U y) ∈ 𝓝 x₀ :=
    (Filter.biInter_mem s.finite_toSet).mpr fun y _ => hU y
  refine Filter.mem_of_superset hU_inter fun x hx => ?_
  have hpt : ∀ z : X, |K x z - K x₀ z| ≤ ε / 2 := by
    intro z
    have hz := hs (Set.mem_univ z)
    simp only [Set.mem_iUnion] at hz
    rcases hz with ⟨y, hy, hzV⟩
    have hxU : x ∈ U y := (Set.mem_iInter₂.mp hx) y hy
    exact (hUV y x hxU z (interior_subset hzV)).le
  change dist (kRow (μ := μ) K hK x) (kRow (μ := μ) K hK x₀) < ε
  rw [dist_eq_norm]
  have hdiff : kRow (μ := μ) K hK x - kRow (μ := μ) K hK x₀ =
      toLpCont (fun z => K x z - K x₀ z)
        ((hK.comp (continuous_const.prodMk continuous_id)).sub
          (hK.comp (continuous_const.prodMk continuous_id))) :=
    (toLpCont_sub _ _ _ _).symm
  rw [hdiff]
  exact (norm_toLpCont_le _ (half_pos hε).le hpt).trans_lt (half_lt_self hε)

def kernelApply (K : X → X → ℝ) (hK : Continuous (fun p : X × X => K p.1 p.2))
    (f : Lp ℝ 2 μ) (x : X) : ℝ :=
  inner ℝ (kRow (μ := μ) K hK x) f

lemma continuous_kernelApply (K : X → X → ℝ) (hK : Continuous (fun p : X × X => K p.1 p.2))
    (f : Lp ℝ 2 μ) : Continuous (kernelApply K hK f) :=
  (continuous_kRow K hK).inner continuous_const

lemma kernelApply_eq_integral (K : X → X → ℝ) (hK : Continuous (fun p : X × X => K p.1 p.2))
    (f : Lp ℝ 2 μ) (x : X) :
    kernelApply K hK f x = ∫ y, K x y * f y ∂μ :=
  inner_toLpCont_left _ _ f

lemma kernelApply_toLpCont (K : X → X → ℝ) (hK : Continuous (fun p : X × X => K p.1 p.2))
    (f : X → ℝ) (hf : Continuous f) (x : X) :
    kernelApply (μ := μ) K hK (toLpCont f hf) x = ∫ y, K x y * f y ∂μ :=
  inner_toLpCont_toLpCont _ _ _ _

def kernelCLM (K : X → X → ℝ) (hK : Continuous (fun p : X × X => K p.1 p.2)) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := by
  have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : X, |K x y| ≤ M := exists_abs_bound_prod hK
  let M : ℝ := Classical.choose hM
  have hM0 : 0 ≤ M := (Classical.choose_spec hM).1
  have hMbd : ∀ x y : X, |K x y| ≤ M := (Classical.choose_spec hM).2
  refine LinearMap.mkContinuous
    { toFun := fun f => toLpCont (kernelApply K hK f) (continuous_kernelApply K hK f)
      map_add' := fun f g =>
        (toLpCont_congr (continuous_kernelApply K hK (f + g))
          ((continuous_kernelApply K hK f).add (continuous_kernelApply K hK g))
          (fun x => by simp [kernelApply, inner_add_right])).trans
          (toLpCont_add _ _ (continuous_kernelApply K hK f) (continuous_kernelApply K hK g))
      map_smul' := fun c f =>
        (toLpCont_congr (continuous_kernelApply K hK (c • f))
          (continuous_const.mul (continuous_kernelApply K hK f))
          (fun x => by simp [kernelApply, real_inner_smul_right])).trans
          (toLpCont_smul c _ (continuous_kernelApply K hK f)) }
    M fun f => ?_
  refine norm_toLpCont_le (continuous_kernelApply K hK f) (mul_nonneg hM0 (norm_nonneg f)) fun x => ?_
  have hrow : ‖kRow (μ := μ) K hK x‖ ≤ M := norm_toLpCont_le _ hM0 (hMbd x)
  calc |kernelApply K hK f x|
      = |inner ℝ (kRow (μ := μ) K hK x) f| := rfl
    _ ≤ ‖kRow (μ := μ) K hK x‖ * ‖f‖ := abs_real_inner_le_norm _ _
    _ ≤ M * ‖f‖ := mul_le_mul_of_nonneg_right hrow (norm_nonneg f)

lemma kernelCLM_apply (K : X → X → ℝ) (hK : Continuous (fun p : X × X => K p.1 p.2))
    (f : Lp ℝ 2 μ) :
    kernelCLM (μ := μ) K hK f = toLpCont (kernelApply K hK f) (continuous_kernelApply K hK f) :=
  rfl

lemma kernelCLM_opNorm_le {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2))
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ x y, |K x y| ≤ C) :
    ‖kernelCLM (μ := μ) K hK‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f => ?_
  rw [kernelCLM_apply]
  refine norm_toLpCont_le _ (mul_nonneg hC (norm_nonneg f)) fun x => ?_
  have hrow : ‖kRow (μ := μ) K hK x‖ ≤ C := norm_toLpCont_le _ hC (hbd x)
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hrow (norm_nonneg f))

lemma kernelCLM_sub {K₁ K₂ : X → X → ℝ}
    (h₁ : Continuous (fun p : X × X => K₁ p.1 p.2))
    (h₂ : Continuous (fun p : X × X => K₂ p.1 p.2)) :
    kernelCLM (μ := μ) K₁ h₁ - kernelCLM (μ := μ) K₂ h₂ =
      kernelCLM (μ := μ) (fun x y => K₁ x y - K₂ x y) (h₁.sub h₂) := by
  ext f : 1
  change kernelCLM (μ := μ) K₁ h₁ f - kernelCLM (μ := μ) K₂ h₂ f = _
  rw [kernelCLM_apply, kernelCLM_apply, kernelCLM_apply, ← toLpCont_sub (μ := μ)]
  refine toLpCont_congr _ _ fun x => ?_
  simp only [kernelApply, kRow]
  rw [← inner_sub_left, ← toLpCont_sub (μ := μ)]

lemma kernelCLM_symm [SecondCountableTopology X] {K : X → X → ℝ}
    (hK : Continuous (fun p : X × X => K p.1 p.2))
    (hsym : ∀ x y, K x y = K y x) (f g : Lp ℝ 2 μ) :
    inner ℝ (kernelCLM (μ := μ) K hK f) g = inner ℝ f (kernelCLM (μ := μ) K hK g) := by
  rw [kernelCLM_apply, kernelCLM_apply, inner_toLpCont_left, inner_toLpCont_right]
  simp_rw [kernelApply_eq_integral]
  have hf1 : Integrable (fun y => f y) μ := (Lp.memLp f).integrable one_le_two
  have hg1 : Integrable (fun x => g x) μ := (Lp.memLp g).integrable one_le_two
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : X, |K x y| ≤ M := exists_abs_bound_prod hK
  have hdom : Integrable (fun p : X × X => M * (‖g p.1‖ * ‖f p.2‖)) (μ.prod μ) :=
    (hg1.norm.mul_prod hf1.norm).const_mul M
  have hint : Integrable (fun p : X × X => K p.1 p.2 * f p.2 * g p.1) (μ.prod μ) := by
    refine hdom.mono' ?_ (Eventually.of_forall fun ⟨x, y⟩ => ?_)
    · exact ((hK.aestronglyMeasurable).mul
        ((Lp.memLp f).aestronglyMeasurable.comp_snd)).mul ((Lp.memLp g).aestronglyMeasurable.comp_fst)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |K x y| * |f y| * |g x| ≤ M * (|g x| * |f y|) := by
        have := mul_le_mul_of_nonneg_right (hM x y) (mul_nonneg (abs_nonneg (g x)) (abs_nonneg (f y)))
        linarith
      simpa [Real.norm_eq_abs] using h1
  have h1 : (∫ x, (∫ y, K x y * f y ∂μ) * g x ∂μ) =
      ∫ x, ∫ y, K x y * f y * g x ∂μ ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← integral_mul_const]
  have h2 : (∫ y, f y * ∫ x, K y x * g x ∂μ ∂μ) =
      ∫ y, ∫ x, K x y * f y * g x ∂μ ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hsym x y]; ring
  rw [h1, h2]
  exact integral_integral_swap hint

lemma pos_symm_kernel_eig_proportional [SecondCountableTopology X] [μ.IsOpenPosMeasure]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2))
    (hK_pos : ∀ x y, 0 < K x y) (hK_symm : ∀ x y, K x y = K y x)
    {lam₀ : ℝ} {w u : X → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    (hw_eig : ∀ x, RigidityStep.act μ K w x = lam₀ * w x)
    (hu_cont : Continuous u) (hu_eig : ∀ x, RigidityStep.act μ K u x = lam₀ * u x)
    (x₀ : X) :
    ∀ x, u x = (u x₀ / w x₀) * w x := by
  let F : X × X → ℝ := fun p =>
    K p.1 p.2 * (u p.1 * w p.2 - u p.2 * w p.1) ^ 2 / (w p.1 * w p.2)
  have hF_cont : Continuous F := by
    have hnum : Continuous (fun p : X × X =>
        K p.1 p.2 * (u p.1 * w p.2 - u p.2 * w p.1) ^ 2) :=
      hK.mul ((((hu_cont.comp continuous_fst).mul (hw_cont.comp continuous_snd)).sub
        ((hu_cont.comp continuous_snd).mul (hw_cont.comp continuous_fst))).pow 2)
    have hden : Continuous (fun p : X × X => w p.1 * w p.2) :=
      (hw_cont.comp continuous_fst).mul (hw_cont.comp continuous_snd)
    exact hnum.div hden fun p => mul_ne_zero (hw_pos p.1).ne' (hw_pos p.2).ne'
  have hF_nn : ∀ p, 0 ≤ F p := fun p =>
    div_nonneg (mul_nonneg (hK_pos p.1 p.2).le (sq_nonneg _))
      (mul_pos (hw_pos p.1) (hw_pos p.2)).le
  have hF_int_zero : ∫ p, F p ∂(μ.prod μ) = 0 := by
    rw [integral_prod F (ci hF_cont)]
    let g : X → ℝ := fun x => u x ^ 2 / w x
    have hg : Continuous g := (hu_cont.pow 2).div hw_cont fun x => (hw_pos x).ne'
    have hsplit : ∀ x y, F (x, y) =
        g x * (K x y * w y) + w x * (K x y * g y) - 2 * (u x * (K x y * u y)) := fun x y => by
      dsimp only [F, g]
      have hx := (hw_pos x).ne'
      have hy := (hw_pos y).ne'
      field_simp [hx, hy]; ring
    have hinner : ∀ x, (∫ y, F (x, y) ∂μ) =
        g x * (lam₀ * w x) + w x * RigidityStep.act μ K g x - 2 * (u x * (lam₀ * u x)) := by
      intro x
      simp_rw [hsplit x]
      have hK_x : Continuous (fun y => K x y) := hK.comp (continuous_const.prodMk continuous_id)
      have hc1 : Continuous (fun y => g x * (K x y * w y)) :=
        continuous_const.mul (hK_x.mul hw_cont)
      have hc2 : Continuous (fun y => w x * (K x y * g y)) :=
        continuous_const.mul (hK_x.mul hg)
      have hc12 : Continuous (fun y => g x * (K x y * w y) + w x * (K x y * g y)) := hc1.add hc2
      have hc3 : Continuous (fun y => 2 * (u x * (K x y * u y))) :=
        continuous_const.mul (continuous_const.mul (hK_x.mul hu_cont))
      rw [integral_sub (ci hc12) (ci hc3), integral_add (ci hc1) (ci hc2),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      change g x * RigidityStep.act μ K w x + w x * RigidityStep.act μ K g x -
        2 * (u x * RigidityStep.act μ K u x) = _
      rw [hw_eig x, hu_eig x]
    simp_rw [hinner]
    have h1 : Continuous (fun x => g x * (lam₀ * w x)) := hg.mul (continuous_const.mul hw_cont)
    have h2 : Continuous (fun x => w x * RigidityStep.act μ K g x) :=
      hw_cont.mul (RigidityStep.act_cont hK hg)
    have h12 : Continuous (fun x => g x * (lam₀ * w x) + w x * RigidityStep.act μ K g x) :=
      h1.add h2
    have h3 : Continuous (fun x => 2 * (u x * (lam₀ * u x))) :=
      continuous_const.mul (hu_cont.mul (continuous_const.mul hu_cont))
    rw [integral_sub (ci h12) (ci h3), integral_add (ci h1) (ci h2)]
    have hi1 : (∫ x, g x * (lam₀ * w x) ∂μ) = lam₀ * dot μ u u := by
      have hre : (fun x => g x * (lam₀ * w x)) = fun x => lam₀ * (u x * u x) := by
        funext x; dsimp only [g]; have hx := (hw_pos x).ne'; field_simp [hx]
      rw [hre, integral_const_mul]; rfl
    have hi2 : (∫ x, w x * RigidityStep.act μ K g x ∂μ) = lam₀ * dot μ u u := by
      have hsym := kernelCLM_symm (μ := μ) hK hK_symm (toLpCont w hw_cont) (toLpCont g hg)
      rw [kernelCLM_apply, kernelCLM_apply, inner_toLpCont_toLpCont, inner_toLpCont_toLpCont] at hsym
      simp_rw [kernelApply_toLpCont] at hsym
      have hswap : (∫ x, w x * RigidityStep.act μ K g x ∂μ) = ∫ x, g x * (lam₀ * w x) ∂μ := by
        refine hsym.symm.trans ?_
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        change RigidityStep.act μ K w x * g x = _
        rw [hw_eig x]; ring
      rw [hswap, hi1]
    have hi3 : (∫ x, 2 * (u x * (lam₀ * u x)) ∂μ) = 2 * (lam₀ * dot μ u u) := by
      have hre : (fun x => 2 * (u x * (lam₀ * u x))) = fun x => (2 * lam₀) * (u x * u x) := by
        funext x; ring
      rw [hre, integral_const_mul]; unfold dot; ring
    linarith [hi1, hi2, hi3]
  have hF_zero : ∀ x y, F (x, y) = 0 := by
    intro x y
    by_contra hne
    have hpos : 0 < F (x, y) := lt_of_le_of_ne (hF_nn (x, y)) (Ne.symm hne)
    have : (μ.prod μ).IsOpenPosMeasure := inferInstance
    have hgt : 0 < ∫ p, F p ∂(μ.prod μ) := cp_pos (a := (x, y)) hF_cont hF_nn hpos
    linarith
  intro x
  have h0 := hF_zero x x₀
  dsimp only [F] at h0
  have hden : w x * w x₀ ≠ 0 := mul_ne_zero (hw_pos x).ne' (hw_pos x₀).ne'
  have hK0 : K x x₀ ≠ 0 := (hK_pos x x₀).ne'
  have hnum : (u x * w x₀ - u x₀ * w x) ^ 2 = 0 := by
    have h1 := (div_eq_zero_iff.mp h0).resolve_right hden
    exact (mul_eq_zero.mp h1).resolve_left hK0
  have heq : u x * w x₀ = u x₀ * w x := sub_eq_zero.mp (sq_eq_zero_iff.mp hnum)
  have hwx₀ : w x₀ ≠ 0 := (hw_pos x₀).ne'
  field_simp [hwx₀]
  linarith

def rankOneCLM (φ : X → ℝ) (hφ : Continuous φ) (c : ℝ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (innerSL ℝ (toLpCont (μ := μ) φ hφ)).smulRight (c • toLpCont (μ := μ) φ hφ)

lemma isCompactOperator_rankOneCLM (φ : X → ℝ) (hφ : Continuous φ) (c : ℝ) :
    IsCompactOperator (rankOneCLM (μ := μ) φ hφ c) := by
  let v : Lp ℝ 2 μ := toLpCont φ hφ
  let spanMap : ℝ →L[ℝ] Lp ℝ 2 μ := (ContinuousLinearMap.id ℝ ℝ).smulRight (c • v)
  have hid : IsCompactOperator (id : ℝ → ℝ) := isCompactOperator_id
  have h2 : IsCompactOperator (innerSL ℝ v : Lp ℝ 2 μ → ℝ) := hid.comp_clm (innerSL ℝ v)
  have h3 : IsCompactOperator (spanMap.comp (innerSL ℝ v)) := h2.clm_comp spanMap
  have heq : (rankOneCLM (μ := μ) φ hφ c : Lp ℝ 2 μ → Lp ℝ 2 μ) =
      (spanMap.comp (innerSL ℝ v) : Lp ℝ 2 μ → Lp ℝ 2 μ) := by
    funext f; rfl
  rwa [heq]

lemma isCompactOperator_finset_sum {ι : Type*} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (T : ι → (E →L[ℝ] F)) (hT : ∀ i ∈ s, IsCompactOperator (T i)) :
    IsCompactOperator (∑ i ∈ s, T i : E →L[ℝ] F) := by
  induction s using Finset.induction with
  | empty =>
    simpa using (isCompactOperator_zero : IsCompactOperator (0 : E → F))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hT a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hT i (Finset.mem_insert_of_mem hi)
    exact h1.add h2

lemma clm_sum_apply {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) (T : ι → (E →L[ℝ] F)) (x : E) :
    (∑ i ∈ s, T i) x = ∑ i ∈ s, T i x := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (T a x + ·) ih

end ContinuousKernelL2

section WilsonTransferOperator

variable (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]

abbrev LatticeL2 (a b c : ℕ) : Type := Lp ℝ 2 (spaceHaar a b c)

lemma measurePreserving_gaugeAct (g : GaugeRect a b c) :
    MeasurePreserving (gaugeAct (a := a) (b := b) (c := c) g)
      (spaceHaar a b c) (spaceHaar a b c) := by
  have h : gaugeAct (a := a) (b := b) (c := c) g =
      ⇑(piMulEquiv (fun e : EdgeRect a b c => g e.1)
        (fun e : EdgeRect a b c => (g (stepVertexRect e.1 e.2))⁻¹)) := by
    funext x e; rfl
  rw [h]
  exact measurePreserving_piHaar_mul _ _

def gaugeUnitary (g : GaugeRect a b c) : LatticeL2 a b c →ₗᵢ[ℝ] LatticeL2 a b c :=
  Lp.compMeasurePreservingₗᵢ ℝ (gaugeAct g) (measurePreserving_gaugeAct a b c g)

def centerUnitary (α : Fin 3 → Bool) : LatticeL2 a b c →ₗᵢ[ℝ] LatticeL2 a b c :=
  Lp.compMeasurePreservingₗᵢ ℝ (centerTwist α) (measurePreserving_centerTwist a b c α)

omit [NeZero a] [NeZero b] [NeZero c] in
lemma continuous_centerTwist (α : Fin 3 → Bool) :
    Continuous (centerTwist (a := a) (b := b) (c := c) α) :=
  continuous_pi fun e => continuous_const.mul (continuous_apply e)

lemma continuous_gaugeAct_fixed (g : GaugeRect a b c) :
    Continuous (gaugeAct (a := a) (b := b) (c := c) g) :=
  continuous_pi fun e => (continuous_const.mul (continuous_apply e)).mul continuous_const

omit [NeZero a] [NeZero b] [NeZero c] in
lemma centerUnitary_invol (α : Fin 3 → Bool) (f : LatticeL2 a b c) :
    centerUnitary a b c α (centerUnitary a b c α f) = f := by
  apply Lp.ext_iff.mpr
  have h1 := Lp.coeFn_compMeasurePreserving (centerUnitary a b c α f)
    (measurePreserving_centerTwist a b c α)
  have h2 := (measurePreserving_centerTwist a b c α).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_centerTwist a b c α))
  filter_upwards [h1, h2] with x hx1 hx2
  change (Lp.compMeasurePreserving (centerTwist α) (measurePreserving_centerTwist a b c α)
    (centerUnitary a b c α f) : SpaceRect a b c → ℝ) x = f x
  rw [hx1]
  simp only [Function.comp_apply] at hx2 ⊢
  change (Lp.compMeasurePreserving (centerTwist α) (measurePreserving_centerTwist a b c α) f :
    SpaceRect a b c → ℝ) (centerTwist α x) = f x
  rw [hx2, centerTwist_invol]

lemma centerUnitary_gaugeUnitary_comm (α : Fin 3 → Bool) (g : GaugeRect a b c)
    (f : LatticeL2 a b c) :
    centerUnitary a b c α (gaugeUnitary a b c g f) =
      gaugeUnitary a b c g (centerUnitary a b c α f) := by
  apply Lp.ext_iff.mpr
  have h1 := Lp.coeFn_compMeasurePreserving (gaugeUnitary a b c g f)
    (measurePreserving_centerTwist a b c α)
  have h2 := (measurePreserving_centerTwist a b c α).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_gaugeAct a b c g))
  have h3 := Lp.coeFn_compMeasurePreserving (centerUnitary a b c α f)
    (measurePreserving_gaugeAct a b c g)
  have h4 := (measurePreserving_gaugeAct a b c g).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_centerTwist a b c α))
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  change (Lp.compMeasurePreserving (centerTwist α) _ (gaugeUnitary a b c g f) : SpaceRect a b c → ℝ) x =
    (Lp.compMeasurePreserving (gaugeAct g) _ (centerUnitary a b c α f) : SpaceRect a b c → ℝ) x
  rw [hx1, hx3]
  simp only [Function.comp_apply] at hx2 hx4 ⊢
  change (Lp.compMeasurePreserving (gaugeAct g) _ f : SpaceRect a b c → ℝ) (centerTwist α x) =
    (Lp.compMeasurePreserving (centerTwist α) _ f : SpaceRect a b c → ℝ) (gaugeAct g x)
  rw [hx2, hx4, centerTwist_gaugeAct]

def physSpace : Submodule ℝ (LatticeL2 a b c) where
  carrier := {f | ∀ g : GaugeRect a b c, gaugeUnitary a b c g f = f}
  add_mem' hf hg g := by rw [map_add, hf g, hg g]
  zero_mem' g := map_zero _
  smul_mem' r f hf g := by rw [map_smul, hf g]

lemma isClosed_physSpace : IsClosed (physSpace a b c : Set (LatticeL2 a b c)) := by
  have h : (physSpace a b c : Set (LatticeL2 a b c)) =
      ⋂ g : GaugeRect a b c, {f | gaugeUnitary a b c g f = f} := by
    ext f; simp [physSpace]
  rw [h]
  exact isClosed_iInter fun g => isClosed_eq (gaugeUnitary a b c g).continuous continuous_id

instance completeSpace_physSpace : CompleteSpace (physSpace a b c) :=
  (isClosed_physSpace a b c).completeSpace_coe

def fluxSign (e α : Fin 3 → Bool) : ℝ :=
  ∏ j : Fin 3, if e j && α j then -1 else 1

lemma fluxSign_false (α : Fin 3 → Bool) : fluxSign (fun _ => false) α = 1 := by
  simp [fluxSign]

lemma fluxSign_ne_exists {e₁ e₂ : Fin 3 → Bool} (hne : e₁ ≠ e₂) :
    ∃ α : Fin 3 → Bool, fluxSign e₁ α = -fluxSign e₂ α := by
  have ⟨j, hj⟩ : ∃ j : Fin 3, e₁ j ≠ e₂ j := by
    by_contra h
    push Not at h
    exact hne (funext h)
  refine ⟨fun i => decide (i = j), ?_⟩
  unfold fluxSign
  fin_cases j
  · simp only [Fin.prod_univ_three]
    cases h1 : e₁ 0 <;> cases h2 : e₂ 0 <;> simp_all
  · simp only [Fin.prod_univ_three]
    cases h1 : e₁ 1 <;> cases h2 : e₂ 1 <;> simp_all
  · simp only [Fin.prod_univ_three]
    cases h1 : e₁ 2 <;> cases h2 : e₂ 2 <;> simp_all

def fluxSector (e : Fin 3 → Bool) : Submodule ℝ (physSpace a b c) where
  carrier := {ψ | ∀ α : Fin 3 → Bool, centerUnitary a b c α ψ.1 = fluxSign e α • ψ.1}
  add_mem' {ψ₁ ψ₂} h1 h2 α := by
    change centerUnitary a b c α (ψ₁.1 + ψ₂.1) = fluxSign e α • (ψ₁.1 + ψ₂.1)
    rw [map_add, h1 α, h2 α, smul_add]
  zero_mem' α := by
    change centerUnitary a b c α 0 = fluxSign e α • (0 : LatticeL2 a b c)
    rw [map_zero, smul_zero]
  smul_mem' r {ψ} hψ α := by
    change centerUnitary a b c α (r • ψ.1) = fluxSign e α • (r • ψ.1)
    rw [map_smul, hψ α, smul_comm]

theorem fluxSector_orthogonal {e₁ e₂ : Fin 3 → Bool} (hne : e₁ ≠ e₂)
    {ψ₁ ψ₂ : physSpace a b c} (h1 : ψ₁ ∈ fluxSector a b c e₁) (h2 : ψ₂ ∈ fluxSector a b c e₂) :
    inner ℝ ψ₁ ψ₂ = 0 := by
  obtain ⟨α, hα⟩ := fluxSign_ne_exists hne
  have hiso : inner ℝ (centerUnitary a b c α ψ₁.1) (centerUnitary a b c α ψ₂.1) =
      inner ℝ ψ₁.1 ψ₂.1 := (centerUnitary a b c α).inner_map_map ψ₁.1 ψ₂.1
  rw [h1 α, h2 α, real_inner_smul_left, real_inner_smul_right, hα] at hiso
  have hsq : fluxSign e₂ α * fluxSign e₂ α = 1 := by
    have : (fluxSign e₂ α) ^ 2 = 1 := by
      unfold fluxSign; rw [← Finset.prod_pow]
      exact Finset.prod_eq_one fun j _ => by split_ifs <;> norm_num
    linarith [sq (fluxSign e₂ α)]
  have hneg : -inner ℝ ψ₁.1 ψ₂.1 = inner ℝ ψ₁.1 ψ₂.1 := by
    calc -inner ℝ ψ₁.1 ψ₂.1 = -(fluxSign e₂ α * fluxSign e₂ α) * inner ℝ ψ₁.1 ψ₂.1 := by
            rw [hsq]; ring
      _ = -fluxSign e₂ α * (fluxSign e₂ α * inner ℝ ψ₁.1 ψ₂.1) := by ring
      _ = inner ℝ ψ₁.1 ψ₂.1 := hiso
  change inner ℝ ψ₁.1 ψ₂.1 = 0
  linarith

def wilsonTransferCLM (β : ℝ) : LatticeL2 a b c →L[ℝ] LatticeL2 a b c :=
  kernelCLM (μ := spaceHaar a b c) (wilsonKernel a b c β) (continuous_wilsonKernel a b c β)

theorem wilsonTransferCLM_symm (β : ℝ) (f g : LatticeL2 a b c) :
    inner ℝ (wilsonTransferCLM a b c β f) g = inner ℝ f (wilsonTransferCLM a b c β g) :=
  kernelCLM_symm (continuous_wilsonKernel a b c β) (wilsonKernel_symm a b c β) f g

theorem wilsonTransferCLM_isSymmetric (β : ℝ) :
    (wilsonTransferCLM a b c β : LatticeL2 a b c →ₗ[ℝ] LatticeL2 a b c).IsSymmetric :=
  wilsonTransferCLM_symm a b c β

theorem wilsonTransferCLM_mem_physSpace (β : ℝ) (f : LatticeL2 a b c) :
    wilsonTransferCLM a b c β f ∈ physSpace a b c := by
  intro g
  rw [gaugeUnitary, wilsonTransferCLM, kernelCLM_apply,
    compMeasurePreserving_toLpCont (continuous_gaugeAct_fixed a b c g)
      (measurePreserving_gaugeAct a b c g)]
  refine toLpCont_congr _ _ fun x => ?_
  rw [kernelApply_eq_integral, kernelApply_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [wilsonKernel_gauge_left]

theorem wilsonTransferCLM_comm_centerUnitary (β : ℝ) (α : Fin 3 → Bool) (f : LatticeL2 a b c) :
    centerUnitary a b c α (wilsonTransferCLM a b c β f) =
      wilsonTransferCLM a b c β (centerUnitary a b c α f) := by
  rw [centerUnitary, wilsonTransferCLM, kernelCLM_apply, kernelCLM_apply,
    compMeasurePreserving_toLpCont (continuous_centerTwist a b c α)
      (measurePreserving_centerTwist a b c α)]
  refine toLpCont_congr _ _ fun x => ?_
  rw [kernelApply_eq_integral, kernelApply_eq_integral]
  let e : SpaceRect a b c ≃ᵐ SpaceRect a b c :=
    piMulEquiv (centerSign (a := a) (b := b) (c := c) α) (fun _ => 1)
  have he_eq : ∀ y : SpaceRect a b c, e y = centerTwist α y := fun y => by
    funext ed; simp [e, piMulEquiv, centerTwist]
  have hmp_e : MeasurePreserving e (spaceHaar a b c) (spaceHaar a b c) :=
    measurePreserving_piHaar_mul _ _
  have hmp := measurePreserving_centerTwist a b c α
  rw [← hmp_e.integral_comp' (fun y => wilsonKernel a b c β (centerTwist α x) y * f y)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving f hmp] with y hy
  rw [he_eq y, wilsonKernel_centerTwist]
  change wilsonKernel a b c β x y * f (centerTwist α y) =
    wilsonKernel a b c β x y * (Lp.compMeasurePreserving (centerTwist α) hmp f : SpaceRect a b c → ℝ) y
  rw [hy]; rfl

def wilsonPhysTransfer (β : ℝ) : physSpace a b c →L[ℝ] physSpace a b c :=
  ((wilsonTransferCLM a b c β).comp (physSpace a b c).subtypeL).codRestrict
    (physSpace a b c) (fun ψ => wilsonTransferCLM_mem_physSpace a b c β ψ.1)

@[simp]
lemma wilsonPhysTransfer_apply (β : ℝ) (ψ : physSpace a b c) :
    (wilsonPhysTransfer a b c β ψ : LatticeL2 a b c) = wilsonTransferCLM a b c β ψ.1 :=
  rfl

theorem wilsonPhysTransfer_symm (β : ℝ) (ψ₁ ψ₂ : physSpace a b c) :
    inner ℝ (wilsonPhysTransfer a b c β ψ₁) ψ₂ = inner ℝ ψ₁ (wilsonPhysTransfer a b c β ψ₂) :=
  wilsonTransferCLM_symm a b c β ψ₁.1 ψ₂.1

theorem wilsonPhysTransfer_preserves_fluxSector (β : ℝ) (e : Fin 3 → Bool)
    {ψ : physSpace a b c} (hψ : ψ ∈ fluxSector a b c e) :
    wilsonPhysTransfer a b c β ψ ∈ fluxSector a b c e := by
  intro α
  change centerUnitary a b c α (wilsonTransferCLM a b c β ψ.1) =
    fluxSign e α • wilsonTransferCLM a b c β ψ.1
  rw [wilsonTransferCLM_comm_centerUnitary, hψ α, map_smul]

private lemma continuous_wilsonKernelApprox (β : ℝ) (M : ℕ) :
    Continuous (fun p : SpaceRect a b c × SpaceRect a b c => wilsonKernelApprox a b c β M p.1 p.2) := by
  unfold wilsonKernelApprox
  refine continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_finsetSum _ fun s _ => ?_)
  exact ((continuous_gaugeAvgMonom a b c β k s).comp continuous_fst).mul
    ((continuous_gaugeAvgMonom a b c β k s).comp continuous_snd)

private def wilsonApproxCLM (β : ℝ) (M : ℕ) : LatticeL2 a b c →L[ℝ] LatticeL2 a b c :=
  kernelCLM (μ := spaceHaar a b c) (wilsonKernelApprox a b c β M)
    (continuous_wilsonKernelApprox a b c β M)

private lemma wilsonApproxCLM_eq_sum_rankOne (β : ℝ) (M : ℕ) :
    wilsonApproxCLM a b c β M =
      ∑ k ∈ Finset.range M, ∑ s : Fin k → CoordIdx a b c,
        rankOneCLM (μ := spaceHaar a b c) (gaugeAvgMonom a b c β k s)
          (continuous_gaugeAvgMonom a b c β k s) (β ^ k / (k.factorial : ℝ)) := by
  ext f : 1
  rw [wilsonApproxCLM, kernelCLM_apply]
  have hsum_apply : (∑ k ∈ Finset.range M, ∑ s : Fin k → CoordIdx a b c,
      rankOneCLM (μ := spaceHaar a b c) (gaugeAvgMonom a b c β k s)
        (continuous_gaugeAvgMonom a b c β k s) (β ^ k / (k.factorial : ℝ))) f =
      ∑ k ∈ Finset.range M, ∑ s : Fin k → CoordIdx a b c,
        ((β ^ k / (k.factorial : ℝ)) * inner ℝ (toLpCont (gaugeAvgMonom a b c β k s)
          (continuous_gaugeAvgMonom a b c β k s)) f) •
          toLpCont (gaugeAvgMonom a b c β k s) (continuous_gaugeAvgMonom a b c β k s) := by
    rw [clm_sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [clm_sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [rankOneCLM, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      smul_smul, mul_comm]
  rw [hsum_apply]
  have htoLp_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → SpaceRect a b c → ℝ)
      (hg : ∀ i, Continuous (g i)),
      toLpCont (μ := spaceHaar a b c) (fun x => ∑ i ∈ s, g i x)
          (continuous_finsetSum s fun i _ => hg i) =
        ∑ i ∈ s, toLpCont (g i) (hg i) := by
    intro ι s
    induction s using Finset.induction with
    | empty =>
      intro g hg
      simpa using (toLpCont_zero (μ := spaceHaar a b c))
    | insert i s hi ih =>
      intro g hg
      have hcs : Continuous (fun x => ∑ j ∈ s, g j x) := continuous_finsetSum s fun j _ => hg j
      have hcongr : toLpCont (μ := spaceHaar a b c) (fun x => ∑ j ∈ insert i s, g j x)
          (continuous_finsetSum (insert i s) fun j _ => hg j) =
          toLpCont (μ := spaceHaar a b c) (fun x => g i x + ∑ j ∈ s, g j x) ((hg i).add hcs) :=
        toLpCont_congr _ _ fun x => Finset.sum_insert hi
      rw [hcongr, toLpCont_add (g i) (fun x => ∑ j ∈ s, g j x) (hg i) hcs, ih g hg,
        Finset.sum_insert hi]
  have hf1 : Integrable (fun y => f y) (spaceHaar a b c) := (Lp.memLp f).integrable one_le_two
  have hint_prod : ∀ k (s : Fin k → CoordIdx a b c),
      Integrable (fun y => gaugeAvgMonom a b c β k s y * f y) (spaceHaar a b c) := by
    intro k s
    obtain ⟨M₀, _, hM₀⟩ := exists_abs_bound (continuous_gaugeAvgMonom a b c β k s)
    refine (hf1.norm.const_mul M₀).mono'
      ((continuous_gaugeAvgMonom a b c β k s).aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM₀ y) (abs_nonneg _)
  have hker_eq : ∀ x : SpaceRect a b c,
      kernelApply (μ := spaceHaar a b c) (wilsonKernelApprox a b c β M)
        (continuous_wilsonKernelApprox a b c β M) f x =
      ∑ k ∈ Finset.range M, ∑ s : Fin k → CoordIdx a b c,
        ((β ^ k / (k.factorial : ℝ)) * inner ℝ (toLpCont (gaugeAvgMonom a b c β k s)
          (continuous_gaugeAvgMonom a b c β k s)) f) * gaugeAvgMonom a b c β k s x := by
    intro x
    rw [kernelApply_eq_integral]
    have hre : (fun y => wilsonKernelApprox a b c β M x y * f y) =
        fun y => ∑ k ∈ Finset.range M, ∑ s : Fin k → CoordIdx a b c,
          ((β ^ k / (k.factorial : ℝ)) * gaugeAvgMonom a b c β k s x) *
            (gaugeAvgMonom a b c β k s y * f y) := by
      funext y
      unfold wilsonKernelApprox
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hre, integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [integral_const_mul, inner_toLpCont_left]
        ring
      · intro s _; exact (hint_prod k s).const_mul _
    · intro k _; exact integrable_finsetSum _ fun s _ => (hint_prod k s).const_mul _
  let G : ℕ → SpaceRect a b c → ℝ := fun k x => ∑ s : Fin k → CoordIdx a b c,
      ((β ^ k / (k.factorial : ℝ)) * inner ℝ (toLpCont (gaugeAvgMonom a b c β k s)
        (continuous_gaugeAvgMonom a b c β k s)) f) * gaugeAvgMonom a b c β k s x
  have hcont_inner : ∀ k : ℕ, Continuous (G k) :=
    fun k => continuous_finsetSum _ fun s _ =>
      continuous_const.mul (continuous_gaugeAvgMonom a b c β k s)
  refine (toLpCont_congr _ (continuous_finsetSum (Finset.range M) fun k _ => hcont_inner k) hker_eq).trans ?_
  refine (htoLp_sum (Finset.range M) G hcont_inner).trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  let Hk : (Fin k → CoordIdx a b c) → SpaceRect a b c → ℝ := fun s x =>
    ((β ^ k / (k.factorial : ℝ)) * inner ℝ (toLpCont (gaugeAvgMonom a b c β k s)
      (continuous_gaugeAvgMonom a b c β k s)) f) * gaugeAvgMonom a b c β k s x
  have hHk : ∀ s, Continuous (Hk s) :=
    fun s => continuous_const.mul (continuous_gaugeAvgMonom a b c β k s)
  refine (toLpCont_congr (hcont_inner k)
    (continuous_finsetSum Finset.univ fun s _ => hHk s) (fun _ => rfl)).trans ?_
  refine (htoLp_sum Finset.univ Hk hHk).trans ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp only [Hk]
  rw [toLpCont_smul]

private lemma tendsto_wilsonApproxCLM (β : ℝ) :
    Tendsto (wilsonApproxCLM a b c β) atTop (nhds (wilsonTransferCLM a b c β)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (wilsonKernelApprox_tendsto_uniform a b c β)) ε hε
  refine ⟨N, fun M hM => ?_⟩
  have hN' := hN M hM
  set S_M := sSup {r : ℝ | ∃ x y : SpaceRect a b c,
      r = |wilsonKernel a b c β x y - wilsonKernelApprox a b c β M x y|}
  have hS_nn : 0 ≤ S_M := Real.sSup_nonneg fun r ⟨_, _, hr⟩ => hr ▸ abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hS_nn] at hN'
  have hc : Continuous (fun p : SpaceRect a b c × SpaceRect a b c =>
      |wilsonKernel a b c β p.1 p.2 - wilsonKernelApprox a b c β M p.1 p.2|) :=
    ((continuous_wilsonKernel a b c β).sub (continuous_wilsonKernelApprox a b c β M)).abs
  have hbdd : BddAbove {r : ℝ | ∃ x y : SpaceRect a b c,
      r = |wilsonKernel a b c β x y - wilsonKernelApprox a b c β M x y|} :=
    bddAbove_range_of_cont (g := fun x y =>
      |wilsonKernel a b c β x y - wilsonKernelApprox a b c β M x y|) hc
  rw [dist_comm, dist_eq_norm, wilsonTransferCLM, wilsonApproxCLM, kernelCLM_sub]
  have hle : ‖kernelCLM (μ := spaceHaar a b c)
      (fun x y => wilsonKernel a b c β x y - wilsonKernelApprox a b c β M x y)
      ((continuous_wilsonKernel a b c β).sub (continuous_wilsonKernelApprox a b c β M))‖ ≤ S_M :=
    kernelCLM_opNorm_le _ hS_nn fun x y => le_csSup hbdd ⟨x, y, rfl⟩
  exact lt_of_le_of_lt hle hN'

theorem isCompactOperator_wilsonTransfer (β : ℝ) :
    IsCompactOperator (wilsonTransferCLM a b c β) := by
  refine isCompactOperator_of_tendsto (tendsto_wilsonApproxCLM a b c β)
    (Eventually.of_forall fun M => ?_)
  rw [wilsonApproxCLM_eq_sum_rankOne]
  refine isCompactOperator_finset_sum _ _ fun k _ => ?_
  exact isCompactOperator_finset_sum _ _ fun s _ =>
    isCompactOperator_rankOneCLM (gaugeAvgMonom a b c β k s)
      (continuous_gaugeAvgMonom a b c β k s) (β ^ k / (k.factorial : ℝ))

theorem wilsonTransferCLM_nonneg {β : ℝ} (hβ : 0 ≤ β) (f : LatticeL2 a b c) :
    0 ≤ inner ℝ f (wilsonTransferCLM a b c β f) := by
  have heval : Tendsto (fun M => wilsonApproxCLM a b c β M f) atTop
      (nhds (wilsonTransferCLM a b c β f)) :=
    ((ContinuousLinearMap.apply ℝ (LatticeL2 a b c) f).continuous.tendsto _).comp
      (tendsto_wilsonApproxCLM a b c β)
  have hlim : Tendsto (fun M => inner ℝ f (wilsonApproxCLM a b c β M f)) atTop
      (nhds (inner ℝ f (wilsonTransferCLM a b c β f))) :=
    tendsto_const_nhds.inner heval
  refine ge_of_tendsto' hlim fun M => ?_
  rw [wilsonApproxCLM_eq_sum_rankOne, clm_sum_apply, inner_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [clm_sum_apply, inner_sum]
  refine Finset.sum_nonneg fun s _ => ?_
  simp only [rankOneCLM, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    real_inner_smul_right]
  rw [real_inner_comm f]
  have hcoeff : 0 ≤ β ^ k / (k.factorial : ℝ) := by positivity
  set v := inner ℝ f (toLpCont (gaugeAvgMonom a b c β k s)
      (continuous_gaugeAvgMonom a b c β k s))
  have heq : v * (β ^ k / (k.factorial : ℝ) * v) = (β ^ k / (k.factorial : ℝ)) * (v * v) := by ring
  rw [heq]
  exact mul_nonneg hcoeff (mul_self_nonneg v)

theorem wilsonPhysTransfer_nonneg {β : ℝ} (hβ : 0 ≤ β) (ψ : physSpace a b c) :
    0 ≤ inner ℝ ψ (wilsonPhysTransfer a b c β ψ) :=
  wilsonTransferCLM_nonneg a b c hβ ψ.1

lemma wilsonKernel_bounds (β : ℝ) :
    ∃ lo hi : ℝ, RigidityStep.Bounds (wilsonKernel a b c β) lo hi :=
  bounds_of_cont_pos (continuous_wilsonKernel a b c β) (wilsonKernel_pos a b c β)

lemma wilsonGround_exists (β : ℝ) :
    ∃ (w : SpaceRect a b c → ℝ) (lam₀ : ℝ),
      RigidityStep.Density (spaceHaar a b c) w ∧ 0 < lam₀ ∧
      ∀ x, RigidityStep.act (spaceHaar a b c) (wilsonKernel a b c β) w x = lam₀ * w x := by
  obtain ⟨lo, hi, hB⟩ := wilsonKernel_bounds a b c β
  obtain ⟨w, hw, lam₀, hlam, heig⟩ := hB.ground (spaceHaar a b c)
  exact ⟨w, lam₀, hw, hlam, heig⟩

def wilsonRawVac (β : ℝ) : SpaceRect a b c → ℝ :=
  Classical.choose (wilsonGround_exists a b c β)

def wilsonTopEig (β : ℝ) : ℝ :=
  Classical.choose (Classical.choose_spec (wilsonGround_exists a b c β))

lemma wilsonRawVac_spec (β : ℝ) :
    RigidityStep.Density (spaceHaar a b c) (wilsonRawVac a b c β) ∧
      0 < wilsonTopEig a b c β ∧
      ∀ x, RigidityStep.act (spaceHaar a b c) (wilsonKernel a b c β) (wilsonRawVac a b c β) x =
        wilsonTopEig a b c β * wilsonRawVac a b c β x :=
  Classical.choose_spec (Classical.choose_spec (wilsonGround_exists a b c β))

theorem wilsonTopEig_pos (β : ℝ) : 0 < wilsonTopEig a b c β :=
  (wilsonRawVac_spec a b c β).2.1

private lemma wilsonRawVac_l2_pos (β : ℝ) :
    0 < ∫ x, (wilsonRawVac a b c β x) ^ 2 ∂spaceHaar a b c := by
  have hd := (wilsonRawVac_spec a b c β).1
  exact cp_pos (a := fun _ => 1) (hd.cont.pow 2) (fun x => sq_nonneg _) (sq_pos_of_pos (hd.pos _))

def wilsonVacFn (β : ℝ) (x : SpaceRect a b c) : ℝ :=
  wilsonRawVac a b c β x / Real.sqrt (∫ y, (wilsonRawVac a b c β y) ^ 2 ∂spaceHaar a b c)

lemma continuous_wilsonVacFn (β : ℝ) : Continuous (wilsonVacFn a b c β) :=
  (wilsonRawVac_spec a b c β).1.cont.div_const _

lemma wilsonVacFn_pos (β : ℝ) (x : SpaceRect a b c) : 0 < wilsonVacFn a b c β x :=
  div_pos ((wilsonRawVac_spec a b c β).1.pos x) (Real.sqrt_pos.mpr (wilsonRawVac_l2_pos a b c β))

lemma wilsonVacFn_eig (β : ℝ) (x : SpaceRect a b c) :
    ∫ y, wilsonKernel a b c β x y * wilsonVacFn a b c β y ∂spaceHaar a b c =
      wilsonTopEig a b c β * wilsonVacFn a b c β x := by
  unfold wilsonVacFn
  have h1 : (fun y => wilsonKernel a b c β x y *
      (wilsonRawVac a b c β y / Real.sqrt (∫ z, (wilsonRawVac a b c β z) ^ 2 ∂spaceHaar a b c))) =
      fun y => (wilsonKernel a b c β x y * wilsonRawVac a b c β y) /
        Real.sqrt (∫ z, (wilsonRawVac a b c β z) ^ 2 ∂spaceHaar a b c) := by
    funext y; ring
  rw [h1, integral_div]
  change RigidityStep.act (spaceHaar a b c) (wilsonKernel a b c β) (wilsonRawVac a b c β) x / _ = _
  rw [(wilsonRawVac_spec a b c β).2.2 x]
  ring

def wilsonVac (β : ℝ) : LatticeL2 a b c :=
  toLpCont (wilsonVacFn a b c β) (continuous_wilsonVacFn a b c β)

theorem wilsonVac_norm (β : ℝ) : ‖wilsonVac a b c β‖ = 1 := by
  have hsq : ‖wilsonVac a b c β‖ ^ 2 = 1 := by
    rw [wilsonVac, norm_sq_toLpCont]
    set S := ∫ y, (wilsonRawVac a b c β y) ^ 2 ∂spaceHaar a b c
    have hS : 0 < S := wilsonRawVac_l2_pos a b c β
    have hrew : (fun x => (wilsonVacFn a b c β x) ^ 2) = fun x => (wilsonRawVac a b c β x) ^ 2 / S := by
      funext x
      unfold wilsonVacFn
      rw [div_pow, Real.sq_sqrt hS.le]
    rw [hrew, integral_div, div_self hS.ne']
  nlinarith [norm_nonneg (wilsonVac a b c β), sq_nonneg (‖wilsonVac a b c β‖ - 1)]

theorem wilsonTransferCLM_vac (β : ℝ) :
    wilsonTransferCLM a b c β (wilsonVac a b c β) = wilsonTopEig a b c β • wilsonVac a b c β := by
  rw [wilsonTransferCLM, kernelCLM_apply, wilsonVac, ← toLpCont_smul]
  refine toLpCont_congr _ _ fun x => ?_
  rw [kernelApply_toLpCont]
  exact wilsonVacFn_eig a b c β x

theorem wilsonVac_mem_physSpace (β : ℝ) : wilsonVac a b c β ∈ physSpace a b c := by
  have h := wilsonTransferCLM_mem_physSpace a b c β (wilsonVac a b c β)
  rw [wilsonTransferCLM_vac] at h
  have hinv := (physSpace a b c).smul_mem (wilsonTopEig a b c β)⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ (wilsonTopEig_pos a b c β).ne', one_smul] at hinv

def wilsonPhysVac (β : ℝ) : physSpace a b c :=
  ⟨wilsonVac a b c β, wilsonVac_mem_physSpace a b c β⟩

theorem wilsonPhysVac_norm (β : ℝ) : ‖wilsonPhysVac a b c β‖ = 1 :=
  wilsonVac_norm a b c β

theorem wilsonPhysTransfer_vac (β : ℝ) :
    wilsonPhysTransfer a b c β (wilsonPhysVac a b c β) =
      wilsonTopEig a b c β • wilsonPhysVac a b c β := by
  apply Subtype.ext
  exact wilsonTransferCLM_vac a b c β

private lemma continuous_rayleigh_le_topEig (β : ℝ) {u : SpaceRect a b c → ℝ} (hu : Continuous u) :
    dot (spaceHaar a b c) u (RigidityStep.act (spaceHaar a b c) (wilsonKernel a b c β) u) ≤
      wilsonTopEig a b c β * dot (spaceHaar a b c) u u := by
  have hd := (wilsonRawVac_spec a b c β).1
  have heig := (wilsonRawVac_spec a b c β).2.2
  have hcomp := RigidityStep.comparison (continuous_wilsonKernel a b c β)
    (wilsonKernel_pos a b c β) hd hu
  dsimp only at hcomp
  let g : SpaceRect a b c → ℝ := fun x => u x ^ 2 / wilsonRawVac a b c β x
  have hg : Continuous g := (hu.pow 2).div hd.cont fun x => (hd.pos x).ne'
  have h1 : dot (spaceHaar a b c) g
      (RigidityStep.act (spaceHaar a b c) (wilsonKernel a b c β) (wilsonRawVac a b c β)) =
      wilsonTopEig a b c β * dot (spaceHaar a b c) u u := by
    unfold dot
    simp_rw [heig]
    have hre : (fun x => g x * (wilsonTopEig a b c β * wilsonRawVac a b c β x)) =
        fun x => wilsonTopEig a b c β * (u x * u x) := by
      funext x
      dsimp only [g]
      have hw := (hd.pos x).ne'
      field_simp [hw]
    rw [hre, integral_const_mul]
  have h2 : dot (spaceHaar a b c) (wilsonRawVac a b c β)
      (RigidityStep.act (spaceHaar a b c) (wilsonKernel a b c β) g) =
      wilsonTopEig a b c β * dot (spaceHaar a b c) u u := by
    have hsym := kernelCLM_symm (μ := spaceHaar a b c) (continuous_wilsonKernel a b c β)
      (wilsonKernel_symm a b c β) (toLpCont (wilsonRawVac a b c β) hd.cont) (toLpCont g hg)
    rw [kernelCLM_apply, kernelCLM_apply, inner_toLpCont_toLpCont, inner_toLpCont_toLpCont] at hsym
    simp_rw [kernelApply_toLpCont] at hsym
    have hswap : dot (spaceHaar a b c) (wilsonRawVac a b c β)
        (RigidityStep.act (spaceHaar a b c) (wilsonKernel a b c β) g) =
        dot (spaceHaar a b c) g
          (RigidityStep.act (spaceHaar a b c) (wilsonKernel a b c β) (wilsonRawVac a b c β)) := by
      unfold dot RigidityStep.act
      have hcomm : (∫ x, RigidityStep.act (spaceHaar a b c) (wilsonKernel a b c β)
          (wilsonRawVac a b c β) x * g x ∂spaceHaar a b c) =
          ∫ x, g x * RigidityStep.act (spaceHaar a b c) (wilsonKernel a b c β)
            (wilsonRawVac a b c β) x ∂spaceHaar a b c :=
        integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
      exact hsym.symm.trans hcomm
    rw [hswap, h1]
  linarith

theorem wilsonTopEig_simple (β : ℝ) {v : LatticeL2 a b c}
    (hv : wilsonTransferCLM a b c β v = wilsonTopEig a b c β • v) :
    v ∈ Submodule.span ℝ ({wilsonVac a b c β} : Set (LatticeL2 a b c)) := by
  have hlam := wilsonTopEig_pos a b c β
  have hd := (wilsonRawVac_spec a b c β).1
  have heig := (wilsonRawVac_spec a b c β).2.2

  let u : SpaceRect a b c → ℝ := fun x =>
    (wilsonTopEig a b c β)⁻¹ *
      kernelApply (μ := spaceHaar a b c) (wilsonKernel a b c β) (continuous_wilsonKernel a b c β) v x
  have hu : Continuous u := continuous_const.mul (continuous_kernelApply _ _ v)
  have hv_eq : v = toLpCont u hu := by
    have h1 : v = (wilsonTopEig a b c β)⁻¹ • wilsonTransferCLM a b c β v := by
      rw [hv, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
    rw [h1, wilsonTransferCLM, kernelCLM_apply, ← toLpCont_smul]
  have hu_eig : ∀ x, RigidityStep.act (spaceHaar a b c) (wilsonKernel a b c β) u x =
      wilsonTopEig a b c β * u x := by
    intro x
    have hT : toLpCont (μ := spaceHaar a b c)
        (RigidityStep.act (spaceHaar a b c) (wilsonKernel a b c β) u)
        (RigidityStep.act_cont (continuous_wilsonKernel a b c β) hu) =
        toLpCont (μ := spaceHaar a b c)
        (fun y => wilsonTopEig a b c β * u y) (continuous_const.mul hu) := by
      have hL : wilsonTransferCLM a b c β (toLpCont u hu) =
          toLpCont (μ := spaceHaar a b c)
            (RigidityStep.act (spaceHaar a b c) (wilsonKernel a b c β) u)
            (RigidityStep.act_cont (continuous_wilsonKernel a b c β) hu) := by
        rw [wilsonTransferCLM, kernelCLM_apply]
        refine toLpCont_congr _ _ fun y => kernelApply_toLpCont _ _ _ _ y
      rw [← hL, ← hv_eq, hv, hv_eq, ← toLpCont_smul]
    have hdiff : toLpCont (μ := spaceHaar a b c)
        (fun y => RigidityStep.act (spaceHaar a b c) (wilsonKernel a b c β) u y -
          wilsonTopEig a b c β * u y)
        ((RigidityStep.act_cont (continuous_wilsonKernel a b c β) hu).sub (continuous_const.mul hu)) = 0 :=
      (toLpCont_sub (μ := spaceHaar a b c)
        (RigidityStep.act (spaceHaar a b c) (wilsonKernel a b c β) u)
        (fun y => wilsonTopEig a b c β * u y)
        (RigidityStep.act_cont (continuous_wilsonKernel a b c β) hu)
        (continuous_const.mul hu)).trans (by rw [hT, sub_self])
    exact sub_eq_zero.mp (continuous_eq_zero_of_toLpCont_eq_zero _ hdiff x)

  let w := wilsonRawVac a b c β
  let x₀ : SpaceRect a b c := fun _ => 1
  have hprop : ∀ x, u x = (u x₀ / w x₀) * w x :=
    pos_symm_kernel_eig_proportional (μ := spaceHaar a b c)
      (continuous_wilsonKernel a b c β) (wilsonKernel_pos a b c β) (wilsonKernel_symm a b c β)
      hd.cont hd.pos heig hu hu_eig x₀
  let c₀ : ℝ := (u x₀ / w x₀) * Real.sqrt (∫ y, (w y) ^ 2 ∂spaceHaar a b c)
  rw [Submodule.mem_span_singleton]
  refine ⟨c₀, ?_⟩
  rw [hv_eq, wilsonVac, ← toLpCont_smul]
  refine toLpCont_congr _ _ fun x => ?_
  have hrt : Real.sqrt (∫ y, (w y) ^ 2 ∂spaceHaar a b c) ≠ 0 :=
    (Real.sqrt_pos.mpr (wilsonRawVac_l2_pos a b c β)).ne'
  rw [hprop x]
  dsimp only [c₀, wilsonVacFn, w] at hrt ⊢
  field_simp [hrt]

theorem wilsonPhysVac_mem_neutral_sector (β : ℝ) :
    wilsonPhysVac a b c β ∈ fluxSector a b c (fun _ => false) := by
  intro α
  rw [fluxSign_false, one_smul]
  change centerUnitary a b c α (wilsonVac a b c β) = wilsonVac a b c β
  have heig : wilsonTransferCLM a b c β (centerUnitary a b c α (wilsonVac a b c β)) =
      wilsonTopEig a b c β • centerUnitary a b c α (wilsonVac a b c β) := by
    rw [← wilsonTransferCLM_comm_centerUnitary, wilsonTransferCLM_vac, map_smul]
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (wilsonTopEig_simple a b c β heig)
  have hnorm : |r| = 1 := by
    have h1 : ‖centerUnitary a b c α (wilsonVac a b c β)‖ = 1 := by
      rw [(centerUnitary a b c α).norm_map, wilsonVac_norm]
    rw [← hr, norm_smul, Real.norm_eq_abs, wilsonVac_norm, mul_one] at h1
    exact h1
  have hr_pos : 0 < r := by
    have hinner : 0 < inner ℝ (wilsonVac a b c β) (centerUnitary a b c α (wilsonVac a b c β)) := by
      rw [wilsonVac, centerUnitary, compMeasurePreserving_toLpCont (continuous_centerTwist a b c α)
        (measurePreserving_centerTwist a b c α), inner_toLpCont_toLpCont]
      exact cp_pos (a := fun _ => 1)
        ((continuous_wilsonVacFn a b c β).mul
          ((continuous_wilsonVacFn a b c β).comp (continuous_centerTwist a b c α)))
        (fun x => mul_nonneg (wilsonVacFn_pos a b c β x).le (wilsonVacFn_pos a b c β _).le)
        (mul_pos (wilsonVacFn_pos a b c β _) (wilsonVacFn_pos a b c β _))
    rw [← hr, real_inner_smul_right, real_inner_self_eq_norm_sq, wilsonVac_norm, one_pow, mul_one] at hinner
    exact hinner
  have hr1 : r = 1 := by rwa [abs_of_pos hr_pos] at hnorm
  rw [← hr, hr1, one_smul]

theorem fluxSector_orth_vac (β : ℝ) {e : Fin 3 → Bool} (he : e ≠ fun _ => false)
    {ψ : physSpace a b c} (hψ : ψ ∈ fluxSector a b c e) :
    inner ℝ ψ (wilsonPhysVac a b c β) = 0 :=
  fluxSector_orthogonal a b c he hψ (wilsonPhysVac_mem_neutral_sector a b c β)

theorem wilsonPhysTransfer_zero_gap {a_time m : ℝ} (ha : 0 < a_time) (hm : 0 < m) :
    TransferGap (wilsonPhysTransfer a b c 0) (wilsonPhysVac a b c 0)
      (wilsonTopEig a b c 0) a_time m := by
  refine TransferGap.of_zero_restriction (wilsonTopEig_pos a b c 0) ha hm
    (wilsonPhysVac_norm a b c 0) (wilsonPhysTransfer_vac a b c 0)
    (wilsonPhysTransfer_symm a b c 0) (wilsonPhysTransfer_nonneg a b c le_rfl) ?_
  intro ψ hψ

  let oneVec : LatticeL2 a b c := toLpCont (fun _ => (1 : ℝ)) continuous_const
  have hT_one : ∀ f : LatticeL2 a b c,
      wilsonTransferCLM a b c 0 f = inner ℝ oneVec f • oneVec := by
    intro f
    rw [wilsonTransferCLM, kernelCLM_apply, ← toLpCont_smul]
    refine toLpCont_congr _ _ fun x => ?_
    rw [kernelApply_eq_integral, inner_toLpCont_left]
    simp [wilsonKernel_zero]
  have hvac_span : wilsonVac a b c 0 ∈ Submodule.span ℝ ({oneVec} : Set (LatticeL2 a b c)) := by
    have h1 := wilsonTransferCLM_vac a b c 0
    rw [hT_one] at h1
    rw [Submodule.mem_span_singleton]
    refine ⟨(wilsonTopEig a b c 0)⁻¹ * inner ℝ oneVec (wilsonVac a b c 0), ?_⟩
    rw [mul_smul, h1, smul_smul, inv_mul_cancel₀ (wilsonTopEig_pos a b c 0).ne', one_smul]
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hvac_span
  have hc₁_ne : c₁ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc₁
    have hn := wilsonVac_norm a b c 0
    rw [← hc₁, norm_zero] at hn
    norm_num at hn
  have horth : inner ℝ oneVec ψ.1 = 0 := by
    have h0 : inner ℝ ψ.1 (wilsonVac a b c 0) = 0 := hψ
    rw [← hc₁, real_inner_smul_right, real_inner_comm] at h0
    exact (mul_eq_zero.mp h0).resolve_left hc₁_ne
  apply Subtype.ext
  change wilsonTransferCLM a b c 0 ψ.1 = 0
  rw [hT_one, horth, zero_smul]

abbrev NonzeroEig (β : ℝ) : Type :=
  {μ : ℝ // μ ≠ 0 ∧ Module.End.HasEigenvalue
    (wilsonTransferCLM a b c β : Module.End ℝ (LatticeL2 a b c)) μ}

lemma finiteDimensional_eigenspace_wilson (β : ℝ) (μ : NonzeroEig a b c β) :
    FiniteDimensional ℝ
      (Module.End.eigenspace (wilsonTransferCLM a b c β : Module.End ℝ (LatticeL2 a b c)) μ.1) :=
  ContinuousLinearMap.finite_dimensional_eigenspace (isCompactOperator_wilsonTransfer a b c β)
    μ.1 μ.2.1

abbrev EigIdx (β : ℝ) : Type :=
  Σ μ : NonzeroEig a b c β,
    Fin (Module.finrank ℝ
      (Module.End.eigenspace (wilsonTransferCLM a b c β : Module.End ℝ (LatticeL2 a b c)) μ.1))

def eigVal (β : ℝ) (i : EigIdx a b c β) : ℝ := i.1.1

def eigVec (β : ℝ) (i : EigIdx a b c β) : LatticeL2 a b c :=
  haveI := finiteDimensional_eigenspace_wilson a b c β i.1
  (stdOrthonormalBasis ℝ
    (Module.End.eigenspace (wilsonTransferCLM a b c β : Module.End ℝ (LatticeL2 a b c)) i.1.1)
    i.2 : LatticeL2 a b c)

lemma eigVec_mem_eigenspace (β : ℝ) (i : EigIdx a b c β) :
    eigVec a b c β i ∈
      Module.End.eigenspace (wilsonTransferCLM a b c β : Module.End ℝ (LatticeL2 a b c)) (eigVal a b c β i) := by
  have := finiteDimensional_eigenspace_wilson a b c β i.1
  exact (stdOrthonormalBasis ℝ _ i.2).2

lemma wilsonTransferCLM_eigVec (β : ℝ) (i : EigIdx a b c β) :
    wilsonTransferCLM a b c β (eigVec a b c β i) = eigVal a b c β i • eigVec a b c β i :=
  Module.End.mem_eigenspace_iff.mp (eigVec_mem_eigenspace a b c β i)

lemma eigVec_orthonormal (β : ℝ) : Orthonormal ℝ (eigVec a b c β) := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hμ : i.1 = j.1
  · rcases i with ⟨μ₁, k₁⟩
    rcases j with ⟨μ₂, k₂⟩
    dsimp only at hμ
    subst hμ
    have := finiteDimensional_eigenspace_wilson a b c β μ₁
    have h := orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ
      (Module.End.eigenspace (wilsonTransferCLM a b c β : Module.End ℝ (LatticeL2 a b c)) μ₁.1)).orthonormal k₁ k₂
    have hinner : inner ℝ (eigVec a b c β ⟨μ₁, k₁⟩) (eigVec a b c β ⟨μ₁, k₂⟩) =
        if k₁ = k₂ then 1 else 0 := h
    by_cases hk : k₁ = k₂
    · subst hk
      simpa using hinner
    · have hne : (⟨μ₁, k₁⟩ : EigIdx a b c β) ≠ ⟨μ₁, k₂⟩ := fun he => hk (by cases he; rfl)
      simp only [hne, ↓reduceIte]
      simpa [hk] using hinner
  · have hne : i ≠ j := fun he => hμ (congrArg Sigma.fst he)
    simp only [hne, ↓reduceIte]
    have hval_ne : eigVal a b c β i ≠ eigVal a b c β j := fun hv => hμ (Subtype.ext hv)
    have hsym := wilsonTransferCLM_symm a b c β (eigVec a b c β i) (eigVec a b c β j)
    rw [wilsonTransferCLM_eigVec, wilsonTransferCLM_eigVec,
      real_inner_smul_left, real_inner_smul_right] at hsym
    have hsub : (eigVal a b c β i - eigVal a b c β j) * inner ℝ (eigVec a b c β i) (eigVec a b c β j) = 0 := by
      linarith
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hval_ne)

lemma eigVal_bounds {β : ℝ} (hβ : 0 ≤ β) (i : EigIdx a b c β) :
    0 < eigVal a b c β i ∧ eigVal a b c β i ≤ wilsonTopEig a b c β := by
  have hne : eigVal a b c β i ≠ 0 := i.1.2.1
  have hnn : 0 ≤ eigVal a b c β i :=
    eigenvalue_nonneg_of_nonneg i.1.2.2 (fun f => wilsonTransferCLM_nonneg a b c hβ f)
  have hpos : 0 < eigVal a b c β i := lt_of_le_of_ne hnn (Ne.symm hne)
  let u : SpaceRect a b c → ℝ := fun x =>
    (eigVal a b c β i)⁻¹ *
      kernelApply (μ := spaceHaar a b c) (wilsonKernel a b c β) (continuous_wilsonKernel a b c β)
        (eigVec a b c β i) x
  have hu : Continuous u := continuous_const.mul (continuous_kernelApply _ _ _)
  have hv_eq : eigVec a b c β i = toLpCont u hu := by
    have h1 : eigVec a b c β i = (eigVal a b c β i)⁻¹ • wilsonTransferCLM a b c β (eigVec a b c β i) := by
      rw [wilsonTransferCLM_eigVec, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [h1, wilsonTransferCLM, kernelCLM_apply, ← toLpCont_smul]
  have hray := continuous_rayleigh_le_topEig a b c β hu
  have hdot_self : dot (spaceHaar a b c) u u = 1 := by
    have h1 := norm_sq_toLpCont (μ := spaceHaar a b c) u hu
    rw [← hv_eq, (eigVec_orthonormal a b c β).1 i, one_pow] at h1
    unfold dot
    simpa [sq] using h1.symm
  have hdot_act : dot (spaceHaar a b c) u
      (RigidityStep.act (spaceHaar a b c) (wilsonKernel a b c β) u) = eigVal a b c β i := by
    have h1 : inner ℝ (eigVec a b c β i) (wilsonTransferCLM a b c β (eigVec a b c β i)) =
        eigVal a b c β i := by
      rw [wilsonTransferCLM_eigVec, real_inner_smul_right, real_inner_self_eq_norm_sq,
        (eigVec_orthonormal a b c β).1 i, one_pow, mul_one]
    rw [← h1]
    conv_rhs => rw [hv_eq, wilsonTransferCLM, kernelCLM_apply, inner_toLpCont_toLpCont]
    unfold dot RigidityStep.act
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [kernelApply_toLpCont]
  rw [hdot_self, hdot_act, mul_one] at hray
  exact ⟨hpos, hray⟩

instance countable_eigIdx (β : ℝ) : Countable (EigIdx a b c β) := by
  have hK := continuous_wilsonKernel a b c β
  have hrow_cont : Continuous (fun x => ‖kRow (μ := spaceHaar a b c) (wilsonKernel a b c β) hK x‖ ^ 2) :=
    ((continuous_kRow _ hK).norm).pow 2
  have hsum : Summable (fun i : EigIdx a b c β => (eigVal a b c β i) ^ 2) := by
    refine summable_of_sum_le (fun i => sq_nonneg _) (c := ∫ x, ‖kRow (μ := spaceHaar a b c)
        (wilsonKernel a b c β) hK x‖ ^ 2 ∂spaceHaar a b c) fun F => ?_
    have hterm : ∀ i : EigIdx a b c β, (eigVal a b c β i) ^ 2 =
        ∫ x, (inner ℝ (kRow (μ := spaceHaar a b c) (wilsonKernel a b c β) hK x)
          (eigVec a b c β i)) ^ 2 ∂spaceHaar a b c := by
      intro i
      have h1 : ‖wilsonTransferCLM a b c β (eigVec a b c β i)‖ ^ 2 = (eigVal a b c β i) ^ 2 := by
        rw [wilsonTransferCLM_eigVec, norm_smul, Real.norm_eq_abs,
          (eigVec_orthonormal a b c β).1 i, mul_one, sq_abs]
      rw [← h1, wilsonTransferCLM, kernelCLM_apply, norm_sq_toLpCont]
      rfl
    simp_rw [hterm]
    have hint_i : ∀ i ∈ F, Integrable (fun x =>
        (inner ℝ (kRow (μ := spaceHaar a b c) (wilsonKernel a b c β) hK x)
          (eigVec a b c β i)) ^ 2) (spaceHaar a b c) :=
      fun i _ => ci ((continuous_kernelApply _ hK (eigVec a b c β i)).pow 2)
    rw [← integral_finsetSum F hint_i]
    refine integral_mono (integrable_finsetSum F hint_i) (ci hrow_cont) fun x => ?_
    have hbes := (eigVec_orthonormal a b c β).sum_inner_products_le (s := F)
      (kRow (μ := spaceHaar a b c) (wilsonKernel a b c β) hK x)
    refine le_trans ?_ hbes
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  have hsupp : Function.support (fun i : EigIdx a b c β => (eigVal a b c β i) ^ 2) = Set.univ := by
    ext i
    simp [Function.mem_support, eigVal, i.1.2.1]
  have hcnt : (Set.univ : Set (EigIdx a b c β)).Countable := by
    rw [← hsupp]
    exact hsum.countable_support
  exact Set.countable_univ_iff.mp hcnt

private abbrev KerOrth (β : ℝ) : Submodule ℝ (LatticeL2 a b c) :=
  (LinearMap.ker (wilsonTransferCLM a b c β : LatticeL2 a b c →ₗ[ℝ] LatticeL2 a b c))ᗮ

private lemma eigVec_mem_kerOrth (β : ℝ) (i : EigIdx a b c β) :
    eigVec a b c β i ∈ KerOrth a b c β := by
  rw [Submodule.mem_orthogonal]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  change wilsonTransferCLM a b c β v = 0 at hv
  have h1 : inner ℝ v (wilsonTransferCLM a b c β (eigVec a b c β i)) = 0 := by
    rw [← wilsonTransferCLM_symm, hv, inner_zero_left]
  rw [wilsonTransferCLM_eigVec, real_inner_smul_right] at h1
  exact (mul_eq_zero.mp h1).resolve_left i.1.2.1

private def eigVecKerOrth (β : ℝ) (i : EigIdx a b c β) : KerOrth a b c β :=
  ⟨eigVec a b c β i, eigVec_mem_kerOrth a b c β i⟩

private def wilsonHilbertBasis (β : ℝ) : HilbertBasis (EigIdx a b c β) ℝ (KerOrth a b c β) := by
  have hon : Orthonormal ℝ (eigVecKerOrth a b c β) := by
    rw [orthonormal_iff_ite]
    intro i j
    exact orthonormal_iff_ite.mp (eigVec_orthonormal a b c β) i j
  refine HilbertBasis.mkOfOrthogonalEqBot hon ?_
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hbot : (⨆ μ : ℝ, Module.End.eigenspace
      (wilsonTransferCLM a b c β : Module.End ℝ (LatticeL2 a b c)) μ)ᗮ = ⊥ :=
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
      (isCompactOperator_wilsonTransfer a b c β) (wilsonTransferCLM_isSymmetric a b c β)
  have hv_mem : v.1 ∈ (⨆ μ : ℝ, Module.End.eigenspace
      (wilsonTransferCLM a b c β : Module.End ℝ (LatticeL2 a b c)) μ)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hv_iInf : v.1 ∈ ⨅ μ : ℝ, (Module.End.eigenspace
        (wilsonTransferCLM a b c β : Module.End ℝ (LatticeL2 a b c)) μ)ᗮ := by
      rw [Submodule.mem_iInf]
      intro μ
      by_cases hμ0 : μ = 0
      · subst hμ0
        have hker : Module.End.eigenspace
            (wilsonTransferCLM a b c β : Module.End ℝ (LatticeL2 a b c)) 0 =
            LinearMap.ker (wilsonTransferCLM a b c β : LatticeL2 a b c →ₗ[ℝ] LatticeL2 a b c) := by
          ext x; simp [LinearMap.mem_ker]
        rw [hker]; exact v.2
      · by_cases heig : Module.End.HasEigenvalue
            (wilsonTransferCLM a b c β : Module.End ℝ (LatticeL2 a b c)) μ
        · rw [Submodule.mem_orthogonal]
          intro u hu
          let μ' : NonzeroEig a b c β := ⟨μ, hμ0, heig⟩
          have := finiteDimensional_eigenspace_wilson a b c β μ'
          let bas := stdOrthonormalBasis ℝ
            (Module.End.eigenspace (wilsonTransferCLM a b c β : Module.End ℝ (LatticeL2 a b c)) μ)
          have hu_repr : (⟨u, hu⟩ : Module.End.eigenspace _ μ) =
              ∑ k, bas.repr ⟨u, hu⟩ k • bas k := (bas.sum_repr ⟨u, hu⟩).symm
          have hu_coe : u = ∑ k, bas.repr ⟨u, hu⟩ k • eigVec a b c β ⟨μ', k⟩ := by
            have := congrArg Subtype.val hu_repr
            simpa [eigVec, bas, μ'] using this
          rw [hu_coe, sum_inner]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [real_inner_smul_left]
          have horth : inner ℝ (eigVecKerOrth a b c β ⟨μ', k⟩) v = 0 :=
            (Submodule.mem_orthogonal _ _).mp hv _ (Submodule.subset_span ⟨⟨μ', k⟩, rfl⟩)
          change bas.repr ⟨u, hu⟩ k * inner ℝ (eigVecKerOrth a b c β ⟨μ', k⟩) v = 0
          rw [horth, mul_zero]
        · have hbot' : Module.End.eigenspace
              (wilsonTransferCLM a b c β : Module.End ℝ (LatticeL2 a b c)) μ = ⊥ :=
            Module.End.hasEigenvalue_iff.not_left.mp heig
          rw [hbot', Submodule.bot_orthogonal_eq_top]
          trivial
    rw [Submodule.iInf_orthogonal] at hv_iInf
    exact (Submodule.mem_orthogonal _ _).mp hv_iInf w hw
  rw [hbot, Submodule.mem_bot] at hv_mem
  exact Subtype.ext hv_mem

private lemma wilsonHilbertBasis_apply (β : ℝ) (i : EigIdx a b c β) :
    wilsonHilbertBasis a b c β i = eigVecKerOrth a b c β i := by
  unfold wilsonHilbertBasis
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

private lemma kRow_mem_kerOrth (β : ℝ) (x : SpaceRect a b c) :
    kRow (μ := spaceHaar a b c) (wilsonKernel a b c β) (continuous_wilsonKernel a b c β) x ∈
      KerOrth a b c β := by
  rw [Submodule.mem_orthogonal]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have hv' : toLpCont (kernelApply (μ := spaceHaar a b c) (wilsonKernel a b c β)
      (continuous_wilsonKernel a b c β) v)
      (continuous_kernelApply _ _ v) = 0 := hv
  have h0 := continuous_eq_zero_of_toLpCont_eq_zero (μ := spaceHaar a b c) _ hv' x
  rw [real_inner_comm]
  exact h0

private def kRowPow (β : ℝ) (m : ℕ) (x : SpaceRect a b c) : LatticeL2 a b c :=
  toLpCont (wilsonKernelPow a b c β m x)
    ((continuous_wilsonKernelPow a b c β m).comp (continuous_const.prodMk continuous_id))

private lemma wilsonTransferCLM_kRowPow (β : ℝ) (m : ℕ) (x : SpaceRect a b c) :
    wilsonTransferCLM a b c β (kRowPow a b c β m x) = kRowPow a b c β (m + 1) x := by
  rw [wilsonTransferCLM, kernelCLM_apply]
  unfold kRowPow
  refine toLpCont_congr _ _ fun y => ?_
  rw [kernelApply_toLpCont]
  change (∫ z, wilsonKernel a b c β y z * wilsonKernelPow a b c β m x z ∂spaceHaar a b c) =
    ∫ z, wilsonKernelPow a b c β m x z * wilsonKernel a b c β z y ∂spaceHaar a b c
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [wilsonKernel_symm a b c β y z, mul_comm]

private lemma inner_eigVec_kRowPow (β : ℝ) (m : ℕ) (x : SpaceRect a b c) (i : EigIdx a b c β) :
    inner ℝ (eigVec a b c β i) (kRowPow a b c β m x) =
      (eigVal a b c β i) ^ m *
        inner ℝ (eigVec a b c β i)
          (kRow (μ := spaceHaar a b c) (wilsonKernel a b c β) (continuous_wilsonKernel a b c β) x) := by
  induction m with
  | zero =>
    simp [kRowPow, kRow, wilsonKernelPow]
  | succ m ih =>
    rw [← wilsonTransferCLM_kRowPow, ← wilsonTransferCLM_symm, wilsonTransferCLM_eigVec,
      real_inner_smul_left, ih, pow_succ']
    ring

private lemma kRowPow_mem_kerOrth (β : ℝ) (m : ℕ) (x : SpaceRect a b c) :
    kRowPow a b c β m x ∈ KerOrth a b c β := by
  cases m with
  | zero => exact kRow_mem_kerOrth a b c β x
  | succ m =>
    rw [← wilsonTransferCLM_kRowPow, Submodule.mem_orthogonal]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    change wilsonTransferCLM a b c β v = 0 at hv
    rw [← wilsonTransferCLM_symm, hv, inner_zero_left]

private lemma wilsonKernelPow_diag_hasSum (β : ℝ) (m : ℕ) (x : SpaceRect a b c) :
    HasSum (fun i : EigIdx a b c β =>
      (eigVal a b c β i) ^ m *
        (inner ℝ (eigVec a b c β i)
          (kRow (μ := spaceHaar a b c) (wilsonKernel a b c β) (continuous_wilsonKernel a b c β) x)) ^ 2)
      (wilsonKernelPow a b c β (m + 1) x x) := by
  have hdiag : wilsonKernelPow a b c β (m + 1) x x =
      inner ℝ (kRow (μ := spaceHaar a b c) (wilsonKernel a b c β) (continuous_wilsonKernel a b c β) x)
        (kRowPow a b c β m x) := by
    rw [kRow, kRowPow, inner_toLpCont_toLpCont]
    change (∫ z, wilsonKernelPow a b c β m x z * wilsonKernel a b c β z x ∂spaceHaar a b c) =
      ∫ z, wilsonKernel a b c β x z * wilsonKernelPow a b c β m x z ∂spaceHaar a b c
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [wilsonKernel_symm a b c β x z, mul_comm]
  rw [hdiag]
  have hP := (wilsonHilbertBasis a b c β).hasSum_inner_mul_inner
    ⟨kRow (μ := spaceHaar a b c) (wilsonKernel a b c β) (continuous_wilsonKernel a b c β) x,
      kRow_mem_kerOrth a b c β x⟩
    ⟨kRowPow a b c β m x, kRowPow_mem_kerOrth a b c β m x⟩
  refine hP.congr_fun fun i => ?_
  rw [wilsonHilbertBasis_apply]
  change _ = inner ℝ (kRow (μ := spaceHaar a b c) (wilsonKernel a b c β)
      (continuous_wilsonKernel a b c β) x) (eigVec a b c β i) *
      inner ℝ (eigVec a b c β i) (kRowPow a b c β m x)
  rw [inner_eigVec_kRowPow, real_inner_comm (kRow _ _ x)]
  ring

lemma exists_unique_vacIdx (β : ℝ) :
    ∃! i : EigIdx a b c β, eigVal a b c β i = wilsonTopEig a b c β := by
  have hlam := wilsonTopEig_pos a b c β
  have hvac_ne : wilsonVac a b c β ≠ 0 := by
    intro h0; have hn := wilsonVac_norm a b c β; rw [h0, norm_zero] at hn; norm_num at hn
  have heig : Module.End.HasEigenvalue
      (wilsonTransferCLM a b c β : Module.End ℝ (LatticeL2 a b c)) (wilsonTopEig a b c β) := by
    rw [Module.End.hasEigenvalue_iff]
    intro hbot
    have hmem : wilsonVac a b c β ∈ Module.End.eigenspace
        (wilsonTransferCLM a b c β : Module.End ℝ (LatticeL2 a b c)) (wilsonTopEig a b c β) :=
      Module.End.mem_eigenspace_iff.mpr (wilsonTransferCLM_vac a b c β)
    rw [hbot, Submodule.mem_bot] at hmem
    exact hvac_ne hmem
  let μ₀ : NonzeroEig a b c β := ⟨wilsonTopEig a b c β, hlam.ne', heig⟩
  have hrank : Module.finrank ℝ
      (Module.End.eigenspace (wilsonTransferCLM a b c β : Module.End ℝ (LatticeL2 a b c))
        μ₀.1) = 1 := by
    have heq : Module.End.eigenspace
        (wilsonTransferCLM a b c β : Module.End ℝ (LatticeL2 a b c)) μ₀.1 =
        Submodule.span ℝ ({wilsonVac a b c β} : Set (LatticeL2 a b c)) := by
      apply le_antisymm
      · intro v hv
        exact wilsonTopEig_simple a b c β (Module.End.mem_eigenspace_iff.mp hv)
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Module.End.mem_eigenspace_iff.mpr (wilsonTransferCLM_vac a b c β)
    rw [heq, finrank_span_singleton hvac_ne]
  refine ⟨⟨μ₀, ⟨0, by rw [hrank]; exact Nat.zero_lt_one⟩⟩, rfl, ?_⟩
  rintro ⟨μ, k⟩ hμ
  have hμeq : μ = μ₀ := Subtype.ext hμ
  subst hμeq
  congr 1
  ext
  have hk : (k : ℕ) < 1 := hrank ▸ k.2
  omega

abbrev ExcIdx (β : ℝ) : Type :=
  {i : EigIdx a b c β // eigVal a b c β i ≠ wilsonTopEig a b c β}

instance countable_excIdx (β : ℝ) : Countable (ExcIdx a b c β) := by
  infer_instance

def excEmbed (β : ℝ) : ExcIdx a b c β → ℕ :=
  Classical.choose (Countable.exists_injective_nat (ExcIdx a b c β))

lemma excEmbed_injective (β : ℝ) : Function.Injective (excEmbed a b c β) :=
  Classical.choose_spec (Countable.exists_injective_nat (ExcIdx a b c β))

def wilsonExcEig (β : ℝ) (n : ℕ) : ℝ :=
  if h : ∃ i : ExcIdx a b c β, excEmbed a b c β i = n then
    eigVal a b c β (Classical.choose h).1
  else 0

def wilsonExcRatio (β : ℝ) (n : ℕ) : ℝ :=
  wilsonExcEig a b c β n / wilsonTopEig a b c β

theorem wilsonExcRatio_mem_Icc {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    wilsonExcRatio a b c β n ∈ Set.Icc (0 : ℝ) 1 := by
  unfold wilsonExcRatio wilsonExcEig
  have hlam := wilsonTopEig_pos a b c β
  split_ifs with h
  · have hb := eigVal_bounds a b c hβ (Classical.choose h).1
    exact ⟨div_nonneg hb.1.le hlam.le, (div_le_one hlam).mpr hb.2⟩
  · simp

theorem wilsonPartitionRect_hasSum_exc {t : ℕ} (ht : 2 ≤ t) {β : ℝ} (hβ : 0 ≤ β) :
    have : NeZero t := ⟨by omega⟩
    HasSum (fun n : ℕ => (wilsonExcRatio a b c β n) ^ t)
      (Real.exp (Real.log (wilsonPartitionRect a b c t β) -
        (t : ℝ) * Real.log (wilsonTopEig a b c β)) - 1) := by
  have : NeZero t := ⟨by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, t = m + 2 := ⟨t - 2, by omega⟩
  have hlam := wilsonTopEig_pos a b c β

  obtain ⟨i₀, hi₀_eq, hi₀_uniq⟩ := exists_unique_vacIdx a b c β

  let g : ℕ → SpaceRect a b c → ℝ := fun n x =>
    if h : ∃ i : ExcIdx a b c β, excEmbed a b c β i = n then
      (eigVal a b c β (Classical.choose h).1) ^ m *
        (inner ℝ (eigVec a b c β (Classical.choose h).1)
          (kRow (μ := spaceHaar a b c) (wilsonKernel a b c β)
            (continuous_wilsonKernel a b c β) x)) ^ 2
    else 0
  have hg_cont : ∀ n, Continuous (g n) := fun n => by
    dsimp only [g]
    split_ifs
    · exact continuous_const.mul
        ((continuous_const.inner (continuous_kRow _ (continuous_wilsonKernel a b c β))).pow 2)
    · exact continuous_const
  have hg_nn : ∀ n x, 0 ≤ g n x := fun n x => by
    dsimp only [g]
    split_ifs with h
    · exact mul_nonneg (pow_nonneg (eigVal_bounds a b c hβ (Classical.choose h).1).1.le m)
        (sq_nonneg _)
    · exact le_rfl
  have hg_int : ∀ n, ∫ x, g n x ∂spaceHaar a b c = (wilsonExcEig a b c β n) ^ (m + 2) := by
    intro n
    dsimp only [g, wilsonExcEig]
    split_ifs with h
    · set j := (Classical.choose h).1
      rw [integral_const_mul]
      have hnorm : ∫ x, (inner ℝ (eigVec a b c β j)
          (kRow (μ := spaceHaar a b c) (wilsonKernel a b c β)
            (continuous_wilsonKernel a b c β) x)) ^ 2 ∂spaceHaar a b c =
          (eigVal a b c β j) ^ 2 := by
        have h1 : ‖wilsonTransferCLM a b c β (eigVec a b c β j)‖ ^ 2 = (eigVal a b c β j) ^ 2 := by
          rw [wilsonTransferCLM_eigVec, norm_smul, Real.norm_eq_abs,
            (eigVec_orthonormal a b c β).1 j, mul_one, sq_abs]
        rw [← h1, wilsonTransferCLM, kernelCLM_apply, norm_sq_toLpCont]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only [kernelApply]
        rw [real_inner_comm]
      rw [hnorm, pow_add]
    · simp

  let vacTerm : SpaceRect a b c → ℝ := fun x =>
    (wilsonTopEig a b c β) ^ m *
      (inner ℝ (eigVec a b c β i₀)
        (kRow (μ := spaceHaar a b c) (wilsonKernel a b c β)
          (continuous_wilsonKernel a b c β) x)) ^ 2
  have hvac_cont : Continuous vacTerm :=
    continuous_const.mul
      ((continuous_const.inner (continuous_kRow _ (continuous_wilsonKernel a b c β))).pow 2)
  have hvac_int : ∫ x, vacTerm x ∂spaceHaar a b c = (wilsonTopEig a b c β) ^ (m + 2) := by
    dsimp only [vacTerm]
    rw [integral_const_mul]
    have hnorm : ∫ x, (inner ℝ (eigVec a b c β i₀)
        (kRow (μ := spaceHaar a b c) (wilsonKernel a b c β)
          (continuous_wilsonKernel a b c β) x)) ^ 2 ∂spaceHaar a b c =
        (wilsonTopEig a b c β) ^ 2 := by
      have h1 : ‖wilsonTransferCLM a b c β (eigVec a b c β i₀)‖ ^ 2 =
          (wilsonTopEig a b c β) ^ 2 := by
        rw [wilsonTransferCLM_eigVec, hi₀_eq, norm_smul, Real.norm_eq_abs,
          (eigVec_orthonormal a b c β).1 i₀, mul_one, sq_abs]
      rw [← h1, wilsonTransferCLM, kernelCLM_apply, norm_sq_toLpCont]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [kernelApply]
      rw [real_inner_comm]
    rw [hnorm, pow_add]
  have hpt_hasSum : ∀ x : SpaceRect a b c,
      HasSum (fun n : ℕ => g n x) (wilsonKernelPow a b c β (m + 1) x x - vacTerm x) := by
    intro x
    have hfull := wilsonKernelPow_diag_hasSum a b c β m x
    let F : EigIdx a b c β → ℝ := fun i =>
      (eigVal a b c β i) ^ m *
        (inner ℝ (eigVec a b c β i)
          (kRow (μ := spaceHaar a b c) (wilsonKernel a b c β)
            (continuous_wilsonKernel a b c β) x)) ^ 2
    have hsub : HasSum (fun i : ExcIdx a b c β => F i.1)
        (wilsonKernelPow a b c β (m + 1) x x - vacTerm x) := by
      have hFi₀ : F i₀ = vacTerm x := by simp [F, vacTerm, hi₀_eq]
      have hdiff : HasSum (fun i : EigIdx a b c β => if i = i₀ then 0 else F i)
          (wilsonKernelPow a b c β (m + 1) x x - vacTerm x) := by
        rw [← hFi₀]
        refine (hfull.sub (hasSum_ite_eq i₀ (F i₀))).congr_fun fun i => ?_
        by_cases hi : i = i₀ <;> simp [hi, F]
      have hzero_exc : ∀ i : EigIdx a b c β,
          i ∉ Set.range (Subtype.val : ExcIdx a b c β → EigIdx a b c β) →
          (if i = i₀ then 0 else F i) = 0 := by
        intro i hi
        have heq : i = i₀ := by
          apply hi₀_uniq
          by_contra hne
          exact hi ⟨⟨i, hne⟩, rfl⟩
        simp [heq]
      have hsub' := (Function.Injective.hasSum_iff Subtype.val_injective hzero_exc).mpr hdiff
      refine hsub'.congr_fun fun i => ?_
      have hne : i.1 ≠ i₀ := fun he => i.2 (he ▸ hi₀_eq)
      simp [hne]

    have hcomp : ∀ i : ExcIdx a b c β, g (excEmbed a b c β i) x = F i.1 := by
      intro i
      dsimp only [g]
      split_ifs with h'
      · have hch : Classical.choose h' = i :=
          excEmbed_injective a b c β (Classical.choose_spec h')
        rw [hch]
      · exact absurd ⟨i, rfl⟩ h'
    have hzero : ∀ n : ℕ, n ∉ Set.range (excEmbed a b c β) → g n x = 0 := by
      intro n hn
      dsimp only [g]
      split_ifs with h'
      · exact absurd h' hn
      · rfl
    rw [← Function.Injective.hasSum_iff (excEmbed_injective a b c β) hzero]
    exact hsub.congr_fun fun i => hcomp i

  have hdiag_cont : Continuous (fun x => wilsonKernelPow a b c β (m + 1) x x) :=
    (continuous_wilsonKernelPow a b c β (m + 1)).comp (continuous_id.prodMk continuous_id)
  have hS_lim : Tendsto (fun N => ∫ x, (∑ n ∈ Finset.range N, g n x) ∂spaceHaar a b c) atTop
      (nhds (∫ x, (wilsonKernelPow a b c β (m + 1) x x - vacTerm x) ∂spaceHaar a b c)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => wilsonKernelPow a b c β (m + 1) x x)
      (fun N => (continuous_finsetSum _ fun n _ => hg_cont n).aestronglyMeasurable)
      (ci hdiag_cont)
      (fun N => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => (hpt_hasSum x).tendsto_sum_nat)
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.range N, g n x := Finset.sum_nonneg fun n _ => hg_nn n x
    rw [Real.norm_eq_abs, abs_of_nonneg hsum_nn]
    have hle : ∑ n ∈ Finset.range N, g n x ≤ wilsonKernelPow a b c β (m + 1) x x - vacTerm x :=
      (sum_le_hasSum (Finset.range N) (fun n _ => hg_nn n x) (hpt_hasSum x))
    have hvac_nn : 0 ≤ vacTerm x := mul_nonneg (pow_nonneg hlam.le m) (sq_nonneg _)
    linarith
  have hZ_eq : ∫ x, (wilsonKernelPow a b c β (m + 1) x x - vacTerm x) ∂spaceHaar a b c =
      wilsonPartitionRect a b c (m + 2) β - (wilsonTopEig a b c β) ^ (m + 2) := by
    rw [integral_sub (ci hdiag_cont) (ci hvac_cont), hvac_int]
    have htr : wilsonPartitionRect a b c (m + 2) β =
        ∫ x, wilsonKernelPow a b c β (m + 1) x x ∂spaceHaar a b c :=
      wilsonPartitionRect_eq_kernel_trace a b c (m + 2) β
    rw [htr]
  have hS_eval : ∀ N, (∫ x, (∑ n ∈ Finset.range N, g n x) ∂spaceHaar a b c) =
      ∑ n ∈ Finset.range N, (wilsonExcEig a b c β n) ^ (m + 2) := fun N => by
    rw [integral_finsetSum _ fun n _ => ci (hg_cont n)]
    exact Finset.sum_congr rfl fun n _ => hg_int n
  simp_rw [hS_eval] at hS_lim
  rw [hZ_eq] at hS_lim
  have hHasSum_eig : HasSum (fun n : ℕ => (wilsonExcEig a b c β n) ^ (m + 2))
      (wilsonPartitionRect a b c (m + 2) β - (wilsonTopEig a b c β) ^ (m + 2)) :=
    (hasSum_iff_tendsto_nat_of_nonneg (f := fun n => (wilsonExcEig a b c β n) ^ (m + 2))
      (fun n => by
        unfold wilsonExcEig
        split_ifs with h
        · exact pow_nonneg (eigVal_bounds a b c hβ (Classical.choose h).1).1.le _
        · exact pow_nonneg le_rfl _) _).mpr hS_lim

  have hHasSum_ratio := hHasSum_eig.div_const ((wilsonTopEig a b c β) ^ (m + 2))
  have hZ_pos : 0 < wilsonPartitionRect a b c (m + 2) β := wilsonPartitionRect_pos a b c (m + 2) β
  have hrhs : (wilsonPartitionRect a b c (m + 2) β - (wilsonTopEig a b c β) ^ (m + 2)) /
      (wilsonTopEig a b c β) ^ (m + 2) =
      Real.exp (Real.log (wilsonPartitionRect a b c (m + 2) β) -
        ((m + 2 : ℕ) : ℝ) * Real.log (wilsonTopEig a b c β)) - 1 := by
    rw [sub_div, div_self (pow_pos hlam (m + 2)).ne', Real.exp_sub, Real.exp_log hZ_pos,
      Real.exp_natCast_mul, Real.exp_log hlam]
  rw [hrhs] at hHasSum_ratio
  exact hHasSum_ratio.congr_fun fun n => by
    rw [wilsonExcRatio, div_pow]

theorem wilsonTransferCLM_quad_le_of_exc_le {β r : ℝ} (hβ : 0 ≤ β)
    (hr : ∀ n : ℕ, wilsonExcRatio a b c β n ≤ r)
    {ψ : LatticeL2 a b c} (hψ : inner ℝ ψ (wilsonVac a b c β) = 0) :
    inner ℝ ψ (wilsonTransferCLM a b c β ψ) ≤ (wilsonTopEig a b c β * r) * ‖ψ‖ ^ 2 := by
  have hlam := wilsonTopEig_pos a b c β
  have hT_mem : wilsonTransferCLM a b c β ψ ∈ KerOrth a b c β := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    change wilsonTransferCLM a b c β v = 0 at hv
    rw [← wilsonTransferCLM_symm, hv, inner_zero_left]

  have hrepr : HasSum (fun i : EigIdx a b c β =>
      inner ℝ (eigVec a b c β i) (wilsonTransferCLM a b c β ψ) • eigVec a b c β i)
      (wilsonTransferCLM a b c β ψ) := by
    have h1 := (wilsonHilbertBasis a b c β).hasSum_repr ⟨wilsonTransferCLM a b c β ψ, hT_mem⟩
    have h2 := h1.mapL (KerOrth a b c β).subtypeL
    refine h2.congr_fun fun i => ?_
    rw [map_smul, HilbertBasis.repr_apply_apply, wilsonHilbertBasis_apply]
    rfl
  have hquad_sum : HasSum (fun i : EigIdx a b c β =>
      eigVal a b c β i * (inner ℝ (eigVec a b c β i) ψ) ^ 2)
      (inner ℝ ψ (wilsonTransferCLM a b c β ψ)) := by
    have h2 := hrepr.mapL (innerSL ℝ ψ)
    refine h2.congr_fun fun i => ?_
    rw [innerSL_apply_apply, real_inner_smul_right, ← wilsonTransferCLM_symm,
      wilsonTransferCLM_eigVec, real_inner_smul_left, real_inner_comm ψ]
    ring

  have hterm_le : ∀ i : EigIdx a b c β,
      eigVal a b c β i * (inner ℝ (eigVec a b c β i) ψ) ^ 2 ≤
        (wilsonTopEig a b c β * r) * (inner ℝ (eigVec a b c β i) ψ) ^ 2 := by
    intro i
    by_cases hv : eigVal a b c β i = wilsonTopEig a b c β
    · have hspan : eigVec a b c β i ∈ Submodule.span ℝ ({wilsonVac a b c β} : Set (LatticeL2 a b c)) := by
        apply wilsonTopEig_simple a b c β
        rw [wilsonTransferCLM_eigVec, hv]
      obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp hspan
      have h0 : inner ℝ (eigVec a b c β i) ψ = 0 := by
        rw [← hc₀, real_inner_smul_left, real_inner_comm, hψ, mul_zero]
      rw [h0, zero_pow two_ne_zero, mul_zero, mul_zero]
    · let idx : ExcIdx a b c β := ⟨i, hv⟩
      have hratio : wilsonExcRatio a b c β (excEmbed a b c β idx) =
          eigVal a b c β i / wilsonTopEig a b c β := by
        unfold wilsonExcRatio wilsonExcEig
        split_ifs with h'
        · have hch : Classical.choose h' = idx :=
            excEmbed_injective a b c β (Classical.choose_spec h')
          rw [hch]
        · exact absurd ⟨idx, rfl⟩ h'
      have hle_eig : eigVal a b c β i ≤ wilsonTopEig a b c β * r := by
        have h1 := hr (excEmbed a b c β idx)
        rw [hratio, div_le_iff₀ hlam] at h1
        linarith
      exact mul_le_mul_of_nonneg_right hle_eig (sq_nonneg _)

  have hbes := (eigVec_orthonormal a b c β).tsum_inner_products_le ψ
  have hsumm_bes := (eigVec_orthonormal a b c β).inner_products_summable ψ
  have hsumm_sq : Summable (fun i : EigIdx a b c β => (inner ℝ (eigVec a b c β i) ψ) ^ 2) :=
    hsumm_bes.congr fun i => by rw [Real.norm_eq_abs, sq_abs]
  have htsum_le : ∑' i : EigIdx a b c β, (inner ℝ (eigVec a b c β i) ψ) ^ 2 ≤ ‖ψ‖ ^ 2 := by
    have heq : (fun i : EigIdx a b c β => (inner ℝ (eigVec a b c β i) ψ) ^ 2) =
        fun i => ‖inner ℝ (eigVec a b c β i) ψ‖ ^ 2 := funext fun i => by rw [Real.norm_eq_abs, sq_abs]
    rw [heq]; exact hbes
  have hr_nn : 0 ≤ r := by
    by_cases hne : Nonempty (ExcIdx a b c β)
    · obtain ⟨j⟩ := hne
      have h1 := (wilsonExcRatio_mem_Icc a b c hβ (excEmbed a b c β j)).1
      exact h1.trans (hr (excEmbed a b c β j))
    ·
      have h0 : ∀ i : EigIdx a b c β, eigVal a b c β i * (inner ℝ (eigVec a b c β i) ψ) ^ 2 = 0 := by
        intro i
        have hv : eigVal a b c β i = wilsonTopEig a b c β := by
          by_contra hne'
          exact hne ⟨⟨i, hne'⟩⟩
        have hspan := wilsonTopEig_simple a b c β (by rw [wilsonTransferCLM_eigVec, hv])
        obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp hspan
        have h0' : inner ℝ (eigVec a b c β i) ψ = 0 := by
          rw [← hc₀, real_inner_smul_left, real_inner_comm, hψ, mul_zero]
        rw [h0', zero_pow two_ne_zero, mul_zero]
      have hzero : inner ℝ ψ (wilsonTransferCLM a b c β ψ) = 0 :=
        hquad_sum.unique (by simpa only [h0] using hasSum_zero)
      by_contra hneg
      push Not at hneg

      have h1 := (wilsonExcRatio_mem_Icc a b c hβ 0).1
      linarith [hr 0]
  have hstep1 : inner ℝ ψ (wilsonTransferCLM a b c β ψ) ≤
      ∑' i : EigIdx a b c β, (wilsonTopEig a b c β * r) * (inner ℝ (eigVec a b c β i) ψ) ^ 2 := by
    rw [← hquad_sum.tsum_eq]
    exact hquad_sum.summable.tsum_le_tsum hterm_le (hsumm_sq.mul_left _)
  rw [tsum_mul_left] at hstep1
  exact hstep1.trans (mul_le_mul_of_nonneg_left htsum_le (mul_nonneg hlam.le hr_nn))

end WilsonTransferOperator

def wilsonTori (k : ℕ) (hk : 0 < k) (β : ℝ) (hβ : 0 ≤ β) :
    Gromov.Quantum.Thermal.Tori (wilsonLogRect k β) where
  c a b d :=
    if h : NeZero (k * a) ∧ NeZero (k * b) ∧ NeZero (k * d) then
      have := h.1; have := h.2.1; have := h.2.2
      (k : ℝ) * Real.log (wilsonTopEig (k * a) (k * b) (k * d) β)
    else 0
  r a b d n :=
    if h : NeZero (k * a) ∧ NeZero (k * b) ∧ NeZero (k * d) then
      have := h.1; have := h.2.1; have := h.2.2
      (wilsonExcRatio (k * a) (k * b) (k * d) β n) ^ k
    else 0
  ratios a b d ha hb hd n := by
    have hka : NeZero (k * a) := ⟨Nat.mul_ne_zero hk.ne' (by omega)⟩
    have hkb : NeZero (k * b) := ⟨Nat.mul_ne_zero hk.ne' (by omega)⟩
    have hkd : NeZero (k * d) := ⟨Nat.mul_ne_zero hk.ne' (by omega)⟩
    dsimp only
    split_ifs with h
    · have hmem := wilsonExcRatio_mem_Icc (k * a) (k * b) (k * d) hβ n
      exact ⟨pow_nonneg hmem.1 k, pow_le_one₀ hmem.1 hmem.2⟩
    · exact absurd ⟨hka, hkb, hkd⟩ h
  trace a b d t ha hb hd ht := by
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    have : NeZero d := ⟨by omega⟩
    have : NeZero t := ⟨by omega⟩
    have hka : NeZero (k * a) := ⟨Nat.mul_ne_zero hk.ne' (by omega)⟩
    have hkb : NeZero (k * b) := ⟨Nat.mul_ne_zero hk.ne' (by omega)⟩
    have hkd : NeZero (k * d) := ⟨Nat.mul_ne_zero hk.ne' (by omega)⟩
    have hkt : NeZero (k * t) := ⟨Nat.mul_ne_zero hk.ne' (by omega)⟩
    dsimp only
    split_ifs with h
    · rw [wilsonLogRect_apply hk β]
      have hkt2 : 2 ≤ k * t := by nlinarith
      have hmain := wilsonPartitionRect_hasSum_exc (k * a) (k * b) (k * d) hkt2 hβ
      have hmain' : HasSum (fun n => ((wilsonExcRatio (k * a) (k * b) (k * d) β n) ^ k) ^ t)
          (Real.exp (Real.log (wilsonPartitionRect (k * a) (k * b) (k * d) (k * t) β) -
            ((k * t : ℕ) : ℝ) * Real.log (wilsonTopEig (k * a) (k * b) (k * d) β)) - 1) :=
        hmain.congr_fun fun n => by rw [← pow_mul]
      have hrhs : Real.log (wilsonPartitionRect (k * a) (k * b) (k * d) (k * t) β) -
          (t : ℝ) * ((k : ℝ) * Real.log (wilsonTopEig (k * a) (k * b) (k * d) β)) =
          Real.log (wilsonPartitionRect (k * a) (k * b) (k * d) (k * t) β) -
          ((k * t : ℕ) : ℝ) * Real.log (wilsonTopEig (k * a) (k * b) (k * d) β) := by
        push_cast; ring
      rw [hrhs]
      exact hmain'
    · exact absurd ⟨hka, hkb, hkd⟩ h
  axes a b d t ha hb hd ht := wilsonLogRect_axes k hk β a b d t ha hb hd ht

theorem wilson_tori (k : ℕ) (hk : 0 < k) (β : ℝ) (hβ : 0 ≤ β) :
    Nonempty (Gromov.Quantum.Thermal.Tori (wilsonLogRect k β)) :=
  ⟨wilsonTori k hk β hβ⟩

theorem wilson_law (k : ℕ) (hk : 0 < k) (β : ℝ) (hβ : 0 ≤ β) :
    ThermalBridge.Wilson.Law k β :=
  ⟨wilsonLogRect k β, wilson_tori k hk β hβ, wilsonLogRect_matches k hk β⟩

theorem wilson_transferGap_of_defect {t n : ℕ} {β a_time : ℝ}
    (ht : 3 ≤ t) (hn : 3 * t ≤ n) (hβ : 0 ≤ β) (ha : 0 < a_time)
    (hdef : rectDefect t β ≤ 1 / 1000) :
    have : NeZero n := ⟨by omega⟩
    TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
      (wilsonTopEig n n n β) a_time (Real.log (125 / 98) / ((t : ℝ) * a_time)) := by
  have hn0 : NeZero n := ⟨by omega⟩
  let H := wilsonTori 1 (by decide) β hβ
  have hcrit := (H.criterion ht hn hdef).1
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hlog_pos : 0 < Real.log (125 / 98) := Real.log_pos (by norm_num)
  have hm_pos : 0 < Real.log (125 / 98) / ((t : ℝ) * a_time) :=
    div_pos hlog_pos (mul_pos ht_pos ha)
  refine TransferGap.of_quadratic (wilsonTopEig_pos n n n β) ha hm_pos
    (wilsonPhysVac_norm n n n β) (wilsonPhysTransfer_vac n n n β)
    (wilsonPhysTransfer_symm n n n β) (wilsonPhysTransfer_nonneg n n n hβ) ?_
  intro ψ hψ

  have hratio_le : ∀ i : ℕ, wilsonExcRatio n n n β i ≤
      Real.exp (-a_time * (Real.log (125 / 98) / ((t : ℝ) * a_time))) := by
    intro i
    have hci := hcrit i
    have hr_eq : H.r n n n i = wilsonExcRatio n n n β i := by
      dsimp only [H, wilsonTori]
      have h1n : NeZero (1 * n) := by simpa using hn0
      split_ifs with h
      · simp only [one_mul, pow_one]
      · exact absurd ⟨h1n, h1n, h1n⟩ h
    rw [hr_eq] at hci
    have hr_nn : 0 ≤ wilsonExcRatio n n n β i := (wilsonExcRatio_mem_Icc n n n hβ i).1
    have hexp_pow : (Real.exp (-a_time * (Real.log (125 / 98) / ((t : ℝ) * a_time)))) ^ t = 98 / 125 := by
      rw [← Real.exp_natCast_mul]
      have hsimp : (t : ℝ) * (-a_time * (Real.log (125 / 98) / ((t : ℝ) * a_time))) =
          -Real.log (125 / 98) := by
        field_simp [ht_pos.ne', ha.ne']
      rw [hsimp, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 125 / 98)]
      norm_num
    rw [← hexp_pow] at hci
    exact (pow_le_pow_iff_left₀ hr_nn (Real.exp_pos _).le (by omega : t ≠ 0)).mp hci
  have hq := wilsonTransferCLM_quad_le_of_exc_le n n n hβ hratio_le hψ
  exact hq

theorem wilson_transferGap_of_pressure {t n : ℕ} {β a_time : ℝ}
    (ht : 3 ≤ t) (hn : 3 * t ≤ n) (hβ : 0 ≤ β) (ha : 0 < a_time)
    (hP : ThermalBridge.Wilson.P t β ≤ 3 / 2000) :
    have : NeZero n := ⟨by omega⟩
    TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
      (wilsonTopEig n n n β) a_time (Real.log (125 / 98) / ((t : ℝ) * a_time)) := by
  have H := wilsonTori 1 (by decide) β hβ
  have hmatch := wilsonLogRect_matches 1 (by decide) β
  have hpres : ThermalBridge.pressure (wilsonLogRect 1 β) t ≤ 3 / 2000 := by
    rw [ThermalBridge.Wilson.matches_pressure hmatch ht, one_mul]
    exact hP
  have hdef : rectDefect t β ≤ 1 / 1000 := ThermalBridge.test H ht hpres
  exact wilson_transferGap_of_defect ht hn hβ ha hdef

theorem wilson_fluxSectorGap_of_defect {t n : ℕ} {β a_time : ℝ}
    (ht : 3 ≤ t) (hn : 3 * t ≤ n) (hβ : 0 ≤ β) (ha : 0 < a_time)
    (hdef : rectDefect t β ≤ 1 / 1000)
    (e : Fin 3 → Bool) (he : e ≠ fun _ => false) :
    have : NeZero n := ⟨by omega⟩
    SelectedSectorGap (wilsonPhysTransfer n n n β) (fluxSector n n n e)
      (wilsonTopEig n n n β) a_time (Real.log (125 / 98) / ((t : ℝ) * a_time)) := by
  have : NeZero n := ⟨by omega⟩
  exact (wilson_transferGap_of_defect ht hn hβ ha hdef).toSelectedSectorGap
    (fun _ hψ => wilsonPhysTransfer_preserves_fluxSector n n n β e hψ)
    (fun _ hψ => fluxSector_orth_vac n n n β he hψ)

end YMMassGap.VolumeGap
end
