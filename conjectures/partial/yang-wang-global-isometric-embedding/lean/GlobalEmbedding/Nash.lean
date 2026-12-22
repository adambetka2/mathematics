module
public import GlobalEmbedding.Primitive
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
@[expose] public section
noncomputable section
namespace Wave3.GlobalEmbedding
open Gromov Gromov.Targets Set Filter Topology
open scoped ContDiff Manifold
variable {n q N : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

lemma form_change {g : Tensors n M} (hg : SmoothTensor g) (c d : Chart n M) {x : R n}
    (hx : x ∈ c.val.target) (hs : c.val.symm x ∈ d.val.source) (v : R n) :
    ∑ i, ∑ j, v i * v j * g c x i j =
      ∑ a, ∑ b, (∑ i, v i * J c d x i a) * (∑ j, v j * J c d x j b) *
        g d (d.val (c.val.symm x)) a b := by
  simp only [hg.2.2 c d x hx hs, Finset.mul_sum, Finset.sum_mul]
  calc _ = ∑ i, ∑ a, ∑ j, ∑ b, v i * v j * (J c d x i a * J c d x j b *
        g d (d.val (c.val.symm x)) a b) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ b, v i * v j * (J c d x i a * J c d x j b *
        g d (d.val (c.val.symm x)) a b) := Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j, v i * v j * (J c d x i a * J c d x j b *
        g d (d.val (c.val.symm x)) a b) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i, ∑ j, v i * v j * (J c d x i a * J c d x j b *
        g d (d.val (c.val.symm x)) a b) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

lemma compare_near {g h : Tensors n M} (hg : SmoothTensor g) (hh : Riemannian h) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Chart n M), ∀ x ∈ c.val.target,
      c.val.symm x ∈ U → ∀ v : R n,
        ∑ i, ∑ j, v i * v j * g c x i j ≤ C * ∑ i, ∑ j, v i * v j * h c x i j := by
  let d : Chart n M := ⟨chartAt (R n) p, chart_mem_atlas _ _⟩
  have hp : p ∈ d.val.source := mem_chart_source _ _
  let F (t : Tensors n M) (z : R n × R n) : ℝ := ∑ i, ∑ j, z.2 i * z.2 j * t d z.1 i j
  obtain ⟨K, hK, hsub, hc⟩ := local_compact_nhds (d.val.open_target.mem_nhds (d.val.map_source hp))
  have hF {t : Tensors n M} (ht : SmoothTensor t) :
      ContinuousOn (F t) (K ×ˢ Metric.sphere (0 : R n) 1) := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    refine ContinuousOn.mul (by fun_prop) ?_
    have h1 : ContinuousOn (fun y => t d y i j) d.val.target :=
      (continuousOn_pi.mp (continuousOn_pi.mp (ht.1 d).continuousOn i) j)
    exact h1.comp continuousOn_fst fun z hz => hsub hz.1
  have hne : ∀ z ∈ K ×ˢ Metric.sphere (0 : R n) 1, 0 < F h z := fun z hz =>
    hh.2 d z.1 (hsub hz.1) z.2 fun h0 => by
      have := hz.2
      rw [h0, mem_sphere_iff_norm, sub_zero, norm_zero] at this
      exact zero_ne_one this
  obtain ⟨C, hC⟩ := (hc.prod (isCompact_sphere (0 : R n) 1)).bddAbove_image
    ((hF hg).div (hF hh.1) fun z hz => (hne z hz).ne')
  have hB (y : R n) (hy : y ∈ K) (v : R n) : F g (y, v) ≤ max C 0 * F h (y, v) := by
    by_cases hv : v = 0
    · simp [F, hv]
    have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let e : R n := ‖v‖⁻¹ • v
    have he : (y, e) ∈ K ×ˢ Metric.sphere (0 : R n) 1 := by
      refine ⟨hy, ?_⟩
      rw [mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
    have hs (t : Tensors n M) : F t (y, v) = ‖v‖ ^ 2 * F t (y, e) := by
      simp only [F, e, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      field_simp
    have h1 : F g (y, e) / F h (y, e) ≤ C := hC ⟨_, he, rfl⟩
    have h2 := (div_le_iff₀ (hne _ he)).mp (h1.trans (le_max_left C 0))
    rw [hs g, hs h]
    nlinarith [sq_nonneg ‖v‖]
  obtain ⟨V, hV, ho, hpV⟩ := mem_nhds_iff.mp ((d.val.continuousAt hp).preimage_mem_nhds hK)
  refine ⟨V ∩ d.val.source, ho.inter d.val.open_source, ⟨hpV, hp⟩, max C 0, le_max_right _ _,
    fun c x hx hs v => ?_⟩
  rw [form_change hg c d hx hs.2 v, form_change hh.1 c d hx hs.2 v]
  exact hB _ (hV hs.1) fun a => ∑ i, v i * J c d x i a

lemma compare [CompactSpace M] {g h : Tensors n M} (hg : SmoothTensor g) (hh : Riemannian h) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Chart n M), ∀ x ∈ c.val.target, ∀ v : R n,
      ∑ i, ∑ j, v i * v j * g c x i j ≤ C * ∑ i, ∑ j, v i * v j * h c x i j := by
  choose U ho hp C hC hU using compare_near hg hh
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho fun p _ => mem_iUnion.mpr ⟨p, hp p⟩
  refine ⟨∑ p ∈ s, C p + 1, by have := Finset.sum_nonneg fun p (_ : p ∈ s) => hC p; linarith,
    fun c x hx v => ?_⟩
  obtain ⟨p, hps, hpx⟩ := mem_iUnion₂.mp (hs (mem_univ (c.val.symm x)))
  have hn : 0 ≤ ∑ i, ∑ j, v i * v j * h c x i j := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (hh.2 c x hx v hv).le
  refine (hU p c x hx hpx v).trans (mul_le_mul_of_nonneg_right ?_ hn)
  have := Finset.single_le_sum (fun p (_ : p ∈ s) => hC p) hps
  linarith

lemma subtract [CompactSpace M] {g h : Tensors n M} (hg : SmoothTensor g) (hh : Riemannian h) :
    ∃ α : ℝ, 0 < α ∧ Riemannian (addTensor h (scaleTensor (-α) g)) := by
  obtain ⟨C, hC, hb⟩ := compare hg hh
  refine ⟨1 / (2 * C), by positivity, smoothTensor_add hh.1 (smoothTensor_scale _ hg),
    fun c x hx v hv => ?_⟩
  have h1 := hb c x hx v
  have h2 := hh.2 c x hx v hv
  have e : ∑ i, ∑ j, v i * v j * addTensor h (scaleTensor (-(1 / (2 * C))) g) c x i j =
      ∑ i, ∑ j, v i * v j * h c x i j - 1 / (2 * C) * ∑ i, ∑ j, v i * v j * g c x i j := by
    simp only [addTensor, scaleTensor, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  have h3 : 1 / (2 * C) * ∑ i, ∑ j, v i * v j * g c x i j ≤
      1 / (2 * C) * (C * ∑ i, ∑ j, v i * v j * h c x i j) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : 1 / (2 * C) * (C * ∑ i, ∑ j, v i * v j * h c x i j) =
      (∑ i, ∑ j, v i * v j * h c x i j) / 2 := by field_simp
  linarith

section Wave
variable {K : Type} [Fintype K] [IsManifold 𝓘(ℝ, R n) ∞ M]

def gather (f : K → M → ℝ) : M → R (Fintype.card K) :=
  fun p r => f ((Fintype.equivFin K).symm r) p

lemma gather_smooth {f : K → M → ℝ} (hf : ∀ k, ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ) ∞ (f k)) :
    SmoothMap n (gather f) :=
  smooth_iff.mpr (contMDiff_pi_module_iff.mpr fun _ => hf _)

lemma local_diff {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ) ∞ f) (c : Chart n M) {x : R n}
    (hx : x ∈ c.val.target) : DifferentiableAt ℝ (f ∘ c.val.symm) x :=
  (contMDiffAt_iff_contDiffAt.mp ((hf _).comp x (contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas c.property) hx))).differentiableAt (by simp)

lemma metric_gather {f : K → M → ℝ} (hf : ∀ k, ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ) ∞ (f k))
    (c : Chart n M) {x : R n} (hx : x ∈ c.val.target) (i j : Fin n) :
    metric (gather f) c x i j = ∑ k, fderiv ℝ (f k ∘ c.val.symm) x (basisVector i) *
      fderiv ℝ (f k ∘ c.val.symm) x (basisVector j) := by
  have hp (l : Fin n) (r : Fin (Fintype.card K)) : partialMap (gather f) c x l r =
      fderiv ℝ (f ((Fintype.equivFin K).symm r) ∘ c.val.symm) x (basisVector l) := by
    have hd : DifferentiableAt ℝ (localMap (gather f) c) x :=
      differentiableAt_pi.mpr fun r => local_diff (hf _) c hx
    exact (congrArg (fun L : R n →L[ℝ] ℝ => L (basisVector l))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Fintype.card K) => ℝ) r).hasFDerivAt.comp x
        hd.hasFDerivAt).fderiv).symm
  simp only [metric, hp]
  exact (Fintype.equivFin K).symm.sum_comp fun k =>
    fderiv ℝ (f k ∘ c.val.symm) x (basisVector i) * fderiv ℝ (f k ∘ c.val.symm) x (basisVector j)

def wave (t : ℝ) (a ψ : K → M → ℝ) : K × Bool → M → ℝ := fun k p =>
  t⁻¹ * (a k.1 p * if k.2 then Real.cos (t * ψ k.1 p) else Real.sin (t * ψ k.1 p))

omit [Fintype K] [IsManifold 𝓘(ℝ, R n) ∞ M] in
lemma wave_smooth {a ψ : K → M → ℝ} (ha : ∀ k, ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ) ∞ (a k))
    (hψ : ∀ k, ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ) ∞ (ψ k)) (t : ℝ) (k : K × Bool) :
    ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ) ∞ (wave t a ψ k) := by
  have h1 : ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ) ∞ fun p => t * ψ k.1 p := contMDiff_const.mul (hψ _)
  refine contMDiff_const.mul ((ha _).mul ?_)
  cases k.2
  · exact Real.contDiff_sin.contMDiff.comp h1
  · exact Real.contDiff_cos.contMDiff.comp h1

theorem metric_wave {a ψ : K → M → ℝ} (ha : ∀ k, ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ) ∞ (a k))
    (hψ : ∀ k, ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ) ∞ (ψ k)) {t : ℝ} (ht : t ≠ 0) :
    same (metric (n := n) (gather (wave t a ψ)))
      (addTensor (weighted a ψ) (scaleTensor (t⁻¹ ^ 2) (metric (gather a)))) := by
  intro c x hx
  funext i j
  simp only [addTensor, scaleTensor, metric_gather (wave_smooth ha hψ t) c hx,
    metric_gather ha c hx, weighted, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_bool]
  have hA := (local_diff (ha k) c hx).hasFDerivAt
  have hP := (local_diff (hψ k) c hx).hasFDerivAt
  have hcos : fderiv ℝ (wave t a ψ (k, true) ∘ c.val.symm) x = _ :=
    ((hA.mul (hP.const_mul t).cos).const_mul t⁻¹).fderiv
  have hsin : fderiv ℝ (wave t a ψ (k, false) ∘ c.val.symm) x = _ :=
    ((hA.mul (hP.const_mul t).sin).const_mul t⁻¹).fderiv
  rw [hcos, hsin]
  simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
  have h1 := Real.sin_sq_add_cos_sq (t * ψ k (c.val.symm x))
  generalize fderiv ℝ (a k ∘ c.val.symm) x (basisVector i) = a1 at *
  generalize fderiv ℝ (a k ∘ c.val.symm) x (basisVector j) = a2 at *
  generalize fderiv ℝ (ψ k ∘ c.val.symm) x (basisVector i) = p1 at *
  generalize fderiv ℝ (ψ k ∘ c.val.symm) x (basisVector j) = p2 at *
  generalize a k (c.val.symm x) = b at *
  have ht' : t⁻¹ * t = 1 := inv_mul_cancel₀ ht
  generalize Real.sin (t * ψ k (c.val.symm x)) = s at *
  generalize Real.cos (t * ψ k (c.val.symm x)) = r at *
  linear_combination (t⁻¹ ^ 2 * (a1 * a2) + b ^ 2 * (p1 * p2) * (t⁻¹ * t) ^ 2) * h1 +
    b ^ 2 * (p1 * p2) * (t⁻¹ * t + 1) * ht'

end Wave

variable [IsManifold 𝓘(ℝ, R n) ∞ M] [T2Space M] [CompactSpace M]

omit [IsManifold 𝓘(ℝ, R n) ∞ M] [T2Space M] [CompactSpace M] in
lemma realizes_congr {g h : Tensors n M} {X : M → R q} (hg : Realizes g X) (hs : same g h) :
    Realizes h X :=
  ⟨hg.1, hg.2.1, hg.2.2.1, fun c _ hx => (hg.2.2.2 c hx).trans (hs c hx)⟩

theorem nash {h : Tensors n M} (hh : Riemannian h) :
    ∃ (q : ℕ) (X : M → R q), Realizes h X := by
  by_cases hz : n = 0 ∨ IsEmpty M
  · exact ⟨_, trivial_source hz h⟩
  push Not at hz
  obtain ⟨hn, hM⟩ := hz
  have hn : 0 < n := Nat.pos_of_ne_zero hn
  have : Nonempty M := by simpa using hM
  obtain ⟨Z, B, hZ, _, _, hcone⟩ := realizable_open_cone (M := M) hn (a := 1) (b := 1 / 2)
    one_pos (by norm_num) (by norm_num)
  obtain ⟨α, hα, hs⟩ := subtract hZ.1 hh
  obtain ⟨K, _, a, ψ, ha, hψ, hw⟩ := primitive hn hs
  have hA : SmoothTensor (metric (n := n) (gather a)) := metric_tensor (gather_smooth ha)
  obtain ⟨C, hC, hb⟩ := compact_jet_bound (T := B.input) B.order (metric (n := n) (gather a))
    fun i => hA.1 _
  have htol : 0 < α * B.tolerance := mul_pos hα B.pos
  obtain ⟨t, ht, hsmall⟩ : ∃ t : ℝ, t ≠ 0 ∧ t⁻¹ ^ 2 * C < α * B.tolerance := by
    refine ⟨√((C + 1) / (α * B.tolerance)), (Real.sqrt_pos.mpr (by positivity)).ne', ?_⟩
    rw [inv_pow, Real.sq_sqrt (by positivity), inv_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  let w : M → R (Fintype.card (K × Bool)) := gather (wave t a ψ)
  have hwave : SmoothMap n w := gather_smooth (wave_smooth ha hψ t)
  let g : Tensors n M := addTensor h (scaleTensor (-1) (metric w))
  have hg : SmoothTensor g :=
    smoothTensor_add hh.1 (smoothTensor_scale _ (metric_tensor hwave))
  have he (c : Chart n M) : EqOn (fun x => scaleTensor α (metric Z) c x - g c x)
      (t⁻¹ ^ 2 • metric (gather a) c) c.val.target := by
    intro x hx
    funext i j
    have h1 := congrFun (congrFun (metric_wave ha hψ ht c hx) i) j
    have h2 := congrFun (congrFun (hw c hx) i) j
    simp only [addTensor, scaleTensor] at h1 h2
    change α * metric Z c x i j - (h c x i j + -1 * metric w c x i j) =
      t⁻¹ ^ 2 * metric (gather a) c x i j
    rw [h1, h2]
    ring
  have hbound : Bound B.input B.order (α * B.tolerance) (scaleTensor α (metric Z)) g := by
    intro i x hx
    let c := B.input.c i
    have hy : c.val x ∈ c.val.target := c.val.map_source (B.input.inside i hx)
    have hnb := c.val.open_target.mem_nhds hy
    have hj : jet B.order (scaleTensor α (metric Z) c) (c.val x) - jet B.order (g c) (c.val x) =
        t⁻¹ ^ 2 • jet B.order (metric (gather a) c) (c.val x) := by
      have hjs := jet_smul B.order (t⁻¹ ^ 2) ((hA.1 c).contDiffAt hnb)
      rw [← hjs]
      funext j
      have h1 := (((he c).eventuallyEq_of_mem hnb).iteratedFDeriv ℝ j.val).self_of_nhds
      have h2 := iteratedFDeriv_sub_apply (i := j.val)
        ((((smoothTensor_scale α hZ.1).1 c).contDiffAt hnb).of_le (by simp))
        (((hg.1 c).contDiffAt hnb).of_le (by simp))
      exact h2.symm.trans h1
    change ‖jet B.order (scaleTensor α (metric Z) c) (c.val x) - jet B.order (g c) (c.val x)‖ < _
    rw [hj, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hb i x hx) (by positivity)).trans_lt hsmall
  obtain ⟨Y, hY, _⟩ := hcone α hα g hg hbound
  refine ⟨_, sumMap Y w, realizes_congr (realizes_add_pullback hY hwave) fun c x _ => ?_⟩
  funext i j
  simp only [addTensor, scaleTensor, g]
  ring

end Wave3.GlobalEmbedding
