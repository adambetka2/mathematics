module
public import global_embedding.family
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section
noncomputable section

/-!
# Extensions to Yang–Wang Global Isometric Embedding in `s_n + 28`

Building directly on `global_embedding.{statement,margin,proof,global,family}`, this module
establishes unconditional global metric-cone, submanifold, direct-sum, compact-ray uniformity,
and quantitative polynomial-rate high-frequency convergence theorems in Yang–Wang's exact
ambient dimension `slots n + 28`:

1. **Exact Metric-Cone Scaling (`realizes_scale`, `controls_scale`, `realizable_open_cone`)**:
   Positive homotheties `g ↦ α • g` (`α > 0`) preserve global realizability with ZERO
   dimension increase, and every closed positive-dimensional manifold admits an entire
   *unbounded open cone* of globally realizable Riemannian metrics in `ℝ^{slots n + 28}`
   with explicit scaled displacement and chord retention bounds.
2. **Ambient-Embedded Submanifold Realization & Open Cone (`realizes_pad`,
   `open_cone_around_embedded`)**: Every smooth embedding `X : M → ℝ^{q₀}` with
   `q₀ ≤ slots n + 28` embeds isometrically into `ℝ^{slots n + 28}` and is surrounded (after
   arbitrary `C¹`-small regularization) by an unbounded open cone of realizable metrics.
3. **Orthogonal Direct-Sum Composition (`realizes_add_pullback`, `realizes_add_pullback_yangWang`)**:
   Adding the pullback `metric X₂` of any smooth map `X₂ : M → ℝ^{q₂}` (e.g. any finite sum of
   squares of smooth 1-forms `∑ (dφ_r)²`) to a realizable metric `g₁` in `ℝ^{q₁}` is realized
   isometrically by `sumMap X₁ X₂ : M → ℝ^{q₁ + q₂}` without requiring `X₂` to be an immersion.
4. **Compact Scaling Ray Uniformity (`scalingRay_family`, `uniform_scaling_ray`)**:
   Every compact positive scaling ray `t ↦ t • Z` (`t ∈ [r₁, r₂]`, `0 < r₁`) of a regular
   embedding satisfies `Family n` and admits a single uniform `(S, k, r)` metric neighborhood
   via `family.lean`'s `uniform` theorem.
5. **Quantitative Polynomial-Rate High-Frequency Criterion (`ratio_of_polynomial_rate`)**:
   Explicitly discharges the asymptotic `ratio` theorem whenever tolerance decays at most
   polynomially `(j + 1)^{-β}` and metric approximation error decays faster as `(j + 1)^{-α}`
   (`α > β`).
-/

namespace Wave3.GlobalEmbedding
open Gromov Gromov.Targets Set Filter Topology
open scoped ContDiff Manifold

variable {n q q₀ q₁ q₂ : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

/-! ### 1. Tensor Algebra: Scaling and Addition -/

/-- Pointwise scalar multiple of a covariant 2-tensor field. -/
def scaleTensor (α : ℝ) (g : Tensors n M) : Tensors n M :=
  fun c x i j => α * g c x i j

/-- Pointwise sum of two covariant 2-tensor fields. -/
def addTensor (g₁ g₂ : Tensors n M) : Tensors n M :=
  fun c x i j => g₁ c x i j + g₂ c x i j

lemma scaleTensor_eq_smul (α : ℝ) (g : Tensors n M) (c : Chart n M) :
    scaleTensor α g c = α • g c := by
  ext x i j; rfl

lemma scaleTensor_one (g : Tensors n M) : scaleTensor 1 g = g := by
  ext c x i j; simp [scaleTensor]

lemma scaleTensor_mul (α β : ℝ) (g : Tensors n M) :
    scaleTensor α (scaleTensor β g) = scaleTensor (α * β) g := by
  ext c x i j; simp [scaleTensor, mul_assoc]

lemma same_scale {g h : Tensors n M} (α : ℝ) (hgh : same g h) :
    same (scaleTensor α g) (scaleTensor α h) := by
  intro c x hx
  ext i j
  simp only [scaleTensor, congrFun (congrFun (hgh c hx) i) j]

lemma smoothTensor_scale {g : Tensors n M} (α : ℝ) (hg : SmoothTensor g) :
    SmoothTensor (scaleTensor α g) := by
  refine ⟨fun c => ?_, fun c x hx i j => ?_, fun c d x hx hxd i j => ?_⟩
  · rw [scaleTensor_eq_smul]
    exact contDiffOn_const.smul (hg.1 c)
  · simp only [scaleTensor, hg.2.1 c x hx i j]
  · simp only [scaleTensor, hg.2.2 c d x hx hxd i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma riemannian_scale {g : Tensors n M} {α : ℝ} (hα : 0 < α) (hg : Riemannian g) :
    Riemannian (scaleTensor α g) := by
  refine ⟨smoothTensor_scale α hg.1, fun c x hx v hv => ?_⟩
  have hpos := hg.2 c x hx v hv
  have heq : (∑ i, ∑ j, v i * v j * scaleTensor α g c x i j) =
      α * ∑ i, ∑ j, v i * v j * g c x i j := by
    simp only [scaleTensor, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [heq]
  exact mul_pos hα hpos

lemma smoothTensor_add {g₁ g₂ : Tensors n M} (h₁ : SmoothTensor g₁) (h₂ : SmoothTensor g₂) :
    SmoothTensor (addTensor g₁ g₂) := by
  refine ⟨fun c => ?_, fun c x hx i j => ?_, fun c d x hx hxd i j => ?_⟩
  · exact (h₁.1 c).add (h₂.1 c)
  · simp only [addTensor, h₁.2.1 c x hx i j, h₂.2.1 c x hx i j]
  · simp only [addTensor, h₁.2.2 c d x hx hxd i j, h₂.2.2 c d x hx hxd i j,
      mul_add, Finset.sum_add_distrib]

lemma riemannian_add_pullback [IsManifold 𝓘(ℝ, R n) ∞ M]
    {g : Tensors n M} {Y : M → R q} (hg : Riemannian g) (hY : SmoothMap n Y) :
    Riemannian (addTensor g (metric Y)) := by
  refine ⟨smoothTensor_add hg.1 (metric_tensor hY), fun c x hx v hv => ?_⟩
  have hpos := hg.2 c x hx v hv
  have hnn : 0 ≤ ∑ i, ∑ j, v i * v j * metric Y c x i j := by
    rw [pullback]
    exact Finset.sum_nonneg fun r _ => mul_self_nonneg _
  have heq : (∑ i, ∑ j, v i * v j * addTensor g (metric Y) c x i j) =
      (∑ i, ∑ j, v i * v j * g c x i j) + (∑ i, ∑ j, v i * v j * metric Y c x i j) := by
    simp only [addTensor, mul_add, Finset.sum_add_distrib]
  rw [heq]
  linarith

/-! ### 2. Scaling Maps, Jets, Bounds, Controls, and Realizations -/

private def smulCLM (q : ℕ) (c : ℝ) : R q →L[ℝ] R q :=
  c • ContinuousLinearMap.id ℝ (R q)

lemma localMap_smul (c : ℝ) (X : M → R q) (d : Chart n M) :
    localMap (fun p => c • X p) d = c • localMap X d := by
  ext u r; rfl

lemma smoothMap_smul {X : M → R q} (c : ℝ) (hX : SmoothMap n X) :
    SmoothMap n (fun p => c • X p) := by
  intro d
  rw [localMap_smul]
  exact contDiffOn_const.smul (hX d)

lemma partialMap_smul {X : M → R q} (hX : SmoothMap n X) (c : ℝ)
    (d : Chart n M) {x : R n} (hx : x ∈ d.val.target) (i : Fin n) :
    partialMap (fun p => c • X p) d x i = c • partialMap X d x i := by
  have hd : DifferentiableAt ℝ (localMap X d) x :=
    ((hX d).contDiffAt (d.val.open_target.mem_nhds hx)).differentiableAt (by simp)
  unfold partialMap
  rw [localMap_smul, fderiv_const_smul hd]
  rfl

lemma metric_smul {X : M → R q} (hX : SmoothMap n X) (c : ℝ) :
    same (n := n) (metric (n := n) (fun p => c • X p)) (scaleTensor (c ^ 2) (metric (n := n) X)) := by
  intro d x hx
  ext i j
  simp only [metric, scaleTensor, partialMap_smul hX c d hx, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

lemma immersion_smul {X : M → R q} {c : ℝ} (hc : c ≠ 0) (hX : Immersion n X) :
    Immersion n (fun p => c • X p) := by
  refine ⟨smoothMap_smul c hX.1, fun d x hx => ?_⟩
  have hd : DifferentiableAt ℝ (localMap X d) x :=
    ((hX.1 d).contDiffAt (d.val.open_target.mem_nhds hx)).differentiableAt (by simp)
  rw [localMap_smul, fderiv_const_smul hd]
  intro v w hvw
  have h1 : c • fderiv ℝ (localMap X d) x v = c • fderiv ℝ (localMap X d) x w := hvw
  exact hX.2 d x hx (smul_right_injective _ hc h1)

lemma isEmbedding_smul {X : M → R q} {c : ℝ} (hc : c ≠ 0) (he : Topology.IsEmbedding X) :
    Topology.IsEmbedding (fun p => c • X p) := by
  let hhomeo : Homeomorph (R q) (R q) :=
    { toFun := fun v => c • v
      invFun := fun v => c⁻¹ • v
      left_inv := fun v => by simp [inv_smul_smul₀ hc]
      right_inv := fun v => by simp [smul_inv_smul₀ hc]
      continuous_toFun := continuous_const_smul c
      continuous_invFun := continuous_const_smul c⁻¹ }
  exact hhomeo.isEmbedding.comp he

private lemma tower_smul_sub {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℕ} (c : ℝ) (u v : Tower n a F) :
    c • u - c • v = c • (u - v) := by
  ext j m
  simp only [Pi.sub_apply, Pi.smul_apply, sub_apply, smul_apply, smul_sub]

private lemma tower_sub_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℕ} (c₁ c₂ : ℝ) (u : Tower n a F) :
    c₁ • u - c₂ • u = (c₁ - c₂) • u := by
  ext j m
  simp only [Pi.sub_apply, Pi.smul_apply, sub_apply, smul_apply, sub_smul]

lemma jet_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℕ) (c : ℝ) {f : R n → F} {x : R n} (hf : ContDiffAt ℝ ∞ f x) :
    jet a (c • f) x = c • jet a f x := by
  ext j m
  simp only [jet, Pi.smul_apply, smul_apply]
  have hj : ContDiffAt ℝ (j.val : WithTop ℕ∞) f x := hf.of_le (by simp)
  rw [iteratedFDeriv_const_smul_apply hj]
  rfl

lemma bound_smul_iff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : Test n M} {d : ℕ} {ε c : ℝ} (hc : 0 < c) {f g : Chart n M → R n → F}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f (T.c i)) (T.c i).val.target)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g (T.c i)) (T.c i).val.target) :
    Bound T d (c * ε) (fun ch => c • f ch) (fun ch => c • g ch) ↔ Bound T d ε f g := by
  have hfa : ∀ i x, x ∈ T.K i → ContDiffAt ℝ ∞ (f (T.c i)) ((T.c i).val x) := fun i x hx =>
    (hf i).contDiffAt ((T.c i).val.open_target.mem_nhds ((T.c i).val.map_source (T.inside i hx)))
  have hga : ∀ i x, x ∈ T.K i → ContDiffAt ℝ ∞ (g (T.c i)) ((T.c i).val x) := fun i x hx =>
    (hg i).contDiffAt ((T.c i).val.open_target.mem_nhds ((T.c i).val.map_source (T.inside i hx)))
  constructor <;> intro h i x hx
  · have hi := h i x hx
    rw [jet_smul d c (hfa i x hx), jet_smul d c (hga i x hx),
      tower_smul_sub, norm_smul, Real.norm_of_nonneg hc.le] at hi
    exact lt_of_mul_lt_mul_left hi hc.le
  · rw [jet_smul d c (hfa i x hx), jet_smul d c (hga i x hx),
      tower_smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
    exact mul_lt_mul_of_pos_left (h i x hx) hc

lemma bound_scaleTensor_iff {T : Test n M} {d : ℕ} {ε α : ℝ} (hα : 0 < α)
    {g h : Tensors n M} (hg : SmoothTensor g) (hh : SmoothTensor h) :
    Bound T d (α * ε) (scaleTensor α g) h ↔ Bound T d ε g (scaleTensor α⁻¹ h) := by
  have h1 : scaleTensor α g = fun ch => α • g ch := by ext ch x i j; rfl
  have h2 : h = fun ch => α • scaleTensor α⁻¹ h ch := by
    ext ch x i j; simp [scaleTensor, mul_inv_cancel_left₀ hα.ne']
  conv_lhs => rw [h1, h2]
  exact bound_smul_iff hα (fun i => hg.1 (T.c i)) (fun i => (smoothTensor_scale α⁻¹ hh).1 (T.c i))

/-- **Exact Scaling Invariance of Global Isometric Embeddings**:
If `X : M → ℝ^q` realizes `g`, then `√α • X : M → ℝ^q` realizes `α • g` for every `α > 0`,
with ZERO increase in ambient dimension. -/
theorem realizes_scale [IsManifold 𝓘(ℝ, R n) ∞ M]
    {g : Tensors n M} {X : M → R q} {α : ℝ} (hα : 0 < α) (hX : Realizes g X) :
    Realizes (scaleTensor α g) (fun p => Real.sqrt α • X p) := by
  have hsq_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hsm : SmoothMap n X := smooth_iff.mpr hX.1
  let L : R q →L[ℝ] R q := smulCLM q (Real.sqrt α)
  have hL_eq : (fun p => Real.sqrt α • X p) = L ∘ X := by
    ext p r; simp [L, smulCLM]
  have hL_inj : Function.Injective L := fun v w hvw =>
    smul_right_injective (R q) hsq_pos.ne' hvw
  have hL_cd : ContDiff ℝ ∞ L := L.contDiff
  have hcomp_md : ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ (fun p => Real.sqrt α • X p) := by
    rw [hL_eq]
    exact hL_cd.contMDiff.comp hX.1
  refine ⟨hcomp_md, fun p => ?_, isEmbedding_smul hsq_pos.ne' hX.2.2.1, ?_⟩
  · have hmd : MDifferentiableAt 𝓘(ℝ, R n) 𝓘(ℝ, R q) X p :=
      (hX.1 p).mdifferentiableAt (by simp)
    have hmd_L : MDifferentiableAt 𝓘(ℝ, R q) 𝓘(ℝ, R q) L (X p) :=
      (hL_cd.contMDiff (X p)).mdifferentiableAt (by simp)
    rw [hL_eq, mfderiv_comp p hmd_L hmd]
    have hmfL_inj : Function.Injective (mfderiv 𝓘(ℝ, R q) 𝓘(ℝ, R q) L (X p)) := by
      rw [mfderiv, ite_eq_left hmd_L, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
      have hfd : fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, R q) 𝓘(ℝ, R q) (X p) L)
          (extChartAt 𝓘(ℝ, R q) (X p) (X p)) = L := by
        simp [writtenInExtChartAt, extChartAt]
      exact (tangentSpaceCastModel 𝓘(ℝ, R q) (L (X p))).symm.injective.comp
        ((hfd ▸ hL_inj).comp (tangentSpaceCastModel 𝓘(ℝ, R q) (X p)).injective)
    exact hmfL_inj.comp (hX.2.1 p)
  · intro d u hu
    rw [metric_smul hsm (Real.sqrt α) d hu, Real.sq_sqrt hα.le]
    ext i j
    simp only [scaleTensor, congrFun (congrFun (hX.2.2.2 d hu) i) j]

/-- Rescaled budget corresponding to scaling a center `X ↦ c • X` (`c > 0`). -/
def scaleBudget (c : ℝ) (hc : 0 < c) (B : Budget n M) : Budget n M where
  input := B.input
  output := B.output
  order := B.order
  tolerance := c ^ 2 * B.tolerance
  cap := c * B.cap
  pos := mul_pos (sq_pos_of_pos hc) B.pos
  safe := mul_pos hc B.safe
  covers := B.covers

/-- Scaling a controlled center `X ↦ c • X` (`c > 0`) scales its metric tolerance by `c²`
and its displacement cap by `c`, keeping the relative chord margin `b` identical! -/
theorem controls_scale [IsManifold 𝓘(ℝ, R n) ∞ M]
    {B : Budget n M} {X : M → R q} {a b c : ℝ}
    (hc : 0 < c) (hX : SmoothMap n X) (hB : Controls B X a b) :
    Controls (scaleBudget c hc B) (fun p => c • X p) (c * a) b := by
  refine ⟨mul_le_mul_of_nonneg_left hB.1 hc.le, ?_, ?_⟩
  · intro Y hY hbd
    let Y₀ : M → R q := fun p => c⁻¹ • Y p
    have hY₀ : SmoothMap n Y₀ := smoothMap_smul c⁻¹ hY
    have hbd₀ : Bound B.output 1 B.cap (localMap X) (localMap Y₀) := by
      rw [← bound_smul_iff hc (fun i => hX (B.output.c i)) (fun i => hY₀ (B.output.c i))]
      have h1 : (fun ch => c • localMap X ch) = localMap (n := n) (fun p => c • X p) := by
        ext ch u r; rfl
      have h2 : (fun ch => c • localMap Y₀ ch) = localMap (n := n) Y := by
        ext ch u r; simp [localMap, Y₀, mul_inv_cancel_left₀ hc.ne']
      rw [h1, h2]
      exact hbd
    obtain ⟨hm₀, hdisp₀⟩ := hB.2.1 Y₀ hY₀ hbd₀
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · have hsub : (Y x - c • X x) - (Y y - c • X y) =
          c • ((Y₀ x - X x) - (Y₀ y - X y)) := by
        ext r; simp only [Y₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hc.ne']
      have hxsub : c • X x - c • X y = c • (X x - X y) := (smul_sub c (X x) (X y)).symm
      rw [hsub, hxsub, norm_smul, norm_smul, Real.norm_of_nonneg hc.le]
      calc c * ‖(Y₀ x - X x) - (Y₀ y - X y)‖
          ≤ c * (b * ‖X x - X y‖) := mul_le_mul_of_nonneg_left (hm₀ x y) hc.le
        _ = b * (c * ‖X x - X y‖) := by ring
    · have hsub : Y x - c • X x = c • (Y₀ x - X x) := by
        ext r; simp only [Y₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hc.ne']
      rw [hsub, norm_smul, Real.norm_of_nonneg hc.le]
      exact mul_le_mul_of_nonneg_left (hdisp₀ x) hc.le
  · intro g hg hbd
    have hcsq : 0 < c ^ 2 := sq_pos_of_pos hc
    let g₀ : Tensors n M := scaleTensor (c ^ 2)⁻¹ g
    have hg₀ : SmoothTensor g₀ := smoothTensor_scale (c ^ 2)⁻¹ hg
    have hbd₀ : Bound B.input B.order B.tolerance (metric X) g₀ := by
      have heq_m := metric_smul hX c
      have hbd_sc : Bound B.input B.order (c ^ 2 * B.tolerance)
          (scaleTensor (c ^ 2) (metric X)) g := by
        intro i x hx
        have hmem : (B.input.c i).val x ∈ (B.input.c i).val.target :=
          (B.input.c i).val.map_source (B.input.inside i hx)
        have hloc : metric (fun p => c • X p) (B.input.c i) =ᶠ[𝓝 ((B.input.c i).val x)]
            scaleTensor (c ^ 2) (metric X) (B.input.c i) :=
          Filter.eventuallyEq_of_mem ((B.input.c i).val.open_target.mem_nhds hmem)
            fun y hy => heq_m (B.input.c i) hy
        have hjet : jet B.order (metric (fun p => c • X p) (B.input.c i)) ((B.input.c i).val x) =
            jet B.order (scaleTensor (c ^ 2) (metric X) (B.input.c i)) ((B.input.c i).val x) := by
          funext j
          exact (Filter.EventuallyEq.iteratedFDeriv ℝ hloc j.val).eq_of_nhds
        rw [← hjet]
        exact hbd i x hx
      exact (bound_scaleTensor_iff hcsq (metric_tensor hX) hg).mp hbd_sc
    obtain ⟨Y₀, hY₀_imm, hY₀_bd, hY₀_m⟩ := hB.2.2 g₀ hg₀ hbd₀
    refine ⟨fun p => c • Y₀ p, immersion_smul hc.ne' hY₀_imm, ?_, ?_⟩
    · have h1 : localMap (n := n) (fun p => c • X p) = fun ch => c • localMap X ch := by ext ch u r; rfl
      have h2 : localMap (n := n) (fun p => c • Y₀ p) = fun ch => c • localMap Y₀ ch := by ext ch u r; rfl
      rw [h1, h2]
      exact (bound_smul_iff hc (fun i => hX (B.output.c i)) (fun i => hY₀_imm.1 (B.output.c i))).mpr
        hY₀_bd
    · intro d u hu
      rw [metric_smul hY₀_imm.1 c d hu]
      ext i j
      simp only [scaleTensor, congrFun (congrFun (hY₀_m d hu) i) j, g₀,
        mul_inv_cancel_left₀ hcsq.ne']

/-- **Unbounded Open Cone of Globally Realizable Metrics in `s_n + 28`**:
On every compact Hausdorff positive-dimensional smooth manifold `M`, there is a regular
embedding `Z : M → ℝ^{slots n + 28}` and a budget `B` such that for EVERY positive scale
`α > 0` and EVERY smooth tensor `g` within `α * B.tolerance` of `α • metric Z` in `C^{B.order}`,
there exists a smooth isometric embedding `Y : M → ℝ^{slots n + 28}` realizing `g` with
explicit scaled displacement `≤ √α * a` and chord retention `(1 - b) * √α`. -/
theorem realizable_open_cone [CompactSpace M] [T2Space M] [Nonempty M]
    [IsManifold 𝓘(ℝ, R n) ∞ M] (hn : 0 < n)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hb' : b < 1) :
    ∃ (Z : M → R (slots n + 28)) (B : Budget n M),
      Riemannian (metric (n := n) Z) ∧ Topology.IsEmbedding Z ∧ Controls B Z a b ∧
      ∀ α : ℝ, 0 < α → ∀ g : Tensors n M, SmoothTensor g →
        Bound B.input B.order (α * B.tolerance) (scaleTensor α (metric Z)) g →
          ∃ Y : M → R (slots n + 28), Realizes g Y ∧
            (∀ x, ‖Y x - Real.sqrt α • Z x‖ ≤ Real.sqrt α * a) ∧
            ∀ x y, (1 - b) * Real.sqrt α * ‖Z x - Z y‖ ≤ ‖Y x - Y y‖ := by
  obtain ⟨Z, B, hZ_riem, hZ_emb, hB, hcorr⟩ := neighborhood (M := M) hn ha hb hb'
  refine ⟨Z, B, hZ_riem, hZ_emb, hB, fun α hα g hg hbd => ?_⟩
  have hsq : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hbd₀ : Bound B.input B.order B.tolerance (metric Z) (scaleTensor α⁻¹ g) :=
    (bound_scaleTensor_iff hα hZ_riem.1 hg).mp hbd
  obtain ⟨Y₀, hY₀_real, _, hY₀_disp, hY₀_chord⟩ :=
    hcorr (scaleTensor α⁻¹ g) (smoothTensor_scale α⁻¹ hg) hbd₀
  have hreal_sc : Realizes (scaleTensor α (scaleTensor α⁻¹ g)) (fun p => Real.sqrt α • Y₀ p) :=
    realizes_scale hα hY₀_real
  have hcancel : scaleTensor α (scaleTensor α⁻¹ g) = g := by
    rw [scaleTensor_mul, mul_inv_cancel₀ hα.ne', scaleTensor_one]
  rw [hcancel] at hreal_sc
  refine ⟨fun p => Real.sqrt α • Y₀ p, hreal_sc, fun x => ?_, fun x y => ?_⟩
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hsq.le]
    exact mul_le_mul_of_nonneg_left (hY₀_disp x) hsq.le
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hsq.le]
    calc (1 - b) * Real.sqrt α * ‖Z x - Z y‖
        = Real.sqrt α * ((1 - b) * ‖Z x - Z y‖) := by ring
      _ ≤ Real.sqrt α * ‖Y₀ x - Y₀ y‖ := mul_le_mul_of_nonneg_left (hY₀_chord x y) hsq.le

/-! ### 3. Submanifold Padding & Direct-Sum Metric Composition -/

/-- Linear isometric inclusion `ℝ^{q₀} ↪ ℝ^q` (`q₀ ≤ q`) by zero-padding. -/
def padVec (_hq : q₀ ≤ q) : R q₀ →L[ℝ] R q :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i => if h : i.1 < q₀ then v ⟨i.1, h⟩ else 0
      map_add' := fun v w => by ext i; by_cases h : i.1 < q₀ <;> simp [h]
      map_smul' := fun c v => by ext i; by_cases h : i.1 < q₀ <;> simp [h] }

/-- Zero-padded map `M → ℝ^q` from `X : M → ℝ^{q₀}` (`q₀ ≤ q`). -/
def padMap (hq : q₀ ≤ q) (X : M → R q₀) : M → R q :=
  fun p => padVec hq (X p)

lemma padVec_norm (hq : q₀ ≤ q) (v : R q₀) : ‖padVec hq v‖ = ‖v‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i => ?_
    change ‖if h : i.1 < q₀ then v ⟨i.1, h⟩ else 0‖ ≤ ‖v‖
    split_ifs with h
    · exact norm_le_pi_norm v ⟨i.1, h⟩
    · simp
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    have hlt : j.1 < q := lt_of_lt_of_le j.isLt hq
    have hval : padVec hq v ⟨j.1, hlt⟩ = v j := by
      change (if h : j.1 < q₀ then v ⟨j.1, h⟩ else 0) = v j
      simp [j.isLt]
    rw [← hval]
    exact norm_le_pi_norm (padVec hq v) ⟨j.1, hlt⟩

lemma padVec_inj (hq : q₀ ≤ q) : Function.Injective (padVec hq) := by
  intro v w hvw
  have h0 : ‖padVec hq (v - w)‖ = 0 := by rw [map_sub, hvw, sub_self, norm_zero]
  rw [padVec_norm, norm_eq_zero] at h0
  exact sub_eq_zero.mp h0

lemma padVec_isEmbedding (hq : q₀ ≤ q) : Topology.IsEmbedding (padVec hq) := by
  refine Isometry.isEmbedding ?_
  intro v w
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← map_sub, padVec_norm]

lemma localMap_pad (hq : q₀ ≤ q) (X : M → R q₀) (d : Chart n M) :
    localMap (padMap hq X) d = padVec hq ∘ localMap X d := rfl

lemma smoothMap_pad (hq : q₀ ≤ q) {X : M → R q₀} (hX : SmoothMap n X) :
    SmoothMap n (padMap hq X) :=
  fun d => (padVec hq).contDiff.comp_contDiffOn (hX d)

lemma partialMap_pad (hq : q₀ ≤ q) {X : M → R q₀} (hX : SmoothMap n X)
    (d : Chart n M) {x : R n} (hx : x ∈ d.val.target) (i : Fin n) :
    partialMap (padMap hq X) d x i = padVec hq (partialMap X d x i) := by
  have hd : DifferentiableAt ℝ (localMap X d) x :=
    ((hX d).contDiffAt (d.val.open_target.mem_nhds hx)).differentiableAt (by simp)
  unfold partialMap
  rw [localMap_pad, fderiv_comp x (padVec hq).differentiableAt hd, (padVec hq).fderiv]
  rfl

lemma metric_pad (hq : q₀ ≤ q) {X : M → R q₀} (hX : SmoothMap n X) :
    same (n := n) (metric (n := n) (padMap hq X)) (metric (n := n) X) := by
  intro d x hx
  ext i j
  simp only [metric, partialMap_pad hq hX d hx]
  let S : Finset (Fin q) := Finset.univ.filter fun r : Fin q => r.1 < q₀
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro r₁ _ r₂ _ heq
      exact Fin.ext (congrArg (fun a : Fin q₀ => a.val) heq)
    · intro b _
      refine ⟨⟨b.1, lt_of_lt_of_le b.isLt hq⟩, ?_, Fin.ext rfl⟩
      simp [S, b.isLt]
    · intro r hr
      have hlt : r.1 < q₀ := (Finset.mem_filter.mp hr).2
      change (if h : r.1 < q₀ then partialMap X d x i ⟨r.1, h⟩ else 0) *
          (if h : r.1 < q₀ then partialMap X d x j ⟨r.1, h⟩ else 0) = _
      simp [hlt]
  · intro r _ hr
    have hge : ¬ (r.1 < q₀) := by simpa [S] using hr
    change (if h : r.1 < q₀ then partialMap X d x i ⟨r.1, h⟩ else 0) *
        (if h : r.1 < q₀ then partialMap X d x j ⟨r.1, h⟩ else 0) = 0
    simp [hge]

lemma immersion_pad (hq : q₀ ≤ q) {X : M → R q₀} (hX : Immersion n X) :
    Immersion n (padMap hq X) := by
  refine ⟨smoothMap_pad hq hX.1, fun d x hx => ?_⟩
  have hd : DifferentiableAt ℝ (localMap X d) x :=
    ((hX.1 d).contDiffAt (d.val.open_target.mem_nhds hx)).differentiableAt (by simp)
  rw [localMap_pad, fderiv_comp x (padVec hq).differentiableAt hd, (padVec hq).fderiv]
  exact (padVec_inj hq).comp (hX.2 d x hx)

/-- Every isometric embedding into `ℝ^{q₀}` (`q₀ ≤ q`) embeds isometrically into `ℝ^q`. -/
theorem realizes_pad [IsManifold 𝓘(ℝ, R n) ∞ M]
    (hq : q₀ ≤ q) {g : Tensors n M} {X : M → R q₀} (hX : Realizes g X) :
    Realizes g (padMap hq X) := by
  have hsm : SmoothMap n X := smooth_iff.mpr hX.1
  have hpad_cd : ContDiff ℝ ∞ (padVec hq) := (padVec hq).contDiff
  have hcomp_md : ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ (padMap hq X) :=
    hpad_cd.contMDiff.comp hX.1
  refine ⟨hcomp_md, fun p => ?_, (padVec_isEmbedding hq).comp hX.2.2.1, ?_⟩
  · have hmd : MDifferentiableAt 𝓘(ℝ, R n) 𝓘(ℝ, R q₀) X p :=
      (hX.1 p).mdifferentiableAt (by simp)
    have hmd_pad : MDifferentiableAt 𝓘(ℝ, R q₀) 𝓘(ℝ, R q) (padVec hq) (X p) :=
      (hpad_cd.contMDiff (X p)).mdifferentiableAt (by simp)
    change Function.Injective (mfderiv 𝓘(ℝ, R n) 𝓘(ℝ, R q) (padVec hq ∘ X) p)
    rw [mfderiv_comp p hmd_pad hmd]
    have hpad_inj : Function.Injective (mfderiv 𝓘(ℝ, R q₀) 𝓘(ℝ, R q) (padVec hq) (X p)) := by
      rw [mfderiv, ite_eq_left hmd_pad, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
      have hfd : fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, R q₀) 𝓘(ℝ, R q) (X p) (padVec hq))
          (extChartAt 𝓘(ℝ, R q₀) (X p) (X p)) = padVec hq := by
        simp [writtenInExtChartAt, extChartAt]
      exact (tangentSpaceCastModel 𝓘(ℝ, R q) (padVec hq (X p))).symm.injective.comp
        ((hfd ▸ padVec_inj hq).comp (tangentSpaceCastModel 𝓘(ℝ, R q₀) (X p)).injective)
    exact hpad_inj.comp (hX.2.1 p)
  · intro d u hu
    rw [metric_pad hq hsm d hu, hX.2.2.2 d hu]

/-- **Open Metric Cone Around Any Submanifold Embedded in `≤ s_n + 28` Dimensions**:
Given ANY smooth embedding `X : M → ℝ^{q₀}` with `q₀ ≤ slots n + 28` (for instance `S^n ⊂ ℝ^{n+1}`,
`T^n ⊂ ℝ^{2n}`, or any submanifold embedded in `≤ s_n + 28` dimensions), there is a regularized
embedding `Z : M → ℝ^{slots n + 28}` arbitrarily `C¹`-close to `padMap hq X` and a budget `B`
such that EVERY smooth metric `g` in the entire unbounded open cone
`Bound B.input B.order (α * B.tolerance) (scaleTensor α (metric Z)) g` (`α > 0`) is realized
globally in `ℝ^{slots n + 28}` with explicit scaled displacement and chord retention from `X`. -/
theorem open_cone_around_embedded [CompactSpace M] [T2Space M] [Nonempty M]
    [IsManifold 𝓘(ℝ, R n) ∞ M] (hn : 0 < n)
    (hq : q₀ ≤ slots n + 28) {X : M → R q₀} (hX : Immersion n X) (he : Topology.IsEmbedding X)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hb' : b < 1) :
    ∃ (Z : M → R (slots n + 28)) (B : Budget n M),
      Immersion n Z ∧ Topology.IsEmbedding Z ∧
      (∀ x, ‖Z x - padMap hq X x‖ ≤ a) ∧
      ∀ α : ℝ, 0 < α → ∀ g : Tensors n M, SmoothTensor g →
        Bound B.input B.order (α * B.tolerance) (scaleTensor α (metric Z)) g →
          ∃ Y : M → R (slots n + 28), Realizes g Y ∧
            (∀ x, ‖Y x - Real.sqrt α • padMap hq X x‖ ≤ 2 * Real.sqrt α * a) ∧
            ∀ x y, (1 - b) ^ 2 * Real.sqrt α * ‖X x - X y‖ ≤ ‖Y x - Y y‖ := by
  have hXpad : Immersion n (padMap hq X) := immersion_pad hq hX
  have hepad : Topology.IsEmbedding (padMap hq X) := (padVec_isEmbedding hq).comp he
  obtain ⟨Z, B, hZ, hZe, _, hZdisp, _, htwo⟩ :=
    two_steps (M := M) hn (by omega : slots n < slots n + 28) hXpad hepad ha hb hb'
  refine ⟨Z, B, hZ, hZe, hZdisp, fun α hα g hg hbd => ?_⟩
  have hsq : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hbd₀ : Bound B.input B.order B.tolerance (metric Z) (scaleTensor α⁻¹ g) :=
    (bound_scaleTensor_iff hα (metric_tensor hZ.1) hg).mp hbd
  obtain ⟨Y₀, hY₀_real, hY₀_disp, hY₀_chord⟩ :=
    htwo (scaleTensor α⁻¹ g) (smoothTensor_scale α⁻¹ hg) hbd₀
  have hreal_sc : Realizes (scaleTensor α (scaleTensor α⁻¹ g)) (fun p => Real.sqrt α • Y₀ p) :=
    realizes_scale hα hY₀_real
  have hcancel : scaleTensor α (scaleTensor α⁻¹ g) = g := by
    rw [scaleTensor_mul, mul_inv_cancel₀ hα.ne', scaleTensor_one]
  rw [hcancel] at hreal_sc
  refine ⟨fun p => Real.sqrt α • Y₀ p, hreal_sc, fun x => ?_, fun x y => ?_⟩
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hsq.le]
    calc Real.sqrt α * ‖Y₀ x - padMap hq X x‖
        ≤ Real.sqrt α * (2 * a) := mul_le_mul_of_nonneg_left (hY₀_disp x) hsq.le
      _ = 2 * Real.sqrt α * a := by ring
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hsq.le]
    have hnormX : ‖padMap hq X x - padMap hq X y‖ = ‖X x - X y‖ := by
      simp only [padMap, ← map_sub, padVec_norm]
    have hch := hY₀_chord x y
    rw [hnormX] at hch
    calc (1 - b) ^ 2 * Real.sqrt α * ‖X x - X y‖
        = Real.sqrt α * ((1 - b) ^ 2 * ‖X x - X y‖) := by ring
      _ ≤ Real.sqrt α * ‖Y₀ x - Y₀ y‖ := mul_le_mul_of_nonneg_left hch hsq.le

/-- Direct-sum map `M → ℝ^{q₁ + q₂}` stacking two smooth maps orthogonally. -/
def sumMap (X₁ : M → R q₁) (X₂ : M → R q₂) : M → R (q₁ + q₂) :=
  fun p => Fin.addCases (X₁ p) (X₂ p)

private def inlCLM (q₁ q₂ : ℕ) : R q₁ →L[ℝ] R (q₁ + q₂) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Fin.addCases v 0
      map_add' := fun v w => by ext i; refine Fin.addCases ?_ ?_ i <;> simp
      map_smul' := fun c v => by ext i; refine Fin.addCases ?_ ?_ i <;> simp }

private def inrCLM (q₁ q₂ : ℕ) : R q₂ →L[ℝ] R (q₁ + q₂) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => Fin.addCases 0 w
      map_add' := fun v w => by ext i; refine Fin.addCases ?_ ?_ i <;> simp
      map_smul' := fun c v => by ext i; refine Fin.addCases ?_ ?_ i <;> simp }

private def fstCLM (q₁ q₂ : ℕ) : R (q₁ + q₂) →L[ℝ] R q₁ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z i => z (Fin.castAdd q₂ i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

omit [TopologicalSpace M] [ChartedSpace (R n) M] in
private lemma sumMap_eq_add (X₁ : M → R q₁) (X₂ : M → R q₂) :
    sumMap X₁ X₂ = fun p => inlCLM q₁ q₂ (X₁ p) + inrCLM q₁ q₂ (X₂ p) := by
  ext p i
  simp only [sumMap, inlCLM, inrCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
  refine Fin.addCases (fun a => by simp) (fun b => by simp) i

lemma smoothMap_sum {X₁ : M → R q₁} {X₂ : M → R q₂}
    (h₁ : SmoothMap n X₁) (h₂ : SmoothMap n X₂) :
    SmoothMap n (sumMap X₁ X₂) := by
  intro d
  have hloc : localMap (sumMap X₁ X₂) d =
      fun u => inlCLM q₁ q₂ (localMap X₁ d u) + inrCLM q₁ q₂ (localMap X₂ d u) := by
    ext u i; exact congrFun (congrFun (sumMap_eq_add X₁ X₂) (d.val.symm u)) i
  rw [hloc]
  exact ((inlCLM q₁ q₂).contDiff.comp_contDiffOn (h₁ d)).add
    ((inrCLM q₁ q₂).contDiff.comp_contDiffOn (h₂ d))

lemma metric_sumMap {X₁ : M → R q₁} {X₂ : M → R q₂}
    (h₁ : SmoothMap n X₁) (h₂ : SmoothMap n X₂) :
    same (n := n) (metric (n := n) (sumMap X₁ X₂))
      (addTensor (metric (n := n) X₁) (metric (n := n) X₂)) := by
  intro d x hx
  have hd1 : DifferentiableAt ℝ (localMap X₁ d) x :=
    ((h₁ d).contDiffAt (d.val.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (localMap X₂ d) x :=
    ((h₂ d).contDiffAt (d.val.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hpart : ∀ i : Fin n, partialMap (sumMap X₁ X₂) d x i =
      inlCLM q₁ q₂ (partialMap X₁ d x i) + inrCLM q₁ q₂ (partialMap X₂ d x i) := by
    intro i
    unfold partialMap
    have hloc : localMap (sumMap X₁ X₂) d =
        fun u => inlCLM q₁ q₂ (localMap X₁ d u) + inrCLM q₁ q₂ (localMap X₂ d u) := by
      ext u r; exact congrFun (congrFun (sumMap_eq_add X₁ X₂) (d.val.symm u)) r
    have hd1' : DifferentiableAt ℝ (fun u => inlCLM q₁ q₂ (localMap X₁ d u)) x :=
      (inlCLM q₁ q₂).differentiableAt.comp x hd1
    have hd2' : DifferentiableAt ℝ (fun u => inrCLM q₁ q₂ (localMap X₂ d u)) x :=
      (inrCLM q₁ q₂).differentiableAt.comp x hd2
    rw [hloc, fderiv_fun_add hd1' hd2']
    change (fderiv ℝ (inlCLM q₁ q₂ ∘ localMap X₁ d) x) (basisVector i) +
        (fderiv ℝ (inrCLM q₁ q₂ ∘ localMap X₂ d) x) (basisVector i) = _
    rw [fderiv_comp x (inlCLM q₁ q₂).differentiableAt hd1, (inlCLM q₁ q₂).fderiv]
    rw [fderiv_comp x (inrCLM q₁ q₂).differentiableAt hd2, (inrCLM q₁ q₂).fderiv]
    rfl
  ext i j
  simp only [metric, addTensor, hpart, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp [inlCLM, inrCLM]
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp [inlCLM, inrCLM]

/-- **Orthogonal Direct-Sum Isometric Realization**:
If `X₁ : M → ℝ^{q₁}` isometrically embeds `(M, g₁)` and `X₂ : M → ℝ^{q₂}` is ANY smooth map
(not necessarily an immersion or injective — e.g. any finite tuple of smooth scalar functions
inducing a positive-semidefinite sum of squares `∑ (dφ_r)²`), then `sumMap X₁ X₂ : M → ℝ^{q₁ + q₂}`
isometrically embeds `(M, g₁ + metric X₂)`. -/
theorem realizes_add_pullback [IsManifold 𝓘(ℝ, R n) ∞ M]
    {g₁ : Tensors n M} {X₁ : M → R q₁} {X₂ : M → R q₂}
    (h₁ : Realizes g₁ X₁) (h₂ : SmoothMap n X₂) :
    Realizes (addTensor g₁ (metric X₂)) (sumMap X₁ X₂) := by
  have hsm1 : SmoothMap n X₁ := smooth_iff.mpr h₁.1
  have hsm_sum : SmoothMap n (sumMap X₁ X₂) := smoothMap_sum hsm1 h₂
  have hmd_sum : ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R (q₁ + q₂)) ∞ (sumMap X₁ X₂) :=
    smooth_iff.mp hsm_sum
  have hfst : ∀ p, fstCLM q₁ q₂ (sumMap X₁ X₂ p) = X₁ p := by
    intro p; ext i; simp [fstCLM, sumMap]
  have hfst_comp : (fstCLM q₁ q₂) ∘ sumMap X₁ X₂ = X₁ := funext hfst
  have hfst_cd : ContDiff ℝ ∞ (fstCLM q₁ q₂) := (fstCLM q₁ q₂).contDiff
  refine ⟨hmd_sum, fun p => ?_, ?_, ?_⟩
  · have hmd_s : MDifferentiableAt 𝓘(ℝ, R n) 𝓘(ℝ, R (q₁ + q₂)) (sumMap X₁ X₂) p :=
      (hmd_sum p).mdifferentiableAt (by simp)
    have hmd_f : MDifferentiableAt 𝓘(ℝ, R (q₁ + q₂)) 𝓘(ℝ, R q₁) (fstCLM q₁ q₂) (sumMap X₁ X₂ p) :=
      (hfst_cd.contMDiff _).mdifferentiableAt (by simp)
    have hchain := mfderiv_comp p hmd_f hmd_s
    rw [hfst_comp] at hchain
    intro v w hvw
    apply h₁.2.1 p
    rw [hchain]
    exact congrArg (mfderiv 𝓘(ℝ, R (q₁ + q₂)) 𝓘(ℝ, R q₁) (fstCLM q₁ q₂) (sumMap X₁ X₂ p)) hvw
  · have hcont_s : Continuous (sumMap X₁ X₂) := hmd_sum.continuous
    refine Topology.IsEmbedding.of_comp hcont_s (fstCLM q₁ q₂).continuous ?_
    simpa only [hfst_comp] using h₁.2.2.1
  · intro d u hu
    rw [metric_sumMap hsm1 h₂ d hu]
    ext i j
    simp only [addTensor, congrFun (congrFun (h₁.2.2.2 d hu) i) j]

/-- Any direct-sum realization with `q₁ + q₂ ≤ slots n + 28` embeds isometrically into
Yang–Wang's exact dimension `slots n + 28`. -/
theorem realizes_add_pullback_yangWang [IsManifold 𝓘(ℝ, R n) ∞ M]
    (hq : q₁ + q₂ ≤ slots n + 28) {g₁ : Tensors n M} {X₁ : M → R q₁} {X₂ : M → R q₂}
    (h₁ : Realizes g₁ X₁) (h₂ : SmoothMap n X₂) :
    ∃ Y : M → R (slots n + 28), Realizes (addTensor g₁ (metric X₂)) Y :=
  ⟨padMap hq (sumMap X₁ X₂), realizes_pad hq (realizes_add_pullback h₁ h₂)⟩

/-! ### 4. Compact Scaling-Ray Family & Uniformity -/

private lemma compact_jet_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : Test n M} (d : ℕ) (f : Chart n M → R n → F)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f (T.c i)) (T.c i).val.target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ T.K i, ‖jet d (f (T.c i)) ((T.c i).val x)‖ ≤ C := by
  have hbd_each : ∀ i : T.I, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ T.K i, ‖jet d (f (T.c i)) ((T.c i).val x)‖ ≤ C := by
    intro i
    let Kimg : Set (R n) := (T.c i).val '' T.K i
    have hKcomp : IsCompact Kimg :=
      (T.compact i).image_of_continuousOn
        ((T.c i).val.continuousOn.mono (T.inside i))
    have hKsub : Kimg ⊆ (T.c i).val.target := by
      rintro _ ⟨x, hx, rfl⟩
      exact (T.c i).val.map_source (T.inside i hx)
    have hcont : ContinuousOn (fun u : R n => ‖jet d (f (T.c i)) u‖) Kimg := by
      refine continuous_norm.comp_continuousOn ?_
      rw [continuousOn_pi]
      intro j
      have hcd := (hf i).continuousOn_iteratedFDerivWithin (m := j.val) (by simp)
        ((T.c i).val.open_target.uniqueDiffOn)
      refine (hcd.mono hKsub).congr fun u hu => ?_
      exact (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f (T.c i)) j.val
        (T.c i).val.open_target (hKsub hu)).symm
    rcases Kimg.eq_empty_or_nonempty with hemp | hne
    · refine ⟨0, le_rfl, fun x hx => ?_⟩
      exfalso
      have : (T.c i).val x ∈ Kimg := ⟨x, hx, rfl⟩
      rw [hemp] at this; exact this
    · obtain ⟨u₀, _, hu₀⟩ := hKcomp.exists_isMaxOn hne hcont
      refine ⟨max 0 ‖jet d (f (T.c i)) u₀‖, le_max_left _ _, fun x hx => ?_⟩
      exact (hu₀ ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  choose C hC0 hC using hbd_each
  refine ⟨∑ i : T.I, C i, Finset.sum_nonneg fun i _ => hC0 i, fun i x hx => ?_⟩
  exact (hC i x hx).trans (Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_univ i))

/-- Every positive scaling ray `t ↦ t • Z` (`t ∈ [r₁, r₂]`) of a smooth map satisfies `Family n`. -/
theorem scalingRay_family [IsManifold 𝓘(ℝ, R n) ∞ M]
    {Z : M → R q} (hZ : SmoothMap n Z) (r₁ r₂ : ℝ) :
    Family n (P := Set.Icc r₁ r₂) (fun t p => (t : ℝ) • Z p) := by
  intro t T ε hε
  constructor
  · obtain ⟨C, hC0, hC⟩ := compact_jet_bound (T := T) 1 (localMap Z) (fun i => hZ (T.c i))
    have hδ : 0 < ε / (C + 1) := div_pos hε (by linarith)
    have hnhds : ∀ᶠ u : Set.Icc r₁ r₂ in 𝓝 t, |(t : ℝ) - (u : ℝ)| < ε / (C + 1) := by
      have hcont : Continuous (fun u : Set.Icc r₁ r₂ => |(t : ℝ) - (u : ℝ)|) :=
        continuous_abs.comp (continuous_const.sub continuous_subtypeVal)
      have hval : |(t : ℝ) - (t : ℝ)| < ε / (C + 1) := by simpa using hδ
      exact hcont.continuousAt.eventually (gt_mem_nhds hval)
    filter_upwards [hnhds] with u hu i x hx
    have hcdZ : ContDiffAt ℝ ∞ (localMap Z (T.c i)) ((T.c i).val x) :=
      (hZ (T.c i)).contDiffAt ((T.c i).val.open_target.mem_nhds
        ((T.c i).val.map_source (T.inside i hx)))
    rw [localMap_smul, localMap_smul, jet_smul 1 _ hcdZ, jet_smul 1 _ hcdZ,
      tower_sub_smul, norm_smul, Real.norm_eq_abs]
    calc |(t : ℝ) - (u : ℝ)| * ‖jet 1 (localMap Z (T.c i)) ((T.c i).val x)‖
        ≤ |(t : ℝ) - (u : ℝ)| * C := mul_le_mul_of_nonneg_left (hC i x hx) (abs_nonneg _)
      _ ≤ |(t : ℝ) - (u : ℝ)| * (C + 1) := by nlinarith [abs_nonneg ((t : ℝ) - (u : ℝ))]
      _ < (ε / (C + 1)) * (C + 1) := mul_lt_mul_of_pos_right hu (by linarith)
      _ = ε := div_mul_cancel₀ ε (by linarith)
  · intro d
    obtain ⟨C, hC0, hC⟩ := compact_jet_bound (T := T) d (metric Z)
      (fun i => (metric_tensor hZ).1 (T.c i))
    have hδ : 0 < ε / (C + 1) := div_pos hε (by linarith)
    have hnhds : ∀ᶠ u : Set.Icc r₁ r₂ in 𝓝 t, |(t : ℝ) ^ 2 - (u : ℝ) ^ 2| < ε / (C + 1) := by
      have hcont : Continuous (fun u : Set.Icc r₁ r₂ => |(t : ℝ) ^ 2 - (u : ℝ) ^ 2|) :=
        continuous_abs.comp (continuous_const.sub (continuous_subtypeVal.pow 2))
      have hval : |(t : ℝ) ^ 2 - (t : ℝ) ^ 2| < ε / (C + 1) := by simpa using hδ
      exact hcont.continuousAt.eventually (gt_mem_nhds hval)
    filter_upwards [hnhds] with u hu i x hx
    have hmem : (T.c i).val x ∈ (T.c i).val.target :=
      (T.c i).val.map_source (T.inside i hx)
    have hcdM : ContDiffAt ℝ ∞ (metric Z (T.c i)) ((T.c i).val x) :=
      ((metric_tensor hZ).1 (T.c i)).contDiffAt ((T.c i).val.open_target.mem_nhds hmem)
    have hjt : jet d (metric (fun p => (t : ℝ) • Z p) (T.c i)) ((T.c i).val x) =
        (t : ℝ) ^ 2 • jet d (metric Z (T.c i)) ((T.c i).val x) := by
      have hloc : metric (fun p => (t : ℝ) • Z p) (T.c i) =ᶠ[𝓝 ((T.c i).val x)]
          (t : ℝ) ^ 2 • metric Z (T.c i) :=
        Filter.eventuallyEq_of_mem ((T.c i).val.open_target.mem_nhds hmem) fun y hy => by
          simpa [scaleTensor_eq_smul] using metric_smul hZ (t : ℝ) (T.c i) hy
      rw [← jet_smul d ((t : ℝ) ^ 2) hcdM]
      funext j; exact (Filter.EventuallyEq.iteratedFDeriv ℝ hloc j.val).eq_of_nhds
    have hju : jet d (metric (fun p => (u : ℝ) • Z p) (T.c i)) ((T.c i).val x) =
        (u : ℝ) ^ 2 • jet d (metric Z (T.c i)) ((T.c i).val x) := by
      have hloc : metric (fun p => (u : ℝ) • Z p) (T.c i) =ᶠ[𝓝 ((T.c i).val x)]
          (u : ℝ) ^ 2 • metric Z (T.c i) :=
        Filter.eventuallyEq_of_mem ((T.c i).val.open_target.mem_nhds hmem) fun y hy => by
          simpa [scaleTensor_eq_smul] using metric_smul hZ (u : ℝ) (T.c i) hy
      rw [← jet_smul d ((u : ℝ) ^ 2) hcdM]
      funext j; exact (Filter.EventuallyEq.iteratedFDeriv ℝ hloc j.val).eq_of_nhds
    rw [hjt, hju, tower_sub_smul, norm_smul, Real.norm_eq_abs]
    calc |(t : ℝ) ^ 2 - (u : ℝ) ^ 2| * ‖jet d (metric Z (T.c i)) ((T.c i).val x)‖
        ≤ |(t : ℝ) ^ 2 - (u : ℝ) ^ 2| * C := mul_le_mul_of_nonneg_left (hC i x hx) (abs_nonneg _)
      _ ≤ |(t : ℝ) ^ 2 - (u : ℝ) ^ 2| * (C + 1) := by
          nlinarith [abs_nonneg ((t : ℝ) ^ 2 - (u : ℝ) ^ 2)]
      _ < (ε / (C + 1)) * (C + 1) := mul_lt_mul_of_pos_right hu (by linarith)
      _ = ε := div_mul_cancel₀ ε (by linarith)

/-- **Uniform Metric Neighborhood Along Any Compact Positive Scaling Ray**:
On every compact Hausdorff positive-dimensional manifold `M`, for any compact positive
interval `[r₁, r₂]` (`0 < r₁`) and margins `a > 0, 0 < b < 1`, there is a regular embedding
`Z : M → ℝ^{slots n + 28}` and ONE single uniform `(S, k, r)` covering the entire ray
`t ↦ t • Z` (`t ∈ [r₁, r₂]`). -/
theorem uniform_scaling_ray [CompactSpace M] [T2Space M] [Nonempty M]
    [IsManifold 𝓘(ℝ, R n) ∞ M] (hn : 0 < n)
    {r₁ r₂ a b : ℝ} (hr₁ : 0 < r₁) (ha : 0 < a) (hb : 0 < b) (hb' : b < 1) :
    ∃ (Z : M → R (slots n + 28)) (S : Test n M) (k : ℕ) (r : ℝ),
      Immersion n Z ∧ Topology.IsEmbedding Z ∧ 0 < r ∧
      ∀ t : Set.Icc r₁ r₂, ∀ g : Tensors n M,
        SmoothTensor g → Bound S k r (metric (fun p => (t : ℝ) • Z p)) g →
          ∃ (Y : M → R (slots n + 28)) (T : Test n M), (∀ x, ∃ i, x ∈ T.K i) ∧ Realizes g Y ∧
            Bound T 1 a (localMap (fun p => (t : ℝ) • Z p)) (localMap Y) ∧
            (∀ x, ‖Y x - (t : ℝ) • Z x‖ ≤ a) ∧
            ∀ x y, (1 - b) * ‖(t : ℝ) • Z x - (t : ℝ) • Z y‖ ≤ ‖Y x - Y y‖ := by
  obtain ⟨U, hu, _, hbgt⟩ := budgets (M := M) (q := slots n + 28) hn (by omega)
  obtain ⟨X, hX, hXe⟩ := seed (M := M) (q := slots n + 28) (by omega) (surplus n)
  obtain ⟨T0, r0, hr0, _, _, hm0⟩ := margin hX hXe
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨v0, hv0⟩ := realize_test (q := slots n + 28) T0 hr0
  obtain ⟨Z, hZ_mem, hZ_close⟩ := hu.2.2 X hX.1 v0
  have hZ_imm : Immersion n Z := hu.1 Z hZ_mem
  obtain ⟨hmZ, _⟩ := hm0 Z hZ_imm.1 (hv0 X Z hZ_close)
  have hZ_emb : Topology.IsEmbedding Z :=
    ((smooth_iff.mp hZ_imm.1).continuous.isClosedEmbedding
      (hmZ.injective (by norm_num) hXe.injective)).isEmbedding
  have ht_pos : ∀ t : Set.Icc r₁ r₂, 0 < (t : ℝ) := fun t => lt_of_lt_of_le hr₁ t.2.1
  have hc_ray : ∀ t : Set.Icc r₁ r₂, ∀ a' b' : ℝ, 0 < a' → 0 < b' →
      ∃ B : Budget n M, Controls B (fun p => (t : ℝ) • Z p) a' b' := by
    intro t a' b' ha' hb''
    obtain ⟨B0, hB0⟩ := hbgt Z hZ_mem hZ_emb (a' / (t : ℝ)) b' (div_pos ha' (ht_pos t)) hb''
    refine ⟨scaleBudget (t : ℝ) (ht_pos t) B0, ?_⟩
    have hctrl := controls_scale (ht_pos t) hZ_imm.1 hB0
    rwa [mul_div_cancel₀ _ (ht_pos t).ne'] at hctrl
  obtain ⟨S, k, r, hr, hunif⟩ := uniform (P := Set.Icc r₁ r₂)
    (scalingRay_family hZ_imm.1 r₁ r₂)
    (fun t => immersion_smul (ht_pos t).ne' hZ_imm)
    (fun t => isEmbedding_smul (ht_pos t).ne' hZ_emb)
    hc_ray ha hb hb'
  exact ⟨Z, S, k, r, hZ_imm, hZ_emb, hr, hunif⟩

/-! ### 5. Quantitative Polynomial-Rate High-Frequency Convergence Criterion -/

/-- **Quantitative Polynomial-Rate Discharge of `ratio`**:
Whenever a sequence of controlled embeddings `Z_j` has tolerances decaying no faster than
`c_tol * (j + 1)^{-β}` (`c_tol > 0`, `β ≥ 0`) and metric errors decaying faster as
`C_err * (j + 1)^{-α}` (`α > β`), the ratio `err j / (B j).tolerance → 0`, yielding an
exact smooth isometric embedding realizing `g` with controlled displacement and chords. -/
theorem ratio_of_polynomial_rate [CompactSpace M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    {g : Tensors n M} (hg : SmoothTensor g)
    {Z : ℕ → M → R q} {B : ℕ → Budget n M} {a b err : ℕ → ℝ}
    (hc : ∀ j, Controls (B j) (Z j) (a j) (b j))
    (he : ∀ j, Topology.IsEmbedding (Z j)) (hb : ∀ j, b j < 1)
    (ht : ∀ j, Bound (B j).input (B j).order (err j) (metric (Z j)) g)
    {c_tol C_err α β : ℝ} (hc_tol : 0 < c_tol) (hC_err : 0 ≤ C_err) (hβα : β < α)
    (herr_nn : ∀ j : ℕ, 0 ≤ err j)
    (htol_lb : ∀ j : ℕ, c_tol * ((j : ℝ) + 1) ^ (-β) ≤ (B j).tolerance)
    (herr_ub : ∀ j : ℕ, err j ≤ C_err * ((j : ℝ) + 1) ^ (-α)) :
    ∀ᶠ j in atTop, ∃ Y : M → R q, Realizes g Y ∧
      Bound (B j).output 1 (B j).cap (localMap (Z j)) (localMap Y) ∧
      (∀ x, ‖Y x - Z j x‖ ≤ a j) ∧ ∀ x y, (1 - b j) * ‖Z j x - Z j y‖ ≤ ‖Y x - Y y‖ := by
  have hl : Tendsto (fun j : ℕ => err j / (B j).tolerance) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun j : ℕ => (C_err / c_tol) * ((j : ℝ) + 1) ^ (-(α - β)))
      (fun j => div_nonneg (herr_nn j) (B j).pos.le) (fun j => ?_) ?_
    · have hjpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hlb_pos : 0 < c_tol * ((j : ℝ) + 1) ^ (-β) :=
        mul_pos hc_tol (Real.rpow_pos_of_pos hjpos (-β))
      calc err j / (B j).tolerance
          ≤ (C_err * ((j : ℝ) + 1) ^ (-α)) / (c_tol * ((j : ℝ) + 1) ^ (-β)) :=
            div_le_div₀ (by positivity) (herr_ub j) hlb_pos (htol_lb j)
        _ = (C_err / c_tol) * ((j : ℝ) + 1) ^ (-(α - β)) := by
            rw [mul_div_mul_comm, ← Real.rpow_sub hjpos]
            congr 2; ring
    · have hpow : Tendsto (fun j : ℕ => ((j : ℝ) + 1) ^ (-(α - β))) atTop (𝓝 0) := by
        have hnat : Tendsto (fun j : ℕ => ((j : ℝ) + 1)) atTop atTop :=
          (tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
        exact (tendsto_rpow_neg_atTop (sub_pos.mpr hβα)).comp hnat
      simpa using hpow.const_mul (C_err / c_tol)
  exact ratio hg hc he hb ht hl

end Wave3.GlobalEmbedding
