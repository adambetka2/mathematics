module

public import MassGap.Torus.Box
public import Mathlib.Topology.UniformSpace.Dini
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep
open scoped InnerProductSpace

namespace YMMassGap.Torus

section Abstract
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : H →L[ℝ] H}

theorem exists_eigenbasis (hT : IsCompactOperator T) (hs : T.IsSymmetric) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ H) (l : ι → ℝ), ∀ i, T (b i) = l i • b i := by
  let V (c : ℝ) : Submodule ℝ H := Module.End.eigenspace (T : Module.End ℝ H) c
  have mem (c : ℝ) (x : H) : x ∈ V c ↔ T x = c • x := Module.End.mem_eigenspace_iff
  have closed (c : ℝ) : IsClosed (V c : Set H) := by
    have e : (V c : Set H) = {x | T x = c • x} := Set.ext fun x => mem c x
    rw [e]
    exact isClosed_eq T.continuous (continuous_const_smul c)
  have complete (c : ℝ) : CompleteSpace (V c) := (closed c).completeSpace_coe
  choose w b hb using fun c : ℝ => exists_hilbertBasis ℝ (V c)
  have orth : OrthogonalFamily ℝ (fun c => V c) fun c => (V c).subtypeₗᵢ :=
    hs.orthogonalFamily_eigenspaces
  let v : (Σ c : ℝ, w c) → H := fun a => (b a.1 a.2 : H)
  have hv : Orthonormal ℝ v := orth.orthonormal_sigma_orthonormal fun c => (b c).orthonormal
  have bot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff, ← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT hs]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro y hy
    induction hy using Submodule.iSup_induction' with
    | mem c y hy =>
      let y' : V c := ⟨y,hy⟩
      have h := (b c).hasSum_repr y'
      have h' := (h.mapL (V c).subtypeL).mapL (innerSL ℝ x)
      have h₂ : HasSum (fun i => ⟪x,((((b c).repr y') i • b c i : V c) : H)⟫_ℝ) ⟪x,y⟫_ℝ := h'
      have z : HasSum (fun _ : w c => (0:ℝ)) (⟪x,y⟫_ℝ) := by
        refine h₂.congr_fun fun i => ?_
        have hi := hx (v ⟨c,i⟩) (Submodule.subset_span ⟨⟨c,i⟩,rfl⟩)
        rw [Submodule.coe_smul, inner_smul_right, real_inner_comm]
        exact (mul_eq_zero_of_right _ hi).symm
      rw [real_inner_comm]
      exact z.unique hasSum_zero
    | zero => exact inner_zero_left _
    | add y z _ _ hy hz => rw [inner_add_left,hy,hz,add_zero]
  refine ⟨Σ c : ℝ, w c,HilbertBasis.mkOfOrthogonalEqBot hv bot,fun a => a.1,fun a => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (mem a.1 _).mp (b a.1 a.2).2

end Abstract

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {K : X → X → ℝ}

def vec (μ : Measure X) [IsProbabilityMeasure μ] : C(X,ℝ) →L[ℝ] Lp ℝ 2 μ :=
  ContinuousMap.toLp 2 μ ℝ

omit [T2Space X] [SecondCountableTopology X] in
theorem vec_inner (f g : C(X,ℝ)) : ⟪vec μ f,vec μ g⟫_ℝ = dot μ f g := by
  unfold vec dot
  rw [ContinuousMap.inner_toLp]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [mul_comm]

theorem vec_dense : DenseRange (vec μ) := by
  have : μ.WeaklyRegular := inferInstance
  exact ContinuousMap.toLp_denseRange (E := ℝ) μ ℝ (by norm_num)

def rows (μ : Measure X) [IsProbabilityMeasure μ]
    (hc : Continuous (fun p : X × X => K p.1 p.2)) : C(X,Lp ℝ 2 μ) :=
  (⟨vec μ,(vec μ).continuous⟩ : C(C(X,ℝ),Lp ℝ 2 μ)).comp
    (ContinuousMap.curry ⟨fun p : X × X => K p.1 p.2,hc⟩)

variable (hc : Continuous (fun p : X × X => K p.1 p.2))

omit [T2Space X] [SecondCountableTopology X] in
theorem rows_inner (x : X) (f : C(X,ℝ)) : ⟪rows μ hc x,vec μ f⟫_ℝ = act μ K f x :=
  vec_inner _ _

omit [T2Space X] [SecondCountableTopology X] in
theorem rows_norm (x : X) : ‖rows μ hc x‖^2 = dot μ (K x) (K x) := by
  rw [← real_inner_self_eq_norm_sq]
  exact vec_inner _ _

def values (μ : Measure X) [IsProbabilityMeasure μ]
    (hc : Continuous (fun p : X × X => K p.1 p.2)) : Lp ℝ 2 μ →ₗ[ℝ] C(X,ℝ) where
  toFun f := ⟨fun x => ⟪rows μ hc x,f⟫_ℝ,(rows μ hc).continuous.inner continuous_const⟩
  map_add' f g := ContinuousMap.ext fun x => by
    change ⟪rows μ hc x,f + g⟫_ℝ = ⟪rows μ hc x,f⟫_ℝ + ⟪rows μ hc x,g⟫_ℝ
    exact inner_add_right _ _ _
  map_smul' r f := ContinuousMap.ext fun x => by
    change ⟪rows μ hc x,r • f⟫_ℝ = r * ⟪rows μ hc x,f⟫_ℝ
    exact inner_smul_right _ _ _

omit [T2Space X] [SecondCountableTopology X] in
theorem values_bound (f : Lp ℝ 2 μ) : ‖values μ hc f‖ ≤ ‖rows μ hc‖ * ‖f‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun x => ?_
  exact (norm_inner_le_norm (𝕜 := ℝ) (rows μ hc x) f).trans
    (mul_le_mul_of_nonneg_right ((rows μ hc).norm_coe_le_norm x) (norm_nonneg f))

def image (μ : Measure X) [IsProbabilityMeasure μ]
    (hc : Continuous (fun p : X × X => K p.1 p.2)) : Lp ℝ 2 μ →L[ℝ] C(X,ℝ) :=
  (values μ hc).mkContinuous ‖rows μ hc‖ (values_bound hc)

omit [T2Space X] [SecondCountableTopology X] in
theorem image_apply (f : Lp ℝ 2 μ) (x : X) : image μ hc f x = ⟪rows μ hc x,f⟫_ℝ := rfl

def op (μ : Measure X) [IsProbabilityMeasure μ]
    (hc : Continuous (fun p : X × X => K p.1 p.2)) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (vec μ).comp (image μ hc)

omit [T2Space X] [SecondCountableTopology X] in
theorem op_vec (f : C(X,ℝ)) :
    op μ hc (vec μ f) = vec μ ⟨act μ K f,act_cont hc f.continuous⟩ :=
  congrArg (vec μ) (ContinuousMap.ext fun x => rows_inner hc x f)

omit [T2Space X] [SecondCountableTopology X] in
theorem op_norm (f : Lp ℝ 2 μ) :
    ‖op μ hc f‖^2 = ∫ x, ⟪rows μ hc x,f⟫_ℝ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪vec μ (image μ hc f),vec μ (image μ hc f)⟫_ℝ = _
  rw [vec_inner]
  unfold dot
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact (pow_two (⟪rows μ hc x,f⟫_ℝ)).symm

theorem op_symm (sym : ∀ x y, K x y = K y x) : (op μ hc).IsSymmetric := by
  intro f g
  refine vec_dense.induction_on₂ (p := fun f g => ⟪op μ hc f,g⟫_ℝ = ⟪f,op μ hc g⟫_ℝ) ?_ ?_ f g
  · exact isClosed_eq (((op μ hc).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((op μ hc).continuous.comp continuous_snd))
  · intro a b
    rw [op_vec,op_vec,vec_inner,vec_inner]
    exact (adjoint hc sym a.continuous b.continuous).symm

section Parseval
variable {ι : Type} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ))

omit [T2Space X] [SecondCountableTopology X] in

theorem parseval_uniform : TendstoUniformly
    (fun (F : Finset ι) x => ∑ i ∈ F, ⟪rows μ hc x,b i⟫_ℝ ^ 2)
    (fun x => ‖rows μ hc x‖^2) atTop := by
  refine Monotone.tendstoUniformly_of_forall_tendsto ?_ ?_ ?_ ?_
  · exact fun F => continuous_finsetSum _ fun i _ =>
      (((rows μ hc).continuous.inner continuous_const).pow 2)
  · intro F G h x
    exact Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _
  · exact (rows μ hc).continuous.norm.pow 2
  · intro x
    have h := b.hasSum_norm_inner_sq (rows μ hc x)
    simpa only [HasSum, SummationFilter.unconditional_filter, Real.norm_eq_abs, sq_abs,
      real_inner_comm] using h

omit [T2Space X] [SecondCountableTopology X] in

theorem hs_hasSum : HasSum (fun i => ‖op μ hc (b i)‖^2) (hs μ K) := by
  have cont (i : ι) : Continuous (fun x => ⟪rows μ hc x,b i⟫_ℝ ^ 2) :=
    ((rows μ hc).continuous.inner continuous_const).pow 2
  have eq (F : Finset ι) : (∑ i ∈ F, ‖op μ hc (b i)‖^2) =
      ∫ x, ∑ i ∈ F, ⟪rows μ hc x,b i⟫_ℝ ^ 2 ∂μ := by
    rw [integral_finsetSum _ fun i _ => ci (cont i)]
    exact Finset.sum_congr rfl fun i _ => op_norm hc _
  have lim : hs μ K = ∫ x, ‖rows μ hc x‖^2 ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => (rows_norm hc x).symm)
  unfold HasSum
  rw [lim]
  simp only [eq, SummationFilter.unconditional_filter]
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [Metric.tendstoUniformly_iff.mp (parseval_uniform hc b) (ε/2) (by positivity)]
    with F hF
  have i₁ : Integrable (fun x => ∑ i ∈ F, ⟪rows μ hc x,b i⟫_ℝ ^ 2) μ :=
    ci (continuous_finsetSum _ fun i _ => cont i)
  have i₂ : Integrable (fun x => ‖rows μ hc x‖^2) μ := ci ((rows μ hc).continuous.norm.pow 2)
  rw [Real.dist_eq, ← integral_sub i₁ i₂, ← Real.norm_eq_abs]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C := ε/2)
    (Eventually.of_forall fun x => ?_)) ?_
  · have := hF x
    rw [dist_comm, Real.dist_eq] at this
    exact this.le
  · rw [probReal_univ, mul_one]
    linarith

def cut (F : Finset ι) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ∑ i ∈ F, (innerSL ℝ (b i)).smulRight (op μ hc (b i))

omit [T2Space X] [SecondCountableTopology X] in
theorem cut_apply (F : Finset ι) (f : Lp ℝ 2 μ) :
    cut hc b F f = ∑ i ∈ F, ⟪b i,f⟫_ℝ • op μ hc (b i) := by
  classical
  unfold cut
  induction F using Finset.induction_on with
  | empty => rfl
  | @insert i F hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rfl

omit [T2Space X] [SecondCountableTopology X] in
theorem cut_compact (F : Finset ι) : IsCompactOperator (cut hc b F) := by
  classical
  unfold cut
  induction F using Finset.induction_on with
  | empty => simpa using (isCompactOperator_zero (M₁ := Lp ℝ 2 μ) (M₂ := Lp ℝ 2 μ))
  | @insert i F hi ih =>
    rw [Finset.sum_insert hi]
    refine IsCompactOperator.add ?_ ih
    exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ (b i))).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℝ (op μ hc (b i)))

omit [T2Space X] [SecondCountableTopology X] in
theorem cut_image (F : Finset ι) (f : Lp ℝ 2 μ) :
    op μ hc f - cut hc b F f =
      vec μ (image μ hc (f - ∑ i ∈ F, ⟪b i,f⟫_ℝ • b i)) := by
  have e : cut hc b F f = op μ hc (∑ i ∈ F, ⟪b i,f⟫_ℝ • b i) := by
    rw [cut_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul (op μ hc) _ _).symm
  rw [e, ← map_sub]
  rfl

omit [T2Space X] [SecondCountableTopology X] in

theorem residual_row (F : Finset ι) (f : Lp ℝ 2 μ) (x : X) :
    ⟪rows μ hc x,f - ∑ i ∈ F, ⟪b i,f⟫_ℝ • b i⟫_ℝ ^ 2 ≤
      (‖rows μ hc x‖^2 - ∑ i ∈ F, ⟪rows μ hc x,b i⟫_ℝ ^ 2) * ‖f‖^2 := by
  let k := rows μ hc x
  let z := k - ∑ i ∈ F, ⟪b i,k⟫_ℝ • b i
  have pair : ⟪k,f - ∑ i ∈ F, ⟪b i,f⟫_ℝ • b i⟫_ℝ = ⟪z,f⟫_ℝ := by
    unfold z
    rw [inner_sub_right, inner_sub_left, inner_sum, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, real_inner_smul_left, real_inner_comm k (b i)]
    ring
  have size : ‖z‖^2 = ‖k‖^2 - ∑ i ∈ F, ⟪k,b i⟫_ℝ ^ 2 := by
    have on := b.orthonormal
    have e₁ : ⟪∑ i ∈ F, ⟪b i,k⟫_ℝ • b i,∑ i ∈ F, ⟪b i,k⟫_ℝ • b i⟫_ℝ =
        ∑ i ∈ F, ⟪k,b i⟫_ℝ ^ 2 := by
      rw [on.inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_comm k (b i)]
      simp [sq]
    have e₂ : ⟪k,∑ i ∈ F, ⟪b i,k⟫_ℝ • b i⟫_ℝ = ∑ i ∈ F, ⟪k,b i⟫_ℝ ^ 2 := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right, real_inner_comm k (b i), sq]
    unfold z
    rw [@norm_sub_sq_real, ← real_inner_self_eq_norm_sq (∑ i ∈ F, ⟪b i,k⟫_ℝ • b i), e₁, e₂]
    ring
  rw [pair, ← size, ← mul_pow]
  exact sq_le_sq' (by linarith [neg_le_of_abs_le (abs_real_inner_le_norm z f)])
    (real_inner_le_norm z f)

omit [T2Space X] [SecondCountableTopology X] in
theorem op_compact : IsCompactOperator (op μ hc) := by
  obtain ⟨w,b,_⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 μ)
  refine isCompactOperator_of_tendsto (F := fun F : Finset w => cut hc b F) (l := atTop) ?_
    (Eventually.of_forall fun F => cut_compact hc b F)
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [Metric.tendstoUniformly_iff.mp (parseval_uniform hc b) ((ε/2)^2) (by positivity)]
    with F hF
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0 ≤ ε/2)
    fun f => ?_) (by linarith)
  change ‖op μ hc f - cut hc b F f‖ ≤ _
  rw [cut_image]
  apply le_of_sq_le_sq _ (by positivity)
  let g := f - ∑ i ∈ F, ⟪b i,f⟫_ℝ • b i
  change ‖op μ hc g‖^2 ≤ _
  rw [op_norm]
  have b₀ (x : X) : ⟪rows μ hc x,g⟫_ℝ ^ 2 ≤ (ε/2 * ‖f‖)^2 := by
    refine (residual_row hc b F f x).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have := hF x
    rw [Real.dist_eq] at this
    exact (le_abs_self _).trans this.le
  have c₀ : Continuous (fun x => ⟪rows μ hc x,g⟫_ℝ ^ 2) :=
    ((rows μ hc).continuous.inner continuous_const).pow 2
  exact (integral_mono (ci c₀) (integrable_const _) b₀).trans (by simp)

end Parseval

theorem op_iter (n : ℕ) (f : Lp ℝ 2 μ) :
    op μ (iter_cont (μ := μ) hc (n+1)) f = op μ hc (op μ (iter_cont (μ := μ) hc n) f) := by
  refine vec_dense.induction_on (p := fun f => op μ (iter_cont (μ := μ) hc (n+1)) f =
    op μ hc (op μ (iter_cont (μ := μ) hc n) f)) f ?_ ?_
  · exact isClosed_eq (op μ _).continuous ((op μ hc).continuous.comp (op μ _).continuous)
  · intro u
    rw [op_vec,op_vec,op_vec]
    congr 1
    ext x
    change (∫ y, (∫ z, K x z * iter μ K n z y ∂μ) * u y ∂μ) =
      ∫ z, K x z * ∫ y, iter μ K n z y * u y ∂μ ∂μ
    have h : Continuous (fun p : X × X => K x p.2 * (iter μ K n p.2 p.1 * u p.1)) :=
      (hc.comp (continuous_const.prodMk continuous_snd)).mul
        (((iter_cont (μ := μ) hc n).comp (continuous_snd.prodMk continuous_fst)).mul
          (u.continuous.comp continuous_fst))
    simp_rw [← integral_mul_const, ← integral_const_mul]
    rw [← integral_integral_swap (f := fun y z => K x z * (iter μ K n z y * u y)) (ci h)]
    simp_rw [mul_assoc]

theorem op_power {ι : Type} {b : HilbertBasis ι ℝ (Lp ℝ 2 μ)} {l : ι → ℝ}
    (eig : ∀ i, op μ hc (b i) = l i • b i) (n : ℕ) (i : ι) :
    op μ (iter_cont (μ := μ) hc n) (b i) = l i ^ (n+1) • b i := by
  induction n with
  | zero => rw [zero_add,pow_one]; exact eig i
  | succ n ih => rw [op_iter hc,ih,map_smul,eig,smul_smul,pow_succ _ (n+1)]

theorem chain_hasSum {ι : Type} {b : HilbertBasis ι ℝ (Lp ℝ 2 μ)} {l : ι → ℝ}
    (eig : ∀ i, op μ hc (b i) = l i • b i) {t : ℕ} (ht : 0 < t) :
    HasSum (fun i => (l i ^ 2)^t) (hs μ (chain μ K t)) := by
  have h := hs_hasSum (iter_cont (μ := μ) hc (t-1)) b
  refine h.congr_fun fun i => ?_
  rw [op_power hc eig, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs, sq_abs,
    ← pow_mul, ← pow_mul]
  congr 1
  omega

variable [μ.IsOpenPosMeasure] [Nonempty X]

include hc in

theorem chain_spectrum (hp : ∀ x y, 0 < K x y) (sym : ∀ x y, K x y = K y x) :
    ∃ (c : ℝ) (r : ℕ → ℝ), (∀ i, r i ∈ Icc (0:ℝ) 1) ∧ ∀ t : ℕ, 0 < t →
      HasSum (fun i => r i ^ t) (exp (log (hs μ (chain μ K t)) - t*c) - 1) := by
  obtain ⟨ι,b,l,eig⟩ := exists_eigenbasis (op_compact (μ := μ) hc) (op_symm hc sym)
  have glue := gluing (μ := μ) hc hp sym
  obtain ⟨w,L,hL,lev⟩ := glue.levels
  have d := lev 1 (by decide)
  rw [pow_one] at d
  change Level μ K w L at d
  have upper (f : Lp ℝ 2 μ) : ‖op μ hc f‖^2 ≤ L^2 * ‖f‖^2 := by
    refine vec_dense.induction_on (p := fun f => ‖op μ hc f‖^2 ≤ L^2 * ‖f‖^2) f ?_ ?_
    · exact isClosed_le ((op μ hc).continuous.norm.pow 2)
        (continuous_const.mul (continuous_norm.pow 2))
    · intro u
      rw [op_vec, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, vec_inner, vec_inner]
      have h := d.upper u.continuous
      rwa [weight_act] at h
  have bound (i : ι) : l i ^ 2 ≤ L^2 := by
    have h := upper (b i)
    rwa [eig, norm_smul, b.orthonormal.1 i, mul_one, one_pow, mul_one, Real.norm_eq_abs,
      sq_abs] at h
  let W : C(X,ℝ) := ⟨w,d.state.cont⟩
  have eW : op μ hc (vec μ W) = L • vec μ W := by
    rw [op_vec, ← map_smul]
    exact congrArg (vec μ) (ContinuousMap.ext fun x => congrFun d.eig x)
  have nW : vec μ W ≠ 0 := by
    intro h
    have p := d.wp
    have q := vec_inner (μ := μ) W W
    rw [h,inner_zero_left] at q
    exact p.ne q
  obtain ⟨o,ho⟩ : ∃ o, l o = L := by
    by_contra! hn
    apply nW
    have z (i : ι) : ⟪b i,vec μ W⟫_ℝ = 0 := by
      have s := op_symm (μ := μ) hc sym (b i) (vec μ W)
      change ⟪op μ hc (b i),vec μ W⟫_ℝ = ⟪b i,op μ hc (vec μ W)⟫_ℝ at s
      rw [eig,eW,real_inner_smul_left,inner_smul_right] at s
      have e : (l i - L) * ⟪b i,vec μ W⟫_ℝ = 0 := by linarith only [s]
      exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (hn i))
    have h := b.hasSum_norm_inner_sq (vec μ W)
    simp only [z, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    exact norm_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp (h.unique hasSum_zero))
  let ρ (i : ι) := l i ^ 2 / L^2
  have hρ (i : ι) : ρ i ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold ρ; positivity,(div_le_one (by positivity)).mpr (bound i)⟩
  have total (t : ℕ) (ht : 0 < t) : HasSum (fun i => ρ i ^ t)
      (exp (log (hs μ (chain μ K t)) - t * log (L^2))) := by
    have e := (chain_hasSum hc eig ht).div_const ((L^2)^t)
    rw [exp_sub, exp_log ((pow_pos (pow_pos hL t) 2).trans_le (lev t ht).lower),
      Real.exp_natCast_mul, exp_log (by positivity)]
    refine e.congr_fun fun i => ?_
    unfold ρ
    rw [div_pow]
  have one : ρ o = 1 := by
    unfold ρ
    rw [ho]
    exact div_self (by positivity)
  classical
  let q (i : ι) := if i = o then 0 else ρ i
  have rest (t : ℕ) (ht : 0 < t) : HasSum (fun i => q i ^ t)
      (exp (log (hs μ (chain μ K t)) - t * log (L^2)) - 1) := by
    have h := (total t ht).sub (hasSum_ite_eq o (1:ℝ))
    refine h.congr_fun fun i => ?_
    by_cases e : i = o
    · subst e
      simp [q, one, ht.ne']
    · simp [q, e]
  have hq (i : ι) : q i ∈ Icc (0:ℝ) 1 := by
    unfold q
    split
    · exact ⟨le_rfl,zero_le_one⟩
    · exact hρ i
  let S : Set ι := Function.support q
  have hS : S.Countable := by
    have s := (rest 1 (by decide)).summable.countable_support
    simpa only [pow_one] using s
  have : Countable S := hS.to_subtype
  obtain ⟨e,he⟩ := exists_injective_nat S
  refine ⟨log (L^2),Function.extend e (fun s : S => q s) 0,fun n => ?_,fun t ht => ?_⟩
  · by_cases h : ∃ s, e s = n
    · obtain ⟨s,rfl⟩ := h
      rw [he.extend_apply]
      exact hq s
    · rw [Function.extend_apply' _ _ _ h]
      exact ⟨le_rfl,zero_le_one⟩
  · have h₁ : HasSum (fun s : S => q s ^ t)
        (exp (log (hs μ (chain μ K t)) - t * log (L^2)) - 1) := by
      refine (hasSum_subtype_iff_of_support_subset ?_).mpr (rest t ht)
      intro i hi
      exact fun z => hi (by change q i = 0 at z; change q i ^ t = 0; rw [z, zero_pow ht.ne'])
    refine (he.hasSum_iff ?_).mp (h₁.congr_fun fun s => ?_)
    · intro n hn
      rw [Function.extend_apply' _ _ _ (fun ⟨s,hs⟩ => hn ⟨s,hs⟩)]
      exact zero_pow ht.ne'
    · change Function.extend e (fun s : S => q s) 0 (e s) ^ t = _
      rw [he.extend_apply]

section Gauge
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
  (A : Action G)

theorem exists_tori : Nonempty (Gromov.Quantum.Thermal.Tori (table A ν)) := by
  have h (a b d : ℕ) := chain_spectrum (μ := links ν (Cube (2*a) (2*b) (2*d) × Fin 3))
    (kern_cont (ν := ν) A (shift₃ (2*a) (2*b) (2*d))) (kern_pos (ν := ν) A _)
    (kern_sym (ν := ν) A _)
  choose c r hr ht using h
  exact ⟨{
    c := c
    r := r
    ratios := fun a b d _ _ _ => hr a b d
    trace := fun a b d t _ _ _ h₃ => by
      rw [table_hs A a b d (by omega : 0 < t)]
      exact ht a b d t (by omega)
    axes := fun a b d t _ _ _ _ =>
      ⟨congrArg log (exchange_x A _ _ _ _),congrArg log (exchange_y A _ _ _ _),
        congrArg log (exchange_z A _ _ _ _)⟩ }⟩

end Gauge
end YMMassGap.Torus
