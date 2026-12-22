module
public import EllipticSurfaces.Action
public import Mathlib.Geometry.Manifold.Instances.Quotient
@[expose] public section
noncomputable section
namespace Wave3.Elliptic
open scoped ComplexConjugate Topology ContDiff Manifold RealInnerProductSpace
open Cyclotomic Set Filter MulAction

local notation "J" => 𝓘(ℝ, Plane)

def inclusion : diskOpen → Plane := Subtype.val

lemma point_smooth : ContDiff ℝ ∞ point := Complex.equivRealProdCLM.symm.contDiff
lemma coords_smooth : ContDiff ℝ ∞ coords := Complex.equivRealProdCLM.contDiff

def moebius (α β z : ℂ) : ℂ := (α * z + β) / (conj β * z + conj α)

lemma moebius_deriv {α β z : ℂ} (h : α * conj α - β * conj β = 1)
    (hz : conj β * z + conj α ≠ 0) :
    HasDerivAt (moebius α β) (1 / (conj β * z + conj α) ^ 2) z := by
  have d := (((hasDerivAt_id' z).const_mul α).add_const β).div
    (((hasDerivAt_id' z).const_mul (conj β)).add_const (conj α)) hz
  have e : (1 : ℂ) / (conj β * z + conj α) ^ 2 =
      (α * 1 * (conj β * z + conj α) - (α * z + β) * (conj β * 1)) / (conj β * z + conj α) ^ 2 := by
    congr 1
    linear_combination -h
  rw [e]
  exact d

def planar (A B : Cyclotomic) : Plane → Plane := coords ∘ moebius (head A) (tail B) ∘ point

lemma Represents.value {g : diskOpen ≃ₜ diskOpen} {A B : Cyclotomic} (h : Represents g A B)
    (u : diskOpen) : (g u).1 = planar A B u.1 := by
  have e := h.law u
  have : point (g u).1 = moebius (head A) (tail B) (point u.1) :=
    (eq_div_iff (denominator_ne h.entry u.2)).mpr e
  calc (g u).1 = coords (point (g u).1) := rfl
    _ = _ := by rw [this]; rfl

lemma planar_smooth {A B : Cyclotomic} (h : Entry A B) {x : Plane} (hx : ‖point x‖ < 1) :
    ContDiffAt ℝ ∞ (planar A B) x := by
  have hd := denominator_ne h hx
  have hm : ContDiffAt ℂ ∞ (moebius (head A) (tail B)) (point x) :=
    ContDiffAt.div (f := fun z => head A * z + tail B)
      (g := fun z => conj (tail B) * z + conj (head A))
      ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)
      ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const) hd
  exact coords_smooth.contDiffAt.comp x ((hm.restrict_scalars ℝ).comp x point_smooth.contDiffAt)

lemma planar_fderiv {A B : Cyclotomic} (h : Entry A B) {x : Plane} (hx : ‖point x‖ < 1)
    (v : Plane) : fderiv ℝ (planar A B) x v =
      coords (point v * (1 / (conj (tail B) * point x + conj (head A)) ^ 2)) := by
  have d := (moebius_deriv h.det (denominator_ne h hx)).hasFDerivAt.restrictScalars ℝ
  have h₁ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt (x := x)
  have h₂ := Complex.equivRealProdCLM.toContinuousLinearMap.hasFDerivAt
    (x := moebius (head A) (tail B) (point x))
  have hh : HasFDerivAt (planar A B) _ x := h₂.comp x (d.comp x h₁)
  rw [hh.fderiv]
  rfl

lemma conformal_point (x : Plane) : 2 * s x = 1 - ‖point x‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [s, point]
  ring

lemma inner_scale (v w : Plane) (c : ℂ) :
    (coords (point v * c)).1 * (coords (point w * c)).1 +
      (coords (point v * c)).2 * (coords (point w * c)).2 =
      ‖c‖ ^ 2 * (v.1 * w.1 + v.2 * w.2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [coords, point, Complex.mul_re, Complex.mul_im]
  ring

theorem planar_isometry {A B : Cyclotomic} (h : Entry A B) {x : Plane} (hx : ‖point x‖ < 1)
    (v w : Plane) : poincareMetric (planar A B x) (fderiv ℝ (planar A B) x v)
      (fderiv ℝ (planar A B) x w) = poincareMetric x v w := by
  have hd := denominator_ne h hx
  set μ := conj (tail B) * point x + conj (head A) with hμ
  have hm : 0 < ‖μ‖ := norm_pos_iff.mpr hd
  have hs : 2 * s (planar A B x) * ‖μ‖ ^ 2 = 2 * s x := by
    rw [conformal_point, conformal_point]
    have hp : point (planar A B x) = (head A * point x + tail B) / μ := rfl
    rw [hp, norm_div, div_pow, sub_mul, div_mul_cancel₀ _ (by positivity)]
    have := moebius_norm h (point x)
    rw [← hμ] at this
    linarith
  have hx0 : 0 < s x := by
    have := conformal_point x
    nlinarith [norm_nonneg (point x)]
  have hs' : s (planar A B x) = s x / ‖μ‖ ^ 2 := by
    rw [eq_div_iff (by positivity)]
    linarith
  unfold poincareMetric
  rw [planar_fderiv h hx, planar_fderiv h hx, inner_scale, ← hμ, hs', norm_div, norm_pow, norm_one]
  field_simp

lemma deck_smooth (g : Deck) : ContMDiff J J ∞ (fun u : diskOpen => g • u) := by
  intro u
  obtain ⟨A, B, h⟩ := represented g
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have e : (Subtype.val ∘ fun u : diskOpen => g • u) = fun u : diskOpen => planar A B u.1 :=
    funext h.value
  rw [e]
  exact (contMDiffAt_iff_contDiffAt.mpr (planar_smooth h.entry u.2)).comp u
    contMDiff_subtypeVal.contMDiffAt

instance deckContinuous : ContinuousConstSMul Deck diskOpen := ⟨fun g => g.val.continuous⟩

instance deckSmooth : ContMDiffConstSMul J ∞ Deck diskOpen := ⟨deck_smooth⟩

instance diskCompact : LocallyCompactSpace diskOpen := diskOpen.isOpen.locallyCompactSpace

abbrev Closed : Type := orbitRel.Quotient Deck diskOpen

def cover : diskOpen → Closed := Quotient.mk (orbitRel Deck diskOpen)

lemma cover_local : IsLocalHomeomorph cover :=
  isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul

lemma cover_transitions : ContMDiffTransitions J ∞ cover :=
  contMDiffTransitions_quotientMk

lemma cover_chart (y : Closed) : chartAt Plane y =
    (cover_local.localInverseAt (Quotient.out y)) ≫ₕ chartAt Plane (Quotient.out y) := rfl

lemma cover_eq {u v : diskOpen} : cover u = cover v ↔ ∃ g : Deck, g • v = u :=
  Quotient.eq (r := orbitRel Deck diskOpen)

lemma relift_smooth (a : diskOpen) {u : diskOpen}
    (hu : cover u ∈ (cover_local.localInverseAt a).source) :
    ContMDiffAt J J ∞ (cover_local.localInverseAt a ∘ cover) u := by
  have h := cover_local.contMDiffOn_localInverseAt_symm_trans cover_transitions u a
  have hs : u ∈ ((cover_local.localInverseAt u).symm ≫ₕ cover_local.localInverseAt a).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨cover_local.self_mem_localInverseAt_target, ?_⟩
    change (cover_local.localInverseAt u).symm u ∈ (cover_local.localInverseAt a).source
    rw [cover_local.localInverseAt_symm]
    exact hu
  have hh := h.contMDiffAt (((cover_local.localInverseAt u).symm ≫ₕ
    cover_local.localInverseAt a).open_source.mem_nhds hs)
  have e : ((cover_local.localInverseAt u).symm ≫ₕ cover_local.localInverseAt a : diskOpen → diskOpen)
      = cover_local.localInverseAt a ∘ cover := by
    funext v
    change cover_local.localInverseAt a ((cover_local.localInverseAt u).symm v) = _
    rw [cover_local.localInverseAt_symm]
    rfl
  rwa [e] at hh

lemma out_mem (y : Closed) : y ∈ (cover_local.localInverseAt (Quotient.out y)).source := by
  have h := cover_local.apply_self_mem_localInverseAt_source (x := Quotient.out y)
  rwa [show cover (Quotient.out y) = y from Quotient.out_eq y] at h

theorem cover_smooth : ContMDiff J J ∞ cover := by
  intro u
  rw [contMDiffAt_iff_target]
  refine ⟨cover_local.continuous.continuousAt, ?_⟩
  let a : diskOpen := Quotient.out (cover u)
  have h := relift_smooth a (u := u) (out_mem (cover u))
  have hv : (cover_local.localInverseAt a ∘ cover) u = a := by
    have := cover_local.localInverseAt_apply_self (x := a)
    rwa [show cover a = cover u from Quotient.out_eq (cover u)] at this
  have hc : ContMDiffAt J 𝓘(ℝ, Plane) ∞ (extChartAt J a) ((cover_local.localInverseAt a ∘ cover) u) := by
    rw [hv]
    exact contMDiffAt_extChartAt
  exact hc.comp u h

theorem lift_smooth (a : diskOpen) {y : Closed} (hy : y ∈ (cover_local.localInverseAt a).source) :
    ContMDiffAt J J ∞ (cover_local.localInverseAt a) y := by
  rw [contMDiffAt_iff_source]
  let b : diskOpen := Quotient.out y
  have hb : cover b = y := Quotient.out_eq y
  have hx : extChartAt J y y = extChartAt J b b := by
    change chartAt Plane b (cover_local.localInverseAt b y) = chartAt Plane b b
    rw [← hb, cover_local.localInverseAt_apply_self]
  have he : (extChartAt J y).symm = cover ∘ (extChartAt J b).symm := by
    funext z
    change (cover_local.localInverseAt b).symm ((chartAt Plane b).symm z) = _
    rw [cover_local.localInverseAt_symm]
    rfl
  rw [hx, he, ← Function.comp_assoc]
  have h1 := relift_smooth a (u := b) (by rw [hb]; exact hy)
  have h2 : ContMDiffWithinAt 𝓘(ℝ, Plane) J ∞ (extChartAt J b).symm (range J) (extChartAt J b b) :=
    (contMDiffOn_extChartAt_symm b _ (mem_extChartAt_target b)).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin b)
  refine ContMDiffAt.comp_contMDiffWithinAt _ ?_ h2
  rw [extChartAt_to_inv]
  exact h1

section Model
variable {N N' N'' : Type} [TopologicalSpace N] [ChartedSpace Plane N] [TopologicalSpace N']
  [ChartedSpace Plane N'] [TopologicalSpace N''] [ChartedSpace Plane N'']

def model (F : N → N') (x : N) : Plane →L[ℝ] Plane :=
  (tangentSpaceCastModel J (F x)).toContinuousLinearMap.comp
    ((mfderiv J J F x).comp (tangentSpaceCastModel J x).symm.toContinuousLinearMap)

lemma model_comp {G : N' → N''} {F : N → N'} {x : N} (hG : MDifferentiableAt J J G (F x))
    (hF : MDifferentiableAt J J F x) (v : Plane) :
    model (G ∘ F) x v = model G (F x) (model F x v) := by
  simp only [model, mfderiv_comp x hG hF, ContinuousLinearMap.comp_apply]
  rfl

lemma model_congr {F G : N → N'} {x : N} (h : F =ᶠ[𝓝 x] G) : model F x = model G x := by
  have e := h.mfderiv_eq (I := J) (I' := J)
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun L : Plane →L[ℝ] Plane => L v) e

lemma model_flat (F : Plane → Plane) (x : Plane) : model F x = fderiv ℝ F x := by
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun L : Plane →L[ℝ] Plane => L v) (mfderiv_eq_fderiv (f := F) (x := x))

end Model

lemma inclusion_smooth : ContMDiff J J ∞ inclusion := contMDiff_subtypeVal

lemma model_inclusion (u : diskOpen) : model inclusion u = ContinuousLinearMap.id ℝ Plane := by
  have hm := ((inclusion_smooth u).mdifferentiableAt (by simp)).hasMFDerivAt.2
  have hrange : Set.range J = Set.univ := Set.range_id
  rw [hrange, hasFDerivWithinAt_univ] at hm
  have he : writtenInExtChartAt J J u inclusion =ᶠ[𝓝 u.1] id := by
    filter_upwards [TopologicalSpace.Opens.chartAt_subtypeVal_symm_eventuallyEq (H := Plane)
      diskOpen (x := u)] with x hx
    exact hx.symm
  have h2 : HasFDerivAt (id : Plane → Plane) (model inclusion u) u.1 := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_ he.symm
    convert hm using 1
    all_goals rfl
  exact h2.unique (hasFDerivAt_id u.1)

lemma cover_mdiff (u : diskOpen) : MDifferentiableAt J J cover u :=
  (cover_smooth u).mdifferentiableAt (by simp)

lemma lift_mdiff (a : diskOpen) {y : Closed} (hy : y ∈ (cover_local.localInverseAt a).source) :
    MDifferentiableAt J J (cover_local.localInverseAt a) y :=
  (lift_smooth a hy).mdifferentiableAt (by simp)

def lift (p : Closed) : Closed → diskOpen := cover_local.localInverseAt (Quotient.out p)

def metricModel (p : Closed) (v w : Plane) : ℝ :=
  poincareMetric (lift p p).1 (model (lift p) p v) (model (lift p) p w)

def surfaceMetric : Metric2 Closed :=
  fun p v w => metricModel p (tangentSpaceCastModel J p v) (tangentSpaceCastModel J p w)

theorem metric_cover (u : diskOpen) (v w : Plane) :
    metricModel (cover u) (model cover u v) (model cover u w) = poincareMetric u.1 v w := by
  let a : diskOpen := Quotient.out (cover u)
  let σ : Closed → diskOpen := cover_local.localInverseAt a
  have hs : cover u ∈ (cover_local.localInverseAt a).source := out_mem _
  have hcs : cover (σ (cover u)) = cover u := cover_local.apply_localInverseAt_of_mem hs
  obtain ⟨g, hg⟩ := cover_eq.mp hcs
  obtain ⟨A, B, hr⟩ := represented g
  have he : inclusion ∘ (σ ∘ cover) =ᶠ[𝓝 u] planar A B ∘ inclusion := by
    have h1 : ∀ᶠ z in 𝓝 u, cover z ∈ (cover_local.localInverseAt a).source :=
      cover_local.continuous.continuousAt.eventually_mem
        ((cover_local.localInverseAt a).open_source.mem_nhds hs)
    have h2 : ∀ᶠ z in 𝓝 u, g • z ∈ (cover_local.localInverseAt a).target := by
      refine (continuous_const_smul g).continuousAt.eventually_mem
        ((cover_local.localInverseAt a).open_target.mem_nhds ?_)
      rw [hg]
      exact (cover_local.localInverseAt a).map_source hs
    filter_upwards [h1, h2] with z hz hz'
    have : σ (cover z) = g • z := by
      refine cover_local.injOn_localInverseAt_target
        ((cover_local.localInverseAt a).map_source hz) hz' ?_
      rw [show cover (σ (cover z)) = cover z from cover_local.apply_localInverseAt_of_mem hz]
      exact (cover_eq.mpr ⟨g, rfl⟩).symm
    change (σ (cover z)).1 = planar A B z.1
    rw [this]
    exact hr.value z
  have hd (b : Plane) : model σ (cover u) (model cover u b) = fderiv ℝ (planar A B) u.1 b := by
    have hσ : MDifferentiableAt J J σ (cover u) := lift_mdiff _ hs
    rw [← model_comp hσ (cover_mdiff u)]
    have h1 : model (inclusion ∘ (σ ∘ cover)) u b = model (σ ∘ cover) u b := by
      rw [model_comp ((inclusion_smooth _).mdifferentiableAt (by simp)) (hσ.comp u (cover_mdiff u)),
        model_inclusion]
      rfl
    rw [← h1, model_congr he, model_comp (F := inclusion) (G := planar A B)
      ((contMDiffAt_iff_contDiffAt.mpr (planar_smooth hr.entry u.2)).mdifferentiableAt (by simp))
      ((inclusion_smooth u).mdifferentiableAt (by simp)), model_inclusion, model_flat]
    rfl
  have hp : (σ (cover u)).1 = planar A B u.1 := he.self_of_nhds
  unfold metricModel
  change poincareMetric (σ (cover u)).1 (model σ (cover u) _) (model σ (cover u) _) = _
  rw [hd, hd, hp]
  exact planar_isometry hr.entry u.2 v w

structure Riemannian {S : Type} [TopologicalSpace S] [ChartedSpace Plane S] (g : Metric2 S) :
    Prop where
  bilinear : ∀ p, ∃ L : TangentSpace J p →ₗ[ℝ] TangentSpace J p →ₗ[ℝ] ℝ, ∀ v w, g p v w = L v w
  symm : ∀ p v w, g p v w = g p w v
  pos : ∀ p v, v ≠ 0 → 0 < g p v v
  smooth : ∀ (φ : Plane → S) (x : Plane), ContMDiffAt J J ∞ φ x → ∀ v w : Plane,
    ContDiffAt ℝ ∞ (fun y => g (φ y) (mfderiv J J φ y ((tangentSpaceCastModel J y).symm v))
      (mfderiv J J φ y ((tangentSpaceCastModel J y).symm w))) x

lemma conformal_pos (u : diskOpen) : 0 < s u.1 := by
  have h := conformal_point u.1
  have hu : ‖point u.1‖ < 1 := u.2
  nlinarith [norm_nonneg (point u.1)]

lemma model_lift_injective (p : Closed) (v : Plane) (h : model (lift p) p v = 0) : v = 0 := by
  have hs := out_mem p
  have he : cover ∘ lift p =ᶠ[𝓝 p] id := by
    filter_upwards [(cover_local.localInverseAt (Quotient.out p)).open_source.mem_nhds hs]
      with y hy
    exact cover_local.apply_localInverseAt_of_mem hy
  have h1 : model (cover ∘ lift p) p v = v := by
    rw [model_congr he]
    simp only [model, mfderiv_id]
    rfl
  have hσ : MDifferentiableAt J J (lift p) p := lift_mdiff _ hs
  rw [model_comp (cover_mdiff _) hσ, h, map_zero] at h1
  exact h1.symm

lemma poincare_smooth {F : Plane → Plane} {x : Plane} (hF : ContDiffAt ℝ ∞ F x)
    (hs : s (F x) ≠ 0) (v w : Plane) :
    ContDiffAt ℝ ∞ (fun y => poincareMetric (F y) (fderiv ℝ F y v) (fderiv ℝ F y w)) x := by
  have hd (a : Plane) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ F y a) x :=
    (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hsm : ContDiffAt ℝ ∞ (fun y => s (F y)) x := by
    unfold s
    exact ((contDiffAt_const.sub (hF.fst.pow 2)).sub (hF.snd.pow 2)).div_const 2
  unfold poincareMetric
  exact (((hd v).fst.mul (hd w).fst).add ((hd v).snd.mul (hd w).snd)).div (hsm.pow 2)
    (pow_ne_zero 2 hs)

theorem surface_riemannian : Riemannian surfaceMetric where
  bilinear p := by
    let M : Plane →L[ℝ] Plane := model (lift p) p
    let c : ℝ := (s (lift p p).1 ^ 2)⁻¹
    let L : Plane →ₗ[ℝ] Plane →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
      (fun v w => ((M v).1 * (M w).1 + (M v).2 * (M w).2) * c)
      (fun a b d => by simp only [map_add, Prod.fst_add, Prod.snd_add]; ring)
      (fun r a b => by simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
      (fun a b d => by simp only [map_add, Prod.fst_add, Prod.snd_add]; ring)
      (fun r a b => by simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    let e : TangentSpace J p →ₗ[ℝ] Plane := (tangentSpaceCastModel J p).toLinearEquiv.toLinearMap
    refine ⟨(L.comp e).compl₂ e, fun v w => ?_⟩
    exact div_eq_mul_inv _ _
  symm p v w := by
    change metricModel p _ _ = metricModel p _ _
    unfold metricModel poincareMetric
    rw [mul_comm (model (lift p) p _).1, mul_comm (model (lift p) p _).2]
  pos p v hv := by
    let a : Plane := model (lift p) p (tangentSpaceCastModel J p v)
    have ha : a ≠ 0 := by
      intro h0
      apply hv
      apply (tangentSpaceCastModel J p).injective
      rw [map_zero]
      exact model_lift_injective p _ h0
    change 0 < (a.1 * a.1 + a.2 * a.2) / s (lift p p).1 ^ 2
    have hp := conformal_pos (lift p p)
    refine div_pos ?_ (by positivity)
    rcases eq_or_ne a.1 0 with h1 | h1
    · have h2 : a.2 ≠ 0 := fun h2 => ha (Prod.ext h1 h2)
      have := mul_self_pos.mpr h2
      nlinarith [mul_self_nonneg a.1]
    · have := mul_self_pos.mpr h1
      nlinarith [mul_self_nonneg a.2]
  smooth φ x hφ v w := by
    let a : diskOpen := Quotient.out (φ x)
    let σ : Closed → diskOpen := cover_local.localInverseAt a
    have hx : φ x ∈ (cover_local.localInverseAt a).source := out_mem _
    let F : Plane → Plane := inclusion ∘ (σ ∘ φ)
    have hF : ContDiffAt ℝ ∞ F x := contMDiffAt_iff_contDiffAt.mp
      ((inclusion_smooth _).comp x ((lift_smooth a hx).comp x hφ))
    refine (poincare_smooth hF (conformal_pos (σ (φ x))).ne' v w).congr_of_eventuallyEq ?_
    have hn : ∀ᶠ y in 𝓝 x, φ y ∈ (cover_local.localInverseAt a).source :=
      hφ.continuousAt.eventually_mem ((cover_local.localInverseAt a).open_source.mem_nhds hx)
    have hd : ∀ᶠ y in 𝓝 x, ContMDiffAt J J 1 φ y :=
      (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hφ.of_le (by simp))
    filter_upwards [hn, hd, eventually_eventually_nhds.mpr hn] with y hy hdy hyy
    have hφy : MDifferentiableAt J J φ y := hdy.mdifferentiableAt (by simp)
    have hσ : MDifferentiableAt J J σ (φ y) := lift_mdiff a hy
    have hc : cover ∘ (σ ∘ φ) =ᶠ[𝓝 y] φ := by
      filter_upwards [hyy] with z hz
      exact cover_local.apply_localInverseAt_of_mem hz
    have hcy : cover ((σ ∘ φ) y) = φ y := hc.self_of_nhds
    have h1 (b : Plane) : model φ y b = model cover ((σ ∘ φ) y) (model (σ ∘ φ) y b) := by
      rw [← model_congr hc]
      exact model_comp (cover_mdiff _) (hσ.comp y hφy) b
    have h2 (b : Plane) : model (σ ∘ φ) y b = fderiv ℝ F y b := by
      rw [← model_flat]
      change _ = model (inclusion ∘ (σ ∘ φ)) y b
      rw [model_comp ((inclusion_smooth _).mdifferentiableAt (by simp)) (hσ.comp y hφy),
        model_inclusion]
      rfl
    change metricModel (φ y) (model φ y v) (model φ y w) = _
    rw [h1, h1, ← hcy, metric_cover, h2, h2]
    rfl

lemma cover_generator (i : Fin 4) (w : Disk) :
    cover (toDiskOpen (bolzaGen i w)) = cover (toDiskOpen w) := by
  refine cover_eq.mpr ⟨⟨turn i, Subgroup.subset_closure ⟨i, rfl⟩⟩, ?_⟩
  change toDiskOpen (bolzaGen i (ofDiskOpen (toDiskOpen w))) = _
  rw [ofDiskOpen_toDiskOpen]

def collapse : BolzaSurface → Closed :=
  BolzaSurface.desc (fun w => cover (toDiskOpen w)) cover_generator

lemma collapse_continuous : Continuous collapse :=
  (BolzaSurface.continuous_desc_iff _).mpr
    (cover_local.continuous.comp toDiskOpen_continuous)

lemma collapse_surjective : Function.Surjective collapse := by
  intro y
  refine ⟨bolzaProj (ofDiskOpen (Quotient.out y)), ?_⟩
  change cover (toDiskOpen (ofDiskOpen (Quotient.out y))) = y
  rw [toDiskOpen_ofDiskOpen]
  exact Quotient.out_eq y

instance closedCompact : CompactSpace Closed := by
  rw [← isCompact_univ_iff, ← collapse_surjective.range_eq]
  exact isCompact_range collapse_continuous

instance closedConnected : ConnectedSpace Closed :=
  collapse_surjective.connectedSpace collapse_continuous

def quotientSurface : BolzaQuotientManifold Closed where
  g := surfaceMetric
  proj := cover
  proj_smooth := cover_smooth
  proj_invariant := cover_generator
  proj_isometry u v w := metric_cover u v w

theorem closed_no_elliptic : IsEmpty (SmoothEllipticImmersion surfaceMetric) :=
  no_smooth_elliptic_bolza_manifold quotientSurface

lemma cover_covering : IsCoveringMap cover :=
  (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Deck)
    (E := diskOpen)).isCoveringMap

lemma cover_surjective : Function.Surjective cover := Quotient.mk_surjective

theorem elliptic_question_negative :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace Plane S),
      T2Space S ∧ CompactSpace S ∧ ConnectedSpace S ∧ IsManifold J ∞ S ∧
        ∃ g : Metric2 S, Riemannian g ∧
          (∃ π : diskOpen → S, IsCoveringMap π ∧ Function.Surjective π ∧ ContMDiff J J ∞ π ∧
            ∀ (u : diskOpen) (v w : Plane),
              g (π u) (dDisk π u v) (dDisk π u w) = poincareMetric u.1 v w) ∧
          IsEmpty (SmoothEllipticImmersion g) :=
  ⟨Closed, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, surfaceMetric, surface_riemannian,
    ⟨cover, cover_covering, cover_surjective, cover_smooth, metric_cover⟩, closed_no_elliptic⟩

end Wave3.Elliptic
