module

public import Gromov.Physics.Core.Green

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology
open Filter Topology Set MeasureTheory
open Gromov.Physics.YangMills Gromov.Physics.ScalarCurvature Gromov.Physics.Einstein

namespace Gromov.Physics

variable {n : ℕ}

private lemma pderiv_zero_local {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin n) (x : Vec n) : pderiv i (0 : Vec n → F) x = 0 :=
  pderiv_const i (0 : F) x

lemma contDiff_mul_of_tsupport_subset {U : Set (Vec n)} (_hU : IsOpen U)
    {f g : Vec n → ℝ} (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ U) : ContDiff ℝ ∞ (fun x => f x * g x) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ U
  · exact (hf x hx).mul hg.contDiffAt
  · have hnot : x ∉ tsupport g := fun hm => hx (hsupp hm)
    have hzero : (fun y => f y * g y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    exact contDiffAt_const.congr_of_eventuallyEq hzero

lemma tsupport_pderiv_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin n) (g : Vec n → F) : tsupport (pderiv i g) ⊆ tsupport g := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport g)
  by_contra hnot
  have hnear : g =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hx ((pderiv_congr i hnear).trans (pderiv_zero_local i x))

theorem integral_mul_pderiv_eq_neg_on {U : Set (Vec n)} (hU : IsOpen U)
    {f g : Vec n → ℝ} (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (hg : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g) (hsupp : tsupport g ⊆ U) (i : Fin n) :
    ∫ x : Vec n, f x * pderiv i g x = -∫ x : Vec n, pderiv i f x * g x := by
  have hfg_cd : ContDiff ℝ ∞ (fun x => f x * g x) :=
    contDiff_mul_of_tsupport_subset hU hf hg hsupp
  have hfg_cs : HasCompactSupport (fun x => f x * g x) :=
    hcs.mul_left
  have hpf_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (pderiv i f) x := fun x hx =>
    pderiv_contDiffAt i (hf x hx)
  have h1_cd : ContDiff ℝ ∞ (fun x => pderiv i f x * g x) :=
    contDiff_mul_of_tsupport_subset hU hpf_cd hg hsupp
  have h2_cd : ContDiff ℝ ∞ (fun x => f x * pderiv i g x) :=
    contDiff_mul_of_tsupport_subset hU hf (pderiv_contDiff i hg) ((tsupport_pderiv_subset i g).trans hsupp)
  have hint1 : Integrable (fun x => pderiv i f x * g x) volume :=
    h1_cd.continuous.integrable_of_hasCompactSupport hcs.mul_left
  have hint2 : Integrable (fun x => f x * pderiv i g x) volume :=
    h2_cd.continuous.integrable_of_hasCompactSupport (hasCompactSupport_pderiv i hcs).mul_left
  have hprod : pderiv i (fun x => f x * g x) = fun x => pderiv i f x * g x + f x * pderiv i g x := by
    funext x
    by_cases hx : x ∈ U
    · exact pderiv_mul i ((hf x hx).differentiableAt (by simp)) (hg.contDiffAt.differentiableAt (by simp))
    · have hnot : x ∉ tsupport g := fun hm => hx (hsupp hm)
      have hnear_g : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hnear_fg : (fun y => f y * g y) =ᶠ[𝓝 x] 0 :=
        hnear_g.mono fun y hy => by simp [hy]
      rw [pderiv_congr i hnear_fg, pderiv_zero_local, pderiv_congr i hnear_g, pderiv_zero_local,
        hnear_g.self_of_nhds]
      simp
  have h0 : ∫ x : Vec n, pderiv i (fun y => f y * g y) x = 0 :=
    integral_pderiv_eq_zero i hfg_cd hfg_cs
  rw [hprod, integral_add hint1 hint2] at h0
  linarith

theorem integral_divCovec_vol_eq_zero_on {U : Set (Vec n)} (hU : IsOpen U)
    {g : Vec n → SMat n} (hg : ∀ x ∈ U, IsMetricAt g x)
    {v : Vec n → Vec n} (hv : ContDiff ℝ ∞ v) (hcs : HasCompactSupport v) (hsupp : tsupport v ⊆ U) :
    ∫ x : Vec n, divCovec g v x * volDensity g x = 0 := by
  let W : Fin n → Vec n → ℝ := fun i x =>
    volDensity g x * ∑ j, invMetric g x i j * v x j
  have hW_cd : ∀ i, ContDiff ℝ ∞ (W i) := fun i => by
    have hsum : W i = fun x => ∑ j, (invMetric g x i j * volDensity g x) * v x j := by
      funext x; simp only [W, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    refine ContDiff.sum fun j _ => ?_
    have hf : ∀ x ∈ U, ContDiffAt ℝ ∞ (fun y => invMetric g y i j * volDensity g y) x := fun x hx =>
      (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt (hg x hx)) i) j).mul
        (volDensity_contDiffAt (hg x hx))
    have hvj : ContDiff ℝ ∞ (fun y => v y j) := contDiff_pi.mp hv j
    have hsuppj : tsupport (fun y => v y j) ⊆ U :=
      (closure_mono (s := Function.support (fun y => v y j)) (t := Function.support v)
        fun y hy h0 => hy (congrFun h0 j)).trans hsupp
    exact contDiff_mul_of_tsupport_subset hU hf hvj hsuppj
  have hW_cs : ∀ i, HasCompactSupport (W i) := fun i =>
    HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
      by_contra hnot
      have hv0 : v x = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hx (by simp [W, hv0])
  have hpt : (fun x => divCovec g v x * volDensity g x) = fun x => ∑ i : Fin n, pderiv i (W i) x := by
    funext x
    by_cases hx : x ∈ U
    · exact divCovec_mul_vol (hg x hx) (hv.contDiffAt.differentiableAt (by simp))
    · have hnot : x ∉ tsupport v := fun hm => hx (hsupp hm)
      have hnear : v =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hW0 : ∀ i, pderiv i (W i) x = 0 := fun i => by
        have hWi : W i =ᶠ[𝓝 x] 0 := hnear.mono fun y hy => by simp [W, hy]
        rw [pderiv_congr i hWi, pderiv_zero_local]
      have hdiv0 : divCovec g v x = 0 := by
        unfold divCovec covDerivVec
        have hterm : ∀ i j, pderiv i (fun y => v y j) x - ∑ l, christoffel g x l i j * v x l = 0 := by
          intro i j
          have hj : (fun y => v y j) =ᶠ[𝓝 x] 0 := hnear.mono fun y hy => by simp [hy]
          rw [pderiv_congr i hj, pderiv_zero_local, hnear.self_of_nhds]; simp
        simp [hterm]
      simp [hdiv0, hW0]
  rw [hpt, integral_sum_finset Finset.univ fun i _ =>
    (pderiv_contDiff i (hW_cd i)).continuous.integrable_of_hasCompactSupport (hasCompactSupport_pderiv i (hW_cs i))]
  exact Finset.sum_eq_zero fun i _ => integral_pderiv_eq_zero i (hW_cd i) (hW_cs i)

theorem ym_formal_adjoint_on {d : ℕ} (L : MetricLieAlg d) {U : Set (Vec n)} (hU : IsOpen U)
    {A e : YMField n d} {φ : YMGauge n d}
    (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) (he : ∀ x ∈ U, ContDiffAt ℝ ∞ e x)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (hsupp : tsupport φ ⊆ U) :
    ∫ x : Vec n, euclInner (ymGauss L A e x) (φ x) =
      ∫ x : Vec n, ∑ i : Fin n, euclInner (e x i) (ymCovDeriv L A φ x i) := by
  have hG_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (ymGauss L A e) x := fun x hx => by
    unfold ymGauss
    exact (ContDiffAt.sum fun i _ =>
      (pderiv_contDiffAt i (contDiffAt_pi.mp (he x hx) i)).add
        (L.bracket_contDiffAt (contDiffAt_pi.mp (hA x hx) i) (contDiffAt_pi.mp (he x hx) i))).neg
  have hD_cd : ∀ i, ∀ x ∈ U, ContDiffAt ℝ ∞ (fun y => ymCovDeriv L A φ y i) x := fun i x hx =>
    (pderiv_contDiffAt i hφ.contDiffAt).add
      (L.bracket_contDiffAt (contDiffAt_pi.mp (hA x hx) i) hφ.contDiffAt)
  have hsupp_a : ∀ a, tsupport (fun y => φ y a) ⊆ U := fun a =>
    (closure_mono (s := Function.support (fun y => φ y a)) (t := Function.support φ)
      fun y hy h0 => hy (congrFun h0 a)).trans hsupp
  have hint1 : Integrable (fun x => euclInner (ymGauss L A e x) (φ x)) volume := by
    have hcd : ContDiff ℝ ∞ (fun x => euclInner (ymGauss L A e x) (φ x)) :=
      ContDiff.sum fun a _ =>
        contDiff_mul_of_tsupport_subset hU (fun x hx => contDiffAt_pi.mp (hG_cd x hx) a)
          (contDiff_pi.mp hφ a) (hsupp_a a)
    exact hcd.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
        by_contra hnot; exact hx (by simp [euclInner, image_eq_zero_of_notMem_tsupport hnot]))
  have hint2 : Integrable (fun x => ∑ i : Fin n, euclInner (e x i) (ymCovDeriv L A φ x i)) volume := by
    have hcd : ContDiff ℝ ∞ (fun x => ∑ i : Fin n, euclInner (e x i) (ymCovDeriv L A φ x i)) := by
      refine contDiff_iff_contDiffAt.mpr fun x => ?_
      by_cases hx : x ∈ U
      · exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun a _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp (he x hx) i) a).mul
            (contDiffAt_pi.mp (hD_cd i x hx) a)
      · have hnot : x ∉ tsupport φ := fun hm => hx (hsupp hm)
        have hnear : φ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hzero : (fun y => ∑ i : Fin n, euclInner (e y i) (ymCovDeriv L A φ y i)) =ᶠ[𝓝 x] 0 := by
          filter_upwards [eventually_eventually_nhds.mpr hnear] with y hy
          have hDi : ∀ i, ymCovDeriv L A φ y i = 0 := fun i => by
            unfold ymCovDeriv
            rw [pderiv_congr i hy, pderiv_zero_local, hy.self_of_nhds]
            simp [L.bracket_zero_right]
          simp [euclInner, hDi]
        exact contDiffAt_const.congr_of_eventuallyEq hzero
    exact hcd.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
        by_contra hnot
        have hnear : φ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hDi : ∀ i, ymCovDeriv L A φ x i = 0 := fun i => by
          unfold ymCovDeriv
          rw [pderiv_congr i hnear, pderiv_zero_local, hnear.self_of_nhds]
          simp [L.bracket_zero_right]
        exact hx (by simp [euclInner, hDi]))
  have hflux_cd : ∀ i, ContDiff ℝ ∞ (fun y => euclInner (e y i) (φ y)) := fun i =>
    ContDiff.sum fun a _ =>
      contDiff_mul_of_tsupport_subset hU
        (fun x hx => contDiffAt_pi.mp (contDiffAt_pi.mp (he x hx) i) a)
        (contDiff_pi.mp hφ a) (hsupp_a a)
  have hflux_cs : ∀ i, HasCompactSupport (fun y => euclInner (e y i) (φ y)) := fun i =>
    HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
      by_contra hnot; exact hx (by simp [euclInner, image_eq_zero_of_notMem_tsupport hnot])
  have hdiff : ∫ x : Vec n, (euclInner (ymGauss L A e x) (φ x) -
      ∑ i : Fin n, euclInner (e x i) (ymCovDeriv L A φ x i)) = 0 := by
    have hpt : (fun x => euclInner (ymGauss L A e x) (φ x) -
        ∑ i : Fin n, euclInner (e x i) (ymCovDeriv L A φ x i)) =
        fun x => -∑ i : Fin n, pderiv i (fun y => euclInner (e y i) (φ y)) x := by
      funext x
      by_cases hx : x ∈ U
      · exact ym_green L ((he x hx).differentiableAt (by simp)) (hφ.contDiffAt.differentiableAt (by simp))
      · have hnot : x ∉ tsupport φ := fun hm => hx (hsupp hm)
        have hnear : φ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hDi : ∀ i, ymCovDeriv L A φ x i = 0 := fun i => by
          unfold ymCovDeriv
          rw [pderiv_congr i hnear, pderiv_zero_local, hnear.self_of_nhds]
          simp [L.bracket_zero_right]
        have hfi : ∀ i, pderiv i (fun y => euclInner (e y i) (φ y)) x = 0 := fun i => by
          have h0 : (fun y => euclInner (e y i) (φ y)) =ᶠ[𝓝 x] 0 :=
            hnear.mono fun y hy => by simp [euclInner, hy]
          rw [pderiv_congr i h0, pderiv_zero_local]
        simp_rw [hfi]
        simp [euclInner, hnear.self_of_nhds, hDi]
    rw [hpt, integral_neg, integral_sum_finset Finset.univ fun i _ =>
      (pderiv_contDiff i (hflux_cd i)).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_pderiv i (hflux_cs i))]
    simp [fun i => integral_pderiv_eq_zero i (hflux_cd i) (hflux_cs i)]
  rw [integral_sub hint1 hint2] at hdiff
  linarith

theorem scalar_formal_adjoint_on {U : Set (Vec n)} (hU : IsOpen U)
    {g h : Vec n → SMat n} {f : Vec n → ℝ}
    (hg : ∀ x ∈ U, IsMetricAt g x) (hh : ∀ x ∈ U, ContDiffAt ℝ ∞ h x)
    (hsym : ∀ x ∈ U, IsSymm (h x))
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) (hsupp : tsupport f ⊆ U) :
    ∫ x : Vec n, linScalar g h x * f x * volDensity g x =
      ∫ x : Vec n, innerMat g (h x) (adjScalar g f x) x * volDensity g x := by
  have hnear_f : ∀ x ∉ tsupport f,
      f x = 0 ∧ (∀ k, pderiv k f x = 0) ∧ ScalarCurvature.adjScalar g f x = 0 := by
    intro x hnot
    have hnear : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hdf : ∀ k, pderiv k f =ᶠ[𝓝 x] 0 := fun k => by
      filter_upwards [eventually_eventually_nhds.mpr hnear] with y hy
      rw [pderiv_congr k hy, pderiv_zero_local]; rfl
    refine ⟨hnear.self_of_nhds, fun k => (hdf k).self_of_nhds, ?_⟩
    funext i j
    have hhess0 : ∀ a b, hessian g f x a b = 0 := fun a b => by
      unfold hessian covDerivVec
      rw [pderiv_congr a (hdf b), pderiv_zero_local]
      simp [fun l => (hdf l).self_of_nhds]
    unfold ScalarCurvature.adjScalar laplacian
    simp [hhess0, hnear.self_of_nhds]
  have hnabh_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (covDerivMat g h) x := fun x hx =>
    contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      covDerivMat_contDiffAt (hg x hx) (hh x hx) a i j
  have hnab2h_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (covDeriv3 g (covDerivMat g h)) x := fun x hx =>
    contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => contDiffAt_pi.mpr fun i =>
      contDiffAt_pi.mpr fun j => by
        unfold covDeriv3
        refine (pderiv_contDiffAt a (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabh_cd x hx) b) i) j)).sub ?_
        exact ContDiffAt.sum fun m _ =>
          (((christoffel_contDiffAt (hg x hx) m a b).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabh_cd x hx) m) i) j)).add
            ((christoffel_contDiffAt (hg x hx) m a i).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabh_cd x hx) b) m) j))).add
            ((christoffel_contDiffAt (hg x hx) m a j).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabh_cd x hx) b) i) m))
  have hlin_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (ScalarCurvature.linScalar g h) x := fun x hx => by
    have hinv := invMetric_contDiffAt (hg x hx)
    have hric : ContDiffAt ℝ ∞ (ricci g) x :=
      contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ricci_contDiffAt (hg x hx) i j
    unfold ScalarCurvature.linScalar
    refine ((ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ContDiffAt.sum fun i _ =>
      ContDiffAt.sum fun j _ =>
        ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) b).mul
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j)).mul
          (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnab2h_cd x hx) a) b) i) j)).neg.add
      (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ContDiffAt.sum fun i _ =>
        ContDiffAt.sum fun j _ =>
          ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) i).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv b) j)).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnab2h_cd x hx) a) b) i) j))).sub
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun a _ =>
        ContDiffAt.sum fun b _ =>
          (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) a).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv j) b)).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp hric i) j)).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp (hh x hx) a) b))
  have hadj_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (ScalarCurvature.adjScalar g f) x := fun x hx => by
    have hinv := invMetric_contDiffAt (hg x hx)
    have hhess : ContDiffAt ℝ ∞ (hessian g f) x :=
      contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
        covDerivVec_contDiffAt (hg x hx) (contDiffAt_pi.mpr fun a => pderiv_contDiffAt a hf.contDiffAt) i j
    have hlap : ContDiffAt ℝ ∞ (laplacian g f) x :=
      ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hhess i) j)
    exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      ((contDiffAt_pi.mp (contDiffAt_pi.mp hhess i) j).sub
        (hlap.mul (contDiffAt_pi.mp (contDiffAt_pi.mp (hg x hx).contDiffAt i) j))).sub
        (hf.contDiffAt.mul (ricci_contDiffAt (hg x hx) i j))
  have hflux_cd : ContDiff ℝ ∞ (scalarFlux g h f) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ U
    · have hinv := invMetric_contDiffAt (hg x hx)
      refine contDiffAt_pi.mpr fun i => ?_
      unfold scalarFlux
      exact (ContDiffAt.sum fun b _ => ContDiffAt.sum fun j _ =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp hinv b) j).mul
          (((contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabh_cd x hx) b) i) j).mul hf.contDiffAt).sub
            ((contDiffAt_pi.mp (contDiffAt_pi.mp (hh x hx) i) j).mul (pderiv_contDiffAt b hf.contDiffAt)))).sub
        (ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv p) q).mul
            (((contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabh_cd x hx) i) p) q).mul hf.contDiffAt).sub
              ((contDiffAt_pi.mp (contDiffAt_pi.mp (hh x hx) p) q).mul (pderiv_contDiffAt i hf.contDiffAt))))
    · have hnot : x ∉ tsupport f := fun hm => hx (hsupp hm)
      have hzero : scalarFlux g h f =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
        obtain ⟨hf0, hdf0, _⟩ := hnear_f y hy
        funext i; unfold scalarFlux; simp [hf0, hdf0]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hflux_cs : HasCompactSupport (scalarFlux g h f) :=
    HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
      by_contra hnot
      obtain ⟨hf0, hdf0, _⟩ := hnear_f x hnot
      exact hx (by funext i; unfold scalarFlux; simp [hf0, hdf0])
  have hflux_supp : tsupport (scalarFlux g h f) ⊆ U :=
    (closure_minimal (fun x hx => by
      by_contra hnot
      obtain ⟨hf0, hdf0, _⟩ := hnear_f x hnot
      exact hx (by funext i; unfold scalarFlux; simp [hf0, hdf0])) (isClosed_tsupport f)).trans hsupp
  have hint1 : Integrable (fun x => ScalarCurvature.linScalar g h x * f x * volDensity g x) volume := by
    have heq : (fun x => ScalarCurvature.linScalar g h x * f x * volDensity g x) =
        fun x => (ScalarCurvature.linScalar g h x * volDensity g x) * f x := funext fun _ => by ring
    rw [heq]
    exact (contDiff_mul_of_tsupport_subset hU
      (fun x hx => (hlin_cd x hx).mul (volDensity_contDiffAt (hg x hx))) hf hsupp).continuous.integrable_of_hasCompactSupport
      hcs.mul_left
  have hint2 : Integrable (fun x => innerMat g (h x) (ScalarCurvature.adjScalar g f x) x * volDensity g x) volume := by
    have hcd : ContDiff ℝ ∞ (fun x => innerMat g (h x) (ScalarCurvature.adjScalar g f x) x * volDensity g x) := by
      refine contDiff_iff_contDiffAt.mpr fun x => ?_
      by_cases hx : x ∈ U
      · have hinv := invMetric_contDiffAt (hg x hx)
        exact (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun a _ =>
          ContDiffAt.sum fun b _ =>
            (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) a).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hinv j) b)).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (hh x hx) i) j)).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (hadj_cd x hx) a) b)).mul
          (volDensity_contDiffAt (hg x hx))
      · have hnot : x ∉ tsupport f := fun hm => hx (hsupp hm)
        have hzero : (fun y => innerMat g (h y) (ScalarCurvature.adjScalar g f y) y * volDensity g y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
          obtain ⟨_, _, ha0⟩ := hnear_f y hy
          simp [innerMat, ha0]
        exact contDiffAt_const.congr_of_eventuallyEq hzero
    exact hcd.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
        by_contra hnot
        obtain ⟨_, _, ha0⟩ := hnear_f x hnot
        exact hx (by simp [innerMat, ha0]))
  have hdiff : ∫ x : Vec n, (ScalarCurvature.linScalar g h x * f x * volDensity g x -
      innerMat g (h x) (ScalarCurvature.adjScalar g f x) x * volDensity g x) = 0 := by
    have hpt : (fun x => ScalarCurvature.linScalar g h x * f x * volDensity g x -
        innerMat g (h x) (ScalarCurvature.adjScalar g f x) x * volDensity g x) =
        fun x => divCovec g (scalarFlux g h f) x * volDensity g x := by
      funext x
      by_cases hx : x ∈ U
      · rw [← sub_mul, scalar_green (hg x hx) (hh x hx) hf.contDiffAt
          (Filter.eventually_of_mem (hU.mem_nhds hx) hsym)]
      · have hnot : x ∉ tsupport f := fun hm => hx (hsupp hm)
        obtain ⟨hf0, _, ha0⟩ := hnear_f x hnot
        have hfl_near : scalarFlux g h f =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
          obtain ⟨hy0, hyd0, _⟩ := hnear_f y hy
          funext i; unfold scalarFlux; simp [hy0, hyd0]
        have hdiv0 : divCovec g (scalarFlux g h f) x = 0 := by
          unfold divCovec covDerivVec
          have hterm : ∀ i j, pderiv i (fun y => scalarFlux g h f y j) x -
              ∑ l, christoffel g x l i j * scalarFlux g h f x l = 0 := by
            intro i j
            have hj : (fun y => scalarFlux g h f y j) =ᶠ[𝓝 x] 0 := hfl_near.mono fun y hy => by simp [hy]
            rw [pderiv_congr i hj, pderiv_zero_local, hfl_near.self_of_nhds]; simp
          simp [hterm]
        simp [hf0, ha0, innerMat, hdiv0]
    rw [hpt]
    exact integral_divCovec_vol_eq_zero_on hU hg hflux_cd hflux_cs hflux_supp
  rw [integral_sub hint1 hint2] at hdiff
  linarith

theorem einstein_formal_adjoint_on {U : Set (Vec n)} (hU : IsOpen U)
    {g K h k : Vec n → SMat n} {N : Vec n → ℝ} {Y : Vec n → Vec n}
    (hg : ∀ x ∈ U, IsMetricAt g x)
    (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x) (hKs : ∀ x ∈ U, IsSymm (K x))
    (hh : ∀ x ∈ U, ContDiffAt ℝ ∞ h x) (hhs : ∀ x ∈ U, IsSymm (h x))
    (hk : ∀ x ∈ U, ContDiffAt ℝ ∞ k x) (hks : ∀ x ∈ U, IsSymm (k x))
    (hN : ContDiff ℝ ∞ N) (hY : ContDiff ℝ ∞ Y)
    (hcN : HasCompactSupport N) (hcY : HasCompactSupport Y)
    (hsN : tsupport N ⊆ U) (hsY : tsupport Y ⊆ U) :
    ∫ x : Vec n, (Einstein.linHamiltonian g K h k x * N x +
        innerVec g (Einstein.linMomentum g K h k x) (Y x) x) * volDensity g x =
      ∫ x : Vec n, (innerMat g (h x) (Einstein.adjEinsteinH g K N Y x) x +
        innerMat g (k x) (Einstein.adjEinsteinK g K N Y x) x) * volDensity g x := by
  let C : Set (Vec n) := tsupport N ∪ tsupport Y
  have hC_comp : IsCompact C := hcN.union hcY
  have hC_closed : IsClosed C := hC_comp.isClosed
  have hC_sub : C ⊆ U := Set.union_subset hsN hsY
  have hvanish : ∀ x ∉ C,
      N x = 0 ∧ Y x = 0 ∧ (∀ a, pderiv a N x = 0) ∧
      ScalarCurvature.adjScalar g N x = 0 ∧ covDerivVec g Y x = 0 ∧
      Einstein.adjEinsteinH g K N Y x = 0 ∧ Einstein.adjEinsteinK g K N Y x = 0 ∧
      einsteinFlux g K h k N Y x = 0 := by
    intro x hx
    have hnN : N =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport N).isOpen_compl.mem_nhds (fun hm => hx (Or.inl hm))] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hnY : Y =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport Y).isOpen_compl.mem_nhds (fun hm => hx (Or.inr hm))] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hdN : ∀ a, pderiv a N =ᶠ[𝓝 x] 0 := fun a => by
      filter_upwards [eventually_eventually_nhds.mpr hnN] with y hy
      rw [pderiv_congr a hy, pderiv_zero_local]; rfl
    have hadjS : ScalarCurvature.adjScalar g N x = 0 := by
      funext i j
      have hhess0 : ∀ a b, hessian g N x a b = 0 := fun a b => by
        unfold hessian covDerivVec
        rw [pderiv_congr a (hdN b), pderiv_zero_local]; simp [fun l => (hdN l).self_of_nhds]
      unfold ScalarCurvature.adjScalar laplacian; simp [hhess0, hnN.self_of_nhds]
    have hdY : covDerivVec g Y x = 0 := by
      funext a b; unfold covDerivVec
      have hy' : (fun z => Y z b) =ᶠ[𝓝 x] 0 := hnY.mono fun z hz => by simp [hz]
      rw [pderiv_congr a hy', pderiv_zero_local, hnY.self_of_nhds]; simp
    have hAH : Einstein.adjEinsteinH g K N Y x = 0 := by
      funext i j; unfold Einstein.adjEinsteinH lieDerivMat divCovec Einstein.divYK
      simp [hnN.self_of_nhds, hnY.self_of_nhds, hadjS, hdY]
    have hAK : Einstein.adjEinsteinK g K N Y x = 0 := by
      funext i j; unfold Einstein.adjEinsteinK lieDerivMetric divCovec
      simp [hnN.self_of_nhds, hdY]
    have hfl : einsteinFlux g K h k N Y x = 0 := by
      funext i; unfold einsteinFlux scalarFlux
      simp [hnN.self_of_nhds, hnY.self_of_nhds, fun a => (hdN a).self_of_nhds]
    exact ⟨hnN.self_of_nhds, hnY.self_of_nhds, fun a => (hdN a).self_of_nhds, hadjS, hdY, hAH, hAK, hfl⟩

  have hnab_cd : ∀ {T : Vec n → SMat n}, (∀ x ∈ U, ContDiffAt ℝ ∞ T x) →
      ∀ x ∈ U, ContDiffAt ℝ ∞ (covDerivMat g T) x := fun hT x hx =>
    contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      covDerivMat_contDiffAt (hg x hx) (hT x hx) a i j
  have hnabK_cd := hnab_cd hK
  have hnabh_cd := hnab_cd hh
  have hnabk_cd := hnab_cd hk
  have hnabY_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (covDerivVec g Y) x := fun x hx =>
    contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => covDerivVec_contDiffAt (hg x hx) hY.contDiffAt a b
  have hinner_cd : ∀ {A B : Vec n → SMat n}, (∀ x ∈ U, ContDiffAt ℝ ∞ A x) →
      (∀ x ∈ U, ContDiffAt ℝ ∞ B x) → ∀ x ∈ U, ContDiffAt ℝ ∞ (fun y => innerMat g (A y) (B y) y) x :=
    fun hA hB x hx => by
      have hinv := invMetric_contDiffAt (hg x hx)
      exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun a _ =>
        ContDiffAt.sum fun b _ =>
          (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) a).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv j) b)).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp (hA x hx) i) j)).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp (hB x hx) a) b)
  have htr_cd : ∀ {A : Vec n → SMat n}, (∀ x ∈ U, ContDiffAt ℝ ∞ A x) →
      ∀ x ∈ U, ContDiffAt ℝ ∞ (traceMat g A) x := fun hA x hx => by
    have hinv := invMetric_contDiffAt (hg x hx)
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul (contDiffAt_pi.mp (contDiffAt_pi.mp (hA x hx) i) j)
  have hKsq_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (Einstein.matSquare g K) x := fun x hx => by
    have hinv := invMetric_contDiffAt (hg x hx)
    exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
        ((contDiffAt_pi.mp (contDiffAt_pi.mp (hK x hx) i) a).mul
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) b)).mul
          (contDiffAt_pi.mp (contDiffAt_pi.mp (hK x hx) b) j)
  have hnab2h_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (covDeriv3 g (covDerivMat g h)) x := fun x hx =>
    contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => contDiffAt_pi.mpr fun i =>
      contDiffAt_pi.mpr fun j => by
        unfold covDeriv3
        refine (pderiv_contDiffAt a (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabh_cd x hx) b) i) j)).sub ?_
        exact ContDiffAt.sum fun m _ =>
          (((christoffel_contDiffAt (hg x hx) m a b).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabh_cd x hx) m) i) j)).add
            ((christoffel_contDiffAt (hg x hx) m a i).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabh_cd x hx) b) m) j))).add
            ((christoffel_contDiffAt (hg x hx) m a j).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabh_cd x hx) b) i) m))
  have hlinH_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (Einstein.linHamiltonian g K h k) x := fun x hx => by
    have hinv := invMetric_contDiffAt (hg x hx)
    have hric : ∀ y ∈ U, ContDiffAt ℝ ∞ (ricci g) y := fun y hy =>
      contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ricci_contDiffAt (hg y hy) i j
    have hlinSc : ContDiffAt ℝ ∞ (ScalarCurvature.linScalar g h) x := by
      unfold ScalarCurvature.linScalar
      exact ((ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ContDiffAt.sum fun i _ =>
        ContDiffAt.sum fun j _ =>
          ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) b).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j)).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnab2h_cd x hx) a) b) i) j)).neg.add
        (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ContDiffAt.sum fun i _ =>
          ContDiffAt.sum fun j _ =>
            ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) i).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hinv b) j)).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnab2h_cd x hx) a) b) i) j))).sub
        (hinner_cd hric hh x hx)
    unfold Einstein.linHamiltonian
    exact (hlinSc.add (contDiffAt_const.mul (hinner_cd
      (fun y hy => contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp (hKsq_cd y hy) i) j).sub
          ((htr_cd hK y hy).mul (contDiffAt_pi.mp (contDiffAt_pi.mp (hK y hy) i) j))) hh x hx))).add
      (contDiffAt_const.mul (hinner_cd
        (fun y hy => contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
          ((htr_cd hK y hy).mul (contDiffAt_pi.mp (contDiffAt_pi.mp (hg y hy).contDiffAt i) j)).sub
            (contDiffAt_pi.mp (contDiffAt_pi.mp (hK y hy) i) j)) hk x hx))
  have hlinM_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (Einstein.linMomentum g K h k) x := fun x hx => by
    have hinv := invMetric_contDiffAt (hg x hx)
    refine contDiffAt_pi.mpr fun j => ?_
    unfold Einstein.linMomentum
    exact (contDiffAt_const.mul ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun a _ =>
      (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) a).mul
        (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabk_cd x hx) a) i) j)).sub
      (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) b).mul
          (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabk_cd x hx) j) a) b)))).add
      (contDiffAt_const.mul
        (((((ContDiffAt.sum fun i _ => ContDiffAt.sum fun a _ => ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
          (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) p).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) q)).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp (hh x hx) p) q)).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabK_cd x hx) a) i) j)).neg.sub
          (ContDiffAt.sum fun i _ => ContDiffAt.sum fun a _ => ContDiffAt.sum fun m _ => ContDiffAt.sum fun l _ =>
            (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) a).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hinv m) l)).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabh_cd x hx) a) i) m)).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (hK x hx) l) j))).add
          (contDiffAt_const.mul (ContDiffAt.sum fun m _ => ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ContDiffAt.sum fun c _ =>
            (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv m) a).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hinv b) c)).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabh_cd x hx) a) b) c)).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (hK x hx) m) j)))).add
          (contDiffAt_const.mul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun a _ => ContDiffAt.sum fun l _ => ContDiffAt.sum fun b _ =>
            (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) a).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hinv l) b)).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (hK x hx) a) b)).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabh_cd x hx) j) i) l)))).add
          (ContDiffAt.sum fun i _ => ContDiffAt.sum fun a _ => ContDiffAt.sum fun l _ => ContDiffAt.sum fun b _ =>
            (((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) a).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hinv l) b)).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabK_cd x hx) j) a) b)).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp (hh x hx) i) l))))
  have hadjH_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (Einstein.adjEinsteinH g K N Y) x := fun x hx => by
    have hinv := invMetric_contDiffAt (hg x hx)
    have hdivY : ContDiffAt ℝ ∞ (divCovec g Y) x :=
      ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabY_cd x hx) i) j)
    have hhess : ContDiffAt ℝ ∞ (hessian g N) x :=
      contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
        covDerivVec_contDiffAt (hg x hx) (contDiffAt_pi.mpr fun a => pderiv_contDiffAt a hN.contDiffAt) i j
    have hlap : ContDiffAt ℝ ∞ (laplacian g N) x :=
      ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hhess i) j)
    have hadjSc : ContDiffAt ℝ ∞ (ScalarCurvature.adjScalar g N) x :=
      contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
        ((contDiffAt_pi.mp (contDiffAt_pi.mp hhess i) j).sub
          (hlap.mul (contDiffAt_pi.mp (contDiffAt_pi.mp (hg x hx).contDiffAt i) j))).sub
          (hN.contDiffAt.mul (ricci_contDiffAt (hg x hx) i j))
    have hdivYK : ContDiffAt ℝ ∞ (Einstein.divYK g K Y) x :=
      ContDiffAt.sum fun m _ => ContDiffAt.sum fun a _ => ContDiffAt.sum fun l _ => ContDiffAt.sum fun b _ =>
        ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv m) a).mul
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv l) b)).mul
          (((contDiffAt_pi.mp (contDiffAt_pi.mp (hnabY_cd x hx) a) b).mul (contDiffAt_pi.mp (contDiffAt_pi.mp (hK x hx) m) l)).add
            ((contDiffAt_pi.mp hY.contDiffAt b).mul (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabK_cd x hx) a) m) l)))
    have hlieK : ContDiffAt ℝ ∞ (lieDerivMat g Y K) x :=
      contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
        ContDiffAt.sum fun l _ => ContDiffAt.sum fun m _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv l) m).mul
            ((((contDiffAt_pi.mp hY.contDiffAt m).mul (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabK_cd x hx) l) i) j)).add
              ((contDiffAt_pi.mp (contDiffAt_pi.mp (hnabY_cd x hx) i) m).mul (contDiffAt_pi.mp (contDiffAt_pi.mp (hK x hx) l) j))).add
              ((contDiffAt_pi.mp (contDiffAt_pi.mp (hnabY_cd x hx) j) m).mul (contDiffAt_pi.mp (contDiffAt_pi.mp (hK x hx) l) i)))
    exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      ((((contDiffAt_pi.mp (contDiffAt_pi.mp hadjSc i) j).add
        ((contDiffAt_const.mul hN.contDiffAt).mul ((contDiffAt_pi.mp (contDiffAt_pi.mp (hKsq_cd x hx) i) j).sub
          ((htr_cd hK x hx).mul (contDiffAt_pi.mp (contDiffAt_pi.mp (hK x hx) i) j))))).add
        (contDiffAt_pi.mp (contDiffAt_pi.mp hlieK i) j)).sub
        (hdivY.mul (contDiffAt_pi.mp (contDiffAt_pi.mp (hK x hx) i) j))).sub
        (hdivYK.mul (contDiffAt_pi.mp (contDiffAt_pi.mp (hg x hx).contDiffAt i) j))
  have hadjK_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (Einstein.adjEinsteinK g K N Y) x := fun x hx => by
    have hinv := invMetric_contDiffAt (hg x hx)
    have hdivY : ContDiffAt ℝ ∞ (divCovec g Y) x :=
      ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabY_cd x hx) i) j)
    exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      ((contDiffAt_const.mul (hdivY.add (hN.contDiffAt.mul (htr_cd hK x hx)))).mul
        (contDiffAt_pi.mp (contDiffAt_pi.mp (hg x hx).contDiffAt i) j)).sub
        (((contDiffAt_pi.mp (contDiffAt_pi.mp (hnabY_cd x hx) i) j).add
          (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabY_cd x hx) j) i)).add
          ((contDiffAt_const.mul hN.contDiffAt).mul (contDiffAt_pi.mp (contDiffAt_pi.mp (hK x hx) i) j)))
  have hflux_cd : ContDiff ℝ ∞ (einsteinFlux g K h k N Y) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ U
    · have hinv := invMetric_contDiffAt (hg x hx)
      have hVKY : ContDiffAt ℝ ∞ (fun y l => ∑ j, ∑ r, invMetric g y j r * (K y l j * Y y r)) x :=
        contDiffAt_pi.mpr fun l => ContDiffAt.sum fun j _ => ContDiffAt.sum fun r _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv j) r).mul
            ((contDiffAt_pi.mp (contDiffAt_pi.mp (hK x hx) l) j).mul (contDiffAt_pi.mp hY.contDiffAt r))
      have hscFlux : ContDiffAt ℝ ∞ (scalarFlux g h N) x :=
        contDiffAt_pi.mpr fun i =>
          (ContDiffAt.sum fun b _ => ContDiffAt.sum fun j _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv b) j).mul
              (((contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabh_cd x hx) b) i) j).mul hN.contDiffAt).sub
                ((contDiffAt_pi.mp (contDiffAt_pi.mp (hh x hx) i) j).mul (pderiv_contDiffAt b hN.contDiffAt)))).sub
          (ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv p) q).mul
              (((contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (hnabh_cd x hx) i) p) q).mul hN.contDiffAt).sub
                ((contDiffAt_pi.mp (contDiffAt_pi.mp (hh x hx) p) q).mul (pderiv_contDiffAt i hN.contDiffAt))))
      exact contDiffAt_pi.mpr fun i =>
        (((((contDiffAt_pi.mp hscFlux i).add
          (contDiffAt_const.mul (ContDiffAt.sum fun j _ => ContDiffAt.sum fun r _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv j) r).mul
              ((contDiffAt_pi.mp (contDiffAt_pi.mp (hk x hx) i) j).mul (contDiffAt_pi.mp hY.contDiffAt r))))).sub
          (contDiffAt_const.mul ((htr_cd hk x hx).mul (contDiffAt_pi.mp hY.contDiffAt i)))).sub
          (contDiffAt_const.mul (ContDiffAt.sum fun m _ => ContDiffAt.sum fun l _ =>
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv m) l).mul
              ((contDiffAt_pi.mp (contDiffAt_pi.mp (hh x hx) i) m).mul (contDiffAt_pi.mp hVKY l))))).add
          ((htr_cd hh x hx).mul (contDiffAt_pi.mp hVKY i))).add
          ((hinner_cd hh hK x hx).mul (contDiffAt_pi.mp hY.contDiffAt i))
    · have hnot : x ∉ C := fun hm => hx (hC_sub hm)
      have hzero : einsteinFlux g K h k N Y =ᶠ[𝓝 x] 0 := by
        filter_upwards [hC_closed.isOpen_compl.mem_nhds hnot] with y hy
        exact (hvanish y hy).2.2.2.2.2.2.2
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hflux_cs : HasCompactSupport (einsteinFlux g K h k N Y) :=
    HasCompactSupport.of_support_subset_isCompact hC_comp fun x hx => by
      by_contra hnot; exact hx (hvanish x hnot).2.2.2.2.2.2.2
  have hflux_supp : tsupport (einsteinFlux g K h k N Y) ⊆ U :=
    (closure_minimal (fun x hx => by by_contra hnot; exact hx (hvanish x hnot).2.2.2.2.2.2.2) hC_closed).trans hC_sub
  have hint1 : Integrable (fun x => (Einstein.linHamiltonian g K h k x * N x +
      innerVec g (Einstein.linMomentum g K h k x) (Y x) x) * volDensity g x) volume := by
    have hcd : ContDiff ℝ ∞ (fun x => (Einstein.linHamiltonian g K h k x * N x +
        innerVec g (Einstein.linMomentum g K h k x) (Y x) x) * volDensity g x) := by
      refine contDiff_iff_contDiffAt.mpr fun x => ?_
      by_cases hx : x ∈ U
      · have hinv := invMetric_contDiffAt (hg x hx)
        have hinnerV : ContDiffAt ℝ ∞ (fun y => innerVec g (Einstein.linMomentum g K h k y) (Y y) y) x :=
          ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
            ((contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j).mul
              (contDiffAt_pi.mp (hlinM_cd x hx) i)).mul (contDiffAt_pi.mp hY.contDiffAt j)
        exact (((hlinH_cd x hx).mul hN.contDiffAt).add hinnerV).mul (volDensity_contDiffAt (hg x hx))
      · have hnot : x ∉ C := fun hm => hx (hC_sub hm)
        have hzero : (fun y => (Einstein.linHamiltonian g K h k y * N y +
            innerVec g (Einstein.linMomentum g K h k y) (Y y) y) * volDensity g y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hC_closed.isOpen_compl.mem_nhds hnot] with y hy
          obtain ⟨hN0, hY0, _⟩ := hvanish y hy
          simp [hN0, hY0, innerVec]
        exact contDiffAt_const.congr_of_eventuallyEq hzero
    exact hcd.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hC_comp fun x hx => by
        by_contra hnot
        obtain ⟨hN0, hY0, _⟩ := hvanish x hnot
        exact hx (by simp [hN0, hY0, innerVec]))
  have hint2 : Integrable (fun x => (innerMat g (h x) (Einstein.adjEinsteinH g K N Y x) x +
      innerMat g (k x) (Einstein.adjEinsteinK g K N Y x) x) * volDensity g x) volume := by
    have hcd : ContDiff ℝ ∞ (fun x => (innerMat g (h x) (Einstein.adjEinsteinH g K N Y x) x +
        innerMat g (k x) (Einstein.adjEinsteinK g K N Y x) x) * volDensity g x) := by
      refine contDiff_iff_contDiffAt.mpr fun x => ?_
      by_cases hx : x ∈ U
      · exact ((hinner_cd hh hadjH_cd x hx).add (hinner_cd hk hadjK_cd x hx)).mul
          (volDensity_contDiffAt (hg x hx))
      · have hnot : x ∉ C := fun hm => hx (hC_sub hm)
        have hzero : (fun y => (innerMat g (h y) (Einstein.adjEinsteinH g K N Y y) y +
            innerMat g (k y) (Einstein.adjEinsteinK g K N Y y) y) * volDensity g y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hC_closed.isOpen_compl.mem_nhds hnot] with y hy
          obtain ⟨_, _, _, _, _, hAH0, hAK0, _⟩ := hvanish y hy
          simp [innerMat, hAH0, hAK0]
        exact contDiffAt_const.congr_of_eventuallyEq hzero
    exact hcd.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hC_comp fun x hx => by
        by_contra hnot
        obtain ⟨_, _, _, _, _, hAH0, hAK0, _⟩ := hvanish x hnot
        exact hx (by simp [innerMat, hAH0, hAK0]))
  have hdiff : ∫ x : Vec n, ((Einstein.linHamiltonian g K h k x * N x +
      innerVec g (Einstein.linMomentum g K h k x) (Y x) x) * volDensity g x -
      (innerMat g (h x) (Einstein.adjEinsteinH g K N Y x) x +
        innerMat g (k x) (Einstein.adjEinsteinK g K N Y x) x) * volDensity g x) = 0 := by
    have hpt : (fun x => (Einstein.linHamiltonian g K h k x * N x +
        innerVec g (Einstein.linMomentum g K h k x) (Y x) x) * volDensity g x -
        (innerMat g (h x) (Einstein.adjEinsteinH g K N Y x) x +
          innerMat g (k x) (Einstein.adjEinsteinK g K N Y x) x) * volDensity g x) =
        fun x => divCovec g (einsteinFlux g K h k N Y) x * volDensity g x := by
      funext x
      by_cases hx : x ∈ U
      · rw [← sub_mul, einstein_green (hg x hx) (hK x hx) (Filter.eventually_of_mem (hU.mem_nhds hx) hKs)
          (hh x hx) (Filter.eventually_of_mem (hU.mem_nhds hx) hhs)
          (hk x hx) (Filter.eventually_of_mem (hU.mem_nhds hx) hks)
          hN.contDiffAt hY.contDiffAt]
      · have hnot : x ∉ C := fun hm => hx (hC_sub hm)
        obtain ⟨hN0, hY0, _, _, _, hAH0, hAK0, _⟩ := hvanish x hnot
        have hfl_near : einsteinFlux g K h k N Y =ᶠ[𝓝 x] 0 := by
          filter_upwards [hC_closed.isOpen_compl.mem_nhds hnot] with y hy
          exact (hvanish y hy).2.2.2.2.2.2.2
        have hdiv0 : divCovec g (einsteinFlux g K h k N Y) x = 0 := by
          unfold divCovec covDerivVec
          have hterm : ∀ i j, pderiv i (fun y => einsteinFlux g K h k N Y y j) x -
              ∑ l, christoffel g x l i j * einsteinFlux g K h k N Y x l = 0 := by
            intro i j
            have hj : (fun y => einsteinFlux g K h k N Y y j) =ᶠ[𝓝 x] 0 :=
              hfl_near.mono fun y hy => by simp [hy]
            rw [pderiv_congr i hj, pderiv_zero_local, hfl_near.self_of_nhds]; simp
          simp [hterm]
        simp [hN0, hY0, innerVec, innerMat, hAH0, hAK0, hdiv0]
    rw [hpt]
    exact integral_divCovec_vol_eq_zero_on hU hg hflux_cd hflux_cs hflux_supp
  rw [integral_sub hint1 hint2] at hdiff
  linarith

structure DiffOp2 (n : ℕ) (ι κ : Type*) where
  c0 : Vec n → Matrix κ ι ℝ
  c1 : Fin n → Vec n → Matrix κ ι ℝ
  c2 : Fin n → Fin n → Vec n → Matrix κ ι ℝ

namespace DiffOp2

variable {ι κ μ : Type*}

def apply [Fintype ι] (P : DiffOp2 n ι κ) (u : Vec n → (ι → ℝ)) (x : Vec n) (b : κ) : ℝ :=
  ∑ a : ι,
    (P.c0 x b a * u x a +
     ∑ i : Fin n, P.c1 i x b a * pderiv i (fun y => u y a) x +
     ∑ i : Fin n, ∑ j : Fin n, P.c2 i j x b a * pderiv i (fun y => pderiv j (fun z => u z a) y) x)

def SmoothOn (P : DiffOp2 n ι κ) (U : Set (Vec n)) : Prop :=
  ∀ x ∈ U,
    (∀ b a, ContDiffAt ℝ ∞ (fun y => P.c0 y b a) x) ∧
    (∀ i b a, ContDiffAt ℝ ∞ (fun y => P.c1 i y b a) x) ∧
    (∀ i j b a, ContDiffAt ℝ ∞ (fun y => P.c2 i j y b a) x)

def adj (P : DiffOp2 n ι κ) : DiffOp2 n κ ι where
  c0 x a b :=
    P.c0 x b a -
    (∑ i : Fin n, pderiv i (fun y => P.c1 i y b a) x) +
    (∑ i : Fin n, ∑ j : Fin n, pderiv j (fun y => pderiv i (fun z => P.c2 i j z b a) y) x)
  c1 k x a b :=
    -P.c1 k x b a +
    (∑ j : Fin n, pderiv j (fun y => P.c2 j k y b a) x) +
    (∑ i : Fin n, pderiv i (fun y => P.c2 k i y b a) x)
  c2 j i x a b := P.c2 i j x b a

lemma adj_smoothOn {P : DiffOp2 n ι κ} {U : Set (Vec n)} (hP : P.SmoothOn U) :
    P.adj.SmoothOn U := by
  intro x hx
  obtain ⟨h0, h1, h2⟩ := hP x hx
  refine ⟨fun a b => ?_, fun k a b => ?_, fun j i a b => h2 i j b a⟩
  · exact ((h0 b a).sub (ContDiffAt.sum fun i _ => pderiv_contDiffAt i (h1 i b a))).add
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        pderiv_contDiffAt j (pderiv_contDiffAt i (h2 i j b a)))
  · exact ((h1 k b a).neg.add (ContDiffAt.sum fun j _ => pderiv_contDiffAt j (h2 j k b a))).add
      (ContDiffAt.sum fun i _ => pderiv_contDiffAt i (h2 k i b a))

lemma contDiffAt_apply [Fintype ι] [Fintype κ] {P : DiffOp2 n ι κ} {U : Set (Vec n)}
    {u : Vec n → (ι → ℝ)} {x : Vec n}
    (hx : x ∈ U) (hP : P.SmoothOn U) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (P.apply u) x := by
  obtain ⟨h0, h1, h2⟩ := hP x hx
  refine contDiffAt_pi.mpr fun b => ContDiffAt.sum fun a _ => ?_
  have hua : ContDiffAt ℝ ∞ (fun y => u y a) x := contDiffAt_pi.mp hu a
  exact (((h0 b a).mul hua).add
    (ContDiffAt.sum fun i _ => (h1 i b a).mul (pderiv_contDiffAt i hua))).add
    (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (h2 i j b a).mul (pderiv_contDiffAt i (pderiv_contDiffAt j hua)))

lemma apply_eq_zero_of_eventuallyEq_zero [Fintype ι] (P : DiffOp2 n ι κ) {u : Vec n → (ι → ℝ)} {x : Vec n}
    (hu : u =ᶠ[𝓝 x] 0) : P.apply u x = 0 := by
  funext b
  unfold apply
  refine Finset.sum_eq_zero fun a _ => ?_
  have hua : (fun y => u y a) =ᶠ[𝓝 x] 0 := hu.mono fun y hy => by simp [hy]
  have hda : ∀ j, pderiv j (fun y => u y a) =ᶠ[𝓝 x] 0 := fun j => by
    filter_upwards [eventually_eventually_nhds.mpr hua] with y hy
    rw [pderiv_congr j hy, pderiv_zero_local]; rfl
  have hd2a : ∀ i j, pderiv i (fun y => pderiv j (fun z => u z a) y) x = 0 := fun i j => by
    rw [pderiv_congr i (hda j), pderiv_zero_local]
  simp [hua.self_of_nhds, fun i => (hda i).self_of_nhds, hd2a]

lemma apply_off_closed [Fintype ι] (P : DiffOp2 n ι κ) {K : Set (Vec n)} (hK : IsClosed K)
    {u : Vec n → (ι → ℝ)} (hu : ∀ x ∉ K, u x = 0) :
    ∀ x ∉ K, P.apply u x = 0 := fun _ hx =>
  P.apply_eq_zero_of_eventuallyEq_zero
    (Filter.eventually_of_mem (hK.isOpen_compl.mem_nhds hx) hu)

theorem adj_integral_on [Fintype ι] [Fintype κ] {P : DiffOp2 n ι κ} {U : Set (Vec n)} (hU : IsOpen U)
    (hP : P.SmoothOn U) {v : Vec n → (ι → ℝ)} {w : Vec n → (κ → ℝ)}
    (hv : ContDiff ℝ ∞ v) (hcs : HasCompactSupport v) (hsupp : tsupport v ⊆ U)
    (hw : ∀ x ∈ U, ContDiffAt ℝ ∞ w x) :
    ∫ x : Vec n, ∑ b : κ, P.apply v x b * w x b =
      ∫ x : Vec n, ∑ a : ι, v x a * P.adj.apply w x a := by
  have hva : ∀ a, ContDiff ℝ ∞ (fun y => v y a) := fun a => contDiff_pi.mp hv a
  have hcs_a : ∀ a, HasCompactSupport (fun y => v y a) := fun a =>
    HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
      by_contra hnot; exact hx (congrFun (image_eq_zero_of_notMem_tsupport hnot) a)
  have hsupp_a : ∀ a, tsupport (fun y => v y a) ⊆ U := fun a =>
    (closure_mono (s := Function.support (fun y => v y a)) (t := Function.support v)
      fun y hy h0 => hy (congrFun h0 a)).trans hsupp
  have hwb : ∀ b, ∀ x ∈ U, ContDiffAt ℝ ∞ (fun y => w y b) x := fun b x hx =>
    contDiffAt_pi.mp (hw x hx) b

  have hint_prod : ∀ {f g : Vec n → ℝ}, (∀ x ∈ U, ContDiffAt ℝ ∞ f x) →
      ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      Integrable (fun x => f x * g x) volume := fun hf hg hcg hsg =>
    (contDiff_mul_of_tsupport_subset hU hf hg hsg).continuous.integrable_of_hasCompactSupport hcg.mul_left

  have hpair : ∀ (b : κ) (a : ι),
      ∫ x : Vec n,
        (P.c0 x b a * v x a +
         ∑ i : Fin n, P.c1 i x b a * pderiv i (fun y => v y a) x +
         ∑ i : Fin n, ∑ j : Fin n, P.c2 i j x b a * pderiv i (fun y => pderiv j (fun z => v z a) y) x) *
          w x b =
      ∫ x : Vec n,
        v x a *
        (P.adj.c0 x a b * w x b +
         ∑ k : Fin n, P.adj.c1 k x a b * pderiv k (fun y => w y b) x +
         ∑ j : Fin n, ∑ i : Fin n, P.adj.c2 j i x a b * pderiv j (fun y => pderiv i (fun z => w z b) y) x) := by
    intro b a
    have hc0 : ∀ x ∈ U, ContDiffAt ℝ ∞ (fun y => P.c0 y b a) x := fun x hx => (hP x hx).1 b a
    have hc1 : ∀ i, ∀ x ∈ U, ContDiffAt ℝ ∞ (fun y => P.c1 i y b a) x := fun i x hx => (hP x hx).2.1 i b a
    have hc2 : ∀ i j, ∀ x ∈ U, ContDiffAt ℝ ∞ (fun y => P.c2 i j y b a) x := fun i j x hx => (hP x hx).2.2 i j b a

    have hterm1 : ∀ i : Fin n,
        ∫ x : Vec n, P.c1 i x b a * pderiv i (fun y => v y a) x * w x b =
        ∫ x : Vec n, v x a * (-pderiv i (fun y => P.c1 i y b a) x * w x b -
          P.c1 i x b a * pderiv i (fun y => w y b) x) := by
      intro i
      have hre : (fun x => P.c1 i x b a * pderiv i (fun y => v y a) x * w x b) =
          fun x => (P.c1 i x b a * w x b) * pderiv i (fun y => v y a) x := funext fun _ => by ring
      rw [hre, integral_mul_pderiv_eq_neg_on hU (fun x hx => (hc1 i x hx).mul (hwb b x hx))
        (hva a) (hcs_a a) (hsupp_a a) i, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ U
      · rw [pderiv_mul i ((hc1 i x hx).differentiableAt (by simp))
          ((hwb b x hx).differentiableAt (by simp))]
        ring
      · have hv0 : v x a = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun y => v y a) fun hm => hx (hsupp_a a hm)
        simp [hv0]

    have hterm2 : ∀ i j : Fin n,
        ∫ x : Vec n, P.c2 i j x b a * pderiv i (fun y => pderiv j (fun z => v z a) y) x * w x b =
        ∫ x : Vec n, v x a *
          (pderiv j (fun y => pderiv i (fun z => P.c2 i j z b a) y) x * w x b +
           pderiv i (fun y => P.c2 i j y b a) x * pderiv j (fun y => w y b) x +
           pderiv j (fun y => P.c2 i j y b a) x * pderiv i (fun y => w y b) x +
           P.c2 i j x b a * pderiv j (fun y => pderiv i (fun z => w z b) y) x) := by
      intro i j
      have hre : (fun x => P.c2 i j x b a * pderiv i (fun y => pderiv j (fun z => v z a) y) x * w x b) =
          fun x => (P.c2 i j x b a * w x b) * pderiv i (fun y => pderiv j (fun z => v z a) y) x :=
        funext fun _ => by ring
      have hdv_cd : ContDiff ℝ ∞ (pderiv j (fun y => v y a)) := pderiv_contDiff j (hva a)
      have hdv_cs : HasCompactSupport (pderiv j (fun y => v y a)) := hasCompactSupport_pderiv j (hcs_a a)
      have hdv_supp : tsupport (pderiv j (fun y => v y a)) ⊆ U :=
        (tsupport_pderiv_subset j _).trans (hsupp_a a)
      have hfw_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (fun y => P.c2 i j y b a * w y b) x :=
        fun x hx => (hc2 i j x hx).mul (hwb b x hx)
      rw [hre, integral_mul_pderiv_eq_neg_on hU hfw_cd hdv_cd hdv_cs hdv_supp i,
        integral_mul_pderiv_eq_neg_on hU (fun x hx => pderiv_contDiffAt i (hfw_cd x hx))
          (hva a) (hcs_a a) (hsupp_a a) j, neg_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ U
      · have hprod_near : pderiv i (fun z => P.c2 i j z b a * w z b) =ᶠ[𝓝 x]
            fun y => pderiv i (fun z => P.c2 i j z b a) y * w y b +
                     P.c2 i j y b a * pderiv i (fun z => w z b) y := by
          filter_upwards [hU.mem_nhds hx] with y hy
          exact pderiv_mul i ((hc2 i j y hy).differentiableAt (by simp))
            ((hwb b y hy).differentiableAt (by simp))
        rw [pderiv_congr j hprod_near,
          pderiv_add j
            (((pderiv_contDiffAt i (hc2 i j x hx)).mul (hwb b x hx)).differentiableAt (by simp))
            (((hc2 i j x hx).mul (pderiv_contDiffAt i (hwb b x hx))).differentiableAt (by simp)),
          pderiv_mul j ((pderiv_contDiffAt i (hc2 i j x hx)).differentiableAt (by simp))
            ((hwb b x hx).differentiableAt (by simp)),
          pderiv_mul j ((hc2 i j x hx).differentiableAt (by simp))
            ((pderiv_contDiffAt i (hwb b x hx)).differentiableAt (by simp))]
        ring
      · have hv0 : v x a = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun y => v y a) fun hm => hx (hsupp_a a hm)
        simp [hv0]

    have hL_split :
        (fun x => (P.c0 x b a * v x a +
          ∑ i : Fin n, P.c1 i x b a * pderiv i (fun y => v y a) x +
          ∑ i : Fin n, ∑ j : Fin n, P.c2 i j x b a * pderiv i (fun y => pderiv j (fun z => v z a) y) x) * w x b) =
        fun x => (P.c0 x b a * w x b) * v x a +
          (∑ i : Fin n, P.c1 i x b a * pderiv i (fun y => v y a) x * w x b) +
          (∑ i : Fin n, ∑ j : Fin n, P.c2 i j x b a * pderiv i (fun y => pderiv j (fun z => v z a) y) x * w x b) := by
      funext x; simp_rw [add_mul, Finset.sum_mul]; ring
    have hint_L0 : Integrable (fun x => (P.c0 x b a * w x b) * v x a) volume :=
      hint_prod (fun x hx => (hc0 x hx).mul (hwb b x hx)) (hva a) (hcs_a a) (hsupp_a a)
    have hint_L1 : ∀ i, Integrable (fun x => P.c1 i x b a * pderiv i (fun y => v y a) x * w x b) volume := fun i => by
      have heq : (fun x => P.c1 i x b a * pderiv i (fun y => v y a) x * w x b) =
          fun x => (P.c1 i x b a * w x b) * pderiv i (fun y => v y a) x := funext fun _ => by ring
      rw [heq]
      exact hint_prod (fun x hx => (hc1 i x hx).mul (hwb b x hx)) (pderiv_contDiff i (hva a))
        (hasCompactSupport_pderiv i (hcs_a a)) ((tsupport_pderiv_subset i _).trans (hsupp_a a))
    have hint_L2 : ∀ i j, Integrable (fun x => P.c2 i j x b a * pderiv i (fun y => pderiv j (fun z => v z a) y) x * w x b) volume :=
      fun i j => by
        have heq : (fun x => P.c2 i j x b a * pderiv i (fun y => pderiv j (fun z => v z a) y) x * w x b) =
            fun x => (P.c2 i j x b a * w x b) * pderiv i (fun y => pderiv j (fun z => v z a) y) x :=
          funext fun _ => by ring
        rw [heq]
        exact hint_prod (fun x hx => (hc2 i j x hx).mul (hwb b x hx))
          (pderiv_contDiff i (pderiv_contDiff j (hva a)))
          (hasCompactSupport_pderiv i (hasCompactSupport_pderiv j (hcs_a a)))
          ((tsupport_pderiv_subset i _).trans ((tsupport_pderiv_subset j _).trans (hsupp_a a)))
    have hint_L01 : Integrable (fun x => (P.c0 x b a * w x b) * v x a +
        ∑ i : Fin n, P.c1 i x b a * pderiv i (fun y => v y a) x * w x b) volume :=
      hint_L0.add (integrable_sum_finset Finset.univ fun i _ => hint_L1 i)
    rw [hL_split,
      integral_add hint_L01
        (integrable_sum_finset Finset.univ fun i _ => integrable_sum_finset Finset.univ fun j _ => hint_L2 i j),
      integral_add hint_L0 (integrable_sum_finset Finset.univ fun i _ => hint_L1 i),
      integral_sum_finset Finset.univ fun i _ => hint_L1 i,
      integral_sum_finset Finset.univ fun i _ => integrable_sum_finset Finset.univ fun j _ => hint_L2 i j]
    simp_rw [fun i => integral_sum_finset Finset.univ fun j _ => hint_L2 i j, hterm1, hterm2]

    have hint_R1 : ∀ i, Integrable (fun x => v x a * (-pderiv i (fun y => P.c1 i y b a) x * w x b -
        P.c1 i x b a * pderiv i (fun y => w y b) x)) volume := fun i => by
      have heq : (fun x => v x a * (-pderiv i (fun y => P.c1 i y b a) x * w x b -
          P.c1 i x b a * pderiv i (fun y => w y b) x)) =
          fun x => (-pderiv i (fun y => P.c1 i y b a) x * w x b -
            P.c1 i x b a * pderiv i (fun y => w y b) x) * v x a := funext fun _ => by ring
      rw [heq]
      exact hint_prod (fun x hx => ((pderiv_contDiffAt i (hc1 i x hx)).neg.mul (hwb b x hx)).sub
        ((hc1 i x hx).mul (pderiv_contDiffAt i (hwb b x hx)))) (hva a) (hcs_a a) (hsupp_a a)
    have hint_R2 : ∀ i j, Integrable (fun x => v x a *
        (pderiv j (fun y => pderiv i (fun z => P.c2 i j z b a) y) x * w x b +
         pderiv i (fun y => P.c2 i j y b a) x * pderiv j (fun y => w y b) x +
         pderiv j (fun y => P.c2 i j y b a) x * pderiv i (fun y => w y b) x +
         P.c2 i j x b a * pderiv j (fun y => pderiv i (fun z => w z b) y) x)) volume := fun i j => by
      have heq : (fun x => v x a *
          (pderiv j (fun y => pderiv i (fun z => P.c2 i j z b a) y) x * w x b +
           pderiv i (fun y => P.c2 i j y b a) x * pderiv j (fun y => w y b) x +
           pderiv j (fun y => P.c2 i j y b a) x * pderiv i (fun y => w y b) x +
           P.c2 i j x b a * pderiv j (fun y => pderiv i (fun z => w z b) y) x)) =
          fun x => (pderiv j (fun y => pderiv i (fun z => P.c2 i j z b a) y) x * w x b +
           pderiv i (fun y => P.c2 i j y b a) x * pderiv j (fun y => w y b) x +
           pderiv j (fun y => P.c2 i j y b a) x * pderiv i (fun y => w y b) x +
           P.c2 i j x b a * pderiv j (fun y => pderiv i (fun z => w z b) y) x) * v x a := funext fun _ => by ring
      rw [heq]
      exact hint_prod (fun x hx =>
        ((((pderiv_contDiffAt j (pderiv_contDiffAt i (hc2 i j x hx))).mul (hwb b x hx)).add
          ((pderiv_contDiffAt i (hc2 i j x hx)).mul (pderiv_contDiffAt j (hwb b x hx)))).add
          ((pderiv_contDiffAt j (hc2 i j x hx)).mul (pderiv_contDiffAt i (hwb b x hx)))).add
          ((hc2 i j x hx).mul (pderiv_contDiffAt j (pderiv_contDiffAt i (hwb b x hx)))))
        (hva a) (hcs_a a) (hsupp_a a)
    have hint_R01 : Integrable (fun x => (P.c0 x b a * w x b) * v x a +
        ∑ i : Fin n, v x a * (-pderiv i (fun y => P.c1 i y b a) x * w x b -
          P.c1 i x b a * pderiv i (fun y => w y b) x)) volume :=
      hint_L0.add (integrable_sum_finset Finset.univ fun i _ => hint_R1 i)
    simp_rw [← fun i => integral_sum_finset Finset.univ fun j _ => hint_R2 i j]
    rw [← integral_sum_finset Finset.univ fun i _ => hint_R1 i,
      ← integral_sum_finset Finset.univ fun i _ => integrable_sum_finset Finset.univ fun j _ => hint_R2 i j,
      ← integral_add hint_L0 (integrable_sum_finset Finset.univ fun i _ => hint_R1 i),
      ← integral_add hint_R01
        (integrable_sum_finset Finset.univ fun i _ => integrable_sum_finset Finset.univ fun j _ => hint_R2 i j)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    unfold adj
    have hrhs :
        (P.c0 x b a - ∑ i, pderiv i (fun y => P.c1 i y b a) x +
          ∑ i, ∑ j, pderiv j (fun y => pderiv i (fun z => P.c2 i j z b a) y) x) * w x b +
        ∑ k, (-P.c1 k x b a + ∑ j, pderiv j (fun y => P.c2 j k y b a) x +
          ∑ i, pderiv i (fun y => P.c2 k i y b a) x) * pderiv k (fun y => w y b) x +
        ∑ j, ∑ i, P.c2 i j x b a * pderiv j (fun y => pderiv i (fun z => w z b) y) x =
        P.c0 x b a * w x b +
        (∑ i, (-pderiv i (fun y => P.c1 i y b a) x * w x b - P.c1 i x b a * pderiv i (fun y => w y b) x)) +
        ∑ i, ∑ j, (pderiv j (fun y => pderiv i (fun z => P.c2 i j z b a) y) x * w x b +
          pderiv i (fun y => P.c2 i j y b a) x * pderiv j (fun y => w y b) x +
          pderiv j (fun y => P.c2 i j y b a) x * pderiv i (fun y => w y b) x +
          P.c2 i j x b a * pderiv j (fun y => pderiv i (fun z => w z b) y) x) := by
      simp_rw [add_mul, sub_mul, Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hsw1 : ∑ k, ∑ j, pderiv j (fun y => P.c2 j k y b a) x * pderiv k (fun y => w y b) x =
          ∑ i, ∑ j, pderiv i (fun y => P.c2 i j y b a) x * pderiv j (fun y => w y b) x :=
        Finset.sum_comm
      have hsw2 : ∑ j, ∑ i, P.c2 i j x b a * pderiv j (fun y => pderiv i (fun z => w z b) y) x =
          ∑ i, ∑ j, P.c2 i j x b a * pderiv j (fun y => pderiv i (fun z => w z b) y) x :=
        Finset.sum_comm
      rw [hsw1, hsw2]
      have hneg : -(∑ i, pderiv i (fun y => P.c1 i y b a) x * w x b) +
          ∑ k, -(P.c1 k x b a * pderiv k (fun y => w y b) x) =
          ∑ i, -(pderiv i (fun y => P.c1 i y b a) x * w x b) -
          ∑ i, P.c1 i x b a * pderiv i (fun y => w y b) x := by
        simp_rw [Finset.sum_neg_distrib]; ring
      simp_rw [neg_mul] at hneg ⊢
      linarith
    rw [hrhs, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    ring

  have hint_ba_L : ∀ b a, Integrable (fun x =>
      (P.c0 x b a * v x a +
       ∑ i : Fin n, P.c1 i x b a * pderiv i (fun y => v y a) x +
       ∑ i : Fin n, ∑ j : Fin n, P.c2 i j x b a * pderiv i (fun y => pderiv j (fun z => v z a) y) x) * w x b) volume := by
    intro b a
    have hcd : ContDiff ℝ ∞ (fun x =>
        (P.c0 x b a * v x a +
         ∑ i : Fin n, P.c1 i x b a * pderiv i (fun y => v y a) x +
         ∑ i : Fin n, ∑ j : Fin n, P.c2 i j x b a * pderiv i (fun y => pderiv j (fun z => v z a) y) x) * w x b) := by
      refine contDiff_iff_contDiffAt.mpr fun x => ?_
      by_cases hx : x ∈ U
      · obtain ⟨h0, h1, h2⟩ := hP x hx
        exact ((((h0 b a).mul (hva a).contDiffAt).add
          (ContDiffAt.sum fun i _ => (h1 i b a).mul (pderiv_contDiffAt i (hva a).contDiffAt))).add
          (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
            (h2 i j b a).mul (pderiv_contDiffAt i (pderiv_contDiffAt j (hva a).contDiffAt)))).mul (hwb b x hx)
      · have hnot : x ∉ tsupport (fun y => v y a) := fun hm => hx (hsupp_a a hm)
        have hnear : (fun y => v y a) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport (f := fun y => v y a) hy
        have hzero : (fun y =>
            (P.c0 y b a * v y a +
             ∑ i : Fin n, P.c1 i y b a * pderiv i (fun z => v z a) y +
             ∑ i : Fin n, ∑ j : Fin n, P.c2 i j y b a * pderiv i (fun z => pderiv j (fun t => v t a) z) y) * w y b) =ᶠ[𝓝 x] 0 := by
          filter_upwards [eventually_eventually_nhds.mpr hnear] with y hy
          have hd1 : ∀ j, pderiv j (fun z => v z a) =ᶠ[𝓝 y] 0 := fun j => by
            filter_upwards [eventually_eventually_nhds.mpr hy] with z hz
            rw [pderiv_congr j hz, pderiv_zero_local]; rfl
          have hd2 : ∀ i j, pderiv i (fun z => pderiv j (fun t => v t a) z) y = 0 := fun i j => by
            rw [pderiv_congr i (hd1 j), pderiv_zero_local]
          simp [hy.self_of_nhds, fun i => (hd1 i).self_of_nhds, hd2]
        exact contDiffAt_const.congr_of_eventuallyEq hzero
    exact hcd.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hcs_a a).isCompact fun x hx => by
        by_contra hnot
        have hnear : (fun y => v y a) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport (f := fun y => v y a) hy
        have hd1 : ∀ j, pderiv j (fun z => v z a) =ᶠ[𝓝 x] 0 := fun j => by
          filter_upwards [eventually_eventually_nhds.mpr hnear] with z hz
          rw [pderiv_congr j hz, pderiv_zero_local]; rfl
        have hd2 : ∀ i j, pderiv i (fun z => pderiv j (fun t => v t a) z) x = 0 := fun i j => by
          rw [pderiv_congr i (hd1 j), pderiv_zero_local]
        exact hx (by simp [hnear.self_of_nhds, fun i => (hd1 i).self_of_nhds, hd2]))
  have hint_ba_R : ∀ b a, Integrable (fun x =>
      v x a *
      (P.adj.c0 x a b * w x b +
       ∑ k : Fin n, P.adj.c1 k x a b * pderiv k (fun y => w y b) x +
       ∑ j : Fin n, ∑ i : Fin n, P.adj.c2 j i x a b * pderiv j (fun y => pderiv i (fun z => w z b) y) x)) volume := by
    intro b a
    have hPadj := P.adj_smoothOn hP
    have heq : (fun x => v x a *
        (P.adj.c0 x a b * w x b +
         ∑ k : Fin n, P.adj.c1 k x a b * pderiv k (fun y => w y b) x +
         ∑ j : Fin n, ∑ i : Fin n, P.adj.c2 j i x a b * pderiv j (fun y => pderiv i (fun z => w z b) y) x)) =
        fun x => (P.adj.c0 x a b * w x b +
         ∑ k : Fin n, P.adj.c1 k x a b * pderiv k (fun y => w y b) x +
         ∑ j : Fin n, ∑ i : Fin n, P.adj.c2 j i x a b * pderiv j (fun y => pderiv i (fun z => w z b) y) x) * v x a :=
      funext fun _ => by ring
    rw [heq]
    exact hint_prod (fun x hx => by
      obtain ⟨h0, h1, h2⟩ := hPadj x hx
      exact (((h0 a b).mul (hwb b x hx)).add
        (ContDiffAt.sum fun k _ => (h1 k a b).mul (pderiv_contDiffAt k (hwb b x hx)))).add
        (ContDiffAt.sum fun j _ => ContDiffAt.sum fun i _ =>
          (h2 j i a b).mul (pderiv_contDiffAt j (pderiv_contDiffAt i (hwb b x hx)))))
      (hva a) (hcs_a a) (hsupp_a a)
  have hLHS : ∫ x : Vec n, ∑ b : κ, P.apply v x b * w x b =
      ∑ b : κ, ∑ a : ι, ∫ x : Vec n,
        (P.c0 x b a * v x a +
         ∑ i : Fin n, P.c1 i x b a * pderiv i (fun y => v y a) x +
         ∑ i : Fin n, ∑ j : Fin n, P.c2 i j x b a * pderiv i (fun y => pderiv j (fun z => v z a) y) x) * w x b := by
    have hpt : (fun x => ∑ b : κ, P.apply v x b * w x b) = fun x => ∑ b : κ, ∑ a : ι,
        (P.c0 x b a * v x a +
         ∑ i : Fin n, P.c1 i x b a * pderiv i (fun y => v y a) x +
         ∑ i : Fin n, ∑ j : Fin n, P.c2 i j x b a * pderiv i (fun y => pderiv j (fun z => v z a) y) x) * w x b := by
      funext x; refine Finset.sum_congr rfl fun b _ => ?_; unfold apply; rw [Finset.sum_mul]
    rw [hpt, integral_sum_finset Finset.univ fun b _ => integrable_sum_finset Finset.univ fun a _ => hint_ba_L b a]
    exact Finset.sum_congr rfl fun b _ => integral_sum_finset Finset.univ fun a _ => hint_ba_L b a
  have hRHS : ∫ x : Vec n, ∑ a : ι, v x a * P.adj.apply w x a =
      ∑ b : κ, ∑ a : ι, ∫ x : Vec n,
        v x a *
        (P.adj.c0 x a b * w x b +
         ∑ k : Fin n, P.adj.c1 k x a b * pderiv k (fun y => w y b) x +
         ∑ j : Fin n, ∑ i : Fin n, P.adj.c2 j i x a b * pderiv j (fun y => pderiv i (fun z => w z b) y) x) := by
    have hpt : (fun x => ∑ a : ι, v x a * P.adj.apply w x a) = fun x => ∑ a : ι, ∑ b : κ,
        v x a *
        (P.adj.c0 x a b * w x b +
         ∑ k : Fin n, P.adj.c1 k x a b * pderiv k (fun y => w y b) x +
         ∑ j : Fin n, ∑ i : Fin n, P.adj.c2 j i x a b * pderiv j (fun y => pderiv i (fun z => w z b) y) x) := by
      funext x; refine Finset.sum_congr rfl fun a _ => ?_; unfold apply; rw [Finset.mul_sum]
    rw [hpt, integral_sum_finset Finset.univ fun a _ => integrable_sum_finset Finset.univ fun b _ => hint_ba_R b a]
    simp_rw [fun a => integral_sum_finset Finset.univ fun b _ => hint_ba_R b a]
    exact Finset.sum_comm
  rw [hLHS, hRHS]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => hpair b a

def zero : DiffOp2 n ι κ where
  c0 _ := 0
  c1 _ _ := 0
  c2 _ _ _ := 0

def add (P Q : DiffOp2 n ι κ) : DiffOp2 n ι κ where
  c0 x := P.c0 x + Q.c0 x
  c1 i x := P.c1 i x + Q.c1 i x
  c2 i j x := P.c2 i j x + Q.c2 i j x

def neg (P : DiffOp2 n ι κ) : DiffOp2 n ι κ where
  c0 x := -P.c0 x
  c1 i x := -P.c1 i x
  c2 i j x := -P.c2 i j x

def sub (P Q : DiffOp2 n ι κ) : DiffOp2 n ι κ := P.add Q.neg

def ofMat (A : Vec n → Matrix κ ι ℝ) : DiffOp2 n ι κ where
  c0 := A
  c1 _ _ := 0
  c2 _ _ _ := 0

def leftMul [Fintype κ] (A : Vec n → Matrix μ κ ℝ) (P : DiffOp2 n ι κ) : DiffOp2 n ι μ where
  c0 x := A x * P.c0 x
  c1 i x := A x * P.c1 i x
  c2 i j x := A x * P.c2 i j x

def pderivLeft (m : Fin n) (P : DiffOp2 n ι κ) : DiffOp2 n ι κ where
  c0 x b a := pderiv m (fun y => P.c0 y b a) x
  c1 i x b a := (if i = m then P.c0 x b a else 0) + pderiv m (fun y => P.c1 i y b a) x
  c2 i j x b a := if i = m then P.c1 j x b a else 0

lemma apply_zero [Fintype ι] (u : Vec n → (ι → ℝ)) (x : Vec n) :
    (zero : DiffOp2 n ι κ).apply u x = 0 := by
  funext b; unfold apply zero; simp

lemma apply_add [Fintype ι] (P Q : DiffOp2 n ι κ) (u : Vec n → (ι → ℝ)) (x : Vec n) :
    (P.add Q).apply u x = P.apply u x + Q.apply u x := by
  funext b; unfold apply add
  simp only [Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  ring

lemma apply_neg [Fintype ι] (P : DiffOp2 n ι κ) (u : Vec n → (ι → ℝ)) (x : Vec n) :
    P.neg.apply u x = -P.apply u x := by
  funext b; unfold apply neg
  rw [Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
  ring

lemma apply_sub [Fintype ι] (P Q : DiffOp2 n ι κ) (u : Vec n → (ι → ℝ)) (x : Vec n) :
    (P.sub Q).apply u x = P.apply u x - Q.apply u x := by
  rw [sub, apply_add, apply_neg, sub_eq_add_neg]

lemma apply_ofMat [Fintype ι] (A : Vec n → Matrix κ ι ℝ) (u : Vec n → (ι → ℝ)) (x : Vec n) :
    (ofMat A).apply u x = A x *ᵥ u x := by
  funext b; unfold apply ofMat; simp [Matrix.mulVec, dotProduct]

lemma apply_leftMul [Fintype ι] [Fintype κ] (A : Vec n → Matrix μ κ ℝ) (P : DiffOp2 n ι κ)
    (u : Vec n → (ι → ℝ)) (x : Vec n) :
    (leftMul A P).apply u x = A x *ᵥ P.apply u x := by
  funext c
  unfold apply leftMul
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun b _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
  · have hsw : ∀ (f : κ → Fin n → Fin n → ℝ), ∑ b, ∑ i, ∑ j, f b i j = ∑ i, ∑ j, ∑ b, f b i j := by
      intro f
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hsw]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun b _ => by ring

lemma apply_pderivLeft [Fintype ι] [Fintype κ] {P : DiffOp2 n ι κ} {U : Set (Vec n)} {x : Vec n}
    (hx : x ∈ U) (hP : P.SmoothOn U) (hc2 : ∀ y ∈ U, ∀ i j, P.c2 i j y = 0) (hU : IsOpen U)
    {u : Vec n → (ι → ℝ)} (hu : ContDiffAt ℝ ∞ u x) (m : Fin n) :
    (pderivLeft m P).apply u x = pderiv m (P.apply u) x := by
  have hPu_eq : P.apply u =ᶠ[𝓝 x] fun y b =>
      ∑ a : ι, (P.c0 y b a * u y a + ∑ j : Fin n, P.c1 j y b a * pderiv j (fun z => u z a) y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    funext b; unfold apply
    simp [hc2 y hy]
  rw [pderiv_congr m hPu_eq]
  funext b
  have hua : ∀ a, ContDiffAt ℝ ∞ (fun y => u y a) x := fun a => contDiffAt_pi.mp hu a
  have hda : ∀ a j, DifferentiableAt ℝ (fun y => pderiv j (fun z => u z a) y) x := fun a j =>
    (pderiv_contDiffAt j (hua a)).differentiableAt (by simp)
  have hterm_d : ∀ b' a, DifferentiableAt ℝ (fun y =>
      P.c0 y b' a * u y a + ∑ j : Fin n, P.c1 j y b' a * pderiv j (fun z => u z a) y) x := fun b' a =>
    (((hP x hx).1 b' a).differentiableAt (by simp)).fun_mul ((hua a).differentiableAt (by simp)) |>.fun_add
      (DifferentiableAt.fun_sum fun j _ =>
        (((hP x hx).2.1 j b' a).differentiableAt (by simp)).fun_mul (hda a j))
  rw [← pderiv_pi_apply m b (differentiableAt_pi.mpr fun b' => DifferentiableAt.fun_sum fun a _ => hterm_d b' a),
    pderiv_sum Finset.univ m fun a _ => hterm_d b a]
  unfold apply pderivLeft
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pderiv_add m
        ((((hP x hx).1 b a).differentiableAt (by simp)).fun_mul ((hua a).differentiableAt (by simp)))
        (DifferentiableAt.fun_sum fun j _ =>
          (((hP x hx).2.1 j b a).differentiableAt (by simp)).fun_mul (hda a j)),
    pderiv_mul m (((hP x hx).1 b a).differentiableAt (by simp)) ((hua a).differentiableAt (by simp)),
    pderiv_sum Finset.univ m fun j _ =>
      (((hP x hx).2.1 j b a).differentiableAt (by simp)).fun_mul (hda a j)]
  have h1 : ∀ j, pderiv m (fun y => P.c1 j y b a * pderiv j (fun z => u z a) y) x =
      pderiv m (fun y => P.c1 j y b a) x * pderiv j (fun z => u z a) x +
      P.c1 j x b a * pderiv m (fun y => pderiv j (fun z => u z a) y) x := fun j =>
    pderiv_mul m (((hP x hx).2.1 j b a).differentiableAt (by simp)) (hda a j)
  simp_rw [h1, Finset.sum_add_distrib, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 : ∑ i : Fin n, ∑ j : Fin n,
      (if i = m then P.c1 j x b a * pderiv i (fun y => pderiv j (fun z => u z a) y) x else 0) =
      ∑ j : Fin n, P.c1 j x b a * pderiv m (fun y => pderiv j (fun z => u z a) y) x := by
    have hinner : ∀ i, ∑ j : Fin n,
        (if i = m then P.c1 j x b a * pderiv i (fun y => pderiv j (fun z => u z a) y) x else 0) =
        if i = m then ∑ j : Fin n, P.c1 j x b a * pderiv m (fun y => pderiv j (fun z => u z a) y) x else 0 := by
      intro i
      by_cases hi : i = m
      · subst hi; simp
      · simp [hi]
    simp_rw [hinner]
    simp
  rw [h2]; ring

lemma smoothOn_zero (U : Set (Vec n)) : (zero : DiffOp2 n ι κ).SmoothOn U :=
  fun _ _ => ⟨fun _ _ => contDiffAt_const, fun _ _ _ => contDiffAt_const, fun _ _ _ _ => contDiffAt_const⟩

lemma smoothOn_add {P Q : DiffOp2 n ι κ} {U : Set (Vec n)} (hP : P.SmoothOn U) (hQ : Q.SmoothOn U) :
    (P.add Q).SmoothOn U := fun x hx =>
  ⟨fun b a => ((hP x hx).1 b a).add ((hQ x hx).1 b a),
   fun i b a => ((hP x hx).2.1 i b a).add ((hQ x hx).2.1 i b a),
   fun i j b a => ((hP x hx).2.2 i j b a).add ((hQ x hx).2.2 i j b a)⟩

lemma smoothOn_neg {P : DiffOp2 n ι κ} {U : Set (Vec n)} (hP : P.SmoothOn U) :
    P.neg.SmoothOn U := fun x hx =>
  ⟨fun b a => ((hP x hx).1 b a).neg,
   fun i b a => ((hP x hx).2.1 i b a).neg,
   fun i j b a => ((hP x hx).2.2 i j b a).neg⟩

lemma smoothOn_sub {P Q : DiffOp2 n ι κ} {U : Set (Vec n)} (hP : P.SmoothOn U) (hQ : Q.SmoothOn U) :
    (P.sub Q).SmoothOn U := smoothOn_add hP (smoothOn_neg hQ)

lemma smoothOn_ofMat {A : Vec n → Matrix κ ι ℝ} {U : Set (Vec n)}
    (hA : ∀ x ∈ U, ∀ b a, ContDiffAt ℝ ∞ (fun y => A y b a) x) : (ofMat A).SmoothOn U :=
  fun x hx => ⟨hA x hx, fun _ _ _ => contDiffAt_const, fun _ _ _ _ => contDiffAt_const⟩

lemma smoothOn_leftMul [Fintype κ] {A : Vec n → Matrix μ κ ℝ} {P : DiffOp2 n ι κ} {U : Set (Vec n)}
    (hA : ∀ x ∈ U, ∀ c b, ContDiffAt ℝ ∞ (fun y => A y c b) x) (hP : P.SmoothOn U) :
    (leftMul A P).SmoothOn U := fun x hx =>
  ⟨fun c a => ContDiffAt.sum fun b _ => (hA x hx c b).mul ((hP x hx).1 b a),
   fun i c a => ContDiffAt.sum fun b _ => (hA x hx c b).mul ((hP x hx).2.1 i b a),
   fun i j c a => ContDiffAt.sum fun b _ => (hA x hx c b).mul ((hP x hx).2.2 i j b a)⟩

lemma smoothOn_pderivLeft {P : DiffOp2 n ι κ} {U : Set (Vec n)} (m : Fin n) (hP : P.SmoothOn U) :
    (pderivLeft m P).SmoothOn U := fun x hx => by
  refine ⟨fun b a => pderiv_contDiffAt m ((hP x hx).1 b a), fun i b a => ?_, fun i j b a => ?_⟩
  · have h_ite : ContDiffAt ℝ ∞ (fun y => if i = m then P.c0 y b a else 0) x := by
      split_ifs
      · exact (hP x hx).1 b a
      · exact contDiffAt_const
    exact h_ite.add (pderiv_contDiffAt m ((hP x hx).2.1 i b a))
  · dsimp only [pderivLeft]
    split_ifs
    · exact (hP x hx).2.1 j b a
    · exact contDiffAt_const

def sumFinset {α : Type*} (s : Finset α) (P : α → DiffOp2 n ι κ) : DiffOp2 n ι κ where
  c0 x b a := ∑ r ∈ s, (P r).c0 x b a
  c1 i x b a := ∑ r ∈ s, (P r).c1 i x b a
  c2 i j x b a := ∑ r ∈ s, (P r).c2 i j x b a

lemma apply_sumFinset [Fintype ι] {α : Type*} (s : Finset α) (P : α → DiffOp2 n ι κ)
    (u : Vec n → (ι → ℝ)) (x : Vec n) :
    (sumFinset s P).apply u x = ∑ r ∈ s, (P r).apply u x := by
  funext b
  unfold apply sumFinset
  simp only [Finset.sum_apply]
  have hterm : ∀ a : ι,
      (∑ r ∈ s, (P r).c0 x b a) * u x a +
      ∑ i : Fin n, (∑ r ∈ s, (P r).c1 i x b a) * pderiv i (fun y => u y a) x +
      ∑ i : Fin n, ∑ j : Fin n, (∑ r ∈ s, (P r).c2 i j x b a) *
        pderiv i (fun y => pderiv j (fun z => u z a) y) x =
      ∑ r ∈ s, ((P r).c0 x b a * u x a +
        ∑ i : Fin n, (P r).c1 i x b a * pderiv i (fun y => u y a) x +
        ∑ i : Fin n, ∑ j : Fin n, (P r).c2 i j x b a *
          pderiv i (fun y => pderiv j (fun z => u z a) y) x) := by
    intro a
    simp_rw [Finset.sum_mul, Finset.sum_add_distrib]
    congr 1
    · congr 1
      exact Finset.sum_comm
    · have h2 : ∀ i, ∑ j : Fin n, ∑ r ∈ s, (P r).c2 i j x b a *
          pderiv i (fun y => pderiv j (fun z => u z a) y) x =
          ∑ r ∈ s, ∑ j : Fin n, (P r).c2 i j x b a *
            pderiv i (fun y => pderiv j (fun z => u z a) y) x :=
        fun i => Finset.sum_comm
      simp_rw [h2]
      exact Finset.sum_comm
  simp_rw [hterm]
  exact Finset.sum_comm

lemma smoothOn_sumFinset {α : Type*} (s : Finset α) {P : α → DiffOp2 n ι κ} {U : Set (Vec n)}
    (hP : ∀ r ∈ s, (P r).SmoothOn U) : (sumFinset s P).SmoothOn U := fun x hx =>
  ⟨fun b a => ContDiffAt.sum fun r hr => (hP r hr x hx).1 b a,
   fun i b a => ContDiffAt.sum fun r hr => (hP r hr x hx).2.1 i b a,
   fun i j b a => ContDiffAt.sum fun r hr => (hP r hr x hx).2.2 i j b a⟩

end DiffOp2

def connCurv {σ : Type*} [Fintype σ] (M : Vec n → Fin n → Matrix σ σ ℝ)
    (x : Vec n) (m k : Fin n) : Matrix σ σ ℝ :=
  fun r c =>
    pderiv m (fun y => M y k r c) x -
    pderiv k (fun y => M y m r c) x +
    (M x k * M x m - M x m * M x k) r c

theorem prolongation_curv_identity {σ : Type*} [Fintype σ]
    {M : Vec n → Fin n → Matrix σ σ ℝ} {W : Vec n → (σ → ℝ)} {S : Vec n → Fin n → (σ → ℝ)}
    {x : Vec n}
    (hM : ∀ k r c, ContDiffAt ℝ ∞ (fun y => M y k r c) x)
    (hW : ∀ c, ContDiffAt ℝ ∞ (fun y => W y c) x)
    (hS : ∀ k r, ContDiffAt ℝ ∞ (fun y => S y k r) x)
    (heq : ∀ᶠ y in 𝓝 x, ∀ k r, pderiv k (fun z => W z r) y = (M y k *ᵥ W y) r + S y k r)
    (m k : Fin n) :
    connCurv M x m k *ᵥ W x =
      -(fun r => pderiv m (fun y => S y k r) x - pderiv k (fun y => S y m r) x +
        (M x k *ᵥ S x m) r - (M x m *ᵥ S x k) r) := by
  funext r
  have hstep : ∀ (a b : Fin n),
      pderiv a (fun y => pderiv b (fun z => W z r) y) x =
      (∑ c, pderiv a (fun y => M y b r c) x * W x c) +
      (∑ c, M x b r c * (∑ d, M x a c d * W x d + S x a c)) +
      pderiv a (fun y => S y b r) x := by
    intro a b
    have hnear : (fun y => pderiv b (fun z => W z r) y) =ᶠ[𝓝 x]
        fun y => (∑ c, M y b r c * W y c) + S y b r :=
      heq.mono fun y hy => hy b r
    rw [pderiv_congr a hnear,
      pderiv_add a
        (DifferentiableAt.fun_sum fun c _ =>
          ((hM b r c).differentiableAt (by simp)).fun_mul ((hW c).differentiableAt (by simp)))
        ((hS b r).differentiableAt (by simp)),
      pderiv_sum Finset.univ a fun c _ =>
        ((hM b r c).differentiableAt (by simp)).fun_mul ((hW c).differentiableAt (by simp))]
    have hmul : ∀ c, pderiv a (fun y => M y b r c * W y c) x =
        pderiv a (fun y => M y b r c) x * W x c + M x b r c * (∑ d, M x a c d * W x d + S x a c) := by
      intro c
      rw [pderiv_mul a ((hM b r c).differentiableAt (by simp)) ((hW c).differentiableAt (by simp)),
        heq.self_of_nhds a c]
      rfl
    simp_rw [hmul, Finset.sum_add_distrib]
  have hcomm : pderiv m (fun y => pderiv k (fun z => W z r) y) x =
      pderiv k (fun y => pderiv m (fun z => W z r) y) x :=
    pderiv_comm m k (hW r)
  rw [hstep m k, hstep k m] at hcomm

  have hMM : ∀ (a b : Fin n),
      ∑ c, M x b r c * (∑ d, M x a c d * W x d + S x a c) =
      (∑ d, (M x b * M x a) r d * W x d) + (M x b *ᵥ S x a) r := by
    intro a b
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [hMM m k, hMM k m] at hcomm
  simp only [connCurv, Matrix.mulVec, dotProduct, Matrix.sub_apply, Pi.neg_apply] at hcomm ⊢
  have hcurv_exp :
      ∑ c, (pderiv m (fun y => M y k r c) x - pderiv k (fun y => M y m r c) x +
        ((M x k * M x m) r c - (M x m * M x k) r c)) * W x c =
      (∑ c, pderiv m (fun y => M y k r c) x * W x c) -
      (∑ c, pderiv k (fun y => M y m r c) x * W x c) +
      (∑ c, (M x k * M x m) r c * W x c) -
      (∑ c, (M x m * M x k) r c * W x c) := by
    simp_rw [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  rw [hcurv_exp]
  linarith

def gramMatrix {ι σ : Type*} [Fintype ι] [Fintype σ]
    (F : ι → Matrix σ σ ℝ) : Matrix σ σ ℝ :=
  ∑ i : ι, (F i)ᵀ * F i

lemma gramMatrix_symm {ι σ : Type*} [Fintype ι] [Fintype σ]
    (F : ι → Matrix σ σ ℝ) : (gramMatrix F)ᵀ = gramMatrix F := by
  unfold gramMatrix
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

theorem gram_adjugate_recover {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    (F : ι → Matrix σ σ ℝ) (w : σ → ℝ) (hdet : (gramMatrix F).det ≠ 0) :
    ((gramMatrix F).det)⁻¹ •
      ((gramMatrix F).adjugate *ᵥ (∑ i : ι, (F i)ᵀ *ᵥ (F i *ᵥ w))) = w := by
  have hsum : ∑ i : ι, (F i)ᵀ *ᵥ (F i *ᵥ w) = gramMatrix F *ᵥ w := by
    funext r
    unfold gramMatrix
    simp only [Finset.sum_apply, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
      Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hsum, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    smul_smul, inv_mul_cancel₀ hdet, one_smul]

theorem gramMatrix_det_eq_zero_of_ker {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    (F : ι → Matrix σ σ ℝ) {w : σ → ℝ} (hw : w ≠ 0) (hker : ∀ i, F i *ᵥ w = 0) :
    (gramMatrix F).det = 0 := by
  by_contra hdet
  have hrec := gram_adjugate_recover F w hdet
  simp [hker] at hrec
  exact hw hrec.symm

lemma inv_mul_gramMatrix {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    (F : ι → Matrix σ σ ℝ) (hdet : (gramMatrix F).det ≠ 0) :
    ((gramMatrix F).det⁻¹ • (gramMatrix F).adjugate) * gramMatrix F = 1 := by
  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]

theorem transpose_left_inverse_integral {ι κ : Type*} [Fintype ι] [Fintype κ]
    {U : Set (Vec n)} (hU : IsOpen U)
    {Q : DiffOp2 n ι κ} (hQ : Q.SmoothOn U)
    {ξ : Vec n → (κ → ℝ)} (hξ : ∀ x ∈ U, ContDiffAt ℝ ∞ ξ x)
    {v : Vec n → (κ → ℝ)} {Lv : Vec n → (ι → ℝ)}
    (hLv_cd : ContDiff ℝ ∞ Lv) (hLv_cs : HasCompactSupport Lv) (hLv_supp : tsupport Lv ⊆ U)
    (hv_supp : tsupport v ⊆ U)
    (hleft : ∀ x ∈ U, Q.apply Lv x = v x) :
    ∫ x : Vec n, ∑ a : ι, Lv x a * Q.adj.apply ξ x a =
      ∫ x : Vec n, ∑ b : κ, v x b * ξ x b := by
  rw [← Q.adj_integral_on hU hQ hLv_cd hLv_cs hLv_supp hξ]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases hx : x ∈ U
  · rw [hleft x hx]
  · have hv0 : v x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (hv_supp hm)
    have hL0 : Lv =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport Lv).isOpen_compl.mem_nhds
        (fun hm => hx (hLv_supp hm))] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [Q.apply_eq_zero_of_eventuallyEq_zero hL0, hv0]

end Gromov.Physics
end
