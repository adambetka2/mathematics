module

public import Gromov.Physics.Obstruction.Residual

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Obstruction
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash Gromov.Physics.Shrinking

open Filter Topology

private lemma vanish (u : Test) {x : Vec 3} (hx : x ∉ unitBall) :
    field u =ᶠ[𝓝 x] 0 := by
  have he : x ∉ tsupport u.1 := fun hm => hx (CcInfB.tsupport_subset u hm)
  filter_upwards [(isClosed_tsupport u.1).isOpen_compl.mem_nhds he] with y hy
  rw [field, image_eq_zero_of_notMem_tsupport hy]
  rfl

private lemma deriv_vanish {T : Vec 3 → SMat 3} {x : Vec 3} (h : T =ᶠ[𝓝 x] 0)
    (a i j : Fin 3) : pderiv a (fun y => T y i j) x = 0 := by
  rw [pderiv_congr a (h.mono fun _ hy => congrFun (congrFun hy i) j)]
  exact pderiv_const a 0 x

theorem lin_vanish (A : Vec 3 → SMat 3) (h k : Test) {x : Vec 3} (hx : x ∉ unitBall) :
    linHamiltonian flatMetric A (field h) (field k) x = 0 ∧
    linMomentum flatMetric A (field h) (field k) x = 0 := by
  have hh := vanish h hx
  have hk := vanish k hx
  have he (a b i j : Fin 3) :
      pderiv a (fun y => pderiv b (fun z => field h z i j) y) x = 0 := by
    refine (pderiv_congr a ?_).trans (pderiv_const a 0 x)
    filter_upwards [eventually_eventually_nhds.mpr hh] with y hy
    exact deriv_vanish hy b i j
  constructor
  · simp [linHamiltonian, ScalarCurvature.linScalar, innerMat_flat, covDeriv3_flat,
      covDerivMat_flat, he, hh.self_of_nhds, hk.self_of_nhds]
  · funext j
    simp [linMomentum, covDerivMat_flat, deriv_vanish hh, deriv_vanish hk, hh.self_of_nhds]

private lemma field_smooth (h : Test) : ContDiff ℝ ∞ (field h) :=
  Sym2Tensor.toSMatCLM.contDiff.comp (CcInfB.contDiff h)

private lemma field_compact (h : Test) : HasCompactSupport (field h) :=
  (CcInfB.hasCompactSupport h).comp_left Sym2Tensor.toSMatCLM.map_zero

theorem ball_green (A : Vec 3 → SMat 3) (ha : ContDiff ℝ ∞ A)
    (hs : ∀ x, IsSymm (A x)) (h k : Test) (N : Vec 3 → ℝ) (V : Vec 3 → Vec 3)
    (hn : ContDiff ℝ ∞ N) (hv : ContDiff ℝ ∞ V) :
    (∫ x in unitBall, (linHamiltonian flatMetric A (field h) (field k) x * N x +
      euclInner (linMomentum flatMetric A (field h) (field k) x) (V x))) =
    ∫ x in unitBall, ((∑ i, ∑ j, field h x i j * adjEinsteinH flatMetric A N V x i j) +
      (∑ i, ∑ j, field k x i j * adjEinsteinK flatMetric A N V x i j)) := by
  have he := einstein_formal_adjoint flatMetric_isMetric ha hs (field_smooth h)
    (fun x => (h.1 x).symm) (field_smooth k) (fun x => (k.1 x).symm) hn hv
    (.inl ⟨field_compact h,field_compact k⟩)
  simp only [volDensity_flat, mul_one, innerVec_flat, innerMat_flat] at he
  rw [← integral_indicator unitBall_measurableSet, ← integral_indicator unitBall_measurableSet]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    (he.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)))
  · by_cases hx : x ∈ unitBall
    · exact Set.indicator_of_mem hx _
    · obtain ⟨h₁,h₂⟩ := lin_vanish A h k hx
      simp [hx,h₁,h₂,euclInner]
  · by_cases hx : x ∈ unitBall
    · simp only [Set.indicator_of_mem hx]
    · simp [hx, (vanish h hx).self_of_nhds,(vanish k hx).self_of_nhds]

theorem extension (t : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) :
    ∃ A : Vec 3 → SMat 3, ContDiff ℝ ∞ A ∧ (∀ x, IsSymm (A x)) ∧ Agrees (L t r) A ∧
      ∀ x ∈ unitBall, adjEinstein flatMetric A (lapse t r) (shift r) x =
        r^3 • (alpha t r x, beta t r x) := by
  have h₁ : (0:ℝ) < 1/2 := by norm_num
  have h₂ : (1:ℝ)/2 < 3/4 := by norm_num
  let G := vacK3Global (1/2) (3/4) h₁ h₂ t
  let A (x : Vec 3) := r • G (r • x)
  obtain ⟨hg,hs,hh,_⟩ := vacK3Global_properties h₁ h₂ (by norm_num) t
  have hb : |r| ≤ 1/2 := by rwa [abs_of_pos hr]
  have he {x : Vec 3} (hx : x ∈ unitBall) : A =ᶠ[𝓝 x] second t r := by
    filter_upwards [unitBall_isOpen.mem_nhds hx] with y hy
    exact congrArg (r • ·) (hh _ (Metric.ball_subset_closedBall (chart_ball hr hr' hy)))
  have hd {x : Vec 3} (hx : x ∈ unitBall) (a i j : Fin 3) :
      pderiv a (fun y => A y i j) x = r^2*(bg t r x).2 a i j := by
    refine (pderiv_congr a ((he hx).mono fun _ hy => congrFun (congrFun hy i) j)).trans ?_
    exact second_pderiv t hb (unitBall_subset_closedBallE_one hx) a i j
  refine ⟨A, (contDiff_const (c := r)).smul (hg.comp (by fun_prop : ContDiff ℝ ∞ (fun x : Vec 3 => r • x))),
    fun x i j => congrArg (r * ·) (hs (r • x) i j), ?_, fun x hx => ?_⟩
  · exact weak_agrees (bg_continuous t hb)
      (fun x hx i j => congrFun (congrFun (he hx).self_of_nhds i) j) (fun x hx => hd hx)
  · exact adjoint_factor r t (in_chart hb (unitBall_subset_closedBallE_one hx))
      (he hx).self_of_nhds (hd hx)

theorem probe_on_test {t r : ℝ} (ht : |t| ≤ 1) (hr : 0 < r) (hr' : r ≤ 1/2) (h k : Test) :
    probe t r (L t r (test h k)) = r^3 * residual t r (test h k) := by
  obtain ⟨A,ha,hs,agr,hadj⟩ := extension t hr hr'
  have hb : |r| ≤ 1/2 := by rwa [abs_of_pos hr]
  rw [probe_integral t r (J := linMomentum flatMetric A (field h) (field k))
      (agr h k).1 (agr h k).2, ball_green A ha hs h k _ _ (lapse_smooth t r) (shift_smooth r),
      residual_integral ht hb, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem unitBall_measurableSet] with x hx
  have h₁ : adjEinsteinH flatMetric A (lapse t r) (shift r) x = r^3 • alpha t r x :=
    congrArg Prod.fst (hadj x hx)
  have h₂ : adjEinsteinK flatMetric A (lapse t r) (shift r) x = r^3 • beta t r x :=
    congrArg Prod.snd (hadj x hx)
  simp only [h₁,h₂,Pi.smul_apply,smul_eq_mul,mul_add,mul_sum,mul_left_comm _ (r^3)]

theorem weak_pairing {t r : ℝ} (ht : |t| ≤ 1) (hr : 0 < r) (hr' : r ≤ 1/2) (v : X) :
    probe t r (L t r v) = r^3 * residual t r v := by
  have hd : DenseRange (fun p : Test × Test => test p.1 p.2) :=
    (denseRange_embedH02 (V := Sym2Tensor)).prodMap (denseRange_embedH01 (V := Sym2Tensor))
  have he : (probe t r ∘ L t r) ∘ (fun p : Test × Test => test p.1 p.2) =
      (fun z => r^3 * residual t r z) ∘ (fun p : Test × Test => test p.1 p.2) :=
    funext fun p => probe_on_test ht hr hr' p.1 p.2
  exact congrFun (hd.equalizer ((probe t r).continuous.comp (L t r).continuous)
    (continuous_const.mul (residual t r).continuous) he) v

end Gromov.Physics.Obstruction
