import ShiftRates

/-!
# Compact words are total in each published phase

Truncate each test by the same real smooth cutoff. Convergence of
the squared norms uses only one compactly supported product cutoff
in the joint Schwartz topology. Induction uses the W1 adjoint.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace YMMassGap.Shift.OpenAI.Ward

open TubeWave Charge


open SchwartzMap
open scoped ContDiff ComplexConjugate

def tap : ContDiffBump (0 : Spacetime) := ⟨1,2,one_pos,one_lt_two⟩

def net (n : ℕ) (x : Points n) := ∏ i, tap (x i)

theorem net_smooth (n : ℕ) : ContDiff ℝ ∞ (net n) := by
  unfold net
  exact contDiff_prod (f:=fun i (x : Points n) => tap (x i)) fun i _ =>
    tap.contDiff.comp (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin n => Spacetime) i).contDiff

theorem net_one (n : ℕ) : net n =ᶠ[𝓝 0] 1 := by
  have h : ∀ᶠ x : Points n in 𝓝 0, ∀ i, tap (x i) = 1 := by
    refine eventually_all.mpr fun i => ?_
    have c := (PiLp.continuous_apply 2 (fun _ : Fin n => Spacetime) i).continuousAt
      (x:=(0 : Points n))
    exact c.tendsto.eventually tap.eventuallyEq_one
  filter_upwards [h] with x hx
  simp [net,hx]

theorem net_support (n : ℕ) : HasCompactSupport (net n) := by
  let V := fun _ : Fin n => tsupport tap
  have c := isCompact_univ_pi (s:=V) (fun _ => tap.hasCompactSupport.isCompact)
  refine HasCompactSupport.of_support_subset_isCompact
    (c.image (PiLp.continuous_toLp 2 _)) ?_
  intro x hx
  refine ⟨x.ofLp,?_,rfl⟩
  intro i _
  by_contra hn
  apply hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hn)

def trim (t : ℝ) (f : TestFunction) := smulLeftCLM ℂ (fun x => tap (t • x)) f

theorem trim_val {t : ℝ} (ht : t ≠ 0) (f : TestFunction) (x : Spacetime) :
    trim t f x = tap (t • x) • f x := by
  have d := (tap.hasCompactSupport.comp_smul ht).hasTemperateGrowth
    (tap.contDiff.comp (contDiff_const_smul _))
  rw [trim,smulLeftCLM_apply d]

theorem trim_conj {t : ℝ} (ht : t ≠ 0) (f : TestFunction) :
    trim t (conjugateTest f) = conjugateTest (trim t f) := by
  ext x
  change trim t (conjugateTest f) x = conj (trim t f x)
  rw [trim_val ht,trim_val ht,Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal]
  rfl

def patch {L : FieldLabels} (t : ℝ) (a : Letter L) : Letter L :=
  (a.1,trim t a.2)

theorem patch_compact {L : FieldLabels} {t : ℝ} (ht : t ≠ 0) (w : Word L) :
    compact (w.map (patch t)) := by
  intro a ha
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  change HasCompactSupport ⇑(trim t x.2)
  rw [funext (trim_val ht x.2)]
  exact (tap.hasCompactSupport.comp_smul ht).smul_right

theorem patch_adj {H : HilbertSpace} {L : FieldLabels} (A : WightmanTheory H L)
    {t : ℝ} (ht : t ≠ 0) (w : Word L) :
    (adj A w).map (patch t) = adj A (w.map (patch t)) := by
  simp only [adj,List.map_reverse,List.map_map]
  apply congrArg List.reverse
  apply List.map_congr_left
  intro a _
  simp [patch,trim_conj ht]

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    (P : PhaseSource T χ H A)

theorem joint_patch {n : ℕ} (a : Fin n → Letter T.labels) (f : JointTest n)
    (hf : ∀ x, f x = Hierarchy.tensorTest (fun i => (a i).2) x) {t : ℝ} (ht : t ≠ 0) :
    P.surface n (fun i => (a i).1) (smulLeftCLM ℂ (fun x => net n (t • x)) f) =
      A.fields.vacuumExpectation (fun i => (a i).1) (fun i => trim t (a i).2) := by
  obtain ⟨y,hy,eq⟩ := P.tensor n (fun i => (a i).1) (fun i => trim t (a i).2)
  have e : smulLeftCLM ℂ (fun x => net n (t • x)) f = y := by
    ext x
    have d := ((net_support n).comp_smul ht).hasTemperateGrowth
      ((net_smooth n).comp (contDiff_const_smul _))
    rw [smulLeftCLM_apply d,hy]
    simp only [hf,Hierarchy.tensorTest,trim_val ht,Complex.real_smul,Finset.prod_mul_distrib,
      net,Complex.ofReal_prod,PiLp.smul_apply]
  rw [e,eq]

include P in
theorem patch_vac (w : Word T.labels) :
    Tendsto (fun t => ⟪A.fields.vacuum.val,vec A (w.map (patch t))⟫_ℂ)
      (𝓝[≠] (0:ℝ)) (𝓝 ⟪A.fields.vacuum.val,vec A w⟫_ℂ) := by
  let n := w.length
  let a := w.get
  obtain ⟨f,hf,eq⟩ := P.tensor n (fun i => (a i).1) (fun i => (a i).2)
  have l := (P.surface n (fun i => (a i).1)).continuous.continuousAt.tendsto.comp
    (tendsto_smulLeftCLM_comp_smul (net_smooth n) (net_support n) (net_one n) f)
  have id : List.ofFn a = w := List.ofFn_get _
  change P.surface n (fun i => (a i).1) f =
    ⟪A.fields.vacuum.val,vec A (List.ofFn a)⟫_ℂ at eq
  rw [id] at eq
  rw [← eq]
  apply (l.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Function.comp_apply,joint_patch P a f hf ht]
  change ⟪A.fields.vacuum.val,vec A (List.ofFn (patch t ∘ a))⟫_ℂ = _
  rw [← List.map_ofFn,id]

theorem real_self {B : HilbertSpace} (x : B.carrier) : (⟪x,x⟫_ℂ).re = ‖x‖^2 :=
  inner_self_eq_norm_sq (𝕜:=ℂ) x

include P in
theorem patch_norm (w : Word T.labels) :
    Tendsto (fun t => ‖vec A (w.map (patch t))‖^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (‖vec A w‖^2)) := by
  have v := patch_vac P (adj A w ++ w)
  unfold vec at v ⊢
  rw [adj_pair A P.axioms.w1] at v
  have r := (Complex.continuous_re.tendsto _).comp v
  rw [real_self] at r
  apply r.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply,List.map_append,patch_adj A ht,adj_pair A P.axioms.w1,
    real_self]

include P in
theorem patch_limit (w : Word T.labels) :
    Tendsto (fun t => vec A (w.map (patch t))) (𝓝[≠] (0:ℝ)) (𝓝 (vec A w)) := by
  induction w with
  | nil => exact tendsto_const_nhds
  | cons a w ih =>
    let v := A.fields.vector (a::w)
    have c : Continuous (left A a.1 v) :=
      (P.axioms.w1.domain.tempered _ _).comp conjugateTest.continuous
    have d := (tendsto_smulLeftCLM_comp_smul tap.contDiff tap.hasCompactSupport
      tap.eventuallyEq_one a.2).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
    have s := (c.continuousAt.tendsto.comp d).inner (𝕜:=ℂ) ih
    have pair : Tendsto (fun t => ⟪v.val,vec A ((a::w).map (patch t))⟫_ℂ)
        (𝓝[≠] (0:ℝ)) (𝓝 ⟪v.val,v.val⟫_ℂ) := by
      unfold vec at s
      rw [swap A P.axioms.w1] at s
      apply s.congr'
      filter_upwards with t
      exact swap A P.axioms.w1 _ _ _ _
    have r := (Complex.continuous_re.tendsto _).comp pair
    have e := ((patch_norm P (a::w)).sub (r.const_mul 2)).add_const (‖v.val‖^2)
    have u : Tendsto (fun t => ‖v.val - vec A ((a::w).map (patch t))‖^2)
        (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      have z : ‖vec A (a::w)‖^2 - 2*(⟪v.val,v.val⟫_ℂ).re + ‖v.val‖^2 = 0 := by
        change ‖v.val‖^2 - _ + _ = 0
        rw [real_self]
        ring
      rw [z] at e
      apply e.congr'
      filter_upwards with t
      rw [@norm_sub_sq ℂ,Function.comp_apply]
      simp only [RCLike.re_to_complex]
      ring
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := u.sqrt
    rw [Real.sqrt_zero] at h
    apply h.congr'
    filter_upwards with t
    rw [Real.sqrt_sq (norm_nonneg _),norm_sub_rev]
    rfl

include P in
theorem rate_exclusion {M : ℝ} (hm : 0 < M)
    (rate : ∀ w : Word T.labels, compact w → SpatialRate A M (dvec A (clock 1) w)) :
    A.energyMomentum.projection (time ⁻¹' Ioo 0 (M/2)) = 0 := by
  have dense := P.axioms.w1.domain.denseDomain
  rw [P.axioms.w1.domain.cyclicVacuum] at dense
  apply projection_zero A P.axioms.w0 (z:=1) zero_lt_one dense
  rintro _ ⟨w,rfl⟩
  let S := time ⁻¹' Ioo 0 (M/2)
  let R := (A.energyMomentum.projection S).comp (diff A 1)
  rw [Measure.map_apply ct.measurable measurableSet_Ioo,
    meas_kill A (measurableSet_Ioo.preimage ct.measurable)]
  change R (vec A w) = 0
  apply tendsto_nhds_unique ((R.continuous.tendsto _).comp (patch_limit P w))
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (derivative_step P hm rate _ (patch_compact ht w)).symm

end YMMassGap.Shift.OpenAI.Ward
