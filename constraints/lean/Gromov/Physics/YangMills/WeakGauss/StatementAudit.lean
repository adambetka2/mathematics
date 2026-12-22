import Gromov.Physics.YangMills.WeakGauss.Statement

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology RealInnerProductSpace
open Filter Topology Set MeasureTheory
open Gromov.Physics Gromov.Physics.YangMills Gromov.Physics.Einstein.FlatCorrection
open Gromov.Physics.YangMills.WeakGauss

namespace WeakGaussStatementAudit

theorem unitBall_matches_mathlib_euclidean_ball (x : Vec 3) :
    x ∈ unitBall ↔ toE3 x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  mem_unitBall_iff_toE3 x

theorem unitBall_ne_linfty_cube :
    let p : Vec 3 := ![3 / 4, 3 / 4, 0]
    p ∈ Metric.ball (0 : Vec 3) 1 ∧ p ∉ unitBall := by
  intro p
  constructor
  · rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff one_pos]
    intro i
    fin_cases i <;> norm_num [p]
  · simp only [unitBall, mem_ofPred_eq, euclNormSq, Fin.sum_univ_three, p]
    norm_num

theorem ymGauss_zero_sign_witness :
    let E : YMField 3 3 := fun x i => if i = 0 then x 0 • eVec 0 else 0
    ymGauss su2 0 E 0 = -eVec 0 := by
  intro E
  rw [ymGauss_zero_eq, Fin.sum_univ_three]
  have h0 : pderiv 0 (fun y : Vec 3 => E y 0) 0 = eVec 0 := by
    have hfun : (fun y : Vec 3 => E y 0) = fun y => y 0 • eVec 0 := by
      funext y; simp [E]
    rw [hfun]
    have hsm := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (0 : Fin 3)).hasFDerivAt (x := (0 : Vec 3))).smul_const (eVec (0 : Fin 3))).fderiv
    change fderiv ℝ (fun y : Vec 3 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (0 : Fin 3) y • eVec 0) 0 (eVec 0) = eVec 0
    rw [hsm]
    simp [eVec]
  have h1 : pderiv 1 (fun y : Vec 3 => E y 1) 0 = 0 := by
    have hfun : (fun y : Vec 3 => E y 1) = fun _ => 0 := by funext y; simp [E]
    rw [hfun, pderiv_const]
  have h2 : pderiv 2 (fun y : Vec 3 => E y 2) 0 = 0 := by
    have hfun : (fun y : Vec 3 => E y 2) = fun _ => 0 := by funext y; simp [E]
    rw [hfun, pderiv_const]
  rw [h0, h1, h2, add_zero, add_zero]

theorem ymGauss_nearFlat_sign_witness (ε : ℝ) :
    let E : YMField 3 3 := fun _ i => if i = 1 then eVec 1 else 0
    let p : Vec 3 := ![1, 0, 0]
    ymGauss su2 (nearFlatConn stdAxis1 stdAxis2 ε) E p = (-ε) • eVec 2 := by
  intro E p
  rw [ymGauss_nearFlatConn_eq, ymGauss_zero_eq]
  have hconst : ∀ i : Fin 3, pderiv i (fun y : Vec 3 => E y i) p = 0 := fun i => pderiv_const i _ p
  simp only [hconst, Finset.sum_const_zero, neg_zero, zero_add]
  funext a
  fin_cases a <;> simp [E, p, stdAxis1, stdAxis2, su2, su2Bracket, eVec]

theorem nearFlatConn_curvature_audit (e₁ e₂ : Vec 3) (ε : ℝ) (x : Vec 3) :
    ymCurvature su2 (nearFlatConn e₁ e₂ ε) x 0 1 = ε • e₁ ∧
    ymCurvature su2 (nearFlatConn e₁ e₂ ε) x 0 2 = ε • e₂ ∧
    ymCurvature su2 (nearFlatConn e₁ e₂ ε) x 1 2 = (ε * x 0) ^ 2 • su2.bracket e₁ e₂ := by
  have hd : ∀ (k : Fin 3) (v : Vec 3),
      pderiv k (fun y : Vec 3 => (ε * y 0) • v) x = if k = 0 then ε • v else 0 := fun k v => by
    have hsm := ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (0 : Fin 3)).hasFDerivAt (x := x)).const_mul ε).smul_const v).fderiv
    change fderiv ℝ (fun y : Vec 3 => (ε * ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (0 : Fin 3) y) • v) x (eVec k) = _
    rw [hsm]
    by_cases hk : k = 0
    · subst hk; simp [eVec]
    · simp [hk, eVec]
  have h1eq : (fun y : Vec 3 => nearFlatConn e₁ e₂ ε y 1) = fun y => (ε * y 0) • e₁ := by
    funext y; simp [nearFlatConn, nearFlatUnitConn, mul_smul]
  have h2eq : (fun y : Vec 3 => nearFlatConn e₁ e₂ ε y 2) = fun y => (ε * y 0) • e₂ := by
    funext y; simp [nearFlatConn, nearFlatUnitConn, mul_smul]
  have h0eq : (fun y : Vec 3 => nearFlatConn e₁ e₂ ε y 0) = fun _ => 0 := by
    funext y; simp [nearFlatConn, nearFlatUnitConn]
  refine ⟨?_, ?_, ?_⟩
  · unfold ymCurvature
    rw [h1eq, h0eq, hd 0 e₁, pderiv_const]
    simp [nearFlatConn, nearFlatUnitConn, su2.bracket_zero_left]
  · unfold ymCurvature
    rw [h2eq, h0eq, hd 0 e₂, pderiv_const]
    simp [nearFlatConn, nearFlatUnitConn, su2.bracket_zero_left]
  · unfold ymCurvature
    rw [h2eq, h1eq, hd 1 e₂, hd 2 e₁]
    simp only [Fin.reduceEq, ↓reduceIte, sub_self, zero_add]
    simp only [nearFlatConn, nearFlatUnitConn, su2.bracket_smul_left, su2.bracket_smul_right, smul_smul]
    congr 1; ring

theorem linearIndependent_iff_su2Bracket_ne_zero (e₁ e₂ : Vec 3) :
    LinearIndependent ℝ ![e₁, e₂] ↔ su2.bracket e₁ e₂ ≠ 0 := by
  have hlag : euclNormSq (su2.bracket e₁ e₂) + (euclInner e₁ e₂) ^ 2 =
      euclNormSq e₁ * euclNormSq e₂ := by
    unfold euclNormSq euclInner su2
    simp only [Fin.sum_univ_three, su2Bracket]
    ring
  constructor
  · intro hli hzero
    rw [Fintype.linearIndependent_iff] at hli
    have he1_ne : e₁ ≠ 0 := by
      intro h0
      have hc := hli ![1, 0] (by simp [Fin.sum_univ_two, h0])
      have h10 := hc 0
      norm_num at h10
    have hnorm1 : 0 < euclNormSq e₁ := by
      rw [euclNormSq_eq_euclInner]
      exact euclInner_self_pos he1_ne
    have hsq0 : euclNormSq (su2.bracket e₁ e₂) = 0 := by simp [hzero, euclNormSq]
    rw [hsq0, zero_add] at hlag

    let a : ℝ := euclInner e₁ e₂
    let b : ℝ := -euclNormSq e₁
    have hcomb : a • e₁ + b • e₂ = 0 := by
      have hv_norm : euclNormSq (a • e₁ + b • e₂) = 0 := by
        have hexp : euclNormSq (a • e₁ + b • e₂) =
            a ^ 2 * euclNormSq e₁ + 2 * a * b * euclInner e₁ e₂ + b ^ 2 * euclNormSq e₂ := by
          unfold euclNormSq euclInner
          simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hexp]
        dsimp only [a, b]
        nlinarith [hlag]
      by_contra hne
      have hpos : 0 < euclNormSq (a • e₁ + b • e₂) := by
        rw [euclNormSq_eq_euclInner]; exact euclInner_self_pos hne
      linarith
    have hc := hli ![a, b] (by simpa [Fin.sum_univ_two] using hcomb)
    have hb0 : b = 0 := hc 1
    dsimp only [b] at hb0
    linarith
  · intro hne
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hbr1 : c 1 • su2.bracket e₁ e₂ = 0 := by
      have h := congrArg (su2.bracket e₁) hc
      rw [su2.bracket_add_right, su2.bracket_smul_right, su2.bracket_smul_right,
        su2.bracket_self, smul_zero, zero_add, su2.bracket_zero_right] at h
      exact h
    have hc1 : c 1 = 0 := (smul_eq_zero.mp hbr1).resolve_right hne
    have hbr0 : c 0 • su2.bracket e₁ e₂ = 0 := by
      have h := congrArg (fun v => su2.bracket v e₂) hc
      rw [su2.bracket_add_left, su2.bracket_smul_left, su2.bracket_smul_left,
        su2.bracket_self, smul_zero, add_zero, su2.bracket_zero_left] at h
      exact h
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hbr0).resolve_right hne
    intro i; fin_cases i <;> assumption

theorem stdAxes_independent :
    su2.bracket stdAxis1 stdAxis2 = eVec 2 ∧
    su2.bracket stdAxis1 stdAxis2 ≠ 0 ∧
    LinearIndependent ℝ ![stdAxis1, stdAxis2] := by
  have hbr : su2.bracket stdAxis1 stdAxis2 = eVec 2 := by
    funext a; fin_cases a <;> simp [stdAxis1, stdAxis2, su2, su2Bracket, eVec]
  have hne : su2.bracket stdAxis1 stdAxis2 ≠ 0 := by
    rw [hbr]
    intro h0
    have := congrFun h0 2
    simp [eVec] at this
  exact ⟨hbr, hne, (linearIndependent_iff_su2Bracket_ne_zero _ _).mpr hne⟩

theorem colorBumps_audit :
    (∀ a : Fin 3, tsupport (colorBumpCcInf a).1 ⊆ closedBallE (1 / 2) ∧
      tsupport (colorBumpCcInf a).1 ⊆ unitBall ∧ colorBumpL2 a ≠ 0) ∧
    (∀ a b : Fin 3, colorCharge b (colorBumpL2 a) = if a = b then 1 else 0) ∧
    projCharge.comp projCharge = projCharge ∧
    (∀ ρ : L2B EuclVec, totalCharge (ρ - projCharge ρ) = 0) ∧
    Module.finrank ℝ FlatColorKernelL2 = 3 := by
  refine ⟨fun a => ⟨?_, (colorBumpCcInf a).2.2.2, ?_⟩, colorCharge_colorBumpL2,
    projCharge_idempotent, totalCharge_sub_projCharge, finrank_flatColorKernelL2⟩
  · exact (tsupport_smul_subset_left bumpEta (fun _ => toE3 (eVec a))).trans bumpEta_tsupport_subset
  · intro h0
    have h1 := colorCharge_colorBumpL2 a a
    rw [h0, map_zero] at h1
    simp at h1

theorem homNorm_ne_norm_YM1Form :
    ∃ E : H01 YM1Form, H01.homNorm E ≠ ‖E‖ := by
  let f : CcInfB YM1Form :=
    ⟨fun x => YM1Form.singleCLM 0 (bumpEta x • toE3 (eVec 0)),
     (YM1Form.singleCLM 0).contDiff.comp (bumpEta_contDiff.smul contDiff_const),
     (bumpEta_hasCompactSupport.smul_right).comp_left (YM1Form.singleCLM 0).map_zero,
     by
       refine Subset.trans ?_ bumpEta_tsupport_subset_unitBall
       exact closure_minimal (fun x hx => subset_closure fun h0 => hx (by simp [h0])) isClosed_closure⟩
  refine ⟨embedH01 f, ?_⟩
  intro heq
  have hsq : (H01.homNorm (embedH01 f)) ^ 2 = ‖(embedH01 f).1‖ ^ 2 := by
    change (H01.homNorm (embedH01 f)) ^ 2 = ‖embedH01 f‖ ^ 2
    rw [heq]
  have h1 : ‖(embedH01 f).1‖ ^ 2 =
      ‖(embedH01 f).1.val‖ ^ 2 + (H01.homNorm (embedH01 f)) ^ 2 :=
    H1Space.norm_sq_eq_val_add_homNorm (embedH01 f).1
  have hval0 : ‖(embedH01 f).1.val‖ = 0 := by
    have : ‖(embedH01 f).1.val‖ ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp this
  have hemb0 : embedL2R3 f = 0 := norm_eq_zero.mp hval0
  have hae0 : f.1 =ᵐ[volume] (0 : Vec 3 → YM1Form) :=
    (embedL2R3_coeFn f).symm.trans (by rw [hemb0]; exact Lp.coeFn_zero YM1Form 2 volume)
  have hcomp0 : (fun x : Vec 3 => bumpEta x) =ᵐ[volume] (0 : Vec 3 → ℝ) :=
    hae0.mono fun x hx => by
      have := congrArg (fun u : YM1Form => (u.comp 0) 0) hx
      simpa [f, YM1Form.singleCLM_comp, eVec] using this
  have hint0 : ∫ x : Vec 3, bumpEta x = 0 := by
    rw [integral_congr_ae hcomp0]; simp
  linarith [bumpEta_integral]

def zeroMeanWitnessCcInf : CcInfB EuclVec :=
  ⟨fun x => pderiv 0 bumpEta x • toE3 (eVec 0),
   (pderiv_contDiff 0 bumpEta_contDiff).smul contDiff_const,
   (hasCompactSupport_pderiv 0 bumpEta_hasCompactSupport).smul_right,
   (tsupport_smul_subset_left (pderiv 0 bumpEta) (fun _ => toE3 (eVec 0))).trans
     ((pderiv_bumpEta_tsupport_subset 0).trans (closedBallE_subset_unitBall (by norm_num)))⟩

def zeroMeanWitnessL2 : L2B EuclVec := embedL2B zeroMeanWitnessCcInf

theorem zeroMeanWitness_properties :
    zeroMeanWitnessL2 ≠ 0 ∧ totalCharge zeroMeanWitnessL2 = 0 := by
  constructor
  · intro h0
    change embedL2B zeroMeanWitnessCcInf = 0 at h0
    have hae : (fun x : Vec 3 => pderiv 0 bumpEta x • toE3 (eVec 0)) =ᵐ[volume.restrict unitBall]
        (0 : Vec 3 → EuclVec) :=
      (embedL2B_coeFn zeroMeanWitnessCcInf).symm.trans
        (by rw [h0]; exact Lp.coeFn_zero EuclVec 2 (volume.restrict unitBall))
    have hpt : ∀ x ∈ unitBall, pderiv 0 bumpEta x = 0 := fun x hx => by
      have hcont : Continuous (fun y : Vec 3 => pderiv 0 bumpEta y • toE3 (eVec 0)) :=
        (pderiv_contDiff 0 bumpEta_contDiff).continuous.smul continuous_const
      have heq := Measure.eqOn_open_of_ae_eq hae unitBall_isOpen hcont.continuousOn continuousOn_const hx
      have := congrArg (fun v : EuclVec => v 0) heq
      simpa [eVec] using this
    have hall : ∀ x : Vec 3, pderiv 0 bumpEta x = 0 := fun x => by
      by_cases hm : x ∈ unitBall
      · exact hpt x hm
      · exact image_eq_zero_of_notMem_tsupport fun h =>
          hm ((pderiv_bumpEta_tsupport_subset 0).trans (closedBallE_subset_unitBall (by norm_num)) h)
    have h1 := integral_mul_pderiv_bumpEta (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0) 0
    simp only [hall, mul_zero, integral_zero, pderiv_coord, ↓reduceIte, one_mul, bumpEta_integral] at h1
    norm_num at h1
  · rw [totalCharge_eq_zero_iff]
    intro a
    rw [colorCharge_eq_integral]
    have h1 : ∫ x in unitBall, (zeroMeanWitnessL2 : Vec 3 → EuclVec) x a =
        ∫ x : Vec 3, pderiv 0 bumpEta x * (if a = 0 then (1 : ℝ) else 0) := by
      rw [← integral_indicator unitBall_measurableSet]
      refine integral_congr_ae ?_
      have he := (ae_restrict_iff' unitBall_measurableSet).mp (embedL2B_coeFn zeroMeanWitnessCcInf)
      filter_upwards [he] with x hx
      by_cases hm : x ∈ unitBall
      · rw [Set.indicator_of_mem hm]
        change ((embedL2B zeroMeanWitnessCcInf : Vec 3 → EuclVec) x) a = _
        rw [hx hm]
        simp [zeroMeanWitnessCcInf, eVec, Pi.single_apply]
      · rw [Set.indicator_of_notMem hm]
        have hz : pderiv 0 bumpEta x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
          hm ((pderiv_bumpEta_tsupport_subset 0).trans (closedBallE_subset_unitBall (by norm_num)) h)
        simp [hz]
    rw [h1]
    by_cases ha : a = 0
    · subst ha
      simpa using integral_pderiv_eq_zero 0 bumpEta_contDiff bumpEta_hasCompactSupport
    · simp [ha]

theorem chargedWitness_properties :
    colorBumpL2 0 ≠ 0 ∧ totalCharge (colorBumpL2 0) = toE3 (eVec 0) ∧
    ‖totalCharge (colorBumpL2 0)‖ = 1 := by
  have htc : totalCharge (colorBumpL2 0) = toE3 (eVec 0) := by
    ext a
    rw [totalCharge_coord, colorCharge_colorBumpL2]
    by_cases ha : a = 0
    · subst ha; simp [eVec]
    · have h0a : (0 : Fin 3) ≠ a := Ne.symm ha
      simp [ha, h0a, eVec]
  have hnorm : ‖toE3 (eVec 0)‖ = 1 := by
    rw [norm_toE3, euclNorm, euclNormSq]; simp [eVec, Pi.single_apply]
  refine ⟨(colorBumps_audit.1 0).2.2, htc, by rw [htc, hnorm]⟩

theorem flatGaussTarget_nonvacuous (h : FlatGaussTarget) :
    ∃ E : H01 YM1Form, E ≠ 0 ∧ weakNegDiv E = zeroExt zeroMeanWitnessL2 ∧ SupportedInB E.1.val := by
  obtain ⟨S_div, _, _, _, _, _, _, hS, _, _, _⟩ := h
  have hsol := (hS zeroMeanWitnessL2).1
  have hp : projCharge zeroMeanWitnessL2 = 0 :=
    (projCharge_eq_zero_iff _).mpr zeroMeanWitness_properties.2
  rw [hp, sub_zero] at hsol
  refine ⟨S_div zeroMeanWitnessL2, ?_, hsol, (hS zeroMeanWitnessL2).2.2.1⟩
  intro h0
  rw [h0, map_zero] at hsol
  exact zeroMeanWitness_properties.1 (zeroExt.injective (by simpa using hsol.symm))

theorem nearFlatTarget_implies_fixed_source_cost (e₁ e₂ : Vec 3)
    (h : NearFlatGaussCostTarget e₁ e₂) :
    ∃ ε₀ > (0 : ℝ), ∃ D > (0 : ℝ), ∃ d > (0 : ℝ),
      ∀ ε : ℝ, 0 < |ε| → |ε| ≤ ε₀ →
        (∃ E : H01 YM1Form, weakGauss e₁ e₂ ε E = colorBumpL2 0 ∧ |ε| * ‖E‖ ≤ D) ∧
        (∀ E : H01 YM1Form, weakGauss e₁ e₂ ε E = colorBumpL2 0 → d ≤ |ε| * ‖E‖) := by
  obtain ⟨_, R, ε₀, C_unif, C_ch, c_low, hε₀, _, _, _, _, _, hfixed, _, _, _⟩ := h
  have hne : totalCharge (colorBumpL2 0) ≠ 0 := by
    intro h0
    have hn := chargedWitness_properties.2.2
    rw [h0, norm_zero] at hn
    norm_num at hn
  obtain ⟨⟨D, hD, hup⟩, ⟨d, hd, hlo⟩⟩ := hfixed (colorBumpL2 0) hne
  exact ⟨ε₀, hε₀, D, hD, d, hd, fun ε hpos hle => ⟨hup ε hpos hle, hlo ε hpos⟩⟩

theorem dependentAxes_parallel_section (ε : ℝ) (x : Vec 3) (i : Fin 3) :
    ymCovDeriv su2 (nearFlatConn stdAxis1 0 ε) (fun _ => stdAxis1) x i = 0 := by
  unfold ymCovDeriv
  rw [pderiv_const, zero_add]
  fin_cases i
  · simp [nearFlatConn, nearFlatUnitConn, su2.bracket_zero_left]
  · simp [nearFlatConn, nearFlatUnitConn, su2.bracket_smul_left, su2.bracket_self]
  · simp [nearFlatConn, nearFlatUnitConn, su2.bracket_zero_left]

theorem dependentAxes_charge0_obstruction (ε : ℝ) (E : H01 YM1Form) :
    colorCharge 0 (weakGauss stdAxis1 0 ε E) = 0 := by
  rw [colorCharge_eq_integral]
  have hinner : ∫ x in unitBall, (weakGauss stdAxis1 0 ε E : Vec 3 → EuclVec) x 0 =
      ∫ x in unitBall, ⟪(weakGauss stdAxis1 0 ε E : Vec 3 → EuclVec) x, toE3 stdAxis1⟫ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    unfold dotProduct
    simp [stdAxis1, eVec, Pi.single_apply]
  rw [hinner, weakGauss_distributional stdAxis1 0 ε E (φ := fun _ => stdAxis1) contDiff_const]
  simp [dependentAxes_parallel_section]

theorem dependentAxes_counterexample :
    ¬ FirstChargeRankThree stdAxis1 0 ∧
    (∀ (ε : ℝ) (E : H01 YM1Form), weakGauss stdAxis1 0 ε E ≠ colorBumpL2 0) ∧
    ¬ NearFlatGaussCostTarget stdAxis1 0 := by
  have hnosol : ∀ (ε : ℝ) (E : H01 YM1Form), weakGauss stdAxis1 0 ε E ≠ colorBumpL2 0 := by
    intro ε E hEq
    have h0 := dependentAxes_charge0_obstruction ε E
    rw [hEq, colorCharge_colorBumpL2] at h0
    norm_num at h0
  have hnot_rank3 : ¬ FirstChargeRankThree stdAxis1 0 := by
    rintro ⟨hsurj, _⟩
    obtain ⟨⟨E, hE⟩, hhit⟩ := hsurj (toE3 (eVec 0))
    have h0 := dependentAxes_charge0_obstruction 1 E
    have hE0 : weakNegDivB E = 0 := hE
    rw [weakGauss_apply, hE0, zero_add, one_smul] at h0
    have hcoord := congrArg (fun v : EuclVec => v 0) hhit
    rw [firstChargeMap_apply, totalCharge_coord, h0] at hcoord
    simp [eVec] at hcoord
  exact ⟨hnot_rank3, hnosol, fun h => hnot_rank3 h.1⟩

end WeakGaussStatementAudit
end
