module

public import Gromov.Physics.YangMills.WeakGauss.FlatSolver
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology RealInnerProductSpace
open Filter Topology Set MeasureTheory
open Gromov.Physics Gromov.Physics.YangMills Gromov.Physics.Einstein.FlatCorrection

namespace Gromov.Physics.YangMills.WeakGauss

def curlVec1 : CcInfB EuclVec :=
  ⟨fun x => toE3 ![pderiv 1 bumpEta x, -pderiv 0 bumpEta x, 0],
   toE3.contDiff.comp (contDiff_pi.mpr fun i => by
     fin_cases i
     · exact pderiv_contDiff 1 bumpEta_contDiff
     · exact (pderiv_contDiff 0 bumpEta_contDiff).neg
     · exact contDiff_const),
   HasCompactSupport.of_support_subset_isCompact (closedBallE_isCompact (1 / 2)) fun x hx => by
     by_contra hnot
     have hd0 : pderiv 0 bumpEta x = 0 :=
       image_eq_zero_of_notMem_tsupport fun h => hnot (pderiv_bumpEta_tsupport_subset 0 h)
     have hd1 : pderiv 1 bumpEta x = 0 :=
       image_eq_zero_of_notMem_tsupport fun h => hnot (pderiv_bumpEta_tsupport_subset 1 h)
     exact hx (by ext i; fin_cases i <;> simp [hd0, hd1]),
   by
     refine Subset.trans ?_ (closedBallE_subset_unitBall (by norm_num : (1 / 2 : ℝ) < 1))
     refine closure_minimal (fun x hx => ?_) (closedBallE_isCompact (1 / 2)).isClosed
     by_contra hnot
     have hd0 : pderiv 0 bumpEta x = 0 :=
       image_eq_zero_of_notMem_tsupport fun h => hnot (pderiv_bumpEta_tsupport_subset 0 h)
     have hd1 : pderiv 1 bumpEta x = 0 :=
       image_eq_zero_of_notMem_tsupport fun h => hnot (pderiv_bumpEta_tsupport_subset 1 h)
     exact hx (by ext i; fin_cases i <;> simp [hd0, hd1])⟩

def curlVec2 : CcInfB EuclVec :=
  ⟨fun x => toE3 ![pderiv 2 bumpEta x, 0, -pderiv 0 bumpEta x],
   toE3.contDiff.comp (contDiff_pi.mpr fun i => by
     fin_cases i
     · exact pderiv_contDiff 2 bumpEta_contDiff
     · exact contDiff_const
     · exact (pderiv_contDiff 0 bumpEta_contDiff).neg),
   HasCompactSupport.of_support_subset_isCompact (closedBallE_isCompact (1 / 2)) fun x hx => by
     by_contra hnot
     have hd0 : pderiv 0 bumpEta x = 0 :=
       image_eq_zero_of_notMem_tsupport fun h => hnot (pderiv_bumpEta_tsupport_subset 0 h)
     have hd2 : pderiv 2 bumpEta x = 0 :=
       image_eq_zero_of_notMem_tsupport fun h => hnot (pderiv_bumpEta_tsupport_subset 2 h)
     exact hx (by ext i; fin_cases i <;> simp [hd0, hd2]),
   by
     refine Subset.trans ?_ (closedBallE_subset_unitBall (by norm_num : (1 / 2 : ℝ) < 1))
     refine closure_minimal (fun x hx => ?_) (closedBallE_isCompact (1 / 2)).isClosed
     by_contra hnot
     have hd0 : pderiv 0 bumpEta x = 0 :=
       image_eq_zero_of_notMem_tsupport fun h => hnot (pderiv_bumpEta_tsupport_subset 0 h)
     have hd2 : pderiv 2 bumpEta x = 0 :=
       image_eq_zero_of_notMem_tsupport fun h => hnot (pderiv_bumpEta_tsupport_subset 2 h)
     exact hx (by ext i; fin_cases i <;> simp [hd0, hd2])⟩

def curlField1CcInf (w : EuclVec) : CcInfB YM1Form :=
  compCcInfB (YM1Form.tensorCLM w) curlVec1

def curlField2CcInf (w : EuclVec) : CcInfB YM1Form :=
  compCcInfB (YM1Form.tensorCLM w) curlVec2

def curlField1 : EuclVec →L[ℝ] H01 YM1Form :=
  ∑ a : Fin 3, (EuclideanSpace.proj a).smulRight (embedH01 (curlField1CcInf (toE3 (eVec a))))

def curlField2 : EuclVec →L[ℝ] H01 YM1Form :=
  ∑ a : Fin 3, (EuclideanSpace.proj a).smulRight (embedH01 (curlField2CcInf (toE3 (eVec a))))

lemma tensorCLM_basis_decomp (w u : EuclVec) :
    YM1Form.tensorCLM w u = ∑ a : Fin 3, (w a) • YM1Form.tensorCLM (toE3 (eVec a)) u := by
  have hcomp : ∀ (s : Finset (Fin 3)) (f : Fin 3 → YM1Form) (i : Fin 3),
      (∑ a ∈ s, f a).comp i = ∑ a ∈ s, (f a).comp i := fun s f i => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, YM1Form.add_comp, ih]
  ext i b
  rw [hcomp, YM1Form.tensorCLM_comp]
  simp only [YM1Form.smul_comp, YM1Form.tensorCLM_comp]
  have hw : (∑ a : Fin 3, w a • u i • toE3 (eVec a)) b = ∑ a : Fin 3, (w a * u i) * (toE3 (eVec a) b) := by
    have hfin : ∀ (s : Finset (Fin 3)) (g : Fin 3 → EuclVec),
        (∑ a ∈ s, g a) b = ∑ a ∈ s, (g a) b := fun s g => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons]; simp [ih]
    rw [hfin]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [mul_assoc]
  rw [hw]
  simp [eVec, Pi.single_apply, mul_comm]

lemma curlField1_eq (w : EuclVec) : curlField1 w = embedH01 (curlField1CcInf w) := by
  have hcc : curlField1CcInf w = ∑ a : Fin 3, (w a) • curlField1CcInf (toE3 (eVec a)) := by
    apply Subtype.ext; funext x
    have hfin : ∀ (s : Finset (Fin 3)) (f : Fin 3 → CcInfB YM1Form),
        (∑ a ∈ s, f a).1 x = ∑ a ∈ s, (f a).1 x := fun s f => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Submodule.coe_add, Pi.add_apply, ih]
    rw [hfin]
    exact tensorCLM_basis_decomp w (curlVec1.1 x)
  rw [hcc, map_sum]
  simp [curlField1]

lemma curlField2_eq (w : EuclVec) : curlField2 w = embedH01 (curlField2CcInf w) := by
  have hcc : curlField2CcInf w = ∑ a : Fin 3, (w a) • curlField2CcInf (toE3 (eVec a)) := by
    apply Subtype.ext; funext x
    have hfin : ∀ (s : Finset (Fin 3)) (f : Fin 3 → CcInfB YM1Form),
        (∑ a ∈ s, f a).1 x = ∑ a ∈ s, (f a).1 x := fun s f => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Submodule.coe_add, Pi.add_apply, ih]
    rw [hfin]
    exact tensorCLM_basis_decomp w (curlVec2.1 x)
  rw [hcc, map_sum]
  simp [curlField2]

lemma weakDivScalar_curlVec1 : weakDivScalar (embedH01 curlVec1) = 0 := by
  apply Lp.ext
  filter_upwards [weakDivScalar_embedH01 curlVec1, Lp.coeFn_zero ℝ 2 volume] with x hl h0
  rw [hl, h0, Pi.zero_apply, Fin.sum_univ_three]
  have h_0 : (fun y : Vec 3 => curlVec1.1 y 0) = pderiv 1 bumpEta := funext fun _ => rfl
  have h_1 : (fun y : Vec 3 => curlVec1.1 y 1) = fun y => (-1 : ℝ) * pderiv 0 bumpEta y :=
    funext fun y => by simp [curlVec1]
  have h_2 : (fun y : Vec 3 => curlVec1.1 y 2) = fun _ => (0 : ℝ) := funext fun _ => rfl
  rw [h_0, h_1, h_2, pderiv_const, add_zero,
    pderiv_const_mul 1 (-1) ((pderiv_contDiff 0 bumpEta_contDiff).differentiable (by simp) x),
    pderiv_comm 0 1 bumpEta_contDiff.contDiffAt]
  ring

lemma weakDivScalar_curlVec2 : weakDivScalar (embedH01 curlVec2) = 0 := by
  apply Lp.ext
  filter_upwards [weakDivScalar_embedH01 curlVec2, Lp.coeFn_zero ℝ 2 volume] with x hl h0
  rw [hl, h0, Pi.zero_apply, Fin.sum_univ_three]
  have h_0 : (fun y : Vec 3 => curlVec2.1 y 0) = pderiv 2 bumpEta := funext fun _ => rfl
  have h_1 : (fun y : Vec 3 => curlVec2.1 y 1) = fun _ => (0 : ℝ) := funext fun _ => rfl
  have h_2 : (fun y : Vec 3 => curlVec2.1 y 2) = fun y => (-1 : ℝ) * pderiv 0 bumpEta y :=
    funext fun y => by simp [curlVec2]
  rw [h_0, h_1, h_2, pderiv_const, add_zero,
    pderiv_const_mul 2 (-1) ((pderiv_contDiff 0 bumpEta_contDiff).differentiable (by simp) x),
    pderiv_comm 0 2 bumpEta_contDiff.contDiffAt]
  ring

lemma weakNegDiv_compH01_tensor (w : EuclVec) (v : H01 EuclVec) :
    weakNegDiv (compH01 (YM1Form.tensorCLM w) v) =
      compL2R3 ((ContinuousLinearMap.id ℝ ℝ).smulRight w) (-weakDivScalar v) := by
  rw [weakNegDiv_apply, weakDivScalar_apply, map_neg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [compH01_d1]
  apply Lp.ext
  filter_upwards [compL2R3_coeFn (YM1Form.compCLM i) (compL2R3 (YM1Form.tensorCLM w) (v.1.d1 i)),
    compL2R3_coeFn (YM1Form.tensorCLM w) (v.1.d1 i),
    compL2R3_coeFn ((ContinuousLinearMap.id ℝ ℝ).smulRight w) (compL2R3 (EuclideanSpace.proj i) (v.1.d1 i)),
    compL2R3_coeFn (EuclideanSpace.proj i) (v.1.d1 i)] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  simp [YM1Form.tensorCLM_comp]

theorem weakNegDivB_curlField1 (w : EuclVec) : weakNegDivB (curlField1 w) = 0 := by
  rw [curlField1_eq, curlField1CcInf, ← compH01_embedH01 (YM1Form.tensorCLM w) curlVec1]
  change restrictB (weakNegDiv (compH01 (YM1Form.tensorCLM w) (embedH01 curlVec1))) = 0
  rw [weakNegDiv_compH01_tensor, weakDivScalar_curlVec1, neg_zero, map_zero, map_zero]

theorem weakNegDivB_curlField2 (w : EuclVec) : weakNegDivB (curlField2 w) = 0 := by
  rw [curlField2_eq, curlField2CcInf, ← compH01_embedH01 (YM1Form.tensorCLM w) curlVec2]
  change restrictB (weakNegDiv (compH01 (YM1Form.tensorCLM w) (embedH01 curlVec2))) = 0
  rw [weakNegDiv_compH01_tensor, weakDivScalar_curlVec2, neg_zero, map_zero, map_zero]

lemma integral_x0_pderiv0_bumpEta : ∫ x : Vec 3, x 0 * pderiv 0 bumpEta x = -1 := by
  rw [integral_mul_pderiv_bumpEta (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0) 0]
  simp [pderiv_coord, bumpEta_integral]

theorem totalCharge_weakBracketOp_curlField1 (e₁ e₂ : Vec 3) (w : EuclVec) :
    totalCharge (weakBracketOp e₁ e₂ (curlField1 w)) = -su2AdCLM e₁ w := by
  rw [curlField1_eq, totalCharge_eq_integral]
  have hae : (weakBracketOp e₁ e₂ (embedH01 (curlField1CcInf w)) : Vec 3 → EuclVec)
      =ᵐ[volume.restrict unitBall]
      fun x => (x 0 * pderiv 0 bumpEta x) • su2AdCLM e₁ w := by
    filter_upwards [weakBracketOp_coeFn e₁ e₂ (embedH01 (curlField1CcInf w)),
      ae_restrict_of_ae (s := unitBall) (embedL2R3_coeFn (curlField1CcInf w))] with x h1 h2
    rw [h1]
    have hval : ((embedH01 (curlField1CcInf w)).1.val : Vec 3 → YM1Form) x = (curlField1CcInf w).1 x := h2
    rw [hval]
    have hc1 : ((curlField1CcInf w).1 x).comp 1 = (-pderiv 0 bumpEta x) • w := by
      simp [curlField1CcInf, compCcInfB, curlVec1]
    have hc2 : ((curlField1CcInf w).1 x).comp 2 = 0 := by
      simp [curlField1CcInf, compCcInfB, curlVec1]
    rw [hc1, hc2, map_smul, map_zero, add_zero, smul_smul, ← neg_smul]
    congr 1; ring
  rw [integral_congr_ae hae]
  have hfull : ∫ x in unitBall, (x 0 * pderiv 0 bumpEta x) • su2AdCLM e₁ w =
      ∫ x : Vec 3, (x 0 * pderiv 0 bumpEta x) • su2AdCLM e₁ w := by
    rw [← integral_indicator unitBall_measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hm : x ∈ unitBall
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm]
      have hz : pderiv 0 bumpEta x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hm ((pderiv_bumpEta_tsupport_subset 0).trans (closedBallE_subset_unitBall (by norm_num)) h)
      simp [hz]
  rw [hfull, integral_smul_const, integral_x0_pderiv0_bumpEta, neg_one_smul]

theorem totalCharge_weakBracketOp_curlField2 (e₁ e₂ : Vec 3) (w : EuclVec) :
    totalCharge (weakBracketOp e₁ e₂ (curlField2 w)) = -su2AdCLM e₂ w := by
  rw [curlField2_eq, totalCharge_eq_integral]
  have hae : (weakBracketOp e₁ e₂ (embedH01 (curlField2CcInf w)) : Vec 3 → EuclVec)
      =ᵐ[volume.restrict unitBall]
      fun x => (x 0 * pderiv 0 bumpEta x) • su2AdCLM e₂ w := by
    filter_upwards [weakBracketOp_coeFn e₁ e₂ (embedH01 (curlField2CcInf w)),
      ae_restrict_of_ae (s := unitBall) (embedL2R3_coeFn (curlField2CcInf w))] with x h1 h2
    rw [h1]
    have hval : ((embedH01 (curlField2CcInf w)).1.val : Vec 3 → YM1Form) x = (curlField2CcInf w).1 x := h2
    rw [hval]
    have hc1 : ((curlField2CcInf w).1 x).comp 1 = 0 := by
      simp [curlField2CcInf, compCcInfB, curlVec2]
    have hc2 : ((curlField2CcInf w).1 x).comp 2 = (-pderiv 0 bumpEta x) • w := by
      simp [curlField2CcInf, compCcInfB, curlVec2]
    rw [hc1, hc2, map_zero, zero_add, map_smul, smul_smul, ← neg_smul]
    congr 1; ring
  rw [integral_congr_ae hae]
  have hfull : ∫ x in unitBall, (x 0 * pderiv 0 bumpEta x) • su2AdCLM e₂ w =
      ∫ x : Vec 3, (x 0 * pderiv 0 bumpEta x) • su2AdCLM e₂ w := by
    rw [← integral_indicator unitBall_measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hm : x ∈ unitBall
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm]
      have hz : pderiv 0 bumpEta x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hm ((pderiv_bumpEta_tsupport_subset 0).trans (closedBallE_subset_unitBall (by norm_num)) h)
      simp [hz]
  rw [hfull, integral_smul_const, integral_x0_pderiv0_bumpEta, neg_one_smul]

lemma su2_cross_lift_identity (e₁ e₂ c : Vec 3) :
    -(su2.bracket e₁ (euclInner c e₂ • su2.bracket e₁ e₂ - euclInner c (su2.bracket e₁ e₂) • e₂) +
      su2.bracket e₂ (-(euclInner c e₁ • su2.bracket e₁ e₂))) =
      euclNormSq (su2.bracket e₁ e₂) • c := by
  funext i
  fin_cases i
  · change -((su2.bracket e₁ (euclInner c e₂ • su2.bracket e₁ e₂ - euclInner c (su2.bracket e₁ e₂) • e₂) +
      su2.bracket e₂ (-(euclInner c e₁ • su2.bracket e₁ e₂))) 0) = euclNormSq (su2.bracket e₁ e₂) * c 0
    simp only [su2, su2Bracket, euclInner, euclNormSq, Fin.sum_univ_three,
      Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · change -((su2.bracket e₁ (euclInner c e₂ • su2.bracket e₁ e₂ - euclInner c (su2.bracket e₁ e₂) • e₂) +
      su2.bracket e₂ (-(euclInner c e₁ • su2.bracket e₁ e₂))) 1) = euclNormSq (su2.bracket e₁ e₂) * c 1
    simp only [su2, su2Bracket, euclInner, euclNormSq, Fin.sum_univ_three,
      Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · change -((su2.bracket e₁ (euclInner c e₂ • su2.bracket e₁ e₂ - euclInner c (su2.bracket e₁ e₂) • e₂) +
      su2.bracket e₂ (-(euclInner c e₁ • su2.bracket e₁ e₂))) 2) = euclNormSq (su2.bracket e₁ e₂) * c 2
    simp only [su2, su2Bracket, euclInner, euclNormSq, Fin.sum_univ_three,
      Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

def chargeLiftW1 (e₁ e₂ : Vec 3) : EuclVec →L[ℝ] EuclVec :=
  let e₃ := su2.bracket e₁ e₂;
  (euclNormSq e₃)⁻¹ •
    ((innerSL ℝ (toE3 e₂)).smulRight (toE3 e₃) -
     (innerSL ℝ (toE3 e₃)).smulRight (toE3 e₂))

def chargeLiftW2 (e₁ e₂ : Vec 3) : EuclVec →L[ℝ] EuclVec :=
  let e₃ := su2.bracket e₁ e₂;
  (euclNormSq e₃)⁻¹ • (-((innerSL ℝ (toE3 e₁)).smulRight (toE3 e₃)))

def chargeLift (e₁ e₂ : Vec 3) : EuclVec →L[ℝ] H01 YM1Form :=
  curlField1.comp (chargeLiftW1 e₁ e₂) + curlField2.comp (chargeLiftW2 e₁ e₂)

theorem weakNegDivB_chargeLift (e₁ e₂ : Vec 3) (c : EuclVec) :
    weakNegDivB (chargeLift e₁ e₂ c) = 0 := by
  change weakNegDivB (curlField1 (chargeLiftW1 e₁ e₂ c) + curlField2 (chargeLiftW2 e₁ e₂ c)) = 0
  rw [map_add, weakNegDivB_curlField1, weakNegDivB_curlField2, add_zero]

theorem totalCharge_weakBracketOp_chargeLift {e₁ e₂ : Vec 3}
    (h_indep : su2.bracket e₁ e₂ ≠ 0) (c : EuclVec) :
    totalCharge (weakBracketOp e₁ e₂ (chargeLift e₁ e₂ c)) = c := by
  let e₃ := su2.bracket e₁ e₂
  have hΔ : 0 < euclNormSq e₃ := by
    rw [euclNormSq_eq_euclInner]; exact euclInner_self_pos h_indep
  have hinner : ∀ u v : Vec 3, ⟪toE3 u, toE3 v⟫ = euclInner v u := fun u v => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    unfold dotProduct euclInner
    exact Finset.sum_congr rfl fun i _ => by simp
  change totalCharge (weakBracketOp e₁ e₂ (curlField1 (chargeLiftW1 e₁ e₂ c) +
    curlField2 (chargeLiftW2 e₁ e₂ c))) = c
  rw [map_add, map_add, totalCharge_weakBracketOp_curlField1, totalCharge_weakBracketOp_curlField2]
  have hw1 : ofE3 (chargeLiftW1 e₁ e₂ c) =
      (euclNormSq e₃)⁻¹ • (euclInner (ofE3 c) e₂ • e₃ - euclInner (ofE3 c) e₃ • e₂) := by
    have h1 : ⟪toE3 e₂, c⟫ = euclInner (ofE3 c) e₂ := by
      conv_lhs => rw [← toE3_ofE3 c]
      exact hinner e₂ (ofE3 c)
    have h2 : ⟪toE3 e₃, c⟫ = euclInner (ofE3 c) e₃ := by
      conv_lhs => rw [← toE3_ofE3 c]
      exact hinner e₃ (ofE3 c)
    change ofE3 ((euclNormSq e₃)⁻¹ • (⟪toE3 e₂, c⟫ • toE3 e₃ - ⟪toE3 e₃, c⟫ • toE3 e₂)) = _
    rw [h1, h2, map_smul, map_sub, map_smul, map_smul, ofE3_toE3, ofE3_toE3]
  have hw2 : ofE3 (chargeLiftW2 e₁ e₂ c) =
      (euclNormSq e₃)⁻¹ • (-(euclInner (ofE3 c) e₁ • e₃)) := by
    have h1 : ⟪toE3 e₁, c⟫ = euclInner (ofE3 c) e₁ := by
      conv_lhs => rw [← toE3_ofE3 c]
      exact hinner e₁ (ofE3 c)
    change ofE3 ((euclNormSq e₃)⁻¹ • (-(⟪toE3 e₁, c⟫ • toE3 e₃))) = _
    rw [h1, map_smul, map_neg, map_smul, ofE3_toE3]
  rw [su2AdCLM_apply, su2AdCLM_apply, hw1, hw2,
    su2.bracket_smul_right, su2.bracket_smul_right, map_smul, map_smul,
    ← neg_add, ← smul_add, ← smul_neg, ← map_add, ← map_neg]
  have hid := su2_cross_lift_identity e₁ e₂ (ofE3 c)
  change (euclNormSq e₃)⁻¹ • toE3 (-(su2.bracket e₁ _ + su2.bracket e₂ _)) = c
  rw [hid, map_smul, smul_smul, inv_mul_cancel₀ hΔ.ne', one_smul, toE3_ofE3]

theorem firstChargeMap_rank_three {e₁ e₂ : Vec 3} (h_indep : su2.bracket e₁ e₂ ≠ 0) :
    FirstChargeRankThree e₁ e₂ := by
  have hsurj : Function.Surjective (firstChargeMap e₁ e₂) := fun c =>
    ⟨⟨chargeLift e₁ e₂ c, weakNegDivB_chargeLift e₁ e₂ c⟩,
      totalCharge_weakBracketOp_chargeLift h_indep c⟩
  refine ⟨hsurj, ?_⟩
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace_fin]

section Neumann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def neumannInv (A : E →L[ℝ] E) : E →L[ℝ] E :=
  ∑' n : ℕ, A ^ n

omit [CompleteSpace E] in
lemma norm_pow_le_half_pow {A : E →L[ℝ] E} (hA : ‖A‖ ≤ 1 / 2) (n : ℕ) :
    ‖A ^ n‖ ≤ (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (ContinuousLinearMap.opNorm_comp_le (A ^ n) A).trans
      (mul_le_mul ih hA (norm_nonneg A) (by positivity))

omit [CompleteSpace E] in
lemma summable_norm_pow_of_norm_le_half {A : E →L[ℝ] E} (hA : ‖A‖ ≤ 1 / 2) :
    Summable (fun n : ℕ => ‖A ^ n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_pow_le_half_pow hA) summable_geometric_two

lemma summable_pow_of_norm_le_half {A : E →L[ℝ] E} (hA : ‖A‖ ≤ 1 / 2) :
    Summable (fun n : ℕ => A ^ n) :=
  (summable_norm_pow_of_norm_le_half hA).of_norm

omit [CompleteSpace E] in
lemma norm_neumannInv_le {A : E →L[ℝ] E} (hA : ‖A‖ ≤ 1 / 2) :
    ‖neumannInv A‖ ≤ 2 := by
  unfold neumannInv
  have hnorm := summable_norm_pow_of_norm_le_half hA
  have h1 : ‖∑' n : ℕ, A ^ n‖ ≤ ∑' n : ℕ, ‖A ^ n‖ :=
    norm_tsum_le_tsum_norm hnorm
  have h2 : ∑' n : ℕ, ‖A ^ n‖ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n :=
    hnorm.tsum_le_tsum (norm_pow_le_half_pow hA) summable_geometric_two
  exact h1.trans (h2.trans (le_of_eq tsum_geometric_two))

lemma one_sub_mul_neumannInv {A : E →L[ℝ] E} (hA : ‖A‖ ≤ 1 / 2) :
    (1 - A) * neumannInv A = 1 := by
  have hs := summable_pow_of_norm_le_half hA
  have hshift : neumannInv A = 1 + A * neumannInv A := by
    unfold neumannInv
    conv_lhs => rw [hs.tsum_eq_zero_add, pow_zero]
    congr 1
    have hmul : HasSum (fun n : ℕ => A * A ^ n) (A * ∑' n : ℕ, A ^ n) :=
      (ContinuousLinearMap.compL ℝ E E E A).hasSum hs.hasSum
    have hpow : (fun n : ℕ => A ^ (n + 1)) = fun n : ℕ => A * A ^ n := funext fun n => pow_succ' A n
    rw [hpow, hmul.tsum_eq]
  rw [sub_mul, one_mul]
  exact sub_eq_of_eq_add hshift

lemma neumannInv_apply_eq {A : E →L[ℝ] E} (hA : ‖A‖ ≤ 1 / 2) (y : E) :
    neumannInv A y = y + A (neumannInv A y) := by
  have h := congrArg (fun T : E →L[ℝ] E => T y) (one_sub_mul_neumannInv hA)
  change neumannInv A y - A (neumannInv A y) = y at h
  exact eq_add_of_sub_eq h

lemma one_sub_neumannInv_apply {A : E →L[ℝ] E} (hA : ‖A‖ ≤ 1 / 2) (y : E) :
    neumannInv A y - A (neumannInv A y) = y := by
  have h := congrArg (fun T : E →L[ℝ] E => T y) (one_sub_mul_neumannInv hA)
  exact h

end Neumann

section CostAnalysis

variable (e₁ e₂ : Vec 3)

def liftMod : L2B EuclVec →L[ℝ] H01 YM1Form :=
  (chargeLift e₁ e₂).comp totalCharge

def zeroPartOp : L2B EuclVec →L[ℝ] L2B EuclVec :=
  ContinuousLinearMap.id ℝ (L2B EuclVec) - (weakBracketOp e₁ e₂).comp (liftMod e₁ e₂)

def flatPartOp : L2B EuclVec →L[ℝ] H01 YM1Form :=
  flatDivSolver.comp (zeroPartOp e₁ e₂)

def remOp : L2B EuclVec →L[ℝ] L2B EuclVec :=
  -((weakBracketOp e₁ e₂).comp (flatPartOp e₁ e₂))

def approxInv (ε : ℝ) : L2B EuclVec →L[ℝ] H01 YM1Form :=
  ε⁻¹ • liftMod e₁ e₂ + flatPartOp e₁ e₂

def epsThreshold : ℝ := (2 * (‖remOp e₁ e₂‖ + 1))⁻¹

lemma epsThreshold_pos : 0 < epsThreshold e₁ e₂ := by
  unfold epsThreshold
  have h : 0 < ‖remOp e₁ e₂‖ + 1 := by linarith [norm_nonneg (remOp e₁ e₂)]
  positivity

def gaussRightInv (ε : ℝ) : L2B EuclVec →L[ℝ] H01 YM1Form :=
  (approxInv e₁ e₂ ε).comp (neumannInv (ε • remOp e₁ e₂))

lemma norm_eps_remOp_le_half {ε : ℝ} (hε : |ε| ≤ epsThreshold e₁ e₂) :
    ‖ε • remOp e₁ e₂‖ ≤ 1 / 2 := by
  rw [norm_smul, Real.norm_eq_abs]
  have hden : 0 < 2 * (‖remOp e₁ e₂‖ + 1) := by linarith [norm_nonneg (remOp e₁ e₂)]
  have h1 : |ε| * (2 * (‖remOp e₁ e₂‖ + 1)) ≤ 1 := by
    unfold epsThreshold at hε
    have := mul_le_mul_of_nonneg_right hε hden.le
    rwa [inv_mul_cancel₀ hden.ne'] at this
  nlinarith [abs_nonneg ε, norm_nonneg (remOp e₁ e₂)]

lemma weakGauss_approxInv {e₁ e₂ : Vec 3} (h_indep : su2.bracket e₁ e₂ ≠ 0)
    {ε : ℝ} (hε : ε ≠ 0) (ρ : L2B EuclVec) :
    weakGauss e₁ e₂ ε (approxInv e₁ e₂ ε ρ) = ρ - (ε • remOp e₁ e₂) ρ := by
  have htc : totalCharge (zeroPartOp e₁ e₂ ρ) = 0 := by
    change totalCharge (ρ - weakBracketOp e₁ e₂ (chargeLift e₁ e₂ (totalCharge ρ))) = 0
    rw [map_sub, totalCharge_weakBracketOp_chargeLift h_indep, sub_self]
  have hflat : weakNegDivB (flatPartOp e₁ e₂ ρ) = zeroPartOp e₁ e₂ ρ := by
    change weakNegDivB (flatDivSolver (zeroPartOp e₁ e₂ ρ)) = _
    rw [weakNegDivB_flatDivSolver, (projCharge_eq_zero_iff _).mpr htc, sub_zero]
  have hdiv_lift : weakNegDivB (liftMod e₁ e₂ ρ) = 0 :=
    weakNegDivB_chargeLift e₁ e₂ (totalCharge ρ)
  change weakNegDivB (ε⁻¹ • liftMod e₁ e₂ ρ + flatPartOp e₁ e₂ ρ) +
      ε • weakBracketOp e₁ e₂ (ε⁻¹ • liftMod e₁ e₂ ρ + flatPartOp e₁ e₂ ρ) =
      ρ - ε • (-(weakBracketOp e₁ e₂ (flatPartOp e₁ e₂ ρ)))
  rw [map_add, map_smul, hdiv_lift, smul_zero, zero_add, hflat,
    map_add, map_smul, smul_add, smul_smul, mul_inv_cancel₀ hε, one_smul]
  change (ρ - weakBracketOp e₁ e₂ (liftMod e₁ e₂ ρ)) +
      (weakBracketOp e₁ e₂ (liftMod e₁ e₂ ρ) + ε • weakBracketOp e₁ e₂ (flatPartOp e₁ e₂ ρ)) =
      ρ - ε • (-(weakBracketOp e₁ e₂ (flatPartOp e₁ e₂ ρ)))
  rw [smul_neg, sub_neg_eq_add]
  abel

lemma clm_smul_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) (T : E →L[ℝ] F) (x : E) :
    (c • T) x = c • T x := rfl

lemma approxInv_apply (ε : ℝ) (v : L2B EuclVec) :
    approxInv e₁ e₂ ε v = ε⁻¹ • chargeLift e₁ e₂ (totalCharge v) + flatPartOp e₁ e₂ v := rfl

lemma gaussRightInv_apply (ε : ℝ) (ρ : L2B EuclVec) :
    gaussRightInv e₁ e₂ ε ρ = approxInv e₁ e₂ ε (neumannInv (ε • remOp e₁ e₂) ρ) := by
  rw [gaussRightInv, ContinuousLinearMap.comp_apply]

theorem weakGauss_gaussRightInv {e₁ e₂ : Vec 3} (h_indep : su2.bracket e₁ e₂ ≠ 0)
    {ε : ℝ} (hε0 : 0 < |ε|) (hε : |ε| ≤ epsThreshold e₁ e₂) (ρ : L2B EuclVec) :
    weakGauss e₁ e₂ ε (gaussRightInv e₁ e₂ ε ρ) = ρ := by
  have hne : ε ≠ 0 := abs_pos.mp hε0
  have hhalf : ‖ε • remOp e₁ e₂‖ ≤ 1 / 2 := norm_eps_remOp_le_half e₁ e₂ hε
  rw [gaussRightInv_apply, weakGauss_approxInv h_indep hne]
  exact one_sub_neumannInv_apply hhalf ρ

def C_unif : ℝ :=
  2 * ‖chargeLift e₁ e₂‖ * ‖totalCharge‖ * ‖remOp e₁ e₂‖ + 2 * ‖flatPartOp e₁ e₂‖ + 1

def C_ch : ℝ := ‖chargeLift e₁ e₂‖ + 1

def c_low : ℝ := (‖totalCharge‖ * (euclNorm e₁ + euclNorm e₂) + 1)⁻¹

lemma C_unif_pos : 0 < C_unif e₁ e₂ := by
  unfold C_unif
  have h1 : 0 ≤ 2 * ‖chargeLift e₁ e₂‖ * ‖totalCharge‖ * ‖remOp e₁ e₂‖ := by positivity
  have h2 : 0 ≤ 2 * ‖flatPartOp e₁ e₂‖ := by positivity
  linarith

lemma C_ch_pos : 0 < C_ch e₁ e₂ := by
  unfold C_ch; linarith [norm_nonneg (chargeLift e₁ e₂)]

lemma c_low_pos : 0 < c_low e₁ e₂ := by
  unfold c_low
  have h : 0 ≤ ‖totalCharge‖ * (euclNorm e₁ + euclNorm e₂) :=
    mul_nonneg (norm_nonneg totalCharge) (add_nonneg (euclNorm_nonneg e₁) (euclNorm_nonneg e₂))
  positivity

theorem norm_gaussRightInv_le {ε : ℝ} (hε0 : 0 < |ε|) (hε : |ε| ≤ epsThreshold e₁ e₂)
    (ρ : L2B EuclVec) :
    ‖gaussRightInv e₁ e₂ ε ρ‖ ≤ C_unif e₁ e₂ * ‖ρ‖ + (C_ch e₁ e₂ / |ε|) * ‖totalCharge ρ‖ := by
  have hne : ε ≠ 0 := abs_pos.mp hε0
  have hhalf := norm_eps_remOp_le_half e₁ e₂ hε
  set u := neumannInv (ε • remOp e₁ e₂) ρ with hu_def
  have hu_norm : ‖u‖ ≤ 2 * ‖ρ‖ :=
    ((neumannInv (ε • remOp e₁ e₂)).le_opNorm ρ).trans
      (mul_le_mul_of_nonneg_right (norm_neumannInv_le hhalf) (norm_nonneg ρ))
  have hu_eq : u = ρ + ε • remOp e₁ e₂ u := by
    have h0 := neumannInv_apply_eq hhalf ρ
    rw [← hu_def, clm_smul_apply] at h0
    exact h0
  have htc_u : totalCharge u = totalCharge ρ + ε • totalCharge (remOp e₁ e₂ u) := by
    conv_lhs => rw [hu_eq]
    rw [map_add, map_smul]
  have hdecomp : gaussRightInv e₁ e₂ ε ρ =
      ε⁻¹ • chargeLift e₁ e₂ (totalCharge ρ) +
      chargeLift e₁ e₂ (totalCharge (remOp e₁ e₂ u)) +
      flatPartOp e₁ e₂ u := by
    have hstep : gaussRightInv e₁ e₂ ε ρ =
        ε⁻¹ • chargeLift e₁ e₂ (totalCharge u) + flatPartOp e₁ e₂ u := by
      rw [gaussRightInv_apply, ← hu_def, approxInv_apply]
    rw [hstep, htc_u, map_add, map_smul, smul_add, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [hdecomp]
  have h1 : ‖ε⁻¹ • chargeLift e₁ e₂ (totalCharge ρ)‖ ≤ (C_ch e₁ e₂ / |ε|) * ‖totalCharge ρ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, ← div_eq_inv_mul]
    have hK := (chargeLift e₁ e₂).le_opNorm (totalCharge ρ)
    have hC : ‖chargeLift e₁ e₂‖ ≤ C_ch e₁ e₂ := by unfold C_ch; linarith
    calc
      ‖chargeLift e₁ e₂ (totalCharge ρ)‖ / |ε|
          ≤ (‖chargeLift e₁ e₂‖ * ‖totalCharge ρ‖) / |ε| :=
            div_le_div_of_nonneg_right hK hε0.le
      _ ≤ (C_ch e₁ e₂ * ‖totalCharge ρ‖) / |ε| :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (norm_nonneg _)) hε0.le
      _ = (C_ch e₁ e₂ / |ε|) * ‖totalCharge ρ‖ := by ring
  have h2 : ‖chargeLift e₁ e₂ (totalCharge (remOp e₁ e₂ u))‖ ≤
      2 * ‖chargeLift e₁ e₂‖ * ‖totalCharge‖ * ‖remOp e₁ e₂‖ * ‖ρ‖ := by
    have ha := (chargeLift e₁ e₂).le_opNorm (totalCharge (remOp e₁ e₂ u))
    have hb := totalCharge.le_opNorm (remOp e₁ e₂ u)
    have hc := (remOp e₁ e₂).le_opNorm u
    have hbc : ‖totalCharge (remOp e₁ e₂ u)‖ ≤ ‖totalCharge‖ * (‖remOp e₁ e₂‖ * (2 * ‖ρ‖)) :=
      hb.trans (mul_le_mul_of_nonneg_left
        (hc.trans (mul_le_mul_of_nonneg_left hu_norm (norm_nonneg (remOp e₁ e₂))))
        (norm_nonneg totalCharge))
    exact (ha.trans (mul_le_mul_of_nonneg_left hbc (norm_nonneg (chargeLift e₁ e₂)))).trans
      (le_of_eq (by ring))
  have h3 : ‖flatPartOp e₁ e₂ u‖ ≤ 2 * ‖flatPartOp e₁ e₂‖ * ‖ρ‖ := by
    exact ((flatPartOp e₁ e₂).le_opNorm u).trans
      ((mul_le_mul_of_nonneg_left hu_norm (norm_nonneg (flatPartOp e₁ e₂))).trans (le_of_eq (by ring)))
  have htri : ‖ε⁻¹ • chargeLift e₁ e₂ (totalCharge ρ) +
        chargeLift e₁ e₂ (totalCharge (remOp e₁ e₂ u)) + flatPartOp e₁ e₂ u‖ ≤
      ‖ε⁻¹ • chargeLift e₁ e₂ (totalCharge ρ)‖ +
        ‖chargeLift e₁ e₂ (totalCharge (remOp e₁ e₂ u))‖ + ‖flatPartOp e₁ e₂ u‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  unfold C_unif
  nlinarith [norm_nonneg ρ]

theorem weakGauss_universal_lower_bound (ε : ℝ) (ρ : L2B EuclVec) (E : H01 YM1Form)
    (hsol : weakGauss e₁ e₂ ε E = ρ) :
    c_low e₁ e₂ * ‖totalCharge ρ‖ ≤ |ε| * ‖E‖ ∧
    c_low e₁ e₂ * ‖totalCharge ρ‖ ≤ |ε| * ‖E.1.val‖ ∧
    (c_low e₁ e₂ / 2) * ‖totalCharge ρ‖ ≤ |ε| * H01.homNorm E := by
  have htc : totalCharge ρ = ε • totalCharge (weakBracketOp e₁ e₂ E) := by
    rw [← hsol, weakGauss_apply, map_add, map_smul, weakNegDivB_totalCharge_eq_zero, zero_add]
  have hM_pos : 0 < ‖totalCharge‖ * (euclNorm e₁ + euclNorm e₂) + 1 := by
    have : 0 ≤ ‖totalCharge‖ * (euclNorm e₁ + euclNorm e₂) :=
      mul_nonneg (norm_nonneg totalCharge) (add_nonneg (euclNorm_nonneg e₁) (euclNorm_nonneg e₂))
    linarith
  have hnorm_tc : ‖totalCharge ρ‖ ≤
      (‖totalCharge‖ * (euclNorm e₁ + euclNorm e₂) + 1) * (|ε| * ‖E.1.val‖) := by
    rw [htc, norm_smul, Real.norm_eq_abs]
    have h1 := totalCharge.le_opNorm (weakBracketOp e₁ e₂ E)
    have h2 := norm_weakBracketOp_le_val e₁ e₂ E
    have h3 : ‖totalCharge (weakBracketOp e₁ e₂ E)‖ ≤
        (‖totalCharge‖ * (euclNorm e₁ + euclNorm e₂)) * ‖E.1.val‖ :=
      (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg totalCharge))).trans (le_of_eq (by ring))
    have h4 : |ε| * ‖totalCharge (weakBracketOp e₁ e₂ E)‖ ≤
        (‖totalCharge‖ * (euclNorm e₁ + euclNorm e₂)) * (|ε| * ‖E.1.val‖) := by
      exact (mul_le_mul_of_nonneg_left h3 (abs_nonneg ε)).trans (le_of_eq (by ring))
    nlinarith [mul_nonneg (abs_nonneg ε) (norm_nonneg E.1.val)]
  have hL2 : c_low e₁ e₂ * ‖totalCharge ρ‖ ≤ |ε| * ‖E.1.val‖ := by
    unfold c_low
    have hmul := mul_le_mul_of_nonneg_left hnorm_tc (inv_nonneg.mpr hM_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul] at hmul
  have hH1 : c_low e₁ e₂ * ‖totalCharge ρ‖ ≤ |ε| * ‖E‖ :=
    hL2.trans (mul_le_mul_of_nonneg_left (H1Space.norm_val_le_norm E.1) (abs_nonneg ε))
  have hhom : (c_low e₁ e₂ / 2) * ‖totalCharge ρ‖ ≤ |ε| * H01.homNorm E := by
    have hp := H01.poincare_val_le_homNorm E
    have h2 : c_low e₁ e₂ * ‖totalCharge ρ‖ ≤ 2 * (|ε| * H01.homNorm E) :=
      hL2.trans ((mul_le_mul_of_nonneg_left hp (abs_nonneg ε)).trans (le_of_eq (by ring)))
    linarith
  exact ⟨hH1, hL2, hhom⟩

lemma weakGauss_expansion :
    Gromov.Physics.Projected.Expansion 1 (weakGauss e₁ e₂) (gaussTaylorCoeff e₁ e₂)
      (‖weakBracketOp e₁ e₂‖ + 1) := by
  intro r hr _ n hn E
  have hC : 0 ≤ ‖weakBracketOp e₁ e₂‖ + 1 := by linarith [norm_nonneg (weakBracketOp e₁ e₂)]
  interval_cases n
  ·
    unfold Gromov.Physics.Projected.partialSum
    rw [Finset.sum_range_one, pow_zero, one_smul, gaussTaylorCoeff, weakGauss_apply,
      add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, pow_one]
    have h1 := (weakBracketOp e₁ e₂).le_opNorm E
    have h2 : r * ‖weakBracketOp e₁ e₂ E‖ ≤ r * (‖weakBracketOp e₁ e₂‖ * ‖E‖) :=
      mul_le_mul_of_nonneg_left h1 hr.le
    nlinarith [mul_nonneg hr.le (norm_nonneg E)]
  ·
    unfold Gromov.Physics.Projected.partialSum
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_smul, pow_one,
      gaussTaylorCoeff, gaussTaylorCoeff, weakGauss_apply, sub_self, norm_zero]
    positivity

lemma block1_apply_zero (u : Fin 2 → H01 YM1Form) :
    Gromov.Physics.Projected.block 1 (gaussTaylorCoeff e₁ e₂) u (0 : Fin 2) =
      weakNegDivB (u 0) := by
  rw [Gromov.Physics.Projected.block_apply, Fin.sum_univ_two]
  simp [gaussTaylorCoeff]

lemma block1_apply_one (u : Fin 2 → H01 YM1Form) :
    Gromov.Physics.Projected.block 1 (gaussTaylorCoeff e₁ e₂) u (1 : Fin 2) =
      weakBracketOp e₁ e₂ (u 0) + weakNegDivB (u 1) := by
  rw [Gromov.Physics.Projected.block_apply, Fin.sum_univ_two]
  simp [gaussTaylorCoeff]

lemma obstacles_order1_eq_bot {e₁ e₂ : Vec 3} (h_indep : su2.bracket e₁ e₂ ≠ 0) :
    Gromov.Physics.Projected.obstacles (gaussTaylorCoeff e₁ e₂) (Fin.last 1) = ⊥ := by
  rw [eq_bot_iff]
  intro ℓ hℓ
  change ℓ = 0
  ext ρ
  have hmem : ρ ∈ (Gromov.Physics.Projected.obstacles (gaussTaylorCoeff e₁ e₂) (Fin.last 1)).dualCoannihilator := by
    rw [Gromov.Physics.Projected.neutral_iff]
    let u0 : H01 YM1Form := chargeLift e₁ e₂ (totalCharge ρ)
    let r1 : L2B EuclVec := ρ - weakBracketOp e₁ e₂ u0
    have hr1 : totalCharge r1 = 0 := by
      dsimp only [r1, u0]
      rw [map_sub, totalCharge_weakBracketOp_chargeLift h_indep, sub_self]
    let u1 : H01 YM1Form := flatDivSolver r1
    refine ⟨![u0, u1], ?_⟩
    funext i
    fin_cases i
    · change Gromov.Physics.Projected.block 1 (gaussTaylorCoeff e₁ e₂) ![u0, u1] (0 : Fin 2) =
        Gromov.Physics.Projected.slot (Fin.last 1) ρ (0 : Fin 2)
      rw [block1_apply_zero, Gromov.Physics.Projected.slot_apply, ite_eq_right (by decide)]
      exact weakNegDivB_chargeLift e₁ e₂ (totalCharge ρ)
    · change Gromov.Physics.Projected.block 1 (gaussTaylorCoeff e₁ e₂) ![u0, u1] (1 : Fin 2) =
        Gromov.Physics.Projected.slot (Fin.last 1) ρ (1 : Fin 2)
      rw [block1_apply_one, Gromov.Physics.Projected.slot_apply, ite_eq_left (by decide)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hdiv1 : weakNegDivB u1 = r1 := by
        dsimp only [u1]
        rw [weakNegDivB_flatDivSolver, (projCharge_eq_zero_iff r1).mpr hr1, sub_zero]
      rw [hdiv1]
      dsimp only [r1]
      abel
  exact (Submodule.mem_dualCoannihilator ρ).mp hmem ℓ hℓ

lemma stratum_order0_eq_zeroCharge {e₁ e₂ : Vec 3} (h_indep : su2.bracket e₁ e₂ ≠ 0) :
    Gromov.Physics.Projected.stratum (gaussTaylorCoeff e₁ e₂) (0 : Fin 2) = ZeroChargeL2 := by
  ext ρ
  rw [Gromov.Physics.Projected.mem_stratum, mem_zeroChargeL2_iff]
  constructor
  · rintro ⟨u, hu⟩
    have h0 := congrFun hu (0 : Fin 2)
    rw [block1_apply_zero, Gromov.Physics.Projected.slot_apply, ite_eq_left rfl] at h0
    rw [← h0]
    exact weakNegDivB_totalCharge_eq_zero (u 0)
  · intro hρ
    let E0 := flatDivSolver ρ
    let u0 := E0 - chargeLift e₁ e₂ (totalCharge (weakBracketOp e₁ e₂ E0))
    have hu0_div : weakNegDivB u0 = ρ := by
      dsimp only [u0, E0]
      rw [map_sub, weakNegDivB_flatDivSolver, (projCharge_eq_zero_iff ρ).mpr hρ, sub_zero,
        weakNegDivB_chargeLift, sub_zero]
    have hu0_ch : totalCharge (-(weakBracketOp e₁ e₂ u0)) = 0 := by
      dsimp only [u0]
      rw [map_neg, map_sub, map_sub, totalCharge_weakBracketOp_chargeLift h_indep, sub_self, neg_zero]
    let u1 := flatDivSolver (-(weakBracketOp e₁ e₂ u0))
    refine ⟨![u0, u1], ?_⟩
    funext i
    fin_cases i
    · change Gromov.Physics.Projected.block 1 (gaussTaylorCoeff e₁ e₂) ![u0, u1] (0 : Fin 2) =
        Gromov.Physics.Projected.slot (0 : Fin 2) ρ (0 : Fin 2)
      rw [block1_apply_zero, Gromov.Physics.Projected.slot_apply, ite_eq_left rfl]
      exact hu0_div
    · change Gromov.Physics.Projected.block 1 (gaussTaylorCoeff e₁ e₂) ![u0, u1] (1 : Fin 2) =
        Gromov.Physics.Projected.slot (0 : Fin 2) ρ (1 : Fin 2)
      rw [block1_apply_one, Gromov.Physics.Projected.slot_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceEq, ↓reduceIte]
      have hdiv1 : weakNegDivB u1 = -(weakBracketOp e₁ e₂ u0) := by
        dsimp only [u1]
        rw [weakNegDivB_flatDivSolver, (projCharge_eq_zero_iff _).mpr hu0_ch, sub_zero]
      rw [hdiv1, add_neg_cancel]

lemma finrank_obstacles_order0 {e₁ e₂ : Vec 3} (h_indep : su2.bracket e₁ e₂ ≠ 0) :
    Module.finrank ℝ (Gromov.Physics.Projected.obstacles (gaussTaylorCoeff e₁ e₂) (0 : Fin 2)) = 3 := by
  have hcomp : Gromov.Physics.Projected.Completes (gaussTaylorCoeff e₁ e₂ 0) colorBumpMap :=
    weakNegDivB_completes
  have hcodim := hcomp.stratum_codim (k := 1) (0 : Fin 2)
  rw [stratum_order0_eq_zeroCharge h_indep] at hcodim
  have hsurj : Function.Surjective totalCharge.toLinearMap := fun c =>
    ⟨colorBumpMap c, totalCharge_colorBumpMap c⟩
  have hquot : Module.finrank ℝ (L2B EuclVec ⧸ ZeroChargeL2) = 3 := by
    unfold ZeroChargeL2
    rw [(totalCharge.toLinearMap.quotKerEquivOfSurjective hsurj).finrank_eq,
      finrank_euclideanSpace_fin]
  linarith

end CostAnalysis

theorem nearFlatGaussCostTarget {e₁ e₂ : Vec 3} (h_indep : su2.bracket e₁ e₂ ≠ 0) :
    NearFlatGaussCostTarget e₁ e₂ := by
  refine ⟨firstChargeMap_rank_three h_indep,
    gaussRightInv e₁ e₂, epsThreshold e₁ e₂, C_unif e₁ e₂, C_ch e₁ e₂, c_low e₁ e₂,
    epsThreshold_pos e₁ e₂, C_unif_pos e₁ e₂, C_ch_pos e₁ e₂, c_low_pos e₁ e₂,
    ?_, weakGauss_universal_lower_bound e₁ e₂, ?_,
    obstacles_order1_eq_bot h_indep, finrank_obstacles_order0 h_indep, ?_⟩
  ·
    intro ε hε0 hε ρ
    have hsol := weakGauss_gaussRightInv h_indep hε0 hε ρ
    have hR3 : weakGaussR3 e₁ e₂ ε (gaussRightInv e₁ e₂ ε ρ) = zeroExt ρ := by
      rw [weakGaussR3_apply, hsol]
    have hbd := norm_gaussRightInv_le e₁ e₂ hε0 hε ρ
    refine ⟨hsol, hR3, H01.supportedInB_val _, hbd, ?_, ?_⟩
    · intro htc
      simpa [htc] using hbd
    · intro φ hφ
      rw [← weakGauss_distributional e₁ e₂ ε (gaussRightInv e₁ e₂ ε ρ) hφ, hsol]
  ·
    intro ρ htc
    constructor
    · refine ⟨C_unif e₁ e₂ * epsThreshold e₁ e₂ * ‖ρ‖ + C_ch e₁ e₂ * ‖totalCharge ρ‖ + 1,
        by
          have h1 := C_unif_pos e₁ e₂
          have h2 := epsThreshold_pos e₁ e₂
          have h3 := C_ch_pos e₁ e₂
          have h4 : 0 ≤ C_unif e₁ e₂ * epsThreshold e₁ e₂ * ‖ρ‖ := by positivity
          have h5 : 0 ≤ C_ch e₁ e₂ * ‖totalCharge ρ‖ := by positivity
          linarith,
        fun ε hε0 hε => ⟨gaussRightInv e₁ e₂ ε ρ, weakGauss_gaussRightInv h_indep hε0 hε ρ, ?_⟩⟩
      have hbd := norm_gaussRightInv_le e₁ e₂ hε0 hε ρ
      have hmul := mul_le_mul_of_nonneg_left hbd hε0.le
      have hcancel : |ε| * (C_ch e₁ e₂ / |ε| * ‖totalCharge ρ‖) = C_ch e₁ e₂ * ‖totalCharge ρ‖ := by
        rw [← mul_assoc, mul_div_cancel₀ _ hε0.ne']
      rw [mul_add, hcancel] at hmul
      have h1 : |ε| * (C_unif e₁ e₂ * ‖ρ‖) ≤ C_unif e₁ e₂ * epsThreshold e₁ e₂ * ‖ρ‖ := by
        have hnn : 0 ≤ C_unif e₁ e₂ * ‖ρ‖ := mul_nonneg (C_unif_pos e₁ e₂).le (norm_nonneg ρ)
        exact (mul_le_mul_of_nonneg_right hε hnn).trans (le_of_eq (by ring))
      linarith
    · refine ⟨c_low e₁ e₂ * ‖totalCharge ρ‖,
        mul_pos (c_low_pos e₁ e₂) (norm_pos_iff.mpr htc),
        fun ε _ E hE => (weakGauss_universal_lower_bound e₁ e₂ ε ρ E hE).1⟩
  ·
    have hexp := weakGauss_expansion e₁ e₂
    have hC : 0 < ‖weakBracketOp e₁ e₂‖ + 1 := by linarith [norm_nonneg (weakBracketOp e₁ e₂)]
    have hcomp : Gromov.Physics.Projected.Completes (gaussTaylorCoeff e₁ e₂ 0) colorBumpMap :=
      weakNegDivB_completes
    have htop := obstacles_order1_eq_bot h_indep
    intro ρ
    have hord0 := Gromov.Physics.Projected.order_iff_jet hexp hC hcomp htop (0 : Fin 2) ρ
    have hstrat : (∃ u, Gromov.Physics.Projected.block 1 (gaussTaylorCoeff e₁ e₂) u =
        Gromov.Physics.Projected.slot (0 : Fin 2) ρ) ↔ totalCharge ρ = 0 := by
      change ρ ∈ Gromov.Physics.Projected.stratum (gaussTaylorCoeff e₁ e₂) (0 : Fin 2) ↔ _
      rw [stratum_order0_eq_zeroCharge h_indep, mem_zeroChargeL2_iff]
    have hiff0 : Gromov.Physics.Projected.HasOrder (weakGauss e₁ e₂) 0 ρ ↔ totalCharge ρ = 0 :=
      hord0.trans hstrat
    have hneeds1 : totalCharge ρ ≠ 0 → Gromov.Physics.Projected.NeedsOrder (weakGauss e₁ e₂) 1 ρ :=
      fun hne => (Gromov.Physics.Projected.fixed_source hexp hC hcomp htop (0 : Fin 2) ρ).2
        (fun ho => hne (hiff0.mp ho))
    have hord1 : Gromov.Physics.Projected.HasOrder (weakGauss e₁ e₂) 1 ρ :=
      (Gromov.Physics.Projected.all_orders_iff hexp hC hcomp).mpr htop ρ
    exact ⟨hiff0, hneeds1, hord1⟩

theorem nearFlatGaussCostTarget_std : NearFlatGaussCostTarget stdAxis1 stdAxis2 := by
  apply nearFlatGaussCostTarget
  intro h0
  have := congrFun h0 2
  simp [stdAxis1, stdAxis2, su2, su2Bracket, eVec] at this

theorem nearFlatGaussCostTarget_e12 : NearFlatGaussCostTarget (eVec 1) (eVec 2) := by
  apply nearFlatGaussCostTarget
  intro h0
  have := congrFun h0 0
  simp [su2, su2Bracket, eVec] at this

end Gromov.Physics.YangMills.WeakGauss
end
