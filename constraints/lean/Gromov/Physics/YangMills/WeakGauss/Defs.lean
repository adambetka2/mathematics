module

public import Gromov.Physics.YangMills.Defs
public import Gromov.Physics.Einstein.FlatCorrection.Projection
public import Gromov.Physics.Projected.Codimension

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology RealInnerProductSpace
open Filter Topology Set MeasureTheory
open Gromov.Physics Gromov.Physics.YangMills Gromov.Physics.Einstein.FlatCorrection

namespace Gromov.Physics.YangMills.WeakGauss

lemma memLp_unitBall_of_continuous {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Vec 3 → V} (hf : Continuous f) :
    MemLp f 2 (volume.restrict unitBall) := by
  obtain ⟨C, hC⟩ := (closedBallE_isCompact 1).exists_bound_of_continuousOn hf.continuousOn
  refine (memLp_const C).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem unitBall_measurableSet] with x hx
  exact hC x (unitBall_subset_closedBallE_one hx)

@[ext]
structure YM1Form where
  comp : Fin 3 → EuclVec

namespace YM1Form

instance : Zero YM1Form := ⟨⟨fun _ => 0⟩⟩
instance : Add YM1Form := ⟨fun u v => ⟨fun i => u.comp i + v.comp i⟩⟩
instance : Neg YM1Form := ⟨fun u => ⟨fun i => -u.comp i⟩⟩
instance : Sub YM1Form := ⟨fun u v => ⟨fun i => u.comp i - v.comp i⟩⟩
instance : SMul ℝ YM1Form := ⟨fun c u => ⟨fun i => c • u.comp i⟩⟩

@[simp] lemma zero_comp (i : Fin 3) : (0 : YM1Form).comp i = 0 := rfl
@[simp] lemma add_comp (u v : YM1Form) (i : Fin 3) : (u + v).comp i = u.comp i + v.comp i := rfl
@[simp] lemma neg_comp (u : YM1Form) (i : Fin 3) : (-u).comp i = -u.comp i := rfl
@[simp] lemma sub_comp (u v : YM1Form) (i : Fin 3) : (u - v).comp i = u.comp i - v.comp i := rfl
@[simp] lemma smul_comp (c : ℝ) (u : YM1Form) (i : Fin 3) : (c • u).comp i = c • u.comp i := rfl

instance : AddCommGroup YM1Form where
  add_assoc a b c := by ext i k; simp [add_assoc]
  zero_add a := by ext i k; simp
  add_zero a := by ext i k; simp
  add_comm a b := by ext i k; simp [add_comm]
  neg_add_cancel a := by ext i k; simp
  sub_eq_add_neg a b := by ext i k; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ YM1Form where
  one_smul a := by ext i k; simp
  mul_smul r s a := by ext i k; simp [mul_smul]
  smul_zero r := by ext i k; simp
  smul_add r a b := by ext i k; simp [smul_add]
  add_smul r s a := by ext i k; simp [add_smul]
  zero_smul a := by ext i k; simp

@[instance_reducible]
def innerCore : InnerProductSpace.Core ℝ YM1Form where
  inner u v := ∑ i : Fin 3, ⟪u.comp i, v.comp i⟫
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial, real_inner_comm]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact Finset.sum_nonneg fun _ _ => real_inner_self_nonneg
  definite u hu := by
    apply YM1Form.ext
    funext i
    have hi : ⟪u.comp i, u.comp i⟫ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => real_inner_self_nonneg).mp hu i (Finset.mem_univ i)
    exact inner_self_eq_zero.mp hi
  add_left u v w := by
    simp only [add_comp, inner_add_left, Finset.sum_add_distrib]
  smul_left u v r := by
    simp only [starRingEnd_apply, star_trivial, smul_comp, inner_smul_left, Finset.mul_sum]

instance : NormedAddCommGroup YM1Form := innerCore.toNormedAddCommGroup
instance : InnerProductSpace ℝ YM1Form := InnerProductSpace.ofCore innerCore.toCore

lemma inner_def (u v : YM1Form) : ⟪u, v⟫ = ∑ i : Fin 3, ⟪u.comp i, v.comp i⟫ := rfl

lemma norm_sq_eq (u : YM1Form) : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.comp i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def]
  exact Finset.sum_congr rfl fun i _ => real_inner_self_eq_norm_sq (u.comp i)

lemma norm_comp_le (u : YM1Form) (i : Fin 3) : ‖u.comp i‖ ≤ ‖u‖ := by
  have hsq : ‖u.comp i‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq]
    exact Finset.single_le_sum (f := fun j => ‖u.comp j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg (u.comp i), norm_nonneg u]

def toEucl9 : YM1Form ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun u => WithLp.toLp 2 fun p : Fin 3 × Fin 3 => u.comp p.1 p.2
      invFun := fun v => ⟨fun i => WithLp.toLp 2 fun a : Fin 3 => v (i, a)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun u => by ext i a; rfl
      right_inv := fun v => by ext ⟨i, a⟩; rfl }
    (fun u => by
      change ‖(WithLp.toLp 2 fun p : Fin 3 × Fin 3 => u.comp p.1 p.2 :
          EuclideanSpace ℝ (Fin 3 × Fin 3))‖ ≤ ‖u‖
      have hsq : ‖(WithLp.toLp 2 fun p : Fin 3 × Fin 3 => u.comp p.1 p.2 :
          EuclideanSpace ℝ (Fin 3 × Fin 3))‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            norm_sq_eq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      nlinarith [norm_nonneg (WithLp.toLp 2 fun p : Fin 3 × Fin 3 => u.comp p.1 p.2 :
        EuclideanSpace ℝ (Fin 3 × Fin 3)), norm_nonneg u])
    (fun v => by
      change ‖(⟨fun i => WithLp.toLp 2 fun a : Fin 3 => v (i, a)⟩ : YM1Form)‖ ≤ ‖v‖
      have hsq : ‖(⟨fun i => WithLp.toLp 2 fun a : Fin 3 => v (i, a)⟩ : YM1Form)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [norm_sq_eq, EuclideanSpace.norm_eq,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      nlinarith [norm_nonneg (⟨fun i => WithLp.toLp 2 fun a : Fin 3 => v (i, a)⟩ : YM1Form),
        norm_nonneg v])

instance : FiniteDimensional ℝ YM1Form :=
  FiniteDimensional.of_injective toEucl9.toLinearMap toEucl9.injective

instance : CompleteSpace YM1Form := FiniteDimensional.completeSpace ℝ YM1Form

theorem finrank_eq : Module.finrank ℝ YM1Form = 9 := by
  rw [toEucl9.toLinearEquiv.finrank_eq, finrank_euclideanSpace]
  simp

def compCLM (i : Fin 3) : YM1Form →L[ℝ] EuclVec :=
  LinearMap.mkContinuous
    { toFun := fun u => u.comp i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun u => by simpa using norm_comp_le u i)

@[simp] lemma compCLM_apply (i : Fin 3) (u : YM1Form) : compCLM i u = u.comp i := rfl

lemma opNorm_compCLM_le (i : Fin 3) : ‖compCLM i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by simpa using norm_comp_le u i

def singleCLM (i : Fin 3) : EuclVec →L[ℝ] YM1Form :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun j => if j = i then v else 0⟩
      map_add' := fun u v => by ext j a; by_cases h : j = i <;> simp [h]
      map_smul' := fun c u => by ext j a; by_cases h : j = i <;> simp [h] }
    1 (fun v => by
      change ‖(⟨fun j => if j = i then v else 0⟩ : YM1Form)‖ ≤ 1 * ‖v‖
      have hsq : ‖(⟨fun j => if j = i then v else 0⟩ : YM1Form)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [norm_sq_eq]
        simp [apply_ite]
      nlinarith [norm_nonneg (⟨fun j => if j = i then v else 0⟩ : YM1Form), norm_nonneg v])

@[simp] lemma singleCLM_comp (i j : Fin 3) (v : EuclVec) :
    (singleCLM i v).comp j = if j = i then v else 0 := rfl

lemma norm_singleCLM (i : Fin 3) (v : EuclVec) : ‖singleCLM i v‖ = ‖v‖ := by
  have hsq : ‖singleCLM i v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq]
    simp [singleCLM_comp, apply_ite]
  nlinarith [norm_nonneg (singleCLM i v), norm_nonneg v]

def colorLiftCLM (a : Fin 3) : EuclVec →L[ℝ] YM1Form :=
  ∑ i : Fin 3, (singleCLM i).comp ((euclBasisCLM a).comp (EuclideanSpace.proj i))

@[simp] lemma colorLiftCLM_comp (a i : Fin 3) (v : EuclVec) :
    (colorLiftCLM a v).comp i = (v i) • toE3 (eVec a) := by
  have hcomp : ∀ (s : Finset (Fin 3)) (f : Fin 3 → YM1Form),
      (∑ j ∈ s, f j).comp i = ∑ j ∈ s, (f j).comp i := fun s f => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s hj ih => rw [Finset.sum_cons, Finset.sum_cons, add_comp, ih]
  have hsum : (colorLiftCLM a) v =
      ∑ j : Fin 3, singleCLM j (euclBasisCLM a (EuclideanSpace.proj j v)) := by
    simp [colorLiftCLM]
  rw [hsum, hcomp]
  simp [singleCLM_comp, euclBasisCLM_apply]

lemma norm_colorLiftCLM (a : Fin 3) (v : EuclVec) : ‖colorLiftCLM a v‖ = ‖v‖ := by
  have he : ‖toE3 (eVec a)‖ = 1 := by
    rw [norm_toE3, euclNorm, euclNormSq]
    simp [eVec, Pi.single_apply]
  have hsq : ‖colorLiftCLM a v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [colorLiftCLM_comp, norm_smul, he, mul_one]
  nlinarith [norm_nonneg (colorLiftCLM a v), norm_nonneg v]

def tensorCLM (w : EuclVec) : EuclVec →L[ℝ] YM1Form :=
  ∑ i : Fin 3, (singleCLM i).comp ((EuclideanSpace.proj i).smulRight w)

@[simp] lemma tensorCLM_comp (w u : EuclVec) (i : Fin 3) :
    (tensorCLM w u).comp i = (u i) • w := by
  have hcomp : ∀ (s : Finset (Fin 3)) (f : Fin 3 → YM1Form),
      (∑ j ∈ s, f j).comp i = ∑ j ∈ s, (f j).comp i := fun s f => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s hj ih => rw [Finset.sum_cons, Finset.sum_cons, add_comp, ih]
  have hsum : (tensorCLM w) u =
      ∑ j : Fin 3, singleCLM j ((EuclideanSpace.proj j u) • w) := by
    simp [tensorCLM]
  rw [hsum, hcomp]
  simp [singleCLM_comp]

def toRaw (u : YM1Form) (i : Fin 3) : Vec 3 := ofE3 (u.comp i)

def ofRaw (v : Fin 3 → Vec 3) : YM1Form := ⟨fun i => toE3 (v i)⟩

@[simp] lemma toRaw_ofRaw (v : Fin 3 → Vec 3) : (ofRaw v).toRaw = v := rfl
@[simp] lemma ofRaw_toRaw (u : YM1Form) : ofRaw u.toRaw = u := by ext i a; rfl

def toYMField (E : Vec 3 → YM1Form) : YMField 3 3 := fun x => (E x).toRaw

end YM1Form

def weakNegDiv : H01 YM1Form →L[ℝ] L2R3 EuclVec :=
  let inc : H01 YM1Form →L[ℝ] H1Space YM1Form := (H01Submodule YM1Form).subtypeL;
  -(∑ i : Fin 3, (compL2R3 (YM1Form.compCLM i)).comp ((H1Space.d1CLM i).comp inc))

lemma weakNegDiv_apply (E : H01 YM1Form) :
    weakNegDiv E = - ∑ i : Fin 3, compL2R3 (YM1Form.compCLM i) (E.1.d1 i) := by
  simp [weakNegDiv]
  rfl

lemma weakNegDiv_supportedInB (E : H01 YM1Form) : SupportedInB (weakNegDiv E) := by
  have hsum : ∀ (s : Finset (Fin 3)) (f : Fin 3 → L2R3 EuclVec),
      (∀ i ∈ s, SupportedInB (f i)) → SupportedInB (∑ i ∈ s, f i) := by
    intro s f hf
    induction s using Finset.cons_induction with
    | empty => simpa using supportedInB_zero
    | cons i s hi ih =>
      rw [Finset.sum_cons]
      exact (hf i (Finset.mem_cons_self i s)).add (ih fun j hj => hf j (Finset.mem_cons_of_mem hj))
  rw [weakNegDiv_apply]
  have h := hsum Finset.univ (fun i => compL2R3 (YM1Form.compCLM i) (E.1.d1 i))
    fun i _ => compL2R3_supportedInB _ (H01.supportedInB_d1 E i)
  simpa using h.smul (-1 : ℝ)

def weakNegDivB : H01 YM1Form →L[ℝ] L2B EuclVec :=
  restrictB.comp weakNegDiv

lemma zeroExt_weakNegDivB (E : H01 YM1Form) :
    zeroExt (weakNegDivB E) = weakNegDiv E :=
  zeroExt_restrictB_of_supportedInB (weakNegDiv_supportedInB E)

lemma l2R3_sum_coeFn {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {ι : Type*} (s : Finset ι) (f : ι → L2R3 W) (g : ι → Vec 3 → W)
    (hfg : ∀ a ∈ s, (f a : Vec 3 → W) =ᵐ[volume] g a) :
    ((∑ a ∈ s, f a : L2R3 W) : Vec 3 → W) =ᵐ[volume] fun x => ∑ a ∈ s, g a x := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    exact (Lp.coeFn_zero W 2 (volume : Measure (Vec 3))).mono fun x hx => by
      dsimp only; rw [Finset.sum_empty, Finset.sum_empty]; exact hx
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    filter_upwards [Lp.coeFn_add (f a) (∑ b ∈ s, f b), hfg a (Finset.mem_cons_self a s),
      ih fun b hb => hfg b (Finset.mem_cons_of_mem hb)] with x hadd ha' hs'
    rw [hadd, Pi.add_apply, ha', hs', Finset.sum_cons]

lemma l2B_sum_coeFn {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {ι : Type*} (s : Finset ι) (f : ι → L2B W) (g : ι → Vec 3 → W)
    (hfg : ∀ a ∈ s, (f a : Vec 3 → W) =ᵐ[volume.restrict unitBall] g a) :
    ((∑ a ∈ s, f a : L2B W) : Vec 3 → W) =ᵐ[volume.restrict unitBall] fun x => ∑ a ∈ s, g a x := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    exact (Lp.coeFn_zero W 2 (volume.restrict unitBall)).mono fun x hx => by
      dsimp only; rw [Finset.sum_empty, Finset.sum_empty]; exact hx
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    filter_upwards [Lp.coeFn_add (f a) (∑ b ∈ s, f b), hfg a (Finset.mem_cons_self a s),
      ih fun b hb => hfg b (Finset.mem_cons_of_mem hb)] with x hadd ha' hs'
    rw [hadd, Pi.add_apply, ha', hs', Finset.sum_cons]

theorem ymGauss_zero_eq (E : YMField 3 3) (x : Vec 3) :
    ymGauss su2 0 E x = -∑ i : Fin 3, pderiv i (fun y => E y i) x := by
  unfold ymGauss
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change pderiv i (fun y => E y i) x + su2.bracket 0 (E x i) = _
  rw [su2.bracket_zero_left, add_zero]

theorem ymCovDeriv_zero_eq (φ : YMGauge 3 3) (x : Vec 3) (i : Fin 3) :
    ymCovDeriv su2 0 φ x i = pderiv i φ x := by
  unfold ymCovDeriv
  change pderiv i φ x + su2.bracket 0 (φ x) = _
  rw [su2.bracket_zero_left, add_zero]

theorem weakNegDiv_embedH01 (E : CcInfB YM1Form) :
    (weakNegDiv (embedH01 E) : Vec 3 → EuclVec) =ᵐ[volume]
      fun x => toE3 (ymGauss su2 0 (YM1Form.toYMField E.1) x) := by
  have hd1 : ∀ i : Fin 3,
      (compL2R3 (YM1Form.compCLM i) ((embedH01 E).1.d1 i) : Vec 3 → EuclVec) =ᵐ[volume]
        fun x => toE3 (pderiv i (fun y => YM1Form.toYMField E.1 y i) x) := fun i => by
    filter_upwards [compL2R3_coeFn (YM1Form.compCLM i) ((embedH01 E).1.d1 i),
      embedL2R3_coeFn (pderivCcInfB i E)] with x h1 h2
    rw [h1]
    change (YM1Form.compCLM i) ((embedL2R3 (pderivCcInfB i E) : Vec 3 → YM1Form) x) = _
    rw [h2]
    change (YM1Form.compCLM i) (pderiv i E.1 x) = _
    have hcd := ((YM1Form.compCLM i).hasFDerivAt.comp x (E.2.1.differentiable (by simp) x).hasFDerivAt).fderiv
    have hcomp : (YM1Form.compCLM i) (pderiv i E.1 x) = pderiv i (fun y => (E.1 y).comp i) x := by
      change (YM1Form.compCLM i) (fderiv ℝ E.1 x (eVec i)) =
        fderiv ℝ (YM1Form.compCLM i ∘ E.1) x (eVec i)
      rw [hcd]; rfl
    rw [hcomp]
    have hcd2 := (ofE3.hasFDerivAt.comp x
      (((YM1Form.compCLM i).contDiff.comp E.2.1).differentiable (by simp) x).hasFDerivAt).fderiv
    have hraw : ofE3 (pderiv i (fun y => (E.1 y).comp i) x) =
        pderiv i (fun y => YM1Form.toYMField E.1 y i) x := by
      change ofE3 (fderiv ℝ (⇑(YM1Form.compCLM i) ∘ E.1) x (eVec i)) =
        fderiv ℝ (⇑ofE3 ∘ ⇑(YM1Form.compCLM i) ∘ E.1) x (eVec i)
      rw [hcd2]; rfl
    rw [← hraw, toE3_ofE3]
  rw [weakNegDiv_apply]
  filter_upwards [Lp.coeFn_neg (∑ i : Fin 3, compL2R3 (YM1Form.compCLM i) ((embedH01 E).1.d1 i)),
    l2R3_sum_coeFn Finset.univ _ _ fun i _ => hd1 i] with x hneg hsum
  rw [hneg, Pi.neg_apply, hsum, ymGauss_zero_eq, map_neg, map_sum]

theorem weakNegDiv_distributional (E : H01 YM1Form) {φ : YMGauge 3 3} (hφ : ContDiff ℝ ∞ φ) :
    ∫ x : Vec 3, ⟪(weakNegDiv E : Vec 3 → EuclVec) x, toE3 (φ x)⟫ =
      ∫ x : Vec 3, ∑ i : Fin 3,
        ⟪((E.1.val : Vec 3 → YM1Form) x).comp i, toE3 (ymCovDeriv su2 0 φ x i)⟫ := by
  let χ := unitBallCutoff
  let φχ : Vec 3 → Vec 3 := fun x a => χ x * φ x a
  have hφχ_a : ∀ a : Fin 3, ContDiff ℝ ∞ (fun x => φχ x a) := fun a =>
    unitBallCutoff_contDiff.mul (contDiff_pi.mp hφ a)
  have hφχ_cs : ∀ a : Fin 3, HasCompactSupport (fun x => φχ x a) := fun a =>
    unitBallCutoff_hasCompactSupport.mul_right
  have hφ_eq : ∀ x ∈ unitBall, φχ x = φ x := fun x hx => by
    funext a; simp [φχ, χ, unitBallCutoff_eq_one_of_mem hx]
  have hφ_d1 : ∀ (i a : Fin 3), ∀ x ∈ unitBall,
      pderiv i (fun y => φχ y a) x = pderiv i (fun y => φ y a) x := fun i a x hx => by
    have hev : (fun y => φχ y a) =ᶠ[𝓝 x] (fun y => φ y a) := by
      filter_upwards [unitBall_isOpen.mem_nhds hx] with y hy
      exact congrFun (hφ_eq y hy) a
    exact pderiv_congr i hev
  have hinner_coord : ∀ u v : EuclVec, ⟪u, v⟫ = ∑ a : Fin 3, v a * u a := fun u v => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    unfold dotProduct
    exact Finset.sum_congr rfl fun a _ => by simp [mul_comm]
  have hpderiv_coord_eval : ∀ (i a : Fin 3) (x : Vec 3),
      (pderiv i φ x) a = pderiv i (fun y => φ y a) x := fun i a x => by
    have hproj : ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a
        (fderiv ℝ φ x (eVec i)) =
        fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a) ∘ φ) x (eVec i) := by
      rw [((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).hasFDerivAt.comp x
        (hφ.differentiable (by simp) x).hasFDerivAt).fderiv]; rfl
    exact hproj

  have hlhs : ∫ x : Vec 3, ⟪(weakNegDiv E : Vec 3 → EuclVec) x, toE3 (φ x)⟫ =
      ∫ x : Vec 3, ⟪(weakNegDiv E : Vec 3 → EuclVec) x, toE3 (φχ x)⟫ := by
    refine integral_congr_ae ?_
    filter_upwards [weakNegDiv_supportedInB E] with x hx
    by_cases hm : x ∈ unitBall
    · rw [hφ_eq x hm]
    · simp [hx hm]
  have hrhs : ∫ x : Vec 3, ∑ i : Fin 3,
        ⟪((E.1.val : Vec 3 → YM1Form) x).comp i, toE3 (ymCovDeriv su2 0 φ x i)⟫ =
      ∫ x : Vec 3, ∑ i : Fin 3, ∑ a : Fin 3,
        pderiv i (fun y => φχ y a) x * (((E.1.val : Vec 3 → YM1Form) x).comp i a) := by
    refine integral_congr_ae ?_
    filter_upwards [H01.supportedInB_val E] with x hx
    by_cases hm : x ∈ unitBall
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [ymCovDeriv_zero_eq, hinner_coord]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [toE3_apply, hpderiv_coord_eval, hφ_d1 i a x hm]
    · simp [hx hm]
  rw [hlhs, hrhs]

  let entryCLM : Fin 3 → Fin 3 → YM1Form →L[ℝ] ℝ := fun i a =>
    (EuclideanSpace.proj a).comp (YM1Form.compCLM i)
  have hint_d1 : ∀ (i a : Fin 3),
      Integrable (fun x : Vec 3 => φχ x a * ((compL2R3 (YM1Form.compCLM i) (E.1.d1 i) : Vec 3 → EuclVec) x a)) volume :=
    fun i a =>
      (integrable_smul_L2R3 (hφχ_a a) (hφχ_cs a) (compL2R3 (entryCLM i a) (E.1.d1 i))).congr (by
        filter_upwards [compL2R3_coeFn (entryCLM i a) (E.1.d1 i),
          compL2R3_coeFn (YM1Form.compCLM i) (E.1.d1 i)] with x h1 h2
        rw [h1, h2]; rfl)
  have hint_val : ∀ (i a : Fin 3),
      Integrable (fun x : Vec 3 => pderiv i (fun y => φχ y a) x * (((E.1.val : Vec 3 → YM1Form) x).comp i a)) volume :=
    fun i a =>
      (integrable_smul_L2R3 (pderiv_contDiff i (hφχ_a a)) (hasCompactSupport_pderiv i (hφχ_cs a))
        (compL2R3 (entryCLM i a) E.1.val)).congr (by
          filter_upwards [compL2R3_coeFn (entryCLM i a) E.1.val] with x h1
          rw [h1]; rfl)
  have hwd_pair : ∀ (i a : Fin 3),
      - ∫ x : Vec 3, φχ x a * ((compL2R3 (YM1Form.compCLM i) (E.1.d1 i) : Vec 3 → EuclVec) x a) =
        ∫ x : Vec 3, pderiv i (fun y => φχ y a) x * (((E.1.val : Vec 3 → YM1Form) x).comp i a) := by
    intro i a
    have hwd := (E.1.hasWeakDeriv i).comp_clm (entryCLM i a) (fun y => φχ y a) (hφχ_a a) (hφχ_cs a)
    have hL : ∫ x : Vec 3, pderiv i (fun y => φχ y a) x • (compL2R3 (entryCLM i a) E.1.val : Vec 3 → ℝ) x =
        ∫ x : Vec 3, pderiv i (fun y => φχ y a) x * (((E.1.val : Vec 3 → YM1Form) x).comp i a) := by
      refine integral_congr_ae ?_
      filter_upwards [compL2R3_coeFn (entryCLM i a) E.1.val] with x hx
      rw [hx]; rfl
    have hR : ∫ x : Vec 3, φχ x a • (compL2R3 (entryCLM i a) (E.1.d1 i) : Vec 3 → ℝ) x =
        ∫ x : Vec 3, φχ x a * ((compL2R3 (YM1Form.compCLM i) (E.1.d1 i) : Vec 3 → EuclVec) x a) := by
      refine integral_congr_ae ?_
      filter_upwards [compL2R3_coeFn (entryCLM i a) (E.1.d1 i),
        compL2R3_coeFn (YM1Form.compCLM i) (E.1.d1 i)] with x h1 h2
      rw [h1, h2]; rfl
    rw [hL, hR] at hwd
    exact hwd.symm

  have hlhs_ae : (fun x : Vec 3 => ⟪(weakNegDiv E : Vec 3 → EuclVec) x, toE3 (φχ x)⟫) =ᵐ[volume]
      fun x => - ∑ i : Fin 3, ∑ a : Fin 3,
        φχ x a * ((compL2R3 (YM1Form.compCLM i) (E.1.d1 i) : Vec 3 → EuclVec) x a) := by
    rw [weakNegDiv_apply]
    filter_upwards [Lp.coeFn_neg (∑ i : Fin 3, compL2R3 (YM1Form.compCLM i) (E.1.d1 i)),
      l2R3_sum_coeFn Finset.univ (fun i => compL2R3 (YM1Form.compCLM i) (E.1.d1 i))
        (fun i x => (compL2R3 (YM1Form.compCLM i) (E.1.d1 i) : Vec 3 → EuclVec) x)
        (fun _ _ => EventuallyEq.rfl)] with x hneg hsum
    rw [hneg, Pi.neg_apply, hsum, inner_neg_left, sum_inner]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => hinner_coord _ _)
  rw [integral_congr_ae hlhs_ae, integral_neg,
    integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun a _ => hint_d1 i a,
    integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun a _ => hint_val i a,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum Finset.univ fun a _ => hint_d1 i a,
    integral_finsetSum Finset.univ fun a _ => hint_val i a,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => hwd_pair i a

def constColorL2 (a : Fin 3) : L2B EuclVec :=
  (memLp_const (toE3 (eVec a))).toLp (fun _ => toE3 (eVec a))

lemma constColorL2_coeFn (a : Fin 3) :
    (constColorL2 a : Vec 3 → EuclVec) =ᵐ[volume.restrict unitBall] fun _ => toE3 (eVec a) :=
  MemLp.coeFn_toLp (memLp_const (toE3 (eVec a)))

def FlatColorKernelL2 : Submodule ℝ (L2B EuclVec) :=
  Submodule.span ℝ (Set.range constColorL2)

lemma constColorL2_linearIndependent : LinearIndependent ℝ constColorL2 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hae : (fun _ : Vec 3 => ∑ a : Fin 3, c a • toE3 (eVec a)) =ᵐ[volume.restrict unitBall] 0 := by
    have hsum := l2B_sum_coeFn Finset.univ (fun a => c a • constColorL2 a)
      (fun a _ => c a • toE3 (eVec a)) (fun a _ => by
        filter_upwards [Lp.coeFn_smul (c a) (constColorL2 a), constColorL2_coeFn a] with x h1 h2
        rw [h1, Pi.smul_apply, h2])
    rw [hc] at hsum
    exact hsum.symm.trans (Lp.coeFn_zero EuclVec 2 (volume.restrict unitBall))
  have h0_mem : (0 : Vec 3) ∈ unitBall := by simp [unitBall, euclNormSq]
  have hpt : ∑ a : Fin 3, c a • toE3 (eVec a) = 0 :=
    Measure.eqOn_open_of_ae_eq hae unitBall_isOpen continuousOn_const continuousOn_const h0_mem
  intro a
  have ha := congrArg (fun v : EuclVec => v a) hpt
  simpa [eVec, Pi.single_apply] using ha

theorem finrank_flatColorKernelL2 : Module.finrank ℝ FlatColorKernelL2 = 3 := by
  rw [FlatColorKernelL2, finrank_span_eq_card constColorL2_linearIndependent, Fintype.card_fin]

def colorCharge (a : Fin 3) : L2B EuclVec →L[ℝ] ℝ :=
  innerSL ℝ (constColorL2 a)

lemma colorCharge_eq_integral (a : Fin 3) (ρ : L2B EuclVec) :
    colorCharge a ρ = ∫ x in unitBall, ((ρ : Vec 3 → EuclVec) x a) := by
  unfold colorCharge
  rw [innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [constColorL2_coeFn a] with x hx
  rw [hx, EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct
  simp [eVec, Pi.single_apply]

def totalCharge : L2B EuclVec →L[ℝ] EuclVec :=
  ∑ a : Fin 3, (colorCharge a).smulRight (toE3 (eVec a))

lemma totalCharge_apply (ρ : L2B EuclVec) :
    totalCharge ρ = ∑ a : Fin 3, (colorCharge a ρ) • toE3 (eVec a) := by
  simp [totalCharge]

@[simp] lemma totalCharge_coord (ρ : L2B EuclVec) (a : Fin 3) :
    totalCharge ρ a = colorCharge a ρ := by
  rw [totalCharge_apply]
  simp [eVec, Pi.single_apply]

lemma totalCharge_eq_integral (ρ : L2B EuclVec) :
    totalCharge ρ = ∫ x in unitBall, (ρ : Vec 3 → EuclVec) x := by
  ext a
  rw [totalCharge_coord, colorCharge_eq_integral]
  have hint : Integrable (ρ : Vec 3 → EuclVec) (volume.restrict unitBall) := integrable_of_L2B ρ
  exact (EuclideanSpace.proj a).integral_comp_comm hint

lemma totalCharge_eq_zero_iff (ρ : L2B EuclVec) :
    totalCharge ρ = 0 ↔ ∀ a : Fin 3, colorCharge a ρ = 0 := by
  constructor
  · intro h a; rw [← totalCharge_coord, h]; rfl
  · intro h; ext a; rw [totalCharge_coord, h a]; rfl

def ZeroChargeL2 : Submodule ℝ (L2B EuclVec) :=
  LinearMap.ker totalCharge.toLinearMap

lemma mem_zeroChargeL2_iff (ρ : L2B EuclVec) :
    ρ ∈ ZeroChargeL2 ↔ totalCharge ρ = 0 := Iff.rfl

lemma isClosed_zeroChargeL2 : IsClosed (ZeroChargeL2 : Set (L2B EuclVec)) :=
  isClosed_eq totalCharge.continuous continuous_const

def colorBumpCcInf (a : Fin 3) : CcInfB EuclVec :=
  ⟨fun x => bumpEta x • toE3 (eVec a),
   bumpEta_contDiff.smul contDiff_const,
   bumpEta_hasCompactSupport.smul_right,
   (tsupport_smul_subset_left bumpEta (fun _ => toE3 (eVec a))).trans bumpEta_tsupport_subset_unitBall⟩

def colorBumpL2 (a : Fin 3) : L2B EuclVec :=
  embedL2B (colorBumpCcInf a)

def colorBumpMap : EuclVec →L[ℝ] L2B EuclVec :=
  ∑ a : Fin 3, (EuclideanSpace.proj a).smulRight (colorBumpL2 a)

lemma colorBumpMap_apply (c : EuclVec) :
    colorBumpMap c = ∑ a : Fin 3, (c a) • colorBumpL2 a := by
  simp [colorBumpMap]

theorem colorCharge_colorBumpL2 (a b : Fin 3) :
    colorCharge b (colorBumpL2 a) = if a = b then 1 else 0 := by
  rw [colorCharge_eq_integral]
  have h1 : ∫ x in unitBall, (colorBumpL2 a : Vec 3 → EuclVec) x b =
      ∫ x : Vec 3, bumpEta x * (if b = a then (1 : ℝ) else 0) := by
    rw [← integral_indicator unitBall_measurableSet]
    refine integral_congr_ae ?_
    have he := (ae_restrict_iff' unitBall_measurableSet).mp (embedL2B_coeFn (colorBumpCcInf a))
    filter_upwards [he] with x hx
    by_cases hm : x ∈ unitBall
    · rw [Set.indicator_of_mem hm]
      change ((embedL2B (colorBumpCcInf a) : Vec 3 → EuclVec) x) b = _
      rw [hx hm]
      simp [colorBumpCcInf, eVec, Pi.single_apply]
    · rw [Set.indicator_of_notMem hm]
      have hz : bumpEta x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hm (bumpEta_tsupport_subset_unitBall h)
      simp [hz]
  rw [h1]
  by_cases hab : a = b
  · subst hab; simp [bumpEta_integral]
  · have hba : b ≠ a := Ne.symm hab
    simp [hab, hba]

theorem totalCharge_colorBumpMap (c : EuclVec) :
    totalCharge (colorBumpMap c) = c := by
  ext b
  rw [totalCharge_coord, colorBumpMap_apply, map_sum]
  simp_rw [map_smul, smul_eq_mul, colorCharge_colorBumpL2, mul_ite, mul_one, mul_zero]
  simp

def projCharge : L2B EuclVec →L[ℝ] L2B EuclVec :=
  colorBumpMap.comp totalCharge

lemma projCharge_apply (ρ : L2B EuclVec) :
    projCharge ρ = ∑ a : Fin 3, (colorCharge a ρ) • colorBumpL2 a := by
  simp [projCharge, colorBumpMap_apply]

theorem totalCharge_projCharge (ρ : L2B EuclVec) :
    totalCharge (projCharge ρ) = totalCharge ρ :=
  totalCharge_colorBumpMap (totalCharge ρ)

theorem projCharge_idempotent : projCharge.comp projCharge = projCharge := by
  apply ContinuousLinearMap.ext
  intro ρ
  simp only [ContinuousLinearMap.comp_apply, projCharge, totalCharge_colorBumpMap]

theorem totalCharge_sub_projCharge (ρ : L2B EuclVec) :
    totalCharge (ρ - projCharge ρ) = 0 := by
  rw [map_sub, totalCharge_projCharge, sub_self]

theorem projCharge_eq_zero_iff (ρ : L2B EuclVec) :
    projCharge ρ = 0 ↔ totalCharge ρ = 0 := by
  constructor
  · intro h
    have := congrArg totalCharge h
    rw [totalCharge_projCharge, map_zero] at this
    exact this
  · intro h
    simp [projCharge, h]

def projChargeSmooth (ρ : Vec 3 → EuclVec) (x : Vec 3) : EuclVec :=
  bumpEta x • ∫ y : Vec 3, ρ y

def IsWeakFlatGaussKernel (φ : L2B EuclVec) : Prop :=
  ∀ E : CcInfB YM1Form,
    ∫ x in unitBall, ⟪toE3 (ymGauss su2 0 (YM1Form.toYMField E.1) x), (φ : Vec 3 → EuclVec) x⟫ = 0

def IsSmoothFlatGaussKernel (φ : YMGauge 3 3) : Prop :=
  ContDiff ℝ ∞ φ ∧ ∀ x ∈ unitBall, ∀ i : Fin 3, ymCovDeriv su2 0 φ x i = 0

theorem weakNegDivB_totalCharge_eq_zero (E : H01 YM1Form) :
    totalCharge (weakNegDivB E) = 0 := by
  rw [totalCharge_eq_zero_iff]
  intro a
  rw [colorCharge_eq_integral]
  have h1 : ∫ x in unitBall, (weakNegDivB E : Vec 3 → EuclVec) x a =
      ∫ x : Vec 3, ⟪(weakNegDiv E : Vec 3 → EuclVec) x, toE3 (eVec a)⟫ := by
    rw [← integral_indicator unitBall_measurableSet]
    refine integral_congr_ae ?_
    have hres := (ae_restrict_iff' unitBall_measurableSet).mp (restrictB_coeFn (weakNegDiv E))
    filter_upwards [hres, weakNegDiv_supportedInB E] with x hr hs
    by_cases hm : x ∈ unitBall
    · rw [Set.indicator_of_mem hm]
      change ((restrictB (weakNegDiv E) : Vec 3 → EuclVec) x) a = _
      rw [hr hm, EuclideanSpace.inner_eq_star_dotProduct]
      unfold dotProduct
      simp [eVec, Pi.single_apply]
    · rw [Set.indicator_of_notMem hm, hs hm, inner_zero_left]
  rw [h1, weakNegDiv_distributional E (φ := fun _ => eVec a) contDiff_const]
  simp [ymCovDeriv_zero_eq, pderiv_const]

theorem range_weakNegDivB_le_zeroCharge :
    LinearMap.range weakNegDivB.toLinearMap ≤ ZeroChargeL2 := by
  rintro _ ⟨E, rfl⟩
  exact weakNegDivB_totalCharge_eq_zero E

theorem flatColorKernelL2_subset_isWeakFlatGaussKernel {φ : L2B EuclVec}
    (hφ : φ ∈ FlatColorKernelL2) : IsWeakFlatGaussKernel φ := by
  intro E
  have hmem : ∀ ψ ∈ FlatColorKernelL2,
      ∫ x in unitBall, ⟪toE3 (ymGauss su2 0 (YM1Form.toYMField E.1) x), (ψ : Vec 3 → EuclVec) x⟫ = 0 := by
    intro ψ hψ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
    · rintro _ ⟨a, rfl⟩
      have hagree : (weakNegDivB (embedH01 E) : Vec 3 → EuclVec) =ᵐ[volume.restrict unitBall]
          fun x => toE3 (ymGauss su2 0 (YM1Form.toYMField E.1) x) :=
        (restrictB_coeFn (weakNegDiv (embedH01 E))).trans
          (ae_restrict_of_ae (weakNegDiv_embedH01 E))
      have hinner : ∫ x in unitBall, ⟪toE3 (ymGauss su2 0 (YM1Form.toYMField E.1) x),
            (constColorL2 a : Vec 3 → EuclVec) x⟫ =
          colorCharge a (weakNegDivB (embedH01 E)) := by
        rw [colorCharge, innerSL_apply_apply, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hagree] with x hx
        rw [hx, real_inner_comm]
      rw [hinner, ← totalCharge_coord, weakNegDivB_totalCharge_eq_zero]
      rfl
    · have h0 := Lp.coeFn_zero EuclVec 2 (volume.restrict unitBall)
      have hae : (fun x => ⟪toE3 (ymGauss su2 0 (YM1Form.toYMField E.1) x),
          ((0 : L2B EuclVec) : Vec 3 → EuclVec) x⟫) =ᵐ[volume.restrict unitBall] fun _ => (0 : ℝ) :=
        h0.mono fun x hx => by dsimp only; rw [hx, Pi.zero_apply, inner_zero_right]
      rw [integral_congr_ae hae, integral_zero]
    · intro u v _ _ hu hv
      have hym_lp : MemLp (fun x => toE3 (ymGauss su2 0 (YM1Form.toYMField E.1) x)) 2
          (volume.restrict unitBall) :=
        (Lp.memLp (weakNegDivB (embedH01 E))).ae_eq
          ((restrictB_coeFn _).trans (ae_restrict_of_ae (weakNegDiv_embedH01 E)))
      have hint_u : Integrable (fun x => ⟪toE3 (ymGauss su2 0 (YM1Form.toYMField E.1) x),
            (u : Vec 3 → EuclVec) x⟫) (volume.restrict unitBall) :=
        (L2.integrable_inner (hym_lp.toLp _) u).congr
          ((MemLp.coeFn_toLp hym_lp).mono fun x hx => by dsimp only; rw [hx])
      have hint_v : Integrable (fun x => ⟪toE3 (ymGauss su2 0 (YM1Form.toYMField E.1) x),
            (v : Vec 3 → EuclVec) x⟫) (volume.restrict unitBall) :=
        (L2.integrable_inner (hym_lp.toLp _) v).congr
          ((MemLp.coeFn_toLp hym_lp).mono fun x hx => by dsimp only; rw [hx])
      have hadd : (fun x => ⟪toE3 (ymGauss su2 0 (YM1Form.toYMField E.1) x),
            ((u + v : L2B EuclVec) : Vec 3 → EuclVec) x⟫) =ᵐ[volume.restrict unitBall]
          fun x => ⟪toE3 (ymGauss su2 0 (YM1Form.toYMField E.1) x), (u : Vec 3 → EuclVec) x⟫ +
            ⟪toE3 (ymGauss su2 0 (YM1Form.toYMField E.1) x), (v : Vec 3 → EuclVec) x⟫ :=
        (Lp.coeFn_add u v).mono fun x hx => by
          dsimp only; rw [hx, Pi.add_apply, inner_add_right]
      rw [integral_congr_ae hadd, integral_add hint_u hint_v, hu, hv, add_zero]
    · intro c u _ hu
      have hsm : (fun x => ⟪toE3 (ymGauss su2 0 (YM1Form.toYMField E.1) x),
            ((c • u : L2B EuclVec) : Vec 3 → EuclVec) x⟫) =ᵐ[volume.restrict unitBall]
          fun x => c * ⟪toE3 (ymGauss su2 0 (YM1Form.toYMField E.1) x), (u : Vec 3 → EuclVec) x⟫ :=
        (Lp.coeFn_smul c u).mono fun x hx => by
          dsimp only; rw [hx, Pi.smul_apply, inner_smul_right]
      rw [integral_congr_ae hsm, integral_const_mul, hu, mul_zero]
  exact hmem φ hφ

def nearFlatUnitConn (e₁ e₂ : Vec 3) : YMField 3 3 :=
  fun x i =>
    match i with
    | 0 => 0
    | 1 => x 0 • e₁
    | 2 => x 0 • e₂

def nearFlatConn (e₁ e₂ : Vec 3) (ε : ℝ) : YMField 3 3 :=
  fun x i => ε • nearFlatUnitConn e₁ e₂ x i

def stdAxis1 : Vec 3 := eVec 0
def stdAxis2 : Vec 3 := eVec 1

lemma nearFlatUnitConn_contDiff (e₁ e₂ : Vec 3) :
    ContDiff ℝ ∞ (nearFlatUnitConn e₁ e₂) :=
  contDiff_pi.mpr fun i => by
    fin_cases i
    · exact contDiff_const
    · exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).smul contDiff_const
    · exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).smul contDiff_const

lemma nearFlatConn_contDiff (e₁ e₂ : Vec 3) (ε : ℝ) :
    ContDiff ℝ ∞ (nearFlatConn e₁ e₂ ε) :=
  contDiff_pi.mpr fun i =>
    (contDiff_const (c := ε)).smul (contDiff_pi.mp (nearFlatUnitConn_contDiff e₁ e₂) i)

theorem ymGauss_nearFlatConn_eq (e₁ e₂ : Vec 3) (ε : ℝ) (E : YMField 3 3) (x : Vec 3) :
    ymGauss su2 (nearFlatConn e₁ e₂ ε) E x =
      ymGauss su2 0 E x +
      ε • (- (x 0 • (su2.bracket e₁ (E x 1) + su2.bracket e₂ (E x 2)))) := by
  unfold ymGauss
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [nearFlatConn, nearFlatUnitConn, Pi.zero_apply, smul_zero, su2.bracket_zero_left,
    add_zero, su2.bracket_smul_left]
  funext a
  simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

def su2AdCLM (v : Vec 3) : EuclVec →L[ℝ] EuclVec :=
  toE3.toContinuousLinearMap.comp ((su2.bracketCLM v).comp ofE3.toContinuousLinearMap)

@[simp] lemma su2AdCLM_apply (v : Vec 3) (w : EuclVec) :
    su2AdCLM v w = toE3 (su2.bracket v (ofE3 w)) := by
  simp [su2AdCLM]

lemma norm_su2Bracket_le (v w : Vec 3) :
    euclNorm (su2.bracket v w) ≤ euclNorm v * euclNorm w := by
  have hlag : euclNormSq (su2.bracket v w) + (euclInner v w) ^ 2 =
      euclNormSq v * euclNormSq w := by
    unfold euclNormSq euclInner su2
    simp only [Fin.sum_univ_three, su2Bracket]
    ring
  have hsq : euclNormSq (su2.bracket v w) ≤ euclNormSq v * euclNormSq w := by
    linarith [sq_nonneg (euclInner v w)]
  rw [← euclNorm_sq (su2.bracket v w), ← euclNorm_sq v, ← euclNorm_sq w, ← mul_pow] at hsq
  nlinarith [euclNorm_nonneg (su2.bracket v w), mul_nonneg (euclNorm_nonneg v) (euclNorm_nonneg w)]

lemma norm_su2AdCLM_apply_le (v : Vec 3) (w : EuclVec) :
    ‖su2AdCLM v w‖ ≤ euclNorm v * ‖w‖ := by
  rw [su2AdCLM_apply, norm_toE3]
  have hw : euclNorm (ofE3 w) = ‖w‖ := by
    rw [← norm_toE3, toE3_ofE3]
  rw [← hw]
  exact norm_su2Bracket_le v (ofE3 w)

lemma opNorm_su2AdCLM_le (v : Vec 3) : ‖su2AdCLM v‖ ≤ euclNorm v :=
  ContinuousLinearMap.opNorm_le_bound _ (euclNorm_nonneg v) (norm_su2AdCLM_apply_le v)

lemma inner_su2AdCLM_skew (v w₁ w₂ : EuclVec) :
    ⟪su2AdCLM (ofE3 v) w₁, w₂⟫ = -⟪w₁, su2AdCLM (ofE3 v) w₂⟫ := by
  have hinner : ∀ a b : Vec 3, ⟪toE3 a, toE3 b⟫ = euclInner a b := fun a b => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    unfold dotProduct euclInner
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have had := su2.ad_invariant (ofE3 v) (ofE3 w₁) (ofE3 w₂)
  rw [su2AdCLM_apply, su2AdCLM_apply]
  have h1 : ⟪toE3 (su2.bracket (ofE3 v) (ofE3 w₁)), w₂⟫ =
      euclInner (su2.bracket (ofE3 v) (ofE3 w₁)) (ofE3 w₂) := by
    conv_lhs => rw [← toE3_ofE3 w₂]
    exact hinner _ _
  have h2 : ⟪w₁, toE3 (su2.bracket (ofE3 v) (ofE3 w₂))⟫ =
      euclInner (ofE3 w₁) (su2.bracket (ofE3 v) (ofE3 w₂)) := by
    conv_lhs => rw [← toE3_ofE3 w₁]
    exact hinner _ _
  linarith

lemma memLp_mulCoord0 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (u : L2B V) : MemLp (fun x : Vec 3 => x 0 • (u : Vec 3 → V) x) 2 (volume.restrict unitBall) := by
  refine (Lp.memLp u).norm.mono' ((continuous_apply 0).aestronglyMeasurable.smul (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [ae_restrict_mem unitBall_measurableSet] with x hx
  rw [norm_smul, Real.norm_eq_abs]
  have hx0 : |x 0| ≤ 1 :=
    (coord_abs_le_euclNorm x 0).trans (le_of_lt ((mem_unitBall_iff_euclNorm x).mp hx))
  exact mul_le_of_le_one_left (norm_nonneg _) hx0

def mulCoord0L2B {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] :
    L2B V →L[ℝ] L2B V :=
  LinearMap.mkContinuous
    { toFun := fun u => (memLp_mulCoord0 u).toLp _
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_mulCoord0 (u + v)),
          Lp.coeFn_add ((memLp_mulCoord0 u).toLp _) ((memLp_mulCoord0 v).toLp _),
          MemLp.coeFn_toLp (memLp_mulCoord0 u), MemLp.coeFn_toLp (memLp_mulCoord0 v),
          Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, smul_add]
      map_smul' := fun c u => by
        simp only [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_mulCoord0 (c • u)),
          Lp.coeFn_smul c ((memLp_mulCoord0 u).toLp _),
          MemLp.coeFn_toLp (memLp_mulCoord0 u), Lp.coeFn_smul c u] with x h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_comm] }
    1 (fun u => by
      change ‖(memLp_mulCoord0 u).toLp (fun x : Vec 3 => x 0 • (u : Vec 3 → V) x)‖ ≤ 1 * ‖u‖
      rw [one_mul]
      have hsq : ‖(memLp_mulCoord0 u).toLp (fun x : Vec 3 => x 0 • (u : Vec 3 → V) x)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
        have h1 : (fun x => ⟪((memLp_mulCoord0 u).toLp (fun y => y 0 • (u : Vec 3 → V) y) : Vec 3 → V) x,
              ((memLp_mulCoord0 u).toLp (fun y => y 0 • (u : Vec 3 → V) y) : Vec 3 → V) x⟫)
            =ᵐ[volume.restrict unitBall] fun x => (x 0) ^ 2 * ‖(u : Vec 3 → V) x‖ ^ 2 := by
          filter_upwards [MemLp.coeFn_toLp (memLp_mulCoord0 u)] with x hx
          rw [hx, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        have h2 : (fun x => ⟪(u : Vec 3 → V) x, (u : Vec 3 → V) x⟫)
            =ᵐ[volume.restrict unitBall] fun x => ‖(u : Vec 3 → V) x‖ ^ 2 :=
          Eventually.of_forall fun x => real_inner_self_eq_norm_sq _
        rw [integral_congr_ae h1, integral_congr_ae h2]
        refine integral_mono_ae ?_ ?_ ?_
        · exact (L2.integrable_inner ((memLp_mulCoord0 u).toLp _) ((memLp_mulCoord0 u).toLp _)).congr h1
        · exact (L2.integrable_inner u u).congr h2
        · filter_upwards [ae_restrict_mem unitBall_measurableSet] with x hx
          have hx0 : |x 0| ≤ 1 :=
            (coord_abs_le_euclNorm x 0).trans (le_of_lt ((mem_unitBall_iff_euclNorm x).mp hx))
          have hx0sq : (x 0) ^ 2 ≤ 1 := by nlinarith [abs_nonneg (x 0), sq_abs (x 0)]
          nlinarith [sq_nonneg ‖(u : Vec 3 → V) x‖]
      nlinarith [norm_nonneg ((memLp_mulCoord0 u).toLp (fun x : Vec 3 => x 0 • (u : Vec 3 → V) x)), norm_nonneg u])

lemma mulCoord0L2B_coeFn {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (u : L2B V) :
    (mulCoord0L2B u : Vec 3 → V) =ᵐ[volume.restrict unitBall] fun x => x 0 • (u : Vec 3 → V) x :=
  MemLp.coeFn_toLp (memLp_mulCoord0 u)

lemma norm_mulCoord0L2B_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (u : L2B V) : ‖mulCoord0L2B u‖ ≤ ‖u‖ := by
  have hop : ‖(mulCoord0L2B : L2B V →L[ℝ] L2B V)‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  simpa using (mulCoord0L2B.le_opNorm u).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg u))

def bracketFiberCLM (e₁ e₂ : Vec 3) : YM1Form →L[ℝ] EuclVec :=
  -((su2AdCLM e₁).comp (YM1Form.compCLM 1) + (su2AdCLM e₂).comp (YM1Form.compCLM 2))

@[simp] lemma bracketFiberCLM_apply (e₁ e₂ : Vec 3) (u : YM1Form) :
    bracketFiberCLM e₁ e₂ u = -(su2AdCLM e₁ (u.comp 1) + su2AdCLM e₂ (u.comp 2)) := rfl

lemma norm_bracketFiberCLM_apply_le (e₁ e₂ : Vec 3) (u : YM1Form) :
    ‖bracketFiberCLM e₁ e₂ u‖ ≤ (euclNorm e₁ + euclNorm e₂) * ‖u‖ := by
  rw [bracketFiberCLM_apply, norm_neg]
  calc
    ‖su2AdCLM e₁ (u.comp 1) + su2AdCLM e₂ (u.comp 2)‖
        ≤ ‖su2AdCLM e₁ (u.comp 1)‖ + ‖su2AdCLM e₂ (u.comp 2)‖ := norm_add_le _ _
    _ ≤ euclNorm e₁ * ‖u.comp 1‖ + euclNorm e₂ * ‖u.comp 2‖ :=
          add_le_add (norm_su2AdCLM_apply_le e₁ _) (norm_su2AdCLM_apply_le e₂ _)
    _ ≤ euclNorm e₁ * ‖u‖ + euclNorm e₂ * ‖u‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (YM1Form.norm_comp_le u 1) (euclNorm_nonneg e₁))
            (mul_le_mul_of_nonneg_left (YM1Form.norm_comp_le u 2) (euclNorm_nonneg e₂))
    _ = (euclNorm e₁ + euclNorm e₂) * ‖u‖ := by ring

lemma opNorm_bracketFiberCLM_le (e₁ e₂ : Vec 3) :
    ‖bracketFiberCLM e₁ e₂‖ ≤ euclNorm e₁ + euclNorm e₂ :=
  ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (euclNorm_nonneg e₁) (euclNorm_nonneg e₂)) (norm_bracketFiberCLM_apply_le e₁ e₂)

def weakBracketOp (e₁ e₂ : Vec 3) : H01 YM1Form →L[ℝ] L2B EuclVec :=
  let inc : H01 YM1Form →L[ℝ] H1Space YM1Form := (H01Submodule YM1Form).subtypeL;
  mulCoord0L2B.comp (restrictB.comp ((compL2R3 (bracketFiberCLM e₁ e₂)).comp (H1Space.valCLM.comp inc)))

lemma weakBracketOp_coeFn (e₁ e₂ : Vec 3) (E : H01 YM1Form) :
    (weakBracketOp e₁ e₂ E : Vec 3 → EuclVec) =ᵐ[volume.restrict unitBall]
      fun x => -(x 0 • (su2AdCLM e₁ (((E.1.val : Vec 3 → YM1Form) x).comp 1) +
        su2AdCLM e₂ (((E.1.val : Vec 3 → YM1Form) x).comp 2))) := by
  have h1 := mulCoord0L2B_coeFn (restrictB (compL2R3 (bracketFiberCLM e₁ e₂) E.1.val))
  have h2 := restrictB_coeFn (compL2R3 (bracketFiberCLM e₁ e₂) E.1.val)
  have h3 := ae_restrict_of_ae (s := unitBall) (compL2R3_coeFn (bracketFiberCLM e₁ e₂) E.1.val)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  change (mulCoord0L2B (restrictB (compL2R3 (bracketFiberCLM e₁ e₂) E.1.val)) : Vec 3 → EuclVec) x = _
  rw [hx1, hx2, hx3, bracketFiberCLM_apply, smul_neg]

lemma norm_weakBracketOp_le_val (e₁ e₂ : Vec 3) (E : H01 YM1Form) :
    ‖weakBracketOp e₁ e₂ E‖ ≤ (euclNorm e₁ + euclNorm e₂) * ‖E.1.val‖ := by
  change ‖mulCoord0L2B (restrictB (compL2R3 (bracketFiberCLM e₁ e₂) E.1.val))‖ ≤ _
  have h1 : ‖mulCoord0L2B (restrictB (compL2R3 (bracketFiberCLM e₁ e₂) E.1.val))‖ ≤
      ‖restrictB (compL2R3 (bracketFiberCLM e₁ e₂) E.1.val)‖ :=
    norm_mulCoord0L2B_le _
  have h2 : ‖restrictB (compL2R3 (bracketFiberCLM e₁ e₂) E.1.val)‖ =
      ‖compL2R3 (bracketFiberCLM e₁ e₂) E.1.val‖ := by
    rw [← zeroExt.norm_map, zeroExt_restrictB_of_supportedInB
      (compL2R3_supportedInB _ (H01.supportedInB_val E))]
  have h3 : ‖compL2R3 (bracketFiberCLM e₁ e₂) E.1.val‖ ≤
      (euclNorm e₁ + euclNorm e₂) * ‖E.1.val‖ := by
    have hle := ContinuousLinearMap.norm_compLpL_le (p := 2) (μ := (volume : Measure (Vec 3)))
      (bracketFiberCLM e₁ e₂)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hle.trans (opNorm_bracketFiberCLM_le e₁ e₂)) (norm_nonneg _))
  exact (h1.trans h2.le).trans h3

def weakGauss (e₁ e₂ : Vec 3) (ε : ℝ) : H01 YM1Form →L[ℝ] L2B EuclVec :=
  weakNegDivB + ε • weakBracketOp e₁ e₂

def weakGaussR3 (e₁ e₂ : Vec 3) (ε : ℝ) : H01 YM1Form →L[ℝ] L2R3 EuclVec :=
  zeroExt.toContinuousLinearMap.comp (weakGauss e₁ e₂ ε)

lemma weakGauss_apply (e₁ e₂ : Vec 3) (ε : ℝ) (E : H01 YM1Form) :
    weakGauss e₁ e₂ ε E = weakNegDivB E + ε • weakBracketOp e₁ e₂ E := rfl

lemma weakGaussR3_apply (e₁ e₂ : Vec 3) (ε : ℝ) (E : H01 YM1Form) :
    weakGaussR3 e₁ e₂ ε E = zeroExt (weakGauss e₁ e₂ ε E) := rfl

lemma weakGauss_zero (e₁ e₂ : Vec 3) : weakGauss e₁ e₂ 0 = weakNegDivB := by
  ext E; simp [weakGauss]

theorem weakGaussR3_embedH01 (e₁ e₂ : Vec 3) (ε : ℝ) (E : CcInfB YM1Form) :
    (weakGaussR3 e₁ e₂ ε (embedH01 E) : Vec 3 → EuclVec) =ᵐ[volume]
      fun x => toE3 (ymGauss su2 (nearFlatConn e₁ e₂ ε) (YM1Form.toYMField E.1) x) := by
  rw [weakGaussR3_apply]
  have h1 := zeroExt_coeFn (weakGauss e₁ e₂ ε (embedH01 E))
  have h2 := (ae_restrict_iff' unitBall_measurableSet).mp
    (Lp.coeFn_add (weakNegDivB (embedH01 E)) (ε • weakBracketOp e₁ e₂ (embedH01 E)))
  have h3 := (ae_restrict_iff' unitBall_measurableSet).mp
    (restrictB_coeFn (weakNegDiv (embedH01 E)))
  have h4 := weakNegDiv_embedH01 E
  have h5 := (ae_restrict_iff' unitBall_measurableSet).mp
    (Lp.coeFn_smul ε (weakBracketOp e₁ e₂ (embedH01 E)))
  have h6 := (ae_restrict_iff' unitBall_measurableSet).mp
    (weakBracketOp_coeFn e₁ e₂ (embedH01 E))
  have h7 := embedL2R3_coeFn E
  filter_upwards [h1, h2, h3, h4, h5, h6, h7] with x hx1 hx2 hx3 hx4 hx5 hx6 hx7
  rw [hx1]
  by_cases hm : x ∈ unitBall
  · rw [Set.indicator_of_mem hm]
    change (weakNegDivB (embedH01 E) + ε • weakBracketOp e₁ e₂ (embedH01 E) : L2B EuclVec) x = _
    rw [hx2 hm, Pi.add_apply]
    change (restrictB (weakNegDiv (embedH01 E)) : Vec 3 → EuclVec) x +
      (ε • weakBracketOp e₁ e₂ (embedH01 E) : L2B EuclVec) x = _
    rw [hx3 hm, hx4, hx5 hm, Pi.smul_apply, hx6 hm]
    have hval : ((embedH01 E).1.val : Vec 3 → YM1Form) x = E.1 x := hx7
    rw [hval, ymGauss_nearFlatConn_eq, map_add, map_smul, map_neg, map_smul, map_add]
    simp [YM1Form.toYMField, YM1Form.toRaw]
  · rw [Set.indicator_of_notMem hm]
    have hnear : E.1 =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport E.1).isOpen_compl.mem_nhds
        (fun h => hm (CcInfB.tsupport_subset E h))] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hEx : E.1 x = 0 := hnear.eq_of_nhds
    have hderiv0 : ∀ i : Fin 3, pderiv i (fun y => YM1Form.toYMField E.1 y i) x = 0 := fun i => by
      have hnear_i : (fun y => YM1Form.toYMField E.1 y i) =ᶠ[𝓝 x] fun _ => (0 : Vec 3) :=
        hnear.mono fun y hy => by simp [YM1Form.toYMField, YM1Form.toRaw, hy]
      rw [pderiv_congr i hnear_i, pderiv_const]
    have hraw0 : ∀ i : Fin 3, YM1Form.toYMField E.1 x i = 0 := fun i => by
      simp [YM1Form.toYMField, YM1Form.toRaw, hEx]
    rw [ymGauss_nearFlatConn_eq, ymGauss_zero_eq]
    simp [hderiv0, hraw0, su2.bracket_zero_right]

theorem weakGauss_distributional (e₁ e₂ : Vec 3) (ε : ℝ) (E : H01 YM1Form)
    {φ : YMGauge 3 3} (hφ : ContDiff ℝ ∞ φ) :
    ∫ x in unitBall, ⟪(weakGauss e₁ e₂ ε E : Vec 3 → EuclVec) x, toE3 (φ x)⟫ =
      ∫ x in unitBall, ∑ i : Fin 3,
        ⟪((E.1.val : Vec 3 → YM1Form) x).comp i, toE3 (ymCovDeriv su2 (nearFlatConn e₁ e₂ ε) φ x i)⟫ := by
  have hφ_lp : MemLp (fun x => toE3 (φ x)) 2 (volume.restrict unitBall) :=
    memLp_unitBall_of_continuous (toE3.continuous.comp hφ.continuous)
  have hint_div : Integrable (fun x => ⟪(weakNegDivB E : Vec 3 → EuclVec) x, toE3 (φ x)⟫)
      (volume.restrict unitBall) :=
    (L2.integrable_inner (weakNegDivB E) (hφ_lp.toLp _)).congr
      ((MemLp.coeFn_toLp hφ_lp).mono fun x hx => by dsimp only; rw [hx])
  have hint_br : Integrable (fun x => ⟪(weakBracketOp e₁ e₂ E : Vec 3 → EuclVec) x, toE3 (φ x)⟫)
      (volume.restrict unitBall) :=
    (L2.integrable_inner (weakBracketOp e₁ e₂ E) (hφ_lp.toLp _)).congr
      ((MemLp.coeFn_toLp hφ_lp).mono fun x hx => by dsimp only; rw [hx])
  have hlhs_split : ∫ x in unitBall, ⟪(weakGauss e₁ e₂ ε E : Vec 3 → EuclVec) x, toE3 (φ x)⟫ =
      (∫ x in unitBall, ⟪(weakNegDivB E : Vec 3 → EuclVec) x, toE3 (φ x)⟫) +
      ε * ∫ x in unitBall, ⟪(weakBracketOp e₁ e₂ E : Vec 3 → EuclVec) x, toE3 (φ x)⟫ := by
    have hae : (fun x => ⟪(weakGauss e₁ e₂ ε E : Vec 3 → EuclVec) x, toE3 (φ x)⟫)
        =ᵐ[volume.restrict unitBall]
        fun x => ⟪(weakNegDivB E : Vec 3 → EuclVec) x, toE3 (φ x)⟫ +
          ε * ⟪(weakBracketOp e₁ e₂ E : Vec 3 → EuclVec) x, toE3 (φ x)⟫ := by
      filter_upwards [Lp.coeFn_add (weakNegDivB E) (ε • weakBracketOp e₁ e₂ E),
        Lp.coeFn_smul ε (weakBracketOp e₁ e₂ E)] with x hadd hsm
      change ⟪(weakNegDivB E + ε • weakBracketOp e₁ e₂ E : L2B EuclVec) x, toE3 (φ x)⟫ = _
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, inner_add_left, inner_smul_left]
      simp
    rw [integral_congr_ae hae, integral_add hint_div (hint_br.const_mul ε), integral_const_mul]

  have hflat : ∫ x in unitBall, ⟪(weakNegDivB E : Vec 3 → EuclVec) x, toE3 (φ x)⟫ =
      ∫ x in unitBall, ∑ i : Fin 3,
        ⟪((E.1.val : Vec 3 → YM1Form) x).comp i, toE3 (pderiv i φ x)⟫ := by
    have h1 : ∫ x in unitBall, ⟪(weakNegDivB E : Vec 3 → EuclVec) x, toE3 (φ x)⟫ =
        ∫ x : Vec 3, ⟪(weakNegDiv E : Vec 3 → EuclVec) x, toE3 (φ x)⟫ := by
      rw [← integral_indicator unitBall_measurableSet]
      refine integral_congr_ae ?_
      have hres := (ae_restrict_iff' unitBall_measurableSet).mp (restrictB_coeFn (weakNegDiv E))
      filter_upwards [hres, weakNegDiv_supportedInB E] with x hr hs
      by_cases hm : x ∈ unitBall
      · rw [Set.indicator_of_mem hm]
        change ⟪(restrictB (weakNegDiv E) : Vec 3 → EuclVec) x, toE3 (φ x)⟫ = _
        rw [hr hm]
      · rw [Set.indicator_of_notMem hm, hs hm, inner_zero_left]
    have h2 : ∫ x : Vec 3, ∑ i : Fin 3,
          ⟪((E.1.val : Vec 3 → YM1Form) x).comp i, toE3 (ymCovDeriv su2 0 φ x i)⟫ =
        ∫ x in unitBall, ∑ i : Fin 3,
          ⟪((E.1.val : Vec 3 → YM1Form) x).comp i, toE3 (pderiv i φ x)⟫ := by
      rw [← integral_indicator unitBall_measurableSet]
      refine integral_congr_ae ?_
      filter_upwards [H01.supportedInB_val E] with x hs
      by_cases hm : x ∈ unitBall
      · rw [Set.indicator_of_mem hm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ymCovDeriv_zero_eq]
      · rw [Set.indicator_of_notMem hm, hs hm]
        simp
    rw [h1, weakNegDiv_distributional E hφ, h2]

  have hbr : ε * ∫ x in unitBall, ⟪(weakBracketOp e₁ e₂ E : Vec 3 → EuclVec) x, toE3 (φ x)⟫ =
      ∫ x in unitBall, ∑ i : Fin 3,
        ⟪((E.1.val : Vec 3 → YM1Form) x).comp i,
          toE3 (su2.bracket (nearFlatConn e₁ e₂ ε x i) (φ x))⟫ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [weakBracketOp_coeFn e₁ e₂ E] with x hx
    rw [hx, Fin.sum_univ_three, inner_neg_left, inner_smul_left, inner_add_left]
    simp only [nearFlatConn, nearFlatUnitConn, smul_zero, su2.bracket_zero_left, map_zero,
      inner_zero_right, zero_add, su2.bracket_smul_left, map_smul, inner_smul_right,
      conj_trivial]
    have h1 : ⟪su2AdCLM e₁ (((E.1.val : Vec 3 → YM1Form) x).comp 1), toE3 (φ x)⟫ =
        -⟪((E.1.val : Vec 3 → YM1Form) x).comp 1, toE3 (su2.bracket e₁ (φ x))⟫ := by
      have h := inner_su2AdCLM_skew (toE3 e₁) (((E.1.val : Vec 3 → YM1Form) x).comp 1) (toE3 (φ x))
      simpa [ofE3_toE3, su2AdCLM_apply] using h
    have h2 : ⟪su2AdCLM e₂ (((E.1.val : Vec 3 → YM1Form) x).comp 2), toE3 (φ x)⟫ =
        -⟪((E.1.val : Vec 3 → YM1Form) x).comp 2, toE3 (su2.bracket e₂ (φ x))⟫ := by
      have h := inner_su2AdCLM_skew (toE3 e₂) (((E.1.val : Vec 3 → YM1Form) x).comp 2) (toE3 (φ x))
      simpa [ofE3_toE3, su2AdCLM_apply] using h
    rw [h1, h2]
    ring

  have hint_flat_rhs : Integrable (fun x => ∑ i : Fin 3,
      ⟪((E.1.val : Vec 3 → YM1Form) x).comp i, toE3 (pderiv i φ x)⟫) (volume.restrict unitBall) := by
    refine integrable_finsetSum Finset.univ fun i _ => ?_
    have hdφ_lp : MemLp (fun x => toE3 (pderiv i φ x)) 2 (volume.restrict unitBall) :=
      memLp_unitBall_of_continuous (toE3.continuous.comp (pderiv_contDiff i hφ).continuous)
    exact (L2.integrable_inner (restrictB (compL2R3 (YM1Form.compCLM i) E.1.val)) (hdφ_lp.toLp _)).congr (by
      filter_upwards [restrictB_coeFn (compL2R3 (YM1Form.compCLM i) E.1.val),
        ae_restrict_of_ae (s := unitBall) (compL2R3_coeFn (YM1Form.compCLM i) E.1.val),
        MemLp.coeFn_toLp hdφ_lp] with x h1 h2 h3
      rw [h1, h2, h3]; rfl)
  have hint_br_rhs : Integrable (fun x => ∑ i : Fin 3,
      ⟪((E.1.val : Vec 3 → YM1Form) x).comp i,
        toE3 (su2.bracket (nearFlatConn e₁ e₂ ε x i) (φ x))⟫) (volume.restrict unitBall) := by
    refine integrable_finsetSum Finset.univ fun i _ => ?_
    have hAφ_cd : ContDiff ℝ ∞ (fun x => toE3 (su2.bracket (nearFlatConn e₁ e₂ ε x i) (φ x))) :=
      toE3.contDiff.comp (su2.bracket_contDiff (contDiff_pi.mp (nearFlatConn_contDiff e₁ e₂ ε) i) hφ)
    have hAφ_lp : MemLp (fun x => toE3 (su2.bracket (nearFlatConn e₁ e₂ ε x i) (φ x))) 2
        (volume.restrict unitBall) :=
      memLp_unitBall_of_continuous hAφ_cd.continuous
    exact (L2.integrable_inner (restrictB (compL2R3 (YM1Form.compCLM i) E.1.val)) (hAφ_lp.toLp _)).congr (by
      filter_upwards [restrictB_coeFn (compL2R3 (YM1Form.compCLM i) E.1.val),
        ae_restrict_of_ae (s := unitBall) (compL2R3_coeFn (YM1Form.compCLM i) E.1.val),
        MemLp.coeFn_toLp hAφ_lp] with x h1 h2 h3
      rw [h1, h2, h3]; rfl)
  rw [hlhs_split, hflat, hbr, ← integral_add hint_flat_rhs hint_br_rhs]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ymCovDeriv, map_add, inner_add_right]

def firstChargeMap (e₁ e₂ : Vec 3) :
    LinearMap.ker weakNegDivB.toLinearMap →ₗ[ℝ] EuclVec :=
  totalCharge.toLinearMap.comp
    ((weakBracketOp e₁ e₂).toLinearMap.comp (LinearMap.ker weakNegDivB.toLinearMap).subtype)

lemma firstChargeMap_apply (e₁ e₂ : Vec 3) (E : LinearMap.ker weakNegDivB.toLinearMap) :
    firstChargeMap e₁ e₂ E = totalCharge (weakBracketOp e₁ e₂ E.1) := rfl

def gaussTaylorCoeff (e₁ e₂ : Vec 3) : ℕ → H01 YM1Form →L[ℝ] L2B EuclVec
  | 0 => weakNegDivB
  | 1 => weakBracketOp e₁ e₂
  | _ + 2 => 0

end Gromov.Physics.YangMills.WeakGauss
end
