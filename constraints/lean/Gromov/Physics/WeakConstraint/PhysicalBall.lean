module

public import Gromov.Physics.WeakConstraint.Solutions

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.WeakConstraint
open Finset MeasureTheory Set Filter
open Gromov.Physics Einstein Einstein.FlatCorrection Einstein.Augmented
open scoped ContDiff RealInnerProductSpace NNReal ENNReal Topology Pointwise
open Shrinking Gromov.Physics.Dilation Sobolev

def physBall (r : ℝ) : Set (Vec 3) := { x : Vec 3 | euclNormSq x < r ^ 2 }

lemma euclNormSq_smul (c : ℝ) (x : Vec 3) : euclNormSq (c • x) = c ^ 2 * euclNormSq x := by
  simp only [euclNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

lemma euclNorm_smul (c : ℝ) (x : Vec 3) : euclNorm (c • x) = |c| * euclNorm x := by
  rw [euclNorm, euclNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← euclNorm]

lemma mem_physBall_iff_euclNorm {r : ℝ} (hr : 0 < r) (x : Vec 3) :
    x ∈ physBall r ↔ euclNorm x < r := by
  change euclNormSq x < r ^ 2 ↔ Real.sqrt (euclNormSq x) < r
  constructor
  · intro h
    exact (Real.sqrt_lt' hr).mpr h
  · intro h
    have hnn : 0 ≤ euclNormSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (euclNormSq x)]) h
    rwa [Real.sq_sqrt hnn] at hsq

lemma physBall_eq_smul {r : ℝ} (hr : 0 < r) : physBall r = r • unitBall := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  change euclNormSq x < r ^ 2 ↔ euclNormSq (r⁻¹ • x) < 1
  rw [euclNormSq_smul, inv_pow, inv_mul_lt_iff₀ (sq_pos_of_pos hr), mul_one]

lemma physBall_isOpen (r : ℝ) : IsOpen (physBall r) :=
  isOpen_lt (by unfold euclNormSq; fun_prop) continuous_const

lemma physBall_measurableSet (r : ℝ) : MeasurableSet (physBall r) :=
  (physBall_isOpen r).measurableSet

abbrev μBr (r : ℝ) : Measure (Vec 3) := volume.restrict (physBall r)

abbrev L2Br (r : ℝ) (V : Type*) [NormedAddCommGroup V] : Type _ := Lp V 2 (μBr r)

abbrev PhysY (r : ℝ) : Type := L2Br r ℝ × L2Br r EuclVec

lemma map_smul_μB {r : ℝ} (hr : 0 < r) :
    Measure.map (fun ξ : Vec 3 => r • ξ) μB = ENNReal.ofReal (r ^ 3)⁻¹ • μBr r := by
  ext s hs
  rw [Measure.map_apply (continuous_const_smul r).measurable hs,
    Measure.restrict_apply ((continuous_const_smul r).measurable hs),
    smul_apply, Measure.restrict_apply hs, smul_eq_mul]
  have hpre : (fun ξ : Vec 3 => r • ξ) ⁻¹' s ∩ unitBall =
      (fun ξ : Vec 3 => r • ξ) ⁻¹' (s ∩ physBall r) := by
    ext ξ
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [physBall_eq_smul hr]
      exact ⟨ξ, h2, rfl⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [physBall_eq_smul hr, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne',
        inv_smul_smul₀ hr.ne'] at h2
      exact h2
  rw [hpre, ← Measure.map_apply (continuous_const_smul r).measurable (hs.inter (physBall_measurableSet r)),
    Measure.map_addHaar_smul volume hr.ne']
  simp only [smul_apply, smul_eq_mul, Module.finrank_fin_fun,
    abs_of_pos (inv_pos.mpr (pow_pos hr 3))]

lemma map_inv_smul_μBr {r : ℝ} (hr : 0 < r) :
    Measure.map (fun x : Vec 3 => r⁻¹ • x) (μBr r) = ENNReal.ofReal (r ^ 3) • μB := by
  have h1 := congrArg (Measure.map (fun x : Vec 3 => r⁻¹ • x)) (map_smul_μB hr)
  rw [Measure.map_map (continuous_const_smul r⁻¹).measurable (continuous_const_smul r).measurable] at h1
  have hid : (fun x : Vec 3 => r⁻¹ • x) ∘ (fun ξ : Vec 3 => r • ξ) = id := by
    ext ξ i; simp [hr.ne']
  rw [hid, Measure.map_id, Measure.map_smul _ (continuous_const_smul r⁻¹).measurable.aemeasurable] at h1
  have h2 := congrArg (ENNReal.ofReal (r ^ 3) • ·) h1
  rw [smul_smul, ← ENNReal.ofReal_mul (pow_pos hr 3).le, mul_inv_cancel₀ (pow_pos hr 3).ne',
    ENNReal.ofReal_one, one_smul] at h2
  exact h2.symm

section UnitaryL2

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma eLpNorm_physScale_eq {r : ℝ} (hr : 0 < r) (f : Vec 3 → V) (hf : AEStronglyMeasurable f (μBr r)) :
    eLpNorm (fun ξ : Vec 3 => (r * Real.sqrt r) • f (r • ξ)) 2 μB = eLpNorm f 2 (μBr r) := by
  have hc_pos : 0 < r * Real.sqrt r := mul_pos hr (Real.sqrt_pos.mpr hr)
  have hc_sq : (r * Real.sqrt r) ^ 2 = r ^ 3 := by
    rw [mul_pow, Real.sq_sqrt hr.le]; ring
  have hf_comp : AEStronglyMeasurable (fun ξ : Vec 3 => f (r • ξ)) μB := by
    have hm : AEStronglyMeasurable f (Measure.map (fun ξ : Vec 3 => r • ξ) μB) := by
      rw [map_smul_μB hr]; exact hf.smul_measure _
    exact hm.comp_measurable (continuous_const_smul r).measurable
  change eLpNorm ((r * Real.sqrt r) • fun ξ : Vec 3 => f (r • ξ)) 2 μB = eLpNorm f 2 (μBr r)
  rw [eLpNorm_const_smul, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf_comp,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  have hmeas_n : AEMeasurable (fun x : Vec 3 => ‖f x‖ₑ ^ (2 : ℝ))
      (Measure.map (fun ξ : Vec 3 => r • ξ) μB) := by
    rw [map_smul_μB hr]
    exact (hf.eNorm.pow_const (2 : ℝ)).smul_measure _
  have hch : ∫⁻ ξ, ‖f (r • ξ)‖ₑ ^ (2 : ℝ) ∂μB =
      ENNReal.ofReal (r ^ 3)⁻¹ * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μBr r := by
    rw [← lintegral_map' hmeas_n (continuous_const_smul r).measurable.aemeasurable,
      map_smul_μB hr, lintegral_smul_measure, smul_eq_mul]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [hch]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹), ← mul_assoc]
  have hprod : ‖r * Real.sqrt r‖ₑ * ENNReal.ofReal (r ^ 3)⁻¹ ^ (2 : ℝ)⁻¹ = 1 := by
    rw [Real.eNorm_eq_ofReal hc_pos.le, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (pow_pos hr 3)),
      ← ENNReal.ofReal_mul hc_pos.le]
    have hmul : r * Real.sqrt r * ((r ^ 3)⁻¹) ^ (2 : ℝ)⁻¹ = 1 := by
      rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_inv, ← hc_sq,
        Real.sqrt_sq hc_pos.le, mul_inv_cancel₀ hc_pos.ne']
    rw [hmul, ENNReal.ofReal_one]
  rw [hprod, one_mul]

lemma srcForwardFun_memLp {r : ℝ} (hr : 0 < r) (f : L2Br r V) :
    MemLp (fun ξ : Vec 3 => (r * Real.sqrt r) • (f : Vec 3 → V) (r • ξ)) 2 μB :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (by
    rw [eLpNorm_physScale_eq hr (f : Vec 3 → V) (Lp.aestronglyMeasurable f)]
    exact Lp.eLpNorm_lt_top f)

lemma srcForwardFun_aesm {r : ℝ} (hr : 0 < r) (f : L2Br r V) :
    AEStronglyMeasurable (fun ξ : Vec 3 => (r * Real.sqrt r) • (f : Vec 3 → V) (r • ξ)) μB := by
  have hm : AEStronglyMeasurable (f : Vec 3 → V) (Measure.map (fun ξ : Vec 3 => r • ξ) μB) := by
    rw [map_smul_μB hr]
    exact (Lp.aestronglyMeasurable f).smul_measure _
  exact (hm.comp_measurable (continuous_const_smul r).measurable).const_smul (r * Real.sqrt r)

def srcForwardFun {r : ℝ} (hr : 0 < r) (f : L2Br r V) : L2B V :=
  (srcForwardFun_memLp hr f).toLp (fun ξ : Vec 3 => (r * Real.sqrt r) • (f : Vec 3 → V) (r • ξ))

lemma srcForwardFun_coeFn {r : ℝ} (hr : 0 < r) (f : L2Br r V) :
    (srcForwardFun hr f : Vec 3 → V) =ᵐ[μB] fun ξ => (r * Real.sqrt r) • (f : Vec 3 → V) (r • ξ) :=
  MemLp.coeFn_toLp (srcForwardFun_memLp hr f)

lemma srcForwardFun_norm {r : ℝ} (hr : 0 < r) (f : L2Br r V) :
    ‖srcForwardFun hr f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  exact (eLpNorm_congr_ae (srcForwardFun_coeFn hr f)).trans
    (eLpNorm_physScale_eq hr (f : Vec 3 → V) (Lp.aestronglyMeasurable f))

lemma srcInverseFun_aesm {r : ℝ} (hr : 0 < r) (g : L2B V) :
    AEStronglyMeasurable (fun x : Vec 3 => (r * Real.sqrt r)⁻¹ • (g : Vec 3 → V) (r⁻¹ • x)) (μBr r) := by
  have hm : AEStronglyMeasurable (g : Vec 3 → V) (Measure.map (fun x : Vec 3 => r⁻¹ • x) (μBr r)) := by
    rw [map_inv_smul_μBr hr]
    exact (Lp.aestronglyMeasurable g).smul_measure _
  exact (hm.comp_measurable (continuous_const_smul r⁻¹).measurable).const_smul (r * Real.sqrt r)⁻¹

lemma srcInverseFun_memLp {r : ℝ} (hr : 0 < r) (g : L2B V) :
    MemLp (fun x : Vec 3 => (r * Real.sqrt r)⁻¹ • (g : Vec 3 → V) (r⁻¹ • x)) 2 (μBr r) := by
  refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr ?_
  have hback := eLpNorm_physScale_eq hr
    (fun x : Vec 3 => (r * Real.sqrt r)⁻¹ • (g : Vec 3 → V) (r⁻¹ • x)) (srcInverseFun_aesm hr g)
  rw [← hback]
  have hsimp : (fun ξ : Vec 3 => (r * Real.sqrt r) • ((r * Real.sqrt r)⁻¹ • (g : Vec 3 → V) (r⁻¹ • (r • ξ)))) =
      (g : Vec 3 → V) := by
    funext ξ
    have hc : r * Real.sqrt r ≠ 0 := (mul_pos hr (Real.sqrt_pos.mpr hr)).ne'
    rw [smul_inv_smul₀ hc, inv_smul_smul₀ hr.ne']
  rw [hsimp]
  exact Lp.eLpNorm_lt_top g

def srcInverseFun {r : ℝ} (hr : 0 < r) (g : L2B V) : L2Br r V :=
  (srcInverseFun_memLp hr g).toLp (fun x : Vec 3 => (r * Real.sqrt r)⁻¹ • (g : Vec 3 → V) (r⁻¹ • x))

lemma srcInverseFun_coeFn {r : ℝ} (hr : 0 < r) (g : L2B V) :
    (srcInverseFun hr g : Vec 3 → V) =ᵐ[μBr r] fun x => (r * Real.sqrt r)⁻¹ • (g : Vec 3 → V) (r⁻¹ • x) :=
  MemLp.coeFn_toLp (srcInverseFun_memLp hr g)

lemma ae_comp_smul_μB {r : ℝ} (hr : 0 < r) {p : Vec 3 → Prop} (hp : ∀ᵐ x ∂μBr r, p x) :
    ∀ᵐ ξ ∂μB, p (r • ξ) := by
  have hm : ∀ᵐ x ∂(Measure.map (fun ξ : Vec 3 => r • ξ) μB), p x := by
    rw [map_smul_μB hr]
    exact Measure.ae_smul_measure hp _
  exact ae_of_ae_map (continuous_const_smul r).measurable.aemeasurable hm

lemma ae_comp_inv_smul_μBr {r : ℝ} (hr : 0 < r) {p : Vec 3 → Prop} (hp : ∀ᵐ ξ ∂μB, p ξ) :
    ∀ᵐ x ∂μBr r, p (r⁻¹ • x) := by
  have hm : ∀ᵐ ξ ∂(Measure.map (fun x : Vec 3 => r⁻¹ • x) (μBr r)), p ξ := by
    rw [map_inv_smul_μBr hr]
    exact Measure.ae_smul_measure hp _
  exact ae_of_ae_map (continuous_const_smul r⁻¹).measurable.aemeasurable hm

def srcUnitary {r : ℝ} (hr : 0 < r) : L2Br r V ≃ₗᵢ[ℝ] L2B V where
  toFun := srcForwardFun hr
  invFun := srcInverseFun hr
  map_add' f₁ f₂ := by
    apply Lp.ext
    filter_upwards [srcForwardFun_coeFn hr (f₁ + f₂), Lp.coeFn_add (srcForwardFun hr f₁) (srcForwardFun hr f₂),
      srcForwardFun_coeFn hr f₁, srcForwardFun_coeFn hr f₂,
      ae_comp_smul_μB hr (Lp.coeFn_add f₁ f₂)] with ξ h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, smul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [srcForwardFun_coeFn hr (c • f), Lp.coeFn_smul c (srcForwardFun hr f),
      srcForwardFun_coeFn hr f, ae_comp_smul_μB hr (Lp.coeFn_smul c f)] with ξ h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_comm]
  left_inv f := by
    apply Lp.ext
    have hc : r * Real.sqrt r ≠ 0 := (mul_pos hr (Real.sqrt_pos.mpr hr)).ne'
    filter_upwards [srcInverseFun_coeFn hr (srcForwardFun hr f),
      ae_comp_inv_smul_μBr hr (srcForwardFun_coeFn hr f)] with x h1 h2
    rw [h1, h2, smul_inv_smul₀ hr.ne', inv_smul_smul₀ hc]
  right_inv g := by
    apply Lp.ext
    have hc : r * Real.sqrt r ≠ 0 := (mul_pos hr (Real.sqrt_pos.mpr hr)).ne'
    filter_upwards [srcForwardFun_coeFn hr (srcInverseFun hr g),
      ae_comp_smul_μB hr (srcInverseFun_coeFn hr g)] with ξ h1 h2
    rw [h1, h2, inv_smul_smul₀ hr.ne', smul_inv_smul₀ hc]
  norm_map' f := srcForwardFun_norm hr f

end UnitaryL2

def physToUnitY {r : ℝ} (hr : 0 < r) : PhysY r ≃ₗᵢ[ℝ] Y where
  toLinearEquiv := (srcUnitary hr).toLinearEquiv.prodCongr (srcUnitary hr).toLinearEquiv
  norm_map' f := by
    rw [Prod.norm_def, Prod.norm_def]
    exact congrArg₂ max ((srcUnitary hr).norm_map f.1) ((srcUnitary hr).norm_map f.2)

lemma physToUnitY_norm {r : ℝ} (hr : 0 < r) (f : PhysY r) :
    ‖physToUnitY hr f‖ = ‖f‖ :=
  (physToUnitY hr).norm_map f

abbrev CcInfBr (r : ℝ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Type _ :=
  { f : Vec 3 → V // ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ physBall r }

def physHomH2 {r : ℝ} (h : CcInfBr r Sym2Tensor) : ℝ :=
  Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Vec 3, ‖pderiv j (pderiv i h.1) x‖ ^ 2)

def physHomH1 {r : ℝ} (k : CcInfBr r Sym2Tensor) : ℝ :=
  Real.sqrt (∑ i : Fin 3, ∫ x : Vec 3, ‖pderiv i k.1 x‖ ^ 2)

lemma pderiv_scale_vec {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Vec 3 → V} {x : Vec 3} (c r : ℝ) (hf : DifferentiableAt ℝ f (r • x)) (i : Fin 3) :
    pderiv i (fun y : Vec 3 => c • f (r • y)) x = (c * r) • pderiv i f (r • x) := by
  have h1 : HasFDerivAt (fun y : Vec 3 => f (r • y))
      ((fderiv ℝ f (r • x)).comp (r • ContinuousLinearMap.id ℝ (Vec 3))) x :=
    hf.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)
  have h2 : HasFDerivAt (fun y : Vec 3 => c • f (r • y))
      (c • ((fderiv ℝ f (r • x)).comp (r • ContinuousLinearMap.id ℝ (Vec 3)))) x :=
    h1.const_smul c
  unfold pderiv
  rw [h2.fderiv]
  change c • (fderiv ℝ f (r • x) (r • eVec i)) = _
  rw [map_smul, smul_smul]

lemma pderiv2_scale_vec {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Vec 3 → V} (hf : ContDiff ℝ ∞ f) (c r : ℝ) (i j : Fin 3) (x : Vec 3) :
    pderiv j (pderiv i (fun y : Vec 3 => c • f (r • y))) x =
      (c * r ^ 2) • pderiv j (pderiv i f) (r • x) := by
  have h1 : pderiv i (fun y : Vec 3 => c • f (r • y)) =
      fun y => (c * r) • pderiv i f (r • y) :=
    funext fun y => pderiv_scale_vec c r (hf.differentiable (by simp) _) i
  rw [h1, pderiv_scale_vec (c * r) r ((pderiv_contDiff i hf).differentiable (by simp) _) j,
    mul_assoc, sq]

lemma tsupport_smul_comp_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Vec 3 → V} {c r : ℝ} (hc : c ≠ 0) (hr : r ≠ 0) :
    tsupport (fun ξ : Vec 3 => c • f (r • ξ)) = (fun ξ : Vec 3 => r • ξ) ⁻¹' tsupport f := by
  have hsupp : Function.support (fun ξ : Vec 3 => c • f (r • ξ)) =
      (fun ξ : Vec 3 => r • ξ) ⁻¹' Function.support f := by
    ext ξ
    simp [Function.mem_support, hc]
  rw [tsupport, tsupport, hsupp]
  exact ((Homeomorph.smul (Units.mk0 r hr)).preimage_closure _).symm

def unitOfPhysH {r : ℝ} (hr : 0 < r) (h : CcInfBr r Sym2Tensor) : CcInfB Sym2Tensor :=
  ⟨fun ξ => (Real.sqrt r)⁻¹ • h.1 (r • ξ),
   (h.2.1.comp (contDiff_id.const_smul r)).const_smul (Real.sqrt r)⁻¹,
   by
     have hcs : HasCompactSupport (fun ξ : Vec 3 => h.1 (r • ξ)) :=
       h.2.2.1.comp_homeomorph (Homeomorph.smul (Units.mk0 r hr.ne'))
     exact hcs.comp_left (g := fun v : Sym2Tensor => (Real.sqrt r)⁻¹ • v) (smul_zero _),
   by
     rw [tsupport_smul_comp_smul (inv_ne_zero (Real.sqrt_pos.mpr hr).ne') hr.ne']
     intro ξ hξ
     have hmem : r • ξ ∈ physBall r := h.2.2.2 hξ
     rw [physBall_eq_smul hr, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne',
       inv_smul_smul₀ hr.ne'] at hmem
     exact hmem⟩

def unitOfPhysK {r : ℝ} (hr : 0 < r) (k : CcInfBr r Sym2Tensor) : CcInfB Sym2Tensor :=
  ⟨fun ξ => Real.sqrt r • k.1 (r • ξ),
   (k.2.1.comp (contDiff_id.const_smul r)).const_smul (Real.sqrt r),
   by
     have hcs : HasCompactSupport (fun ξ : Vec 3 => k.1 (r • ξ)) :=
       k.2.2.1.comp_homeomorph (Homeomorph.smul (Units.mk0 r hr.ne'))
     exact hcs.comp_left (g := fun v : Sym2Tensor => Real.sqrt r • v) (smul_zero _),
   by
     rw [tsupport_smul_comp_smul (Real.sqrt_pos.mpr hr).ne' hr.ne']
     intro ξ hξ
     have hmem : r • ξ ∈ physBall r := k.2.2.2 hξ
     rw [physBall_eq_smul hr, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne',
       inv_smul_smul₀ hr.ne'] at hmem
     exact hmem⟩

def physOfUnitH {r : ℝ} (hr : 0 < r) (H : CcInfB Sym2Tensor) : CcInfBr r Sym2Tensor :=
  ⟨fun x => Real.sqrt r • H.1 (r⁻¹ • x),
   ((CcInfB.contDiff H).comp (contDiff_id.const_smul r⁻¹)).const_smul (Real.sqrt r),
   by
     have hcs : HasCompactSupport (fun x : Vec 3 => H.1 (r⁻¹ • x)) :=
       (CcInfB.hasCompactSupport H).comp_homeomorph (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))
     exact hcs.comp_left (g := fun v : Sym2Tensor => Real.sqrt r • v) (smul_zero _),
   by
     rw [tsupport_smul_comp_smul (Real.sqrt_pos.mpr hr).ne' (inv_ne_zero hr.ne')]
     intro x hx
     have hmem : r⁻¹ • x ∈ unitBall := CcInfB.tsupport_subset H hx
     rw [physBall_eq_smul hr, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
     exact hmem⟩

def physOfUnitK {r : ℝ} (hr : 0 < r) (P : CcInfB Sym2Tensor) : CcInfBr r Sym2Tensor :=
  ⟨fun x => (Real.sqrt r)⁻¹ • P.1 (r⁻¹ • x),
   ((CcInfB.contDiff P).comp (contDiff_id.const_smul r⁻¹)).const_smul (Real.sqrt r)⁻¹,
   by
     have hcs : HasCompactSupport (fun x : Vec 3 => P.1 (r⁻¹ • x)) :=
       (CcInfB.hasCompactSupport P).comp_homeomorph (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))
     exact hcs.comp_left (g := fun v : Sym2Tensor => (Real.sqrt r)⁻¹ • v) (smul_zero _),
   by
     rw [tsupport_smul_comp_smul (inv_ne_zero (Real.sqrt_pos.mpr hr).ne') (inv_ne_zero hr.ne')]
     intro x hx
     have hmem : r⁻¹ • x ∈ unitBall := CcInfB.tsupport_subset P hx
     rw [physBall_eq_smul hr, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
     exact hmem⟩

lemma unitOfPhysH_physOfUnitH {r : ℝ} (hr : 0 < r) (H : CcInfB Sym2Tensor) :
    unitOfPhysH hr (physOfUnitH hr H) = H := by
  apply Subtype.ext; funext ξ
  change (Real.sqrt r)⁻¹ • (Real.sqrt r • H.1 (r⁻¹ • (r • ξ))) = H.1 ξ
  rw [inv_smul_smul₀ (Real.sqrt_pos.mpr hr).ne', inv_smul_smul₀ hr.ne']

lemma unitOfPhysK_physOfUnitK {r : ℝ} (hr : 0 < r) (P : CcInfB Sym2Tensor) :
    unitOfPhysK hr (physOfUnitK hr P) = P := by
  apply Subtype.ext; funext ξ
  change Real.sqrt r • ((Real.sqrt r)⁻¹ • P.1 (r⁻¹ • (r • ξ))) = P.1 ξ
  rw [smul_inv_smul₀ (Real.sqrt_pos.mpr hr).ne', inv_smul_smul₀ hr.ne']

private lemma norm_sq_embedL2R3 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : CcInfB V) :
    ‖embedL2R3 f‖ ^ 2 = ∫ x : Vec 3, ‖f.1 x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [embedL2R3_coeFn f] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

theorem physHomH2_eq {r : ℝ} (hr : 0 < r) (h : CcInfBr r Sym2Tensor) :
    physHomH2 h = H02.homNorm (embedH02 (unitOfPhysH hr h)) := by
  unfold physHomH2 H02.homNorm H2Space.homNorm
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change ∫ x : Vec 3, ‖pderiv j (pderiv i h.1) x‖ ^ 2 =
    ‖embedL2R3 (pderivCcInfB j (pderivCcInfB i (unitOfPhysH hr h)))‖ ^ 2
  rw [norm_sq_embedL2R3]
  change _ = ∫ ξ : Vec 3, ‖pderiv j (pderiv i (unitOfPhysH hr h).1) ξ‖ ^ 2
  have hpd : ∀ ξ : Vec 3,
      ‖pderiv j (pderiv i (unitOfPhysH hr h).1) ξ‖ ^ 2 =
        r ^ 3 * ‖pderiv j (pderiv i h.1) (r • ξ)‖ ^ 2 := fun ξ => by
    change ‖pderiv j (pderiv i (fun y => (Real.sqrt r)⁻¹ • h.1 (r • y))) ξ‖ ^ 2 = _
    rw [pderiv2_scale_vec h.2.1 (Real.sqrt r)⁻¹ r i j ξ, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, mul_pow, inv_pow, Real.sq_sqrt hr.le]
    have hcoeff : r⁻¹ * (r ^ 2) ^ 2 = r ^ 3 := by field_simp
    rw [hcoeff]
  simp_rw [hpd]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun x => ‖pderiv j (pderiv i h.1) x‖ ^ 2) r (hR := hr.le),
    Module.finrank_fin_fun, smul_eq_mul,
    mul_inv_cancel_left₀ (pow_pos hr 3).ne']

theorem physHomH1_eq {r : ℝ} (hr : 0 < r) (k : CcInfBr r Sym2Tensor) :
    physHomH1 k = H01.homNorm (embedH01 (unitOfPhysK hr k)) := by
  unfold physHomH1 H01.homNorm H1Space.homNorm
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change ∫ x : Vec 3, ‖pderiv i k.1 x‖ ^ 2 =
    ‖embedL2R3 (pderivCcInfB i (unitOfPhysK hr k))‖ ^ 2
  rw [norm_sq_embedL2R3]
  change _ = ∫ ξ : Vec 3, ‖pderiv i (unitOfPhysK hr k).1 ξ‖ ^ 2
  have hpd : ∀ ξ : Vec 3,
      ‖pderiv i (unitOfPhysK hr k).1 ξ‖ ^ 2 =
        r ^ 3 * ‖pderiv i k.1 (r • ξ)‖ ^ 2 := fun ξ => by
    change ‖pderiv i (fun y => Real.sqrt r • k.1 (r • y)) ξ‖ ^ 2 = _
    rw [pderiv_scale_vec (Real.sqrt r) r (k.2.1.differentiable (by simp) _) i,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, Real.sq_sqrt hr.le]
    ring
  simp_rw [hpd]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun x => ‖pderiv i k.1 x‖ ^ 2) r (hR := hr.le),
    Module.finrank_fin_fun, smul_eq_mul,
    mul_inv_cancel_left₀ (pow_pos hr 3).ne']

theorem physHom_equiv_unitNorm {r : ℝ} (hr : 0 < r) (h k : CcInfBr r Sym2Tensor) :
    let u : X := (embedH02 (unitOfPhysH hr h), embedH01 (unitOfPhysK hr k))
    max (physHomH2 h) (physHomH1 k) ≤ ‖u‖ ∧ ‖u‖ ≤ 5 * max (physHomH2 h) (physHomH1 k) := by
  intro u
  rw [physHomH2_eq hr h, physHomH1_eq hr k, Prod.norm_def]
  constructor
  · exact max_le_max (H02.homNorm_le_norm u.1) (H01.homNorm_le_norm u.2)
  · have h1 : ‖u.1‖ ≤ 5 * max (H02.homNorm u.1) (H01.homNorm u.2) :=
      (H02.norm_le_five_homNorm u.1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    have h2 : ‖u.2‖ ≤ 5 * max (H02.homNorm u.1) (H01.homNorm u.2) := by
      have hsq5 : Real.sqrt 5 ≤ 5 := by
        have : Real.sqrt 5 ≤ Real.sqrt 25 := Real.sqrt_le_sqrt (by norm_num)
        rwa [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)] at this
      calc ‖u.2‖ ≤ Real.sqrt 5 * H01.homNorm u.2 := H01.norm_le_sqrt5_homNorm u.2
        _ ≤ 5 * H01.homNorm u.2 := mul_le_mul_of_nonneg_right hsq5 (H1Space.homNorm_nonneg _)
        _ ≤ 5 * max (H02.homNorm u.1) (H01.homNorm u.2) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    exact max_le h1 h2

theorem einsteinMap_phys_rescale {t r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2)
    (h k : CcInfBr r Sym2Tensor) {ξ : Vec 3} (hξ : ξ ∈ ball)
    (hmet : IsMetricAt (flatMetric + fun x => (h.1 x).val) (r • ξ)) :
    let H : Test := Real.sqrt r • unitOfPhysH hr h
    let P : Test := Real.sqrt r • unitOfPhysK hr k
    einsteinMap (flatMetric + field H) (second t r + field P) ξ =
      r ^ 2 • einsteinMap (flatMetric + fun x => (h.1 x).val)
        (vacK3 t + fun x => (k.1 x).val) (r • ξ) := by
  intro H P
  have hr_abs : |r| ≤ 1 / 2 := by rw [abs_of_pos hr]; exact hr'
  have hin : r • ξ ∈ vacPatch3 := in_chart hr_abs hξ

  have hH_eq : ∀ y : Vec 3, field H y = (h.1 (r • y)).val := fun y => by
    change (Real.sqrt r • ((Real.sqrt r)⁻¹ • h.1 (r • y))).val = _
    rw [smul_inv_smul₀ (Real.sqrt_pos.mpr hr).ne']
  have hP_eq : ∀ y : Vec 3, field P y = r • (k.1 (r • y)).val := fun y => by
    change (Real.sqrt r • (Real.sqrt r • k.1 (r • y))).val = _
    rw [smul_smul, Real.mul_self_sqrt hr.le]; rfl
  let g_phys : Vec 3 → SMat 3 := flatMetric + fun x => (h.1 x).val
  let K_phys : Vec 3 → SMat 3 := vacK3 t + fun x => (k.1 x).val
  let g_unit : Vec 3 → SMat 3 := flatMetric + field H
  let K_unit : Vec 3 → SMat 3 := second t r + field P
  have h_cd : ContDiff ℝ ∞ (fun x => (h.1 x).val) :=
    Sym2Tensor.toSMatCLM.contDiff.comp h.2.1
  have k_cd : ContDiff ℝ ∞ (fun x => (k.1 x).val) :=
    Sym2Tensor.toSMatCLM.contDiff.comp k.2.1
  have hK_phys_cd : ContDiffAt ℝ ∞ K_phys (r • ξ) :=
    (vacK3_contDiffAt_patch t hin).add k_cd.contDiffAt
  have hg_unit_met : IsMetricAt g_unit ξ := by
    have heq_g : g_unit = fun y => g_phys (r • y) := by
      funext y; simp only [g_unit, g_phys, Pi.add_apply, flatMetric, hH_eq]
    rw [heq_g]
    have hsm : Continuous (fun y : Vec 3 => r • y) := continuous_const_smul r
    refine ⟨?_, (hsm.continuousAt (x := ξ)).eventually hmet.2⟩
    filter_upwards [(hsm.continuousAt (x := ξ)).eventually hmet.1] with y hy
    exact hy.comp y (contDiff_id.const_smul r).contDiffAt
  have hK_unit_cd : ContDiffAt ℝ ∞ K_unit ξ :=
    (second_smooth t hr_abs hξ).add (smooth_field P).contDiffAt

  let B : Vec 3 →L[ℝ] Vec 3 := r • ContinuousLinearMap.id ℝ _
  let M : Pair 3 →L[ℝ] Pair 3 :=
    (ContinuousLinearMap.fst ℝ (SMat 3) (SMat 3)).prod (r • ContinuousLinearMap.snd ℝ _ _)
  have hpair_eq : (fun y => (g_unit y, K_unit y)) = M ∘ (fun z => (g_phys z, K_phys z)) ∘ B := by
    funext y
    apply Prod.ext
    · change flatMetric y + field H y = flatMetric (r • y) + (h.1 (r • y)).val
      simp only [flatMetric, hH_eq]
    · change second t r y + field P y = r • (vacK3 t (r • y) + (k.1 (r • y)).val)
      simp only [second, hP_eq, smul_add]
  have hjet : stretch (1 : ℝ) 2 (Gromov.Targets.jet 2 (fun y => (g_unit y, K_unit y)) ξ) =
      stretch r 2 (Gromov.Targets.jet 2 (fun z => (g_phys z, K_phys z)) (r • ξ)) := by
    have hc : ContDiffAt ℝ ∞ (fun z => (g_phys z, K_phys z)) (B ξ) :=
      hmet.contDiffAt.prodMk hK_phys_cd
    funext i
    apply ContinuousMultilinearMap.ext
    intro v
    have he : Gromov.Targets.jet 2 (fun y => (g_unit y, K_unit y)) ξ i v =
        M (r ^ i.val • Gromov.Targets.jet 2 (fun z => (g_phys z, K_phys z)) (r • ξ) i v) := by
      rw [hpair_eq]
      change iteratedFDeriv ℝ i.val (M ∘ ((fun z => (g_phys z, K_phys z)) ∘ B)) ξ v =
        M (r ^ i.val • iteratedFDeriv ℝ i.val (fun z => (g_phys z, K_phys z)) (B ξ) v)
      rw [M.iteratedFDeriv_comp_left (hc.comp ξ B.contDiff.contDiffAt) (by simp),
        Scaling.iterated_comp_at i.val B hc]
      change M (iteratedFDeriv ℝ i.val (fun z => (g_phys z, K_phys z)) (B ξ) (fun j => r • v j)) = _
      rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => r) v]
      simp
    rw [stretch_apply, he, stretch_apply]
    split <;> simp [M, pow_succ', smul_smul, mul_comm]
  have hdom_u : Gromov.Targets.jet 2 (fun y => (g_unit y, K_unit y)) ξ ∈ (einsteinOp 3).dom :=
    jet_mem_einsteinMetricJetDomain 2 hg_unit_met hK_unit_cd
  have hdom_p : Gromov.Targets.jet 2 (fun z => (g_phys z, K_phys z)) (r • ξ) ∈ (einsteinOp 3).dom :=
    jet_mem_einsteinMetricJetDomain 2 hmet hK_phys_cd
  have h1 := Dilation.constraint 1 hdom_u
  rw [one_pow, one_smul, hjet, Dilation.constraint r hdom_p] at h1
  have hu_eval : (einsteinOp 3).F (Gromov.Targets.jet 2 (fun y => (g_unit y, K_unit y)) ξ) =
      einsteinMap g_unit K_unit ξ := einsteinOp_eval hg_unit_met hK_unit_cd
  have hp_eval : (einsteinOp 3).F (Gromov.Targets.jet 2 (fun z => (g_phys z, K_phys z)) (r • ξ)) =
      einsteinMap g_phys K_phys (r • ξ) := einsteinOp_eval hmet hK_phys_cd
  rw [← hu_eval, ← hp_eval, ← h1]

def PhysRepresents (r : ℝ) (f : PhysY r) (S : Vec 3 → ℝ × Vec 3) : Prop :=
  ((f.1 : Vec 3 → ℝ) =ᵐ[μBr r] fun x => (S x).1) ∧
    ((f.2 : Vec 3 → EuclVec) =ᵐ[μBr r] fun x => toE3 (S x).2)

def PhysSolves (t r : ℝ) (hr : 0 < r) (u : X) (f : PhysY r) : Prop :=
  ∃ (h k : ℕ → CcInfBr r Sym2Tensor) (y : ℕ → PhysY r),
    Tendsto (fun n => (embedH02 (unitOfPhysH hr (h n)), embedH01 (unitOfPhysK hr (k n))))
      atTop (𝓝 u) ∧
    Tendsto y atTop (𝓝 f) ∧
    ∀ᶠ n in atTop,
      (∀ x ∈ closedBallE r, IsMetricAt (flatMetric + fun z => ((h n).1 z).val) x) ∧
      PhysRepresents r (y n)
        (einsteinMap (flatMetric + fun z => ((h n).1 z).val)
          (vacK3 t + fun z => ((k n).1 z).val))

lemma smul_closedBallE_one {r : ℝ} (hr : 0 < r) {ξ : Vec 3} :
    r • ξ ∈ closedBallE r ↔ ξ ∈ ball := by
  change euclNorm (r • ξ) ≤ r ↔ euclNorm ξ ≤ 1
  rw [euclNorm_smul, abs_of_pos hr]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem physSolves_iff {t r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) (u : X) (f : PhysY r) :
    PhysSolves t r hr u f ↔ Solves t r (Real.sqrt r) u (physToUnitY hr f) := by
  have hs_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hs_ne : Real.sqrt r ≠ 0 := hs_pos.ne'
  constructor
  · rintro ⟨h, k, y, hu, hy, hev⟩
    refine ⟨fun n => (Real.sqrt r • unitOfPhysH hr (h n), Real.sqrt r • unitOfPhysK hr (k n)),
      fun n => Real.sqrt r • physToUnitY hr (y n), ?_, ?_, ?_⟩
    · have hseq : (fun n => Dilation.insert (Real.sqrt r • unitOfPhysH hr (h n),
          Real.sqrt r • unitOfPhysK hr (k n))) =
          fun n => Real.sqrt r • (embedH02 (unitOfPhysH hr (h n)),
            embedH01 (unitOfPhysK hr (k n))) := funext fun n => by
        rw [Dilation.insert, Shrinking.test, map_smul, map_smul]; rfl
      rw [hseq]
      exact hu.const_smul (Real.sqrt r)
    · exact ((physToUnitY hr).continuous.continuousAt.tendsto.comp hy).const_smul (Real.sqrt r)
    · filter_upwards [hev] with n ⟨hmet, hrep1, hrep2⟩
      have hmet_u : ∀ ξ ∈ ball, IsMetricAt (flatMetric + field (Real.sqrt r • unitOfPhysH hr (h n))) ξ := by
        intro ξ hξ
        have hm := hmet (r • ξ) ((smul_closedBallE_one hr).mpr hξ)
        have heq_f : flatMetric + field (Real.sqrt r • unitOfPhysH hr (h n)) =
            fun y => (flatMetric + fun z => ((h n).1 z).val) (r • y) := by
          funext y
          simp only [Pi.add_apply, flatMetric]
          congr 1
          change (Real.sqrt r • ((Real.sqrt r)⁻¹ • (h n).1 (r • y))).val = _
          rw [smul_inv_smul₀ hs_ne]
        rw [heq_f]
        have hsm : Continuous (fun y : Vec 3 => r • y) := continuous_const_smul r
        refine ⟨?_, (hsm.continuousAt (x := ξ)).eventually hm.2⟩
        filter_upwards [(hsm.continuousAt (x := ξ)).eventually hm.1] with y hy
        exact hy.comp y (contDiff_id.const_smul r).contDiffAt
      refine ⟨hmet_u, ?_, ?_⟩
      · filter_upwards [Lp.coeFn_smul (Real.sqrt r) (physToUnitY hr (y n)).1,
          srcForwardFun_coeFn hr (y n).1,
          ae_comp_smul_μB hr hrep1,
          ae_restrict_mem unitBall_measurableSet] with ξ hsm hfw hr1 hξu
        have hξb : ξ ∈ ball := unitBall_subset_closedBallE_one hξu
        have hm := hmet (r • ξ) ((smul_closedBallE_one hr).mpr hξb)
        have hsc := congrArg Prod.fst (einsteinMap_phys_rescale (t := t) hr hr' (h n) (k n) hξb hm)
        change ((Real.sqrt r • (physToUnitY hr (y n)).1 : L2B ℝ) : Vec 3 → ℝ) ξ = _
        rw [hsm, Pi.smul_apply]
        change Real.sqrt r • (srcForwardFun hr (y n).1 : Vec 3 → ℝ) ξ =
          (einsteinMap (flatMetric + field (Real.sqrt r • unitOfPhysH hr (h n)))
            (second t r + field (Real.sqrt r • unitOfPhysK hr (k n))) ξ).1
        rw [hfw, hr1]
        simp only [smul_eq_mul] at hsc ⊢
        rw [hsc]
        have hsq : Real.sqrt r * (r * Real.sqrt r) = r ^ 2 := by
          calc Real.sqrt r * (r * Real.sqrt r) = r * (Real.sqrt r * Real.sqrt r) := by ring
            _ = r * r := by rw [Real.mul_self_sqrt hr.le]
            _ = r ^ 2 := by ring
        rw [← mul_assoc, hsq, Prod.smul_fst, smul_eq_mul]
      · filter_upwards [Lp.coeFn_smul (Real.sqrt r) (physToUnitY hr (y n)).2,
          srcForwardFun_coeFn hr (y n).2,
          ae_comp_smul_μB hr hrep2,
          ae_restrict_mem unitBall_measurableSet] with ξ hsm hfw hr2 hξu
        have hξb : ξ ∈ ball := unitBall_subset_closedBallE_one hξu
        have hm := hmet (r • ξ) ((smul_closedBallE_one hr).mpr hξb)
        have hsc := congrArg Prod.snd (einsteinMap_phys_rescale (t := t) hr hr' (h n) (k n) hξb hm)
        change ((Real.sqrt r • (physToUnitY hr (y n)).2 : L2B EuclVec) : Vec 3 → EuclVec) ξ = _
        rw [hsm, Pi.smul_apply]
        change Real.sqrt r • (srcForwardFun hr (y n).2 : Vec 3 → EuclVec) ξ = _
        rw [hfw, hr2, smul_smul]
        have hsq : Real.sqrt r * (r * Real.sqrt r) = r ^ 2 := by
          calc Real.sqrt r * (r * Real.sqrt r) = r * (Real.sqrt r * Real.sqrt r) := by ring
            _ = r * r := by rw [Real.mul_self_sqrt hr.le]
            _ = r ^ 2 := by ring
        rw [hsq]
        change r ^ 2 • toE3 _ = toE3 (einsteinMap (flatMetric + field (Real.sqrt r • unitOfPhysH hr (h n)))
          (second t r + field (Real.sqrt r • unitOfPhysK hr (k n))) ξ).2
        rw [hsc, Prod.smul_snd, map_smul]
  · rintro ⟨v, y, hv, hy, hev⟩
    let h : ℕ → CcInfBr r Sym2Tensor := fun n => physOfUnitH hr ((Real.sqrt r)⁻¹ • (v n).1)
    let k : ℕ → CcInfBr r Sym2Tensor := fun n => physOfUnitK hr ((Real.sqrt r)⁻¹ • (v n).2)
    let yp : ℕ → PhysY r := fun n => (physToUnitY hr).symm ((Real.sqrt r)⁻¹ • y n)
    refine ⟨h, k, yp, ?_, ?_, ?_⟩
    · have hseq : (fun n => (embedH02 (unitOfPhysH hr (h n)), embedH01 (unitOfPhysK hr (k n)))) =
          fun n => (Real.sqrt r)⁻¹ • Dilation.insert (v n) := funext fun n => by
        simp only [h, k, unitOfPhysH_physOfUnitH, unitOfPhysK_physOfUnitK]
        rw [Dilation.insert, Shrinking.test, map_smul, map_smul]; rfl
      rw [hseq]
      have hlim := hv.const_smul (Real.sqrt r)⁻¹
      rwa [inv_smul_smul₀ hs_ne] at hlim
    · have hlim := ((physToUnitY hr).symm.continuous.continuousAt.tendsto.comp
        (hy.const_smul (Real.sqrt r)⁻¹))
      rwa [inv_smul_smul₀ hs_ne, (physToUnitY hr).symm_apply_apply] at hlim
    · filter_upwards [hev] with n ⟨hmet_u, hrep1, hrep2⟩
      have hHv : Real.sqrt r • unitOfPhysH hr (h n) = (v n).1 := by
        simp only [h, unitOfPhysH_physOfUnitH, smul_inv_smul₀ hs_ne]
      have hPv : Real.sqrt r • unitOfPhysK hr (k n) = (v n).2 := by
        simp only [k, unitOfPhysK_physOfUnitK, smul_inv_smul₀ hs_ne]
      have hmet_p : ∀ x ∈ closedBallE r, IsMetricAt (flatMetric + fun z => ((h n).1 z).val) x := by
        intro x hx
        have hξb : r⁻¹ • x ∈ ball := by
          rw [← smul_closedBallE_one hr, smul_inv_smul₀ hr.ne']; exact hx
        have hm := hmet_u (r⁻¹ • x) hξb
        have heq_f : (flatMetric + fun z => ((h n).1 z).val) =
            fun z => (flatMetric + field (v n).1) (r⁻¹ • z) := by
          funext z
          simp only [Pi.add_apply, flatMetric]
          congr 1
          change (Real.sqrt r • ((Real.sqrt r)⁻¹ • (v n).1.1 (r⁻¹ • z))).val = _
          rw [smul_inv_smul₀ hs_ne]; rfl
        rw [heq_f]
        have hsm : Continuous (fun y : Vec 3 => r⁻¹ • y) := continuous_const_smul r⁻¹
        refine ⟨?_, (hsm.continuousAt (x := x)).eventually hm.2⟩
        filter_upwards [(hsm.continuousAt (x := x)).eventually hm.1] with y hy
        exact hy.comp y (contDiff_id.const_smul r⁻¹).contDiffAt
      refine ⟨hmet_p, ?_, ?_⟩
      · filter_upwards [srcInverseFun_coeFn hr ((Real.sqrt r)⁻¹ • (y n).1),
          ae_comp_inv_smul_μBr hr (Lp.coeFn_smul (Real.sqrt r)⁻¹ (y n).1),
          ae_comp_inv_smul_μBr hr hrep1,
          ae_restrict_mem (physBall_measurableSet r)] with x hinv hsm hr1 hxp
        have hξu : r⁻¹ • x ∈ unitBall := by
          rw [physBall_eq_smul hr, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne'] at hxp; exact hxp
        have hξb : r⁻¹ • x ∈ ball := unitBall_subset_closedBallE_one hξu
        have hm := hmet_p (r • (r⁻¹ • x)) ((smul_closedBallE_one hr).mpr hξb)
        have hsc := congrArg Prod.fst (einsteinMap_phys_rescale (t := t) hr hr' (h n) (k n) hξb hm)
        rw [hHv, hPv, smul_inv_smul₀ hr.ne'] at hsc
        change ((srcInverseFun hr ((Real.sqrt r)⁻¹ • (y n).1) : L2Br r ℝ) : Vec 3 → ℝ) x = _
        rw [hinv, hsm, Pi.smul_apply, hr1]
        change (r * Real.sqrt r)⁻¹ * ((Real.sqrt r)⁻¹ * (geometric t r (v n) (r⁻¹ • x)).1) = _
        rw [show (geometric t r (v n) (r⁻¹ • x)).1 =
          r ^ 2 * (einsteinMap (flatMetric + fun z => ((h n).1 z).val)
            (vacK3 t + fun z => ((k n).1 z).val) x).1 from hsc]
        have hfac : (r * Real.sqrt r)⁻¹ * ((Real.sqrt r)⁻¹ * r ^ 2) = 1 := by
          rw [← mul_assoc, ← mul_inv, mul_assoc, Real.mul_self_sqrt hr.le, ← sq,
            inv_mul_cancel₀ (sq_pos_of_pos hr).ne']
        rw [← mul_assoc, ← mul_assoc, mul_assoc (r * Real.sqrt r)⁻¹, hfac, one_mul]
      · filter_upwards [srcInverseFun_coeFn hr ((Real.sqrt r)⁻¹ • (y n).2),
          ae_comp_inv_smul_μBr hr (Lp.coeFn_smul (Real.sqrt r)⁻¹ (y n).2),
          ae_comp_inv_smul_μBr hr hrep2,
          ae_restrict_mem (physBall_measurableSet r)] with x hinv hsm hr2 hxp
        have hξu : r⁻¹ • x ∈ unitBall := by
          rw [physBall_eq_smul hr, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne'] at hxp; exact hxp
        have hξb : r⁻¹ • x ∈ ball := unitBall_subset_closedBallE_one hξu
        have hm := hmet_p (r • (r⁻¹ • x)) ((smul_closedBallE_one hr).mpr hξb)
        have hsc := congrArg Prod.snd (einsteinMap_phys_rescale (t := t) hr hr' (h n) (k n) hξb hm)
        rw [hHv, hPv, smul_inv_smul₀ hr.ne'] at hsc
        change ((srcInverseFun hr ((Real.sqrt r)⁻¹ • (y n).2) : L2Br r EuclVec) : Vec 3 → EuclVec) x = _
        rw [hinv, hsm, Pi.smul_apply, hr2, smul_smul]
        change ((r * Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹) • toE3 (geometric t r (v n) (r⁻¹ • x)).2 = _
        rw [show (geometric t r (v n) (r⁻¹ • x)).2 =
          r ^ 2 • (einsteinMap (flatMetric + fun z => ((h n).1 z).val)
            (vacK3 t + fun z => ((k n).1 z).val) x).2 from hsc, map_smul, smul_smul]
        have hfac : (r * Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹ * r ^ 2 = 1 := by
          rw [← mul_inv, mul_assoc, Real.mul_self_sqrt hr.le, ← sq,
            inv_mul_cancel₀ (sq_pos_of_pos hr).ne']
        rw [hfac, one_smul]

theorem physical_ball_weak_sharp :
    ∃ η D K c : ℝ, 0 < η ∧ 0 < D ∧ 0 < K ∧ 0 < c ∧
      ∀ t r : ℝ, |t| ≤ 1 → (hr : 0 < r) → r ≤ η →
        (∀ f : PhysY r, D * Real.sqrt r * ‖f‖ ≤ (d t r) ^ 2 →
          ∃ u : X, PhysSolves t r hr u f ∧
            d t r * (H02.homNorm u.1 + H01.homNorm u.2) ≤ K * ‖f‖) ∧
        (∃ g_r : PhysY r, ‖g_r‖ = 1 ∧
          (∃ j_r : CcInfBr r EuclVec,
            PhysRepresents r g_r (fun x => (0, toE3.symm (j_r.1 x))) ∧
            tsupport j_r.1 ⊆ closedBallE (r / 2)) ∧
          ∀ ε : ℝ, 0 < ε → D * Real.sqrt r * ε ≤ (d t r) ^ 2 →
            ∀ u : X, PhysSolves t r hr u (ε • g_r) →
              c * ε ≤ d t r * (H02.homNorm u.1 + H01.homNorm u.2)) := by
  obtain ⟨η₀, D, K₀, c₀, g, hη₀, hD, hK₀, hc₀, hg_norm, ⟨j, hgj, hj_supp⟩, hmain⟩ := weak_sharp
  let η : ℝ := min η₀ (1 / 2)
  have hη : 0 < η := lt_min hη₀ (by norm_num)
  refine ⟨η, D, 2 * K₀, c₀ / 5, hη, hD, by positivity, by positivity, fun t r ht hr hr' => ?_⟩
  have hr_η₀ : r ≤ η₀ := hr'.trans (min_le_left _ _)
  have hr_half : r ≤ 1 / 2 := hr'.trans (min_le_right _ _)
  obtain ⟨hup, hlo⟩ := hmain t r ht hr hr_η₀
  constructor
  · intro f hf
    have hf' : D * Real.sqrt r * ‖physToUnitY hr f‖ ≤ (d t r) ^ 2 := by
      rwa [physToUnitY_norm]
    obtain ⟨u, hsol, hbd⟩ := hup (physToUnitY hr f) hf'
    refine ⟨u, (physSolves_iff hr hr_half u f).mpr hsol, ?_⟩
    rw [physToUnitY_norm] at hbd
    have hsum : H02.homNorm u.1 + H01.homNorm u.2 ≤ 2 * ‖u‖ := by
      have h1 : H02.homNorm u.1 ≤ ‖u‖ := (H02.homNorm_le_norm u.1).trans (norm_fst_le u)
      have h2 : H01.homNorm u.2 ≤ ‖u‖ := (H01.homNorm_le_norm u.2).trans (norm_snd_le u)
      linarith
    calc d t r * (H02.homNorm u.1 + H01.homNorm u.2)
        ≤ d t r * (2 * ‖u‖) := mul_le_mul_of_nonneg_left hsum (d_pos t hr).le
      _ = 2 * (d t r * ‖u‖) := by ring
      _ ≤ 2 * (K₀ * ‖f‖) := mul_le_mul_of_nonneg_left hbd (by norm_num)
      _ = 2 * K₀ * ‖f‖ := by ring
  · let g_r : PhysY r := (physToUnitY hr).symm g
    let j_r : CcInfBr r EuclVec :=
      ⟨fun x => (r * Real.sqrt r)⁻¹ • j.1 (r⁻¹ • x),
       ((CcInfB.contDiff j).comp (contDiff_id.const_smul r⁻¹)).const_smul (r * Real.sqrt r)⁻¹,
       by
         have hcs : HasCompactSupport (fun x : Vec 3 => j.1 (r⁻¹ • x)) :=
           (CcInfB.hasCompactSupport j).comp_homeomorph (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))
         exact hcs.comp_left (g := fun v : EuclVec => (r * Real.sqrt r)⁻¹ • v) (smul_zero _),
       by
         rw [tsupport_smul_comp_smul (inv_ne_zero (mul_pos hr (Real.sqrt_pos.mpr hr)).ne') (inv_ne_zero hr.ne')]
         intro x hx
         have hmem : r⁻¹ • x ∈ unitBall := CcInfB.tsupport_subset j hx
         rw [physBall_eq_smul hr, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
         exact hmem⟩
    refine ⟨g_r, by rw [(physToUnitY hr).symm.norm_map, hg_norm], ⟨j_r, ?_, ?_⟩, ?_⟩
    · refine ⟨?_, ?_⟩
      · have hg1 : g.1 = 0 := by rw [hgj]
        have hgr1 : g_r.1 = 0 := by
          change (srcUnitary hr).symm g.1 = 0; rw [hg1, map_zero]
        rw [hgr1]
        exact Lp.coeFn_zero ℝ 2 (μBr r)
      · have hg2 : g.2 = embedL2B j := by rw [hgj]
        have h2_ae : (g.2 : Vec 3 → EuclVec) =ᵐ[μB] j.1 := by rw [hg2]; exact embedL2B_coeFn j
        filter_upwards [srcInverseFun_coeFn hr g.2,
          ae_comp_inv_smul_μBr hr h2_ae] with x h1 h2
        change ((srcInverseFun hr g.2 : L2Br r EuclVec) : Vec 3 → EuclVec) x = toE3 (toE3.symm (j_r.1 x))
        rw [h1, h2, toE3.apply_symm_apply]
    · rw [tsupport_smul_comp_smul (inv_ne_zero (mul_pos hr (Real.sqrt_pos.mpr hr)).ne') (inv_ne_zero hr.ne')]
      intro x hx
      have hle : euclNorm (r⁻¹ • x) ≤ 1 / 2 := hj_supp hx
      rw [euclNorm_smul, abs_of_pos (inv_pos.mpr hr)] at hle
      change euclNorm x ≤ r / 2
      have hmul := mul_le_mul_of_nonneg_left hle hr.le
      rwa [mul_inv_cancel_left₀ hr.ne', mul_one_div] at hmul
    · intro ε hε hsmall u hsol
      have hsol_u : Solves t r (Real.sqrt r) u (ε • g) := by
        have h1 := (physSolves_iff hr hr_half u (ε • g_r)).mp hsol
        rwa [map_smul, (physToUnitY hr).apply_symm_apply] at h1
      have hbd := hlo ε hε hsmall u hsol_u
      have hnorm_le : ‖u‖ ≤ 5 * (H02.homNorm u.1 + H01.homNorm u.2) := by
        rw [Prod.norm_def]
        have h1 : ‖u.1‖ ≤ 5 * (H02.homNorm u.1 + H01.homNorm u.2) :=
          (H02.norm_le_five_homNorm u.1).trans
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (H1Space.homNorm_nonneg _)) (by norm_num))
        have h2 : ‖u.2‖ ≤ 5 * (H02.homNorm u.1 + H01.homNorm u.2) := by
          have hsq5 : Real.sqrt 5 ≤ 5 := by
            have : Real.sqrt 5 ≤ Real.sqrt 25 := Real.sqrt_le_sqrt (by norm_num)
            rwa [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)] at this
          calc ‖u.2‖ ≤ Real.sqrt 5 * H01.homNorm u.2 := H01.norm_le_sqrt5_homNorm u.2
            _ ≤ 5 * H01.homNorm u.2 := mul_le_mul_of_nonneg_right hsq5 (H1Space.homNorm_nonneg _)
            _ ≤ 5 * (H02.homNorm u.1 + H01.homNorm u.2) :=
                mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (H2Space.homNorm_nonneg _)) (by norm_num)
        exact max_le h1 h2
      have hd_pos := d_pos t hr
      have hstep : d t r * ‖u‖ ≤ 5 * (d t r * (H02.homNorm u.1 + H01.homNorm u.2)) := by
        calc d t r * ‖u‖ ≤ d t r * (5 * (H02.homNorm u.1 + H01.homNorm u.2)) :=
              mul_le_mul_of_nonneg_left hnorm_le hd_pos.le
          _ = 5 * (d t r * (H02.homNorm u.1 + H01.homNorm u.2)) := by ring
      linarith

end Gromov.Physics.WeakConstraint
