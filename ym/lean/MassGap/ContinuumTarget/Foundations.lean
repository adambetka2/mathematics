module

public import MassGap.ContinuumTarget.Target
public import Mathlib.Analysis.Quaternion
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Topology Filter Metric
open scoped ContDiff Manifold Quaternion BigOperators
open Gromov.Physics Gromov.Physics.YangMills

namespace YMMassGap.ContinuumTarget

section SU2Gauge

abbrev QSphere := Metric.sphere (0 : ℍ) 1

instance instFiniteDimensionalQuaternion : FiniteDimensional ℝ ℍ :=
  Quaternion.linearIsometryEquivTuple.symm.toLinearEquiv.finiteDimensional

instance instNormedAlgebraRatQuaternion : NormedAlgebra ℚ ℍ where
  norm_smul_le q x := by
    have hq : (q • x : ℍ) = ((q : ℝ) : ℍ) * x := by
      rw [Algebra.smul_def]
      congr 1
    rw [hq, norm_mul, Quaternion.norm_coe, Rat.norm_cast_real]

theorem finrank_quaternion : Module.finrank ℝ ℍ = 3 + 1 := by
  rw [Quaternion.linearIsometryEquivTuple.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

instance instFactFinrankQuaternion : Fact (Module.finrank ℝ ℍ = 3 + 1) :=
  ⟨finrank_quaternion⟩

def euclToVec3 : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] Vec 3 where
  toFun := WithLp.ofLp
  invFun := WithLp.toLp 2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)
  continuous_invFun := PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)

structure SU2Quat where
  val : QSphere

namespace SU2Quat

instance : TopologicalSpace SU2Quat :=
  TopologicalSpace.induced SU2Quat.val inferInstance

def toSphere : SU2Quat ≃ₜ QSphere where
  toFun := SU2Quat.val
  invFun := SU2Quat.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

lemma ext {a b : SU2Quat} (h : a.val.1 = b.val.1) : a = b := by
  cases a; cases b; congr; exact Subtype.ext h

instance : T2Space SU2Quat :=
  toSphere.symm.t2Space

instance : CompactSpace SU2Quat := by
  have : CompactSpace QSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℍ) 1)
  exact toSphere.symm.compactSpace

instance : ConnectedSpace SU2Quat := by
  have hrank : (1 : Cardinal) < Module.rank ℝ ℍ := by
    rw [← Module.finrank_eq_rank, finrank_quaternion]
    norm_cast
  have hconn : IsConnected (Metric.sphere (0 : ℍ) 1) :=
    (isPathConnected_sphere hrank (0 : ℍ) zero_le_one).isConnected
  have : ConnectedSpace QSphere := Subtype.connectedSpace hconn
  exact toSphere.symm.surjective.connectedSpace toSphere.symm.continuous

lemma norm_val (a : SU2Quat) : ‖a.val.1‖ = 1 := by
  simp

lemma mul_star_self (a : SU2Quat) : a.val.1 * star a.val.1 = 1 := by
  have hsq : Quaternion.normSq a.val.1 = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, norm_val a, mul_one]
  rw [Quaternion.normSq_def'] at hsq
  ext <;> simp <;> linarith

lemma star_mul_self (a : SU2Quat) : star a.val.1 * a.val.1 = 1 := by
  have hsq : Quaternion.normSq a.val.1 = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, norm_val a, mul_one]
  rw [Quaternion.normSq_def'] at hsq
  ext <;> simp <;> linarith

instance : Group SU2Quat where
  one := ⟨⟨1, by simp⟩⟩
  mul a b := ⟨⟨a.val.1 * b.val.1, by
    simp [norm_mul, norm_val a, norm_val b]⟩⟩
  inv a := ⟨⟨star a.val.1, by
    simp [norm_val a]⟩⟩
  mul_assoc a b c := SU2Quat.ext (mul_assoc _ _ _)
  one_mul a := SU2Quat.ext (one_mul _)
  mul_one a := SU2Quat.ext (mul_one _)
  inv_mul_cancel a := SU2Quat.ext (star_mul_self a)

@[simp] lemma one_val : (1 : SU2Quat).val.1 = 1 := rfl
@[simp] lemma mul_val (a b : SU2Quat) : (a * b).val.1 = a.val.1 * b.val.1 := rfl
@[simp] lemma inv_val (a : SU2Quat) : a⁻¹.val.1 = star a.val.1 := rfl

def su2Chart (c : OpenPartialHomeomorph QSphere (EuclideanSpace ℝ (Fin 3))) :
    OpenPartialHomeomorph SU2Quat (Vec 3) :=
  (toSphere.toOpenPartialHomeomorph.trans c).trans euclToVec3.toHomeomorph.toOpenPartialHomeomorph

instance instChartedSpace : ChartedSpace (Vec 3) SU2Quat where
  atlas := su2Chart '' atlas (EuclideanSpace ℝ (Fin 3)) QSphere
  chartAt p := su2Chart (chartAt (EuclideanSpace ℝ (Fin 3)) p.val)
  mem_chart_source p := by
    simp [su2Chart, toSphere]
  chart_mem_atlas p :=
    ⟨chartAt (EuclideanSpace ℝ (Fin 3)) p.val, chart_mem_atlas _ p.val, rfl⟩

private lemma su2Chart_symm_trans (c₁ c₂ : OpenPartialHomeomorph QSphere (EuclideanSpace ℝ (Fin 3))) :
    ∀ x ∈ ((su2Chart c₁).symm.trans (su2Chart c₂)).source,
      ((su2Chart c₁).symm.trans (su2Chart c₂)) x =
        euclToVec3 ((c₁.symm.trans c₂) (euclToVec3.symm x)) := fun _ _ => rfl

private lemma su2Chart_symm_trans_source
    (c₁ c₂ : OpenPartialHomeomorph QSphere (EuclideanSpace ℝ (Fin 3))) :
    ((su2Chart c₁).symm.trans (su2Chart c₂)).source =
      euclToVec3.symm ⁻¹' (c₁.symm.trans c₂).source := by
  ext x
  simp [su2Chart, toSphere, Set.mem_preimage]

instance instHasGroupoid : HasGroupoid SU2Quat (contDiffGroupoid ∞ 𝓘(ℝ, Vec 3)) where
  compatible {e₁ e₂} he₁ he₂ := by
    have : IsManifold (𝓡 3) ω QSphere := EuclideanSpace.instIsManifoldSphere (E := ℍ)
    rcases he₁ with ⟨c₁, hc₁, rfl⟩
    rcases he₂ with ⟨c₂, hc₂, rfl⟩
    have h12 : c₁.symm.trans c₂ ∈ contDiffGroupoid ω (𝓡 3) :=
      HasGroupoid.compatible (G := contDiffGroupoid ω (𝓡 3)) hc₁ hc₂
    have hfwd : ContDiffOn ℝ ∞ ((su2Chart c₁).symm.trans (su2Chart c₂))
        ((su2Chart c₁).symm.trans (su2Chart c₂)).source := by
      have hcd : ContDiffOn ℝ ∞ (c₁.symm.trans c₂) (c₁.symm.trans c₂).source := by
        simpa [modelWithCornersSelf_coe] using h12.1.of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)
      refine (euclToVec3.contDiff.comp_contDiffOn
        (hcd.comp euclToVec3.symm.contDiff.contDiffOn ?_)).congr (su2Chart_symm_trans c₁ c₂)
      rw [su2Chart_symm_trans_source]
      exact Set.mapsTo_preimage _ _
    have hbwd : ContDiffOn ℝ ∞ ((su2Chart c₁).symm.trans (su2Chart c₂)).symm
        ((su2Chart c₁).symm.trans (su2Chart c₂)).target := by
      have hcd : ContDiffOn ℝ ∞ (c₂.symm.trans c₁) (c₂.symm.trans c₁).source := by
        simpa [modelWithCornersSelf_coe] using h12.2.of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)
      have htgt : ((su2Chart c₁).symm.trans (su2Chart c₂)).target =
          euclToVec3.symm ⁻¹' (c₂.symm.trans c₁).source := by
        ext x
        simp [su2Chart, toSphere, Set.mem_preimage]
      refine (euclToVec3.contDiff.comp_contDiffOn
        (hcd.comp euclToVec3.symm.contDiff.contDiffOn ?_)).congr (fun x _ => rfl)
      rw [htgt]
      exact Set.mapsTo_preimage _ _
    refine ⟨?_, ?_⟩
    · simpa [contDiffPregroupoid, modelWithCornersSelf_coe] using hfwd
    · simpa [contDiffPregroupoid, modelWithCornersSelf_coe] using hbwd

instance instIsManifold : IsManifold 𝓘(ℝ, Vec 3) ∞ SU2Quat := {}

private lemma contMDiff_toSphere :
    ContMDiff 𝓘(ℝ, Vec 3) (𝓡 3) ∞ SU2Quat.val := by
  have : IsManifold (𝓡 3) ω QSphere := EuclideanSpace.instIsManifoldSphere (E := ℍ)
  rw [contMDiff_iff]
  refine ⟨toSphere.continuous, fun x y => ?_⟩
  have h12 : (chartAt (EuclideanSpace ℝ (Fin 3)) x.val).symm.trans
      (chartAt (EuclideanSpace ℝ (Fin 3)) y) ∈ contDiffGroupoid ω (𝓡 3) :=
    HasGroupoid.compatible (G := contDiffGroupoid ω (𝓡 3))
      (chart_mem_atlas _ x.val) (chart_mem_atlas _ y)
  have hcd : ContDiffOn ℝ ∞
      ((chartAt (EuclideanSpace ℝ (Fin 3)) x.val).symm.trans
        (chartAt (EuclideanSpace ℝ (Fin 3)) y))
      ((chartAt (EuclideanSpace ℝ (Fin 3)) x.val).symm.trans
        (chartAt (EuclideanSpace ℝ (Fin 3)) y)).source := by
    simpa [modelWithCornersSelf_coe] using h12.1.of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)
  refine (hcd.comp euclToVec3.symm.contDiff.contDiffOn ?_).congr (fun z _ => rfl)
  intro z hz
  simp only [mfld_simps] at hz ⊢
  have h1 : z ∈ (su2Chart (chartAt (EuclideanSpace ℝ (Fin 3)) x.val)).target := hz.1
  have h2 : ((su2Chart (chartAt (EuclideanSpace ℝ (Fin 3)) x.val)).symm z).val ∈
      (chartAt (EuclideanSpace ℝ (Fin 3)) y).source := hz.2
  simp only [su2Chart, toSphere, OpenPartialHomeomorph.trans_target, Set.mem_inter_iff,
    Set.mem_preimage, Homeomorph.toOpenPartialHomeomorph_target,
    Homeomorph.toOpenPartialHomeomorph_symm_apply,
    OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply] at h1 h2
  exact ⟨h1.2.1, h2⟩

private lemma contMDiff_ofSphere :
    ContMDiff (𝓡 3) 𝓘(ℝ, Vec 3) ∞ SU2Quat.mk := by
  have : IsManifold (𝓡 3) ω QSphere := EuclideanSpace.instIsManifoldSphere (E := ℍ)
  rw [contMDiff_iff]
  refine ⟨toSphere.symm.continuous, fun x y => ?_⟩
  have h12 : (chartAt (EuclideanSpace ℝ (Fin 3)) x).symm.trans
      (chartAt (EuclideanSpace ℝ (Fin 3)) y.val) ∈ contDiffGroupoid ω (𝓡 3) :=
    HasGroupoid.compatible (G := contDiffGroupoid ω (𝓡 3))
      (chart_mem_atlas _ x) (chart_mem_atlas _ y.val)
  have hcd : ContDiffOn ℝ ∞
      ((chartAt (EuclideanSpace ℝ (Fin 3)) x).symm.trans
        (chartAt (EuclideanSpace ℝ (Fin 3)) y.val))
      ((chartAt (EuclideanSpace ℝ (Fin 3)) x).symm.trans
        (chartAt (EuclideanSpace ℝ (Fin 3)) y.val)).source := by
    simpa [modelWithCornersSelf_coe] using h12.1.of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)
  refine (euclToVec3.contDiff.comp_contDiffOn (hcd.mono ?_)).congr (fun z _ => rfl)
  intro z hz
  simp only [mfld_simps] at hz ⊢
  have h2 : SU2Quat.mk ((chartAt (EuclideanSpace ℝ (Fin 3)) x).symm z) ∈
      (su2Chart (chartAt (EuclideanSpace ℝ (Fin 3)) y.val)).source := hz.2
  simp only [su2Chart, toSphere, OpenPartialHomeomorph.trans_source, Set.mem_inter_iff,
    Set.mem_preimage, Homeomorph.toOpenPartialHomeomorph_source,
    Homeomorph.toOpenPartialHomeomorph_apply] at h2
  exact ⟨hz.1, h2.1.2⟩

private def conjCLM : ℍ →L[ℝ] ℍ :=
  LinearMap.mkContinuous
    { toFun := star
      map_add' := star_add
      map_smul' := fun r x => by simp }
    1 (fun x => by simp)

instance instLieGroup : LieGroup 𝓘(ℝ, Vec 3) ∞ SU2Quat where
  contMDiff_mul := by
    have : IsManifold (𝓡 3) ω QSphere := EuclideanSpace.instIsManifoldSphere (E := ℍ)
    have hmul_sphere : ContMDiff ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞
        (fun p : QSphere × QSphere =>
          (⟨p.1.1 * p.2.1, by
            have h1 : ‖p.1.1‖ = 1 := by simp
            have h2 : ‖p.2.1‖ = 1 := by simp
            simp [norm_mul, h1, h2]⟩ : QSphere)) := by
      apply ContMDiff.codRestrict_sphere
      have h₂ : ContMDiff (𝓘(ℝ, ℍ).prod 𝓘(ℝ, ℍ)) 𝓘(ℝ, ℍ) ∞ (fun z : ℍ × ℍ => z.1 * z.2) := by
        rw [contMDiff_iff]
        exact ⟨continuous_mul, fun _ _ => contDiff_mul.contDiffOn⟩
      exact h₂.comp (contMDiff_coe_sphere.prodMap contMDiff_coe_sphere)
    exact contMDiff_ofSphere.comp
      (hmul_sphere.comp (contMDiff_toSphere.prodMap contMDiff_toSphere))
  contMDiff_inv := by
    have : IsManifold (𝓡 3) ω QSphere := EuclideanSpace.instIsManifoldSphere (E := ℍ)
    have hinv_sphere : ContMDiff (𝓡 3) (𝓡 3) ∞
        (fun q : QSphere =>
          (⟨star q.1, by
            have hq : ‖q.1‖ = 1 := by simp
            simp [hq]⟩ : QSphere)) := by
      apply ContMDiff.codRestrict_sphere
      exact conjCLM.contDiff.contMDiff.comp contMDiff_coe_sphere
    exact contMDiff_ofSphere.comp (hinv_sphere.comp contMDiff_toSphere)

def imagCLM : Vec 3 →L[ℝ] ℍ :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun v => ⟨0, v 0 / 2, v 1 / 2, v 2 / 2⟩
      map_add' := fun u v => by ext <;> simp [add_div]
      map_smul' := fun r v => by ext <;> simp [mul_div_assoc] })

def unimagCLM : ℍ →L[ℝ] Vec 3 :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun q i => match i with
        | 0 => 2 * q.imI
        | 1 => 2 * q.imJ
        | 2 => 2 * q.imK
      map_add' := fun a b => by funext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r a => by funext i; fin_cases i <;> simp <;> ring })

@[simp] private lemma unimag_imag (v : Vec 3) : unimagCLM (imagCLM v) = v := by
  funext i; fin_cases i <;> simp [unimagCLM, imagCLM] <;> ring

private lemma imag_unimag {q : ℍ} (hq : q.re = 0) : imagCLM (unimagCLM q) = q := by
  ext <;> simp [imagCLM, unimagCLM, hq]

private lemma star_imag (v : Vec 3) : star (imagCLM v) = -imagCLM v := by
  ext <;> simp [imagCLM]

private lemma imag_commutator (u v : Vec 3) :
    imagCLM u * imagCLM v - imagCLM v * imagCLM u = imagCLM (su2Bracket u v) := by
  ext <;> simp [imagCLM, su2Bracket] <;> ring

private lemma re_conj_imag (a : SU2Quat) (v : Vec 3) :
    (a.val.1 * imagCLM v * star a.val.1).re = 0 := by
  have hmul : (a.val.1 * imagCLM v * star a.val.1).re =
      ((star a.val.1 * a.val.1) * imagCLM v).re := by
    simp; ring
  rw [hmul, star_mul_self a, one_mul]
  rfl

private lemma star_exp (q : ℍ) : star (NormedSpace.exp q) = NormedSpace.exp (star q) := by
  have hsum : HasSum (fun n : ℕ => q ^ n / (n.factorial : ℍ)) (NormedSpace.exp q) :=
    NormedSpace.expSeries_div_hasSum_exp q
  have hstar : HasSum (fun n : ℕ => star (q ^ n / (n.factorial : ℍ))) (star (NormedSpace.exp q)) :=
    hsum.map conjCLM.toLinearMap.toAddMonoidHom conjCLM.continuous
  have heq : (fun n : ℕ => star (q ^ n / (n.factorial : ℍ))) =
      (fun n : ℕ => (star q) ^ n / (n.factorial : ℍ)) := by
    funext n
    rw [div_eq_mul_inv, div_eq_mul_inv, star_mul, star_pow, star_inv₀, star_natCast]
    exact Commute.eq (Commute.inv_left₀ (Nat.cast_commute n.factorial _))
  rw [heq] at hstar
  exact hstar.unique (NormedSpace.expSeries_div_hasSum_exp (star q))

private lemma norm_exp_imag (v : Vec 3) : ‖NormedSpace.exp (imagCLM v)‖ = 1 := by
  have hmul : NormedSpace.exp (imagCLM v) * star (NormedSpace.exp (imagCLM v)) = 1 := by
    rw [star_exp, star_imag, ← NormedSpace.exp_add_of_commute (Commute.neg_right rfl),
      add_neg_cancel, NormedSpace.exp_zero]
  have hsq : ‖NormedSpace.exp (imagCLM v)‖ * ‖NormedSpace.exp (imagCLM v)‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.inner_self, Quaternion.inner_def, hmul]
    simp
  nlinarith [norm_nonneg (NormedSpace.exp (imagCLM v))]

def exp (v : Vec 3) : SU2Quat :=
  ⟨⟨NormedSpace.exp (imagCLM v), by simp [norm_exp_imag]⟩⟩

@[simp] lemma exp_val (v : Vec 3) : (exp v).val.1 = NormedSpace.exp (imagCLM v) := rfl

private lemma contDiff_qexp : ContDiff ℝ ∞ (NormedSpace.exp : ℍ → ℍ) :=
  contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt

lemma contMDiff_exp : ContMDiff 𝓘(ℝ, Vec 3) 𝓘(ℝ, Vec 3) ∞ exp := by
  have : IsManifold (𝓡 3) ω QSphere := EuclideanSpace.instIsManifoldSphere (E := ℍ)
  have hexp_sphere : ContMDiff 𝓘(ℝ, Vec 3) (𝓡 3) ∞ (fun v => (exp v).val) :=
    (contDiff_qexp.comp imagCLM.contDiff).contMDiff.codRestrict_sphere _
  exact contMDiff_ofSphere.comp hexp_sphere

lemma mfderiv_exp_bijective :
    Function.Bijective (mfderiv 𝓘(ℝ, Vec 3) 𝓘(ℝ, Vec 3) exp 0) := by
  have : IsManifold (𝓡 3) ω QSphere := EuclideanSpace.instIsManifoldSphere (E := ℍ)
  let F : Vec 3 → ℍ := fun v => NormedSpace.exp (imagCLM v)
  have hF_diff : DifferentiableAt ℝ F 0 :=
    (contDiff_qexp.comp imagCLM.contDiff).differentiable (by simp) 0
  have hF_deriv : ∀ v : Vec 3, fderiv ℝ F 0 v = imagCLM v := fun v => by
    have h1 : HasDerivAt (fun t : ℝ => F (t • v)) (fderiv ℝ F 0 v) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      have hF0 : HasFDerivAt F (fderiv ℝ F 0) ((0 : ℝ) • v) := by
        simpa [zero_smul] using hF_diff.hasFDerivAt
      exact hF0.comp_hasDerivAt 0 hlin
    have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • imagCLM v)) (imagCLM v) 0 := by
      simpa using hasDerivAt_exp_smul_const (imagCLM v) (0 : ℝ)
    have heq : (fun t : ℝ => F (t • v)) = (fun t : ℝ => NormedSpace.exp (t • imagCLM v)) := by
      funext t; simp [F, map_smul]
    rw [heq] at h1
    exact h1.unique h2
  have hcomp :
      mfderiv 𝓘(ℝ, Vec 3) 𝓘(ℝ, ℍ) F 0 =
        ((mfderiv (𝓡 3) 𝓘(ℝ, ℍ) (Subtype.val : QSphere → ℍ) (exp 0).val).comp
          (mfderiv 𝓘(ℝ, Vec 3) (𝓡 3) SU2Quat.val (exp 0))).comp
          (mfderiv 𝓘(ℝ, Vec 3) 𝓘(ℝ, Vec 3) exp 0) := by
    have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ) (Subtype.val : QSphere → ℍ) (exp 0).val :=
      ((contMDiff_coe_sphere (n := 3) (E := ℍ)).of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)).mdifferentiable
        (by simp) _
    have h2 : MDifferentiableAt 𝓘(ℝ, Vec 3) (𝓡 3) SU2Quat.val (exp 0) :=
      contMDiff_toSphere.mdifferentiable (by simp) _
    have h3 : MDifferentiableAt 𝓘(ℝ, Vec 3) 𝓘(ℝ, Vec 3) exp 0 :=
      contMDiff_exp.mdifferentiable (by simp) _
    have h12 : MDifferentiableAt 𝓘(ℝ, Vec 3) 𝓘(ℝ, ℍ)
        ((Subtype.val : QSphere → ℍ) ∘ SU2Quat.val) (exp 0) := h1.comp _ h2
    have heq : F = ((Subtype.val : QSphere → ℍ) ∘ SU2Quat.val) ∘ exp := rfl
    rw [heq, mfderiv_comp 0 h12 h3, mfderiv_comp (exp 0) h1 h2]
  have hinj_F : Function.Injective (mfderiv 𝓘(ℝ, Vec 3) 𝓘(ℝ, ℍ) F 0) := by
    intro u v huv
    rw [mfderiv_eq_fderiv] at huv
    have huv' : imagCLM (u : Vec 3) = imagCLM (v : Vec 3) := by
      rw [← hF_deriv u, ← hF_deriv v]
      exact huv
    have hEq := congrArg unimagCLM huv'
    exact (unimag_imag (u : Vec 3)).symm.trans (hEq.trans (unimag_imag (v : Vec 3)))
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, Vec 3) 𝓘(ℝ, Vec 3) exp 0) := by
    intro u v huv
    apply hinj_F
    have hu := congrArg (fun L => L u) hcomp
    have hv := congrArg (fun L => L v) hcomp
    exact hu.trans ((congrArg (fun w =>
      ((mfderiv (𝓡 3) 𝓘(ℝ, ℍ) (Subtype.val : QSphere → ℍ) (exp 0).val).comp
        (mfderiv 𝓘(ℝ, Vec 3) (𝓡 3) SU2Quat.val (exp 0))) w) huv).trans hv.symm)
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (mfderiv 𝓘(ℝ, Vec 3) 𝓘(ℝ, Vec 3) exp 0).toLinearMap)).mp hinj⟩

def ad (a : SU2Quat) : Vec 3 ≃ₗ[ℝ] Vec 3 where
  toFun v := unimagCLM (a.val.1 * imagCLM v * star a.val.1)
  invFun v := unimagCLM (star a.val.1 * imagCLM v * a.val.1)
  map_add' u v := by simp [mul_add, add_mul]
  map_smul' r v := by simp
  left_inv v := by
    dsimp only
    rw [imag_unimag (re_conj_imag a v), ← mul_assoc, ← mul_assoc,
      star_mul_self a, one_mul, mul_assoc, star_mul_self a, mul_one, unimag_imag]
  right_inv v := by
    dsimp only
    have hre : (star a.val.1 * imagCLM v * a.val.1).re = 0 := by
      simpa [inv_val] using re_conj_imag a⁻¹ v
    rw [imag_unimag hre, ← mul_assoc, ← mul_assoc,
      mul_star_self a, one_mul, mul_assoc, mul_star_self a, mul_one, unimag_imag]

lemma ad_conjugation (a : SU2Quat) (v : Vec 3) : exp (ad a v) = a * exp v * a⁻¹ := by
  apply SU2Quat.ext
  simp only [exp_val, mul_val, inv_val]
  have harg : imagCLM (ad a v) = a.val.1 * imagCLM v * star a.val.1 :=
    imag_unimag (re_conj_imag a v)
  rw [harg]
  let u : ℍˣ :=
    { val := a.val.1
      inv := star a.val.1
      val_inv := mul_star_self a
      inv_val := star_mul_self a }
  simpa [u] using NormedSpace.exp_units_conj u (imagCLM v)

lemma ad_metric (a : SU2Quat) (v w : Vec 3) : euclInner (ad a v) (ad a w) = euclInner v w := by
  have hinner : ∀ x y : Vec 3, euclInner x y = 4 * (imagCLM x * star (imagCLM y)).re := by
    intro x y
    simp [euclInner, Fin.sum_univ_three, imagCLM]
    ring
  rw [hinner (ad a v) (ad a w), hinner v w]
  change 4 * (imagCLM (unimagCLM (a.val.1 * imagCLM v * star a.val.1)) *
      star (imagCLM (unimagCLM (a.val.1 * imagCLM w * star a.val.1)))).re = _
  rw [imag_unimag (re_conj_imag a v), imag_unimag (re_conj_imag a w)]
  have hstar : star (a.val.1 * imagCLM w * star a.val.1) = a.val.1 * star (imagCLM w) * star a.val.1 := by
    simp [mul_assoc]
  rw [hstar]
  have hprod :
      (a.val.1 * imagCLM v * star a.val.1) * (a.val.1 * star (imagCLM w) * star a.val.1) =
        a.val.1 * (imagCLM v * star (imagCLM w)) * star a.val.1 := by
    calc (a.val.1 * imagCLM v * star a.val.1) * (a.val.1 * star (imagCLM w) * star a.val.1)
        = a.val.1 * imagCLM v * (star a.val.1 * a.val.1) * star (imagCLM w) * star a.val.1 := by
            simp [mul_assoc]
      _ = a.val.1 * (imagCLM v * star (imagCLM w)) * star a.val.1 := by
            rw [star_mul_self a, mul_one]; simp [mul_assoc]
  rw [hprod]
  have hre : ∀ p : ℍ, (a.val.1 * p * star a.val.1).re = ((star a.val.1 * a.val.1) * p).re := fun p => by
    simp; ring
  rw [hre, star_mul_self a, one_mul]

lemma ad_tangent (v w : Vec 3) :
    HasDerivAt (fun t : ℝ => ad (exp (t • v)) w) (su2Bracket v w) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • imagCLM v)) (imagCLM v) 0 := by
    simpa using hasDerivAt_exp_smul_const (imagCLM v) (0 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (-imagCLM v))) (-imagCLM v) 0 := by
    simpa using hasDerivAt_exp_smul_const (-imagCLM v) (0 : ℝ)
  have hmul : HasDerivAt
      (fun t : ℝ =>
        (NormedSpace.exp (t • imagCLM v) * imagCLM w) * NormedSpace.exp (t • (-imagCLM v)))
      ((imagCLM v * imagCLM w) * 1 + (1 * imagCLM w) * (-imagCLM v)) 0 := by
    have h1w := h1.mul_const (imagCLM w)
    have hprod := h1w.mul h2
    have hval1 : NormedSpace.exp ((0 : ℝ) • imagCLM v) * imagCLM w = 1 * imagCLM w := by
      simp [NormedSpace.exp_zero]
    have hval2 : NormedSpace.exp ((0 : ℝ) • (-imagCLM v)) = 1 := by
      simp [NormedSpace.exp_zero]
    rw [hval1, hval2] at hprod
    exact hprod
  have hsimp : (imagCLM v * imagCLM w) * 1 + (1 * imagCLM w) * (-imagCLM v) =
      imagCLM (su2Bracket v w) := by
    rw [mul_one, one_mul, mul_neg, ← sub_eq_add_neg, imag_commutator]
  rw [hsimp] at hmul
  have happ : HasDerivAt
      (fun t : ℝ =>
        unimagCLM ((NormedSpace.exp (t • imagCLM v) * imagCLM w) *
          NormedSpace.exp (t • (-imagCLM v))))
      (su2Bracket v w) 0 := by
    have hcomp := unimagCLM.hasFDerivAt.comp_hasDerivAt 0 hmul
    rw [unimag_imag] at hcomp
    exact hcomp
  refine happ.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change unimagCLM (NormedSpace.exp (imagCLM (t • v)) * imagCLM w *
      star (NormedSpace.exp (imagCLM (t • v)))) = _
  rw [map_smul, star_exp, show star (t • imagCLM v) = t • star (imagCLM v) from conjCLM.map_smul t _,
    star_imag]

end SU2Quat

theorem su2_simple (I : Submodule ℝ (Vec 3))
    (hI : ∀ v w, w ∈ I → su2.bracket v w ∈ I) : I = ⊥ ∨ I = ⊤ := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    rw [eq_top_iff]
    have hne : ∃ w ∈ I, w ≠ 0 := by
      by_contra! hall
      exact hbot (le_antisymm (fun w hw => by simp [hall w hw]) bot_le)
    obtain ⟨w, hwI, hw0⟩ := hne
    have hdouble (i : Fin 3) :
        su2.bracket (eVec i) (su2.bracket (eVec i) w) + w = w i • eVec i := by
      funext j
      fin_cases i <;> fin_cases j <;> simp [su2, su2Bracket, eVec]
    have hcoord (i : Fin 3) : w i • eVec i ∈ I := by
      rw [← hdouble i]
      exact I.add_mem (hI _ _ (hI _ _ hwI)) hwI
    have hex : ∃ i : Fin 3, w i ≠ 0 := by
      by_contra! hz
      exact hw0 (funext hz)
    obtain ⟨i₀, hi₀⟩ := hex
    have he_i₀ : eVec i₀ ∈ I := by
      have := I.smul_mem (w i₀)⁻¹ (hcoord i₀)
      rwa [smul_smul, inv_mul_cancel₀ hi₀, one_smul] at this
    have he_all : ∀ k : Fin 3, eVec k ∈ I := by
      have h01 : su2.bracket (eVec 0) (eVec 1) = eVec 2 := by
        funext j; fin_cases j <;> simp [su2, su2Bracket, eVec]
      have h12 : su2.bracket (eVec 1) (eVec 2) = eVec 0 := by
        funext j; fin_cases j <;> simp [su2, su2Bracket, eVec]
      have h20 : su2.bracket (eVec 2) (eVec 0) = eVec 1 := by
        funext j; fin_cases j <;> simp [su2, su2Bracket, eVec]
      have h10 : -(su2.bracket (eVec 1) (eVec 0)) = eVec 2 := by
        funext j; fin_cases j <;> simp [su2, su2Bracket, eVec]
      have h21 : -(su2.bracket (eVec 2) (eVec 1)) = eVec 0 := by
        funext j; fin_cases j <;> simp [su2, su2Bracket, eVec]
      have h02 : -(su2.bracket (eVec 0) (eVec 2)) = eVec 1 := by
        funext j; fin_cases j <;> simp [su2, su2Bracket, eVec]
      fin_cases i₀
      · intro k; fin_cases k
        · exact he_i₀
        · change eVec 1 ∈ I; rw [← h20]; exact hI _ _ he_i₀
        · change eVec 2 ∈ I; rw [← h10]; exact I.neg_mem (hI _ _ he_i₀)
      · intro k; fin_cases k
        · change eVec 0 ∈ I; rw [← h21]; exact I.neg_mem (hI _ _ he_i₀)
        · exact he_i₀
        · change eVec 2 ∈ I; rw [← h01]; exact hI _ _ he_i₀
      · intro k; fin_cases k
        · change eVec 0 ∈ I; rw [← h12]; exact hI _ _ he_i₀
        · change eVec 1 ∈ I; rw [← h02]; exact I.neg_mem (hI _ _ he_i₀)
        · exact he_i₀
    intro x _
    have hx : x = ∑ k : Fin 3, x k • eVec k := by
      funext j; simp [Finset.sum_apply, eVec, Pi.single_apply]
    rw [hx]
    exact I.sum_mem fun k _ => I.smul_mem (x k) (he_all k)

def su2Gauge : Gauge where
  d := 3
  alg := su2
  nonabelian := ⟨eVec 0, eVec 1, by
    intro h
    have h2 := congrFun h 2
    simp [su2, su2Bracket, eVec] at h2⟩
  simple := su2_simple
  ca := 2
  positive := by norm_num
  casimir := su2_hasAdjointCasimir
  G := SU2Quat
  Exp := SU2Quat.exp
  smooth := SU2Quat.contMDiff_exp
  regular := SU2Quat.mfderiv_exp_bijective
  at_zero := SU2Quat.ext (by simp [SU2Quat.exp])
  flow v s t := by
    apply SU2Quat.ext
    simp only [SU2Quat.exp_val, SU2Quat.mul_val, add_smul, map_add, map_smul]
    exact NormedSpace.exp_add_of_commute
      ((Commute.refl (SU2Quat.imagCLM v)).smul_left s |>.smul_right t)
  Ad := SU2Quat.ad
  action a b v := by
    change SU2Quat.unimagCLM ((a.val.1 * b.val.1) * SU2Quat.imagCLM v * star (a.val.1 * b.val.1)) =
      SU2Quat.unimagCLM (a.val.1 * SU2Quat.imagCLM (SU2Quat.unimagCLM (b.val.1 * SU2Quat.imagCLM v * star b.val.1)) * star a.val.1)
    rw [SU2Quat.imag_unimag (SU2Quat.re_conj_imag b v)]
    simp [mul_assoc]
  conjugation := SU2Quat.ad_conjugation
  metric := SU2Quat.ad_metric
  tangent := SU2Quat.ad_tangent

theorem nonempty_gauge : Nonempty Gauge := ⟨su2Gauge⟩

end SU2Gauge

section StandardCutoff

def bumpTime : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := one_lt_two

def bumpSpace : ContDiffBump (0 : Vec 3) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := one_lt_two

def cutoffTimeSchwartz : SchwartzMap ℝ ℝ :=
  (bumpTime.hasCompactSupport_normed (μ := volume)).toSchwartzMap bumpTime.contDiff_normed

def cutoffSpaceSchwartz : SchwartzMap (Vec 3) ℝ :=
  bumpSpace.hasCompactSupport.toSchwartzMap bumpSpace.contDiff

def cutoffProdFn (R : ℝ) (x : X) : ℂ :=
  (cutoffTimeSchwartz (x 0) : ℂ) * (cutoffSpaceSchwartz (fun i : Fin 3 => x i.succ / R) : ℂ)

lemma cutoffProdFn_contDiff (R : ℝ) : ContDiff ℝ ∞ (cutoffProdFn R) := by
  unfold cutoffProdFn
  have ht : ContDiff ℝ ∞ (fun x : X => cutoffTimeSchwartz (x 0)) :=
    cutoffTimeSchwartz.smooth'.comp
      (ContinuousLinearMap.proj (R := ℝ) (ι := Index) (φ := fun _ => ℝ) (0 : Index)).contDiff
  have hsp_arg : ContDiff ℝ ∞ (fun x : X => (fun i : Fin 3 => x i.succ / R)) := by
    rw [contDiff_pi]
    intro i
    exact ((ContinuousLinearMap.proj (R := ℝ) (ι := Index) (φ := fun _ => ℝ) i.succ).contDiff).div_const R
  have hs : ContDiff ℝ ∞ (fun x : X => cutoffSpaceSchwartz (fun i : Fin 3 => x i.succ / R)) :=
    cutoffSpaceSchwartz.smooth'.comp hsp_arg
  exact (Complex.ofRealCLM.contDiff.comp ht).mul (Complex.ofRealCLM.contDiff.comp hs)

lemma cutoffProdFn_hasCompactSupport {R : ℝ} (hR : 1 ≤ R) :
    HasCompactSupport (cutoffProdFn R) := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : X) (2 * R)) ?_
  intro x hx
  simp only [Function.mem_support, cutoffProdFn, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero,
    not_or] at hx
  have h0 : x 0 ∈ Function.support (bumpTime.normed volume) := hx.1
  rw [bumpTime.support_normed_eq] at h0
  have h0' : ‖x 0‖ ≤ 2 * R := by
    have hlt : ‖x 0‖ < 2 := by
      have : ‖x 0‖ < bumpTime.rOut := by simpa [Metric.mem_ball, dist_zero_right] using h0
      exact this
    nlinarith
  have hs : (fun i : Fin 3 => x i.succ / R) ∈ Function.support bumpSpace := hx.2
  rw [bumpSpace.support_eq] at hs
  have hs' : ‖(fun i : Fin 3 => x i.succ / R)‖ < 2 := by
    have : ‖(fun i : Fin 3 => x i.succ / R)‖ < bumpSpace.rOut := by
      simpa [Metric.mem_ball, dist_zero_right] using hs
    exact this
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  refine Fin.cases ?_ ?_ i
  · exact h0'
  · intro j
    have hj : ‖x j.succ / R‖ ≤ 2 := (norm_le_pi_norm _ j).trans hs'.le
    rw [norm_div, Real.norm_of_nonneg hRpos.le, div_le_iff₀ hRpos] at hj
    exact hj

def standardCutoff : Cutoff where
  time := cutoffTimeSchwartz
  space := cutoffSpaceSchwartz
  compact_time := bumpTime.hasCompactSupport_normed (μ := volume)
  compact_space := bumpSpace.hasCompactSupport
  normalized := bumpTime.integral_normed (μ := volume)
  plateau z hz := bumpSpace.one_of_mem_closedBall (by
    change z ∈ Metric.closedBall (0 : Vec 3) 1
    simpa [Metric.mem_closedBall, dist_zero_right] using hz)
  test R :=
    if hR : 1 ≤ R then
      (cutoffProdFn_hasCompactSupport hR).toSchwartzMap (cutoffProdFn_contDiff R)
    else 0
  shape R hR x := by
    simp [hR, cutoffProdFn]

theorem nonempty_cutoff : Nonempty Cutoff := ⟨standardCutoff⟩

end StandardCutoff

section LeadingTrace

private def bumpOrigin : ContDiffBump (0 : X) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def bumpShifted : ContDiffBump ((2 : ℝ) • eVec (1 : Index)) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def testOrigin : Test :=
  (bumpOrigin.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bumpOrigin.contDiff)

private def testShifted : Test :=
  (bumpShifted.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bumpShifted.contDiff)

private lemma mink_bounds_of_supports {x y : X}
    (hx : x ∈ Metric.closedBall (0 : X) (1 / 4))
    (hy : y ∈ Metric.closedBall ((2 : ℝ) • eVec (1 : Index)) (1 / 4)) :
    -7 ≤ mink (x - y) (x - y) ∧ mink (x - y) (x - y) ≤ -2 := by
  have hx' : ∀ i : Index, |x i| ≤ 1 / 4 := fun i => by
    have := (norm_le_pi_norm x i).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
    simpa [Real.norm_eq_abs] using this
  have hy' : ∀ i : Index, |y i - ((2 : ℝ) • eVec (1 : Index)) i| ≤ 1 / 4 := fun i => by
    have := (norm_le_pi_norm (y - (2 : ℝ) • eVec (1 : Index)) i).trans
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy)
    simpa [Real.norm_eq_abs, Pi.sub_apply] using this
  have h0 := abs_le.mp (hx' 0)
  have h1 := abs_le.mp (hx' 1)
  have h2 := abs_le.mp (hx' 2)
  have h3 := abs_le.mp (hx' 3)
  have k0 : -(1 / 4 : ℝ) ≤ y 0 ∧ y 0 ≤ 1 / 4 := by
    simpa [eVec, Pi.smul_apply] using abs_le.mp (hy' 0)
  have k1 : -(1 / 4 : ℝ) ≤ y 1 - 2 ∧ y 1 - 2 ≤ 1 / 4 := by
    simpa [eVec, Pi.smul_apply] using abs_le.mp (hy' 1)
  have k2 : -(1 / 4 : ℝ) ≤ y 2 ∧ y 2 ≤ 1 / 4 := by
    simpa [eVec, Pi.smul_apply] using abs_le.mp (hy' 2)
  have k3 : -(1 / 4 : ℝ) ≤ y 3 ∧ y 3 ≤ 1 / 4 := by
    simpa [eVec, Pi.smul_apply] using abs_le.mp (hy' 3)
  have hmink : mink (x - y) (x - y) =
      (x 0 - y 0) ^ 2 - (x 1 - y 1) ^ 2 - (x 2 - y 2) ^ 2 - (x 3 - y 3) ^ 2 := by
    simp [mink, Fin.sum_univ_four, sign]
    ring
  rw [hmink]
  constructor <;> nlinarith

lemma Gauge.d_pos (g : Gauge) : 0 < g.d := by
  by_contra hd
  have hd0 : g.d = 0 := by omega
  obtain ⟨v, w, hne⟩ := g.nonabelian
  apply hne
  funext i
  exact Fin.elim0 (hd0 ▸ i)

theorem exists_spacelike_leading_ne_zero (g : Gauge) :
    ∃ f h : Test, HasCompactSupport f ∧ HasCompactSupport h ∧ Spacelike f h ∧
      Stress.leading g f h ≠ 0 := by
  refine ⟨testOrigin, testShifted,
    bumpOrigin.hasCompactSupport.comp_left Complex.ofReal_zero,
    bumpShifted.hasCompactSupport.comp_left Complex.ofReal_zero, ?_, ?_⟩
  · intro x hx y hy
    have hx' : x ∈ Metric.closedBall (0 : X) (1 / 4) := by
      have : tsupport (testOrigin : X → ℂ) ⊆ tsupport bumpOrigin :=
        tsupport_comp_subset Complex.ofReal_zero bumpOrigin
      rw [bumpOrigin.tsupport_eq] at this
      exact this hx
    have hy' : y ∈ Metric.closedBall ((2 : ℝ) • eVec (1 : Index)) (1 / 4) := by
      have : tsupport (testShifted : X → ℂ) ⊆ tsupport bumpShifted :=
        tsupport_comp_subset Complex.ofReal_zero bumpShifted
      rw [bumpShifted.tsupport_eq] at this
      exact this hy
    exact (mink_bounds_of_supports hx' hy').2.trans_lt (by norm_num)
  · let K : X → X → ℝ := fun x y =>
      bumpOrigin x * bumpShifted y / (mink (x - y) (x - y)) ^ 4
    have hK_real : ∀ x y : X,
        testOrigin x * testShifted y / (mink (x - y) (x - y) : ℂ) ^ 4 = (K x y : ℂ) := fun x y => by
      change ((bumpOrigin x : ℂ) * (bumpShifted y : ℂ)) / (mink (x - y) (x - y) : ℂ) ^ 4 = _
      simp [K]
    have hK_cont : Continuous (fun p : X × X => K p.1 p.2) := by
      rw [continuous_iff_continuousAt]
      rintro ⟨x, y⟩
      by_cases hxy :
          x ∈ Metric.closedBall (0 : X) (1 / 4) ∧
          y ∈ Metric.closedBall ((2 : ℝ) • eVec (1 : Index)) (1 / 4)
      · have hneg : mink (x - y) (x - y) < 0 :=
          (mink_bounds_of_supports hxy.1 hxy.2).2.trans_lt (by norm_num)
        have hden : (mink (x - y) (x - y)) ^ 4 ≠ 0 := pow_ne_zero 4 hneg.ne
        have hmink_cont : Continuous (fun p : X × X => (mink (p.1 - p.2) (p.1 - p.2)) ^ 4) := by
          unfold mink; fun_prop
        have hnum_cont : Continuous (fun p : X × X => bumpOrigin p.1 * bumpShifted p.2) :=
          (bumpOrigin.continuous.comp continuous_fst).mul (bumpShifted.continuous.comp continuous_snd)
        exact hnum_cont.continuousAt.div hmink_cont.continuousAt hden
      · have hev : (fun p : X × X => K p.1 p.2) =ᶠ[𝓝 (x, y)] fun _ => 0 := by
          rw [not_and_or] at hxy
          rcases hxy with hx | hy
          · have hopen : IsOpen ((Metric.closedBall (0 : X) (1 / 4))ᶜ) :=
              isClosed_closedBall.isOpen_compl
            filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hopen.mem_nhds hx)] with p hp
            have h0 : bumpOrigin p.1 = 0 := by
              by_contra hne
              have : p.1 ∈ tsupport bumpOrigin := subset_tsupport _ hne
              rw [bumpOrigin.tsupport_eq] at this
              exact hp this
            simp [K, h0]
          · have hopen : IsOpen ((Metric.closedBall ((2 : ℝ) • eVec (1 : Index)) (1 / 4))ᶜ) :=
              isClosed_closedBall.isOpen_compl
            filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hopen.mem_nhds hy)] with p hp
            have h0 : bumpShifted p.2 = 0 := by
              by_contra hne
              have : p.2 ∈ tsupport bumpShifted := subset_tsupport _ hne
              rw [bumpShifted.tsupport_eq] at this
              exact hp this
            simp [K, h0]
        exact continuousAt_const.congr hev.symm
    have hK_lower : ∀ x y : X,
        (1 / 7 ^ 4 : ℝ) * (bumpOrigin x * bumpShifted y) ≤ K x y := fun x y => by
      by_cases hxy :
          x ∈ Metric.closedBall (0 : X) (1 / 4) ∧
          y ∈ Metric.closedBall ((2 : ℝ) • eVec (1 : Index)) (1 / 4)
      · obtain ⟨hlo, hhi⟩ := mink_bounds_of_supports hxy.1 hxy.2
        have hpos : 0 < (mink (x - y) (x - y)) ^ 4 := by
          have : 4 ≤ (mink (x - y) (x - y)) ^ 2 := by nlinarith
          nlinarith
        have hle : (mink (x - y) (x - y)) ^ 4 ≤ 7 ^ 4 := by
          have : (mink (x - y) (x - y)) ^ 2 ≤ 49 := by nlinarith
          have : 0 ≤ (mink (x - y) (x - y)) ^ 2 := sq_nonneg _
          nlinarith
        have hnn : 0 ≤ bumpOrigin x * bumpShifted y :=
          mul_nonneg bumpOrigin.nonneg bumpShifted.nonneg
        dsimp only [K]
        rw [one_div, mul_comm (7 ^ 4 : ℝ)⁻¹, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by norm_num) hpos).mpr hle) hnn
      · rw [not_and_or] at hxy
        have h0 : bumpOrigin x * bumpShifted y = 0 := by
          rcases hxy with hx | hy
          · have : bumpOrigin x = 0 := by
              by_contra hne
              exact hx (bumpOrigin.tsupport_eq ▸ subset_tsupport _ hne)
            simp [this]
          · have : bumpShifted y = 0 := by
              by_contra hne
              exact hy (bumpShifted.tsupport_eq ▸ subset_tsupport _ hne)
            simp [this]
        simp [K, h0]
    have hinner_int (x : X) : Integrable (fun y => K x y) := by
      have hc : Continuous (fun y => K x y) := hK_cont.comp (continuous_const.prodMk continuous_id)
      have hsupp : HasCompactSupport (fun y => K x y) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall ((2 : ℝ) • eVec (1 : Index)) (1 / 4)) ?_
        intro y hy
        simp only [Function.mem_support, K, ne_eq, div_eq_zero_iff, mul_eq_zero, not_or] at hy
        exact bumpShifted.tsupport_eq ▸ subset_tsupport _ hy.1.2
      exact hc.integrable_of_hasCompactSupport hsupp
    have houter_int : Integrable (fun x => ∫ y, K x y) := by
      have hsupp_prod : HasCompactSupport (fun p : X × X => K p.1 p.2) := by
        refine HasCompactSupport.of_support_subset_isCompact
          ((isCompact_closedBall (0 : X) (1 / 4)).prod
            (isCompact_closedBall ((2 : ℝ) • eVec (1 : Index)) (1 / 4))) ?_
        rintro ⟨x, y⟩ hxy
        simp only [Function.mem_support, K, ne_eq, div_eq_zero_iff, mul_eq_zero, not_or] at hxy
        exact ⟨bumpOrigin.tsupport_eq ▸ subset_tsupport _ hxy.1.1,
          bumpShifted.tsupport_eq ▸ subset_tsupport _ hxy.1.2⟩
      exact (hK_cont.integrable_of_hasCompactSupport hsupp_prod).integral_prod_left
    have hpos_int : 0 < ∫ x, ∫ y, K x y := by
      have h1 : 0 < ∫ x, bumpOrigin x := bumpOrigin.integral_pos
      have h2 : 0 < ∫ y, bumpShifted y := bumpShifted.integral_pos
      have hlow : (1 / 7 ^ 4 : ℝ) * ((∫ x, bumpOrigin x) * (∫ y, bumpShifted y)) ≤
          ∫ x, ∫ y, K x y := by
        have hstep1 : ∀ x, (1 / 7 ^ 4 : ℝ) * (bumpOrigin x * ∫ y, bumpShifted y) ≤ ∫ y, K x y := by
          intro x
          rw [← integral_const_mul, ← integral_const_mul]
          refine integral_mono ((bumpShifted.integrable.const_mul _).const_mul _)
            (hinner_int x) fun y => ?_
          simpa [mul_assoc] using hK_lower x y
        calc (1 / 7 ^ 4 : ℝ) * ((∫ x, bumpOrigin x) * (∫ y, bumpShifted y))
            = ∫ x, (1 / 7 ^ 4 : ℝ) * (bumpOrigin x * ∫ y, bumpShifted y) := by
                rw [integral_const_mul, integral_mul_const]
          _ ≤ ∫ x, ∫ y, K x y :=
                integral_mono ((bumpOrigin.integrable.mul_const _).const_mul _) houter_int hstep1
      exact lt_of_lt_of_le (by positivity) hlow
    unfold Stress.leading
    simp_rw [hK_real]
    have hco : (∫ x, ∫ y, (K x y : ℂ)) = ((∫ x, ∫ y, K x y : ℝ) : ℂ) := by
      change (∫ x, ∫ y, Complex.ofRealCLM (K x y)) = Complex.ofRealCLM (∫ x, ∫ y, K x y)
      simp_rw [Complex.ofRealCLM.integral_comp_comm (hinner_int _)]
      exact Complex.ofRealCLM.integral_comp_comm houter_int
    rw [hco]
    have hd : (g.d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr g.d_pos.ne'
    have hcoeff : (3 * (g.d : ℂ) / (Real.pi : ℂ) ^ 4) ≠ 0 := by
      exact div_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hd))
        (pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    exact mul_ne_zero hcoeff (Complex.ofReal_ne_zero.mpr hpos_int.ne')

theorem Stress.traceLaw_of_asymptotic {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {g : Gauge} {S : Sector H} {F : Fields g S} (T : Stress F)
    (hasym : ∀ f h : Test, HasCompactSupport f → HasCompactSupport h → Spacelike f h →
      Tendsto (fun r : ℝ => (r : ℂ) ^ 8 * (Real.log r⁻¹ : ℂ) ^ 2 *
        T.connected (shrink 0 r f) (shrink 0 r h)) (𝓝[>] 0) (𝓝 (Stress.leading g f h))) :
    T.TraceLaw :=
  ⟨exists_spacelike_leading_ne_zero g, hasym⟩

theorem Stress.nonzero_trace_of_asymptotic {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {g : Gauge} {S : Sector H} {F : Fields g S} (T : Stress F)
    (hasym : ∀ f h : Test, HasCompactSupport f → HasCompactSupport h → Spacelike f h →
      Tendsto (fun r : ℝ => (r : ℂ) ^ 8 * (Real.log r⁻¹ : ℂ) ^ 2 *
        T.connected (shrink 0 r f) (shrink 0 r h)) (𝓝[>] 0) (𝓝 (Stress.leading g f h))) :
    ∃ f h, T.connected f h ≠ 0 :=
  T.nonzero_trace (T.traceLaw_of_asymptotic hasym)

end LeadingTrace

section SpatialErgodicity

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem Sector.law_parallelogram (S : Sector H) (y z : H) :
    S.law (y + z) + S.law (y - z) = (2 : ENNReal) • S.law y + (2 : ENNReal) • S.law z := by
  have := S.finite (y + z)
  have := S.finite (y - z)
  have := S.finite y
  have := S.finite z
  have : IsFiniteMeasure (S.law (y + z) + S.law (y - z)) := inferInstance
  have : IsFiniteMeasure ((2 : ENNReal) • S.law y) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top (measure_lt_top _ _)⟩
  have : IsFiniteMeasure ((2 : ENNReal) • S.law z) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top (measure_lt_top _ _)⟩
  apply Measure.ext_of_charFunDual
  funext L
  have hi (μ : Measure X) [IsFiniteMeasure μ] :
      Integrable (fun p => Complex.exp ((L p : ℂ) * Complex.I)) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (show Continuous (fun p => Complex.exp ((L p : ℂ) * Complex.I)) by fun_prop).aestronglyMeasurable ?_
    exact Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le
  rw [charFunDual_apply, charFunDual_apply,
    integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _),
    integral_smul_measure, integral_smul_measure]
  simp only [← charFunDual_apply, S.characteristic, ENNReal.toReal_ofNat]
  rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
    inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [Complex.real_smul, Complex.ofReal_ofNat]
  ring

theorem Sector.law_le_two_add (S : Sector H) (x y : H) (E : Set X) :
    S.law x E ≤ 2 * S.law y E + 2 * ENNReal.ofReal (‖x - y‖ ^ 2) := by
  have := S.finite (x - y)
  have hpara := congrArg (fun μ : Measure X => μ E) (S.law_parallelogram y (x - y))
  have hadd : y + (x - y) = x := by abel
  rw [hadd] at hpara
  have hle : S.law x E ≤ 2 * S.law y E + 2 * S.law (x - y) E := by
    calc S.law x E ≤ S.law x E + S.law (y - (x - y)) E := le_self_add
      _ = (S.law x + S.law (y - (x - y))) E := rfl
      _ = ((2 : ENNReal) • S.law y + (2 : ENNReal) • S.law (x - y)) E := hpara
      _ = 2 * S.law y E + 2 * S.law (x - y) E := by simp
  have hmass : S.law (x - y) E ≤ ENNReal.ofReal (‖x - y‖ ^ 2) := by
    calc S.law (x - y) E ≤ S.law (x - y) univ := measure_mono (subset_univ E)
      _ = ENNReal.ofReal ((S.law (x - y)).real univ) := by
            rw [MeasureTheory.measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ = ENNReal.ofReal (‖x - y‖ ^ 2) := by rw [S.mass]
  exact hle.trans (by gcongr)

theorem Fields.law_lorentz {g : Gauge} {S : Sector H} (F : Fields g S) (Λ : Lorentz) (x : H) :
    S.law (F.V Λ x) = (S.law x).map Λ.L := by
  have := S.finite x
  have : IsFiniteMeasure ((S.law x).map Λ.L) := Measure.isFiniteMeasure_map (S.law x) Λ.L
  symm
  refine S.unique_law (F.V Λ x) ((S.law x).map Λ.L) fun a => ?_
  have hsemi : S.U a (F.V Λ x) = F.V Λ (S.U (Λ.L.symm a) x) := by
    simpa using (F.semidirect Λ (Λ.L.symm a) x).symm
  rw [hsemi, (F.V Λ).inner_map_map, S.fourier]
  have hcont : Continuous (fun q : X => Complex.exp (Complex.I * (mink q a : ℂ))) := by
    unfold mink; fun_prop
  rw [integral_map Λ.L.continuous.measurable.aemeasurable hcont.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  have hmink : mink (Λ.L p) a = mink p (Λ.L.symm a) := by
    simpa using Λ.metric p (Λ.L.symm a)
  rw [hmink]

def boostFun (k : Index) (u : ℝ) (p : X) : X := fun i =>
  if i = 0 then Real.cosh u * p 0 + Real.sinh u * p k
  else if i = k then Real.sinh u * p 0 + Real.cosh u * p k
  else p i

lemma boostFun_comp (k : Index) (hk : k ≠ 0) (u v : ℝ) (p : X) :
    boostFun k u (boostFun k v p) = boostFun k (u + v) p := by
  funext i
  simp only [boostFun]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte, hk]
    rw [Real.cosh_add, Real.sinh_add]
    ring
  · by_cases hik : i = k
    · subst hik
      simp only [hi0, ↓reduceIte]
      rw [Real.cosh_add, Real.sinh_add]
      ring
    · simp [hi0, hik]

lemma boostFun_zero (k : Index) (p : X) : boostFun k 0 p = p := by
  funext i
  by_cases hi0 : i = 0
  · subst hi0; simp [boostFun]
  · by_cases hik : i = k
    · subst hik; simp [boostFun, hi0]
    · simp [boostFun, hi0, hik]

def boostCLE (k : Index) (hk : k ≠ 0) (u : ℝ) : X ≃L[ℝ] X where
  toFun := boostFun k u
  invFun := boostFun k (-u)
  left_inv p := by rw [boostFun_comp k hk (-u) u p, neg_add_cancel, boostFun_zero]
  right_inv p := by rw [boostFun_comp k hk u (-u) p, add_neg_cancel, boostFun_zero]
  map_add' p q := by
    funext i; simp only [boostFun, Pi.add_apply]; split_ifs <;> ring
  map_smul' r p := by
    funext i; simp only [boostFun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    simp only [boostFun]
    split_ifs <;> fun_prop
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    simp only [boostFun]
    split_ifs <;> fun_prop

def boost (k : Index) (hk : k ≠ 0) (u : ℝ) : Lorentz where
  L := boostCLE k hk u
  metric x y := by
    have hcs : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
    fin_cases k
    · exact absurd rfl hk
    · simp [mink, Fin.sum_univ_four, sign, boostCLE, boostFun]
      linear_combination (x 0 * y 0 - x 1 * y 1) * hcs
    · simp [mink, Fin.sum_univ_four, sign, boostCLE, boostFun]
      linear_combination (x 0 * y 0 - x 2 * y 2) * hcs
    · simp [mink, Fin.sum_univ_four, sign, boostCLE, boostFun]
      linear_combination (x 0 * y 0 - x 3 * y 3) * hcs
  orientation := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ Index)]
    have hcs : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
    fin_cases k
    · exact absurd rfl hk
    · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp [Matrix.det_fin_three, boostCLE, boostFun, Fin.succAbove, Fin.lt_def]
      linear_combination hcs
    · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp [Matrix.det_fin_three, boostCLE, boostFun, Fin.succAbove, Fin.lt_def]
      linear_combination hcs
    · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp [Matrix.det_fin_three, boostCLE, boostFun, Fin.succAbove, Fin.lt_def]
      linear_combination hcs
  orthochronous p hp := by
    have hmetric : mink (boostCLE k hk u p) (boostCLE k hk u p) = mink p p := by
      have hcs : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
      fin_cases k
      · exact absurd rfl hk
      · simp [mink, Fin.sum_univ_four, sign, boostCLE, boostFun]
        linear_combination (p 0 ^ 2 - p 1 ^ 2) * hcs
      · simp [mink, Fin.sum_univ_four, sign, boostCLE, boostFun]
        linear_combination (p 0 ^ 2 - p 2 ^ 2) * hcs
      · simp [mink, Fin.sum_univ_four, sign, boostCLE, boostFun]
        linear_combination (p 0 ^ 2 - p 3 ^ 2) * hcs
    refine ⟨?_, hmetric ▸ hp.2⟩
    have hpk_sq : (p k) ^ 2 ≤ (p 0) ^ 2 := by
      have hmink : mink p p = p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 := by
        simp [mink, Fin.sum_univ_four, sign]; ring
      have h2 := hp.2
      rw [hmink] at h2
      fin_cases k
      · exact absurd rfl hk
      · change p 1 ^ 2 ≤ p 0 ^ 2; nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]
      · change p 2 ^ 2 ≤ p 0 ^ 2; nlinarith [sq_nonneg (p 1), sq_nonneg (p 3)]
      · change p 3 ^ 2 ≤ p 0 ^ 2; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    have hcs : Real.sinh u ^ 2 < Real.cosh u ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq u]
    have hcosh_pos : 0 < Real.cosh u := Real.cosh_pos u
    have hsq : (Real.sinh u * p k) ^ 2 ≤ (Real.cosh u * p 0) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul hcs.le hpk_sq (sq_nonneg _) (sq_nonneg _)
    change 0 ≤ Real.cosh u * p 0 + Real.sinh u * p k
    nlinarith [mul_nonneg hcosh_pos.le hp.1]

private lemma boost_zero (k : Index) (hk : k ≠ 0) : boost k hk 0 = Lorentz.id := by
  cases h : boost k hk 0 with | mk L _ _ _ =>
  have hL : L = ContinuousLinearEquiv.refl ℝ X := by
    ext p i
    have := congrArg (fun Λ : Lorentz => Λ.L p i) h
    simpa [boost, boostCLE, boostFun_zero] using this.symm
  subst hL
  rfl

private lemma continuous_boost (k : Index) (hk : k ≠ 0) : Continuous (boost k hk) := by
  rw [continuous_induced_rng]
  let basis (i : Index) (u : ℝ) : X := boostFun k u (eVec i)
  have hbasis (i : Index) : Continuous (basis i) := by
    refine continuous_pi fun j => ?_
    simp only [basis, boostFun]
    split_ifs <;> fun_prop
  have heq : (fun u : ℝ => (boost k hk u).L.toContinuousLinearMap) =
      fun u => ∑ i : Index, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (basis i u) := by
    funext u
    ext p j
    have hp : p = ∑ i : Index, p i • eVec i := by
      funext m; simp [Finset.sum_apply, eVec, Pi.single_apply]
    have hrhs : (∑ i : Index, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (basis i u)) p =
        ∑ i : Index, p i • basis i u := by
      change ContinuousLinearMap.apply ℝ X p
        (∑ i : Index, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (basis i u)) = _
      rw [map_sum]
      rfl
    rw [hrhs]
    conv_lhs => rw [hp]
    rw [map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basis]
    rfl
  change Continuous (fun u : ℝ => (boost k hk u).L.toContinuousLinearMap)
  rw [heq]
  have hterm (i : Index) : Continuous (fun u : ℝ =>
      (ContinuousLinearMap.proj (R := ℝ) (ι := Index) (φ := fun _ => ℝ) i).smulRight (basis i u)) := by
    let φ : X →L[ℝ] (X →L[ℝ] X) :=
      LinearMap.mkContinuous
        { toFun := fun v =>
            (ContinuousLinearMap.proj (R := ℝ) (ι := Index) (φ := fun _ => ℝ) i).smulRight v
          map_add' := fun v w => by ext p j; simp; ring
          map_smul' := fun r v => by ext p j; simp; ring }
        1
        (fun v => by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
          change ‖p i • v‖ ≤ 1 * ‖v‖ * ‖p‖
          rw [norm_smul, one_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm p i) (norm_nonneg v))
    exact φ.continuous.comp (hbasis i)
  simp_rw [Fin.sum_univ_four]
  exact (((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)

private lemma exists_measure_zero_in_Ioo {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε) (A : ℝ → Set α)
    (hmeas : ∀ u, MeasurableSet (A u))
    (hdisj : Pairwise (fun u v => Disjoint (A u) (A v))) :
    ∃ u ∈ Ioo (-ε) ε, μ (A u) = 0 := by
  by_contra! hall
  have hunion : Ioo (-ε) ε ⊆ ⋃ n : ℕ, {u ∈ Ioo (-ε) ε | (1 : ENNReal) / (n + 1) ≤ μ (A u)} := by
    intro u hu
    have hpos_real : 0 < (μ (A u)).toReal :=
      ENNReal.toReal_pos (hall u hu) (measure_ne_top μ _)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos_real
    refine Set.mem_iUnion.mpr ⟨n, hu, ?_⟩
    have hcast : (1 : ENNReal) / ((n : ENNReal) + 1) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    rw [hcast]
    exact (ENNReal.ofReal_le_ofReal hn.le).trans (ENNReal.ofReal_toReal_le)
  have hfin (n : ℕ) : {u ∈ Ioo (-ε) ε | (1 : ENNReal) / (n + 1) ≤ μ (A u)}.Finite := by
    by_contra hinf
    obtain ⟨M, hM⟩ := exists_nat_gt ((n + 1 : ℝ) * (μ univ).toReal)
    obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf M
    have hsum : ∑ u ∈ s, (1 : ENNReal) / (n + 1) ≤ μ univ := by
      calc ∑ u ∈ s, (1 : ENNReal) / (n + 1)
          ≤ ∑ u ∈ s, μ (A u) := Finset.sum_le_sum fun u hu => (hs_sub hu).2
        _ = μ (⋃ u ∈ s, A u) :=
            (measure_biUnion_finset (fun u _ v _ huv => hdisj huv) (fun u _ => hmeas u)).symm
        _ ≤ μ univ := measure_mono (subset_univ _)
    rw [Finset.sum_const, hs_card, nsmul_eq_mul] at hsum
    have hreal : (M : ℝ) / (n + 1 : ℝ) ≤ (μ univ).toReal := by
      have h1 := ENNReal.toReal_mono (measure_ne_top μ univ) hsum
      rwa [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_one,
        ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
        ENNReal.toReal_natCast, ENNReal.toReal_one, mul_one_div] at h1
    have hmul : (M : ℝ) ≤ (n + 1 : ℝ) * (μ univ).toReal := by
      rwa [div_le_iff₀ (by positivity), mul_comm] at hreal
    linarith
  have hcnt : (Ioo (-ε) ε).Countable :=
    (Set.countable_iUnion fun n => (hfin n).countable).mono hunion
  have hzero : volume (Ioo (-ε) ε) = 0 := hcnt.measure_zero volume
  rw [Real.volume_Ioo] at hzero
  have hpos : (0 : ℝ) < ε - (-ε) := by linarith
  exact (ENNReal.ofReal_pos.mpr hpos).ne' hzero

theorem Fields.no_momentum_atom {g : Gauge} {S : Sector H} (F : Fields g S)
    (x : H) (k : Index) (hk : k ≠ 0) (c : ℝ) :
    S.law x {p : X | 0 < p 0 ∧ p k = c} = 0 := by
  have := S.finite x
  let E : Set X := {p : X | 0 < p 0 ∧ p k = c}
  have hE_meas : MeasurableSet E :=
    (isOpen_lt continuous_const (continuous_apply 0)).measurableSet.inter
      (isClosed_eq (continuous_apply k) continuous_const).measurableSet
  let fwdPos : Set X := {p : X | Forward p ∧ 0 < p 0}
  have hfwd_meas : MeasurableSet fwdPos := by
    have hmink_cont : Continuous (fun p : X => mink p p) := by unfold mink; fun_prop
    exact ((isClosed_le continuous_const (continuous_apply 0)).measurableSet.inter
      (isClosed_le continuous_const hmink_cont).measurableSet).inter
      (isOpen_lt continuous_const (continuous_apply 0)).measurableSet
  let A : ℝ → Set X := fun u => (boost k hk u).L ⁻¹' E ∩ fwdPos
  have hA_meas : ∀ u, MeasurableSet (A u) := fun u =>
    (hE_meas.preimage (boost k hk u).L.continuous.measurable).inter hfwd_meas
  have hA_disj : Pairwise (fun u v => Disjoint (A u) (A v)) := by
    intro u v huv
    rw [Set.disjoint_left]
    intro p hpu hpv
    have hp_fwd : Forward p := hpu.2.1
    have hp0 : 0 < p 0 := hpu.2.2
    let f : ℝ → ℝ := fun t => Real.sinh t * p 0 + Real.cosh t * p k
    have hfu : f u = c := by
      have := hpu.1.2
      simpa [boost, boostCLE, boostFun, hk, f] using this
    have hfv : f v = c := by
      have := hpv.1.2
      simpa [boost, boostCLE, boostFun, hk, f] using this
    have hderiv (t : ℝ) : HasDerivAt f (Real.cosh t * p 0 + Real.sinh t * p k) t :=
      ((Real.hasDerivAt_sinh t).mul_const (p 0)).fun_add
        ((Real.hasDerivAt_cosh t).mul_const (p k))
    have hderiv_pos (t : ℝ) : 0 < Real.cosh t * p 0 + Real.sinh t * p k := by
      have hpk_sq : (p k) ^ 2 ≤ (p 0) ^ 2 := by
        have hmink : mink p p = p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 := by
          simp [mink, Fin.sum_univ_four, sign]; ring
        have h2 := hp_fwd.2
        rw [hmink] at h2
        fin_cases k
        · exact absurd rfl hk
        · change p 1 ^ 2 ≤ p 0 ^ 2; nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]
        · change p 2 ^ 2 ≤ p 0 ^ 2; nlinarith [sq_nonneg (p 1), sq_nonneg (p 3)]
        · change p 3 ^ 2 ≤ p 0 ^ 2; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
      have hcs : Real.sinh t ^ 2 < Real.cosh t ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq t]
      have hsq : (Real.sinh t * p k) ^ 2 < (Real.cosh t * p 0) ^ 2 := by
        rw [mul_pow, mul_pow]
        have h1 : Real.sinh t ^ 2 * p k ^ 2 ≤ Real.sinh t ^ 2 * p 0 ^ 2 :=
          mul_le_mul_of_nonneg_left hpk_sq (sq_nonneg _)
        have h2 : Real.sinh t ^ 2 * p 0 ^ 2 < Real.cosh t ^ 2 * p 0 ^ 2 :=
          mul_lt_mul_of_pos_right hcs (sq_pos_of_pos hp0)
        exact h1.trans_lt h2
      nlinarith [mul_pos (Real.cosh_pos t) hp0]
    have hmono : StrictMono f :=
      strictMono_of_deriv_pos fun t => (hderiv t).deriv.symm ▸ hderiv_pos t
    exact huv (hmono.injective (hfu.trans hfv.symm))
  have hboost_null (u : ℝ) (hu : S.law x (A u) = 0) : S.law (F.V (boost k hk u) x) E = 0 := by
    rw [F.law_lorentz (boost k hk u) x, Measure.map_apply (boost k hk u).L.continuous.measurable hE_meas]
    have hsub : (boost k hk u).L ⁻¹' E \ A u ⊆ {p : X | ¬ Forward p} := by
      intro p ⟨hpE, hpnotA⟩ hfwd
      apply hpnotA
      refine ⟨hpE, hfwd, ?_⟩
      by_contra h0
      have hp0_eq : p 0 = 0 := le_antisymm (not_lt.mp h0) hfwd.1
      have hp_zero : p = 0 := by
        have hmink : mink p p = p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 := by
          simp [mink, Fin.sum_univ_four, sign]; ring
        have h2 := hfwd.2
        rw [hmink, hp0_eq] at h2
        funext i
        fin_cases i
        · exact hp0_eq
        · change p 1 = 0; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
        · change p 2 = 0; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
        · change p 3 = 0; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
      have hpos : 0 < ((boost k hk u).L p) 0 := hpE.1
      rw [hp_zero, map_zero] at hpos
      exact lt_irrefl 0 hpos
    have hdiff0 : S.law x ((boost k hk u).L ⁻¹' E \ A u) = 0 :=
      measure_mono_null hsub (ae_iff.mp (S.cone x))
    have hle : S.law x ((boost k hk u).L ⁻¹' E) ≤
        S.law x ((boost k hk u).L ⁻¹' E \ A u) + S.law x (A u) := by
      calc S.law x ((boost k hk u).L ⁻¹' E)
          ≤ S.law x (((boost k hk u).L ⁻¹' E \ A u) ∪ A u) :=
            measure_mono fun p hp => by by_cases h : p ∈ A u <;> simp [hp, h]
        _ ≤ _ := measure_union_le _ _
    rw [hdiff0, hu, add_zero] at hle
    exact le_antisymm hle bot_le
  suffices ∀ δ : ℝ, 0 < δ → S.law x E ≤ ENNReal.ofReal δ by
    by_contra hne
    have hpos : 0 < (S.law x E).toReal := ENNReal.toReal_pos hne (measure_ne_top _ _)
    have hle := this ((S.law x E).toReal / 2) (by linarith)
    have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (by linarith)] at hle'
    linarith
  intro δ hδ
  have hcont : Continuous (fun u : ℝ => F.V (boost k hk u) x) :=
    (F.v_cont x).comp (continuous_boost k hk)
  have hnorm_cont : Continuous (fun u : ℝ => ‖x - F.V (boost k hk u) x‖ ^ 2) :=
    ((continuous_const.sub hcont).norm).pow 2
  have hzero : ‖x - F.V (boost k hk 0) x‖ ^ 2 = 0 := by
    rw [boost_zero k hk, F.v_id, sub_self, norm_zero, zero_pow two_ne_zero]
  have hopen : IsOpen ((fun u : ℝ => ‖x - F.V (boost k hk u) x‖ ^ 2) ⁻¹' Iio (δ / 2)) :=
    isOpen_Iio.preimage hnorm_cont
  have hmem : (0 : ℝ) ∈ (fun u : ℝ => ‖x - F.V (boost k hk u) x‖ ^ 2) ⁻¹' Iio (δ / 2) := by
    simp [hzero, hδ]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem
  obtain ⟨u, huIoo, hu0⟩ := exists_measure_zero_in_Ioo (S.law x) hε A hA_meas hA_disj
  have hu_ball : u ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact huIoo
  have hsmall : ‖x - F.V (boost k hk u) x‖ ^ 2 < δ / 2 := hball hu_ball
  calc S.law x E
      ≤ 2 * S.law (F.V (boost k hk u) x) E + 2 * ENNReal.ofReal (‖x - F.V (boost k hk u) x‖ ^ 2) :=
        S.law_le_two_add x (F.V (boost k hk u) x) E
    _ = 2 * ENNReal.ofReal (‖x - F.V (boost k hk u) x‖ ^ 2) := by
        rw [hboost_null u hu0, mul_zero, zero_add]
    _ = ENNReal.ofReal (2 * ‖x - F.V (boost k hk u) x‖ ^ 2) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (by linarith)

theorem Fields.no_spatial_momentum_atom {g : Gauge} {S : Sector H} (F : Fields g S)
    {x : H} (hx : inner ℂ S.Ω x = 0) (k : Index) (hk : k ≠ 0) (c : ℝ) :
    S.law x {p : X | p k = c} = 0 := by
  have hsub : {p : X | p k = c} \ {p : X | 0 < p 0 ∧ p k = c} ⊆ {p : X | ¬ (0 < p 0)} :=
    fun p ⟨hp1, hp2⟩ hpos => hp2 ⟨hpos, hp1⟩
  have hdiff0 : S.law x ({p : X | p k = c} \ {p : X | 0 < p 0 ∧ p k = c}) = 0 :=
    measure_mono_null hsub (ae_iff.mp (S.no_extra_zero hx))
  have hle : S.law x {p : X | p k = c} ≤
      S.law x ({p : X | p k = c} \ {p : X | 0 < p 0 ∧ p k = c}) +
      S.law x {p : X | 0 < p 0 ∧ p k = c} := by
    calc S.law x {p : X | p k = c}
        ≤ S.law x (({p : X | p k = c} \ {p : X | 0 < p 0 ∧ p k = c}) ∪
            {p : X | 0 < p 0 ∧ p k = c}) :=
          measure_mono fun p hp => by by_cases h : p ∈ {p : X | 0 < p 0 ∧ p k = c} <;> simp [hp]
      _ ≤ _ := measure_union_le _ _
  rw [hdiff0, F.no_momentum_atom x k hk c, add_zero] at hle
  exact le_antisymm hle bot_le

theorem Fields.spatial_cesaro_tendsto_zero {g : Gauge} {S : Sector H} (F : Fields g S)
    {x : H} (hx : inner ℂ S.Ω x = 0) (k : Index) (hk : k ≠ 0) {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    Tendsto (fun J : ℕ =>
      ‖((J : ℂ)⁻¹) • ∑ j ∈ Finset.range J, S.U ((j : ℝ) • ℓ • eVec k) x‖)
      atTop (𝓝 0) := by
  have := S.finite x
  let a : X := ℓ • eVec k
  have hmink_a (p : X) : mink p a = -ℓ * p k := by
    simp only [mink, a, Fin.sum_univ_four, sign, Pi.smul_apply, smul_eq_mul, eVec]
    fin_cases k
    · exact absurd rfl hk
    · simp; ring
    · simp; ring
    · simp; ring
  have hU_sub (j m : ℕ) :
      inner ℂ (S.U ((j : ℝ) • a) x) (S.U ((m : ℝ) • a) x) =
        inner ℂ x (S.U (((m : ℝ) - (j : ℝ)) • a) x) := by
    have h1 : S.U (((m : ℝ) - (j : ℝ)) • a) x =
        S.U (-(j : ℝ) • a) (S.U ((m : ℝ) • a) x) := by
      rw [← S.u_add, ← add_smul, neg_add_eq_sub]
    have h2 : S.U (-(j : ℝ) • a) (S.U ((j : ℝ) • a) x) = x := by
      rw [← S.u_add, ← add_smul, neg_add_cancel, zero_smul, S.u_zero]
    rw [h1, ← (S.U (-(j : ℝ) • a)).inner_map_map, h2]
  have hint_integrable (s : Finset ℕ) (f : ℕ → X → ℂ)
      (hf : ∀ i ∈ s, Integrable (f i) (S.law x)) :
      Integrable (fun p => ∑ i ∈ s, f i p) (S.law x) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have h1 : Integrable (f i) (S.law x) := hf i (Finset.mem_insert_self i s)
      have h2 : Integrable (fun p => ∑ j ∈ s, f j p) (S.law x) :=
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hadd : Integrable (fun p => f i p + ∑ j ∈ s, f j p) (S.law x) := h1.add h2
      simpa only [Finset.sum_insert hi] using hadd
  have hint_sum (s : Finset ℕ) (f : ℕ → X → ℂ)
      (hf : ∀ i ∈ s, Integrable (f i) (S.law x)) :
      (∑ i ∈ s, ∫ p, f i p ∂S.law x) = ∫ p, ∑ i ∈ s, f i p ∂S.law x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]
      have h1 : Integrable (f i) (S.law x) := hf i (Finset.mem_insert_self i s)
      have h2 : Integrable (fun p => ∑ j ∈ s, f j p) (S.law x) :=
        hint_integrable s f fun j hj => hf j (Finset.mem_insert_of_mem hj)
      rw [← integral_add h1 h2]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp [Finset.sum_insert hi]
  let avg (J : ℕ) (p : X) : ℂ :=
    ((J : ℂ)⁻¹) * ∑ j ∈ Finset.range J, Complex.exp (Complex.I * ((j : ℝ) * mink p a : ℂ))
  have hnorm_sq (J : ℕ) (hJ : 0 < J) :
      ‖((J : ℂ)⁻¹) • ∑ j ∈ Finset.range J, S.U ((j : ℝ) • a) x‖ ^ 2 =
        ∫ p, ‖avg J p‖ ^ 2 ∂S.law x := by
    have hJne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
    let v : H := ((J : ℂ)⁻¹) • ∑ j ∈ Finset.range J, S.U ((j : ℝ) • a) x
    have hlhs : (‖v‖ ^ 2 : ℂ) = inner ℂ v v := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).symm
    have hexp_int (t : ℝ) : Integrable (fun p : X => Complex.exp (Complex.I * (t * mink p a : ℂ))) (S.law x) := by
      refine (integrable_const (1 : ℝ)).mono'
        (show Continuous (fun p : X => Complex.exp (Complex.I * (t * mink p a : ℂ))) by
          unfold mink; fun_prop).aestronglyMeasurable ?_
      exact Eventually.of_forall fun p => by
        rw [← Complex.ofReal_mul, mul_comm Complex.I]
        exact (Complex.norm_exp_ofReal_mul_I _).le
    have hinner_eq : inner ℂ v v =
        ∫ p, ((‖avg J p‖ ^ 2 : ℝ) : ℂ) ∂S.law x := by
      have h1 : inner ℂ v v =
          ((J : ℂ)⁻¹ * (J : ℂ)⁻¹) *
            ∑ j ∈ Finset.range J, ∑ m ∈ Finset.range J,
              inner ℂ x (S.U (((m : ℝ) - (j : ℝ)) • a) x) := by
        simp only [v, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_natCast,
          sum_inner, inner_sum]
        rw [← Finset.mul_sum, ← mul_assoc, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => hU_sub j m
      rw [h1]
      have hterm (j m : ℕ) :
          inner ℂ x (S.U (((m : ℝ) - (j : ℝ)) • a) x) =
            ∫ p, Complex.exp (Complex.I * (((m : ℝ) - (j : ℝ)) * mink p a : ℂ)) ∂S.law x := by
        rw [S.fourier]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        dsimp only
        have hmink_smul : mink p (((m : ℝ) - (j : ℝ)) • a) = ((m : ℝ) - (j : ℝ)) * mink p a := by
          simp only [mink, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hmink_smul, Complex.ofReal_mul, Complex.ofReal_sub]
      simp_rw [hterm]
      have hsum_m (j : ℕ) :
          (∑ m ∈ Finset.range J,
            ∫ p, Complex.exp (Complex.I * ((((m : ℝ) : ℂ) - ((j : ℝ) : ℂ)) * (mink p a : ℂ))) ∂S.law x) =
          ∫ p, ∑ m ∈ Finset.range J,
            Complex.exp (Complex.I * ((((m : ℝ) : ℂ) - ((j : ℝ) : ℂ)) * (mink p a : ℂ))) ∂S.law x :=
        hint_sum (Finset.range J) _ fun m _ => by
          simpa [Complex.ofReal_sub] using hexp_int ((m : ℝ) - (j : ℝ))
      simp_rw [hsum_m]
      rw [hint_sum (Finset.range J) _ (fun j _ =>
        hint_integrable (Finset.range J) _ fun m _ => by
          simpa [Complex.ofReal_sub] using hexp_int ((m : ℝ) - (j : ℝ)))]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      have hsq : ((‖avg J p‖ ^ 2 : ℝ) : ℂ) = star (avg J p) * avg J p := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hsq]
      simp only [avg, star_mul', star_inv₀, Complex.star_def, Complex.conj_natCast,
        map_sum, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [mul_mul_mul_comm]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Complex.exp_add]
      congr 1
      ring
    have hre := congrArg Complex.re (hlhs.trans hinner_eq)
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [hre]
    have hint_real : Integrable (fun p : X => ‖avg J p‖ ^ 2) (S.law x) := by
      refine (integrable_const (1 : ℝ)).mono'
        (show Continuous (fun p : X => ‖avg J p‖ ^ 2) by
          unfold avg mink; fun_prop).aestronglyMeasurable ?_
      refine Eventually.of_forall fun p => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle1 : ‖avg J p‖ ≤ 1 := by
        dsimp only [avg]
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        have htri : ‖∑ j ∈ Finset.range J, Complex.exp (Complex.I * ((j : ℝ) * mink p a : ℂ))‖ ≤
            ∑ j ∈ Finset.range J, ‖Complex.exp (Complex.I * ((j : ℝ) * mink p a : ℂ))‖ :=
          norm_sum_le _ _
        have hone : ∀ j : ℕ, ‖Complex.exp (Complex.I * ((j : ℝ) * mink p a : ℂ))‖ = 1 := fun j => by
          rw [mul_comm Complex.I, ← Complex.ofReal_mul]
          exact Complex.norm_exp_ofReal_mul_I _
        simp_rw [hone, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at htri
        calc (J : ℝ)⁻¹ * ‖∑ j ∈ Finset.range J, Complex.exp (Complex.I * ((j : ℝ) * mink p a : ℂ))‖
            ≤ (J : ℝ)⁻¹ * (J : ℝ) := mul_le_mul_of_nonneg_left htri (by positivity)
          _ = 1 := inv_mul_cancel₀ hJne
      nlinarith [norm_nonneg (avg J p)]
    have hcomm : (∫ p, ((‖avg J p‖ ^ 2 : ℝ) : ℂ) ∂S.law x) =
        ((∫ p, ‖avg J p‖ ^ 2 ∂S.law x : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint_real
    rw [hcomm, Complex.ofReal_re]
  have hbad : S.law x (⋃ m : ℤ, {p : X | p k = (2 * Real.pi * (m : ℝ)) / (-ℓ)}) = 0 :=
    measure_iUnion_null fun m => F.no_spatial_momentum_atom hx k hk _
  have hae : ∀ᵐ p ∂S.law x, Tendsto (fun J : ℕ => ‖avg J p‖ ^ 2) atTop (𝓝 0) := by
    have hgood : ∀ᵐ p ∂S.law x, p ∉ ⋃ m : ℤ, {p : X | p k = (2 * Real.pi * (m : ℝ)) / (-ℓ)} := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hbad
    filter_upwards [hgood] with p hp
    let z : ℂ := Complex.exp (Complex.I * (mink p a : ℂ))
    have hz_ne1 : z ≠ 1 := by
      intro hz1
      rw [Complex.exp_eq_one_iff] at hz1
      obtain ⟨m, hm⟩ := hz1
      apply hp
      refine Set.mem_iUnion.mpr ⟨m, ?_⟩
      have hre : mink p a = (m : ℝ) * (2 * Real.pi) := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have hm' : (mink p a : ℂ) = ((m : ℝ) * (2 * Real.pi) : ℝ) := by
          apply mul_left_cancel₀ hI
          push_cast
          linear_combination hm
        exact Complex.ofReal_injective hm'
      rw [hmink_a] at hre
      change p k = (2 * Real.pi * (m : ℝ)) / (-ℓ)
      rw [eq_div_iff (neg_ne_zero.mpr hℓ)]
      linarith
    have havg_bound (J : ℕ) (hJ : 0 < J) : ‖avg J p‖ ≤ 2 / ((J : ℝ) * ‖z - 1‖) := by
      have hgeom : ∑ j ∈ Finset.range J, Complex.exp (Complex.I * ((j : ℝ) * mink p a : ℂ)) =
          (z ^ J - 1) / (z - 1) := by
        have hpow (j : ℕ) : Complex.exp (Complex.I * ((j : ℝ) * mink p a : ℂ)) = z ^ j := by
          rw [← Complex.exp_natCast_mul]
          congr 1
          rw [Complex.ofReal_natCast]
          ring
        simp_rw [hpow]
        exact geom_sum_eq hz_ne1 J
      dsimp only [avg]
      rw [hgeom, norm_mul, norm_inv, Complex.norm_natCast, norm_div]
      have hz1 : ‖z‖ = 1 := by
        dsimp only [z]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _
      have hnum : ‖z ^ J - 1‖ ≤ 2 := by
        calc ‖z ^ J - 1‖ ≤ ‖z ^ J‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [norm_pow, hz1, one_pow, norm_one]
          _ = 2 := by norm_num
      have hden_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne1)
      have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
      rw [inv_mul_eq_div, div_div, mul_comm ‖z - 1‖ (J : ℝ)]
      exact div_le_div_of_nonneg_right hnum (mul_pos hJpos hden_pos).le
    have htend0 : Tendsto (fun J : ℕ => ‖avg J p‖) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun J : ℕ => 2 / ((J : ℝ) * ‖z - 1‖)) ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with J hJ
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact havg_bound J hJ
      · have hinv : Tendsto (fun J : ℕ => ((J : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          (hinv.const_mul (2 * ‖z - 1‖⁻¹))
    simpa using htend0.pow 2
  have hsq_tend : Tendsto (fun J : ℕ => ∫ p, ‖avg J p‖ ^ 2 ∂S.law x) atTop (𝓝 0) := by
    have h0 : (∫ _p, (0 : ℝ) ∂S.law x) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ hae
    · intro J
      exact (show Continuous (fun p : X => ‖avg J p‖ ^ 2) by unfold avg mink; fun_prop).aestronglyMeasurable
    · intro J
      refine Eventually.of_forall fun p => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hJ : J = 0
      · subst hJ; simp [avg]
      · have hJne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ
        have hle1 : ‖avg J p‖ ≤ 1 := by
          dsimp only [avg]
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          have htri := norm_sum_le (Finset.range J)
            (fun j => Complex.exp (Complex.I * ((j : ℝ) * mink p a : ℂ)))
          have hone : ∀ j : ℕ, ‖Complex.exp (Complex.I * ((j : ℝ) * mink p a : ℂ))‖ = 1 := fun j => by
            rw [mul_comm Complex.I, ← Complex.ofReal_mul]
            exact Complex.norm_exp_ofReal_mul_I _
          simp_rw [hone, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at htri
          calc (J : ℝ)⁻¹ * _ ≤ (J : ℝ)⁻¹ * (J : ℝ) := mul_le_mul_of_nonneg_left htri (by positivity)
            _ = 1 := inv_mul_cancel₀ hJne
        nlinarith [norm_nonneg (avg J p)]
  have hnorm_sq_tend :
      Tendsto (fun J : ℕ => ‖((J : ℂ)⁻¹) • ∑ j ∈ Finset.range J, S.U ((j : ℝ) • a) x‖ ^ 2)
        atTop (𝓝 0) :=
    hsq_tend.congr' (by
      filter_upwards [eventually_gt_atTop 0] with J hJ
      exact (hnorm_sq J hJ).symm)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_tend
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

theorem Fields.no_translation_invariant_excited {g : Gauge} {S : Sector H} (F : Fields g S)
    {x : H} (hx : inner ℂ S.Ω x = 0) (k : Index) (hk : k ≠ 0) {ℓ : ℝ} (hℓ : ℓ ≠ 0)
    (hinv : S.U (ℓ • eVec k) x = x) : x = 0 := by
  have hpow : ∀ j : ℕ, S.U ((j : ℝ) • ℓ • eVec k) x = x := by
    intro j
    induction j with
    | zero => simp [S.u_zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul, S.u_add, hinv, ih]
  have htend := F.spatial_cesaro_tendsto_zero hx k hk hℓ
  have hconst : Tendsto (fun _ : ℕ => ‖x‖) atTop (𝓝 0) := by
    refine htend.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with J hJ
    simp_rw [hpow]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ J x, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hJ.ne'), one_smul]
  have hnorm0 : ‖x‖ = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
  exact norm_eq_zero.mp hnorm0

end SpatialErgodicity

end YMMassGap.ContinuumTarget
