module

public import MassGap.ContinuumBridge.PhaseSelection
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Real Filter Topology
open Gromov.Physics Gromov.Quantum.Thermal YMMassGap.ContinuumTarget YMMassGap.RigidityStep
  YMMassGap.Torus

namespace YMMassGap.ContinuumBridge.NonVacuity

section MassiveOSModel

abbrev ModelSpace (K : ℕ) := EuclideanSpace ℂ (Fin (K + 2))

def modelVac (K : ℕ) : ModelSpace K :=
  WithLp.toLp 2 (Pi.single (0 : Fin (K + 2)) (1 : ℂ))

def modelExcited (K : ℕ) : ModelSpace K :=
  WithLp.toLp 2 (Pi.single (1 : Fin (K + 2)) (1 : ℂ))

lemma modelVac_apply (K : ℕ) (k : Fin (K + 2)) :
    modelVac K k = if k = 0 then (1 : ℂ) else 0 := by
  simp [modelVac]

lemma modelExcited_apply (K : ℕ) (k : Fin (K + 2)) :
    modelExcited K k = if k = 1 then (1 : ℂ) else 0 := by
  simp [modelExcited]

lemma modelVac_norm (K : ℕ) : ‖modelVac K‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Finset.sum_eq_single (0 : Fin (K + 2))]
  · simp [modelVac_apply]
  · intro k _ hk; simp [modelVac_apply, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma modelExcited_norm (K : ℕ) : ‖modelExcited K‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Finset.sum_eq_single (1 : Fin (K + 2))]
  · simp [modelExcited_apply]
  · intro k _ hk; simp [modelExcited_apply, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma modelInner_eq {K : ℕ} (x y : ModelSpace K) :
    inner ℂ x y = ∑ k : Fin (K + 2), starRingEnd ℂ (x k) * y k := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [RCLike.inner_apply, mul_comm]

lemma modelInner_vac {K : ℕ} (x : ModelSpace K) :
    inner ℂ (modelVac K) x = x 0 := by
  rw [modelInner_eq]
  rw [Finset.sum_eq_single (0 : Fin (K + 2))]
  · simp [modelVac_apply]
  · intro k _ hk
    simp [modelVac_apply, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

def diagCLM {K : ℕ} (c : Fin (K + 2) → ℂ) : ModelSpace K →L[ℂ] ModelSpace K :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun k => c k * x k)
      map_add' := fun x y => by ext k; simp [mul_add]
      map_smul' := fun r x => by ext k; simp; ring }

lemma diagCLM_apply {K : ℕ} (c : Fin (K + 2) → ℂ) (x : ModelSpace K) (k : Fin (K + 2)) :
    diagCLM c x k = c k * x k := rfl

def modelTE (K : ℕ) (m u : ℝ) : ModelSpace K →L[ℂ] ModelSpace K :=
  diagCLM fun k : Fin (K + 2) => (Real.exp (-((k : ℝ) * m) * u) : ℂ)

def modelU (K : ℕ) (m : ℝ) (a : X) : ModelSpace K ≃ₗᵢ[ℂ] ModelSpace K :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun x => WithLp.toLp 2 (fun k : Fin (K + 2) =>
        Complex.exp (Complex.I * (((k : ℝ) * m * a 0 : ℝ) : ℂ)) * x k)
      invFun := fun x => WithLp.toLp 2 (fun k : Fin (K + 2) =>
        Complex.exp (Complex.I * ((-((k : ℝ) * m * a 0) : ℝ) : ℂ)) * x k)
      left_inv := fun x => by
        ext k
        change Complex.exp _ * (Complex.exp _ * x k) = x k
        rw [← mul_assoc, ← Complex.exp_add]
        have h0 : Complex.I * ((-((k : ℝ) * m * a 0) : ℝ) : ℂ) +
            Complex.I * (((k : ℝ) * m * a 0 : ℝ) : ℂ) = 0 := by
          push_cast; ring
        rw [h0, Complex.exp_zero, one_mul]
      right_inv := fun x => by
        ext k
        change Complex.exp _ * (Complex.exp _ * x k) = x k
        rw [← mul_assoc, ← Complex.exp_add]
        have h0 : Complex.I * (((k : ℝ) * m * a 0 : ℝ) : ℂ) +
            Complex.I * ((-((k : ℝ) * m * a 0) : ℝ) : ℂ) = 0 := by
          push_cast; ring
        rw [h0, Complex.exp_zero, one_mul]
      map_add' := fun x y => by ext k; simp [mul_add]
      map_smul' := fun r x => by ext k; simp; ring }
    (fun x => by
      change ‖WithLp.toLp 2 (fun k : Fin (K + 2) =>
          Complex.exp (Complex.I * (((k : ℝ) * m * a 0 : ℝ) : ℂ)) * x k)‖ ≤ ‖x‖
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine le_of_eq (congrArg Real.sqrt (Finset.sum_congr rfl fun k _ => ?_))
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul])
    (fun x => by
      change ‖WithLp.toLp 2 (fun k : Fin (K + 2) =>
          Complex.exp (Complex.I * ((-((k : ℝ) * m * a 0) : ℝ) : ℂ)) * x k)‖ ≤ ‖x‖
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine le_of_eq (congrArg Real.sqrt (Finset.sum_congr rfl fun k _ => ?_))
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul])

open Classical in

def modelProj (K : ℕ) (m : ℝ) (A : Set ℝ) : ModelSpace K →L[ℂ] ModelSpace K :=
  diagCLM fun k : Fin (K + 2) => if ((k : ℝ) * m) ∈ A then (1 : ℂ) else 0

def modelHamLaw (K : ℕ) (m : ℝ) (x : ModelSpace K) : Measure ℝ :=
  ∑ k : Fin (K + 2), ENNReal.ofReal (‖x k‖ ^ 2) • Measure.dirac ((k : ℝ) * m)

def modelJointLaw (K : ℕ) (m : ℝ) (x : ModelSpace K) : Measure X :=
  ∑ k : Fin (K + 2), ENNReal.ofReal (‖x k‖ ^ 2) • Measure.dirac (((k : ℝ) * m) • eVec 0)

lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ k ∈ s, μ k) A = ∑ k ∈ s, μ k A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]

lemma finite_sum_dirac {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (w : ι → ℝ) (p : ι → α) :
    IsFiniteMeasure (∑ k : ι, ENNReal.ofReal (w k) • Measure.dirac (p k)) := by
  constructor
  rw [finset_sum_measure_apply]
  refine ENNReal.sum_lt_top.mpr fun k _ => ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.ofReal_lt_top

lemma integrable_sum_dirac_finset {α E ι : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (w : ι → ℝ) (p : ι → α) (f : α → E) :
    Integrable f (∑ k ∈ s, ENNReal.ofReal (w k) • Measure.dirac (p k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((integrable_dirac (a := p a) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ih

lemma integral_sum_dirac_finset {α E ι : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k) (p : ι → α) (f : α → E) :
    (∫ z, f z ∂(∑ k ∈ s, ENNReal.ofReal (w k) • Measure.dirac (p k))) =
      ∑ k ∈ s, w k • f (p k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable f (ENNReal.ofReal (w a) • Measure.dirac (p a)) :=
      (integrable_dirac (a := p a) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h2 := integrable_sum_dirac_finset s w p f
    rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure h1 h2,
      integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw a), ih]

lemma integral_sum_dirac {α E ι : Type*} [MeasurableSpace α] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSingletonClass α]
    (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k) (p : ι → α) (f : α → E) :
    (∫ z, f z ∂(∑ k : ι, ENNReal.ofReal (w k) • Measure.dirac (p k))) =
      ∑ k : ι, w k • f (p k) :=
  integral_sum_dirac_finset Finset.univ w hw p f

lemma ae_sum_dirac {α ι : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι]
    (w : ι → ℝ) (p : ι → α) (P : α → Prop) (hP : ∀ k, P (p k)) :
    ∀ᵐ z ∂(∑ k : ι, ENNReal.ofReal (w k) • Measure.dirac (p k)), P z := by
  rw [ae_iff, finset_sum_measure_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hsub : {a : α | ¬ P a} ⊆ ({p k} : Set α)ᶜ := fun a ha heq =>
    ha (heq ▸ hP k)
  have hzero : Measure.dirac (p k) {a : α | ¬ P a} = 0 :=
    measure_mono_null hsub (by
      rw [Measure.dirac_apply' (p k) (measurableSet_singleton (p k)).compl]
      simp)
  rw [hzero, mul_zero]

lemma modelTE_inner_re (K : ℕ) (m u : ℝ) (x : ModelSpace K) :
    (inner ℂ x (modelTE K m u x)).re =
      ∑ k : Fin (K + 2), ‖x k‖ ^ 2 * Real.exp (-((k : ℝ) * m) * u) := by
  rw [modelInner_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (starRingEnd ℂ (x k) * ((Real.exp (-((k : ℝ) * m) * u) : ℝ) * x k)).re = _
  rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  ring

private lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (g : ι → ℝ) (h : ∀ k ∈ s, Tendsto (f k) l (𝓝 (g k))) :
    Tendsto (fun a => ∑ k ∈ s, f k a) l (𝓝 (∑ k ∈ s, g k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

def modelHamPVM (K : ℕ) (m : ℝ) (hm : 0 < m) : PreHamiltonianPVM (ModelSpace K) where
  proj := modelProj K m
  law := modelHamLaw K m
  finite x := finite_sum_dirac _ _
  nonneg_spec x := ae_sum_dirac _ _ (fun E => 0 ≤ E) fun k =>
    mul_nonneg (Nat.cast_nonneg k) hm.le
  proj_inter {A B} _ _ := by
    classical
    ext x k
    simp only [ContinuousLinearMap.comp_apply, modelProj, diagCLM_apply]
    by_cases hA : ((k : ℝ) * m) ∈ A <;> by_cases hB : ((k : ℝ) * m) ∈ B <;> simp [hA, hB]
  proj_selfAdjoint {A} _ := by
    classical
    refine ContinuousLinearMap.ext fun x => ?_
    refine ext_inner_left ℂ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, modelInner_eq, modelInner_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [modelProj, diagCLM_apply]
    by_cases hA : ((k : ℝ) * m) ∈ A <;> simp [hA]
  diag_identity {A} hA x := by
    classical
    rw [modelInner_eq]
    have hmeas_sum : (modelHamLaw K m x).real A =
        ∑ k : Fin (K + 2), if ((k : ℝ) * m) ∈ A then ‖x k‖ ^ 2 else 0 := by
      unfold modelHamLaw
      rw [Measure.real_def, finset_sum_measure_apply, ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
        by_cases hmem : ((k : ℝ) * m) ∈ A
        · simp [hmem]
        · simp [hmem]
      · intro k _
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
          rw [Measure.dirac_apply' _ hA]
          by_cases hmem : ((k : ℝ) * m) ∈ A <;> simp [hmem])
    rw [hmeas_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [modelProj, diagCLM_apply]
    by_cases hmem : ((k : ℝ) * m) ∈ A
    · simp only [hmem, ↓reduceIte, one_mul, Complex.conj_mul', Complex.ofReal_pow]
    · simp [hmem]

def massiveOSModel (K : ℕ) (m : ℝ) (hm : 0 < m) : OSEuclideanData where
  ℋ := ModelSpace K
  Ω := modelVac K
  unit := modelVac_norm K
  T_E := modelTE K m
  t_zero := by
    ext x k
    change (Real.exp (-((k : ℝ) * m) * 0) : ℂ) * x k = x k
    simp
  t_add {s t} _ _ := by
    ext x k
    change (Real.exp (-((k : ℝ) * m) * (s + t)) : ℂ) * x k =
      (Real.exp (-((k : ℝ) * m) * s) : ℂ) * ((Real.exp (-((k : ℝ) * m) * t) : ℂ) * x k)
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 1
    congr 1
    congr 1
    ring
  t_cont x := by
    have hcont : Continuous (fun u : ℝ => modelTE K m u x) := by
      have hcoord : Continuous (fun v : ℝ => fun k : Fin (K + 2) =>
          (Real.exp (-((k : ℝ) * m) * v) : ℂ) * x k) :=
        continuous_pi fun k => by fun_prop
      exact (PiLp.continuous_toLp 2 (fun _ : Fin (K + 2) => ℂ)).comp hcoord
    exact hcont.continuousOn
  t_vac {u} _ := by
    ext k
    change (Real.exp (-((k : ℝ) * m) * u) : ℂ) * modelVac K k = modelVac K k
    by_cases hk : k = 0
    · subst hk; simp [modelVac_apply]
    · simp [modelVac_apply, hk]
  t_symm {u} _ x y := by
    rw [modelInner_eq, modelInner_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    change starRingEnd ℂ ((Real.exp (-((k : ℝ) * m) * u) : ℂ) * x k) * y k =
      starRingEnd ℂ (x k) * ((Real.exp (-((k : ℝ) * m) * u) : ℂ) * y k)
    rw [map_mul, Complex.conj_ofReal]
    ring
  t_pos x {u} _ := by
    rw [modelTE_inner_re]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  clustering x := by
    rw [modelInner_vac]
    have hsum : Tendsto (fun u : ℝ =>
        ∑ k : Fin (K + 2), ‖x k‖ ^ 2 * Real.exp (-((k : ℝ) * m) * u))
        atTop (𝓝 (∑ k : Fin (K + 2), if k = 0 then ‖x k‖ ^ 2 else 0)) := by
      refine tendsto_finset_sum_real Finset.univ _ _ fun k _ => ?_
      by_cases hk : k = 0
      · subst hk
        simp only [Fin.val_zero, Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, mul_one,
          ↓reduceIte]
        exact tendsto_const_nhds
      · simp only [hk, ↓reduceIte]
        have hkpos : (0 : ℝ) < (k : ℝ) * m := by
          have hk0 : 0 < (k : ℕ) := Nat.pos_of_ne_zero (fun h => hk (Fin.ext h))
          exact mul_pos (Nat.cast_pos.mpr hk0) hm
        have hlin : Tendsto (fun u : ℝ => -((k : ℝ) * m) * u) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hkpos)
        simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul (‖x k‖ ^ 2)
    have htarget : (∑ k : Fin (K + 2), if k = 0 then ‖x k‖ ^ 2 else 0) = ‖x 0‖ ^ 2 := by
      simp
    rw [htarget] at hsum
    exact hsum.congr fun u => (modelTE_inner_re K m u x).symm
  R_E _ := LinearIsometryEquiv.refl ℂ (ModelSpace K)
  r_id _ := rfl
  r_mul _ _ _ := rfl
  r_cont _ := continuous_const
  r_vac _ := rfl
  ham := modelHamPVM K m hm
  ham_laplace x {u} _ := by
    rw [modelTE_inner_re]
    change _ = ∫ E, Real.exp (-u * E) ∂(modelHamLaw K m x)
    unfold modelHamLaw
    rw [integral_sum_dirac _ (fun _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_eq_mul]
    congr 2
    ring
  U := modelU K m
  u_zero x := by
    ext k
    change Complex.exp (Complex.I * (((k : ℝ) * m * (0 : X) 0 : ℝ) : ℂ)) * x k = x k
    simp
  u_add a b x := by
    ext k
    change Complex.exp (Complex.I * (((k : ℝ) * m * (a + b) 0 : ℝ) : ℂ)) * x k =
      Complex.exp (Complex.I * (((k : ℝ) * m * a 0 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (((k : ℝ) * m * b 0 : ℝ) : ℂ)) * x k)
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [Pi.add_apply]
    push_cast
    ring
  u_cont x := by
    have hcoord : Continuous (fun a : X => fun k : Fin (K + 2) =>
        Complex.exp (Complex.I * (((k : ℝ) * m * a 0 : ℝ) : ℂ)) * x k) :=
      continuous_pi fun k => by
        have h0 : Continuous (fun a : X => a 0) := continuous_apply 0
        fun_prop
    exact (PiLp.continuous_toLp 2 (fun _ : Fin (K + 2) => ℂ)).comp hcoord
  u_vac a := by
    ext k
    change Complex.exp (Complex.I * (((k : ℝ) * m * a 0 : ℝ) : ℂ)) * modelVac K k = modelVac K k
    by_cases hk : k = 0
    · subst hk; simp [modelVac_apply]
    · simp [modelVac_apply, hk]
  jointLaw := modelJointLaw K m
  joint_finite x := finite_sum_dirac _ _
  joint_cone x := ae_sum_dirac _ _ Forward fun k => by
    constructor
    · simp only [Pi.smul_apply, smul_eq_mul, eVec, Pi.single_eq_same, mul_one]
      exact mul_nonneg (Nat.cast_nonneg k) hm.le
    · simp only [mink, Fin.sum_univ_four, sign, Pi.smul_apply, smul_eq_mul, eVec,
        Pi.single_apply]
      norm_num
      exact mul_self_nonneg ((k : ℝ) * m)
  joint_fourier x a := by
    rw [modelInner_eq]
    unfold modelJointLaw
    rw [integral_sum_dirac _ (fun _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmink : mink (((k : ℝ) * m) • eVec 0) a = (k : ℝ) * m * a 0 := by
      simp [mink, Fin.sum_univ_four, sign, eVec]
    change starRingEnd ℂ (x k) * (Complex.exp (Complex.I * (((k : ℝ) * m * a 0 : ℝ) : ℂ)) * x k) =
      ‖x k‖ ^ 2 • Complex.exp (Complex.I * (mink (((k : ℝ) * m) • eVec 0) a : ℂ))
    rw [hmink, Complex.real_smul, mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, mul_comm]
  wick_laplace x {u} _ := by
    rw [modelTE_inner_re]
    unfold modelJointLaw
    rw [integral_sum_dirac _ (fun _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [smul_eq_mul, eVec]

theorem massiveOSModel_one_particle_euclidean (K : ℕ) {m : ℝ} (hm : 0 < m) (u : ℝ) :
    (inner ℂ (modelExcited K) ((massiveOSModel K m hm).T_E u (modelExcited K))).re =
      Real.exp (-m * u) := by
  change (inner ℂ (modelExcited K) (modelTE K m u (modelExcited K))).re = _
  rw [modelTE_inner_re, Finset.sum_eq_single (1 : Fin (K + 2))]
  · simp [modelExcited_apply]
  · intro k _ hk
    simp [modelExcited_apply, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem massiveOSModel_one_particle_minkowski (K : ℕ) {m : ℝ} (hm : 0 < m) (t : ℝ) :
    inner ℂ (modelExcited K)
      ((massiveOSModel K m hm).U (YMMassGap.AxisContinuum.time t) (modelExcited K)) =
      Complex.exp (Complex.I * ((t * m : ℝ) : ℂ)) := by
  refine ((massiveOSModel K m hm).minkowski_time_evolution (modelExcited K) t).trans ?_
  change (∫ E', Complex.exp (Complex.I * ((t * E' : ℝ) : ℂ)) ∂modelHamLaw K m (modelExcited K)) = _
  unfold modelHamLaw
  rw [integral_sum_dirac _ (fun _ => sq_nonneg _), Finset.sum_eq_single (1 : Fin (K + 2))]
  · simp [modelExcited_apply]
  · intro k _ hk
    simp [modelExcited_apply, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem massiveOSModel_specGap_iff (K : ℕ) {m Δ : ℝ} (hm : 0 < m) (hΔ : 0 < Δ) :
    (massiveOSModel K m hm).ham.HasSpecGap Δ ↔ Δ ≤ m := by
  rw [(massiveOSModel K m hm).ham.hasSpecGap_iff_proj_Ioo hΔ,
    (massiveOSModel K m hm).ham.proj_eq_zero_iff_forall measurableSet_Ioo]
  constructor
  · intro hzero
    by_contra hlt
    push Not at hlt
    have h1 := hzero (modelExcited K)
    change modelHamLaw K m (modelExcited K) (Ioo 0 Δ) = 0 at h1
    unfold modelHamLaw at h1
    rw [finset_sum_measure_apply, Finset.sum_eq_single (1 : Fin (K + 2))] at h1
    · simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, modelExcited_apply,
        ↓reduceIte, norm_one, one_pow, ENNReal.ofReal_one, one_mul,
        Measure.dirac_apply' _ measurableSet_Ioo, Set.indicator_apply, mem_Ioo,
        Fin.val_one, Nat.cast_one, one_mul] at h1
      simp only [hm, hlt, and_self, ↓reduceIte] at h1
      exact one_ne_zero h1
    · intro k _ hk
      simp [modelExcited_apply, hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro hle x
    change modelHamLaw K m x (Ioo 0 Δ) = 0
    unfold modelHamLaw
    rw [finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioo,
      Set.indicator_apply, mem_Ioo]
    have hnot : ¬ (0 < (k : ℝ) * m ∧ (k : ℝ) * m < Δ) := by
      rintro ⟨hpos, hlt⟩
      have hk1 : (1 : ℕ) ≤ (k : ℕ) := by
        by_contra hk0
        have : (k : ℕ) = 0 := by omega
        simp [this] at hpos
      have hm_le : m ≤ (k : ℝ) * m := by
        have hk1' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
        nlinarith
      linarith
    simp [hnot]

theorem massiveOSModel_openGap_iff (K : ℕ) {m Δ : ℝ} (hm : 0 < m) (hΔ : 0 < Δ) :
    (massiveOSModel K m hm).toSector.OpenGap Δ ↔ Δ ≤ m := by
  rw [← (massiveOSModel K m hm).hamiltonian_spec_iff_openGap hΔ]
  exact massiveOSModel_specGap_iff K hm hΔ

theorem massiveOSModel_sharp_mass (K : ℕ) {m : ℝ} (hm : 0 < m) :
    0 < m ∧
    (∀ x : ModelSpace K, (massiveOSModel K m hm).toSector.law x {p | 0 < p 0 ∧ p 0 < m} = 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ x : ModelSpace K,
      0 < (massiveOSModel K m hm).toSector.law x {p | m ≤ p 0 ∧ p 0 < m + ε}) := by
  refine ⟨hm, ((massiveOSModel_openGap_iff K hm hm).mpr le_rfl).2, fun ε hε => ?_⟩
  refine ⟨modelExcited K, ?_⟩
  change 0 < modelJointLaw K m (modelExcited K) {p | m ≤ p 0 ∧ p 0 < m + ε}
  unfold modelJointLaw
  have hmeas : MeasurableSet ({p : X | m ≤ p 0 ∧ p 0 < m + ε}) :=
    (isClosed_le continuous_const (continuous_apply 0)).measurableSet.inter
      (isOpen_lt (continuous_apply 0) continuous_const).measurableSet
  rw [finset_sum_measure_apply, Finset.sum_eq_single (1 : Fin (K + 2))]
  · simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, modelExcited_apply,
      ↓reduceIte, norm_one, one_pow, ENNReal.ofReal_one, one_mul,
      Measure.dirac_apply' _ hmeas, Set.indicator_apply, Set.mem_ofPred_eq,
      Fin.val_one, Nat.cast_one, eVec, Pi.single_eq_same, mul_one]
    have hlt : m < m + ε := lt_add_of_pos_right m hε
    simp only [le_rfl, hlt, and_self, ↓reduceIte]
    exact zero_lt_one
  · intro k _ hk
    simp [modelExcited_apply, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

end MassiveOSModel

section MassiveTori

def massiveZ (q : ℝ) (a b c t : ℕ) : ℝ :=
  (b * c * t : ℝ) * Real.log (1 + q ^ a) +
  (a * c * t : ℝ) * Real.log (1 + q ^ b) +
  (a * b * t : ℝ) * Real.log (1 + q ^ c) +
  (a * b * c : ℝ) * Real.log (1 + q ^ t)

def massiveModeWeight (q : ℝ) {M : ℕ} (f : Fin M → Bool) : ℝ :=
  ∏ j : Fin M, if f j then q else 1

abbrev massiveExcitedModes (M : ℕ) :=
  {f : Fin M → Bool // f ≠ fun _ => false}

lemma massiveModeWeight_mem {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {M : ℕ} (f : Fin M → Bool) :
    massiveModeWeight q f ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.prod_nonneg fun j _ => by cases f j <;> simp [hq0.le]
  · exact Finset.prod_le_one₀ (fun j _ => by cases f j <;> simp [hq0.le])
      (fun j _ => by cases f j <;> simp [hq1.le])

def massiveTori (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : Tori (massiveZ q) where
  c a b d :=
    (b * d : ℝ) * Real.log (1 + q ^ a) +
    (a * d : ℝ) * Real.log (1 + q ^ b) +
    (a * b : ℝ) * Real.log (1 + q ^ d)
  r a b d i :=
    let M := a * b * d
    if h : i < Fintype.card (massiveExcitedModes M) then
      massiveModeWeight q ((Fintype.equivFin (massiveExcitedModes M)).symm ⟨i, h⟩).1
    else 0
  ratios a b d _ _ _ i := by
    dsimp only
    split_ifs with h
    · exact massiveModeWeight_mem hq0 hq1 _
    · exact ⟨le_rfl, zero_le_one⟩
  trace a b d t _ _ _ ht := by
    let M := a * b * d
    have hdiff :
        massiveZ q a b d t - (t : ℝ) * ((b * d : ℝ) * Real.log (1 + q ^ a) +
          (a * d : ℝ) * Real.log (1 + q ^ b) + (a * b : ℝ) * Real.log (1 + q ^ d)) =
        (M : ℝ) * Real.log (1 + q ^ t) := by
      unfold massiveZ
      simp only [M, Nat.cast_mul]
      ring
    have hexp :
        Real.exp ((M : ℝ) * Real.log (1 + q ^ t)) = (1 + q ^ t) ^ M := by
      rw [Real.exp_natCast_mul, Real.exp_log (by positivity)]
    rw [hdiff, hexp]
    have hfin : HasSum
        (fun i : ℕ =>
          (if h : i < Fintype.card (massiveExcitedModes M) then
            massiveModeWeight q ((Fintype.equivFin (massiveExcitedModes M)).symm ⟨i, h⟩).1
          else 0) ^ t)
        (∑ i ∈ Finset.range (Fintype.card (massiveExcitedModes M)),
          (if h : i < Fintype.card (massiveExcitedModes M) then
            massiveModeWeight q ((Fintype.equivFin (massiveExcitedModes M)).symm ⟨i, h⟩).1
          else 0) ^ t) := by
      refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
      have hnot : ¬ i < Fintype.card (massiveExcitedModes M) := by
        simpa [Finset.mem_range] using hi
      simp only [hnot, ↓reduceDIte, zero_pow (by omega : t ≠ 0)]
    have hsum_eq :
        (∑ i ∈ Finset.range (Fintype.card (massiveExcitedModes M)),
          (if h : i < Fintype.card (massiveExcitedModes M) then
            massiveModeWeight q ((Fintype.equivFin (massiveExcitedModes M)).symm ⟨i, h⟩).1
          else 0) ^ t) = (1 + q ^ t) ^ M - 1 := by
      have h1 :
          (∑ i ∈ Finset.range (Fintype.card (massiveExcitedModes M)),
            (if h : i < Fintype.card (massiveExcitedModes M) then
              massiveModeWeight q ((Fintype.equivFin (massiveExcitedModes M)).symm ⟨i, h⟩).1
            else 0) ^ t) =
          ∑ x : massiveExcitedModes M, (massiveModeWeight q x.1) ^ t := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Fintype.sum_equiv (Fintype.equivFin (massiveExcitedModes M)).symm _ _ fun i => ?_
        simp only [i.isLt, ↓reduceDIte]
      rw [h1]
      have hall : (∑ f : Fin M → Bool, (massiveModeWeight q f) ^ t) = (1 + q ^ t) ^ M := by
        have hpow (f : Fin M → Bool) :
            (massiveModeWeight q f) ^ t = ∏ j : Fin M, if f j then q ^ t else 1 := by
          unfold massiveModeWeight
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun j _ => ?_
          cases f j <;> simp
        simp_rw [hpow]
        have hprod :
            (∏ _j : Fin M, (1 + q ^ t)) =
              ∑ f : Fin M → Bool, ∏ j : Fin M, if f j then q ^ t else 1 := by
          have hbool : (1 + q ^ t) = ∑ b : Bool, if b then q ^ t else 1 := by
            simp [add_comm]
          calc
            (∏ _j : Fin M, (1 + q ^ t))
              = ∏ _j : Fin M, ∑ b : Bool, if b then q ^ t else 1 :=
                  Finset.prod_congr rfl fun _ _ => hbool
            _ = ∑ f : Fin M → Bool, ∏ j : Fin M, if f j then q ^ t else 1 :=
                  Fintype.prod_sum (fun (_ : Fin M) (b : Bool) => if b then q ^ t else 1)
        rw [← hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      let f₀ : Fin M → Bool := fun _ => false
      have hf₀ : (massiveModeWeight q f₀) ^ t = 1 := by simp [massiveModeWeight, f₀]
      have hsplit :
          (∑ f : Fin M → Bool, (massiveModeWeight q f) ^ t) =
            (massiveModeWeight q f₀) ^ t +
              ∑ x : massiveExcitedModes M, (massiveModeWeight q x.1) ^ t := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f₀)]
        congr 1
        refine Finset.sum_subtype (Finset.univ.erase f₀) (fun f => ?_) _
        simp [f₀]
      linarith only [hall, hf₀, hsplit]
    rwa [hsum_eq] at hfin
  axes a b d t _ _ _ _ := by
    unfold massiveZ
    refine ⟨by ring, by ring, by ring⟩

lemma massiveTori_r_single (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) {a b d : ℕ}
    (hM : 0 < a * b * d) :
    ∃ i₀ : ℕ, (massiveTori q hq0 hq1).r a b d i₀ = q := by
  let M : ℕ := a * b * d
  let f₁ : massiveExcitedModes M :=
    ⟨fun j => decide (j.1 = 0), fun heq => by
      have := congrFun heq ⟨0, hM⟩
      simp at this⟩
  refine ⟨(Fintype.equivFin (massiveExcitedModes M) f₁).1, ?_⟩
  change (if h : (Fintype.equivFin (massiveExcitedModes M) f₁).1 <
      Fintype.card (massiveExcitedModes M) then
    massiveModeWeight q ((Fintype.equivFin (massiveExcitedModes M)).symm
      ⟨(Fintype.equivFin (massiveExcitedModes M) f₁).1, h⟩).1 else 0) = q
  simp only [(Fintype.equivFin (massiveExcitedModes M) f₁).isLt, ↓reduceDIte]
  have hsymm : (Fintype.equivFin (massiveExcitedModes M)).symm
      ⟨(Fintype.equivFin (massiveExcitedModes M) f₁).1,
        (Fintype.equivFin (massiveExcitedModes M) f₁).isLt⟩ = f₁ := by
    simp
  rw [hsymm]
  unfold massiveModeWeight
  rw [Finset.prod_eq_single (⟨0, hM⟩ : Fin M)]
  · simp [f₁]
  · intro j _ hj
    have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
    simp [f₁, hj0]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem massiveZ_passes_two_box :
    RigidityStep.Test (massiveZ (Real.exp (-8))) 3 := by
  unfold RigidityStep.Test massiveZ
  have hq_pos : 0 < Real.exp (-8) := Real.exp_pos _
  have hlog1 : Real.log (1 + Real.exp (-8) ^ 3) ≤ Real.exp (-8) ^ 3 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-8) ^ 3)
    linarith
  have hlog2 : 0 ≤ Real.log (1 + Real.exp (-8) ^ 6) :=
    Real.log_nonneg (by linarith [pow_pos hq_pos 6])
  have h2le : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp8 : (256 : ℝ) ≤ Real.exp 8 := by
    have hpow : (2 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) h2le 8
    rw [← Real.exp_natCast_mul] at hpow
    norm_num at hpow
    exact hpow
  have hq_le : Real.exp (-8) ≤ (1 : ℝ) / 256 := by
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos 8) (by norm_num)).mpr hexp8
  have hq3 : Real.exp (-8) ^ 3 ≤ ((1 : ℝ) / 256) ^ 3 :=
    pow_le_pow_left₀ hq_pos.le hq_le 3
  push_cast
  have hcancel :
      2 * ((9 * 9 * 3 : ℝ) * Real.log (1 + Real.exp (-8) ^ 9) +
           (9 * 9 * 3 : ℝ) * Real.log (1 + Real.exp (-8) ^ 9) +
           (9 * 9 * 3 : ℝ) * Real.log (1 + Real.exp (-8) ^ 9) +
           (9 * 9 * 9 : ℝ) * Real.log (1 + Real.exp (-8) ^ 3)) -
          ((9 * 9 * 6 : ℝ) * Real.log (1 + Real.exp (-8) ^ 9) +
           (9 * 9 * 6 : ℝ) * Real.log (1 + Real.exp (-8) ^ 9) +
           (9 * 9 * 6 : ℝ) * Real.log (1 + Real.exp (-8) ^ 9) +
           (9 * 9 * 9 : ℝ) * Real.log (1 + Real.exp (-8) ^ 6)) =
      729 * (2 * Real.log (1 + Real.exp (-8) ^ 3) - Real.log (1 + Real.exp (-8) ^ 6)) := by
    ring
  norm_num at hcancel ⊢
  nlinarith

def massiveSample (K : ℕ) {m : ℝ} (_hm : 0 < m) (x : ModelSpace K) (s : ℝ) :
    YMMassGap.Periods.Sample := by
  let q : ℝ := Real.exp (-8)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let T := massiveTori q hq0 hq1
  have hex := massiveTori_r_single q hq0 hq1 (a := 9) (b := 9) (d := 9) (by decide)
  let i₀ : ℕ := Classical.choose hex
  have hr₀ : T.r 9 9 9 i₀ = q := Classical.choose_spec hex
  let w : ℝ := ‖x 1‖ ^ 2 * Real.exp (-m * s)
  exact {
    Z := massiveZ q
    box := T
    N := 9
    t := 3
    ht := le_rfl
    hn := by decide
    test := massiveZ_passes_two_box
    step := 3
    long := le_rfl
    b := ‖x 0‖ ^ 2
    c := fun i => if i = i₀ then w else 0
    pos := fun i => by
      by_cases hi : i = i₀
      · simp only [hi, ↓reduceIte]; exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      · simp [hi]
    A := fun k => ‖x 0‖ ^ 2 + (q ^ 3) ^ k * w
    trace := fun k _ => by
      have hval : (T.r 9 9 9 i₀ ^ 3) ^ k * w = (q ^ 3) ^ k * w := by rw [hr₀]
      have hs : HasSum (fun i : ℕ => (T.r 9 9 9 i ^ 3) ^ k * (if i = i₀ then w else 0))
          ((T.r 9 9 9 i₀ ^ 3) ^ k * w) := by
        refine (hasSum_ite_eq i₀ ((T.r 9 9 9 i₀ ^ 3) ^ k * w)).congr_fun fun i => ?_
        by_cases hi : i = i₀ <;> simp [hi]
      simpa only [add_sub_cancel_left, hval] using hs
  }

theorem massiveOSModel_unique_vacuum_periodic_nonvacuous {m : ℝ} (hm : 0 < m) :
    (∀ y : ModelSpace 0,
      YMMassGap.Periods.Selected (massiveOSModel 0 m hm).toSector
        (Measure.dirac ()) () ((massiveOSModel 0 m hm).toSector.center y) (24 / m)) ∧
    (massiveOSModel 0 m hm).toSector.OpenGap (Real.log (125 / 98) / (24 / m)) ∧
    Real.log (125 / 98) / (24 / m) ≤ m := by
  have hh : 0 < 24 / m := div_pos (by norm_num) hm
  have hloss (y : ModelSpace 0) (u : ℝ) :
      YMMassGap.Periods.loss (massiveOSModel 0 m hm).toSector y (24 / m) u =
        ‖y 1‖ ^ 2 * Real.exp (-m * u) * (1 - Real.exp (-24)) := by
    unfold YMMassGap.Periods.loss YMMassGap.SelfRotor.diag
    change (inner ℂ y (modelTE 0 m u y)).re -
        (inner ℂ y (modelTE 0 m (u + 24 / m) y)).re = _
    rw [modelTE_inner_re, modelTE_inner_re, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, mul_one,
      Fin.val_one, Nat.cast_one, one_mul]
    have he : Real.exp (-m * (u + 24 / m)) = Real.exp (-m * u) * Real.exp (-24) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hm.ne']
      ring
    rw [he]
    ring
  have hq3 : Real.exp (-8) ^ 3 = Real.exp (-24) := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have hsel : ∀ y : ModelSpace 0,
      YMMassGap.Periods.Selected (massiveOSModel 0 m hm).toSector
        (Measure.dirac ()) () ((massiveOSModel 0 m hm).toSector.center y) (24 / m) := by
    intro y
    refine selected_of_unique_phase_linked (massiveOSModel 0 m hm).toSector y le_rfl hh ?_
    refine Eventually.frequently (Eventually.of_forall fun n => ?_)
    refine ⟨fun _ => massiveSample 0 hm y (0 + (n : ℝ) * (24 / m)), ?_, ?_⟩
    · have hA : (massiveSample 0 hm y (0 + (n : ℝ) * (24 / m))).A 0 -
          (massiveSample 0 hm y (0 + (n : ℝ) * (24 / m))).A 1 =
          YMMassGap.Periods.loss (massiveOSModel 0 m hm).toSector y (24 / m)
            (0 + (n : ℝ) * (24 / m)) := by
        rw [hloss]
        change (‖y 0‖ ^ 2 + (Real.exp (-8) ^ 3) ^ 0 * (‖y 1‖ ^ 2 * Real.exp (-m * (0 + (n : ℝ) * (24 / m))))) -
            (‖y 0‖ ^ 2 + (Real.exp (-8) ^ 3) ^ 1 * (‖y 1‖ ^ 2 * Real.exp (-m * (0 + (n : ℝ) * (24 / m))))) = _
        rw [pow_zero, pow_one, hq3]
        ring
      exact tendsto_const_nhds.congr fun _ => hA.symm
    · have hA : (massiveSample 0 hm y (0 + (n : ℝ) * (24 / m))).A 1 -
          (massiveSample 0 hm y (0 + (n : ℝ) * (24 / m))).A 2 =
          YMMassGap.Periods.loss (massiveOSModel 0 m hm).toSector y (24 / m)
            (0 + ((n + 1 : ℕ) : ℝ) * (24 / m)) := by
        rw [hloss]
        change (‖y 0‖ ^ 2 + (Real.exp (-8) ^ 3) ^ 1 * (‖y 1‖ ^ 2 * Real.exp (-m * (0 + (n : ℝ) * (24 / m))))) -
            (‖y 0‖ ^ 2 + (Real.exp (-8) ^ 3) ^ 2 * (‖y 1‖ ^ 2 * Real.exp (-m * (0 + (n : ℝ) * (24 / m))))) = _
        have hstep : Real.exp (-m * (0 + ((n + 1 : ℕ) : ℝ) * (24 / m))) =
            Real.exp (-24) * Real.exp (-m * (0 + (n : ℝ) * (24 / m))) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          field_simp [hm.ne']
          ring
        rw [pow_one, pow_two, hq3, hstep]
        ring
      exact tendsto_const_nhds.congr fun _ => hA.symm
  have hdense : Dense (Submodule.span ℂ (Set.univ : Set (ModelSpace 0)) : Set (ModelSpace 0)) := by
    rw [Submodule.span_univ]
    exact dense_univ
  have : (Measure.dirac ()).IsOpenPosMeasure := dirac_unit_isOpenPosMeasure
  have hgap : (massiveOSModel 0 m hm).toSector.OpenGap (Real.log (125 / 98) / (24 / m)) :=
    YMMassGap.Periods.selected_gap (massiveOSModel 0 m hm).toSector hdense hh fun y _ => hsel y
  have hpos : 0 < Real.log (125 / 98) / (24 / m) :=
    div_pos (Real.log_pos (by norm_num)) hh
  have hle : Real.log (125 / 98) / (24 / m) ≤ m :=
    (massiveOSModel_openGap_iff 0 hm hpos).mp hgap
  exact ⟨hsel, hgap, hle⟩

end MassiveTori

section SU2Witnesses

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group

local instance borelSU2 : MeasurableSpace su2Gauge.G := borel su2Gauge.G
local instance borelSpaceSU2 : BorelSpace su2Gauge.G := ⟨rfl⟩

lemma table_action_none_eq_zero (a b c t : ℕ) :
    Torus.table (Torus.Action.none su2Gauge.G) (Torus.haar su2Gauge.G) a b c t = 0 := by
  unfold Torus.table Torus.torus Torus.part
  have he : ∀ U, Torus.energy (Torus.Action.none su2Gauge.G) (Torus.shift (2 * a) (2 * b) (2 * c) (2 * t)) U = 0 :=
    fun U => Torus.energy_none _ U
  simp [he]

def su2StrongCouplingCutoff (τ : ℝ) (hτ : 0 < τ) : Torus.Cutoff (Torus.haar su2Gauge.G) where
  A := Torus.Action.none su2Gauge.G
  t := 3
  n := 9
  a := τ / 6
  ha := div_pos hτ (by norm_num)
  ht := le_rfl
  hn := by decide
  test := by
    unfold RigidityStep.Test
    rw [table_action_none_eq_zero, table_action_none_eq_zero]
    norm_num

def su2StrongCouplingCubes : Torus.Cubes (Torus.haar su2Gauge.G) 0 0 where
  A _ := Torus.Action.none su2Gauge.G
  p i := mkSymmetricPlan (10 * (i + 1)) 3 3 1 le_rfl le_rfl Nat.zero_lt_one (by omega)
  B _ := Insertion.zero su2Gauge.G _
  test _ := by
    unfold RigidityStep.Test
    rw [table_action_none_eq_zero, table_action_none_eq_zero]
    norm_num
  large := by
    have hlin : Tendsto (fun i : ℕ => ((i : ℝ) + 1) * (20 / 18 : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const (by norm_num)
    refine hlin.congr fun i => ?_
    simp only [mkSymmetricPlan]
    push_cast
    ring
  bound := 0
  fourfold i k _ := by
    rw [Insertion.fourfold_zero]
  first := by
    have h0 (i : ℕ) :
        (Insertion.zero su2Gauge.G (2 * (10 * (i + 1)))).reading (Torus.haar su2Gauge.G)
          (Torus.Action.none su2Gauge.G) 1 (2 * (10 * (i + 1)) - 1) -
        (Insertion.zero su2Gauge.G (2 * (10 * (i + 1)))).reading (Torus.haar su2Gauge.G)
          (Torus.Action.none su2Gauge.G) (1 + 3) (2 * (10 * (i + 1)) - 1 - 3) = 0 := by
      have hz (s e : ℕ) :
          (Insertion.zero su2Gauge.G (2 * (10 * (i + 1)))).reading (Torus.haar su2Gauge.G)
            (Torus.Action.none su2Gauge.G) s e = 0 := by
        rw [← Insertion.reading₂_self_re, Insertion.reading₂_zero_left]
        simp
      rw [hz, hz, sub_self]
    simpa only [mkSymmetricPlan, h0] using (tendsto_const_nhds (x := (0 : ℝ)))
  second := by
    have h0 (i : ℕ) :
        (Insertion.zero su2Gauge.G (2 * (10 * (i + 1)))).reading (Torus.haar su2Gauge.G)
          (Torus.Action.none su2Gauge.G) (1 + 3) (2 * (10 * (i + 1)) - 1 - 3) -
        (Insertion.zero su2Gauge.G (2 * (10 * (i + 1)))).reading (Torus.haar su2Gauge.G)
          (Torus.Action.none su2Gauge.G) (1 + 2 * 3) (2 * (10 * (i + 1)) - 1 - 2 * 3) = 0 := by
      have hz (s e : ℕ) :
          (Insertion.zero su2Gauge.G (2 * (10 * (i + 1)))).reading (Torus.haar su2Gauge.G)
            (Torus.Action.none su2Gauge.G) s e = 0 := by
        rw [← Insertion.reading₂_self_re, Insertion.reading₂_zero_left]
        simp
      rw [hz, hz, sub_self]
    simpa only [mkSymmetricPlan, h0] using (tendsto_const_nhds (x := (0 : ℝ)))

def su2StrongCouplingMatch {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    Torus.Match (massiveOSModel 0 m hm).toSector
      {(massiveOSModel 0 m hm).Ω}
      (fun _ => su2StrongCouplingCutoff τ hτ) 0 τ where
  start := le_rfl
  time := hτ
  duration := by
    have h : (su2StrongCouplingCutoff τ hτ).a * (2 * ((su2StrongCouplingCutoff τ hτ).t : ℝ)) = τ := by
      simp [su2StrongCouplingCutoff]
      ring
    simpa only [h] using (tendsto_const_nhds (x := τ))
  probe _ _ := Probe.zero (su2StrongCouplingCutoff τ hτ)
  first y hy := by
    rw [Set.mem_singleton_iff] at hy
    subst hy
    have hloss0 : YMMassGap.Periods.loss (massiveOSModel 0 m hm).toSector
        (massiveOSModel 0 m hm).Ω (2 * τ) 0 = 0 := by
      have hΩ : (massiveOSModel 0 m hm).Ω = (massiveOSModel 0 m hm).toSector.Ω := rfl
      unfold YMMassGap.Periods.loss YMMassGap.SelfRotor.diag
      rw [hΩ, (massiveOSModel 0 m hm).toSector.t_vac le_rfl,
        (massiveOSModel 0 m hm).toSector.t_vac (by linarith)]
      ring
    have hd0 : (Probe.zero (su2StrongCouplingCutoff τ hτ)).diff 0 = 0 := by
      unfold Torus.Cutoff.Probe.diff
      rw [← Probe.read₂_self_re, ← Probe.read₂_self_re,
        Probe.read₂_zero_left, Probe.read₂_zero_left]
      simp
    simp only [hloss0, hd0]
    exact tendsto_const_nhds
  second y hy := by
    rw [Set.mem_singleton_iff] at hy
    subst hy
    have hloss0 : YMMassGap.Periods.loss (massiveOSModel 0 m hm).toSector
        (massiveOSModel 0 m hm).Ω (2 * τ) (0 + 2 * τ) = 0 := by
      have hΩ : (massiveOSModel 0 m hm).Ω = (massiveOSModel 0 m hm).toSector.Ω := rfl
      unfold YMMassGap.Periods.loss YMMassGap.SelfRotor.diag
      rw [hΩ, (massiveOSModel 0 m hm).toSector.t_vac (by linarith),
        (massiveOSModel 0 m hm).toSector.t_vac (by linarith)]
      ring
    have hd1 : (Probe.zero (su2StrongCouplingCutoff τ hτ)).diff 1 = 0 := by
      unfold Torus.Cutoff.Probe.diff
      rw [← Probe.read₂_self_re, ← Probe.read₂_self_re,
        Probe.read₂_zero_left, Probe.read₂_zero_left]
      simp
    simp only [hloss0, hd1]
    exact tendsto_const_nhds

theorem su2_algebraic_components_nonvacuous :
    Nonempty Gauge ∧
    (∃ d j, (canonicalOutput su2Gauge d j).dim = d) ∧
    (∀ i j, (Assembly.belinfantePlusTrace su2Gauge 1 i j).dim ≤ 4) ∧
    (∀ i j, Assembly.belinfantePlusTrace su2Gauge 1 i j =
      Assembly.belinfantePlusTrace su2Gauge 1 j i) ∧
    Nonempty ContinuumTarget.Cutoff ∧
    (∃ f h : ContinuumTarget.Test, HasCompactSupport f ∧ HasCompactSupport h ∧ Spacelike f h ∧
      Stress.leading su2Gauge f h ≠ 0) := by
  refine ⟨nonempty_gauge, ?_, (belinfante_stress_axioms su2Gauge 1).1,
    (belinfante_stress_axioms su2Gauge 1).2.1, nonempty_cutoff,
    exists_spacelike_leading_ne_zero su2Gauge⟩
  obtain ⟨c, hc⟩ := canonicalOutput_span su2Gauge su2Gauge.identity
  have hpos : 0 < canonicalCount su2Gauge 0 := by
    by_contra h0
    have hzero : canonicalCount su2Gauge 0 = 0 := Nat.eq_zero_of_not_pos h0
    have h1 := hc (fun _ _ => 0) contDiff_const 0
    simp only [Gauge.identity, zero_add, Finset.range_one, Finset.sum_singleton] at h1
    have hsum : (∑ j : Fin (canonicalCount su2Gauge 0),
        c 0 j * (canonicalOutput su2Gauge 0 j).val (su2Gauge.jet (fun _ _ => 0) 0)) = 0 :=
      Finset.sum_eq_zero fun j _ => by have hj := j.isLt; omega
    linarith
  exact ⟨0, ⟨0, hpos⟩, canonicalOutput_dim su2Gauge 0 ⟨0, hpos⟩⟩

end SU2Witnesses

end YMMassGap.ContinuumBridge.NonVacuity
