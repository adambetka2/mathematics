module

public import Gromov.Physics.Core.Green
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology RealInnerProductSpace
open Filter Topology Set MeasureTheory

namespace Gromov.Physics.Einstein.FlatCorrection

def flatMetric : Vec 3 → SMat 3 := fun _ => matOne 3

def zeroExtrinsic : Vec 3 → SMat 3 := fun _ _ _ => 0

lemma flatMetric_isMetric : IsMetric flatMetric := by
  refine ⟨contDiff_const, fun x => ⟨?_, ?_⟩⟩
  · intro i j
    simp only [flatMetric, matOne, Matrix.one_apply]
    by_cases h : i = j <;> simp [h, eq_comm]
  · intro v hv
    have hsum : ∑ i : Fin 3, ∑ j : Fin 3, v i * v j * flatMetric x i j = euclInner v v := by
      unfold euclInner flatMetric matOne
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.one_apply]
    rw [hsum]
    exact euclInner_self_pos hv

lemma zeroExtrinsic_contDiff : ContDiff ℝ ∞ zeroExtrinsic := contDiff_const

lemma zeroExtrinsic_symm (x : Vec 3) : IsSymm (zeroExtrinsic x) := fun _ _ => rfl

abbrev EuclVec := EuclideanSpace ℝ (Fin 3)

def toE3 : Vec 3 ≃L[ℝ] EuclVec := (EuclideanSpace.equiv (Fin 3) ℝ).symm

def ofE3 : EuclVec ≃L[ℝ] Vec 3 := EuclideanSpace.equiv (Fin 3) ℝ

@[simp] lemma toE3_apply (x : Vec 3) (i : Fin 3) : toE3 x i = x i := rfl
@[simp] lemma ofE3_apply (x : EuclVec) (i : Fin 3) : ofE3 x i = x i := rfl
@[simp] lemma ofE3_toE3 (x : Vec 3) : ofE3 (toE3 x) = x := rfl
@[simp] lemma toE3_ofE3 (x : EuclVec) : toE3 (ofE3 x) = x := rfl

def euclNormSq (x : Vec 3) : ℝ := ∑ i : Fin 3, (x i) ^ 2

def euclNorm (x : Vec 3) : ℝ := Real.sqrt (euclNormSq x)

lemma euclNormSq_eq_euclInner (x : Vec 3) : euclNormSq x = euclInner x x := by
  unfold euclNormSq euclInner
  exact Finset.sum_congr rfl fun i _ => by ring

lemma euclNormSq_nonneg (x : Vec 3) : 0 ≤ euclNormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma euclNorm_nonneg (x : Vec 3) : 0 ≤ euclNorm x := Real.sqrt_nonneg _

lemma euclNorm_sq (x : Vec 3) : (euclNorm x) ^ 2 = euclNormSq x :=
  Real.sq_sqrt (euclNormSq_nonneg x)

lemma norm_toE3_sq (x : Vec 3) : ‖toE3 x‖ ^ 2 = euclNormSq x := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  unfold euclNormSq
  exact Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]

lemma norm_toE3 (x : Vec 3) : ‖toE3 x‖ = euclNorm x := by
  rw [euclNorm, ← norm_toE3_sq, Real.sqrt_sq (norm_nonneg _)]

lemma coord_abs_le_euclNorm (x : Vec 3) (i : Fin 3) : |x i| ≤ euclNorm x := by
  rw [← norm_toE3]
  simpa using PiLp.norm_apply_le (toE3 x) i

lemma norm_le_euclNorm (x : Vec 3) : ‖x‖ ≤ euclNorm x := by
  rw [pi_norm_le_iff_of_nonneg (euclNorm_nonneg x)]
  intro i
  simpa [Real.norm_eq_abs] using coord_abs_le_euclNorm x i

lemma euclNorm_le_sqrt3_norm (x : Vec 3) : euclNorm x ≤ Real.sqrt 3 * ‖x‖ := by
  rw [euclNorm, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  apply Real.sqrt_le_sqrt
  have hle : ∀ i : Fin 3, (x i) ^ 2 ≤ ‖x‖ ^ 2 := fun i => by
    have h := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at h
    nlinarith [abs_nonneg (x i), sq_abs (x i)]
  calc
    euclNormSq x = ∑ i : Fin 3, (x i) ^ 2 := rfl
    _ ≤ ∑ _i : Fin 3, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => hle i
    _ = 3 * ‖x‖ ^ 2 := by simp

lemma euclNormSq_contDiff : ContDiff ℝ ∞ euclNormSq :=
  ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).pow 2

lemma euclNormSq_continuous : Continuous euclNormSq := euclNormSq_contDiff.continuous

def unitBall : Set (Vec 3) := { x : Vec 3 | euclNormSq x < 1 }

def openBallE (r : ℝ) : Set (Vec 3) := { x : Vec 3 | euclNorm x < r }

def closedBallE (r : ℝ) : Set (Vec 3) := { x : Vec 3 | euclNorm x ≤ r }

lemma mem_unitBall_iff (x : Vec 3) : x ∈ unitBall ↔ euclNormSq x < 1 := Iff.rfl

lemma mem_unitBall_iff_euclNorm (x : Vec 3) : x ∈ unitBall ↔ euclNorm x < 1 := by
  rw [mem_unitBall_iff]
  constructor
  · intro hx
    rw [euclNorm]
    exact (Real.sqrt_lt' one_pos).mpr (by simpa using hx)
  · intro hx
    have h2 : (euclNorm x) ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [euclNorm_nonneg x]) hx
    simpa [euclNorm_sq] using h2

lemma mem_unitBall_iff_toE3 (x : Vec 3) :
    x ∈ unitBall ↔ toE3 x ∈ Metric.ball (0 : EuclVec) 1 := by
  rw [Metric.mem_ball, dist_zero_right, norm_toE3, mem_unitBall_iff_euclNorm]

lemma unitBall_eq_preimage_ball :
    unitBall = toE3 ⁻¹' Metric.ball (0 : EuclVec) 1 := by
  ext x; exact mem_unitBall_iff_toE3 x

lemma closedBallE_eq_preimage (r : ℝ) :
    closedBallE r = toE3 ⁻¹' Metric.closedBall (0 : EuclVec) r := by
  ext x
  simp [closedBallE, Metric.mem_closedBall, dist_zero_right, norm_toE3]

lemma openBallE_eq_preimage (r : ℝ) :
    openBallE r = toE3 ⁻¹' Metric.ball (0 : EuclVec) r := by
  ext x
  simp [openBallE, Metric.mem_ball, dist_zero_right, norm_toE3]

lemma unitBall_isOpen : IsOpen unitBall := by
  rw [unitBall_eq_preimage_ball]
  exact Metric.isOpen_ball.preimage toE3.continuous

lemma unitBall_measurableSet : MeasurableSet unitBall := unitBall_isOpen.measurableSet

lemma unitBall_convex : Convex ℝ unitBall := by
  rw [unitBall_eq_preimage_ball]
  exact (convex_ball (0 : EuclVec) 1).linear_preimage toE3.toLinearMap

lemma closedBallE_isCompact (r : ℝ) : IsCompact (closedBallE r) := by
  have heq : closedBallE r = ofE3 '' Metric.closedBall (0 : EuclVec) r := by
    ext x
    simp only [closedBallE_eq_preimage, mem_preimage, mem_image]
    constructor
    · intro hx; exact ⟨toE3 x, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  rw [heq]
  exact (isCompact_closedBall (0 : EuclVec) r).image ofE3.continuous

lemma unitBall_subset_closedBallE_one : unitBall ⊆ closedBallE 1 := fun x hx =>
  le_of_lt ((mem_unitBall_iff_euclNorm x).mp hx)

lemma closedBallE_subset_unitBall {r : ℝ} (hr : r < 1) : closedBallE r ⊆ unitBall := fun x hx =>
  (mem_unitBall_iff_euclNorm x).mpr (lt_of_le_of_lt hx hr)

lemma toE3_measurePreserving : MeasurePreserving toE3 volume volume := by
  simpa [toE3, EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv] using
    PiLp.volume_preserving_toLp (Fin 3)

lemma ofE3_measurePreserving : MeasurePreserving ofE3 volume volume := by
  simpa [ofE3, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using
    PiLp.volume_preserving_ofLp (Fin 3)

lemma unitBall_volume_pos : 0 < volume unitBall := by
  rw [unitBall_eq_preimage_ball, toE3_measurePreserving.measure_preimage
    Metric.isOpen_ball.measurableSet.nullMeasurableSet]
  exact Metric.measure_ball_pos volume 0 one_pos

lemma unitBall_volume_lt_top : volume unitBall < ⊤ := by
  rw [unitBall_eq_preimage_ball, toE3_measurePreserving.measure_preimage
    Metric.isOpen_ball.measurableSet.nullMeasurableSet]
  exact measure_ball_lt_top

instance : IsFiniteMeasure (volume.restrict unitBall) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact unitBall_volume_lt_top⟩

@[ext]
structure Sym2Tensor where
  val : SMat 3
  symm : IsSymm val

namespace Sym2Tensor

instance : Zero Sym2Tensor := ⟨⟨0, fun _ _ => rfl⟩⟩
instance : Add Sym2Tensor := ⟨fun A B => ⟨A.val + B.val, fun i j => by simp [A.symm i j, B.symm i j]⟩⟩
instance : Neg Sym2Tensor := ⟨fun A => ⟨-A.val, fun i j => by simp [A.symm i j]⟩⟩
instance : Sub Sym2Tensor := ⟨fun A B => ⟨A.val - B.val, fun i j => by simp [A.symm i j, B.symm i j]⟩⟩
instance : SMul ℝ Sym2Tensor := ⟨fun c A => ⟨c • A.val, fun i j => by simp [A.symm i j]⟩⟩

@[simp] lemma zero_val (i j : Fin 3) : (0 : Sym2Tensor).val i j = 0 := rfl
@[simp] lemma add_val (A B : Sym2Tensor) (i j : Fin 3) : (A + B).val i j = A.val i j + B.val i j := rfl
@[simp] lemma neg_val (A : Sym2Tensor) (i j : Fin 3) : (-A).val i j = -A.val i j := rfl
@[simp] lemma sub_val (A B : Sym2Tensor) (i j : Fin 3) : (A - B).val i j = A.val i j - B.val i j := rfl
@[simp] lemma smul_val (c : ℝ) (A : Sym2Tensor) (i j : Fin 3) : (c • A).val i j = c * A.val i j := rfl

instance : AddCommGroup Sym2Tensor where
  add_assoc A B C := by ext i j; simp [add_assoc]
  zero_add A := by ext i j; simp
  add_zero A := by ext i j; simp
  add_comm A B := by ext i j; simp [add_comm]
  neg_add_cancel A := by ext i j; simp
  sub_eq_add_neg A B := by ext i j; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ Sym2Tensor where
  one_smul A := by ext i j; simp
  mul_smul a b A := by ext i j; simp [mul_assoc]
  smul_zero a := by ext i j; simp
  smul_add a A B := by ext i j; simp [mul_add]
  add_smul a b A := by ext i j; simp [add_mul]
  zero_smul A := by ext i j; simp

@[instance_reducible]
def innerCore : InnerProductSpace.Core ℝ Sym2Tensor where
  inner A B := ∑ i : Fin 3, ∑ j : Fin 3, A.val i j * B.val i j
  conj_inner_symm A B := by
    simp only [starRingEnd_apply, star_trivial]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  re_inner_nonneg A := by
    simp only [RCLike.re_to_real]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  definite A hA := by
    ext i j
    have hi : ∑ j' : Fin 3, A.val i j' * A.val i j' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => mul_self_nonneg _).mp hA i (Finset.mem_univ i)
    have hij : A.val i j * A.val i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg _).mp hi j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hij
  add_left A B C := by
    simp only [add_val, add_mul, Finset.sum_add_distrib]
  smul_left A B r := by
    simp only [starRingEnd_apply, star_trivial, smul_val, mul_assoc, Finset.mul_sum]

instance : NormedAddCommGroup Sym2Tensor := innerCore.toNormedAddCommGroup
instance : InnerProductSpace ℝ Sym2Tensor := InnerProductSpace.ofCore innerCore.toCore

lemma inner_def (A B : Sym2Tensor) :
    ⟪A, B⟫ = ∑ i : Fin 3, ∑ j : Fin 3, A.val i j * B.val i j := rfl

lemma norm_sq_eq (A : Sym2Tensor) :
    ‖A‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, (A.val i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma entry_abs_le_norm (A : Sym2Tensor) (i j : Fin 3) : |A.val i j| ≤ ‖A‖ := by
  have h1 : (A.val i j) ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [norm_sq_eq]
    calc
      (A.val i j) ^ 2 ≤ ∑ j' : Fin 3, (A.val i j') ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i' : Fin 3, ∑ j' : Fin 3, (A.val i' j') ^ 2 :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin 3, (A.val i' j') ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [sq_abs (A.val i j), abs_nonneg (A.val i j), norm_nonneg A]

def toE6 : Sym2Tensor ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6) := by
  let fwd : Sym2Tensor →ₗ[ℝ] EuclideanSpace ℝ (Fin 6) :=
    { toFun := fun A => WithLp.toLp 2 ![A.val 0 0, A.val 1 1, A.val 2 2,
          Real.sqrt 2 * A.val 0 1, Real.sqrt 2 * A.val 0 2, Real.sqrt 2 * A.val 1 2]
      map_add' := fun A B => by
        ext k; fin_cases k <;> simp [mul_add]
      map_smul' := fun c A => by
        ext k; fin_cases k <;> simp <;> ring }
  let inv : EuclideanSpace ℝ (Fin 6) →ₗ[ℝ] Sym2Tensor :=
    { toFun := fun v =>
        ⟨fun i j => match i, j with
          | 0, 0 => v 0
          | 1, 1 => v 1
          | 2, 2 => v 2
          | 0, 1 => v 3 / Real.sqrt 2
          | 1, 0 => v 3 / Real.sqrt 2
          | 0, 2 => v 4 / Real.sqrt 2
          | 2, 0 => v 4 / Real.sqrt 2
          | 1, 2 => v 5 / Real.sqrt 2
          | 2, 1 => v 5 / Real.sqrt 2,
         fun i j => by fin_cases i <;> fin_cases j <;> rfl⟩
      map_add' := fun u v => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [add_div]
      map_smul' := fun c v => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [mul_div_assoc] }
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let eqv : Sym2Tensor ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 6) :=
    LinearEquiv.ofLinearMap fwd inv
      (LinearMap.ext fun v => by
        ext k
        fin_cases k <;> simp [fwd, inv, mul_div_cancel₀ _ hsqrt2])
      (LinearMap.ext fun A => by
        ext i j
        have h01 := A.symm 0 1
        have h02 := A.symm 0 2
        have h12 := A.symm 1 2
        fin_cases i <;> fin_cases j <;> simp [fwd, inv, mul_div_cancel_left₀ _ hsqrt2, h01, h02, h12])
  refine { eqv with norm_map' := fun A => ?_ }
  have h1 : ‖fwd A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), norm_sq_eq]
    have h01 := A.symm 0 1
    have h02 := A.symm 0 2
    have h12 := A.symm 1 2
    simp only [Fin.sum_univ_three, Fin.sum_univ_six, Real.norm_eq_abs, sq_abs]
    change (A.val 0 0) ^ 2 + (A.val 1 1) ^ 2 + (A.val 2 2) ^ 2 +
        (Real.sqrt 2 * A.val 0 1) ^ 2 + (Real.sqrt 2 * A.val 0 2) ^ 2 +
        (Real.sqrt 2 * A.val 1 2) ^ 2 = _
    simp only [mul_pow, hsq2, ← h01, ← h02, ← h12]
    ring
  change ‖fwd A‖ = ‖A‖
  nlinarith [norm_nonneg (fwd A), norm_nonneg A]

instance : FiniteDimensional ℝ Sym2Tensor :=
  toE6.symm.toLinearEquiv.finiteDimensional

instance : CompleteSpace Sym2Tensor :=
  FiniteDimensional.completeSpace ℝ Sym2Tensor

instance : SecondCountableTopology Sym2Tensor :=
  toE6.toHomeomorph.secondCountableTopology

instance : ProperSpace Sym2Tensor :=
  FiniteDimensional.proper ℝ Sym2Tensor

instance : MeasurableSpace Sym2Tensor := borel Sym2Tensor
instance : BorelSpace Sym2Tensor := ⟨rfl⟩

lemma finrank_eq : Module.finrank ℝ Sym2Tensor = 6 := by
  rw [toE6.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

def entryCLM (i j : Fin 3) : Sym2Tensor →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A => A.val i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun A => by simpa [Real.norm_eq_abs] using entry_abs_le_norm A i j)

@[simp] lemma entryCLM_apply (i j : Fin 3) (A : Sym2Tensor) : entryCLM i j A = A.val i j := rfl

def toSMatCLM : Sym2Tensor →L[ℝ] SMat 3 :=
  LinearMap.mkContinuous
    { toFun := Sym2Tensor.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun A => by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg A)]
      intro i
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg A)]
      intro j
      simpa [Real.norm_eq_abs] using entry_abs_le_norm A i j)

@[simp] lemma toSMatCLM_apply (A : Sym2Tensor) : toSMatCLM A = A.val := rfl

def symPartCLM : SMat 3 →L[ℝ] Sym2Tensor :=
  let L : SMat 3 →ₗ[ℝ] Sym2Tensor :=
    { toFun := fun A => ⟨fun i j => (1 / 2 : ℝ) * (A i j + A j i), fun i j => by ring⟩
      map_add' := fun A B => by ext i j; simp; ring
      map_smul' := fun c A => by ext i j; simp; ring }
  L.mkContinuous 3 (fun A => by
    have hle : ∀ i j : Fin 3, ((1 / 2 : ℝ) * (A i j + A j i)) ^ 2 ≤ ‖A‖ ^ 2 := fun i j => by
      have h1 : |A i j| ≤ ‖A‖ := by
        have := (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)
        simpa [Real.norm_eq_abs] using this
      have h2 : |A j i| ≤ ‖A‖ := by
        have := (norm_le_pi_norm (A j) i).trans (norm_le_pi_norm A j)
        simpa [Real.norm_eq_abs] using this
      have h3 : |(1 / 2 : ℝ) * (A i j + A j i)| ≤ ‖A‖ := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith [abs_add_le (A i j) (A j i)]
      have h3sq := sq_le_sq' (by linarith [abs_nonneg ((1 / 2 : ℝ) * (A i j + A j i)), norm_nonneg A]) h3
      rwa [sq_abs] at h3sq
    have hsq : ‖L A‖ ^ 2 ≤ (3 * ‖A‖) ^ 2 := by
      rw [norm_sq_eq]
      calc
        ∑ i : Fin 3, ∑ j : Fin 3, ((1 / 2 : ℝ) * (A i j + A j i)) ^ 2
            ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ‖A‖ ^ 2 :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j
        _ = (3 * ‖A‖) ^ 2 := by simp; ring
    nlinarith [norm_nonneg A, norm_nonneg (L A)])

@[simp] lemma symPartCLM_toSMatCLM (A : Sym2Tensor) : symPartCLM (toSMatCLM A) = A := by
  ext i j
  change (1 / 2 : ℝ) * (A.val i j + A.val j i) = A.val i j
  rw [A.symm j i]; ring

def trCLM : Sym2Tensor →L[ℝ] ℝ := ∑ i : Fin 3, entryCLM i i

@[simp] lemma trCLM_apply (A : Sym2Tensor) : trCLM A = ∑ i : Fin 3, A.val i i := by
  simp [trCLM]

def idTensor : Sym2Tensor := ⟨matOne 3, fun i j => by
  simp only [matOne, Matrix.one_apply]; by_cases h : i = j <;> simp [h, eq_comm]⟩

@[simp] lemma idTensor_val (i j : Fin 3) : idTensor.val i j = if i = j then 1 else 0 := by
  simp [idTensor, matOne, Matrix.one_apply]

end Sym2Tensor

abbrev L2R3 (V : Type*) [NormedAddCommGroup V] := Lp V 2 (volume : Measure (Vec 3))

abbrev L2B (V : Type*) [NormedAddCommGroup V] := Lp V 2 (volume.restrict unitBall)

section L2Basic

variable {V : Type*} [NormedAddCommGroup V]

def SupportedInB (u : L2R3 V) : Prop :=
  ∀ᵐ x ∂(volume : Measure (Vec 3)), x ∉ unitBall → u x = 0

lemma supportedInB_zero : SupportedInB (0 : L2R3 V) := by
  filter_upwards [Lp.coeFn_zero V 2 (volume : Measure (Vec 3))] with x hx _
  exact hx

lemma SupportedInB.add {u v : L2R3 V} (hu : SupportedInB u) (hv : SupportedInB v) :
    SupportedInB (u + v) := by
  filter_upwards [hu, hv, Lp.coeFn_add u v] with x hxu hxv hadd hx
  rw [hadd, Pi.add_apply, hxu hx, hxv hx, add_zero]

lemma SupportedInB.neg {u : L2R3 V} (hu : SupportedInB u) : SupportedInB (-u) := by
  filter_upwards [hu, Lp.coeFn_neg u] with x hxu hneg hx
  rw [hneg, Pi.neg_apply, hxu hx, neg_zero]

lemma SupportedInB.sub {u v : L2R3 V} (hu : SupportedInB u) (hv : SupportedInB v) :
    SupportedInB (u - v) := by
  simpa [sub_eq_add_neg] using hu.add hv.neg

lemma isClosed_supportedInB : IsClosed { u : L2R3 V | SupportedInB u } := by
  rw [isClosed_iff_frequently]
  intro u hu
  have hzero : ∀ ε > (0 : ℝ), ∫⁻ x in unitBallᶜ, ‖u x‖ₑ ^ (2 : ℝ) ∂volume ≤ ENNReal.ofReal (ε ^ 2) := by
    intro ε hε
    obtain ⟨v, hv_supp, hv_dist⟩ := (hu.and_eventually (Metric.ball_mem_nhds u hε)).exists
    have hdiff : ∀ᵐ x ∂(volume.restrict unitBallᶜ), u x = (u - v) x := by
      rw [ae_restrict_iff' unitBall_measurableSet.compl]
      filter_upwards [hv_supp, Lp.coeFn_sub u v] with x hxv hsub hx
      rw [hsub, Pi.sub_apply, hxv hx, sub_zero]
    have hnorm : ‖u - v‖ < ε := by simpa [dist_eq_norm, norm_sub_rev] using hv_dist
    have heLp : eLpNorm (u - v) 2 volume ≤ ENNReal.ofReal ε := by
      rw [Lp.norm_def] at hnorm
      have hne : eLpNorm (u - v) 2 volume ≠ ⊤ := Lp.eLpNorm_ne_top (u - v)
      exact (ENNReal.le_ofReal_iff_toReal_le hne hε.le).mpr hnorm.le
    calc
      ∫⁻ x in unitBallᶜ, ‖u x‖ₑ ^ (2 : ℝ) ∂volume
          = ∫⁻ x in unitBallᶜ, ‖(u - v) x‖ₑ ^ (2 : ℝ) ∂volume :=
            lintegral_congr_ae (hdiff.mono fun x hx => by dsimp only; rw [hx])
      _ ≤ ∫⁻ x, ‖(u - v) x‖ₑ ^ (2 : ℝ) ∂volume :=
            setLIntegral_le_lintegral unitBallᶜ _
      _ = (eLpNorm (u - v) 2 volume) ^ (2 : ℝ) := by
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
              (Lp.aestronglyMeasurable (u - v))]
            simp only [ENNReal.toReal_ofNat, one_div]
            rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
      _ ≤ (ENNReal.ofReal ε) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow heLp (by norm_num)
      _ = ENNReal.ofReal (ε ^ 2) := by
            rw [← Real.rpow_two ε, ENNReal.ofReal_rpow_of_nonneg hε.le (by norm_num)]
  have hlint0 : ∫⁻ x in unitBallᶜ, ‖u x‖ₑ ^ (2 : ℝ) ∂volume = 0 := by
    refine le_antisymm ?_ bot_le
    by_contra hpos
    push Not at hpos
    have hlt : ∫⁻ x in unitBallᶜ, ‖u x‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
      calc
        ∫⁻ x in unitBallᶜ, ‖u x‖ₑ ^ (2 : ℝ) ∂volume ≤ ENNReal.ofReal (1 ^ 2) := hzero 1 one_pos
        _ < ⊤ := ENNReal.ofReal_lt_top
    set val := (∫⁻ x in unitBallᶜ, ‖u x‖ₑ ^ (2 : ℝ) ∂volume).toReal
    have hval_pos : 0 < val := ENNReal.toReal_pos hpos.ne' hlt.ne
    set ε := Real.sqrt (val / 2)
    have hε : 0 < ε := Real.sqrt_pos.mpr (half_pos hval_pos)
    have hle := hzero ε hε
    have hle' : val ≤ ε ^ 2 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at this
    rw [Real.sq_sqrt (half_pos hval_pos).le] at hle'
    linarith
  have hae0 : ∀ᵐ x ∂(volume.restrict unitBallᶜ), ‖u x‖ₑ ^ (2 : ℝ) = 0 :=
    (lintegral_eq_zero_iff' ((Lp.aestronglyMeasurable u).restrict.eNorm.pow_const 2)).mp hlint0
  rw [ae_restrict_iff' unitBall_measurableSet.compl] at hae0
  filter_upwards [hae0] with x hx hmem
  have hpow : ‖u x‖ₑ ^ (2 : ℝ) = 0 := hx hmem
  have hne : ‖u x‖ₑ = 0 := by
    by_contra h
    have : ‖u x‖ₑ ^ (2 : ℝ) ≠ 0 :=
      (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr h) (by norm_num)).ne'
    exact this hpow
  exact eNorm_eq_zero.mp hne

lemma integrable_of_L2B (f : L2B V) : Integrable (f : Vec 3 → V) (volume.restrict unitBall) :=
  (Lp.memLp f).integrable one_le_two

lemma memLp_zeroExt (f : L2B V) : MemLp (unitBall.indicator (f : Vec 3 → V)) 2 volume :=
  (memLp_indicator_iff_restrict unitBall_measurableSet.nullMeasurableSet).mpr (Lp.memLp f)

lemma memLp_restrictB (u : L2R3 V) : MemLp (u : Vec 3 → V) 2 (volume.restrict unitBall) :=
  (Lp.memLp u).restrict unitBall

end L2Basic

section L2NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma SupportedInB.smul {u : L2R3 V} (c : ℝ) (hu : SupportedInB u) :
    SupportedInB (c • u) := by
  filter_upwards [hu, Lp.coeFn_smul c u] with x hxu hsmul hx
  rw [hsmul, Pi.smul_apply, hxu hx, smul_zero]

def zeroExt : L2B V →ₗᵢ[ℝ] L2R3 V where
  toFun f := (memLp_zeroExt f).toLp (unitBall.indicator f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_zeroExt (f + g)),
      Lp.coeFn_add ((memLp_zeroExt f).toLp _) ((memLp_zeroExt g).toLp _),
      MemLp.coeFn_toLp (memLp_zeroExt f), MemLp.coeFn_toLp (memLp_zeroExt g),
      (ae_restrict_iff' unitBall_measurableSet).mp (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    by_cases hx : x ∈ unitBall
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, h5 hx, Pi.add_apply]
    · simp [Set.indicator_of_notMem hx]
  map_smul' c f := by
    apply Lp.ext
    simp only [RingHom.id_apply]
    filter_upwards [MemLp.coeFn_toLp (memLp_zeroExt (c • f)),
      Lp.coeFn_smul c ((memLp_zeroExt f).toLp _),
      MemLp.coeFn_toLp (memLp_zeroExt f),
      (ae_restrict_iff' unitBall_measurableSet).mp (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3]
    by_cases hx : x ∈ unitBall
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h4 hx, Pi.smul_apply]
    · simp [Set.indicator_of_notMem hx]
  norm_map' f := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    change eLpNorm ((memLp_zeroExt f).toLp (unitBall.indicator f)) 2 volume = _
    rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_zeroExt f))]
    exact eLpNorm_indicator_eq_eLpNorm_restrict unitBall_measurableSet.nullMeasurableSet

lemma zeroExt_coeFn (f : L2B V) :
    (zeroExt f : Vec 3 → V) =ᵐ[volume] unitBall.indicator (f : Vec 3 → V) :=
  MemLp.coeFn_toLp (memLp_zeroExt f)

lemma zeroExt_supportedInB (f : L2B V) : SupportedInB (zeroExt f) := by
  filter_upwards [zeroExt_coeFn f] with x hx hmem
  rw [hx, Set.indicator_of_notMem hmem]

def restrictB : L2R3 V →L[ℝ] L2B V :=
  let L : L2R3 V →ₗ[ℝ] L2B V :=
    { toFun := fun u => (memLp_restrictB u).toLp u
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_restrictB (u + v)),
          Lp.coeFn_add ((memLp_restrictB u).toLp u) ((memLp_restrictB v).toLp v),
          MemLp.coeFn_toLp (memLp_restrictB u), MemLp.coeFn_toLp (memLp_restrictB v),
          ae_restrict_of_ae (s := unitBall) (Lp.coeFn_add u v)] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c u => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [MemLp.coeFn_toLp (memLp_restrictB (c • u)),
          Lp.coeFn_smul c ((memLp_restrictB u).toLp u),
          MemLp.coeFn_toLp (memLp_restrictB u),
          ae_restrict_of_ae (s := unitBall) (Lp.coeFn_smul c u)] with x h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
  L.mkContinuous 1 (fun u => by
    change ‖(memLp_restrictB u).toLp u‖ ≤ 1 * ‖u‖
    rw [one_mul, Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) ?_
    rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_restrictB u))]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self)

lemma restrictB_coeFn (u : L2R3 V) :
    (restrictB u : Vec 3 → V) =ᵐ[volume.restrict unitBall] (u : Vec 3 → V) :=
  MemLp.coeFn_toLp (memLp_restrictB u)

@[simp] lemma restrictB_zeroExt (f : L2B V) : restrictB (zeroExt f) = f := by
  apply Lp.ext
  have h1 := restrictB_coeFn (zeroExt f)
  have h2 := ae_restrict_of_ae (s := unitBall) (zeroExt_coeFn f)
  filter_upwards [h1, h2, ae_restrict_mem unitBall_measurableSet] with x hx1 hx2 hmem
  rw [hx1, hx2, Set.indicator_of_mem hmem]

lemma zeroExt_restrictB_of_supportedInB {u : L2R3 V} (hu : SupportedInB u) :
    zeroExt (restrictB u) = u := by
  apply Lp.ext
  have h1 := zeroExt_coeFn (restrictB u)
  have h2 := (ae_restrict_iff' unitBall_measurableSet).mp (restrictB_coeFn u)
  filter_upwards [h1, h2, hu] with x hx1 hx2 hsupp
  rw [hx1]
  by_cases hx : x ∈ unitBall
  · rw [Set.indicator_of_mem hx, hx2 hx]
  · rw [Set.indicator_of_notMem hx, (hsupp hx).symm]

lemma integrable_zeroExt (f : L2B V) : Integrable (zeroExt f : Vec 3 → V) volume := by
  rw [integrable_congr (zeroExt_coeFn f), integrable_indicator_iff unitBall_measurableSet]
  exact integrable_of_L2B f

lemma integral_zeroExt_eq [CompleteSpace V] (f : L2B V) :
    ∫ x : Vec 3, (zeroExt f : Vec 3 → V) x = ∫ x in unitBall, (f : Vec 3 → V) x := by
  rw [integral_congr_ae (zeroExt_coeFn f), integral_indicator unitBall_measurableSet]

def compL2R3 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : V →L[ℝ] W) : L2R3 V →L[ℝ] L2R3 W :=
  ContinuousLinearMap.compLpL 2 (volume : Measure (Vec 3)) A

lemma compL2R3_coeFn {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : V →L[ℝ] W) (u : L2R3 V) :
    (compL2R3 A u : Vec 3 → W) =ᵐ[volume] fun x => A (u x) :=
  ContinuousLinearMap.coeFn_compLpL A u

lemma compL2R3_supportedInB {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : V →L[ℝ] W) {u : L2R3 V} (hu : SupportedInB u) :
    SupportedInB (compL2R3 A u) := by
  filter_upwards [compL2R3_coeFn A u, hu] with x h1 h2 hx
  rw [h1, h2 hx, map_zero]

end L2NormedSpace

section WeakDeriv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def HasWeakDeriv (i : Fin 3) (u w : L2R3 V) : Prop :=
  ∀ φ : Vec 3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x : Vec 3, pderiv i φ x • (u : Vec 3 → V) x =
      - ∫ x : Vec 3, φ x • (w : Vec 3 → V) x

def HasWeakDeriv2 (i j : Fin 3) (u w : L2R3 V) : Prop :=
  ∀ φ : Vec 3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x : Vec 3, pderiv i (pderiv j φ) x • (u : Vec 3 → V) x =
      ∫ x : Vec 3, φ x • (w : Vec 3 → V) x

lemma integrable_smul_L2R3 {φ : Vec 3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (u : L2R3 V) : Integrable (fun x => φ x • (u : Vec 3 → V) x) volume := by
  have hφLp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  exact memLp_one_iff_integrable.mp (hφLp.smul (Lp.memLp u))

lemma hasWeakDeriv_zero (i : Fin 3) : HasWeakDeriv i (0 : L2R3 V) (0 : L2R3 V) := by
  intro φ _ _
  have h0 : ((0 : L2R3 V) : Vec 3 → V) =ᵐ[volume] fun _ => (0 : V) := Lp.coeFn_zero V 2 volume
  have hl : (fun x => pderiv i φ x • ((0 : L2R3 V) : Vec 3 → V) x) =ᵐ[volume] fun _ => (0 : V) :=
    h0.mono fun x hx => by dsimp only; rw [hx, smul_zero]
  have hr : (fun x => φ x • ((0 : L2R3 V) : Vec 3 → V) x) =ᵐ[volume] fun _ => (0 : V) :=
    h0.mono fun x hx => by dsimp only; rw [hx, smul_zero]
  rw [integral_congr_ae hl, integral_congr_ae hr, integral_zero, neg_zero]

lemma HasWeakDeriv.add {i : Fin 3} {u₁ u₂ w₁ w₂ : L2R3 V}
    (h1 : HasWeakDeriv i u₁ w₁) (h2 : HasWeakDeriv i u₂ w₂) :
    HasWeakDeriv i (u₁ + u₂) (w₁ + w₂) := by
  intro φ hφ hφc
  have hdp := pderiv_contDiff i hφ
  have hdpc := hasCompactSupport_pderiv i hφc
  have hl : (fun x => pderiv i φ x • ((u₁ + u₂ : L2R3 V) : Vec 3 → V) x) =ᵐ[volume]
      fun x => pderiv i φ x • (u₁ : Vec 3 → V) x + pderiv i φ x • (u₂ : Vec 3 → V) x :=
    (Lp.coeFn_add u₁ u₂).mono fun x hx => by dsimp only; rw [hx, Pi.add_apply, smul_add]
  have hr : (fun x => φ x • ((w₁ + w₂ : L2R3 V) : Vec 3 → V) x) =ᵐ[volume]
      fun x => φ x • (w₁ : Vec 3 → V) x + φ x • (w₂ : Vec 3 → V) x :=
    (Lp.coeFn_add w₁ w₂).mono fun x hx => by dsimp only; rw [hx, Pi.add_apply, smul_add]
  rw [integral_congr_ae hl, integral_add (integrable_smul_L2R3 hdp hdpc u₁) (integrable_smul_L2R3 hdp hdpc u₂),
      h1 φ hφ hφc, h2 φ hφ hφc,
      integral_congr_ae hr, integral_add (integrable_smul_L2R3 hφ hφc w₁) (integrable_smul_L2R3 hφ hφc w₂)]
  abel

lemma HasWeakDeriv.smul {i : Fin 3} {u w : L2R3 V} (c : ℝ) (h : HasWeakDeriv i u w) :
    HasWeakDeriv i (c • u) (c • w) := by
  intro φ hφ hφc
  have hl : (fun x => pderiv i φ x • ((c • u : L2R3 V) : Vec 3 → V) x) =ᵐ[volume]
      fun x => c • (pderiv i φ x • (u : Vec 3 → V) x) :=
    (Lp.coeFn_smul c u).mono fun x hx => by
      dsimp only; rw [hx, Pi.smul_apply, smul_comm (pderiv i φ x) c]
  have hr : (fun x => φ x • ((c • w : L2R3 V) : Vec 3 → V) x) =ᵐ[volume]
      fun x => c • (φ x • (w : Vec 3 → V) x) :=
    (Lp.coeFn_smul c w).mono fun x hx => by
      dsimp only; rw [hx, Pi.smul_apply, smul_comm (φ x) c]
  rw [integral_congr_ae hl, integral_smul, h φ hφ hφc,
      integral_congr_ae hr, integral_smul, smul_neg]

lemma HasWeakDeriv.neg {i : Fin 3} {u w : L2R3 V} (h : HasWeakDeriv i u w) :
    HasWeakDeriv i (-u) (-w) := by
  simpa using h.smul (-1 : ℝ)

lemma HasWeakDeriv.sub {i : Fin 3} {u₁ u₂ w₁ w₂ : L2R3 V}
    (h1 : HasWeakDeriv i u₁ w₁) (h2 : HasWeakDeriv i u₂ w₂) :
    HasWeakDeriv i (u₁ - u₂) (w₁ - w₂) := by
  simpa [sub_eq_add_neg] using h1.add h2.neg

lemma HasWeakDeriv.unique [CompleteSpace V] {i : Fin 3} {u w₁ w₂ : L2R3 V}
    (h1 : HasWeakDeriv i u w₁) (h2 : HasWeakDeriv i u w₂) : w₁ = w₂ := by
  have hdiff : ∀ φ : Vec 3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x : Vec 3, φ x • ((w₁ : Vec 3 → V) x - (w₂ : Vec 3 → V) x) = 0 := by
    intro φ hφ hφc
    simp_rw [smul_sub]
    rw [integral_sub (integrable_smul_L2R3 hφ hφc w₁) (integrable_smul_L2R3 hφ hφc w₂)]
    have heq := (h1 φ hφ hφc).symm.trans (h2 φ hφ hφc)
    have : ∫ x : Vec 3, φ x • (w₁ : Vec 3 → V) x = ∫ x : Vec 3, φ x • (w₂ : Vec 3 → V) x :=
      neg_inj.mp heq
    rw [this, sub_self]
  have hloc : LocallyIntegrable (fun x => (w₁ : Vec 3 → V) x - (w₂ : Vec 3 → V) x) volume :=
    ((Lp.memLp w₁).locallyIntegrable one_le_two).sub ((Lp.memLp w₂).locallyIntegrable one_le_two)
  have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc hdiff
  apply Lp.ext
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp hx

lemma HasWeakDeriv.comp_clm [CompleteSpace V]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (A : V →L[ℝ] W) {i : Fin 3} {u w : L2R3 V} (h : HasWeakDeriv i u w) :
    HasWeakDeriv i (compL2R3 A u) (compL2R3 A w) := by
  intro φ hφ hφc
  have hdp := pderiv_contDiff i hφ
  have hdpc := hasCompactSupport_pderiv i hφc
  have hl : (fun x => pderiv i φ x • (compL2R3 A u : Vec 3 → W) x) =ᵐ[volume]
      fun x => A (pderiv i φ x • (u : Vec 3 → V) x) :=
    (compL2R3_coeFn A u).mono fun x hx => by dsimp only at hx ⊢; rw [hx, map_smul]
  have hr : (fun x => A (φ x • (w : Vec 3 → V) x)) =ᵐ[volume]
      fun x => φ x • (compL2R3 A w : Vec 3 → W) x :=
    (compL2R3_coeFn A w).mono fun x hx => by dsimp only at hx ⊢; rw [hx, map_smul]
  calc
    ∫ x, pderiv i φ x • (compL2R3 A u : Vec 3 → W) x
        = ∫ x, A (pderiv i φ x • (u : Vec 3 → V) x) := integral_congr_ae hl
    _ = A (∫ x, pderiv i φ x • (u : Vec 3 → V) x) :=
          A.integral_comp_comm (integrable_smul_L2R3 hdp hdpc u)
    _ = A (- ∫ x, φ x • (w : Vec 3 → V) x) := by rw [h φ hφ hφc]
    _ = - A (∫ x, φ x • (w : Vec 3 → V) x) := map_neg A _
    _ = - ∫ x, A (φ x • (w : Vec 3 → V) x) := by
          rw [A.integral_comp_comm (integrable_smul_L2R3 hφ hφc w)]
    _ = - ∫ x, φ x • (compL2R3 A w : Vec 3 → W) x := by rw [integral_congr_ae hr]

lemma continuous_test_integral {φ : Vec 3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Continuous (fun u : L2R3 V => ∫ x : Vec 3, φ x • (u : Vec 3 → V) x) := by
  have hφLp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  let L : L2R3 V →ₗ[ℝ] V :=
    { toFun := fun u => ∫ x : Vec 3, φ x • (u : Vec 3 → V) x
      map_add' := fun u v => by
        have ha : (fun x => φ x • ((u + v : L2R3 V) : Vec 3 → V) x) =ᵐ[volume]
            fun x => φ x • (u : Vec 3 → V) x + φ x • (v : Vec 3 → V) x :=
          (Lp.coeFn_add u v).mono fun x hx => by dsimp only; rw [hx, Pi.add_apply, smul_add]
        rw [integral_congr_ae ha,
            integral_add (integrable_smul_L2R3 hφ hφc u) (integrable_smul_L2R3 hφ hφc v)]
      map_smul' := fun c u => by
        simp only [RingHom.id_apply]
        have hs : (fun x => φ x • ((c • u : L2R3 V) : Vec 3 → V) x) =ᵐ[volume]
            fun x => c • (φ x • (u : Vec 3 → V) x) :=
          (Lp.coeFn_smul c u).mono fun x hx => by
            dsimp only; rw [hx, Pi.smul_apply, smul_comm (φ x) c]
        rw [integral_congr_ae hs, integral_smul] }
  have hbdd : ∀ u : L2R3 V, ‖L u‖ ≤ ‖hφLp.toLp φ‖ * ‖u‖ := fun u => by
    have h1 : ∫⁻ x : Vec 3, ‖φ x‖ₑ * ‖(u : Vec 3 → V) x‖ₑ ∂volume ≤
        (∫⁻ x : Vec 3, ‖φ x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) *
        (∫⁻ x : Vec 3, ‖(u : Vec 3 → V) x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
        hφLp.aestronglyMeasurable.eNorm (Lp.aestronglyMeasurable u).eNorm
    have h2 : (∫⁻ x : Vec 3, ‖φ x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) = eLpNorm φ 2 volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hφLp.aestronglyMeasurable]
      simp
    have h3 : (∫⁻ x : Vec 3, ‖(u : Vec 3 → V) x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) =
        eLpNorm (u : Vec 3 → V) 2 volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable u)]
      simp
    rw [h2, h3] at h1
    have h4 : ∫ x : Vec 3, ‖φ x‖ * ‖(u : Vec 3 → V) x‖ =
        (∫⁻ x : Vec 3, ‖φ x‖ₑ * ‖(u : Vec 3 → V) x‖ₑ ∂volume).toReal := by
      have hmeas : AEStronglyMeasurable (fun x : Vec 3 => ‖φ x‖ * ‖(u : Vec 3 → V) x‖) volume :=
        hφLp.aestronglyMeasurable.norm.mul (Lp.aestronglyMeasurable u).norm
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun x => mul_nonneg (norm_nonneg (φ x)) (norm_nonneg ((u : Vec 3 → V) x)))
        hmeas]
      congr 1
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    calc
      ‖∫ x : Vec 3, φ x • (u : Vec 3 → V) x‖
          ≤ ∫ x : Vec 3, ‖φ x • (u : Vec 3 → V) x‖ := norm_integral_le_integral_norm _
      _ = ∫ x : Vec 3, ‖φ x‖ * ‖(u : Vec 3 → V) x‖ := by simp_rw [norm_smul]
      _ = (∫⁻ x : Vec 3, ‖φ x‖ₑ * ‖(u : Vec 3 → V) x‖ₑ ∂volume).toReal := h4
      _ ≤ (eLpNorm φ 2 volume * eLpNorm (u : Vec 3 → V) 2 volume).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top hφLp.eLpNorm_ne_top (Lp.eLpNorm_ne_top u)) h1
      _ = ‖hφLp.toLp φ‖ * ‖u‖ := by
            rw [ENNReal.toReal_mul, Lp.norm_def, Lp.norm_def,
                eLpNorm_congr_ae (MemLp.coeFn_toLp hφLp)]
  exact (L.mkContinuous ‖hφLp.toLp φ‖ hbdd).continuous

lemma isClosed_hasWeakDeriv (i : Fin 3) :
    IsClosed { p : L2R3 V × L2R3 V | HasWeakDeriv i p.1 p.2 } := by
  have heq : { p : L2R3 V × L2R3 V | HasWeakDeriv i p.1 p.2 } =
      ⋂ (φ : Vec 3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ),
        { p : L2R3 V × L2R3 V |
          ∫ x, pderiv i φ x • (p.1 : Vec 3 → V) x = - ∫ x, φ x • (p.2 : Vec 3 → V) x } := by
    ext p; simp [HasWeakDeriv]
  rw [heq]
  refine isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun hφc => ?_
  exact isClosed_eq
    ((continuous_test_integral (V := V) (pderiv_contDiff i hφ) (hasCompactSupport_pderiv i hφc)).comp
      continuous_fst)
    ((continuous_test_integral (V := V) hφ hφc).comp continuous_snd).neg

lemma HasWeakDeriv.hasWeakDeriv2 {i j : Fin 3} {u d₁ d₂ : L2R3 V}
    (h1 : HasWeakDeriv i u d₁) (h2 : HasWeakDeriv j d₁ d₂) :
    HasWeakDeriv2 i j u d₂ := by
  intro φ hφ hφc
  have hstep1 := h1 (pderiv j φ) (pderiv_contDiff j hφ) (hasCompactSupport_pderiv j hφc)
  have hstep2 := h2 φ hφ hφc
  rw [hstep1, hstep2, neg_neg]

lemma HasWeakDeriv2.unique_symm [CompleteSpace V] {i j : Fin 3} {u w₁ w₂ : L2R3 V}
    (h1 : HasWeakDeriv2 i j u w₁) (h2 : HasWeakDeriv2 j i u w₂) : w₁ = w₂ := by
  have hdiff : ∀ φ : Vec 3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x : Vec 3, φ x • ((w₁ : Vec 3 → V) x - (w₂ : Vec 3 → V) x) = 0 := by
    intro φ hφ hφc
    simp_rw [smul_sub]
    rw [integral_sub (integrable_smul_L2R3 hφ hφc w₁) (integrable_smul_L2R3 hφ hφc w₂)]
    rw [← h1 φ hφ hφc, ← h2 φ hφ hφc]
    have hcomm : (fun x => pderiv i (pderiv j φ) x • (u : Vec 3 → V) x) =
        fun x => pderiv j (pderiv i φ) x • (u : Vec 3 → V) x := by
      funext x; rw [pderiv_comm i j hφ.contDiffAt]
    rw [hcomm, sub_self]
  have hloc : LocallyIntegrable (fun x => (w₁ : Vec 3 → V) x - (w₂ : Vec 3 → V) x) volume :=
    ((Lp.memLp w₁).locallyIntegrable one_le_two).sub ((Lp.memLp w₂).locallyIntegrable one_le_two)
  have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc hdiff
  apply Lp.ext
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp hx

lemma hasWeakDeriv_of_contDiff_hasCompactSupport [CompleteSpace V] {f : Vec 3 → V}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (i : Fin 3) :
    HasWeakDeriv i ((hf.continuous.memLp_of_hasCompactSupport hfc).toLp f)
      (((pderiv_contDiff i hf).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_pderiv i hfc)).toLp (pderiv i f)) := by
  intro φ hφ hφc
  have hdp := pderiv_contDiff i hφ
  have hmf : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hfc
  have hmdf : MemLp (pderiv i f) 2 volume :=
    (pderiv_contDiff i hf).continuous.memLp_of_hasCompactSupport (hasCompactSupport_pderiv i hfc)
  have h1 : (fun x => pderiv i φ x • (hmf.toLp f : Vec 3 → V) x) =ᵐ[volume]
      fun x => pderiv i φ x • f x :=
    (MemLp.coeFn_toLp hmf).mono fun x hx => by dsimp only; rw [hx]
  have h2 : (fun x => φ x • (hmdf.toLp (pderiv i f) : Vec 3 → V) x) =ᵐ[volume]
      fun x => φ x • pderiv i f x :=
    (MemLp.coeFn_toLp hmdf).mono fun x hx => by dsimp only; rw [hx]
  rw [integral_congr_ae h1, integral_congr_ae h2]
  have hprod_cd : ContDiff ℝ ∞ (fun x => φ x • f x) := hφ.smul hf
  have hprod_cs : HasCompactSupport (fun x => φ x • f x) := hfc.smul_left
  have hleib : ∀ x, pderiv i (fun y => φ y • f y) x =
      pderiv i φ x • f x + φ x • pderiv i f x := fun x => by
    have hfd := ((hφ.differentiable (by simp) x).hasFDerivAt.smul
      (hf.differentiable (by simp) x).hasFDerivAt).fderiv
    change (fderiv ℝ (φ • f) x) (eVec i) = _
    rw [hfd]
    simp [pderiv, add_comm]
  have hint1 : Integrable (fun x => pderiv i φ x • f x) volume :=
    (hdp.smul hf).continuous.integrable_of_hasCompactSupport hfc.smul_left
  have hint2 : Integrable (fun x => φ x • pderiv i f x) volume :=
    (hφ.smul (pderiv_contDiff i hf)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_pderiv i hfc).smul_left
  have hzero : ∫ x : Vec 3, pderiv i (fun y => φ y • f y) x = 0 := by
    by_contra hne
    obtain ⟨ℓ, _, hℓ⟩ :=
      exists_dual_vector ℝ (∫ x : Vec 3, pderiv i (fun y => φ y • f y) x) (norm_ne_zero_iff.mpr hne)
    have hcomm := ℓ.integral_comp_comm
      ((pderiv_contDiff i hprod_cd).continuous.integrable_of_hasCompactSupport (μ := volume)
        (hasCompactSupport_pderiv i hprod_cs))
    have hcomp : ∀ x, ℓ (pderiv i (fun y => φ y • f y) x) = pderiv i (fun y => ℓ (φ y • f y)) x := fun x => by
      have hd := (ℓ.hasFDerivAt.comp x (hprod_cd.differentiable (by simp) x).hasFDerivAt).fderiv
      change ℓ (fderiv ℝ (fun y => φ y • f y) x (eVec i)) = fderiv ℝ (ℓ ∘ fun y => φ y • f y) x (eVec i)
      rw [hd]; rfl
    have h0 : ℓ (∫ x : Vec 3, pderiv i (fun y => φ y • f y) x) = 0 := by
      rw [← hcomm]
      simp_rw [hcomp]
      exact integral_pderiv_eq_zero i (ℓ.contDiff.comp hprod_cd) (hprod_cs.comp_left ℓ.map_zero)
    rw [h0] at hℓ
    exact hne (norm_eq_zero.mp hℓ.symm)
  simp_rw [hleib] at hzero
  rw [integral_add hint1 hint2] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

end WeakDeriv

section SobolevR3

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

@[ext]
structure H1Space (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] where
  val : L2R3 V
  d1 : Fin 3 → L2R3 V
  hasWeakDeriv : ∀ i, HasWeakDeriv i val (d1 i)

namespace H1Space

instance : Zero (H1Space V) := ⟨⟨0, 0, fun i => hasWeakDeriv_zero i⟩⟩
instance : Add (H1Space V) := ⟨fun u v => ⟨u.val + v.val, u.d1 + v.d1, fun i => (u.hasWeakDeriv i).add (v.hasWeakDeriv i)⟩⟩
instance : Neg (H1Space V) := ⟨fun u => ⟨-u.val, -u.d1, fun i => (u.hasWeakDeriv i).neg⟩⟩
instance : Sub (H1Space V) := ⟨fun u v => ⟨u.val - v.val, u.d1 - v.d1, fun i => (u.hasWeakDeriv i).sub (v.hasWeakDeriv i)⟩⟩
instance : SMul ℝ (H1Space V) := ⟨fun c u => ⟨c • u.val, c • u.d1, fun i => (u.hasWeakDeriv i).smul c⟩⟩

@[simp] lemma zero_val : (0 : H1Space V).val = 0 := rfl
@[simp] lemma zero_d1 (i : Fin 3) : (0 : H1Space V).d1 i = 0 := rfl
@[simp] lemma add_val (u v : H1Space V) : (u + v).val = u.val + v.val := rfl
@[simp] lemma add_d1 (u v : H1Space V) (i : Fin 3) : (u + v).d1 i = u.d1 i + v.d1 i := rfl
@[simp] lemma neg_val (u : H1Space V) : (-u).val = -u.val := rfl
@[simp] lemma neg_d1 (u : H1Space V) (i : Fin 3) : (-u).d1 i = -u.d1 i := rfl
@[simp] lemma sub_val (u v : H1Space V) : (u - v).val = u.val - v.val := rfl
@[simp] lemma sub_d1 (u v : H1Space V) (i : Fin 3) : (u - v).d1 i = u.d1 i - v.d1 i := rfl
@[simp] lemma smul_val (c : ℝ) (u : H1Space V) : (c • u).val = c • u.val := rfl
@[simp] lemma smul_d1 (c : ℝ) (u : H1Space V) (i : Fin 3) : (c • u).d1 i = c • u.d1 i := rfl

instance : AddCommGroup (H1Space V) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ (H1Space V) where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [smul_add]
  add_smul r s a := by ext <;> simp [add_smul]
  zero_smul a := by ext <;> simp

@[instance_reducible]
def innerCore : InnerProductSpace.Core ℝ (H1Space V) where
  inner u v := ⟪u.val, v.val⟫ + ∑ i : Fin 3, ⟪u.d1 i, v.d1 i⟫
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial, real_inner_comm]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact add_nonneg real_inner_self_nonneg (Finset.sum_nonneg fun _ _ => real_inner_self_nonneg)
  definite u hu := by
    have h0 : ⟪u.val, u.val⟫ = 0 := by
      linarith [real_inner_self_nonneg (x := u.val),
        Finset.sum_nonneg (s := Finset.univ) fun i _ => real_inner_self_nonneg (x := u.d1 i)]
    have hsum : ∑ i : Fin 3, ⟪u.d1 i, u.d1 i⟫ = 0 := by linarith
    have hval : u.val = 0 := inner_self_eq_zero.mp h0
    apply H1Space.ext
    · exact hval
    · funext i
      have hi : ⟪u.d1 i, u.d1 i⟫ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => real_inner_self_nonneg).mp hsum i (Finset.mem_univ i)
      exact inner_self_eq_zero.mp hi
  add_left u v w := by
    simp only [add_val, add_d1, inner_add_left, Finset.sum_add_distrib]
    ring
  smul_left u v r := by
    simp only [starRingEnd_apply, star_trivial, smul_val, smul_d1, inner_smul_left]
    rw [mul_add, Finset.mul_sum]

instance : NormedAddCommGroup (H1Space V) := innerCore.toNormedAddCommGroup
instance : InnerProductSpace ℝ (H1Space V) := InnerProductSpace.ofCore innerCore.toCore

lemma inner_def (u v : H1Space V) :
    ⟪u, v⟫ = ⟪u.val, v.val⟫ + ∑ i : Fin 3, ⟪u.d1 i, v.d1 i⟫ := rfl

lemma norm_sq_eq (u : H1Space V) :
    ‖u‖ ^ 2 = ‖u.val‖ ^ 2 + ∑ i : Fin 3, ‖u.d1 i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def, real_inner_self_eq_norm_sq]
  congr 1
  exact Finset.sum_congr rfl fun i _ => real_inner_self_eq_norm_sq (u.d1 i)

def homNorm (u : H1Space V) : ℝ := Real.sqrt (∑ i : Fin 3, ‖u.d1 i‖ ^ 2)

lemma homNorm_nonneg (u : H1Space V) : 0 ≤ u.homNorm := Real.sqrt_nonneg _

lemma homNorm_sq (u : H1Space V) : u.homNorm ^ 2 = ∑ i : Fin 3, ‖u.d1 i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma norm_sq_eq_val_add_homNorm (u : H1Space V) :
    ‖u‖ ^ 2 = ‖u.val‖ ^ 2 + u.homNorm ^ 2 := by
  rw [norm_sq_eq, homNorm_sq]

lemma homNorm_le_norm (u : H1Space V) : u.homNorm ≤ ‖u‖ := by
  have h : u.homNorm ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq_val_add_homNorm]; linarith [sq_nonneg ‖u.val‖]
  nlinarith [homNorm_nonneg u, norm_nonneg u]

lemma norm_val_le_norm (u : H1Space V) : ‖u.val‖ ≤ ‖u‖ := by
  have h : ‖u.val‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq_val_add_homNorm]; linarith [sq_nonneg u.homNorm]
  nlinarith [norm_nonneg u.val, norm_nonneg u]

lemma norm_d1_le_homNorm (u : H1Space V) (i : Fin 3) : ‖u.d1 i‖ ≤ u.homNorm := by
  have h : ‖u.d1 i‖ ^ 2 ≤ u.homNorm ^ 2 := by
    rw [homNorm_sq]
    exact Finset.single_le_sum (f := fun j => ‖u.d1 j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg (u.d1 i), homNorm_nonneg u]

lemma norm_d1_le_norm (u : H1Space V) (i : Fin 3) : ‖u.d1 i‖ ≤ ‖u‖ :=
  (norm_d1_le_homNorm u i).trans (homNorm_le_norm u)

def valCLM : H1Space V →L[ℝ] L2R3 V :=
  LinearMap.mkContinuous
    { toFun := fun u : H1Space V => u.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun u => by simpa using norm_val_le_norm u)

def d1CLM (i : Fin 3) : H1Space V →L[ℝ] L2R3 V :=
  LinearMap.mkContinuous
    { toFun := fun u : H1Space V => u.d1 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun u => by simpa using norm_d1_le_norm u i)

instance : CompleteSpace (H1Space V) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hc_val : CauchySeq (fun n => (u n).val) :=
    (valCLM.uniformContinuous).comp_cauchySeq hu
  have hc_d1 : ∀ i : Fin 3, CauchySeq (fun n => (u n).d1 i) := fun i =>
    ((d1CLM i).uniformContinuous).comp_cauchySeq hu
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc_val
  choose w hw using fun i => cauchySeq_tendsto_of_complete (hc_d1 i)
  have hwd : ∀ i, HasWeakDeriv i v (w i) := fun i =>
    (isClosed_hasWeakDeriv (V := V) i).mem_of_tendsto (hv.prodMk_nhds (hw i))
      (Eventually.of_forall fun n => (u n).hasWeakDeriv i)
  refine ⟨⟨v, w, hwd⟩, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h0 := (Metric.tendsto_nhds.mp hv) (ε / 2) (by positivity)
  have h1 : ∀ i : Fin 3, ∀ᶠ n in atTop, dist ((u n).d1 i) (w i) < ε / 4 := fun i =>
    (Metric.tendsto_nhds.mp (hw i)) (ε / 4) (by positivity)
  filter_upwards [h0, h1 0, h1 1, h1 2] with n hn0 hni0 hni1 hni2
  rw [dist_eq_norm] at hn0 hni0 hni1 hni2 ⊢
  have hsq : ‖u n - ⟨v, w, hwd⟩‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_eq, Fin.sum_univ_three]
    simp only [sub_val, sub_d1]
    have s0 : ‖(u n).val - v‖ ^ 2 < (ε / 2) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg ((u n).val - v)]) hn0
    have s1 : ‖(u n).d1 0 - w 0‖ ^ 2 < (ε / 4) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg ((u n).d1 0 - w 0)]) hni0
    have s2 : ‖(u n).d1 1 - w 1‖ ^ 2 < (ε / 4) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg ((u n).d1 1 - w 1)]) hni1
    have s3 : ‖(u n).d1 2 - w 2‖ ^ 2 < (ε / 4) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg ((u n).d1 2 - w 2)]) hni2
    nlinarith
  nlinarith [norm_nonneg (u n - ⟨v, w, hwd⟩)]

end H1Space

@[ext]
structure H2Space (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] where
  val : L2R3 V
  d1 : Fin 3 → L2R3 V
  d2 : Fin 3 → Fin 3 → L2R3 V
  hasWeakDeriv1 : ∀ i, HasWeakDeriv i val (d1 i)
  hasWeakDeriv2 : ∀ i j, HasWeakDeriv j (d1 i) (d2 i j)

namespace H2Space

instance : Zero (H2Space V) :=
  ⟨⟨0, 0, 0, fun i => hasWeakDeriv_zero i, fun _ j => hasWeakDeriv_zero j⟩⟩
instance : Add (H2Space V) :=
  ⟨fun u v => ⟨u.val + v.val, u.d1 + v.d1, u.d2 + v.d2,
    fun i => (u.hasWeakDeriv1 i).add (v.hasWeakDeriv1 i),
    fun i j => (u.hasWeakDeriv2 i j).add (v.hasWeakDeriv2 i j)⟩⟩
instance : Neg (H2Space V) :=
  ⟨fun u => ⟨-u.val, -u.d1, -u.d2,
    fun i => (u.hasWeakDeriv1 i).neg,
    fun i j => (u.hasWeakDeriv2 i j).neg⟩⟩
instance : Sub (H2Space V) :=
  ⟨fun u v => ⟨u.val - v.val, u.d1 - v.d1, u.d2 - v.d2,
    fun i => (u.hasWeakDeriv1 i).sub (v.hasWeakDeriv1 i),
    fun i j => (u.hasWeakDeriv2 i j).sub (v.hasWeakDeriv2 i j)⟩⟩
instance : SMul ℝ (H2Space V) :=
  ⟨fun c u => ⟨c • u.val, c • u.d1, c • u.d2,
    fun i => (u.hasWeakDeriv1 i).smul c,
    fun i j => (u.hasWeakDeriv2 i j).smul c⟩⟩

@[simp] lemma zero_val : (0 : H2Space V).val = 0 := rfl
@[simp] lemma zero_d1 (i : Fin 3) : (0 : H2Space V).d1 i = 0 := rfl
@[simp] lemma zero_d2 (i j : Fin 3) : (0 : H2Space V).d2 i j = 0 := rfl
@[simp] lemma add_val (u v : H2Space V) : (u + v).val = u.val + v.val := rfl
@[simp] lemma add_d1 (u v : H2Space V) (i : Fin 3) : (u + v).d1 i = u.d1 i + v.d1 i := rfl
@[simp] lemma add_d2 (u v : H2Space V) (i j : Fin 3) : (u + v).d2 i j = u.d2 i j + v.d2 i j := rfl
@[simp] lemma neg_val (u : H2Space V) : (-u).val = -u.val := rfl
@[simp] lemma neg_d1 (u : H2Space V) (i : Fin 3) : (-u).d1 i = -u.d1 i := rfl
@[simp] lemma neg_d2 (u : H2Space V) (i j : Fin 3) : (-u).d2 i j = -u.d2 i j := rfl
@[simp] lemma sub_val (u v : H2Space V) : (u - v).val = u.val - v.val := rfl
@[simp] lemma sub_d1 (u v : H2Space V) (i : Fin 3) : (u - v).d1 i = u.d1 i - v.d1 i := rfl
@[simp] lemma sub_d2 (u v : H2Space V) (i j : Fin 3) : (u - v).d2 i j = u.d2 i j - v.d2 i j := rfl
@[simp] lemma smul_val (c : ℝ) (u : H2Space V) : (c • u).val = c • u.val := rfl
@[simp] lemma smul_d1 (c : ℝ) (u : H2Space V) (i : Fin 3) : (c • u).d1 i = c • u.d1 i := rfl
@[simp] lemma smul_d2 (c : ℝ) (u : H2Space V) (i j : Fin 3) : (c • u).d2 i j = c • u.d2 i j := rfl

instance : AddCommGroup (H2Space V) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ (H2Space V) where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [smul_add]
  add_smul r s a := by ext <;> simp [add_smul]
  zero_smul a := by ext <;> simp

lemma d2_symm (u : H2Space V) (i j : Fin 3) : u.d2 i j = u.d2 j i :=
  HasWeakDeriv2.unique_symm
    ((u.hasWeakDeriv1 i).hasWeakDeriv2 (u.hasWeakDeriv2 i j))
    ((u.hasWeakDeriv1 j).hasWeakDeriv2 (u.hasWeakDeriv2 j i))

lemma hasWeakDeriv2_pair (u : H2Space V) (i j : Fin 3) :
    HasWeakDeriv2 i j u.val (u.d2 i j) :=
  (u.hasWeakDeriv1 i).hasWeakDeriv2 (u.hasWeakDeriv2 i j)

@[instance_reducible]
def innerCore : InnerProductSpace.Core ℝ (H2Space V) where
  inner u v :=
    ⟪u.val, v.val⟫ + ∑ i : Fin 3, ⟪u.d1 i, v.d1 i⟫ +
      ∑ i : Fin 3, ∑ j : Fin 3, ⟪u.d2 i j, v.d2 i j⟫
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial, real_inner_comm]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact add_nonneg
      (add_nonneg real_inner_self_nonneg (Finset.sum_nonneg fun _ _ => real_inner_self_nonneg))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => real_inner_self_nonneg)
  definite u hu := by
    have hnn0 : 0 ≤ ⟪u.val, u.val⟫ := real_inner_self_nonneg
    have hnn1 : 0 ≤ ∑ i : Fin 3, ⟪u.d1 i, u.d1 i⟫ :=
      Finset.sum_nonneg fun _ _ => real_inner_self_nonneg
    have hnn2 : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ⟪u.d2 i j, u.d2 i j⟫ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => real_inner_self_nonneg
    have h0 : ⟪u.val, u.val⟫ = 0 := by linarith
    have h1 : ∑ i : Fin 3, ⟪u.d1 i, u.d1 i⟫ = 0 := by linarith
    have h2 : ∑ i : Fin 3, ∑ j : Fin 3, ⟪u.d2 i j, u.d2 i j⟫ = 0 := by linarith
    apply H2Space.ext
    · exact inner_self_eq_zero.mp h0
    · funext i
      exact inner_self_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => real_inner_self_nonneg).mp h1 i (Finset.mem_univ i))
    · funext i j
      have hi : ∑ j' : Fin 3, ⟪u.d2 i j', u.d2 i j'⟫ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => real_inner_self_nonneg).mp h2 i (Finset.mem_univ i)
      exact inner_self_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => real_inner_self_nonneg).mp hi j (Finset.mem_univ j))
  add_left u v w := by
    simp only [add_val, add_d1, add_d2, inner_add_left, Finset.sum_add_distrib]
    ring
  smul_left u v r := by
    simp only [starRingEnd_apply, star_trivial, smul_val, smul_d1, smul_d2, inner_smul_left]
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]

instance : NormedAddCommGroup (H2Space V) := innerCore.toNormedAddCommGroup
instance : InnerProductSpace ℝ (H2Space V) := InnerProductSpace.ofCore innerCore.toCore

lemma inner_def (u v : H2Space V) :
    ⟪u, v⟫ = ⟪u.val, v.val⟫ + ∑ i : Fin 3, ⟪u.d1 i, v.d1 i⟫ +
      ∑ i : Fin 3, ∑ j : Fin 3, ⟪u.d2 i j, v.d2 i j⟫ := rfl

lemma norm_sq_eq (u : H2Space V) :
    ‖u‖ ^ 2 = ‖u.val‖ ^ 2 + ∑ i : Fin 3, ‖u.d1 i‖ ^ 2 +
      ∑ i : Fin 3, ∑ j : Fin 3, ‖u.d2 i j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def, real_inner_self_eq_norm_sq]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ => real_inner_self_eq_norm_sq (u.d1 i)
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      real_inner_self_eq_norm_sq (u.d2 i j)

def homNorm (u : H2Space V) : ℝ := Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, ‖u.d2 i j‖ ^ 2)

lemma homNorm_nonneg (u : H2Space V) : 0 ≤ u.homNorm := Real.sqrt_nonneg _

lemma homNorm_sq (u : H2Space V) : u.homNorm ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, ‖u.d2 i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

def toH1 (u : H2Space V) : H1Space V := ⟨u.val, u.d1, u.hasWeakDeriv1⟩

lemma norm_sq_eq_toH1_add_homNorm (u : H2Space V) :
    ‖u‖ ^ 2 = ‖u.toH1‖ ^ 2 + u.homNorm ^ 2 := by
  rw [norm_sq_eq, H1Space.norm_sq_eq, homNorm_sq]; rfl

lemma homNorm_le_norm (u : H2Space V) : u.homNorm ≤ ‖u‖ := by
  have h : u.homNorm ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq_toH1_add_homNorm]; linarith [sq_nonneg ‖u.toH1‖]
  nlinarith [homNorm_nonneg u, norm_nonneg u]

lemma norm_toH1_le_norm (u : H2Space V) : ‖u.toH1‖ ≤ ‖u‖ := by
  have h : ‖u.toH1‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq_toH1_add_homNorm]; linarith [sq_nonneg u.homNorm]
  nlinarith [norm_nonneg u.toH1, norm_nonneg u]

lemma norm_val_le_norm (u : H2Space V) : ‖u.val‖ ≤ ‖u‖ :=
  (H1Space.norm_val_le_norm u.toH1).trans (norm_toH1_le_norm u)

lemma norm_d1_le_norm (u : H2Space V) (i : Fin 3) : ‖u.d1 i‖ ≤ ‖u‖ :=
  (H1Space.norm_d1_le_norm u.toH1 i).trans (norm_toH1_le_norm u)

lemma norm_d2_le_homNorm (u : H2Space V) (i j : Fin 3) : ‖u.d2 i j‖ ≤ u.homNorm := by
  have h : ‖u.d2 i j‖ ^ 2 ≤ u.homNorm ^ 2 := by
    rw [homNorm_sq]
    calc
      ‖u.d2 i j‖ ^ 2 ≤ ∑ j' : Fin 3, ‖u.d2 i j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun j' => ‖u.d2 i j'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i' : Fin 3, ∑ j' : Fin 3, ‖u.d2 i' j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin 3, ‖u.d2 i' j'‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg (u.d2 i j), homNorm_nonneg u]

lemma norm_d2_le_norm (u : H2Space V) (i j : Fin 3) : ‖u.d2 i j‖ ≤ ‖u‖ :=
  (norm_d2_le_homNorm u i j).trans (homNorm_le_norm u)

def valCLM : H2Space V →L[ℝ] L2R3 V :=
  LinearMap.mkContinuous
    { toFun := fun u : H2Space V => u.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun u => by simpa using norm_val_le_norm u)

def d1CLM (i : Fin 3) : H2Space V →L[ℝ] L2R3 V :=
  LinearMap.mkContinuous
    { toFun := fun u : H2Space V => u.d1 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun u => by simpa using norm_d1_le_norm u i)

def d2CLM (i j : Fin 3) : H2Space V →L[ℝ] L2R3 V :=
  LinearMap.mkContinuous
    { toFun := fun u : H2Space V => u.d2 i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun u => by simpa using norm_d2_le_norm u i j)

instance : CompleteSpace (H2Space V) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hc_val : CauchySeq (fun n => (u n).val) := valCLM.uniformContinuous.comp_cauchySeq hu
  have hc_d1 : ∀ i, CauchySeq (fun n => (u n).d1 i) := fun i => (d1CLM i).uniformContinuous.comp_cauchySeq hu
  have hc_d2 : ∀ i j, CauchySeq (fun n => (u n).d2 i j) := fun i j => (d2CLM i j).uniformContinuous.comp_cauchySeq hu
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc_val
  choose w1 hw1 using fun i => cauchySeq_tendsto_of_complete (hc_d1 i)
  choose w2 hw2 using fun i j => cauchySeq_tendsto_of_complete (hc_d2 i j)
  have hwd1 : ∀ i, HasWeakDeriv i v (w1 i) := fun i =>
    (isClosed_hasWeakDeriv (V := V) i).mem_of_tendsto (hv.prodMk_nhds (hw1 i))
      (Eventually.of_forall fun n => (u n).hasWeakDeriv1 i)
  have hwd2 : ∀ i j, HasWeakDeriv j (w1 i) (w2 i j) := fun i j =>
    (isClosed_hasWeakDeriv (V := V) j).mem_of_tendsto ((hw1 i).prodMk_nhds (hw2 i j))
      (Eventually.of_forall fun n => (u n).hasWeakDeriv2 i j)
  refine ⟨⟨v, w1, w2, hwd1, hwd2⟩, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h0 := (Metric.tendsto_nhds.mp hv) (ε / 4) (by positivity)
  have h1 : ∀ i : Fin 3, ∀ᶠ n in atTop, dist ((u n).d1 i) (w1 i) < ε / 4 := fun i =>
    (Metric.tendsto_nhds.mp (hw1 i)) (ε / 4) (by positivity)
  have h2 : ∀ i j : Fin 3, ∀ᶠ n in atTop, dist ((u n).d2 i j) (w2 i j) < ε / 4 := fun i j =>
    (Metric.tendsto_nhds.mp (hw2 i j)) (ε / 4) (by positivity)
  have hall1 : ∀ᶠ n in atTop, ∀ i : Fin 3, ‖(u n).d1 i - w1 i‖ < ε / 4 := by
    rw [eventually_all]
    intro i; filter_upwards [h1 i] with n hn; rwa [← dist_eq_norm]
  have hall2 : ∀ᶠ n in atTop, ∀ i j : Fin 3, ‖(u n).d2 i j - w2 i j‖ < ε / 4 := by
    rw [eventually_all]
    intro i; rw [eventually_all]; intro j
    filter_upwards [h2 i j] with n hn; rwa [← dist_eq_norm]
  filter_upwards [h0, hall1, hall2] with n hn0 hn1 hn2
  rw [dist_eq_norm] at hn0 ⊢
  have hsq : ‖u n - ⟨v, w1, w2, hwd1, hwd2⟩‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_eq]
    simp only [sub_val, sub_d1, sub_d2]
    have s0 : ‖(u n).val - v‖ ^ 2 < (ε / 4) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg ((u n).val - v)]) hn0
    have s1 : ∑ i : Fin 3, ‖(u n).d1 i - w1 i‖ ^ 2 ≤ 3 * (ε / 4) ^ 2 := by
      calc
        ∑ i : Fin 3, ‖(u n).d1 i - w1 i‖ ^ 2 ≤ ∑ _i : Fin 3, (ε / 4) ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            (sq_lt_sq' (by linarith [norm_nonneg ((u n).d1 i - w1 i)]) (hn1 i)).le
        _ = 3 * (ε / 4) ^ 2 := by simp
    have s2 : ∑ i : Fin 3, ∑ j : Fin 3, ‖(u n).d2 i j - w2 i j‖ ^ 2 ≤ 9 * (ε / 4) ^ 2 := by
      calc
        ∑ i : Fin 3, ∑ j : Fin 3, ‖(u n).d2 i j - w2 i j‖ ^ 2
            ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (ε / 4) ^ 2 :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                (sq_lt_sq' (by linarith [norm_nonneg ((u n).d2 i j - w2 i j)]) (hn2 i j)).le
        _ = 9 * (ε / 4) ^ 2 := by simp; ring
    nlinarith
  nlinarith [norm_nonneg (u n - ⟨v, w1, w2, hwd1, hwd2⟩)]

end H2Space

end SobolevR3

def CcInfB (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Submodule ℝ (Vec 3 → V) where
  carrier := { f | ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ unitBall }
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport_zero]⟩
  add_mem' := fun {f g} hf hg =>
    ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, (tsupport_add (f := f) (g := g)).trans (union_subset hf.2.2 hg.2.2)⟩
  smul_mem' := fun c {f} hf =>
    ⟨hf.1.const_smul c, hf.2.1.smul_left, (tsupport_smul_subset_right (fun _ => c) f).trans hf.2.2⟩

section CcInfBOps

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma CcInfB.contDiff (f : CcInfB V) : ContDiff ℝ ∞ f.1 := f.2.1
lemma CcInfB.hasCompactSupport (f : CcInfB V) : HasCompactSupport f.1 := f.2.2.1
lemma CcInfB.tsupport_subset (f : CcInfB V) : tsupport f.1 ⊆ unitBall := f.2.2.2

lemma CcInfB.memLp_R3 (f : CcInfB V) : MemLp f.1 2 volume :=
  (CcInfB.contDiff f).continuous.memLp_of_hasCompactSupport (CcInfB.hasCompactSupport f)

lemma CcInfB.memLp_B (f : CcInfB V) : MemLp f.1 2 (volume.restrict unitBall) :=
  (CcInfB.memLp_R3 f).restrict unitBall

def embedL2B : CcInfB V →ₗ[ℝ] L2B V where
  toFun f := (CcInfB.memLp_B f).toLp f.1
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (CcInfB.memLp_B (f + g)),
      Lp.coeFn_add ((CcInfB.memLp_B f).toLp f.1) ((CcInfB.memLp_B g).toLp g.1),
      MemLp.coeFn_toLp (CcInfB.memLp_B f), MemLp.coeFn_toLp (CcInfB.memLp_B g)] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]; rfl
  map_smul' c f := by
    apply Lp.ext
    simp only [RingHom.id_apply]
    filter_upwards [MemLp.coeFn_toLp (CcInfB.memLp_B (c • f)),
      Lp.coeFn_smul c ((CcInfB.memLp_B f).toLp f.1),
      MemLp.coeFn_toLp (CcInfB.memLp_B f)] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3]; rfl

lemma embedL2B_coeFn (f : CcInfB V) :
    (embedL2B f : Vec 3 → V) =ᵐ[volume.restrict unitBall] f.1 :=
  MemLp.coeFn_toLp (CcInfB.memLp_B f)

def embedL2R3 : CcInfB V →ₗ[ℝ] L2R3 V where
  toFun f := (CcInfB.memLp_R3 f).toLp f.1
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (CcInfB.memLp_R3 (f + g)),
      Lp.coeFn_add ((CcInfB.memLp_R3 f).toLp f.1) ((CcInfB.memLp_R3 g).toLp g.1),
      MemLp.coeFn_toLp (CcInfB.memLp_R3 f), MemLp.coeFn_toLp (CcInfB.memLp_R3 g)] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]; rfl
  map_smul' c f := by
    apply Lp.ext
    simp only [RingHom.id_apply]
    filter_upwards [MemLp.coeFn_toLp (CcInfB.memLp_R3 (c • f)),
      Lp.coeFn_smul c ((CcInfB.memLp_R3 f).toLp f.1),
      MemLp.coeFn_toLp (CcInfB.memLp_R3 f)] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3]; rfl

lemma embedL2R3_coeFn (f : CcInfB V) : (embedL2R3 f : Vec 3 → V) =ᵐ[volume] f.1 :=
  MemLp.coeFn_toLp (CcInfB.memLp_R3 f)

lemma zeroExt_embedL2B (f : CcInfB V) : zeroExt (embedL2B f) = embedL2R3 f := by
  apply Lp.ext
  have h1 := zeroExt_coeFn (embedL2B f)
  have h2 := (ae_restrict_iff' unitBall_measurableSet).mp (embedL2B_coeFn f)
  have h3 := embedL2R3_coeFn f
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, hx3]
  by_cases hx : x ∈ unitBall
  · rw [Set.indicator_of_mem hx, hx2 hx]
  · rw [Set.indicator_of_notMem hx]
    exact (image_eq_zero_of_notMem_tsupport fun hmem => hx (CcInfB.tsupport_subset f hmem)).symm

lemma embedL2R3_supportedInB (f : CcInfB V) : SupportedInB (embedL2R3 f) := by
  rw [← zeroExt_embedL2B]
  exact zeroExt_supportedInB (embedL2B f)

def pderivCcInfB (i : Fin 3) (f : CcInfB V) : CcInfB V :=
  ⟨pderiv i f.1, pderiv_contDiff i (CcInfB.contDiff f),
   hasCompactSupport_pderiv i (CcInfB.hasCompactSupport f), by
    refine Subset.trans ?_ (CcInfB.tsupport_subset f)
    rw [tsupport]
    refine closure_minimal (fun x hx => ?_) isClosed_closure
    by_contra hnot
    have hnear : f.1 =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport f.1).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have h0 : pderiv i f.1 x = 0 := by
      rw [pderiv_congr i hnear]
      exact pderiv_const i 0 x
    exact hx h0⟩

end CcInfBOps

section ZeroBoundarySobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

lemma hasWeakDeriv_embedL2R3 (f : CcInfB V) (i : Fin 3) :
    HasWeakDeriv i (embedL2R3 f) (embedL2R3 (pderivCcInfB i f)) :=
  hasWeakDeriv_of_contDiff_hasCompactSupport (CcInfB.contDiff f) (CcInfB.hasCompactSupport f) i

def embedH1 : CcInfB V →ₗ[ℝ] H1Space V where
  toFun f :=
    ⟨embedL2R3 f, fun i => embedL2R3 (pderivCcInfB i f), fun i => hasWeakDeriv_embedL2R3 f i⟩
  map_add' f g := by
    apply H1Space.ext
    · exact map_add embedL2R3 f g
    · funext i
      dsimp only [H1Space.add_d1]
      apply Lp.ext
      filter_upwards [embedL2R3_coeFn (pderivCcInfB i (f + g)),
        Lp.coeFn_add (embedL2R3 (pderivCcInfB i f)) (embedL2R3 (pderivCcInfB i g)),
        embedL2R3_coeFn (pderivCcInfB i f), embedL2R3_coeFn (pderivCcInfB i g)] with x h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4]
      exact pderiv_add i ((CcInfB.contDiff f).differentiable (by simp) x)
        ((CcInfB.contDiff g).differentiable (by simp) x)
  map_smul' c f := by
    simp only [RingHom.id_apply]
    apply H1Space.ext
    · exact map_smul embedL2R3 c f
    · funext i
      dsimp only [H1Space.smul_d1]
      apply Lp.ext
      filter_upwards [embedL2R3_coeFn (pderivCcInfB i (c • f)),
        Lp.coeFn_smul c (embedL2R3 (pderivCcInfB i f)),
        embedL2R3_coeFn (pderivCcInfB i f)] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3]
      exact pderiv_const_smul i c ((CcInfB.contDiff f).differentiable (by simp) x)

def embedH2 : CcInfB V →ₗ[ℝ] H2Space V where
  toFun f :=
    ⟨embedL2R3 f, fun i => embedL2R3 (pderivCcInfB i f),
     fun i j => embedL2R3 (pderivCcInfB j (pderivCcInfB i f)),
     fun i => hasWeakDeriv_embedL2R3 f i,
     fun i j => hasWeakDeriv_embedL2R3 (pderivCcInfB i f) j⟩
  map_add' f g := by
    apply H2Space.ext
    · exact map_add embedL2R3 f g
    · funext i
      dsimp only [H2Space.add_d1]
      apply Lp.ext
      filter_upwards [embedL2R3_coeFn (pderivCcInfB i (f + g)),
        Lp.coeFn_add (embedL2R3 (pderivCcInfB i f)) (embedL2R3 (pderivCcInfB i g)),
        embedL2R3_coeFn (pderivCcInfB i f), embedL2R3_coeFn (pderivCcInfB i g)] with x h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4]
      exact pderiv_add i ((CcInfB.contDiff f).differentiable (by simp) x)
        ((CcInfB.contDiff g).differentiable (by simp) x)
    · funext i j
      dsimp only [H2Space.add_d2]
      apply Lp.ext
      filter_upwards [embedL2R3_coeFn (pderivCcInfB j (pderivCcInfB i (f + g))),
        Lp.coeFn_add (embedL2R3 (pderivCcInfB j (pderivCcInfB i f)))
          (embedL2R3 (pderivCcInfB j (pderivCcInfB i g))),
        embedL2R3_coeFn (pderivCcInfB j (pderivCcInfB i f)),
        embedL2R3_coeFn (pderivCcInfB j (pderivCcInfB i g))] with x h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4]
      have hfg : pderiv i (f + g).1 = fun y => pderiv i f.1 y + pderiv i g.1 y :=
        funext fun y => pderiv_add i ((CcInfB.contDiff f).differentiable (by simp) y)
          ((CcInfB.contDiff g).differentiable (by simp) y)
      change pderiv j (pderiv i (f + g).1) x = _
      rw [hfg]
      exact pderiv_add j ((pderiv_contDiff i (CcInfB.contDiff f)).differentiable (by simp) x)
        ((pderiv_contDiff i (CcInfB.contDiff g)).differentiable (by simp) x)
  map_smul' c f := by
    simp only [RingHom.id_apply]
    apply H2Space.ext
    · exact map_smul embedL2R3 c f
    · funext i
      dsimp only [H2Space.smul_d1]
      apply Lp.ext
      filter_upwards [embedL2R3_coeFn (pderivCcInfB i (c • f)),
        Lp.coeFn_smul c (embedL2R3 (pderivCcInfB i f)),
        embedL2R3_coeFn (pderivCcInfB i f)] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3]
      exact pderiv_const_smul i c ((CcInfB.contDiff f).differentiable (by simp) x)
    · funext i j
      dsimp only [H2Space.smul_d2]
      apply Lp.ext
      filter_upwards [embedL2R3_coeFn (pderivCcInfB j (pderivCcInfB i (c • f))),
        Lp.coeFn_smul c (embedL2R3 (pderivCcInfB j (pderivCcInfB i f))),
        embedL2R3_coeFn (pderivCcInfB j (pderivCcInfB i f))] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3]
      have hcf : pderiv i (c • f).1 = fun y => c • pderiv i f.1 y :=
        funext fun y => pderiv_const_smul i c ((CcInfB.contDiff f).differentiable (by simp) y)
      change pderiv j (pderiv i (c • f).1) x = _
      rw [hcf]
      exact pderiv_const_smul j c ((pderiv_contDiff i (CcInfB.contDiff f)).differentiable (by simp) x)

def H01Submodule (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] :
    Submodule ℝ (H1Space V) :=
  (embedH1 (V := V)).range.topologicalClosure

abbrev H01 (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] :=
  H01Submodule V

def H02Submodule (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] :
    Submodule ℝ (H2Space V) :=
  (embedH2 (V := V)).range.topologicalClosure

abbrev H02 (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] :=
  H02Submodule V

instance : CompleteSpace (H01 V) :=
  (embedH1 (V := V)).range.isClosed_topologicalClosure.completeSpace_coe

instance : CompleteSpace (H02 V) :=
  (embedH2 (V := V)).range.isClosed_topologicalClosure.completeSpace_coe

def embedH01 : CcInfB V →ₗ[ℝ] H01 V where
  toFun f := ⟨embedH1 f, Submodule.le_topologicalClosure _ ⟨f, rfl⟩⟩
  map_add' f g := Subtype.ext (map_add embedH1 f g)
  map_smul' c f := Subtype.ext (map_smul embedH1 c f)

def embedH02 : CcInfB V →ₗ[ℝ] H02 V where
  toFun f := ⟨embedH2 f, Submodule.le_topologicalClosure _ ⟨f, rfl⟩⟩
  map_add' f g := Subtype.ext (map_add embedH2 f g)
  map_smul' c f := Subtype.ext (map_smul embedH2 c f)

def H01.homNorm (u : H01 V) : ℝ := u.1.homNorm

def H02.homNorm (u : H02 V) : ℝ := u.1.homNorm

lemma H01.homNorm_le_norm (u : H01 V) : H01.homNorm u ≤ ‖u‖ := H1Space.homNorm_le_norm u.1

lemma H02.homNorm_le_norm (u : H02 V) : H02.homNorm u ≤ ‖u‖ := H2Space.homNorm_le_norm u.1

lemma H01.supportedInB_val (u : H01 V) : SupportedInB u.1.val := by
  have hcl : IsClosed { v : H1Space V | SupportedInB v.val } :=
    (isClosed_supportedInB (V := V)).preimage H1Space.valCLM.continuous
  have hsub : ((embedH1 (V := V)).range : Set (H1Space V)) ⊆ { v | SupportedInB v.val } := by
    rintro _ ⟨f, rfl⟩
    exact embedL2R3_supportedInB f
  exact closure_minimal hsub hcl u.2

lemma H01.supportedInB_d1 (u : H01 V) (i : Fin 3) : SupportedInB (u.1.d1 i) := by
  have hcl : IsClosed { v : H1Space V | SupportedInB (v.d1 i) } :=
    (isClosed_supportedInB (V := V)).preimage (H1Space.d1CLM i).continuous
  have hsub : ((embedH1 (V := V)).range : Set (H1Space V)) ⊆ { v | SupportedInB (v.d1 i) } := by
    rintro _ ⟨f, rfl⟩
    exact embedL2R3_supportedInB (pderivCcInfB i f)
  exact closure_minimal hsub hcl u.2

lemma H02.supportedInB_val (u : H02 V) : SupportedInB u.1.val := by
  have hcl : IsClosed { v : H2Space V | SupportedInB v.val } :=
    (isClosed_supportedInB (V := V)).preimage H2Space.valCLM.continuous
  have hsub : ((embedH2 (V := V)).range : Set (H2Space V)) ⊆ { v | SupportedInB v.val } := by
    rintro _ ⟨f, rfl⟩
    exact embedL2R3_supportedInB f
  exact closure_minimal hsub hcl u.2

lemma H02.supportedInB_d1 (u : H02 V) (i : Fin 3) : SupportedInB (u.1.d1 i) := by
  have hcl : IsClosed { v : H2Space V | SupportedInB (v.d1 i) } :=
    (isClosed_supportedInB (V := V)).preimage (H2Space.d1CLM i).continuous
  have hsub : ((embedH2 (V := V)).range : Set (H2Space V)) ⊆ { v | SupportedInB (v.d1 i) } := by
    rintro _ ⟨f, rfl⟩
    exact embedL2R3_supportedInB (pderivCcInfB i f)
  exact closure_minimal hsub hcl u.2

lemma H02.supportedInB_d2 (u : H02 V) (i j : Fin 3) : SupportedInB (u.1.d2 i j) := by
  have hcl : IsClosed { v : H2Space V | SupportedInB (v.d2 i j) } :=
    (isClosed_supportedInB (V := V)).preimage (H2Space.d2CLM i j).continuous
  have hsub : ((embedH2 (V := V)).range : Set (H2Space V)) ⊆ { v | SupportedInB (v.d2 i j) } := by
    rintro _ ⟨f, rfl⟩
    exact embedL2R3_supportedInB (pderivCcInfB j (pderivCcInfB i f))
  exact closure_minimal hsub hcl u.2

lemma denseRange_embedH01 : DenseRange (embedH01 (V := V)) := by
  rw [DenseRange, dense_iff_closure_eq]
  ext ⟨u, hu⟩
  simp only [mem_univ, iff_true]
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨v, hv_mem, hv_dist⟩ := Metric.mem_closure_iff.mp hu ε hε
  rcases hv_mem with ⟨f, rfl⟩
  exact ⟨embedH01 f, ⟨f, rfl⟩, hv_dist⟩

lemma denseRange_embedH02 : DenseRange (embedH02 (V := V)) := by
  rw [DenseRange, dense_iff_closure_eq]
  ext ⟨u, hu⟩
  simp only [mem_univ, iff_true]
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨v, hv_mem, hv_dist⟩ := Metric.mem_closure_iff.mp hu ε hε
  rcases hv_mem with ⟨f, rfl⟩
  exact ⟨embedH02 f, ⟨f, rfl⟩, hv_dist⟩

lemma poincare_ccInfB (f : CcInfB V) :
    ‖embedL2R3 f‖ ≤ 2 * ‖embedL2R3 (pderivCcInfB 0 f)‖ := by
  let e : Vec 3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hsupp_box : ∀ x : Vec 3, x ∉ unitBall → f.1 x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hm => hx (CcInfB.tsupport_subset f hm)
  have hcont_line : ∀ y : Fin 2 → ℝ, Continuous (fun s : ℝ => e.symm (s, y)) := fun y =>
    continuous_pi fun k => by
      fin_cases k
      · change Continuous (fun s : ℝ => s); exact continuous_id
      · change Continuous (fun _ : ℝ => y 0); exact continuous_const
      · change Continuous (fun _ : ℝ => y 1); exact continuous_const
  have hline : ∀ (y : Fin 2 → ℝ) (t : ℝ),
      ‖f.1 (e.symm (t, y))‖ ^ 2 ≤ 2 * ∫ s in Set.Icc (-1 : ℝ) 1, ‖pderiv 0 f.1 (e.symm (s, y))‖ ^ 2 := by
    intro y t
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · have hpt : ∀ s : ℝ, HasDerivAt (fun r => f.1 (e.symm (r, y)))
          (pderiv 0 f.1 (e.symm (s, y))) s := fun s => by
        have hline_eq : ∀ r : ℝ, e.symm (r, y) = e.symm (s, y) + (r - s) • eVec 0 := fun r => by
          ext k
          fin_cases k
          · simp [e, MeasurableEquiv.piFinSuccAbove, eVec]
          · change y 0 = y 0 + (r - s) * 0; ring
          · change y 1 = y 1 + (r - s) * 0; ring
        have hfun : (fun r => f.1 (e.symm (r, y))) = fun r => f.1 (e.symm (s, y) + (r - s) • eVec 0) :=
          funext fun r => congrArg f.1 (hline_eq r)
        rw [hfun]
        have h1 : HasDerivAt (fun t : ℝ => f.1 (e.symm (s, y) + t • eVec 0))
            (pderiv 0 f.1 (e.symm (s, y))) 0 :=
          hasDerivAt_pderiv_line (f := f.1) (x := e.symm (s, y)) 0
            ((CcInfB.contDiff f).differentiable (by simp) _)
        have h2 : HasDerivAt (fun r : ℝ => r - s) 1 s := (hasDerivAt_id s).sub_const s
        simpa [Function.comp_def] using h1.scomp_of_eq s h2 (sub_self s).symm
      have hneg1 : f.1 (e.symm (-1, y)) = 0 := by
        apply hsupp_box
        intro hmem
        have h0 := coord_abs_le_euclNorm (e.symm (-1, y)) 0
        have he0 : (e.symm (-1, y)) 0 = -1 := by simp [e, MeasurableEquiv.piFinSuccAbove]
        rw [he0, abs_neg, abs_one] at h0
        linarith [(mem_unitBall_iff_euclNorm _).mp hmem]
      have hftc : f.1 (e.symm (t, y)) = ∫ s in (-1 : ℝ)..t, pderiv 0 f.1 (e.symm (s, y)) := by
        have hint : IntervalIntegrable (fun s => pderiv 0 f.1 (e.symm (s, y))) volume (-1) t :=
          ((pderiv_contDiff 0 (CcInfB.contDiff f)).continuous.comp (hcont_line y)).intervalIntegrable _ _
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hpt s) hint
        rw [hneg1, sub_zero] at h
        exact h.symm
      rw [hftc]
      have hcont_n : Continuous (fun s : ℝ => ‖pderiv 0 f.1 (e.symm (s, y))‖) :=
        ((pderiv_contDiff 0 (CcInfB.contDiff f)).continuous.comp (hcont_line y)).norm
      have hle_norm : ‖∫ s in (-1 : ℝ)..t, pderiv 0 f.1 (e.symm (s, y))‖ ≤
          ∫ s in Set.Icc (-1 : ℝ) 1, ‖pderiv 0 f.1 (e.symm (s, y))‖ := by
        rw [intervalIntegral.integral_of_le ht.1]
        calc
          ‖∫ s in Set.Ioc (-1 : ℝ) t, pderiv 0 f.1 (e.symm (s, y))‖
              ≤ ∫ s in Set.Ioc (-1 : ℝ) t, ‖pderiv 0 f.1 (e.symm (s, y))‖ :=
                norm_integral_le_integral_norm _
          _ ≤ ∫ s in Set.Icc (-1 : ℝ) 1, ‖pderiv 0 f.1 (e.symm (s, y))‖ :=
                setIntegral_mono_set hcont_n.integrableOn_Icc (Eventually.of_forall fun _ => norm_nonneg _)
                  (Eventually.of_forall fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩)
      have hcs : (∫ s in Set.Icc (-1 : ℝ) 1, ‖pderiv 0 f.1 (e.symm (s, y))‖) ^ 2 ≤
          2 * ∫ s in Set.Icc (-1 : ℝ) 1, ‖pderiv 0 f.1 (e.symm (s, y))‖ ^ 2 := by
        have h_intg : IntegrableOn (fun s => ‖pderiv 0 f.1 (e.symm (s, y))‖) (Set.Icc (-1) 1) volume :=
          hcont_n.integrableOn_Icc
        have h_intg2 : IntegrableOn (fun s => ‖pderiv 0 f.1 (e.symm (s, y))‖ ^ 2) (Set.Icc (-1) 1) volume :=
          (hcont_n.pow 2).integrableOn_Icc
        set I1 := ∫ s in Set.Icc (-1 : ℝ) 1, ‖pderiv 0 f.1 (e.symm (s, y))‖
        set I2 := ∫ s in Set.Icc (-1 : ℝ) 1, ‖pderiv 0 f.1 (e.symm (s, y))‖ ^ 2
        have hnonneg : 0 ≤ ∫ s in Set.Icc (-1 : ℝ) 1, (‖pderiv 0 f.1 (e.symm (s, y))‖ - I1 / 2) ^ 2 :=
          setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
        have hexp : ∫ s in Set.Icc (-1 : ℝ) 1, (‖pderiv 0 f.1 (e.symm (s, y))‖ - I1 / 2) ^ 2 =
            I2 - I1 ^ 2 / 2 := by
          have hsub : ∀ s, (‖pderiv 0 f.1 (e.symm (s, y))‖ - I1 / 2) ^ 2 =
              (‖pderiv 0 f.1 (e.symm (s, y))‖ ^ 2 - I1 * ‖pderiv 0 f.1 (e.symm (s, y))‖) + (I1 / 2) ^ 2 :=
            fun _ => by ring
          simp_rw [hsub]
          have h_sub : IntegrableOn (fun s => ‖pderiv 0 f.1 (e.symm (s, y))‖ ^ 2 -
              I1 * ‖pderiv 0 f.1 (e.symm (s, y))‖) (Set.Icc (-1) 1) volume :=
            h_intg2.sub (h_intg.const_mul I1)
          have h_c : IntegrableOn (fun _ : ℝ => (I1 / 2) ^ 2) (Set.Icc (-1) 1) volume :=
            integrableOn_const (hs := measure_Icc_lt_top.ne)
          rw [integral_add h_sub h_c,
              integral_sub h_intg2 (h_intg.const_mul I1),
              integral_const_mul, setIntegral_const, Measure.real_def, Real.volume_Icc]
          simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - -1), smul_eq_mul]
          ring
        linarith
      nlinarith [norm_nonneg (∫ s in (-1 : ℝ)..t, pderiv 0 f.1 (e.symm (s, y))),
        setIntegral_nonneg (s := Set.Icc (-1 : ℝ) 1) (μ := volume) measurableSet_Icc
          (fun s _ => norm_nonneg (pderiv 0 f.1 (e.symm (s, y))))]
    · have hzero : f.1 (e.symm (t, y)) = 0 := by
        apply hsupp_box
        intro hmem
        have h0 := coord_abs_le_euclNorm (e.symm (t, y)) 0
        have he0 : (e.symm (t, y)) 0 = t := by simp [e, MeasurableEquiv.piFinSuccAbove]
        rw [he0] at h0
        have hlt : |t| < 1 := lt_of_le_of_lt h0 ((mem_unitBall_iff_euclNorm _).mp hmem)
        exact ht (abs_le.mp hlt.le)
      rw [hzero, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _)
  have hL2_sq : ∀ g : CcInfB V, ‖embedL2R3 g‖ ^ 2 = ∫ x : Vec 3, ‖g.1 x‖ ^ 2 := fun g => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ((embedL2R3_coeFn g).mono fun x hx => ?_)
    dsimp only
    rw [hx, real_inner_self_eq_norm_sq]
  have hsq : ‖embedL2R3 f‖ ^ 2 ≤ 4 * ‖embedL2R3 (pderivCcInfB 0 f)‖ ^ 2 := by
    rw [hL2_sq f, hL2_sq (pderivCcInfB 0 f)]
    change ∫ x : Vec 3, ‖f.1 x‖ ^ 2 ≤ 4 * ∫ x : Vec 3, ‖pderiv 0 f.1 x‖ ^ 2
    have hf_cont : Continuous (fun x : Vec 3 => ‖f.1 x‖ ^ 2) :=
      (CcInfB.contDiff f).continuous.norm.pow 2
    have hf_cs : HasCompactSupport (fun x : Vec 3 => ‖f.1 x‖ ^ 2) :=
      (CcInfB.hasCompactSupport f).comp_left (g := fun v : V => ‖v‖ ^ 2) (by simp)
    have hf_int : Integrable (fun x : Vec 3 => ‖f.1 x‖ ^ 2) volume :=
      hf_cont.integrable_of_hasCompactSupport hf_cs
    have hdf_cont : Continuous (fun x : Vec 3 => ‖pderiv 0 f.1 x‖ ^ 2) :=
      (pderiv_contDiff 0 (CcInfB.contDiff f)).continuous.norm.pow 2
    have hdf_cs : HasCompactSupport (fun x : Vec 3 => ‖pderiv 0 f.1 x‖ ^ 2) :=
      (hasCompactSupport_pderiv 0 (CcInfB.hasCompactSupport f)).comp_left
        (g := fun v : V => ‖v‖ ^ 2) (by simp)
    have hdf_int : Integrable (fun x : Vec 3 => ‖pderiv 0 f.1 x‖ ^ 2) volume :=
      hdf_cont.integrable_of_hasCompactSupport hdf_cs
    have hf_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => ‖f.1 (e.symm p)‖ ^ 2)
        (volume.prod volume) := hmp.symm.integrable_comp_of_integrable hf_int
    have hdf_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => ‖pderiv 0 f.1 (e.symm p)‖ ^ 2)
        (volume.prod volume) := hmp.symm.integrable_comp_of_integrable hdf_int
    rw [← hmp.symm.integral_comp' (g := fun x => ‖f.1 x‖ ^ 2),
        ← hmp.symm.integral_comp' (g := fun x => ‖pderiv 0 f.1 x‖ ^ 2)]
    rw [integral_prod_symm _ hf_prod,
        integral_prod_symm _ hdf_prod,
        ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
      (hdf_prod.integral_prod_right.const_mul 4)
      (Eventually.of_forall fun y => ?_)
    have ht_zero : ∀ t : ℝ, t ∉ Set.Icc (-1 : ℝ) 1 → ‖f.1 (e.symm (t, y))‖ ^ 2 = 0 := fun t ht => by
      have hz : f.1 (e.symm (t, y)) = 0 := by
        apply hsupp_box
        intro hmem
        have h0 := coord_abs_le_euclNorm (e.symm (t, y)) 0
        have he0 : (e.symm (t, y)) 0 = t := by simp [e, MeasurableEquiv.piFinSuccAbove]
        rw [he0] at h0
        exact ht (abs_le.mp (lt_of_le_of_lt h0 ((mem_unitBall_iff_euclNorm _).mp hmem)).le)
      simp [hz]
    have h1 : ∫ t : ℝ, ‖f.1 (e.symm (t, y))‖ ^ 2 =
        ∫ t in Set.Icc (-1 : ℝ) 1, ‖f.1 (e.symm (t, y))‖ ^ 2 := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1; funext t
      by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
      · simp [Set.indicator_of_mem ht]
      · simp [Set.indicator_of_notMem ht, ht_zero t ht]
    dsimp only
    rw [h1]
    have h2 : ∫ t in Set.Icc (-1 : ℝ) 1, ‖f.1 (e.symm (t, y))‖ ^ 2 ≤
        ∫ _t in Set.Icc (-1 : ℝ) 1, (2 * ∫ s in Set.Icc (-1 : ℝ) 1, ‖pderiv 0 f.1 (e.symm (s, y))‖ ^ 2) := by
      refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
        (fun t _ => hline y t)
      exact (((CcInfB.contDiff f).continuous.comp (hcont_line y)).norm.pow 2).integrableOn_Icc
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc] at h2
    simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - -1), smul_eq_mul] at h2
    have h3 : ∫ s in Set.Icc (-1 : ℝ) 1, ‖pderiv 0 f.1 (e.symm (s, y))‖ ^ 2 ≤
        ∫ s : ℝ, ‖pderiv 0 f.1 (e.symm (s, y))‖ ^ 2 := by
      refine setIntegral_le_integral ?_ (Eventually.of_forall fun _ => sq_nonneg _)
      have hcs : HasCompactSupport (fun s : ℝ => ‖pderiv 0 f.1 (e.symm (s, y))‖ ^ 2) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun s hs => ?_
        by_contra hnot
        have hz : pderiv 0 f.1 (e.symm (s, y)) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => by
            have hmem := CcInfB.tsupport_subset (pderivCcInfB 0 f) hm
            have h0 := coord_abs_le_euclNorm (e.symm (s, y)) 0
            have he0 : (e.symm (s, y)) 0 = s := by simp [e, MeasurableEquiv.piFinSuccAbove]
            rw [he0] at h0
            exact hnot (abs_le.mp (lt_of_le_of_lt h0 ((mem_unitBall_iff_euclNorm _).mp hmem)).le)
        exact hs (by simp [hz])
      exact (((pderiv_contDiff 0 (CcInfB.contDiff f)).continuous.comp (hcont_line y)).norm.pow 2).integrable_of_hasCompactSupport hcs
    linarith
  nlinarith [norm_nonneg (embedL2R3 f), norm_nonneg (embedL2R3 (pderivCcInfB 0 f))]

lemma H01.poincare_val_le_d1 (u : H01 V) : ‖u.1.val‖ ≤ 2 * ‖u.1.d1 0‖ := by
  have hcl : IsClosed { v : H1Space V | ‖v.val‖ ≤ 2 * ‖v.d1 0‖ } :=
    isClosed_le H1Space.valCLM.continuous.norm
      (continuous_const.mul (H1Space.d1CLM 0).continuous.norm)
  have hsub : ((embedH1 (V := V)).range : Set (H1Space V)) ⊆ { v | ‖v.val‖ ≤ 2 * ‖v.d1 0‖ } := by
    rintro _ ⟨f, rfl⟩
    exact poincare_ccInfB f
  exact closure_minimal hsub hcl u.2

lemma H01.poincare_val_le_homNorm (u : H01 V) : ‖u.1.val‖ ≤ 2 * H01.homNorm u :=
  (H01.poincare_val_le_d1 u).trans (mul_le_mul_of_nonneg_left (H1Space.norm_d1_le_homNorm u.1 0) (by norm_num))

lemma H01.norm_le_sqrt5_homNorm (u : H01 V) : ‖u‖ ≤ Real.sqrt 5 * H01.homNorm u := by
  have hnn : 0 ≤ H01.homNorm u := H1Space.homNorm_nonneg u.1
  have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt 5 * H01.homNorm u) ^ 2 := by
    change ‖u.1‖ ^ 2 ≤ _
    rw [H1Space.norm_sq_eq_val_add_homNorm, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    have hp := H01.poincare_val_le_homNorm u
    have hpsq : ‖u.1.val‖ ^ 2 ≤ (2 * H01.homNorm u) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg u.1.val]) hp
    change ‖u.1.val‖ ^ 2 + (H01.homNorm u) ^ 2 ≤ 5 * (H01.homNorm u) ^ 2
    nlinarith
  nlinarith [norm_nonneg u, mul_nonneg (Real.sqrt_nonneg 5) hnn]

lemma H02.poincare_d1_le_d2 (u : H02 V) (i : Fin 3) : ‖u.1.d1 i‖ ≤ 2 * ‖u.1.d2 i 0‖ := by
  have hcl : IsClosed { v : H2Space V | ‖v.d1 i‖ ≤ 2 * ‖v.d2 i 0‖ } :=
    isClosed_le (H2Space.d1CLM i).continuous.norm
      (continuous_const.mul (H2Space.d2CLM i 0).continuous.norm)
  have hsub : ((embedH2 (V := V)).range : Set (H2Space V)) ⊆ { v | ‖v.d1 i‖ ≤ 2 * ‖v.d2 i 0‖ } := by
    rintro _ ⟨f, rfl⟩
    exact poincare_ccInfB (pderivCcInfB i f)
  exact closure_minimal hsub hcl u.2

lemma H02.poincare_val_le_d1 (u : H02 V) : ‖u.1.val‖ ≤ 2 * ‖u.1.d1 0‖ := by
  have hcl : IsClosed { v : H2Space V | ‖v.val‖ ≤ 2 * ‖v.d1 0‖ } :=
    isClosed_le H2Space.valCLM.continuous.norm
      (continuous_const.mul (H2Space.d1CLM 0).continuous.norm)
  have hsub : ((embedH2 (V := V)).range : Set (H2Space V)) ⊆ { v | ‖v.val‖ ≤ 2 * ‖v.d1 0‖ } := by
    rintro _ ⟨f, rfl⟩
    exact poincare_ccInfB f
  exact closure_minimal hsub hcl u.2

lemma H02.norm_le_five_homNorm (u : H02 V) : ‖u‖ ≤ 5 * H02.homNorm u := by
  have hnn : 0 ≤ H02.homNorm u := H2Space.homNorm_nonneg u.1
  have hd1 : ∀ i : Fin 3, ‖u.1.d1 i‖ ^ 2 ≤ 4 * ‖u.1.d2 i 0‖ ^ 2 := fun i => by
    have h := H02.poincare_d1_le_d2 u i
    nlinarith [norm_nonneg (u.1.d1 i), norm_nonneg (u.1.d2 i 0)]
  have hval : ‖u.1.val‖ ^ 2 ≤ 16 * ‖u.1.d2 0 0‖ ^ 2 := by
    have h1 := H02.poincare_val_le_d1 u
    have h2 := H02.poincare_d1_le_d2 u 0
    nlinarith [norm_nonneg u.1.val, norm_nonneg (u.1.d1 0), norm_nonneg (u.1.d2 0 0)]
  have hsum1 : ∑ i : Fin 3, ‖u.1.d1 i‖ ^ 2 ≤ 4 * (H02.homNorm u) ^ 2 := by
    calc
      ∑ i : Fin 3, ‖u.1.d1 i‖ ^ 2 ≤ ∑ i : Fin 3, 4 * ‖u.1.d2 i 0‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hd1 i
      _ = 4 * ∑ i : Fin 3, ‖u.1.d2 i 0‖ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 4 * ∑ i : Fin 3, ∑ j : Fin 3, ‖u.1.d2 i j‖ ^ 2 := by
        gcongr with i _
        exact Finset.single_le_sum (f := fun j => ‖u.1.d2 i j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 3))
      _ = 4 * (H02.homNorm u) ^ 2 := by rw [H02.homNorm, H2Space.homNorm_sq]
  have hval_hom : ‖u.1.val‖ ^ 2 ≤ 16 * (H02.homNorm u) ^ 2 := by
    have h00 : ‖u.1.d2 0 0‖ ≤ H02.homNorm u := H2Space.norm_d2_le_homNorm u.1 0 0
    have h00sq : ‖u.1.d2 0 0‖ ^ 2 ≤ (H02.homNorm u) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (u.1.d2 0 0)]) h00
    linarith
  have hsq : ‖u‖ ^ 2 ≤ (5 * H02.homNorm u) ^ 2 := by
    change ‖u.1‖ ^ 2 ≤ _
    rw [H2Space.norm_sq_eq]
    have h2 : ∑ i : Fin 3, ∑ j : Fin 3, ‖u.1.d2 i j‖ ^ 2 = (H02.homNorm u) ^ 2 :=
      (H2Space.homNorm_sq u.1).symm
    nlinarith
  nlinarith [norm_nonneg u, hnn]

omit [CompleteSpace V] in

theorem denseRange_embedL2B : DenseRange (embedL2B (V := V)) := by
  classical
  rw [DenseRange, dense_iff_closure_eq]
  ext f
  simp only [mem_univ, iff_true]
  rw [Metric.mem_closure_iff]
  intro ε hε
  have htend : Tendsto (fun n : ℕ => ∫ x in unitBall,
      (if x ∈ openBallE (1 - 1 / ((n : ℝ) + 2)) then (0 : ℝ) else ‖(f : Vec 3 → V) x‖ ^ 2))
      atTop (𝓝 0) := by
    have hdom : IntegrableOn (fun x => ‖(f : Vec 3 → V) x‖ ^ 2) unitBall volume :=
      ((Lp.memLp f).integrable_norm_rpow (by norm_num) (by norm_num)).congr
        (Eventually.of_forall fun x => by simp)
    have hpt : ∀ᵐ x ∂(volume.restrict unitBall),
        Tendsto (fun n : ℕ => if x ∈ openBallE (1 - 1 / ((n : ℝ) + 2)) then (0 : ℝ)
          else ‖(f : Vec 3 → V) x‖ ^ 2) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem unitBall_measurableSet] with x hx
      have hxlt : euclNorm x < 1 := (mem_unitBall_iff_euclNorm x).mp hx
      have hpos : 0 < 1 - euclNorm x := sub_pos.mpr hxlt
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - euclNorm x))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have h1 : 1 / ((n : ℝ) + 2) < 1 - euclNorm x := by
        rw [div_lt_iff₀ (by positivity)]
        have hN' : 1 / (1 - euclNorm x) < (n : ℝ) + 2 := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        have := (div_lt_iff₀ hpos).mp hN'
        linarith
      have hmem : x ∈ openBallE (1 - 1 / ((n : ℝ) + 2)) := by
        show euclNorm x < 1 - 1 / ((n : ℝ) + 2); linarith
      simp only [hmem, ↓reduceIte]
    simpa using tendsto_integral_of_dominated_convergence (fun x => ‖(f : Vec 3 → V) x‖ ^ 2)
      (fun n => by
        have hopen : IsOpen (openBallE (1 - 1 / ((n : ℝ) + 2))) := by
          rw [openBallE_eq_preimage]; exact Metric.isOpen_ball.preimage toE3.continuous
        have heq : (fun x : Vec 3 => if x ∈ openBallE (1 - 1 / ((n : ℝ) + 2)) then (0 : ℝ)
            else ‖(f : Vec 3 → V) x‖ ^ 2) =
            (openBallE (1 - 1 / ((n : ℝ) + 2)))ᶜ.indicator (fun x => ‖(f : Vec 3 → V) x‖ ^ 2) := by
          funext x
          by_cases hm : x ∈ openBallE (1 - 1 / ((n : ℝ) + 2))
          · simp only [hm, ↓reduceIte]; rw [Set.indicator_of_notMem (by simpa using hm)]
          · simp only [hm, ↓reduceIte]; rw [Set.indicator_of_mem (by simpa using hm)]
        rw [heq]
        exact hdom.aestronglyMeasurable.indicator hopen.measurableSet.compl)
      hdom
      (fun n => Eventually.of_forall fun x => by
        by_cases hm : x ∈ openBallE (1 - 1 / ((n : ℝ) + 2))
        · simp only [hm, ↓reduceIte, Real.norm_eq_abs, abs_zero]; exact sq_nonneg _
        · simp only [hm, ↓reduceIte, Real.norm_eq_abs]
          exact le_of_eq (abs_of_nonneg (sq_nonneg _)))
      hpt
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ((ε / 2) ^ 2) (by positivity)
  set r : ℝ := 1 - 1 / ((N : ℝ) + 2)
  have hr_pos : 0 < r := by
    have : 1 / ((N : ℝ) + 2) ≤ 1 / 2 := by
      gcongr; linarith [Nat.cast_nonneg (α := ℝ) N]
    linarith
  have hr_lt : r < 1 := by
    have : 0 < 1 / ((N : ℝ) + 2) := by positivity
    linarith
  have hopen_r : IsOpen (openBallE r) := by
    rw [openBallE_eq_preimage]; exact Metric.isOpen_ball.preimage toE3.continuous
  have hfr_mem : MemLp ((openBallE r).indicator (f : Vec 3 → V)) 2 volume := by
    have hsub : openBallE r ⊆ unitBall := fun x hx =>
      (mem_unitBall_iff_euclNorm x).mpr (lt_trans hx hr_lt)
    rw [memLp_indicator_iff_restrict hopen_r.measurableSet.nullMeasurableSet]
    exact (Lp.memLp f).mono_measure (Measure.restrict_mono hsub le_rfl)
  set fr : L2R3 V := hfr_mem.toLp _
  set rOut : ℝ := (r + 1) / 2 with hrOut_eq
  have hrOut_gt : r < rOut := by linarith
  have hrOut_lt : rOut < 1 := by linarith
  let b : ContDiffBump (0 : EuclVec) := ⟨r, rOut, hr_pos, hrOut_gt⟩
  let χ : Vec 3 → ℝ := fun x => b (toE3 x)
  have hχ_cd : ContDiff ℝ ∞ χ := b.contDiff.comp toE3.contDiff
  have hχ_supp : tsupport χ ⊆ closedBallE rOut := by
    intro x hx
    have h1 : toE3 x ∈ tsupport b := by
      rw [tsupport] at hx ⊢
      have hsub : Function.support χ ⊆ toE3 ⁻¹' Function.support b := fun y hy => hy
      exact closure_minimal (hsub.trans (preimage_mono subset_closure))
        (isClosed_closure.preimage toE3.continuous) hx
    rw [b.tsupport_eq] at h1
    rwa [closedBallE_eq_preimage]
  have hχ_cs : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (closedBallE_isCompact rOut)
      (subset_closure.trans hχ_supp)
  have hχ_one : ∀ x ∈ openBallE r, χ x = 1 := fun x hx => by
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, norm_toE3]
    exact le_of_lt hx
  have hχ_bound : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => ⟨b.nonneg, b.le_one⟩
  have hfrE_mem : MemLp (fun y : EuclVec => (fr : Vec 3 → V) (ofE3 y)) 2 volume :=
    (Lp.memLp fr).comp_measurePreserving ofE3_measurePreserving
  set frE : Lp V 2 (volume : Measure EuclVec) := hfrE_mem.toLp _
  have hdenseE := SchwartzMap.denseRange_toLpCLM (E := EuclVec) (F := V)
    (p := 2) (μ := (volume : Measure EuclVec)) ENNReal.ofNat_ne_top
  obtain ⟨_, ⟨g, rfl⟩, hgE_dist⟩ := Metric.mem_closure_iff.mp (hdenseE frE) (ε / 2) (by positivity)
  let ψ : CcInfB V :=
    ⟨fun x => χ x • g (toE3 x),
     hχ_cd.smul ((g.smooth ⊤).comp toE3.contDiff),
     hχ_cs.smul_right,
     (tsupport_smul_subset_left χ (fun x => g (toE3 x))).trans
       (hχ_supp.trans (closedBallE_subset_unitBall hrOut_lt))⟩
  refine ⟨embedL2B ψ, ⟨ψ, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have htri : ‖f - embedL2B ψ‖ ≤ ‖f - restrictB fr‖ + ‖restrictB fr - embedL2B ψ‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (f - restrictB fr) (restrictB fr - embedL2B ψ)
  have hpart1 : ‖f - restrictB fr‖ < ε / 2 := by
    have hsq1 : ‖f - restrictB fr‖ ^ 2 < (ε / 2) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun x => ⟪((f - restrictB fr : L2B V) : Vec 3 → V) x,
            ((f - restrictB fr : L2B V) : Vec 3 → V) x⟫) =ᵐ[volume.restrict unitBall]
          fun x => if x ∈ openBallE r then (0 : ℝ) else ‖(f : Vec 3 → V) x‖ ^ 2 := by
        filter_upwards [Lp.coeFn_sub f (restrictB fr), restrictB_coeFn fr,
          ae_restrict_of_ae (s := unitBall) (MemLp.coeFn_toLp hfr_mem)] with x hsub hres hfr'
        rw [hsub, Pi.sub_apply, hres, hfr']
        by_cases hx : x ∈ openBallE r
        · simp [hx]
        · simp [hx]
      rw [integral_congr_ae hae]
      have hN' := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg unitBall_measurableSet
        fun x _ => by split_ifs <;> positivity)] at hN'
      exact hN'
    nlinarith [norm_nonneg (f - restrictB fr)]
  have hpart2 : ‖restrictB fr - embedL2B ψ‖ < ε / 2 := by
    have hsq2 : ‖restrictB fr - embedL2B ψ‖ ^ 2 ≤ ‖frE - SchwartzMap.toLpCLM ℝ V 2 volume g‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
      have h_lhs : ∫ x in unitBall, ⟪((restrictB fr - embedL2B ψ : L2B V) : Vec 3 → V) x,
            ((restrictB fr - embedL2B ψ : L2B V) : Vec 3 → V) x⟫ ≤
          ∫ x : Vec 3, ‖(fr : Vec 3 → V) x - g (toE3 x)‖ ^ 2 := by
        have hae1 : (fun x => ⟪((restrictB fr - embedL2B ψ : L2B V) : Vec 3 → V) x,
              ((restrictB fr - embedL2B ψ : L2B V) : Vec 3 → V) x⟫) =ᵐ[volume.restrict unitBall]
            fun x => ‖(fr : Vec 3 → V) x - χ x • g (toE3 x)‖ ^ 2 := by
          filter_upwards [Lp.coeFn_sub (restrictB fr) (embedL2B ψ), restrictB_coeFn fr,
            embedL2B_coeFn ψ] with x h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3, real_inner_self_eq_norm_sq]
        rw [integral_congr_ae hae1]
        have hle_pt : ∀ᵐ x ∂(volume.restrict unitBall),
            ‖(fr : Vec 3 → V) x - χ x • g (toE3 x)‖ ^ 2 ≤ ‖(fr : Vec 3 → V) x - g (toE3 x)‖ ^ 2 := by
          filter_upwards [ae_restrict_of_ae (s := unitBall) (MemLp.coeFn_toLp hfr_mem)] with x hx
          rw [hx]
          by_cases hm : x ∈ openBallE r
          · rw [Set.indicator_of_mem hm, hχ_one x hm, one_smul]
          · rw [Set.indicator_of_notMem hm, zero_sub, zero_sub, norm_neg, norm_neg, norm_smul,
                Real.norm_of_nonneg (hχ_bound x).1]
            have h1 : χ x * ‖g (toE3 x)‖ ≤ ‖g (toE3 x)‖ :=
              mul_le_of_le_one_left (norm_nonneg _) (hχ_bound x).2
            have hnn : 0 ≤ χ x * ‖g (toE3 x)‖ := mul_nonneg (hχ_bound x).1 (norm_nonneg _)
            nlinarith [norm_nonneg (g (toE3 x))]
        have hint_rhs : Integrable (fun x : Vec 3 => ‖(fr : Vec 3 → V) x - g (toE3 x)‖ ^ 2) volume := by
          have hgLp : MemLp (fun x : Vec 3 => g (toE3 x)) 2 volume :=
            (g.memLp 2 (by norm_num) volume).comp_measurePreserving toE3_measurePreserving
          exact (((Lp.memLp fr).sub hgLp).integrable_norm_rpow (by norm_num) (by norm_num)).congr
            (Eventually.of_forall fun x => by simp)
        calc
          ∫ x in unitBall, ‖(fr : Vec 3 → V) x - χ x • g (toE3 x)‖ ^ 2
              ≤ ∫ x in unitBall, ‖(fr : Vec 3 → V) x - g (toE3 x)‖ ^ 2 :=
                integral_mono_ae
                  (((Lp.memLp (restrictB fr - embedL2B ψ)).integrable_norm_rpow (by norm_num) (by norm_num)).congr
                    (by
                      filter_upwards [Lp.coeFn_sub (restrictB fr) (embedL2B ψ), restrictB_coeFn fr,
                        embedL2B_coeFn ψ] with x h1 h2 h3
                      change ‖((restrictB fr - embedL2B ψ : L2B V) : Vec 3 → V) x‖ ^ (2 : ℝ) = _
                      rw [h1, Pi.sub_apply, h2, h3, Real.rpow_two]))
                  hint_rhs.integrableOn hle_pt
          _ ≤ ∫ x : Vec 3, ‖(fr : Vec 3 → V) x - g (toE3 x)‖ ^ 2 :=
                setIntegral_le_integral hint_rhs (Eventually.of_forall fun _ => sq_nonneg _)
      have h_rhs : ∫ x : Vec 3, ‖(fr : Vec 3 → V) x - g (toE3 x)‖ ^ 2 =
          ∫ y : EuclVec, ⟪((frE - SchwartzMap.toLpCLM ℝ V 2 volume g : Lp V 2 volume) : EuclVec → V) y,
            ((frE - SchwartzMap.toLpCLM ℝ V 2 volume g : Lp V 2 volume) : EuclVec → V) y⟫ := by
        rw [← ofE3_measurePreserving.integral_comp ofE3.toHomeomorph.measurableEmbedding
          (fun x => ‖(fr : Vec 3 → V) x - g (toE3 x)‖ ^ 2)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub frE (SchwartzMap.toLpCLM ℝ V 2 volume g),
          MemLp.coeFn_toLp hfrE_mem, SchwartzMap.coeFn_toLp g (p := 2) (by norm_num) volume] with y h1 h2 h3
        rw [h1, Pi.sub_apply, h2, show (SchwartzMap.toLpCLM ℝ V 2 volume g : EuclVec → V) y = g y from h3,
            real_inner_self_eq_norm_sq, toE3_ofE3]
      linarith
    have hlt : ‖frE - SchwartzMap.toLpCLM ℝ V 2 volume g‖ < ε / 2 := by
      simpa [dist_eq_norm, norm_sub_rev] using hgE_dist
    nlinarith [norm_nonneg (restrictB fr - embedL2B ψ),
      norm_nonneg (frE - SchwartzMap.toLpCLM ℝ V 2 volume g)]
  linarith

end ZeroBoundarySobolev

end Gromov.Physics.Einstein.FlatCorrection
end
