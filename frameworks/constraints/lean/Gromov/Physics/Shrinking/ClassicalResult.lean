module

public import Gromov.Physics.Shrinking.Coefficients

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Shrinking
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace

def field (h : Test) (x : Vec 3) : SMat 3 := (h.1 x).val

variable {A : Vec 3 → SMat 3} {r : ℝ} {K : SMat 3} {D : DK} {x : Vec 3}

theorem classical_h (h k : Test) (hK : ∀ i j, A x i j = r * K i j) :
    linHamiltonian flatMetric A (field h) (field k) x =
    linHamiltonian flatMetric zeroExtrinsic (field h) 0 x + r * coeffH r K (data h k x) := by
  have ht : traceMat flatMetric A x = r * ∑ i, K i i := by
    simp [traceMat, invMetric_flat, matOne, Matrix.one_apply, hK, mul_sum]
  have hs (i j : Fin 3) : matSquare flatMetric A x i j = r^2 * ∑ a, K i a * K a j := by
    simp [matSquare, invMetric_flat, matOne, Matrix.one_apply, hK, mul_sum]
    apply sum_congr rfl
    intro a _
    ring
  have hb : (∑ i, ∑ j, (matSquare flatMetric A x i j - traceMat flatMetric A x * A x i j)
      * field h x i j) =
      r^2 * ∑ i, ∑ j, ((∑ a, K i a * K a j) - (∑ b, K b b) * K i j) * field h x i j := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [ht,hs,hK]
    ring
  have hc : (∑ i, ∑ j, (traceMat flatMetric A x * flatMetric x i j - A x i j)
      * field k x i j) =
      r * ∑ i, ∑ j, ((∑ a, K a a) * matOne 3 i j - K i j) * field k x i j := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [ht,hK]
    unfold flatMetric
    ring
  have hz : linHamiltonian flatMetric zeroExtrinsic (field h) 0 x =
      ScalarCurvature.linScalar flatMetric (field h) x := by
    simp [linHamiltonian,innerMat_flat,zeroExtrinsic,matSquare]
  rw [hz,linHamiltonian,innerMat_flat,innerMat_flat,hb,hc,coeffH_apply]
  rw [show (data h k x 0).val = field h x from rfl, show (data h k x 1).val = field k x from rfl]
  exact (show ∀ a b c : ℝ, a + 2 * (r^2 * b) + 2 * (r * c) =
    a + r * (2*r*b + 2*c) from fun a b c => by ring) _ _ _

theorem classical_m (h k : Test) (hK : ∀ i j, A x i j = r * K i j)
    (hD : ∀ a i j, pderiv a (fun y => A y i j) x = r^2 * D a i j) :
    toE3 (linMomentum flatMetric A (field h) (field k) x) =
    toE3 (linMomentum flatMetric zeroExtrinsic 0 (field k) x) + r • coeffM r K D (data h k x) := by
  rw [coeffM_apply, ← map_smul, ← map_add]
  apply congrArg toE3
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, data_deriv,
    show (data h k x 0).val = field h x from rfl, linMomentum, invMetric_flat, covDerivMat_flat,
    zeroExtrinsic, pderiv_const, matOne, Matrix.one_apply, hD, hK, mul_zero, zero_mul,
    sum_const_zero, neg_zero, add_zero, sub_zero]
  simp [ite_mul, mul_ite, sum_ite_irrel]
  unfold field
  rw [← mul_assoc r, mul_comm r 2, mul_assoc]
  apply congrArg (fun a : ℝ => 2 * a)
  rw [mul_add,mul_add,mul_add,mul_sub,mul_neg]
  simp only [← mul_assoc r (2 : ℝ)⁻¹, mul_comm r (2 : ℝ)⁻¹, mul_assoc (2 : ℝ)⁻¹]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · apply congrArg Neg.neg
          simp only [mul_sum]
          exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring
        · simp only [mul_sum]
          exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring
      · apply congrArg (fun a : ℝ => (2 : ℝ)⁻¹ * a)
        simp only [mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring
    · apply congrArg (fun a : ℝ => (2 : ℝ)⁻¹ * a)
      simp only [mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring
  · simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring

end Gromov.Physics.Shrinking
