module

public import Gromov.Physics.Shrinking.Vacuum

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Shrinking
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace

abbrev Tensor := Vec 3 → SMat 3

def rescale (c r : ℝ) (A : Tensor) : Tensor := fun x => c • A (r • x)

theorem scale_deriv {f : Vec 3 → ℝ} {x : Vec 3} {r : ℝ}
    (c : ℝ) (hf : DifferentiableAt ℝ f (r • x)) (a : Fin 3) :
    pderiv a (fun y => c * f (r • y)) x = c * r * pderiv a f (r • x) := by
  have he : DifferentiableAt ℝ (fun y => f (r • y)) x :=
    hf.comp x (show DifferentiableAt ℝ (fun y : Vec 3 => r • y) x by fun_prop)
  rw [pderiv_const_mul a c he, pderiv_dilate hf, mul_assoc]

theorem scale_deriv2 {f : Vec 3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : Vec 3) (r : ℝ) (a b : Fin 3) :
    pderiv a (pderiv b (fun y => f (r • y))) x =
    r^2 * pderiv a (pderiv b f) (r • x) := by
  have h : pderiv b (fun y => f (r • y)) = fun y => r * pderiv b f (r • y) :=
    funext fun _ => pderiv_dilate (hf.differentiable (by simp) _) _
  rw [h, scale_deriv r ((pderiv_contDiff b hf).differentiable (by simp) _), sq]

theorem scale_flat_h {h : Tensor} (hh : ContDiff ℝ ∞ h) (x : Vec 3) (r : ℝ) :
    linHamiltonian flatMetric zeroExtrinsic (rescale 1 r h) 0 x =
    r^2 * linHamiltonian flatMetric zeroExtrinsic h 0 (r • x) := by
  rw [linHamiltonian_flat_entrywise, linHamiltonian_flat_entrywise, mul_sub]
  have hc (i j : Fin 3) := contDiff_pi.mp (contDiff_pi.mp hh i) j
  have he (y : Vec 3) : rescale 1 r h y = h (r • y) := one_smul ℝ _
  simp only [he]
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => scale_deriv2 (hc i j) x r i j
  · rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun i _ => scale_deriv2 (hc i i) x r a a

theorem h_expand (A h k : Tensor) (x : Vec 3) :
    linHamiltonian flatMetric A h k x =
    linHamiltonian flatMetric zeroExtrinsic h 0 x +
    2 * ∑ i, ∑ j, ((∑ a, A x i a * A x a j) - (∑ a, A x a a) * A x i j) * h x i j
    + 2 * ∑ i, ∑ j, ((∑ a, A x a a) * matOne 3 i j - A x i j) * k x i j := by
  simp [linHamiltonian, zeroExtrinsic, innerMat_flat, matSquare, traceMat, invMetric_flat, flatMetric,
    matOne, Matrix.one_apply]

theorem scale_h (A k : Tensor) {h : Tensor} (hh : ContDiff ℝ ∞ h) (x : Vec 3) (r : ℝ) :
    linHamiltonian flatMetric (rescale r r A) (rescale 1 r h) (rescale r r k) x =
    r^2 * linHamiltonian flatMetric A h k (r • x) := by
  rw [h_expand, h_expand A, scale_flat_h hh, mul_add, mul_add,
    mul_left_comm (r^2) 2, mul_left_comm (r^2) 2]
  simp only [rescale, Pi.smul_apply, smul_eq_mul]
  congr 1
  · congr 2
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have he : (∑ a, r * A (r • x) i a * (r * A (r • x) a j)) =
        r^2 * ∑ a, A (r • x) i a * A (r • x) a j := by
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by ring
    rw [he, ← mul_sum]
    ring
  · congr 1
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum]
    ring

theorem m_expand (A h k : Tensor) (x : Vec 3) (j : Fin 3) :
    linMomentum flatMetric A h k x j =
    2 * ((∑ i, pderiv i (fun y => k y i j) x) - ∑ a, pderiv j (fun y => k y a a) x) +
    2 * (-(∑ i, ∑ a, h x i a * pderiv a (fun y => A y i j) x)
      - (∑ i, ∑ m, pderiv i (fun y => h y i m) x * A x m j)
      + 1/2 * (∑ m, ∑ b, pderiv m (fun y => h y b b) x * A x m j)
      + 1/2 * (∑ i, ∑ b, A x i b * pderiv j (fun y => h y i b) x)
      + (∑ i, ∑ b, pderiv j (fun y => A y i b) x * h x i b)) := by
  simp [linMomentum, invMetric_flat, covDerivMat_flat, matOne, Matrix.one_apply,
    ite_mul, mul_ite, sum_ite_irrel]

theorem scale_m {A h k : Tensor} (hh : ContDiff ℝ ∞ h) (hk : ContDiff ℝ ∞ k)
    {x : Vec 3} {r : ℝ} (ha : ContDiffAt ℝ ∞ A (r • x)) :
    linMomentum flatMetric (rescale r r A) (rescale 1 r h) (rescale r r k) x =
    r^2 • linMomentum flatMetric A h k (r • x) := by
  funext j
  rw [Pi.smul_apply, smul_eq_mul, m_expand, m_expand]
  have hA (a i j : Fin 3) : pderiv a (fun y => rescale r r A y i j) x =
      r^2 * pderiv a (fun y => A y i j) (r • x) := by
    rw [sq]
    exact scale_deriv r
      ((contDiffAt_pi.mp (contDiffAt_pi.mp ha i) j).differentiableAt (by simp)) a
  have hP (a i j : Fin 3) : pderiv a (fun y => rescale r r k y i j) x =
      r^2 * pderiv a (fun y => k y i j) (r • x) := by
    rw [sq]
    exact scale_deriv r ((contDiff_pi.mp (contDiff_pi.mp hk i) j).differentiable (by simp) _) a
  have hH (a i j : Fin 3) : pderiv a (fun y => rescale 1 r h y i j) x =
      r * pderiv a (fun y => h y i j) (r • x) := by
    have he (y : Vec 3) : rescale 1 r h y = h (r • y) := one_smul ℝ _
    simp only [he]
    exact pderiv_dilate ((contDiff_pi.mp (contDiff_pi.mp hh i) j).differentiable (by simp) _) a
  have ha' (i j : Fin 3) : rescale r r A x i j = r * A (r • x) i j := rfl
  have hh' (i j : Fin 3) : rescale 1 r h x i j = h (r • x) i j := one_mul _
  have hx (a b : ℝ) : r * a * (r * b) = r^2 * (a*b) := by ring
  have hy (a b : ℝ) : a * (r^2 * b) = r^2 * (a*b) := by ring
  simp only [hA, hP, hH, ha', hh', hx, hy, mul_assoc (r^2), ← mul_sum]
  ring

end Gromov.Physics.Shrinking
