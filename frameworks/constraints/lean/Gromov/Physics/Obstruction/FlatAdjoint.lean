module

public import Gromov.Physics.Obstruction.Polynomial

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Obstruction
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash Gromov.Physics.Shrinking

def tr (K : SMat 3) : ℝ := ∑ a, K a a
def rev (H : SMat 3) (i j : Fin 3) : ℝ := H i j - tr H * matOne 3 i j
def curvature (K : SMat 3) (i j : Fin 3) : ℝ :=
  (∑ a, K i a * K a j) - tr K * K i j

def drift (v : Vec 3) (Z A : SMat 3) (D : DK) (i j : Fin 3) : ℝ :=
  (∑ l, (v l * D l i j + Z i l * A l j + Z j l * A l i)) -
    tr Z * A i j -
    (∑ m, ∑ l, (Z m l * A m l + v l * D m m l)) * matOne 3 i j

def stress (a : ℝ) (Z A : SMat 3) (i j : Fin 3) : ℝ :=
  2 * (tr Z + a * tr A) * matOne 3 i j - (Z i j + Z j i + 2 * a * A i j)

variable {A : Vec 3 → SMat 3} {N : Vec 3 → ℝ} {V : Vec 3 → Vec 3}
  {x : Vec 3} {H Z : SMat 3} {D : DK}

theorem flat_h
    (hn : ∀ i j, pderiv i (pderiv j N) x = H i j)
    (hv : ∀ i j, pderiv i (fun y => V y j) x = Z i j)
    (hd : ∀ a i j, pderiv a (fun y => A y i j) x = D a i j) (i j : Fin 3) :
    adjEinsteinH flatMetric A N V x i j =
      rev H i j + 2 * N x * curvature (A x) i j + drift (V x) Z (A x) D i j := by
  simp only [adjEinsteinH, ScalarCurvature.adjScalar, hessian_flat, laplacian_flat, ricci_flat,
    divCovec_flat, lieDerivMat, divYK, matSquare, traceMat, covDerivVec_flat, covDerivMat_flat,
    invMetric_flat, hn, hv, hd, rev, curvature, tr, drift]
  simp [flatMetric, matOne, Matrix.one_apply, ite_mul, mul_ite, sum_ite_irrel]
  ring

theorem flat_k (N : Vec 3 → ℝ) (A : Vec 3 → SMat 3)
    (hv : ∀ i j, pderiv i (fun y => V y j) x = Z i j) (i j : Fin 3) :
    adjEinsteinK flatMetric A N V x i j = stress (N x) Z (A x) i j := by
  simp only [adjEinsteinK, divCovec_flat, traceMat, invMetric_flat, lieDerivMetric,
    covDerivVec_flat, hv, stress, tr]
  simp [flatMetric, matOne, Matrix.one_apply]

end Gromov.Physics.Obstruction
