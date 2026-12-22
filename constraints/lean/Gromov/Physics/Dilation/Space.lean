module

public import Gromov.Physics.Einstein.Nonlinear

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Dilation
open Finset MeasureTheory
open Gromov.Physics Einstein
open scoped ContDiff RealInnerProductSpace
open Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Gromov.Lifting ScalarCurvature

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem homogeneous_derivative {F : V → W} {D : V →L[ℝ] V} {c : ℝ} {a : V}
    (h : ∀ z, F (D z) = c • F z) (ha : DifferentiableAt ℝ F a)
    (hb : DifferentiableAt ℝ F (D a)) (v : V) :
    fderiv ℝ F (D a) (D v) = c • fderiv ℝ F a v := by
  have he : F ∘ D = fun z => c • F z := funext h
  have hh := hb.hasFDerivAt.comp a D.hasFDerivAt
  rw [he] at hh
  exact DFunLike.congr_fun (hh.unique (ha.hasFDerivAt.const_smul c)) v

variable {n k : ℕ}

def spatial (r : ℝ) (k : ℕ) : Tower n k V →L[ℝ] Tower n k V :=
  ContinuousLinearMap.pi fun i => r^i.val • (ContinuousLinearMap.proj i)

theorem spatial_apply (r : ℝ) (z : Tower n k V) (i : Fin (k+1)) :
    spatial r k z i = r^i.val • z i := rfl

theorem spatial_zero (r : ℝ) (z : Tower n k V) :
    jetVal0 k (spatial r k z) = jetVal0 k z := by
  change r^0 • jetVal0 k z = _
  rw [pow_zero,one_smul]

theorem spatial_one (r : ℝ) (z : Tower n k V) (h : 1 ≤ k) (i : Fin n) :
    jetVal1 k h i (spatial r k z) = r • jetVal1 k h i z := by
  change r^1 • jetVal1 k h i z = _
  rw [pow_one]

theorem truncate (r : ℝ) (z : Tower n (k+1) V) :
    truncateTower (Nat.le_succ k) (spatial r (k+1) z) =
      spatial r k (truncateTower (Nat.le_succ k) z) := rfl

theorem spatial_rate (r : ℝ) (z : Tower n (k+1) V) (v : R n) :
    rate n k V v (spatial r (k+1) z) = r • spatial r k (rate n k V v z) := by
  funext i
  change r^(i.val+1) • rate n k V v z i = r • r^i.val • rate n k V v z i
  rw [smul_smul,pow_succ']

theorem total {F : Tower n k V → ℝ} {c r : ℝ}
    (h : ∀ z, F (spatial r k z) = c * F z) (i : Fin n) (z : Tower n (k+1) V)
    (ha : DifferentiableAt ℝ F (truncateTower (Nat.le_succ k) z))
    (hb : DifferentiableAt ℝ F (spatial r k (truncateTower (Nat.le_succ k) z))) :
    jetPDeriv i F (spatial r (k+1) z) = (r*c) * jetPDeriv i F z := by
  unfold jetPDeriv
  rw [truncate,spatial_rate,map_smul,homogeneous_derivative (D := spatial r k) (c := c) h ha hb]
  simp [mul_assoc]

end Gromov.Physics.Dilation
