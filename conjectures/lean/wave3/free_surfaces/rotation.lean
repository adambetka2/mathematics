module
public import wave3.free_surfaces.connected
public import Mathlib.LinearAlgebra.Matrix.Trace
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)


namespace Veronese
open Matrix
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

def enc : Mat3 →ₗ[ℝ] V where
  toFun X := ![X 0 1,X 0 2,(X 1 1-X 2 2)/2,X 1 2,(X 1 1+X 2 2)/2]
  map_add' X Y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c X := by ext i; fin_cases i <;> simp <;> ring

def dev : V →ₗ[ℝ] Mat3 where
  toFun v := Matrix.of ![![-2*v 4,v 0,v 1],![v 0,v 4+v 2,v 3],![v 1,v 3,v 4-v 2]]
  map_add' v w := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c v := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

lemma dev_inj (v : V) : enc (dev v) = v := by
  ext i
  fin_cases i <;> simp [enc,dev]

lemma zero_trace (v : V) : trace (dev v) = 0 := by
  simp [trace,Fin.sum_univ_succ,dev]
  ring

lemma symmetric (v : V) : (dev v)ᵀ = dev v := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma dev_enc {X : Mat3} (hs : Xᵀ = X) (ht : X.trace = 0) : dev (enc X) = X := by
  have he (i j : Fin 3) : X j i = X i j := congrArg (fun Y : Mat3 => Y i j) hs
  simp [trace,Fin.sum_univ_succ] at ht
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dev,enc]
  all_goals first | apply he | linarith

def action (A : Mat3) : V →ₗ[ℝ] V where
  toFun v := enc (A * dev v * Aᵀ)
  map_add' v w := by simp [mul_add,add_mul]
  map_smul' c v := by simp

lemma left (A : Mat3) (ha : Aᵀ * A = 1) (v : V) :
    action Aᵀ (action A v) = v := by
  have hs : (A * dev v * Aᵀ)ᵀ = A * dev v * Aᵀ := by simp [symmetric,Matrix.mul_assoc]
  have ht : (A * dev v * Aᵀ).trace = 0 := by
    rw [trace_mul_comm,← Matrix.mul_assoc,ha,one_mul,zero_trace]
  change enc (Aᵀ * dev (enc (A * dev v * Aᵀ)) * Aᵀᵀ) = v
  rw [dev_enc hs ht,transpose_transpose,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ha,one_mul,Matrix.mul_assoc,ha,mul_one,dev_inj]

def mat (L : V →ₗ[ℝ] V) : Mat :=
  Matrix.of fun i => L (Pi.single i (1:ℝ))

lemma mat_apply (L : V →ₗ[ℝ] V) (x : V) :
    lin (mat L) x = L x := by
  have h : (∑ i, x i • (Pi.single i (1:ℝ) : V)) = x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have he := congrArg L h
  rw [map_sum] at he
  refine Eq.trans ?_ he
  ext j
  simp [lin,mat,vecMul,dotProduct,Finset.sum_apply]

lemma det (A : Mat3) (ha : Aᵀ * A = 1) : (mat (action A)).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det,← vecMul_injective_iff_isUnit]
  intro x y he
  change lin _ x = lin _ y at he
  rw [mat_apply,mat_apply] at he
  exact (left A ha x).symm.trans ((congrArg (action Aᵀ) he).trans (left A ha y))
end Veronese
end Wave3.FreeSurfaces
