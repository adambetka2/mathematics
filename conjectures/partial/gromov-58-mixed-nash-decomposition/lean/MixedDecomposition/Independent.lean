module

public import MixedDecomposition.Threshold
public import Gromov.GenericJet
public import Gromov.UniversalSeed

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Mixed.Adjoint

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Wave3.Pullbacks Module LinearMap
open scoped ContDiff
variable {n a b d k : ℕ}
open scoped Classical
variable {I P T : Type} [Fintype I] [Fintype T]

omit [Fintype I] in
lemma coordinates [DecidableEq T] (f : (T → ℝ) →ₗ[ℝ] (I → ℝ)) (x : T → ℝ) (i : I) :
    ∑ t, f (Pi.single t 1) i * x t = f x i := by
  have he : ∑ t, x t • (Pi.single t 1 : T → ℝ) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    mul_comm] using congrFun (congrArg f he) i

omit [Fintype T] in
lemma dual {v : I → T → ℝ} (h : LinearIndependent ℝ v) :
    ∃ π : (T → ℝ) →ₗ[ℝ] (I → ℝ), ∀ i j, π (v j) i = if i = j then 1 else 0 := by
  classical
  let L := Fintype.linearCombination ℝ v
  obtain ⟨π,hπ⟩ := L.exists_leftInverse_of_injective
    (ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp h))
  refine ⟨π, fun i j => ?_⟩
  have he := congrFun (LinearMap.congr_fun hπ (Pi.single j 1)) i
  simpa [L, Fintype.linearCombination_apply, Pi.single_apply, ite_smul] using he

lemma dual_onto {v : I → T → ℝ} (h : LinearIndependent ℝ v) (y : I → ℝ) :
    ∃ e : T → ℝ, ∀ i, ∑ t, v i t * e t = y i := by
  classical
  obtain ⟨π,hπ⟩ := dual h
  refine ⟨fun t => ∑ j, y j * π (Pi.single t 1) j, fun i => ?_⟩
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (j : I) : ∑ t, v i t * (y j * π (Pi.single t 1) j) = y j * π (v i) j := by
    rw [← coordinates π (v i) j,Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  simp [he,hπ]

open MvPolynomial

lemma certificate (v : I → T → MvPolynomial P ℝ) (x : P → ℝ)
    (h : LinearIndependent ℝ fun i t => eval x (v i t)) :
    ∃ D : MvPolynomial P ℝ, D ≠ 0 ∧
      ∀ y, eval y D ≠ 0 → LinearIndependent ℝ fun i t => eval y (v i t) := by
  classical
  obtain ⟨π,hπ⟩ := dual h
  let M : Matrix I I (MvPolynomial P ℝ) :=
    Matrix.of fun i j => ∑ t, C (π (Pi.single t 1) i) * v j t
  have he (y : P → ℝ) (i j : I) :
      (eval y).mapMatrix M i j = π (fun t => eval y (v j t)) i := by
    simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum,
      map_mul,eval_C]
    exact coordinates π _ i
  have hx : (eval x).mapMatrix M = 1 := by
    ext i j
    rw [he,hπ,Matrix.one_apply]
  refine ⟨M.det, ?_,fun y hy => Fintype.linearIndependent_iff.mpr ?_⟩
  · intro hz
    have hh := (eval x).map_det M
    rw [hz,map_zero,hx,Matrix.det_one] at hh
    exact zero_ne_one hh
  intro c hc i
  rw [RingHom.map_det] at hy
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy))
  have hz : ((eval y).mapMatrix M).mulVec c = 0 := by
    funext j
    have hh := congrFun (congrArg π hc) j
    simpa only [Matrix.mulVec,dotProduct,he,map_sum,map_zero,map_smul,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,mul_comm] using hh
  exact congrFun (hi (hz.trans (Matrix.mulVec_zero _).symm)) i

lemma simultaneous {B : Type} [Fintype B] (f : B → MvPolynomial P ℝ) (hf : ∀ i, f i ≠ 0) :
    ∃ y : P → ℝ, ∀ i, eval y (f i) ≠ 0 := by
  classical
  by_contra! h
  apply Finset.prod_ne_zero_iff.mpr (fun i (_ : i ∈ (Finset.univ : Finset B)) => hf i)
  apply MvPolynomial.funext
  intro x
  obtain ⟨i,hi⟩ := h x
  rw [map_prod,map_zero]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

end Wave3.Mixed.Adjoint
end
