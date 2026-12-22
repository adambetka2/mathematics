module

public import Gromov.Physics.Moments.Prescribe

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Moments
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Sensors

def scalarField (k : Fin 4) (m : Basis) : Scalar :=
  fun x => if k = 0 then mon m x else 0

def vectorField (k : Fin 4) (m : Basis) : Shift :=
  fun x i => if k = i.succ then mon m x else 0

lemma scalar_cont (k : Fin 4) (m : Basis) : Continuous (scalarField k m) := by
  unfold scalarField
  by_cases hk : k = 0
  · simpa [hk] using (mon_smooth m).continuous
  · simp [hk,continuous_const]

lemma vector_cont (k : Fin 4) (m : Basis) : Continuous (vectorField k m) := by
  refine continuous_pi fun i => ?_
  by_cases hk : k = i.succ
  · simpa [vectorField,hk] using (mon_smooth m).continuous
  · simp [vectorField,hk,continuous_const]

def table : Y →ₗ[ℝ] Source where
  toFun f k m := Sensors.measure (scalarField k m) (vectorField k m) f
  map_add' f g := by funext k m; exact map_add _ _ _
  map_smul' c f := by funext k m; exact map_smul _ _ _

def load (k : Fin 4) (φ : Bump) : Y := Fin.cases (loadH φ) (loadV φ) k

theorem table_load (k : Fin 4) (φ : Bump) (a : Fin 4) (m : Basis) :
    table (load k φ) a m = if a = k then integrate φ m else 0 := by
  change Sensors.measure (scalarField a m) (vectorField a m) (load k φ) = _
  cases k using Fin.cases with
  | zero =>
    rw [load,Fin.cases_zero,measure_H φ (scalar_cont a m) (vector_cont a m)]
    split
    · rename_i h; subst a; rfl
    · rename_i h; simp [scalarField,h,Sensors.avg]
  | succ i =>
    rw [load,Fin.cases_succ,measure_V φ (scalar_cont a m) (vector_cont a m)]
    split
    · rename_i h; subst a; simp [vectorField,integrate]
    · rename_i h; simp [vectorField,h,Sensors.avg]

theorem table_onto : Function.Surjective table := by
  intro z
  choose φ hφ using (fun k => onto (z k))
  refine ⟨∑ k, load k (φ k), ?_⟩
  rw [map_sum]
  funext k m
  simp [table_load,hφ]

def atPoint (x : Vec 3) (a : ℝ) (b : Vec 3) : Source :=
  fun k m => a * scalarField k m x + euclInner b (vectorField k m x)

lemma atPoint_eq (x : Vec 3) (a : ℝ) (b : Vec 3) (k : Fin 4) (m : Basis) :
    atPoint x a b k m = (![a,b 0,b 1,b 2] k) * mon m x := by
  fin_cases k <;> simp [atPoint,scalarField,vectorField,Fin.sum_univ_three,euclInner]

lemma table_integral (k : Fin 4) (m : Basis) {a : Scalar} {b : Shift} {z : Y}
    (ha : (z.1 : Vec 3 → ℝ) =ᵐ[μB] a) (hb : (z.2 : Vec 3 → EuclVec) =ᵐ[μB] fun x => toE3 (b x)) :
    table z k m = ∫ x in unitBall, atPoint x (a x) (b x) k m :=
  measure_integral (scalar_cont k m) (vector_cont k m) ha hb

end Gromov.Physics.Moments
