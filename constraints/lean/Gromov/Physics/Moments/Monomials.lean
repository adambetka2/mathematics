module

public import Gromov.Physics.Sensors.Mean
public import Gromov.Physics.Projected.Measurements
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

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

abbrev Basis := Fin 35

def exponents : Basis → Fin 3 → ℕ :=
  ![![0,0,0],
    ![1,0,0],
    ![0,1,0],
    ![0,0,1],
    ![2,0,0],
    ![1,1,0],
    ![0,2,0],
    ![1,0,1],
    ![0,1,1],
    ![0,0,2],
    ![3,0,0],
    ![2,1,0],
    ![1,2,0],
    ![0,3,0],
    ![2,0,1],
    ![1,1,1],
    ![0,2,1],
    ![1,0,2],
    ![0,1,2],
    ![0,0,3],
    ![4,0,0],
    ![3,1,0],
    ![2,2,0],
    ![1,3,0],
    ![0,4,0],
    ![3,0,1],
    ![2,1,1],
    ![1,2,1],
    ![0,3,1],
    ![2,0,2],
    ![1,1,2],
    ![0,2,2],
    ![1,0,3],
    ![0,1,3],
    ![0,0,4]]

def rank (a : Fin 3 → ℕ) : ℕ :=
  let d := a 0 + a 1 + a 2
  d*(d+1)*(d+2)/6 + (a 2)*(d+1) - (a 2)*(a 2-1)/2 + a 1

theorem rank_exp (i : Basis) : rank (exponents i) = i.val := by fin_cases i <;> rfl

theorem exp_injective : Function.Injective exponents := by
  intro i j h
  exact Fin.ext ((rank_exp i).symm.trans ((congrArg rank h).trans (rank_exp j)))

def mon (i : Basis) (x : Vec 3) : ℝ :=
  (x 0)^(exponents i 0) * (x 1)^(exponents i 1) * (x 2)^(exponents i 2)

theorem mon_smooth (i : Basis) : ContDiff ℝ ∞ (mon i) := by unfold mon; fun_prop

def power (i : Basis) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (exponents i)

lemma power_injective : Function.Injective power :=
  Finsupp.equivFunOnFinite.symm.injective.comp exp_injective

lemma mon_eval (i : Basis) (x : Vec 3) (c : ℝ) :
    MvPolynomial.eval x (MvPolynomial.monomial (power i) c) = c * mon i x := by
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_three]
  rfl

def cube : Fin 3 → Set ℝ := fun _ => Set.Ioo 0 (1/2)

lemma cube_ball {x : Vec 3} (hx : x ∈ Set.pi Set.univ cube) : x ∈ unitBall := by
  have hs (i : Fin 3) : (x i)^2 < 1/4 := by
    have hu : 0 < x i ∧ x i < 1/2 := hx i (Set.mem_univ _)
    nlinarith
  change euclNormSq x < 1
  rw [euclNormSq, Fin.sum_univ_three]
  linarith [hs 0,hs 1,hs 2]

theorem independent (c : Basis → ℝ)
    (h : ∀ x ∈ unitBall, ∑ i, c i * mon i x = 0) (i : Basis) : c i = 0 := by
  let P := ∑ j : Basis, MvPolynomial.monomial (power j) (c j)
  have he : P = 0 := by
    refine MvPolynomial.funext_set cube (fun _ => Set.Ioo_infinite (by norm_num : (0:ℝ)<1/2)) ?_
    intro x hx
    simp only [P,map_sum,map_zero,mon_eval,h x (cube_ball hx)]
  have hc := congrArg (fun Q : MvPolynomial (Fin 3) ℝ => Q.coeff (power i)) he
  simpa [P,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,power_injective.eq_iff] using hc

end Gromov.Physics.Moments
