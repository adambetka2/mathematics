module
public import wave3.free_tori.loop
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace Wave3.FreeTori
open Real

private def f (a b c d t : ℝ) :=
  a*cos t + b*sin t + c*cos (2*t) + d*sin (2*t)

private lemma loop_f (a b c d : ℝ) : Loop (f a b c d) := by
  constructor
  · unfold f; fun_prop
  · intro t
    have e : 2*(t+2*π) = (2*t+2*π)+2*π := by ring
    simp [f,e]

private lemma df (a b c d : ℝ) :
    deriv (f a b c d) = f b (-a) (2*d) (-2*c) := by
  funext t
  have dt := (hasDerivAt_id' t).const_mul (2:ℝ)
  have hc := (Real.hasDerivAt_cos (2*t)).comp t dt
  have hs := (Real.hasDerivAt_sin (2*t)).comp t dt
  have h := ((((Real.hasDerivAt_cos t).const_mul a).fun_add
    ((Real.hasDerivAt_sin t).const_mul b)).fun_add (hc.const_mul c)).fun_add (hs.const_mul d)
  simp only [Function.comp_def] at h
  unfold f
  rw [h.deriv]
  ring

theorem seed2 : Seed 2 := by
  refine ⟨![f (-1) 1 0 0,f 1 1 0 0],![f 0 1 0 0,f 0 (-1) 0 0],?_,?_,?_⟩
  · intro i; fin_cases i <;> exact loop_f ..
  · intro i; fin_cases i <;> exact loop_f ..
  intro t
  suffices (Matrix.of fun i j : Fin 2 =>
      (if i = j then deriv (![f (-1) 1 0 0,f 1 1 0 0] i) t else 0) +
        deriv (deriv (![f 0 1 0 0,f 0 (-1) 0 0] i)) t).det = 1 from ne_of_eq_of_ne this one_ne_zero
  rw [Matrix.det_fin_two]
  simp [df]
  unfold f
  linear_combination Real.sin_sq_add_cos_sq t

theorem seed3 : Seed 3 := by
  let U := ![f 0 1 0 0,f (-1) 0 0 0,f (-1) 1 0 0]
  let V := ![f 0 0 (1/4) 0,f 0 0 (-1/4) 0,f 1 1 0 (-1/2)]
  refine ⟨U,V,?_,?_,?_⟩
  · intro i; fin_cases i <;> exact loop_f ..
  · intro i; fin_cases i <;> exact loop_f ..
  intro t
  suffices (Matrix.of fun i j : Fin 3 =>
      (if i = j then deriv (U i) t else 0) + deriv (deriv (V i)) t).det = 1 from
    ne_of_eq_of_ne this one_ne_zero
  rw [Matrix.det_fin_three]
  simp [U,V,df]
  simp only [f,Real.sin_two_mul,Real.cos_two_mul]
  linear_combination (2 * cos t ^ 2 + 1) * Real.sin_sq_add_cos_sq t
end Wave3.FreeTori
