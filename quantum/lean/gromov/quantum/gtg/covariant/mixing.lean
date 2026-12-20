module

public import gromov.quantum.gtg.evolution.chaos
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real MeasureTheory
namespace Gromov.Quantum.GTG.Covariant

open Evolution

/-- Average over the two preimages of a point under the tent map. -/
def pull (f : ℝ → ℝ) (x : ℝ) := (f (x/2)+f (1-x/2))/2

theorem pull_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (pull f) := by
  unfold pull
  fun_prop

theorem pull_iter_cont {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) : Continuous (pull^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact pull_cont ih

theorem tent_cont : Continuous tent := by unfold tent; fun_prop

/-- Transfer duality for length on the unit interval. -/
theorem pull_dual {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in (0:ℝ)..1, f x * g (tent x)) = ∫ x in (0:ℝ)..1, pull f x * g x := by
  have c : Continuous fun x => f x * g (tent x) := hf.mul (hg.comp tent_cont)
  have c1 : Continuous fun y => f (y/2) * g y := by fun_prop
  have c2 : Continuous fun y => f (1-y/2) * g y := by fun_prop
  have e1 : (∫ x in (0:ℝ)..1/2, f x * g (tent x)) = 2⁻¹*∫ y in (0:ℝ)..1, f (y/2) * g y := by
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1/2)
      (fun y => f (y/2) * g y) (two_ne_zero (α := ℝ))
    norm_num at h
    norm_num
    rw [← h]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    have : tent x = 2*x := by
      unfold tent
      rw [abs_of_nonpos (by linarith [hx.2])]
      ring
    simp only [this]
  have e2 : (∫ x in (1/2:ℝ)..1, f x * g (tent x)) = 2⁻¹*∫ y in (0:ℝ)..1, f (1-y/2) * g y := by
    have h := intervalIntegral.integral_comp_sub_mul (a := 1/2) (b := 1)
      (fun y => f (1-y/2) * g y) (two_ne_zero (α := ℝ)) 2
    norm_num at h
    norm_num
    rw [← h]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    have e : tent x = 2-2*x := by
      unfold tent
      rw [abs_of_nonneg (by linarith [hx.1])]
      ring
    have k : 1-(2-2*x)/2 = x := by ring
    simp only [e, k]
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 (1/2))
    (c.intervalIntegrable (1/2) 1), e1, e2, ← mul_add,
    ← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [pull]
  ring

theorem pull_dual_iter {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (n : ℕ) :
    (∫ x in (0:ℝ)..1, f x * g (tent^[n] x)) = ∫ x in (0:ℝ)..1, pull^[n] f x * g x := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    have e := pull_dual hf (hg.comp (tent_cont.iterate n))
    simp only [Function.comp_apply] at e
    rw [e, ih (pull_cont hf)]

/-- Length is an invariant probability for the tent map. -/
theorem tent_invariant {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x in (0:ℝ)..1, g (tent x)) = ∫ x in (0:ℝ)..1, g x := by
  have h := pull_dual (f := fun _ => 1) continuous_const hg
  simpa [pull] using h

def Slope (f : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f x-f y| ≤ K*|x-y|

theorem Slope.pull {f : ℝ → ℝ} {K : ℝ} (h : Slope f K) : Slope (pull f) (K/2) := by
  intro x hx y hy
  have h1 := h (x/2) ⟨by linarith [hx.1],by linarith [hx.2]⟩ (y/2)
    ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have h2 := h (1-x/2) ⟨by linarith [hx.2],by linarith [hx.1]⟩ (1-y/2)
    ⟨by linarith [hy.2],by linarith [hy.1]⟩
  rw [show x/2-y/2 = (x-y)/2 by ring, abs_div, abs_two] at h1
  rw [show 1-x/2-(1-y/2) = -((x-y)/2) by ring, abs_neg, abs_div, abs_two] at h2
  unfold Covariant.pull
  rw [show (f (x/2)+f (1-x/2))/2-(f (y/2)+f (1-y/2))/2 =
    ((f (x/2)-f (y/2))+(f (1-x/2)-f (1-y/2)))/2 by ring, abs_div, abs_two]
  linarith only [h1,h2,abs_add_le (f (x/2)-f (y/2)) (f (1-x/2)-f (1-y/2))]

theorem Slope.iter {f : ℝ → ℝ} {K : ℝ} (h : Slope f K) (n : ℕ) :
    Slope (Covariant.pull^[n] f) (K*(1/2)^n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    convert ih.pull using 1
    ring

theorem Slope.center {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hf : Continuous f) (h : Slope f K)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |f x-∫ y in (0:ℝ)..1, f y| ≤ K := by
  have e : f x-(∫ y in (0:ℝ)..1, f y) = ∫ y in (0:ℝ)..1, (f x-f y) := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    simp
  rw [e]
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := K)
    (f := fun y => f x-f y) (fun y hy => by
      rw [uIoc_of_le zero_le_one] at hy
      refine (h x hx y ⟨hy.1.le,hy.2⟩).trans (mul_le_of_le_one_right hK ?_)
      exact abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩)
  simpa using b

/-- Exponential decay of correlations for the invariant length. Individual
orbits separate at rate two while smooth averages forget at rate one half. -/
theorem tent_mixing {f g : ℝ → ℝ} {K M : ℝ} (hK : 0 ≤ K) (hf : Continuous f) (hg : Continuous g)
    (h : Slope f K) (hM : ∀ x ∈ Icc (0:ℝ) 1, |g x| ≤ M) (n : ℕ) :
    |(∫ x in (0:ℝ)..1, f x * g (tent^[n] x)) -
      (∫ x in (0:ℝ)..1, f x)*∫ x in (0:ℝ)..1, g x| ≤ K*M*(1/2)^n := by
  have cp := pull_iter_cont hf n
  have mean : (∫ x in (0:ℝ)..1, pull^[n] f x) = ∫ x in (0:ℝ)..1, f x := by
    have e := pull_dual_iter hf (g := fun _ => 1) continuous_const n
    simpa using e.symm
  have split : (∫ x in (0:ℝ)..1,
      (pull^[n] f x * g x-(∫ y in (0:ℝ)..1, pull^[n] f y)*g x)) =
      (∫ x in (0:ℝ)..1, pull^[n] f x * g x)-
        (∫ y in (0:ℝ)..1, pull^[n] f y)*∫ x in (0:ℝ)..1, g x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_sub ((cp.mul hg).intervalIntegrable _ _)
      ((continuous_const.mul hg).intervalIntegrable _ _)
  rw [pull_dual_iter hf hg, ← mean, ← split]
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := K*(1/2)^n*M)
    (f := fun x => pull^[n] f x * g x-(∫ y in (0:ℝ)..1, pull^[n] f y)*g x) (fun x hx => by
      rw [uIoc_of_le zero_le_one] at hx
      have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
      rw [← sub_mul, norm_mul]
      exact mul_le_mul ((h.iter n).center (by positivity) cp hx') (hM x hx') (norm_nonneg _)
        (by positivity))
  rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at b
  exact b.trans_eq (by ring)

end Gromov.Quantum.GTG.Covariant
