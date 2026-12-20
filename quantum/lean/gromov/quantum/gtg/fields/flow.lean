module

public import gromov.quantum.gtg.fields.existence
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Topology NNReal ContDiff
open Set Real MeasureTheory
namespace Gromov.Quantum.GTG.Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Trivial linear part. Mild solutions are then integral curves. -/
def still (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Linear E where
  map _ := ContinuousLinearMap.id ℝ E
  rate := 0
  zero _ := rfl
  add _ _ _ _ _ := rfl
  bound t _ x := by simp
  cont x := continuousOn_const

/-- Two-sided global integral curves of a globally Lipschitz field. -/
theorem flow [CompleteSpace E] {N : E → E} {K : ℝ≥0} (hN : LipschitzWith K N) (a : E) :
    ∃ u : ℝ → E, u 0 = a ∧ ∀ t, HasDerivAt u (N (u t)) t := by
  obtain ⟨p,cp,hp⟩ := exists_mild (still E) hN a
  obtain ⟨q,cq,hq⟩ := exists_mild (still E) hN.neg a
  change ∀ t, 0 ≤ t → p t = a + ∫ s in (0:ℝ)..t, N (p s) at hp
  change ∀ t, 0 ≤ t → q t = a + ∫ s in (0:ℝ)..t, -N (q s) at hq
  have p0 : p 0 = a := by simpa using hp 0 le_rfl
  have q0 : q 0 = a := by simpa using hq 0 le_rfl
  let V := fun s : ℝ => p (max s 0) + q (max (-s) 0) - a
  have cV : Continuous V :=
    ((cp.comp_continuous (continuous_id.max continuous_const) fun s => le_max_right s 0).add
      (cq.comp_continuous (continuous_neg.max continuous_const) fun s => le_max_right (-s) 0)).sub
        continuous_const
  have right (s : ℝ) (hs : 0 ≤ s) : V s = p s := by
    simp only [V, max_eq_left hs, max_eq_right (neg_nonpos.mpr hs), q0, add_sub_cancel_right]
  have left (s : ℝ) (hs : s ≤ 0) : V s = q (-s) := by
    simp only [V, max_eq_right hs, max_eq_left (neg_nonneg.mpr hs), p0, add_sub_cancel_left]
  have int (t : ℝ) : V t = a + ∫ s in (0:ℝ)..t, N (V s) := by
    rcases le_total 0 t with ht | ht
    · rw [right t ht, hp t ht]
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      exact congrArg N (right s hs.1).symm
    · rw [left t ht, hq (-t) (neg_nonneg.mpr ht)]
      congr 1
      have h := intervalIntegral.integral_comp_neg (fun s => -N (q s)) (a := t) (b := 0)
      rw [neg_zero] at h
      rw [← h, intervalIntegral.integral_neg, ← intervalIntegral.integral_symm]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_ge ht] at hs
      exact congrArg N (left s hs.2).symm
  have cN : Continuous fun s => N (V s) := hN.continuous.comp cV
  refine ⟨V,by rw [int]; simp,fun t => ?_⟩
  have h := (intervalIntegral.integral_hasDerivAt_right (cN.intervalIntegrable 0 t)
    cN.stronglyMeasurable.stronglyMeasurableAtFilter cN.continuousAt).const_add a
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall int)

/-- Restrict to the unit interval. -/
def clamp (x : ℝ) : ℝ := max (-1) (min x 1)

theorem clamp_mem (x : ℝ) : -1 ≤ clamp x ∧ clamp x ≤ 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem clamp_eq {x : ℝ} (h : |x| ≤ 1) : clamp x = x := by
  rw [clamp, min_eq_left (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

theorem clamp_neg (x : ℝ) : clamp (-x) = -clamp x := by
  unfold clamp
  rcases le_total x 1 with h | h <;> rcases le_total (-1) x with k | k
  · rw [min_eq_left (by linarith), min_eq_left h, max_eq_right (by linarith), max_eq_right k]
  · rw [min_eq_right (by linarith), min_eq_left h, max_eq_right (by norm_num), max_eq_left k, neg_neg]
  · rw [min_eq_left (by linarith), min_eq_right h, max_eq_left (by linarith), max_eq_right (by norm_num)]
  · linarith

theorem clamp_lipschitz : LipschitzWith 1 clamp :=
  (LipschitzWith.id.min_const 1).const_max (-1)

theorem cube_lipschitz (x y : ℝ) : |clamp x^3-clamp y^3| ≤ 3*|x-y| := by
  have h := clamp_lipschitz.dist_le_mul x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h
  obtain ⟨a1,a2⟩ := clamp_mem x
  obtain ⟨b1,b2⟩ := clamp_mem y
  have e : clamp x^3-clamp y^3 = (clamp x-clamp y)*(clamp x^2+clamp x*clamp y+clamp y^2) := by ring
  have q : |clamp x^2+clamp x*clamp y+clamp y^2| ≤ 3 :=
    abs_le.mpr ⟨by nlinarith only [sq_nonneg (clamp x+clamp y), sq_nonneg (clamp x), sq_nonneg (clamp y)],
      by nlinarith only [a1,a2,b1,b2,sq_nonneg (clamp x-clamp y)]⟩
  rw [e, abs_mul, mul_comm]
  exact mul_le_mul q h (abs_nonneg _) (by norm_num)

/-- The quartic oscillator has a global smooth solution from rest at amplitude one. -/
theorem oscillator : ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ a 0 = 1 ∧ deriv a 0 = 0 ∧
    ∀ t, deriv (deriv a) t = -2*a t^3 := by
  let N : ℝ × ℝ → ℝ × ℝ := fun z => (z.2,-2*clamp z.1^3)
  have hN : LipschitzWith 6 N := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    have h1 : |z.1-w.1| ≤ dist z w := (Real.dist_eq _ _).symm.trans_le (le_max_left _ _)
    have h2 : |z.2-w.2| ≤ dist z w := (Real.dist_eq _ _).symm.trans_le (le_max_right _ _)
    have hd : 0 ≤ dist z w := dist_nonneg
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · rw [Real.dist_eq]
      change |z.2-w.2| ≤ 6*dist z w
      linarith
    · rw [Real.dist_eq]
      change |-2*clamp z.1^3- -2*clamp w.1^3| ≤ 6*dist z w
      rw [← mul_sub, abs_mul]
      norm_num
      linarith [cube_lipschitz z.1 w.1]
  obtain ⟨u,h0,hu⟩ := flow hN (1,0)
  let x := fun t => (u t).1
  let v := fun t => (u t).2
  have dx (t : ℝ) : HasDerivAt x (v t) t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hu t)
  have dv (t : ℝ) : HasDerivAt v (-2*clamp (x t)^3) t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hu t)
  let g := fun s : ℝ => 4*clamp s^3
  have cg : Continuous g := continuous_const.mul (clamp_lipschitz.continuous.pow 3)
  let P := fun s : ℝ => ∫ r in (0:ℝ)..s, g r
  have dP (s : ℝ) : HasDerivAt P (g s) s :=
    intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable _ _)
      cg.stronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt
  have cons (t : ℝ) : v t^2+P (x t) = P 1 := by
    have d (s : ℝ) : HasDerivAt (fun s => v s^2+P (x s)) 0 s := by
      refine (((dv s).pow 2).add ((dP (x s)).comp s (dx s))).congr_deriv ?_
      simp only [g]
      push_cast
      ring
    have h := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
    have x0 : x 0 = 1 := congrArg Prod.fst h0
    have v0 : v 0 = 0 := congrArg Prod.snd h0
    rw [h, x0, v0]
    ring
  have outside (s : ℝ) (hs : 1 < s) : P 1 < P s := by
    have e : P s-P 1 = ∫ r in (1:ℝ)..s, g r :=
      intervalIntegral.integral_interval_sub_left (cg.intervalIntegrable _ _) (cg.intervalIntegrable _ _)
    have pos : 0 < ∫ r in (1:ℝ)..s, g r := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (cg.intervalIntegrable _ _) (fun r hr => ?_) hs
      simp only [g, clamp]
      rw [min_eq_right hr.1.le, max_eq_right (by norm_num)]
      norm_num
    linarith
  have even (s : ℝ) : P (-s) = P s := by
    have h := intervalIntegral.integral_comp_neg g (a := 0) (b := s)
    have o : (fun r => g (-r)) = fun r => -g r := by
      funext r
      simp only [g, clamp_neg]
      ring
    rw [o, intervalIntegral.integral_neg, neg_zero] at h
    change ∫ r in (0:ℝ)..(-s), g r = _
    rw [intervalIntegral.integral_symm, ← h, neg_neg]
  have small (t : ℝ) : |x t| ≤ 1 := by
    by_contra! h
    have hp := outside _ h
    have : P |x t| = P (x t) := by
      rcases abs_choice (x t) with e | e <;> rw [e]
      exact even _
    rw [this] at hp
    linarith [cons t, sq_nonneg (v t)]
  have dv' (t : ℝ) : HasDerivAt v (-2*x t^3) t := by
    have h := dv t
    rwa [clamp_eq (small t)] at h
  have ex : deriv x = v := funext fun t => (dx t).deriv
  have ev : deriv v = fun t => -2*x t^3 := funext fun t => (dv' t).deriv
  have smooth : ∀ n : ℕ, ContDiff ℝ n x ∧ ContDiff ℝ n v := by
    intro n
    induction n with
    | zero =>
      exact ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (dx t).continuousAt),
        contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (dv t).continuousAt)⟩
    | succ n ih =>
      have up {f : ℝ → ℝ} (hd : Differentiable ℝ f) (h : ContDiff ℝ n (deriv f)) :
          ContDiff ℝ ((n+1 : ℕ) : WithTop ℕ∞) f := by
        push_cast
        exact contDiff_succ_iff_deriv.mpr ⟨hd,by simp,h⟩
      exact ⟨up (fun t => (dx t).differentiableAt) (by rw [ex]; exact ih.2),
        up (fun t => (dv t).differentiableAt) (by
          rw [ev]
          exact contDiff_const.mul (ih.1.pow 3))⟩
  refine ⟨x,contDiff_infty.mpr fun n => (smooth n).1,congrArg Prod.fst h0,?_,fun t => ?_⟩
  · rw [ex]
    exact congrArg Prod.snd h0
  · rw [ex, ev]

end Gromov.Quantum.GTG.Fields
