module

public import MassGap.WeakCoupling.BoxCriterion

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T]

lemma deriv_mul {i : Direction L T} {f g Df Dg : Config4 L T → ℝ}
    (hf : HasLinkLeftDeriv i.1 i.2 f Df) (hg : HasLinkLeftDeriv i.1 i.2 g Dg) :
    HasLinkLeftDeriv i.1 i.2 (fun U => f U * g U) (fun U => Df U * g U + f U * Dg U) :=
  ⟨hf.1.mul hg.1, (hf.2.1.mul hg.1).add (hf.1.mul hg.2.1), fun U t => (hf.2.2 U t).mul (hg.2.2 U t)⟩

lemma one_direction_escape (A : SmoothAction L T) {i : Direction L T}
    {Y DY f Df : Config4 L T → ℝ} (hY : HasLinkLeftDeriv i.1 i.2 Y DY)
    (hf : HasLinkLeftDeriv i.1 i.2 f Df) :
    ∫ U, (DY U - A.D1 i U * Y U - Y U ^ 2) * f U ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T ≤
      ∫ U, Df U ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T := by
  have cw : Continuous fun U => Real.exp (-A.S U) :=
    Real.continuous_exp.comp (A.h1 (default, 0)).1.neg
  have cf := hf.1
  have cg := hf.2.1
  have cY := hY.1
  have cD := hY.2.1
  have cS := (A.h1 i).2.1
  have ibp := configHaar4_ibp_boltzmann i.1 i.2 (deriv_mul hf hf) hY (A.h1 i)
  have j1 : Integrable (fun U => (Df U * f U + f U * Df U) * Y U * Real.exp (-A.S U))
      (configHaar4 L T) :=
    integrable_of_continuous ((((cg.mul cf).add (cf.mul cg)).mul cY).mul cw)
  have j2 : Integrable (fun U => f U * f U * (-DY U + A.D1 i U * Y U) * Real.exp (-A.S U))
      (configHaar4 L T) :=
    integrable_of_continuous (((cf.mul cf).mul (cD.neg.add (cS.mul cY))).mul cw)
  have j3 : Integrable (fun U => (Df U + Y U * f U) ^ 2 * Real.exp (-A.S U)) (configHaar4 L T) :=
    integrable_of_continuous (((cg.add (cY.mul cf)).pow 2).mul cw)
  have j4 : Integrable (fun U => (DY U - A.D1 i U * Y U - Y U ^ 2) * f U ^ 2 * Real.exp (-A.S U))
      (configHaar4 L T) :=
    integrable_of_continuous ((((cD.sub (cS.mul cY)).sub (cY.pow 2)).mul (cf.pow 2)).mul cw)
  have pos : 0 ≤ ∫ U, (Df U + Y U * f U) ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T :=
    integral_nonneg fun U => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have whole : ∫ U, Df U ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T =
      ∫ U, (Df U + Y U * f U) ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T -
        ∫ U, (Df U * f U + f U * Df U) * Y U * Real.exp (-A.S U) ∂configHaar4 L T +
          (∫ U, (DY U - A.D1 i U * Y U - Y U ^ 2) * f U ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T +
          ∫ U, f U * f U * (-DY U + A.D1 i U * Y U) * Real.exp (-A.S U) ∂configHaar4 L T) := by
    have k1 : Integrable (fun U => (Df U + Y U * f U) ^ 2 * Real.exp (-A.S U) -
        (Df U * f U + f U * Df U) * Y U * Real.exp (-A.S U)) (configHaar4 L T) := j3.sub j1
    have k2 : Integrable (fun U => (DY U - A.D1 i U * Y U - Y U ^ 2) * f U ^ 2 *
        Real.exp (-A.S U) + f U * f U * (-DY U + A.D1 i U * Y U) * Real.exp (-A.S U))
        (configHaar4 L T) := j4.add j2
    rw [← integral_sub j3 j1, ← integral_add j4 j2, ← integral_add k1 k2]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    ring
  rw [whole, ibp]
  linarith

lemma partition_deriv {ι : Type*} [Fintype ι] {χ Dχ : ι → Config4 L T → ℝ} {i : Direction L T}
    (hχ : ∀ a, HasLinkLeftDeriv i.1 i.2 (χ a) (Dχ a)) (one : ∀ U, ∑ a, χ a U ^ 2 = 1)
    (U : Config4 L T) : ∑ a, χ a U * Dχ a U = 0 := by
  have total : HasLinkLeftDeriv i.1 i.2 (fun U => ∑ a, χ a U * χ a U)
      (fun U => ∑ a, (Dχ a U * χ a U + χ a U * Dχ a U)) :=
    ⟨continuous_finsetSum _ fun a _ => (hχ a).1.mul (hχ a).1,
      continuous_finsetSum _ fun a _ => ((hχ a).2.1.mul (hχ a).1).add ((hχ a).1.mul (hχ a).2.1),
      fun U t => HasDerivAt.fun_sum fun a _ => ((hχ a).2.2 U t).mul ((hχ a).2.2 U t)⟩
  have flat : (fun U => ∑ a, χ a U * χ a U) = fun _ : Config4 L T => (1 : ℝ) := funext fun U => by
    rw [← one U]; exact Finset.sum_congr rfl fun a _ => (sq _).symm
  have zero : HasLinkLeftDeriv i.1 i.2 (fun _ : Config4 L T => (1 : ℝ)) (fun _ => 0) :=
    ⟨continuous_const, continuous_const, fun _ t => hasDerivAt_const t 1⟩
  rw [flat] at total
  have h := congrFun (link_unique total zero) U
  have e : ∑ a, (Dχ a U * χ a U + χ a U * Dχ a U) = 2 * ∑ a, χ a U * Dχ a U := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  linarith [e.symm.trans h]

def patchedGain (A : SmoothAction L T) {ι : Type*} [Fintype ι] (N : Finset (Direction L T))
    (χ : ι → Config4 L T → ℝ) (Dχ Y DY : ι → Direction L T → Config4 L T → ℝ) (U : Config4 L T) : ℝ :=
  ∑ i ∈ N, ∑ a, (χ a U ^ 2 * (DY a i U - A.D1 i U * Y a i U - Y a i U ^ 2) - Dχ a i U ^ 2)

theorem patched_escape (A : SmoothAction L T) {ι : Type*} [Fintype ι] (N : Finset (Direction L T))
    {χ : ι → Config4 L T → ℝ} {Dχ Y DY : ι → Direction L T → Config4 L T → ℝ}
    (hχ : ∀ a i, HasLinkLeftDeriv i.1 i.2 (χ a) (Dχ a i)) (one : ∀ U, ∑ a, χ a U ^ 2 = 1)
    (hY : ∀ a i, HasLinkLeftDeriv i.1 i.2 (Y a i) (DY a i)) {f : Config4 L T → ℝ}
    {Df : Direction L T → Config4 L T → ℝ} (hf : ∀ i, HasLinkLeftDeriv i.1 i.2 f (Df i)) :
    ∫ U, patchedGain A N χ Dχ Y DY U * f U ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T ≤
      ∫ U, (∑ i ∈ N, Df i U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T := by
  have cw : Continuous fun U => Real.exp (-A.S U) :=
    Real.continuous_exp.comp (A.h1 (default, 0)).1.neg
  have cf : Continuous f := (hf (default, 0)).1
  have cχ : ∀ a, Continuous (χ a) := fun a => (hχ a (default, 0)).1
  have cg : ∀ a i, Continuous fun U => χ a U ^ 2 * (DY a i U - A.D1 i U * Y a i U - Y a i U ^ 2) :=
    fun a i => ((cχ a).pow 2).mul (((hY a i).2.1.sub ((A.h1 i).2.1.mul (hY a i).1)).sub
      ((hY a i).1.pow 2))
  have ck : ∀ i, Continuous fun U => ∑ a, (χ a U ^ 2 * (DY a i U - A.D1 i U * Y a i U - Y a i U ^ 2) -
      Dχ a i U ^ 2) := fun i => continuous_finsetSum _ fun a _ => (cg a i).sub ((hχ a i).2.1.pow 2)
  have single : ∀ i, ∫ U, (∑ a, (χ a U ^ 2 * (DY a i U - A.D1 i U * Y a i U - Y a i U ^ 2) -
      Dχ a i U ^ 2)) * f U ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T ≤
        ∫ U, Df i U ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T := by
    intro i
    have each : ∀ a, ∫ U, (DY a i U - A.D1 i U * Y a i U - Y a i U ^ 2) * (χ a U * f U) ^ 2 *
        Real.exp (-A.S U) ∂configHaar4 L T ≤
          ∫ U, (Dχ a i U * f U + χ a U * Df i U) ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T :=
      fun a => one_direction_escape A (hY a i) (deriv_mul (hχ a i) (hf i))
    have c1 : ∀ a, Continuous fun U => (DY a i U - A.D1 i U * Y a i U - Y a i U ^ 2) *
        (χ a U * f U) ^ 2 * Real.exp (-A.S U) := fun a =>
      ((((hY a i).2.1.sub ((A.h1 i).2.1.mul (hY a i).1)).sub ((hY a i).1.pow 2)).mul
        (((cχ a).mul cf).pow 2)).mul cw
    have c2 : ∀ a, Continuous fun U => (Dχ a i U * f U + χ a U * Df i U) ^ 2 * Real.exp (-A.S U) :=
      fun a => ((((hχ a i).2.1.mul cf).add ((cχ a).mul (hf i).2.1)).pow 2).mul cw
    have total := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset ι)) => each a
    rw [← integral_sum_continuous _ c1, ← integral_sum_continuous _ c2] at total
    have c3 : Continuous fun U => (∑ a, Dχ a i U ^ 2) * f U ^ 2 * Real.exp (-A.S U) :=
      ((continuous_finsetSum _ fun a _ => (hχ a i).2.1.pow 2).mul (cf.pow 2)).mul cw
    have left : ∫ U, (∑ a, (χ a U ^ 2 * (DY a i U - A.D1 i U * Y a i U - Y a i U ^ 2) -
        Dχ a i U ^ 2)) * f U ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T =
        ∫ U, ∑ a, (DY a i U - A.D1 i U * Y a i U - Y a i U ^ 2) * (χ a U * f U) ^ 2 *
          Real.exp (-A.S U) ∂configHaar4 L T -
        ∫ U, (∑ a, Dχ a i U ^ 2) * f U ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T := by
      rw [← integral_sub (integrable_of_continuous (continuous_finsetSum _ fun a _ => c1 a))
        (integrable_of_continuous c3)]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only
      rw [Finset.sum_sub_distrib, sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by ring
    have right : ∫ U, ∑ a, (Dχ a i U * f U + χ a U * Df i U) ^ 2 * Real.exp (-A.S U)
        ∂configHaar4 L T = ∫ U, Df i U ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T +
          ∫ U, (∑ a, Dχ a i U ^ 2) * f U ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T := by
      have q1 : Integrable (fun U => Df i U ^ 2 * Real.exp (-A.S U)) (configHaar4 L T) :=
        integrable_of_continuous (((hf i).2.1.pow 2).mul cw)
      rw [← integral_add q1 (integrable_of_continuous c3)]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only
      have z := partition_deriv (fun a => hχ a i) one U
      have e : ∑ a, (Dχ a i U * f U + χ a U * Df i U) ^ 2 =
          (∑ a, Dχ a i U ^ 2) * f U ^ 2 + 2 * (∑ a, χ a U * Dχ a i U) * (f U * Df i U) +
            (∑ a, χ a U ^ 2) * Df i U ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [← Finset.sum_mul, e, z, one U]
      ring
    rw [left]
    rw [right] at total
    linarith
  have e1 : ∀ U, patchedGain A N χ Dχ Y DY U * f U ^ 2 * Real.exp (-A.S U) =
      ∑ i ∈ N, (∑ a, (χ a U ^ 2 * (DY a i U - A.D1 i U * Y a i U - Y a i U ^ 2) - Dχ a i U ^ 2)) *
        f U ^ 2 * Real.exp (-A.S U) := fun U => by
    unfold patchedGain; rw [Finset.sum_mul, Finset.sum_mul]
  have e2 : ∀ U, (∑ i ∈ N, Df i U ^ 2) * Real.exp (-A.S U) =
      ∑ i ∈ N, Df i U ^ 2 * Real.exp (-A.S U) := fun U => Finset.sum_mul _ _ _
  simp_rw [e1, e2]
  have q1 : ∀ i ∈ N, Integrable (fun U => (∑ a, (χ a U ^ 2 * (DY a i U - A.D1 i U * Y a i U -
      Y a i U ^ 2) - Dχ a i U ^ 2)) * f U ^ 2 * Real.exp (-A.S U)) (configHaar4 L T) := fun i _ =>
    integrable_of_continuous (((ck i).mul (cf.pow 2)).mul cw)
  have q2 : ∀ i ∈ N, Integrable (fun U => Df i U ^ 2 * Real.exp (-A.S U)) (configHaar4 L T) :=
    fun i _ => integrable_of_continuous (((hf i).2.1.pow 2).mul cw)
  rw [integral_finsetSum _ q1, integral_finsetSum _ q2]
  exact Finset.sum_le_sum fun i _ => single i

def steer (A : SmoothAction L T) (N : Finset (Direction L T)) (Θ : Direction L T → Direction L T → ℝ)
    (i : Direction L T) (U : Config4 L T) : ℝ := -∑ k ∈ N, Θ i k * A.D1 k U

lemma steer_deriv (A : SmoothAction L T) (N : Finset (Direction L T))
    (Θ : Direction L T → Direction L T → ℝ) (i j : Direction L T) :
    HasLinkLeftDeriv j.1 j.2 (steer A N Θ i) (fun U => -∑ k ∈ N, Θ i k * A.D2 j k U) :=
  ⟨(continuous_finsetSum _ fun k _ => continuous_const.mul (A.h1 k).2.1).neg,
    (continuous_finsetSum _ fun k _ => continuous_const.mul (A.h2 j k).2.1).neg,
    fun U t => (HasDerivAt.fun_sum fun k _ => ((A.h2 j k).2.2 U t).const_mul (Θ i k)).neg⟩

lemma steer_gain (A : SmoothAction L T) (N : Finset (Direction L T))
    (Θ : Direction L T → Direction L T → ℝ) (U : Config4 L T) :
    ∑ i ∈ N, (-∑ k ∈ N, Θ i k * A.D2 i k U - A.D1 i U * steer A N Θ i U - steer A N Θ i U ^ 2) =
      ∑ i ∈ N, A.D1 i U * ∑ k ∈ N, Θ i k * A.D1 k U - ∑ i ∈ N, (∑ k ∈ N, Θ i k * A.D1 k U) ^ 2 -
        ∑ i ∈ N, ∑ k ∈ N, Θ i k * A.D2 i k U := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold steer
  ring

end YMMassGap.WeakCoupling
