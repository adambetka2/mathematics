module

public import MassGap.WeakCoupling.SpectralGap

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

def escape (A : SmoothAction L T) (Y DY : Direction L T → Config4 L T → ℝ) (U : Config4 L T) : ℝ :=
  ∑ i, (DY i U - A.D1 i U * Y i U - Y i U ^ 2)

theorem escape_le_energy (A : SmoothAction L T) {Y DY : Direction L T → Config4 L T → ℝ}
    (hY : ∀ i, HasLinkLeftDeriv i.1 i.2 (Y i) (DY i)) {f : Config4 L T → ℝ}
    {Df : Direction L T → Config4 L T → ℝ} (hf : ∀ i, HasLinkLeftDeriv i.1 i.2 f (Df i)) :
    ∫ U, escape A Y DY U * f U ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T ≤
      ∫ U, (∑ i, Df i U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T := by
  have cw : Continuous fun U => Real.exp (-A.S U) :=
    Real.continuous_exp.comp (A.h1 (default, 0)).1.neg
  have cf : Continuous f := (hf (default, 0)).1
  have cg : ∀ i, Continuous (Df i) := fun i => (hf i).2.1
  have cY : ∀ i, Continuous (Y i) := fun i => (hY i).1
  have cD : ∀ i, Continuous (DY i) := fun i => (hY i).2.1
  have cS : ∀ i, Continuous (A.D1 i) := fun i => (A.h1 i).2.1
  have parts : ∀ i, ∫ U, (DY i U - A.D1 i U * Y i U - Y i U ^ 2) * f U ^ 2 *
      Real.exp (-A.S U) ∂configHaar4 L T ≤
        ∫ U, Df i U ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T := by
    intro i
    have square : HasLinkLeftDeriv i.1 i.2 (fun U => f U * f U)
        (fun U => Df i U * f U + f U * Df i U) :=
      ⟨cf.mul cf, ((cg i).mul cf).add (cf.mul (cg i)), fun U t =>
        ((hf i).2.2 U t).mul ((hf i).2.2 U t)⟩
    have ibp := configHaar4_ibp_boltzmann i.1 i.2 square (hY i) (A.h1 i)
    have j1 : Integrable (fun U => (Df i U * f U + f U * Df i U) * Y i U * Real.exp (-A.S U))
        (configHaar4 L T) :=
      integrable_of_continuous (((((cg i).mul cf).add (cf.mul (cg i))).mul (cY i)).mul cw)
    have j2 : Integrable (fun U => f U * f U * (-DY i U + A.D1 i U * Y i U) * Real.exp (-A.S U))
        (configHaar4 L T) :=
      integrable_of_continuous (((cf.mul cf).mul ((cD i).neg.add ((cS i).mul (cY i)))).mul cw)
    have j3 : Integrable (fun U => (Df i U + Y i U * f U) ^ 2 * Real.exp (-A.S U))
        (configHaar4 L T) :=
      integrable_of_continuous ((((cg i).add ((cY i).mul cf)).pow 2).mul cw)
    have j4 : Integrable (fun U => (DY i U - A.D1 i U * Y i U - Y i U ^ 2) * f U ^ 2 *
        Real.exp (-A.S U)) (configHaar4 L T) :=
      integrable_of_continuous
        (((((cD i).sub ((cS i).mul (cY i))).sub ((cY i).pow 2)).mul (cf.pow 2)).mul cw)
    have pos : 0 ≤ ∫ U, (Df i U + Y i U * f U) ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T :=
      integral_nonneg fun U => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have whole : ∫ U, Df i U ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T =
        ∫ U, (Df i U + Y i U * f U) ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T -
          ∫ U, (Df i U * f U + f U * Df i U) * Y i U * Real.exp (-A.S U) ∂configHaar4 L T +
            (∫ U, (DY i U - A.D1 i U * Y i U - Y i U ^ 2) * f U ^ 2 * Real.exp (-A.S U)
              ∂configHaar4 L T +
            ∫ U, f U * f U * (-DY i U + A.D1 i U * Y i U) * Real.exp (-A.S U) ∂configHaar4 L T) := by
      have k1 : Integrable (fun U => (Df i U + Y i U * f U) ^ 2 * Real.exp (-A.S U) -
          (Df i U * f U + f U * Df i U) * Y i U * Real.exp (-A.S U)) (configHaar4 L T) := j3.sub j1
      have k2 : Integrable (fun U => (DY i U - A.D1 i U * Y i U - Y i U ^ 2) * f U ^ 2 *
          Real.exp (-A.S U) + f U * f U * (-DY i U + A.D1 i U * Y i U) * Real.exp (-A.S U))
          (configHaar4 L T) := j4.add j2
      rw [← integral_sub j3 j1, ← integral_add j4 j2, ← integral_add k1 k2]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only
      ring
    rw [whole, ibp]
    linarith
  have left : ∀ U, escape A Y DY U * f U ^ 2 * Real.exp (-A.S U) =
      ∑ i, (DY i U - A.D1 i U * Y i U - Y i U ^ 2) * f U ^ 2 * Real.exp (-A.S U) := fun U => by
    unfold escape; simp only [Finset.sum_mul]
  have right : ∀ U, (∑ i, Df i U ^ 2) * Real.exp (-A.S U) =
      ∑ i, Df i U ^ 2 * Real.exp (-A.S U) := fun U => Finset.sum_mul _ _ _
  simp_rw [left, right]
  rw [integral_sum_continuous (fun (i : Direction L T) U =>
      (DY i U - A.D1 i U * Y i U - Y i U ^ 2) * f U ^ 2 * Real.exp (-A.S U)) fun i =>
        ((((cD i).sub ((cS i).mul (cY i))).sub ((cY i).pow 2)).mul (cf.pow 2)).mul cw,
    integral_sum_continuous (fun (i : Direction L T) U => Df i U ^ 2 * Real.exp (-A.S U)) fun i =>
      ((cg i).pow 2).mul cw]
  exact Finset.sum_le_sum fun i _ => parts i

theorem local_certificate_gap (A : SmoothAction L T) (c : ℝ) {F : Config4 L T → ℝ}
    {XF : Link4 L T → Fin 3 → Config4 L T → ℝ} (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a))
    {ρ δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hρ : 0 < ρ)
    {Y DY : Direction L T → Direction L T → Config4 L T → ℝ}
    (hY : ∀ j i, HasLinkLeftDeriv i.1 i.2 (Y j i) (DY j i))
    (check : ∀ U v, ρ * ∑ i, v i ^ 2 ≤
      keptCurvature A c δ U v + ∑ j, δ * escape A (Y j) (DY j) U * v j ^ 2) :
    ∫ U, (F U - (∫ V, F V * Real.exp (-A.S V) ∂configHaar4 L T) /
        ∫ V, Real.exp (-A.S V) ∂configHaar4 L T) ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T ≤
      (1 / ρ) * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T := by
  have cN : ∀ j, Continuous fun U => δ * escape A (Y j) (DY j) U := fun j => by
    unfold escape
    exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((hY j i).2.1.sub ((A.h1 i).2.1.mul (hY j i).1)).sub ((hY j i).1.pow 2))
  have h := rare_curvature_mean_gap A c hF (σ := 0) h1 hρ cN
    (fun U v => by have := check U v; linarith)
    (fun j f Df hf => by
      have e := mul_le_mul_of_nonneg_left (escape_le_energy A (hY j) hf) h0
      rw [← integral_const_mul] at e
      simp only [zero_mul, add_zero]
      refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun U => ?_)) e
      dsimp only
      ring)
  simpa using h

end YMMassGap.WeakCoupling
