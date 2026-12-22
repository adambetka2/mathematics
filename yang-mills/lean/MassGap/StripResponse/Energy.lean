module

public import MassGap.StripResponse.Corridor
public import MassGap.Torus.Zeros

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Topology Filter Metric
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep YMMassGap.Torus

namespace YMMassGap.StripResponse

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] (A : Action G)

def meanEnergy (A : Action G) (ν : Measure G) (n : ℕ) (b : ℝ) : ℝ :=
  (∫ U, total A n U * exp (-(b * total A n U))
      ∂links ν (Sites (2*n) (2*n) (2*n) (2*n) × Fin 4)) /
    torus (A.at b) ν (2*n) (2*n) (2*n) (2*n)

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  [IsProbabilityMeasure ν] in
theorem torus_at (n : ℕ) (b : ℝ) : torus (A.at b) ν (2*n) (2*n) (2*n) (2*n) =
    ∫ U, exp (-(b * total A n U)) ∂links ν (Sites (2*n) (2*n) (2*n) (2*n) × Fin 4) := by
  unfold torus part Torus.total
  simp only [energy_at]

theorem torus_deriv (n : ℕ) (b : ℝ) :
    HasDerivAt (fun x => torus (A.at x) ν (2*n) (2*n) (2*n) (2*n))
      (-(∫ U, total A n U * exp (-(b * total A n U))
        ∂links ν (Sites (2*n) (2*n) (2*n) (2*n) × Fin 4))) b := by
  obtain ⟨M,_,hM⟩ := A.bounded
  have ce : Continuous (total A n) := total_cont A n
  let F (x : ℝ) (U : Sites (2*n) (2*n) (2*n) (2*n) × Fin 4 → G) : ℝ :=
    exp (-(x * total A n U))
  let F' (x : ℝ) (U : Sites (2*n) (2*n) (2*n) (2*n) × Fin 4 → G) : ℝ :=
    exp (-(x * total A n U)) * -(total A n U)
  have cF (x : ℝ) : Continuous (F x) := (continuous_const.mul ce).neg.rexp
  have load0 : 0 ≤ load M n := (abs_nonneg _).trans (total_le hM n 1)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := links ν (Sites (2*n) (2*n) (2*n) (2*n) × Fin 4)) (F := F) (F' := F')
    (bound := fun _ => exp ((|b|+1) * load M n) * load M n)
    (ball_mem_nhds b one_pos) (Eventually.of_forall fun w => (cF w).aestronglyMeasurable)
    ((cF b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((cF b).mul ce.neg).aestronglyMeasurable
    (Eventually.of_forall fun U w hw => by
      rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_exp]
      refine mul_le_mul (exp_le_exp.mpr ?_) (total_le hM n U) (abs_nonneg _) (exp_pos _).le
      have near : |w| ≤ |b| + 1 := by
        rw [mem_ball, Real.dist_eq] at hw
        have t := abs_sub_abs_le_abs_sub w b
        linarith only [t,hw]
      have m := mul_le_mul near (total_le hM n U) (abs_nonneg _) (by positivity)
      rw [← abs_mul] at m
      linarith only [m,neg_le_abs (w * total A n U)])
    (integrable_const _)
    (Eventually.of_forall fun U w _ => by
      have d := ((hasDerivAt_id w).mul_const (total A n U)).neg.exp
      simpa [F,F'] using d)
  have e₁ : (fun x => torus (A.at x) ν (2*n) (2*n) (2*n) (2*n)) =
      fun x => ∫ U, F x U ∂links ν (Sites (2*n) (2*n) (2*n) (2*n) × Fin 4) :=
    funext fun x => torus_at A n x
  have e₂ : ∫ U, F' b U ∂links ν (Sites (2*n) (2*n) (2*n) (2*n) × Fin 4) =
      -(∫ U, total A n U * exp (-(b * total A n U))
        ∂links ν (Sites (2*n) (2*n) (2*n) (2*n) × Fin 4)) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change exp (-(b * total A n U)) * -(total A n U) = -(total A n U * exp (-(b * total A n U)))
    ring
  rw [e₁, ← e₂]
  exact h.2

theorem log_torus_deriv (n : ℕ) (b : ℝ) :
    HasDerivAt (fun x => log (torus (A.at x) ν (2*n) (2*n) (2*n) (2*n)))
      (-(meanEnergy A ν n b)) b := by
  have h := (torus_deriv A n b).log (torus_pos (ν := ν) (A.at b) _ _ _ _).ne'
  unfold meanEnergy
  rw [← neg_div]
  exact h

theorem reading_deriv (k : ℕ) (b : ℝ) :
    HasDerivAt (reading A ν k)
      (meanEnergy A ν (rung (k+1)) b - 81 * meanEnergy A ν (rung k) b) b := by
  have next : rung (k+1) = 3*rung k := by unfold rung; ring
  have h := ((log_torus_deriv (ν := ν) A (rung k) b).const_mul 81).sub
    (log_torus_deriv (ν := ν) A (rung (k+1)) b)
  have e : reading A ν k = fun x =>
      81 * log (torus (A.at x) ν (2*rung k) (2*rung k) (2*rung k) (2*rung k)) -
        log (torus (A.at x) ν (2*rung (k+1)) (2*rung (k+1)) (2*rung (k+1)) (2*rung (k+1))) := by
    funext x
    unfold Torus.reading ThermalBridge.pressure ThermalBridge.cube table
    rw [next]
  rw [e]
  convert h using 1
  ring

theorem meanEnergy_abs {M : ℝ} (hM : A.Bound M) (n : ℕ) (b : ℝ) :
    |meanEnergy A ν n b| ≤ load M n := by
  have Z := torus_pos (ν := ν) (A.at b) (2*n) (2*n) (2*n) (2*n)
  have ce : Continuous (Torus.total A n) := total_cont A n
  have num : |∫ U, Torus.total A n U * exp (-(b * Torus.total A n U))
      ∂links ν (Sites (2*n) (2*n) (2*n) (2*n) × Fin 4)| ≤
      load M n * torus (A.at b) ν (2*n) (2*n) (2*n) (2*n) := by
    rw [torus_at, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      ((continuous_const.mul (continuous_const.mul ce).neg.rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (Eventually.of_forall fun U => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_exp]
    exact mul_le_mul_of_nonneg_right (total_le hM n U) (exp_pos _).le
  unfold meanEnergy
  rw [abs_div, abs_of_pos Z, div_le_iff₀ Z]
  exact num

variable [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

theorem corridor_of_slopes {B : ℝ} {ρ : ℕ → ℝ} (nonneg : ∀ k, 0 ≤ ρ k)
    (slope : ∀ k (z : ℝ), 0 ≤ z → z ≤ B → 1/2000 < reading A ν k z →
      reading A ν k z ≤ 3/2000 → ∃ s, HasDerivAt (reading A ν k) s z ∧ s ≤ ρ k) :
    (ofAction A ν).Corridor B ρ := by
  intro k x y hx hxy hy mid
  refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc x y)
    (reading_cont A k).continuousOn
    (fun z _ => (reading_deriv A k z).differentiableAt.differentiableWithinAt)
    (fun z hz => ?_) x (left_mem_Icc.mpr hxy) y (right_mem_Icc.mpr hxy) hxy
  rw [interior_Icc] at hz
  have m : z ∈ Icc x y := Ioo_subset_Icc_self hz
  obtain ⟨lo,hi⟩ : 1/2000 ≤ reading A ν k z ∧ reading A ν k z ≤ 3/2000 := mid z m
  rcases lo.lt_or_eq with l|e
  · obtain ⟨s,ds,le⟩ := slope k z (hx.trans m.1) (m.2.trans hy) l hi
    rw [ds.deriv]
    exact le
  · have low : IsLocalMin (reading A ν k) z := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
      have h : 1/2000 ≤ reading A ν k w := (mid w (Ioo_subset_Icc_self hw)).1
      rw [← e]
      exact h
    rw [low.deriv_eq_zero]
    exact nonneg k

theorem corridor_of_energy {B : ℝ} {ρ : ℕ → ℝ} (nonneg : ∀ k, 0 ≤ ρ k)
    (marginal : ∀ k (z : ℝ), 0 ≤ z → z ≤ B → 1/2000 < reading A ν k z →
      reading A ν k z ≤ 3/2000 →
        meanEnergy A ν (rung (k+1)) z - 81 * meanEnergy A ν (rung k) z ≤ ρ k) :
    (ofAction A ν).Corridor B ρ :=
  corridor_of_slopes A nonneg fun k z hz hB lo hi =>
    ⟨_,reading_deriv A k z,marginal k z hz hB lo hi⟩

theorem energy_no_soft {B : ℝ} {ρ : ℕ → ℝ} (pos : ∀ k, 0 < ρ k)
    (div : ¬ Summable fun k => 1/ρ k)
    (marginal : ∀ k (z : ℝ), 0 ≤ z → z ≤ B → 1/2000 < reading A ν k z →
      reading A ν k z ≤ 3/2000 →
        meanEnergy A ν (rung (k+1)) z - 81 * meanEnergy A ν (rung k) z ≤ ρ k)
    {b : ℝ} (hb : b ∈ Icc 0 B) : b ∈ Torus.Passes A ν :=
  gauge_no_soft A pos div (corridor_of_energy A (fun k => (pos k).le) marginal) hb

open ThermalBridge.Wilson in

theorem su2_response (k : ℕ) (z : ℝ) : response (2*rung k) z =
    meanEnergy (su2 1) su2Haar (rung (k+1)) z - 81 * meanEnergy (su2 1) su2Haar (rung k) z := by
  have e : reading (su2 1) su2Haar k = P (2*rung k) := funext fun b => su2_reading k b
  have d := reading_deriv (ν := su2Haar) (su2 1) k z
  rw [e] at d
  exact (P_deriv _ z).unique d

open ThermalBridge.Wilson in

theorem su2_corridor {B : ℝ} {ρ : ℕ → ℝ} (nonneg : ∀ k, 0 ≤ ρ k)
    (marginal : ∀ k : ℕ, ∀ z ∈ Icc 0 B, 1/2000 < P (2*rung k) z → P (2*rung k) z ≤ 3/2000 →
      response (2*rung k) z ≤ ρ k) :
    (ofAction (su2 1) su2Haar).Corridor B ρ := by
  refine corridor_of_energy (su2 1) nonneg fun k z hz hB lo hi => ?_
  rw [su2_reading] at lo hi
  rw [← su2_response]
  exact marginal k z ⟨hz,hB⟩ lo hi

open ThermalBridge.Wilson in

theorem su2_lukewarm {B C : ℝ} (hC : 0 < C)
    (marginal : ∀ k : ℕ, ∀ z ∈ Icc 0 B, 1/2000 < P (2*rung k) z → P (2*rung k) z ≤ 3/2000 →
      response (2*rung k) z ≤ C*(k+1)) {b : ℝ} (hb : b ∈ Icc 0 B) :
    ∃ t : ℕ, 3 ≤ t ∧ ∀ n : ℕ, 3*t ≤ n →
      ∃ w L, Level (links su2Haar (Cube (2*n) (2*n) (2*n) × Fin 3))
        (slab ((su2 1).at b) su2Haar (shift₃ (2*n) (2*n) (2*n)) (2*t)) w L ∧
        ∀ u, Continuous u → Gromov.Quantum.ThermalScale.dot (links su2Haar _) w u = 0 →
          Growth (signal (links su2Haar _)
            (slab ((su2 1).at b) su2Haar (shift₃ (2*n) (2*n) (2*n)) (2*t)) L u) gain :=
  Rigid.gap (passes_gauge (su2 1)
    ((ofAction (su2 1) su2Haar).no_soft_log hC
      (su2_corridor (fun k => mul_nonneg hC.le (by positivity)) marginal) hb))

end YMMassGap.StripResponse
