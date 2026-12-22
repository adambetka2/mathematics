module

public import MassGap.Torus.Zeros
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Real Topology Filter Metric
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep YMMassGap.Torus

namespace YMMassGap.MasterAssembly.VarianceShield

theorem one_sub_sq_div_two_le_cos (θ : ℝ) : 1 - θ ^ 2 / 2 ≤ Real.cos θ := by
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t by
    rcases le_total 0 θ with h | h
    · exact hnonneg θ h
    · have h1 := hnonneg (-θ) (neg_nonneg.mpr h)
      simpa [Real.cos_neg] using h1
  intro t ht
  let g : ℝ → ℝ := fun x => Real.cos x - (1 - x ^ 2 / 2)
  have hderiv : ∀ x : ℝ, HasDerivAt g (x - Real.sin x) x := fun x => by
    have h1 := Real.hasDerivAt_cos x
    have h2 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (-x) x := by
      have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      have hd : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
        convert hp.div_const (2 : ℝ) using 1
        ring
      simpa using hd.const_sub (1 : ℝ)
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn g (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_cos.sub
        (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
    · intro x _
      exact (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hderiv x).deriv]
      have hsin : Real.sin x ≤ x := Real.sin_le hx.le
      linarith
  have h0 : g 0 ≤ g t := hmono (le_refl (0 : ℝ)) ht ht
  simp only [g, Real.cos_zero] at h0
  linarith

section TorusVariance

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] (A : Action G)

abbrev torusLaw (ν : Measure G) (n : ℕ) :
    Measure (Sites (2 * n) (2 * n) (2 * n) (2 * n) × Fin 4 → G) :=
  links ν (Sites (2 * n) (2 * n) (2 * n) (2 * n) × Fin 4)

def energyFirstMoment (A : Action G) (ν : Measure G) (n : ℕ) (b : ℝ) : ℝ :=
  ∫ U, total A n U * exp (-(b * total A n U)) ∂torusLaw ν n

def energySecondMoment (A : Action G) (ν : Measure G) (n : ℕ) (b : ℝ) : ℝ :=
  ∫ U, (total A n U) ^ 2 * exp (-(b * total A n U)) ∂torusLaw ν n

def energyMean (A : Action G) (ν : Measure G) (n : ℕ) (b : ℝ) : ℝ :=
  energyFirstMoment A ν n b / torus (A.at b) ν (2 * n) (2 * n) (2 * n) (2 * n)

def energyVar (A : Action G) (ν : Measure G) (n : ℕ) (b : ℝ) : ℝ :=
  (∫ U, (total A n U - energyMean A ν n b) ^ 2 * exp (-(b * total A n U)) ∂torusLaw ν n) /
    torus (A.at b) ν (2 * n) (2 * n) (2 * n) (2 * n)

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  [IsProbabilityMeasure ν] in
theorem torus_at_eq (n : ℕ) (b : ℝ) :
    torus (A.at b) ν (2 * n) (2 * n) (2 * n) (2 * n) =
      ∫ U, exp (-(b * total A n U)) ∂torusLaw ν n := by
  unfold torus part Torus.total torusLaw
  simp only [energy_at]

theorem energyVar_nonneg (n : ℕ) (b : ℝ) : 0 ≤ energyVar A ν n b := by
  unfold energyVar
  refine div_nonneg ?_ (torus_pos (ν := ν) (A.at b) (2 * n) (2 * n) (2 * n) (2 * n)).le
  exact integral_nonneg fun U => mul_nonneg (sq_nonneg _) (exp_pos _).le

theorem energyVar_eq_second_sub_sq (n : ℕ) (b : ℝ) :
    energyVar A ν n b =
      energySecondMoment A ν n b / torus (A.at b) ν (2 * n) (2 * n) (2 * n) (2 * n) -
        (energyMean A ν n b) ^ 2 := by
  let Z := torus (A.at b) ν (2 * n) (2 * n) (2 * n) (2 * n)
  let μ := energyMean A ν n b
  have hZ : 0 < Z := torus_pos (ν := ν) (A.at b) (2 * n) (2 * n) (2 * n) (2 * n)
  have hZne : Z ≠ 0 := hZ.ne'
  have ce : Continuous (total A n) := total_cont A n
  have cw : Continuous (fun U => exp (-(b * total A n U))) := (continuous_const.mul ce).neg.rexp
  have int0 : Integrable (fun U => exp (-(b * total A n U))) (torusLaw ν n) :=
    cw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have int1 : Integrable (fun U => total A n U * exp (-(b * total A n U))) (torusLaw ν n) :=
    (ce.mul cw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have int2 : Integrable (fun U => (total A n U) ^ 2 * exp (-(b * total A n U))) (torusLaw ν n) :=
    ((ce.pow 2).mul cw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexpand :
      (∫ U, (total A n U - μ) ^ 2 * exp (-(b * total A n U)) ∂torusLaw ν n) =
        energySecondMoment A ν n b - 2 * μ * energyFirstMoment A ν n b + μ ^ 2 * Z := by
    have hpt :
        (fun U => (total A n U - μ) ^ 2 * exp (-(b * total A n U))) =
          fun U => ((total A n U) ^ 2 * exp (-(b * total A n U)) -
            (2 * μ) * (total A n U * exp (-(b * total A n U)))) +
            μ ^ 2 * exp (-(b * total A n U)) := by
      funext U
      ring
    have h1m : Integrable (fun U => (2 * μ) * (total A n U * exp (-(b * total A n U))))
        (torusLaw ν n) := int1.const_mul (2 * μ)
    have h0m : Integrable (fun U => μ ^ 2 * exp (-(b * total A n U)))
        (torusLaw ν n) := int0.const_mul (μ ^ 2)
    have h12 : Integrable (fun U => (total A n U) ^ 2 * exp (-(b * total A n U)) -
        (2 * μ) * (total A n U * exp (-(b * total A n U)))) (torusLaw ν n) := int2.sub h1m
    rw [hpt, integral_add h12 h0m, integral_sub int2 h1m, integral_const_mul, integral_const_mul]
    rw [← torus_at_eq A n b]
    rfl
  change (∫ U, (total A n U - μ) ^ 2 * exp (-(b * total A n U)) ∂torusLaw ν n) / Z =
    energySecondMoment A ν n b / Z - μ ^ 2
  rw [hexpand]
  have hμZ : energyFirstMoment A ν n b = μ * Z := by
    dsimp only [μ, energyMean, Z]
    exact (div_mul_cancel₀ _ hZne).symm
  rw [hμZ]
  field_simp [hZne]
  ring

theorem energyVar_le_sq_load {M : ℝ} (hM : A.Bound M) (n : ℕ) (b : ℝ) :
    energyVar A ν n b ≤ (load M n) ^ 2 := by
  rw [energyVar_eq_second_sub_sq]
  have hsq : 0 ≤ (energyMean A ν n b) ^ 2 := sq_nonneg _
  have hZ : 0 < torus (A.at b) ν (2 * n) (2 * n) (2 * n) (2 * n) :=
    torus_pos (ν := ν) (A.at b) (2 * n) (2 * n) (2 * n) (2 * n)
  have ce : Continuous (total A n) := total_cont A n
  have cw : Continuous (fun U => exp (-(b * total A n U))) := (continuous_const.mul ce).neg.rexp
  have int2 : Integrable (fun U => (total A n U) ^ 2 * exp (-(b * total A n U))) (torusLaw ν n) :=
    ((ce.pow 2).mul cw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have intB : Integrable (fun U => (load M n) ^ 2 * exp (-(b * total A n U))) (torusLaw ν n) :=
    (continuous_const.mul cw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : energySecondMoment A ν n b ≤
      (load M n) ^ 2 * torus (A.at b) ν (2 * n) (2 * n) (2 * n) (2 * n) := by
    rw [torus_at_eq A n b, ← integral_const_mul]
    refine integral_mono int2 intB fun U => ?_
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    rw [← sq_abs (total A n U)]
    exact pow_le_pow_left₀ (abs_nonneg _) (total_le hM n U) 2
  have hdiv : energySecondMoment A ν n b / torus (A.at b) ν (2 * n) (2 * n) (2 * n) (2 * n) ≤
      (load M n) ^ 2 := (div_le_iff₀ hZ).mpr h2
  linarith

theorem torus_first_deriv (n : ℕ) (b : ℝ) :
    HasDerivAt (fun x => torus (A.at x) ν (2 * n) (2 * n) (2 * n) (2 * n))
      (-(energyFirstMoment A ν n b)) b := by
  obtain ⟨M, _, hM⟩ := A.bounded
  have ce : Continuous (total A n) := total_cont A n
  let F (x : ℝ) (U : Sites (2 * n) (2 * n) (2 * n) (2 * n) × Fin 4 → G) : ℝ :=
    exp (-(x * total A n U))
  let F' (x : ℝ) (U : Sites (2 * n) (2 * n) (2 * n) (2 * n) × Fin 4 → G) : ℝ :=
    exp (-(x * total A n U)) * -(total A n U)
  have cF (x : ℝ) : Continuous (F x) := (continuous_const.mul ce).neg.rexp
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := torusLaw ν n) (F := F) (F' := F')
    (bound := fun _ => exp ((|b| + 1) * load M n) * load M n)
    (ball_mem_nhds b one_pos)
    (Eventually.of_forall fun w => (cF w).aestronglyMeasurable)
    ((cF b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((cF b).mul ce.neg).aestronglyMeasurable
    (Eventually.of_forall fun U w hw => by
      rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_exp]
      refine mul_le_mul (exp_le_exp.mpr ?_) (total_le hM n U) (abs_nonneg _) (exp_pos _).le
      have near : |w| ≤ |b| + 1 := by
        rw [mem_ball, Real.dist_eq] at hw
        have t := abs_sub_abs_le_abs_sub w b
        linarith only [t, hw]
      have m := mul_le_mul near (total_le hM n U) (abs_nonneg _) (by positivity)
      rw [← abs_mul] at m
      linarith only [m, neg_le_abs (w * total A n U)])
    (integrable_const _)
    (Eventually.of_forall fun U w _ => by
      have d := ((hasDerivAt_id w).mul_const (total A n U)).neg.exp
      simpa [F, F'] using d)
  have e₁ : (fun x => torus (A.at x) ν (2 * n) (2 * n) (2 * n) (2 * n)) =
      fun x => ∫ U, F x U ∂torusLaw ν n := funext fun x => torus_at_eq A n x
  have e₂ : ∫ U, F' b U ∂torusLaw ν n = -(energyFirstMoment A ν n b) := by
    unfold energyFirstMoment
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only [F']
    ring
  rw [e₁, ← e₂]
  exact h.2

theorem energyFirstMoment_deriv (n : ℕ) (b : ℝ) :
    HasDerivAt (energyFirstMoment A ν n) (-(energySecondMoment A ν n b)) b := by
  obtain ⟨M, _, hM⟩ := A.bounded
  have ce : Continuous (total A n) := total_cont A n
  let F (x : ℝ) (U : Sites (2 * n) (2 * n) (2 * n) (2 * n) × Fin 4 → G) : ℝ :=
    total A n U * exp (-(x * total A n U))
  let F' (x : ℝ) (U : Sites (2 * n) (2 * n) (2 * n) (2 * n) × Fin 4 → G) : ℝ :=
    total A n U * (exp (-(x * total A n U)) * -(total A n U))
  have cF (x : ℝ) : Continuous (F x) := ce.mul (continuous_const.mul ce).neg.rexp
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := torusLaw ν n) (F := F) (F' := F')
    (bound := fun _ => load M n * (exp ((|b| + 1) * load M n) * load M n))
    (ball_mem_nhds b one_pos)
    (Eventually.of_forall fun w => (cF w).aestronglyMeasurable)
    ((cF b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ce.mul (((continuous_const.mul ce).neg.rexp).mul ce.neg)).aestronglyMeasurable
    (Eventually.of_forall fun U w hw => by
      dsimp only [F']
      rw [norm_mul, norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_exp]
      have h1 : |total A n U| ≤ load M n := total_le hM n U
      have h2 : exp (-(w * total A n U)) ≤ exp ((|b| + 1) * load M n) := by
        refine exp_le_exp.mpr ?_
        have near : |w| ≤ |b| + 1 := by
          rw [mem_ball, Real.dist_eq] at hw
          have t := abs_sub_abs_le_abs_sub w b
          linarith only [t, hw]
        have m := mul_le_mul near h1 (abs_nonneg _) (by positivity)
        rw [← abs_mul] at m
        linarith only [m, neg_le_abs (w * total A n U)]
      have hload0 : 0 ≤ load M n := (abs_nonneg _).trans h1
      exact mul_le_mul h1
        (mul_le_mul h2 h1 (abs_nonneg _) (exp_pos _).le)
        (by positivity) hload0)
    (integrable_const _)
    (Eventually.of_forall fun U w _ => by
      have d := ((hasDerivAt_id w).mul_const (total A n U)).neg.exp.const_mul (total A n U)
      simpa [F, F'] using d)
  have e₂ : ∫ U, F' b U ∂torusLaw ν n = -(energySecondMoment A ν n b) := by
    unfold energySecondMoment
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only [F']
    ring
  rw [← e₂]
  exact h.2

theorem energyMean_deriv (n : ℕ) (b : ℝ) :
    HasDerivAt (energyMean A ν n) (-(energyVar A ν n b)) b := by
  have hZ : torus (A.at b) ν (2 * n) (2 * n) (2 * n) (2 * n) ≠ 0 :=
    (torus_pos (ν := ν) (A.at b) (2 * n) (2 * n) (2 * n) (2 * n)).ne'
  have hd := (energyFirstMoment_deriv (ν := ν) A n b).div (torus_first_deriv (ν := ν) A n b) hZ
  convert hd using 1
  · rfl
  · rw [energyVar_eq_second_sub_sq]
    unfold energyMean
    field_simp [hZ]
    ring

theorem energyMean_antitone (n : ℕ) : Antitone (energyMean A ν n) := by
  refine antitone_of_deriv_nonpos
    (fun b => (energyMean_deriv (ν := ν) A n b).differentiableAt) fun b => ?_
  rw [(energyMean_deriv (ν := ν) A n b).deriv]
  linarith [energyVar_nonneg (ν := ν) A n b]

theorem log_torus_first_deriv (n : ℕ) (b : ℝ) :
    HasDerivAt (fun x => log (torus (A.at x) ν (2 * n) (2 * n) (2 * n) (2 * n)))
      (-(energyMean A ν n b)) b := by
  have h := (torus_first_deriv (ν := ν) A n b).log
    (torus_pos (ν := ν) (A.at b) (2 * n) (2 * n) (2 * n) (2 * n)).ne'
  unfold energyMean
  rw [← neg_div]
  exact h

theorem reading_first_deriv (k : ℕ) (b : ℝ) :
    HasDerivAt (reading A ν k)
      (energyMean A ν (rung (k + 1)) b - 81 * energyMean A ν (rung k) b) b := by
  have next : rung (k + 1) = 3 * rung k := by unfold rung; ring
  have h := ((log_torus_first_deriv (ν := ν) A (rung k) b).const_mul 81).sub
    (log_torus_first_deriv (ν := ν) A (rung (k + 1)) b)
  have e : reading A ν k = fun x =>
      81 * log (torus (A.at x) ν (2 * rung k) (2 * rung k) (2 * rung k) (2 * rung k)) -
        log (torus (A.at x) ν (2 * rung (k + 1)) (2 * rung (k + 1))
          (2 * rung (k + 1)) (2 * rung (k + 1))) := by
    funext x
    unfold Torus.reading ThermalBridge.pressure ThermalBridge.cube table
    rw [next]
  rw [e]
  convert h using 1
  ring

theorem reading_second_deriv (k : ℕ) (b : ℝ) :
    HasDerivAt (fun x => energyMean A ν (rung (k + 1)) x - 81 * energyMean A ν (rung k) x)
      (81 * energyVar A ν (rung k) b - energyVar A ν (rung (k + 1)) b) b := by
  have h := (energyMean_deriv (ν := ν) A (rung (k + 1)) b).sub
    ((energyMean_deriv (ν := ν) A (rung k) b).const_mul 81)
  convert h using 1
  ring

private theorem partition_none_eq (n : ℕ) (z : ℂ) :
    partition (Action.none G) A ν n z =
      ∫ U, Complex.exp (-(z * (total A n U : ℂ))) ∂torusLaw ν n := by
  unfold partition torusLaw
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  have z0 : total (Action.none G) n U = 0 := energy_none _ U
  simp only [z0, Complex.ofReal_zero, zero_add]

theorem partition_norm_le_real (n : ℕ) (z : ℂ) :
    ‖partition (Action.none G) A ν n z‖ ≤
      torus (A.at z.re) ν (2 * n) (2 * n) (2 * n) (2 * n) := by
  rw [partition_none_eq A n z, torus_at_eq A n z.re]
  have ce : Continuous (total A n) := total_cont A n
  have cw : Continuous (fun U => exp (-(z.re * total A n U))) := (continuous_const.mul ce).neg.rexp
  refine norm_integral_le_of_norm_le
    (cw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall fun U => ?_)
  rw [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

theorem partition_norm_ge_var (n : ℕ) (z : ℂ) :
    (1 - z.im ^ 2 * energyVar A ν n z.re / 2) *
        torus (A.at z.re) ν (2 * n) (2 * n) (2 * n) (2 * n) ≤
      ‖partition (Action.none G) A ν n z‖ := by
  let x : ℝ := z.re
  let t : ℝ := z.im
  let μ : ℝ := energyMean A ν n x
  let Z : ℝ := torus (A.at x) ν (2 * n) (2 * n) (2 * n) (2 * n)
  let phase : ℂ := Complex.exp (Complex.I * ((t * μ : ℝ) : ℂ))
  have hphase_norm : ‖phase‖ = 1 := by
    dsimp only [phase]
    rw [Complex.norm_exp]
    simp
  have ce : Continuous (total A n) := total_cont A n
  have cc : Continuous (fun U => (total A n U : ℂ)) := Complex.continuous_ofReal.comp ce
  have cf_int : Integrable (fun U => Complex.exp (-(z * (total A n U : ℂ)))) (torusLaw ν n) :=
    ((continuous_const.mul cc).neg.cexp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmul_int :
      phase * partition (Action.none G) A ν n z =
        ∫ U, phase * Complex.exp (-(z * (total A n U : ℂ))) ∂torusLaw ν n := by
    rw [partition_none_eq A n z, integral_const_mul]
  have hre_le :
      (phase * partition (Action.none G) A ν n z).re ≤ ‖partition (Action.none G) A ν n z‖ := by
    calc
      (phase * partition (Action.none G) A ν n z).re
          ≤ ‖phase * partition (Action.none G) A ν n z‖ := Complex.re_le_norm _
      _ = ‖phase‖ * ‖partition (Action.none G) A ν n z‖ := norm_mul _ _
      _ = ‖partition (Action.none G) A ν n z‖ := by rw [hphase_norm, one_mul]
  have hre_eq :
      (phase * partition (Action.none G) A ν n z).re =
        ∫ U, Real.cos (t * (total A n U - μ)) * exp (-(x * total A n U)) ∂torusLaw ν n := by
    rw [hmul_int]
    have hre_map := (Complex.reCLM.integral_comp_comm (cf_int.const_mul phase)).symm
    refine hre_map.trans (integral_congr_ae (Eventually.of_forall fun U => ?_))
    change (phase * Complex.exp (-(z * (total A n U : ℂ)))).re = _
    dsimp only [phase]
    rw [← Complex.exp_add, Complex.exp_re]
    have hre_arg : (Complex.I * ((t * μ : ℝ) : ℂ) + -(z * (total A n U : ℂ))).re =
        -(x * total A n U) := by
      simp [x]
    have him_arg : (Complex.I * ((t * μ : ℝ) : ℂ) + -(z * (total A n U : ℂ))).im =
        -(t * (total A n U - μ)) := by
      simp [t]
      ring
    rw [hre_arg, him_arg, Real.cos_neg, mul_comm]
  have cw : Continuous (fun U => exp (-(x * total A n U))) := (continuous_const.mul ce).neg.rexp
  have hcos_int :
      Integrable (fun U => Real.cos (t * (total A n U - μ)) * exp (-(x * total A n U)))
        (torusLaw ν n) :=
    ((Real.continuous_cos.comp (continuous_const.mul (ce.sub continuous_const))).mul cw).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlow_int :
      Integrable (fun U => (1 - (t * (total A n U - μ)) ^ 2 / 2) * exp (-(x * total A n U)))
        (torusLaw ν n) :=
    ((continuous_const.sub (((continuous_const.mul (ce.sub continuous_const)).pow 2).div_const 2)).mul
      cw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlow_le :
      (∫ U, (1 - (t * (total A n U - μ)) ^ 2 / 2) * exp (-(x * total A n U)) ∂torusLaw ν n) ≤
        ∫ U, Real.cos (t * (total A n U - μ)) * exp (-(x * total A n U)) ∂torusLaw ν n := by
    refine integral_mono hlow_int hcos_int fun U => ?_
    exact mul_le_mul_of_nonneg_right (one_sub_sq_div_two_le_cos _) (exp_pos _).le
  have h0_int : Integrable (fun U => exp (-(x * total A n U))) (torusLaw ν n) :=
    cw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv_int :
      Integrable (fun U => (total A n U - μ) ^ 2 * exp (-(x * total A n U))) (torusLaw ν n) :=
    (((ce.sub continuous_const).pow 2).mul cw).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlow_eval :
      (∫ U, (1 - (t * (total A n U - μ)) ^ 2 / 2) * exp (-(x * total A n U)) ∂torusLaw ν n) =
        (1 - t ^ 2 * energyVar A ν n x / 2) * Z := by
    have hpt :
        (fun U => (1 - (t * (total A n U - μ)) ^ 2 / 2) * exp (-(x * total A n U))) =
          fun U => exp (-(x * total A n U)) -
            (t ^ 2 / 2) * ((total A n U - μ) ^ 2 * exp (-(x * total A n U))) := by
      funext U
      ring
    rw [hpt, integral_sub h0_int (hv_int.const_mul (t ^ 2 / 2)), integral_const_mul]
    have hZne : Z ≠ 0 := (torus_pos (ν := ν) (A.at x) (2 * n) (2 * n) (2 * n) (2 * n)).ne'
    have hvar_mul :
        (∫ U, (total A n U - μ) ^ 2 * exp (-(x * total A n U)) ∂torusLaw ν n) =
          energyVar A ν n x * Z := by
      unfold energyVar
      change _ = _ / Z * Z
      exact (div_mul_cancel₀ _ hZne).symm
    rw [← torus_at_eq A n x, hvar_mul]
    change Z - t ^ 2 / 2 * (energyVar A ν n x * Z) = _
    ring
  calc
    (1 - z.im ^ 2 * energyVar A ν n z.re / 2) * Z
        = ∫ U, (1 - (t * (total A n U - μ)) ^ 2 / 2) * exp (-(x * total A n U)) ∂torusLaw ν n :=
          hlow_eval.symm
    _ ≤ ∫ U, Real.cos (t * (total A n U - μ)) * exp (-(x * total A n U)) ∂torusLaw ν n := hlow_le
    _ = (phase * partition (Action.none G) A ν n z).re := hre_eq.symm
    _ ≤ ‖partition (Action.none G) A ν n z‖ := hre_le

theorem partition_ne_zero_of_var (n : ℕ) {z : ℂ}
    (h : z.im ^ 2 * energyVar A ν n z.re < 2) :
    partition (Action.none G) A ν n z ≠ 0 := by
  intro hz
  have hge := partition_norm_ge_var (ν := ν) A n z
  rw [hz, norm_zero] at hge
  have hZ : 0 < torus (A.at z.re) ν (2 * n) (2 * n) (2 * n) (2 * n) :=
    torus_pos (ν := ν) (A.at z.re) (2 * n) (2 * n) (2 * n) (2 * n)
  have hcoef : 0 < 1 - z.im ^ 2 * energyVar A ν n z.re / 2 := by linarith
  have hprod : 0 < (1 - z.im ^ 2 * energyVar A ν n z.re / 2) *
      torus (A.at z.re) ν (2 * n) (2 * n) (2 * n) (2 * n) := mul_pos hcoef hZ
  linarith

theorem complex_zero_im_lower_bound (n : ℕ) {z : ℂ}
    (hz : partition (Action.none G) A ν n z = 0) :
    2 ≤ z.im ^ 2 * energyVar A ν n z.re := by
  by_contra! hlt
  exact partition_ne_zero_of_var A n hlt hz

theorem exp_reading_eq (k : ℕ) (b : ℝ) :
    exp (reading A ν k b) =
      torus (A.at b) ν (2 * rung k) (2 * rung k) (2 * rung k) (2 * rung k) ^ 81 /
        torus (A.at b) ν (2 * rung (k + 1)) (2 * rung (k + 1))
          (2 * rung (k + 1)) (2 * rung (k + 1)) := by
  have next : rung (k + 1) = 3 * rung k := by unfold rung; ring
  have p₁ := torus_pos (ν := ν) (A.at b) (2 * rung k) (2 * rung k) (2 * rung k) (2 * rung k)
  have p₂ := torus_pos (ν := ν) (A.at b) (2 * (3 * rung k)) (2 * (3 * rung k))
    (2 * (3 * rung k)) (2 * (3 * rung k))
  rw [next]
  unfold Torus.reading ThermalBridge.pressure ThermalBridge.cube table
  rw [exp_sub, exp_log p₂]
  congr 1
  have h := Real.exp_natCast_mul 81
    (log (torus (A.at b) ν (2 * rung k) (2 * rung k) (2 * rung k) (2 * rung k)))
  rw [exp_log p₁] at h
  exact_mod_cast h

theorem quotient_bound_of_var (k : ℕ) {z : ℂ}
    (hvar : z.im ^ 2 * energyVar A ν (rung (k + 1)) z.re ≤ 1) :
    partition (Action.none G) A ν (rung (k + 1)) z ≠ 0 ∧
      ‖partition (Action.none G) A ν (rung k) z‖ ^ 81 ≤
        (2 * exp (reading A ν k z.re)) * ‖partition (Action.none G) A ν (rung (k + 1)) z‖ := by
  have hne : partition (Action.none G) A ν (rung (k + 1)) z ≠ 0 :=
    partition_ne_zero_of_var (ν := ν) A (rung (k + 1)) (by linarith)
  refine ⟨hne, ?_⟩
  let Z := torus (A.at z.re) ν (2 * rung k) (2 * rung k) (2 * rung k) (2 * rung k)
  let Z' := torus (A.at z.re) ν (2 * rung (k + 1)) (2 * rung (k + 1))
    (2 * rung (k + 1)) (2 * rung (k + 1))
  have hZ'pos : 0 < Z' :=
    torus_pos (ν := ν) (A.at z.re) (2 * rung (k + 1)) (2 * rung (k + 1))
      (2 * rung (k + 1)) (2 * rung (k + 1))
  have hup : ‖partition (Action.none G) A ν (rung k) z‖ ^ 81 ≤ Z ^ 81 :=
    pow_le_pow_left₀ (norm_nonneg _) (partition_norm_le_real (ν := ν) A (rung k) z) 81
  have hge := partition_norm_ge_var (ν := ν) A (rung (k + 1)) z
  have hhalf : (1 / 2 : ℝ) * Z' ≤ ‖partition (Action.none G) A ν (rung (k + 1)) z‖ := by
    have hcoef : (1 / 2 : ℝ) ≤ 1 - z.im ^ 2 * energyVar A ν (rung (k + 1)) z.re / 2 := by
      linarith
    exact (mul_le_mul_of_nonneg_right hcoef hZ'pos.le).trans hge
  have hexp : Z ^ 81 = exp (reading A ν k z.re) * Z' := by
    have er := exp_reading_eq (ν := ν) A k z.re
    exact ((div_eq_iff hZ'pos.ne').mp er.symm)
  calc
    ‖partition (Action.none G) A ν (rung k) z‖ ^ 81
        ≤ Z ^ 81 := hup
    _ = exp (reading A ν k z.re) * Z' := hexp
    _ = (2 * exp (reading A ν k z.re)) * ((1 / 2 : ℝ) * Z') := by ring
    _ ≤ (2 * exp (reading A ν k z.re)) * ‖partition (Action.none G) A ν (rung (k + 1)) z‖ :=
        mul_le_mul_of_nonneg_left hhalf (by positivity)

theorem reading_slope_of_real_var {k : ℕ} {b ρ R_max : ℝ} (hρ : 0 < ρ)
    (h₀ : 0 ≤ reading A ν k b)
    (hvar : ∀ x ∈ Icc (b - ρ) (b + ρ), ρ ^ 2 * energyVar A ν (rung (k + 1)) x ≤ 1)
    (hread : ∀ x ∈ Icc (b - ρ) (b + ρ), reading A ν k x ≤ R_max) :
    (∀ z ∈ closedBall (b : ℂ) ρ,
      partition (Action.none G) A ν (rung (k + 1)) z ≠ 0 ∧
      ‖partition (Action.none G) A ν (rung k) z‖ ^ 81 ≤
        (2 * exp R_max) * ‖partition (Action.none G) A ν (rung (k + 1)) z‖) ∧
    (∃ s, HasDerivAt (reading A ν k) s b ∧ s ≤ 2 * exp R_max / ρ) := by
  have hguard : ∀ z ∈ closedBall (b : ℂ) ρ,
      partition (Action.none G) A ν (rung (k + 1)) z ≠ 0 ∧
      ‖partition (Action.none G) A ν (rung k) z‖ ^ 81 ≤
        (2 * exp R_max) * ‖partition (Action.none G) A ν (rung (k + 1)) z‖ := by
    intro z hz
    have hnorm : ‖z - (b : ℂ)‖ ≤ ρ := by rwa [mem_closedBall, dist_eq_norm] at hz
    have hre_abs : |z.re - b| ≤ ρ := by
      have h1 := Complex.abs_re_le_norm (z - (b : ℂ))
      simpa using h1.trans hnorm
    have hre_mem : z.re ∈ Icc (b - ρ) (b + ρ) := by
      rcases abs_le.mp hre_abs with ⟨hl, hr⟩
      exact ⟨by linarith, by linarith⟩
    have him_abs : |z.im| ≤ ρ := by
      have h1 := Complex.abs_im_le_norm (z - (b : ℂ))
      simpa using h1.trans hnorm
    have him_sq : z.im ^ 2 ≤ ρ ^ 2 := by
      rw [← sq_abs z.im]
      exact pow_le_pow_left₀ (abs_nonneg _) him_abs 2
    have hvar_z : z.im ^ 2 * energyVar A ν (rung (k + 1)) z.re ≤ 1 := by
      calc
        z.im ^ 2 * energyVar A ν (rung (k + 1)) z.re
            ≤ ρ ^ 2 * energyVar A ν (rung (k + 1)) z.re :=
              mul_le_mul_of_nonneg_right him_sq (energyVar_nonneg (ν := ν) A (rung (k + 1)) z.re)
        _ ≤ 1 := hvar z.re hre_mem
    obtain ⟨hne, hq⟩ := quotient_bound_of_var (ν := ν) A k hvar_z
    refine ⟨hne, hq.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hread z.re hre_mem)) zero_le_two)
      (norm_nonneg _)
  refine ⟨hguard, ?_⟩
  let q : ℂ → ℂ := fun z =>
    partition (Action.none G) A ν (rung k) z ^ 81 /
      partition (Action.none G) A ν (rung (k + 1)) z
  have hq_diff : ∀ z ∈ closedBall (b : ℂ) ρ, DifferentiableAt ℂ q z := fun z hz =>
    ((partition_entire (ν := ν) (Action.none G) A (rung k) z).pow 81).div
      (partition_entire (ν := ν) (Action.none G) A (rung (k + 1)) z) (hguard z hz).1
  have hq_real : ∀ x : ℝ, q (x : ℂ) = ((exp (reading A ν k x) : ℝ) : ℂ) := fun x => by
    dsimp only [q]
    rw [partition_real, partition_real, exp_reading_eq (ν := ν) A k x]
    push_cast
    rfl
  have hsmall : ∀ z ∈ sphere (b : ℂ) ρ, ‖q z‖ ≤ 2 * exp R_max := fun z hz => by
    have hm := sphere_subset_closedBall hz
    dsimp only [q]
    rw [norm_div, norm_pow, div_le_iff₀ (norm_pos_iff.mpr (hguard z hm).1)]
    exact (hguard z hm).2
  have hon : DifferentiableOn ℂ q (closedBall (b : ℂ) ρ) :=
    fun z hz => (hq_diff z hz).differentiableWithinAt
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
    (hon.diffContOnCl_ball subset_rfl) hsmall
  have hdq : HasDerivAt q (deriv q (b : ℂ)) (b : ℂ) :=
    (hq_diff (b : ℂ) (mem_closedBall_self hρ.le)).hasDerivAt
  have hre := hdq.real_of_complex
  have hval : ∀ x : ℝ, (q (x : ℂ)).re = exp (reading A ν k x) := fun x => by
    rw [hq_real, Complex.ofReal_re]
  have hsame : reading A ν k = fun x : ℝ => log ((q (x : ℂ)).re) := by
    funext x
    rw [hval, log_exp]
  have hdl := hre.log (by rw [hval]; exact (exp_pos _).ne')
  rw [← hsame, hval] at hdl
  refine ⟨_, hdl, ?_⟩
  have hone : 1 ≤ exp (reading A ν k b) := one_le_exp h₀
  have htop : (deriv q (b : ℂ)).re ≤ 2 * exp R_max / ρ :=
    (Complex.re_le_norm _).trans hcauchy
  have hnn : 0 ≤ 2 * exp R_max / ρ := by positivity
  rw [div_le_iff₀ (exp_pos _)]
  nlinarith only [hone, htop, hnn]

end TorusVariance

end YMMassGap.MasterAssembly.VarianceShield
