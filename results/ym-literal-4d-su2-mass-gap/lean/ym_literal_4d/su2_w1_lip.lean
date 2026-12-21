module

public import ym_mass_gap.quantum_rigidity.wasserstein_su2_bessel_push
public import ym_mass_gap.nonabelian_rigidity.su2_chordal_w1

/-!
# Unconditional Literal `SU(2)` Measurable TV & Sharp All-Lip Chordal `W₁` Bounds

Module 1 of the pure-Lean 4 unconditional foundation for literal 4D `SU(2)` Wilson lattice gauge
theory mass gaps. All theorems are proved directly on literal `YMMassGap.SU2`,
`YMMassGap.su2Haar`, `su2Expect`, and `su2ChordDist` with zero hypotheses and standard axioms only:

1. **Measurable Bounded Total-Variation Bound (`su2_boltzmann_l1_density_le`,
   `su2_boltzmann_tv_measurable_le`)**:
   - `∫ u : SU2, |exp(⟨u, V'⟩) / Z(V') - exp(⟨u, V⟩) / Z(V)| ∂su2Haar ≤ (1 / 2) √(qnormSq (V' - V))`
   - For every `M ≥ 0` and every measurable `f : SU2 → ℝ` with `∀ u, |f u| ≤ M` (no continuity!):
     `|su2Expect V' f - su2Expect V f| ≤ (M / 2) * √(qnormSq (V' - V))`.
2. **All-Lip `1 / (2 √3)` Chordal `W₁` Bound (`su2_boltzmann_chordal_lipschitz_inv_two_sqrt_three_of_lip`)**:
   - Removes the `C¹` hypothesis from `su2_boltzmann_chordal_lipschitz_inv_two_sqrt_three` via
     exact analytic `ℝ⁴` Boltzmann mollification on `SU(2)`.
3. **Sharp All-Angle `1 / 4` Chordal `W₁` Bound (`su2_boltzmann_chordal_lipschitz_quarter_of_lip`)**:
   - Lifts the `B⁴` divergence-free Beckmann flow of `su2_chordal_w1` directly to literal
     `YMMassGap.su2Haar` for EVERY chordal `L`-Lipschitz `f : SU2 → ℝ` and ALL `V, V' : Fin 4 → ℝ`:
     `|su2Expect V' f - su2Expect V f| ≤ (L / 4) * √(qnormSq (V' - V))`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Real MeasureTheory Set Filter Topology
open scoped BigOperators
open YMMassGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.WassersteinSU2BesselPush
open YMMassGap.NonabelianRigidity

namespace Results.YMLiteral4DSU2

/-! ## Section 1: Elementary `SU(2)` / `su2Haar` Helpers & Exact Weyl Identification -/

section Helpers

/-- Continuous functions on compact `SU2` are `su2Haar`-integrable. -/
lemma su2_integrable_of_cont {f : SU2 → ℝ} (hf : Continuous f) :
    Integrable f su2Haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Measurable bounded functions on `SU2` are `su2Haar`-integrable. -/
lemma su2_integrable_of_meas_bdd {f : SU2 → ℝ} {M : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ u : SU2, |f u| ≤ M) :
    Integrable f su2Haar :=
  (integrable_const M).mono' hf_meas.aestronglyMeasurable
    (Eventually.of_forall fun u => by simpa [Real.norm_eq_abs] using hf_bdd u)

/-- Cauchy–Schwarz bound `|qdot u.1 v| ≤ √(qnormSq v)` on `SU2`. -/
lemma abs_qdot_su2_le (u : SU2) (v : Fin 4 → ℝ) :
    |qdot u.1 v| ≤ Real.sqrt (qnormSq v) :=
  (Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg v)).mpr
    (by rw [sq_abs]; simpa [qnormSq_su2] using qdot_sq_le u.1 v)

/-- Strict positivity of the single-link `SU2` partition function `su2Z v > 0`. -/
lemma su2Z_pos_all (v : Fin 4 → ℝ) : 0 < su2Z v := by
  unfold su2Z
  have hM : ∀ u : SU2, Real.exp (-Real.sqrt (qnormSq v)) ≤ Real.exp (qdot u.1 v) := fun u =>
    Real.exp_monotone (neg_le_of_abs_le (abs_qdot_su2_le u v))
  have hle : ∫ _u : SU2, Real.exp (-Real.sqrt (qnormSq v)) ∂su2Haar ≤
      ∫ u : SU2, Real.exp (qdot u.1 v) ∂su2Haar :=
    integral_mono (integrable_const _) (su2_integrable_of_cont (continuous_qdot_su2 v).rexp) hM
  rw [integral_const, probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- Inner product with `r • e₀`: `qdot u.1 (r • e0Vec) = r * u.1 0`. -/
lemma qdot_e0_mul (u : SU2) (r : ℝ) :
    qdot u.1 (fun k => r * e0Vec k) = r * u.1 0 := by
  unfold qdot e0Vec; simp; ring

/-- `su2Expect v` on constants equals the constant. -/
lemma su2Expect_const_all (v : Fin 4 → ℝ) (c : ℝ) :
    su2Expect v (fun _ => c) = c := by
  unfold su2Expect
  rw [integral_const_mul]
  exact mul_div_cancel_right₀ c (su2Z_pos_all v).ne'

/-- Constant scaling pulls out of `su2Expect`. -/
lemma su2Expect_const_mul_all (v : Fin 4 → ℝ) (c : ℝ) (f : SU2 → ℝ) :
    su2Expect v (fun u => c * f u) = c * su2Expect v f := by
  unfold su2Expect
  simp_rw [mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

/-- Additivity of `su2Expect` for continuous observables. -/
lemma su2Expect_add_cont (v : Fin 4 → ℝ) (f g : SU2 → ℝ) (hf : Continuous f) (hg : Continuous g) :
    su2Expect v (fun u => f u + g u) = su2Expect v f + su2Expect v g := by
  unfold su2Expect
  have h1 : Integrable (fun u : SU2 => f u * Real.exp (qdot u.1 v)) su2Haar :=
    su2_integrable_of_cont (hf.mul (continuous_qdot_su2 v).rexp)
  have h2 : Integrable (fun u : SU2 => g u * Real.exp (qdot u.1 v)) su2Haar :=
    su2_integrable_of_cont (hg.mul (continuous_qdot_su2 v).rexp)
  simp_rw [add_mul]
  rw [integral_add h1 h2, add_div]

/-- Subtractivity of `su2Expect` for continuous observables. -/
lemma su2Expect_sub_cont (v : Fin 4 → ℝ) (f g : SU2 → ℝ) (hf : Continuous f) (hg : Continuous g) :
    su2Expect v (fun u => f u - g u) = su2Expect v f - su2Expect v g := by
  unfold su2Expect
  have h1 : Integrable (fun u : SU2 => f u * Real.exp (qdot u.1 v)) su2Haar :=
    su2_integrable_of_cont (hf.mul (continuous_qdot_su2 v).rexp)
  have h2 : Integrable (fun u : SU2 => g u * Real.exp (qdot u.1 v)) su2Haar :=
    su2_integrable_of_cont (hg.mul (continuous_qdot_su2 v).rexp)
  simp_rw [sub_mul]
  rw [integral_sub h1 h2, sub_div]

/-- Nonnegativity of `su2Expect`. -/
lemma su2Expect_nonneg_all (v : Fin 4 → ℝ) {f : SU2 → ℝ} (hf : ∀ u, 0 ≤ f u) :
    0 ≤ su2Expect v f :=
  div_nonneg (integral_nonneg fun u => mul_nonneg (hf u) (Real.exp_pos _).le) (su2Z_pos_all v).le

/-- Monotonicity of `su2Expect` for continuous observables. -/
lemma su2Expect_mono_cont (v : Fin 4 → ℝ) (f g : SU2 → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ u, f u ≤ g u) :
    su2Expect v f ≤ su2Expect v g := by
  have hsub := su2Expect_nonneg_all v (f := fun u => g u - f u) (fun u => sub_nonneg.mpr (hle u))
  rw [su2Expect_sub_cont v g f hg hf] at hsub
  linarith

/-- Triangle inequality `|su2Expect v f| ≤ su2Expect v (|f ·|)` for continuous `f`. -/
lemma abs_su2Expect_le (v : Fin 4 → ℝ) {f : SU2 → ℝ} (hf : Continuous f) :
    |su2Expect v f| ≤ su2Expect v (fun u => |f u|) := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 := su2Expect_mono_cont v (fun u => -|f u|) f hf.abs.neg hf (fun u => neg_abs_le (f u))
    have h2 : su2Expect v (fun u => -|f u|) = -(su2Expect v (fun u => |f u|)) := by
      have := su2Expect_const_mul_all v (-1) (fun u => |f u|)
      simpa using this
    linarith
  · exact su2Expect_mono_cont v f (fun u => |f u|) hf hf.abs (fun u => le_abs_self (f u))

/-- Uniform bound on `|su2Expect v f - su2Expect v g|` from uniform pointwise difference. -/
lemma abs_su2Expect_sub_le_of_uniform (v : Fin 4 → ℝ) {f g : SU2 → ℝ} {ε : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hε : ∀ u : SU2, |f u - g u| ≤ ε) :
    |su2Expect v f - su2Expect v g| ≤ ε := by
  rw [← su2Expect_sub_cont v f g hf hg]
  calc |su2Expect v (fun u => f u - g u)|
      ≤ su2Expect v (fun u => |f u - g u|) := abs_su2Expect_le v (hf.sub hg)
    _ ≤ su2Expect v (fun _ => ε) :=
        su2Expect_mono_cont v (fun u => |f u - g u|) (fun _ => ε) (hf.sub hg).abs continuous_const hε
    _ = ε := su2Expect_const_all v ε

/-- Cauchy–Schwarz inequality for `su2Expect` on continuous observables. -/
lemma su2Expect_cauchy_schwarz (v : Fin 4 → ℝ) {f g : SU2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (su2Expect v (fun u => f u * g u)) ^ 2 ≤
      su2Expect v (fun u => f u ^ 2) * su2Expect v (fun u => g u ^ 2) := by
  set a := su2Expect v (fun u => f u ^ 2)
  set b := su2Expect v (fun u => f u * g u)
  set c := su2Expect v (fun u => g u ^ 2)
  have ha : 0 ≤ a := su2Expect_nonneg_all v (fun u => sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c := by
    intro t
    have hnn := su2Expect_nonneg_all v (f := fun u => (t * f u + g u) ^ 2) (fun u => sq_nonneg _)
    have hexp : (fun u => (t * f u + g u) ^ 2) =
        fun u => (t ^ 2 * f u ^ 2 + (2 * t) * (f u * g u)) + g u ^ 2 := by
      funext u; ring
    rw [hexp,
      su2Expect_add_cont v (fun u => t ^ 2 * f u ^ 2 + (2 * t) * (f u * g u)) (fun u => g u ^ 2)
        ((continuous_const.mul (hf.pow 2)).add (continuous_const.mul (hf.mul hg))) (hg.pow 2),
      su2Expect_add_cont v (fun u => t ^ 2 * f u ^ 2) (fun u => (2 * t) * (f u * g u))
        (continuous_const.mul (hf.pow 2)) (continuous_const.mul (hf.mul hg)),
      su2Expect_const_mul_all, su2Expect_const_mul_all] at hnn
    change 0 ≤ t ^ 2 * a + 2 * t * b + c at hnn
    linarith
  rcases ha.eq_or_lt with ha0 | hapos
  · have h1 : ∀ t : ℝ, 0 ≤ 2 * b * t + c := fun t => by simpa [← ha0] using hquad t
    have hb0 : b = 0 := by
      by_contra hne
      have hbad := h1 (-(c + 1) / (2 * b))
      have : 2 * b * (-(c + 1) / (2 * b)) + c = -1 := by field_simp [hne]; ring
      linarith
    rw [hb0, ← ha0]; norm_num
  · have hmin := hquad (-b / a)
    have : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (a * c - b ^ 2) / a := by
      field_simp [hapos.ne']; ring
    rw [this, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hneg⟩ <;> linarith

/-- **Exact Weyl Class-Function Integration in `x = cos θ ∈ [-1, 1]`**:
For EVERY continuous `g : ℝ → ℝ`,
`∫ u : SU2, g (u.1 0) ∂su2Haar = (2 / π) * ∫ x in (-1)..1, g x * √(1 - x²)`. -/
theorem su2Haar_weyl_x_integral {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ u : SU2, g (u.1 0) ∂su2Haar =
      (2 / Real.pi) * ∫ x in (-1 : ℝ)..1, g x * Real.sqrt (1 - x ^ 2) := by
  rw [su2Haar_weyl_class_integral hg]
  congr 1
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := Real.pi)
    (g := fun x : ℝ => g x * Real.sqrt (1 - x ^ 2))
    (f := Real.cos) (f' := fun θ => -Real.sin θ)
    (fun θ _ => Real.hasDerivAt_cos θ)
    (Real.continuous_sin.neg.continuousOn)
    (hg.mul (by fun_prop))
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  have hcongr : ∫ θ in (0 : ℝ)..Real.pi,
      (fun x : ℝ => g x * Real.sqrt (1 - x ^ 2)) (Real.cos θ) * (-Real.sin θ) =
      -(∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.sin θ ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    dsimp only
    rw [h1, Real.sqrt_sq hsin_nn]
    ring
  simp only [Function.comp_def] at hsub
  rw [hcongr] at hsub
  linarith

/-- Exact identification `su2Z (κ • e₀) = (2 / π) * su2Z1 κ` on literal `su2Haar`. -/
theorem su2Z_e0_eq (κ : ℝ) :
    su2Z (fun k => κ * e0Vec k) = (2 / Real.pi) * su2Z1 κ := by
  unfold su2Z su2Z1
  have hcongr : (fun u : SU2 => Real.exp (qdot u.1 (fun k => κ * e0Vec k))) =
      fun u : SU2 => Real.exp (κ * u.1 0) := funext fun u => by rw [qdot_e0_mul]
  rw [hcongr, su2Haar_weyl_x_integral (g := fun x => Real.exp (κ * x)) (by fun_prop)]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _; ring

/-- Exact identification `su2Mean κ = su2MeanCos κ` on literal `su2Haar`. -/
theorem su2Mean_eq_su2MeanCos (κ : ℝ) : su2Mean κ = su2MeanCos κ := by
  unfold su2Mean su2Expect su2MeanCos su2M1
  have hcongr : (fun u : SU2 => u.1 0 * Real.exp (qdot u.1 (fun k => κ * e0Vec k))) =
      fun u : SU2 => u.1 0 * Real.exp (κ * u.1 0) := funext fun u => by rw [qdot_e0_mul]
  rw [hcongr, su2Z_e0_eq κ,
    su2Haar_weyl_x_integral (g := fun x => x * Real.exp (κ * x)) (by fun_prop)]
  have hpi : (2 / Real.pi : ℝ) ≠ 0 := div_ne_zero (by norm_num) Real.pi_pos.ne'
  rw [mul_div_mul_left _ _ hpi]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _; ring

/-- Every chordal `L`-Lipschitz function on `SU2` is continuous. -/
lemma continuous_of_su2ChordDist_lip {L : ℝ} {f : SU2 → ℝ}
    (hlip : ∀ u v : SU2, |f u - f v| ≤ L * su2ChordDist u v) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro u₀
  have hdist_cont : Continuous (fun u : SU2 => su2ChordDist u u₀) := by
    unfold su2ChordDist qnormSq qdot
    refine Real.continuous_sqrt.comp ?_
    have hc : ∀ k : Fin 4, Continuous (fun u : SU2 => (u.1 - u₀.1) k) := fun k =>
      (continuous_su2_coord k).sub continuous_const
    exact ((((hc 0).mul (hc 0)).add ((hc 1).mul (hc 1))).add
      ((hc 2).mul (hc 2))).add ((hc 3).mul (hc 3))
  have hdist_zero : su2ChordDist u₀ u₀ = 0 := by
    unfold su2ChordDist qnormSq qdot; simp
  have htend0 : Tendsto (fun u : SU2 => L * su2ChordDist u u₀) (𝓝 u₀) (𝓝 0) := by
    have hcontL : Continuous (fun u : SU2 => L * su2ChordDist u u₀) := continuous_const.mul hdist_cont
    simpa [ContinuousAt, hdist_zero] using hcontL.continuousAt (x := u₀)
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hev := (Metric.tendsto_nhds.mp htend0) ε hε
  filter_upwards [hev] with u hu
  rw [Real.dist_eq, sub_zero] at hu
  rw [Real.dist_eq]
  have hle : |f u - f u₀| ≤ |L * su2ChordDist u u₀| :=
    (hlip u u₀).trans (le_abs_self _)
  exact lt_of_le_of_lt hle hu

/-- Exact line derivative of `t ↦ su2Expect (V + t W) f` equals the Boltzmann covariance. -/
lemma hasDerivAt_su2Expect_line_all (V W : Fin 4 → ℝ) {f : SU2 → ℝ} (hf : Continuous f) (t₀ : ℝ) :
    let Vt : ℝ → Fin 4 → ℝ := fun t k => V k + t * W k
    HasDerivAt (fun t => su2Expect (Vt t) f)
      (su2Expect (Vt t₀) (fun u => (f u - su2Expect (Vt t₀) f) *
        (qdot u.1 W - su2Expect (Vt t₀) (fun u => qdot u.1 W)))) t₀ := by
  intro Vt
  have hdot : ∀ (t : ℝ) (u : SU2), qdot u.1 (Vt t) = qdot u.1 V + t * qdot u.1 W := fun t u => by
    unfold qdot Vt; ring
  have hderiv_int : ∀ {h : SU2 → ℝ}, Continuous h →
      HasDerivAt (fun t => ∫ u : SU2, h u * Real.exp (qdot u.1 (Vt t)) ∂su2Haar)
        (∫ u : SU2, h u * qdot u.1 W * Real.exp (qdot u.1 (Vt t₀)) ∂su2Haar) t₀ := by
    intro h hh
    obtain ⟨Mh, hMh0, hMh⟩ : ∃ Mh : ℝ, 0 ≤ Mh ∧ ∀ u : SU2, |h u| ≤ Mh := by
      obtain ⟨um, _, hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hh.abs.continuousOn
      exact ⟨|h um|, abs_nonneg _, fun u => hm (Set.mem_univ u)⟩
    let MV := Real.sqrt (qnormSq V)
    let MW := Real.sqrt (qnormSq W)
    let C := Mh * MW * Real.exp (MV + (|t₀| + 1) * MW)
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := su2Haar) (F := fun t u => h u * Real.exp (qdot u.1 (Vt t)))
      (F' := fun t u => h u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)))
      (bound := fun _ => C) (Metric.ball_mem_nhds t₀ one_pos)
      (Eventually.of_forall fun t => (hh.mul (continuous_qdot_su2 (Vt t)).rexp).aestronglyMeasurable)
      (su2_integrable_of_cont (hh.mul (continuous_qdot_su2 (Vt t₀)).rexp))
      ((hh.mul (continuous_qdot_su2 W)).mul (continuous_qdot_su2 (Vt t₀)).rexp).aestronglyMeasurable
      (Eventually.of_forall fun u t ht => by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have ht_abs : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (qdot u.1 (Vt t)) ≤ Real.exp (MV + (|t₀| + 1) * MW) := by
          apply Real.exp_monotone; rw [hdot]
          have h1 := (abs_le.mp (abs_qdot_su2_le u V)).2
          have h2 : t * qdot u.1 W ≤ (|t₀| + 1) * MW :=
            (le_abs_self _).trans (by
              rw [abs_mul]
              exact mul_le_mul ht_abs (abs_qdot_su2_le u W) (abs_nonneg _) (by positivity))
          linarith
        exact mul_le_mul (mul_le_mul (hMh u) (abs_qdot_su2_le u W) (abs_nonneg _) hMh0) hexp
          (Real.exp_pos _).le (mul_nonneg hMh0 (Real.sqrt_nonneg _)))
      (integrable_const C)
      (Eventually.of_forall fun u t _ => by
        have hlin : HasDerivAt (fun s => qdot u.1 (Vt s)) (qdot u.1 W) t := by
          have heq : (fun s => qdot u.1 (Vt s)) = fun s => qdot u.1 V + s * qdot u.1 W :=
            funext fun s => hdot s u
          rw [heq]; simpa using ((hasDerivAt_id t).mul_const (qdot u.1 W)).const_add (qdot u.1 V)
        convert (hlin.exp).const_mul (h u) using 1; ring)
    exact hres.2
  have hZpos : 0 < su2Z (Vt t₀) := su2Z_pos_all (Vt t₀)
  have hnum := hderiv_int hf
  have hden := hderiv_int (h := fun _ => (1 : ℝ)) continuous_const
  have hZ : (∫ u : SU2, (1 : ℝ) * Real.exp (qdot u.1 (Vt t₀)) ∂su2Haar) = su2Z (Vt t₀) := by
    unfold su2Z; simp
  have hdiv := hnum.div hden (by rw [hZ]; exact hZpos.ne')
  have heq_g : (fun t => su2Expect (Vt t) f) =
      fun t => (∫ u : SU2, f u * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) /
        (∫ u : SU2, 1 * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) := by
    funext t; unfold su2Expect su2Z; simp
  rw [heq_g]
  convert hdiv using 1
  set mf := su2Expect (Vt t₀) f
  set mW := su2Expect (Vt t₀) (fun u => qdot u.1 W)
  have hcov : su2Expect (Vt t₀) (fun u => (f u - mf) * (qdot u.1 W - mW)) =
      su2Expect (Vt t₀) (fun u => f u * qdot u.1 W) - mf * mW := by
    have hsplit : (fun u : SU2 => (f u - mf) * (qdot u.1 W - mW)) =
        fun u => ((f u * qdot u.1 W - mW * f u) - mf * qdot u.1 W) + mf * mW := by
      funext u; ring
    have hcW : Continuous (fun u : SU2 => qdot u.1 W) := continuous_qdot_su2 W
    rw [hsplit,
      su2Expect_add_cont _ (fun u => (f u * qdot u.1 W - mW * f u) - mf * qdot u.1 W)
        (fun _ => mf * mW)
        (((hf.mul hcW).sub (continuous_const.mul hf)).sub (continuous_const.mul hcW))
        continuous_const,
      su2Expect_sub_cont _ (fun u => f u * qdot u.1 W - mW * f u) (fun u => mf * qdot u.1 W)
        ((hf.mul hcW).sub (continuous_const.mul hf)) (continuous_const.mul hcW),
      su2Expect_sub_cont _ (fun u => f u * qdot u.1 W) (fun u => mW * f u)
        (hf.mul hcW) (continuous_const.mul hf),
      su2Expect_const_mul_all, su2Expect_const_mul_all, su2Expect_const_all]
    change su2Expect (Vt t₀) (fun u => f u * qdot u.1 W) - mW * mf - mf * mW + mf * mW = _
    ring
  rw [hcov, hZ]
  dsimp only [mf, mW]
  unfold su2Expect
  simp only [one_mul]
  field_simp [hZpos.ne']

end Helpers

/-! ## Section 2: Measurable Bounded Total-Variation Bound on Literal `su2Haar` -/

section MeasurableTV

/-- **Exact `L¹` Boltzmann Density Total-Variation Bound on Literal `su2Haar`**:
`∫ u : SU2, |exp(⟨u, V'⟩) / Z(V') - exp(⟨u, V⟩) / Z(V)| ∂su2Haar ≤ (1 / 2) * √(qnormSq (V' - V))`.
Proved by applying `su2_boltzmann_tv_lipschitz_quarter` to the smooth `[0, 1]` sign
approximations `g_ε(u) = (1/2) (1 + d(u) / √(d(u)² + ε²))` and passing `ε → 0⁺` via
dominated convergence. -/
theorem su2_boltzmann_l1_density_le (V V' : Fin 4 → ℝ) :
    ∫ u : SU2, |Real.exp (qdot u.1 V') / su2Z V' - Real.exp (qdot u.1 V) / su2Z V| ∂su2Haar ≤
      (1 / 2 : ℝ) * Real.sqrt (qnormSq (V' - V)) := by
  let pV' : SU2 → ℝ := fun u => Real.exp (qdot u.1 V') / su2Z V'
  let pV : SU2 → ℝ := fun u => Real.exp (qdot u.1 V) / su2Z V
  let d : SU2 → ℝ := fun u => pV' u - pV u
  have hpV'_cont : Continuous pV' := ((continuous_qdot_su2 V').rexp).div_const _
  have hpV_cont : Continuous pV := ((continuous_qdot_su2 V).rexp).div_const _
  have hd_cont : Continuous d := hpV'_cont.sub hpV_cont
  have hd_int : ∫ u : SU2, d u ∂su2Haar = 0 := by
    have h1 : ∫ u : SU2, pV' u ∂su2Haar = 1 := by
      unfold pV'
      rw [integral_div]
      exact div_self (su2Z_pos_all V').ne'
    have h2 : ∫ u : SU2, pV u ∂su2Haar = 1 := by
      unfold pV
      rw [integral_div]
      exact div_self (su2Z_pos_all V).ne'
    change ∫ u : SU2, (pV' u - pV u) ∂su2Haar = 0
    rw [integral_sub (su2_integrable_of_cont hpV'_cont) (su2_integrable_of_cont hpV_cont), h1, h2, sub_self]
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by positivity
  let F : ℕ → SU2 → ℝ := fun n u => d u ^ 2 / Real.sqrt (d u ^ 2 + (ε n) ^ 2)
  have hF_bound_int : ∀ n : ℕ,
      ∫ u : SU2, F n u ∂su2Haar ≤ (1 / 2 : ℝ) * Real.sqrt (qnormSq (V' - V)) := by
    intro n
    let g : SU2 → ℝ := fun u => (1 / 2 : ℝ) * (1 + d u / Real.sqrt (d u ^ 2 + (ε n) ^ 2))
    have hden_pos : ∀ u : SU2, 0 < Real.sqrt (d u ^ 2 + (ε n) ^ 2) := fun u =>
      Real.sqrt_pos.mpr (by positivity)
    have hg_cont : Continuous g := by
      refine continuous_const.mul (continuous_const.add (hd_cont.div ?_ fun u => (hden_pos u).ne'))
      exact Real.continuous_sqrt.comp ((hd_cont.pow 2).add continuous_const)
    have hg_01 : ∀ u : SU2, 0 ≤ g u ∧ g u ≤ 1 := by
      intro u
      have habs : |d u| ≤ Real.sqrt (d u ^ 2 + (ε n) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (ε n)])
      have hdiv_le : |d u / Real.sqrt (d u ^ 2 + (ε n) ^ 2)| ≤ 1 := by
        rw [abs_div, abs_of_pos (hden_pos u), div_le_one (hden_pos u)]
        exact habs
      have ⟨h1, h2⟩ := abs_le.mp hdiv_le
      dsimp only [g]
      constructor <;> linarith
    have htv := su2_boltzmann_tv_lipschitz_quarter V V' hg_cont hg_01
    have hdiff : su2Expect V' g - su2Expect V g = (1 / 2 : ℝ) * ∫ u : SU2, F n u ∂su2Haar := by
      have h1 : su2Expect V' g = ∫ u : SU2, g u * pV' u ∂su2Haar := by
        unfold su2Expect pV'
        rw [← integral_div]
        congr 1; funext u; ring
      have h2 : su2Expect V g = ∫ u : SU2, g u * pV u ∂su2Haar := by
        unfold su2Expect pV
        rw [← integral_div]
        congr 1; funext u; ring
      have hi1 : Integrable (fun u : SU2 => g u * pV' u) su2Haar :=
        su2_integrable_of_cont (hg_cont.mul hpV'_cont)
      have hi2 : Integrable (fun u : SU2 => g u * pV u) su2Haar :=
        su2_integrable_of_cont (hg_cont.mul hpV_cont)
      rw [h1, h2, ← integral_sub hi1 hi2]
      have hF_cont : Continuous (F n) :=
        (hd_cont.pow 2).div (Real.continuous_sqrt.comp ((hd_cont.pow 2).add continuous_const))
          fun u => (hden_pos u).ne'
      have hrew : (fun u : SU2 => g u * pV' u - g u * pV u) =
          fun u => (1 / 2 : ℝ) * d u + (1 / 2 : ℝ) * F n u := by
        funext u; dsimp only [g, F, d]; ring
      have hi3 : Integrable (fun u : SU2 => (1 / 2 : ℝ) * d u) su2Haar :=
        su2_integrable_of_cont (continuous_const.mul hd_cont)
      have hi4 : Integrable (fun u : SU2 => (1 / 2 : ℝ) * F n u) su2Haar :=
        su2_integrable_of_cont (continuous_const.mul hF_cont)
      rw [hrew, integral_add hi3 hi4,
        integral_const_mul, integral_const_mul, hd_int, mul_zero, zero_add]
    have hF_nn : 0 ≤ ∫ u : SU2, F n u ∂su2Haar :=
      integral_nonneg fun u => div_nonneg (sq_nonneg _) (hden_pos u).le
    rw [hdiff, abs_of_nonneg (by positivity)] at htv
    linarith
  have htend_int : Tendsto (fun n => ∫ u : SU2, F n u ∂su2Haar) atTop
      (𝓝 (∫ u : SU2, |d u| ∂su2Haar)) := by
    refine tendsto_integral_of_dominated_convergence (fun u => |d u|) ?_
      (su2_integrable_of_cont hd_cont.abs) ?_ ?_
    · intro n
      have hden_pos : ∀ u : SU2, 0 < Real.sqrt (d u ^ 2 + (ε n) ^ 2) := fun u =>
        Real.sqrt_pos.mpr (by positivity)
      exact ((hd_cont.pow 2).div (Real.continuous_sqrt.comp ((hd_cont.pow 2).add continuous_const))
        fun u => (hden_pos u).ne').aestronglyMeasurable
    · intro n
      filter_upwards with u
      have hden_pos : 0 < Real.sqrt (d u ^ 2 + (ε n) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hden_pos.le)]
      have habs : |d u| ≤ Real.sqrt (d u ^ 2 + (ε n) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (ε n)])
      rw [div_le_iff₀ hden_pos]
      calc d u ^ 2 = |d u| * |d u| := by rw [← sq, sq_abs]
        _ ≤ |d u| * Real.sqrt (d u ^ 2 + (ε n) ^ 2) :=
          mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    · filter_upwards with u
      by_cases hdu : d u = 0
      · have hzero : (fun n => F n u) = fun _ => (0 : ℝ) := by
          funext n; simp [F, hdu]
        rw [hzero, hdu, abs_zero]
        exact tendsto_const_nhds
      · have hε_tend : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have hsq_tend : Tendsto (fun n => d u ^ 2 + (ε n) ^ 2) atTop (𝓝 (d u ^ 2)) := by
          have := (tendsto_const_nhds (x := d u ^ 2)).add (hε_tend.pow 2)
          simpa using this
        have hsqrt_tend : Tendsto (fun n => Real.sqrt (d u ^ 2 + (ε n) ^ 2)) atTop (𝓝 |d u|) := by
          have := (Real.continuous_sqrt.tendsto (d u ^ 2)).comp hsq_tend
          simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this
        have hdiv_tend := (tendsto_const_nhds (x := d u ^ 2)).div hsqrt_tend (abs_ne_zero.mpr hdu)
        have hval : d u ^ 2 / |d u| = |d u| := by
          rw [← sq_abs (d u), sq, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hdu)]
        rw [hval] at hdiv_tend
        exact hdiv_tend
  exact le_of_tendsto htend_int (Eventually.of_forall hF_bound_int)

/-- **Unconditional Measurable Bounded Total-Variation Bound on Literal `su2Haar`**:
For EVERY `V, V' : Fin 4 → ℝ`, EVERY `M ≥ 0`, and EVERY measurable `f : SU2 → ℝ` with
`∀ u, |f u| ≤ M` (ZERO continuity hypothesis!):
`|su2Expect V' f - su2Expect V f| ≤ (M / 2) * √(qnormSq (V' - V))`. -/
theorem su2_boltzmann_tv_measurable_le (V V' : Fin 4 → ℝ) {M : ℝ} (hM : 0 ≤ M)
    {f : SU2 → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ u : SU2, |f u| ≤ M) :
    |su2Expect V' f - su2Expect V f| ≤ (M / 2) * Real.sqrt (qnormSq (V' - V)) := by
  let pV' : SU2 → ℝ := fun u => Real.exp (qdot u.1 V') / su2Z V'
  let pV : SU2 → ℝ := fun u => Real.exp (qdot u.1 V) / su2Z V
  have hpV'_cont : Continuous pV' := ((continuous_qdot_su2 V').rexp).div_const _
  have hpV_cont : Continuous pV := ((continuous_qdot_su2 V).rexp).div_const _
  have hfpV'_int : Integrable (fun u : SU2 => f u * pV' u) su2Haar := by
    have hbd : ∀ u : SU2, |f u * pV' u| ≤ M * (Real.exp (Real.sqrt (qnormSq V')) / su2Z V') := by
      intro u
      rw [abs_mul, abs_of_pos (div_pos (Real.exp_pos _) (su2Z_pos_all V'))]
      exact mul_le_mul (hf_bdd u)
        (div_le_div_of_nonneg_right (Real.exp_monotone (abs_le.mp (abs_qdot_su2_le u V')).2)
          (su2Z_pos_all V').le)
        (div_nonneg (Real.exp_pos _).le (su2Z_pos_all V').le) hM
    exact su2_integrable_of_meas_bdd (hf_meas.mul hpV'_cont.measurable) hbd
  have hfpV_int : Integrable (fun u : SU2 => f u * pV u) su2Haar := by
    have hbd : ∀ u : SU2, |f u * pV u| ≤ M * (Real.exp (Real.sqrt (qnormSq V)) / su2Z V) := by
      intro u
      rw [abs_mul, abs_of_pos (div_pos (Real.exp_pos _) (su2Z_pos_all V))]
      exact mul_le_mul (hf_bdd u)
        (div_le_div_of_nonneg_right (Real.exp_monotone (abs_le.mp (abs_qdot_su2_le u V)).2)
          (su2Z_pos_all V).le)
        (div_nonneg (Real.exp_pos _).le (su2Z_pos_all V).le) hM
    exact su2_integrable_of_meas_bdd (hf_meas.mul hpV_cont.measurable) hbd
  have hdiff : su2Expect V' f - su2Expect V f = ∫ u : SU2, f u * (pV' u - pV u) ∂su2Haar := by
    have h1 : su2Expect V' f = ∫ u : SU2, f u * pV' u ∂su2Haar := by
      unfold su2Expect pV'
      rw [← integral_div]
      congr 1; funext u; ring
    have h2 : su2Expect V f = ∫ u : SU2, f u * pV u ∂su2Haar := by
      unfold su2Expect pV
      rw [← integral_div]
      congr 1; funext u; ring
    rw [h1, h2, ← integral_sub hfpV'_int hfpV_int]
    congr 1; funext u; ring
  rw [hdiff]
  have habs_int : Integrable (fun u : SU2 => |f u * (pV' u - pV u)|) su2Haar := by
    have h := (hfpV'_int.sub hfpV_int).abs
    convert h using 1; funext u; simp only [Pi.sub_apply]; rw [mul_sub]
  have hM_int : Integrable (fun u : SU2 => M * |pV' u - pV u|) su2Haar :=
    su2_integrable_of_cont (continuous_const.mul (hpV'_cont.sub hpV_cont).abs)
  calc |∫ u : SU2, f u * (pV' u - pV u) ∂su2Haar|
      ≤ ∫ u : SU2, |f u * (pV' u - pV u)| ∂su2Haar := abs_integral_le_integral_abs
    _ ≤ ∫ u : SU2, M * |pV' u - pV u| ∂su2Haar := by
        refine integral_mono habs_int hM_int fun u => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hf_bdd u) (abs_nonneg _)
    _ = M * ∫ u : SU2, |pV' u - pV u| ∂su2Haar := integral_const_mul M _
    _ ≤ M * ((1 / 2 : ℝ) * Real.sqrt (qnormSq (V' - V))) :=
        mul_le_mul_of_nonneg_left (su2_boltzmann_l1_density_le V V') hM
    _ = (M / 2) * Real.sqrt (qnormSq (V' - V)) := by ring

end MeasurableTV

/-! ## Section 3: All-Lip `1 / (2 √3)` Chordal `W₁` Bound on Literal `su2Haar` -/

section AnalyticMollifyW1

/-- Continuous linear map `h ↦ qdot v h` on `Fin 4 → ℝ`. -/
def qdotCLM (v : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h => qdot v h
      map_add' := fun x y => by unfold qdot; simp; ring
      map_smul' := fun c x => by unfold qdot; simp; ring }

lemma qdotCLM_apply (v h : Fin 4 → ℝ) : qdotCLM v h = qdot v h := rfl

lemma norm_qdotCLM_le (v : Fin 4 → ℝ) :
    ‖qdotCLM v‖ ≤ |v 0| + |v 1| + |v 2| + |v 3| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [Real.norm_eq_abs, qdotCLM_apply]
  unfold qdot
  have hk : ∀ k : Fin 4, |h k| ≤ ‖h‖ := fun k => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm h k
  calc |v 0 * h 0 + v 1 * h 1 + v 2 * h 2 + v 3 * h 3|
      ≤ |v 0 * h 0 + v 1 * h 1 + v 2 * h 2| + |v 3 * h 3| := abs_add_le _ _
    _ ≤ (|v 0 * h 0 + v 1 * h 1| + |v 2 * h 2|) + |v 3 * h 3| := by linarith [abs_add_le (v 0 * h 0 + v 1 * h 1) (v 2 * h 2)]
    _ ≤ ((|v 0 * h 0| + |v 1 * h 1|) + |v 2 * h 2|) + |v 3 * h 3| := by linarith [abs_add_le (v 0 * h 0) (v 1 * h 1)]
    _ = |v 0| * |h 0| + |v 1| * |h 1| + |v 2| * |h 2| + |v 3| * |h 3| := by simp [abs_mul]
    _ ≤ |v 0| * ‖h‖ + |v 1| * ‖h‖ + |v 2| * ‖h‖ + |v 3| * ‖h‖ := by
        nlinarith [hk 0, hk 1, hk 2, hk 3, abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2), abs_nonneg (v 3)]
    _ = (|v 0| + |v 1| + |v 2| + |v 3|) * ‖h‖ := by ring

lemma norm_qdotCLM_su2_le (g : SU2) : ‖qdotCLM g.1‖ ≤ 4 := by
  have hle : ∀ k : Fin 4, |g.1 k| ≤ 1 := fun k => by
    have hsq : g.1 k ^ 2 ≤ 1 := by
      have hg := g.2
      fin_cases k
      · change g.1 0 ^ 2 ≤ 1; nlinarith [sq_nonneg (g.1 1), sq_nonneg (g.1 2), sq_nonneg (g.1 3)]
      · change g.1 1 ^ 2 ≤ 1; nlinarith [sq_nonneg (g.1 0), sq_nonneg (g.1 2), sq_nonneg (g.1 3)]
      · change g.1 2 ^ 2 ≤ 1; nlinarith [sq_nonneg (g.1 0), sq_nonneg (g.1 1), sq_nonneg (g.1 3)]
      · change g.1 3 ^ 2 ≤ 1; nlinarith [sq_nonneg (g.1 0), sq_nonneg (g.1 1), sq_nonneg (g.1 2)]
    nlinarith [sq_abs (g.1 k), abs_nonneg (g.1 k)]
  exact (norm_qdotCLM_le g.1).trans (by linarith [hle 0, hle 1, hle 2, hle 3])

lemma continuous_qdotCLM_su2 : Continuous (fun g : SU2 => qdotCLM g.1) := by
  have heq : (fun g : SU2 => qdotCLM g.1) =
      fun g : SU2 =>
        ((g.1 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0 +
          g.1 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) +
          g.1 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2) +
          g.1 3 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3 := by
    funext g; ext h
    simp [qdotCLM_apply, qdot, mul_comm]
  rw [heq]
  exact ((((continuous_su2_coord 0).smul continuous_const).add
    ((continuous_su2_coord 1).smul continuous_const)).add
    ((continuous_su2_coord 2).smul continuous_const)).add
    ((continuous_su2_coord 3).smul continuous_const)

/-- Exact analytic `ℝ⁴` Boltzmann mollifier of `f : SU2 → ℝ` at concentration `M > 0`:
`F_M(x) = (1 / Z(M e₀)) * ∫ g : SU2, f g * exp(M * ⟨g, x⟩) ∂su2Haar`. -/
def su2AnalyticMollify (f : SU2 → ℝ) (M : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (1 / su2Z (fun k => M * e0Vec k)) * ∫ g : SU2, f g * Real.exp (M * qdot g.1 x) ∂su2Haar

/-- Fréchet derivative of `su2AnalyticMollify f M` at `x : Fin 4 → ℝ`. -/
def su2AnalyticMollifyDeriv (f : SU2 → ℝ) (M : ℝ) (x : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  (1 / su2Z (fun k => M * e0Vec k)) •
    ∫ g : SU2, (f g * M * Real.exp (M * qdot g.1 x)) • qdotCLM g.1 ∂su2Haar

lemma abs_qdot_su2_le_four_norm (g : SU2) (x : Fin 4 → ℝ) :
    |qdot g.1 x| ≤ 4 * ‖x‖ := by
  have h1 := ContinuousLinearMap.le_opNorm (qdotCLM g.1) x
  rw [Real.norm_eq_abs, qdotCLM_apply] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (norm_qdotCLM_su2_le g) (norm_nonneg x))

/-- Exact `C¹` Fréchet differentiability of `su2AnalyticMollify f M` on all of `Fin 4 → ℝ`. -/
lemma hasFDerivAt_su2AnalyticMollify {f : SU2 → ℝ} (hf : Continuous f) (M : ℝ) (x₀ : Fin 4 → ℝ) :
    HasFDerivAt (su2AnalyticMollify f M) (su2AnalyticMollifyDeriv f M x₀) x₀ := by
  obtain ⟨Mf, hMf0, hMf⟩ : ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ g : SU2, |f g| ≤ Mf := by
    obtain ⟨gm, _, hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.abs.continuousOn
    exact ⟨|f gm|, abs_nonneg _, fun g => hm (Set.mem_univ g)⟩
  let Φ : (Fin 4 → ℝ) → SU2 → ℝ := fun x g => f g * Real.exp (M * qdot g.1 x)
  let Φ' : (Fin 4 → ℝ) → SU2 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
    fun x g => (f g * M * Real.exp (M * qdot g.1 x)) • qdotCLM g.1
  let B : ℝ := Mf * |M| * Real.exp (|M| * (4 * (‖x₀‖ + 1))) * 4
  have hcont_Φ : ∀ x : Fin 4 → ℝ, Continuous (Φ x) := fun x =>
    hf.mul (continuous_const.mul (continuous_qdot_su2 x)).rexp
  have hcont_Φ' : ∀ x : Fin 4 → ℝ, Continuous (Φ' x) := fun x =>
    ((hf.mul continuous_const).mul (continuous_const.mul (continuous_qdot_su2 x)).rexp).smul
      continuous_qdotCLM_su2
  have hderiv : HasFDerivAt (fun x => ∫ g : SU2, Φ x g ∂su2Haar)
      (∫ g : SU2, Φ' x₀ g ∂su2Haar) x₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ one_pos)
      (Eventually.of_forall fun x => (hcont_Φ x).aestronglyMeasurable)
      (su2_integrable_of_cont (hcont_Φ x₀))
      (hcont_Φ' x₀).aestronglyMeasurable
      (Eventually.of_forall fun g x hx => by
        rw [Metric.mem_ball, dist_eq_norm] at hx
        have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 := by
          have := norm_sub_norm_le x x₀; linarith
        have hdot_le : M * qdot g.1 x ≤ |M| * (4 * (‖x₀‖ + 1)) := by
          calc M * qdot g.1 x ≤ |M * qdot g.1 x| := le_abs_self _
            _ = |M| * |qdot g.1 x| := abs_mul _ _
            _ ≤ |M| * (4 * ‖x‖) := mul_le_mul_of_nonneg_left (abs_qdot_su2_le_four_norm g x) (abs_nonneg _)
            _ ≤ |M| * (4 * (‖x₀‖ + 1)) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        dsimp only [Φ']
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 : |f g| * |M| * Real.exp (M * qdot g.1 x) ≤
            Mf * |M| * Real.exp (|M| * (4 * (‖x₀‖ + 1))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hMf g) (abs_nonneg M))
            (Real.exp_monotone hdot_le) (Real.exp_pos _).le (mul_nonneg hMf0 (abs_nonneg M))
        exact mul_le_mul h1 (norm_qdotCLM_su2_le g) (norm_nonneg _) (by positivity))
      (integrable_const B)
      (Eventually.of_forall fun g x _ => by
        have h1 : HasFDerivAt (fun y => M * qdot g.1 y) (M • qdotCLM g.1) x :=
          (qdotCLM g.1).hasFDerivAt.const_mul M
        have h2 : HasFDerivAt (fun y => Real.exp (M * qdot g.1 y))
            (Real.exp (M * qdot g.1 x) • (M • qdotCLM g.1)) x := h1.exp
        have h3 := h2.const_mul (f g)
        convert h3 using 1
        ext h
        simp [Φ', mul_comm, mul_left_comm, mul_assoc])
  exact hderiv.const_mul (1 / su2Z (fun k => M * e0Vec k))

/-- Continuity of the Fréchet derivative `su2AnalyticMollifyDeriv f M` on `Fin 4 → ℝ`. -/
lemma continuous_su2AnalyticMollifyDeriv {f : SU2 → ℝ} (hf : Continuous f) (M : ℝ) :
    Continuous (su2AnalyticMollifyDeriv f M) := by
  unfold su2AnalyticMollifyDeriv
  refine Continuous.smul (f := fun _ : Fin 4 → ℝ => 1 / su2Z (fun k => M * e0Vec k))
    continuous_const ?_
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨Mf, hMf0, hMf⟩ : ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ g : SU2, |f g| ≤ Mf := by
    obtain ⟨gm, _, hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.abs.continuousOn
    exact ⟨|f gm|, abs_nonneg _, fun g => hm (Set.mem_univ g)⟩
  let Φ' : (Fin 4 → ℝ) → SU2 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
    fun x g => (f g * M * Real.exp (M * qdot g.1 x)) • qdotCLM g.1
  let B : ℝ := Mf * |M| * Real.exp (|M| * (4 * (‖x₀‖ + 1))) * 4
  refine continuousAt_of_dominated (bound := fun _ => B) ?_ ?_ (integrable_const B) ?_
  · exact Eventually.of_forall fun x =>
      (((hf.mul continuous_const).mul (continuous_const.mul (continuous_qdot_su2 x)).rexp).smul
        continuous_qdotCLM_su2).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
    filter_upwards with g
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have := norm_sub_norm_le x x₀; linarith
    have hdot_le : M * qdot g.1 x ≤ |M| * (4 * (‖x₀‖ + 1)) := by
      calc M * qdot g.1 x ≤ |M * qdot g.1 x| := le_abs_self _
        _ = |M| * |qdot g.1 x| := abs_mul _ _
        _ ≤ |M| * (4 * ‖x‖) := mul_le_mul_of_nonneg_left (abs_qdot_su2_le_four_norm g x) (abs_nonneg _)
        _ ≤ |M| * (4 * (‖x₀‖ + 1)) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |f g| * |M| * Real.exp (M * qdot g.1 x) ≤
        Mf * |M| * Real.exp (|M| * (4 * (‖x₀‖ + 1))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hMf g) (abs_nonneg M))
        (Real.exp_monotone hdot_le) (Real.exp_pos _).le (mul_nonneg hMf0 (abs_nonneg M))
    exact mul_le_mul h1 (norm_qdotCLM_su2_le g) (norm_nonneg _) (by positivity)
  · filter_upwards with g
    have hcont : Continuous (fun x => Φ' x g) :=
      ((continuous_const.mul (continuous_const.mul (qdotCLM g.1).continuous).rexp).smul continuous_const)
    exact hcont.continuousAt

/-- Exact algebraic identity `qdot (h * u).1 u.1 = h.1 0` on `SU2`. -/
lemma qdot_mul_right_self (h u : SU2) : qdot (h * u).1 u.1 = h.1 0 := by
  have hu := u.2
  change qdot (SU2.qmul h.1 u.1) u.1 = h.1 0
  unfold qdot
  simp only [SU2.qmul]
  calc (h.1 0 * u.1 0 - h.1 1 * u.1 1 - h.1 2 * u.1 2 - h.1 3 * u.1 3) * u.1 0 +
      (h.1 0 * u.1 1 + h.1 1 * u.1 0 + h.1 2 * u.1 3 - h.1 3 * u.1 2) * u.1 1 +
      (h.1 0 * u.1 2 - h.1 1 * u.1 3 + h.1 2 * u.1 0 + h.1 3 * u.1 1) * u.1 2 +
      (h.1 0 * u.1 3 + h.1 1 * u.1 2 - h.1 2 * u.1 1 + h.1 3 * u.1 0) * u.1 3
      = h.1 0 * (u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 + u.1 3 ^ 2) := by ring
    _ = h.1 0 := by rw [hu, mul_one]

/-- On `SU2`, `su2AnalyticMollify f M u.1` equals the Boltzmann convolution
`su2Expect (M • e₀) (fun h => f (h * u))`. -/
lemma su2AnalyticMollify_on_su2_eq_expect (f : SU2 → ℝ) (M : ℝ) (u : SU2) :
    su2AnalyticMollify f M u.1 = su2Expect (fun k => M * e0Vec k) (fun h => f (h * u)) := by
  unfold su2AnalyticMollify su2Expect
  rw [one_div_mul_eq_div]
  congr 1
  rw [← integral_su2Haar_mul_right u]
  apply integral_congr_ae
  filter_upwards with h
  rw [qdot_mul_right_self, qdot_e0_mul]

/-- `su2AnalyticMollify f M` preserves exact chordal 1-Lipschitz continuity on `SU2`. -/
lemma su2AnalyticMollify_lip {f : SU2 → ℝ} (M : ℝ)
    (hlip : ∀ u v : SU2, |f u - f v| ≤ su2ChordDist u v) :
    ∀ u v : SU2, |su2AnalyticMollify f M u.1 - su2AnalyticMollify f M v.1| ≤ su2ChordDist u v := by
  have hf : Continuous f := continuous_of_su2ChordDist_lip (L := 1) (by simpa using hlip)
  intro u v
  rw [su2AnalyticMollify_on_su2_eq_expect, su2AnalyticMollify_on_su2_eq_expect]
  have hcu : Continuous (fun h : SU2 => f (h * u)) := hf.comp (continuous_id.mul continuous_const)
  have hcv : Continuous (fun h : SU2 => f (h * v)) := hf.comp (continuous_id.mul continuous_const)
  refine abs_su2Expect_sub_le_of_uniform _ hcu hcv fun h => ?_
  exact (hlip (h * u) (h * v)).trans_eq (su2_chordal_metric_biinvariant h u v).1

/-- Exact chordal squared distance to the identity: `su2ChordDist h 1 ^ 2 = 2 * (1 - h.1 0)`. -/
lemma su2ChordDist_one_sq (h : SU2) : su2ChordDist h 1 ^ 2 = 2 * (1 - h.1 0) := by
  have hh := h.2
  have h1 : (1 : SU2).1 = ![1, 0, 0, 0] := by
    funext k; fin_cases k <;> rfl
  unfold su2ChordDist
  rw [Real.sq_sqrt (qnormSq_nonneg _)]
  unfold qnormSq qdot
  simp only [Pi.sub_apply, h1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

/-- Uniform approximation error of `su2AnalyticMollify f M` on `SU2` for `M > 0`:
`|F_M u.1 - f u| ≤ √(2 * (1 - su2Mean M)) ≤ √(8 / (4 + M))`. -/
lemma su2AnalyticMollify_uniform_err {f : SU2 → ℝ} {M : ℝ} (hM : 0 < M)
    (hlip : ∀ u v : SU2, |f u - f v| ≤ su2ChordDist u v) (u : SU2) :
    |su2AnalyticMollify f M u.1 - f u| ≤ Real.sqrt (2 * (1 - su2Mean M)) ∧
    Real.sqrt (2 * (1 - su2Mean M)) ≤ Real.sqrt (8 / (4 + M)) := by
  have hf : Continuous f := continuous_of_su2ChordDist_lip (L := 1) (by simpa using hlip)
  have hcu : Continuous (fun h : SU2 => f (h * u)) := hf.comp (continuous_id.mul continuous_const)
  have hd_cont : Continuous (fun h : SU2 => su2ChordDist h 1) := by
    unfold su2ChordDist qnormSq qdot
    refine Real.continuous_sqrt.comp ?_
    have hc : ∀ k : Fin 4, Continuous (fun h : SU2 => (h.1 - (1 : SU2).1) k) := fun k =>
      (continuous_su2_coord k).sub continuous_const
    exact ((((hc 0).mul (hc 0)).add ((hc 1).mul (hc 1))).add
      ((hc 2).mul (hc 2))).add ((hc 3).mul (hc 3))
  have herr1 : |su2AnalyticMollify f M u.1 - f u| ≤ Real.sqrt (2 * (1 - su2Mean M)) := by
    rw [su2AnalyticMollify_on_su2_eq_expect, ← su2Expect_const_all (fun k => M * e0Vec k) (f u),
      ← su2Expect_sub_cont _ (fun h => f (h * u)) (fun _ => f u) hcu continuous_const]
    have h1 : |su2Expect (fun k => M * e0Vec k) (fun h => f (h * u) - f u)| ≤
        su2Expect (fun k => M * e0Vec k) (fun h => su2ChordDist h 1) := by
      calc |su2Expect (fun k => M * e0Vec k) (fun h => f (h * u) - f u)|
          ≤ su2Expect (fun k => M * e0Vec k) (fun h => |f (h * u) - f u|) :=
            abs_su2Expect_le _ (hcu.sub continuous_const)
        _ ≤ su2Expect (fun k => M * e0Vec k) (fun h => su2ChordDist h 1) := by
            refine su2Expect_mono_cont _ (fun h => |f (h * u) - f u|) (fun h => su2ChordDist h 1)
              (hcu.sub continuous_const).abs hd_cont fun h => ?_
            have hbi : su2ChordDist (h * u) u = su2ChordDist h 1 := by
              simpa [one_mul] using (su2_chordal_metric_biinvariant u h 1).2.1
            exact (hlip (h * u) u).trans_eq hbi
    have hcs := su2Expect_cauchy_schwarz (fun k => M * e0Vec k) (g := fun _ => (1 : ℝ))
      hd_cont continuous_const
    simp only [mul_one, one_pow, su2Expect_const_all] at hcs
    have hsq : su2Expect (fun k => M * e0Vec k) (fun h => su2ChordDist h 1 ^ 2) =
        2 * (1 - su2Mean M) := by
      simp_rw [su2ChordDist_one_sq]
      rw [su2Expect_const_mul_all,
        su2Expect_sub_cont _ (fun _ => (1 : ℝ)) (fun h => h.1 0) continuous_const (continuous_su2_coord 0),
        su2Expect_const_all]
      rfl
    rw [hsq] at hcs
    have hnn : 0 ≤ su2Expect (fun k => M * e0Vec k) (fun h => su2ChordDist h 1) :=
      su2Expect_nonneg_all _ fun h => (su2_chordal_metric_biinvariant h h 1).2.2.2.2
    have hle_sqrt : su2Expect (fun k => M * e0Vec k) (fun h => su2ChordDist h 1) ≤
        Real.sqrt (2 * (1 - su2Mean M)) :=
      (Real.le_sqrt hnn (by nlinarith [sq_nonneg (su2Expect (fun k => M * e0Vec k) (fun h => su2ChordDist h 1))])).mpr hcs
    exact h1.trans hle_sqrt
  refine ⟨herr1, ?_⟩
  apply Real.sqrt_le_sqrt
  rw [su2Mean_eq_su2MeanCos M]
  have hlb := (su2MeanCos_enclosure hM).1
  have hsqrt_le : Real.sqrt (4 + M ^ 2) ≤ 2 + M := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hden_pos : 0 < 2 + Real.sqrt (4 + M ^ 2) := by linarith [Real.sqrt_nonneg (4 + M ^ 2)]
  have hM_div : M / (4 + M) ≤ M / (2 + Real.sqrt (4 + M ^ 2)) :=
    div_le_div_of_nonneg_left hM.le hden_pos (by linarith)
  have h1m : 1 - su2MeanCos M ≤ 4 / (4 + M) := by
    have hsub : 1 - M / (4 + M) = 4 / (4 + M) := by field_simp [show (4 + M : ℝ) ≠ 0 by linarith]; ring
    linarith
  calc 2 * (1 - su2MeanCos M) ≤ 2 * (4 / (4 + M)) := by linarith
    _ = 8 / (4 + M) := by ring

/-- **Unconditional All-Lip `1 / (2 √3)` Chordal `W₁` Bound on Literal `su2Haar`**:
Removes the `C¹` hypothesis from `su2_boltzmann_chordal_lipschitz_inv_two_sqrt_three`.
For EVERY `V, V' : Fin 4 → ℝ`, EVERY `L ≥ 0`, and EVERY `f : SU2 → ℝ` satisfying
`∀ u v, |f u - f v| ≤ L * su2ChordDist u v`:
`|su2Expect V' f - su2Expect V f| ≤ (L / (2 * √3)) * √(qnormSq (V' - V))`. -/
theorem su2_boltzmann_chordal_lipschitz_inv_two_sqrt_three_of_lip (V V' : Fin 4 → ℝ)
    {L : ℝ} (hL : 0 ≤ L) {f : SU2 → ℝ}
    (hlip : ∀ u v : SU2, |f u - f v| ≤ L * su2ChordDist u v) :
    |su2Expect V' f - su2Expect V f| ≤
      (L / (2 * Real.sqrt 3)) * Real.sqrt (qnormSq (V' - V)) := by
  have hunit : ∀ {g : SU2 → ℝ}, (∀ u v : SU2, |g u - g v| ≤ su2ChordDist u v) →
      |su2Expect V' g - su2Expect V g| ≤
        (1 / (2 * Real.sqrt 3)) * Real.sqrt (qnormSq (V' - V)) := by
    intro g hglip
    have hg_cont : Continuous g := continuous_of_su2ChordDist_lip (L := 1) (by simpa using hglip)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let M : ℝ := 32 / ε ^ 2
    have hM_pos : 0 < M := by positivity
    let FM := su2AnalyticMollify g M
    let DFM := su2AnalyticMollifyDeriv g M
    have hDFM_cont : Continuous DFM := continuous_su2AnalyticMollifyDeriv hg_cont M
    have hFM_deriv : ∀ x : Fin 4 → ℝ, HasFDerivAt FM (DFM x) x :=
      hasFDerivAt_su2AnalyticMollify hg_cont M
    have hFM_lip : ∀ u v : SU2, |FM u.1 - FM v.1| ≤ su2ChordDist u v :=
      su2AnalyticMollify_lip M hglip
    have hFM_cont : Continuous (fun u : SU2 => FM u.1) :=
      (continuous_iff_continuousAt.mpr fun x => (hFM_deriv x).continuousAt).comp continuous_subtypeVal
    have hmain := su2_boltzmann_chordal_lipschitz_inv_two_sqrt_three V V' hDFM_cont hFM_deriv hFM_lip
    have herr_pt : ∀ u : SU2, |FM u.1 - g u| ≤ ε / 2 := by
      intro u
      have ⟨h1, h2⟩ := su2AnalyticMollify_uniform_err hM_pos hglip u
      have h3 : Real.sqrt (8 / (4 + M)) ≤ ε / 2 := by
        rw [Real.sqrt_le_left (by positivity)]
        have hM_le : 8 / (4 + M) ≤ 8 / M := div_le_div_of_nonneg_left (by norm_num) hM_pos (by linarith)
        have h8M : 8 / M = (ε / 2) ^ 2 := by dsimp only [M]; field_simp [hε.ne']; ring
        linarith
      exact h1.trans (h2.trans h3)
    have he1 : |su2Expect V' (fun u => FM u.1) - su2Expect V' g| ≤ ε / 2 :=
      abs_su2Expect_sub_le_of_uniform V' hFM_cont hg_cont herr_pt
    have he2 : |su2Expect V (fun u => FM u.1) - su2Expect V g| ≤ ε / 2 :=
      abs_su2Expect_sub_le_of_uniform V hFM_cont hg_cont herr_pt
    have htri : |su2Expect V' g - su2Expect V g| ≤
        |su2Expect V' g - su2Expect V' (fun u => FM u.1)| +
        |su2Expect V' (fun u => FM u.1) - su2Expect V (fun u => FM u.1)| +
        |su2Expect V (fun u => FM u.1) - su2Expect V g| := by
      calc |su2Expect V' g - su2Expect V g|
          = |(su2Expect V' g - su2Expect V' (fun u => FM u.1)) +
              ((su2Expect V' (fun u => FM u.1) - su2Expect V (fun u => FM u.1)) +
              (su2Expect V (fun u => FM u.1) - su2Expect V g))| := by ring_nf
        _ ≤ |su2Expect V' g - su2Expect V' (fun u => FM u.1)| +
              |(su2Expect V' (fun u => FM u.1) - su2Expect V (fun u => FM u.1)) +
              (su2Expect V (fun u => FM u.1) - su2Expect V g)| := abs_add_le _ _
        _ ≤ _ := by
            have h2 := abs_add_le
              (su2Expect V' (fun u => FM u.1) - su2Expect V (fun u => FM u.1))
              (su2Expect V (fun u => FM u.1) - su2Expect V g)
            linarith
    rw [abs_sub_comm (su2Expect V' g) (su2Expect V' (fun u => FM u.1))] at htri
    linarith
  rcases hL.eq_or_lt with rfl | hLpos
  · have hconst : ∀ u : SU2, f u = f 1 := fun u => by
      have h0 := hlip u 1
      simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at h0
      exact h0
    have hfeq : f = fun _ => f 1 := funext hconst
    rw [hfeq, su2Expect_const_all, su2Expect_const_all, sub_self, abs_zero]
    simp
  · let g : SU2 → ℝ := fun u => (1 / L) * f u
    have hglip : ∀ u v : SU2, |g u - g v| ≤ su2ChordDist u v := by
      intro u v
      dsimp only [g]
      rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hLpos), one_div,
        inv_mul_le_iff₀ hLpos]
      exact hlip u v
    have hg := hunit hglip
    have he1 : su2Expect V' g = (1 / L) * su2Expect V' f := su2Expect_const_mul_all V' (1 / L) f
    have he2 : su2Expect V g = (1 / L) * su2Expect V f := su2Expect_const_mul_all V (1 / L) f
    rw [he1, he2, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hLpos), one_div,
      inv_mul_le_iff₀ hLpos] at hg
    calc |su2Expect V' f - su2Expect V f|
        ≤ L * ((1 / (2 * Real.sqrt 3)) * Real.sqrt (qnormSq (V' - V))) := hg
      _ = (L / (2 * Real.sqrt 3)) * Real.sqrt (qnormSq (V' - V)) := by ring

end AnalyticMollifyW1

/-! ## Section 4: Sharp All-Angle `1 / 4` Chordal `W₁` Bound Directly on Literal `su2Haar` -/

/-! ### Subsection 4.1: McShane 1-Lipschitz Extension & 4-Fold Sequential Box-Average `C¹` Mollifier -/

section McShaneBoxMollifier

/-- Euclidean norm `‖x‖₂ = √(qnormSq x)` on `Fin 4 → ℝ`. -/
def qnorm (x : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (qnormSq x)

lemma qnorm_nonneg (x : Fin 4 → ℝ) : 0 ≤ qnorm x :=
  Real.sqrt_nonneg _

lemma qnorm_sq (x : Fin 4 → ℝ) : qnorm x ^ 2 = qnormSq x :=
  Real.sq_sqrt (qnormSq_nonneg x)

lemma qnorm_zero : qnorm 0 = 0 := by
  unfold qnorm qnormSq qdot; simp

lemma qnorm_neg (x : Fin 4 → ℝ) : qnorm (-x) = qnorm x := by
  unfold qnorm qnormSq qdot; simp only [Pi.neg_apply]; congr 1; ring

lemma qnorm_sub_comm (x y : Fin 4 → ℝ) : qnorm (x - y) = qnorm (y - x) := by
  rw [← neg_sub x y, qnorm_neg]

lemma qnorm_smul (c : ℝ) (x : Fin 4 → ℝ) : qnorm (c • x) = |c| * qnorm x := by
  unfold qnorm
  have hsq : qnormSq (c • x) = c ^ 2 * qnormSq x := by
    unfold qnormSq qdot; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma qnorm_add_le (x y : Fin 4 → ℝ) : qnorm (x + y) ≤ qnorm x + qnorm y := by
  have hcs : qdot x y ≤ qnorm x * qnorm y := by
    have hsq : qdot x y ^ 2 ≤ (qnorm x * qnorm y) ^ 2 := by
      rw [mul_pow, qnorm_sq, qnorm_sq]
      exact qdot_sq_le x y
    have habs := sq_le_sq.mp hsq
    rw [abs_of_nonneg (mul_nonneg (qnorm_nonneg x) (qnorm_nonneg y))] at habs
    exact (le_abs_self _).trans habs
  have hsq : qnormSq (x + y) ≤ (qnorm x + qnorm y) ^ 2 := by
    have hexp : qnormSq (x + y) = qnormSq x + 2 * qdot x y + qnormSq y := by
      unfold qnormSq qdot; simp only [Pi.add_apply]; ring
    have hrhs : (qnorm x + qnorm y) ^ 2 = qnormSq x + 2 * (qnorm x * qnorm y) + qnormSq y := by
      rw [add_sq, qnorm_sq, qnorm_sq]; ring
    linarith
  unfold qnorm
  exact (Real.sqrt_le_left (add_nonneg (qnorm_nonneg x) (qnorm_nonneg y))).mpr hsq

lemma qnorm_sub_le (x y z : Fin 4 → ℝ) : qnorm (x - z) ≤ qnorm (x - y) + qnorm (y - z) := by
  have h : x - z = (x - y) + (y - z) := by abel
  rw [h]
  exact qnorm_add_le (x - y) (y - z)

lemma qnorm_le_two_norm (x : Fin 4 → ℝ) : qnorm x ≤ 2 * ‖x‖ := by
  have hk : ∀ k : Fin 4, x k ^ 2 ≤ ‖x‖ ^ 2 := fun k => by
    have h1 : |x k| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x k
    nlinarith [sq_abs (x k), abs_nonneg (x k), norm_nonneg x]
  unfold qnorm
  rw [Real.sqrt_le_left (by positivity)]
  have hsq : qnormSq x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    unfold qnormSq qdot; ring
  linarith [hk 0, hk 1, hk 2, hk 3]

lemma continuous_qnorm : Continuous qnorm := by
  unfold qnorm qnormSq qdot
  refine Real.continuous_sqrt.comp ?_
  have hc : ∀ k : Fin 4, Continuous (fun x : Fin 4 → ℝ => x k) := fun k => continuous_apply k
  exact ((((hc 0).mul (hc 0)).add ((hc 1).mul (hc 1))).add
    ((hc 2).mul (hc 2))).add ((hc 3).mul (hc 3))

lemma qnorm_update_sub_self (x : Fin 4 → ℝ) (k : Fin 4) (t : ℝ) :
    qnorm (Function.update x k (x k + t) - x) = |t| := by
  have hsq : qnormSq (Function.update x k (x k + t) - x) = t ^ 2 := by
    unfold qnormSq qdot
    fin_cases k <;> simp [Function.update] <;> ring
  unfold qnorm
  rw [hsq, Real.sqrt_sq_eq_abs]

lemma update_sub_update_eq (x y : Fin 4 → ℝ) (k : Fin 4) (t : ℝ) :
    Function.update x k (x k + t) - Function.update y k (y k + t) = x - y := by
  funext j
  by_cases hj : j = k
  · subst hj; simp
  · simp [hj]

lemma continuous_of_qnorm_lip {g : (Fin 4 → ℝ) → ℝ}
    (hlip : ∀ x y : Fin 4 → ℝ, |g x - g y| ≤ qnorm (x - y)) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds x₀ (show 0 < ε / 2 by positivity)] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  rw [Real.dist_eq]
  have h1 := hlip x x₀
  have h2 := qnorm_le_two_norm (x - x₀)
  linarith

/-- McShane 1-Lipschitz extension of a chordal 1-Lipschitz function `f : SU2 → ℝ` to all of `ℝ⁴`. -/
def mcShaneExt (f : SU2 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ⨅ u : SU2, (f u + qnorm (x - u.1))

lemma mcShaneExt_bddBelow {f : SU2 → ℝ}
    (hlip : ∀ u v : SU2, |f u - f v| ≤ su2ChordDist u v) (x : Fin 4 → ℝ) :
    BddBelow (Set.range fun u : SU2 => f u + qnorm (x - u.1)) := by
  refine ⟨f 1 - qnorm ((1 : SU2).1 - x), ?_⟩
  rintro _ ⟨u, rfl⟩
  have h1 : f 1 - f u ≤ su2ChordDist 1 u := (le_abs_self _).trans (hlip 1 u)
  have h2 : su2ChordDist 1 u = qnorm ((1 : SU2).1 - u.1) := rfl
  have h3 := qnorm_sub_le (1 : SU2).1 x u.1
  linarith

lemma mcShaneExt_on_su2 {f : SU2 → ℝ}
    (hlip : ∀ u v : SU2, |f u - f v| ≤ su2ChordDist u v) (u : SU2) :
    mcShaneExt f u.1 = f u := by
  unfold mcShaneExt
  apply le_antisymm
  · have hle := ciInf_le (mcShaneExt_bddBelow hlip u.1) u
    simpa [sub_self, qnorm_zero] using hle
  · refine le_ciInf fun v => ?_
    have h1 : f u - f v ≤ su2ChordDist u v := (le_abs_self _).trans (hlip u v)
    have h2 : su2ChordDist u v = qnorm (u.1 - v.1) := rfl
    linarith

lemma mcShaneExt_lip {f : SU2 → ℝ}
    (hlip : ∀ u v : SU2, |f u - f v| ≤ su2ChordDist u v) (x y : Fin 4 → ℝ) :
    |mcShaneExt f x - mcShaneExt f y| ≤ qnorm (x - y) := by
  have hside : ∀ a b : Fin 4 → ℝ, mcShaneExt f a - mcShaneExt f b ≤ qnorm (a - b) := by
    intro a b
    have hle : mcShaneExt f a - qnorm (a - b) ≤ mcShaneExt f b := by
      refine le_ciInf fun u => ?_
      have hu : mcShaneExt f a ≤ f u + qnorm (a - u.1) := ciInf_le (mcShaneExt_bddBelow hlip a) u
      have htri := qnorm_sub_le a b u.1
      linarith
    linarith
  exact abs_le.mpr ⟨by linarith [hside y x, qnorm_sub_comm y x], hside x y⟩

/-- Single-coordinate 1D box-average mollifier on `Fin 4 → ℝ`. -/
def boxSmooth1 (k : Fin 4) (ε : ℝ) (g : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (1 / (2 * ε)) * ∫ t in (-ε)..ε, g (Function.update x k (x k + t))

lemma continuous_update_add (k : Fin 4) :
    Continuous (fun p : (Fin 4 → ℝ) × ℝ => Function.update p.1 k (p.1 k + p.2)) := by
  refine continuous_pi fun j => ?_
  by_cases hj : j = k
  · subst hj
    simp only [Function.update_self]
    exact ((continuous_apply j).comp continuous_fst).add continuous_snd
  · simp only [Function.update_of_ne hj]
    exact (continuous_apply j).comp continuous_fst

lemma boxSmooth1_continuous {k : Fin 4} {ε : ℝ} {g : (Fin 4 → ℝ) → ℝ} (hg : Continuous g) :
    Continuous (boxSmooth1 k ε g) := by
  unfold boxSmooth1
  refine continuous_const.mul ?_
  have hjoint : Continuous (Function.uncurry fun (x : Fin 4 → ℝ) (t : ℝ) =>
      g (Function.update x k (x k + t))) := hg.comp (continuous_update_add k)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint (-ε) ε

lemma boxSmooth1_lip {k : Fin 4} {ε : ℝ} (hε : 0 < ε) {g : (Fin 4 → ℝ) → ℝ}
    (hlip : ∀ x y : Fin 4 → ℝ, |g x - g y| ≤ qnorm (x - y)) :
    ∀ x y : Fin 4 → ℝ, |boxSmooth1 k ε g x - boxSmooth1 k ε g y| ≤ qnorm (x - y) := by
  have hg : Continuous g := continuous_of_qnorm_lip hlip
  intro x y
  unfold boxSmooth1
  have h1 : IntervalIntegrable (fun t => g (Function.update x k (x k + t))) volume (-ε) ε :=
    (hg.comp ((continuous_update_add k).comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t => g (Function.update y k (y k + t))) volume (-ε) ε :=
    (hg.comp ((continuous_update_add k).comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
  rw [← mul_sub, ← intervalIntegral.integral_sub h1 h2, abs_mul,
    abs_of_pos (one_div_pos.mpr (by positivity : (0 : ℝ) < 2 * ε))]
  have hle_int : |∫ t in (-ε)..ε, (g (Function.update x k (x k + t)) -
      g (Function.update y k (y k + t)))| ≤ qnorm (x - y) * (2 * ε) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -ε) (b := ε)
      (C := qnorm (x - y)) (f := fun t => g (Function.update x k (x k + t)) -
        g (Function.update y k (y k + t))) fun t _ => by
      rw [Real.norm_eq_abs]
      exact (hlip _ _).trans_eq (by rw [update_sub_update_eq])
    rw [Real.norm_eq_abs, show |ε - -ε| = 2 * ε by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring] at hnorm
    exact hnorm
  calc (1 / (2 * ε)) * |∫ t in (-ε)..ε, (g (Function.update x k (x k + t)) -
        g (Function.update y k (y k + t)))|
      ≤ (1 / (2 * ε)) * (qnorm (x - y) * (2 * ε)) :=
        mul_le_mul_of_nonneg_left hle_int (by positivity)
    _ = qnorm (x - y) := by field_simp [show (2 * ε : ℝ) ≠ 0 by positivity]

lemma boxSmooth1_approx {k : Fin 4} {ε : ℝ} (hε : 0 < ε) {g : (Fin 4 → ℝ) → ℝ}
    (hlip : ∀ x y : Fin 4 → ℝ, |g x - g y| ≤ qnorm (x - y)) (x : Fin 4 → ℝ) :
    |boxSmooth1 k ε g x - g x| ≤ ε := by
  have hg : Continuous g := continuous_of_qnorm_lip hlip
  unfold boxSmooth1
  have hconst : g x = (1 / (2 * ε)) * ∫ _t in (-ε)..ε, g x := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [show (2 * ε : ℝ) ≠ 0 by positivity]
    ring
  conv_lhs => rw [hconst]
  have h1 : IntervalIntegrable (fun t => g (Function.update x k (x k + t))) volume (-ε) ε :=
    (hg.comp ((continuous_update_add k).comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
  rw [← mul_sub, ← intervalIntegral.integral_sub h1 intervalIntegrable_const, abs_mul,
    abs_of_pos (one_div_pos.mpr (by positivity : (0 : ℝ) < 2 * ε))]
  have hle_int : |∫ t in (-ε)..ε, (g (Function.update x k (x k + t)) - g x)| ≤ ε * (2 * ε) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -ε) (b := ε)
      (C := ε) (f := fun t => g (Function.update x k (x k + t)) - g x) fun t ht => by
      rw [uIoc_of_le (by linarith : -ε ≤ ε)] at ht
      rw [Real.norm_eq_abs]
      calc |g (Function.update x k (x k + t)) - g x|
          ≤ qnorm (Function.update x k (x k + t) - x) := hlip _ _
        _ = |t| := qnorm_update_sub_self x k t
        _ ≤ ε := abs_le.mpr ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs, show |ε - -ε| = 2 * ε by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring] at hnorm
    exact hnorm
  calc (1 / (2 * ε)) * |∫ t in (-ε)..ε, (g (Function.update x k (x k + t)) - g x)|
      ≤ (1 / (2 * ε)) * (ε * (2 * ε)) := mul_le_mul_of_nonneg_left hle_int (by positivity)
    _ = ε := by field_simp [show (2 * ε : ℝ) ≠ 0 by positivity]

lemma boxSmooth1_hasDerivAt_self {k : Fin 4} {ε : ℝ} (hε : 0 < ε) {g : (Fin 4 → ℝ) → ℝ}
    (hg : Continuous g) (x : Fin 4 → ℝ) :
    HasDerivAt (fun s => boxSmooth1 k ε g (Function.update x k s))
      ((g (Function.update x k (x k + ε)) - g (Function.update x k (x k - ε))) / (2 * ε)) (x k) := by
  let h : ℝ → ℝ := fun u => g (Function.update x k u)
  have hh_cont : Continuous h := by
    refine hg.comp (continuous_pi fun j => ?_)
    by_cases hj : j = k
    · subst hj; simp only [Function.update_self]; exact continuous_id
    · simp only [Function.update_of_ne hj]; exact continuous_const
  have heq : (fun s => boxSmooth1 k ε g (Function.update x k s)) =
      fun s => (1 / (2 * ε)) * ((∫ u in (0 : ℝ)..(s + ε), h u) - (∫ u in (0 : ℝ)..(s - ε), h u)) := by
    funext s
    unfold boxSmooth1
    congr 1
    have hupd : (fun t => g (Function.update (Function.update x k s) k (Function.update x k s k + t))) =
        fun t => h (s + t) := by
      funext t; simp [h]
    rw [hupd]
    have hcomp := intervalIntegral.integral_comp_add_left h s (a := -ε) (b := ε)
    rw [show s + -ε = s - ε by ring] at hcomp
    rw [hcomp]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := (0 : ℝ))
      (b := s - ε) (c := s + ε) (hh_cont.intervalIntegrable _ _) (hh_cont.intervalIntegrable _ _)
    linarith
  rw [heq]
  have hd_plus : HasDerivAt (fun s => ∫ u in (0 : ℝ)..(s + ε), h u) (h (x k + ε)) (x k) := by
    have h1 : HasDerivAt (fun y => ∫ u in (0 : ℝ)..y, h u) (h (x k + ε)) (x k + ε) :=
      intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable _ _)
        (hh_cont.stronglyMeasurableAtFilter volume (𝓝 _)) hh_cont.continuousAt
    have h2 : HasDerivAt (fun s => s + ε) 1 (x k) := (hasDerivAt_id (x k)).add_const ε
    simpa [Function.comp_def] using h1.comp (x k) h2
  have hd_minus : HasDerivAt (fun s => ∫ u in (0 : ℝ)..(s - ε), h u) (h (x k - ε)) (x k) := by
    have h1 : HasDerivAt (fun y => ∫ u in (0 : ℝ)..y, h u) (h (x k - ε)) (x k - ε) :=
      intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable _ _)
        (hh_cont.stronglyMeasurableAtFilter volume (𝓝 _)) hh_cont.continuousAt
    have h2 : HasDerivAt (fun s => s - ε) 1 (x k) := (hasDerivAt_id (x k)).sub_const ε
    simpa [Function.comp_def] using h1.comp (x k) h2
  have hsub := (hd_plus.sub hd_minus).const_mul (1 / (2 * ε))
  convert hsub using 1
  dsimp only [h]; field_simp [show (2 * ε : ℝ) ≠ 0 by positivity]

lemma boxSmooth1_hasDerivAt_other {j k : Fin 4} (hjk : j ≠ k) {ε : ℝ} (hε : 0 < ε)
    {g dg : (Fin 4 → ℝ) → ℝ} (hg : Continuous g) (hdg : Continuous dg)
    (hderiv : ∀ y : Fin 4 → ℝ, HasDerivAt (fun s => g (Function.update y j s)) (dg y) (y j))
    (x : Fin 4 → ℝ) :
    HasDerivAt (fun s => boxSmooth1 k ε g (Function.update x j s)) (boxSmooth1 k ε dg x) (x j) := by
  have hcomm : ∀ (s t : ℝ),
      Function.update (Function.update x j s) k (Function.update x j s k + t) =
      Function.update (Function.update x k (x k + t)) j s := by
    intro s t
    funext i
    by_cases hik : i = k
    · subst hik; simp [hjk.symm]
    · by_cases hij : i = j
      · subst hij; simp [hik]
      · simp [hik, hij]
  let P : ℝ → ℝ → (Fin 4 → ℝ) := fun s t => Function.update (Function.update x k (x k + t)) j s
  have hP_cont : Continuous (Function.uncurry P) := by
    refine continuous_pi fun i => ?_
    by_cases hij : i = j
    · subst hij; simp [P, Function.uncurry]; exact continuous_fst
    · by_cases hik : i = k
      · subst hik; simp [P, Function.uncurry, hjk.symm]
        exact continuous_const.add continuous_snd
      · simp [P, Function.uncurry, hij, hik]; exact continuous_const
  let K : Set (ℝ × ℝ) := Icc (x j - 1) (x j + 1) ×ˢ Icc (-ε) ε
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_nonempty : K.Nonempty := (nonempty_Icc.mpr (by linarith)).prod (nonempty_Icc.mpr (by linarith))
  obtain ⟨⟨sm, tm⟩, _, hmax⟩ := hK_comp.exists_isMaxOn hK_nonempty (hdg.comp hP_cont).abs.continuousOn
  let B : ℝ := |dg (P sm tm)|
  let sSet : Set ℝ := Ioo (x j - 1) (x j + 1)
  have hsSet : sSet ∈ 𝓝 (x j) := Ioo_mem_nhds (by linarith) (by linarith)
  have hint_deriv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := -ε) (b := ε) (x₀ := x j) (s := sSet) (μ := volume)
    (F := fun s t => g (P s t))
    (F' := fun s t => dg (P s t))
    (bound := fun _ => B)
    hsSet
    (Eventually.of_forall fun s =>
      (hg.comp (hP_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    ((hg.comp (hP_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
    ((hdg.comp (hP_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (Eventually.of_forall fun t ht s hs => by
      rw [uIoc_of_le (by linarith : -ε ≤ ε)] at ht
      rw [Real.norm_eq_abs]
      exact hmax (show (s, t) ∈ K from ⟨⟨hs.1.le, hs.2.le⟩, ⟨ht.1.le, ht.2⟩⟩))
    intervalIntegrable_const
    (Eventually.of_forall fun t _ s _ => by
      have hy := hderiv (P s t)
      have hPj : P s t j = s := by simp [P]
      have hupd : (fun u => g (Function.update (P s t) j u)) = fun u => g (P u t) := by
        funext u; simp [P]
      rw [hPj, hupd] at hy
      exact hy)
  have hmul := hint_deriv.2.const_mul (1 / (2 * ε))
  have heq1 : (fun s => (1 / (2 * ε)) * ∫ t in (-ε)..ε, g (P s t)) =
      fun s => boxSmooth1 k ε g (Function.update x j s) := by
    funext s; unfold boxSmooth1; congr 1
    apply intervalIntegral.integral_congr; intro t _; dsimp only; rw [hcomm s t]
  have heq2 : (1 / (2 * ε)) * ∫ t in (-ε)..ε, dg (P (x j) t) = boxSmooth1 k ε dg x := by
    unfold boxSmooth1; congr 1
    apply intervalIntegral.integral_congr; intro t _
    have hP0 : P (x j) t = Function.update x k (x k + t) := by
      funext i
      by_cases hij : i = j
      · subst hij; simp [P, hjk]
      · simp [P, hij]
    dsimp only; rw [hP0]
  rw [heq1, heq2] at hmul
  exact hmul

/-- 4-fold sequential box-average mollifier on `Fin 4 → ℝ`. -/
def boxSmooth4 (ε : ℝ) (g : (Fin 4 → ℝ) → ℝ) : (Fin 4 → ℝ) → ℝ :=
  boxSmooth1 3 ε (boxSmooth1 2 ε (boxSmooth1 1 ε (boxSmooth1 0 ε g)))

/-- `C¹` Fréchet differentiability from continuous coordinate partial derivatives on `Fin 4 → ℝ`. -/
lemma hasFDerivAt_of_continuous_partials {F : (Fin 4 → ℝ) → ℝ} {d : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hd_cont : ∀ k : Fin 4, Continuous (d k))
    (hpart : ∀ (k : Fin 4) (y : Fin 4 → ℝ),
      HasDerivAt (fun s => F (Function.update y k s)) (d k y) (y k))
    (x : Fin 4 → ℝ) :
    HasFDerivAt F (qdotCLM (fun k => d k x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro η hη
  have hballs : ∀ k : Fin 4, ∃ δ : ℝ, 0 < δ ∧
      ∀ y : Fin 4 → ℝ, ‖y - x‖ < δ → |d k y - d k x| ≤ η / 4 := fun k => by
    have h := Metric.continuousAt_iff.mp ((hd_cont k).continuousAt (x := x)) (η / 4) (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := h
    refine ⟨δ, hδ_pos, fun y hy => ?_⟩
    have hy' : dist y x < δ := by rwa [dist_eq_norm]
    have hd := hδ hy'
    rw [Real.dist_eq] at hd
    exact hd.le
  obtain ⟨δ₀, hδ₀, hB₀⟩ := hballs 0
  obtain ⟨δ₁, hδ₁, hB₁⟩ := hballs 1
  obtain ⟨δ₂, hδ₂, hB₂⟩ := hballs 2
  obtain ⟨δ₃, hδ₃, hB₃⟩ := hballs 3
  let δ := min (min δ₀ δ₁) (min δ₂ δ₃)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₀ hδ₁) (lt_min hδ₂ hδ₃)
  filter_upwards [Metric.ball_mem_nhds (0 : Fin 4 → ℝ) hδ_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hstep : ∀ (p : Fin 4 → ℝ) (k : Fin 4),
      p k = x k →
      (∀ j : Fin 4, |p j - x j| ≤ ‖h‖) →
      |F (Function.update p k (x k + h k)) - F p - d k x * h k| ≤ (η / 4) * ‖h‖ := by
    intro p k hpk hpb
    have hhk : |h k| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h k
    by_cases hz : h k = 0
    · have hupd : Function.update p k (x k + h k) = p := by
        rw [hz, add_zero, ← hpk, Function.update_eq_self]
      rw [hupd, hz, sub_self, mul_zero, sub_zero, abs_zero]
      exact mul_nonneg (by positivity) (norm_nonneg h)
    · let φ : ℝ → ℝ := fun s => F (Function.update p k s)
      have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (d k (Function.update p k s)) s := fun s => by
        have hy := hpart k (Function.update p k s)
        have h1 : (Function.update p k s) k = s := Function.update_self k s p
        have h2 : (fun u => F (Function.update (Function.update p k s) k u)) = φ := by
          funext u; simp [φ]
        rw [h1, h2] at hy
        exact hy
      have hφ_cont : Continuous φ :=
        continuous_iff_continuousAt.mpr fun s => (hφ_deriv s).continuousAt
      have hmv : ∃ c : ℝ, |c - x k| ≤ |h k| ∧
          φ (x k + h k) - φ (x k) = d k (Function.update p k c) * h k := by
        rcases lt_or_gt_of_ne hz with hneg | hpos
        · have hlt : x k + h k < x k := by linarith
          obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ
            (fun s => d k (Function.update p k s)) hlt hφ_cont.continuousOn
            (fun s _ => hφ_deriv s)
          refine ⟨c, abs_le.mpr ⟨by linarith [hc_mem.1, abs_of_neg hneg],
            by linarith [hc_mem.2, abs_of_neg hneg]⟩, ?_⟩
          have hden : x k - (x k + h k) = -h k := by ring
          rw [hden] at hc_eq
          have hmul := (eq_div_iff (neg_ne_zero.mpr hz)).mp hc_eq
          linarith
        · have hlt : x k < x k + h k := by linarith
          obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ
            (fun s => d k (Function.update p k s)) hlt hφ_cont.continuousOn
            (fun s _ => hφ_deriv s)
          refine ⟨c, abs_le.mpr ⟨by linarith [hc_mem.1, abs_of_pos hpos],
            by linarith [hc_mem.2, abs_of_pos hpos]⟩, ?_⟩
          have hden : x k + h k - x k = h k := by ring
          rw [hden] at hc_eq
          exact ((eq_div_iff hz).mp hc_eq).symm
      obtain ⟨c, hc_le, hc_eq⟩ := hmv
      have hφ0 : φ (x k) = F p := by simp [φ, ← hpk]
      rw [show F (Function.update p k (x k + h k)) - F p = φ (x k + h k) - φ (x k) by rw [hφ0],
        hc_eq, ← sub_mul, abs_mul]
      have hnorm_c : ‖Function.update p k c - x‖ ≤ ‖h‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg h)]
        intro j
        rw [Pi.sub_apply, Real.norm_eq_abs]
        by_cases hj : j = k
        · subst hj; simp only [Function.update_self]; exact hc_le.trans hhk
        · simp only [Function.update_of_ne hj]; exact hpb j
      have hd_le : |d k (Function.update p k c) - d k x| ≤ η / 4 := by
        fin_cases k
        · exact hB₀ _ (lt_of_le_of_lt hnorm_c (lt_of_lt_of_le hh (le_trans (min_le_left _ _) (min_le_left _ _))))
        · exact hB₁ _ (lt_of_le_of_lt hnorm_c (lt_of_lt_of_le hh (le_trans (min_le_left _ _) (min_le_right _ _))))
        · exact hB₂ _ (lt_of_le_of_lt hnorm_c (lt_of_lt_of_le hh (le_trans (min_le_right _ _) (min_le_left _ _))))
        · exact hB₃ _ (lt_of_le_of_lt hnorm_c (lt_of_lt_of_le hh (le_trans (min_le_right _ _) (min_le_right _ _))))
      exact mul_le_mul hd_le hhk (abs_nonneg _) (by positivity)
  let p0 : Fin 4 → ℝ := x
  let p1 : Fin 4 → ℝ := Function.update p0 0 (x 0 + h 0)
  let p2 : Fin 4 → ℝ := Function.update p1 1 (x 1 + h 1)
  let p3 : Fin 4 → ℝ := Function.update p2 2 (x 2 + h 2)
  let p4 : Fin 4 → ℝ := Function.update p3 3 (x 3 + h 3)
  have hp4 : p4 = x + h := by
    funext j; fin_cases j <;> simp [p4, p3, p2, p1, p0]
  have hhk : ∀ j : Fin 4, |h j| ≤ ‖h‖ := fun j => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm h j
  have hs0 := hstep p0 0 rfl (fun j => by simp [p0, norm_nonneg])
  have hs1 := hstep p1 1 (by simp [p1, p0]) (fun j => by
    fin_cases j <;> simp [p1, p0, norm_nonneg, hhk 0])
  have hs2 := hstep p2 2 (by simp [p2, p1, p0]) (fun j => by
    fin_cases j <;> simp [p2, p1, p0, norm_nonneg, hhk 0, hhk 1])
  have hs3 := hstep p3 3 (by simp [p3, p2, p1, p0]) (fun j => by
    fin_cases j <;> simp [p3, p2, p1, p0, norm_nonneg, hhk 0, hhk 1, hhk 2])
  rw [Real.norm_eq_abs, qdotCLM_apply]
  have hteles : F (x + h) - F x - qdot (fun k => d k x) h =
      (F p1 - F p0 - d 0 x * h 0) + (F p2 - F p1 - d 1 x * h 1) +
      (F p3 - F p2 - d 2 x * h 2) + (F p4 - F p3 - d 3 x * h 3) := by
    rw [hp4]; unfold qdot; dsimp only [p0]; ring
  rw [hteles]
  have htri1 := abs_add_le ((F p1 - F p0 - d 0 x * h 0) + (F p2 - F p1 - d 1 x * h 1) +
      (F p3 - F p2 - d 2 x * h 2)) (F p4 - F p3 - d 3 x * h 3)
  have htri2 := abs_add_le ((F p1 - F p0 - d 0 x * h 0) + (F p2 - F p1 - d 1 x * h 1))
      (F p3 - F p2 - d 2 x * h 2)
  have htri3 := abs_add_le (F p1 - F p0 - d 0 x * h 0) (F p2 - F p1 - d 1 x * h 1)
  linarith

/-- Any `C¹` 1-Lipschitz function on `(Fin 4 → ℝ, qnorm)` has `‖∇F(x)‖₂² ≤ 1` everywhere. -/
lemma grad_norm_sq_le_one_of_lip {F : (Fin 4 → ℝ) → ℝ} {d : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hF_lip : ∀ x y : Fin 4 → ℝ, |F x - F y| ≤ qnorm (x - y))
    (hF_deriv : ∀ x : Fin 4 → ℝ, HasFDerivAt F (qdotCLM (fun k => d k x)) x)
    (x : Fin 4 → ℝ) :
    d 0 x ^ 2 + d 1 x ^ 2 + d 2 x ^ 2 + d 3 x ^ 2 ≤ 1 := by
  let g : Fin 4 → ℝ := fun k => d k x
  have hγ : HasDerivAt (fun t : ℝ => x + t • g) g 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const g |>.const_add x
  have hcomp : HasDerivAt (fun t : ℝ => F (x + t • g)) (qnormSq g) 0 := by
    have hFx : HasFDerivAt F (qdotCLM (fun k => d k x)) (x + (0 : ℝ) • g) := by
      simpa using hF_deriv x
    have h1 := hFx.comp_hasDerivAt (0 : ℝ) hγ
    simpa [Function.comp_def, qdotCLM_apply, qnormSq, g] using h1
  have htend := hcomp.tendsto_slope_zero_right
  have hle : qnormSq g ≤ qnorm g := by
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [smul_eq_mul, zero_add, zero_smul, add_zero]
    calc t⁻¹ * (F (x + t • g) - F x)
        ≤ t⁻¹ * |F (x + t • g) - F x| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr ht.le)
      _ ≤ t⁻¹ * qnorm ((x + t • g) - x) :=
          mul_le_mul_of_nonneg_left (hF_lip _ _) (inv_nonneg.mpr ht.le)
      _ = t⁻¹ * qnorm (t • g) := by rw [add_sub_cancel_left]
      _ = t⁻¹ * (|t| * qnorm g) := by rw [qnorm_smul]
      _ = qnorm g := by rw [abs_of_pos ht]; field_simp [ht.ne']
  have hsq : qnormSq g ≤ 1 := by
    have hnn : 0 ≤ qnormSq g := qnormSq_nonneg g
    by_contra hgt
    push Not at hgt
    have h1 : qnorm g ^ 2 = qnormSq g := qnorm_sq g
    nlinarith [qnorm_nonneg g]
  unfold qnormSq qdot g at hsq
  linarith

/-- Full existence theorem for the `C¹` 1-Lipschitz `ℝ⁴` mollifier of any chordal 1-Lipschitz
`f : SU2 → ℝ` at any accuracy `ε > 0`. -/
theorem exists_c1_lip_approx_on_r4 {f : SU2 → ℝ}
    (hlip : ∀ u v : SU2, |f u - f v| ≤ su2ChordDist u v) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : (Fin 4 → ℝ) → ℝ) (d : Fin 4 → (Fin 4 → ℝ) → ℝ),
      (∀ x y : Fin 4 → ℝ, |F x - F y| ≤ qnorm (x - y)) ∧
      (∀ u : SU2, |F u.1 - f u| ≤ ε) ∧
      (∀ k : Fin 4, Continuous (d k)) ∧
      (∀ x : Fin 4 → ℝ, HasFDerivAt F (qdotCLM (fun k => d k x)) x) := by
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  let F0 : (Fin 4 → ℝ) → ℝ := mcShaneExt f
  have hF0_lip : ∀ x y, |F0 x - F0 y| ≤ qnorm (x - y) := mcShaneExt_lip hlip
  have hF0_cont : Continuous F0 := continuous_of_qnorm_lip hF0_lip
  let A0 := boxSmooth1 0 δ F0
  have hA0_lip : ∀ x y, |A0 x - A0 y| ≤ qnorm (x - y) := boxSmooth1_lip hδ hF0_lip
  have hA0_cont : Continuous A0 := continuous_of_qnorm_lip hA0_lip
  let d0_0 : (Fin 4 → ℝ) → ℝ := fun x =>
    (F0 (Function.update x 0 (x 0 + δ)) - F0 (Function.update x 0 (x 0 - δ))) / (2 * δ)
  have hd0_0_cont : Continuous d0_0 := by
    refine ((hF0_cont.comp ((continuous_update_add 0).comp (continuous_id.prodMk continuous_const))).sub
      (hF0_cont.comp ((continuous_update_add 0).comp (continuous_id.prodMk continuous_const)))).div_const _
  have hA0_d0 : ∀ x, HasDerivAt (fun s => A0 (Function.update x 0 s)) (d0_0 x) (x 0) :=
    boxSmooth1_hasDerivAt_self hδ hF0_cont
  let A1 := boxSmooth1 1 δ A0
  have hA1_lip : ∀ x y, |A1 x - A1 y| ≤ qnorm (x - y) := boxSmooth1_lip hδ hA0_lip
  have hA1_cont : Continuous A1 := continuous_of_qnorm_lip hA1_lip
  let d1_0 := boxSmooth1 1 δ d0_0
  let d1_1 : (Fin 4 → ℝ) → ℝ := fun x =>
    (A0 (Function.update x 1 (x 1 + δ)) - A0 (Function.update x 1 (x 1 - δ))) / (2 * δ)
  have hd1_0_cont : Continuous d1_0 := boxSmooth1_continuous hd0_0_cont
  have hd1_1_cont : Continuous d1_1 :=
    ((hA0_cont.comp ((continuous_update_add 1).comp (continuous_id.prodMk continuous_const))).sub
      (hA0_cont.comp ((continuous_update_add 1).comp (continuous_id.prodMk continuous_const)))).div_const _
  have hA1_d0 : ∀ x, HasDerivAt (fun s => A1 (Function.update x 0 s)) (d1_0 x) (x 0) :=
    boxSmooth1_hasDerivAt_other (by decide) hδ hA0_cont hd0_0_cont hA0_d0
  have hA1_d1 : ∀ x, HasDerivAt (fun s => A1 (Function.update x 1 s)) (d1_1 x) (x 1) :=
    boxSmooth1_hasDerivAt_self hδ hA0_cont
  let A2 := boxSmooth1 2 δ A1
  have hA2_lip : ∀ x y, |A2 x - A2 y| ≤ qnorm (x - y) := boxSmooth1_lip hδ hA1_lip
  have hA2_cont : Continuous A2 := continuous_of_qnorm_lip hA2_lip
  let d2_0 := boxSmooth1 2 δ d1_0
  let d2_1 := boxSmooth1 2 δ d1_1
  let d2_2 : (Fin 4 → ℝ) → ℝ := fun x =>
    (A1 (Function.update x 2 (x 2 + δ)) - A1 (Function.update x 2 (x 2 - δ))) / (2 * δ)
  have hd2_0_cont : Continuous d2_0 := boxSmooth1_continuous hd1_0_cont
  have hd2_1_cont : Continuous d2_1 := boxSmooth1_continuous hd1_1_cont
  have hd2_2_cont : Continuous d2_2 :=
    ((hA1_cont.comp ((continuous_update_add 2).comp (continuous_id.prodMk continuous_const))).sub
      (hA1_cont.comp ((continuous_update_add 2).comp (continuous_id.prodMk continuous_const)))).div_const _
  have hA2_d0 : ∀ x, HasDerivAt (fun s => A2 (Function.update x 0 s)) (d2_0 x) (x 0) :=
    boxSmooth1_hasDerivAt_other (by decide) hδ hA1_cont hd1_0_cont hA1_d0
  have hA2_d1 : ∀ x, HasDerivAt (fun s => A2 (Function.update x 1 s)) (d2_1 x) (x 1) :=
    boxSmooth1_hasDerivAt_other (by decide) hδ hA1_cont hd1_1_cont hA1_d1
  have hA2_d2 : ∀ x, HasDerivAt (fun s => A2 (Function.update x 2 s)) (d2_2 x) (x 2) :=
    boxSmooth1_hasDerivAt_self hδ hA1_cont
  let A3 := boxSmooth1 3 δ A2
  have hA3_lip : ∀ x y, |A3 x - A3 y| ≤ qnorm (x - y) := boxSmooth1_lip hδ hA2_lip
  let d3_0 := boxSmooth1 3 δ d2_0
  let d3_1 := boxSmooth1 3 δ d2_1
  let d3_2 := boxSmooth1 3 δ d2_2
  let d3_3 : (Fin 4 → ℝ) → ℝ := fun x =>
    (A2 (Function.update x 3 (x 3 + δ)) - A2 (Function.update x 3 (x 3 - δ))) / (2 * δ)
  have hd3_0_cont : Continuous d3_0 := boxSmooth1_continuous hd2_0_cont
  have hd3_1_cont : Continuous d3_1 := boxSmooth1_continuous hd2_1_cont
  have hd3_2_cont : Continuous d3_2 := boxSmooth1_continuous hd2_2_cont
  have hd3_3_cont : Continuous d3_3 :=
    ((hA2_cont.comp ((continuous_update_add 3).comp (continuous_id.prodMk continuous_const))).sub
      (hA2_cont.comp ((continuous_update_add 3).comp (continuous_id.prodMk continuous_const)))).div_const _
  have hA3_d0 : ∀ x, HasDerivAt (fun s => A3 (Function.update x 0 s)) (d3_0 x) (x 0) :=
    boxSmooth1_hasDerivAt_other (by decide) hδ hA2_cont hd2_0_cont hA2_d0
  have hA3_d1 : ∀ x, HasDerivAt (fun s => A3 (Function.update x 1 s)) (d3_1 x) (x 1) :=
    boxSmooth1_hasDerivAt_other (by decide) hδ hA2_cont hd2_1_cont hA2_d1
  have hA3_d2 : ∀ x, HasDerivAt (fun s => A3 (Function.update x 2 s)) (d3_2 x) (x 2) :=
    boxSmooth1_hasDerivAt_other (by decide) hδ hA2_cont hd2_2_cont hA2_d2
  have hA3_d3 : ∀ x, HasDerivAt (fun s => A3 (Function.update x 3 s)) (d3_3 x) (x 3) :=
    boxSmooth1_hasDerivAt_self hδ hA2_cont
  let d : Fin 4 → (Fin 4 → ℝ) → ℝ := ![d3_0, d3_1, d3_2, d3_3]
  have hd_cont : ∀ k : Fin 4, Continuous (d k) := fun k => by
    fin_cases k
    · exact hd3_0_cont
    · exact hd3_1_cont
    · exact hd3_2_cont
    · exact hd3_3_cont
  have hpart : ∀ (k : Fin 4) (y : Fin 4 → ℝ),
      HasDerivAt (fun s => A3 (Function.update y k s)) (d k y) (y k) := fun k y => by
    fin_cases k
    · exact hA3_d0 y
    · exact hA3_d1 y
    · exact hA3_d2 y
    · exact hA3_d3 y
  refine ⟨A3, d, hA3_lip, ?_, hd_cont, hasFDerivAt_of_continuous_partials hd_cont hpart⟩
  intro u
  have h0 : |A0 u.1 - F0 u.1| ≤ δ := boxSmooth1_approx hδ hF0_lip u.1
  have h1 : |A1 u.1 - A0 u.1| ≤ δ := boxSmooth1_approx hδ hA0_lip u.1
  have h2 : |A2 u.1 - A1 u.1| ≤ δ := boxSmooth1_approx hδ hA1_lip u.1
  have h3 : |A3 u.1 - A2 u.1| ≤ δ := boxSmooth1_approx hδ hA2_lip u.1
  have hfu : F0 u.1 = f u := mcShaneExt_on_su2 hlip u
  have htri : |A3 u.1 - F0 u.1| ≤
      |A3 u.1 - A2 u.1| + |A2 u.1 - A1 u.1| + |A1 u.1 - A0 u.1| + |A0 u.1 - F0 u.1| := by
    have t1 := abs_add_le ((A3 u.1 - A2 u.1) + (A2 u.1 - A1 u.1) + (A1 u.1 - A0 u.1)) (A0 u.1 - F0 u.1)
    have t2 := abs_add_le ((A3 u.1 - A2 u.1) + (A2 u.1 - A1 u.1)) (A1 u.1 - A0 u.1)
    have t3 := abs_add_le (A3 u.1 - A2 u.1) (A2 u.1 - A1 u.1)
    have hid : A3 u.1 - F0 u.1 = (A3 u.1 - A2 u.1) + (A2 u.1 - A1 u.1) +
        (A1 u.1 - A0 u.1) + (A0 u.1 - F0 u.1) := by ring
    rw [hid]; linarith
  rw [← hfu]; dsimp only [δ] at h0 h1 h2 h3; linarith

end McShaneBoxMollifier

/-! ### Subsection 4.2: Exact `SO(4)` Quaternion Alignment of `(V, W)` on `su2Haar` -/

section SO4Alignment

/-- Right quaternion multiplication `x ↦ SU2.qmul x a.1` as a continuous linear map on `ℝ⁴`. -/
def qmulRightCLM (a : SU2) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => SU2.qmul x a.1
      map_add' := fun x y => by funext k; fin_cases k <;> (simp [SU2.qmul]; ring)
      map_smul' := fun c x => by funext k; fin_cases k <;> (simp [SU2.qmul]; ring) }

/-- Quaternion conjugation `x ↦ SU2.qmul (SU2.qmul q.1 x) (SU2.qconj q.1)` on `ℝ⁴`. -/
def qconjCLM (q : SU2) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => SU2.qmul (SU2.qmul q.1 x) (SU2.qconj q.1)
      map_add' := fun x y => by funext k; fin_cases k <;> (simp [SU2.qmul, SU2.qconj]; ring)
      map_smul' := fun c x => by funext k; fin_cases k <;> (simp [SU2.qmul, SU2.qconj]; ring) }

lemma qmulRightCLM_normSq (a : SU2) (x : Fin 4 → ℝ) :
    qnormSq (qmulRightCLM a x) = qnormSq x := by
  have ha := a.2
  change qnormSq (SU2.qmul x a.1) = qnormSq x
  unfold qnormSq qdot
  simp only [SU2.qmul]
  nlinarith [ha]

lemma qmulLeft_normSq (q : SU2) (x : Fin 4 → ℝ) :
    qnormSq (SU2.qmul q.1 x) = qnormSq x := by
  have hq := q.2
  unfold qnormSq qdot
  simp only [SU2.qmul]
  nlinarith [hq]

lemma qconjCLM_normSq (q : SU2) (x : Fin 4 → ℝ) :
    qnormSq (qconjCLM q x) = qnormSq x := by
  have h1 : qnormSq (qconjCLM q x) = qnormSq (qmulRightCLM q⁻¹ (SU2.qmul q.1 x)) := rfl
  rw [h1, qmulRightCLM_normSq, qmulLeft_normSq]

lemma qconjCLM_qdot (q : SU2) (x y : Fin 4 → ℝ) :
    qdot (qconjCLM q x) (qconjCLM q y) = qdot x y := by
  have hadd : qnormSq (qconjCLM q (x + y)) = qnormSq (x + y) := qconjCLM_normSq q (x + y)
  rw [map_add] at hadd
  have hx := qconjCLM_normSq q x
  have hy := qconjCLM_normSq q y
  have hexp : ∀ a b : Fin 4 → ℝ, qnormSq (a + b) = qnormSq a + 2 * qdot a b + qnormSq b := by
    intro a b; unfold qnormSq qdot; simp only [Pi.add_apply]; ring
  rw [hexp, hexp] at hadd
  linarith

lemma qconjCLM_coord0 (q : SU2) (x : Fin 4 → ℝ) :
    qconjCLM q x 0 = x 0 := by
  have hq := q.2
  change SU2.qmul (SU2.qmul q.1 x) (SU2.qconj q.1) 0 = x 0
  simp only [SU2.qmul, SU2.qconj]
  calc _ = x 0 * (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2) := by ring
    _ = x 0 := by rw [hq, mul_one]

/-- Every unit 3-vector `(w₁, w₂, w₃)` is the image of `(1, 0, 0)` under quaternion conjugation
by an explicit unit quaternion `q ∈ SU2`. -/
lemma exists_qconj_e1_eq {w₁ w₂ w₃ : ℝ} (hw : w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2 = 1) :
    ∃ q : SU2, qconjCLM q ![0, 1, 0, 0] = ![0, w₁, w₂, w₃] := by
  have hnonneg : ∀ {a b c : ℝ}, a ^ 2 + b ^ 2 + c ^ 2 = 1 → 0 ≤ a →
      ∃ q : SU2, qconjCLM q ![0, 1, 0, 0] = ![0, a, b, c] := by
    intro a b c habc ha
    set s : ℝ := Real.sqrt ((1 + a) / 2)
    have h1a : 0 < 1 + a := by linarith
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs_sq : s ^ 2 = (1 + a) / 2 := Real.sq_sqrt (by positivity)
    let q : SU2 := ⟨![s, 0, -c / (2 * s), b / (2 * s)], by
      change s ^ 2 + 0 ^ 2 + (-c / (2 * s)) ^ 2 + (b / (2 * s)) ^ 2 = 1
      have hbc : b ^ 2 + c ^ 2 = 1 - a ^ 2 := by linarith
      field_simp [hs_pos.ne']
      nlinarith [hs_sq, hbc]⟩
    refine ⟨q, ?_⟩
    funext k
    fin_cases k
    · change SU2.qmul (SU2.qmul q.1 ![0, 1, 0, 0]) (SU2.qconj q.1) 0 = 0
      simp only [q, SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · change SU2.qmul (SU2.qmul q.1 ![0, 1, 0, 0]) (SU2.qconj q.1) 1 = a
      simp only [q, SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hbc : b ^ 2 + c ^ 2 = 1 - a ^ 2 := by linarith
      field_simp [hs_pos.ne']
      nlinarith [hs_sq, hbc]
    · change SU2.qmul (SU2.qmul q.1 ![0, 1, 0, 0]) (SU2.qconj q.1) 2 = b
      simp only [q, SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hs_pos.ne']; ring
    · change SU2.qmul (SU2.qmul q.1 ![0, 1, 0, 0]) (SU2.qconj q.1) 3 = c
      simp only [q, SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hs_pos.ne']; ring
  by_cases hw1 : 0 ≤ w₁
  · exact hnonneg hw hw1
  · push Not at hw1
    obtain ⟨q', hq'⟩ := hnonneg (a := -w₁) (b := w₂) (c := -w₃) (by nlinarith) (by linarith)
    refine ⟨imagUnit 1 * q', ?_⟩
    have hcomp : qconjCLM (imagUnit 1 * q') ![0, 1, 0, 0] =
        qconjCLM (imagUnit 1) (qconjCLM q' ![0, 1, 0, 0]) := by
      funext k
      change SU2.qmul (SU2.qmul (SU2.qmul (imagUnit 1).1 q'.1) ![0, 1, 0, 0])
          (SU2.qconj (SU2.qmul (imagUnit 1).1 q'.1)) k =
        SU2.qmul (SU2.qmul (imagUnit 1).1 (SU2.qmul (SU2.qmul q'.1 ![0, 1, 0, 0]) (SU2.qconj q'.1)))
          (SU2.qconj (imagUnit 1).1) k
      fin_cases k <;> (simp only [SU2.qmul, SU2.qconj, imagUnit,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
    rw [hcomp, hq']
    funext k
    fin_cases k <;> simp [qconjCLM, SU2.qmul, SU2.qconj, imagUnit]

/-- Every continuous linear functional on `Fin 4 → ℝ` equals `qdotCLM` of its basis values. -/
lemma clm_eq_qdotCLM (L : (Fin 4 → ℝ) →L[ℝ] ℝ) :
    L = qdotCLM (fun k => L (Pi.single k 1)) := by
  ext h
  have hh : h = h 0 • Pi.single 0 (1 : ℝ) + h 1 • Pi.single 1 (1 : ℝ) +
      h 2 • Pi.single 2 (1 : ℝ) + h 3 • Pi.single 3 (1 : ℝ) := by
    funext k; fin_cases k <;> simp
  conv_lhs => rw [hh]
  simp only [map_add, map_smul, smul_eq_mul, qdotCLM_apply, qdot]
  ring

/-- Composing a `C¹` 1-Lipschitz function with a `qnormSq`-preserving continuous linear map
preserves `C¹` regularity and 1-Lipschitz continuity. -/
lemma c1_lip_comp_isometry {F : (Fin 4 → ℝ) → ℝ} {d : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (T : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ))
    (hT : ∀ x : Fin 4 → ℝ, qnormSq (T x) = qnormSq x)
    (hF_lip : ∀ x y : Fin 4 → ℝ, |F x - F y| ≤ qnorm (x - y))
    (hd_cont : ∀ k : Fin 4, Continuous (d k))
    (hF_deriv : ∀ x : Fin 4 → ℝ, HasFDerivAt F (qdotCLM (fun k => d k x)) x) :
    let G : (Fin 4 → ℝ) → ℝ := fun x => F (T x)
    let dG : Fin 4 → (Fin 4 → ℝ) → ℝ := fun k x => qdot (fun j => d j (T x)) (T (Pi.single k 1))
    (∀ x y : Fin 4 → ℝ, |G x - G y| ≤ qnorm (x - y)) ∧
    (∀ k : Fin 4, Continuous (dG k)) ∧
    (∀ x : Fin 4 → ℝ, HasFDerivAt G (qdotCLM (fun k => dG k x)) x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    have hq : qnorm (T x - T y) = qnorm (x - y) := by
      unfold qnorm; rw [← map_sub, hT]
    exact (hF_lip (T x) (T y)).trans_eq hq
  · intro k
    unfold qdot
    exact (((((hd_cont 0).comp T.continuous).mul continuous_const).add
      (((hd_cont 1).comp T.continuous).mul continuous_const)).add
      (((hd_cont 2).comp T.continuous).mul continuous_const)).add
      (((hd_cont 3).comp T.continuous).mul continuous_const)
  · intro x
    have hcomp := (hF_deriv (T x)).comp x T.hasFDerivAt
    have heq := clm_eq_qdotCLM ((qdotCLM (fun j => d j (T x))).comp T)
    simpa [ContinuousLinearMap.comp_apply, qdotCLM_apply] using heq ▸ hcomp

end SO4Alignment

/-! ### Subsection 4.3: Exact Spherical `B⁴` Gauss–Beckmann Identity & Canonical `≤ su2CPerp κ < 1/4` Bound -/

section B4BeckmannLift

/-- Spherical coordinates `(x, r cos α, r sin α cos ψ, r sin α sin ψ) ∈ ℝ⁴` on the `x`-slice
of radius `r` in `B⁴`. -/
def sph2 (x r α ψ : ℝ) : Fin 4 → ℝ :=
  ![x, r * Real.cos α, r * Real.sin α * Real.cos ψ, r * Real.sin α * Real.sin ψ]

lemma continuous_sph2 :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ => sph2 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  refine continuous_pi fun k => ?_
  fin_cases k
  · change Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.1); fun_prop
  · change Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 * Real.cos p.2.2.1); fun_prop
  · change Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 * Real.sin p.2.2.1 * Real.cos p.2.2.2); fun_prop
  · change Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 * Real.sin p.2.2.1 * Real.sin p.2.2.2); fun_prop

lemma continuous_sph2_apply {X : Type*} [TopologicalSpace X] {f₁ f₂ f₃ f₄ : X → ℝ}
    (h1 : Continuous f₁) (h2 : Continuous f₂) (h3 : Continuous f₃) (h4 : Continuous f₄) :
    Continuous (fun a => sph2 (f₁ a) (f₂ a) (f₃ a) (f₄ a)) :=
  continuous_sph2.comp (h1.prodMk (h2.prodMk (h3.prodMk h4)))

lemma sph2_normSq (x r α ψ : ℝ) : qnormSq (sph2 x r α ψ) = x ^ 2 + r ^ 2 := by
  have h1 := Real.sin_sq_add_cos_sq ψ
  have h2 := Real.sin_sq_add_cos_sq α
  unfold qnormSq qdot sph2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc x * x + r * Real.cos α * (r * Real.cos α) +
        r * Real.sin α * Real.cos ψ * (r * Real.sin α * Real.cos ψ) +
        r * Real.sin α * Real.sin ψ * (r * Real.sin α * Real.sin ψ)
      = x ^ 2 + r ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2)) := by ring
    _ = x ^ 2 + r ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) := by rw [h1, mul_one]; ring
    _ = x ^ 2 + r ^ 2 := by rw [h2, mul_one]

/-- Swap two iterated interval integrals of a jointly continuous function. -/
lemma intervalIntegral_swap_cont {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (a b c d : ℝ) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y := by
  refine intervalIntegral_intervalIntegral_swap ?_
  have hcomp : IsCompact (uIcc a b ×ˢ uIcc c d) := isCompact_uIcc.prod isCompact_uIcc
  exact (hF.continuousOn.integrableOn_compact hcomp).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

/-- Exact spherical-coordinate `su2Haar` integral in `x = cos θ ∈ [-1, 1]`. -/
lemma su2Haar_sph_x_integral {H : (Fin 4 → ℝ) → ℝ} (hH : Continuous H) :
    ∫ u : SU2, H u.1 ∂su2Haar =
      (1 / (2 * Real.pi ^ 2)) *
        ∫ x in (-1 : ℝ)..1,
          (∫ α in (0 : ℝ)..Real.pi,
            (∫ ψ in (0 : ℝ)..(2 * Real.pi), H (sph2 x (Real.sqrt (1 - x ^ 2)) α ψ)) *
              Real.sin α) * Real.sqrt (1 - x ^ 2) := by
  rw [su2Haar_spherical_integral (f := fun u : SU2 => H u.1) (hH.comp continuous_subtypeVal)]
  unfold su2SphIntegral
  congr 1
  let K : ℝ → ℝ := fun x =>
    ∫ α in (0 : ℝ)..Real.pi,
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), H (sph2 x (Real.sqrt (1 - x ^ 2)) α ψ)) * Real.sin α
  have hK_cont : Continuous K := by
    have hinner_joint : Continuous (Function.uncurry fun (p : ℝ × ℝ) (ψ : ℝ) =>
        H (sph2 p.1 (Real.sqrt (1 - p.1 ^ 2)) p.2 ψ)) :=
      hH.comp (continuous_sph2_apply (continuous_fst.comp continuous_fst)
        (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_fst.comp continuous_fst).pow 2)))
        (continuous_snd.comp continuous_fst) continuous_snd)
    have hinner_cont : Continuous (fun p : ℝ × ℝ =>
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), H (sph2 p.1 (Real.sqrt (1 - p.1 ^ 2)) p.2 ψ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hinner_joint 0 (2 * Real.pi)
    have houter_joint : Continuous (Function.uncurry fun (x : ℝ) (α : ℝ) =>
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), H (sph2 x (Real.sqrt (1 - x ^ 2)) α ψ)) * Real.sin α) :=
      hinner_cont.mul (Real.continuous_sin.comp continuous_snd)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' houter_joint 0 Real.pi
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := Real.pi)
    (g := fun x : ℝ => K x * Real.sqrt (1 - x ^ 2))
    (f := Real.cos) (f' := fun θ => -Real.sin θ)
    (fun θ _ => Real.hasDerivAt_cos θ)
    (Real.continuous_sin.neg.continuousOn)
    (hK_cont.mul (by fun_prop))
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  simp only [Function.comp_def] at hsub
  have hcongr : ∫ θ in (0 : ℝ)..Real.pi,
      K (Real.cos θ) * Real.sqrt (1 - Real.cos θ ^ 2) * (-Real.sin θ) =
      -(∫ θ in (0 : ℝ)..Real.pi,
        (∫ φ in (0 : ℝ)..Real.pi,
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), H (su2Sph θ φ ψ).1) * Real.sin φ) * Real.sin θ ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hsqrt : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by rw [h1, Real.sqrt_sq hsin_nn]
    have hKeq : K (Real.cos θ) =
        ∫ φ in (0 : ℝ)..Real.pi,
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), H (su2Sph θ φ ψ).1) * Real.sin φ := by
      dsimp only [K]
      rw [hsqrt]
      rfl
    dsimp only
    rw [hKeq, hsqrt]; ring
  rw [hcongr] at hsub
  linarith

/-- Normalized fixed-limit `B³(√(1 - x²))` fiber integral at slice `x` via `r = √(1 - x²) * t`. -/
def ball3UnitIntegral (x : ℝ) (H : (Fin 4 → ℝ) → ℝ) : ℝ :=
  Real.sqrt (1 - x ^ 2) ^ 3 *
    ∫ t in (0 : ℝ)..1,
      (∫ α in (0 : ℝ)..Real.pi,
        (∫ ψ in (0 : ℝ)..(2 * Real.pi),
          H (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) * Real.sin α) * t ^ 2

lemma integral_sin_zero_pi : ∫ α in (0 : ℝ)..Real.pi, Real.sin α = 2 := by
  have hF : ∀ α ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt (fun t => -Real.cos t) (Real.sin α) α := by
    intro α _
    have h : HasDerivAt (fun t => -Real.cos t) (-(-Real.sin α)) α := (Real.hasDerivAt_cos α).neg
    simpa using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Real.continuous_sin.intervalIntegrable _ _)]
  simp [Real.cos_pi, Real.cos_zero]
  ring

lemma integral_cos_mul_sin_zero_pi :
    ∫ α in (0 : ℝ)..Real.pi, Real.cos α * Real.sin α = 0 := by
  have hF : ∀ α ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t => -(1 / 2 : ℝ) * Real.cos t ^ 2) (Real.cos α * Real.sin α) α := by
    intro α _
    have h1 := ((Real.hasDerivAt_cos α).pow 2).const_mul (-(1 / 2 : ℝ))
    convert h1 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _)]
  simp [Real.cos_pi, Real.cos_zero]

lemma integral_sq_zero_one : ∫ t in (0 : ℝ)..1, t ^ 2 = 1 / 3 := by
  have hF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
    intro t _
    have h1 := ((hasDerivAt_id' t).pow 3).div_const (3 : ℝ)
    convert h1 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_id.pow 2).intervalIntegrable _ _)]
  norm_num

lemma ball3UnitIntegral_const {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) (c : ℝ) :
    ball3UnitIntegral x (fun _ => c) =
      (4 * Real.pi / 3) * (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * c := by
  unfold ball3UnitIntegral
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul (2 * Real.pi * c), integral_sin_zero_pi,
    intervalIntegral.integral_const_mul, integral_sq_zero_one]
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - x ^ 2) ^ 3 = (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) := by
    rw [pow_succ, Real.sq_sqrt h1]
  rw [hsq]; ring

lemma ball3UnitIntegral_coord1 (x c : ℝ) :
    ball3UnitIntegral x (fun p => c * p 1) = 0 := by
  unfold ball3UnitIntegral
  have h1 : ∀ t α : ℝ,
      (∫ _ψ in (0 : ℝ)..(2 * Real.pi), c * (sph2 x (Real.sqrt (1 - x ^ 2) * t) α _ψ) 1) * Real.sin α =
      (2 * Real.pi * c * (Real.sqrt (1 - x ^ 2) * t)) * (Real.cos α * Real.sin α) := by
    intro t α
    simp only [sph2, Matrix.cons_val_one, Matrix.cons_val_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
    ring
  have h2 : ∀ t : ℝ,
      ∫ α in (0 : ℝ)..Real.pi,
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), c * (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ) 1) * Real.sin α = 0 := by
    intro t
    have hc : ∫ α in (0 : ℝ)..Real.pi,
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), c * (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ) 1) * Real.sin α =
        ∫ α in (0 : ℝ)..Real.pi, (2 * Real.pi * c * (Real.sqrt (1 - x ^ 2) * t)) * (Real.cos α * Real.sin α) := by
      apply intervalIntegral.integral_congr; intro α _; exact h1 t α
    rw [hc, intervalIntegral.integral_const_mul, integral_cos_mul_sin_zero_pi, mul_zero]
  simp_rw [h2, zero_mul, intervalIntegral.integral_zero, mul_zero]

lemma ball3UnitIntegral_add (x : ℝ) {H₁ H₂ : (Fin 4 → ℝ) → ℝ}
    (h1 : Continuous H₁) (h2 : Continuous H₂) :
    ball3UnitIntegral x (fun p => H₁ p + H₂ p) =
      ball3UnitIntegral x H₁ + ball3UnitIntegral x H₂ := by
  unfold ball3UnitIntegral
  rw [← mul_add]
  congr 1
  have hcont_inner : ∀ {H : (Fin 4 → ℝ) → ℝ}, Continuous H →
      Continuous (fun t : ℝ =>
        (∫ α in (0 : ℝ)..Real.pi,
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), H (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) *
            Real.sin α) * t ^ 2) := by
    intro H hH
    have hj1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (ψ : ℝ) =>
        H (sph2 x (Real.sqrt (1 - x ^ 2) * p.1) p.2 ψ)) :=
      hH.comp (continuous_sph2_apply continuous_const
        (continuous_const.mul (continuous_fst.comp continuous_fst))
        (continuous_snd.comp continuous_fst) continuous_snd)
    have hc1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hj1 0 (2 * Real.pi)
    have hj2 : Continuous (Function.uncurry fun (t : ℝ) (α : ℝ) =>
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), H (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) * Real.sin α) :=
      hc1.mul (Real.continuous_sin.comp continuous_snd)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj2 0 Real.pi).mul
      (continuous_id.pow 2)
  rw [← intervalIntegral.integral_add ((hcont_inner h1).intervalIntegrable _ _)
    ((hcont_inner h2).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  have hcont_α : ∀ {H : (Fin 4 → ℝ) → ℝ}, Continuous H →
      Continuous (fun α : ℝ =>
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), H (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) * Real.sin α) := by
    intro H hH
    have hj : Continuous (Function.uncurry fun (α : ℝ) (ψ : ℝ) =>
        H (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) :=
      hH.comp (continuous_sph2_apply continuous_const continuous_const continuous_fst continuous_snd)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj 0 (2 * Real.pi)).mul
      Real.continuous_sin
  dsimp only
  rw [← add_mul, ← intervalIntegral.integral_add ((hcont_α h1).intervalIntegrable _ _)
    ((hcont_α h2).intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro α _
  have hcont_ψ : ∀ {H : (Fin 4 → ℝ) → ℝ}, Continuous H →
      Continuous (fun ψ : ℝ => H (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) := fun hH =>
    hH.comp (continuous_sph2_apply continuous_const continuous_const continuous_const continuous_id)
  dsimp only
  rw [← add_mul, ← intervalIntegral.integral_add ((hcont_ψ h1).intervalIntegrable _ _)
    ((hcont_ψ h2).intervalIntegrable _ _)]

lemma ball3UnitIntegral_const_mul (x c : ℝ) (H : (Fin 4 → ℝ) → ℝ) :
    ball3UnitIntegral x (fun p => c * H p) = c * ball3UnitIntegral x H := by
  unfold ball3UnitIntegral
  simp_rw [intervalIntegral.integral_const_mul]
  have h1 : ∀ t α : ℝ,
      c * (∫ ψ in (0 : ℝ)..(2 * Real.pi), H (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) * Real.sin α =
      c * ((∫ ψ in (0 : ℝ)..(2 * Real.pi), H (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) * Real.sin α) :=
    fun _ _ => mul_assoc _ _ _
  simp_rw [h1, intervalIntegral.integral_const_mul]
  have h2 : ∀ t : ℝ,
      c * (∫ α in (0 : ℝ)..Real.pi,
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), H (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) * Real.sin α) * t ^ 2 =
      c * ((∫ α in (0 : ℝ)..Real.pi,
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), H (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) * Real.sin α) * t ^ 2) :=
    fun _ => mul_assoc _ _ _
  simp_rw [h2, intervalIntegral.integral_const_mul]
  ring

lemma ball3UnitIntegral_abs_le_mono {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1)
    {H₁ H₂ : (Fin 4 → ℝ) → ℝ} (h1 : Continuous H₁) (h2 : Continuous H₂)
    (hle : ∀ p : Fin 4 → ℝ, p 0 = x → qnormSq p ≤ 1 → |H₁ p| ≤ H₂ p) :
    |ball3UnitIntegral x H₁| ≤ ball3UnitIntegral x H₂ := by
  unfold ball3UnitIntegral
  rw [abs_mul, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.sqrt_nonneg _) 3)
  have hcont_inner : ∀ {H : (Fin 4 → ℝ) → ℝ}, Continuous H →
      Continuous (fun t : ℝ =>
        (∫ α in (0 : ℝ)..Real.pi,
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), H (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) *
            Real.sin α) * t ^ 2) := by
    intro H hH
    have hj1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (ψ : ℝ) =>
        H (sph2 x (Real.sqrt (1 - x ^ 2) * p.1) p.2 ψ)) :=
      hH.comp (continuous_sph2_apply continuous_const
        (continuous_const.mul (continuous_fst.comp continuous_fst))
        (continuous_snd.comp continuous_fst) continuous_snd)
    have hc1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hj1 0 (2 * Real.pi)
    have hj2 : Continuous (Function.uncurry fun (t : ℝ) (α : ℝ) =>
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), H (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) * Real.sin α) :=
      hc1.mul (Real.continuous_sin.comp continuous_snd)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj2 0 Real.pi).mul
      (continuous_id.pow 2)
  calc |∫ t in (0 : ℝ)..1,
        (∫ α in (0 : ℝ)..Real.pi,
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), H₁ (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) *
            Real.sin α) * t ^ 2|
      ≤ ∫ t in (0 : ℝ)..1,
        |(∫ α in (0 : ℝ)..Real.pi,
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), H₁ (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) *
            Real.sin α) * t ^ 2| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1,
        (∫ α in (0 : ℝ)..Real.pi,
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), H₂ (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) *
            Real.sin α) * t ^ 2 := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((hcont_inner h1).abs.intervalIntegrable _ _)
          ((hcont_inner h2).intervalIntegrable _ _) fun t ht => ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
        have hcont_α : ∀ {H : (Fin 4 → ℝ) → ℝ}, Continuous H →
            Continuous (fun α : ℝ =>
              (∫ ψ in (0 : ℝ)..(2 * Real.pi), H (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) *
                Real.sin α) := by
          intro H hH
          have hj : Continuous (Function.uncurry fun (α : ℝ) (ψ : ℝ) =>
              H (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) :=
            hH.comp (continuous_sph2_apply continuous_const continuous_const continuous_fst continuous_snd)
          exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj 0 (2 * Real.pi)).mul
            Real.continuous_sin
        calc |∫ α in (0 : ℝ)..Real.pi,
              (∫ ψ in (0 : ℝ)..(2 * Real.pi), H₁ (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) * Real.sin α|
            ≤ ∫ α in (0 : ℝ)..Real.pi,
              |(∫ ψ in (0 : ℝ)..(2 * Real.pi), H₁ (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) * Real.sin α| :=
              intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
          _ ≤ ∫ α in (0 : ℝ)..Real.pi,
              (∫ ψ in (0 : ℝ)..(2 * Real.pi), H₂ (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) * Real.sin α := by
              refine intervalIntegral.integral_mono_on Real.pi_pos.le
                ((hcont_α h1).abs.intervalIntegrable _ _)
                ((hcont_α h2).intervalIntegrable _ _) fun α hα => ?_
              have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2
              rw [abs_mul, abs_of_nonneg hsin_nn]
              refine mul_le_mul_of_nonneg_right ?_ hsin_nn
              have hcont_ψ : ∀ {H : (Fin 4 → ℝ) → ℝ}, Continuous H →
                  Continuous (fun ψ : ℝ => H (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) := fun hH =>
                hH.comp (continuous_sph2.comp (continuous_const.prodMk (continuous_const.prodMk
                  (continuous_const.prodMk continuous_id))))
              calc |∫ ψ in (0 : ℝ)..(2 * Real.pi), H₁ (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)|
                  ≤ ∫ ψ in (0 : ℝ)..(2 * Real.pi), |H₁ (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)| :=
                    intervalIntegral.abs_integral_le_integral_abs (by positivity)
                _ ≤ ∫ ψ in (0 : ℝ)..(2 * Real.pi), H₂ (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ) := by
                    refine intervalIntegral.integral_mono_on (by positivity)
                      ((hcont_ψ h1).abs.intervalIntegrable _ _)
                      ((hcont_ψ h2).intervalIntegrable _ _) fun ψ _ => ?_
                    refine hle (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ) rfl ?_
                    rw [sph2_normSq, mul_pow, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - x ^ 2)]
                    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
                    nlinarith [show 0 ≤ 1 - x ^ 2 by nlinarith]

/-- Coordinate derivatives of `sph2` along `x`, `r`, and `α`. -/
lemma hasDerivAt_sph2_r (x r α ψ : ℝ) :
    HasDerivAt (fun s => sph2 x s α ψ)
      ![0, Real.cos α, Real.sin α * Real.cos ψ, Real.sin α * Real.sin ψ] r := by
  rw [hasDerivAt_pi]
  intro k
  fin_cases k
  · simpa [sph2] using hasDerivAt_const r x
  · simpa [sph2] using (hasDerivAt_id r).mul_const (Real.cos α)
  · have h := (hasDerivAt_id r).mul_const (Real.sin α * Real.cos ψ)
    convert h using 1
    · funext s; simp [sph2]; ring
    · simp
  · have h := (hasDerivAt_id r).mul_const (Real.sin α * Real.sin ψ)
    convert h using 1
    · funext s; simp [sph2]; ring
    · simp

lemma hasDerivAt_sph2_alpha (x r α ψ : ℝ) :
    HasDerivAt (fun β => sph2 x r β ψ)
      ![0, -(r * Real.sin α), r * Real.cos α * Real.cos ψ, r * Real.cos α * Real.sin ψ] α := by
  rw [hasDerivAt_pi]
  intro k
  fin_cases k
  · simpa [sph2] using hasDerivAt_const α x
  · change HasDerivAt (fun β => r * Real.cos β) (-(r * Real.sin α)) α
    convert (Real.hasDerivAt_cos α).const_mul r using 1; ring
  · change HasDerivAt (fun β => r * Real.sin β * Real.cos ψ) (r * Real.cos α * Real.cos ψ) α
    exact ((Real.hasDerivAt_sin α).const_mul r).mul_const (Real.cos ψ)
  · change HasDerivAt (fun β => r * Real.sin β * Real.sin ψ) (r * Real.cos α * Real.sin ψ) α
    exact ((Real.hasDerivAt_sin α).const_mul r).mul_const (Real.sin ψ)

lemma hasDerivAt_sph2_x_rad {x t α ψ : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    let R : ℝ → ℝ := fun s => Real.sqrt (1 - s ^ 2)
    HasDerivAt (fun s => sph2 s (R s * t) α ψ)
      ![1, (-x / R x * t) * Real.cos α,
        (-x / R x * t) * (Real.sin α * Real.cos ψ),
        (-x / R x * t) * (Real.sin α * Real.sin ψ)] x := by
  intro R
  have hpos : 0 < 1 - x ^ 2 := by nlinarith
  have hR_deriv : HasDerivAt R (-x / R x) x := by
    have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * x)) x := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := by
        convert (hasDerivAt_id' x).pow 2 using 1; ring
      convert (hasDerivAt_const x (1 : ℝ)).sub hp using 1; ring
    have h2 := h1.sqrt hpos.ne'
    convert h2 using 1
    have hRpos : 0 < R x := Real.sqrt_pos.mpr hpos
    dsimp only [R] at hRpos ⊢
    field_simp [hRpos.ne']
  have hRt : HasDerivAt (fun s => R s * t) (-x / R x * t) x := hR_deriv.mul_const t
  rw [hasDerivAt_pi]
  intro k
  fin_cases k
  · simpa [sph2] using hasDerivAt_id' x
  · simpa [sph2] using hRt.mul_const (Real.cos α)
  · have h := hRt.mul_const (Real.sin α * Real.cos ψ)
    convert h using 1
    · funext s; simp [sph2]; ring
    · simp
  · have h := hRt.mul_const (Real.sin α * Real.sin ψ)
    convert h using 1
    · funext s; simp [sph2]; ring
    · simp

/-- **Exact Radial `B⁴` Beckmann Identity on `(-1, 1)`**:
Pointwise on `x ∈ (-1, 1)`, `d/dx (a(x) * M(x)) = ball3UnitIntegral x (∇F · J₀) - (x - m) e^{κx} √(1 - x²) g(x, √(1 - x²))`. -/
lemma hasDerivAt_beckmann_radial_pot {κ : ℝ} {F : (Fin 4 → ℝ) → ℝ}
    {d : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hF_lip : ∀ x y : Fin 4 → ℝ, |F x - F y| ≤ qnorm (x - y))
    (hd_cont : ∀ k : Fin 4, Continuous (d k))
    (hF_deriv : ∀ x : Fin 4 → ℝ, HasFDerivAt F (qdotCLM (fun k => d k x)) x)
    {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    let g : ℝ → ℝ → ℝ := fun s r =>
      ∫ α in (0 : ℝ)..Real.pi,
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 s r α ψ)) * Real.sin α
    let M : ℝ → ℝ := fun s =>
      Real.sqrt (1 - s ^ 2) ^ 3 * ∫ t in (0 : ℝ)..1, t ^ 2 * g s (Real.sqrt (1 - s ^ 2) * t)
    HasDerivAt (fun s => su2BeckmannA κ s * M s)
      (ball3UnitIntegral x (fun p => d 0 p * su2BeckmannA κ x +
        (d 1 p * p 1 + d 2 p * p 2 + d 3 p * p 3) * su2BeckmannB κ x) -
       (x - su2MeanCos κ) * Real.exp (κ * x) * Real.sqrt (1 - x ^ 2) *
         g x (Real.sqrt (1 - x ^ 2))) x := by
  intro g M
  have hF_cont : Continuous F := continuous_of_qnorm_lip hF_lip
  have hd_bdd : ∀ (k : Fin 4) (y : Fin 4 → ℝ), |d k y| ≤ 1 := fun k y => by
    have hsq := grad_norm_sq_le_one_of_lip hF_lip hF_deriv y
    have hk : d k y ^ 2 ≤ 1 := by
      fin_cases k
      · change d 0 y ^ 2 ≤ 1; nlinarith [sq_nonneg (d 1 y), sq_nonneg (d 2 y), sq_nonneg (d 3 y)]
      · change d 1 y ^ 2 ≤ 1; nlinarith [sq_nonneg (d 0 y), sq_nonneg (d 2 y), sq_nonneg (d 3 y)]
      · change d 2 y ^ 2 ≤ 1; nlinarith [sq_nonneg (d 0 y), sq_nonneg (d 1 y), sq_nonneg (d 3 y)]
      · change d 3 y ^ 2 ≤ 1; nlinarith [sq_nonneg (d 0 y), sq_nonneg (d 1 y), sq_nonneg (d 2 y)]
    nlinarith [sq_abs (d k y), abs_nonneg (d k y)]
  let R : ℝ → ℝ := fun s => Real.sqrt (1 - s ^ 2)
  have h1x_pos : 0 < 1 - x ^ 2 := by nlinarith
  have hRx_pos : 0 < R x := Real.sqrt_pos.mpr h1x_pos
  have hRx_sq : R x ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x_pos.le
  -- Radial derivative function `dr(s, r, α, ψ)`
  let drF : ℝ → ℝ → ℝ → ℝ → ℝ := fun s r α ψ =>
    d 1 (sph2 s r α ψ) * Real.cos α +
    d 2 (sph2 s r α ψ) * (Real.sin α * Real.cos ψ) +
    d 3 (sph2 s r α ψ) * (Real.sin α * Real.sin ψ)
  have hdrF_cont : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => drF p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    have h1 := ((hd_cont 1).comp continuous_sph2).mul
      (Real.continuous_cos.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    have h2 := ((hd_cont 2).comp continuous_sph2).mul
      ((Real.continuous_sin.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).mul
       (Real.continuous_cos.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
    have h3 := ((hd_cont 3).comp continuous_sph2).mul
      ((Real.continuous_sin.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).mul
       (Real.continuous_sin.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
    exact (h1.add h2).add h3
  have hdrF_bdd : ∀ s r α ψ, |drF s r α ψ| ≤ 3 := by
    intro s r α ψ
    have hmul1 : ∀ {a b : ℝ}, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → a * b ≤ 1 := fun ha1 ha2 hb1 hb2 => by nlinarith
    have t1 : |d 1 (sph2 s r α ψ) * Real.cos α| ≤ 1 := by
      rw [abs_mul]; exact hmul1 (abs_nonneg _) (hd_bdd 1 _) (abs_nonneg _) (Real.abs_cos_le_one α)
    have t2 : |d 2 (sph2 s r α ψ) * (Real.sin α * Real.cos ψ)| ≤ 1 := by
      rw [abs_mul, abs_mul]
      exact hmul1 (abs_nonneg _) (hd_bdd 2 _) (by positivity)
        (hmul1 (abs_nonneg _) (Real.abs_sin_le_one α) (abs_nonneg _) (Real.abs_cos_le_one ψ))
    have t3 : |d 3 (sph2 s r α ψ) * (Real.sin α * Real.sin ψ)| ≤ 1 := by
      rw [abs_mul, abs_mul]
      exact hmul1 (abs_nonneg _) (hd_bdd 3 _) (by positivity)
        (hmul1 (abs_nonneg _) (Real.abs_sin_le_one α) (abs_nonneg _) (Real.abs_sin_le_one ψ))
    have htri1 := abs_add_le (d 1 (sph2 s r α ψ) * Real.cos α +
      d 2 (sph2 s r α ψ) * (Real.sin α * Real.cos ψ))
      (d 3 (sph2 s r α ψ) * (Real.sin α * Real.sin ψ))
    have htri2 := abs_add_le (d 1 (sph2 s r α ψ) * Real.cos α)
      (d 2 (sph2 s r α ψ) * (Real.sin α * Real.cos ψ))
    dsimp only [drF]; linarith
  let gx : ℝ → ℝ → ℝ := fun s r =>
    ∫ α in (0 : ℝ)..Real.pi, (∫ ψ in (0 : ℝ)..(2 * Real.pi), d 0 (sph2 s r α ψ)) * Real.sin α
  let gr : ℝ → ℝ → ℝ := fun s r =>
    ∫ α in (0 : ℝ)..Real.pi, (∫ ψ in (0 : ℝ)..(2 * Real.pi), drF s r α ψ) * Real.sin α
  -- Step 1: `HasDerivAt (g s ·) (gr s r) r` for all `s, r`
  have hg_deriv_r : ∀ s r : ℝ, HasDerivAt (fun u => g s u) (gr s r) r := by
    intro s r
    have hinner : ∀ α u : ℝ,
        HasDerivAt (fun v => ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 s v α ψ))
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), drF s u α ψ) u := by
      intro α u
      have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (a := (0 : ℝ)) (b := 2 * Real.pi) (x₀ := u) (s := Ioo (u - 1) (u + 1)) (μ := volume)
        (F := fun v ψ => F (sph2 s v α ψ))
        (F' := fun v ψ => drF s v α ψ)
        (bound := fun _ => (3 : ℝ))
        (Ioo_mem_nhds (by linarith) (by linarith))
        (Eventually.of_forall fun v =>
          (hF_cont.comp (continuous_sph2.comp (continuous_const.prodMk (continuous_const.prodMk
            (continuous_const.prodMk continuous_id))))).aestronglyMeasurable)
        ((hF_cont.comp (continuous_sph2.comp (continuous_const.prodMk (continuous_const.prodMk
          (continuous_const.prodMk continuous_id))))).intervalIntegrable _ _)
        ((hdrF_cont.comp (continuous_const.prodMk (continuous_const.prodMk
          (continuous_const.prodMk continuous_id)))).aestronglyMeasurable)
        (Eventually.of_forall fun ψ _ v _ => by rw [Real.norm_eq_abs]; exact hdrF_bdd s v α ψ)
        intervalIntegrable_const
        (Eventually.of_forall fun ψ _ v _ => by
          have hc := (hF_deriv (sph2 s v α ψ)).comp_hasDerivAt v (hasDerivAt_sph2_r s v α ψ)
          simpa [Function.comp_def, qdotCLM_apply, qdot, drF] using hc)
      exact h.2
    have houter := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (a := (0 : ℝ)) (b := Real.pi) (x₀ := r) (s := Ioo (r - 1) (r + 1)) (μ := volume)
      (F := fun v α => (∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 s v α ψ)) * Real.sin α)
      (F' := fun v α => (∫ ψ in (0 : ℝ)..(2 * Real.pi), drF s v α ψ) * Real.sin α)
      (bound := fun _ => 6 * Real.pi)
      (Ioo_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall fun v => by
        have hj : Continuous (Function.uncurry fun (α : ℝ) (ψ : ℝ) => F (sph2 s v α ψ)) :=
          hF_cont.comp (continuous_sph2.comp (continuous_const.prodMk (continuous_const.prodMk
            (continuous_fst.prodMk continuous_snd))))
        exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj 0 (2 * Real.pi)).mul
          Real.continuous_sin).aestronglyMeasurable)
      (by
        have hj : Continuous (Function.uncurry fun (α : ℝ) (ψ : ℝ) => F (sph2 s r α ψ)) :=
          hF_cont.comp (continuous_sph2.comp (continuous_const.prodMk (continuous_const.prodMk
            (continuous_fst.prodMk continuous_snd))))
        exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj 0 (2 * Real.pi)).mul
          Real.continuous_sin).intervalIntegrable _ _)
      (by
        have hj : Continuous (Function.uncurry fun (α : ℝ) (ψ : ℝ) => drF s r α ψ) :=
          hdrF_cont.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
        exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj 0 (2 * Real.pi)).mul
          Real.continuous_sin).aestronglyMeasurable)
      (Eventually.of_forall fun α _ v _ => by
        rw [Real.norm_eq_abs, abs_mul]
        have hint_le : |∫ ψ in (0 : ℝ)..(2 * Real.pi), drF s v α ψ| ≤ 3 * (2 * Real.pi) := by
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
            (b := 2 * Real.pi) (C := (3 : ℝ)) (f := fun ψ => drF s v α ψ)
            fun ψ _ => by rw [Real.norm_eq_abs]; exact hdrF_bdd s v α ψ
          rw [Real.norm_eq_abs, sub_zero, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)] at hnorm
          exact hnorm
        calc |∫ ψ in (0 : ℝ)..(2 * Real.pi), drF s v α ψ| * |Real.sin α|
            ≤ (3 * (2 * Real.pi)) * 1 :=
              mul_le_mul hint_le (Real.abs_sin_le_one α) (abs_nonneg _) (by positivity)
          _ = 6 * Real.pi := by ring)
      intervalIntegrable_const
      (Eventually.of_forall fun α _ v _ => (hinner α v).mul_const (Real.sin α))
    exact houter.2
  -- Step 2: 1D `t`-IBP at `x`: `∫_0^1 (3 t² g(x, R x * t) + t³ R x gr(x, R x * t)) = g(x, R x)`
  have ht_ibp : (∫ t in (0 : ℝ)..1,
      (3 * t ^ 2 * g x (R x * t) + t ^ 3 * R x * gr x (R x * t))) = g x (R x) := by
    have hderiv_t : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => u ^ 3 * g x (R x * u))
          (3 * t ^ 2 * g x (R x * t) + t ^ 3 * R x * gr x (R x * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ => u ^ 3) (3 * t ^ 2) t := by
        convert (hasDerivAt_id' t).pow 3 using 1; ring
      have h2 : HasDerivAt (fun u : ℝ => g x (R x * u)) (gr x (R x * t) * R x) t := by
        have hlin : HasDerivAt (fun u : ℝ => R x * u) (R x) t := by
          simpa using (hasDerivAt_id' t).const_mul (R x)
        have hc := (hg_deriv_r x (R x * t)).comp t hlin
        simpa [Function.comp_def] using hc
      convert h1.mul h2 using 1; ring
    have hg_cont_t : Continuous (fun t : ℝ => g x (R x * t)) := by
      have hj1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (ψ : ℝ) =>
          F (sph2 x (R x * p.1) p.2 ψ)) :=
        hF_cont.comp (continuous_sph2.comp (continuous_const.prodMk
          ((continuous_const.mul (continuous_fst.comp continuous_fst)).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
      have hc1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hj1 0 (2 * Real.pi)
      have hj2 : Continuous (Function.uncurry fun (t : ℝ) (α : ℝ) =>
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 x (R x * t) α ψ)) * Real.sin α) :=
        hc1.mul (Real.continuous_sin.comp continuous_snd)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj2 0 Real.pi
    have hgr_cont_t : Continuous (fun t : ℝ => gr x (R x * t)) := by
      have hj1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (ψ : ℝ) =>
          drF x (R x * p.1) p.2 ψ) :=
        hdrF_cont.comp (continuous_const.prodMk
          ((continuous_const.mul (continuous_fst.comp continuous_fst)).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
      have hc1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hj1 0 (2 * Real.pi)
      have hj2 : Continuous (Function.uncurry fun (t : ℝ) (α : ℝ) =>
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), drF x (R x * t) α ψ) * Real.sin α) :=
        hc1.mul (Real.continuous_sin.comp continuous_snd)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj2 0 Real.pi
    have hint : IntervalIntegrable
        (fun t => 3 * t ^ 2 * g x (R x * t) + t ^ 3 * R x * gr x (R x * t)) volume 0 1 :=
      (((continuous_const.mul (continuous_id.pow 2)).mul hg_cont_t).add
        (((continuous_id.pow 3).mul continuous_const).mul hgr_cont_t)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t hint]
    simp
  -- Step 3: Differentiate `N(s) = ∫_0^1 t² g(s, R s * t) dt` at `x`
  let δx : ℝ := min (x + 1) (1 - x) / 2
  have hδx_pos : 0 < δx := by
    have : 0 < min (x + 1) (1 - x) := lt_min (by linarith) (by linarith)
    positivity
  let sx : Set ℝ := Ioo (x - δx) (x + δx)
  have hsx_nhds : sx ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have hsx_sub : ∀ s ∈ sx, -1 + δx < s ∧ s < 1 - δx := fun s hs => by
    have h1 : δx ≤ (x + 1) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h2 : δx ≤ (1 - x) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    constructor <;> linarith [hs.1, hs.2]
  have hR_lb : ∀ s ∈ sx, Real.sqrt δx ≤ R s := fun s hs => by
    have ⟨h1, h2⟩ := hsx_sub s hs
    have h1s : δx ≤ 1 - s ^ 2 := by nlinarith [hδx_pos]
    exact Real.sqrt_le_sqrt h1s
  let B0 : ℝ := 1 + 3 / Real.sqrt δx
  have hR_deriv_bdd : ∀ s ∈ sx, |-s / R s| ≤ 1 / Real.sqrt δx := fun s hs => by
    have ⟨h1, h2⟩ := hsx_sub s hs
    have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hRs_pos : 0 < R s := lt_of_lt_of_le (Real.sqrt_pos.mpr hδx_pos) (hR_lb s hs)
    rw [abs_div, abs_neg, abs_of_pos hRs_pos]
    exact div_le_div₀ zero_le_one hs_abs (Real.sqrt_pos.mpr hδx_pos) (hR_lb s hs)
  let dxF : ℝ → ℝ → ℝ → ℝ → ℝ := fun s t α ψ =>
    d 0 (sph2 s (R s * t) α ψ) + (-s / R s * t) * drF s (R s * t) α ψ
  have hdxF_bdd : ∀ s ∈ sx, ∀ t ∈ Icc (0 : ℝ) 1, ∀ α ψ : ℝ, |dxF s t α ψ| ≤ B0 := by
    intro s hs t ht α ψ
    have htri := abs_add_le (d 0 (sph2 s (R s * t) α ψ)) ((-s / R s * t) * drF s (R s * t) α ψ)
    have h2 : |(-s / R s * t) * drF s (R s * t) α ψ| ≤ (1 / Real.sqrt δx) * 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1]
      have hst : |-s / R s| * t ≤ 1 / Real.sqrt δx := by
        calc |-s / R s| * t ≤ (1 / Real.sqrt δx) * 1 :=
              mul_le_mul (hR_deriv_bdd s hs) ht.2 ht.1 (by positivity)
          _ = 1 / Real.sqrt δx := mul_one _
      exact mul_le_mul hst (hdrF_bdd _ _ _ _) (abs_nonneg _) (by positivity)
    have h2' : |(-s / R s * t) * drF s (R s * t) α ψ| ≤ 3 / Real.sqrt δx := by
      linarith [show (1 / Real.sqrt δx) * 3 = 3 / Real.sqrt δx by ring]
    dsimp only [dxF, B0]
    linarith [hd_bdd 0 (sph2 s (R s * t) α ψ)]
  have hdxF_deriv : ∀ t α ψ : ℝ, ∀ s ∈ sx,
      HasDerivAt (fun u => F (sph2 u (R u * t) α ψ)) (dxF s t α ψ) s := by
    intro t α ψ s hs
    have ⟨h1, h2⟩ := hsx_sub s hs
    have hc : HasDerivAt (fun u => F (sph2 u (R u * t) α ψ))
        ((qdotCLM (fun k => d k (sph2 s (R s * t) α ψ)))
          ![1, (-s / R s * t) * Real.cos α,
            (-s / R s * t) * (Real.sin α * Real.cos ψ),
            (-s / R s * t) * (Real.sin α * Real.sin ψ)]) s :=
      (hF_deriv (sph2 s (R s * t) α ψ)).comp_hasDerivAt s
        (hasDerivAt_sph2_x_rad (by linarith) (by linarith))
    convert hc using 1
    simp only [qdotCLM_apply, qdot, dxF, drF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hg_s_deriv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ sx,
      HasDerivAt (fun u => g u (R u * t)) (gx s (R s * t) + (-s / R s * t) * gr s (R s * t)) s := by
    intro t ht s hs
    have hsx_open : sx ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
    have hinner : ∀ α : ℝ, ∀ u ∈ sx,
        HasDerivAt (fun v => ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 v (R v * t) α ψ))
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), dxF u t α ψ) u := by
      intro α u hu
      have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (a := (0 : ℝ)) (b := 2 * Real.pi) (x₀ := u) (s := sx) (μ := volume)
        (F := fun v ψ => F (sph2 v (R v * t) α ψ))
        (F' := fun v ψ => dxF v t α ψ)
        (bound := fun _ => B0)
        (isOpen_Ioo.mem_nhds hu)
        (Eventually.of_forall fun v =>
          (hF_cont.comp (continuous_sph2.comp (continuous_const.prodMk (continuous_const.prodMk
            (continuous_const.prodMk continuous_id))))).aestronglyMeasurable)
        ((hF_cont.comp (continuous_sph2.comp (continuous_const.prodMk (continuous_const.prodMk
          (continuous_const.prodMk continuous_id))))).intervalIntegrable _ _)
        (by
          have h1 : Continuous (fun ψ => d 0 (sph2 u (R u * t) α ψ)) :=
            (hd_cont 0).comp (continuous_sph2.comp (continuous_const.prodMk (continuous_const.prodMk
              (continuous_const.prodMk continuous_id))))
          have h2 : Continuous (fun ψ => drF u (R u * t) α ψ) :=
            hdrF_cont.comp (continuous_const.prodMk (continuous_const.prodMk
              (continuous_const.prodMk continuous_id)))
          exact (h1.add (continuous_const.mul h2)).aestronglyMeasurable)
        (Eventually.of_forall fun ψ _ v hv => by rw [Real.norm_eq_abs]; exact hdxF_bdd v hv t ht α ψ)
        intervalIntegrable_const
        (Eventually.of_forall fun ψ _ v hv => hdxF_deriv t α ψ v hv)
      exact h.2
    have houter := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (a := (0 : ℝ)) (b := Real.pi) (x₀ := s) (s := sx) (μ := volume)
      (F := fun v α => (∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 v (R v * t) α ψ)) * Real.sin α)
      (F' := fun v α => (∫ ψ in (0 : ℝ)..(2 * Real.pi), dxF v t α ψ) * Real.sin α)
      (bound := fun _ => B0 * (2 * Real.pi))
      hsx_open
      (Eventually.of_forall fun v => by
        have hj : Continuous (Function.uncurry fun (α : ℝ) (ψ : ℝ) => F (sph2 v (R v * t) α ψ)) :=
          hF_cont.comp (continuous_sph2.comp (continuous_const.prodMk (continuous_const.prodMk
            (continuous_fst.prodMk continuous_snd))))
        exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj 0 (2 * Real.pi)).mul
          Real.continuous_sin).aestronglyMeasurable)
      (by
        have hj : Continuous (Function.uncurry fun (α : ℝ) (ψ : ℝ) => F (sph2 s (R s * t) α ψ)) :=
          hF_cont.comp (continuous_sph2.comp (continuous_const.prodMk (continuous_const.prodMk
            (continuous_fst.prodMk continuous_snd))))
        exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj 0 (2 * Real.pi)).mul
          Real.continuous_sin).intervalIntegrable _ _)
      (by
        have hj : Continuous (Function.uncurry fun (α : ℝ) (ψ : ℝ) => dxF s t α ψ) := by
          have h1 : Continuous (Function.uncurry fun (α : ℝ) (ψ : ℝ) => d 0 (sph2 s (R s * t) α ψ)) :=
            (hd_cont 0).comp (continuous_sph2.comp (continuous_const.prodMk (continuous_const.prodMk
              (continuous_fst.prodMk continuous_snd))))
          have h2 : Continuous (Function.uncurry fun (α : ℝ) (ψ : ℝ) => drF s (R s * t) α ψ) :=
            hdrF_cont.comp (continuous_const.prodMk (continuous_const.prodMk
              (continuous_fst.prodMk continuous_snd)))
          exact h1.add (continuous_const.mul h2)
        exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj 0 (2 * Real.pi)).mul
          Real.continuous_sin).aestronglyMeasurable)
      (Eventually.of_forall fun α _ v hv => by
        rw [Real.norm_eq_abs, abs_mul]
        have hint_le : |∫ ψ in (0 : ℝ)..(2 * Real.pi), dxF v t α ψ| ≤ B0 * (2 * Real.pi) := by
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
            (b := 2 * Real.pi) (C := B0) (f := fun ψ => dxF v t α ψ)
            fun ψ _ => by rw [Real.norm_eq_abs]; exact hdxF_bdd v hv t ht α ψ
          rw [Real.norm_eq_abs, sub_zero, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)] at hnorm
          exact hnorm
        calc |∫ ψ in (0 : ℝ)..(2 * Real.pi), dxF v t α ψ| * |Real.sin α|
            ≤ (B0 * (2 * Real.pi)) * 1 :=
              mul_le_mul hint_le (Real.abs_sin_le_one α) (abs_nonneg _) (by positivity)
          _ = B0 * (2 * Real.pi) := mul_one _)
      intervalIntegrable_const
      (Eventually.of_forall fun α _ v hv => (hinner α v hv).mul_const (Real.sin α))
    have hsplit_eq : (∫ α in (0 : ℝ)..Real.pi,
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), dxF s t α ψ) * Real.sin α) =
        gx s (R s * t) + (-s / R s * t) * gr s (R s * t) := by
      have hα_cont1 : Continuous (fun α : ℝ =>
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), d 0 (sph2 s (R s * t) α ψ)) * Real.sin α) := by
        have hj : Continuous (Function.uncurry fun (α : ℝ) (ψ : ℝ) => d 0 (sph2 s (R s * t) α ψ)) :=
          (hd_cont 0).comp (continuous_sph2.comp (continuous_const.prodMk (continuous_const.prodMk
            (continuous_fst.prodMk continuous_snd))))
        exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj 0 (2 * Real.pi)).mul
          Real.continuous_sin
      have hα_cont2 : Continuous (fun α : ℝ =>
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), drF s (R s * t) α ψ) * Real.sin α) := by
        have hj : Continuous (Function.uncurry fun (α : ℝ) (ψ : ℝ) => drF s (R s * t) α ψ) :=
          hdrF_cont.comp (continuous_const.prodMk (continuous_const.prodMk
            (continuous_fst.prodMk continuous_snd)))
        exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj 0 (2 * Real.pi)).mul
          Real.continuous_sin
      have hpt : ∀ α : ℝ,
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), dxF s t α ψ) * Real.sin α =
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), d 0 (sph2 s (R s * t) α ψ)) * Real.sin α +
          (-s / R s * t) * ((∫ ψ in (0 : ℝ)..(2 * Real.pi), drF s (R s * t) α ψ) * Real.sin α) := by
        intro α
        have hi1 : IntervalIntegrable (fun ψ => d 0 (sph2 s (R s * t) α ψ)) volume 0 (2 * Real.pi) :=
          ((hd_cont 0).comp (continuous_sph2.comp (continuous_const.prodMk (continuous_const.prodMk
            (continuous_const.prodMk continuous_id))))).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun ψ => (-s / R s * t) * drF s (R s * t) α ψ) volume 0 (2 * Real.pi) :=
          (continuous_const.mul (hdrF_cont.comp (continuous_const.prodMk (continuous_const.prodMk
            (continuous_const.prodMk continuous_id))))).intervalIntegrable _ _
        change (∫ ψ in (0 : ℝ)..(2 * Real.pi), (d 0 (sph2 s (R s * t) α ψ) +
          (-s / R s * t) * drF s (R s * t) α ψ)) * Real.sin α = _
        rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
        ring
      have hcongr : (∫ α in (0 : ℝ)..Real.pi,
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), dxF s t α ψ) * Real.sin α) =
          ∫ α in (0 : ℝ)..Real.pi,
            ((∫ ψ in (0 : ℝ)..(2 * Real.pi), d 0 (sph2 s (R s * t) α ψ)) * Real.sin α +
             (-s / R s * t) * ((∫ ψ in (0 : ℝ)..(2 * Real.pi), drF s (R s * t) α ψ) * Real.sin α)) :=
        intervalIntegral.integral_congr fun α _ => hpt α
      have hi_a1 : IntervalIntegrable
          (fun α => (∫ ψ in (0 : ℝ)..(2 * Real.pi), d 0 (sph2 s (R s * t) α ψ)) * Real.sin α)
          volume 0 Real.pi := hα_cont1.intervalIntegrable _ _
      have hi_a2 : IntervalIntegrable
          (fun α => (-s / R s * t) * ((∫ ψ in (0 : ℝ)..(2 * Real.pi), drF s (R s * t) α ψ) * Real.sin α))
          volume 0 Real.pi := (continuous_const.mul hα_cont2).intervalIntegrable _ _
      rw [hcongr, intervalIntegral.integral_add hi_a1 hi_a2, intervalIntegral.integral_const_mul]
    rw [hsplit_eq] at houter
    exact houter.2
  -- Differentiate `N(s) = ∫_0^1 t² g(s, R s * t) dt` at `x`
  have hN_deriv : HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, t ^ 2 * g s (R s * t))
      (∫ t in (0 : ℝ)..1, t ^ 2 * (gx x (R x * t) + (-x / R x * t) * gr x (R x * t))) x := by
    have hcont_g : ∀ s : ℝ, Continuous (fun t : ℝ => t ^ 2 * g s (R s * t)) := fun s => by
      have hj1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (ψ : ℝ) => F (sph2 s (R s * p.1) p.2 ψ)) :=
        hF_cont.comp (continuous_sph2_apply continuous_const
          (continuous_const.mul (continuous_fst.comp continuous_fst))
          (continuous_snd.comp continuous_fst) continuous_snd)
      have hc1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hj1 0 (2 * Real.pi)
      have hj2 : Continuous (Function.uncurry fun (t : ℝ) (α : ℝ) =>
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 s (R s * t) α ψ)) * Real.sin α) :=
        hc1.mul (Real.continuous_sin.comp continuous_snd)
      have hc2 : Continuous (fun t : ℝ => g s (R s * t)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj2 0 Real.pi
      exact (continuous_id.pow 2).mul hc2
    have hcont_gx : Continuous (fun t : ℝ => gx x (R x * t)) := by
      have hj1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (ψ : ℝ) =>
          d 0 (sph2 x (R x * p.1) p.2 ψ)) :=
        (hd_cont 0).comp (continuous_sph2.comp (continuous_const.prodMk
          ((continuous_const.mul (continuous_fst.comp continuous_fst)).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
      have hc1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hj1 0 (2 * Real.pi)
      have hj2 : Continuous (Function.uncurry fun (t : ℝ) (α : ℝ) =>
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), d 0 (sph2 x (R x * t) α ψ)) * Real.sin α) :=
        hc1.mul (Real.continuous_sin.comp continuous_snd)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj2 0 Real.pi
    have hcont_gr : Continuous (fun t : ℝ => gr x (R x * t)) := by
      have hj1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (ψ : ℝ) =>
          drF x (R x * p.1) p.2 ψ) :=
        hdrF_cont.comp (continuous_const.prodMk
          ((continuous_const.mul (continuous_fst.comp continuous_fst)).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
      have hc1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hj1 0 (2 * Real.pi)
      have hj2 : Continuous (Function.uncurry fun (t : ℝ) (α : ℝ) =>
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), drF x (R x * t) α ψ) * Real.sin α) :=
        hc1.mul (Real.continuous_sin.comp continuous_snd)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj2 0 Real.pi
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (a := (0 : ℝ)) (b := 1) (x₀ := x) (s := sx) (μ := volume)
      (F := fun s t => t ^ 2 * g s (R s * t))
      (F' := fun s t => t ^ 2 * (gx s (R s * t) + (-s / R s * t) * gr s (R s * t)))
      (bound := fun _ => 2 * Real.pi ^ 2 * B0)
      hsx_nhds
      (Eventually.of_forall fun s => (hcont_g s).aestronglyMeasurable)
      ((hcont_g x).intervalIntegrable _ _)
      (((continuous_id.pow 2).mul (hcont_gx.add
        ((continuous_const.mul continuous_id).mul hcont_gr))).aestronglyMeasurable)
      (Eventually.of_forall fun t ht s hs => by
        rw [uIoc_of_le zero_le_one] at ht
        have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        have hgx_le : |gx s (R s * t)| ≤ 2 * Real.pi ^ 2 := by
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
            (b := Real.pi) (C := 2 * Real.pi)
            (f := fun α => (∫ ψ in (0 : ℝ)..(2 * Real.pi), d 0 (sph2 s (R s * t) α ψ)) * Real.sin α)
            fun α _ => by
              rw [Real.norm_eq_abs, abs_mul]
              have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
                (b := 2 * Real.pi) (C := (1 : ℝ)) (f := fun ψ => d 0 (sph2 s (R s * t) α ψ))
                fun ψ _ => by rw [Real.norm_eq_abs]; exact hd_bdd 0 _
              rw [Real.norm_eq_abs, sub_zero,
                abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity), one_mul] at hi
              calc |∫ ψ in (0 : ℝ)..(2 * Real.pi), d 0 (sph2 s (R s * t) α ψ)| * |Real.sin α|
                  ≤ (2 * Real.pi) * 1 := mul_le_mul hi (Real.abs_sin_le_one α) (abs_nonneg _) (by positivity)
                _ = 2 * Real.pi := mul_one _
          rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] at hnorm
          linarith
        have hgr_le : |gr s (R s * t)| ≤ 6 * Real.pi ^ 2 := by
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
            (b := Real.pi) (C := 6 * Real.pi)
            (f := fun α => (∫ ψ in (0 : ℝ)..(2 * Real.pi), drF s (R s * t) α ψ) * Real.sin α)
            fun α _ => by
              rw [Real.norm_eq_abs, abs_mul]
              have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
                (b := 2 * Real.pi) (C := (3 : ℝ)) (f := fun ψ => drF s (R s * t) α ψ)
                fun ψ _ => by rw [Real.norm_eq_abs]; exact hdrF_bdd _ _ _ _
              rw [Real.norm_eq_abs, sub_zero, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)] at hi
              calc |∫ ψ in (0 : ℝ)..(2 * Real.pi), drF s (R s * t) α ψ| * |Real.sin α|
                  ≤ (3 * (2 * Real.pi)) * 1 := mul_le_mul hi (Real.abs_sin_le_one α) (abs_nonneg _) (by positivity)
                _ = 6 * Real.pi := by ring
          rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] at hnorm
          linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg t)]
        have htri := abs_add_le (gx s (R s * t)) ((-s / R s * t) * gr s (R s * t))
        have hterm2 : |(-s / R s * t) * gr s (R s * t)| ≤ (1 / Real.sqrt δx) * (6 * Real.pi ^ 2) := by
          rw [abs_mul, abs_mul, abs_of_pos ht.1]
          have hst : |-s / R s| * t ≤ 1 / Real.sqrt δx := by
            calc |-s / R s| * t ≤ (1 / Real.sqrt δx) * 1 :=
                  mul_le_mul (hR_deriv_bdd s hs) ht.2 ht.1.le (by positivity)
              _ = 1 / Real.sqrt δx := mul_one _
          exact mul_le_mul hst hgr_le (abs_nonneg _) (by positivity)
        have hsum : |gx s (R s * t) + (-s / R s * t) * gr s (R s * t)| ≤ 2 * Real.pi ^ 2 * B0 := by
          have hrw : (1 / Real.sqrt δx) * (6 * Real.pi ^ 2) = 2 * Real.pi ^ 2 * (3 / Real.sqrt δx) := by ring
          dsimp only [B0]; linarith
        calc t ^ 2 * |gx s (R s * t) + (-s / R s * t) * gr s (R s * t)|
            ≤ 1 * (2 * Real.pi ^ 2 * B0) :=
              mul_le_mul ht2 hsum (abs_nonneg _) zero_le_one
          _ = 2 * Real.pi ^ 2 * B0 := one_mul _)
      intervalIntegrable_const
      (Eventually.of_forall fun t ht s hs => by
        rw [uIoc_of_le zero_le_one] at ht
        exact (hg_s_deriv t ⟨ht.1.le, ht.2⟩ s hs).const_mul (t ^ 2))
    exact h.2
  -- Step 4: Combine `M' = (R³ N)'` using `ht_ibp` and `hasDerivAt_one_sub_sq_mul_sqrt`
  have hR3_deriv : HasDerivAt (fun s => R s ^ 3) (-(3 * x * R x)) x := by
    have h1 := hasDerivAt_one_sub_sq_mul_sqrt hx1 hx2
    have hcongr : ∀ᶠ s in 𝓝 x, R s ^ 3 = (1 - s ^ 2) * Real.sqrt (1 - s ^ 2) := by
      filter_upwards [hsx_nhds] with s hs
      have ⟨h1s, h2s⟩ := hsx_sub s hs
      have hnn : 0 ≤ 1 - s ^ 2 := by nlinarith [hδx_pos]
      dsimp only [R]; rw [pow_succ, Real.sq_sqrt hnn]
    exact h1.congr_of_eventuallyEq hcongr
  have hM_deriv_raw := hR3_deriv.mul hN_deriv
  -- Simplify `M'(x) = R(x)³ ∫_0^1 t² gx - x R(x) g(x, R(x))`
  have hM_deriv : HasDerivAt M
      (R x ^ 3 * (∫ t in (0 : ℝ)..1, t ^ 2 * gx x (R x * t)) - x * R x * g x (R x)) x := by
    convert hM_deriv_raw using 1
    have hcgx : Continuous (fun t : ℝ => t ^ 2 * gx x (R x * t)) := by
      have hj1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (ψ : ℝ) =>
          d 0 (sph2 x (R x * p.1) p.2 ψ)) :=
        (hd_cont 0).comp (continuous_sph2.comp (continuous_const.prodMk
          ((continuous_const.mul (continuous_fst.comp continuous_fst)).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
      have hc1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hj1 0 (2 * Real.pi)
      have hj2 : Continuous (Function.uncurry fun (t : ℝ) (α : ℝ) =>
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), d 0 (sph2 x (R x * t) α ψ)) * Real.sin α) :=
        hc1.mul (Real.continuous_sin.comp continuous_snd)
      exact (continuous_id.pow 2).mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj2 0 Real.pi)
    have hcgr : Continuous (fun t : ℝ => t ^ 3 * R x * gr x (R x * t)) := by
      have hj1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (ψ : ℝ) =>
          drF x (R x * p.1) p.2 ψ) :=
        hdrF_cont.comp (continuous_const.prodMk
          ((continuous_const.mul (continuous_fst.comp continuous_fst)).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
      have hc1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hj1 0 (2 * Real.pi)
      have hj2 : Continuous (Function.uncurry fun (t : ℝ) (α : ℝ) =>
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), drF x (R x * t) α ψ) * Real.sin α) :=
        hc1.mul (Real.continuous_sin.comp continuous_snd)
      exact ((continuous_id.pow 3).mul continuous_const).mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj2 0 Real.pi)
    have hcg : Continuous (fun t : ℝ => 3 * t ^ 2 * g x (R x * t)) := by
      have hj1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (ψ : ℝ) =>
          F (sph2 x (R x * p.1) p.2 ψ)) :=
        hF_cont.comp (continuous_sph2.comp (continuous_const.prodMk
          ((continuous_const.mul (continuous_fst.comp continuous_fst)).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
      have hc1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hj1 0 (2 * Real.pi)
      have hj2 : Continuous (Function.uncurry fun (t : ℝ) (α : ℝ) =>
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 x (R x * t) α ψ)) * Real.sin α) :=
        hc1.mul (Real.continuous_sin.comp continuous_snd)
      exact (continuous_const.mul (continuous_id.pow 2)).mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj2 0 Real.pi)
    have hsplitN : (∫ t in (0 : ℝ)..1, t ^ 2 * (gx x (R x * t) + (-x / R x * t) * gr x (R x * t))) =
        (∫ t in (0 : ℝ)..1, t ^ 2 * gx x (R x * t)) +
        (-x / R x ^ 2) * (∫ t in (0 : ℝ)..1, t ^ 3 * R x * gr x (R x * t)) := by
      have hi_r : IntervalIntegrable (fun t => (-x / R x ^ 2) * (t ^ 3 * R x * gr x (R x * t))) volume 0 1 :=
        (continuous_const.mul hcgr).intervalIntegrable _ _
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hcgx.intervalIntegrable _ _) hi_r]
      apply intervalIntegral.integral_congr; intro t _
      field_simp [hRx_pos.ne']
    have hibp_split : 3 * (∫ t in (0 : ℝ)..1, t ^ 2 * g x (R x * t)) +
        (∫ t in (0 : ℝ)..1, t ^ 3 * R x * gr x (R x * t)) = g x (R x) := by
      rw [← ht_ibp, intervalIntegral.integral_add (hcg.intervalIntegrable _ _) (hcgr.intervalIntegrable _ _)]
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro t _; ring
    rw [hsplitN]
    set Igx := ∫ t in (0 : ℝ)..1, t ^ 2 * gx x (R x * t)
    set Igr := ∫ t in (0 : ℝ)..1, t ^ 3 * R x * gr x (R x * t)
    set Ig := ∫ t in (0 : ℝ)..1, t ^ 2 * g x (R x * t)
    have halg : -(3 * x * R x) * Ig + R x ^ 3 * (Igx + -x / R x ^ 2 * Igr) =
        R x ^ 3 * Igx - x * R x * (3 * Ig + Igr) := by
      field_simp [hRx_pos.ne']; ring
    rw [halg, hibp_split]
  -- Step 5: Product rule `(a * M)' = a' M + a M'` using `a' = -3 b` and `a x + b (1 - x²) = (x - m) e^{κx}`
  have hprod := (su2Beckmann_div_free (κ := κ) hx1 hx2).1.mul hM_deriv
  convert hprod using 1
  -- Express `ball3UnitIntegral x (∇F · J_0)` in terms of `Igx` and `Igr`
  have hball_split : ball3UnitIntegral x (fun p => d 0 p * su2BeckmannA κ x +
        (d 1 p * p 1 + d 2 p * p 2 + d 3 p * p 3) * su2BeckmannB κ x) =
      su2BeckmannA κ x * (R x ^ 3 * ∫ t in (0 : ℝ)..1, t ^ 2 * gx x (R x * t)) +
      su2BeckmannB κ x * (R x ^ 3 * ∫ t in (0 : ℝ)..1, t ^ 3 * R x * gr x (R x * t)) := by
    have hcontA : Continuous (fun p : Fin 4 → ℝ => d 0 p * su2BeckmannA κ x) :=
      (hd_cont 0).mul continuous_const
    have hcontB : Continuous (fun p : Fin 4 → ℝ =>
        (d 1 p * p 1 + d 2 p * p 2 + d 3 p * p 3) * su2BeckmannB κ x) :=
      ((((hd_cont 1).mul (continuous_apply 1)).add ((hd_cont 2).mul (continuous_apply 2))).add
        ((hd_cont 3).mul (continuous_apply 3))).mul continuous_const
    rw [ball3UnitIntegral_add x hcontA hcontB]
    have hpartA : ball3UnitIntegral x (fun p => d 0 p * su2BeckmannA κ x) =
        su2BeckmannA κ x * (R x ^ 3 * ∫ t in (0 : ℝ)..1, t ^ 2 * gx x (R x * t)) := by
      have hcomm : (fun p : Fin 4 → ℝ => d 0 p * su2BeckmannA κ x) =
          fun p => su2BeckmannA κ x * d 0 p := funext fun p => mul_comm _ _
      rw [hcomm, ball3UnitIntegral_const_mul]
      unfold ball3UnitIntegral
      congr 2
      apply intervalIntegral.integral_congr; intro t _; dsimp only [gx, R]; ring
    have hpartB : ball3UnitIntegral x (fun p =>
          (d 1 p * p 1 + d 2 p * p 2 + d 3 p * p 3) * su2BeckmannB κ x) =
        su2BeckmannB κ x * (R x ^ 3 * ∫ t in (0 : ℝ)..1, t ^ 3 * R x * gr x (R x * t)) := by
      have hcomm : (fun p : Fin 4 → ℝ => (d 1 p * p 1 + d 2 p * p 2 + d 3 p * p 3) * su2BeckmannB κ x) =
          fun p => su2BeckmannB κ x * (d 1 p * p 1 + d 2 p * p 2 + d 3 p * p 3) :=
        funext fun p => mul_comm _ _
      rw [hcomm, ball3UnitIntegral_const_mul]
      unfold ball3UnitIntegral
      congr 2
      apply intervalIntegral.integral_congr; intro t _
      have hpt : (∫ α in (0 : ℝ)..Real.pi,
          (∫ ψ in (0 : ℝ)..(2 * Real.pi),
            (d 1 (sph2 x (R x * t) α ψ) * (sph2 x (R x * t) α ψ) 1 +
             d 2 (sph2 x (R x * t) α ψ) * (sph2 x (R x * t) α ψ) 2 +
             d 3 (sph2 x (R x * t) α ψ) * (sph2 x (R x * t) α ψ) 3)) * Real.sin α) =
          (R x * t) * gr x (R x * t) := by
        dsimp only [gr]
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr; intro α _
        dsimp only
        rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
        congr 1
        apply intervalIntegral.integral_congr; intro ψ _
        simp only [sph2, drF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      change (∫ α in (0 : ℝ)..Real.pi,
          (∫ ψ in (0 : ℝ)..(2 * Real.pi),
            (d 1 (sph2 x (R x * t) α ψ) * (sph2 x (R x * t) α ψ) 1 +
             d 2 (sph2 x (R x * t) α ψ) * (sph2 x (R x * t) α ψ) 2 +
             d 3 (sph2 x (R x * t) α ψ) * (sph2 x (R x * t) α ψ) 3)) * Real.sin α) * t ^ 2 = _
      rw [hpt]; ring
    rw [hpartA, hpartB]
  rw [hball_split]
  have hibp_split2 : R x ^ 3 * (∫ t in (0 : ℝ)..1, t ^ 3 * R x * gr x (R x * t)) =
      R x ^ 3 * g x (R x) - 3 * M x := by
    have hcg : Continuous (fun t : ℝ => 3 * t ^ 2 * g x (R x * t)) := by
      have hj1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (ψ : ℝ) => F (sph2 x (R x * p.1) p.2 ψ)) :=
        hF_cont.comp (continuous_sph2.comp (continuous_const.prodMk
          ((continuous_const.mul (continuous_fst.comp continuous_fst)).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
      have hc1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hj1 0 (2 * Real.pi)
      have hj2 : Continuous (Function.uncurry fun (t : ℝ) (α : ℝ) =>
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 x (R x * t) α ψ)) * Real.sin α) :=
        hc1.mul (Real.continuous_sin.comp continuous_snd)
      exact (continuous_const.mul (continuous_id.pow 2)).mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj2 0 Real.pi)
    have hcgr : Continuous (fun t : ℝ => t ^ 3 * R x * gr x (R x * t)) := by
      have hj1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (ψ : ℝ) => drF x (R x * p.1) p.2 ψ) :=
        hdrF_cont.comp (continuous_const.prodMk
          ((continuous_const.mul (continuous_fst.comp continuous_fst)).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
      have hc1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hj1 0 (2 * Real.pi)
      have hj2 : Continuous (Function.uncurry fun (t : ℝ) (α : ℝ) =>
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), drF x (R x * t) α ψ) * Real.sin α) :=
        hc1.mul (Real.continuous_sin.comp continuous_snd)
      exact ((continuous_id.pow 3).mul continuous_const).mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj2 0 Real.pi)
    have h1 : 3 * (∫ t in (0 : ℝ)..1, t ^ 2 * g x (R x * t)) +
        (∫ t in (0 : ℝ)..1, t ^ 3 * R x * gr x (R x * t)) = g x (R x) := by
      rw [← ht_ibp, intervalIntegral.integral_add (hcg.intervalIntegrable _ _) (hcgr.intervalIntegrable _ _)]
      congr 1; rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro t _; ring
    dsimp only [M, R]
    linear_combination R x ^ 3 * h1
  rw [hibp_split2]
  have hb_flux : su2BeckmannA κ x * x + su2BeckmannB κ x * (1 - x ^ 2) =
      (x - su2MeanCos κ) * Real.exp (κ * x) := by
    unfold su2BeckmannB
    field_simp [h1x_pos.ne']; ring
  have hR3_eq : R x ^ 3 = (1 - x ^ 2) * R x := by rw [pow_succ, hRx_sq]
  dsimp only [R] at hb_flux hR3_eq ⊢
  linear_combination (Real.sqrt (1 - x ^ 2) * g x (Real.sqrt (1 - x ^ 2))) * hb_flux +
    su2BeckmannB κ x * g x (Real.sqrt (1 - x ^ 2)) * hR3_eq

/-- **Exact Transverse `B⁴` Beckmann Identity on `(-1, 1)`**:
Pointwise on `x ∈ (-1, 1)`, `ball3UnitIntegral x (∂₁F · e^{κx})` equals the exact `S²`-slice
transverse surface flux `e^{κx} √(1 - x²) ∫_0^π ∫_0^{2π} F(sph2 x R α ψ) (R cos α) sin α`. -/
lemma ball3UnitIntegral_beckmann_transverse {κ : ℝ} {F : (Fin 4 → ℝ) → ℝ}
    {d : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hF_lip : ∀ x y : Fin 4 → ℝ, |F x - F y| ≤ qnorm (x - y))
    (hd_cont : ∀ k : Fin 4, Continuous (d k))
    (hF_deriv : ∀ x : Fin 4 → ℝ, HasFDerivAt F (qdotCLM (fun k => d k x)) x)
    {x : ℝ} (_hx1 : -1 < x) (_hx2 : x < 1) :
    ball3UnitIntegral x (fun p => d 1 p * Real.exp (κ * x)) =
      Real.exp (κ * x) * Real.sqrt (1 - x ^ 2) *
        ∫ α in (0 : ℝ)..Real.pi,
          (∫ ψ in (0 : ℝ)..(2 * Real.pi),
            F (sph2 x (Real.sqrt (1 - x ^ 2)) α ψ) * (Real.sqrt (1 - x ^ 2) * Real.cos α)) *
            Real.sin α := by
  have hF_cont : Continuous F := continuous_of_qnorm_lip hF_lip
  set R : ℝ := Real.sqrt (1 - x ^ 2)
  have hcomm : (fun p : Fin 4 → ℝ => d 1 p * Real.exp (κ * x)) =
      fun p => Real.exp (κ * x) * d 1 p := funext fun p => mul_comm _ _
  rw [hcomm, ball3UnitIntegral_const_mul]
  unfold ball3UnitIntegral
  change Real.exp (κ * x) * (R ^ 3 * ∫ t in (0 : ℝ)..1,
    (∫ α in (0 : ℝ)..Real.pi,
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), d 1 (sph2 x (R * t) α ψ)) * Real.sin α) * t ^ 2) = _
  -- For each fixed `ψ`, prove the 2D `(t, α)` spherical divergence identity
  have hpsi_id : ∀ ψ : ℝ,
      R * (∫ t in (0 : ℝ)..1,
        (∫ α in (0 : ℝ)..Real.pi, d 1 (sph2 x (R * t) α ψ) * Real.sin α * t ^ 2)) =
      ∫ α in (0 : ℝ)..Real.pi, F (sph2 x R α ψ) * Real.cos α * Real.sin α := by
    intro ψ
    let G : ℝ → ℝ → ℝ := fun t α => F (sph2 x (R * t) α ψ)
    let dr_p : ℝ → ℝ → ℝ := fun t α =>
      R * (d 1 (sph2 x (R * t) α ψ) * Real.cos α +
        d 2 (sph2 x (R * t) α ψ) * (Real.sin α * Real.cos ψ) +
        d 3 (sph2 x (R * t) α ψ) * (Real.sin α * Real.sin ψ))
    let dα_p : ℝ → ℝ → ℝ := fun t α =>
      R * t * (-(d 1 (sph2 x (R * t) α ψ) * Real.sin α) +
        d 2 (sph2 x (R * t) α ψ) * (Real.cos α * Real.cos ψ) +
        d 3 (sph2 x (R * t) α ψ) * (Real.cos α * Real.sin ψ))
    let A : ℝ → ℝ → ℝ := fun t α =>
      dr_p t α * (t ^ 2 * Real.cos α * Real.sin α) + G t α * (2 * t * Real.cos α * Real.sin α)
    let B : ℝ → ℝ → ℝ := fun t α =>
      dα_p t α * (t * Real.sin α ^ 2) + G t α * (2 * t * Real.sin α * Real.cos α)
    have hA_cont : Continuous (Function.uncurry A) := by
      have hsp_c : Continuous (fun p : ℝ × ℝ => sph2 x (R * p.1) p.2 ψ) :=
        continuous_sph2_apply continuous_const (continuous_const.mul continuous_fst)
          continuous_snd continuous_const
      have hG : Continuous (Function.uncurry G) := hF_cont.comp hsp_c
      have hdr : Continuous (Function.uncurry dr_p) := by
        have h1 : Continuous (fun p : ℝ × ℝ => d 1 (sph2 x (R * p.1) p.2 ψ) * Real.cos p.2) :=
          ((hd_cont 1).comp hsp_c).mul (Real.continuous_cos.comp continuous_snd)
        have h2 : Continuous (fun p : ℝ × ℝ => d 2 (sph2 x (R * p.1) p.2 ψ) * (Real.sin p.2 * Real.cos ψ)) :=
          ((hd_cont 2).comp hsp_c).mul ((Real.continuous_sin.comp continuous_snd).mul continuous_const)
        have h3 : Continuous (fun p : ℝ × ℝ => d 3 (sph2 x (R * p.1) p.2 ψ) * (Real.sin p.2 * Real.sin ψ)) :=
          ((hd_cont 3).comp hsp_c).mul ((Real.continuous_sin.comp continuous_snd).mul continuous_const)
        exact continuous_const.mul ((h1.add h2).add h3)
      exact (hdr.mul (((continuous_fst.pow 2).mul (Real.continuous_cos.comp continuous_snd)).mul
        (Real.continuous_sin.comp continuous_snd))).add
        (hG.mul (((continuous_const.mul continuous_fst).mul (Real.continuous_cos.comp continuous_snd)).mul
        (Real.continuous_sin.comp continuous_snd)))
    have hB_cont : Continuous (Function.uncurry B) := by
      have hsp_c : Continuous (fun p : ℝ × ℝ => sph2 x (R * p.1) p.2 ψ) :=
        continuous_sph2_apply continuous_const (continuous_const.mul continuous_fst)
          continuous_snd continuous_const
      have hG : Continuous (Function.uncurry G) := hF_cont.comp hsp_c
      have hdα : Continuous (Function.uncurry dα_p) := by
        have h1 : Continuous (fun p : ℝ × ℝ => -(d 1 (sph2 x (R * p.1) p.2 ψ) * Real.sin p.2)) :=
          (((hd_cont 1).comp hsp_c).mul (Real.continuous_sin.comp continuous_snd)).neg
        have h2 : Continuous (fun p : ℝ × ℝ => d 2 (sph2 x (R * p.1) p.2 ψ) * (Real.cos p.2 * Real.cos ψ)) :=
          ((hd_cont 2).comp hsp_c).mul ((Real.continuous_cos.comp continuous_snd).mul continuous_const)
        have h3 : Continuous (fun p : ℝ × ℝ => d 3 (sph2 x (R * p.1) p.2 ψ) * (Real.cos p.2 * Real.sin ψ)) :=
          ((hd_cont 3).comp hsp_c).mul ((Real.continuous_cos.comp continuous_snd).mul continuous_const)
        exact (continuous_const.mul continuous_fst).mul ((h1.add h2).add h3)
      exact (hdα.mul (continuous_fst.mul ((Real.continuous_sin.comp continuous_snd).pow 2))).add
        (hG.mul (((continuous_const.mul continuous_fst).mul (Real.continuous_sin.comp continuous_snd)).mul
        (Real.continuous_cos.comp continuous_snd)))
    have hsub_pt : ∀ t α : ℝ,
        R * (d 1 (sph2 x (R * t) α ψ) * Real.sin α * t ^ 2) = A t α - B t α := by
      intro t α
      have hsc := Real.sin_sq_add_cos_sq α
      dsimp only [A, B, dr_p, dα_p]
      linear_combination -(R * d 1 (sph2 x (R * t) α ψ) * t ^ 2 * Real.sin α) * hsc
    have hA_int : ∀ α : ℝ, ∫ t in (0 : ℝ)..1, A t α = F (sph2 x R α ψ) * Real.cos α * Real.sin α := by
      intro α
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s => G s α * (s ^ 2 * Real.cos α * Real.sin α)) (A t α) t := by
        intro t _
        have hsp : HasDerivAt (fun s => sph2 x (R * s) α ψ)
            ![0, R * Real.cos α, R * (Real.sin α * Real.cos ψ), R * (Real.sin α * Real.sin ψ)] t := by
          rw [hasDerivAt_pi]
          intro k
          fin_cases k
          · change HasDerivAt (fun _ => x) 0 t; exact hasDerivAt_const t x
          · change HasDerivAt (fun s => R * s * Real.cos α) (R * Real.cos α) t
            simpa using ((hasDerivAt_id' t).const_mul R).mul_const (Real.cos α)
          · change HasDerivAt (fun s => R * s * Real.sin α * Real.cos ψ) (R * (Real.sin α * Real.cos ψ)) t
            have h := (((hasDerivAt_id' t).const_mul R).mul_const (Real.sin α)).mul_const (Real.cos ψ)
            convert h using 1; ring
          · change HasDerivAt (fun s => R * s * Real.sin α * Real.sin ψ) (R * (Real.sin α * Real.sin ψ)) t
            have h := (((hasDerivAt_id' t).const_mul R).mul_const (Real.sin α)).mul_const (Real.sin ψ)
            convert h using 1; ring
        have hG_d : HasDerivAt (fun s => G s α) (dr_p t α) t := by
          have hc : HasDerivAt (fun s => G s α)
              ((qdotCLM (fun k => d k (sph2 x (R * t) α ψ)))
                ![0, R * Real.cos α, R * (Real.sin α * Real.cos ψ), R * (Real.sin α * Real.sin ψ)]) t :=
            (hF_deriv (sph2 x (R * t) α ψ)).comp_hasDerivAt t hsp
          convert hc using 1
          simp only [qdotCLM_apply, qdot, dr_p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring
        have hpoly : HasDerivAt (fun s : ℝ => s ^ 2 * Real.cos α * Real.sin α)
            (2 * t * Real.cos α * Real.sin α) t := by
          have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
            convert (hasDerivAt_id' t).pow 2 using 1; ring
          exact (hp.mul_const _).mul_const _
        exact hG_d.mul hpoly
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((hA_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
      simp [G]; ring
    have hB_int : ∀ t : ℝ, ∫ α in (0 : ℝ)..Real.pi, B t α = 0 := by
      intro t
      have hderiv : ∀ α ∈ uIcc (0 : ℝ) Real.pi,
          HasDerivAt (fun β => G t β * (t * Real.sin β ^ 2)) (B t α) α := by
        intro α _
        have hG_d : HasDerivAt (fun β => G t β) (dα_p t α) α := by
          have hc : HasDerivAt (fun β => G t β)
              ((qdotCLM (fun k => d k (sph2 x (R * t) α ψ)))
                ![0, -(R * t * Real.sin α), R * t * Real.cos α * Real.cos ψ, R * t * Real.cos α * Real.sin ψ]) α :=
            (hF_deriv (sph2 x (R * t) α ψ)).comp_hasDerivAt α (hasDerivAt_sph2_alpha x (R * t) α ψ)
          convert hc using 1
          simp only [qdotCLM_apply, qdot, dα_p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring
        have htrig : HasDerivAt (fun β => t * Real.sin β ^ 2) (2 * t * Real.sin α * Real.cos α) α := by
          have hs := ((Real.hasDerivAt_sin α).pow 2).const_mul t
          convert hs using 1; ring
        exact hG_d.mul htrig
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((hB_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
      simp [Real.sin_pi, Real.sin_zero]
    rw [← intervalIntegral.integral_const_mul]
    have hrew : (∫ t in (0 : ℝ)..1,
        R * ∫ α in (0 : ℝ)..Real.pi, d 1 (sph2 x (R * t) α ψ) * Real.sin α * t ^ 2) =
        ∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, (A t α - B t α) := by
      apply intervalIntegral.integral_congr; intro t _
      dsimp only
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro α _
      exact hsub_pt t α
    rw [hrew]
    have hsplit_t : (∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, (A t α - B t α)) =
        (∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, A t α) -
        (∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, B t α) := by
      have hAi : Continuous (fun t => ∫ α in (0 : ℝ)..Real.pi, A t α) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hA_cont 0 Real.pi
      have hBi : Continuous (fun t => ∫ α in (0 : ℝ)..Real.pi, B t α) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hB_cont 0 Real.pi
      rw [← intervalIntegral.integral_sub (hAi.intervalIntegrable _ _) (hBi.intervalIntegrable _ _)]
      apply intervalIntegral.integral_congr; intro t _
      exact intervalIntegral.integral_sub
        ((hA_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        ((hB_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    rw [hsplit_t, intervalIntegral_swap_cont hA_cont 0 1 0 Real.pi]
    simp_rw [hA_int, hB_int, intervalIntegral.integral_zero, sub_zero]
  -- Swap `ψ` out of `(t, α)`, apply `hpsi_id`, and swap `ψ` back inside `α`
  have hswap1 : (∫ t in (0 : ℝ)..1,
      (∫ α in (0 : ℝ)..Real.pi,
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), d 1 (sph2 x (R * t) α ψ)) * Real.sin α) * t ^ 2) =
      ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        ∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, d 1 (sph2 x (R * t) α ψ) * Real.sin α * t ^ 2 := by
    have hstep1 : ∀ t : ℝ,
        (∫ α in (0 : ℝ)..Real.pi,
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), d 1 (sph2 x (R * t) α ψ)) * Real.sin α) * t ^ 2 =
        ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          ∫ α in (0 : ℝ)..Real.pi, d 1 (sph2 x (R * t) α ψ) * Real.sin α * t ^ 2 := by
      intro t
      have hpull : (∫ α in (0 : ℝ)..Real.pi,
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), d 1 (sph2 x (R * t) α ψ)) * Real.sin α) * t ^ 2 =
          ∫ α in (0 : ℝ)..Real.pi,
            ∫ ψ in (0 : ℝ)..(2 * Real.pi), d 1 (sph2 x (R * t) α ψ) * Real.sin α * t ^ 2 := by
        rw [← intervalIntegral.integral_mul_const]
        apply intervalIntegral.integral_congr; intro α _
        dsimp only
        rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
      rw [hpull]
      refine intervalIntegral_swap_cont ?_ 0 Real.pi 0 (2 * Real.pi)
      have hc : Continuous (fun p : ℝ × ℝ => d 1 (sph2 x (R * t) p.1 p.2)) :=
        (hd_cont 1).comp (continuous_sph2_apply continuous_const continuous_const continuous_fst continuous_snd)
      exact (hc.mul (Real.continuous_sin.comp continuous_fst)).mul continuous_const
    simp_rw [hstep1]
    refine intervalIntegral_swap_cont ?_ 0 1 0 (2 * Real.pi)
    have hj : Continuous (Function.uncurry fun (p : ℝ × ℝ) (α : ℝ) =>
        d 1 (sph2 x (R * p.1) α p.2) * Real.sin α * p.1 ^ 2) := by
      have hc : Continuous (fun p : (ℝ × ℝ) × ℝ => d 1 (sph2 x (R * p.1.1) p.2 p.1.2)) :=
        (hd_cont 1).comp (continuous_sph2_apply continuous_const
          (continuous_const.mul (continuous_fst.comp continuous_fst))
          continuous_snd (continuous_snd.comp continuous_fst))
      exact (hc.mul (Real.continuous_sin.comp continuous_snd)).mul
        ((continuous_fst.comp continuous_fst).pow 2)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj 0 Real.pi
  have hswap2 : (∫ ψ in (0 : ℝ)..(2 * Real.pi),
      ∫ α in (0 : ℝ)..Real.pi, F (sph2 x R α ψ) * Real.cos α * Real.sin α) =
      ∫ α in (0 : ℝ)..Real.pi,
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 x R α ψ) * Real.cos α) * Real.sin α := by
    have hsw := intervalIntegral_swap_cont (a := (0 : ℝ)) (b := 2 * Real.pi) (c := (0 : ℝ)) (d := Real.pi)
      (F := fun ψ α => F (sph2 x R α ψ) * Real.cos α * Real.sin α) (by
        have hc : Continuous (fun p : ℝ × ℝ => F (sph2 x R p.2 p.1)) :=
          hF_cont.comp (continuous_sph2_apply continuous_const continuous_const continuous_snd continuous_fst)
        exact (hc.mul (Real.continuous_cos.comp continuous_snd)).mul
          (Real.continuous_sin.comp continuous_snd))
    rw [hsw]
    apply intervalIntegral.integral_congr; intro α _
    dsimp only
    rw [intervalIntegral.integral_mul_const]
  rw [hswap1]
  have hR3 : Real.exp (κ * x) * (R ^ 3 * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      ∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, d 1 (sph2 x (R * t) α ψ) * Real.sin α * t ^ 2) =
      Real.exp (κ * x) * R ^ 2 * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        R * (∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi,
          d 1 (sph2 x (R * t) α ψ) * Real.sin α * t ^ 2) := by
    rw [intervalIntegral.integral_const_mul]; ring
  rw [hR3]
  simp_rw [hpsi_id]
  rw [hswap2]
  have hR_pull : Real.exp (κ * x) * R ^ 2 *
      (∫ α in (0 : ℝ)..Real.pi,
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 x R α ψ) * Real.cos α) * Real.sin α) =
      Real.exp (κ * x) * R *
        ∫ α in (0 : ℝ)..Real.pi,
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 x R α ψ) * (R * Real.cos α)) * Real.sin α := by
    have hinner_eq : ∀ α : ℝ,
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 x R α ψ) * (R * Real.cos α)) * Real.sin α =
        R * ((∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 x R α ψ) * Real.cos α) * Real.sin α) := by
      intro α
      have h1 : (fun ψ => F (sph2 x R α ψ) * (R * Real.cos α)) =
          fun ψ => R * (F (sph2 x R α ψ) * Real.cos α) := funext fun ψ => by ring
      rw [h1, intervalIntegral.integral_const_mul]; ring
    simp_rw [hinner_eq, intervalIntegral.integral_const_mul]; ring
  exact hR_pull

/-- Helper: `su2Q x m (su2TildeA κ x) * √(1 - x²) * e^{κx}` is `IntervalIntegrable` on `[-1, 1]`. -/
lemma intervalIntegrable_su2Q_weight {κ : ℝ} (hκ : 0 < κ) :
    IntervalIntegrable
      (fun x => su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))
      volume (-1) 1 := by
  have hA_cont : Continuous (su2StreamA κ) := by
    have hderiv : ∀ t : ℝ, HasDerivAt (su2StreamA κ)
        (-(3 * Real.sqrt (1 - t ^ 2) * (t - su2MeanCos κ) * Real.exp (κ * t))) t := by
      intro t
      let f : ℝ → ℝ := fun u => Real.sqrt (1 - u ^ 2) * (u - su2MeanCos κ) * Real.exp (κ * u)
      have hf_cont : Continuous f := by fun_prop
      have h0 : HasDerivAt (fun u : ℝ => ∫ s in (1 : ℝ)..u, f s) (f t) t :=
        intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable _ _)
          (hf_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hf_cont.continuousAt
      have hsymm : su2StreamA κ = fun u : ℝ => (-3) * ∫ s in (1 : ℝ)..u, f s := by
        funext u; unfold su2StreamA; rw [intervalIntegral.integral_symm 1 u]; ring
      rw [hsymm]; convert h0.const_mul (-3) using 1; dsimp only [f]; ring
    exact continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hT_cont : ContinuousOn (su2TildeA κ) (Ioo (-1 : ℝ) 1) := by
    unfold su2TildeA
    refine ContinuousOn.div ((by fun_prop : Continuous _).mul hA_cont).continuousOn
      (by fun_prop : Continuous _).continuousOn fun x hx => ?_
    have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    exact (mul_pos h1 (Real.sqrt_pos.mpr h1)).ne'
  have hf_cont : ContinuousOn
      (fun x => su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))
      (Ioo (-1 : ℝ) 1) := by
    unfold su2Q
    exact ((((hT_cont.pow 2).sub (((by fun_prop : Continuous _).continuousOn).mul hT_cont)).add
      (by fun_prop : Continuous _).continuousOn).mul (by fun_prop : Continuous _).continuousOn).mul
      (by fun_prop : Continuous _).continuousOn
  have hmeas : AEStronglyMeasurable
      (fun x => su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))
      (volume.restrict (uIoc (-1 : ℝ) 1)) := by
    have hae : volume.restrict (uIoc (-1 : ℝ) 1) = volume.restrict (Ioo (-1 : ℝ) 1) := by
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    rw [hae]
    exact hf_cont.aestronglyMeasurable measurableSet_Ioo
  obtain ⟨hm_pos, hm_lt1⟩ := su2MeanCos_pos_and_lt_one hκ
  refine (intervalIntegrable_const (c := 16 * Real.exp κ)).mono_fun hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · simp [mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (Real.exp_pos κ).le]
  · have hT := su2TildeA_enclosure hκ hx.1 hx_lt
    have hT_abs : |su2TildeA κ x| ≤ 2 := abs_le.mpr ⟨by nlinarith [hx.1, hx_lt], by nlinarith [hx.1, hx_lt]⟩
    have hxm_abs : |x - su2MeanCos κ| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx_lt]⟩
    have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx_lt.le⟩
    have hQ_nn : 0 ≤ su2Q x (su2MeanCos κ) (su2TildeA κ x) := by
      unfold su2Q
      have hid : su2TildeA κ x ^ 2 - 2 * x * (x - su2MeanCos κ) * su2TildeA κ x + (x - su2MeanCos κ) ^ 2 =
          (su2TildeA κ x - x * (x - su2MeanCos κ)) ^ 2 + (1 - x ^ 2) * (x - su2MeanCos κ) ^ 2 := by ring
      have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx_lt]
      rw [hid]
      exact add_nonneg (sq_nonneg _) (mul_nonneg h1x (sq_nonneg _))
    have hQ_le : su2Q x (su2MeanCos κ) (su2TildeA κ x) ≤ 16 := by
      unfold su2Q
      have h1 : (su2TildeA κ x) ^ 2 ≤ 4 := by nlinarith [abs_le.mp hT_abs]
      have h2 : (x - su2MeanCos κ) ^ 2 ≤ 4 := by nlinarith [abs_le.mp hxm_abs]
      have h3 : |2 * x * (x - su2MeanCos κ) * su2TildeA κ x| ≤ 8 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := mul_le_mul hx_abs hxm_abs (abs_nonneg _) (by norm_num)
        have := mul_le_mul this hT_abs (abs_nonneg _) (by norm_num)
        linarith
      linarith [neg_abs_le (2 * x * (x - su2MeanCos κ) * su2TildeA κ x)]
    have hsq_le : Real.sqrt (1 - x ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith [sq_nonneg x]
    have hexp_le : Real.exp (κ * x) ≤ Real.exp κ := Real.exp_le_exp.mpr (by nlinarith [hx_lt])
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hQ_nn (Real.sqrt_nonneg _)) (Real.exp_pos _).le)]
    calc su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)
        ≤ (16 * 1) * Real.exp κ :=
          mul_le_mul (mul_le_mul hQ_le hsq_le (Real.sqrt_nonneg _) (by norm_num)) hexp_le
            (Real.exp_pos _).le (by norm_num)
      _ = 16 * Real.exp κ := by ring
      _ = ‖16 * Real.exp κ‖ := (Real.norm_of_nonneg (by positivity)).symm

/-- **Canonical All-Angle Sharp Covariance Bound (`≤ su2CPerp κ < 1 / 4`) on Literal `su2Haar`**:
For every `κ > 0`, every angle `φ : ℝ`, and every `C¹` 1-Lipschitz `F : (Fin 4 → ℝ) → ℝ`:
`|Cov_{κ e₀}(F, u ↦ u₀ cos φ + u₁ sin φ)| ≤ su2CPerp κ < 1 / 4`! -/
theorem su2_boltzmann_chordal_cov_canonical_le {κ : ℝ} (hκ : 0 < κ) (φ : ℝ)
    {F : (Fin 4 → ℝ) → ℝ} {d : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hF_lip : ∀ x y : Fin 4 → ℝ, |F x - F y| ≤ qnorm (x - y))
    (hd_cont : ∀ k : Fin 4, Continuous (d k))
    (hF_deriv : ∀ x : Fin 4 → ℝ, HasFDerivAt F (qdotCLM (fun k => d k x)) x) :
    let V0 : Fin 4 → ℝ := fun k => κ * e0Vec k
    let W0 : Fin 4 → ℝ := ![Real.cos φ, Real.sin φ, 0, 0]
    |su2Expect V0 (fun u => (F u.1 - su2Expect V0 (fun u => F u.1)) *
      (qdot u.1 W0 - su2Expect V0 (fun u => qdot u.1 W0)))| ≤ su2CPerp κ := by
  intro V0 W0
  have hF_cont : Continuous F := continuous_of_qnorm_lip hF_lip
  have hF_su2 : Continuous (fun u : SU2 => F u.1) := hF_cont.comp continuous_subtypeVal
  have hZ1_pos : 0 < su2Z1 κ := su2Z1_pos κ
  have h4piZ_pos : 0 < 4 * Real.pi * su2Z1 κ := by positivity
  -- Step 1: Identify mean of `qdot u.1 W0` under `V0 = κ • e₀` as `su2MeanCos κ * cos φ`
  have hu1_zero : su2Expect V0 (fun u => u.1 1) = 0 := by
    unfold su2Expect
    have heq : ∫ u : SU2, u.1 1 * Real.exp (qdot u.1 V0) ∂su2Haar =
        -(∫ u : SU2, u.1 1 * Real.exp (qdot u.1 V0) ∂su2Haar) := by
      conv_lhs => rw [← integral_su2Haar_inv]
      rw [← integral_neg]
      apply integral_congr_ae; filter_upwards with u
      have h0 : (u⁻¹).1 0 = u.1 0 := by change (SU2.qconj u.1) 0 = u.1 0; simp [SU2.qconj]
      have h1 : (u⁻¹).1 1 = -(u.1 1) := by change (SU2.qconj u.1) 1 = -(u.1 1); simp [SU2.qconj]
      dsimp only [V0]; rw [qdot_e0_mul, qdot_e0_mul, h0, h1]; ring
    have h0 : ∫ u : SU2, u.1 1 * Real.exp (qdot u.1 V0) ∂su2Haar = 0 := by linarith
    rw [h0, zero_div]
  have hqW0 : ∀ u : SU2, qdot u.1 W0 = u.1 0 * Real.cos φ + u.1 1 * Real.sin φ := fun u => by
    unfold qdot W0; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hmW0 : su2Expect V0 (fun u => qdot u.1 W0) = su2MeanCos κ * Real.cos φ := by
    simp_rw [hqW0]
    have hc0 : Continuous (fun u : SU2 => u.1 0 * Real.cos φ) := (continuous_su2_coord 0).mul continuous_const
    have hc1 : Continuous (fun u : SU2 => u.1 1 * Real.sin φ) := (continuous_su2_coord 1).mul continuous_const
    rw [su2Expect_add_cont V0 _ _ hc0 hc1]
    have h1 : su2Expect V0 (fun u => u.1 0 * Real.cos φ) = Real.cos φ * su2Mean κ := by
      have : (fun u : SU2 => u.1 0 * Real.cos φ) = fun u => Real.cos φ * u.1 0 := funext fun u => mul_comm _ _
      rw [this, su2Expect_const_mul_all]; rfl
    have h2 : su2Expect V0 (fun u => u.1 1 * Real.sin φ) = 0 := by
      have : (fun u : SU2 => u.1 1 * Real.sin φ) = fun u => Real.sin φ * u.1 1 := funext fun u => mul_comm _ _
      rw [this, su2Expect_const_mul_all, hu1_zero, mul_zero]
    rw [h1, h2, su2Mean_eq_su2MeanCos κ]; ring
  -- Step 2: Simplify `Cov = (1 / (4 π Z₁)) * ∫_{-1}^1 S(x) dx` via `su2Haar_sph_x_integral`
  let g : ℝ → ℝ → ℝ := fun s r =>
    ∫ α in (0 : ℝ)..Real.pi,
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 s r α ψ)) * Real.sin α
  let S_rad : ℝ → ℝ := fun x =>
    (x - su2MeanCos κ) * Real.exp (κ * x) * Real.sqrt (1 - x ^ 2) * g x (Real.sqrt (1 - x ^ 2))
  let S_tr : ℝ → ℝ := fun x =>
    Real.exp (κ * x) * Real.sqrt (1 - x ^ 2) *
      ∫ α in (0 : ℝ)..Real.pi,
        (∫ ψ in (0 : ℝ)..(2 * Real.pi),
          F (sph2 x (Real.sqrt (1 - x ^ 2)) α ψ) * (Real.sqrt (1 - x ^ 2) * Real.cos α)) * Real.sin α
  have hcov_eq : su2Expect V0 (fun u => (F u.1 - su2Expect V0 (fun u => F u.1)) *
      (qdot u.1 W0 - su2Expect V0 (fun u => qdot u.1 W0))) =
      (∫ x in (-1 : ℝ)..1, (Real.cos φ * S_rad x + Real.sin φ * S_tr x)) / (4 * Real.pi * su2Z1 κ) := by
    have hdrop : su2Expect V0 (fun u => (F u.1 - su2Expect V0 (fun u => F u.1)) *
        (qdot u.1 W0 - su2Expect V0 (fun u => qdot u.1 W0))) =
        su2Expect V0 (fun u => F u.1 * (qdot u.1 W0 - su2Expect V0 (fun u => qdot u.1 W0))) := by
      set mf := su2Expect V0 (fun u => F u.1)
      set mW := su2Expect V0 (fun u => qdot u.1 W0)
      have hcW : Continuous (fun u : SU2 => qdot u.1 W0 - mW) := (continuous_qdot_su2 W0).sub continuous_const
      have hsp : (fun u : SU2 => (F u.1 - mf) * (qdot u.1 W0 - mW)) =
          fun u => F u.1 * (qdot u.1 W0 - mW) - mf * (qdot u.1 W0 - mW) := funext fun u => by ring
      rw [hsp, su2Expect_sub_cont V0 (fun u => F u.1 * (qdot u.1 W0 - mW))
          (fun u => mf * (qdot u.1 W0 - mW)) (hF_su2.mul hcW) (continuous_const.mul hcW),
        su2Expect_const_mul_all,
        su2Expect_sub_cont V0 (fun u => qdot u.1 W0) (fun _ => mW) (continuous_qdot_su2 W0) continuous_const,
        su2Expect_const_all]
      dsimp only [mW]; ring
    rw [hdrop, hmW0]
    unfold su2Expect
    have hZeq : su2Z V0 = (2 / Real.pi) * su2Z1 κ := su2Z_e0_eq κ
    rw [hZeq]
    let H : (Fin 4 → ℝ) → ℝ := fun p =>
      F p * ((p 0 - su2MeanCos κ) * Real.cos φ + p 1 * Real.sin φ) * Real.exp (κ * p 0)
    have hH_cont : Continuous H :=
      (hF_cont.mul ((((continuous_apply 0).sub continuous_const).mul continuous_const).add
        ((continuous_apply 1).mul continuous_const))).mul
        (continuous_const.mul (continuous_apply 0)).rexp
    have hnum_eq : (∫ u : SU2, F u.1 * (qdot u.1 W0 - su2MeanCos κ * Real.cos φ) *
        Real.exp (qdot u.1 V0) ∂su2Haar) = ∫ u : SU2, H u.1 ∂su2Haar := by
      apply integral_congr_ae; filter_upwards with u
      dsimp only [H, V0]; rw [hqW0, qdot_e0_mul]; ring
    rw [hnum_eq, su2Haar_sph_x_integral hH_cont]
    have hslice : ∀ x : ℝ,
        (∫ α in (0 : ℝ)..Real.pi,
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), H (sph2 x (Real.sqrt (1 - x ^ 2)) α ψ)) * Real.sin α) *
          Real.sqrt (1 - x ^ 2) =
        Real.cos φ * S_rad x + Real.sin φ * S_tr x := by
      intro x
      set Rx := Real.sqrt (1 - x ^ 2)
      have hα1 : Continuous (fun α : ℝ =>
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 x Rx α ψ)) * Real.sin α) := by
        have hj : Continuous (Function.uncurry fun (α : ℝ) (ψ : ℝ) => F (sph2 x Rx α ψ)) :=
          hF_cont.comp (continuous_sph2.comp (continuous_const.prodMk (continuous_const.prodMk
            (continuous_fst.prodMk continuous_snd))))
        exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj 0 (2 * Real.pi)).mul
          Real.continuous_sin
      have hα2 : Continuous (fun α : ℝ =>
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 x Rx α ψ) * (Rx * Real.cos α)) * Real.sin α) := by
        have hj : Continuous (Function.uncurry fun (α : ℝ) (ψ : ℝ) =>
            F (sph2 x Rx α ψ) * (Rx * Real.cos α)) :=
          (hF_cont.comp (continuous_sph2.comp (continuous_const.prodMk (continuous_const.prodMk
            (continuous_fst.prodMk continuous_snd))))).mul
            (continuous_const.mul (Real.continuous_cos.comp continuous_fst))
        exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj 0 (2 * Real.pi)).mul
          Real.continuous_sin
      have hpt : ∀ α : ℝ,
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), H (sph2 x Rx α ψ)) * Real.sin α =
          (Real.cos φ * (x - su2MeanCos κ) * Real.exp (κ * x)) *
            ((∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 x Rx α ψ)) * Real.sin α) +
          (Real.sin φ * Real.exp (κ * x)) *
            ((∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 x Rx α ψ) * (Rx * Real.cos α)) * Real.sin α) := by
        intro α
        have hc1 : Continuous (fun ψ =>
            (Real.cos φ * (x - su2MeanCos κ) * Real.exp (κ * x)) * F (sph2 x Rx α ψ)) :=
          continuous_const.mul (hF_cont.comp (continuous_sph2.comp (continuous_const.prodMk
            (continuous_const.prodMk (continuous_const.prodMk continuous_id)))))
        have hc2 : Continuous (fun ψ =>
            (Real.sin φ * Real.exp (κ * x)) * (F (sph2 x Rx α ψ) * (Rx * Real.cos α))) :=
          continuous_const.mul ((hF_cont.comp (continuous_sph2.comp (continuous_const.prodMk
            (continuous_const.prodMk (continuous_const.prodMk continuous_id))))).mul continuous_const)
        have hcongr : (∫ ψ in (0 : ℝ)..(2 * Real.pi), H (sph2 x Rx α ψ)) =
            ∫ ψ in (0 : ℝ)..(2 * Real.pi),
              ((Real.cos φ * (x - su2MeanCos κ) * Real.exp (κ * x)) * F (sph2 x Rx α ψ) +
               (Real.sin φ * Real.exp (κ * x)) * (F (sph2 x Rx α ψ) * (Rx * Real.cos α))) := by
          apply intervalIntegral.integral_congr; intro ψ _
          simp only [H, sph2, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        rw [hcongr, intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        ring
      have hcongr2 : (∫ α in (0 : ℝ)..Real.pi,
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), H (sph2 x Rx α ψ)) * Real.sin α) =
          ∫ α in (0 : ℝ)..Real.pi,
            ((Real.cos φ * (x - su2MeanCos κ) * Real.exp (κ * x)) *
              ((∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 x Rx α ψ)) * Real.sin α) +
             (Real.sin φ * Real.exp (κ * x)) *
              ((∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 x Rx α ψ) * (Rx * Real.cos α)) * Real.sin α)) :=
        intervalIntegral.integral_congr fun α _ => hpt α
      have hi_c1 : IntervalIntegrable
          (fun α => (Real.cos φ * (x - su2MeanCos κ) * Real.exp (κ * x)) *
            ((∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 x Rx α ψ)) * Real.sin α)) volume 0 Real.pi :=
        (continuous_const.mul hα1).intervalIntegrable _ _
      have hi_c2 : IntervalIntegrable
          (fun α => (Real.sin φ * Real.exp (κ * x)) *
            ((∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 x Rx α ψ) * (Rx * Real.cos α)) * Real.sin α))
          volume 0 Real.pi :=
        (continuous_const.mul hα2).intervalIntegrable _ _
      rw [hcongr2, intervalIntegral.integral_add hi_c1 hi_c2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      dsimp only [S_rad, S_tr, g, Rx]; ring
    simp_rw [hslice]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi, hZ1_pos.ne']
    ring
  rw [hcov_eq, abs_div, abs_of_pos h4piZ_pos, div_le_iff₀ h4piZ_pos]
  -- Step 3: Bound `|∫_{-1}^1 (cos φ S_rad + sin φ S_tr)| ≤ su2CPerp κ * (4 π Z₁)` by `δ → 0⁺`
  let S : ℝ → ℝ := fun x => Real.cos φ * S_rad x + Real.sin φ * S_tr x
  have hS_cont : Continuous S := by
    have hcont_g : Continuous (fun x => g x (Real.sqrt (1 - x ^ 2))) := by
      have hj1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (ψ : ℝ) =>
          F (sph2 p.1 (Real.sqrt (1 - p.1 ^ 2)) p.2 ψ)) :=
        hF_cont.comp (continuous_sph2.comp ((continuous_fst.comp continuous_fst).prodMk
          ((Real.continuous_sqrt.comp (continuous_const.sub ((continuous_fst.comp continuous_fst).pow 2))).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
      have hc1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hj1 0 (2 * Real.pi)
      have hj2 : Continuous (Function.uncurry fun (x : ℝ) (α : ℝ) =>
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), F (sph2 x (Real.sqrt (1 - x ^ 2)) α ψ)) * Real.sin α) :=
        hc1.mul (Real.continuous_sin.comp continuous_snd)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj2 0 Real.pi
    have hcont_tr : Continuous (fun x => ∫ α in (0 : ℝ)..Real.pi,
        (∫ ψ in (0 : ℝ)..(2 * Real.pi),
          F (sph2 x (Real.sqrt (1 - x ^ 2)) α ψ) * (Real.sqrt (1 - x ^ 2) * Real.cos α)) * Real.sin α) := by
      have hj1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (ψ : ℝ) =>
          F (sph2 p.1 (Real.sqrt (1 - p.1 ^ 2)) p.2 ψ) * (Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2)) :=
        (hF_cont.comp (continuous_sph2.comp ((continuous_fst.comp continuous_fst).prodMk
          ((Real.continuous_sqrt.comp (continuous_const.sub ((continuous_fst.comp continuous_fst).pow 2))).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))).mul
          ((Real.continuous_sqrt.comp (continuous_const.sub ((continuous_fst.comp continuous_fst).pow 2))).mul
            (Real.continuous_cos.comp (continuous_snd.comp continuous_fst)))
      have hc1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hj1 0 (2 * Real.pi)
      have hj2 : Continuous (Function.uncurry fun (x : ℝ) (α : ℝ) =>
          (∫ ψ in (0 : ℝ)..(2 * Real.pi),
            F (sph2 x (Real.sqrt (1 - x ^ 2)) α ψ) * (Real.sqrt (1 - x ^ 2) * Real.cos α)) * Real.sin α) :=
        hc1.mul (Real.continuous_sin.comp continuous_snd)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj2 0 Real.pi
    have h1 : Continuous S_rad := ((by fun_prop : Continuous _).mul hcont_g)
    have h2 : Continuous S_tr := ((by fun_prop : Continuous _).mul hcont_tr)
    exact (continuous_const.mul h1).add (continuous_const.mul h2)
  -- Uniform bounds on `S` and `F` on compact sets for `O(δ)` boundary/tail control
  obtain ⟨MS, hMS0, hMS⟩ : ∃ MS : ℝ, 0 ≤ MS ∧ ∀ x ∈ Icc (-1 : ℝ) 1, |S x| ≤ MS := by
    obtain ⟨xm, _, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
      hS_cont.abs.continuousOn
    exact ⟨|S xm|, abs_nonneg _, fun x hx => hm hx⟩
  obtain ⟨MF, hMF0, hMF⟩ : ∃ MF : ℝ, 0 ≤ MF ∧ ∀ p : Fin 4 → ℝ, qnormSq p ≤ 1 → |F p| ≤ MF := by
    have hcomp : IsCompact (Metric.closedBall (0 : Fin 4 → ℝ) 1) := isCompact_closedBall 0 1
    obtain ⟨pm, _, hm⟩ := hcomp.exists_isMaxOn (Metric.nonempty_closedBall.mpr zero_le_one)
      hF_cont.abs.continuousOn
    refine ⟨|F pm|, abs_nonneg _, fun p hp => hm ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    rw [Real.norm_eq_abs]
    have hsq : p k ^ 2 ≤ 1 := by
      unfold qnormSq qdot at hp
      fin_cases k
      · change p 0 ^ 2 ≤ 1; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
      · change p 1 ^ 2 ≤ 1; nlinarith [sq_nonneg (p 0), sq_nonneg (p 2), sq_nonneg (p 3)]
      · change p 2 ^ 2 ≤ 1; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 3)]
      · change p 3 ^ 2 ≤ 1; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
    nlinarith [sq_abs (p k), abs_nonneg (p k)]
  let M : ℝ → ℝ := fun s =>
    Real.sqrt (1 - s ^ 2) ^ 3 * ∫ t in (0 : ℝ)..1, t ^ 2 * g s (Real.sqrt (1 - s ^ 2) * t)
  have hM_bdd : ∀ x : ℝ, -1 < x → x < 1 → |M x| ≤ (4 * Real.pi / 3) * MF * (1 - x ^ 2) := by
    intro x hx1 hx2
    have h1 : ∀ p : Fin 4 → ℝ, p 0 = x → qnormSq p ≤ 1 → |F p| ≤ MF := fun p _ hp => hMF p hp
    have hMeq : M x = ball3UnitIntegral x F := by
      unfold M ball3UnitIntegral g; congr 1
      apply intervalIntegral.integral_congr; intro t _; ring
    rw [hMeq]
    have hle := ball3UnitIntegral_abs_le_mono hx1 hx2 hF_cont continuous_const h1
    rw [ball3UnitIntegral_const hx1 hx2 MF] at hle
    have hsq_le : Real.sqrt (1 - x ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith [sq_nonneg x]
    have h1x_nn : 0 ≤ 1 - x ^ 2 := by nlinarith
    calc |ball3UnitIntegral x F|
        ≤ (4 * Real.pi / 3) * (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * MF := hle
      _ ≤ (4 * Real.pi / 3) * (1 - x ^ 2) * 1 * MF := by
          have : (4 * Real.pi / 3) * (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) ≤
              (4 * Real.pi / 3) * (1 - x ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
          exact mul_le_mul_of_nonneg_right this hMF0
      _ = (4 * Real.pi / 3) * MF * (1 - x ^ 2) := by ring
  -- Main estimate on `[-1 + δ, 1 - δ]` for any `0 < δ < 1 / 2`
  have hdelta_bound : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      |∫ x in (-1 + δ)..(1 - δ), S x| ≤
        su2CPerp κ * (4 * Real.pi * su2Z1 κ) +
        (32 * Real.pi / 3) * Real.exp κ * MF * δ := by
    intro δ hδ0 hδ1
    have hle_end : -1 + δ ≤ 1 - δ := by linarith
    -- Pointwise `ball3UnitIntegral x Jdot` bound on `Icc (-1 + δ) (1 - δ)`
    let Jdot : ℝ → (Fin 4 → ℝ) → ℝ := fun x p =>
      qdot (fun k => d k p) (su2BeckmannField κ φ x (p 1) (p 2) (p 3))
    have hJdot_cont : ∀ x : ℝ, Continuous (Jdot x) := fun x => by
      unfold Jdot qdot su2BeckmannField
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ((((hd_cont 0).mul continuous_const).add
        ((hd_cont 1).mul (((continuous_const.mul (continuous_apply 1)).mul continuous_const).add continuous_const))).add
        ((hd_cont 2).mul ((continuous_const.mul (continuous_apply 2)).mul continuous_const))).add
        ((hd_cont 3).mul ((continuous_const.mul (continuous_apply 3)).mul continuous_const))
    have hJdot_split : ∀ x : ℝ, -1 < x → x < 1 →
        ball3UnitIntegral x (Jdot x) =
        Real.cos φ * ball3UnitIntegral x (fun p => d 0 p * su2BeckmannA κ x +
          (d 1 p * p 1 + d 2 p * p 2 + d 3 p * p 3) * su2BeckmannB κ x) +
        Real.sin φ * ball3UnitIntegral x (fun p => d 1 p * Real.exp (κ * x)) := by
      intro x _ _
      have heq : Jdot x = fun p =>
          Real.cos φ * (d 0 p * su2BeckmannA κ x +
            (d 1 p * p 1 + d 2 p * p 2 + d 3 p * p 3) * su2BeckmannB κ x) +
          Real.sin φ * (d 1 p * Real.exp (κ * x)) := by
        funext p; unfold Jdot qdot su2BeckmannField
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      have hc1 : Continuous (fun p : Fin 4 → ℝ => Real.cos φ * (d 0 p * su2BeckmannA κ x +
          (d 1 p * p 1 + d 2 p * p 2 + d 3 p * p 3) * su2BeckmannB κ x)) :=
        continuous_const.mul (((hd_cont 0).mul continuous_const).add
          (((((hd_cont 1).mul (continuous_apply 1)).add ((hd_cont 2).mul (continuous_apply 2))).add
            ((hd_cont 3).mul (continuous_apply 3))).mul continuous_const))
      have hc2 : Continuous (fun p : Fin 4 → ℝ => Real.sin φ * (d 1 p * Real.exp (κ * x))) :=
        continuous_const.mul ((hd_cont 1).mul continuous_const)
      rw [heq, ball3UnitIntegral_add x hc1 hc2,
        ball3UnitIntegral_const_mul, ball3UnitIntegral_const_mul]
    -- Continuity & integrability of `x ↦ ball3UnitIntegral x (Jdot x)` on `Icc (-1 + δ) (1 - δ)`
    have hJball_cont : ContinuousOn (fun x => ball3UnitIntegral x (Jdot x)) (Icc (-1 + δ) (1 - δ)) := by
      have hA_cont : ContinuousOn (su2BeckmannA κ) (Icc (-1 + δ) (1 - δ)) := fun x hx =>
        ((su2Beckmann_div_free (κ := κ) (by linarith [hx.1]) (by linarith [hx.2])).1.continuousAt).continuousWithinAt
      have hB_cont : ContinuousOn (su2BeckmannB κ) (Icc (-1 + δ) (1 - δ)) := by
        unfold su2BeckmannB
        refine ContinuousOn.div (((by fun_prop : Continuous _).continuousOn).sub
          ((continuous_id.continuousOn).mul hA_cont)) (by fun_prop : Continuous _).continuousOn fun x hx => ?_
        nlinarith [hx.1, hx.2]
      have hpart0 : ContinuousOn (fun x => ball3UnitIntegral x (fun p => d 0 p)) (Icc (-1 + δ) (1 - δ)) := by
        refine ((by fun_prop : Continuous _).mul ?_).continuousOn
        have hj1 : Continuous (Function.uncurry fun (p : (ℝ × ℝ) × ℝ) (ψ : ℝ) =>
            d 0 (sph2 p.1.1 (Real.sqrt (1 - p.1.1 ^ 2) * p.1.2) p.2 ψ)) :=
          (hd_cont 0).comp (continuous_sph2.comp ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
            (((Real.continuous_sqrt.comp (continuous_const.sub ((continuous_fst.comp (continuous_fst.comp continuous_fst)).pow 2))).mul
              (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
              ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
        have hc1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hj1 0 (2 * Real.pi)
        have hj2 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (α : ℝ) =>
            (∫ ψ in (0 : ℝ)..(2 * Real.pi), d 0 (sph2 p.1 (Real.sqrt (1 - p.1 ^ 2) * p.2) α ψ)) * Real.sin α) :=
          hc1.mul (Real.continuous_sin.comp continuous_snd)
        have hc2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hj2 0 Real.pi
        have hj3 : Continuous (Function.uncurry fun (x : ℝ) (t : ℝ) =>
            (∫ α in (0 : ℝ)..Real.pi,
              (∫ ψ in (0 : ℝ)..(2 * Real.pi), d 0 (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) * Real.sin α) * t ^ 2) :=
          hc2.mul (continuous_snd.pow 2)
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj3 0 1
      have hpart1 : ContinuousOn (fun x => ball3UnitIntegral x (fun p =>
          d 1 p * p 1 + d 2 p * p 2 + d 3 p * p 3)) (Icc (-1 + δ) (1 - δ)) := by
        refine ((by fun_prop : Continuous _).mul ?_).continuousOn
        let H1 : (Fin 4 → ℝ) → ℝ := fun p => d 1 p * p 1 + d 2 p * p 2 + d 3 p * p 3
        have hH1 : Continuous H1 :=
          (((hd_cont 1).mul (continuous_apply 1)).add ((hd_cont 2).mul (continuous_apply 2))).add
            ((hd_cont 3).mul (continuous_apply 3))
        have hj1 : Continuous (Function.uncurry fun (p : (ℝ × ℝ) × ℝ) (ψ : ℝ) =>
            H1 (sph2 p.1.1 (Real.sqrt (1 - p.1.1 ^ 2) * p.1.2) p.2 ψ)) :=
          hH1.comp (continuous_sph2.comp ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
            (((Real.continuous_sqrt.comp (continuous_const.sub ((continuous_fst.comp (continuous_fst.comp continuous_fst)).pow 2))).mul
              (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
              ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
        have hc1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hj1 0 (2 * Real.pi)
        have hj2 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (α : ℝ) =>
            (∫ ψ in (0 : ℝ)..(2 * Real.pi), H1 (sph2 p.1 (Real.sqrt (1 - p.1 ^ 2) * p.2) α ψ)) * Real.sin α) :=
          hc1.mul (Real.continuous_sin.comp continuous_snd)
        have hc2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hj2 0 Real.pi
        have hj3 : Continuous (Function.uncurry fun (x : ℝ) (t : ℝ) =>
            (∫ α in (0 : ℝ)..Real.pi,
              (∫ ψ in (0 : ℝ)..(2 * Real.pi), H1 (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) * Real.sin α) * t ^ 2) :=
          hc2.mul (continuous_snd.pow 2)
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj3 0 1
      have hpart2 : ContinuousOn (fun x => ball3UnitIntegral x (fun p => d 1 p)) (Icc (-1 + δ) (1 - δ)) := by
        refine ((by fun_prop : Continuous _).mul ?_).continuousOn
        have hj1 : Continuous (Function.uncurry fun (p : (ℝ × ℝ) × ℝ) (ψ : ℝ) =>
            d 1 (sph2 p.1.1 (Real.sqrt (1 - p.1.1 ^ 2) * p.1.2) p.2 ψ)) :=
          (hd_cont 1).comp (continuous_sph2.comp ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
            (((Real.continuous_sqrt.comp (continuous_const.sub ((continuous_fst.comp (continuous_fst.comp continuous_fst)).pow 2))).mul
              (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
              ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
        have hc1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hj1 0 (2 * Real.pi)
        have hj2 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (α : ℝ) =>
            (∫ ψ in (0 : ℝ)..(2 * Real.pi), d 1 (sph2 p.1 (Real.sqrt (1 - p.1 ^ 2) * p.2) α ψ)) * Real.sin α) :=
          hc1.mul (Real.continuous_sin.comp continuous_snd)
        have hc2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hj2 0 Real.pi
        have hj3 : Continuous (Function.uncurry fun (x : ℝ) (t : ℝ) =>
            (∫ α in (0 : ℝ)..Real.pi,
              (∫ ψ in (0 : ℝ)..(2 * Real.pi), d 1 (sph2 x (Real.sqrt (1 - x ^ 2) * t) α ψ)) * Real.sin α) * t ^ 2) :=
          hc2.mul (continuous_snd.pow 2)
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj3 0 1
      have hcomb_cont : ContinuousOn (fun x =>
          Real.cos φ * (su2BeckmannA κ x * ball3UnitIntegral x (fun p => d 0 p) +
            su2BeckmannB κ x * ball3UnitIntegral x (fun p => d 1 p * p 1 + d 2 p * p 2 + d 3 p * p 3)) +
          Real.sin φ * (Real.exp (κ * x) * ball3UnitIntegral x (fun p => d 1 p)))
          (Icc (-1 + δ) (1 - δ)) :=
        (continuousOn_const.mul ((hA_cont.mul hpart0).add (hB_cont.mul hpart1))).add
          (continuousOn_const.mul ((by fun_prop : Continuous _).continuousOn.mul hpart2))
      refine hcomb_cont.congr fun x hx => ?_
      rw [hJdot_split x (by linarith [hx.1]) (by linarith [hx.2])]
      have hcA : Continuous (fun p : Fin 4 → ℝ => d 0 p * su2BeckmannA κ x) :=
        (hd_cont 0).mul continuous_const
      have hcB : Continuous (fun p : Fin 4 → ℝ =>
          (d 1 p * p 1 + d 2 p * p 2 + d 3 p * p 3) * su2BeckmannB κ x) :=
        ((((hd_cont 1).mul (continuous_apply 1)).add ((hd_cont 2).mul (continuous_apply 2))).add
          ((hd_cont 3).mul (continuous_apply 3))).mul continuous_const
      rw [ball3UnitIntegral_add x hcA hcB]
      have h1 : (fun p : Fin 4 → ℝ => d 0 p * su2BeckmannA κ x) = fun p => su2BeckmannA κ x * d 0 p :=
        funext fun p => mul_comm _ _
      have h2 : (fun p : Fin 4 → ℝ => (d 1 p * p 1 + d 2 p * p 2 + d 3 p * p 3) * su2BeckmannB κ x) =
          fun p => su2BeckmannB κ x * (d 1 p * p 1 + d 2 p * p 2 + d 3 p * p 3) :=
        funext fun p => mul_comm _ _
      have h3 : (fun p : Fin 4 → ℝ => d 1 p * Real.exp (κ * x)) = fun p => Real.exp (κ * x) * d 1 p :=
        funext fun p => mul_comm _ _
      rw [h1, h2, h3, ball3UnitIntegral_const_mul, ball3UnitIntegral_const_mul, ball3UnitIntegral_const_mul]
    have hJint : IntervalIntegrable (fun x => ball3UnitIntegral x (Jdot x)) volume (-1 + δ) (1 - δ) :=
      hJball_cont.intervalIntegrable_of_Icc hle_end
    -- Exact Gauss–Beckmann identity on `[-1 + δ, 1 - δ]` via FTC
    have hgauss : (∫ x in (-1 + δ)..(1 - δ), ball3UnitIntegral x (Jdot x)) =
        Real.cos φ * (su2BeckmannA κ (1 - δ) * M (1 - δ) -
          su2BeckmannA κ (-1 + δ) * M (-1 + δ)) +
        ∫ x in (-1 + δ)..(1 - δ), S x := by
      have hderiv_aM : ∀ x ∈ uIcc (-1 + δ) (1 - δ),
          HasDerivAt (fun s => Real.cos φ * (su2BeckmannA κ s * M s))
            (ball3UnitIntegral x (Jdot x) - S x) x := by
        intro x hx
        rw [uIcc_of_le hle_end] at hx
        have hx1 : -1 < x := by linarith [hx.1]
        have hx2 : x < 1 := by linarith [hx.2]
        have hrad := (hasDerivAt_beckmann_radial_pot (κ := κ) hF_lip hd_cont hF_deriv hx1 hx2).const_mul (Real.cos φ)
        have htr := ball3UnitIntegral_beckmann_transverse (κ := κ) hF_lip hd_cont hF_deriv hx1 hx2
        convert hrad using 1
        rw [hJdot_split x hx1 hx2, htr]
        dsimp only [S, S_rad, S_tr, g]; ring
      have hSint : IntervalIntegrable S volume (-1 + δ) (1 - δ) := hS_cont.intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_aM (hJint.sub hSint)
      rw [intervalIntegral.integral_sub hJint hSint] at hftc
      linarith
    -- AM-GM + Beckmann energy bound on `|∫_{-1+δ}^{1-δ} ball3UnitIntegral x (Jdot x)|`
    let E : ℝ → ℝ := fun x =>
      (2 * Real.pi / 3) *
        ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) +
         su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) * Real.cos φ ^ 2 +
         (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) * Real.sin φ ^ 2)
    have hE_int : IntervalIntegrable E volume (-1) 1 := by
      have h1 : IntervalIntegrable (fun x => (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))
          volume (-1) 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
      have h2 := (intervalIntegrable_su2Q_weight hκ).mul_const (Real.cos φ ^ 2)
      have h3 := h1.mul_const (Real.sin φ ^ 2)
      exact ((h1.add h2).add h3).const_mul (2 * Real.pi / 3)
    have hE_nn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ E x := by
      intro x hx
      have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hQ_nn : 0 ≤ su2Q x (su2MeanCos κ) (su2TildeA κ x) := by
        unfold su2Q
        have hid : su2TildeA κ x ^ 2 - 2 * x * (x - su2MeanCos κ) * su2TildeA κ x + (x - su2MeanCos κ) ^ 2 =
            (su2TildeA κ x - x * (x - su2MeanCos κ)) ^ 2 + (1 - x ^ 2) * (x - su2MeanCos κ) ^ 2 := by ring
        rw [hid]; nlinarith [sq_nonneg (su2TildeA κ x - x * (x - su2MeanCos κ)),
          sq_nonneg (x - su2MeanCos κ)]
      dsimp only [E]
      have := mul_nonneg (mul_nonneg hQ_nn (Real.sqrt_nonneg (1 - x ^ 2))) (Real.exp_pos (κ * x)).le
      positivity
    have hpt_E : ∀ x ∈ Icc (-1 + δ) (1 - δ), |ball3UnitIntegral x (Jdot x)| ≤ E x := by
      intro x hx
      have hx1 : -1 < x := by linarith [hx.1]
      have hx2 : x < 1 := by linarith [hx.2]
      have h1x : 0 < 1 - x ^ 2 := by nlinarith
      let c_x : ℝ := (1 / 2 : ℝ) * Real.exp (κ * x) +
        (1 / 2 : ℝ) * (Real.exp (κ * x) / (1 - x ^ 2) *
          su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.cos φ ^ 2 +
          Real.exp (κ * x) * Real.sin φ ^ 2)
      let b_x : ℝ := su2BeckmannB κ x * Real.cos φ * Real.sin φ
      have hdom : ∀ p : Fin 4 → ℝ, p 0 = x → qnormSq p ≤ 1 → |Jdot x p| ≤ c_x + b_x * p 1 := by
        intro p hp0 hpb4
        have hexp_pos : 0 < Real.exp (κ * x) := Real.exp_pos _
        have hamgm : ∀ u v : Fin 4 → ℝ,
            |qdot u v| ≤ (1 / 2 : ℝ) * Real.exp (κ * x) * qnormSq u +
              (1 / 2 : ℝ) * Real.exp (-(κ * x)) * qnormSq v := by
          intro u v
          have h1 : 0 ≤ Real.exp (κ * x) ^ 2 * qnormSq u - 2 * Real.exp (κ * x) * qdot u v + qnormSq v := by
            have hid : Real.exp (κ * x) ^ 2 * qnormSq u - 2 * Real.exp (κ * x) * qdot u v + qnormSq v =
                (Real.exp (κ * x) * u 0 - v 0) ^ 2 + (Real.exp (κ * x) * u 1 - v 1) ^ 2 +
                (Real.exp (κ * x) * u 2 - v 2) ^ 2 + (Real.exp (κ * x) * u 3 - v 3) ^ 2 := by
              unfold qnormSq qdot; ring
            rw [hid]; positivity
          have h2 : 0 ≤ Real.exp (κ * x) ^ 2 * qnormSq u + 2 * Real.exp (κ * x) * qdot u v + qnormSq v := by
            have hid : Real.exp (κ * x) ^ 2 * qnormSq u + 2 * Real.exp (κ * x) * qdot u v + qnormSq v =
                (Real.exp (κ * x) * u 0 + v 0) ^ 2 + (Real.exp (κ * x) * u 1 + v 1) ^ 2 +
                (Real.exp (κ * x) * u 2 + v 2) ^ 2 + (Real.exp (κ * x) * u 3 + v 3) ^ 2 := by
              unfold qnormSq qdot; ring
            rw [hid]; positivity
          have habs_mul : 2 * Real.exp (κ * x) * |qdot u v| ≤
              Real.exp (κ * x) ^ 2 * qnormSq u + qnormSq v := by
            rcases le_total 0 (qdot u v) with h | h
            · rw [abs_of_nonneg h]; linarith
            · rw [abs_of_nonpos h]; linarith
          have hmul := mul_le_mul_of_nonneg_left habs_mul (by positivity : (0 : ℝ) ≤ (1 / 2) * Real.exp (-(κ * x)))
          have hcancel1 : (1 / 2 : ℝ) * Real.exp (-(κ * x)) * (2 * Real.exp (κ * x) * |qdot u v|) = |qdot u v| := by
            calc _ = (Real.exp (-(κ * x)) * Real.exp (κ * x)) * |qdot u v| := by ring
              _ = 1 * |qdot u v| := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
              _ = |qdot u v| := one_mul _
          have hcancel2 : (1 / 2 : ℝ) * Real.exp (-(κ * x)) * (Real.exp (κ * x) ^ 2 * qnormSq u + qnormSq v) =
              (1 / 2 : ℝ) * Real.exp (κ * x) * qnormSq u + (1 / 2 : ℝ) * Real.exp (-(κ * x)) * qnormSq v := by
            have hsq : Real.exp (-(κ * x)) * Real.exp (κ * x) ^ 2 = Real.exp (κ * x) := by
              calc _ = (Real.exp (-(κ * x)) * Real.exp (κ * x)) * Real.exp (κ * x) := by ring
                _ = 1 * Real.exp (κ * x) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
                _ = Real.exp (κ * x) := one_mul _
            linear_combination (1 / 2) * qnormSq u * hsq
          linarith
        have hstep := hamgm (fun k => d k p) (su2BeckmannField κ φ x (p 1) (p 2) (p 3))
        have hd_le : qnormSq (fun k => d k p) ≤ 1 := by
          unfold qnormSq qdot
          have := grad_norm_sq_le_one_of_lip hF_lip hF_deriv p
          linarith
        have hpb4' : x ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 ≤ 1 := by
          unfold qnormSq qdot at hpb4; rw [← hp0]; linarith
        have hJ_le := su2BeckmannField_norm_sq_le (κ := κ) (φ := φ) hx1 hx2 hpb4'
        have hJ_eq : qnormSq (su2BeckmannField κ φ x (p 1) (p 2) (p 3)) =
            (su2BeckmannField κ φ x (p 1) (p 2) (p 3) 0) ^ 2 +
            (su2BeckmannField κ φ x (p 1) (p 2) (p 3) 1) ^ 2 +
            (su2BeckmannField κ φ x (p 1) (p 2) (p 3) 2) ^ 2 +
            (su2BeckmannField κ φ x (p 1) (p 2) (p 3) 3) ^ 2 := by
          unfold qnormSq qdot; ring
        have hexp_cancel1 : Real.exp (-(κ * x)) * Real.exp (2 * κ * x) = Real.exp (κ * x) := by
          rw [← Real.exp_add]; congr 1; ring
        have hexp_cancel2 : Real.exp (-(κ * x)) * Real.exp (κ * x) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hmul1 : (1 / 2 : ℝ) * Real.exp (κ * x) * qnormSq (fun k => d k p) ≤
            (1 / 2 : ℝ) * Real.exp (κ * x) := by nlinarith
        have hmul2 : (1 / 2 : ℝ) * Real.exp (-(κ * x)) *
            qnormSq (su2BeckmannField κ φ x (p 1) (p 2) (p 3)) ≤
            (1 / 2 : ℝ) * (Real.exp (κ * x) / (1 - x ^ 2) *
              su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.cos φ ^ 2 +
              Real.exp (κ * x) * Real.sin φ ^ 2) + b_x * p 1 := by
          rw [hJ_eq]
          have hm := mul_le_mul_of_nonneg_left hJ_le (by positivity : (0 : ℝ) ≤ (1 / 2) * Real.exp (-(κ * x)))
          have hrhs : (1 / 2 : ℝ) * Real.exp (-(κ * x)) *
              (Real.exp (2 * κ * x) / (1 - x ^ 2) * su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.cos φ ^ 2 +
               2 * su2BeckmannB κ x * p 1 * Real.exp (κ * x) * Real.cos φ * Real.sin φ +
               Real.exp (2 * κ * x) * Real.sin φ ^ 2) =
              (1 / 2 : ℝ) * (Real.exp (κ * x) / (1 - x ^ 2) *
                su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.cos φ ^ 2 +
                Real.exp (κ * x) * Real.sin φ ^ 2) + b_x * p 1 := by
            dsimp only [b_x]
            linear_combination
              ((1 / 2) / (1 - x ^ 2) * su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.cos φ ^ 2 +
                (1 / 2) * Real.sin φ ^ 2) * hexp_cancel1 +
              (su2BeckmannB κ x * p 1 * Real.cos φ * Real.sin φ) * hexp_cancel2
          linarith
        dsimp only [Jdot, c_x]; linarith
      have hball_le := ball3UnitIntegral_abs_le_mono hx1 hx2 (hJdot_cont x)
        (H₂ := fun p => c_x + b_x * p 1)
        (continuous_const.add (continuous_const.mul (continuous_apply 1))) hdom
      rw [ball3UnitIntegral_add x (H₁ := fun _ => c_x) (H₂ := fun p => b_x * p 1)
          continuous_const (continuous_const.mul (continuous_apply 1)),
        ball3UnitIntegral_const hx1 hx2 c_x, ball3UnitIntegral_coord1 x b_x, add_zero] at hball_le
      refine hball_le.trans_eq ?_
      dsimp only [c_x, E]
      field_simp [h1x.ne']; ring
    have hJ_int_le : |∫ x in (-1 + δ)..(1 - δ), ball3UnitIntegral x (Jdot x)| ≤
        ∫ x in (-1 : ℝ)..1, E x := by
      have hE_sub : IntervalIntegrable E volume (-1 + δ) (1 - δ) :=
        hE_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by norm_num)]; constructor <;> linarith)
          (by rw [uIcc_of_le (by norm_num)]; constructor <;> linarith))
      have h1 : |∫ x in (-1 + δ)..(1 - δ), ball3UnitIntegral x (Jdot x)| ≤
          ∫ x in (-1 + δ)..(1 - δ), |ball3UnitIntegral x (Jdot x)| :=
        intervalIntegral.abs_integral_le_integral_abs hle_end
      have h2 : (∫ x in (-1 + δ)..(1 - δ), |ball3UnitIntegral x (Jdot x)|) ≤
          ∫ x in (-1 + δ)..(1 - δ), E x :=
        intervalIntegral.integral_mono_on hle_end hJint.abs hE_sub hpt_E
      have hE1 : IntervalIntegrable E volume (-1) (-1 + δ) :=
        hE_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by norm_num)]; norm_num)
          (by rw [uIcc_of_le (by norm_num)]; constructor <;> linarith))
      have hE2 : IntervalIntegrable E volume (1 - δ) 1 :=
        hE_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by norm_num)]; constructor <;> linarith)
          (by rw [uIcc_of_le (by norm_num)]; norm_num))
      have hE_mid : IntervalIntegrable E volume (-1) (1 - δ) :=
        hE_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by norm_num)]; norm_num)
          (by rw [uIcc_of_le (by norm_num)]; constructor <;> linarith))
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals hE1 hE_sub
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals hE_mid hE2
      have hnn1 : 0 ≤ ∫ x in (-1 : ℝ)..(-1 + δ), E x :=
        intervalIntegral.integral_nonneg (by linarith) fun x hx => hE_nn x ⟨hx.1, by linarith [hx.2]⟩
      have hnn2 : 0 ≤ ∫ x in (1 - δ)..1, E x :=
        intervalIntegral.integral_nonneg (by linarith) fun x hx => hE_nn x ⟨by linarith [hx.1], hx.2⟩
      linarith
    have hE_eval : (∫ x in (-1 : ℝ)..1, E x) ≤ su2CPerp κ * (4 * Real.pi * su2Z1 κ) := by
      have hi1 : IntervalIntegrable (fun x => (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))
          volume (-1) 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
      have hi2 := (intervalIntegrable_su2Q_weight hκ).mul_const (Real.cos φ ^ 2)
      have hi3 := hi1.mul_const (Real.sin φ ^ 2)
      dsimp only [E]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
      have hcp_int : (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) =
          3 * su2Z1 κ * su2CPerp κ := by
        unfold su2CPerp
        exact (mul_div_cancel₀ _ (by positivity : (3 * su2Z1 κ : ℝ) ≠ 0)).symm
      have hif_int : (∫ x in (-1 : ℝ)..1,
          su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) =
          3 * su2Z1 κ * su2IFull κ := by
        unfold su2IFull
        exact (mul_div_cancel₀ _ (by positivity : (3 * su2Z1 κ : ℝ) ≠ 0)).symm
      rw [hcp_int, hif_int]
      have hif_lt := (su2IFull_lt_su2CPerp hκ).2
      have hsc := Real.sin_sq_add_cos_sq φ
      have hcomb : su2IFull κ * Real.cos φ ^ 2 + su2CPerp κ * Real.sin φ ^ 2 ≤ su2CPerp κ := by
        have h1 := mul_le_mul_of_nonneg_right hif_lt.le (sq_nonneg (Real.cos φ))
        calc su2IFull κ * Real.cos φ ^ 2 + su2CPerp κ * Real.sin φ ^ 2
            ≤ su2CPerp κ * Real.cos φ ^ 2 + su2CPerp κ * Real.sin φ ^ 2 := by linarith
          _ = su2CPerp κ * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
          _ = su2CPerp κ := by rw [hsc, mul_one]
      have htot : (2 * Real.pi / 3) * (3 * su2Z1 κ * su2CPerp κ +
          3 * su2Z1 κ * su2IFull κ * Real.cos φ ^ 2 +
          3 * su2Z1 κ * su2CPerp κ * Real.sin φ ^ 2) =
          (2 * Real.pi * su2Z1 κ) * (su2CPerp κ + (su2IFull κ * Real.cos φ ^ 2 + su2CPerp κ * Real.sin φ ^ 2)) := by
        ring
      rw [htot]
      nlinarith [mul_pos Real.pi_pos hZ1_pos]
    -- Boundary term bound `≤ (32 π / 3) * exp κ * MF * δ`
    have ha_bdd : ∀ x : ℝ, -1 < x → x < 1 → |su2BeckmannA κ x| ≤ 2 * Real.exp κ := by
      intro x hx1 hx2
      obtain ⟨hm_pos, hm_lt1⟩ := su2MeanCos_pos_and_lt_one hκ
      obtain ⟨hT_lo, hT_hi⟩ := su2TildeA_enclosure hκ hx1 hx2
      unfold su2BeckmannA
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by linarith)]
      have hT_le2 : su2TildeA κ x ≤ 2 := by nlinarith
      have hexp_le : Real.exp (κ * x) ≤ Real.exp κ := Real.exp_le_exp.mpr (by nlinarith)
      calc Real.exp (κ * x) * su2TildeA κ x ≤ Real.exp κ * 2 :=
            mul_le_mul hexp_le hT_le2 (by linarith) (Real.exp_pos _).le
        _ = 2 * Real.exp κ := mul_comm _ _
    have hbdry : |Real.cos φ * (su2BeckmannA κ (1 - δ) * M (1 - δ) -
        su2BeckmannA κ (-1 + δ) * M (-1 + δ))| ≤ (32 * Real.pi / 3) * Real.exp κ * MF * δ := by
      have hM1 := hM_bdd (1 - δ) (by linarith) (by linarith)
      have hM2 := hM_bdd (-1 + δ) (by linarith) (by linarith)
      have h1d : 1 - (1 - δ) ^ 2 ≤ 2 * δ := by nlinarith
      have h2d : 1 - (-1 + δ) ^ 2 ≤ 2 * δ := by nlinarith
      have hM1' : |M (1 - δ)| ≤ (8 * Real.pi / 3) * MF * δ := by
        have hle := mul_le_mul_of_nonneg_left h1d (by positivity : (0 : ℝ) ≤ (4 * Real.pi / 3) * MF)
        linarith
      have hM2' : |M (-1 + δ)| ≤ (8 * Real.pi / 3) * MF * δ := by
        have hle := mul_le_mul_of_nonneg_left h2d (by positivity : (0 : ℝ) ≤ (4 * Real.pi / 3) * MF)
        linarith
      have ha1 := ha_bdd (1 - δ) (by linarith) (by linarith)
      have ha2 := ha_bdd (-1 + δ) (by linarith) (by linarith)
      have hp1 : |su2BeckmannA κ (1 - δ) * M (1 - δ)| ≤ (16 * Real.pi / 3) * Real.exp κ * MF * δ := by
        rw [abs_mul]
        calc |su2BeckmannA κ (1 - δ)| * |M (1 - δ)|
            ≤ (2 * Real.exp κ) * ((8 * Real.pi / 3) * MF * δ) :=
              mul_le_mul ha1 hM1' (abs_nonneg _) (by positivity)
          _ = (16 * Real.pi / 3) * Real.exp κ * MF * δ := by ring
      have hp2 : |su2BeckmannA κ (-1 + δ) * M (-1 + δ)| ≤ (16 * Real.pi / 3) * Real.exp κ * MF * δ := by
        rw [abs_mul]
        calc |su2BeckmannA κ (-1 + δ)| * |M (-1 + δ)|
            ≤ (2 * Real.exp κ) * ((8 * Real.pi / 3) * MF * δ) :=
              mul_le_mul ha2 hM2' (abs_nonneg _) (by positivity)
          _ = (16 * Real.pi / 3) * Real.exp κ * MF * δ := by ring
      have hsub := abs_sub (su2BeckmannA κ (1 - δ) * M (1 - δ)) (su2BeckmannA κ (-1 + δ) * M (-1 + δ))
      rw [abs_mul]
      calc |Real.cos φ| * |su2BeckmannA κ (1 - δ) * M (1 - δ) - su2BeckmannA κ (-1 + δ) * M (-1 + δ)|
          ≤ 1 * ((32 * Real.pi / 3) * Real.exp κ * MF * δ) :=
            mul_le_mul (Real.abs_cos_le_one φ) (by linarith) (abs_nonneg _) zero_le_one
        _ = (32 * Real.pi / 3) * Real.exp κ * MF * δ := one_mul _
    have hS_sub : (∫ x in (-1 + δ)..(1 - δ), S x) =
        (∫ x in (-1 + δ)..(1 - δ), ball3UnitIntegral x (Jdot x)) -
        Real.cos φ * (su2BeckmannA κ (1 - δ) * M (1 - δ) -
          su2BeckmannA κ (-1 + δ) * M (-1 + δ)) := by linarith
    rw [hS_sub]
    have htri := abs_sub (∫ x in (-1 + δ)..(1 - δ), ball3UnitIntegral x (Jdot x))
      (Real.cos φ * (su2BeckmannA κ (1 - δ) * M (1 - δ) - su2BeckmannA κ (-1 + δ) * M (-1 + δ)))
    linarith
  -- Step 4: Pass `δ → 0⁺` via `le_of_forall_pos_le_add`!
  refine le_of_forall_pos_le_add fun η hη => ?_
  let Ctot : ℝ := 2 * MS + (32 * Real.pi / 3) * Real.exp κ * MF + 1
  have hCtot_pos : 0 < Ctot := by positivity
  let δ : ℝ := min (1 / 4) (η / Ctot)
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hη hCtot_pos)
  have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_eta : Ctot * δ ≤ η := by
    have hle : δ ≤ η / Ctot := min_le_right _ _
    exact (le_div_iff₀' hCtot_pos).mp hle
  have hmain := hdelta_bound δ hδ0 hδ1
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hS_cont.intervalIntegrable (-1) (-1 + δ)) (hS_cont.intervalIntegrable (-1 + δ) (1 - δ))
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hS_cont.intervalIntegrable (-1) (1 - δ)) (hS_cont.intervalIntegrable (1 - δ) 1)
  have htail1 : |∫ x in (-1 : ℝ)..(-1 + δ), S x| ≤ MS * δ := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := -1 + δ)
      (C := MS) (f := S) fun x hx => by
        rw [uIoc_of_le (by linarith : (-1 : ℝ) ≤ -1 + δ)] at hx
        rw [Real.norm_eq_abs]; exact hMS x ⟨hx.1.le, by linarith [hx.2]⟩
    rw [Real.norm_eq_abs, show |-1 + δ - -1| = δ by rw [show -1 + δ - -1 = δ by ring, abs_of_pos hδ0]] at hnorm
    exact hnorm
  have htail2 : |∫ x in (1 - δ)..1, S x| ≤ MS * δ := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - δ) (b := (1 : ℝ))
      (C := MS) (f := S) fun x hx => by
        rw [uIoc_of_le (by linarith : 1 - δ ≤ 1)] at hx
        rw [Real.norm_eq_abs]; exact hMS x ⟨by linarith [hx.1], hx.2⟩
    rw [Real.norm_eq_abs, show |1 - (1 - δ)| = δ by rw [show 1 - (1 - δ) = δ by ring, abs_of_pos hδ0]] at hnorm
    exact hnorm
  have hfull_eq : (∫ x in (-1 : ℝ)..1, S x) =
      (∫ x in (-1 + δ)..(1 - δ), S x) +
      ((∫ x in (-1 : ℝ)..(-1 + δ), S x) + (∫ x in (1 - δ)..1, S x)) := by linarith
  change |∫ x in (-1 : ℝ)..1, S x| ≤ su2CPerp κ * (4 * Real.pi * su2Z1 κ) + η
  rw [hfull_eq]
  have htri1 := abs_add_le (∫ x in (-1 + δ)..(1 - δ), S x)
    ((∫ x in (-1 : ℝ)..(-1 + δ), S x) + (∫ x in (1 - δ)..1, S x))
  have htri2 := abs_add_le (∫ x in (-1 : ℝ)..(-1 + δ), S x) (∫ x in (1 - δ)..1, S x)
  have hC_ge : (2 * MS + (32 * Real.pi / 3) * Real.exp κ * MF) * δ ≤ η := by
    have : 2 * MS + (32 * Real.pi / 3) * Real.exp κ * MF ≤ Ctot := by dsimp only [Ctot]; linarith
    nlinarith
  linarith

end B4BeckmannLift

/-! ### Subsection 4.4: All-Angle Sharp `1 / 4` Chordal `W₁` Contraction on Literal `su2Haar` -/

section SharpQuarterW1

/-- **General All-Field, All-Direction Sharp `1 / 4` Covariance Bound for `C¹` 1-Lipschitz `F`**:
For EVERY `V, W : Fin 4 → ℝ` and EVERY `C¹` 1-Lipschitz `F : (Fin 4 → ℝ) → ℝ`:
`|Cov_V(F, qdot · W)| ≤ (1 / 4) * √(qnormSq W)`. -/
theorem su2_boltzmann_chordal_cov_c1_le_quarter (V W : Fin 4 → ℝ)
    {F : (Fin 4 → ℝ) → ℝ} {d : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hF_lip : ∀ x y : Fin 4 → ℝ, |F x - F y| ≤ qnorm (x - y))
    (hd_cont : ∀ k : Fin 4, Continuous (d k))
    (hF_deriv : ∀ x : Fin 4 → ℝ, HasFDerivAt F (qdotCLM (fun k => d k x)) x) :
    |su2Expect V (fun u => (F u.1 - su2Expect V (fun u => F u.1)) *
      (qdot u.1 W - su2Expect V (fun u => qdot u.1 W)))| ≤
      (1 / 4 : ℝ) * Real.sqrt (qnormSq W) := by
  have hF_cont : Continuous F := continuous_of_qnorm_lip hF_lip
  have hF_su2 : Continuous (fun u : SU2 => F u.1) := hF_cont.comp continuous_subtypeVal
  rcases (qnormSq_nonneg W).eq_or_lt with hW0 | hWpos
  · have hWz : W = 0 := by
      funext k
      have hs : W 0 ^ 2 + W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2 = 0 := by
        have := hW0.symm; unfold qnormSq qdot at this; linarith
      fin_cases k <;> simp <;>
        nlinarith [sq_nonneg (W 0), sq_nonneg (W 1), sq_nonneg (W 2), sq_nonneg (W 3)]
    have hq0 : ∀ u : SU2, qdot u.1 W = 0 := fun u => by rw [hWz]; unfold qdot; simp
    simp_rw [hq0, su2Expect_const_all, sub_self, mul_zero, su2Expect_const_all, abs_zero]
    positivity
  rcases (qnormSq_nonneg V).eq_or_lt with hV0 | hVpos
  · have hVz : V = 0 := by
      funext k
      have hs : V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2 = 0 := by
        have := hV0.symm; unfold qnormSq qdot at this; linarith
      fin_cases k <;> simp <;>
        nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
    have horth : qdot V W = 0 := by rw [hVz]; unfold qdot; simp
    exact su2_transverse_chordal_cov_le_quarter V W horth hF_su2 (fun u v => hF_lip u.1 v.1)
  -- Both `V ≠ 0` and `W ≠ 0`: normalize `W` to unit vector `Wu`, rotate `V` to `κ • e₀`
  -- and rotate `W₁` into the `(e₀, e₁)` plane!
  set κ : ℝ := Real.sqrt (qnormSq V)
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hVpos
  have hκ_sq : κ ^ 2 = qnormSq V := Real.sq_sqrt hVpos.le
  set nW : ℝ := Real.sqrt (qnormSq W)
  have hnW_pos : 0 < nW := Real.sqrt_pos.mpr hWpos
  have hnW_sq : nW ^ 2 = qnormSq W := Real.sq_sqrt hWpos.le
  let Wu : Fin 4 → ℝ := fun k => W k / nW
  have hWu_norm : qnormSq Wu = 1 := by
    unfold Wu qnormSq qdot
    have : W 0 ^ 2 + W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2 = nW ^ 2 := by
      unfold qnormSq qdot at hnW_sq; linarith
    field_simp [hnW_pos.ne']; linarith
  have hW_scale : ∀ u : SU2, qdot u.1 W = nW * qdot u.1 Wu := fun u => by
    unfold qdot Wu; field_simp [hnW_pos.ne']
  have hcov_scale : su2Expect V (fun u => (F u.1 - su2Expect V (fun u => F u.1)) *
      (qdot u.1 W - su2Expect V (fun u => qdot u.1 W))) =
      nW * su2Expect V (fun u => (F u.1 - su2Expect V (fun u => F u.1)) *
        (qdot u.1 Wu - su2Expect V (fun u => qdot u.1 Wu))) := by
    simp_rw [hW_scale, su2Expect_const_mul_all]
    have heq : (fun u : SU2 => (F u.1 - su2Expect V (fun u => F u.1)) *
        (nW * qdot u.1 Wu - nW * su2Expect V (fun u => qdot u.1 Wu))) =
        fun u => nW * ((F u.1 - su2Expect V (fun u => F u.1)) *
          (qdot u.1 Wu - su2Expect V (fun u => qdot u.1 Wu))) := funext fun u => by ring
    rw [heq, su2Expect_const_mul_all]
  rw [hcov_scale, abs_mul, abs_of_pos hnW_pos]
  -- Reduce to proving `|Cov_V(F, qdot · Wu)| ≤ 1 / 4`
  suffices hunit : |su2Expect V (fun u => (F u.1 - su2Expect V (fun u => F u.1)) *
      (qdot u.1 Wu - su2Expect V (fun u => qdot u.1 Wu)))| ≤ 1 / 4 by
    nlinarith
  -- Step A: Right-multiply by `a = V / κ ∈ SU2` to align `V` to `V0 = κ • e₀`
  let a : SU2 := ⟨fun k => V k / κ, by
    have : V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2 = κ ^ 2 := by
      unfold qnormSq qdot at hκ_sq; linarith
    field_simp [hκ_pos.ne']; linarith⟩
  let V0 : Fin 4 → ℝ := fun k => κ * e0Vec k
  let W1 : Fin 4 → ℝ := SU2.qmul Wu (SU2.qconj a.1)
  let F1 : (Fin 4 → ℝ) → ℝ := fun x => F (qmulRightCLM a x)
  let d1 : Fin 4 → (Fin 4 → ℝ) → ℝ := fun k x =>
    qdot (fun j => d j (qmulRightCLM a x)) (qmulRightCLM a (Pi.single k 1))
  obtain ⟨hF1_lip, hd1_cont, hF1_deriv⟩ :=
    c1_lip_comp_isometry (qmulRightCLM a) (qmulRightCLM_normSq a) hF_lip hd_cont hF_deriv
  have hW1_norm : qnormSq W1 = 1 := by
    have h1 : qnormSq W1 = qnormSq (qmulRightCLM a⁻¹ Wu) := rfl
    rw [h1, qmulRightCLM_normSq, hWu_norm]
  have hrotA : ∀ u : SU2, qdot (u * a).1 V = qdot u.1 V0 ∧ qdot (u * a).1 Wu = qdot u.1 W1 := by
    intro u
    have hVa : ∀ k : Fin 4, V k = κ * a.1 k := fun k => by
      change V k = κ * (V k / κ); field_simp [hκ_pos.ne']
    have ha1 := a.2
    constructor
    · dsimp only [V0]; rw [qdot_e0_mul]
      change qdot (SU2.qmul u.1 a.1) V = κ * u.1 0
      unfold qdot
      rw [hVa 0, hVa 1, hVa 2, hVa 3]
      simp only [SU2.qmul]
      calc (u.1 0 * a.1 0 - u.1 1 * a.1 1 - u.1 2 * a.1 2 - u.1 3 * a.1 3) * (κ * a.1 0) +
          (u.1 0 * a.1 1 + u.1 1 * a.1 0 + u.1 2 * a.1 3 - u.1 3 * a.1 2) * (κ * a.1 1) +
          (u.1 0 * a.1 2 - u.1 1 * a.1 3 + u.1 2 * a.1 0 + u.1 3 * a.1 1) * (κ * a.1 2) +
          (u.1 0 * a.1 3 + u.1 1 * a.1 2 - u.1 2 * a.1 1 + u.1 3 * a.1 0) * (κ * a.1 3)
          = κ * u.1 0 * (a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 + a.1 3 ^ 2) := by ring
        _ = κ * u.1 0 := by rw [ha1, mul_one]
    · change qdot (SU2.qmul u.1 a.1) Wu = qdot u.1 (SU2.qmul Wu (SU2.qconj a.1))
      unfold qdot; simp [SU2.qmul, SU2.qconj]; ring
  have hZA : su2Z V = su2Z V0 := by
    unfold su2Z; rw [← integral_su2Haar_mul_right a]
    apply integral_congr_ae; filter_upwards with u; rw [(hrotA u).1]
  have hexpA : ∀ (h : SU2 → ℝ), su2Expect V h = su2Expect V0 (fun u => h (u * a)) := by
    intro h; unfold su2Expect; rw [hZA]; congr 1
    rw [← integral_su2Haar_mul_right a]
    apply integral_congr_ae; filter_upwards with u; rw [(hrotA u).1]
  have hcovA : su2Expect V (fun u => (F u.1 - su2Expect V (fun u => F u.1)) *
      (qdot u.1 Wu - su2Expect V (fun u => qdot u.1 Wu))) =
      su2Expect V0 (fun u => (F1 u.1 - su2Expect V0 (fun u => F1 u.1)) *
        (qdot u.1 W1 - su2Expect V0 (fun u => qdot u.1 W1))) := by
    rw [hexpA, hexpA (fun u => F u.1), hexpA (fun u => qdot u.1 Wu)]
    simp_rw [(hrotA _).2]
    rfl
  rw [hcovA]
  -- Step B: Conjugate by `q ∈ SU2` to rotate `W1` into `W0 = ![cos φ, sin φ, 0, 0]`!
  set rv : ℝ := Real.sqrt (W1 1 ^ 2 + W1 2 ^ 2 + W1 3 ^ 2)
  have hrv_nn : 0 ≤ rv := Real.sqrt_nonneg _
  have hrv_sq : rv ^ 2 = W1 1 ^ 2 + W1 2 ^ 2 + W1 3 ^ 2 := Real.sq_sqrt (by positivity)
  have hW1_split : W1 0 ^ 2 + rv ^ 2 = 1 := by
    unfold qnormSq qdot at hW1_norm; linarith
  have hW1_0_abs : -1 ≤ W1 0 ∧ W1 0 ≤ 1 := by
    have : W1 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg rv]
    exact ⟨by nlinarith, by nlinarith⟩
  set φ : ℝ := Real.arccos (W1 0)
  have hcos_φ : Real.cos φ = W1 0 := Real.cos_arccos hW1_0_abs.1 hW1_0_abs.2
  have hsin_φ : Real.sin φ = rv := by
    rw [Real.sin_arccos]
    have h1 : 1 - W1 0 ^ 2 = rv ^ 2 := by linarith
    rw [h1, Real.sqrt_sq hrv_nn]
  let W0 : Fin 4 → ℝ := ![Real.cos φ, Real.sin φ, 0, 0]
  have hexists_q : ∃ q : SU2, qconjCLM q W0 = W1 := by
    rcases hrv_nn.eq_or_lt with hrv0 | hrv_pos
    · refine ⟨1, ?_⟩
      have hz1 : W1 1 = 0 := by nlinarith [sq_nonneg (W1 2), sq_nonneg (W1 3)]
      have hz2 : W1 2 = 0 := by nlinarith [sq_nonneg (W1 1), sq_nonneg (W1 3)]
      have hz3 : W1 3 = 0 := by nlinarith [sq_nonneg (W1 1), sq_nonneg (W1 2)]
      funext k
      have h1vec : (1 : SU2).1 = ![1, 0, 0, 0] := by funext i; fin_cases i <;> rfl
      fin_cases k <;> simp [qconjCLM, SU2.qmul, SU2.qconj, h1vec, W0, hcos_φ, hsin_φ, ← hrv0, hz1, hz2, hz3]
    · have hunit3 : (W1 1 / rv) ^ 2 + (W1 2 / rv) ^ 2 + (W1 3 / rv) ^ 2 = 1 := by
        field_simp [hrv_pos.ne']; linarith
      obtain ⟨q, hq⟩ := exists_qconj_e1_eq hunit3
      refine ⟨q, ?_⟩
      have hW0_decomp : W0 = W1 0 • ![1, 0, 0, 0] + rv • ![0, 1, 0, 0] := by
        funext k; fin_cases k <;> simp [W0, hcos_φ, hsin_φ]
      have hq_e0 : qconjCLM q ![1, 0, 0, 0] = ![1, 0, 0, 0] := by
        have hq2 := q.2
        funext k
        fin_cases k
        · have := qconjCLM_coord0 q ![1, 0, 0, 0]; simpa using this
        · change SU2.qmul (SU2.qmul q.1 ![1, 0, 0, 0]) (SU2.qconj q.1) 1 = 0
          simp only [SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
        · change SU2.qmul (SU2.qmul q.1 ![1, 0, 0, 0]) (SU2.qconj q.1) 2 = 0
          simp only [SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
        · change SU2.qmul (SU2.qmul q.1 ![1, 0, 0, 0]) (SU2.qconj q.1) 3 = 0
          simp only [SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      rw [hW0_decomp, map_add, map_smul, map_smul, hq_e0, hq]
      funext k
      fin_cases k
      · simp
      · change W1 0 * 0 + rv * (W1 1 / rv) = W1 1; field_simp [hrv_pos.ne']; ring
      · change W1 0 * 0 + rv * (W1 2 / rv) = W1 2; field_simp [hrv_pos.ne']; ring
      · change W1 0 * 0 + rv * (W1 3 / rv) = W1 3; field_simp [hrv_pos.ne']; ring
  obtain ⟨q, hqW0⟩ := hexists_q
  let F2 : (Fin 4 → ℝ) → ℝ := fun x => F1 (qconjCLM q x)
  let d2 : Fin 4 → (Fin 4 → ℝ) → ℝ := fun k x =>
    qdot (fun j => d1 j (qconjCLM q x)) (qconjCLM q (Pi.single k 1))
  obtain ⟨hF2_lip, hd2_cont, hF2_deriv⟩ :=
    c1_lip_comp_isometry (qconjCLM q) (qconjCLM_normSq q) hF1_lip hd1_cont hF1_deriv
  have hrotB : ∀ u : SU2,
      qdot (q * u * q⁻¹).1 V0 = qdot u.1 V0 ∧
      qdot (q * u * q⁻¹).1 W1 = qdot u.1 W0 := by
    intro u
    have hqu : (q * u * q⁻¹).1 = qconjCLM q u.1 := rfl
    constructor
    · dsimp only [V0]; rw [qdot_e0_mul, qdot_e0_mul, hqu, qconjCLM_coord0]
    · rw [hqu, ← hqW0, qconjCLM_qdot]
  have hexpB : ∀ (h : SU2 → ℝ), su2Expect V0 h = su2Expect V0 (fun u => h (q * u * q⁻¹)) := by
    intro h; unfold su2Expect; congr 1
    have htr : ∫ u : SU2, h (q * u * q⁻¹) * Real.exp (qdot (q * u * q⁻¹).1 V0) ∂su2Haar =
        ∫ u : SU2, h u * Real.exp (qdot u.1 V0) ∂su2Haar := by
      simpa [mul_assoc] using
        (integral_su2Haar_mul_left q (fun u => h (u * q⁻¹) * Real.exp (qdot (u * q⁻¹).1 V0))).trans
        (integral_su2Haar_mul_right q⁻¹ (fun u => h u * Real.exp (qdot u.1 V0)))
    rw [← htr]
    apply integral_congr_ae; filter_upwards with u; rw [(hrotB u).1]
  have hcovB : su2Expect V0 (fun u => (F1 u.1 - su2Expect V0 (fun u => F1 u.1)) *
      (qdot u.1 W1 - su2Expect V0 (fun u => qdot u.1 W1))) =
      su2Expect V0 (fun u => (F2 u.1 - su2Expect V0 (fun u => F2 u.1)) *
        (qdot u.1 W0 - su2Expect V0 (fun u => qdot u.1 W0))) := by
    rw [hexpB, hexpB (fun u => F1 u.1), hexpB (fun u => qdot u.1 W1)]
    simp_rw [(hrotB _).2]
    rfl
  rw [hcovB]
  have hcan := su2_boltzmann_chordal_cov_canonical_le hκ_pos φ hF2_lip hd2_cont hF2_deriv
  have hlt := (su2_b4_beckmann_all_angle_le_quarter hκ_pos φ).2
  exact hcan.trans hlt.le

/-- **Sharp `1 / 4` Chordal `W₁` Bound for `C¹` 1-Lipschitz `F` via MVT**. -/
theorem su2_boltzmann_chordal_lipschitz_quarter_of_c1 (V V' : Fin 4 → ℝ)
    {F : (Fin 4 → ℝ) → ℝ} {d : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hF_lip : ∀ x y : Fin 4 → ℝ, |F x - F y| ≤ qnorm (x - y))
    (hd_cont : ∀ k : Fin 4, Continuous (d k))
    (hF_deriv : ∀ x : Fin 4 → ℝ, HasFDerivAt F (qdotCLM (fun k => d k x)) x) :
    |su2Expect V' (fun u => F u.1) - su2Expect V (fun u => F u.1)| ≤
      (1 / 4 : ℝ) * Real.sqrt (qnormSq (V' - V)) := by
  have hF_su2 : Continuous (fun u : SU2 => F u.1) :=
    (continuous_of_qnorm_lip hF_lip).comp continuous_subtypeVal
  let W : Fin 4 → ℝ := V' - V
  let Vt : ℝ → Fin 4 → ℝ := fun t k => V k + t * W k
  let g : ℝ → ℝ := fun t => su2Expect (Vt t) (fun u => F u.1)
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖su2Expect (Vt t) (fun u => (F u.1 - su2Expect (Vt t) (fun u => F u.1)) *
        (qdot u.1 W - su2Expect (Vt t) (fun u => qdot u.1 W)))‖ ≤
      (1 / 4 : ℝ) * Real.sqrt (qnormSq W) := fun t _ => by
    rw [Real.norm_eq_abs]
    exact su2_boltzmann_chordal_cov_c1_le_quarter (Vt t) W hF_lip hd_cont hF_deriv
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (C := (1 / 4 : ℝ) * Real.sqrt (qnormSq W))
    (fun t _ => (hasDerivAt_su2Expect_line_all V W hF_su2 t).hasDerivWithinAt)
    hbound (convex_Icc (0 : ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = su2Expect V (fun u => F u.1) := by unfold g Vt; congr 1; funext k; simp
  have hg1 : g 1 = su2Expect V' (fun u => F u.1) := by unfold g Vt W; congr 1; funext k; simp
  rw [hg1, hg0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt

/-- **SHARP All-Angle `1 / 4` Chordal `W₁` Bound Directly on Literal `YMMassGap.su2Haar`**:
For EVERY `V, V' : Fin 4 → ℝ`, EVERY `L ≥ 0`, and EVERY chordal `L`-Lipschitz function
`f : SU2 → ℝ` (`∀ u v, |f u - f v| ≤ L * su2ChordDist u v`, NO `C¹` hypothesis!):
`|su2Expect V' f - su2Expect V f| ≤ (L / 4) * √(qnormSq (V' - V))`. -/
theorem su2_boltzmann_chordal_lipschitz_quarter_of_lip (V V' : Fin 4 → ℝ)
    {L : ℝ} (hL : 0 ≤ L) {f : SU2 → ℝ}
    (hlip : ∀ u v : SU2, |f u - f v| ≤ L * su2ChordDist u v) :
    |su2Expect V' f - su2Expect V f| ≤ (L / 4) * Real.sqrt (qnormSq (V' - V)) := by
  have hunit : ∀ {g : SU2 → ℝ}, (∀ u v : SU2, |g u - g v| ≤ su2ChordDist u v) →
      |su2Expect V' g - su2Expect V g| ≤ (1 / 4 : ℝ) * Real.sqrt (qnormSq (V' - V)) := by
    intro g hglip
    have hg_cont : Continuous g := continuous_of_su2ChordDist_lip (L := 1) (by simpa using hglip)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨F, d, hF_lip, hF_approx, hd_cont, hF_deriv⟩ :=
      exists_c1_lip_approx_on_r4 hglip (half_pos hε)
    have hF_su2 : Continuous (fun u : SU2 => F u.1) :=
      (continuous_of_qnorm_lip hF_lip).comp continuous_subtypeVal
    have hmain := su2_boltzmann_chordal_lipschitz_quarter_of_c1 V V' hF_lip hd_cont hF_deriv
    have he1 : |su2Expect V' (fun u => F u.1) - su2Expect V' g| ≤ ε / 2 :=
      abs_su2Expect_sub_le_of_uniform V' hF_su2 hg_cont hF_approx
    have he2 : |su2Expect V (fun u => F u.1) - su2Expect V g| ≤ ε / 2 :=
      abs_su2Expect_sub_le_of_uniform V hF_su2 hg_cont hF_approx
    have htri : |su2Expect V' g - su2Expect V g| ≤
        |su2Expect V' g - su2Expect V' (fun u => F u.1)| +
        |su2Expect V' (fun u => F u.1) - su2Expect V (fun u => F u.1)| +
        |su2Expect V (fun u => F u.1) - su2Expect V g| := by
      calc |su2Expect V' g - su2Expect V g|
          = |(su2Expect V' g - su2Expect V' (fun u => F u.1)) +
              ((su2Expect V' (fun u => F u.1) - su2Expect V (fun u => F u.1)) +
              (su2Expect V (fun u => F u.1) - su2Expect V g))| := by ring_nf
        _ ≤ |su2Expect V' g - su2Expect V' (fun u => F u.1)| +
              |(su2Expect V' (fun u => F u.1) - su2Expect V (fun u => F u.1)) +
              (su2Expect V (fun u => F u.1) - su2Expect V g)| := abs_add_le _ _
        _ ≤ _ := by
            have h2 := abs_add_le
              (su2Expect V' (fun u => F u.1) - su2Expect V (fun u => F u.1))
              (su2Expect V (fun u => F u.1) - su2Expect V g)
            linarith
    rw [abs_sub_comm (su2Expect V' g) (su2Expect V' (fun u => F u.1))] at htri
    linarith
  rcases hL.eq_or_lt with rfl | hLpos
  · have hconst : ∀ u : SU2, f u = f 1 := fun u => by
      have h0 := hlip u 1
      simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at h0
      exact h0
    have hfeq : f = fun _ => f 1 := funext hconst
    rw [hfeq, su2Expect_const_all, su2Expect_const_all, sub_self, abs_zero]
    simp
  · let g : SU2 → ℝ := fun u => (1 / L) * f u
    have hglip : ∀ u v : SU2, |g u - g v| ≤ su2ChordDist u v := by
      intro u v
      dsimp only [g]
      rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hLpos), one_div,
        inv_mul_le_iff₀ hLpos]
      exact hlip u v
    have hg := hunit hglip
    have he1 : su2Expect V' g = (1 / L) * su2Expect V' f := su2Expect_const_mul_all V' (1 / L) f
    have he2 : su2Expect V g = (1 / L) * su2Expect V f := su2Expect_const_mul_all V (1 / L) f
    rw [he1, he2, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hLpos), one_div,
      inv_mul_le_iff₀ hLpos] at hg
    calc |su2Expect V' f - su2Expect V f|
        ≤ L * ((1 / 4 : ℝ) * Real.sqrt (qnormSq (V' - V))) := hg
      _ = (L / 4) * Real.sqrt (qnormSq (V' - V)) := by ring

end SharpQuarterW1

end Results.YMLiteral4DSU2
