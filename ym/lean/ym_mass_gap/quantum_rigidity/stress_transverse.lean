module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Spatial translation charge lower bounds (`docs/ym/wightman/stress-transverse.md`)

Formalizes the core inequalities and algebraic identities (1)–(10) of
`docs/ym/wightman/stress-transverse.md`:
1. §1 Pole-free case: `u ≤ 1 + √j`, `u (6 + u) ≤ 4 j`, `A(t) ≥ 3 j / (7 t (6 + u)) ≥ 3 u / (28 t)`,
   divergence `∫_1^T A(t) dt → ∞` when `F(T) = T⁶ P(T) → 0`, unboundedness of `t (log t)² A(t)`,
   and converse integrability of `A(t)` when a massless pole is present.
2. §2 Spin-2 traceless symmetric projection tensor `P_{ijkl}`: idempotence, trace annihilation,
   and the exact ratio `P_{01,01} / P_{00,00} = (1/2) / (2/3) = 3 / 4`.
3. §4 Massless pole forcing: `σ((0, x]) ≳ (x / log(1/x))¹⁶` and `A₂(t) ≳ t⁻¹⁵ (log t)⁻¹⁶`,
   plus the limsup forcing argument from `∫ (1 + R m)⁻ᴺ dσ ≥ c R⁻¹⁶`.
4. §6 Lower edge comparison `Γ ≤ Γ₂ ≤ 2 Γ` (Equation (8)).
5. §7 Unified late-time lower bound (Equation (9)):
   `F(t) - F(s) ≤ (1/2) ((s/t)² - 1) u(t) F(t)`, `∃ b > 1, b⁶ exp(-(b - 1)) < 1/4`,
   and the two-branch closure `A(t) ≥ c H(t) / (t¹⁵ ℓ(t)¹⁶)`.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Real Filter Set Finset
open scoped Topology
namespace YMMassGap.StressTransverse

/-! ## Section 1: §1 Pole-free case and converse integrability -/

/-- From `4 u ≤ j`, `0 ≤ u`, and `u ≤ 1 + √j`, derives `u (6 + u) ≤ 4 j`
(in fact `u (6 + u) ≤ 3 j` for `u ≥ 2` and `≤ 2 j` for `u ≤ 2`). -/
theorem pole_free_u_quadratic {u j : ℝ} (hu : 0 ≤ u) (h4u : 4 * u ≤ j)
    (hsqrt : u ≤ 1 + Real.sqrt j) : u * (6 + u) ≤ 4 * j := by
  by_cases h2 : u ≤ 2
  · nlinarith
  · push Not at h2
    have hj : 0 ≤ j := by linarith
    have h1 : u - 1 ≤ Real.sqrt j := by linarith
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ u - 1) h1 2
    rw [Real.sq_sqrt hj] at hsq
    nlinarith

/-- Pole-free lower bound on `A(t)` (`docs/ym/wightman/stress-transverse.md` §1):
given `P > 0`, `t > 0`, `U = u P`, `J = j P`, `0 ≤ u`, `4 u ≤ j`, `u ≤ 1 + √j`,
`D ≤ (7 / (3 t²)) (6 P + U)`, and `J / (t³ D) ≤ A`,
we have `3 u / (28 t) ≤ 3 j / (7 t (6 + u)) ≤ A`. -/
theorem pole_free_A_lower {A D J P U t u j : ℝ}
    (ht : 0 < t) (hP : 0 < P) (hD : 0 < D)
    (hu : 0 ≤ u) (hU : U = u * P) (hJ : J = j * P)
    (h4u : 4 * u ≤ j) (hsqrt : u ≤ 1 + Real.sqrt j)
    (hD_le : D ≤ 7 / (3 * t ^ 2) * (6 * P + U))
    (hA_ge : J / (t ^ 3 * D) ≤ A) :
    3 * u / (28 * t) ≤ 3 * j / (7 * t * (6 + u)) ∧
    3 * j / (7 * t * (6 + u)) ≤ A := by
  have hquad := pole_free_u_quadratic hu h4u hsqrt
  have h6u : 0 < 6 + u := by linarith
  have hj : 0 ≤ j := by linarith
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · refine le_trans ?_ hA_ge
    have hD_le' : t ^ 3 * D ≤ 7 * t * (6 + u) * P / 3 := by
      have hmul := mul_le_mul_of_nonneg_left hD_le (pow_pos ht 3).le
      refine hmul.trans_eq ?_
      rw [hU]
      field_simp [ht.ne']
    have hpos_rhs : 0 < 7 * t * (6 + u) * P / 3 := by positivity
    have hdiv : J / (7 * t * (6 + u) * P / 3) ≤ J / (t ^ 3 * D) :=
      div_le_div_of_nonneg_left (by rw [hJ]; positivity) (by positivity) hD_le'
    refine le_trans ?_ hdiv
    apply le_of_eq
    rw [hJ]
    field_simp [ht.ne', h6u.ne', hP.ne']

/-- If `F(t) > 0` satisfies `F'(t) = -(u(t) / t) F(t)` on `[1, ∞)` and `A(t) ≥ c * u(t) / t` (`c > 0`),
then `∫_1^T A(t) dt ≥ c * log(F(1) / F(T))`; in particular `F(T) → 0⁺` forces `∫_1^T A(t) dt → ∞`. -/
theorem pole_free_integral_diverges {F u A : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hF_pos : ∀ t ≥ 1, 0 < F t)
    (hF_deriv : ∀ t ≥ 1, HasDerivAt F (-(u t / t) * F t) t)
    (hu_int : ∀ T ≥ 1, IntervalIntegrable (fun t => u t / t) volume 1 T)
    (hA_int : ∀ T ≥ 1, IntervalIntegrable A volume 1 T)
    (hA_ge : ∀ t ≥ 1, c * (u t / t) ≤ A t)
    (hF_zero : Tendsto F atTop (𝓝 0)) :
    (∀ T ≥ 1, c * Real.log (F 1 / F T) ≤ ∫ t in (1 : ℝ)..T, A t) ∧
    Tendsto (fun T : ℝ => ∫ t in (1 : ℝ)..T, A t) atTop atTop := by
  have hlog_eq : ∀ T ≥ 1, ∫ t in (1 : ℝ)..T, u t / t = Real.log (F 1 / F T) := by
    intro T hT
    have hderiv : ∀ t ∈ uIcc (1 : ℝ) T,
        HasDerivAt (fun x : ℝ => -Real.log (F x)) (u t / t) t := by
      intro t ht
      rw [uIcc_of_le hT] at ht
      have hFt : F t ≠ 0 := (hF_pos t ht.1).ne'
      have hd := ((hF_deriv t ht.1).log hFt).neg
      exact hd.congr_deriv (by field_simp [hFt])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hu_int T hT),
      Real.log_div (hF_pos 1 (le_refl 1)).ne' (hF_pos T hT).ne']
    ring
  have hbound : ∀ T ≥ 1, c * Real.log (F 1 / F T) ≤ ∫ t in (1 : ℝ)..T, A t := by
    intro T hT
    rw [← hlog_eq T hT, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hT ((hu_int T hT).const_mul c) (hA_int T hT)
      (fun t ht => hA_ge t ht.1)
  refine ⟨hbound, ?_⟩
  have hratio : Tendsto (fun T : ℝ => F 1 / F T) atTop atTop := by
    have hF_nhds : Tendsto F atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within F hF_zero
        (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht; exact hF_pos t ht)
    have hinv : Tendsto (fun T : ℝ => (F T)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp hF_nhds
    have hmul : Tendsto (fun T : ℝ => F 1 * (F T)⁻¹) atTop atTop :=
      Tendsto.const_mul_atTop (hF_pos 1 (le_refl 1)) hinv
    simpa [div_eq_mul_inv] using hmul
  have hlim : Tendsto (fun T : ℝ => c * Real.log (F 1 / F T)) atTop atTop :=
    Tendsto.const_mul_atTop hc (Real.tendsto_log_atTop.comp hratio)
  exact tendsto_atTop_mono' atTop
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT; exact hbound T hT) hlim

/-- If `∫_2^T A(t) dt → ∞`, then `t (log t)² A(t)` is unbounded above on `[2, ∞)`
(i.e. `limsup t (log t)² A(t) = ∞`, `docs/ym/wightman/stress-transverse.md` opening bullet 1). -/
theorem divergent_integral_implies_unbounded_t_log_sq {A : ℝ → ℝ}
    (hA_int : ∀ T ≥ 2, IntervalIntegrable A volume 2 T)
    (hdiv : Tendsto (fun T : ℝ => ∫ t in (2 : ℝ)..T, A t) atTop atTop) :
    ∀ M : ℝ, ∃ t ≥ 2, M < t * Real.log t ^ 2 * A t := by
  intro M
  by_contra h
  push Not at h
  -- For every `T ≥ 2`, `∫_2^T A(t) dt ≤ max M 0 * ∫_2^T 1 / (t (log t)²) dt ≤ max M 0 / log 2`.
  set K := max M 0
  have hK : 0 ≤ K := le_max_right M 0
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbound : ∀ T ≥ 2, ∫ t in (2 : ℝ)..T, A t ≤ K / Real.log 2 := by
    intro T hT
    have hinv_int : ∫ t in (2 : ℝ)..T, K / (t * Real.log t ^ 2) =
        K * (1 / Real.log 2 - 1 / Real.log T) := by
      have hd : ∀ t ∈ uIcc (2 : ℝ) T,
          HasDerivAt (fun x : ℝ => -K / Real.log x) (K / (t * Real.log t ^ 2)) t := by
        intro t ht
        rw [uIcc_of_le hT] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
        have h1 := (hasDerivAt_const t (-K)).div (Real.hasDerivAt_log ht0.ne') hlt.ne'
        exact h1.congr_deriv (by field_simp [ht0.ne', hlt.ne']; ring)
      have hcont : ContinuousOn (fun t : ℝ => K / (t * Real.log t ^ 2)) (uIcc 2 T) := by
        intro t ht
        rw [uIcc_of_le hT] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
        exact (continuousAt_const.div
          (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2))
          (mul_ne_zero ht0 (pow_ne_zero 2 hlt))).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
      ring
    have hcont : ContinuousOn (fun t : ℝ => K / (t * Real.log t ^ 2)) (uIcc 2 T) := by
      intro t ht
      rw [uIcc_of_le hT] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact (continuousAt_const.div
        (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2))
        (mul_ne_zero ht0 (pow_ne_zero 2 hlt))).continuousWithinAt
    have hmono : ∫ t in (2 : ℝ)..T, A t ≤ ∫ t in (2 : ℝ)..T, K / (t * Real.log t ^ 2) := by
      refine intervalIntegral.integral_mono_on hT (hA_int T hT) hcont.intervalIntegrable ?_
      intro t ht
      have ht2 : 2 ≤ t := ht.1
      have hpos : 0 < t * Real.log t ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_pos (Real.log_pos (by linarith)))
      rw [le_div_iff₀ hpos, mul_comm]
      exact (h t ht2).trans (le_max_left M 0)
    rw [hinv_int] at hmono
    have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
    have hsub : 1 / Real.log 2 - 1 / Real.log T ≤ 1 / Real.log 2 := by
      have : 0 ≤ 1 / Real.log T := by positivity
      linarith
    calc ∫ t in (2 : ℝ)..T, A t ≤ K * (1 / Real.log 2 - 1 / Real.log T) := hmono
      _ ≤ K * (1 / Real.log 2) := mul_le_mul_of_nonneg_left hsub hK
      _ = K / Real.log 2 := by ring
  rw [tendsto_atTop_atTop] at hdiv
  obtain ⟨T₀, hT₀⟩ := hdiv (K / Real.log 2 + 1)
  have h1 := hT₀ (max 2 T₀) (le_max_right 2 T₀)
  have h2 := hbound (max 2 T₀) (le_max_left 2 T₀)
  linarith

/-- Converse integrability in `stress-transverse.md` §1:
if `U ≥ 0`, `J(t) = -t U'(t)`, `A(t) ≤ C₀ t⁵ J(t)`, and `∫_1^T t⁵ U(t) dt ≤ B`,
then `∫_1^T A(t) dt ≤ C₀ (U(1) + 6 B)` uniformly in `T ≥ 1`. -/
theorem pole_present_A_integrable {U U' J A : ℝ → ℝ} {C₀ B : ℝ}
    (hC₀ : 0 ≤ C₀)
    (hU_nn : ∀ t ≥ 1, 0 ≤ U t)
    (hU_deriv : ∀ t ≥ 1, HasDerivAt U (U' t) t)
    (hJ_eq : ∀ t ≥ 1, J t = -t * U' t)
    (hA_le : ∀ t ≥ 1, A t ≤ C₀ * t ^ 5 * J t)
    (hA_int : ∀ T ≥ 1, IntervalIntegrable A volume 1 T)
    (hJ_int : ∀ T ≥ 1, IntervalIntegrable (fun t => t ^ 5 * J t) volume 1 T)
    (hU_int : ∀ T ≥ 1, IntervalIntegrable (fun t => t ^ 5 * U t) volume 1 T)
    (hU_bdd : ∀ T ≥ 1, ∫ t in (1 : ℝ)..T, t ^ 5 * U t ≤ B) :
    ∀ T ≥ 1, ∫ t in (1 : ℝ)..T, A t ≤ C₀ * (U 1 + 6 * B) := by
  intro T hT
  have hibp : ∫ t in (1 : ℝ)..T, (t ^ 5 * J t - 6 * (t ^ 5 * U t)) = U 1 - T ^ 6 * U T := by
    have hd : ∀ t ∈ uIcc (1 : ℝ) T,
        HasDerivAt (fun x : ℝ => -(x ^ 6 * U x)) (t ^ 5 * J t - 6 * (t ^ 5 * U t)) t := by
      intro t ht
      rw [uIcc_of_le hT] at ht
      have hprod := ((hasDerivAt_pow 6 t).mul (hU_deriv t ht.1)).neg
      exact hprod.congr_deriv (by rw [hJ_eq t ht.1]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hJ_int T hT).sub ((hU_int T hT).const_mul 6))]
    ring
  rw [intervalIntegral.integral_sub (hJ_int T hT) ((hU_int T hT).const_mul 6),
    intervalIntegral.integral_const_mul] at hibp
  have hJT : ∫ t in (1 : ℝ)..T, t ^ 5 * J t ≤ U 1 + 6 * B := by
    have hT6U : 0 ≤ T ^ 6 * U T := mul_nonneg (by positivity) (hU_nn T hT)
    linarith [hU_bdd T hT]
  have hmono : ∫ t in (1 : ℝ)..T, A t ≤ C₀ * ∫ t in (1 : ℝ)..T, t ^ 5 * J t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hT (hA_int T hT) ((hJ_int T hT).const_mul C₀) ?_
    intro t ht
    calc A t ≤ C₀ * t ^ 5 * J t := hA_le t ht.1
      _ = C₀ * (t ^ 5 * J t) := by ring
  exact hmono.trans (mul_le_mul_of_nonneg_left hJT hC₀)

/-! ## Section 2: §2 Spin-2 traceless symmetric projection tensor and ratio `3 / 4` -/

/-- The 3D traceless symmetric rotation projector `P_{ijkl} = (δ_{ik}δ_{jl} + δ_{il}δ_{jk})/2 - δ_{ij}δ_{kl}/3`. -/
def tracelessProj (i j k l : Fin 3) : ℝ :=
  ((if i = k ∧ j = l then (1 : ℝ) else 0) + (if i = l ∧ j = k then 1 else 0)) / 2 -
  (if i = j ∧ k = l then (1 : ℝ) else 0) / 3

/-- Exact entries `P_{01,01} = 1/2`, `P_{00,00} = 2/3`, and their ratio `3 / 4`
(`docs/ym/wightman/stress-transverse.md` §2). -/
theorem traceless_proj_ratio :
    tracelessProj 0 1 0 1 = 1 / 2 ∧
    tracelessProj 0 0 0 0 = 2 / 3 ∧
    tracelessProj 0 1 0 1 / tracelessProj 0 0 0 0 = 3 / 4 := by
  simp only [tracelessProj]
  norm_num

/-- `tracelessProj` annihilates the trace: `∑_i P_{iikl} = 0`. -/
theorem traceless_proj_trace_zero (k l : Fin 3) :
    ∑ i : Fin 3, tracelessProj i i k l = 0 := by
  fin_cases k <;> fin_cases l <;>
    simp [tracelessProj, Fin.sum_univ_three]

/-- `tracelessProj` is idempotent on symmetric tensors: `∑_{a,b} P_{ijab} P_{abkl} = P_{ijkl}`. -/
theorem traceless_proj_idempotent (i j k l : Fin 3) :
    ∑ a : Fin 3, ∑ b : Fin 3, tracelessProj i j a b * tracelessProj a b k l =
      tracelessProj i j k l := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [tracelessProj, Fin.sum_univ_three] <;> norm_num

/-! ## Section 3: §4 & §6 Pole forcing and lower-edge comparison `Γ ≤ Γ₂ ≤ 2 Γ` -/

/-- Pole-forcing cumulative lower bound (`docs/ym/wightman/stress-transverse.md` §4):
from `c R⁻¹⁴ ≤ C' R² (σ + ρ^(2k))` with `R = 16 k / x` and `C' R¹⁶ ρ^(2k) ≤ c / 2`,
we obtain `σ ≥ (c / (2 C' 16¹⁶)) (x / k)¹⁶`. -/
theorem pole_sigma_lower {c C' ρ x σ : ℝ} {k : ℕ}
    (hc : 0 < c) (hC' : 0 < C') (hx : 0 < x) (hk : 0 < (k : ℝ))
    (hstep : c * (16 * (k : ℝ) / x) ^ (-(14 : ℤ)) ≤
      C' * (16 * (k : ℝ) / x) ^ 2 * (σ + ρ ^ (2 * k)))
    (htail : C' * (16 * (k : ℝ) / x) ^ 16 * ρ ^ (2 * k) ≤ c / 2) :
    c / (2 * C' * 16 ^ 16) * (x / (k : ℝ)) ^ 16 ≤ σ := by
  set R := 16 * (k : ℝ) / x
  have hR : 0 < R := by positivity
  have hmul := mul_le_mul_of_nonneg_left hstep (pow_pos hR 14).le
  have hLHS : R ^ 14 * (c * R ^ (-(14 : ℤ))) = c := by
    rw [zpow_neg]
    field_simp [hR.ne']
  have hRHS : R ^ 14 * (C' * R ^ 2 * (σ + ρ ^ (2 * k))) =
      C' * R ^ 16 * σ + C' * R ^ 16 * ρ ^ (2 * k) := by ring
  rw [hLHS, hRHS] at hmul
  have h1 : c / 2 ≤ C' * R ^ 16 * σ := by linarith
  have h2 : c / (2 * C' * R ^ 16) ≤ σ := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine le_trans ?_ h2
  apply le_of_eq
  dsimp [R]
  field_simp [hC'.ne', hx.ne', hk.ne']

/-- Spin-two lower bound `A₂(t) ≥ c' t⁻¹⁵ (log t)⁻¹⁶` from `J₂(a) ≥ c₁ a⁻⁴ σ`,
`A₂(t) ≥ 2 J₂(a) / (a³ D(t))`, `D(t) ≤ C_D t⁻⁸`, `t ≤ a ≤ 2 t`, and
`σ ≥ c₂ (a log a)⁻¹⁶` (`docs/ym/wightman/stress-transverse.md` §4). -/
theorem pole_A2_lower {A₂ J₂ D σ t a c₁ c₂ CD : ℝ}
    (ht : 2 ≤ t) (ha_ge : t ≤ a) (ha_le : a ≤ 2 * t)
    (hD : 0 < D) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hCD : 0 < CD)
    (hJ₂ : c₁ * a⁻¹ ^ 4 * σ ≤ J₂)
    (hA₂ : 2 * J₂ / (a ^ 3 * D) ≤ A₂)
    (hD_le : D ≤ CD * t⁻¹ ^ 8)
    (hσ : c₂ / (a * Real.log a) ^ 16 ≤ σ) :
    (2 * c₁ * c₂ / (2 ^ 39 * CD)) / (t ^ 15 * Real.log t ^ 16) ≤ A₂ := by
  have ht0 : 0 < t := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le ht0 ha_ge
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
  have hloga_pos : 0 < Real.log a := Real.log_pos (by linarith)
  have hloga_le : Real.log a ≤ 2 * Real.log t := by
    have h1 : Real.log a ≤ Real.log (2 * t) := Real.log_le_log ha0 ha_le
    have h2 : Real.log (2 * t) = Real.log 2 + Real.log t := Real.log_mul (by norm_num) ht0.ne'
    have h3 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
    linarith
  have hσ_t : c₂ / (4 * t * Real.log t) ^ 16 ≤ σ := by
    refine le_trans ?_ hσ
    refine div_le_div_of_nonneg_left hc₂.le (pow_pos (mul_pos ha0 hloga_pos) 16) ?_
    refine pow_le_pow_left₀ (mul_pos ha0 hloga_pos).le ?_ 16
    calc a * Real.log a ≤ (2 * t) * (2 * Real.log t) :=
          mul_le_mul ha_le hloga_le hloga_pos.le (by positivity)
      _ = 4 * t * Real.log t := by ring
  have hJ₂_t : c₁ * (2 * t)⁻¹ ^ 4 * (c₂ / (4 * t * Real.log t) ^ 16) ≤ J₂ := by
    refine le_trans ?_ hJ₂
    have hinv : (2 * t)⁻¹ ^ 4 ≤ a⁻¹ ^ 4 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ ha0 ha_le) 4
    exact mul_le_mul (mul_le_mul_of_nonneg_left hinv hc₁.le) hσ_t (by positivity) (by positivity)
  have hden : a ^ 3 * D ≤ (2 * t) ^ 3 * (CD * t⁻¹ ^ 8) :=
    mul_le_mul (pow_le_pow_left₀ ha0.le ha_le 3) hD_le hD.le (by positivity)
  refine le_trans ?_ hA₂
  have hstep : 2 * (c₁ * (2 * t)⁻¹ ^ 4 * (c₂ / (4 * t * Real.log t) ^ 16)) /
      ((2 * t) ^ 3 * (CD * t⁻¹ ^ 8)) ≤ 2 * J₂ / (a ^ 3 * D) := by
    calc 2 * (c₁ * (2 * t)⁻¹ ^ 4 * (c₂ / (4 * t * Real.log t) ^ 16)) /
          ((2 * t) ^ 3 * (CD * t⁻¹ ^ 8))
        ≤ 2 * (c₁ * (2 * t)⁻¹ ^ 4 * (c₂ / (4 * t * Real.log t) ^ 16)) / (a ^ 3 * D) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ ≤ 2 * J₂ / (a ^ 3 * D) := div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine le_trans ?_ hstep
  apply le_of_eq
  field_simp [ht0.ne', hlogt.ne', hCD.ne']
  ring

/-- Lower-edge comparison `Γ ≤ Γ₂ ≤ 2 Γ` (`docs/ym/wightman/stress-transverse.md` §6 Equation (8)):
if `Γ ≤ Γ₂` and for every `0 < M < Γ₂` and `0 < λ < 1/2`, `c R⁻⁷ exp(-R Γ) ≤ C R / cosh(λ M R)`
holds for all sufficiently large `R`, then `Γ₂ ≤ 2 Γ`. -/
theorem lower_edge_comparison {Γ Γ₂ : ℝ} (hΓ_nn : 0 ≤ Γ) (hle : Γ ≤ Γ₂)
    (hcheb : ∀ M, 0 < M → M < Γ₂ → ∀ lam, 0 < lam → lam < 1 / 2 →
      ∃ c > 0, ∃ C > 0, ∃ R₀ ≥ (1 : ℝ), ∀ R ≥ R₀,
        c * R⁻¹ ^ 7 * exp (-R * Γ) ≤ C * R / Real.cosh (lam * M * R)) :
    Γ ≤ Γ₂ ∧ Γ₂ ≤ 2 * Γ := by
  refine ⟨hle, ?_⟩
  by_contra hgt
  push Not at hgt
  -- Pick `M` and `lam < 1/2` so that `Γ < lam * M < Γ₂ / 2`.
  -- Specifically set `M = (Γ₂ + 2 Γ) / 2` (so `0 < M < Γ₂` and `M / 2 > Γ`),
  -- and `lam = (1 / 2 + Γ / M) / 2` (so `Γ / M < lam < 1/2`, hence `lam * M > Γ`).
  have hΓ₂_pos : 0 < Γ₂ := by linarith
  set M := (Γ₂ + 2 * Γ) / 2 with hM_def
  have hM_pos : 0 < M := by linarith
  have hM_lt : M < Γ₂ := by linarith
  have h2Γ_lt_M : 2 * Γ < M := by linarith
  set lam := (1 / 2 + Γ / M) / 2 with hlam_def
  have hlam_pos : 0 < lam := by positivity
  have hlam_lt : lam < 1 / 2 := by
    have : Γ / M < 1 / 2 := (div_lt_iff₀ hM_pos).mpr (by linarith)
    linarith
  have hgap : 0 < lam * M - Γ := by
    have h1 : Γ / M < lam := by
      have : Γ / M < 1 / 2 := (div_lt_iff₀ hM_pos).mpr (by linarith)
      linarith
    have h2 : Γ < lam * M := (div_lt_iff₀ hM_pos).mp h1
    linarith
  obtain ⟨c, hc, C, hC, R₀, hR₀, hbd⟩ := hcheb M hM_pos hM_lt lam hlam_pos hlam_lt
  -- From `c R⁻⁷ exp(-R Γ) ≤ C R / cosh(lam M R) ≤ 2 C R exp(-lam M R)`,
  -- we get `exp((lam M - Γ) R) ≤ (2 C / c) R⁸`, contradicting `R⁸ exp(-(lam M - Γ) R) → 0`.
  have hlim : Tendsto (fun R : ℝ => (2 * C / c) * (R ^ 8 * exp (-(lam * M - Γ) * R)))
      atTop (𝓝 0) := by
    have hdecay : Tendsto (fun R : ℝ => R ^ 8 * exp (-(lam * M - Γ) * R)) atTop (𝓝 0) := by
      have h1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 8
      have h2 := h1.comp (Tendsto.const_mul_atTop hgap tendsto_id)
      have hrew : ∀ R : ℝ,
          R ^ 8 * exp (-(lam * M - Γ) * R) =
            ((lam * M - Γ) ^ 8)⁻¹ * (((lam * M - Γ) * R) ^ 8 * exp (-((lam * M - Γ) * R))) := fun R => by
        rw [mul_pow, neg_mul]
        field_simp [hgap.ne']
      simp_rw [hrew]
      simpa using h2.const_mul ((lam * M - Γ) ^ 8)⁻¹
    simpa using hdecay.const_mul (2 * C / c)
  have hev := hlim.eventually (gt_mem_nhds zero_lt_one)
  rw [eventually_atTop] at hev
  obtain ⟨R₁, hR₁⟩ := hev
  set R := max R₀ R₁
  have hR_ge0 : R₀ ≤ R := le_max_left _ _
  have hR_ge1 : R₁ ≤ R := le_max_right _ _
  have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) (le_trans hR₀ hR_ge0)
  have h1 := hbd R hR_ge0
  have h2 := hR₁ R hR_ge1
  have hcosh : exp (lam * M * R) / 2 ≤ Real.cosh (lam * M * R) := by
    rw [Real.cosh_eq]
    have : 0 < exp (-(lam * M * R)) := exp_pos _
    linarith
  have hcosh_pos : 0 < Real.cosh (lam * M * R) := Real.cosh_pos _
  have h3 : C * R / Real.cosh (lam * M * R) ≤ 2 * C * R * exp (-(lam * M * R)) := by
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ C * R)
      (by positivity : 0 < exp (lam * M * R) / 2) hcosh
    refine hdiv.trans_eq ?_
    rw [Real.exp_neg]
    field_simp [(exp_pos _).ne']
  have h4 : c * R⁻¹ ^ 7 * exp (-R * Γ) ≤ 2 * C * R * exp (-(lam * M * R)) := h1.trans h3
  have h5 : 1 ≤ (2 * C / c) * (R ^ 8 * exp (-(lam * M - Γ) * R)) := by
    have hmul := mul_le_mul_of_nonneg_left h4
      (show 0 ≤ c⁻¹ * R ^ 7 * exp (R * Γ) by positivity)
    have hLHS : c⁻¹ * R ^ 7 * exp (R * Γ) * (c * R⁻¹ ^ 7 * exp (-R * Γ)) = 1 := by
      have hexp : exp (R * Γ) * exp (-R * Γ) = 1 := by
        rw [← Real.exp_add, show R * Γ + -R * Γ = 0 by ring, Real.exp_zero]
      calc c⁻¹ * R ^ 7 * exp (R * Γ) * (c * R⁻¹ ^ 7 * exp (-R * Γ))
          = (c⁻¹ * c) * (R ^ 7 * R⁻¹ ^ 7) * (exp (R * Γ) * exp (-R * Γ)) := by ring
        _ = 1 * 1 * 1 := by
            rw [inv_mul_cancel₀ hc.ne', ← mul_pow, mul_inv_cancel₀ hR_pos.ne', one_pow, hexp]
        _ = 1 := by ring
    have hRHS : c⁻¹ * R ^ 7 * exp (R * Γ) * (2 * C * R * exp (-(lam * M * R))) =
        (2 * C / c) * (R ^ 8 * exp (-(lam * M - Γ) * R)) := by
      have hexp : exp (R * Γ) * exp (-(lam * M * R)) = exp (-(lam * M - Γ) * R) := by
        rw [← Real.exp_add]; congr 1; ring
      calc c⁻¹ * R ^ 7 * exp (R * Γ) * (2 * C * R * exp (-(lam * M * R)))
          = (2 * C / c) * (R ^ 8 * (exp (R * Γ) * exp (-(lam * M * R)))) := by
            field_simp [hc.ne']
        _ = (2 * C / c) * (R ^ 8 * exp (-(lam * M - Γ) * R)) := by rw [hexp]
    linarith
  linarith

/-! ## Section 4: §7 Unified late-time lower bound (Equation (9)) -/

/-- Monotonicity drop bound (`docs/ym/wightman/stress-transverse.md` §7):
if `F'(v) = -v⁵ U(v)` and `v⁴ U(v)` is nonincreasing on `[t, s]` (`0 < t ≤ s`),
then `F(t) - F(s) ≤ (1/2) ((s / t)² - 1) * (U(t) / P(t)) * F(t)` where `F(t) = t⁶ P(t)`. -/
theorem F_drop_bound {F U : ℝ → ℝ} {t s Pt ut : ℝ}
    (ht : 0 < t) (hts : t ≤ s)
    (hFt : F t = t ^ 6 * Pt) (hut : ut * Pt = U t)
    (hderiv : ∀ v ∈ uIcc t s, HasDerivAt F (-(v ^ 5 * U v)) v)
    (hint : IntervalIntegrable (fun v => v ^ 5 * U v) volume t s)
    (hmono : ∀ v ∈ Icc t s, v ^ 4 * U v ≤ t ^ 4 * U t) :
    F t - F s ≤ (1 / 2 : ℝ) * ((s / t) ^ 2 - 1) * ut * F t := by
  have hftc : ∫ v in t..s, v ^ 5 * U v = F t - F s := by
    have hd : ∀ v ∈ uIcc t s, HasDerivAt (fun x => -F x) (v ^ 5 * U v) v := fun v hv =>
      (hderiv v hv).neg.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    ring
  have hlin_int : ∫ v in t..s, t ^ 4 * U t * v = t ^ 4 * U t * ((s ^ 2 - t ^ 2) / 2) := by
    rw [intervalIntegral.integral_const_mul]
    have hd : ∀ v ∈ uIcc t s, HasDerivAt (fun x : ℝ => x ^ 2 / 2) v v := fun v _ =>
      ((hasDerivAt_pow 2 v).div_const 2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable continuous_id _ _)]
    ring
  have hle : ∫ v in t..s, v ^ 5 * U v ≤ ∫ v in t..s, t ^ 4 * U t * v := by
    refine intervalIntegral.integral_mono_on hts hint
      (Continuous.intervalIntegrable (continuous_const.mul continuous_id) _ _) ?_
    intro v hv
    have hv0 : 0 ≤ v := le_trans ht.le hv.1
    calc v ^ 5 * U v = (v ^ 4 * U v) * v := by ring
      _ ≤ (t ^ 4 * U t) * v := mul_le_mul_of_nonneg_right (hmono v hv) hv0
  rw [hftc, hlin_int] at hle
  refine hle.trans_eq ?_
  rw [hFt, ← hut]
  field_simp [ht.ne']

/-- Existence of a fixed factor `b > 1` satisfying `b⁶ exp(-(b - 1)) < 1/4`
(`docs/ym/wightman/stress-transverse.md` §7). -/
theorem exists_b_decay : ∃ b : ℝ, 1 < b ∧ b ^ 6 * exp (-(b - 1)) < 1 / 4 := by
  refine ⟨30000, by norm_num, ?_⟩
  have h7 : (29999 : ℝ) ^ 7 / Nat.factorial 7 ≤ exp 29999 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 29999) 8
    have hterm : (29999 : ℝ) ^ 7 / Nat.factorial 7 ≤
        ∑ i ∈ Finset.range 8, (29999 : ℝ) ^ i / Nat.factorial i :=
      Finset.single_le_sum (f := fun i => (29999 : ℝ) ^ i / Nat.factorial i)
        (fun i _ => by positivity) (Finset.mem_range.mpr (by norm_num))
    exact hterm.trans h
  have hexp_pos : 0 < exp 29999 := exp_pos _
  rw [show -((30000 : ℝ) - 1) = -29999 by norm_num, Real.exp_neg, ← div_eq_mul_inv,
    div_lt_iff₀ hexp_pos]
  have hnum : (30000 : ℝ) ^ 6 < 1 / 4 * ((29999 : ℝ) ^ 7 / Nat.factorial 7) := by
    norm_num [Nat.factorial]
  linarith [mul_le_mul_of_nonneg_left h7 (by norm_num : (0 : ℝ) ≤ 1 / 4)]

/-- Pointwise kernel inequality underlying `I₄(1, b z) = b⁶ I₄(b, z) ≤ b⁶ exp(-(b - 1) z) I₄(1, z)`
for `b > 1`, `z ≥ 0`, `r ≥ 0` (`docs/ym/wightman/stress-transverse.md` §7). -/
theorem I4_kernel_scaling {b z r : ℝ} (hb : 1 ≤ b) (hz : 0 ≤ z) :
    exp (-b * Real.sqrt (z ^ 2 + r ^ 2)) ≤ exp (-(b - 1) * z) * exp (-Real.sqrt (z ^ 2 + r ^ 2)) := by
  rw [← Real.exp_add]
  apply exp_le_exp.mpr
  have hge : z ≤ Real.sqrt (z ^ 2 + r ^ 2) := by
    calc z = Real.sqrt (z ^ 2) := (Real.sqrt_sq hz).symm
      _ ≤ Real.sqrt (z ^ 2 + r ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg r])
  nlinarith

/-- Unified two-branch closure for Equation (9) of `docs/ym/wightman/stress-transverse.md`:
if `0 < H ≤ Hmax`, `1 ≤ t`, `1 ≤ ℓ`, and either `A ≥ c₁ / (t ℓ²)` (large-`u` branch) or
`A ≥ c₂ H / (t¹⁵ ℓ¹⁶)` (small-`u` spin-2 branch), then
`A ≥ min (c₁ / Hmax) c₂ * (H / (t¹⁵ ℓ¹⁶))`. -/
theorem equation_9_closure {A H Hmax t ell c₁ c₂ : ℝ}
    (hH_pos : 0 < H) (hH_le : H ≤ Hmax) (hHmax : 0 < Hmax)
    (ht : 1 ≤ t) (hell : 1 ≤ ell) (hc₁ : 0 < c₁) (_hc₂ : 0 < c₂)
    (hbranch : c₁ / (t * ell ^ 2) ≤ A ∨ c₂ * H / (t ^ 15 * ell ^ 16) ≤ A) :
    min (c₁ / Hmax) c₂ * (H / (t ^ 15 * ell ^ 16)) ≤ A := by
  have ht0 : 0 < t := by linarith
  have hell0 : 0 < ell := by linarith
  rcases hbranch with h1 | h2
  · refine le_trans ?_ h1
    have hmin : min (c₁ / Hmax) c₂ ≤ c₁ / Hmax := min_le_left _ _
    have hpow_t : t ≤ t ^ 15 := by
      calc t = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ 15 := pow_le_pow_right₀ ht (by norm_num)
    have hpow_ell : ell ^ 2 ≤ ell ^ 16 := pow_le_pow_right₀ hell (by norm_num)
    have hden : t * ell ^ 2 ≤ t ^ 15 * ell ^ 16 :=
      mul_le_mul hpow_t hpow_ell (by positivity) (by positivity)
    calc min (c₁ / Hmax) c₂ * (H / (t ^ 15 * ell ^ 16))
        ≤ (c₁ / Hmax) * (H / (t ^ 15 * ell ^ 16)) :=
          mul_le_mul_of_nonneg_right hmin (by positivity)
      _ ≤ (c₁ / Hmax) * (Hmax / (t ^ 15 * ell ^ 16)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hH_le (by positivity)) (by positivity)
      _ = c₁ / (t ^ 15 * ell ^ 16) := by field_simp [hHmax.ne']
      _ ≤ c₁ / (t * ell ^ 2) := div_le_div_of_nonneg_left hc₁.le (by positivity) hden
  · refine le_trans ?_ h2
    have hmin : min (c₁ / Hmax) c₂ ≤ c₂ := min_le_right _ _
    calc min (c₁ / Hmax) c₂ * (H / (t ^ 15 * ell ^ 16))
        ≤ c₂ * (H / (t ^ 15 * ell ^ 16)) := mul_le_mul_of_nonneg_right hmin (by positivity)
      _ = c₂ * H / (t ^ 15 * ell ^ 16) := by ring

end YMMassGap.StressTransverse
