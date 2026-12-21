import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Analytic Shift-Series Identities & Inequalities: Heat Derivative, Exponential Pressure,
# Shared-Wall Saddle Control, Clean-Wall Scales, and Magnetic/Volume Bounds

Formalizes the paper-level analytic identities and inequalities across eleven Wightman
shift-series notes:
- `docs/ym/wightman/shift-heat.md`, `shift-exponential.md`, & `shift-bulk.md`:
  logarithmic derivative quotient decomposition `D log(Y₀ / Y_s)`, pressure derivative
  `β ∂_β (40 d log β + 80 ι log log β) = 40 d + 80 ι / log β`, fixed-coupling pressure drop
  `40 d log((1 - σ α₁) / (1 - σ α₂)) > 0`, and bulk second-order Taylor remainder derivative;
- `docs/ym/wightman/shift-laplace.md`, `shift-saddle.md`, `shift-walls.md`, & `shift-clean-wall.md`:
  shared-wall quadratic adjustment `sup_{s ≥ 0} (2 C R⁴ √q s - (β - C R⁴) s²) ≤ 2 C² R⁸ q / β`,
  log-Sobolev small-Hessian relative entropy bound `I_s ≤ 2 s² E_G`, global exponential Taylor
  remainder `|e^u - 1 - u| ≤ u² e^{|u|} / 2`, stationary slice difference `1 - λ^r ≤ r (1 - λ)`
  and `|f₀| ≤ |f₀ - f_{-r}| + |f₀ - f_r| + √|f_{-r} f_r|`, clean-wall scale exponents, and status
  partition nonnegativity;
- `docs/ym/wightman/shift-logarithm.md`, `shift-magnetic.md`, `shift-volume.md`, & `shift-volume-step.md`:
  symmetrized turning identity `(a⁻¹² + k⁻¹² - (a⁻¹ - k⁻¹)²) / 2 = a⁻¹ k⁻¹`, universal
  beta-function combination `C_A (1/(24 π²) - 4/(8 π²)) = -11 C_A / (24 π²)`, walk recursion
  exponent growth `0.9² · (3/2) > 1`, normal-line weighted Cauchy–Schwarz, sublinear logarithm
  bound `log(1 + t) ≤ t^{a'} / a'`, and harmonic stopping-scale telescoping `∑ 1/b_k ≤ (1/δ) log(b_i/b_j)`.
-/

namespace YMMassGap.ShiftHeatLaplaceSaddleWalls

open BigOperators

/-! ## §1. Heat Derivative, Exponential Pressure & Bulk Remainder (`shift-heat.md`, `shift-exponential.md`, `shift-bulk.md`) -/

/-- Heat action derivative decomposition, pressure derivative Eq. (2), fixed-coupling pressure
comparison, and bulk fluctuation remainder derivative (`shift-heat.md` §§2–3,
`shift-exponential.md` §3, `shift-bulk.md` §4):
1. Quotient derivative identity: `dY₀ / Y₀ - dY_s / Y_s = (dY₀ - dY_s) / Y₀ + dY_s (Y_s - Y₀) / (Y₀ Y_s)`;
2. Pressure derivative Eq. (2): for `β > 1`, `P(β) = 40 d log β + 80 ι log(log β) + C` has
   `HasDerivAt P ((40 d + 80 ι / log β) / β) β`, so `β P'(β) = 40 d + 80 ι / log β`;
3. Fixed-coupling pressure comparison (`shift-exponential.md` §3): for `β > 0`, `σ > 0`, `d > 0`,
   `0 ≤ α₁ < α₂ < 1 / σ`, `40 d log(β(1 - σ α₁)) - 40 d log(β(1 - σ α₂)) = 40 d log((1 - σ α₁)/(1 - σ α₂)) > 0`;
4. Bulk second-order remainder derivative (`shift-bulk.md` §4):
   `(e^u - e^v - (u - v) e^v)' = v' (e^u - e^v - (u - v) e^v) + (u' - v') (e^u - e^v)`. -/
theorem heat_action_derivative_and_exponential_pressure :
    (∀ {Y₀ Y_s dY₀ dY_s : ℝ}, Y₀ ≠ 0 → Y_s ≠ 0 →
      dY₀ / Y₀ - dY_s / Y_s = (dY₀ - dY_s) / Y₀ + dY_s * (Y_s - Y₀) / (Y₀ * Y_s)) ∧
    (∀ {d ι C β : ℝ}, 1 < β →
      let P : ℝ → ℝ := fun x => 40 * d * Real.log x + 80 * ι * Real.log (Real.log x) + C
      HasDerivAt P ((40 * d + 80 * ι / Real.log β) / β) β ∧
      β * ((40 * d + 80 * ι / Real.log β) / β) = 40 * d + 80 * ι / Real.log β) ∧
    (∀ {β σ d α₁ α₂ : ℝ}, 0 < β → 0 < σ → 0 < d → 0 ≤ α₁ → α₁ < α₂ → α₂ < 1 / σ →
      40 * d * Real.log (β * (1 - σ * α₁)) - 40 * d * Real.log (β * (1 - σ * α₂)) =
        40 * d * Real.log ((1 - σ * α₁) / (1 - σ * α₂)) ∧
      0 < 40 * d * Real.log ((1 - σ * α₁) / (1 - σ * α₂))) ∧
    (∀ {u v : ℝ → ℝ} {t u' v' : ℝ},
      HasDerivAt u u' t → HasDerivAt v v' t →
      HasDerivAt (fun s => Real.exp (u s) - Real.exp (v s) - (u s - v s) * Real.exp (v s))
        (v' * (Real.exp (u t) - Real.exp (v t) - (u t - v t) * Real.exp (v t)) +
          (u' - v') * (Real.exp (u t) - Real.exp (v t))) t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Y₀ Y_s dY₀ dY_s hY0 hYs
    field_simp [hY0, hYs]; ring
  · intro d ι C β hβ P
    have hβ_pos : 0 < β := by linarith
    have hlogβ : 0 < Real.log β := Real.log_pos hβ
    have hd1 : HasDerivAt (fun x : ℝ => 40 * d * Real.log x) (40 * d * β⁻¹) β :=
      (Real.hasDerivAt_log hβ_pos.ne').const_mul (40 * d)
    have hdlog : HasDerivAt (fun x : ℝ => Real.log (Real.log x)) ((Real.log β)⁻¹ * β⁻¹) β :=
      (Real.hasDerivAt_log hlogβ.ne').comp β (Real.hasDerivAt_log hβ_pos.ne')
    have hd2 : HasDerivAt (fun x : ℝ => 80 * ι * Real.log (Real.log x))
        (80 * ι * ((Real.log β)⁻¹ * β⁻¹)) β :=
      hdlog.const_mul (80 * ι)
    have hP : HasDerivAt P ((40 * d + 80 * ι / Real.log β) / β) β := by
      refine ((hd1.add hd2).add_const C).congr_deriv ?_
      field_simp [hβ_pos.ne', hlogβ.ne']
    exact ⟨hP, by field_simp [hβ_pos.ne']⟩
  · intro β σ d α₁ α₂ hβ hσ hd hα1 h12 h2
    have h1m2 : 0 < 1 - σ * α₂ := by
      have : σ * α₂ < 1 := by rwa [lt_div_iff₀ hσ, mul_comm] at h2
      linarith
    have h1m1 : 0 < 1 - σ * α₁ := by nlinarith
    have heq : 40 * d * Real.log (β * (1 - σ * α₁)) - 40 * d * Real.log (β * (1 - σ * α₂)) =
        40 * d * Real.log ((1 - σ * α₁) / (1 - σ * α₂)) := by
      rw [Real.log_mul hβ.ne' h1m1.ne', Real.log_mul hβ.ne' h1m2.ne',
        Real.log_div h1m1.ne' h1m2.ne']
      ring
    refine ⟨heq, ?_⟩
    have hgt1 : 1 < (1 - σ * α₁) / (1 - σ * α₂) := by
      rw [one_lt_div h1m2]; nlinarith
    have hlog_pos : 0 < Real.log ((1 - σ * α₁) / (1 - σ * α₂)) := Real.log_pos hgt1
    positivity
  · intro u v t u' v' hu hv
    have heu : HasDerivAt (fun s => Real.exp (u s)) (Real.exp (u t) * u') t :=
      (Real.hasDerivAt_exp (u t)).comp t hu
    have hev : HasDerivAt (fun s => Real.exp (v s)) (Real.exp (v t) * v') t :=
      (Real.hasDerivAt_exp (v t)).comp t hv
    have hprod : HasDerivAt (fun s => (u s - v s) * Real.exp (v s))
        ((u' - v') * Real.exp (v t) + (u t - v t) * (Real.exp (v t) * v')) t :=
      (hu.sub hv).mul hev
    refine ((heu.sub hev).sub hprod).congr_deriv ?_
    ring

/-! ## §2. Shared-Wall Saddle, Exponential Remainder, Stationary Slices & Clean Walls
(`shift-laplace.md`, `shift-saddle.md`, `shift-walls.md`, `shift-clean-wall.md`) -/

/-- Shared-wall quadratic adjustment (`shift-laplace.md` §4), log-Sobolev entropy & exponential
Taylor remainder (`shift-saddle.md` §3), stationary slice bounds (`shift-walls.md` §4), and
clean-wall scale exponents & status nonnegativity (`shift-clean-wall.md` §§1, 4):
1. For `C, R, q, β > 0` with `C R⁴ ≤ β / 2` and `s ≥ 0`:
   `2 C R⁴ √q s - (β - C R⁴) s² ≤ 2 C² R⁸ q / β`;
2. Log-Sobolev relative entropy: `b ν_G ≤ I_s + 2 b E_G`, `I_s ≤ s² ν_G / 2`, `|s| ≤ 4`, `16 ≤ b`
   imply `I_s ≤ 2 s² E_G`;
3. Global exponential quadratic remainder: `∀ u : ℝ, |Real.exp u - 1 - u| ≤ u² * Real.exp |u| / 2`;
4. Stationary slice bounds: for `0 ≤ λ ≤ 1`, `1 - λ^r ≤ r (1 - λ)`; and for all `f₀, f_m, f_p`,
   `|f₀| ≤ |f₀ - f_m| + |f₀ - f_p| + √|f_m * f_p|`;
5. Clean-wall scale exponents (`b > 0`, `t = b^{-49/100}`, `ε = b^{-99/200}`, `H = b^{99/400}`):
   `H⁻² = ε`, `ε / t = b^{-1/200}`, `b t² = b^{1/50}`, `b t³ = b^{-47/100}`; and status
   decomposition nonnegativity `0 ≤ g(f_p) - ∏_{e : Fin 4} 1_{f_e < t/10}`. -/
theorem laplace_saddle_walls_and_clean_strip :
    (∀ {C R q β s : ℝ}, 0 ≤ C → 0 ≤ R → 0 ≤ q → 0 < β → C * R ^ 4 ≤ β / 2 → 0 ≤ s →
      2 * C * R ^ 4 * √q * s - (β - C * R ^ 4) * s ^ 2 ≤ 2 * C ^ 2 * R ^ 8 * q / β) ∧
    (∀ {b ν_G I_s E_G s : ℝ}, 16 ≤ b → |s| ≤ 4 → 0 ≤ E_G →
      b * ν_G ≤ I_s + 2 * b * E_G → I_s ≤ s ^ 2 * ν_G / 2 →
      I_s ≤ 2 * s ^ 2 * E_G) ∧
    (∀ u : ℝ, |Real.exp u - 1 - u| ≤ u ^ 2 * Real.exp |u| / 2) ∧
    ((∀ {lam : ℝ} (r : ℕ), 0 ≤ lam → lam ≤ 1 → 1 - lam ^ r ≤ (r : ℝ) * (1 - lam)) ∧
     (∀ f₀ f_m f_p : ℝ, |f₀| ≤ |f₀ - f_m| + |f₀ - f_p| + √|f_m * f_p|)) ∧
    ((∀ {b : ℝ}, 0 < b →
        let t := b ^ (-(1 / 2 : ℝ) + 1 / 100)
        let eps := b ^ (-(1 / 2 : ℝ) + 1 / 200)
        let H := b ^ ((1 / 4 : ℝ) - 1 / 400)
        H ^ (-2 : ℝ) = eps ∧ eps / t = b ^ (-(1 / 200 : ℝ)) ∧
        b * t ^ 2 = b ^ (1 / 50 : ℝ) ∧ b * t ^ 3 = b ^ (-(47 / 100 : ℝ))) ∧
     (∀ {t f_p g_val : ℝ} (f_e : Fin 4 → ℝ), 0 < t → 0 ≤ g_val →
        f_p ≤ ∑ e : Fin 4, f_e e → (f_p < t → g_val = 1) →
        0 ≤ g_val - ∏ e : Fin 4, (if f_e e < t / 10 then (1 : ℝ) else 0))) := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro C R q β s hC hR hq hβ hCR hs
    have hhalf : β / 2 ≤ β - C * R ^ 4 := by linarith
    have hsq : 0 ≤ (β * s - 2 * C * R ^ 4 * √q) ^ 2 := sq_nonneg _
    have hqs : (2 * C * R ^ 4 * √q) ^ 2 = 4 * C ^ 2 * R ^ 8 * q := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hq]; ring
    have hexp : (β * s - 2 * C * R ^ 4 * √q) ^ 2 =
        β ^ 2 * s ^ 2 - 4 * C * R ^ 4 * √q * s * β + (2 * C * R ^ 4 * √q) ^ 2 := by ring
    have h1 : 2 * C * R ^ 4 * √q * s - (β / 2) * s ^ 2 ≤ 2 * C ^ 2 * R ^ 8 * q / β := by
      rw [le_div_iff₀ hβ]
      linarith
    nlinarith [sq_nonneg s]
  · intro b ν_G I_s E_G s hb hs hEG h1 h2
    have hs2 : s ^ 2 ≤ 16 := by
      have := abs_le.mp hs; nlinarith
    have hb_pos : 0 < b := by linarith
    -- From `2 b I_s ≤ s^2 (b ν_G) ≤ s^2 (I_s + 2 b E_G)`
    have h3 : 2 * b * I_s ≤ s ^ 2 * (I_s + 2 * b * E_G) := by
      have ha : 2 * b * I_s ≤ s ^ 2 * (b * ν_G) := by nlinarith
      have hb' : s ^ 2 * (b * ν_G) ≤ s ^ 2 * (I_s + 2 * b * E_G) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
      linarith
    have h4 : (2 * b - s ^ 2) * I_s ≤ 2 * b * s ^ 2 * E_G := by linarith
    have h5 : b ≤ 2 * b - s ^ 2 := by linarith
    have hI_le : I_s ≤ 2 * s ^ 2 * E_G := by
      by_cases hI0 : 0 ≤ I_s
      · have : b * I_s ≤ (2 * b - s ^ 2) * I_s := mul_le_mul_of_nonneg_right h5 hI0
        nlinarith
      · push Not at hI0
        have : 0 ≤ 2 * s ^ 2 * E_G := by positivity
        linarith
    exact hI_le
  · intro u
    have hnn : 0 ≤ Real.exp u - 1 - u := by linarith [Real.add_one_le_exp u]
    rw [abs_of_nonneg hnn]
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
      -- `g(t) = t² e^t / 2 - (e^t - 1 - t)` has `g(0) = 0`, `g'(0) = 0`, `g''(t) = t (2 + t/2) e^t ≥ 0`
      let g : ℝ → ℝ := fun t => t ^ 2 * Real.exp t / 2 - (Real.exp t - 1 - t)
      let g' : ℝ → ℝ := fun t => (t + t ^ 2 / 2 - 1) * Real.exp t + 1
      have hg' : ∀ t : ℝ, HasDerivAt g' ((t * (2 + t / 2)) * Real.exp t) t := fun t => by
        have h1 : HasDerivAt (fun x : ℝ => x + x ^ 2 / 2 - 1) (1 + t) t := by
          have ha := (hasDerivAt_id' t).add ((hasDerivAt_pow 2 t).div_const 2)
          refine (ha.sub_const 1).congr_deriv ?_; ring
        have h2 := (h1.mul (Real.hasDerivAt_exp t)).add_const 1
        refine h2.congr_deriv ?_; ring
      have hg'_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g' t := fun t ht => by
        have hmono : MonotoneOn g' (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun x _ => (hg' x).continuousAt.continuousWithinAt)
            (fun x _ => (hg' x).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              rw [(hg' x).deriv]
              have hx0 : 0 ≤ x := Set.mem_Ici.mp (interior_subset hx)
              positivity)
        have h0 := hmono (le_refl (0 : ℝ)) ht ht
        simp [g'] at h0; dsimp [g']; exact h0
      have hg : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
        have h1 : HasDerivAt (fun x : ℝ => x ^ 2 * Real.exp x / 2)
            ((2 * t * Real.exp t + t ^ 2 * Real.exp t) / 2) t := by
          have := ((hasDerivAt_pow 2 t).mul (Real.hasDerivAt_exp t)).div_const 2
          refine this.congr_deriv ?_; ring
        have h2 : HasDerivAt (fun x : ℝ => Real.exp x - 1 - x) (Real.exp t - 1) t :=
          ((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id' t)
        refine (h1.sub h2).congr_deriv ?_
        dsimp [g']; ring
      have hmono_g : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ => (hg x).continuousAt.continuousWithinAt)
          (fun x _ => (hg x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hg x).deriv]
            exact hg'_nn x (Set.mem_Ici.mp (interior_subset hx)))
      have h0 := hmono_g (le_refl (0 : ℝ)) hu hu
      simp [g] at h0; linarith
    · rw [abs_of_nonpos hu]
      -- For `t = -u ≥ 0`, `exp(-t) - 1 + t ≤ t² / 2 ≤ t² exp(t) / 2`
      set t := -u
      have ht : 0 ≤ t := by linarith
      let g : ℝ → ℝ := fun x => x ^ 2 / 2 - (Real.exp (-x) - 1 + x)
      have hg : ∀ x : ℝ, HasDerivAt g (x + Real.exp (-x) - 1) x := fun x => by
        have h1 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) x x := by
          refine ((hasDerivAt_pow 2 x).div_const 2).congr_deriv ?_; ring
        have h2 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-x)) x := by
          have := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
          refine this.congr_deriv ?_; ring
        have h3 := (h2.sub_const 1).add (hasDerivAt_id' x)
        refine (h1.sub h3).congr_deriv ?_; ring
      have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ => (hg x).continuousAt.continuousWithinAt)
          (fun x _ => (hg x).differentiableAt.differentiableWithinAt)
          (fun x _ => by rw [(hg x).deriv]; linarith [Real.add_one_le_exp (-x)])
      have h0 := hmono (le_refl (0 : ℝ)) ht ht
      simp [g] at h0
      have h1 : Real.exp u - 1 - u ≤ u ^ 2 / 2 := by
        have ht_eq : t = -u := rfl
        rw [ht_eq, neg_neg, neg_sq] at h0
        linarith
      have hexp1 : 1 ≤ Real.exp (-u) := Real.one_le_exp (by linarith)
      nlinarith [sq_nonneg u]
  · intro lam r h0 h1
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, Nat.cast_succ]
      have hp : lam ^ r ≤ 1 := pow_le_one₀ h0 h1
      nlinarith
  · intro f₀ f_m f_p
    have h1 : |f₀| - |f_m| ≤ |f₀ - f_m| := abs_sub_abs_le_abs_sub f₀ f_m
    have h2 : |f₀| - |f_p| ≤ |f₀ - f_p| := abs_sub_abs_le_abs_sub f₀ f_p
    have hmin : min |f_m| |f_p| ≤ √|f_m * f_p| := by
      rw [abs_mul, Real.sqrt_mul (abs_nonneg f_m)]
      rcases le_total |f_m| |f_p| with hle | hle
      · rw [min_eq_left hle]
        have hrt : √|f_m| ≤ √|f_p| := Real.sqrt_le_sqrt hle
        calc |f_m| = √|f_m| * √|f_m| := (Real.mul_self_sqrt (abs_nonneg f_m)).symm
          _ ≤ √|f_m| * √|f_p| := mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg _)
      · rw [min_eq_right hle]
        have hrt : √|f_p| ≤ √|f_m| := Real.sqrt_le_sqrt hle
        calc |f_p| = √|f_p| * √|f_p| := (Real.mul_self_sqrt (abs_nonneg f_p)).symm
          _ ≤ √|f_m| * √|f_p| := mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg _)
    rcases le_total |f_m| |f_p| with hle | hle
    · rw [min_eq_left hle] at hmin; linarith [abs_nonneg (f₀ - f_p)]
    · rw [min_eq_right hle] at hmin; linarith [abs_nonneg (f₀ - f_m)]
  · intro b hb t eps H
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [H, eps]; rw [← Real.rpow_mul hb.le]; congr 1; norm_num
    · dsimp [eps, t]; rw [← Real.rpow_sub hb]; congr 1; norm_num
    · dsimp [t]
      rw [← Real.rpow_natCast (b ^ _) 2, ← Real.rpow_mul hb.le]
      have h1 : b * b ^ ((-(1 / 2 : ℝ) + 1 / 100) * ((2 : ℕ) : ℝ)) =
          b ^ (1 : ℝ) * b ^ ((-(1 / 2 : ℝ) + 1 / 100) * ((2 : ℕ) : ℝ)) := by rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hb]; congr 1; norm_num
    · dsimp [t]
      rw [← Real.rpow_natCast (b ^ _) 3, ← Real.rpow_mul hb.le]
      have h1 : b * b ^ ((-(1 / 2 : ℝ) + 1 / 100) * ((3 : ℕ) : ℝ)) =
          b ^ (1 : ℝ) * b ^ ((-(1 / 2 : ℝ) + 1 / 100) * ((3 : ℕ) : ℝ)) := by rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hb]; congr 1; norm_num
  · intro t f_p g_val f_e ht hg hfp hgt
    by_cases hall : ∀ e : Fin 4, f_e e < t / 10
    · have hlt : f_p < t := by
        have hsum : ∑ e : Fin 4, f_e e < 4 * (t / 10) := by
          simp only [Fin.sum_univ_four]
          linarith [hall 0, hall 1, hall 2, hall 3]
        linarith
      have hprod : ∏ e : Fin 4, (if f_e e < t / 10 then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one fun e _ => by simp [hall e]
      rw [hgt hlt, hprod, sub_self]
    · push Not at hall
      obtain ⟨e₀, he₀⟩ := hall
      have hprod : ∏ e : Fin 4, (if f_e e < t / 10 then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [not_lt.mpr he₀])
      rw [hprod, sub_zero]
      exact hg

/-! ## §3. Logarithm Turning, Magnetic Subdivision, Field-Strength Volume & Stopping Scale
(`shift-logarithm.md`, `shift-magnetic.md`, `shift-volume.md`, `shift-volume-step.md`) -/

/-- Turning-term symmetrization and universal beta-function combination (`shift-logarithm.md` §§4, 6),
magnetic walk recursion & normal-line weighted Cauchy–Schwarz (`shift-magnetic.md` §§5–6),
sublinear logarithm bound & mass cutoff (`shift-volume.md` §§2, 4), and harmonic stopping-scale
telescoping (`shift-volume-step.md` §6):
1. `(a⁻¹² + k⁻¹² - (a⁻¹ - k⁻¹)²) / 2 = a⁻¹ k⁻¹` and `C_A (1/(24 π²) - 4/(8 π²)) = -11 C_A / (24 π²)`;
2. Walk recursion ratio `(9/10)² · (3/2) = 243/200 > 1`; and for `0 < α < 1`, `L : ℕ`, `a : ℕ → ℝ`:
   `∑_{k=0}^{L-1} (1 + k)^{-α} ≤ L^{1 - α} / (1 - α)` and
   `(∑_{k=0}^{L-1} a_k)² ≤ (L^{1 - α} / (1 - α)) ∑_{k=0}^{L-1} (1 + k)^α a_k²`;
3. For `0 < a' ≤ 1` and `t ≥ 0`: `log(1 + t) ≤ t^{a'} / a'`; and for `ε = B⁻¹ exp(-c₁ r / (2 √B))`,
   `ε⁻¹ exp(-c₁ r / √B) = B exp(-c₁ r / (2 √B))` and `(B ε)^{a'} = exp(-a' c₁ r / (2 √B))`;
4. Stopping-scale harmonic telescoping: if `0 < b_k`, `δ > 0`, and `b_{k+1} + δ ≤ b_k` for
   `i ≤ k < j`, then `∑_{k ∈ Ico i j} (1 / b_k) ≤ (1 / δ) log(b_i / b_j)`. -/
theorem logarithm_magnetic_and_volume_identities :
    ((∀ a k : ℝ, (1 / 2 : ℝ) * (a⁻¹ ^ 2 + k⁻¹ ^ 2 - (a⁻¹ - k⁻¹) ^ 2) = a⁻¹ * k⁻¹) ∧
     (∀ C_A : ℝ, C_A * (1 / (24 * Real.pi ^ 2) - 4 / (8 * Real.pi ^ 2)) =
        -(11 * C_A / (24 * Real.pi ^ 2)))) ∧
    (((9 / 10 : ℝ) ^ 2 * (3 / 2) = 243 / 200 ∧ (1 : ℝ) < (9 / 10 : ℝ) ^ 2 * (3 / 2)) ∧
     (∀ {α : ℝ} (L : ℕ) (a : ℕ → ℝ), 0 < α → α < 1 →
        (∑ k ∈ Finset.range L, (1 + (k : ℝ)) ^ (-α) ≤ (L : ℝ) ^ (1 - α) / (1 - α)) ∧
        (∑ k ∈ Finset.range L, a k) ^ 2 ≤
          ((L : ℝ) ^ (1 - α) / (1 - α)) * ∑ k ∈ Finset.range L, (1 + (k : ℝ)) ^ α * (a k) ^ 2)) ∧
    ((∀ {a' t : ℝ}, 0 < a' → a' ≤ 1 → 0 ≤ t → Real.log (1 + t) ≤ t ^ a' / a') ∧
     (∀ {B c₁ r a' : ℝ}, 0 < B →
        let eps := B⁻¹ * Real.exp (-(c₁ * r / (2 * √B)))
        eps⁻¹ * Real.exp (-(c₁ * r / √B)) = B * Real.exp (-(c₁ * r / (2 * √B))) ∧
        (B * eps) ^ a' = Real.exp (-(a' * c₁ * r / (2 * √B))))) ∧
    (∀ (b : ℕ → ℝ) {δ : ℝ} {i j : ℕ}, 0 < δ → i ≤ j →
      (∀ k, i ≤ k → k ≤ j → 0 < b k) →
      (∀ k, i ≤ k → k < j → b (k + 1) + δ ≤ b k) →
      ∑ k ∈ Finset.Ico i j, 1 / b k ≤ (1 / δ) * Real.log (b i / b j)) := by
  refine ⟨⟨fun _ _ => by ring, fun _ => by field_simp [Real.pi_ne_zero]; ring⟩,
    ⟨⟨by norm_num, by norm_num⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro α L a hα0 hα1
    have h1mα : 0 < 1 - α := sub_pos.mpr hα1
    have hstep : ∀ k : ℕ, (1 + (k : ℝ)) ^ (-α) ≤
        (((k : ℝ) + 1) ^ (1 - α) - (k : ℝ) ^ (1 - α)) / (1 - α) := fun k => by
      rw [le_div_iff₀ h1mα]
      -- By MVT on `g(x) = x^{1 - α}` over `[k, k + 1]`, `g(k + 1) - g(k) = (1 - α) c^{-α} ≥ (1 - α) (k + 1)^{-α}`
      let g : ℝ → ℝ := fun x => x ^ (1 - α)
      let g' : ℝ → ℝ := fun x => (1 - α) * x ^ (-α)
      have hg_cont : ContinuousOn g (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
        intro x _
        exact (Real.continuous_rpow_const h1mα.le).continuousAt.continuousWithinAt
      have hg_deriv : ∀ x ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1), HasDerivAt g (g' x) x := fun x hx => by
        have hx_pos : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg k) hx.1
        have h := Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hx_pos.ne')
        refine h.congr_deriv ?_
        dsimp [g']; congr 2; ring
      obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : (k : ℝ) < (k : ℝ) + 1)
        hg_cont hg_deriv
      have hc_pos : 0 < c := lt_of_le_of_lt (Nat.cast_nonneg k) hc.1
      have hpow_le : ((k : ℝ) + 1) ^ (-α) ≤ c ^ (-α) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hc_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos α)
          (Real.rpow_le_rpow hc_pos.le hc.2.le hα0.le)
      have hdiff : g ((k : ℝ) + 1) - g (k : ℝ) = (1 - α) * c ^ (-α) := by
        dsimp [g'] at hsl
        rw [show ((k : ℝ) + 1) - (k : ℝ) = 1 by ring, div_one] at hsl
        exact hsl.symm
      dsimp [g] at hdiff
      rw [hdiff, add_comm (1 : ℝ) (k : ℝ)]
      exact mul_le_mul_of_nonneg_right hpow_le h1mα.le |>.trans_eq (mul_comm _ _)
    have hsum_w : ∑ k ∈ Finset.range L, (1 + (k : ℝ)) ^ (-α) ≤ (L : ℝ) ^ (1 - α) / (1 - α) := by
      have hind : ∀ M : ℕ,
          ∑ k ∈ Finset.range M, (1 + (k : ℝ)) ^ (-α) ≤ (M : ℝ) ^ (1 - α) / (1 - α) := by
        intro M
        induction M with
        | zero => simp [Real.zero_rpow h1mα.ne']
        | succ M ih =>
          rw [Finset.sum_range_succ, Nat.cast_succ]
          have hs := hstep M
          have hadd : (M : ℝ) ^ (1 - α) / (1 - α) +
              (((M : ℝ) + 1) ^ (1 - α) - (M : ℝ) ^ (1 - α)) / (1 - α) =
              ((M : ℝ) + 1) ^ (1 - α) / (1 - α) := by ring
          linarith
      exact hind L
    refine ⟨hsum_w, ?_⟩
    -- Cauchy-Schwarz: `(∑ a_k)^2 ≤ (∑ (1+k)^{-α}) (∑ (1+k)^α a_k^2)`
    have hcs : (∑ k ∈ Finset.range L, a k) ^ 2 ≤
        (∑ k ∈ Finset.range L, (1 + (k : ℝ)) ^ (-α)) *
        (∑ k ∈ Finset.range L, (1 + (k : ℝ)) ^ α * (a k) ^ 2) := by
      let u : ℕ → ℝ := fun k => (1 + (k : ℝ)) ^ (-α / 2)
      let v : ℕ → ℝ := fun k => (1 + (k : ℝ)) ^ (α / 2) * a k
      have huv : ∀ k ∈ Finset.range L, a k = u k * v k := fun k _ => by
        dsimp [u, v]
        have hpos : 0 < 1 + (k : ℝ) := by positivity
        rw [← mul_assoc, ← Real.rpow_add hpos, show -α / 2 + α / 2 = 0 by ring, Real.rpow_zero, one_mul]
      have hu2 : ∀ k ∈ Finset.range L, (u k) ^ 2 = (1 + (k : ℝ)) ^ (-α) := fun k _ => by
        dsimp [u]
        have hpos : 0 < 1 + (k : ℝ) := by positivity
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; congr 1; push_cast; ring
      have hv2 : ∀ k ∈ Finset.range L, (v k) ^ 2 = (1 + (k : ℝ)) ^ α * (a k) ^ 2 := fun k _ => by
        dsimp [v]
        have hpos : 0 < 1 + (k : ℝ) := by positivity
        rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; congr 2; push_cast; ring
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range L) u v
      rw [Finset.sum_congr rfl huv, ← Finset.sum_congr rfl hu2, ← Finset.sum_congr rfl hv2]
      exact h1
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range L, (1 + (k : ℝ)) ^ α * (a k) ^ 2 :=
      Finset.sum_nonneg fun k _ => by positivity
    exact hcs.trans (mul_le_mul_of_nonneg_right hsum_w hsum_nn)
  · intro a' t ha0 ha1 ht
    -- First show `(1 + t)^a' ≤ 1 + t^a'` for `t ≥ 0`, `0 < a' ≤ 1`
    have hsubadd : (1 + t) ^ a' ≤ 1 + t ^ a' := by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp [Real.zero_rpow ha0.ne']
      · let f : ℝ → ℝ := fun x => 1 + x ^ a' - (1 + x) ^ a'
        let f' : ℝ → ℝ := fun x => a' * (x ^ (a' - 1) - (1 + x) ^ (a' - 1))
        have hf_cont : ContinuousOn f (Set.Icc 0 t) := by
          intro x _
          have h1 : ContinuousAt (fun z : ℝ => 1 + z ^ a') x :=
            continuousAt_const.add (Real.continuous_rpow_const ha0.le).continuousAt
          have h2 : ContinuousAt (fun z : ℝ => (1 + z) ^ a') x :=
            (Real.continuous_rpow_const ha0.le).continuousAt.comp (continuousAt_const.add continuousAt_id)
          exact (h1.sub h2).continuousWithinAt
        have hf_deriv : ∀ x ∈ Set.Ioo 0 t, HasDerivAt f (f' x) x := fun x hx => by
          have h1 : HasDerivAt (fun z : ℝ => 1 + z ^ a') (a' * x ^ (a' - 1)) x :=
            (Real.hasDerivAt_rpow_const (p := a') (Or.inl hx.1.ne')).const_add 1
          have h2 : HasDerivAt (fun z : ℝ => (1 + z) ^ a') (a' * (1 + x) ^ (a' - 1)) x := by
            have hlin : HasDerivAt (fun z : ℝ => 1 + z) 1 x := by
              simpa using (hasDerivAt_id' x).const_add 1
            have hc := (Real.hasDerivAt_rpow_const (p := a')
              (Or.inl (by linarith [hx.1] : 1 + x ≠ 0))).comp x hlin
            refine hc.congr_deriv ?_; ring
          refine (h1.sub h2).congr_deriv ?_; dsimp [f']; ring
        obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' ht_pos hf_cont hf_deriv
        have hf'_nn : 0 ≤ f' c := by
          dsimp [f']
          have h1 : (1 + c) ^ (a' - 1) ≤ c ^ (a' - 1) := by
            rcases eq_or_lt_of_le ha1 with rfl | ha1_lt
            · simp
            · rw [show a' - 1 = -(1 - a') by ring, Real.rpow_neg (by linarith [hc.1]),
                Real.rpow_neg hc.1.le]
              exact inv_anti₀ (Real.rpow_pos_of_pos hc.1 _)
                (Real.rpow_le_rpow hc.1.le (by linarith) (by linarith))
          exact mul_nonneg ha0.le (sub_nonneg.mpr h1)
        have hf0 : f 0 = 0 := by simp [f, Real.zero_rpow ha0.ne']
        rw [hf0, sub_zero, sub_zero] at hsl
        have hft_nn : 0 ≤ f t := by
          rw [hsl, div_nonneg_iff] at hf'_nn
          rcases hf'_nn with ⟨h, _⟩ | ⟨_, h⟩
          · exact h
          · linarith
        dsimp [f] at hft_nn; linarith
    have hlog : Real.log ((1 + t) ^ a') ≤ (1 + t) ^ a' - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) a')
    rw [Real.log_rpow (by linarith)] at hlog
    rw [le_div_iff₀ ha0]
    linarith
  · intro B c₁ r a' hB eps
    refine ⟨?_, ?_⟩
    · dsimp [eps]
      rw [mul_inv, inv_inv, ← Real.exp_neg, neg_neg, mul_assoc, ← Real.exp_add]
      congr 2; ring
    · dsimp [eps]
      rw [← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul, ← Real.exp_mul]
      congr 1; ring
  · intro b δ i j hδ hij hb_pos hdec
    have hstep : ∀ k : ℕ, i ≤ k → k < j →
        1 / b k ≤ (1 / δ) * (Real.log (b k) - Real.log (b (k + 1))) := fun k hki hkj => by
      have hbk : 0 < b k := hb_pos k hki (by omega)
      have hbk1 : 0 < b (k + 1) := hb_pos (k + 1) (by omega) (by omega)
      have h1 : Real.log (b (k + 1) / b k) ≤ b (k + 1) / b k - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hbk1 hbk)
      rw [Real.log_div hbk1.ne' hbk.ne'] at h1
      have h2 : δ / b k ≤ 1 - b (k + 1) / b k := by
        have hd := hdec k hki hkj
        have hsub : 1 - b (k + 1) / b k = (b k - b (k + 1)) / b k := by field_simp [hbk.ne']
        rw [hsub]
        exact div_le_div_of_nonneg_right (by linarith) hbk.le
      have h3 : δ / b k ≤ Real.log (b k) - Real.log (b (k + 1)) := by linarith
      have h4 : 1 / b k = (1 / δ) * (δ / b k) := by field_simp [hδ.ne']
      rw [h4]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have htele : ∀ m : ℕ, i + m ≤ j →
        ∑ k ∈ Finset.Ico i (i + m), 1 / b k ≤ (1 / δ) * (Real.log (b i) - Real.log (b (i + m))) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hsplit : Finset.Ico i (i + (m + 1)) = insert (i + m) (Finset.Ico i (i + m)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot : i + m ∉ Finset.Ico i (i + m) := by simp
        rw [hsplit, Finset.sum_insert hnot]
        have h1 := ih (by omega)
        have h2 := hstep (i + m) (by omega) (by omega)
        rw [show i + (m + 1) = i + m + 1 by omega]
        linarith
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    have hbi := hb_pos i le_rfl (by omega)
    have hbm := hb_pos (i + m) (by omega) le_rfl
    rw [Real.log_div hbi.ne' hbm.ne']
    exact htele m le_rfl

end YMMassGap.ShiftHeatLaplaceSaddleWalls
