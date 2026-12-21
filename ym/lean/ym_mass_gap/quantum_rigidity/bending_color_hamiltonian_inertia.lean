import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Analytic Yang–Mills Bending-Series Identities & Inequalities (Part 1):
# Balanced Signs, Fast Tuning, Color Bridge & Cost, Competition, Crossover,
# Escape, Hamiltonian Curvature, Growing Box, Inertia, Light Trap & Local Flux

Formalizes the paper-level analytic identities, inequalities, and rational certificates across
fourteen `docs/ym/bending*` notes:
- `docs/ym/bending.md`, `balanced-signs.md`, & `fast-tuning.md`:
  radius-overlap gap bound `m ≥ 1 / (4 b log(1/p))`, exponential balance bound
  `E e^{-τ E} ≤ (1 - e^{-τ E}) / τ`, `q_a ≥ min(1/8, τ d / 4)`, fast-tuning variance
  `v_* = 3^{-3/2} - 1/8 > 1/16`, `8 v_* > 1/2`, and scaling `κ_n √b_n = 1 / (2 a_n)`;
- `docs/ym/bending/color-bridge.md` & `color-cost.md`:
  traceless `3×3` tensor HS norm `‖x xᵀ - (|x|²/3) I‖_F² = (2/3) |x|⁴`, Lagrange 3D cross-product
  identity, SU(2) color-uncertainty upgrade `G (T + (1 + √b) Q) ≥ Q²/36864` ⇒
  `‖Ah‖² + (b/2) G ≥ (√b / 221184) Q`, cancellation ratio Eq. (9), and integrated condition Eq. (10);
- `docs/ym/bending/competition.md`, `crossover.md`, & `escape.md`:
  transverse floor `Ω² = m²/2 - m⁴/(16 M²) ≥ 7 m²/16`, monotone normalized obstruction
  `1/(2 η) - 1/(16 η³)`, balanced difference `-a c² + c a² = 2 (φ² - d²) d`, exact second-order
  crossover sums `5/36`, `1/8 - v/234`, `19/144 - v/468`, threshold `v > 49/5`, split
  `-71/420 = 5/36 - 97/315`, and disjoint-tube bound `Δ_+ ≤ 2 ε / (1 - ε / (n λ_χ))`;
- `docs/ym/bending/hamiltonian.md`, `growing-box.md`, & `local-visibility.md`:
  exact vacuum curvature fixed-point identities `1/2 - 2 U_* = k_*` and
  `3 U_* (1/2 - 2 U_*) / (2 + 4 √7 U_*) = b_*`, explicit physical gap `> 8/5` (and `= 3` at `b = 0`),
  central-configuration breakdown `b > 1/2 + 1/(4 N³)`, and local-visibility cutoff optimization;
- `docs/ym/bending/inertia.md`, `light-trap.md`, & `local-flux.md`:
  finite-step angular telescoping identity, stretched-exponential control `K_t I_t - 1 = 1/(2 √(a t))`,
  dispersion bound `E ≤ Q₀ / ((1 - v)² t²)`, de Sitter hyperboloid `R R'' = 1 - R'²`,
  tension trap `R_*⁴ = C / (6 π² σ)` with `U''(R_*)/U(R_*) = 3 / R_*²`, Hopf shape mode
  `3 · 4² = 6 · 8` with positive discriminant, and conformal stress second derivative `14 / t^{10}`.
-/

namespace YMMassGap.BendingColorHamiltonianInertia

open BigOperators

/-! ## §1. Bending Radius, Balanced Signs & Fast Tuning (`bending.md`, `balanced-signs.md`, `fast-tuning.md`) -/

/-- Radius-overlap threshold (`bending.md`), balanced-sign energy conversion
(`balanced-signs.md` §§1, 5), and fast-tuning singlet variance & scaling (`fast-tuning.md` §§1–3):
1. If `0 < b`, `0 < p < 1`, `0 < Γ`, `p ≤ e^{-1 / (2 b Γ)}`, and `Γ / 2 ≤ m`, then
   `1 / (4 b log(1 / p)) ≤ m`;
2. `E e^{-τ E} ≤ (1 - e^{-τ E}) / τ` for `E ≥ 0, τ > 0`; and if `0 ≤ b_a ≤ 1/4`, `Q ≤ 2 q_a / τ`,
   and `1/2 ≤ 1 - 2 q_a - b_a → d (1 - 2 q_a - b_a) ≤ Q`, then `min(1/8, τ d / 4) ≤ q_a`;
3. Fast-tuning variance `v_* = 1 / (3 √3) - 1 / 8` obeys `1/16 < v_*` and `1/2 < 8 v_*`;
   and `κ = s² / (2 a)`, `b = (s⁴)⁻¹` (`s > 0, a > 0`) satisfy `κ √b = 1 / (2 a)`. -/
theorem bending_balanced_signs_and_fast_tuning :
    (∀ {b p Γ m : ℝ}, 0 < b → 0 < p → p < 1 → 0 < Γ →
      p ≤ Real.exp (-1 / (2 * b * Γ)) → Γ / 2 ≤ m →
      1 / (4 * b * Real.log (1 / p)) ≤ m) ∧
    ((∀ {E τ : ℝ}, 0 ≤ E → 0 < τ →
        E * Real.exp (-τ * E) ≤ (1 - Real.exp (-τ * E)) / τ) ∧
     (∀ {b_a q_a τ d Q : ℝ}, 0 ≤ b_a → b_a ≤ 1 / 4 → 0 ≤ q_a → 0 < τ → 0 < d →
        Q ≤ 2 * q_a / τ → (1 / 2 ≤ 1 - 2 * q_a - b_a → d * (1 - 2 * q_a - b_a) ≤ Q) →
        min (1 / 8) (τ * d / 4) ≤ q_a)) ∧
    ((let v_star : ℝ := 1 / (3 * √3) - 1 / 8
      (1 / 16 : ℝ) < v_star ∧ (1 / 2 : ℝ) < 8 * v_star) ∧
     (∀ {s a : ℝ}, 0 < s → 0 < a → (s ^ 2 / (2 * a)) * √((s ^ 4)⁻¹) = 1 / (2 * a))) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro b p Γ m hb hp hp1 hΓ hle hm
    have hlog_pos : 0 < Real.log (1 / p) := Real.log_pos ((one_lt_div hp).mpr hp1)
    have h1 : Real.log p ≤ -1 / (2 * b * Γ) := by
      have := Real.log_le_log hp hle
      rwa [Real.log_exp] at this
    have h2 : 1 / (2 * b * Γ) ≤ Real.log (1 / p) := by
      rw [Real.log_div one_ne_zero hp.ne', Real.log_one, zero_sub]
      rw [neg_div] at h1; linarith
    have h3 : 1 / (2 * b * Real.log (1 / p)) ≤ Γ := by
      rw [div_le_iff₀ (by positivity)] at h2
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h4 : 1 / (4 * b * Real.log (1 / p)) = (1 / (2 * b * Real.log (1 / p))) / 2 := by ring
    linarith
  · intro E τ hE hτ
    rw [le_div_iff₀ hτ]
    have h1 : (1 + τ * E) * Real.exp (-τ * E) ≤ 1 := by
      have hexp : 1 + τ * E ≤ Real.exp (τ * E) := by linarith [Real.add_one_le_exp (τ * E)]
      have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-τ * E)).le
      rw [← Real.exp_add, show τ * E + -τ * E = 0 by ring, Real.exp_zero] at hmul
      exact hmul
    nlinarith
  · intro b_a q_a τ d Q hb0 hb4 hq0 hτ hd hQ hcond
    by_cases hq : 1 / 8 ≤ q_a
    · exact (min_le_left _ _).trans hq
    · push Not at hq
      have hhalf : 1 / 2 ≤ 1 - 2 * q_a - b_a := by linarith
      have hdQ : d * (1 - 2 * q_a - b_a) ≤ Q := hcond hhalf
      have hd2 : d / 2 ≤ Q := by nlinarith
      have hqt : τ * d / 4 ≤ q_a := by
        have h1 : d / 2 ≤ 2 * q_a / τ := hd2.trans hQ
        rw [le_div_iff₀ hτ] at h1
        linarith
      exact (min_le_right _ _).trans hqt
  · dsimp only
    have hrt : 9 * √3 < 16 := by
      have h1 : (9 * √3) ^ 2 < 16 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have h2 := Real.sqrt_lt_sqrt (by positivity) h1
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by norm_num)] at h2
    have hgt : (3 / 16 : ℝ) < 1 / (3 * √3) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    exact ⟨by linarith, by linarith⟩
  · intro s a hs ha
    have h1 : √((s ^ 4)⁻¹) = (s ^ 2)⁻¹ := by
      rw [show (s ^ 4)⁻¹ = ((s ^ 2)⁻¹) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [h1]
    field_simp [hs.ne', ha.ne']

/-! ## §2. Color Bridge & Color Cost Identities (`color-bridge.md`, `color-cost.md`) -/

/-- Traceless `3×3` tensor HS norm, Lagrange cross-product identity (`color-bridge.md` §§1, 3),
and SU(2) color-uncertainty rigidity & signed cancellation (`color-cost.md` §§1, 2, 5):
1. On `ℝ³`, `∑_{i,j} (x_i x_j - (|x|²/3) δ_{ij})² = (2/3) |x|⁴` and
   `|x × y|² = |x|² |y|² - (x·y)²`; plus fast-regime `(1/3)(3/4)² = 3/16` and `8(3/16) = 3/2`;
2. Color uncertainty: for `b ≥ 1`, `G (T + (1 + √b) Q) ≥ Q² / 36864` and `A₂ Q ≥ T²` imply
   `A₂ + (b / 2) G ≥ (√b / 221184) Q`;
3. Cancellation Eq. (9) & integrated sufficient condition Eq. (10) with `c_* = 1 / 221184`. -/
theorem color_bridge_and_color_cost_identities :
    ((∀ x : Fin 3 → ℝ,
        ∑ i : Fin 3, ∑ j : Fin 3,
          (x i * x j - (if i = j then (∑ k : Fin 3, x k ^ 2) / 3 else 0)) ^ 2 =
        (2 / 3) * (∑ k : Fin 3, x k ^ 2) ^ 2) ∧
     (∀ x y : Fin 3 → ℝ,
        (x 1 * y 2 - x 2 * y 1) ^ 2 + (x 2 * y 0 - x 0 * y 2) ^ 2 + (x 0 * y 1 - x 1 * y 0) ^ 2 =
        (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) -
          (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2) ∧
     ((1 / 3 : ℝ) * (3 / 4) ^ 2 = 3 / 16 ∧ 8 * (3 / 16 : ℝ) = 3 / 2)) ∧
    (∀ {b Q T G A2 : ℝ}, 1 ≤ b → 0 ≤ Q → 0 ≤ T → 0 ≤ G → 0 ≤ A2 →
      Q ^ 2 / 36864 ≤ G * (T + (1 + √b) * Q) → T ^ 2 ≤ A2 * Q →
      (√b / 221184) * Q ≤ A2 + (b / 2) * G) ∧
    ((∀ {P_bar R_bar K_bar I_bar E κ b : ℝ}, 0 < P_bar → 0 < I_bar → 0 < κ → 0 < b →
        K_bar = P_bar + R_bar → (1 / 221184) * κ ^ 2 * √b * I_bar ≤ P_bar →
        K_bar ≤ E ^ 2 * I_bar →
        1 - E ^ 2 / ((1 / 221184) * κ ^ 2 * √b) ≤ -R_bar / P_bar) ∧
     (∀ {P_bar R_bar K_bar I_bar d κ b norm2 : ℝ},
        0 ≤ P_bar → 0 ≤ K_bar → 0 ≤ I_bar → 0 ≤ d → 0 < κ → 0 < b → 0 ≤ norm2 →
        K_bar = P_bar + R_bar → (1 / 221184) * √b * I_bar ≤ P_bar →
        -(1 - d ^ 2 / ((1 / 221184) * κ ^ 2 * √b)) * P_bar ≤ R_bar →
        norm2 ^ 2 ≤ K_bar * I_bar → d * norm2 ≤ κ * K_bar)) := by
  refine ⟨⟨?_, fun _ _ => by ring, ⟨by norm_num, by norm_num⟩⟩, ?_, ⟨?_, ?_⟩⟩
  · intro x
    simp only [Fin.sum_univ_three, Fin.isValue,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
    ring
  · intro b Q T G A2 hb hQ hT hG hA2 hunc hcs
    have hb_pos : 0 < b := by linarith
    have hsb_ge1 : 1 ≤ √b := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hb
    have hsb_sq : (√b) ^ 2 = b := Real.sq_sqrt hb_pos.le
    rcases eq_or_lt_of_le hQ with rfl | hQpos
    · simp; positivity
    · by_cases hTbig : √(√b) * Q ≤ T
      · have h1 : (√(√b) * Q) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hTbig 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
        have h2 : √b * Q ^ 2 ≤ A2 * Q := h1.trans hcs
        have h3 : √b * Q ≤ A2 := by nlinarith
        nlinarith [mul_nonneg hb_pos.le hG]
      · push Not at hTbig
        have h4rt : √(√b) ≤ √b := by
          have h1 : √b ≤ (√b) ^ 2 := by nlinarith
          have h2 := Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq (by positivity)] at h2
        have hD_le : T + (1 + √b) * Q ≤ 3 * √b * Q := by nlinarith
        have hG_lb : Q ^ 2 / 36864 ≤ G * (3 * √b * Q) :=
          hunc.trans (mul_le_mul_of_nonneg_left hD_le hG)
        have hG_lb2 : Q ≤ 110592 * √b * G := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hG_lb2 (show 0 ≤ √b / 221184 by positivity)
        have hrew : (√b / 221184) * (110592 * √b * G) = (b / 2) * G := by
          have : √b * √b = b := Real.mul_self_sqrt hb_pos.le
          nlinarith
        linarith
  · intro P_bar R_bar K_bar I_bar E κ b hP hI hκ hb hK hP_lb hK_ub
    have hden_pos : 0 < (1 / 221184 : ℝ) * κ ^ 2 * √b := by positivity
    have h1 : K_bar / P_bar ≤ E ^ 2 / ((1 / 221184) * κ ^ 2 * √b) := by
      rw [div_le_div_iff₀ hP hden_pos]
      have h2 := mul_le_mul_of_nonneg_left hP_lb (sq_nonneg E)
      have h3 := mul_le_mul_of_nonneg_right hK_ub hden_pos.le
      nlinarith
    have h2 : -R_bar / P_bar = 1 - K_bar / P_bar := by
      rw [hK]; field_simp [hP.ne']; ring
    linarith
  · intro P_bar R_bar K_bar I_bar d κ b norm2 hP hK hI hd hκ hb hnorm hKeq hP_lb hR_lb hcs
    have hsb_pos : 0 < √b := Real.sqrt_pos.mpr hb
    have hK_lb : (d ^ 2 / κ ^ 2) * I_bar ≤ K_bar := by
      have h1 : (d ^ 2 / ((1 / 221184) * κ ^ 2 * √b)) * P_bar ≤ K_bar := by
        rw [hKeq]; linarith
      have h2 : (d ^ 2 / ((1 / 221184) * κ ^ 2 * √b)) * ((1 / 221184) * √b * I_bar) ≤
          (d ^ 2 / ((1 / 221184) * κ ^ 2 * √b)) * P_bar :=
        mul_le_mul_of_nonneg_left hP_lb (by positivity)
      have h3 : (d ^ 2 / ((1 / 221184) * κ ^ 2 * √b)) * ((1 / 221184) * √b * I_bar) =
          (d ^ 2 / κ ^ 2) * I_bar := by
        field_simp [hκ.ne', hsb_pos.ne']
      linarith
    have hsq : (d * norm2) ^ 2 ≤ (κ * K_bar) ^ 2 := by
      have h1 : d ^ 2 * norm2 ^ 2 ≤ d ^ 2 * (K_bar * I_bar) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg d)
      have h2 : (d ^ 2 / κ ^ 2) * I_bar * (κ ^ 2 * K_bar) ≤ K_bar * (κ ^ 2 * K_bar) :=
        mul_le_mul_of_nonneg_right hK_lb (by positivity)
      have h3 : (d ^ 2 / κ ^ 2) * I_bar * (κ ^ 2 * K_bar) = d ^ 2 * (K_bar * I_bar) := by
        field_simp [hκ.ne']
      nlinarith
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hrt

/-! ## §3. Competition, Crossover & Escape (`competition.md`, `crossover.md`, `escape.md`) -/

/-- Competition transverse floor & ODE (`competition.md` §§1–2), second-order crossover identities
(`crossover.md` §§2–4), and escape Cheeger/tube inequalities (`escape.md` §§1–2):
1. For `0 < m ≤ M`: `Ω² = m²/2 - m⁴/(16 M²) ≥ 7 m²/16`, `Ω²/(m M) = 1/(2 η) - 1/(16 η³)`
   (`η = M / m ≥ 1`) is strictly decreasing in `η ≥ 1`, `0 ≤ (r - 1)(8 - r - 1/r)/16` for `1 ≤ r ≤ 4`,
   and `-a c² + c a² = 2 (φ² - d²) d` at `a = φ + d, c = φ - d`;
2. Second-order crossover sums with `d(v) = 7/60 - v/84` equal `5/36`, `1/8 - v/234`, and
   `19/144 - v/468`; `d(v) < 0 ↔ 49/5 < v`; and `-71/420 = 5/36 - 97/315`;
3. `x e^{-x} ≤ 1 - e^{-x}` (`x ≥ 0`), and `Δ_p (n - ε / λ_χ) ≤ 2 n ε` (`0 < ε < n λ_χ`) implies
   `Δ_p ≤ 2 ε / (1 - ε / (n λ_χ))`. -/
theorem competition_crossover_and_escape :
    ((∀ {m M : ℝ}, 0 < m → m ≤ M →
        let Ω2 := m ^ 2 / 2 - m ^ 4 / (16 * M ^ 2)
        let η := M / m
        7 * m ^ 2 / 16 ≤ Ω2 ∧ Ω2 / (m * M) = 1 / (2 * η) - 1 / (16 * η ^ 3)) ∧
     (∀ {η₁ η₂ : ℝ}, 1 ≤ η₁ → η₁ < η₂ →
        1 / (2 * η₂) - 1 / (16 * η₂ ^ 3) < 1 / (2 * η₁) - 1 / (16 * η₁ ^ 3)) ∧
     (∀ {r : ℝ}, 1 ≤ r → r ≤ 4 → 0 ≤ (r - 1) * (8 - r - 1 / r) / 16) ∧
     (∀ φ d : ℝ, let a := φ + d; let c := φ - d; -a * c ^ 2 - (-c * a ^ 2) = 2 * (φ ^ 2 - d ^ 2) * d)) ∧
    ((∀ v : ℝ,
        let d := 7 / 60 - v / 84
        d + 5 * (1 / 225) + (3 / 2) * (v / 144) + (7 / 2) * (v / 2352) = 5 / 36 ∧
        d + (3 / 8) * 5 * (1 / 225) + (3 / (9 / 2)) * (3 / 2) * (v / 144) +
          (3 / (13 / 2)) * (7 / 2) * (v / 2352) = 1 / 8 - v / 234 ∧
        d + (1 / 2) * (1 + 3 / 8) * 5 * (1 / 225) +
          (1 / 2) * (1 + 3 / (9 / 2)) * (3 / 2) * (v / 144) +
          (1 / 2) * (1 + 3 / (13 / 2)) * (7 / 2) * (v / 2352) = 19 / 144 - v / 468 ∧
        (d < 0 ↔ 49 / 5 < v)) ∧
     ((-71 / 420 : ℝ) = 5 / 36 - 97 / 315)) ∧
    ((∀ {x : ℝ}, 0 ≤ x → x * Real.exp (-x) ≤ 1 - Real.exp (-x)) ∧
     (∀ {Δ_p n ε lam : ℝ}, 0 < n → 0 < ε → 0 < lam → ε < n * lam →
        Δ_p * (n - ε / lam) ≤ 2 * n * ε →
        Δ_p ≤ 2 * ε / (1 - ε / (n * lam)))) := by
  refine ⟨⟨?_, ?_, ?_, fun _ _ => by ring⟩, ⟨?_, by norm_num⟩, ⟨?_, ?_⟩⟩
  · intro m M hm hmM Ω2 η
    have hM : 0 < M := lt_of_lt_of_le hm hmM
    refine ⟨?_, ?_⟩
    · dsimp [Ω2]
      have h1 : m ^ 4 / (16 * M ^ 2) ≤ m ^ 2 / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : m ^ 2 ≤ M ^ 2 := by nlinarith
        nlinarith [sq_nonneg m]
      linarith
    · dsimp [Ω2, η]
      field_simp [hm.ne', hM.ne']
  · intro η₁ η₂ h1 hlt
    have hη₁ : 0 < η₁ := by linarith
    have hη₂ : 0 < η₂ := by linarith
    have hdiff : (1 / (2 * η₁) - 1 / (16 * η₁ ^ 3)) - (1 / (2 * η₂) - 1 / (16 * η₂ ^ 3)) =
        (η₂ - η₁) * (8 * η₁ ^ 2 * η₂ ^ 2 - (η₁ ^ 2 + η₁ * η₂ + η₂ ^ 2)) / (16 * η₁ ^ 3 * η₂ ^ 3) := by
      field_simp [hη₁.ne', hη₂.ne']; ring
    have hnum : 0 < 8 * η₁ ^ 2 * η₂ ^ 2 - (η₁ ^ 2 + η₁ * η₂ + η₂ ^ 2) := by
      have h1_sq : 1 ≤ η₁ ^ 2 := by nlinarith
      have h2_sq : 1 ≤ η₂ ^ 2 := by nlinarith
      have h12 : η₁ ^ 2 ≤ η₁ ^ 2 * η₂ ^ 2 := le_mul_of_one_le_right (sq_nonneg _) h2_sq
      have h22 : η₂ ^ 2 ≤ η₁ ^ 2 * η₂ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h1_sq
      have h12_ge1 : 1 ≤ η₁ * η₂ := by nlinarith
      have h12' : η₁ * η₂ ≤ η₁ ^ 2 * η₂ ^ 2 := by nlinarith [sq_nonneg (η₁ * η₂ - 1)]
      have hpos_prod : 0 < η₁ ^ 2 * η₂ ^ 2 := by positivity
      linarith
    have hpos : 0 < (η₂ - η₁) * (8 * η₁ ^ 2 * η₂ ^ 2 - (η₁ ^ 2 + η₁ * η₂ + η₂ ^ 2)) /
        (16 * η₁ ^ 3 * η₂ ^ 3) := by positivity
    linarith
  · intro r hr1 hr4
    have hr0 : 0 < r := by linarith
    have h1 : 1 / r ≤ 1 := (div_le_one hr0).mpr hr1
    have h2 : 0 ≤ 8 - r - 1 / r := by linarith
    have h3 : 0 ≤ r - 1 := by linarith
    positivity
  · intro v d
    dsimp [d]
    refine ⟨by ring, by ring, by ring, ⟨fun h => by linarith, fun h => by linarith⟩⟩
  · intro x hx
    have h1 : (1 + x) * Real.exp (-x) ≤ 1 := by
      have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-x)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  · intro Δ_p n ε lam hn hε hlam hlt hle
    have h1 : 0 < 1 - ε / (n * lam) := by
      rw [sub_pos, div_lt_one (mul_pos hn hlam)]; exact hlt
    rw [le_div_iff₀ h1]
    have hrew : n - ε / lam = n * (1 - ε / (n * lam)) := by
      field_simp [hn.ne', hlam.ne']
    rw [hrew] at hle
    nlinarith

/-! ## §4. Hamiltonian Vacuum Curvature, Growing Box & Local Visibility (`hamiltonian.md`, `growing-box.md`, `local-visibility.md`) -/

/-- Exact vacuum-curvature fixed-point constants, physical gap `> 8/5`, central-configuration
obstruction (`hamiltonian.md` §§1, 3, 4, 6), and local-visibility optimization
(`local-visibility.md` §4):
1. With `α = √7 / 2`, `r = √(1 + α)`, `U_* = 1 / (4 (1 + r))`, `b_* = 3 / (16 (1 + r)²)`,
   `k_* = r / (2 (1 + r))`:
   `1/2 - 2 U_* = k_*`, `3 U_* (1/2 - 2 U_*) / (2 + 4 √7 U_*) = b_*`, `U_* < 1/10`, `3/10 < k_*`,
   and the Gauss-law Hessian sum at `U_*` exceeds `8/5` (while equaling `3` at `U = 0`);
2. For `N ≥ 1` and `b > 1/2 + 1 / (4 N³)`: `1/2 - 6 N³ b / (6 N³ + 3) < 0`;
3. For `δ > 0` and `M = (√δ)⁻¹`: `(δ M + √(M⁻² + 2 δ))² < 8 δ`. -/
theorem hamiltonian_curvature_and_growing_box :
    (let α : ℝ := √7 / 2
     let r : ℝ := √(1 + α)
     let U_s : ℝ := 1 / (4 * (1 + r))
     let b_s : ℝ := 3 / (16 * (1 + r) ^ 2)
     let k_s : ℝ := r / (2 * (1 + r))
     let G_s : ℝ := α * U_s / 2
     let h0_s : ℝ := 1 / 2 - 2 * (α * U_s / 4)
     let d5_s : ℝ := (√(3 / 4 - 5 * G_s ^ 2) - √5 * G_s) ^ 2
     let d25_s : ℝ := (√(3 / 4 - 25 * G_s ^ 2) - 5 * G_s) ^ 2
     let z0_s : ℝ := √(3 * h0_s / 2 + 3 * G_s ^ 2) - 3 * G_s
     1 / 2 - 2 * U_s = k_s ∧
     3 * U_s * (1 / 2 - 2 * U_s) / (2 + 4 * √7 * U_s) = b_s ∧
     U_s < 1 / 10 ∧ (3 / 10 : ℝ) < k_s ∧
     (8 / 5 : ℝ) < k_s + 2 * d5_s + d25_s + z0_s ^ 2 / 3 ∧
     ((1 / 2 : ℝ) + 2 * (3 / 4) + (3 / 4) + (3 * (1 / 2) / 2) / 3 = 3)) ∧
    (∀ {N b : ℝ}, 1 ≤ N → 1 / 2 + 1 / (4 * N ^ 3) < b →
      1 / 2 - 6 * N ^ 3 * b / (6 * N ^ 3 + 3) < 0) ∧
    (∀ {δ : ℝ}, 0 < δ →
      let M := (√δ)⁻¹
      (δ * M + √(M ^ (-2 : ℤ) + 2 * δ)) ^ 2 < 8 * δ) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    have h7_pos : (0 : ℝ) < √7 := Real.sqrt_pos.mpr (by norm_num)
    have h7_lb : (2.64 : ℝ) < √7 := by
      have h := Real.sqrt_lt_sqrt (by norm_num) (show (2.64 : ℝ) ^ 2 < 7 by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at h
    have h7_ub : √7 < (2.65 : ℝ) := by
      have h := Real.sqrt_lt_sqrt (by norm_num) (show (7 : ℝ) < (2.65 : ℝ) ^ 2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at h
    set r := √(1 + √7 / 2)
    have hr_pos : (0 : ℝ) < r := Real.sqrt_pos.mpr (by linarith)
    have hr_sq : r ^ 2 = 1 + √7 / 2 := Real.sq_sqrt (by linarith)
    have hr_lb : (1.52 : ℝ) < r := by
      have h := Real.sqrt_lt_sqrt (by norm_num) (show (1.52 : ℝ) ^ 2 < 1 + √7 / 2 by linarith)
      rwa [Real.sqrt_sq (by norm_num)] at h
    have hr_ub : r < (1.53 : ℝ) := by
      have h := Real.sqrt_lt_sqrt (by linarith) (show 1 + √7 / 2 < (1.53 : ℝ) ^ 2 by linarith)
      rwa [Real.sqrt_sq (by norm_num)] at h
    have h1pr : (0 : ℝ) < 1 + r := by linarith
    have hk_eq : 1 / 2 - 2 * (1 / (4 * (1 + r))) = r / (2 * (1 + r)) := by
      field_simp [h1pr.ne']; ring
    have hb_eq : 3 * (1 / (4 * (1 + r))) * (1 / 2 - 2 * (1 / (4 * (1 + r)))) /
          (2 + 4 * √7 * (1 / (4 * (1 + r)))) = 3 / (16 * (1 + r) ^ 2) := by
      rw [hk_eq]
      have hden : 2 + 4 * √7 * (1 / (4 * (1 + r))) = 2 * r := by
        field_simp [h1pr.ne']; nlinarith [hr_sq]
      rw [hden]
      field_simp [h1pr.ne', hr_pos.ne']; ring
    have hU_lt : 1 / (4 * (1 + r)) < 1 / 10 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hk_gt : (3 / 10 : ℝ) < r / (2 * (1 + r)) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    -- Bounds on G_s, h0_s, d5_s, d25_s, z0_s
    set G_s := √7 / 2 * (1 / (4 * (1 + r))) / 2
    have hG_nn : 0 ≤ G_s := by positivity
    have hG_lt : G_s < 1 / 15 := by
      dsimp [G_s]
      have h1 : √7 / 2 < 4 / 3 := by linarith
      nlinarith
    have hG_sq : G_s ^ 2 < 1 / 225 := by nlinarith
    have h5rt : √5 < 2.24 := by
      have h := Real.sqrt_lt_sqrt (by norm_num) (show (5 : ℝ) < (2.24 : ℝ) ^ 2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at h
    have hd5_base : (0.7 : ℝ) < √(3 / 4 - 5 * G_s ^ 2) - √5 * G_s := by
      have h1 : (0.85 : ℝ) < √(3 / 4 - 5 * G_s ^ 2) := by
        have h := Real.sqrt_lt_sqrt (by norm_num) (show (0.85 : ℝ) ^ 2 < 3 / 4 - 5 * G_s ^ 2 by linarith)
        rwa [Real.sqrt_sq (by norm_num)] at h
      have h2 : √5 * G_s < 0.15 := by nlinarith
      linarith
    have hd5_gt : (0.49 : ℝ) < (√(3 / 4 - 5 * G_s ^ 2) - √5 * G_s) ^ 2 := by nlinarith
    have hd25_base : (0.46 : ℝ) < √(3 / 4 - 25 * G_s ^ 2) - 5 * G_s := by
      have h1 : (0.799 : ℝ) < √(3 / 4 - 25 * G_s ^ 2) := by
        have h := Real.sqrt_lt_sqrt (by norm_num) (show (0.799 : ℝ) ^ 2 < 3 / 4 - 25 * G_s ^ 2 by linarith)
        rwa [Real.sqrt_sq (by norm_num)] at h
      linarith
    have hd25_gt : (0.2116 : ℝ) < (√(3 / 4 - 25 * G_s ^ 2) - 5 * G_s) ^ 2 := by nlinarith
    have hh0_gt : (13 / 30 : ℝ) < 1 / 2 - 2 * (√7 / 2 * (1 / (4 * (1 + r))) / 4) := by
      have : 2 * (√7 / 2 * (1 / (4 * (1 + r))) / 4) = G_s := by dsimp [G_s]; ring
      linarith
    have hz0_base : (0.6 : ℝ) < √(3 * (1 / 2 - 2 * (√7 / 2 * (1 / (4 * (1 + r))) / 4)) / 2 +
        3 * G_s ^ 2) - 3 * G_s := by
      have h1 : (0.806 : ℝ) < √(3 * (1 / 2 - 2 * (√7 / 2 * (1 / (4 * (1 + r))) / 4)) / 2 +
          3 * G_s ^ 2) := by
        have h := Real.sqrt_lt_sqrt (by norm_num)
          (show (0.806 : ℝ) ^ 2 < 3 * (1 / 2 - 2 * (√7 / 2 * (1 / (4 * (1 + r))) / 4)) / 2 +
            3 * G_s ^ 2 by nlinarith)
        rwa [Real.sqrt_sq (by norm_num)] at h
      linarith
    have hz0_gt : (0.36 : ℝ) < (√(3 * (1 / 2 - 2 * (√7 / 2 * (1 / (4 * (1 + r))) / 4)) / 2 +
        3 * G_s ^ 2) - 3 * G_s) ^ 2 := by nlinarith
    exact ⟨hk_eq, hb_eq, hU_lt, hk_gt, by linarith, by norm_num⟩
  · intro N b hN hb
    have hN3 : 0 < N ^ 3 := by positivity
    have hden : 0 < 6 * N ^ 3 + 3 := by linarith
    rw [sub_neg, lt_div_iff₀ hden]
    have hb' : 2 * N ^ 3 + 1 < 4 * N ^ 3 * b := by
      have h1 : 1 / (4 * N ^ 3) < b - 1 / 2 := by linarith
      rw [div_lt_iff₀ (by positivity)] at h1; linarith
    linarith
  · intro δ hδ M
    have hs : 0 < √δ := Real.sqrt_pos.mpr hδ
    have h1 : δ * M = √δ := by
      dsimp [M]; field_simp [hs.ne']; exact (Real.sq_sqrt hδ.le).symm
    have h2 : M ^ (-2 : ℤ) = δ := by
      dsimp [M]; rw [zpow_neg, zpow_two, mul_inv_rev, inv_inv, Real.mul_self_sqrt hδ.le]
    rw [h1, h2, show δ + 2 * δ = 3 * δ by ring, Real.sqrt_mul (by norm_num)]
    have hrew : (√δ + √3 * √δ) ^ 2 = (1 + √3) ^ 2 * δ := by
      rw [← one_add_mul, mul_pow, Real.sq_sqrt hδ.le]
    rw [hrew]
    have h3 : √3 < 1.8 := by
      have h := Real.sqrt_lt_sqrt (by norm_num) (show (3 : ℝ) < (1.8 : ℝ) ^ 2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at h
    have hc : (1 + √3) ^ 2 < 8 := by nlinarith [Real.sqrt_nonneg 3]
    exact mul_lt_mul_of_pos_right hc hδ

/-! ## §5. Inertia, Light Trap & Local Flux (`inertia.md`, `light-trap.md`, `local-flux.md`) -/

/-- Finite-step inertia identity, stretched-exponential control (`inertia.md` §§4–5),
light-trap dispersion, hyperboloid, tension trap, Hopf mode, and conformal Maxwell stress
(`light-trap.md` §§2–5):
1. For `h > 0`, `0 < r_n < r_{n+1} < 1`, `c2 = (1 - r_n)² / (4 r_n (r_{n+1} - r_n))`:
   `h / (1 - r_{n+1}) - h / (1 - r_n) = (h / (4 c2)) * ((1 - r_n) / (r_n (1 - r_{n+1})))`;
   and for `a > 0, t > 0`: `d/dt exp(-2 √(a t)) = -√(a / t) exp(-2 √(a t))`, with
   `√(a / t) * (√(t / a) + 1 / (2 a)) - 1 = 1 / (2 √(a t))`;
2. Dispersion bound `(1 - v)² t² E ≤ Q₀ → E ≤ Q₀ / ((1 - v)² t²)`;
3. De Sitter hyperboloid `R(t) = √(R₀² + t²)` (`R₀ > 0`) satisfies `R R'' = 1 - R'²`;
4. Tension trap `U(R) = 2 π² σ R³ + C / R` at `R_*⁴ = C / (6 π² σ)` has `U'(R_*) = 0`,
   `U(R_*) = 8 π² σ R_*³`, and `U''(R_*) / U(R_*) = 3 / R_*²`;
5. Hopf shape discriminant `16 l (l + 2) - 12 q² > 0` for `l ≥ 1, |q| ≤ l`, with static mode
   `3 · 4² - 6 · (6 + 2) = 0`;
6. Conformal Maxwell stress `f(x) = (t² + x²)⁻⁴ ((1 - 2 x² / (t² + x²))² - 1/4)` satisfies
   `-f''(0) = 14 / t¹⁰` for every `t > 0`. -/
theorem inertia_light_trap_and_local_flux :
    ((∀ {h r0 r1 : ℝ}, 0 < r0 → r0 < r1 → r1 < 1 →
        let c2 := (1 - r0) ^ 2 / (4 * r0 * (r1 - r0))
        h / (1 - r1) - h / (1 - r0) = (h / (4 * c2)) * ((1 - r0) / (r0 * (1 - r1)))) ∧
     (∀ {a t : ℝ}, 0 < a → 0 < t →
        HasDerivAt (fun s => Real.exp (-2 * √(a * s)))
          (-√(a / t) * Real.exp (-2 * √(a * t))) t ∧
        √(a / t) * (√(t / a) + 1 / (2 * a)) - 1 = 1 / (2 * √(a * t)))) ∧
    (∀ {v t E Q₀ : ℝ}, 0 < v → v < 1 → 0 < t → (1 - v) ^ 2 * t ^ 2 * E ≤ Q₀ →
      E ≤ Q₀ / ((1 - v) ^ 2 * t ^ 2)) ∧
    (∀ {R₀ : ℝ} (t : ℝ), 0 < R₀ →
      let R := fun s : ℝ => √(R₀ ^ 2 + s ^ 2)
      let R' := fun s : ℝ => s / √(R₀ ^ 2 + s ^ 2)
      let R'' := fun s : ℝ => R₀ ^ 2 / (√(R₀ ^ 2 + s ^ 2)) ^ 3
      HasDerivAt R (R' t) t ∧ HasDerivAt R' (R'' t) t ∧ R t * R'' t = 1 - (R' t) ^ 2) ∧
    (∀ {σ C R_s : ℝ}, 0 < σ → 0 < C → 0 < R_s → R_s ^ 4 = C / (6 * Real.pi ^ 2 * σ) →
      let U := fun R : ℝ => 2 * Real.pi ^ 2 * σ * R ^ 3 + C / R
      let U' := fun R : ℝ => 6 * Real.pi ^ 2 * σ * R ^ 2 - C / R ^ 2
      let U'' := fun R : ℝ => 12 * Real.pi ^ 2 * σ * R + 2 * C / R ^ 3
      HasDerivAt U (U' R_s) R_s ∧ HasDerivAt U' (U'' R_s) R_s ∧
      U' R_s = 0 ∧ U R_s = 8 * Real.pi ^ 2 * σ * R_s ^ 3 ∧ U'' R_s / U R_s = 3 / R_s ^ 2) ∧
    ((∀ (l : ℕ) (q : ℝ), 1 ≤ l → |q| ≤ (l : ℝ) →
        (0 : ℝ) < 16 * (l : ℝ) * ((l : ℝ) + 2) - 12 * q ^ 2) ∧
     ((3 : ℝ) * 4 ^ 2 - 6 * (6 + 2) = 0)) ∧
    (∀ {t : ℝ}, 0 < t →
      let f := fun x : ℝ => (t ^ 2 + x ^ 2) ^ (-4 : ℤ) * ((1 - 2 * x ^ 2 / (t ^ 2 + x ^ 2)) ^ 2 - 1 / 4)
      ∃ f' : ℝ → ℝ, (∀ x, HasDerivAt f (f' x) x) ∧ HasDerivAt f' (-14 / t ^ 10) 0) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ⟨?_, by norm_num⟩, ?_⟩
  · intro h r0 r1 hr0 h01 h11 c2
    dsimp [c2]
    have h1 : 1 - r0 ≠ 0 := by linarith
    have h2 : 1 - r1 ≠ 0 := by linarith
    have h3 : r1 - r0 ≠ 0 := by linarith
    field_simp [hr0.ne', h1, h2, h3]; ring
  · intro a t ha ht
    refine ⟨?_, ?_⟩
    · have hlin : HasDerivAt (fun s => a * s) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      have hrt : HasDerivAt (fun s => √(a * s)) (a / (2 * √(a * t))) t := by
        have h := hlin.sqrt (by positivity)
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
      have hexp := (hrt.const_mul (-2 : ℝ)).exp
      convert hexp using 1
      have h1 : √(a / t) = a / √(a * t) := by
        rw [Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
        have hsa : 0 < √a := Real.sqrt_pos.mpr ha
        have hst : 0 < √t := Real.sqrt_pos.mpr ht
        field_simp [hsa.ne', hst.ne']
        exact Real.sq_sqrt ha.le
      rw [h1]; ring
    · rw [Real.sqrt_div ha.le, Real.sqrt_div ht.le, Real.sqrt_mul ha.le]
      have hsa : 0 < √a := Real.sqrt_pos.mpr ha
      have hst : 0 < √t := Real.sqrt_pos.mpr ht
      field_simp [ha.ne', ht.ne', hsa.ne', hst.ne']
      rw [show √a * (√t * 2 * a + √a - √t * 2 * a) = √a ^ 2 by ring, Real.sq_sqrt ha.le]
  · intro v t E Q₀ hv0 hv1 ht hle
    have hden : 0 < (1 - v) ^ 2 * t ^ 2 := by positivity
    rwa [le_div_iff₀ hden, mul_comm]
  · intro R₀ t hR₀ R R' R''
    have hpos : ∀ s : ℝ, 0 < R₀ ^ 2 + s ^ 2 := fun s => by positivity
    have hd1 : HasDerivAt R (R' t) t := by
      have hq : HasDerivAt (fun s => R₀ ^ 2 + s ^ 2) (2 * t) t := by
        simpa using ((hasDerivAt_pow 2 t).const_add (R₀ ^ 2))
      have h := hq.sqrt (hpos t).ne'
      dsimp [R, R']
      convert h using 1; ring
    have hd2 : HasDerivAt R' (R'' t) t := by
      have hq : HasDerivAt (fun s => R₀ ^ 2 + s ^ 2) (2 * t) t := by
        simpa using ((hasDerivAt_pow 2 t).const_add (R₀ ^ 2))
      have hR : HasDerivAt (fun s => √(R₀ ^ 2 + s ^ 2)) (t / √(R₀ ^ 2 + t ^ 2)) t := by
        have h := hq.sqrt (hpos t).ne'
        convert h using 1; ring
      have hdiv := (hasDerivAt_id t).div hR (Real.sqrt_pos.mpr (hpos t)).ne'
      dsimp [R', R'']
      convert hdiv using 1
      · ext u; simp [Pi.div_apply]
      · have hsr : 0 < √(R₀ ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (hpos t)
        have hsq : (√(R₀ ^ 2 + t ^ 2)) ^ 2 = R₀ ^ 2 + t ^ 2 := Real.sq_sqrt (hpos t).le
        simp only [id_eq]
        field_simp [hsr.ne']
        nlinarith [hsq]
    have hid : R t * R'' t = 1 - (R' t) ^ 2 := by
      dsimp [R, R', R'']
      have hsr : 0 < √(R₀ ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (hpos t)
      have hsq : (√(R₀ ^ 2 + t ^ 2)) ^ 2 = R₀ ^ 2 + t ^ 2 := Real.sq_sqrt (hpos t).le
      field_simp [hsr.ne']
      nlinarith [hsq]
    exact ⟨hd1, hd2, hid⟩
  · intro σ C R_s hσ hC hR hR4 U U' U''
    have hpi : 0 < Real.pi := Real.pi_pos
    have hC_eq : C = 6 * Real.pi ^ 2 * σ * R_s ^ 4 := by
      rw [eq_div_iff (by positivity)] at hR4; linarith
    have hd1 : HasDerivAt U (U' R_s) R_s := by
      have h1 : HasDerivAt (fun R => 2 * Real.pi ^ 2 * σ * R ^ 3)
          (2 * Real.pi ^ 2 * σ * (3 * R_s ^ 2)) R_s := by
        simpa using (hasDerivAt_pow 3 R_s).const_mul (2 * Real.pi ^ 2 * σ)
      have h2 : HasDerivAt (fun R => C / R) (-C / R_s ^ 2) R_s := by
        have := (hasDerivAt_inv hR.ne').const_mul C
        simpa [div_eq_mul_inv] using this
      dsimp [U, U']
      convert h1.add h2 using 1; ring
    have hd2 : HasDerivAt U' (U'' R_s) R_s := by
      have h1 : HasDerivAt (fun R => 6 * Real.pi ^ 2 * σ * R ^ 2)
          (6 * Real.pi ^ 2 * σ * (2 * R_s)) R_s := by
        simpa using (hasDerivAt_pow 2 R_s).const_mul (6 * Real.pi ^ 2 * σ)
      have h2 : HasDerivAt (fun R => C / R ^ 2) (-2 * C / R_s ^ 3) R_s := by
        have h := (hasDerivAt_const R_s C).div (hasDerivAt_pow 2 R_s) (pow_ne_zero 2 hR.ne')
        convert h using 1
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_mul, zero_sub]
        field_simp [hR.ne']
      dsimp [U', U'']
      convert h1.sub h2 using 1; ring
    have hzero : U' R_s = 0 := by
      dsimp [U']; rw [hC_eq]; field_simp [hR.ne']; ring
    have hval : U R_s = 8 * Real.pi ^ 2 * σ * R_s ^ 3 := by
      dsimp [U]; rw [hC_eq]; field_simp [hR.ne']; ring
    have hrat : U'' R_s / U R_s = 3 / R_s ^ 2 := by
      rw [hval]; dsimp [U'']; rw [hC_eq]
      field_simp [hR.ne', hpi.ne', hσ.ne']; ring
    exact ⟨hd1, hd2, hzero, hval, hrat⟩
  · intro l q hl hq
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hq2 : q ^ 2 ≤ (l : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg q) hq 2
      rwa [sq_abs] at this
    nlinarith
  · intro t ht f
    -- Write `f(x) = (3 t⁴ - 10 t² x² + 3 x⁴) / (4 (t² + x²)⁶)`
    have hpos : ∀ x : ℝ, 0 < t ^ 2 + x ^ 2 := fun x => by positivity
    have hf_eq : f = fun x => (3 * t ^ 4 - 10 * t ^ 2 * x ^ 2 + 3 * x ^ 4) / (4 * (t ^ 2 + x ^ 2) ^ 6) := by
      ext x; dsimp [f]
      have hne : t ^ 2 + x ^ 2 ≠ 0 := (hpos x).ne'
      rw [zpow_neg, show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast]
      field_simp [hne]; ring
    rw [hf_eq]
    let num := fun x : ℝ => 3 * t ^ 4 - 10 * t ^ 2 * x ^ 2 + 3 * x ^ 4
    let den := fun x : ℝ => 4 * (t ^ 2 + x ^ 2) ^ 6
    let f' := fun x : ℝ =>
      ((-20 * t ^ 2 * x + 12 * x ^ 3) * den x - num x * (48 * x * (t ^ 2 + x ^ 2) ^ 5)) / (den x) ^ 2
    refine ⟨f', ?_, ?_⟩
    · intro x
      have hnum : HasDerivAt num (-20 * t ^ 2 * x + 12 * x ^ 3) x := by
        have h1 : HasDerivAt (fun s : ℝ => 3 * t ^ 4 - 10 * t ^ 2 * s ^ 2) (-20 * t ^ 2 * x) x := by
          have := ((hasDerivAt_pow 2 x).const_mul (10 * t ^ 2)).const_sub (3 * t ^ 4)
          convert this using 1; ring
        have h2 : HasDerivAt (fun s : ℝ => 3 * s ^ 4) (12 * x ^ 3) x := by
          have := (hasDerivAt_pow 4 x).const_mul (3 : ℝ)
          convert this using 1; ring
        exact h1.add h2
      have hden : HasDerivAt den (48 * x * (t ^ 2 + x ^ 2) ^ 5) x := by
        have hq : HasDerivAt (fun s : ℝ => t ^ 2 + s ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_pow 2 x).const_add (t ^ 2)
        have h := (hq.pow 6).const_mul (4 : ℝ)
        convert h using 1; ring
      exact hnum.div hden (by positivity)
    · -- Compute `f'(x) = x * g(x)` and differentiate at `x = 0`!
      let g := fun x : ℝ =>
        ((-20 * t ^ 2 + 12 * x ^ 2) * den x - num x * (48 * (t ^ 2 + x ^ 2) ^ 5)) / (den x) ^ 2
      have hf'_eq : f' = fun x => x * g x := by
        ext x; dsimp [f', g]; ring
      rw [hf'_eq]
      have hg_cont : ContinuousAt g 0 := by
        have hid : ContinuousAt (fun x : ℝ => x) 0 := continuousAt_id
        have hx2 : ContinuousAt (fun x : ℝ => x ^ 2) 0 := hid.pow 2
        have htx : ContinuousAt (fun x : ℝ => t ^ 2 + x ^ 2) 0 := continuousAt_const.add hx2
        have hnum_c : ContinuousAt num 0 :=
          (continuousAt_const.sub (continuousAt_const.mul hx2)).add
            (continuousAt_const.mul (hid.pow 4))
        have hden_c : ContinuousAt den 0 := continuousAt_const.mul (htx.pow 6)
        have hden_ne : (den 0) ^ 2 ≠ 0 := by dsimp [den]; positivity
        have h1 : ContinuousAt (fun x : ℝ => (-20 * t ^ 2 + 12 * x ^ 2) * den x) 0 :=
          (continuousAt_const.add (continuousAt_const.mul hx2)).mul hden_c
        have h2 : ContinuousAt (fun x : ℝ => num x * (48 * (t ^ 2 + x ^ 2) ^ 5)) 0 :=
          hnum_c.mul (continuousAt_const.mul (htx.pow 5))
        exact (h1.sub h2).div (hden_c.pow 2) hden_ne
      have hderiv0 : HasDerivAt (fun x : ℝ => x * g x) (1 * g 0) 0 := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hlim : Filter.Tendsto (fun s : ℝ => g s) (nhdsWithin 0 {0}ᶜ) (nhds (1 * g 0)) := by
          simpa using hg_cont.tendsto.mono_left nhdsWithin_le_nhds
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : s ≠ 0 := hs
        simp [smul_eq_mul]
        field_simp [hs']
      have hg0 : 1 * g 0 = -14 / t ^ 10 := by
        dsimp [g, num, den]
        field_simp [ht.ne']; ring
      rwa [hg0] at hderiv0

end YMMassGap.BendingColorHamiltonianInertia
