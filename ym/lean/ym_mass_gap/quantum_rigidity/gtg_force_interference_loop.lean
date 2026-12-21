import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Analytic GTG Identities & Inequalities: Local Force Spectrum, Plaquette Interference,
# Loop Descent, Marked Slab, Noisy Pin, and Projected Time Filters

Formalizes the paper-level analytic estimates across six Wightman GTG notes:
- `docs/ym/wightman/gtg-force.md`: exact eigenbasis time-difference & second-difference identity
  Eqs. (2), (5), `r = 0` centered value `12 + 12 t (1/2 + t)` Eq. (6), upper-band commutator bound
  Eq. (3), spectral maximum `x^{r-1} (1 - x)² ≤ 4 / (r + 1)²` (§4), and `|sinh y - y| ≤ |y|³`;
- `docs/ym/wightman/gtg-interference.md`: spin-maximum commutator weight ratio `≤ e^{-4/r}` and
  `1 - e^{-4/r} ≥ 1/r` (§6), Maxwell coherent mean bound Eq. (14) (§8), second-difference positive
  summation identity Eq. (15) (§9), time-antisymmetric filter tail fraction Eq. (21), threshold
  concentration bound (§11), and determinant test bound Eq. (26);
- `docs/ym/wightman/gtg-loop-descent.md`: exact 4-commutator identity & norm bound Eq. (2) (§2),
  conditional probability lower bound Eq. (3), iterated conditioning exponential tail (§3), and
  scale monotonicity `1 + log D ≤ ℓ (1 + log(D / ℓ))` Eq. (5) (§4);
- `docs/ym/wightman/gtg-marked-slab.md`: exact SU(2) commutator constants Eqs. (7)–(8),
  convex decay difference `f(l - 1) - f(l) ≤ f(l - r) / r` (§5), and positive force quotient
  additive error Eq. (12);
- `docs/ym/wightman/gtg-noisy-pin.md`: simultaneous cost `18 b + λ` Eq. (3) & odd trial bound Eq. (5),
  exact 24-unit-quaternion 4-design moments and constant `224 / 9` Eq. (6), and independent SU(2)
  rotors fraction limit `2 / 3` & optimal `λ = √(32 b)` Eq. (8);
- `docs/ym/wightman/gtg-projected-filters.md`: Lipschitz polynomial interval lower bound & tail
  transfer Eq. (1) (§3), trigonometric geometric-sum kernel identity (§3), and cooling single-mark
  two-step ratio limit `96` Eq. (3) (§5).
-/

namespace YMMassGap.GTGForceInterferenceLoop

open Filter Topology BigOperators

private lemma one_le_cosh_aux (w : ℝ) : 1 ≤ Real.cosh w := by
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp w, Real.add_one_le_exp (-w)]

private lemma hasDerivAt_sinh_aux (w : ℝ) : HasDerivAt Real.sinh (Real.cosh w) w := by
  have h := ((Real.hasDerivAt_exp w).sub
    ((Real.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w))).div_const 2
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => Real.sinh_eq z)).congr_deriv ?_
  rw [Real.cosh_eq]; ring

private lemma hasDerivAt_cosh_aux (w : ℝ) : HasDerivAt Real.cosh (Real.sinh w) w := by
  have h := ((Real.hasDerivAt_exp w).add
    ((Real.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w))).div_const 2
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => Real.cosh_eq z)).congr_deriv ?_
  rw [Real.sinh_eq]; ring

/-! ## §1. Local Force Time Difference & Spectral Bounds (`gtg-force.md`) -/

/-- Exact force time-difference identities and spectral bounds (`docs/ym/wightman/gtg-force.md` §§1–4):
1. Second-difference identity Eq. (5): for `x_i > 0`, `r ≥ 1`,
   `∑ w_i² ((1 - x_i) / √x_i)² x_i^r = A(r - 1) + A(r + 1) - 2 A(r)`;
2. Centered `r = 0` value Eq. (6): with `a₀ = 1/2`, `a₁ = 2 t - 3/2`, `a_{-1} = a₁ + 4`,
   `(3/2)(a_{-1}² + a₁² - 2 a₀²) = 12 + 12 t (1/2 + t)`;
3. Upper relative band factor Eq. (3): for `η ∈ [1/2, 1]` and `x_i, x_j ∈ [η, 1]`,
   `|x_i - x_j| / √(x_i x_j) ≤ 2 (1 - η)`;
4. Spectral maximum (§4): for `r ≥ 2` and `x ∈ [0, 1]`, `x^{r-1} (1 - x)² ≤ 4 / (r + 1)²`;
5. Hyperbolic sine cubic remainder (§2): for `|y| ≤ 1`, `|sinh y - y| ≤ |y|³`. -/
theorem force_time_difference_and_spectral_bounds {ι : Type*} [Fintype ι] :
    (∀ (w x : ι → ℝ) (r : ℕ), (∀ i, 0 < x i) → 1 ≤ r →
      let A : ℕ → ℝ := fun m => ∑ i : ι, (w i) ^ 2 * (x i) ^ m
      ∑ i : ι, (w i) ^ 2 * ((1 - x i) / √(x i)) ^ 2 * (x i) ^ r =
        A (r - 1) + A (r + 1) - 2 * A r) ∧
    (∀ t : ℝ,
      let a0 : ℝ := 1 / 2
      let a1 : ℝ := 2 * t - 3 / 2
      let am1 : ℝ := a1 + 4
      (3 / 2 : ℝ) * (am1 ^ 2 + a1 ^ 2 - 2 * a0 ^ 2) = 12 + 12 * t * (1 / 2 + t)) ∧
    (∀ {η x_i x_j : ℝ}, 1 / 2 ≤ η → η ≤ x_i → x_i ≤ 1 → η ≤ x_j → x_j ≤ 1 →
      |x_i - x_j| / √(x_i * x_j) ≤ 2 * (1 - η)) ∧
    (∀ {r : ℕ} {x : ℝ}, 2 ≤ r → 0 ≤ x → x ≤ 1 →
      x ^ (r - 1) * (1 - x) ^ 2 ≤ 4 / ((r : ℝ) + 1) ^ 2) ∧
    (∀ {y : ℝ}, |y| ≤ 1 → |Real.sinh y - y| ≤ |y| ^ 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w x r hx hr A
    dsimp [A]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxi := hx i
    have hpow : (x i) ^ r = (x i) ^ (r - 1) * x i := by
      rw [← pow_succ, Nat.sub_add_cancel hr]
    simp only [pow_succ, hpow, div_pow]
    field_simp [hxi.ne']
    rw [Real.sq_sqrt hxi.le]
    ring
  · intro t a0 a1 am1
    dsimp [a0, a1, am1]; ring
  · intro η x_i x_j hη hxi0 hxi1 hxj0 hxj1
    have hη_pos : 0 < η := by linarith
    have hsq : η ≤ √(x_i * x_j) := by
      rw [← Real.sqrt_sq hη_pos.le]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have habs : |x_i - x_j| ≤ 1 - η := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |x_i - x_j| / √(x_i * x_j)
        ≤ (1 - η) / η := by
          exact (div_le_div_of_nonneg_right habs (by linarith)).trans
            (div_le_div_of_nonneg_left (by linarith) hη_pos hsq)
      _ ≤ 2 * (1 - η) := by
          rw [div_le_iff₀ hη_pos]; nlinarith
  · intro r x hr hx0 hx1
    let g : ℝ → ℝ := fun u => u ^ (r - 1) * (1 - u) ^ 2
    let g' : ℝ → ℝ := fun u => u ^ (r - 2) * (1 - u) * (((r : ℝ) - 1) - ((r : ℝ) + 1) * u)
    have hg_deriv : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u => by
      have h1 : HasDerivAt (fun y : ℝ => y ^ (r - 1)) (((r - 1 : ℕ) : ℝ) * u ^ (r - 2)) u := by
        have := hasDerivAt_pow (r - 1) u
        rwa [show r - 1 - 1 = r - 2 by omega] at this
      have h2 : HasDerivAt (fun y : ℝ => (1 - y) ^ 2) (-2 * (1 - u)) u := by
        have hlin : HasDerivAt (fun y : ℝ => 1 - y) (-1) u := by
          simpa using (hasDerivAt_id' u).const_sub 1
        have hpow := hlin.pow 2
        refine hpow.congr_deriv ?_; ring
      refine (h1.mul h2).congr_deriv ?_
      dsimp [g']
      have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      have hpow_eq : u ^ (r - 1) = u ^ (r - 2) * u := by
        rw [← pow_succ, show r - 2 + 1 = r - 1 by omega]
      rw [hr1, hpow_eq]; ring
    set x_star : ℝ := ((r : ℝ) - 1) / ((r : ℝ) + 1)
    have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hx_star0 : 0 ≤ x_star := by
      dsimp [x_star]
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      exact div_nonneg (by linarith) hr_pos.le
    have hx_star1 : x_star ≤ 1 := by
      dsimp [x_star]; rw [div_le_one hr_pos]; linarith
    have hle_star : g x ≤ g x_star := by
      rcases le_total x x_star with hxx | hxx
      · have hmono : MonotoneOn g (Set.Icc 0 x_star) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 x_star)
            (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
            (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt)
            (fun u hu => by
              rw [interior_Icc] at hu
              rw [(hg_deriv u).deriv]
              dsimp [g']
              have h1 : 0 ≤ u ^ (r - 2) := pow_nonneg hu.1.le _
              have h2 : 0 ≤ 1 - u := by linarith [hu.2.le.trans hx_star1]
              have h3 : 0 ≤ ((r : ℝ) - 1) - ((r : ℝ) + 1) * u := by
                have := (le_div_iff₀ hr_pos).mp hu.2.le
                linarith
              positivity)
        exact hmono ⟨hx0, hxx⟩ ⟨hx_star0, le_rfl⟩ hxx
      · have hanti : AntitoneOn g (Set.Icc x_star 1) :=
          antitoneOn_of_deriv_nonpos (convex_Icc x_star 1)
            (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
            (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt)
            (fun u hu => by
              rw [interior_Icc] at hu
              rw [(hg_deriv u).deriv]
              dsimp [g']
              have h1 : 0 ≤ u ^ (r - 2) := pow_nonneg (hx_star0.trans hu.1.le) _
              have h2 : 0 ≤ 1 - u := by linarith [hu.2]
              have h3 : ((r : ℝ) - 1) - ((r : ℝ) + 1) * u ≤ 0 := by
                have := (div_le_iff₀ hr_pos).mp hu.1.le
                linarith
              nlinarith [mul_nonneg h1 h2])
        exact hanti ⟨le_rfl, hx_star1⟩ ⟨hxx, hx1⟩ hxx
    refine hle_star.trans ?_
    dsimp [g]
    have hpow1 : x_star ^ (r - 1) ≤ 1 := pow_le_one₀ hx_star0 hx_star1
    have h1mx : (1 - x_star) ^ 2 = 4 / ((r : ℝ) + 1) ^ 2 := by
      dsimp [x_star]; field_simp [hr_pos.ne']; ring
    rw [h1mx]
    exact mul_le_of_le_one_left (by positivity) hpow1
  · intro y hy
    -- Reduce to `y ≥ 0` by oddness of `sinh y - y`
    have hnonneg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ Real.sinh t - t ∧ Real.sinh t - t ≤ t ^ 3 := by
      intro t ht0 ht1
      have hcosh_le : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → Real.cosh u ≤ 1 + u ^ 2 := by
        intro u hu0 hu1
        have he1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
        have hcosh1 : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → Real.cosh v ≤ 2 := fun v hv0 hv1 => by
          rw [Real.cosh_eq]
          have h1 : Real.exp v ≤ Real.exp 1 := Real.exp_le_exp.mpr hv1
          have h2 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          linarith
        -- `f1(v) = 2 v - sinh v` has derivative `2 - cosh v ≥ 0` on `[0, 1]`, so `sinh v ≤ 2 v`
        have hsinh_le2 : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → Real.sinh v ≤ 2 * v := fun v hv0 hv1 => by
          let f1 : ℝ → ℝ := fun w => 2 * w - Real.sinh w
          have hf1 : ∀ w : ℝ, HasDerivAt f1 (2 - Real.cosh w) w := fun w => by
            have h1 : HasDerivAt (fun z : ℝ => 2 * z) 2 w := by simpa using (hasDerivAt_id' w).const_mul 2
            exact h1.sub (hasDerivAt_sinh_aux w)
          have hmono : MonotoneOn f1 (Set.Icc 0 1) :=
            monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
              (fun w _ => (hf1 w).continuousAt.continuousWithinAt)
              (fun w _ => (hf1 w).differentiableAt.differentiableWithinAt)
              (fun w hw => by
                rw [interior_Icc] at hw; rw [(hf1 w).deriv]; linarith [hcosh1 w hw.1.le hw.2.le])
          have h0 := hmono ⟨le_rfl, zero_le_one⟩ ⟨hv0, hv1⟩ hv0
          simp [f1] at h0; linarith
        -- `f2(v) = 1 + v^2 - cosh v` has derivative `2 v - sinh v ≥ 0` on `[0, 1]`
        let f2 : ℝ → ℝ := fun w => 1 + w ^ 2 - Real.cosh w
        have hf2 : ∀ w : ℝ, HasDerivAt f2 (2 * w - Real.sinh w) w := fun w => by
          have h1 : HasDerivAt (fun z : ℝ => 1 + z ^ 2) (2 * w) w := by
            simpa using (hasDerivAt_pow 2 w).const_add 1
          exact h1.sub (hasDerivAt_cosh_aux w)
        have hmono2 : MonotoneOn f2 (Set.Icc 0 1) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
            (fun w _ => (hf2 w).continuousAt.continuousWithinAt)
            (fun w _ => (hf2 w).differentiableAt.differentiableWithinAt)
            (fun w hw => by
              rw [interior_Icc] at hw; rw [(hf2 w).deriv]; linarith [hsinh_le2 w hw.1.le hw.2.le])
        have h0 := hmono2 ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1⟩ hu0
        simp [f2] at h0; linarith
      refine ⟨?_, ?_⟩
      · -- `sinh t - t ≥ 0` since `(sinh - id)' = cosh - 1 ≥ 0`
        let f : ℝ → ℝ := fun w => Real.sinh w - w
        have hf : ∀ w : ℝ, HasDerivAt f (Real.cosh w - 1) w := fun w =>
          (hasDerivAt_sinh_aux w).sub (hasDerivAt_id' w)
        have hmono : Monotone f :=
          monotone_of_deriv_nonneg (fun w => (hf w).differentiableAt) (fun w => by
            rw [(hf w).deriv]; linarith [one_le_cosh_aux w])
        have h0 := hmono ht0; simp [f] at h0; linarith
      · -- `t + t^3 - sinh t ≥ 0` since derivative is `1 + 3 t^2 - cosh t ≥ 2 t^2 ≥ 0` on `[0, 1]`
        let f : ℝ → ℝ := fun w => w + w ^ 3 - Real.sinh w
        have hf : ∀ w : ℝ, HasDerivAt f (1 + 3 * w ^ 2 - Real.cosh w) w := fun w => by
          have h1 := (hasDerivAt_id' w).add (hasDerivAt_pow 3 w)
          refine (h1.sub (hasDerivAt_sinh_aux w)).congr_deriv ?_; ring
        have hmono : MonotoneOn f (Set.Icc 0 1) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
            (fun w _ => (hf w).continuousAt.continuousWithinAt)
            (fun w _ => (hf w).differentiableAt.differentiableWithinAt)
            (fun w hw => by
              rw [interior_Icc] at hw; rw [(hf w).deriv]
              have := hcosh_le w hw.1.le hw.2.le
              nlinarith)
        have h0 := hmono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
        simp [f] at h0; linarith
    rcases le_total 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at hy ⊢
      have ⟨h1, h2⟩ := hnonneg y hy0 hy
      rwa [abs_of_nonneg h1]
    · have hny0 : 0 ≤ -y := by linarith
      have hny1 : -y ≤ 1 := by rwa [abs_of_nonpos hy0] at hy
      have ⟨h1, h2⟩ := hnonneg (-y) hny0 hny1
      have hodd : Real.sinh y - y = -(Real.sinh (-y) - (-y)) := by
        rw [Real.sinh_neg]; ring
      rw [hodd, abs_neg, abs_of_nonneg h1, abs_of_nonpos hy0]
      exact h2

/-! ## §2. Plaquette Interference, Maxwell Coherent Mean & Filter Bounds (`gtg-interference.md`) -/

/-- Plaquette interference and time-antisymmetric filter estimates
(`docs/ym/wightman/gtg-interference.md` §§6, 8–11):
1. Spin-maximum commutator weight ratio (§6): for `d ≥ 1`, `b = 4 √d`, `3 ≤ r ≤ 4 d`, `n : Fin 3 → ℝ`
   with `0 ≤ n j`, `(1 - 3/r)² ∏_j (1 - (n_j + b)^{-2})^{-1} ≤ exp(-4/r)` and `1 - exp(-4/r) ≥ 1/r`;
2. Maxwell coherent mean bound Eq. (14) (§8): from `b = 1 - 4 a`, `1/8 ≤ a`, `1/8 ≤ b`,
   `a ≤ 7/32`, `a² < b`, and `(4 a + 2 b)(2/√π)/8 = (1 + b)/(4 √π) ≥ 9 / (32 √π)`;
3. Second-difference positive summation identity Eq. (15) (§9):
   for `x ∈ [0, 1)`, `n : ℕ`, `∑_{j=0}^{N-1} (j + 1) x^{n+j} (1 - x)² → x^n`;
4. Tail weight ratio Eq. (21) (§10): `1/2 ≤ exp(-2 E) cosh(2 E) ≤ 1` for `E ≥ 0`;
5. Concentration lower fraction (§11): if `p ∈ [0, 1]` and `e^{-r} < p + (1 - p) e^{-(r+δ)}`,
   then `(e^{-r} - e^{-(r+δ)}) / (1 - e^{-(r+δ)}) < p`;
6. Determinant test constant Eq. (26) & spectral gap conversion (§11):
   `(2/π²)(π²/12) = 1/6`, and `(2/π²) √(r² - g²) ≤ b < 2 r / π²` implies `√(r² - (π² b / 2)²) ≤ g`. -/
theorem interference_maxwell_and_filter_bounds :
    (∀ {d r : ℝ} (n : Fin 3 → ℝ), 1 ≤ d → 3 ≤ r → r ≤ 4 * d → (∀ j, 0 ≤ n j) →
      let b := 4 * √d
      (1 - 3 / r) ^ 2 * ∏ j : Fin 3, (1 - 1 / (n j + b) ^ 2)⁻¹ ≤ Real.exp (-4 / r) ∧
      1 / r ≤ 1 - Real.exp (-4 / r)) ∧
    (∀ {a b : ℝ}, b = 1 - 4 * a → 1 / 8 ≤ a → 1 / 8 ≤ b →
      a ≤ 7 / 32 ∧ a ^ 2 < b ∧
      (4 * a + 2 * b) * (2 / √Real.pi) / 8 = (1 + b) / (4 * √Real.pi) ∧
      9 / (32 * √Real.pi) ≤ (1 + b) / (4 * √Real.pi)) ∧
    (∀ {x : ℝ} (n : ℕ), 0 ≤ x → x < 1 →
      Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * x ^ (n + j) * (1 - x) ^ 2)
        atTop (𝓝 (x ^ n))) ∧
    (∀ {E : ℝ}, 0 ≤ E →
      1 / 2 ≤ Real.exp (-2 * E) * Real.cosh (2 * E) ∧
      Real.exp (-2 * E) * Real.cosh (2 * E) ≤ 1) ∧
    (∀ {p r δ : ℝ}, 0 < r → 0 < δ →
      Real.exp (-r) < p + (1 - p) * Real.exp (-(r + δ)) →
      0 < (Real.exp (-r) - Real.exp (-(r + δ))) / (1 - Real.exp (-(r + δ))) ∧
      (Real.exp (-r) - Real.exp (-(r + δ))) / (1 - Real.exp (-(r + δ))) < p) ∧
    (((2 : ℝ) / Real.pi ^ 2) * (Real.pi ^ 2 / 12) = 1 / 6 ∧
     ∀ {r g b : ℝ}, 0 ≤ g → g ≤ r → 0 ≤ b → b ≤ 2 * r / Real.pi ^ 2 →
       (2 / Real.pi ^ 2) * √(r ^ 2 - g ^ 2) ≤ b →
       √(r ^ 2 - (Real.pi ^ 2 * b / 2) ^ 2) ≤ g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d r n hd hr3 hr4d hn b
    have hr_pos : 0 < r := by linarith
    have hb_ge4 : 4 ≤ b := by
      dsimp [b]
      have : 1 ≤ √d := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd
      linarith
    have hb2 : b ^ 2 = 16 * d := by
      dsimp [b]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    refine ⟨?_, ?_⟩
    · have hsq_le : (1 - 3 / r) ^ 2 ≤ Real.exp (-6 / r) := by
        have h1 : 1 - 3 / r ≤ Real.exp (-3 / r) := by
          have := Real.add_one_le_exp (-3 / r); rw [neg_div] at this ⊢; linarith
        have hnn : 0 ≤ 1 - 3 / r := by rw [sub_nonneg, div_le_one hr_pos]; linarith
        calc (1 - 3 / r) ^ 2 ≤ (Real.exp (-3 / r)) ^ 2 := pow_le_pow_left₀ hnn h1 2
          _ = Real.exp (-6 / r) := by rw [sq, ← Real.exp_add]; congr 1; ring
      have hfac : ∀ j : Fin 3, (1 - 1 / (n j + b) ^ 2)⁻¹ ≤ Real.exp (2 / b ^ 2) := fun j => by
        set u := 1 / (n j + b) ^ 2
        have hu0 : 0 ≤ u := by positivity
        have hu_le : u ≤ 1 / b ^ 2 := by
          dsimp [u]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity)
            (pow_le_pow_left₀ (by linarith) (by linarith [hn j]) 2)
        have hu_half : u ≤ 1 / 2 := hu_le.trans (by
          rw [div_le_iff₀ (by positivity)]; nlinarith)
        have h1mu : 0 < 1 - u := by linarith
        have hprod : 1 ≤ (1 - u) * Real.exp (2 * u) := by
          have hexp : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
          have h1 : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
          exact h1.trans (mul_le_mul_of_nonneg_left hexp h1mu.le)
        have hinv : (1 - u)⁻¹ ≤ Real.exp (2 * u) := by
          rw [inv_le_iff_one_le_mul₀' h1mu]; exact hprod
        have h2u : 2 * u ≤ 2 / b ^ 2 := by
          have : 2 * (1 / b ^ 2) = 2 / b ^ 2 := by ring
          linarith
        exact hinv.trans (Real.exp_le_exp.mpr h2u)
      have hfac_nn : ∀ j : Fin 3, 0 ≤ (1 - 1 / (n j + b) ^ 2)⁻¹ := fun j => by
        have hnb : 0 < n j + b := by linarith [hn j]
        have hu_le : 1 / (n j + b) ^ 2 ≤ 1 / 16 := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hnb) (by norm_num)]
          nlinarith [hn j]
        exact inv_nonneg.mpr (by linarith)
      have hprod_le : ∏ j : Fin 3, (1 - 1 / (n j + b) ^ 2)⁻¹ ≤ Real.exp (6 / b ^ 2) := by
        rw [Fin.prod_univ_three]
        have h12 := mul_le_mul (hfac 0) (hfac 1) (hfac_nn 1) (Real.exp_pos _).le
        have h123 := mul_le_mul h12 (hfac 2) (hfac_nn 2) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        refine h123.trans_eq ?_
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hmul : (1 - 3 / r) ^ 2 * ∏ j : Fin 3, (1 - 1 / (n j + b) ^ 2)⁻¹ ≤
          Real.exp (-6 / r) * Real.exp (6 / b ^ 2) :=
        mul_le_mul hsq_le hprod_le (Finset.prod_nonneg fun j _ => hfac_nn j) (Real.exp_pos _).le
      refine hmul.trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [hb2]
      have hcmp : 6 / (16 * d) ≤ 2 / r := by
        rw [div_le_div_iff₀ (by linarith) hr_pos]; linarith
      have h62 : -6 / r + 2 / r = -4 / r := by ring
      linarith
    · have hexp_ge : 1 + 4 / r ≤ Real.exp (4 / r) := by linarith [Real.add_one_le_exp (4 / r)]
      have hexp_le : Real.exp (-4 / r) ≤ 1 / (1 + 4 / r) := by
        rw [neg_div, Real.exp_neg, one_div]
        exact inv_anti₀ (by positivity) hexp_ge
      have hfrac : 1 - 1 / (1 + 4 / r) = 4 / (r + 4) := by
        field_simp [hr_pos.ne', (by positivity : (0 : ℝ) < r + 4).ne']; ring
      have hge : 1 / r ≤ 4 / (r + 4) := by
        rw [div_le_div_iff₀ hr_pos (by positivity)]; linarith
      linarith
  · intro a b hb ha hb_lb
    have hpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    refine ⟨by linarith, by nlinarith, ?_, ?_⟩
    · field_simp [hpi.ne']; linarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hpi]
  · intro x n hx0 hx1
    have hclosed : ∀ N : ℕ,
        ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * x ^ (n + j) * (1 - x) ^ 2 =
          x ^ n * (1 - (((N : ℝ) + 1) * x ^ N - (N : ℝ) * x ^ (N + 1))) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, Nat.cast_succ, pow_add, pow_succ, pow_succ]
        ring
    simp_rw [hclosed]
    have hpow0 : Tendsto (fun N : ℕ => x ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1
    have hNpow0 : Tendsto (fun N : ℕ => (N : ℝ) * x ^ N) atTop (𝓝 0) := by
      rcases eq_or_lt_of_le hx0 with rfl | hx_pos
      · refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        simp [zero_pow (by omega : N ≠ 0)]
      · set c := -Real.log x
        have hc : 0 < c := neg_pos.mpr (Real.log_neg hx_pos hx1)
        have hbound4 : ∀ N : ℕ, (N : ℝ) * x ^ N ≤ 4 / (c ^ 2 * ((N : ℝ) + 1)) := fun N => by
          have h1 : x ^ N = (Real.exp (c * (N : ℝ)))⁻¹ := by
            rw [← Real.exp_neg]
            have : -(c * (N : ℝ)) = (N : ℝ) * Real.log x := by dsimp [c]; ring
            rw [this, Real.exp_natCast_mul, Real.exp_log hx_pos]
          rw [h1, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
          cases N with
          | zero => simp
          | succ m =>
            have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ c * ((m + 1 : ℕ) : ℝ)) 3
            simp [Finset.sum_range_succ, Nat.factorial] at hsum
            have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
            push_cast
            have hquad : ((m : ℝ) + 1) * ((m : ℝ) + 1 + 1) ≤ 2 * ((m : ℝ) + 1) ^ 2 := by nlinarith
            have hmul := mul_le_mul_of_nonneg_left hquad (sq_nonneg c)
            nlinarith
        have hzero4 : Tendsto (fun N : ℕ => 4 / (c ^ 2 * ((N : ℝ) + 1))) atTop (𝓝 0) := by
          have hden : Tendsto (fun N : ℕ => c ^ 2 * ((N : ℝ) + 1)) atTop atTop :=
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop (sq_pos_of_pos hc)
          simpa [div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero.comp hden).const_mul 4
        exact squeeze_zero (fun N => by positivity) hbound4 hzero4
    have hlim_sub : Tendsto (fun N : ℕ => ((N : ℝ) + 1) * x ^ N - (N : ℝ) * x ^ (N + 1)) atTop (𝓝 0) := by
      have hrew : (fun N : ℕ => ((N : ℝ) + 1) * x ^ N - (N : ℝ) * x ^ (N + 1)) =
          fun N : ℕ => (1 - x) * ((N : ℝ) * x ^ N) + x ^ N := by
        ext N; rw [pow_succ]; ring
      rw [hrew]
      simpa using (hNpow0.const_mul (1 - x)).add hpow0
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_sub).const_mul (x ^ n)
    simpa using hlim
  · intro E hE
    have hprod : Real.exp (-2 * E) * Real.cosh (2 * E) = (1 + Real.exp (-4 * E)) / 2 := by
      rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]
      have h1 : -2 * E + 2 * E = 0 := by ring
      have h2 : -2 * E + -(2 * E) = -4 * E := by ring
      rw [h1, h2, Real.exp_zero]
    rw [hprod]
    have h0 : 0 < Real.exp (-4 * E) := Real.exp_pos _
    have h1 : Real.exp (-4 * E) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact ⟨by linarith, by linarith⟩
  · intro p r δ hr hδ hlt
    have h1 : Real.exp (-(r + δ)) < Real.exp (-r) := Real.exp_lt_exp.mpr (by linarith)
    have h2 : Real.exp (-(r + δ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hden : 0 < 1 - Real.exp (-(r + δ)) := by linarith
    refine ⟨div_pos (by linarith) hden, ?_⟩
    rw [div_lt_iff₀ hden]
    linarith
  · refine ⟨by field_simp [Real.pi_ne_zero]; ring, ?_⟩
    intro r g b hg0 hgr hb0 hbr hle
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    have h1 : √(r ^ 2 - g ^ 2) ≤ Real.pi ^ 2 * b / 2 := by
      have := mul_le_mul_of_nonneg_left hle (div_nonneg hpi.le zero_le_two)
      have hcan : (Real.pi ^ 2 / 2) * ((2 / Real.pi ^ 2) * √(r ^ 2 - g ^ 2)) = √(r ^ 2 - g ^ 2) := by
        field_simp [hpi.ne']
      linarith
    have hsq : r ^ 2 - g ^ 2 ≤ (Real.pi ^ 2 * b / 2) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by nlinarith)] at this
    have hsq2 : r ^ 2 - (Real.pi ^ 2 * b / 2) ^ 2 ≤ g ^ 2 := by linarith
    have hrt := Real.sqrt_le_sqrt hsq2
    rwa [Real.sqrt_sq hg0] at hrt

/-! ## §3. Wilson Loop Descent & Dyadic Scale Comparison (`gtg-loop-descent.md`) -/

/-- Direct Wilson loop descent commutator, probability, and scale bounds
(`docs/ym/wightman/gtg-loop-descent.md` §§2–4):
1. Exact four-commutator identity in any ring with units `P₀, Q₀`:
   with `P₁ = a P₀`, `Q₁ = c Q₀`,
   `a c - c a = a c (P₀ Q₀ - Q₀ P₀) Q₀⁻¹ P₀⁻¹ - a (P₀ Q₁ - Q₁ P₀) Q₀⁻¹ P₀⁻¹ - c (P₁ Q₀ - Q₀ P₁) Q₀⁻¹ P₀⁻¹ + (P₁ Q₁ - Q₁ P₁) Q₀⁻¹ P₀⁻¹`;
2. Conditional probability lower bound Eq. (3): `1 ≤ 4 e^{24 t₀²} √q` implies `e^{-48 t₀²} / 16 ≤ q`;
3. Iterated conditioning exponential tail (§3): for `0 < p₀ ≤ 1`,
   `exp(J p₀ / 2) (1 - p₀ (1 - e^{-1}))^J ≤ exp(-(1/2 - e^{-1}) p₀ J)`;
4. Scale monotonicity Eq. (5) (§4): for `1 ≤ ℓ ≤ D`, `1 + log D ≤ ℓ (1 + log(D / ℓ))`,
   and for `C_k = c / (1 + log(D / 2^k))²`, `C_{k+1}^{-1/2} = C_k^{-1/2} - (log 2) / √c`. -/
theorem loop_descent_commutator_and_scale {R : Type*} [Ring R] :
    (∀ (a c : R) (P₀ Q₀ : Rˣ),
      let P₁ := a * (P₀ : R)
      let Q₁ := c * (Q₀ : R)
      a * c - c * a =
        a * c * ((P₀ : R) * (Q₀ : R) - (Q₀ : R) * (P₀ : R)) * ((Q₀⁻¹ : Rˣ) : R) * ((P₀⁻¹ : Rˣ) : R) -
        a * ((P₀ : R) * Q₁ - Q₁ * (P₀ : R)) * ((Q₀⁻¹ : Rˣ) : R) * ((P₀⁻¹ : Rˣ) : R) -
        c * (P₁ * (Q₀ : R) - (Q₀ : R) * P₁) * ((Q₀⁻¹ : Rˣ) : R) * ((P₀⁻¹ : Rˣ) : R) +
        (P₁ * Q₁ - Q₁ * P₁) * ((Q₀⁻¹ : Rˣ) : R) * ((P₀⁻¹ : Rˣ) : R)) ∧
    (∀ {t₀ q : ℝ}, 0 ≤ q → 1 ≤ 4 * Real.exp (24 * t₀ ^ 2) * √q →
      Real.exp (-48 * t₀ ^ 2) / 16 ≤ q) ∧
    (∀ {p₀ : ℝ} (J : ℕ), 0 < p₀ → p₀ ≤ 1 →
      Real.exp ((J : ℝ) * p₀ / 2) * (1 - p₀ * (1 - Real.exp (-1))) ^ J ≤
        Real.exp (-(1 / 2 - Real.exp (-1)) * p₀ * (J : ℝ))) ∧
    ((∀ {ell D : ℝ}, 1 ≤ ell → ell ≤ D → 1 + Real.log D ≤ ell * (1 + Real.log (D / ell))) ∧
     (∀ {c D : ℝ} (k : ℕ), 0 < c → (2 : ℝ) ^ (k + 1) ≤ D →
       let C : ℕ → ℝ := fun j => c / (1 + Real.log (D / (2 : ℝ) ^ j)) ^ 2
       (C (k + 1)) ^ (-(1 / 2 : ℝ)) = (C k) ^ (-(1 / 2 : ℝ)) - Real.log 2 / √c)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c P₀ Q₀ P₁ Q₁
    dsimp [P₁, Q₁]
    have hP : (P₀ : R) * ((P₀⁻¹ : Rˣ) : R) = 1 := P₀.mul_inv
    have hQ : (Q₀ : R) * ((Q₀⁻¹ : Rˣ) : R) = 1 := Q₀.mul_inv
    simp only [mul_sub, sub_mul, mul_assoc]
    -- Simplify `Q₀ * Q₀⁻¹ = 1` and `P₀ * P₀⁻¹ = 1` where adjacent
    have h1 : a * (c * ((P₀ : R) * ((Q₀ : R) * (((Q₀⁻¹ : Rˣ) : R) * ((P₀⁻¹ : Rˣ) : R))))) = a * c := by
      rw [← mul_assoc (Q₀ : R) ((Q₀⁻¹ : Rˣ) : R), hQ, one_mul, hP, mul_one]
    have h2 : a * ((P₀ : R) * (c * ((Q₀ : R) * (((Q₀⁻¹ : Rˣ) : R) * ((P₀⁻¹ : Rˣ) : R))))) =
        a * ((P₀ : R) * (c * ((P₀⁻¹ : Rˣ) : R))) := by
      rw [← mul_assoc (Q₀ : R) ((Q₀⁻¹ : Rˣ) : R), hQ, one_mul]
    have h3 : c * (a * ((P₀ : R) * ((Q₀ : R) * (((Q₀⁻¹ : Rˣ) : R) * ((P₀⁻¹ : Rˣ) : R))))) = c * a := by
      rw [← mul_assoc (Q₀ : R) ((Q₀⁻¹ : Rˣ) : R), hQ, one_mul, hP, mul_one]
    rw [h1, h2, h3]
    abel
  · intro t₀ q hq hle
    have hsq := pow_le_pow_left₀ zero_le_one hle 2
    rw [one_pow, mul_pow, mul_pow, Real.sq_sqrt hq,
      ← Real.exp_natCast_mul] at hsq
    have h48 : ((2 : ℕ) : ℝ) * (24 * t₀ ^ 2) = 48 * t₀ ^ 2 := by push_cast; ring
    rw [h48] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ Real.exp (-48 * t₀ ^ 2) / 16)
    have hcan : (Real.exp (-48 * t₀ ^ 2) / 16) * (4 ^ 2 * Real.exp (48 * t₀ ^ 2) * q) = q := by
      have hexp : Real.exp (-48 * t₀ ^ 2) * Real.exp (48 * t₀ ^ 2) = 1 := by
        rw [← Real.exp_add, show -48 * t₀ ^ 2 + 48 * t₀ ^ 2 = 0 by ring, Real.exp_zero]
      have : (Real.exp (-48 * t₀ ^ 2) / 16) * (4 ^ 2 * Real.exp (48 * t₀ ^ 2) * q) =
          (Real.exp (-48 * t₀ ^ 2) * Real.exp (48 * t₀ ^ 2)) * q := by ring
      rw [this, hexp, one_mul]
    linarith
  · intro p₀ J hp0 hp1
    have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hbase_nn : 0 ≤ 1 - p₀ * (1 - Real.exp (-1)) := by nlinarith [Real.exp_pos (-1)]
    have hbase_le : 1 - p₀ * (1 - Real.exp (-1)) ≤ Real.exp (-(p₀ * (1 - Real.exp (-1)))) := by
      linarith [Real.add_one_le_exp (-(p₀ * (1 - Real.exp (-1))))]
    have hpow : (1 - p₀ * (1 - Real.exp (-1))) ^ J ≤
        (Real.exp (-(p₀ * (1 - Real.exp (-1))))) ^ J :=
      pow_le_pow_left₀ hbase_nn hbase_le J
    rw [← Real.exp_natCast_mul] at hpow
    calc Real.exp ((J : ℝ) * p₀ / 2) * (1 - p₀ * (1 - Real.exp (-1))) ^ J
        ≤ Real.exp ((J : ℝ) * p₀ / 2) * Real.exp ((J : ℝ) * -(p₀ * (1 - Real.exp (-1)))) :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = Real.exp (-(1 / 2 - Real.exp (-1)) * p₀ * (J : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
  · refine ⟨?_, ?_⟩
    · intro ell D hell hD
      let f : ℝ → ℝ := fun u => u * (1 + Real.log D - Real.log u)
      have hf_deriv : ∀ u ∈ Set.Icc 1 D, HasDerivAt f (Real.log D - Real.log u) u := fun u hu => by
        have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
        have h1 : HasDerivAt (fun y : ℝ => 1 + Real.log D - Real.log y) (-u⁻¹) u := by
          simpa using (Real.hasDerivAt_log hu_pos.ne').const_sub (1 + Real.log D)
        refine ((hasDerivAt_id' u).mul h1).congr_deriv ?_
        field_simp [hu_pos.ne']; ring
      have hmono : MonotoneOn f (Set.Icc 1 D) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 1 D)
          (fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt)
          (fun u hu => (hf_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            have hu' := interior_subset hu
            rw [(hf_deriv u hu').deriv]
            have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu'.1
            linarith [Real.log_le_log hu_pos hu'.2])
      have h1 := hmono ⟨le_rfl, hell.trans hD⟩ ⟨hell, hD⟩ hell
      dsimp [f] at h1
      rw [Real.log_one, sub_zero, one_mul] at h1
      have hdiv : Real.log (D / ell) = Real.log D - Real.log ell :=
        Real.log_div (by linarith) (by linarith)
      rw [hdiv]; linarith
    · intro c D k hc hD C
      have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD
      have hlog_ge : ∀ j ≤ k + 1, 0 ≤ Real.log (D / (2 : ℝ) ^ j) := fun j hj => by
        apply Real.log_nonneg
        rw [one_le_div (by positivity)]
        have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k + 1) :=
          pow_le_pow_right₀ (by norm_num) hj
        linarith
      have hinv : ∀ j ≤ k + 1, (C j) ^ (-(1 / 2 : ℝ)) = (1 + Real.log (D / (2 : ℝ) ^ j)) / √c := fun j hj => by
        dsimp [C]
        have h1 : 0 < 1 + Real.log (D / (2 : ℝ) ^ j) := by linarith [hlog_ge j hj]
        rw [Real.rpow_neg (by positivity), Real.div_rpow hc.le (by positivity),
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq h1.le, inv_div]
      rw [hinv (k + 1) le_rfl, hinv k (Nat.le_succ k)]
      have hlog_step : Real.log (D / (2 : ℝ) ^ (k + 1)) = Real.log (D / (2 : ℝ) ^ k) - Real.log 2 := by
        rw [Real.log_div hD_pos.ne' (by positivity), Real.log_div hD_pos.ne' (by positivity),
          pow_succ, Real.log_mul (by positivity) two_ne_zero]
        ring
      rw [hlog_step]; ring

/-! ## §4. Marked Slab Commutator, Convexity Slope & Quotient Error (`gtg-marked-slab.md`) -/

/-- Marked slab commutator constants, convex decay slope, and positive force quotient error
(`docs/ym/wightman/gtg-marked-slab.md` §§4–5):
1. SU(2) commutator constants Eq. (7)–(8): `(1/2) · 3 · 8 · (1/4 - χ²) = 3 - 12 χ² > 0` for `|χ| < 1/2`,
   complementary `χ = 0` gives `d_g c_A / 8`, and `48 - 64 (0 + 0 - 0) = 48`;
2. Convex decay difference (§5): if `f : ℕ → ℝ` is nonnegative with nonincreasing decrements
   `f(k + 1) - f(k + 2) ≤ f(k) - f(k + 1)`, then `f(l - 1) - f(l) ≤ f(l - r) / r` for `1 ≤ r ≤ l`;
3. Near-pin norm difference & quotient additive error Eq. (12):
   `|b d₀ - n| ≤ ε` implies `|n / d₀ - b| ≤ ε / d₀`. -/
theorem marked_slab_commutator_and_quotient :
    ((∀ {χ : ℝ}, |χ| < 1 / 2 →
        (1 / 2 : ℝ) * 3 * 8 * (1 / 4 - χ ^ 2) = 3 - 12 * χ ^ 2 ∧ 0 < 3 - 12 * χ ^ 2) ∧
     (∀ d_g c_A : ℝ, (1 / 2 : ℝ) * d_g * c_A * (1 / 4 - 0 ^ 2) = d_g * c_A / 8)) ∧
    (∀ (f : ℕ → ℝ) {l r : ℕ}, 1 ≤ r → r ≤ l →
      (∀ k, 0 ≤ f k) →
      (∀ k, f (k + 1) - f (k + 2) ≤ f k - f (k + 1)) →
      f (l - 1) - f l ≤ f (l - r) / (r : ℝ)) ∧
    (∀ {b d₀ n ε : ℝ}, 0 < d₀ → |b * d₀ - n| ≤ ε → |n / d₀ - b| ≤ ε / d₀) := by
  refine ⟨⟨?_, fun _ _ => by ring⟩, ?_, ?_⟩
  · intro χ hχ
    have hχ2 : χ ^ 2 < 1 / 4 := by
      have := abs_lt.mp hχ; nlinarith
    exact ⟨by ring, by linarith⟩
  · intro f l r hr hrl hf hconv
    have hmono_diff : ∀ a b : ℕ, a ≤ b → f b - f (b + 1) ≤ f a - f (a + 1) := by
      intro a b hab
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      clear hab
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep := hconv (a + k)
        exact hstep.trans ih
    have hshift : ∀ (m a : ℕ), ∑ j ∈ Finset.range m, (f (a + j) - f (a + j + 1)) = f a - f (a + m) := by
      intro m
      induction m with
      | zero => intro a; simp
      | succ m ih =>
        intro a
        rw [Finset.sum_range_succ, ih a]
        have : a + m + 1 = a + (m + 1) := by omega
        rw [this]; ring
    have htele : ∀ m : ℕ, m ≤ l →
        ∑ j ∈ Finset.range m, (f (l - m + j) - f (l - m + j + 1)) = f (l - m) - f l := fun m hm => by
      rw [hshift m (l - m), Nat.sub_add_cancel hm]
    have hge : (r : ℝ) * (f (l - 1) - f l) ≤ f (l - r) - f l := by
      rw [← htele r hrl]
      calc (r : ℝ) * (f (l - 1) - f l)
          = ∑ _j ∈ Finset.range r, (f (l - 1) - f l) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range r, (f (l - r + j) - f (l - r + j + 1)) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjr : j < r := Finset.mem_range.mp hj
              have h1 := hmono_diff (l - r + j) (l - 1) (by omega)
              have h2 : l - 1 + 1 = l := by omega
              rwa [h2] at h1
    rw [le_div_iff₀ (Nat.cast_pos.mpr hr)]
    linarith [hf l]
  · intro b d₀ n ε hd₀ hε
    have hrew : n / d₀ - b = -(b * d₀ - n) / d₀ := by field_simp [hd₀.ne']; ring
    rw [hrew, abs_div, abs_neg, abs_of_pos hd₀]
    exact div_le_div_of_nonneg_right hε hd₀.le

/-! ## §5. Noisy Pin Cost, 24-Quaternion Design & Independent Rotors (`gtg-noisy-pin.md`) -/

/-- Noisy pin simultaneous cost, SU(2) 24-quaternion 4-design, and rotor control
(`docs/ym/wightman/gtg-noisy-pin.md` §§2, 3, 5):
1. Simultaneous cost bound Eq. (3) & odd trial ratio Eq. (5):
   4 spatial faces (`4 · 4 b`) + 2 temporal faces (`2 b`) + observation (`λ`) = `18 b + λ`,
   and `0 < E_W2 ≤ (18 b + λ) P_M`, `P_M ≤ |pair|` imply `2 P_M / (18 b + λ) ≤ 2 |pair|² / E_W2`;
2. Exact 24-unit-quaternion 4-design moments (`docs/ym/wightman/gtg-noisy-pin.md` §3):
   for the 24 unit quaternions `{(± e_i ± e_j) / √2 : 0 ≤ i < j ≤ 3}`,
   average of `x₀²` is `1/4`, `x₀⁴` is `1/8`, `x₀² x₁²` is `1/24`, `x₀ = x₀³ = x₀ x₁ = 0`,
   and `ω = (64 · 8 · 7 / 48) / 3 = 224 / 9`;
3. Independent SU(2) rotors fraction Eq. (8) (§5):
   - optimal loss `16 / λ + λ / (2 b) ≥ √(32 / b)` with equality at `λ = √(32 b)`;
   - with `a(b) = 1 - 4 / b`, `ρ(b) = a(b)²`, at `λ = b`:
     `32 ρ(b)² a(b)⁴ / ((3 b)(1 - ρ(b)²)) → 2 / 3` as `b → ∞`. -/
theorem noisy_pin_cost_quadrature_and_rotors :
    ((∀ (v : Fin 4 → ℝ), (∑ i : Fin 4, v i) ^ 2 ≤ 4 * ∑ i : Fin 4, (v i) ^ 2) ∧
     (∀ {b lam P_M E_W2 pair : ℝ}, 0 < 18 * b + lam → 0 < E_W2 → 0 ≤ P_M →
       E_W2 ≤ (18 * b + lam) * P_M → P_M ≤ |pair| →
       2 * P_M / (18 * b + lam) ≤ 2 * |pair| ^ 2 / E_W2)) ∧
    (let pairs : Fin 6 → Fin 4 × Fin 4 :=
       ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
     let sgn : Bool → ℝ := fun b => if b then 1 else -1
     let q : Fin 6 × Bool × Bool → Fin 4 → ℝ := fun ⟨p, s₁, s₂⟩ k =>
       ((if k = (pairs p).1 then sgn s₁ else 0) + (if k = (pairs p).2 then sgn s₂ else 0)) / √2
     (∑ x : Fin 6 × Bool × Bool, (q x 0) ^ 2) / 24 = 1 / 4 ∧
     (∑ x : Fin 6 × Bool × Bool, (q x 0) ^ 4) / 24 = 1 / 8 ∧
     (∑ x : Fin 6 × Bool × Bool, (q x 0) ^ 2 * (q x 1) ^ 2) / 24 = 1 / 24 ∧
     (∑ x : Fin 6 × Bool × Bool, q x 0) / 24 = 0 ∧
     (∑ x : Fin 6 × Bool × Bool, (q x 0) ^ 3) / 24 = 0 ∧
     (∑ x : Fin 6 × Bool × Bool, q x 0 * q x 1) / 24 = 0 ∧
     (64 * 8 * (7 / 48 : ℝ)) / 3 = 224 / 9) ∧
    ((∀ {b lam : ℝ}, 0 < b → 0 < lam →
        √(32 / b) ≤ 16 / lam + lam / (2 * b) ∧
        16 / √(32 * b) + √(32 * b) / (2 * b) = √(32 / b)) ∧
     Tendsto (fun b : ℝ =>
        let a := 1 - 4 / b
        let ρ := a ^ 2
        32 * ρ ^ 2 * a ^ 4 / ((2 * b + b) * (1 - ρ ^ 2))) atTop (𝓝 (2 / 3))) := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro v
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4)) (fun _ => (1 : ℝ)) v
    simpa [one_mul] using h
  · intro b lam P_M E_W2 pair hden hEW hPM hle hpair
    rw [div_le_div_iff₀ hden hEW]
    have hsq : P_M ^ 2 ≤ |pair| ^ 2 := pow_le_pow_left₀ hPM hpair 2
    nlinarith
  · intro pairs sgn q
    have hsq2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hpow4 : √(2 : ℝ) ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]; norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_six, Fintype.sum_bool, q, pairs, sgn,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, ↓reduceIte,
        Bool.false_eq_true, Fin.reduceEq, add_zero, zero_div, zero_pow (by norm_num : 2 ≠ 0),
        div_pow, hsq2]
      norm_num
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_six, Fintype.sum_bool, q, pairs, sgn,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, ↓reduceIte,
        Bool.false_eq_true, Fin.reduceEq, add_zero, zero_div, zero_pow (by norm_num : 4 ≠ 0),
        div_pow, hpow4]
      norm_num
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_six, Fintype.sum_bool, q, pairs, sgn,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, ↓reduceIte,
        Bool.false_eq_true, Fin.reduceEq, add_zero, zero_add, zero_div,
        zero_pow (by norm_num : 2 ≠ 0), div_pow, hsq2]
      norm_num
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_six, Fintype.sum_bool, q, pairs, sgn,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, ↓reduceIte,
        Bool.false_eq_true, Fin.reduceEq, add_zero, zero_div]
      ring
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_six, Fintype.sum_bool, q, pairs, sgn,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, ↓reduceIte,
        Bool.false_eq_true, Fin.reduceEq, add_zero, zero_div, zero_pow (by norm_num : 3 ≠ 0)]
      ring
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_six, Fintype.sum_bool, q, pairs, sgn,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, ↓reduceIte,
        Bool.false_eq_true, Fin.reduceEq, add_zero, zero_add, zero_div]
      ring
  · intro b lam hb hlam
    refine ⟨?_, ?_⟩
    · have hsq : 32 / b ≤ (16 / lam + lam / (2 * b)) ^ 2 := by
        have hdiff : (16 / lam + lam / (2 * b)) ^ 2 - 32 / b = (16 / lam - lam / (2 * b)) ^ 2 := by
          field_simp [hb.ne', hlam.ne']; ring
        linarith [sq_nonneg (16 / lam - lam / (2 * b))]
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at hrt
    · have hs : √(32 * b) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsq : √(32 * b) ^ 2 = 32 * b := Real.sq_sqrt (by positivity)
      have hrel : √(32 / b) = √(32 * b) / b := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
        field_simp [hb.ne', (Real.sqrt_pos.mpr hb).ne']
        rw [Real.sq_sqrt hb.le]
      rw [hrel]
      field_simp [hb.ne', hs]
      linarith [hsq]
  · -- Algebraic simplification: `(3 b)(1 - (1 - 4/b)^4) = 3 b * (16/b - 96/b^2 + 256/b^3 - 256/b^4) = 48 - 288/b + ...`
    have hrew : ∀ᶠ b : ℝ in atTop,
        (let a := 1 - 4 / b; let ρ := a ^ 2; 32 * ρ ^ 2 * a ^ 4 / ((2 * b + b) * (1 - ρ ^ 2))) =
          32 * (1 - 4 * b⁻¹) ^ 8 / (48 - 288 * b⁻¹ + 768 * b⁻¹ ^ 2 - 768 * b⁻¹ ^ 3) := by
      filter_upwards [eventually_gt_atTop (8 : ℝ)] with b hb
      dsimp only
      have hb0 : 0 < b := by linarith
      have h14 : 0 < 1 - 4 / b := by rw [sub_pos, div_lt_one hb0]; linarith
      have h14lt : 1 - 4 / b < 1 := by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hb0]
      have h1r : 0 < 1 - ((1 - 4 / b) ^ 2) ^ 2 := by
        have hlt : ((1 - 4 / b) ^ 2) ^ 2 < 1 := by
          have : (1 - 4 / b) ^ 2 < 1 := by nlinarith
          nlinarith [sq_nonneg (1 - 4 / b)]
        linarith
      have hden_eq : (2 * b + b) * (1 - ((1 - 4 / b) ^ 2) ^ 2) =
          48 - 288 * b⁻¹ + 768 * b⁻¹ ^ 2 - 768 * b⁻¹ ^ 3 := by
        field_simp [hb0.ne']; ring
      rw [hden_eq]
      congr 1
      field_simp [hb0.ne']
    rw [tendsto_congr' hrew]
    have hinv : Tendsto (fun b : ℝ => b⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hnum : Tendsto (fun b : ℝ => 32 * (1 - 4 * b⁻¹) ^ 8) atTop (𝓝 32) := by
      have h1 : Tendsto (fun b : ℝ => 1 - 4 * b⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul 4)
      simpa using (h1.pow 8).const_mul 32
    have hden : Tendsto (fun b : ℝ => 48 - 288 * b⁻¹ + 768 * b⁻¹ ^ 2 - 768 * b⁻¹ ^ 3) atTop (𝓝 48) := by
      have h1 := (tendsto_const_nhds (x := (48 : ℝ))).sub (hinv.const_mul 288)
      have h2 := h1.add ((hinv.pow 2).const_mul 768)
      have h3 := h2.sub ((hinv.pow 3).const_mul 768)
      simpa using h3
    have hlim : Tendsto (fun b : ℝ => 32 * (1 - 4 * b⁻¹) ^ 8 /
        (48 - 288 * b⁻¹ + 768 * b⁻¹ ^ 2 - 768 * b⁻¹ ^ 3)) atTop (𝓝 (32 / 48)) :=
      hnum.div hden (by norm_num)
    rw [show (32 : ℝ) / 48 = 2 / 3 by norm_num] at hlim
    exact hlim

/-! ## §6. Projected Time Filters & Cooling Ratio (`gtg-projected-filters.md`) -/

/-- Projected time-filter polynomial estimates and cooling ratio
(`docs/ym/wightman/gtg-projected-filters.md` §§3, 5):
1. Lipschitz subinterval lower bound (§3): if `P` is `(4 k² M_I / δ₀)`-Lipschitz on `[1 - δ₀, 1]`
   and `|P x₀| = M_I` at `x₀ ∈ [1 - δ₀, 1]`, there exists `[a, b] ⊆ [1 - δ₀, 1]` of length
   `δ₀ / (8 k²)` on which `M_I / 2 ≤ |P x|`;
2. Tail transfer (§3): from `c_r M_I² k^{-2(p+1)} ≤ D`, `D_top ≤ C_r M_I² (η / k²)^{p+1}`,
   `C_r η^{p+1} ≤ c_r / 2`, and `(η / k²)(D - D_top) ≤ N`, we obtain `(η / (2 k²)) D ≤ N`;
3. Trigonometric Fejér-type square identity (§3):
   for `m₁ ≥ 1`, `‖∑_{j=0}^{m₁ - 1} exp(i j θ)‖² * sin(θ / 2)² = sin(m₁ θ / 2)²`;
4. Single-mark cooling ratio Eq. (3) (§5):
   `Tendsto (fun l : ℝ => l * ((l ^ (-48 : ℤ) - (l + 2) ^ (-48 : ℤ)) / l ^ (-48 : ℤ))) atTop (𝓝 96)`. -/
theorem projected_filters_polynomial_and_cooling :
    (∀ (P : ℝ → ℝ) {δ₀ M_I x₀ : ℝ} {k : ℕ}, 0 < δ₀ → 0 ≤ M_I → 1 ≤ k →
      x₀ ∈ Set.Icc (1 - δ₀) 1 → |P x₀| = M_I →
      (∀ x ∈ Set.Icc (1 - δ₀) 1, ∀ y ∈ Set.Icc (1 - δ₀) 1,
        |P x - P y| ≤ (4 * (k : ℝ) ^ 2 * M_I / δ₀) * |x - y|) →
      ∃ a b : ℝ, 1 - δ₀ ≤ a ∧ b ≤ 1 ∧ b - a = δ₀ / (8 * (k : ℝ) ^ 2) ∧
        ∀ x ∈ Set.Icc a b, M_I / 2 ≤ |P x|) ∧
    (∀ {c_r C_r η M_I D D_top N : ℝ} {k p : ℕ}, 0 < c_r → 0 < η → 1 ≤ k →
      c_r * M_I ^ 2 * ((k : ℝ) ^ 2) ^ (-(p + 1 : ℤ)) ≤ D →
      D_top ≤ C_r * M_I ^ 2 * (η / (k : ℝ) ^ 2) ^ (p + 1) →
      C_r * η ^ (p + 1) ≤ c_r / 2 →
      (η / (k : ℝ) ^ 2) * (D - D_top) ≤ N →
      (η / (2 * (k : ℝ) ^ 2)) * D ≤ N) ∧
    (∀ (m₁ : ℕ) (θ : ℝ),
      ‖∑ j ∈ Finset.range m₁, Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I)‖ ^ 2 *
        Real.sin (θ / 2) ^ 2 = Real.sin ((m₁ : ℝ) * θ / 2) ^ 2) ∧
    Tendsto (fun l : ℝ => l * ((l ^ (-48 : ℤ) - (l + 2) ^ (-48 : ℤ)) / l ^ (-48 : ℤ)))
      atTop (𝓝 96) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P δ₀ M_I x₀ k hδ₀ hMI hk hx₀ hPx₀ hlip
    set L := δ₀ / (8 * (k : ℝ) ^ 2)
    have hL_pos : 0 < L := by positivity
    have h2L : 2 * L ≤ δ₀ := by
      dsimp [L]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have hhalf : ∀ x ∈ Set.Icc (1 - δ₀) 1, |x - x₀| ≤ L → M_I / 2 ≤ |P x| := fun x hx hdist => by
      have h1 := hlip x hx x₀ hx₀
      have h2 : (4 * (k : ℝ) ^ 2 * M_I / δ₀) * |x - x₀| ≤ M_I / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 4 * (k : ℝ) ^ 2 * M_I / δ₀)
        have hcan : (4 * (k : ℝ) ^ 2 * M_I / δ₀) * L = M_I / 2 := by
          dsimp [L]; field_simp [hδ₀.ne', (Nat.cast_pos.mpr hk).ne']; ring
        linarith
      have htri := abs_sub_abs_le_abs_sub (P x₀) (P x)
      rw [hPx₀, abs_sub_comm] at htri
      linarith
    by_cases hright : x₀ + L ≤ 1
    · refine ⟨x₀, x₀ + L, hx₀.1, hright, by ring, fun x hx => ?_⟩
      exact hhalf x ⟨hx₀.1.trans hx.1, hx.2.trans hright⟩
        (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    · push Not at hright
      have hleft : 1 - δ₀ ≤ x₀ - L := by linarith
      refine ⟨x₀ - L, x₀, hleft, hx₀.2, by ring, fun x hx => ?_⟩
      exact hhalf x ⟨hleft.trans hx.1, hx.2.trans hx₀.2⟩
        (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  · intro c_r C_r η M_I D D_top N k p _hcr hη hk hD hDtop hCη hN
    have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    have hpow_eq : (η / (k : ℝ) ^ 2) ^ (p + 1) = η ^ (p + 1) * ((k : ℝ) ^ 2) ^ (-(p + 1 : ℤ)) := by
      rw [div_pow, zpow_neg, show ((p : ℤ) + 1) = ((p + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, div_eq_mul_inv]
    rw [hpow_eq] at hDtop
    have htop_half : D_top ≤ D / 2 := by
      have h1 : C_r * M_I ^ 2 * (η ^ (p + 1) * ((k : ℝ) ^ 2) ^ (-(p + 1 : ℤ))) =
          (C_r * η ^ (p + 1)) * (M_I ^ 2 * ((k : ℝ) ^ 2) ^ (-(p + 1 : ℤ))) := by ring
      have h2 : (C_r * η ^ (p + 1)) * (M_I ^ 2 * ((k : ℝ) ^ 2) ^ (-(p + 1 : ℤ))) ≤
          (c_r / 2) * (M_I ^ 2 * ((k : ℝ) ^ 2) ^ (-(p + 1 : ℤ))) :=
        mul_le_mul_of_nonneg_right hCη (by positivity)
      linarith
    have h1 : (η / (2 * (k : ℝ) ^ 2)) * D = (η / (k : ℝ) ^ 2) * (D / 2) := by ring
    have h2 : (η / (k : ℝ) ^ 2) * (D / 2) ≤ (η / (k : ℝ) ^ 2) * (D - D_top) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · intro m₁ θ
    -- Multiply `S = ∑_{j=0}^{m₁-1} e^{i j θ}` by `e^{i θ} - 1` to get `e^{i m₁ θ} - 1`
    set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hsum_eq : ∑ j ∈ Finset.range m₁, Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) =
        ∑ j ∈ Finset.range m₁, z ^ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [z]; rw [← Complex.exp_natCast_mul]; congr 1; ring
    rw [hsum_eq]
    have htele : (∑ j ∈ Finset.range m₁, z ^ j) * (z - 1) = z ^ m₁ - 1 := by
      have h := geom_sum_mul z m₁
      exact h
    have hnorm_eq : ∀ φ : ℝ, ‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (φ / 2) ^ 2 := fun φ => by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.sub_im, Complex.add_im,
        Complex.mul_im, Complex.one_im, mul_zero, mul_one, sub_zero, add_zero]
      have hsc : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
      have hdouble : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
        have := Real.cos_two_mul' (φ / 2)
        have hsq := Real.cos_sq_add_sin_sq (φ / 2)
        rw [show 2 * (φ / 2) = φ by ring] at this
        linarith
      nlinarith [hsc, hdouble]
    have h1 := congr_arg (fun w : ℂ => ‖w‖ ^ 2) htele
    rw [norm_mul, mul_pow] at h1
    have hz_pow : z ^ m₁ = Complex.exp ((((m₁ : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      dsimp [z]; rw [← Complex.exp_natCast_mul]; push_cast; congr 1; ring
    rw [hz_pow, hnorm_eq ((m₁ : ℝ) * θ)] at h1
    dsimp [z] at h1
    rw [hnorm_eq θ] at h1
    linarith
  · -- `l * (1 - (1 + 2 / l)^{-48}) → 96` via derivative of `u ↦ ((1 + 2 u)^48)⁻¹` at `u = 0`
    have hderiv : HasDerivAt (fun u : ℝ => ((1 + 2 * u) ^ 48)⁻¹) (-96) 0 := by
      have hlin : HasDerivAt (fun u : ℝ => 1 + 2 * u) 2 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add 1
      have hpow : HasDerivAt (fun u : ℝ => (1 + 2 * u) ^ 48) 96 0 := by
        have h := hlin.pow 48
        refine h.congr_deriv ?_
        norm_num
      have hinv := hpow.inv (by norm_num : (1 + 2 * (0 : ℝ)) ^ 48 ≠ 0)
      refine hinv.congr_deriv ?_
      norm_num
    have hslope : Tendsto (fun u : ℝ => (((1 + 2 * u) ^ 48)⁻¹ - 1) / u) (𝓝[≠] 0) (𝓝 (-96)) := by
      have h := hasDerivAt_iff_tendsto_slope.mp hderiv
      have hrew : slope (fun u : ℝ => ((1 + 2 * u) ^ 48)⁻¹) 0 =
          fun u => (((1 + 2 * u) ^ 48)⁻¹ - 1) / u := by
        ext u; simp [slope_def_field]
      rwa [hrew] at h
    have hinv_nhds : Tendsto (fun l : ℝ => l⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_atTop_zero
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl; exact inv_ne_zero hl.ne')
    have hcomp : Tendsto (fun l : ℝ => -((((1 + 2 * l⁻¹) ^ 48)⁻¹ - 1) / l⁻¹)) atTop (𝓝 96) := by
      have h := (hslope.comp hinv_nhds).neg
      rw [neg_neg] at h
      exact h
    have hrew : ∀ᶠ l : ℝ in atTop,
        -((((1 + 2 * l⁻¹) ^ 48)⁻¹ - 1) / l⁻¹) =
          l * ((l ^ (-48 : ℤ) - (l + 2) ^ (-48 : ℤ)) / l ^ (-48 : ℤ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
      have h48 : (-48 : ℤ) = -((48 : ℕ) : ℤ) := rfl
      have hrat : (l + 2) ^ (-48 : ℤ) / l ^ (-48 : ℤ) = ((1 + 2 * l⁻¹) ^ 48)⁻¹ := by
        have h1 : (l + 2) / l = 1 + 2 * l⁻¹ := by field_simp [hl.ne']
        rw [h48, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← h1, div_pow, inv_div,
          div_eq_mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
      conv_rhs => rw [sub_div, div_self (zpow_ne_zero (-48) hl.ne'), hrat]
      rw [div_inv_eq_mul]; ring
    exact hcomp.congr' hrew

end YMMassGap.GTGForceInterferenceLoop
