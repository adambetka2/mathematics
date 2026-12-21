import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Analytic Shift-Series Identities & Inequalities: Block Flux Running, Fourier Smoothing,
# Energy Variance & Coercivity, Rectangular Determinants, and Gauge Trace Extension

Formalizes the paper-level analytic identities and inequalities across nine Wightman
shift-series notes:
- `docs/ym/wightman/shift-block-flux.md` & `docs/ym/wightman/shift-block-loop.md`:
  spin matrix trace `tr(R²) = 8 q²`, scalar leading resolvent integral
  `2 ∫₀^∞ (z⁻³ - 2 a z⁻⁴) du = r⁻⁴ - 4 a / (3 r⁶)`, angular mean `(1 - 2/3 - 4) q² = -11 q² / 3`,
  universal coefficient `σ = 11 C_A / (24 π²)`, telescoping drift `β η_J = β η₀ - σ J log m + B₀ - B_J + O(J/β)`,
  and magnetic background symbol identity `-½ ∑ (x_v - x_w)² B_{vw} = ∑ x_v x_w B_{vw}`;
- `docs/ym/wightman/shift-block-fourier.md`, `docs/ym/wightman/shift-block-chart.md`,
  & `docs/ym/wightman/shift-block-derivatives.md`:
  periodic divergence smoothing algebra (`∑ φ_l ψ_l = 0`, `d₀ + λ₀ ψ₀ = φ₀ u`),
  agreement fixed-point bound `C_m (1 + √M_a) ≤ M_a`, cumulant power counting `β^{s/2 - 1}`,
  and orders `k = 3, 4, 5` contraction scaling `1/m`;
- `docs/ym/wightman/shift-block-energy.md`:
  exact block-average variance identity `‖A F‖₂² = ‖F‖₂² - D_F`, Young absorption of the
  covariance cross term, coercivity propagation `a_j(u) / (1 + C u) ≥ a_j(z) (1 - (A + C) e)`,
  and extensive error absorption `m⁴ exp(-b' (m - 1) l) ≤ 1/2`;
- `docs/ym/wightman/shift-block-rectangles.md`, `docs/ym/wightman/shift-block-shape.md`,
  & `docs/ym/wightman/shift-gauge.md`:
  rectangular volume and `k`-power cancellation, last-scale pressure identity Eq. (13),
  tree-pinning determinant chain Eq. (4)–(5), monotonicity of log partition per vertex and
  top eigenvalue lower bound, and discrete trace extension `∑ min(M, η/k)⁴ ≤ (11/3) η M³`.
-/

namespace YMMassGap.ShiftBlockFluxEnergyShape

open Filter Topology BigOperators

/-! ## §1. Magnetic Flux Running & Background Symbol Identities (`shift-block-flux.md`, `shift-block-loop.md`) -/

/-- Magnetic flux leading resolvent, universal beta-function coefficient `σ = 11 C_A / (24 π²)`,
telescoping drift recursion, and background symbol identity (`shift-block-flux.md` §§2, 4;
`shift-block-loop.md` §3):
1. Spin matrix `R = 2 i q (E_{12} - E_{21})` on `ℂ⁴` has `tr(R²) = 8 q²`;
2. Scalar leading resolvent improper integral: for `r > 0`, `a : ℝ`,
   `F(u) = -(r² + u)⁻² / 2 + 2 a (r² + u)⁻³ / 3` has derivative `(r² + u)⁻³ - 2 a (r² + u)⁻⁴` on `[0, ∞)`
   and `F(T) - F(0) → 1 / (2 r⁴) - 2 a / (3 r⁶)` as `T → ∞`;
3. Angular mean `(1 - 2/3 - 4) q² = -11 q² / 3` and `(11 C_A / 3) · (2 π² / (2 π)⁴) = 11 C_A / (24 π²)`;
4. Telescoping drift: `|β (η_{j+1} - η_j) - (-σ log m + B_j - B_{j+1})| ≤ C / β` for `0 ≤ j < J`
   implies `|β η_J - (β η₀ - σ J log m + B₀ - B_J)| ≤ C J / β`;
5. Background symbol identity: for symmetric `B` with zero row sums,
   `-(1/2) ∑_{v,w} (x_v - x_w)² B_{vw} = ∑_{v,w} x_v x_w B_{vw}`. -/
theorem block_flux_running_and_symbol_identities {ι : Type*} [Fintype ι] :
    (∀ q : ℝ,
      let R : Fin 4 → Fin 4 → ℂ := fun i j =>
        if i = 0 ∧ j = 1 then -(2 * (q : ℂ) * Complex.I)
        else if i = 1 ∧ j = 0 then (2 * (q : ℂ) * Complex.I)
        else 0
      ∑ i : Fin 4, ∑ k : Fin 4, R i k * R k i = 8 * (q : ℂ) ^ 2) ∧
    (∀ {r a : ℝ}, 0 < r →
      let F : ℝ → ℝ := fun u => -(r ^ 2 + u) ^ (-2 : ℤ) / 2 + 2 * a * (r ^ 2 + u) ^ (-3 : ℤ) / 3
      (∀ u : ℝ, 0 ≤ u → HasDerivAt F ((r ^ 2 + u) ^ (-3 : ℤ) - 2 * a * (r ^ 2 + u) ^ (-4 : ℤ)) u) ∧
      Tendsto (fun T => F T - F 0) atTop (nhds (1 / (2 * r ^ 4) - 2 * a / (3 * r ^ 6)))) ∧
    ((∀ q : ℝ, (1 - 2 / 3 - 4 : ℝ) * q ^ 2 = -(11 / 3 : ℝ) * q ^ 2) ∧
     (∀ C_A : ℝ, (11 * C_A / 3) * (2 * Real.pi ^ 2 / (2 * Real.pi) ^ 4) = 11 * C_A / (24 * Real.pi ^ 2))) ∧
    (∀ (η B : ℕ → ℝ) (J : ℕ) {β σ m C : ℝ}, 0 < β → 0 ≤ C →
      (∀ j < J, |β * (η (j + 1) - η j) - (-σ * Real.log m + B j - B (j + 1))| ≤ C / β) →
      |β * η J - (β * η 0 - σ * (J : ℝ) * Real.log m + B 0 - B J)| ≤ C * (J : ℝ) / β) ∧
    (∀ (B : ι → ι → ℝ) (x : ι → ℝ),
      (∀ v w, B v w = B w v) → (∀ v, ∑ w : ι, B v w = 0) →
      -(1 / 2 : ℝ) * ∑ v : ι, ∑ w : ι, (x v - x w) ^ 2 * B v w =
        ∑ v : ι, ∑ w : ι, x v * x w * B v w) := by
  refine ⟨?_, ?_, ⟨fun q => by ring, ?_⟩, ?_, ?_⟩
  · intro q R
    simp only [Fin.sum_univ_four, R]
    norm_num
    ring_nf
    rw [Complex.I_sq]
    ring
  · intro r a hr F
    have hpos : ∀ u : ℝ, 0 ≤ u → 0 < r ^ 2 + u := fun u hu => by positivity
    refine ⟨?_, ?_⟩
    · intro u hu
      have hne : r ^ 2 + u ≠ 0 := (hpos u hu).ne'
      have hlin : HasDerivAt (fun t : ℝ => r ^ 2 + t) 1 u :=
        (hasDerivAt_id' u).const_add (r ^ 2)
      have hz2 : HasDerivAt (fun t : ℝ => (r ^ 2 + t) ^ (-2 : ℤ))
          ((-2 : ℤ) * (r ^ 2 + u) ^ (-2 - 1 : ℤ) * 1) u :=
        (hasDerivAt_zpow (-2 : ℤ) (r ^ 2 + u) (Or.inl hne)).comp u hlin
      have hz3 : HasDerivAt (fun t : ℝ => (r ^ 2 + t) ^ (-3 : ℤ))
          ((-3 : ℤ) * (r ^ 2 + u) ^ (-3 - 1 : ℤ) * 1) u :=
        (hasDerivAt_zpow (-3 : ℤ) (r ^ 2 + u) (Or.inl hne)).comp u hlin
      have hF : HasDerivAt F
          (-((-2 : ℤ) * (r ^ 2 + u) ^ (-2 - 1 : ℤ) * 1) / 2 +
            2 * a * ((-3 : ℤ) * (r ^ 2 + u) ^ (-3 - 1 : ℤ) * 1) / 3) u :=
        (hz2.neg.div_const 2).add ((hz3.const_mul (2 * a)).div_const 3)
      refine hF.congr_deriv ?_
      norm_num
      ring
    · have hF0 : -F 0 = 1 / (2 * r ^ 4) - 2 * a / (3 * r ^ 6) := by
        dsimp [F]
        rw [add_zero, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl,
          zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        field_simp [hr.ne']
        ring
      have hinv : Tendsto (fun T : ℝ => (r ^ 2 + T)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (r ^ 2) tendsto_id)
      have hF_lim : Tendsto F atTop (nhds 0) := by
        have hF_eq : F = fun T : ℝ => -(((r ^ 2 + T)⁻¹) ^ 2) / 2 + 2 * a * (((r ^ 2 + T)⁻¹) ^ 3) / 3 := by
          ext T
          dsimp [F]
          rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl,
            zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_pow, inv_pow]
        rw [hF_eq]
        have h1 : Tendsto (fun T : ℝ => -(((r ^ 2 + T)⁻¹) ^ 2) / 2) atTop (nhds 0) := by
          simpa using ((hinv.pow 2).neg).div_const 2
        have h2 : Tendsto (fun T : ℝ => 2 * a * (((r ^ 2 + T)⁻¹) ^ 3) / 3) atTop (nhds 0) := by
          simpa using ((hinv.pow 3).const_mul (2 * a)).div_const 3
        simpa using h1.add h2
      have hsub := hF_lim.sub tendsto_const_nhds (b := F 0)
      simpa [hF0] using hsub
  · intro C_A
    field_simp [Real.pi_ne_zero]; ring
  · intro η B J β σ m C hβ hC hstep
    have hid : ∀ K : ℕ,
        β * η K - (β * η 0 - σ * (K : ℝ) * Real.log m + B 0 - B K) =
          ∑ j ∈ Finset.range K, (β * (η (j + 1) - η j) - (-σ * Real.log m + B j - B (j + 1))) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ← ih, Nat.cast_succ]
        ring
    rw [hid J]
    calc |∑ j ∈ Finset.range J, (β * (η (j + 1) - η j) - (-σ * Real.log m + B j - B (j + 1)))|
        ≤ ∑ j ∈ Finset.range J, |β * (η (j + 1) - η j) - (-σ * Real.log m + B j - B (j + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range J, (C / β) :=
          Finset.sum_le_sum fun j hj => hstep j (Finset.mem_range.mp hj)
      _ = C * (J : ℝ) / β := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  · intro B x hsym hrow
    have h1 : ∑ v : ι, ∑ w : ι, (x v) ^ 2 * B v w = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [← Finset.mul_sum, hrow v, mul_zero]
    have h2 : ∑ v : ι, ∑ w : ι, (x w) ^ 2 * B v w = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun w _ => ?_
      have hcol : ∑ v : ι, B v w = 0 := by
        simpa only [hsym] using hrow w
      rw [← Finset.mul_sum, hcol, mul_zero]
    have hexp : ∑ v : ι, ∑ w : ι, (x v - x w) ^ 2 * B v w =
        (∑ v : ι, ∑ w : ι, (x v) ^ 2 * B v w) -
          2 * (∑ v : ι, ∑ w : ι, x v * x w * B v w) +
          (∑ v : ι, ∑ w : ι, (x w) ^ 2 * B v w) := by
      simp_rw [sub_sq, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [hexp, h1, h2]
    ring

/-! ## §2. Fourier Smoothing, Agreement Fixed Point & Derivative Scaling
(`shift-block-fourier.md`, `shift-block-chart.md`, `shift-block-derivatives.md`) -/

/-- Periodic divergence smoothing algebra (`shift-block-fourier.md` §4), agreement fixed point
(`shift-block-chart.md` §5), and cumulant/contraction scaling (`shift-block-derivatives.md` §§3–5):
1. With `R = ∑ φ_l² / λ_l`, `u = φ₀ d₀ / (φ₀² + λ₀ R)`, `ψ₀ = -R u / φ₀`, `ψ_l = φ_l u / λ_l`:
   `φ₀ ψ₀ + ∑ φ_l ψ_l = 0`, `d₀ + λ₀ ψ₀ = φ₀ u`, and `λ_l ψ_l = φ_l u`;
2. For `C_m ≥ 0` and `M_a ≥ (C_m + 1)²`, `C_m (1 + √M_a) ≤ M_a`;
3. Cumulant `β`-power counting: `β^{q - 1} · (β⁻¹)^{q - s} · (β^{-1/2})^s = β^{s/2 - 1}` for `s ≤ q`;
4. Direct contraction scaling for orders `k = 3, 4, 5`: `m³ · m⁻² · m⁻² = m³ · m⁻² · m⁻¹ · m⁻¹ = m³ · (m⁻¹)⁴ = m⁻¹`. -/
theorem block_fourier_schur_and_derivatives {ι : Type*} [Fintype ι] :
    (∀ (φ lam : ι → ℝ) {φ₀ lam₀ d₀ : ℝ},
      φ₀ ≠ 0 → (∀ l, lam l ≠ 0) →
      let R := ∑ l : ι, (φ l) ^ 2 / lam l
      φ₀ ^ 2 + lam₀ * R ≠ 0 →
      let u := φ₀ * d₀ / (φ₀ ^ 2 + lam₀ * R)
      let ψ₀ := -R * u / φ₀
      let ψ : ι → ℝ := fun l => φ l * u / lam l
      φ₀ * ψ₀ + ∑ l : ι, φ l * ψ l = 0 ∧
      d₀ + lam₀ * ψ₀ = φ₀ * u ∧
      (∀ l, lam l * ψ l = φ l * u)) ∧
    (∀ {C_m M_a : ℝ}, 0 ≤ C_m → (C_m + 1) ^ 2 ≤ M_a → C_m * (1 + √M_a) ≤ M_a) ∧
    (∀ {β : ℝ} {q s : ℕ}, 0 < β → s ≤ q →
      β ^ ((q : ℝ) - 1) * (β ^ (-1 : ℝ)) ^ (q - s) * (β ^ (-(1 / 2 : ℝ))) ^ s =
        β ^ ((s : ℝ) / 2 - 1)) ∧
    (∀ {m : ℝ}, 0 < m →
      m ^ 3 * m ^ (-2 : ℤ) * m ^ (-2 : ℤ) = m⁻¹ ∧
      m ^ 3 * m ^ (-2 : ℤ) * m ^ (-1 : ℤ) * m ^ (-1 : ℤ) = m⁻¹ ∧
      m ^ 3 * (m ^ (-1 : ℤ)) ^ 4 = m⁻¹) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro φ lam φ₀ lam₀ d₀ hφ₀ hlam R hden u ψ₀ ψ
    refine ⟨?_, ?_, ?_⟩
    · have hsum : ∑ l : ι, φ l * ψ l = R * u := by
        dsimp [ψ, R]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        field_simp [hlam l]
      rw [hsum]
      dsimp [ψ₀]
      field_simp [hφ₀]
      ring
    · dsimp [ψ₀, u]
      field_simp [hφ₀, hden]
      ring
    · intro l
      dsimp [ψ]
      field_simp [hlam l]
  · intro C_m M_a hCm hMa
    have hsqrt_ge : C_m + 1 ≤ √M_a := by
      have h1 := Real.sqrt_le_sqrt hMa
      rwa [Real.sqrt_sq (by linarith)] at h1
    have hsq : (√M_a) ^ 2 = M_a := Real.sq_sqrt (by nlinarith)
    nlinarith
  · intro β q s hβ hsq
    rw [← Real.rpow_natCast (β ^ (-1 : ℝ)) (q - s), ← Real.rpow_mul hβ.le,
      ← Real.rpow_natCast (β ^ (-(1 / 2 : ℝ))) s, ← Real.rpow_mul hβ.le,
      ← Real.rpow_add hβ, ← Real.rpow_add hβ]
    congr 1
    rw [Nat.cast_sub hsq]
    ring
  · intro m hm
    have hm' : m ≠ 0 := hm.ne'
    have h2 : (-2 : ℤ) = -((2 : ℕ) : ℤ) := rfl
    have h1 : (-1 : ℤ) = -((1 : ℕ) : ℤ) := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [h2, zpow_neg, zpow_natCast]; field_simp [hm']
    · rw [h2, h1, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_one]; field_simp [hm']
    · rw [h1, zpow_neg, zpow_natCast, pow_one]; field_simp [hm']

/-! ## §3. Block Energy Variance & Coercivity Propagation (`shift-block-energy.md`) -/

/-- Exact block-average variance identity, Young variance absorption, coercivity coefficient
propagation, and extensive error absorption (`docs/ym/wightman/shift-block-energy.md` §§2–3):
1. For any nonempty finite index set and `μ = (∑ F_i) / |ι|`: `|ι| μ² = ∑ F_i² - ∑ (F_i - μ)²`;
2. Young absorption: `FV2 ≤ F_n² - D + 2 √(C₁ D + C₂ ζ² F_n²) w + C₃ w²` implies
   `FV2 ≤ (1 + √C₂ ζ) F_n² + (C₁ + √C₂ ζ + C₃) w²`;
3. Coercivity propagation: for `A ≥ C / 3`, `0 ≤ u ≤ z / 4 + e`:
   `a_* exp(-A u - s) / (1 + C u) ≥ a_* exp(-A z - s) (1 - (A + C) e)`;
4. Extensive error absorption: for `m ≥ 2`, `b' > 0`, `l ≥ (4 log m + log 2) / (b' (m - 1))`,
   `m⁴ exp(-b' (m - 1) l) ≤ 1 / 2`. -/
theorem block_energy_variance_and_coercivity {ι : Type*} [Fintype ι] [Nonempty ι] :
    (∀ (F : ι → ℝ),
      let n : ℝ := (Fintype.card ι : ℝ)
      let μ := (∑ i : ι, F i) / n
      n * μ ^ 2 = (∑ i : ι, (F i) ^ 2) - ∑ i : ι, (F i - μ) ^ 2) ∧
    (∀ {FV2 F_n D C₁ C₂ C₃ ζ w : ℝ},
      0 ≤ F_n → 0 ≤ D → 0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ ζ → 0 ≤ w →
      FV2 ≤ F_n ^ 2 - D + 2 * √(C₁ * D + C₂ * ζ ^ 2 * F_n ^ 2) * w + C₃ * w ^ 2 →
      FV2 ≤ (1 + √C₂ * ζ) * F_n ^ 2 + (C₁ + √C₂ * ζ + C₃) * w ^ 2) ∧
    (∀ {a_s A C s z u e : ℝ},
      0 < a_s → 0 ≤ C → C / 3 ≤ A → 0 ≤ z → 0 ≤ u → 0 ≤ e → u ≤ z / 4 + e →
      a_s * Real.exp (-A * z - s) * (1 - (A + C) * e) ≤
        a_s * Real.exp (-A * u - s) / (1 + C * u)) ∧
    (∀ {m b' l : ℝ}, 2 ≤ m → 0 < b' →
      (4 * Real.log m + Real.log 2) / (b' * (m - 1)) ≤ l →
      m ^ 4 * Real.exp (-b' * (m - 1) * l) ≤ 1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F n μ
    have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum : ∑ i : ι, F i = n * μ := by
      dsimp [μ]; field_simp [hn]
    have hexp : ∑ i : ι, (F i - μ) ^ 2 =
        (∑ i : ι, (F i) ^ 2) - 2 * μ * (∑ i : ι, F i) + n * μ ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hmid : ∑ i : ι, 2 * F i * μ = 2 * μ * ∑ i : ι, F i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hmid]
    rw [hexp, hsum]
    ring
  · intro FV2 F_n D C₁ C₂ C₃ ζ w hFn hD hC1 hC2 hζ hw hFV
    have hsqrt_sub : √(C₁ * D + C₂ * ζ ^ 2 * F_n ^ 2) ≤ √(C₁ * D) + √C₂ * ζ * F_n := by
      have hrhs : 0 ≤ √(C₁ * D) + √C₂ * ζ * F_n := by positivity
      rw [Real.sqrt_le_left hrhs]
      have h1 : (√(C₁ * D)) ^ 2 = C₁ * D := Real.sq_sqrt (by positivity)
      have h2 : (√C₂ * ζ * F_n) ^ 2 = C₂ * ζ ^ 2 * F_n ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hC2]
      have hcross : 0 ≤ 2 * √(C₁ * D) * (√C₂ * ζ * F_n) := by positivity
      have hexp : (√(C₁ * D) + √C₂ * ζ * F_n) ^ 2 =
          (√(C₁ * D)) ^ 2 + 2 * √(C₁ * D) * (√C₂ * ζ * F_n) + (√C₂ * ζ * F_n) ^ 2 := by ring
      linarith
    have hy1 : 2 * √(C₁ * D) * w ≤ D + C₁ * w ^ 2 := by
      have hsq : 0 ≤ (√D - √C₁ * w) ^ 2 := sq_nonneg _
      have h1 : (√D) ^ 2 = D := Real.sq_sqrt hD
      have h2 : (√C₁) ^ 2 = C₁ := Real.sq_sqrt hC1
      have h3 : √(C₁ * D) = √C₁ * √D := Real.sqrt_mul hC1 D
      nlinarith
    have hy2 : 2 * (√C₂ * ζ * F_n) * w ≤ √C₂ * ζ * F_n ^ 2 + √C₂ * ζ * w ^ 2 := by
      have hsq : 0 ≤ √C₂ * ζ * (F_n - w) ^ 2 := by positivity
      nlinarith
    nlinarith
  · intro a_s A C s z u e ha hC hA hz hu he huz
    have hden : 0 < 1 + C * u := by positivity
    rw [le_div_iff₀ hden]
    -- Show `exp(A * (z - u)) ≥ (1 + C * u) * (1 - (A + C) * e)`
    have h1 : 1 - (A + C) * e ≤ Real.exp (-(A + C) * e) := by
      have := Real.add_one_le_exp (-(A + C) * e)
      linarith
    have h2 : 1 + C * u ≤ Real.exp (C * (z / 4 + e)) := by
      have := Real.add_one_le_exp (C * u)
      have hmono : Real.exp (C * u) ≤ Real.exp (C * (z / 4 + e)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith
    have h3 : (1 - (A + C) * e) * (1 + C * u) ≤ Real.exp (C * z / 4 - A * e) := by
      rcases le_or_gt (1 - (A + C) * e) 0 with hneg | hpos
      · exact (mul_nonpos_of_nonpos_of_nonneg hneg hden.le).trans (Real.exp_pos _).le
      · calc (1 - (A + C) * e) * (1 + C * u)
            ≤ Real.exp (-(A + C) * e) * Real.exp (C * (z / 4 + e)) :=
              mul_le_mul h1 h2 hden.le (Real.exp_pos _).le
          _ = Real.exp (C * z / 4 - A * e) := by rw [← Real.exp_add]; congr 1; ring
    have h4 : C * z / 4 - A * e ≤ A * (z - u) := by nlinarith
    have h5 : (1 - (A + C) * e) * (1 + C * u) ≤ Real.exp (A * (z - u)) :=
      h3.trans (Real.exp_le_exp.mpr h4)
    have h6 : Real.exp (-A * z - s) * Real.exp (A * (z - u)) = Real.exp (-A * u - s) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ a_s * Real.exp (-A * z - s))
    calc a_s * Real.exp (-A * z - s) * (1 - (A + C) * e) * (1 + C * u)
        = a_s * Real.exp (-A * z - s) * ((1 - (A + C) * e) * (1 + C * u)) := by ring
      _ ≤ a_s * Real.exp (-A * z - s) * Real.exp (A * (z - u)) := hmul
      _ = a_s * Real.exp (-A * u - s) := by rw [mul_assoc, h6]
  · intro m b' l hm hb' hl
    have hm0 : 0 < m := by linarith
    have hm1 : 0 < m - 1 := by linarith
    have hbl : 4 * Real.log m + Real.log 2 ≤ b' * (m - 1) * l := by
      rwa [div_le_iff₀ (mul_pos hb' hm1), mul_comm l] at hl
    have hexp : m ^ 4 * 2 ≤ Real.exp (b' * (m - 1) * l) := by
      calc m ^ 4 * 2
          = Real.exp (4 * Real.log m + Real.log 2) := by
            rw [Real.exp_add, show 4 * Real.log m = ((4 : ℕ) : ℝ) * Real.log m by norm_num,
              Real.exp_natCast_mul, Real.exp_log hm0, Real.exp_log two_pos]
        _ ≤ Real.exp (b' * (m - 1) * l) := Real.exp_le_exp.mpr hbl
    rw [show -b' * (m - 1) * l = -(b' * (m - 1) * l) by ring, Real.exp_neg]
    have hpos : 0 < Real.exp (b' * (m - 1) * l) := Real.exp_pos _
    have hdiv := (div_le_iff₀ hpos).mpr (by linarith : m ^ 4 * 2 ≤ 1 * Real.exp (b' * (m - 1) * l))
    rw [div_eq_mul_inv] at hdiv
    linarith

/-! ## §4. Rectangular Determinants, Last-Scale Pressure & Gauge Trace Extension
(`shift-block-rectangles.md`, `shift-block-shape.md`, `shift-gauge.md`) -/

/-- Rectangular `k`-power cancellation, last-scale pressure identity Eq. (13), tree-pinning
determinant chain Eq. (4)–(5), log-partition monotonicity & top eigenvalue lower bound, and
discrete boundary gauge trace extension (`shift-block-rectangles.md` §§2–5,
`shift-block-shape.md` §5, `shift-gauge.md` §3):
1. `((√(k r⁴) / r)^{4 d} / (k r⁴)^{d/2}) · (k b)^{-d} · (r² √k)^{-d} = b^{-d}`;
2. `81 log(A^{r⁴} C₀ b^{d/2} (log b)^ι D_r^{-d}) - log(A^{(3 r)⁴} C₀ b^{d/2} (log b)^ι D_{3r}^{-d})
    = 40 d log b + 80 ι log(log b) + 80 log C₀ - d (81 log D_r - log D_{3r})`;
3. Tree-pinning determinant chain: Eq. (4) implies Eq. (5) `det(K_tr + ξ I) ≥ c ξ^{4 d} D₀^{2 d} E`;
4. For `x_i ≥ 0`, `∑ x_i > 0`, `1 ≤ m ≤ n`: `(∑ x_i^n)^{1/n} ≤ (∑ x_i^m)^{1/m}`, and
   `∑ x_i^{k+1} ≤ x_max ∑ x_i^k`;
5. Discrete boundary gauge trace sum: `∑_{k=1}^N min(M, η / k)⁴ ≤ (11 / 3) η M³`. -/
theorem block_rectangles_shape_and_gauge_trace {ι : Type*} [Fintype ι] :
    (∀ {k r b : ℝ} (d : ℕ), 0 < k → 0 < r → 0 < b →
      ((√(k * r ^ 4) / r) ^ (4 * d) / (k * r ^ 4) ^ ((d : ℝ) / 2)) *
          (k * b) ^ (-(d : ℝ)) * (r ^ 2 * √k) ^ (-(d : ℝ)) =
        b ^ (-(d : ℝ))) ∧
    (∀ {A C₀ b d ι_e D_r D_3r r : ℝ},
      0 < A → 0 < C₀ → 1 < b → 0 < D_r → 0 < D_3r →
      let Z : ℝ → ℝ → ℝ := fun s Ds =>
        A ^ (s ^ 4) * C₀ * b ^ (d / 2) * (Real.log b) ^ ι_e * Ds ^ (-d)
      81 * Real.log (Z r D_r) - Real.log (Z (3 * r) D_3r) =
        40 * d * Real.log b + 80 * ι_e * Real.log (Real.log b) + 80 * Real.log C₀ -
          d * (81 * Real.log D_r - Real.log D_3r)) ∧
    (∀ {ξ c E D₀ det_Ktr det_KU det_Dpin det_ΔU : ℝ} {d v : ℕ},
      0 < ξ → 0 < c → 0 < E → 0 < D₀ → 0 < det_Dpin → 0 < det_ΔU → 1 ≤ v →
      det_KU / (ξ ^ (d * (v - 1)) * det_Dpin) ≤ det_Ktr →
      ξ ^ d * det_Dpin ≤ det_ΔU →
      c * ξ ^ (d * v) * det_ΔU ^ 3 * E ≤ det_KU →
      (ξ * D₀) ^ d ≤ det_ΔU →
      c * ξ ^ (4 * d) * D₀ ^ (2 * d) * E ≤ det_Ktr) ∧
    ((∀ (x : ι → ℝ) {m n : ℕ}, (∀ i, 0 ≤ x i) → (0 < ∑ i : ι, (x i) ^ m) →
        1 ≤ m → m ≤ n →
        (∑ i : ι, (x i) ^ n) ^ (1 / (n : ℝ)) ≤ (∑ i : ι, (x i) ^ m) ^ (1 / (m : ℝ))) ∧
     (∀ (x : ι → ℝ) (x_max : ℝ) (k : ℕ),
        (∀ i, 0 ≤ x i) → (∀ i, x i ≤ x_max) →
        ∑ i : ι, (x i) ^ (k + 1) ≤ x_max * ∑ i : ι, (x i) ^ k)) ∧
    (∀ {M η : ℝ} (N : ℕ), 0 ≤ M → 0 < η →
      ∑ k ∈ Finset.Icc 1 N, (min M (η / (k : ℝ))) ^ 4 ≤ (11 / 3 : ℝ) * η * M ^ 3) := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro k r b d hk hr hb
    have hsqrt : √(k * r ^ 4) = √k * r ^ 2 := by
      rw [Real.sqrt_mul hk.le, show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg r)]
    have h1 : (√(k * r ^ 4) / r) ^ (4 * d) = k ^ (2 * d) * r ^ (4 * d) := by
      rw [hsqrt, show √k * r ^ 2 / r = √k * r by field_simp [hr.ne'], mul_pow,
        show 4 * d = 2 * (2 * d) by ring, pow_mul (√k) 2 (2 * d), Real.sq_sqrt hk.le]
    have h2 : (k * r ^ 4) ^ ((d : ℝ) / 2) = k ^ ((d : ℝ) / 2) * r ^ (2 * d) := by
      rw [Real.mul_rpow hk.le (by positivity), ← Real.rpow_natCast r 4, ← Real.rpow_mul hr.le,
        show ((4 : ℕ) : ℝ) * ((d : ℝ) / 2) = ((2 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have h3 : (k * b) ^ (-(d : ℝ)) = k ^ (-(d : ℝ)) * b ^ (-(d : ℝ)) :=
      Real.mul_rpow hk.le hb.le
    have h4 : (r ^ 2 * √k) ^ (-(d : ℝ)) = r ^ (-(2 * (d : ℝ))) * k ^ (-(d : ℝ) / 2) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      have h4a : (r ^ 2) ^ (-(d : ℝ)) = r ^ (-(2 * (d : ℝ))) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; congr 1; push_cast; ring
      have h4b : (√k) ^ (-(d : ℝ)) = k ^ (-(d : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hk.le]; congr 1; ring
      rw [h4a, h4b]
    rw [h1, h2, h3, h4]
    have hk_comb : (k ^ (2 * d) / k ^ ((d : ℝ) / 2)) * k ^ (-(d : ℝ)) * k ^ (-(d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_natCast k (2 * d), ← Real.rpow_sub hk, ← Real.rpow_add hk, ← Real.rpow_add hk]
      have hexp : ((2 * d : ℕ) : ℝ) - (d : ℝ) / 2 + -(d : ℝ) + -(d : ℝ) / 2 = 0 := by
        push_cast; ring
      rw [hexp, Real.rpow_zero]
    have hr_comb : (r ^ (4 * d) / r ^ (2 * d)) * r ^ (-(2 * (d : ℝ))) = 1 := by
      rw [← Real.rpow_natCast r (4 * d), ← Real.rpow_natCast r (2 * d), ← Real.rpow_sub hr,
        ← Real.rpow_add hr]
      have hexp : ((4 * d : ℕ) : ℝ) - ((2 * d : ℕ) : ℝ) + -(2 * (d : ℝ)) = 0 := by
        push_cast; ring
      rw [hexp, Real.rpow_zero]
    calc (k ^ (2 * d) * r ^ (4 * d) / (k ^ ((d : ℝ) / 2) * r ^ (2 * d))) *
            (k ^ (-(d : ℝ)) * b ^ (-(d : ℝ))) * (r ^ (-(2 * (d : ℝ))) * k ^ (-(d : ℝ) / 2))
        = ((k ^ (2 * d) / k ^ ((d : ℝ) / 2)) * k ^ (-(d : ℝ)) * k ^ (-(d : ℝ) / 2)) *
            ((r ^ (4 * d) / r ^ (2 * d)) * r ^ (-(2 * (d : ℝ)))) * b ^ (-(d : ℝ)) := by ring
      _ = b ^ (-(d : ℝ)) := by rw [hk_comb, hr_comb, one_mul, one_mul]
  · intro A C₀ b d ι_e D_r D_3r r hA hC hβ hDr hD3r Z
    have hb_pos : 0 < b := by linarith
    have hlogb : 0 < Real.log b := Real.log_pos hβ
    have hlogZ : ∀ {s Ds : ℝ}, 0 < Ds →
        Real.log (Z s Ds) = s ^ 4 * Real.log A + Real.log C₀ + (d / 2) * Real.log b +
          ι_e * Real.log (Real.log b) - d * Real.log Ds := fun {s Ds} hDs => by
      dsimp [Z]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) hC.ne',
        Real.log_rpow hA, Real.log_rpow hb_pos, Real.log_rpow hlogb, Real.log_rpow hDs]
      ring
    rw [hlogZ hDr, hlogZ hD3r]; ring
  · intro ξ c E D₀ det_Ktr det_KU det_Dpin det_ΔU d v hξ hc hE hD0 hDp hΔ hv h1 h2 h3 h4
    have hden_pos : 0 < ξ ^ (d * (v - 1)) * det_Dpin := by positivity
    have hv_id : d * (v - 1) + d = d * v := by
      have : (v - 1) + 1 = v := Nat.sub_add_cancel hv
      calc d * (v - 1) + d = d * ((v - 1) + 1) := by ring
        _ = d * v := by rw [this]
    have hstep1 : c * ξ ^ (2 * d) * det_ΔU ^ 2 * E ≤ det_KU / (ξ ^ (d * (v - 1)) * det_Dpin) := by
      rw [le_div_iff₀ hden_pos]
      have hpow : ξ ^ (2 * d) * ξ ^ (d * (v - 1)) = ξ ^ (d * v) * ξ ^ d := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc c * ξ ^ (2 * d) * det_ΔU ^ 2 * E * (ξ ^ (d * (v - 1)) * det_Dpin)
          = c * (ξ ^ (2 * d) * ξ ^ (d * (v - 1))) * det_ΔU ^ 2 * E * det_Dpin := by ring
        _ = c * (ξ ^ (d * v) * ξ ^ d) * det_ΔU ^ 2 * E * det_Dpin := by rw [hpow]
        _ = c * ξ ^ (d * v) * det_ΔU ^ 2 * (ξ ^ d * det_Dpin) * E := by ring
        _ ≤ c * ξ ^ (d * v) * det_ΔU ^ 2 * det_ΔU * E := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2 (by positivity)) hE.le
        _ = c * ξ ^ (d * v) * det_ΔU ^ 3 * E := by ring
        _ ≤ det_KU := h3
    have hstep2 : c * ξ ^ (4 * d) * D₀ ^ (2 * d) * E ≤ c * ξ ^ (2 * d) * det_ΔU ^ 2 * E := by
      have hsq : (ξ * D₀) ^ (2 * d) ≤ det_ΔU ^ 2 := by
        rw [show 2 * d = d * 2 by ring, pow_mul]
        exact pow_le_pow_left₀ (by positivity) h4 2
      have hpow2 : ξ ^ (4 * d) * D₀ ^ (2 * d) = ξ ^ (2 * d) * (ξ * D₀) ^ (2 * d) := by
        rw [mul_pow, ← mul_assoc, ← pow_add]; congr 2; ring
      rw [mul_assoc c, hpow2, ← mul_assoc c]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by positivity)) hE.le
    exact (hstep2.trans hstep1).trans h1
  · intro x m n hx hSm hm hmn
    set S_m := ∑ i : ι, (x i) ^ m
    set S_n := ∑ i : ι, (x i) ^ n
    have hSm_pos : 0 < S_m := hSm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    set M := S_m ^ (1 / (m : ℝ))
    have hM_pos : 0 < M := Real.rpow_pos_of_pos hSm_pos _
    have hMm : M ^ m = S_m := by
      dsimp [M]
      rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hSm_pos.le, one_div_mul_cancel hm_pos.ne',
        Real.rpow_one]
    have ha_le1 : ∀ i : ι, x i / M ≤ 1 := fun i => by
      rw [div_le_one hM_pos]
      have hxi_m : (x i) ^ m ≤ M ^ m := by
        rw [hMm]
        exact Finset.single_le_sum (fun j _ => pow_nonneg (hx j) m) (Finset.mem_univ i)
      by_contra hlt
      push Not at hlt
      have := pow_lt_pow_left₀ hlt hM_pos.le (by omega : m ≠ 0)
      linarith
    have hsum_div : ∑ i : ι, (x i / M) ^ n ≤ 1 := by
      calc ∑ i : ι, (x i / M) ^ n
          ≤ ∑ i : ι, (x i / M) ^ m := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h0 : 0 ≤ x i / M := div_nonneg (hx i) hM_pos.le
            have h1 : x i / M ≤ 1 := ha_le1 i
            have hsub : n = m + (n - m) := (Nat.add_sub_of_le hmn).symm
            rw [hsub, pow_add]
            exact mul_le_of_le_one_right (pow_nonneg h0 m) (pow_le_one₀ h0 h1)
        _ = (∑ i : ι, (x i) ^ m) / M ^ m := by
            simp_rw [div_pow, div_eq_mul_inv, ← Finset.sum_mul]
        _ = 1 := by rw [hMm, div_self hSm_pos.ne']
    have hSn_le : S_n ≤ M ^ n := by
      have hrewrite : ∑ i : ι, (x i / M) ^ n = S_n / M ^ n := by
        simp_rw [div_pow, div_eq_mul_inv, ← Finset.sum_mul]; rfl
      rw [hrewrite, div_le_one (pow_pos hM_pos n)] at hsum_div
      exact hsum_div
    have hrpow : S_n ^ (1 / (n : ℝ)) ≤ (M ^ n) ^ (1 / (n : ℝ)) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => pow_nonneg (hx i) n) hSn_le (by positivity)
    have hMn : (M ^ n) ^ (1 / (n : ℝ)) = M := by
      rw [← Real.rpow_natCast M n, ← Real.rpow_mul hM_pos.le, mul_one_div_cancel hn_pos.ne',
        Real.rpow_one]
    rwa [hMn] at hrpow
  · intro x x_max k hx hle
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (hle i) (pow_nonneg (hx i) k)
  · intro M η N hM hη
    -- Elementary tail bound: for `K ≥ 1`, `∑_{k=K+1}^N k⁻⁴ ≤ 1 / (3 K³)`
    have htail : ∀ (K M' : ℕ), 1 ≤ K →
        ∑ k ∈ Finset.Icc (K + 1) M', (1 / (k : ℝ)) ^ 4 ≤ 1 / (3 * (K : ℝ) ^ 3) := by
      intro K M' hK
      have hterm : ∀ k : ℕ, 2 ≤ k →
          (1 / (k : ℝ)) ^ 4 ≤ (1 / 3 : ℝ) * (1 / ((k - 1 : ℕ) : ℝ) ^ 3 - 1 / (k : ℝ) ^ 3) := fun k hk => by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub (by omega)
        have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        rw [hkm1]
        have hdiff : (1 / 3 : ℝ) * (1 / ((k : ℝ) - 1) ^ 3 - 1 / (k : ℝ) ^ 3) - (1 / (k : ℝ)) ^ 4 =
            (6 * (k : ℝ) ^ 2 - 8 * (k : ℝ) + 3) / (3 * ((k : ℝ) - 1) ^ 3 * (k : ℝ) ^ 4) := by
          field_simp [hk_pos.ne', hkm1_pos.ne']; ring
        have hnum_nn : 0 ≤ 6 * (k : ℝ) ^ 2 - 8 * (k : ℝ) + 3 := by
          nlinarith [sq_nonneg (3 * (k : ℝ) - 2)]
        have hden_pos : 0 < 3 * ((k : ℝ) - 1) ^ 3 * (k : ℝ) ^ 4 := by positivity
        have hq : 0 ≤ (6 * (k : ℝ) ^ 2 - 8 * (k : ℝ) + 3) / (3 * ((k : ℝ) - 1) ^ 3 * (k : ℝ) ^ 4) :=
          div_nonneg hnum_nn hden_pos.le
        linarith
      have hind : ∀ M'' : ℕ,
          ∑ k ∈ Finset.Icc (K + 1) M'', (1 / (k : ℝ)) ^ 4 ≤
            (1 / 3 : ℝ) * (1 / (K : ℝ) ^ 3 - 1 / ((max K M'' : ℕ) : ℝ) ^ 3) := by
        intro M''
        induction M'' with
        | zero =>
          have hI : Finset.Icc (K + 1) 0 = ∅ := by simp
          rw [hI, Finset.sum_empty, Nat.max_zero, sub_self, mul_zero]
        | succ m ih =>
          by_cases hm : K + 1 ≤ m + 1
          · have hsplit : Finset.Icc (K + 1) (m + 1) = insert (m + 1) (Finset.Icc (K + 1) m) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnotmem : m + 1 ∉ Finset.Icc (K + 1) m := by simp
            rw [hsplit, Finset.sum_insert hnotmem]
            have h1 := hterm (m + 1) (by omega)
            have hmax1 : max K m = m := Nat.max_eq_right (by omega)
            have hmax2 : max K (m + 1) = m + 1 := Nat.max_eq_right (by omega)
            rw [hmax1] at ih
            rw [hmax2]
            have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
            rw [hsub] at h1
            linarith
          · have hI : Finset.Icc (K + 1) (m + 1) = ∅ := by
              ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            have hmax2 : max K (m + 1) = K := Nat.max_eq_left (by omega)
            rw [hI, Finset.sum_empty, hmax2, sub_self, mul_zero]
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub_nn : 0 ≤ 1 / ((max K M' : ℕ) : ℝ) ^ 3 := by positivity
      have h2 := hind M'
      have h3 : (1 / 3 : ℝ) * (1 / (K : ℝ) ^ 3) = 1 / (3 * (K : ℝ) ^ 3) := by ring
      linarith
    rcases eq_or_lt_of_le hM with rfl | hM_pos
    · have hzero : ∀ k ∈ Finset.Icc 1 N, (min (0 : ℝ) (η / (k : ℝ))) ^ 4 = 0 := fun k hk => by
        have hk0 : (0 : ℝ) ≤ η / (k : ℝ) := div_nonneg hη.le (Nat.cast_nonneg k)
        rw [min_eq_left hk0]; norm_num
      rw [Finset.sum_eq_zero hzero]; norm_num
    · by_cases hηM : η < M
      · -- All `k ≥ 1` have `min(M, η / k) ≤ η / k`
        rcases Nat.eq_zero_or_pos N with rfl | hN_pos
        · simp; positivity
        · have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : 1 ∉ Finset.Icc 2 N := by simp
          rw [hsplit, Finset.sum_insert hnot]
          have h1 : (min M (η / ((1 : ℕ) : ℝ))) ^ 4 ≤ η ^ 4 := by
            have hle : min M (η / ((1 : ℕ) : ℝ)) ≤ η := by simp
            have hnn : 0 ≤ min M (η / ((1 : ℕ) : ℝ)) := le_min hM_pos.le (by simpa using hη.le)
            exact pow_le_pow_left₀ hnn hle 4
          have h2 : ∑ k ∈ Finset.Icc 2 N, (min M (η / (k : ℝ))) ^ 4 ≤ η ^ 4 / 3 := by
            calc ∑ k ∈ Finset.Icc 2 N, (min M (η / (k : ℝ))) ^ 4
                ≤ ∑ k ∈ Finset.Icc 2 N, η ^ 4 * (1 / (k : ℝ)) ^ 4 := by
                  refine Finset.sum_le_sum fun k hk => ?_
                  have hnn : 0 ≤ min M (η / (k : ℝ)) :=
                    le_min hM_pos.le (div_nonneg hη.le (Nat.cast_nonneg k))
                  have hle : min M (η / (k : ℝ)) ≤ η / (k : ℝ) := min_le_right _ _
                  calc (min M (η / (k : ℝ))) ^ 4 ≤ (η / (k : ℝ)) ^ 4 := pow_le_pow_left₀ hnn hle 4
                    _ = η ^ 4 * (1 / (k : ℝ)) ^ 4 := by ring
              _ = η ^ 4 * ∑ k ∈ Finset.Icc 2 N, (1 / (k : ℝ)) ^ 4 := (Finset.mul_sum ..).symm
              _ ≤ η ^ 4 * (1 / (3 * ((1 : ℕ) : ℝ) ^ 3)) :=
                  mul_le_mul_of_nonneg_left (htail 1 N le_rfl) (by positivity)
              _ = η ^ 4 / 3 := by norm_num; ring
          have hη3 : η ^ 4 ≤ η * M ^ 3 := by
            have := pow_le_pow_left₀ hη.le hηM.le 3
            nlinarith
          have hnn : 0 ≤ η * M ^ 3 := by positivity
          simp only [Nat.cast_one] at h1 ⊢
          linarith
      · push Not at hηM
        set K := Nat.floor (η / M)
        have hK1 : 1 ≤ K := Nat.le_floor ((one_le_div hM_pos).mpr hηM)
        have hK_le : (K : ℝ) ≤ η / M := Nat.floor_le (div_nonneg hη.le hM_pos.le)
        have hK_gt : η / M < (K : ℝ) + 1 := Nat.lt_floor_add_one (η / M)
        have hK2 : η / (2 * M) ≤ (K : ℝ) := by
          have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
          have : η / M ≤ 2 * (K : ℝ) := by linarith
          have h1 : η / (2 * M) = (η / M) / 2 := by ring
          linarith
        have hsplit : ∑ k ∈ Finset.Icc 1 N, (min M (η / (k : ℝ))) ^ 4 =
            (∑ k ∈ Finset.Icc 1 (min K N), (min M (η / (k : ℝ))) ^ 4) +
            (∑ k ∈ Finset.Icc (K + 1) N, (min M (η / (k : ℝ))) ^ 4) := by
          rw [← Finset.sum_union]
          · congr 1
            ext j; simp only [Finset.mem_Icc, Finset.mem_union, le_min_iff]; omega
          · rw [Finset.disjoint_left]
            intro j hj1 hj2
            simp only [Finset.mem_Icc, le_min_iff] at hj1 hj2
            omega
        rw [hsplit]
        have hpart1 : ∑ k ∈ Finset.Icc 1 (min K N), (min M (η / (k : ℝ))) ^ 4 ≤ η * M ^ 3 := by
          calc ∑ k ∈ Finset.Icc 1 (min K N), (min M (η / (k : ℝ))) ^ 4
              ≤ ∑ _k ∈ Finset.Icc 1 (min K N), M ^ 4 := by
                refine Finset.sum_le_sum fun k _ => ?_
                have hnn : 0 ≤ min M (η / (k : ℝ)) :=
                  le_min hM_pos.le (div_nonneg hη.le (Nat.cast_nonneg k))
                exact pow_le_pow_left₀ hnn (min_le_left _ _) 4
            _ = ((min K N : ℕ) : ℝ) * M ^ 4 := by
                rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            _ ≤ (K : ℝ) * M ^ 4 := by
                have hmin : ((min K N : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast min_le_left K N
                exact mul_le_mul_of_nonneg_right hmin (by positivity)
            _ ≤ (η / M) * M ^ 4 := mul_le_mul_of_nonneg_right hK_le (by positivity)
            _ = η * M ^ 3 := by field_simp [hM_pos.ne']
        have hpart2 : ∑ k ∈ Finset.Icc (K + 1) N, (min M (η / (k : ℝ))) ^ 4 ≤
            (8 / 3 : ℝ) * η * M ^ 3 := by
          have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
          have hK3_lb : (η / (2 * M)) ^ 3 ≤ (K : ℝ) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hK2 3
          have hinv3 : 1 / (3 * (K : ℝ) ^ 3) ≤ 1 / (3 * (η / (2 * M)) ^ 3) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          calc ∑ k ∈ Finset.Icc (K + 1) N, (min M (η / (k : ℝ))) ^ 4
              ≤ ∑ k ∈ Finset.Icc (K + 1) N, η ^ 4 * (1 / (k : ℝ)) ^ 4 := by
                refine Finset.sum_le_sum fun k _ => ?_
                have hnn : 0 ≤ min M (η / (k : ℝ)) :=
                  le_min hM_pos.le (div_nonneg hη.le (Nat.cast_nonneg k))
                calc (min M (η / (k : ℝ))) ^ 4 ≤ (η / (k : ℝ)) ^ 4 :=
                      pow_le_pow_left₀ hnn (min_le_right _ _) 4
                  _ = η ^ 4 * (1 / (k : ℝ)) ^ 4 := by ring
            _ = η ^ 4 * ∑ k ∈ Finset.Icc (K + 1) N, (1 / (k : ℝ)) ^ 4 := (Finset.mul_sum ..).symm
            _ ≤ η ^ 4 * (1 / (3 * (K : ℝ) ^ 3)) :=
                mul_le_mul_of_nonneg_left (htail K N hK1) (by positivity)
            _ ≤ η ^ 4 * (1 / (3 * (η / (2 * M)) ^ 3)) :=
                mul_le_mul_of_nonneg_left hinv3 (by positivity)
            _ = (8 / 3 : ℝ) * η * M ^ 3 := by field_simp [hη.ne', hM_pos.ne']; ring
        linarith

end YMMassGap.ShiftBlockFluxEnergyShape
