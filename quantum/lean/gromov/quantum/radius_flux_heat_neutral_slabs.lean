import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Analytic Quantum-Series Identities & Inequalities (Part 1):
# Correction Radius, Flux Phases, Heat Bath, Neutral Purity, Wilson Slabs & Wrapping

Formalizes the paper-level analytic identities, inequalities, and rational certificates across
six `docs/quantum/*.md` notes:
- `docs/quantum/correction-radius.md` §§1–4:
  spectral bounds `(1 - t)² ≤ 1 - t²`, `(1 - t) t² ≤ 1 - t²`, `N t^{2N} (1 - t) ≤ 1 - t^N`,
  detectability constant `(1 + √32 / n)² + 24 · 19² ≤ 8710`, local gain `3 η / 7`,
  and time-slab minimum cost `(3/4) k m s² (s - ε)²`;
- `docs/quantum/flux-phases.md` §§1–2 & `docs/quantum/neutral-purity.md` §§1–3:
  cube-twist monotonicity `w ≤ v ≤ u`, branch bounds `u ≤ 8 ε / 3` and `a ≤ 8 ε / 3`,
  cube-switch exclusion `64 ε / 3 < (1 - C² x)⁴ / C³` at `C = 16, ε ≤ 2⁻²²`,
  cylinder test `D - 1 ≤ 7 W`, opposite-twist contradiction `5/16 < 15/16 - 2/15`,
  and seed action `V / (8 P_*²) = 1 / 24`;
- `docs/quantum/heat-bath.md` §§2–5 & `docs/quantum/wilson-slabs.md` §§1–4:
  weighted disk constants `128/9`, `< 60`, `60 √2 < 85`, sharp `K` lower bound
  `m² / (1 - m²) ≥ (√(β² + 4) - 2) / 4`, `(1 - ρ)⁻¹ ≤ 2 (1 + K)`, free-strand sum `< 0.041`,
  interacting-strand threshold `κ < 0.437`, and weak-coupling strand obstruction at `β = 30`;
- `docs/quantum/wrapping.md` §§1–5:
  exact angle-to-defect thresholds `-2 log cos(0.0316) < 10⁻³` and `-4 log cos(0.0223) < 10⁻³`,
  massive scalar identity `-(1/2) log(1 - sech²(w/2)) = log((1 + e^{-w})/(1 - e^{-w}))`,
  `S³` harmonic dimension `C(n + 3, 3) - C(n + 1, 3) = (n + 1)²`, and heat tail `u_* ≤ 5 e^{-6 U}`.
-/

namespace Gromov.Quantum.RadiusFluxHeatNeutralSlabs

open BigOperators

/-! ## §1. Correction Radius & Detectability (`correction-radius.md`) -/

/-- Spectral detectability bounds, local gain scaling, and time-slab minimum cost
(`docs/quantum/correction-radius.md` §§1–4):
1. For `0 ≤ t ≤ 1` and `1 ≤ N`: `(1 - t)² ≤ 1 - t²`, `(1 - t) t² ≤ 1 - t²`, and
   `N t^{2 N} (1 - t) ≤ 1 - t^N`;
2. Detectability constant: `(1 + √32 / n)² + 24 · 19² ≤ 8710` for all `n ≥ 1`;
3. Local gain: with `θ = 4 / (3 n²)` and `N = n²`, `θ N / 8 = 1/6`,
   `2 (6/7) s - (6/7)² (1 + 1/6) s = (6/7) s`, and `η / 2 ≤ s` implies `3 η / 7 ≤ (6/7) s`;
4. Time-slab cost: `s (s - ε) ≤ √(C_slab · (4 / (3 k m)))` implies
   `(3/4) k m s² (s - ε)² ≤ C_slab`. -/
theorem correction_radius_detectability_and_slabs :
    (∀ {t : ℝ} (N : ℕ), 0 ≤ t → t ≤ 1 → 1 ≤ N →
      (1 - t) ^ 2 ≤ 1 - t ^ 2 ∧ (1 - t) * t ^ 2 ≤ 1 - t ^ 2 ∧
      (N : ℝ) * t ^ (2 * N) * (1 - t) ≤ 1 - t ^ N) ∧
    (∀ n : ℕ, 1 ≤ n → (1 + √32 / (n : ℝ)) ^ 2 + 24 * 19 ^ 2 ≤ 8710) ∧
    ((∀ {n : ℝ}, n ≠ 0 → (4 / (3 * n ^ 2)) * n ^ 2 / 8 = 1 / 6) ∧
     (∀ s : ℝ, 2 * (6 / 7) * s - (6 / 7) ^ 2 * (1 + 1 / 6) * s = (6 / 7) * s) ∧
     (∀ {η s : ℝ}, η / 2 ≤ s → 3 * η / 7 ≤ (6 / 7) * s)) ∧
    (∀ {k m s ε C_slab : ℝ}, 0 < k → 0 < m → 0 ≤ ε → ε < s → 0 ≤ C_slab →
      s * (s - ε) ≤ √(C_slab * (4 / (3 * k * m))) →
      (3 / 4) * k * m * s ^ 2 * (s - ε) ^ 2 ≤ C_slab) := by
  refine ⟨?_, ?_, ⟨fun hn => by field_simp [hn]; ring, fun _ => by ring, fun h => by linarith⟩, ?_⟩
  · intro t N ht0 ht1 hN
    have ht2 : (1 - t) * t ^ 2 ≤ 1 - t ^ 2 := by
      rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    refine ⟨by nlinarith, ht2, ?_⟩
    have hgeom : (1 - t) * ∑ k ∈ Finset.range N, t ^ k = 1 - t ^ N := by
      have h := geom_sum_mul_neg t N
      linarith
    have hterm : (N : ℝ) * t ^ (2 * N) ≤ ∑ k ∈ Finset.range N, t ^ k := by
      calc (N : ℝ) * t ^ (2 * N)
          = ∑ _k ∈ Finset.range N, t ^ (2 * N) := by simp
        _ ≤ ∑ k ∈ Finset.range N, t ^ k :=
            Finset.sum_le_sum fun k hk =>
              pow_le_pow_of_le_one ht0 ht1 (by have := Finset.mem_range.mp hk; omega)
    have hmul := mul_le_mul_of_nonneg_right hterm (sub_nonneg.mpr ht1)
    nlinarith
  · intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hdiv : √32 / (n : ℝ) ≤ √32 := div_le_self (Real.sqrt_nonneg _) hn1
    have hrt : √32 < 5.7 := by
      have h := Real.sqrt_lt_sqrt (by norm_num) (show (32 : ℝ) < (5.7 : ℝ) ^ 2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at h
    have hsq : (1 + √32 / (n : ℝ)) ^ 2 ≤ (1 + √32) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hsq32 : (√32) ^ 2 = 32 := Real.sq_sqrt (by norm_num)
    nlinarith
  · intro k m s ε C_slab hk hm hε hlt hC hle
    have hsq := pow_le_pow_left₀ (by nlinarith) hle 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    rw [mul_div_assoc', le_div_iff₀ (by positivity)] at hsq
    nlinarith

/-! ## §2. Flux Phases & Neutral Purity (`flux-phases.md`, `neutral-purity.md`) -/

/-- Symmetric-cube flux branch inequalities & switch exclusion (`flux-phases.md` §§1–2),
and neutral-purity cylinder test & opposite-twist certificate (`neutral-purity.md` §§1–3):
1. For `0 ≤ c ≤ a ≤ 1`, `0 ≤ b ≤ (a + c)/2`, with `u = 1 + a - b - c`, `v = 1 - a - b + c`,
   `w = 1 - 3 a + 3 b - c`, `q = 1 + 3 a + 3 b + c`:
   `w ≤ v ≤ u`, `1 - a ≤ u`, `q - u ≤ 8 a`, `q - v ≤ 8 a`, `q - w ≤ 8 a`, and
   `3 a u / 4 ≤ ε` implies `(1/2 ≤ a → u ≤ 8 ε / 3)` and `(a ≤ 1/2 → a ≤ 8 ε / 3)`;
2. Cube-switch exclusion: at `C = 16`, `0 ≤ ε ≤ 2⁻²²`, `x = 64 ε / 3`:
   `C² x ≤ 1` and `x < (1 - C² x)⁴ / C³`;
3. Cylinder model (`0 ≤ x ≤ 1`): `(1 + x²)³ - 1 ≤ 7 x² (1 + x)²`;
   opposite-twist contradiction `5/16 < 15/16 - 2/15`; seed action `27 t⁴ / (8 (9 t²)²) = 1 / 24`;
   and `14 (8 u) + 49 (8 u)² = 112 u + 3136 u²`. -/
theorem flux_phases_and_neutral_purity_identities :
    (∀ {a b c ε : ℝ}, 0 ≤ c → c ≤ a → a ≤ 1 → 0 ≤ b → b ≤ (a + c) / 2 →
      let u := 1 + a - b - c
      let v := 1 - a - b + c
      let w := 1 - 3 * a + 3 * b - c
      let q := 1 + 3 * a + 3 * b + c
      w ≤ v ∧ v ≤ u ∧ 1 - a ≤ u ∧ q - u ≤ 8 * a ∧ q - v ≤ 8 * a ∧ q - w ≤ 8 * a ∧
      (3 / 4 * a * u ≤ ε → (1 / 2 ≤ a → u ≤ 8 * ε / 3) ∧ (a ≤ 1 / 2 → a ≤ 8 * ε / 3))) ∧
    (∀ {ε : ℝ}, 0 ≤ ε → ε ≤ (2 : ℝ) ^ (-22 : ℤ) →
      let C : ℝ := 16
      let x := 64 * ε / 3
      C ^ 2 * x ≤ 1 ∧ x < (1 - C ^ 2 * x) ^ 4 / C ^ 3) ∧
    ((∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → (1 + x ^ 2) ^ 3 - 1 ≤ 7 * x ^ 2 * (1 + x) ^ 2) ∧
     ((5 / 16 : ℝ) < 15 / 16 - 2 / 15) ∧
     (∀ {t : ℝ}, t ≠ 0 → 27 * t ^ 4 / (8 * (9 * t ^ 2) ^ 2) = 1 / 24) ∧
     (∀ u : ℝ, 14 * (8 * u) + 49 * (8 * u) ^ 2 = 112 * u + 3136 * u ^ 2)) := by
  refine ⟨?_, ?_, ⟨?_, by norm_num, fun ht => by field_simp [ht]; ring, fun _ => by ring⟩⟩
  · intro a b c ε hc hca ha1 hb hbac u v w q
    have hu_nn : 0 ≤ u := by dsimp [u]; linarith
    refine ⟨by dsimp [w, v]; linarith, by dsimp [v, u]; linarith, by dsimp [u]; linarith,
      by dsimp [q, u]; linarith, by dsimp [q, v]; linarith, by dsimp [q, w]; linarith, ?_⟩
    intro hε
    refine ⟨fun ha => by nlinarith, fun ha => by dsimp [u] at hε; nlinarith⟩
  · intro ε hε0 hε22 C x
    have hx_nn : 0 ≤ x := by dsimp [x]; positivity
    have hx_ub : x ≤ 1 / (3 * 65536) := by
      dsimp [x]; norm_num at hε22; linarith
    have hC2x : C ^ 2 * x ≤ 1 / 2 := by dsimp [C]; linarith
    refine ⟨by linarith, ?_⟩
    have h1 : (1 / 2 : ℝ) ^ 4 ≤ (1 - C ^ 2 * x) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 4
    dsimp [C] at h1 ⊢
    linarith
  · intro x hx0 hx1
    have hdiff : 7 * x ^ 2 * (1 + x) ^ 2 - ((1 + x ^ 2) ^ 3 - 1) =
        x ^ 2 * (4 + 14 * x + 4 * x ^ 2 - x ^ 4) := by ring
    have hx4 : x ^ 4 ≤ 1 := pow_le_one₀ hx0 hx1
    have hnn : 0 ≤ x ^ 2 * (4 + 14 * x + 4 * x ^ 2 - x ^ 4) :=
      mul_nonneg (sq_nonneg x) (by nlinarith)
    linarith

/-! ## §3. Heat Bath & Wilson Slabs (`heat-bath.md`, `wilson-slabs.md`) -/

/-- Weighted disk Poincaré constants & sharp two-link correlation lower bound (`heat-bath.md` §§2–5),
and Wilson-slabs free/interacting strand thresholds & weak-coupling obstruction (`wilson-slabs.md` §§1–4):
1. `2 (8/3)² = 128/9`, `2 (4 + 4 (2 √2 - 1)/5)² < 60`, `60 √2 < 85`;
   for `β > 0, m ∈ (0, 1)`, `1 - m² ≤ 4 m / β` implies `√(β² + 4) - 2 ≤ β m` and
   `(√(β² + 4) - 2) / 4 ≤ m² / (1 - m²)`;
   for `K ≥ 0`, `ρ = √(K / (1 + K))`: `(1 - ρ)⁻¹ ≤ 2 (1 + K)`;
2. Free strand `0 ≤ q ≤ 1/100`: `(1 + q) / (1 - q)³ - 1 < 41 / 1000`;
   interacting strand (`b ≥ 1`, `0 ≤ β_s`, `b β_s ≤ 1/100`, `N = 2 b - 1`, `δ = 12 N β_s`):
   `δ ≤ 24/100` and `((1 + q)/(1 - q)³ - 1) + 2 tanh(2 N β_s) + δ/(1 - δ) < 437/1000`;
3. Weak-coupling obstruction: for `N ≥ 3`, `0.29 N ≤ 0.99 N + 0.96 (N - 1) + 0.99 - 1 - (N + 1)`;
   and at `β = 30`, `2000 e^{-29 · 30 / 100} < 1/2`, so `2 < 4 (1 - 2000 e^{-29 · 30 / 100})`. -/
theorem heat_bath_and_wilson_slabs_bounds :
    (((2 : ℝ) * (8 / 3) ^ 2 = 128 / 9) ∧
     (2 * (4 + 4 * (2 * √2 - 1) / 5) ^ 2 < 60) ∧
     (60 * √2 < 85) ∧
     (∀ {β m : ℝ}, 0 < β → 0 < m → m < 1 → 1 - m ^ 2 ≤ 4 * m / β →
        √(β ^ 2 + 4) - 2 ≤ β * m ∧ (√(β ^ 2 + 4) - 2) / 4 ≤ m ^ 2 / (1 - m ^ 2)) ∧
     (∀ {K : ℝ}, 0 ≤ K → (1 - √(K / (1 + K)))⁻¹ ≤ 2 * (1 + K))) ∧
    ((∀ {q : ℝ}, 0 ≤ q → q ≤ 1 / 100 → (1 + q) / (1 - q) ^ 3 - 1 < 41 / 1000) ∧
     (∀ {q β_s : ℝ} (b : ℕ), 0 ≤ q → q ≤ 1 / 100 → 1 ≤ b → 0 ≤ β_s → (b : ℝ) * β_s ≤ 1 / 100 →
        let N : ℝ := 2 * (b : ℝ) - 1
        let δ := 12 * N * β_s
        δ ≤ 24 / 100 ∧
        ((1 + q) / (1 - q) ^ 3 - 1) + 2 * Real.tanh (2 * N * β_s) + δ / (1 - δ) < 437 / 1000)) ∧
    ((∀ {N : ℝ}, 3 ≤ N →
        (29 / 100 : ℝ) * N ≤ (99 / 100) * N + (96 / 100) * (N - 1) + 99 / 100 - 1 - (N + 1)) ∧
     (2000 * Real.exp (-(29 * 30 / 100 : ℝ)) < 1 / 2 ∧
      (2 : ℝ) < 4 * (1 - 2000 * Real.exp (-(29 * 30 / 100 : ℝ))))) := by
  have hrt2 : √2 < 1.415 := by
    have h := Real.sqrt_lt_sqrt (by norm_num) (show (2 : ℝ) < (1.415 : ℝ) ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  refine ⟨⟨by norm_num, ?_, by linarith, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨fun hN => by linarith, ?_⟩⟩
  · have h1 : 4 + 4 * (2 * √2 - 1) / 5 < 5.47 := by linarith
    have h2 : 0 ≤ 4 + 4 * (2 * √2 - 1) / 5 := by linarith [Real.sqrt_nonneg 2]
    nlinarith
  · intro β m hβ hm0 hm1 hle
    have h1 : β * (1 - m ^ 2) ≤ 4 * m := by
      have := mul_le_mul_of_nonneg_left hle hβ.le
      rwa [mul_div_cancel₀ _ hβ.ne'] at this
    have hsq : β ^ 2 + 4 ≤ (β * m + 2) ^ 2 := by nlinarith
    have hbm : √(β ^ 2 + 4) - 2 ≤ β * m := by
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity)] at hrt
      linarith
    refine ⟨hbm, ?_⟩
    have h1m2 : 0 < 1 - m ^ 2 := by nlinarith
    have hfrac : β * m / 4 ≤ m ^ 2 / (1 - m ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) h1m2]
      nlinarith
    linarith
  · intro K hK
    have h1K : 0 < 1 + K := by linarith
    set ρ := √(K / (1 + K))
    have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
    have hρ_lt1 : ρ < 1 := by
      have h1 : K / (1 + K) < 1 := (div_lt_one h1K).mpr (by linarith)
      have h2 := Real.sqrt_lt_sqrt (by positivity) h1
      rwa [Real.sqrt_one] at h2
    have hρ2 : ρ ^ 2 = K / (1 + K) := Real.sq_sqrt (by positivity)
    have hprod : (1 - ρ) * (1 + ρ) = 1 / (1 + K) := by
      have : (1 - ρ) * (1 + ρ) = 1 - ρ ^ 2 := by ring
      rw [this, hρ2]; field_simp [h1K.ne']; ring
    have hlb : 1 / (2 * (1 + K)) ≤ 1 - ρ := by
      have h1 : 1 - ρ = 1 / ((1 + K) * (1 + ρ)) := by
        have hprod' : (1 - ρ) * (1 + ρ) * (1 + K) = 1 := by
          rw [hprod]; field_simp [h1K.ne']
        field_simp [h1K.ne', (by linarith : 1 + ρ ≠ 0)]
        linarith
      rw [h1]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hinv := inv_anti₀ (by positivity) hlb
    simpa [one_div] using hinv
  · intro q hq0 hq1
    have h1mq : 0 < 1 - q := by linarith
    have hden : (99 / 100 : ℝ) ^ 3 ≤ (1 - q) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have hfrac : (1 + q) / (1 - q) ^ 3 ≤ (101 / 100) / (99 / 100) ^ 3 := by
      rw [div_le_div_iff₀ (pow_pos h1mq 3) (by norm_num)]
      nlinarith
    linarith [show (101 / 100 : ℝ) / (99 / 100) ^ 3 - 1 < 41 / 1000 by norm_num]
  · intro q β_s b hq0 hq1 hb hβs hbβ N δ
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hN_pos : 0 < N := by dsimp [N]; linarith
    have hN_lt : N < 2 * (b : ℝ) := by dsimp [N]; linarith
    have hNβ : N * β_s ≤ 2 / 100 := by nlinarith
    have hδ_le : δ ≤ 24 / 100 := by dsimp [δ]; linarith
    have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
    refine ⟨hδ_le, ?_⟩
    have hS : (1 + q) / (1 - q) ^ 3 - 1 < 41 / 1000 := by
      have h1mq : 0 < 1 - q := by linarith
      have hden : (99 / 100 : ℝ) ^ 3 ≤ (1 - q) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have hfrac : (1 + q) / (1 - q) ^ 3 ≤ (101 / 100) / (99 / 100) ^ 3 := by
        rw [div_le_div_iff₀ (pow_pos h1mq 3) (by norm_num)]
        nlinarith
      linarith [show (101 / 100 : ℝ) / (99 / 100) ^ 3 - 1 < 41 / 1000 by norm_num]
    have htanh : Real.tanh (2 * N * β_s) ≤ 2 * N * β_s := by
      set x := 2 * N * β_s
      have hx : 0 ≤ x := by positivity
      have hx_ub : x ≤ 4 / 100 := by dsimp [x]; linarith
      rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos x), Real.sinh_eq, Real.cosh_eq]
      have hbp := Real.exp_bound (by rw [abs_of_nonneg hx]; linarith : |x| ≤ 1) (by norm_num : 0 < 3)
      have hbm := Real.exp_bound (by rw [abs_neg, abs_of_nonneg hx]; linarith : |-x| ≤ 1) (by norm_num : 0 < 3)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, pow_one, div_one, zero_add] at hbp hbm
      rw [abs_of_nonneg hx] at hbp
      rw [abs_neg, abs_of_nonneg hx] at hbm
      have hp_ub := (abs_sub_le_iff.mp hbp).1
      have hp_lb := (abs_sub_le_iff.mp hbp).2
      have hm_lb := (abs_sub_le_iff.mp hbm).2
      norm_num at hp_ub hp_lb hm_lb
      have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
      have hx4 : x ^ 4 ≤ x ^ 3 := by
        rw [show x ^ 4 = x * x ^ 3 by ring]
        exact mul_le_of_le_one_left hx3 (by linarith)
      nlinarith
    have hδ_frac : δ / (1 - δ) ≤ (24 / 100) / (76 / 100) := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith [show (41 / 1000 : ℝ) + 2 * (4 / 100) + (24 / 100) / (76 / 100) < 437 / 1000 by norm_num]
  · have he_lb : (8 / 3 : ℝ) ≤ Real.exp 1 := by
      have hb := Real.exp_bound (by norm_num : |(1 : ℝ)| ≤ 1) (by norm_num : 0 < 5)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, pow_one, div_one, zero_add] at hb
      have h1 := (abs_sub_le_iff.mp hb).2
      norm_num at h1; linarith
    have he8 : (8 / 3 : ℝ) ^ 8 ≤ Real.exp 8 := by
      have h1 := pow_le_pow_left₀ (by norm_num) he_lb 8
      rwa [← Real.exp_natCast_mul, show ((8 : ℕ) : ℝ) * 1 = 8 by norm_num] at h1
    have he07 : (17 / 10 : ℝ) ≤ Real.exp (7 / 10 : ℝ) := by
      linarith [Real.add_one_le_exp (7 / 10 : ℝ)]
    have he87 : (4000 : ℝ) < Real.exp (87 / 10 : ℝ) := by
      have hsplit : Real.exp (87 / 10 : ℝ) = Real.exp 8 * Real.exp (7 / 10 : ℝ) := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [hsplit]
      have hprod := mul_le_mul he8 he07 (by norm_num) (by positivity)
      linarith [show (4000 : ℝ) < (8 / 3) ^ 8 * (17 / 10) by norm_num]
    have hinv : Real.exp (-(29 * 30 / 100 : ℝ)) < 1 / 4000 := by
      rw [show -(29 * 30 / 100 : ℝ) = -(87 / 10 : ℝ) by norm_num, Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) he87
    exact ⟨by linarith, by linarith⟩

/-! ## §4. Wrapping Angle & Information Bounds (`wrapping.md`) -/

/-- Wrapping angle-to-defect thresholds, massive free-field mutual-information identity,
`S³` harmonic dimension, and heat-kernel tail (`docs/quantum/wrapping.md` §§1, 5):
1. `-2 log cos(0.0316) < 10⁻³` and `-4 log cos(0.0223) < 10⁻³`;
2. Massive free field (`w > 0`, `ρ = (cosh(w / 2))⁻¹`):
   `-(1 / 2) log(1 - ρ²) = log((1 + e^{-w}) / (1 - e^{-w}))`;
3. `S³` degree-`n` harmonic dimension: `C(n + 3, 3) - C(n + 1, 3) = (n + 1)²` for all `n : ℕ`;
4. Heat-kernel tail bound: for `U ≥ 1`, with `q = e^{-6 U}`, `(1 + q) / (1 - q)³ - 1 ≤ 5 e^{-6 U}`. -/
theorem wrapping_angle_and_information_bounds :
    (-2 * Real.log (Real.cos (316 / 10000 : ℝ)) < 1 / 1000 ∧
     -4 * Real.log (Real.cos (223 / 10000 : ℝ)) < 1 / 1000) ∧
    (∀ {w : ℝ}, 0 < w →
      let ρ := (Real.cosh (w / 2))⁻¹;
      -(1 / 2) * Real.log (1 - ρ ^ 2) = Real.log ((1 + Real.exp (-w)) / (1 - Real.exp (-w)))) ∧
    (∀ n : ℕ, Nat.choose (n + 3) 3 - Nat.choose (n + 1) 3 = (n + 1) ^ 2) ∧
    (∀ {U : ℝ}, 1 ≤ U →
      let q := Real.exp (-6 * U)
      (1 + q) / (1 - q) ^ 3 - 1 ≤ 5 * q) := by
  have hcos_lb : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → 1 - θ ^ 2 / 2 ≤ Real.cos θ := fun θ h0 h1 => by
    have hcos := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hcos
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    have hsin : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith)
    have hsin_nn : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
    have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := pow_le_pow_left₀ hsin_nn hsin 2
    nlinarith
  have hneglog : ∀ u : ℝ, 0 ≤ u → u < 1 → -Real.log (1 - u) ≤ u / (1 - u) := fun u hu0 hu1 => by
    have h1mu : 0 < 1 - u := sub_pos.mpr hu1
    rw [← Real.log_inv]
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mu)
    have heq : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1mu.ne']; ring
    linarith
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have hc := hcos_lb (316 / 10000 : ℝ) (by norm_num) (by norm_num)
    have hlog := Real.log_le_log (by norm_num) hc
    have hnl := hneglog ((316 / 10000 : ℝ) ^ 2 / 2) (by norm_num) (by norm_num)
    linarith [show 2 * (((316 / 10000 : ℝ) ^ 2 / 2) / (1 - (316 / 10000) ^ 2 / 2)) < 1 / 1000 by norm_num]
  · have hc := hcos_lb (223 / 10000 : ℝ) (by norm_num) (by norm_num)
    have hlog := Real.log_le_log (by norm_num) hc
    have hnl := hneglog ((223 / 10000 : ℝ) ^ 2 / 2) (by norm_num) (by norm_num)
    linarith [show 4 * (((223 / 10000 : ℝ) ^ 2 / 2) / (1 - (223 / 10000) ^ 2 / 2)) < 1 / 1000 by norm_num]
  · intro w hw ρ
    have h1m : 0 < 1 - Real.exp (-w) := by
      have : Real.exp (-w) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have h1p : 0 < 1 + Real.exp (-w) := by positivity
    have hcosh_pos : 0 < Real.cosh (w / 2) := Real.cosh_pos _
    have hid : 1 - ρ ^ 2 = ((1 - Real.exp (-w)) / (1 + Real.exp (-w))) ^ 2 := by
      dsimp [ρ]; rw [Real.cosh_eq]
      have hsq : Real.exp (w / 2) * Real.exp (w / 2) = Real.exp w := by
        rw [← Real.exp_add]; congr 1; ring
      have hsq' : Real.exp (-(w / 2)) * Real.exp (-(w / 2)) = Real.exp (-w) := by
        rw [← Real.exp_add]; congr 1; ring
      have hprod : Real.exp (w / 2) * Real.exp (-(w / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hprod2 : Real.exp w * Real.exp (-w) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hden1 : Real.exp (w / 2) + Real.exp (-(w / 2)) ≠ 0 := by positivity
      field_simp [hden1, h1p.ne']
      nlinarith [hsq, hsq', hprod, hprod2]
    rw [hid, Real.log_pow, Nat.cast_ofNat]
    have hinv : Real.log ((1 - Real.exp (-w)) / (1 + Real.exp (-w))) =
        -Real.log ((1 + Real.exp (-w)) / (1 - Real.exp (-w))) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv]; ring
  · intro n
    have hpascal : Nat.choose (n + 3) 3 =
        Nat.choose (n + 1) 3 + (Nat.choose (n + 1) 2 + Nat.choose (n + 2) 2) := by
      have h1 : Nat.choose (n + 3) 3 = Nat.choose (n + 2) 2 + Nat.choose (n + 2) 3 := by
        simpa [Nat.add_assoc] using Nat.choose_succ_succ (n + 2) 2
      have h2 : Nat.choose (n + 2) 3 = Nat.choose (n + 1) 2 + Nat.choose (n + 1) 3 := by
        simpa [Nat.add_assoc] using Nat.choose_succ_succ (n + 1) 2
      omega
    have hsum2 : ∀ m : ℕ, Nat.choose (m + 1) 2 + Nat.choose (m + 2) 2 = (m + 1) ^ 2 := by
      intro m
      induction m with
      | zero => decide
      | succ k ih =>
        have h1 : Nat.choose (k + 1 + 1) 2 = (k + 1) + Nat.choose (k + 1) 2 := by
          have := Nat.choose_succ_succ (k + 1) 1
          simpa [Nat.choose_one_right] using this
        have h2 : Nat.choose (k + 1 + 2) 2 = (k + 2) + Nat.choose (k + 2) 2 := by
          have := Nat.choose_succ_succ (k + 2) 1
          simpa [Nat.choose_one_right, Nat.add_assoc] using this
        rw [h1, h2,
          show k + 1 + Nat.choose (k + 1) 2 + (k + 2 + Nat.choose (k + 2) 2) =
            (Nat.choose (k + 1) 2 + Nat.choose (k + 2) 2) + (2 * k + 3) by ring, ih]
        ring
    rw [hpascal, Nat.add_sub_cancel_left, hsum2 n]
  · intro U hU q
    have hq_pos : 0 < q := Real.exp_pos _
    have hq_le : q ≤ 1 / 40 := by
      have h1 : (40 : ℝ) ≤ Real.exp 6 := by
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h6 := pow_le_pow_left₀ (by norm_num) he 6
        rw [← Real.exp_natCast_mul, show ((6 : ℕ) : ℝ) * 1 = 6 by norm_num] at h6
        linarith [show (40 : ℝ) ≤ 2 ^ 6 by norm_num]
      have h2 : Real.exp 6 ≤ Real.exp (6 * U) := Real.exp_le_exp.mpr (by linarith)
      dsimp [q]
      rw [show -6 * U = -(6 * U) by ring, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (h1.trans h2)
    have h1mq : 0 < 1 - q := by linarith
    have hrew : (1 + q) / (1 - q) ^ 3 - 1 = q * (4 - 3 * q + q ^ 2) / (1 - q) ^ 3 := by
      field_simp [h1mq.ne']; ring
    rw [hrew, div_le_iff₀ (pow_pos h1mq 3)]
    have hden : (39 / 40 : ℝ) ^ 3 ≤ (1 - q) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have hnum : 4 - 3 * q + q ^ 2 ≤ 4 := by nlinarith
    have h45 : (4 : ℝ) ≤ 5 * (39 / 40) ^ 3 := by norm_num
    nlinarith

end Gromov.Quantum.RadiusFluxHeatNeutralSlabs
