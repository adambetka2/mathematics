module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# GTG Curl Competition, Temporal Plaquette Rotations, and Stress Delocalization

Formal verification of the paper arguments in:
- `docs/ym/wightman/gtg-curl-competition.md` (§3 radial integration by parts `t² J = t² U - 7 t L`
  and `I_6 = -7 I_4' / t`, scaling `I_4(t, m) = t^{-6} I_4(1, t m)`, §4 radial monotonicity of
  `(E_1 / E_2) e^{-t (E_2 - E_1)}`, §6 power-law sharpness `t² J / P = (8 + s)(2 + s)` with
  Mellin derivative `10`, and §7 sparse atomic sharpness sequence `a_{j+1} = 2^{(j+1)/2} a_j²`)
- `docs/ym/wightman/gtg-temporal-plaquettes.md` (§3 shell differential identity
  `(E³ r⁵)'' - 13 (E² r⁵)' + 35 E r⁵ = 15 E r m⁴`, §4 `R(t) = t⁷ L(t)` identities
  `A = -R' / R`, `Q = (R'' - R' / t) / R`, `Q - A² ≥ 0`, §5 null-free integral lower bound
  `∫_{√x}^∞ t Q(t) dt ≥ 2` and sharp power-law controls `Q = 0`, `8 / t²`, `64 / (6 t⁴ + 8 t²)`)
- `docs/ym/wightman/gtg-stress-delocalization.md` (§2 angular shell bound `r w'(r) ≤ 2 w(r)` for
  `w(r) = 1 - sin r / r`, thermal factor `0 ≤ 2 E / (e^{2E} - 1) ≤ 1` and
  `4 E² ≤ e^{2E} - 2 + e^{-2E}`, §3 optimal radius & constant `C < 37` in Eq. (5), and §4
  log-convexity tail ratio `χ(t) → s⁻¹ - 2 + s` and `δ(t) / D(t) → 1 - s`)
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open scoped BigOperators
open Finset Real Filter Topology MeasureTheory

namespace YMMassGap.GTGCurlTemporalDelocalization

/-! ## §1. Radial Shell IBP, Monotonicity, and Sharpness (`gtg-curl-competition.md`) -/

/-- Exact shell derivative identities for `gtg-curl-competition.md` §3 Eqs. (4)–(5) and §4:
1. For `t > 0`, `m ≥ 0`, `r > 0`, and `E(r) = √(m² + r²)`,
   `d/dr [r^7 e^{-t E(r)}] = (7 r^6 - t r^8 / E(r)) e^{-t E(r)}`,
   which upon integration on `(0, ∞)` gives `I_6 = -7 I_4' / t` and
   `t² m² (r^6 / E) = t² (r^6 E) - t (t r^8 / E)`;
2. Radial ratio monotonicity (§4): for `0 < m_1 < m_2`, `t ≥ 0`, and `r ≥ 0`,
   `ρ(r) = (E_1(r) / E_2(r)) * exp(-t * (E_2(r) - E_1(r)))` is monotone nondecreasing on `[0, ∞)`
   (its log-derivative is `r (1 / E_1 - 1 / E_2) (1 / E_1 + 1 / E_2 + t) ≥ 0`). -/
theorem curl_shell_ibp_and_monotonicity :
    (∀ {t m r : ℝ}, 0 < t → 0 ≤ m → 0 < r →
      let E : ℝ → ℝ := fun x => √(m ^ 2 + x ^ 2)
      HasDerivAt (fun x => x ^ 7 * Real.exp (-t * E x))
        ((7 * r ^ 6 - t * r ^ 8 / E r) * Real.exp (-t * E r)) r ∧
      t ^ 2 * m ^ 2 * (r ^ 6 / E r) = t ^ 2 * (r ^ 6 * E r) - t * (t * r ^ 8 / E r)) ∧
    (∀ {m₁ m₂ t : ℝ}, 0 < m₁ → m₁ < m₂ → 0 ≤ t →
      let E₁ : ℝ → ℝ := fun x => √(m₁ ^ 2 + x ^ 2)
      let E₂ : ℝ → ℝ := fun x => √(m₂ ^ 2 + x ^ 2)
      MonotoneOn (fun r => (E₁ r / E₂ r) * Real.exp (-t * (E₂ r - E₁ r))) (Set.Ici 0)) := by
  have hsqrt_at : ∀ {z : ℝ}, 0 < z → HasDerivAt Real.sqrt ((2 * √z)⁻¹) z := fun {z} hz => by
    have h0 := Real.hasDerivAt_rpow_const (x := z) (p := (1 / 2 : ℝ)) (Or.inl hz.ne')
    have hfun : (fun x : ℝ => x ^ (1 / 2 : ℝ)) = Real.sqrt := by ext x; exact (Real.sqrt_eq_rpow x).symm
    rw [hfun] at h0
    refine h0.congr_deriv ?_
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hz.le, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr hz).ne']
  have hE_deriv : ∀ {m r : ℝ}, 0 < m ^ 2 + r ^ 2 →
      HasDerivAt (fun x => √(m ^ 2 + x ^ 2)) (r / √(m ^ 2 + r ^ 2)) r := fun {m r} hpos => by
    have hpoly : HasDerivAt (fun x => m ^ 2 + x ^ 2) (2 * r) r := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
      simpa using (hasDerivAt_const r (m ^ 2)).fun_add hp
    exact ((hsqrt_at hpos).comp r hpoly).congr_deriv (by
      have hs : √(m ^ 2 + r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hs])
  refine ⟨?_, ?_⟩
  · intro t m r _ht _hm hr E
    have hpos : 0 < m ^ 2 + r ^ 2 := by positivity
    have hE_pos : 0 < E r := Real.sqrt_pos.mpr hpos
    have hE_sq : (E r) ^ 2 = m ^ 2 + r ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨?_, ?_⟩
    · have hp7 : HasDerivAt (fun x : ℝ => x ^ 7) (7 * r ^ 6) r := by
        simpa using hasDerivAt_pow 7 r
      have hexp : HasDerivAt (fun x => Real.exp (-t * E x))
          (-t * (r / E r) * Real.exp (-t * E r)) r := by
        have hlin := (hE_deriv hpos).const_mul (-t)
        exact hlin.exp.congr_deriv (by ring)
      exact (hp7.mul hexp).congr_deriv (by field_simp [hE_pos.ne']; ring)
    · field_simp [hE_pos.ne']
      nlinarith [hE_sq]
  · intro m₁ m₂ t hm₁ hm₁₂ ht E₁ E₂
    have hm₂ : 0 < m₂ := lt_trans hm₁ hm₁₂
    have hE₁_pos : ∀ r : ℝ, 0 < E₁ r := fun r => Real.sqrt_pos.mpr (by positivity)
    have hE₂_pos : ∀ r : ℝ, 0 < E₂ r := fun r => Real.sqrt_pos.mpr (by positivity)
    have hE_lt : ∀ r : ℝ, E₁ r < E₂ r := fun r =>
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    -- Show derivative of `ρ(r)` is `ρ(r) * r * (1/E₁ - 1/E₂) * (1/E₁ + 1/E₂ + t) ≥ 0`
    let ρ : ℝ → ℝ := fun r => (E₁ r / E₂ r) * Real.exp (-t * (E₂ r - E₁ r))
    have hρ_deriv : ∀ r : ℝ,
        HasDerivAt ρ (ρ r * (r * (1 / E₁ r - 1 / E₂ r) * (1 / E₁ r + 1 / E₂ r + t))) r := fun r => by
      have hd1 : HasDerivAt E₁ (r / E₁ r) r := hE_deriv (by positivity)
      have hd2 : HasDerivAt E₂ (r / E₂ r) r := hE_deriv (by positivity)
      have hq : HasDerivAt (fun x => E₁ x / E₂ x)
          (((r / E₁ r) * E₂ r - E₁ r * (r / E₂ r)) / (E₂ r) ^ 2) r :=
        hd1.div hd2 (hE₂_pos r).ne'
      have hexp : HasDerivAt (fun x => Real.exp (-t * (E₂ x - E₁ x)))
          ((-t * (r / E₂ r - r / E₁ r)) * Real.exp (-t * (E₂ r - E₁ r))) r :=
        ((hd2.fun_sub hd1).const_mul (-t)).exp.congr_deriv (by ring)
      exact (hq.mul hexp).congr_deriv (by
        dsimp [ρ]
        field_simp [(hE₁_pos r).ne', (hE₂_pos r).ne']
        ring)
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun r _ => (hρ_deriv r).continuousAt.continuousWithinAt)
      (fun r _ => (hρ_deriv r).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    rw [(hρ_deriv r).deriv]
    have hr0 : 0 ≤ r := Set.mem_Ici.mp (interior_subset hr)
    have hρ_pos : 0 < ρ r := mul_pos (div_pos (hE₁_pos r) (hE₂_pos r)) (Real.exp_pos _)
    have hinv_diff : 0 ≤ 1 / E₁ r - 1 / E₂ r := by
      have := one_div_le_one_div_of_le (hE₁_pos r) (hE_lt r).le
      linarith
    have hsum_pos : 0 ≤ 1 / E₁ r + 1 / E₂ r + t := by
      have h1 : 0 < 1 / E₁ r := one_div_pos.mpr (hE₁_pos r)
      have h2 : 0 < 1 / E₂ r := one_div_pos.mpr (hE₂_pos r)
      linarith
    exact mul_nonneg hρ_pos.le (mul_nonneg (mul_nonneg hr0 hinv_diff) hsum_pos)

/-- Power-law sharpness, Mellin derivative `10`, and sparse atomic sharpness sequence
(`docs/ym/wightman/gtg-curl-competition.md` §§6–7):
1. For `P(t) = P₁ t^{-(8 + s)}` (`P₁ > 0`, `t > 0`), `t² (P''(t) + 7 P'(t) / t) / P(t) = (8 + s)(2 + s)`;
   its derivative at `s = 0` is `10`, and at `s = 2` we have `(8 + 2)(9 + 2) = 110`, `7 (8 + 2) = 70`,
   and excess `40`;
2. Sparse atomic sequence `a 0 = 2^{-8}`, `a (j + 1) = 2^{(j + 2) / 2} * (a j)²` (indexing `a_1` at `0`),
   `t j = 24 * log (1 / a j) / a j`:
   - `0 < a j ≤ 2^{-8 - 2^j + 1}` (doubly exponential decay, in particular `a j ≤ 2^{-(j + 8)}`);
   - `(t j) ^ 4 * (a (j + 1)) ^ 2 → +∞` as `j → ∞`;
   - for every `ε > 0`, `(t j) ^ (4 - ε) * (a (j + 1)) ^ 2 → 0` as `j → ∞`. -/
theorem curl_sharpness_and_sparse_atoms :
    (∀ {P₁ s t : ℝ}, 0 < P₁ → 0 < t →
      let P : ℝ → ℝ := fun x => P₁ * x ^ (-(8 + s))
      let P' : ℝ → ℝ := fun x => P₁ * (-(8 + s)) * x ^ (-(8 + s) - 1)
      let P'' : ℝ → ℝ := fun x => P₁ * (-(8 + s)) * (-(8 + s) - 1) * x ^ (-(8 + s) - 2)
      HasDerivAt P (P' t) t ∧ HasDerivAt P' (P'' t) t ∧
      t ^ 2 * (P'' t + 7 * P' t / t) / P t = (8 + s) * (2 + s)) ∧
    HasDerivAt (fun s : ℝ => (8 + s) * (2 + s)) 10 0 ∧
    (∃ a : ℕ → ℝ,
      a 0 = (2 : ℝ) ^ (-8 : ℤ) ∧
      (∀ j, a (j + 1) = (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) / 2) * (a j) ^ 2) ∧
      (∀ j, 0 < a j ∧ a j ≤ (2 : ℝ) ^ (-((2 ^ j + 7 : ℕ) : ℤ))) ∧
      (let t : ℕ → ℝ := fun j => 24 * Real.log (1 / a j) / a j
       Tendsto (fun j => (t j) ^ 4 * (a (j + 1)) ^ 2) atTop atTop ∧
       ∀ ε : ℝ, 0 < ε → Tendsto (fun j => (t j) ^ (4 - ε) * (a (j + 1)) ^ 2) atTop (𝓝 0))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P₁ s t hP₁ ht P P' P''
    have hd1 : HasDerivAt P (P' t) t := by
      have h := (Real.hasDerivAt_rpow_const (x := t) (p := -(8 + s)) (Or.inl ht.ne')).const_mul P₁
      exact h.congr_deriv (by dsimp [P']; ring)
    have hd2 : HasDerivAt P' (P'' t) t := by
      have h := (Real.hasDerivAt_rpow_const (x := t) (p := -(8 + s) - 1) (Or.inl ht.ne')).const_mul (P₁ * (-(8 + s)))
      exact h.congr_deriv (by dsimp [P'']; rw [show -(8 + s) - 1 - 1 = -(8 + s) - 2 by ring]; ring)
    refine ⟨hd1, hd2, ?_⟩
    dsimp [P, P', P'']
    have hpow1 : t ^ (-(8 + s) - 1) = t ^ (-(8 + s)) / t := by
      rw [Real.rpow_sub ht, Real.rpow_one]
    have hpow2 : t ^ (-(8 + s) - 2) = t ^ (-(8 + s)) / t ^ 2 := by
      rw [Real.rpow_sub ht, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have htp : t ^ (-(8 + s)) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    rw [hpow1, hpow2]
    field_simp [hP₁.ne', ht.ne', htp]
    ring
  · have h1 : HasDerivAt (fun s : ℝ => 8 + s) 1 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).const_add 8
    have h2 : HasDerivAt (fun s : ℝ => 2 + s) 1 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).const_add 2
    exact (h1.mul h2).congr_deriv (by ring)
  · -- Construct the sparse atomic sequence recursively
    let a : ℕ → ℝ := Nat.rec ((2 : ℝ) ^ (-8 : ℤ))
      (fun j prev => (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) / 2) * prev ^ 2)
    have ha0 : a 0 = (2 : ℝ) ^ (-8 : ℤ) := rfl
    have hasucc : ∀ j, a (j + 1) = (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) / 2) * (a j) ^ 2 := fun _ => rfl
    have ha_strong : ∀ j, 0 < a j ∧ a j ≤ (2 : ℝ) ^ (-((6 * (2 ^ j : ℝ) + (j : ℝ) + 2))) := by
      intro j
      induction j with
      | zero =>
        rw [ha0]
        refine ⟨by positivity, ?_⟩
        rw [show -((6 * ((2 : ℝ) ^ (0 : ℕ)) + ((0 : ℕ) : ℝ) + 2)) = ((-8 : ℤ) : ℝ) by norm_num,
          Real.rpow_intCast]
      | succ j ih =>
        rw [hasucc j]
        have hpos : 0 < (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) / 2) * (a j) ^ 2 :=
          mul_pos (Real.rpow_pos_of_pos two_pos _) (sq_pos_of_pos ih.1)
        refine ⟨hpos, ?_⟩
        have hsq : (a j) ^ 2 ≤ (2 : ℝ) ^ (-(2 * (6 * (2 ^ j : ℝ) + (j : ℝ) + 2))) := by
          have h1 := pow_le_pow_left₀ ih.1.le ih.2 2
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul zero_le_two] at h1
          refine h1.trans_eq ?_
          congr 1; ring
        have hmul : (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) / 2) * (a j) ^ 2 ≤
            (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) / 2 + -(2 * (6 * (2 ^ j : ℝ) + (j : ℝ) + 2))) := by
          rw [Real.rpow_add two_pos]
          exact mul_le_mul_of_nonneg_left hsq (Real.rpow_pos_of_pos two_pos _).le
        refine hmul.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        push_cast
        have hpow_eq : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ']
        rw [hpow_eq]
        have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
    have ha_bounds : ∀ j, 0 < a j ∧ a j ≤ (2 : ℝ) ^ (-((2 ^ j + 7 : ℕ) : ℤ)) := fun j => by
      refine ⟨(ha_strong j).1, (ha_strong j).2.trans ?_⟩
      rw [← Real.rpow_intCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    refine ⟨a, ha0, hasucc, ha_bounds, ?_⟩
    intro t
    have ha_le256 : ∀ j, a j ≤ (256 : ℝ)⁻¹ := fun j => by
      have h1 := (ha_bounds j).2
      have h2 : (2 : ℝ) ^ (-((2 ^ j + 7 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-8 : ℤ) := by
        rw [← Real.rpow_intCast, ← Real.rpow_intCast]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        push_cast
        linarith
      have h256 : (2 : ℝ) ^ (-8 : ℤ) = (256 : ℝ)⁻¹ := by norm_num
      exact (h1.trans h2).trans_eq h256
    have hlog_ge1 : ∀ j, 1 ≤ Real.log (1 / a j) := fun j => by
      have h1 : (256 : ℝ) ≤ 1 / a j := by
        rw [le_div_iff₀ (ha_bounds j).1]
        have := ha_le256 j
        have hmul := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 256)
        norm_num at hmul; linarith
      have he : Real.exp 1 ≤ 1 / a j := by
        have he3 : Real.exp 1 < 3 := by
          have := Real.exp_one_lt_d9; linarith
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (1 / a j) := Real.log_le_log (Real.exp_pos 1) he
    have hexact4 : ∀ j, (t j) ^ 4 * (a (j + 1)) ^ 2 = (24 * Real.log (1 / a j)) ^ 4 * (2 : ℝ) ^ (j + 2) := fun j => by
      dsimp [t]
      rw [hasucc j, div_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2,
        ← Real.rpow_mul zero_le_two,
        show (((j + 2 : ℕ) : ℝ) / 2) * (2 : ℕ) = ((j + 2 : ℕ) : ℝ) by ring, Real.rpow_natCast,
        show ((a j) ^ 2) ^ 2 = (a j) ^ 4 by ring]
      field_simp [(ha_bounds j).1.ne']
    refine ⟨?_, ?_⟩
    · -- `(t j)^4 * (a (j + 1))^2 ≥ 24^4 * 2^(j + 2) → +∞`
      refine tendsto_atTop_mono (fun j => ?_)
        (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
          (tendsto_add_atTop_nat 2)).const_mul_atTop (by norm_num : (0 : ℝ) < 24 ^ 4))
      rw [hexact4 j]
      have h1 : (24 : ℝ) ^ 4 ≤ (24 * Real.log (1 / a j)) ^ 4 := by
        have hle : (24 : ℝ) ≤ 24 * Real.log (1 / a j) := by linarith [hlog_ge1 j]
        exact pow_le_pow_left₀ (by norm_num) hle 4
      exact mul_le_mul_of_nonneg_right h1 (pow_nonneg zero_le_two (j + 2))
    · -- For any `ε > 0`, `(t j)^(4 - ε) * (a (j + 1))^2 → 0`
      intro ε hε
      have ht_pos : ∀ j, 0 < t j := fun j => by
        dsimp [t]; have := hlog_ge1 j; have := (ha_bounds j).1; positivity
      have ht_ge_u : ∀ j, 1 / a j ≤ t j := fun j => by
        dsimp [t]
        have h1 : 1 ≤ 24 * Real.log (1 / a j) := by linarith [hlog_ge1 j]
        exact div_le_div_of_nonneg_right h1 (ha_bounds j).1.le
      -- Pick `M : ℕ` with `(ε / 2) * 2^M ≥ 2`
      obtain ⟨M, hM⟩ := (Filter.tendsto_atTop.mp
        ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop
          (by positivity : 0 < ε / 2)) 2).exists
      have hlim_zero : Tendsto (fun j : ℕ =>
          24 ^ 4 * (8 / ε) ^ 4 * (4 * (2 : ℝ) ^ (2 * M)) * ((1 / 2 : ℝ) ^ j)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (24 ^ 4 * (8 / ε) ^ 4 * (4 * (2 : ℝ) ^ (2 * M)))
      refine squeeze_zero' (Eventually.of_forall fun j => by
        exact mul_nonneg (Real.rpow_nonneg (ht_pos j).le _) (sq_nonneg _)) ?_ hlim_zero
      filter_upwards [eventually_ge_atTop M] with j hjM
      set u := 1 / a j
      have hu_pos : 0 < u := one_div_pos.mpr (ha_bounds j).1
      -- Split `(t j)^(4 - ε) = (t j)^4 * (t j)^(-ε) ≤ (t j)^4 * u^(-ε)`
      have hsplit : (t j) ^ (4 - ε) * (a (j + 1)) ^ 2 =
          ((t j) ^ 4 * (a (j + 1)) ^ 2) * (t j) ^ (-ε) := by
        rw [Real.rpow_sub (ht_pos j), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          Real.rpow_neg (ht_pos j).le, div_eq_mul_inv]
        ring
      have ht_neg_le : (t j) ^ (-ε) ≤ u ^ (-ε) :=
        Real.rpow_le_rpow_of_nonpos hu_pos (ht_ge_u j) (by linarith)
      have hstep1 : (t j) ^ (4 - ε) * (a (j + 1)) ^ 2 ≤
          24 ^ 4 * (Real.log u) ^ 4 * (2 : ℝ) ^ (j + 2) * u ^ (-ε) := by
        rw [hsplit, hexact4 j, mul_pow]
        exact mul_le_mul_of_nonneg_left ht_neg_le
          (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith [hlog_ge1 j] : 0 ≤ Real.log (1 / a j)) 4))
            (pow_nonneg zero_le_two (j + 2)))
      -- Bound `log u ≤ (8 / ε) * u^(ε / 8)` from `log (u^(ε/8)) ≤ u^(ε/8)`
      have hlog_le : Real.log u ≤ (8 / ε) * u ^ (ε / 8) := by
        have h1 : Real.log (u ^ (ε / 8)) ≤ u ^ (ε / 8) := by
          linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos (ε / 8))]
        rw [Real.log_rpow hu_pos] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 / ε)
        have hcan : (8 / ε) * (ε / 8 * Real.log u) = Real.log u := by field_simp [hε.ne']
        linarith
      have hlog4 : (Real.log u) ^ 4 ≤ (8 / ε) ^ 4 * u ^ (ε / 2) := by
        have h1 := pow_le_pow_left₀ (by linarith [hlog_ge1 j] : 0 ≤ Real.log u) hlog_le 4
        rw [mul_pow, ← Real.rpow_natCast (u ^ (ε / 8)), ← Real.rpow_mul hu_pos.le,
          show (ε / 8) * (4 : ℕ) = ε / 2 by ring] at h1
        exact h1
      -- Combine powers of `u`: `u^(ε/2) * u^(-ε) = u^(-ε/2) ≤ 2^(-(ε/2) * 2^j)`
      have hu_ge : (2 : ℝ) ^ (2 ^ j : ℕ) ≤ u := by
        dsimp [u]
        rw [le_div_iff₀ (ha_bounds j).1]
        have h1 : a j ≤ (2 : ℝ) ^ (-((2 ^ j : ℕ) : ℝ)) := by
          refine (ha_bounds j).2.trans ?_
          rw [← Real.rpow_intCast]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          push_cast; linarith
        have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg zero_le_two (2 ^ j))
        conv_rhs at hmul => rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
        exact hmul
      have hu_pow : u ^ (-(ε / 2)) ≤ (2 : ℝ) ^ (-(ε / 2) * ((2 ^ j : ℕ) : ℝ)) := by
        have h1 : u ^ (-(ε / 2)) ≤ ((2 : ℝ) ^ (2 ^ j : ℕ)) ^ (-(ε / 2)) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos two_pos _) hu_ge (by linarith)
        rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two, mul_comm] at h1
        exact h1
      have hstep2 : (2 : ℝ) ^ (j + 2) * (u ^ (ε / 2) * u ^ (-ε)) ≤
          4 * (2 : ℝ) ^ (2 * M) * (1 / 2 : ℝ) ^ j := by
        rw [← Real.rpow_add hu_pos, show ε / 2 + -ε = -(ε / 2) by ring]
        have h1 : (2 : ℝ) ^ (j + 2) * u ^ (-(ε / 2)) ≤
            (2 : ℝ) ^ (j + 2) * (2 : ℝ) ^ (-(ε / 2) * ((2 ^ j : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hu_pow (by positivity)
        have hcomb : (2 : ℝ) ^ (j + 2) * (2 : ℝ) ^ (-(ε / 2) * ((2 ^ j : ℕ) : ℝ)) =
            4 * (2 : ℝ) ^ ((j : ℝ) - (ε / 2) * ((2 ^ j : ℕ) : ℝ)) := by
          rw [show (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j by rw [pow_add]; norm_num; ring,
            mul_assoc, ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_add two_pos]
          congr 2; ring
        rw [hcomb] at h1
        -- Show `(j : ℝ) - (ε / 2) * 2^j ≤ 2 * M - j`, i.e., `2 * j - 2 * M ≤ (ε / 2) * 2^j`
        have hexp_le : (j : ℝ) - (ε / 2) * ((2 ^ j : ℕ) : ℝ) ≤ (2 * M : ℝ) - (j : ℝ) := by
          have hpow_split : (2 ^ j : ℕ) = 2 ^ M * 2 ^ (j - M) := by
            rw [← pow_add, Nat.add_sub_of_le hjM]
          have hcast1 : ((2 ^ j : ℕ) : ℝ) ≥ (2 : ℝ) ^ M * ((j - M : ℕ) : ℝ) := by
            rw [hpow_split]; push_cast
            have hlin' : ((j - M : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j - M) := by
              have : j - M ≤ 2 ^ (j - M) := Nat.le_of_lt Nat.lt_two_pow_self
              exact_mod_cast this
            exact mul_le_mul_of_nonneg_left hlin' (by positivity)
          have hcast2 : ((j - M : ℕ) : ℝ) = (j : ℝ) - (M : ℝ) := Nat.cast_sub hjM
          rw [hcast2] at hcast1
          have h2 : (ε / 2) * ((2 ^ j : ℕ) : ℝ) ≥ 2 * ((j : ℝ) - (M : ℝ)) := by
            calc (ε / 2) * ((2 ^ j : ℕ) : ℝ)
                ≥ (ε / 2) * ((2 : ℝ) ^ M * ((j : ℝ) - (M : ℝ))) :=
                  mul_le_mul_of_nonneg_left hcast1 (by positivity)
              _ = ((ε / 2) * (2 : ℝ) ^ M) * ((j : ℝ) - (M : ℝ)) := by ring
              _ ≥ 2 * ((j : ℝ) - (M : ℝ)) :=
                  mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr (Nat.cast_le.mpr hjM))
          linarith
        have h2 : 4 * (2 : ℝ) ^ ((j : ℝ) - (ε / 2) * ((2 ^ j : ℕ) : ℝ)) ≤
            4 * (2 : ℝ) ^ ((2 * M : ℝ) - (j : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le) (by norm_num)
        have h3 : 4 * (2 : ℝ) ^ ((2 * M : ℝ) - (j : ℝ)) = 4 * (2 : ℝ) ^ (2 * M) * (1 / 2 : ℝ) ^ j := by
          rw [Real.rpow_sub two_pos, show (2 * (M : ℝ)) = ((2 * M : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast, Real.rpow_natCast, one_div, inv_pow, div_eq_mul_inv]
          ring
        linarith
      calc (t j) ^ (4 - ε) * (a (j + 1)) ^ 2
          ≤ 24 ^ 4 * (Real.log u) ^ 4 * (2 : ℝ) ^ (j + 2) * u ^ (-ε) := hstep1
        _ ≤ 24 ^ 4 * ((8 / ε) ^ 4 * u ^ (ε / 2)) * (2 : ℝ) ^ (j + 2) * u ^ (-ε) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog4 (by positivity)) (by positivity))
              (Real.rpow_nonneg hu_pos.le _)
        _ = 24 ^ 4 * (8 / ε) ^ 4 * ((2 : ℝ) ^ (j + 2) * (u ^ (ε / 2) * u ^ (-ε))) := by ring
        _ ≤ 24 ^ 4 * (8 / ε) ^ 4 * (4 * (2 : ℝ) ^ (2 * M) * (1 / 2 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_left hstep2 (by positivity)
        _ = 24 ^ 4 * (8 / ε) ^ 4 * (4 * (2 : ℝ) ^ (2 * M)) * (1 / 2 : ℝ) ^ j := by ring

/-! ## §2. Temporal Plaquette Shell Identity, `R(t) = t⁷ L(t)`, & Controls (`gtg-temporal-plaquettes.md`) -/

/-- Temporal plaquette differential identity, `R(t) = t⁷ L(t)` variance identity,
null-free integral divergence, and sharp controls (`docs/ym/wightman/gtg-temporal-plaquettes.md` §§3–5):
1. Shell differential identity (5): for `E > m ≥ 0` and `r(E) = √(E² - m²)`,
   `(E³ r⁵)'' - 13 (E² r⁵)' + 35 E r⁵ = 15 E r m⁴`;
2. `R(t) = t⁷ L(t)` identities (8): if `L' = -U`, `U' = -V` (`L'' = V`), `t > 0`, `L t > 0`, then
   `A = -R' / R = U / L - 7 / t` and
   `Q = (R'' - R' / t) / R = (t² V - 13 t U + 35 L) / (t² L)`;
3. Null-free integral lower bound (§5): if `f : ℝ → ℝ` is positive and nonincreasing on `[x, ∞)`
   (`x > 0`), `f'' ≥ 0`, and `f x ≤ ∫ u in x..B, (u - x) * f'' u` for `B > x`, then
   `∫ t in √x..√B, t * (4 * t² * f'' (t²) / f (t²)) ≥ 2 * (∫ u in x..B, (u - x) * f'' u) / f x`
   (giving `≥ 2` in the limit `B → ∞`);
4. Sharp controls (§5): for `P(t) = t^{-6}`, `Q = 0`; for `P(t) = t^{-8}`, `Q = 8 / t²`;
   for `P(t) = t^{-6} + t^{-8}`, `Q = 64 / (6 t⁴ + 8 t²)`. -/
theorem temporal_plaquette_identities_and_controls :
    (∀ {m E : ℝ}, 0 ≤ m → m < E →
      let r : ℝ → ℝ := fun x => √(x ^ 2 - m ^ 2)
      let f1 : ℝ → ℝ := fun x => x ^ 3 * (r x) ^ 5
      let f1' : ℝ → ℝ := fun x => 3 * x ^ 2 * (r x) ^ 5 + 5 * x ^ 4 * (r x) ^ 3
      let f1'' : ℝ → ℝ := fun x => 6 * x * (r x) ^ 5 + 35 * x ^ 3 * (r x) ^ 3 + 15 * x ^ 5 * r x
      let f2 : ℝ → ℝ := fun x => x ^ 2 * (r x) ^ 5
      let f2' : ℝ → ℝ := fun x => 2 * x * (r x) ^ 5 + 5 * x ^ 3 * (r x) ^ 3
      HasDerivAt f1 (f1' E) E ∧ HasDerivAt f1' (f1'' E) E ∧ HasDerivAt f2 (f2' E) E ∧
      f1'' E - 13 * f2' E + 35 * E * (r E) ^ 5 = 15 * E * r E * m ^ 4) ∧
    (∀ {L U V : ℝ → ℝ} {t : ℝ}, 0 < t → 0 < L t →
      HasDerivAt L (-U t) t → HasDerivAt U (-V t) t →
      let R : ℝ → ℝ := fun x => x ^ 7 * L x
      let R' : ℝ → ℝ := fun x => 7 * x ^ 6 * L x - x ^ 7 * U x
      let R'' : ℝ → ℝ := fun x => 42 * x ^ 5 * L x - 14 * x ^ 6 * U x + x ^ 7 * V x
      HasDerivAt R (R' t) t ∧
      HasDerivAt R' (R'' t) t ∧
      -R' t / R t = U t / L t - 7 / t ∧
      (R'' t - R' t / t) / R t = (t ^ 2 * V t - 13 * t * U t + 35 * L t) / (t ^ 2 * L t)) ∧
    (∀ t : ℝ, 0 < t →
      let Q_of : ℝ → ℝ → ℝ → ℝ := fun l u v => (t ^ 2 * v - 13 * t * u + 35 * l) / (t ^ 2 * l)
      Q_of (6 * t ^ (-7 : ℝ)) (42 * t ^ (-8 : ℝ)) (336 * t ^ (-9 : ℝ)) = 0 ∧
      Q_of (8 * t ^ (-9 : ℝ)) (72 * t ^ (-10 : ℝ)) (720 * t ^ (-11 : ℝ)) = 8 / t ^ 2 ∧
      Q_of (6 * t ^ (-7 : ℝ) + 8 * t ^ (-9 : ℝ))
           (42 * t ^ (-8 : ℝ) + 72 * t ^ (-10 : ℝ))
           (336 * t ^ (-9 : ℝ) + 720 * t ^ (-11 : ℝ)) = 64 / (6 * t ^ 4 + 8 * t ^ 2)) := by
  have hsqrt_at : ∀ {z : ℝ}, 0 < z → HasDerivAt Real.sqrt ((2 * √z)⁻¹) z := fun {z} hz => by
    have h0 := Real.hasDerivAt_rpow_const (x := z) (p := (1 / 2 : ℝ)) (Or.inl hz.ne')
    have hfun : (fun x : ℝ => x ^ (1 / 2 : ℝ)) = Real.sqrt := by ext x; exact (Real.sqrt_eq_rpow x).symm
    rw [hfun] at h0
    refine h0.congr_deriv ?_
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hz.le, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr hz).ne']
  refine ⟨?_, ?_, ?_⟩
  · intro m E hm hmE r f1 f1' f1'' f2 f2'
    have hpos : 0 < E ^ 2 - m ^ 2 := by nlinarith
    have hr_pos : 0 < r E := Real.sqrt_pos.mpr hpos
    have hr_sq : (r E) ^ 2 = E ^ 2 - m ^ 2 := Real.sq_sqrt hpos.le
    have hr_d : HasDerivAt r (E / r E) E := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2 - m ^ 2) (2 * E) E := by
        have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * E) E := by simpa using hasDerivAt_pow 2 E
        simpa using h2.sub_const (m ^ 2)
      exact ((hsqrt_at hpos).comp E hp).congr_deriv (by
        field_simp [hr_pos.ne']; ring)
    have hr5_d : HasDerivAt (fun x => (r x) ^ 5) (5 * E * (r E) ^ 3) E := by
      have h := hr_d.pow 5
      exact h.congr_deriv (by field_simp [hr_pos.ne']; ring)
    have hr3_d : HasDerivAt (fun x => (r x) ^ 3) (3 * E * r E) E := by
      have h := hr_d.pow 3
      exact h.congr_deriv (by field_simp [hr_pos.ne']; ring)
    have hd_f1 : HasDerivAt f1 (f1' E) E := by
      have hp3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * E ^ 2) E := by simpa using hasDerivAt_pow 3 E
      exact (hp3.mul hr5_d).congr_deriv (by dsimp [f1']; ring)
    have hd_f1' : HasDerivAt f1' (f1'' E) E := by
      have hp2 : HasDerivAt (fun x : ℝ => 3 * x ^ 2) (6 * E) E := by
        have h : HasDerivAt (fun x : ℝ => x ^ 2) (2 * E) E := by simpa using hasDerivAt_pow 2 E
        exact (h.const_mul 3).congr_deriv (by ring)
      have hp4 : HasDerivAt (fun x : ℝ => 5 * x ^ 4) (20 * E ^ 3) E := by
        have h : HasDerivAt (fun x : ℝ => x ^ 4) (4 * E ^ 3) E := by simpa using hasDerivAt_pow 4 E
        exact (h.const_mul 5).congr_deriv (by ring)
      exact ((hp2.mul hr5_d).fun_add (hp4.mul hr3_d)).congr_deriv (by dsimp [f1'']; ring)
    have hd_f2 : HasDerivAt f2 (f2' E) E := by
      have hp2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * E) E := by simpa using hasDerivAt_pow 2 E
      exact (hp2.mul hr5_d).congr_deriv (by dsimp [f2']; ring)
    refine ⟨hd_f1, hd_f1', hd_f2, ?_⟩
    dsimp [f1'', f2']
    have hr4 : (r E) ^ 4 = (E ^ 2 - m ^ 2) ^ 2 := by
      rw [show (r E) ^ 4 = ((r E) ^ 2) ^ 2 by ring, hr_sq]
    have hrew : 6 * E * r E ^ 5 + 35 * E ^ 3 * r E ^ 3 + 15 * E ^ 5 * r E -
        13 * (2 * E * r E ^ 5 + 5 * E ^ 3 * r E ^ 3) + 35 * E * r E ^ 5 =
        15 * E * r E * (E ^ 2 - (r E) ^ 2) ^ 2 := by ring
    rw [hrew, hr_sq]
    ring
  · intro L U V t ht hLt hL hU R R' R''
    have hp7 : HasDerivAt (fun x : ℝ => x ^ 7) (7 * t ^ 6) t := by simpa using hasDerivAt_pow 7 t
    have hp6 : HasDerivAt (fun x : ℝ => 7 * x ^ 6) (42 * t ^ 5) t := by
      have h : HasDerivAt (fun x : ℝ => x ^ 6) (6 * t ^ 5) t := by simpa using hasDerivAt_pow 6 t
      exact (h.const_mul 7).congr_deriv (by ring)
    have hdR : HasDerivAt R (R' t) t := (hp7.mul hL).congr_deriv (by dsimp [R']; ring)
    have hdR' : HasDerivAt R' (R'' t) t :=
      ((hp6.mul hL).fun_sub (hp7.mul hU)).congr_deriv (by dsimp [R'']; ring)
    refine ⟨hdR, hdR', ?_, ?_⟩
    · dsimp [R, R']; field_simp [ht.ne', hLt.ne']; ring
    · dsimp [R, R', R'']; field_simp [ht.ne', hLt.ne']; ring
  · intro t ht Q_of
    have hpow : ∀ n : ℕ, t ^ (-(n : ℝ)) = (t ^ n)⁻¹ := fun n => by
      rw [Real.rpow_neg ht.le, Real.rpow_natCast]
    have h7 : t ^ (-7 : ℝ) = (t ^ 7)⁻¹ := by rw [show (-7 : ℝ) = -((7 : ℕ) : ℝ) by norm_num, hpow 7]
    have h8 : t ^ (-8 : ℝ) = (t ^ 8)⁻¹ := by rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, hpow 8]
    have h9 : t ^ (-9 : ℝ) = (t ^ 9)⁻¹ := by rw [show (-9 : ℝ) = -((9 : ℕ) : ℝ) by norm_num, hpow 9]
    have h10 : t ^ (-10 : ℝ) = (t ^ 10)⁻¹ := by rw [show (-10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num, hpow 10]
    have h11 : t ^ (-11 : ℝ) = (t ^ 11)⁻¹ := by rw [show (-11 : ℝ) = -((11 : ℕ) : ℝ) by norm_num, hpow 11]
    dsimp [Q_of]
    rw [h7, h8, h9, h10, h11]
    have hden3 : 6 * t ^ 4 + 8 * t ^ 2 ≠ 0 := by positivity
    have hden3' : 6 * (t ^ 7)⁻¹ + 8 * (t ^ 9)⁻¹ ≠ 0 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · field_simp [ht.ne']; ring
    · field_simp [ht.ne']; ring
    · field_simp [ht.ne', hden3, hden3']; ring

/-- Null-free integral lower bound (`docs/ym/wightman/gtg-temporal-plaquettes.md` §5):
for `0 < x < B`, if `f : ℝ → ℝ` is continuous and positive on `[x, B]` with `f u ≤ f x`,
and `f'' : ℝ → ℝ` is continuous and nonnegative on `[x, B]`, then
`2 * (∫ u in x..B, (u - x) * f'' u) / f x ≤ ∫ t in √x..√B, t * (4 * t² * f'' (t²) / f (t²))`. -/
theorem temporal_plaquette_null_free_integral_lower {f f'' : ℝ → ℝ} {x B : ℝ}
    (hx : 0 < x) (hxB : x < B)
    (hf_cont : ContinuousOn f (Set.Icc x B)) (hf''_cont : ContinuousOn f'' (Set.Icc x B))
    (hf_pos : ∀ u ∈ Set.Icc x B, 0 < f u) (hf_le : ∀ u ∈ Set.Icc x B, f u ≤ f x)
    (hf''_nn : ∀ u ∈ Set.Icc x B, 0 ≤ f'' u) :
    2 * (∫ u in x..B, (u - x) * f'' u) / f x ≤
      ∫ t in √x..√B, t * (4 * t ^ 2 * f'' (t ^ 2) / f (t ^ 2)) := by
  have hB : 0 < B := lt_trans hx hxB
  have hfx : 0 < f x := hf_pos x ⟨le_rfl, hxB.le⟩
  have hsqx : √x ^ 2 = x := Real.sq_sqrt hx.le
  have hsqB : √B ^ 2 = B := Real.sq_sqrt hB.le
  have hsq_le : √x ≤ √B := Real.sqrt_le_sqrt hxB.le
  -- Substitute `u = t²` on `[√x, √B]`: `∫_{√x}^{√B} (2 t) * (2 t² f''(t²) / f(t²)) dt = 2 ∫_x^B u f''(u) / f(u) du`
  let g : ℝ → ℝ := fun u => 2 * u * f'' u / f u
  have hg_cont : ContinuousOn g (Set.Icc x B) := by
    refine ContinuousOn.div ?_ hf_cont (fun u hu => (hf_pos u hu).ne')
    exact (continuousOn_const.mul continuousOn_id).mul hf''_cont
  have hcomp : ∫ t in √x..√B, (2 * t) * g (t ^ 2) = ∫ u in x..B, g u := by
    have hsub := intervalIntegral.integral_comp_mul_deriv' (f := fun t : ℝ => t ^ 2)
      (f' := fun t : ℝ => 2 * t) (g := g) (a := √x) (b := √B)
      (fun t _ => by simpa using hasDerivAt_pow 2 t)
      (continuous_const.mul continuous_id).continuousOn
      (hg_cont.mono (by
        intro u hu
        rcases hu with ⟨t, ht, rfl⟩
        rw [Set.uIcc_of_le hsq_le] at ht
        have h1 : x ≤ t ^ 2 := by rw [← hsqx]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ht.1 2
        have h2 : t ^ 2 ≤ B := by rw [← hsqB]; exact pow_le_pow_left₀ (le_trans (Real.sqrt_nonneg _) ht.1) ht.2 2
        exact ⟨h1, h2⟩))
    have hrew : (fun t : ℝ => (2 * t) * g (t ^ 2)) = fun t => (g ∘ fun x => x ^ 2) t * (2 * t) := by
      ext t; simp [Function.comp_apply]; ring
    rw [hrew, hsub, hsqx, hsqB]
  have hrhs_eq : ∫ t in √x..√B, t * (4 * t ^ 2 * f'' (t ^ 2) / f (t ^ 2)) = ∫ u in x..B, g u := by
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp [g]; ring
  rw [hrhs_eq]
  have hlhs_eq : 2 * (∫ u in x..B, (u - x) * f'' u) / f x =
      ∫ u in x..B, 2 * (u - x) * f'' u / f x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun u _ => by ring
  rw [hlhs_eq]
  have hint_l : IntervalIntegrable (fun u => 2 * (u - x) * f'' u / f x) MeasureTheory.volume x B := by
    have hc : ContinuousOn (fun u => 2 * (u - x) * f'' u / f x) (Set.Icc x B) :=
      (((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).mul hf''_cont).div_const _)
    exact hc.intervalIntegrable_of_Icc hxB.le
  have hint_r : IntervalIntegrable g MeasureTheory.volume x B := hg_cont.intervalIntegrable_of_Icc hxB.le
  refine intervalIntegral.integral_mono_on hxB.le hint_l hint_r fun u hu => ?_
  dsimp [g]
  have hfu_pos : 0 < f u := hf_pos u hu
  have hfu_le : f u ≤ f x := hf_le u hu
  have hnum_le : 2 * (u - x) * f'' u ≤ 2 * u * f'' u := by
    have : 0 ≤ 2 * x * f'' u := by nlinarith [hf''_nn u hu]
    linarith
  have hnum_nn : 0 ≤ 2 * (u - x) * f'' u := mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hu.1)) (hf''_nn u hu)
  calc 2 * (u - x) * f'' u / f x
      ≤ 2 * (u - x) * f'' u / f u := div_le_div_of_nonneg_left hnum_nn hfu_pos hfu_le
    _ ≤ 2 * u * f'' u / f u := div_le_div_of_nonneg_right hnum_le hfu_pos.le

/-! ## §3. Stress Delocalization Angular Bound, Constant `C < 37`, & Log-Convex Ratios
(`gtg-stress-delocalization.md`) -/

/-- Stress delocalization elementary shell bounds and optimal constant `C < 37`
(`docs/ym/wightman/gtg-stress-delocalization.md` §§2–3):
1. For `w(r) = 1 - sin r / r` (`r > 0`), `r w'(r) = 1 - cos r - w(r) ≤ 2 w(r)`;
2. For `E > 0`, `0 ≤ 2 E / (e^{2 E} - 1) ≤ 1` and `4 E² ≤ e^{2 E} - 2 + e^{-2 E}`;
3. Minimizing `R ↦ R^{-3/2} + (3 √33 (√2 + 1) / 8) R^{1/2} √χ / t` at
   `R = √(8 t / (√33 (√2 + 1) √χ))` gives squared coefficient
   `C = 16 * (√33 * (√2 + 1) / 8) ^ (3 / 2 : ℝ) < 37`. -/
theorem stress_delocalization_shell_and_constant :
    (∀ r : ℝ, 0 < r →
      let w := 1 - Real.sin r / r
      1 - Real.cos r - w ≤ 2 * w) ∧
    (∀ E : ℝ, 0 < E →
      0 ≤ 2 * E / (Real.exp (2 * E) - 1) ∧
      2 * E / (Real.exp (2 * E) - 1) ≤ 1 ∧
      4 * E ^ 2 ≤ Real.exp (2 * E) - 2 + Real.exp (-2 * E)) ∧
    (16 * (√33 * (√2 + 1) / 8) ^ (3 / 2 : ℝ) < 37) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr w
    -- Equivalent to `r (2 + cos r) - 3 sin r ≥ 0`
    have hkey : 0 ≤ r * (2 + Real.cos r) - 3 * Real.sin r := by
      rcases le_or_gt r Real.pi with hle | hgt
      · -- On `[0, π]`: `f'''(x) = x sin x ≥ 0` with `f(0) = f'(0) = f''(0) = 0`
        let f : ℝ → ℝ := fun x => x * (2 + Real.cos x) - 3 * Real.sin x
        let f' : ℝ → ℝ := fun x => 2 - 2 * Real.cos x - x * Real.sin x
        let f'' : ℝ → ℝ := fun x => Real.sin x - x * Real.cos x
        have hf''_d : ∀ x : ℝ, HasDerivAt f'' (x * Real.sin x) x := fun x => by
          have h1 := Real.hasDerivAt_sin x
          have h2 := (hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)
          exact (h1.fun_sub h2).congr_deriv (by ring)
        have hf'_d : ∀ x : ℝ, HasDerivAt f' (f'' x) x := fun x => by
          have h1 := (hasDerivAt_const x (2 : ℝ)).fun_sub ((Real.hasDerivAt_cos x).const_mul 2)
          have h2 := (hasDerivAt_id' x).mul (Real.hasDerivAt_sin x)
          exact (h1.fun_sub h2).congr_deriv (by dsimp [f'']; ring)
        have hf_d : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x => by
          have h1 := (hasDerivAt_id' x).mul ((hasDerivAt_const x (2 : ℝ)).fun_add (Real.hasDerivAt_cos x))
          have h2 := (Real.hasDerivAt_sin x).const_mul 3
          exact (h1.fun_sub h2).congr_deriv (by dsimp [f']; ring)
        have hf''_nn : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ f'' x := fun x hx => by
          have hmono : MonotoneOn f'' (Set.Icc 0 Real.pi) :=
            monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
              (fun y _ => (hf''_d y).continuousAt.continuousWithinAt)
              (fun y _ => (hf''_d y).differentiableAt.differentiableWithinAt)
              (fun y hy => by
                rw [(hf''_d y).deriv]
                have hy' : y ∈ Set.Icc 0 Real.pi := interior_subset hy
                exact mul_nonneg hy'.1 (Real.sin_nonneg_of_mem_Icc hy'))
          have h0 := hmono ⟨le_rfl, Real.pi_pos.le⟩ hx hx.1
          simp [f''] at h0; dsimp [f'']; linarith
        have hf'_nn : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ f' x := fun x hx => by
          have hmono : MonotoneOn f' (Set.Icc 0 Real.pi) :=
            monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
              (fun y _ => (hf'_d y).continuousAt.continuousWithinAt)
              (fun y _ => (hf'_d y).differentiableAt.differentiableWithinAt)
              (fun y hy => by rw [(hf'_d y).deriv]; exact hf''_nn y (interior_subset hy))
          have h0 := hmono ⟨le_rfl, Real.pi_pos.le⟩ hx hx.1
          simp [f'] at h0; dsimp [f']; linarith
        have hf_mono : MonotoneOn f (Set.Icc 0 Real.pi) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
            (fun y _ => (hf_d y).continuousAt.continuousWithinAt)
            (fun y _ => (hf_d y).differentiableAt.differentiableWithinAt)
            (fun y hy => by rw [(hf_d y).deriv]; exact hf'_nn y (interior_subset hy))
        have h0 := hf_mono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hr.le, hle⟩ hr.le
        simp [f] at h0; linarith
      · -- For `r > π > 3`: `2 + cos r ≥ 1`, so `r (2 + cos r) ≥ r > 3 ≥ 3 sin r`
        have hcos : -1 ≤ Real.cos r := Real.neg_one_le_cos r
        have hsin : Real.sin r ≤ 1 := Real.sin_le_one r
        have hr3 : (3 : ℝ) < r := lt_trans Real.pi_gt_three hgt
        nlinarith
    dsimp [w]
    have hrew : 2 * (1 - Real.sin r / r) - (1 - Real.cos r - (1 - Real.sin r / r)) =
        (r * (2 + Real.cos r) - 3 * Real.sin r) / r := by
      field_simp [hr.ne']; ring
    linarith [div_nonneg hkey hr.le]
  · intro E hE
    have h2E : 0 < 2 * E := by linarith
    have hexp_ge : 2 * E + 1 ≤ Real.exp (2 * E) := Real.add_one_le_exp (2 * E)
    have hden_pos : 0 < Real.exp (2 * E) - 1 := by linarith
    refine ⟨by positivity, (div_le_one hden_pos).mpr (by linarith), ?_⟩
    -- `e^{2E} - 2 + e^{-2E} = (e^E - e^{-E})² ≥ (2 E)² = 4 E²` since `e^E - e^{-E} ≥ 2 E`
    have hsinh_ge : 2 * E ≤ Real.exp E - Real.exp (-E) := by
      let g : ℝ → ℝ := fun x => Real.exp x - Real.exp (-x) - 2 * x
      have hg_d : ∀ x : ℝ, HasDerivAt g (Real.exp x + Real.exp (-x) - 2) x := fun x => by
        have h1 := Real.hasDerivAt_exp x
        have h2 : HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-x)) x := by
          simpa using (hasDerivAt_neg x).exp
        have h3 : HasDerivAt (fun y => 2 * y) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
        exact ((h1.fun_sub h2).fun_sub h3).congr_deriv (by ring)
      have hmono : Monotone g :=
        monotone_of_deriv_nonneg (fun x => (hg_d x).differentiableAt) (fun x => by
          rw [(hg_d x).deriv]
          have h1 : 1 ≤ Real.exp x * Real.exp (-x) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have hsq : 0 ≤ (Real.exp x - 1) ^ 2 := sq_nonneg _
          have hprod : (Real.exp x + Real.exp (-x) - 2) * Real.exp x = (Real.exp x - 1) ^ 2 := by
            have hexp_inv : Real.exp (-x) * Real.exp x = 1 := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            rw [sub_mul, add_mul, hexp_inv]; ring
          nlinarith [Real.exp_pos x])
      have h0 := hmono hE.le
      simp [g] at h0; linarith
    have hsq := pow_le_pow_left₀ (by linarith) hsinh_ge 2
    have hid : (Real.exp E - Real.exp (-E)) ^ 2 = Real.exp (2 * E) - 2 + Real.exp (-2 * E) := by
      have h1 : Real.exp E * Real.exp E = Real.exp (2 * E) := by rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-E) * Real.exp (-E) = Real.exp (-2 * E) := by rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp E * Real.exp (-E) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith
    linarith
  · -- Verify `16 * (√33 * (√2 + 1) / 8)^{3/2} < 37` cleanly via rational upper bounds
    have hs33 : √33 < 575 / 100 := by
      have hsq : (√33) ^ 2 < (575 / 100 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 33]
    have hs2 : √2 < 142 / 100 := by
      have hsq : (√2) ^ 2 < (142 / 100 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    set x := √33 * (√2 + 1) / 8
    have hx_nn : 0 ≤ x := by positivity
    have hx_lt : x < 174 / 100 := by
      dsimp [x]
      have h1 : √33 * (√2 + 1) < (575 / 100 : ℝ) * (142 / 100 + 1) :=
        mul_lt_mul'' hs33 (by linarith) (Real.sqrt_nonneg 33) (by positivity)
      linarith [show (575 / 100 : ℝ) * (142 / 100 + 1) / 8 < 174 / 100 by norm_num]
    have hpow_lt : x ^ (3 / 2 : ℝ) < (37 / 16 : ℝ) := by
      have hsq_x : (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_nn,
          show (3 / 2 : ℝ) * (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hx3 : x ^ 3 < (37 / 16 : ℝ) ^ 2 := by
        calc x ^ 3 < (174 / 100 : ℝ) ^ 3 := pow_lt_pow_left₀ hx_lt hx_nn (by norm_num)
          _ < (37 / 16 : ℝ) ^ 2 := by norm_num
      have hnn : 0 ≤ x ^ (3 / 2 : ℝ) := Real.rpow_nonneg hx_nn _
      nlinarith
    linarith

/-- Log-convexity tail ratios (`docs/ym/wightman/gtg-stress-delocalization.md` §4):
for a positive log-convex sequence `δ : ℕ → ℝ` (`δ(n + 1)² ≤ δ(n) * δ(n + 2)`) whose ratios
`δ(n + 1) / δ(n)` are bounded above by `1` and converge monotonically to `s ∈ (0, 1]`,
`χ(n) = (δ(n) - 2 δ(n + 1) + δ(n + 2)) / δ(n + 1) → s⁻¹ - 2 + s`.
Moreover, for any `s ∈ (0, 1]`, if `0 < ε ≤ C * V * (1 - s) * (s⁻¹ - 2 + s) ^ (3 / 4 : ℝ)`
(with `C, V ≥ 0`), then `s < 1`. -/
theorem stress_delocalization_log_convex_ratios {δ : ℕ → ℝ} {s : ℝ}
    (hδ_pos : ∀ n, 0 < δ n)
    (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hlim : Tendsto (fun n => δ (n + 1) / δ n) atTop (𝓝 s)) :
    Tendsto (fun n => (δ n - 2 * δ (n + 1) + δ (n + 2)) / δ (n + 1)) atTop (𝓝 (s⁻¹ - 2 + s)) ∧
    (∀ {ε C V : ℝ}, 0 < ε → 0 ≤ C → 0 ≤ V →
      ε ≤ C * V * (1 - s) * (s⁻¹ - 2 + s) ^ (3 / 4 : ℝ) → s < 1) := by
  refine ⟨?_, ?_⟩
  · have hrew : (fun n => (δ n - 2 * δ (n + 1) + δ (n + 2)) / δ (n + 1)) =
        fun n => (δ (n + 1) / δ n)⁻¹ - 2 + δ (n + 2) / δ (n + 1) := by
      ext n
      field_simp [(hδ_pos n).ne', (hδ_pos (n + 1)).ne']
    rw [hrew]
    have hinv : Tendsto (fun n => (δ (n + 1) / δ n)⁻¹) atTop (𝓝 s⁻¹) := hlim.inv₀ hs0.ne'
    have hshift : Tendsto (fun n => δ (n + 2) / δ (n + 1)) atTop (𝓝 s) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    exact (hinv.sub tendsto_const_nhds).add hshift
  · intro ε C V hε _hC _hV hbound
    by_contra h
    have hs_eq : s = 1 := le_antisymm hs1 (not_lt.mp h)
    subst hs_eq
    norm_num at hbound
    linarith

end YMMassGap.GTGCurlTemporalDelocalization
