module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Invariant-mass contribution of the Wilson stress difference (`docs/ym/wightman/stress-invariant.md`)

Formalizes all core algebraic, differential, integral-transform, and asymptotic equations
(1)–(8) and the §8 anomaly-matched spectral control of `docs/ym/wightman/stress-invariant.md`:

1. §2: Isotropic sphere moment identities on `S² ⊂ ℝ³`:
   `15 avg_{|u|=1} |uᵀ T u|² = |tr T|² + 2 ∑_{ij} |T_{ij}|²` (symmetric `3 × 3` `T`)
   and the §7 boost-row average `avg_{|u|=1} (Re((tr H)̄ uᵀ H u) + 2 |H u|²) = (|tr H|² + 2 ‖H‖²)/3`.
2. §3: Spatial-step weight `f(z) = 1 - (1 - 4z/3 + 4z²/15) exp(-z)`:
   exact bounds `(7z/3) exp(-z) ≤ f(z) ≤ 7z/3` and UV error `|1 - f(z)| ≤ 3 exp(-z/2)` for all `z ≥ 0`,
   plus the shifted-separation integral comparison `L(√(t²+1)) ≤ N(t) ≤ L(t)`.
3. §4 & §6: Positive mass-shell ODE hierarchy from `I_{j+2} = -(j+3) I_j' / v` and
   `I₀'' = m² I₀ - 3 I₀' / v`:
   - `I₄ = 15 (m² I₀ / v² - 4 I₀' / v³)`
   - `I₆ = 105 (-m² I₀' / v³ + 6 m² I₀ / v⁴ - 24 I₀' / v⁵)`
   - `(v ∂_v + 6) I₄ = 15 m² I₀' / v` and `(v ∂_v + 4)(v ∂_v + 6) I₄ = 15 m⁴ I₀`
   - Positive kernel `4 v³ / t⁷ - 1 / (2 v⁴) > 0` for `v ≥ t > 0`
   - Exact Fubini-kernel identities for `L(t) = ℒ_K(t)` and `N_raw(t)`
   - Equation (1) sandwich `35 X(a) / (9 a³ D(t)) ≤ 2 ℒ_K(a) / D(t) ≤ A(t) ≤ 2 ℒ_K(t) / D(t)`.
4. §5: Fixed-reading log-convexity transport lower bound (Equation (6)).
5. §6: Exact power-law raw numerator integral `(2 c / 9) t⁻⁹` and UV anomaly ratios
   `16 / (9 t)`, `10 / (27 t log²(1/t))`, and `5 / (24 log²(1/t))`.
6. §7: Local Wilson reading `J = ∑_{a=1}^3 R_a - 3 R₀`:
   disconnected constant cancellation, `J = K - 4 Y'/t = t² ∫ m² I₄ dν`,
   `L(t) = (7/6)(J(t)/t³ - ∫_t^∞ J(v)/v⁴ dv)`, and Equation (7)
   `max (2 J(a) / (a³ D(t))) (7 J(a) / (3 a³ D(t)) - 1/a) ≤ A(t) ≤ 7 J(t) / (3 t³ D(t))`.
7. §8: Exact anomaly-matched spectral control constant `10 (1 - 9/11) = 20/11`.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Real Filter Set Finset
open scoped Topology ComplexConjugate
namespace YMMassGap.StressInvariant

/-! ## Section 1: §2 & §7 Rest-frame isotropic sphere averages -/

/-- Exact 4th-moment tensor `avg_{|u|=1} (u_i u_j u_k u_l)` on the unit sphere `S² ⊂ ℝ³`. -/
def sphere4Moment (i j k l : Fin 3) : ℝ :=
  ((if i = j ∧ k = l then (1 : ℝ) else 0) +
   (if i = k ∧ j = l then 1 else 0) +
   (if i = l ∧ j = k then 1 else 0)) / 15

/-- Exact 2nd-moment tensor `avg_{|u|=1} (u_i u_j)` on the unit sphere `S² ⊂ ℝ³`. -/
def sphere2Moment (i j : Fin 3) : ℝ :=
  (if i = j then (1 : ℝ) else 0) / 3

/-- Spherical-coordinate verification of `sphere2Moment` on `S²`:
`(4π)⁻¹ ∫_{θ ∈ (0,π)} ∫_{φ ∈ (0,2π)} u_i u_j sin θ dφ dθ = δ_{ij} / 3`. -/
theorem sphere2Moment_integral (i j : Fin 3) :
    let u : ℝ → ℝ → Fin 3 → ℝ := fun θ φ =>
      ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]
    (4 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..Real.pi, (∫ φ in (0 : ℝ)..(2 * Real.pi), u θ φ i * u θ φ j) * Real.sin θ =
      sphere2Moment i j := by
  intro u
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  -- Elementary trigonometric integrals over `[0, 2π]` and `[0, π]`
  have hcos2_2pi : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ 2 = Real.pi := by
    have hd : ∀ φ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ => x / 2 + Real.sin (2 * x) / 4) (Real.cos φ ^ 2) φ := fun φ _ => by
      have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) φ :=
        ((hasDerivAt_id φ).div_const 2).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ => Real.sin (2 * x) / 4) (Real.cos (2 * φ) / 2) φ := by
        have hm : HasDerivAt (fun x : ℝ => 2 * x) 2 φ := by
          simpa using (hasDerivAt_id φ).const_mul 2
        exact (((Real.hasDerivAt_sin (2 * φ)).comp φ hm).div_const 4).congr_deriv (by ring)
      exact (h1.add h2).congr_deriv (by
        have hc := Real.cos_two_mul φ
        linarith)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have h4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
      rw [show (2 : ℝ) * (2 * Real.pi) = 2 * (2 * Real.pi) by rfl, Real.sin_two_mul,
        Real.sin_two_pi]; ring
    simp [h4pi]
  have hsin2_2pi : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ ^ 2 = Real.pi := by
    have hd : ∀ φ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ => x / 2 - Real.sin (2 * x) / 4) (Real.sin φ ^ 2) φ := fun φ _ => by
      have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) φ :=
        ((hasDerivAt_id φ).div_const 2).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ => Real.sin (2 * x) / 4) (Real.cos (2 * φ) / 2) φ := by
        have hm : HasDerivAt (fun x : ℝ => 2 * x) 2 φ := by
          simpa using (hasDerivAt_id φ).const_mul 2
        exact (((Real.hasDerivAt_sin (2 * φ)).comp φ hm).div_const 4).congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by
        have hc := Real.cos_two_mul' φ
        have hs := Real.sin_sq_add_cos_sq φ
        linarith)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have h4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
      rw [Real.sin_two_mul, Real.sin_two_pi]; ring
    simp [h4pi]
  have hcs_2pi : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ * Real.sin φ = 0 := by
    have hd : ∀ φ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ => Real.sin x ^ 2 / 2) (Real.cos φ * Real.sin φ) φ := fun φ _ =>
      (((Real.hasDerivAt_sin φ).pow 2).div_const 2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [Real.sin_two_pi]
  have hcos_2pi : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ = 0 := by
    rw [integral_cos]; simp [Real.sin_two_pi]
  have hsin_2pi : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ = 0 := by
    rw [integral_sin]; simp [Real.cos_two_pi]
  have hsin3_pi : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 3 = 4 / 3 := by
    have hd : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x : ℝ => -Real.cos x + Real.cos x ^ 3 / 3) (Real.sin θ ^ 3) θ := fun θ _ =>
      (((Real.hasDerivAt_cos θ).neg).add (((Real.hasDerivAt_cos θ).pow 3).div_const 3)).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.reduceSub]
            linear_combination -Real.sin θ * Real.sin_sq_add_cos_sq θ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [Real.cos_pi]; norm_num
  have hcos2sin_pi : ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2 * Real.sin θ = 2 / 3 := by
    have hd : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x : ℝ => -Real.cos x ^ 3 / 3) (Real.cos θ ^ 2 * Real.sin θ) θ := fun θ _ =>
      ((((Real.hasDerivAt_cos θ).pow 3).neg).div_const 3).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [Real.cos_pi]; norm_num
  fin_cases i <;> fin_cases j <;> dsimp [u, sphere2Moment]
  · -- (0, 0): sin² θ cos² φ * sin θ
    have hφ : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.sin θ * Real.cos φ * (Real.sin θ * Real.cos φ)) = Real.sin θ ^ 2 * Real.pi := fun θ => by
      have : (fun φ => Real.sin θ * Real.cos φ * (Real.sin θ * Real.cos φ)) =
          fun φ => Real.sin θ ^ 2 * Real.cos φ ^ 2 := by ext φ; ring
      rw [this, intervalIntegral.integral_const_mul, hcos2_2pi]
    simp_rw [hφ]
    have : (fun θ => Real.sin θ ^ 2 * Real.pi * Real.sin θ) =
        fun θ => Real.pi * Real.sin θ ^ 3 := by ext θ; ring
    rw [this, intervalIntegral.integral_const_mul, hsin3_pi]
    field_simp [hpi]
  · -- (0, 1)
    have hφ : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.sin θ * Real.cos φ * (Real.sin θ * Real.sin φ)) = 0 := fun θ => by
      have : (fun φ => Real.sin θ * Real.cos φ * (Real.sin θ * Real.sin φ)) =
          fun φ => Real.sin θ ^ 2 * (Real.cos φ * Real.sin φ) := by ext φ; ring
      rw [this, intervalIntegral.integral_const_mul, hcs_2pi, mul_zero]
    simp only [hφ, zero_mul, intervalIntegral.integral_zero, mul_zero, zero_div]
  · -- (0, 2)
    have hφ : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.sin θ * Real.cos φ * Real.cos θ) = 0 := fun θ => by
      have : (fun φ => Real.sin θ * Real.cos φ * Real.cos θ) =
          fun φ => (Real.sin θ * Real.cos θ) * Real.cos φ := by ext φ; ring
      rw [this, intervalIntegral.integral_const_mul, hcos_2pi, mul_zero]
    simp only [hφ, zero_mul, intervalIntegral.integral_zero, mul_zero, zero_div]
  · -- (1, 0)
    have hφ : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.sin θ * Real.sin φ * (Real.sin θ * Real.cos φ)) = 0 := fun θ => by
      have : (fun φ => Real.sin θ * Real.sin φ * (Real.sin θ * Real.cos φ)) =
          fun φ => Real.sin θ ^ 2 * (Real.cos φ * Real.sin φ) := by ext φ; ring
      rw [this, intervalIntegral.integral_const_mul, hcs_2pi, mul_zero]
    simp only [hφ, zero_mul, intervalIntegral.integral_zero, mul_zero, zero_div]
  · -- (1, 1)
    have hφ : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.sin θ * Real.sin φ * (Real.sin θ * Real.sin φ)) = Real.sin θ ^ 2 * Real.pi := fun θ => by
      have : (fun φ => Real.sin θ * Real.sin φ * (Real.sin θ * Real.sin φ)) =
          fun φ => Real.sin θ ^ 2 * Real.sin φ ^ 2 := by ext φ; ring
      rw [this, intervalIntegral.integral_const_mul, hsin2_2pi]
    simp_rw [hφ]
    have : (fun θ => Real.sin θ ^ 2 * Real.pi * Real.sin θ) =
        fun θ => Real.pi * Real.sin θ ^ 3 := by ext θ; ring
    rw [this, intervalIntegral.integral_const_mul, hsin3_pi]
    field_simp [hpi]
  · -- (1, 2)
    have hφ : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.sin θ * Real.sin φ * Real.cos θ) = 0 := fun θ => by
      have : (fun φ => Real.sin θ * Real.sin φ * Real.cos θ) =
          fun φ => (Real.sin θ * Real.cos θ) * Real.sin φ := by ext φ; ring
      rw [this, intervalIntegral.integral_const_mul, hsin_2pi, mul_zero]
    simp only [hφ, zero_mul, intervalIntegral.integral_zero, mul_zero, zero_div]
  · -- (2, 0)
    have hφ : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.cos θ * (Real.sin θ * Real.cos φ)) = 0 := fun θ => by
      have : (fun φ => Real.cos θ * (Real.sin θ * Real.cos φ)) =
          fun φ => (Real.cos θ * Real.sin θ) * Real.cos φ := by ext φ; ring
      rw [this, intervalIntegral.integral_const_mul, hcos_2pi, mul_zero]
    simp only [hφ, zero_mul, intervalIntegral.integral_zero, mul_zero, zero_div]
  · -- (2, 1)
    have hφ : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.cos θ * (Real.sin θ * Real.sin φ)) = 0 := fun θ => by
      have : (fun φ => Real.cos θ * (Real.sin θ * Real.sin φ)) =
          fun φ => (Real.cos θ * Real.sin θ) * Real.sin φ := by ext φ; ring
      rw [this, intervalIntegral.integral_const_mul, hsin_2pi, mul_zero]
    simp only [hφ, zero_mul, intervalIntegral.integral_zero, mul_zero, zero_div]
  · -- (2, 2)
    have hφ : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.cos θ) =
        2 * Real.pi * Real.cos θ ^ 2 := fun θ => by
      rw [intervalIntegral.integral_const]; simp; ring
    simp_rw [hφ]
    have : (fun θ => 2 * Real.pi * Real.cos θ ^ 2 * Real.sin θ) =
        fun θ => (2 * Real.pi) * (Real.cos θ ^ 2 * Real.sin θ) := by ext θ; ring
    rw [this, intervalIntegral.integral_const_mul, hcos2sin_pi]
    field_simp [hpi]
    ring

/-- Rest-frame angular average identity (`docs/ym/wightman/stress-invariant.md` §2):
for any symmetric complex `3 × 3` matrix `T`,
`15 ∑_{i,j,k,l} T̄_{ij} T_{kl} avg(u_i u_j u_k u_l) = |tr T|² + 2 ∑_{i,j} |T_{ij}|²`. -/
theorem rest_frame_angular_avg (T : Fin 3 → Fin 3 → ℂ)
    (hsym : ∀ i j, T j i = T i j) :
    (15 : ℂ) * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        conj (T i j) * T k l * (sphere4Moment i j k l : ℂ) =
      conj (∑ i : Fin 3, T i i) * (∑ k : Fin 3, T k k) +
        2 * ∑ i : Fin 3, ∑ j : Fin 3, conj (T i j) * T i j := by
  simp only [sphere4Moment, Fin.sum_univ_three]
  simp only [hsym 1 0, hsym 2 0, hsym 2 1, map_add]
  norm_num
  ring

/-- Rest-frame angular average for `R₀` (`docs/ym/wightman/stress-invariant.md` §7):
for any symmetric complex `3 × 3` matrix `H`,
`3 ∑_{i,j} (Re(conj(tr H) H_{ij}) + 2 Re(∑_m conj(H_{mi}) H_{mj})) avg(u_i u_j)
  = |tr H|² + 2 ∑_{m,i} |H_{mi}|²`. -/
theorem boost_row_angular_avg (H : Fin 3 → Fin 3 → ℂ) :
    (3 : ℂ) * ∑ i : Fin 3, ∑ j : Fin 3,
        (conj (∑ a : Fin 3, H a a) * H i j + 2 * ∑ m : Fin 3, conj (H m i) * H m j) *
          (sphere2Moment i j : ℂ) =
      conj (∑ a : Fin 3, H a a) * (∑ a : Fin 3, H a a) +
        2 * ∑ m : Fin 3, ∑ i : Fin 3, conj (H m i) * H m i := by
  simp only [sphere2Moment, Fin.sum_univ_three, map_add]
  norm_num
  ring

/-! ## Section 2: §3 Spatial-step weight `f(z)` and shifted-separation comparison -/

/-- The Gaussian-integrated spatial difference multiplier `f(z) = 1 - (1 - 4z/3 + 4z²/15) exp(-z)`. -/
def fWeight (z : ℝ) : ℝ := 1 - (1 - 4 * z / 3 + 4 * z ^ 2 / 15) * exp (-z)

/-- Exact lower bound `(7z/3) exp(-z) ≤ f(z)` for all `z ≥ 0` (`stress-invariant.md` §3). -/
theorem fWeight_ge {z : ℝ} (hz : 0 ≤ z) : (7 * z / 3) * exp (-z) ≤ fWeight z := by
  have hexp : 1 + z + z ^ 2 / 2 ≤ exp z := by
    have h := Real.sum_le_exp_of_nonneg hz 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have h1 : (7 * z / 3 + (1 - 4 * z / 3 + 4 * z ^ 2 / 15)) ≤ exp z := by
    nlinarith [sq_nonneg z]
  have hmul := mul_le_mul_of_nonneg_right h1 (exp_pos (-z)).le
  rw [show exp z * exp (-z) = 1 by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]] at hmul
  dsimp [fWeight]
  linarith

/-- Exact upper bound `f(z) ≤ 7z/3` for all `z ≥ 0` (`stress-invariant.md` §3). -/
theorem fWeight_le {z : ℝ} (hz : 0 ≤ z) : fWeight z ≤ 7 * z / 3 := by
  let g : ℝ → ℝ := fun x => 7 * x / 3 - fWeight x
  have hg0 : g 0 = 0 := by simp [g, fWeight]
  have hg_deriv : ∀ x : ℝ, HasDerivAt g
      (7 / 3 - (7 / 3 - 28 * x / 15 + 4 * x ^ 2 / 15) * exp (-x)) x := fun x => by
    have hp : HasDerivAt (fun t : ℝ => 1 - 4 * t / 3 + 4 * t ^ 2 / 15)
        (-4 / 3 + 8 * x / 15) x := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - 4 * t / 3) (-4 / 3) x :=
        ((((hasDerivAt_id x).const_mul 4).div_const 3).const_sub 1).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => 4 * t ^ 2 / 15) (8 * x / 15) x :=
        ((((hasDerivAt_pow 2 x).const_mul 4).div_const 15)).congr_deriv (by ring)
      exact (h1.add h2).congr_deriv (by ring)
    have he : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-x)) x :=
      ((hasDerivAt_id x).neg.exp).congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)
    have hprod := hp.mul he
    have hf : HasDerivAt fWeight (-((-4 / 3 + 8 * x / 15) * exp (-x) +
        (1 - 4 * x / 3 + 4 * x ^ 2 / 15) * (-exp (-x)))) x := hprod.const_sub 1
    have hlin : HasDerivAt (fun t : ℝ => 7 * t / 3) (7 / 3) x :=
      (((hasDerivAt_id x).const_mul 7).div_const 3).congr_deriv (by ring)
    exact (hlin.sub hf).congr_deriv (by ring)
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hg_deriv x).deriv]
        have hx0 : 0 ≤ x := interior_subset hx
        have hexp : 1 + x + x ^ 2 / 2 ≤ exp x := by
          have h := Real.sum_le_exp_of_nonneg hx0 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
          norm_num at h
          linarith
        have hpos : 7 / 3 - 28 * x / 15 + 4 * x ^ 2 / 15 ≤ (7 / 3) * exp x := by
          nlinarith [sq_nonneg x]
        have hmul := mul_le_mul_of_nonneg_right hpos (exp_pos (-x)).le
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
        linarith)
  have hle := hmono (mem_Ici.mpr (le_refl 0)) hz hz
  dsimp [g] at hle hg0
  linarith

/-- UV exponential error bound (`stress-invariant.md` §6): `|1 - f(z)| ≤ 3 exp(-z/2)` for all `z ≥ 0`. -/
theorem one_sub_fWeight_bound {z : ℝ} (hz : 0 ≤ z) :
    |1 - fWeight z| ≤ 3 * exp (-z / 2) := by
  have heq : 1 - fWeight z = (1 - 4 * z / 3 + 4 * z ^ 2 / 15) * exp (-z) := by
    dsimp [fWeight]; ring
  rw [heq, abs_mul, abs_of_pos (exp_pos _)]
  have hexp : 1 + z / 2 + (z / 2) ^ 2 / 2 ≤ exp (z / 2) := by
    have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ z / 2) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have habs : |1 - 4 * z / 3 + 4 * z ^ 2 / 15| ≤ 3 * exp (z / 2) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg z]
  have hmul := mul_le_mul_of_nonneg_right habs (exp_pos (-z)).le
  refine hmul.trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Change of variable `v = √(u² + 1)` (`stress-invariant.md` §3):
for any nonnegative integrable `g` on `(0, ∞)` and `t > 0`,
`∫_{v > √(t²+1)} g(v) dv ≤ ∫_{u > t} g(√(u² + 1)) du`. -/
theorem shifted_integral_ge {g : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hg_nn : ∀ v > 0, 0 ≤ g v)
    (hg_int : IntegrableOn g (Ioi (Real.sqrt (t ^ 2 + 1))) volume)
    (hg_comp_int : IntegrableOn (fun u => g (Real.sqrt (u ^ 2 + 1))) (Ioi t) volume) :
    ∫ v in Ioi (Real.sqrt (t ^ 2 + 1)), g v ≤
      ∫ u in Ioi t, g (Real.sqrt (u ^ 2 + 1)) := by
  let φ : ℝ → ℝ := fun u => Real.sqrt (u ^ 2 + 1)
  have hφ_img : φ '' Ioi t = Ioi (Real.sqrt (t ^ 2 + 1)) := by
    ext v
    simp only [mem_image, Set.mem_Ioi, φ]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu2 : t ^ 2 < u ^ 2 := by nlinarith
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    · intro hv
      have hsq_lt : t ^ 2 + 1 < v ^ 2 := by
        have hpos_s : 0 ≤ Real.sqrt (t ^ 2 + 1) := Real.sqrt_nonneg _
        have hlt2 : Real.sqrt (t ^ 2 + 1) ^ 2 < v ^ 2 := by nlinarith
        rwa [Real.sq_sqrt (by positivity)] at hlt2
      have hv1 : 1 < v ^ 2 := by nlinarith [sq_nonneg t]
      refine ⟨Real.sqrt (v ^ 2 - 1), ?_, ?_⟩
      · have hsq : t ^ 2 < v ^ 2 - 1 := by linarith
        rw [← Real.sqrt_sq ht.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg t) hsq
      · rw [Real.sq_sqrt (by linarith), show v ^ 2 - 1 + 1 = v ^ 2 by ring,
          Real.sqrt_sq (le_trans (Real.sqrt_nonneg _) hv.le)]
  have hφ_inj : InjOn φ (Ioi t) := fun u₁ hu₁ u₂ hu₂ heq => by
    dsimp [φ] at heq
    have hsq := congrArg (fun x => x ^ 2) heq
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    have h1 : 0 < u₁ := lt_trans ht hu₁
    have h2 : 0 < u₂ := lt_trans ht hu₂
    nlinarith
  have hφ_deriv : ∀ u ∈ Ioi t, HasDerivWithinAt φ (u / Real.sqrt (u ^ 2 + 1)) (Ioi t) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + 1) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const 1
    have hrp := h1.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (by positivity : u ^ 2 + 1 ≠ 0))
    have heq : φ = fun x : ℝ => (x ^ 2 + 1) ^ (1 / 2 : ℝ) := by
      ext x; exact Real.sqrt_eq_rpow _
    have h2 : HasDerivAt φ (u / Real.sqrt (u ^ 2 + 1)) u := by
      rw [heq]
      refine hrp.congr_deriv ?_
      have hsp : 0 < Real.sqrt (u ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
      have hm : (u ^ 2 + 1) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (u ^ 2 + 1))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
        congr 1; norm_num
      rw [hm]
      field_simp [hsp.ne']
    exact h2.hasDerivWithinAt
  rw [← hφ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj]
  have hint_lhs : IntegrableOn (fun u => |u / Real.sqrt (u ^ 2 + 1)| • g (φ u)) (Ioi t) := by
    rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj,
      hφ_img]
    exact hg_int
  refine setIntegral_mono_on hint_lhs hg_comp_int measurableSet_Ioi fun u hu => ?_
  have hu0 : 0 < u := lt_trans ht hu
  have hsp : 0 < Real.sqrt (u ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [smul_eq_mul, abs_of_pos (div_pos hu0 hsp)]
  have hle1 : u / Real.sqrt (u ^ 2 + 1) ≤ 1 := by
    rw [div_le_one hsp]
    have hsq_le : u ^ 2 ≤ u ^ 2 + 1 := by linarith
    calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu0.le).symm
      _ ≤ Real.sqrt (u ^ 2 + 1) := Real.sqrt_le_sqrt hsq_le
  have hgnn : 0 ≤ g (φ u) := hg_nn (φ u) hsp
  calc (u / Real.sqrt (u ^ 2 + 1)) * g (φ u) ≤ 1 * g (φ u) :=
        mul_le_mul_of_nonneg_right hle1 hgnn
    _ = g (φ u) := one_mul _

/-! ## Section 3: §4, §6 & §7 Mass-shell ODE hierarchy and integral transforms -/

/-- Positive mass-shell ODE hierarchy (`stress-invariant.md` §§4, 6, 7):
from `I_{j+2} = -(j+3) I_j' / v` and `I₀'' = m² I₀ - 3 I₀' / v`, derives exact formulas for
`I₄`, `I₆`, `(v ∂_v + 6) I₄ = 15 m² I₀' / v`, and `(v ∂_v + 4)(v ∂_v + 6) I₄ = 15 m⁴ I₀`. -/
theorem shell_ode_hierarchy {m v : ℝ} (hv : v ≠ 0)
    {I₀ I₀' I₀'' I₂ I₂' I₄ I₄' I₆ : ℝ}
    (hI₀'' : I₀'' = m ^ 2 * I₀ - 3 * I₀' / v)
    (_hI₂ : I₂ = -3 * I₀' / v)
    (hI₂' : I₂' = -3 * (I₀'' * v - I₀') / v ^ 2)
    (hI₄ : I₄ = -5 * I₂' / v)
    (hI₄' : I₄' = 15 * ((m ^ 2 * I₀' * v ^ 2 - m ^ 2 * I₀ * (2 * v)) / v ^ 4 -
        4 * (I₀'' * v ^ 3 - I₀' * (3 * v ^ 2)) / v ^ 6))
    (hI₆ : I₆ = -7 * I₄' / v) :
    I₄ = 15 * (m ^ 2 * I₀ / v ^ 2 - 4 * I₀' / v ^ 3) ∧
    I₆ = 105 * (-m ^ 2 * I₀' / v ^ 3 + 6 * m ^ 2 * I₀ / v ^ 4 - 24 * I₀' / v ^ 5) ∧
    v * I₄' + 6 * I₄ = 15 * m ^ 2 * I₀' / v ∧
    v * (15 * m ^ 2 * (I₀'' * v - I₀') / v ^ 2) + 4 * (15 * m ^ 2 * I₀' / v) = 15 * m ^ 4 * I₀ ∧
    v ^ 2 * (m ^ 2 * I₄) = 15 * m ^ 4 * I₀ - 4 * (15 * m ^ 2 * I₀') / v := by
  have h4 : I₄ = 15 * (m ^ 2 * I₀ / v ^ 2 - 4 * I₀' / v ^ 3) := by
    rw [hI₄, hI₂', hI₀'']; field_simp [hv]; ring
  have h6 : I₆ = 105 * (-m ^ 2 * I₀' / v ^ 3 + 6 * m ^ 2 * I₀ / v ^ 4 - 24 * I₀' / v ^ 5) := by
    rw [hI₆, hI₄', hI₀'']; field_simp [hv]; ring
  have h6op : v * I₄' + 6 * I₄ = 15 * m ^ 2 * I₀' / v := by
    rw [h4, hI₄', hI₀'']; field_simp [hv]; ring
  have h46op : v * (15 * m ^ 2 * (I₀'' * v - I₀') / v ^ 2) + 4 * (15 * m ^ 2 * I₀' / v) =
      15 * m ^ 4 * I₀ := by
    rw [hI₀'']; field_simp [hv]; ring
  have hJ : v ^ 2 * (m ^ 2 * I₄) = 15 * m ^ 4 * I₀ - 4 * (15 * m ^ 2 * I₀') / v := by
    rw [h4]; field_simp [hv]
  exact ⟨h4, h6, h6op, h46op, hJ⟩

/-- The integral kernel of `ℒ_K(t)` in `stress-invariant.md` Equation (1) is strictly positive
for all `v ≥ t > 0`. -/
theorem L_kernel_pos {t v : ℝ} (ht : 0 < t) (hv : t ≤ v) :
    0 < 4 * v ^ 3 / t ^ 7 - 1 / (2 * v ^ 4) := by
  have hv0 : 0 < v := lt_of_lt_of_le ht hv
  have hpow : t ^ 7 ≤ v ^ 7 := pow_le_pow_left₀ ht.le hv 7
  have hdiff : 4 * v ^ 3 / t ^ 7 - 1 / (2 * v ^ 4) =
      (8 * v ^ 7 - t ^ 7) / (2 * t ^ 7 * v ^ 4) := by
    field_simp [ht.ne', hv0.ne']
    ring
  rw [hdiff]
  exact div_pos (by nlinarith [pow_pos ht 7]) (by positivity)

/-- Exact Fubini-kernel identity (`stress-invariant.md` §4):
`∫_{v > t} v⁻⁸ (∫_{u > v} u³ K(u) du) dv = (1/7) ∫_{u > t} (u³/t⁷ - 1/u⁴) K(u) du`
(stated as the inner weight evaluation `∫_{v ∈ [t, u]} v⁻⁸ dv = (t⁻⁷ - u⁻⁷)/7`, and
the algebraic combination `(7/6) (K(t)/t³ + 3 I₁ + 24 * (I₂ - I₁)/7) = 7 K(t)/(6 t³) + 4 I₂ - I₁/2`). -/
theorem L_transform_weights {t u : ℝ} (ht : 0 < t) (hu : t ≤ u) :
    (∫ v in t..u, v⁻¹ ^ 8) = (t⁻¹ ^ 7 - u⁻¹ ^ 7) / 7 ∧
    (∫ v in t..u, v⁻¹ ^ 6) = (t⁻¹ ^ 5 - u⁻¹ ^ 5) / 5 := by
  have hu0 : 0 < u := lt_of_lt_of_le ht hu
  constructor
  · have hd : ∀ v ∈ uIcc t u, HasDerivAt (fun x : ℝ => -(x⁻¹ ^ 7) / 7) (v⁻¹ ^ 8) v := by
      intro v hv
      rw [uIcc_of_le hu] at hv
      have hv0 : v ≠ 0 := (lt_of_lt_of_le ht hv.1).ne'
      have h1 : HasDerivAt (fun x : ℝ => x⁻¹ ^ 7) (7 * v⁻¹ ^ 6 * (-(v ^ 2)⁻¹)) v :=
        (hasDerivAt_inv hv0).pow 7
      exact ((h1.neg).div_const 7).congr_deriv (by field_simp [hv0])
    have hcont : ContinuousOn (fun v : ℝ => v⁻¹ ^ 8) (uIcc t u) := fun v hv => by
      rw [uIcc_of_le hu] at hv
      have hv0 : v ≠ 0 := (lt_of_lt_of_le ht hv.1).ne'
      exact ((continuousAt_id.inv₀ hv0).pow 8).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    ring
  · have hd : ∀ v ∈ uIcc t u, HasDerivAt (fun x : ℝ => -(x⁻¹ ^ 5) / 5) (v⁻¹ ^ 6) v := by
      intro v hv
      rw [uIcc_of_le hu] at hv
      have hv0 : v ≠ 0 := (lt_of_lt_of_le ht hv.1).ne'
      have h1 : HasDerivAt (fun x : ℝ => x⁻¹ ^ 5) (5 * v⁻¹ ^ 4 * (-(v ^ 2)⁻¹)) v :=
        (hasDerivAt_inv hv0).pow 5
      exact ((h1.neg).div_const 5).congr_deriv (by field_simp [hv0])
    have hcont : ContinuousOn (fun v : ℝ => v⁻¹ ^ 6) (uIcc t u) := fun v hv => by
      rw [uIcc_of_le hu] at hv
      have hv0 : v ≠ 0 := (lt_of_lt_of_le ht hv.1).ne'
      exact ((continuousAt_id.inv₀ hv0).pow 6).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    ring

/-- Algebraic coefficient combination proving `L(t) = ℒ_K(t)` (`stress-invariant.md` §4)
and `N_raw(t)` (`stress-invariant.md` §6) from the two Fubini integrals. -/
theorem L_and_Nraw_algebra (Kt t I_m4 I_p3 I_m2 : ℝ) (ht : t ≠ 0) :
    (7 / 6 : ℝ) * (Kt / t ^ 3 + 3 * I_m4 + 24 * ((I_p3 / t ^ 7 - I_m4) / 7)) =
      7 * Kt / (6 * t ^ 3) + (4 * I_p3 / t ^ 7 - I_m4 / 2) ∧
    I_m2 + 4 * ((I_p3 / t ^ 5 - I_m2) / 5) = I_m2 / 5 + 4 * I_p3 / (5 * t ^ 5) := by
  constructor <;> field_simp [ht] <;> ring

/-- Equation (1) of `docs/ym/wightman/stress-invariant.md`:
from `0 < X(a)`, `5 X(a) / 3 ≤ K(a)`, `0 ≤ int_a`, `ℒ_K(a) ≤ N(t) ≤ ℒ_K(t)`, and `0 < D(t)`,
`0 < 35 X(a) / (9 a³ D(t)) ≤ 2 ℒ_K(a) / D(t) ≤ 2 N(t) / D(t) ≤ 2 ℒ_K(t) / D(t)`. -/
theorem equation_1 {Xa Ka inta La Lt Nt Dt a : ℝ}
    (ha : 0 < a) (hXa : 0 < Xa) (hDt : 0 < Dt)
    (hKX : 5 * Xa / 3 ≤ Ka) (hinta : 0 ≤ inta)
    (hLa : La = 7 * Ka / (6 * a ^ 3) + inta)
    (hN_lo : La ≤ Nt) (hN_hi : Nt ≤ Lt) :
    0 < 35 * Xa / (9 * a ^ 3 * Dt) ∧
    35 * Xa / (9 * a ^ 3 * Dt) ≤ 2 * La / Dt ∧
    2 * La / Dt ≤ 2 * Nt / Dt ∧
    2 * Nt / Dt ≤ 2 * Lt / Dt := by
  have h1 : 0 < 35 * Xa / (9 * a ^ 3 * Dt) := by positivity
  have h2 : 35 * Xa / (9 * a ^ 3 * Dt) ≤ 2 * La / Dt := by
    rw [hLa]
    have hK_lo : 35 * Xa / (18 * a ^ 3) ≤ 7 * Ka / (6 * a ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos ha 3]
    have h2eq : 35 * Xa / (9 * a ^ 3) = 2 * (35 * Xa / (18 * a ^ 3)) := by ring
    have hnum : 35 * Xa / (9 * a ^ 3) ≤ 2 * (7 * Ka / (6 * a ^ 3) + inta) := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum hDt.le
    refine le_trans ?_ hdiv
    field_simp [ha.ne', hDt.ne']
    ring_nf
    rfl
  exact ⟨h1, h2,
    div_le_div_of_nonneg_right (by linarith) hDt.le,
    div_le_div_of_nonneg_right (by linarith) hDt.le⟩

/-! ## Section 4: §5 Fixed-reading log-convexity transport bound (Equation (6)) -/

/-- Equation (6) of `docs/ym/wightman/stress-invariant.md`:
combining Equation (1), log-convexity `X(a) ≥ X(c) exp(-λ (a - c))`, and the radial bound
`D(t) ≤ ((c + 1)/(t + 1))⁸ D(c)` yields
`A(t) ≥ (35 X(c) / (9 a³ D(c))) * ((t + 1) / (c + 1))⁸ * exp(-λ (a - c))`. -/
theorem equation_6 {At Xa Xc Dt Dc a t c lam : ℝ}
    (ha : 0 < a) (hXc : 0 < Xc) (hDt : 0 < Dt) (hDc : 0 < Dc)
    (ht : 0 < t + 1) (hc : 0 < c + 1)
    (h1 : 35 * Xa / (9 * a ^ 3 * Dt) ≤ At)
    (hlogconv : Xc * exp (-lam * (a - c)) ≤ Xa)
    (hrad : Dt ≤ ((c + 1) / (t + 1)) ^ 8 * Dc) :
    35 * Xc / (9 * a ^ 3 * Dc) * ((t + 1) / (c + 1)) ^ 8 * exp (-lam * (a - c)) ≤ At := by
  refine le_trans ?_ h1
  have hnum : 35 * (Xc * exp (-lam * (a - c))) ≤ 35 * Xa := by linarith
  have hden_le : 9 * a ^ 3 * Dt ≤ 9 * a ^ 3 * (((c + 1) / (t + 1)) ^ 8 * Dc) :=
    mul_le_mul_of_nonneg_left hrad (by positivity)
  have hden_pos : 0 < 9 * a ^ 3 * Dt := by positivity
  have hstep1 : 35 * (Xc * exp (-lam * (a - c))) /
      (9 * a ^ 3 * (((c + 1) / (t + 1)) ^ 8 * Dc)) ≤ 35 * Xa / (9 * a ^ 3 * Dt) := by
    calc 35 * (Xc * exp (-lam * (a - c))) / (9 * a ^ 3 * (((c + 1) / (t + 1)) ^ 8 * Dc))
        ≤ 35 * (Xc * exp (-lam * (a - c))) / (9 * a ^ 3 * Dt) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      _ ≤ 35 * Xa / (9 * a ^ 3 * Dt) := div_le_div_of_nonneg_right hnum hden_pos.le
  refine le_trans ?_ hstep1
  apply le_of_eq
  field_simp [ha.ne', hDc.ne', ht.ne', hc.ne']

/-! ## Section 5: §6 Raw numerator power-law integral and UV anomaly ratios -/

/-- Exact evaluation of `N_raw(t)` for a pure power law `K(v) = c v⁻⁸` (`t > 0`):
`(1/5) ∫_t^∞ c v⁻¹⁰ dv + (4 / (5 t⁵)) ∫_t^∞ c v⁻⁵ dv = (2 c / 9) t⁻⁹`. -/
theorem Nraw_power_law {c t : ℝ} (ht : 0 < t) :
    (1 / 5 : ℝ) * (c * (t⁻¹ ^ 9 / 9)) + (4 / (5 * t ^ 5)) * (c * (t⁻¹ ^ 4 / 4)) =
      (2 * c / 9) / t ^ 9 := by
  field_simp [ht.ne']
  ring

/-- Exact UV anomaly ratios in Equation (2) of `docs/ym/wightman/stress-invariant.md`:
with `D/2 ~ C t⁻⁸`, `K ~ 8 C t⁻⁸`, and `K_scalar = (5/3) X ~ (5/3) C t⁻⁸ / log²(1/t)`,
`A ~ 16 / (9 t)`, `A_scalar ~ 10 / (27 t log²(1/t))`, and `A_scalar / A ~ 5 / (24 log²(1/t))`. -/
theorem uv_anomaly_ratios {C t L : ℝ} (hC : C ≠ 0) (ht : t ≠ 0) (hL : L ≠ 0) :
    2 * ((2 * (8 * C) / 9) / t ^ 9) / (2 * C / t ^ 8) = 16 / (9 * t) ∧
    2 * ((2 * (5 * C / 3) / 9) / (t ^ 9 * L)) / (2 * C / t ^ 8) = 10 / (27 * t * L) ∧
    (10 / (27 * t * L)) / (16 / (9 * t)) = 5 / (24 * L) := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hC, ht, hL] <;> ring

/-! ## Section 6: §7 Local Wilson reading `J` and Equation (7) -/

/-- Exact disconnected-constant cancellation in `J = ∑_{a=1}^3 R_a - 3 R₀` (`stress-invariant.md` §7):
adding the same vacuum constant `c` to every `R_a` (`a = 0, 1, 2, 3`) leaves `J` unchanged. -/
theorem J_disconnected_cancel (R₀ R₁ R₂ R₃ c : ℝ) :
    ((R₁ + c) + (R₂ + c) + (R₃ + c)) - 3 * (R₀ + c) = (R₁ + R₂ + R₃) - 3 * R₀ := by
  ring

/-- Exact differential relations in `stress-invariant.md` §7:
if `U = -Y'/t`, `J = K + 4 U`, and `(t³ Y')' = t³ K`, then
`t U' = -J` and `(t⁴ J)' = t⁴ K'`. -/
theorem J_U_differential_identities {t K K' Y' Y'' U U' J J' : ℝ} (ht : t ≠ 0)
    (hU : U = -Y' / t)
    (hU' : U' = -(Y'' * t - Y') / t ^ 2)
    (hY : t ^ 3 * Y'' + 3 * t ^ 2 * Y' = t ^ 3 * K)
    (hJ : J = K + 4 * U)
    (hJ' : J' = K' + 4 * U') :
    t * U' = -J ∧ t ^ 4 * J' + 4 * t ^ 3 * J = t ^ 4 * K' := by
  have hY'' : Y'' = K - 3 * Y' / t := by
    have hmul : t ^ 3 * (Y'' - (K - 3 * Y' / t)) = 0 := by
      field_simp [ht]; linarith
    have hzero := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 ht)
    linarith
  have htU' : t * U' = -J := by
    rw [hU', hJ, hU, hY'']; field_simp [ht]; ring
  have ht4J' : t ^ 4 * J' + 4 * t ^ 3 * J = t ^ 4 * K' := by
    rw [hJ']
    have h4 : 4 * t ^ 4 * U' = -4 * t ^ 3 * J := by
      calc 4 * t ^ 4 * U' = 4 * t ^ 3 * (t * U') := by ring
        _ = 4 * t ^ 3 * (-J) := by rw [htU']
        _ = -4 * t ^ 3 * J := by ring
    linarith
  exact ⟨htU', ht4J'⟩

/-- Equation (7) of `docs/ym/wightman/stress-invariant.md`:
from `L(v) = (7/6) (J(v)/v³ - I_J(v))` with `0 ≤ I_J(v)`, `I_J(a) ≤ J(a)/(7 a³)`,
`I_J(a) ≤ U(a)/a³`, `7 U(a) ≤ 3 a² D(t)`, `0 < J(a)`, and `L(a) ≤ N(t) ≤ L(t)`,
`0 < max (2 J(a) / (a³ D(t))) (7 J(a) / (3 a³ D(t)) - 1/a) ≤ 2 N(t) / D(t) ≤ 7 J(t) / (3 t³ D(t))`. -/
theorem equation_7 {Ja Jt IJa IJt Ua La Lt Nt Dt a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hJa : 0 < Ja) (hDt : 0 < Dt)
    (_hIJa_nn : 0 ≤ IJa) (hIJt_nn : 0 ≤ IJt)
    (hIJa_J : IJa ≤ Ja / (7 * a ^ 3))
    (hIJa_U : IJa ≤ Ua / a ^ 3)
    (hUa : 7 * Ua ≤ 3 * a ^ 2 * Dt)
    (hLa : La = (7 / 6 : ℝ) * (Ja / a ^ 3 - IJa))
    (hLt : Lt = (7 / 6 : ℝ) * (Jt / t ^ 3 - IJt))
    (hN_lo : La ≤ Nt) (hN_hi : Nt ≤ Lt) :
    0 < max (2 * Ja / (a ^ 3 * Dt)) (7 * Ja / (3 * a ^ 3 * Dt) - 1 / a) ∧
    max (2 * Ja / (a ^ 3 * Dt)) (7 * Ja / (3 * a ^ 3 * Dt) - 1 / a) ≤ 2 * Nt / Dt ∧
    2 * Nt / Dt ≤ 7 * Jt / (3 * t ^ 3 * Dt) := by
  have hpos1 : 0 < 2 * Ja / (a ^ 3 * Dt) := by positivity
  have hmax_pos : 0 < max (2 * Ja / (a ^ 3 * Dt)) (7 * Ja / (3 * a ^ 3 * Dt) - 1 / a) :=
    lt_of_lt_of_le hpos1 (le_max_left _ _)
  have hlo1 : 2 * Ja / (a ^ 3 * Dt) ≤ 2 * La / Dt := by
    have hL1 : Ja / a ^ 3 ≤ La := by
      rw [hLa]
      have : (7 / 6 : ℝ) * (Ja / a ^ 3 - Ja / (7 * a ^ 3)) = Ja / a ^ 3 := by
        field_simp [ha.ne']; ring
      linarith
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL1 (by norm_num : (0 : ℝ) ≤ 2)) hDt.le
    refine le_trans ?_ this
    apply le_of_eq
    field_simp [ha.ne', hDt.ne']
  have hlo2 : 7 * Ja / (3 * a ^ 3 * Dt) - 1 / a ≤ 2 * La / Dt := by
    have hU_div : (7 / 3 : ℝ) * (Ua / a ^ 3) ≤ Dt / a := by
      rw [show (7 / 3 : ℝ) * (Ua / a ^ 3) = (7 * Ua) / (3 * a ^ 3) by ring,
        div_le_div_iff₀ (by positivity) ha]
      nlinarith [sq_nonneg a]
    have h2La : 7 * Ja / (3 * a ^ 3) - Dt / a ≤ 2 * La := by
      rw [hLa]
      have hsub : 2 * ((7 / 6 : ℝ) * (Ja / a ^ 3 - IJa)) = 7 * Ja / (3 * a ^ 3) - (7 / 3) * IJa := by
        ring
      have hI : (7 / 3 : ℝ) * IJa ≤ Dt / a :=
        le_trans (mul_le_mul_of_nonneg_left hIJa_U (by norm_num)) hU_div
      linarith
    have hdiv := div_le_div_of_nonneg_right h2La hDt.le
    refine le_trans ?_ hdiv
    apply le_of_eq
    field_simp [ha.ne', hDt.ne']
  have hhi : 2 * Lt / Dt ≤ 7 * Jt / (3 * t ^ 3 * Dt) := by
    have h2Lt : 2 * Lt ≤ 7 * Jt / (3 * t ^ 3) := by
      rw [hLt]
      have hsub : 2 * ((7 / 6 : ℝ) * (Jt / t ^ 3 - IJt)) = 7 * Jt / (3 * t ^ 3) - (7 / 3) * IJt := by
        ring
      linarith
    have hdiv := div_le_div_of_nonneg_right h2Lt hDt.le
    refine hdiv.trans_eq ?_
    field_simp [ht.ne', hDt.ne']
  have hN1 : 2 * La / Dt ≤ 2 * Nt / Dt :=
    div_le_div_of_nonneg_right (by linarith) hDt.le
  have hN2 : 2 * Nt / Dt ≤ 2 * Lt / Dt :=
    div_le_div_of_nonneg_right (by linarith) hDt.le
  exact ⟨hmax_pos, max_le (hlo1.trans hN1) (hlo2.trans hN1), hN2.trans hhi⟩

/-! ## Section 7: §8 Anomaly-matched spectral control (`A(t) ~ 20 / (11 t)`) -/

/-- Exact limiting coefficient in the anomaly-matched two-point spectral control
(`docs/ym/wightman/stress-invariant.md` §8):
with radial weight `y^9 exp(-y)` (`∫_0^∞ y^9 e^{-y} dy / ∫_0^∞ y^8 e^{-y} dy = 10`... actually
`∫_0^∞ y^{10} e^{-y} dy / ∫_0^∞ y^9 e^{-y} dy = 10`) and angular weight `x^8 dx` on `[0, 1]`,
the limiting mean of `y (1 - x²)` is `10 (1 - 9 / 11) = 20 / 11`. -/
theorem anomaly_control_coefficient :
    let mean_x2 := (∫ x in (0 : ℝ)..1, x ^ 10) / (∫ x in (0 : ℝ)..1, x ^ 8)
    let mean_y := (∫ y in Ioi (0 : ℝ), exp (-y) * y ^ (10 : ℝ)) /
      (∫ y in Ioi (0 : ℝ), exp (-y) * y ^ (9 : ℝ))
    mean_x2 = 9 / 11 ∧ mean_y = 10 ∧ mean_y * (1 - mean_x2) = 20 / 11 := by
  have hx10 : ∫ x in (0 : ℝ)..1, x ^ 10 = 1 / 11 := by
    rw [integral_pow]; norm_num
  have hx8 : ∫ x in (0 : ℝ)..1, x ^ 8 = 1 / 9 := by
    rw [integral_pow]; norm_num
  have hy10 : ∫ y in Ioi (0 : ℝ), exp (-y) * y ^ (10 : ℝ) = Real.Gamma 11 := by
    rw [show (10 : ℝ) = 11 - 1 by norm_num, ← Real.Gamma_eq_integral (by norm_num)]
  have hy9 : ∫ y in Ioi (0 : ℝ), exp (-y) * y ^ (9 : ℝ) = Real.Gamma 10 := by
    rw [show (9 : ℝ) = 10 - 1 by norm_num, ← Real.Gamma_eq_integral (by norm_num)]
  have hG : Real.Gamma 11 = 10 * Real.Gamma 10 := by
    simpa [show (10 : ℝ) + 1 = 11 by norm_num] using Real.Gamma_add_one (by norm_num : (10 : ℝ) ≠ 0)
  have hG10 : Real.Gamma 10 ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  dsimp only
  rw [hx10, hx8, hy10, hy9, hG]
  refine ⟨by norm_num, ?_, ?_⟩
  · field_simp [hG10]
  · field_simp [hG10]; norm_num

end YMMassGap.StressInvariant
