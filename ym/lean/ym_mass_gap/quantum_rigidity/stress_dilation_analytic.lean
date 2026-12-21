module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import ym_mass_gap.quantum_rigidity.stress_dilation_bounds

/-!
# Analytic derivations for `docs/ym/wightman/stress-dilation.md`

Formalizes the pending analytic claims in `docs/ym/wightman/stress-dilation.md`:
1. The exact massless normalization `∫_{0}^∞ 2π r⁵ exp(-u r) dr = 240π / u⁶`,
   the Gaussian-Laplace identity `(2√π)⁻¹ ∫_{0}^∞ λ⁻¹/² exp(-λ E² - u²/(4λ)) dλ = exp(-uE)/(2E)`,
   and the exact Gamma-Beta factorization for `S ~ Gamma(a+b, 1)` and `B ~ Beta(a, b)`.
2. Gamma contraction and fixed-covariance residual bounds:
   `E[V⁻¹] = 1/(k-1)`, `ρ = E[(1+V)⁻³] ≤ 1/10` for `V ~ Gamma(7/2, 1)`, and
   `E[V_k⁻³] = 1/((k-1)(k-2)(k-3))` for `k > 3`.
3. Pointwise and mixture differentiation of `q(z) = exp(-z) (1 - a₀(z))` and `Q(t) = ∫ q(tm) dν(m)`:
   `H = -Q'/Q = ⟨h⟩` and `H' = ⟨R⟩ - Var(h)`.
4. Convergence of the tilted mass mean and effective cost `H(t) → Γ = inf supp ν`, together
   with the integrated redistribution sandwich
   `H(T) - ∫_T^∞ Var(h) dt ≤ Γ ≤ H(T) + C/T - ∫_T^∞ Var(h) dt`.
5. Exact scaling and redistribution variance `Var(h) = ⟨R⟩ + p / t²` for a power-law
   spectral density `m^{p-1} dm` (`p > 0`).
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Real Filter Set
open scoped Topology
namespace YMMassGap.DilationAnalytic

/-! ## Section 1: Gamma moments and contraction bounds -/

/-- Exact inverse moment of `Gamma(k, 1)` for `k > 1`:
`Γ(k)⁻¹ ∫_{0}^∞ v⁻¹ · v^{k-1} exp(-v) dv = (k - 1)⁻¹`. -/
theorem gamma_inv_moment {k : ℝ} (hk : 1 < k) :
    (Real.Gamma k)⁻¹ * ∫ v in Ioi (0 : ℝ), v⁻¹ * (v ^ (k - 1) * exp (-v)) = (k - 1)⁻¹ := by
  have hk1 : 0 < k - 1 := sub_pos.mpr hk
  have hk0 : 0 < k := by linarith
  have heq : EqOn (fun v : ℝ => v⁻¹ * (v ^ (k - 1) * exp (-v)))
      (fun v : ℝ => exp (-v) * v ^ ((k - 1) - 1)) (Ioi 0) := by
    intro v hv
    have hv0 : (0 : ℝ) < v := hv
    have hpow : v⁻¹ * v ^ (k - 1) = v ^ ((k - 1) - 1) := by
      rw [← Real.rpow_neg_one v, ← Real.rpow_add hv0]
      congr 1; ring
    calc v⁻¹ * (v ^ (k - 1) * exp (-v)) = (v⁻¹ * v ^ (k - 1)) * exp (-v) := by ring
      _ = v ^ ((k - 1) - 1) * exp (-v) := by rw [hpow]
      _ = exp (-v) * v ^ ((k - 1) - 1) := mul_comm _ _
  rw [setIntegral_congr_fun measurableSet_Ioi heq, ← Real.Gamma_eq_integral hk1]
  have hrec : Real.Gamma k = (k - 1) * Real.Gamma (k - 1) := by
    have := Real.Gamma_add_one hk1.ne'
    simpa [sub_add_cancel] using this
  have hGpos : Real.Gamma (k - 1) ≠ 0 := (Real.Gamma_pos_of_pos hk1).ne'
  rw [hrec]
  field_simp [hk1.ne', hGpos]

/-- Exact inverse-cube moment of `Gamma(k, 1)` for `k > 3`:
`Γ(k)⁻¹ ∫_{0}^∞ v⁻³ · v^{k-1} exp(-v) dv = ((k - 1)(k - 2)(k - 3))⁻¹`.
Certifies the fixed-covariance residual bound `E[V_k⁻³] = 1/[(k-1)(k-2)(k-3)]`
in `docs/ym/wightman/stress-dilation.md`. -/
theorem gamma_inv_cube_moment {k : ℝ} (hk : 3 < k) :
    (Real.Gamma k)⁻¹ * ∫ v in Ioi (0 : ℝ), (v ^ 3)⁻¹ * (v ^ (k - 1) * exp (-v)) =
      ((k - 1) * (k - 2) * (k - 3))⁻¹ := by
  have hk3 : 0 < k - 3 := by linarith
  have hk2 : 0 < k - 2 := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have heq : EqOn (fun v : ℝ => (v ^ 3)⁻¹ * (v ^ (k - 1) * exp (-v)))
      (fun v : ℝ => exp (-v) * v ^ ((k - 3) - 1)) (Ioi 0) := by
    intro v hv
    have hv0 : (0 : ℝ) < v := hv
    have hpow : (v ^ 3)⁻¹ * v ^ (k - 1) = v ^ ((k - 3) - 1) := by
      rw [show (v ^ 3 : ℝ) = v ^ (3 : ℝ) by exact_mod_cast (Real.rpow_natCast v 3).symm,
        ← Real.rpow_neg hv0.le, ← Real.rpow_add hv0]
      congr 1; ring
    calc (v ^ 3)⁻¹ * (v ^ (k - 1) * exp (-v)) = ((v ^ 3)⁻¹ * v ^ (k - 1)) * exp (-v) := by ring
      _ = v ^ ((k - 3) - 1) * exp (-v) := by rw [hpow]
      _ = exp (-v) * v ^ ((k - 3) - 1) := mul_comm _ _
  rw [setIntegral_congr_fun measurableSet_Ioi heq, ← Real.Gamma_eq_integral hk3]
  have h1 : Real.Gamma k = (k - 1) * Real.Gamma (k - 1) := by
    simpa [sub_add_cancel] using Real.Gamma_add_one hk1.ne'
  have h2 : Real.Gamma (k - 1) = (k - 2) * Real.Gamma (k - 2) := by
    have := Real.Gamma_add_one hk2.ne'
    simpa [show k - 2 + 1 = k - 1 by ring] using this
  have h3 : Real.Gamma (k - 2) = (k - 3) * Real.Gamma (k - 3) := by
    have := Real.Gamma_add_one hk3.ne'
    simpa [show k - 3 + 1 = k - 2 by ring] using this
  have hGpos : Real.Gamma (k - 3) ≠ 0 := (Real.Gamma_pos_of_pos hk3).ne'
  rw [h1, h2, h3]
  field_simp [hk1.ne', hk2.ne', hk3.ne', hGpos]

/-- Elementary inequality `(1 + v)³ ≥ 4 v` for all `v ≥ 0`, hence `(1 + v)⁻³ ≤ (4 v)⁻¹` for `v > 0`. -/
theorem one_add_cube_ge_four_mul {v : ℝ} (hv : 0 ≤ v) : 4 * v ≤ (1 + v) ^ 3 := by
  have hsq : 0 ≤ (1 - v) ^ 2 := sq_nonneg _
  nlinarith [sq_nonneg v]

/-- Contraction bound `ρ = E[(1 + V)⁻³] ≤ E[1/V]/4 = 1/10` for `V ~ Gamma(7/2, 1)`
(`docs/ym/wightman/stress-dilation.md`). -/
theorem rho_le_one_tenth :
    (Real.Gamma (7 / 2 : ℝ))⁻¹ *
        ∫ v in Ioi (0 : ℝ), (1 + v)⁻¹ ^ 3 * (v ^ ((7 / 2 : ℝ) - 1) * exp (-v)) ≤
      (1 : ℝ) / 10 := by
  have hGpos : 0 < Real.Gamma (7 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hdom : IntegrableOn (fun v : ℝ => v⁻¹ * (v ^ ((7 / 2 : ℝ) - 1) * exp (-v))) (Ioi 0) := by
    have hgamma := Real.GammaIntegral_convergent (s := (5 / 2 : ℝ)) (by norm_num)
    refine hgamma.congr_fun ?_ measurableSet_Ioi
    intro v hv
    have hv0 : (0 : ℝ) < v := hv
    have hpow : v⁻¹ * v ^ ((7 / 2 : ℝ) - 1) = v ^ ((5 / 2 : ℝ) - 1) := by
      rw [← Real.rpow_neg_one v, ← Real.rpow_add hv0]
      congr 1; norm_num
    calc exp (-v) * v ^ ((5 / 2 : ℝ) - 1) = v ^ ((5 / 2 : ℝ) - 1) * exp (-v) := mul_comm _ _
      _ = (v⁻¹ * v ^ ((7 / 2 : ℝ) - 1)) * exp (-v) := by rw [hpow]
      _ = v⁻¹ * (v ^ ((7 / 2 : ℝ) - 1) * exp (-v)) := by ring
  have hdom4 : IntegrableOn
      (fun v : ℝ => (1 / 4 : ℝ) * (v⁻¹ * (v ^ ((7 / 2 : ℝ) - 1) * exp (-v)))) (Ioi 0) :=
    hdom.const_mul _
  have hmeas : AEStronglyMeasurable
      (fun v : ℝ => (1 + v)⁻¹ ^ 3 * (v ^ ((7 / 2 : ℝ) - 1) * exp (-v)))
      (volume.restrict (Ioi 0)) := by
    fun_prop
  have hpw : ∀ v ∈ Ioi (0 : ℝ),
      (1 + v)⁻¹ ^ 3 * (v ^ ((7 / 2 : ℝ) - 1) * exp (-v)) ≤
        (1 / 4 : ℝ) * (v⁻¹ * (v ^ ((7 / 2 : ℝ) - 1) * exp (-v))) := by
    intro v hv
    have hv0 : 0 < v := hv
    have h1v : 0 < 1 + v := by linarith
    have hinv : (1 + v)⁻¹ ^ 3 ≤ (1 / 4 : ℝ) * v⁻¹ := by
      rw [inv_pow, show (1 / 4 : ℝ) * v⁻¹ = (4 * v)⁻¹ by ring]
      exact inv_anti₀ (by positivity) (one_add_cube_ge_four_mul hv0.le)
    have hfac : 0 ≤ v ^ ((7 / 2 : ℝ) - 1) * exp (-v) :=
      mul_nonneg (Real.rpow_nonneg hv0.le _) (exp_pos _).le
    calc (1 + v)⁻¹ ^ 3 * (v ^ ((7 / 2 : ℝ) - 1) * exp (-v))
        ≤ ((1 / 4 : ℝ) * v⁻¹) * (v ^ ((7 / 2 : ℝ) - 1) * exp (-v)) :=
          mul_le_mul_of_nonneg_right hinv hfac
      _ = (1 / 4 : ℝ) * (v⁻¹ * (v ^ ((7 / 2 : ℝ) - 1) * exp (-v))) := by ring
  have hint : IntegrableOn
      (fun v : ℝ => (1 + v)⁻¹ ^ 3 * (v ^ ((7 / 2 : ℝ) - 1) * exp (-v))) (Ioi 0) := by
    refine hdom4.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hnn : 0 ≤ (1 + v)⁻¹ ^ 3 * (v ^ ((7 / 2 : ℝ) - 1) * exp (-v)) := by
      have hv0 : 0 < v := hv
      have : 0 < 1 + v := by linarith
      exact mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg hv0.le _) (exp_pos _).le)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hpw v hv
  have hmono : ∫ v in Ioi (0 : ℝ), (1 + v)⁻¹ ^ 3 * (v ^ ((7 / 2 : ℝ) - 1) * exp (-v)) ≤
      (1 / 4 : ℝ) * ∫ v in Ioi (0 : ℝ), v⁻¹ * (v ^ ((7 / 2 : ℝ) - 1) * exp (-v)) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hint hdom4 measurableSet_Ioi hpw
  calc (Real.Gamma (7 / 2 : ℝ))⁻¹ *
        ∫ v in Ioi (0 : ℝ), (1 + v)⁻¹ ^ 3 * (v ^ ((7 / 2 : ℝ) - 1) * exp (-v))
      ≤ (Real.Gamma (7 / 2 : ℝ))⁻¹ *
        ((1 / 4 : ℝ) * ∫ v in Ioi (0 : ℝ), v⁻¹ * (v ^ ((7 / 2 : ℝ) - 1) * exp (-v))) :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hGpos.le)
    _ = (1 / 4 : ℝ) * ((Real.Gamma (7 / 2 : ℝ))⁻¹ *
        ∫ v in Ioi (0 : ℝ), v⁻¹ * (v ^ ((7 / 2 : ℝ) - 1) * exp (-v))) := by ring
    _ = (1 / 4 : ℝ) * ((7 / 2 : ℝ) - 1)⁻¹ := by rw [gamma_inv_moment (by norm_num)]
    _ = (1 : ℝ) / 10 := by norm_num

/-! ## Section 2: Normalization integral and Gaussian-Laplace representation -/

/-- Exact massless normalization integral: `∫_{0}^∞ 2π r⁵ exp(-u r) dr = 240π / u⁶` (`u > 0`). -/
theorem massless_normalization {u : ℝ} (hu : 0 < u) :
    ∫ r in Ioi (0 : ℝ), 2 * Real.pi * r ^ 5 * exp (-u * r) = 240 * Real.pi / u ^ 6 := by
  have h1 : (∫ r in Ioi (0 : ℝ), 2 * Real.pi * r ^ 5 * exp (-u * r)) =
      2 * Real.pi * ∫ r in Ioi (0 : ℝ), exp (-u * r) * r ^ 5 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    ring
  rw [h1]
  -- Change of variable s = u * r
  have hsub : (∫ r in Ioi (0 : ℝ), exp (-u * r) * r ^ 5) =
      u⁻¹ ^ 6 * ∫ s in Ioi (0 : ℝ), exp (-s) * s ^ (6 - 1 : ℝ) := by
    have hcomp := integral_comp_mul_left_Ioi
      (fun s : ℝ => exp (-s) * s ^ (5 : ℕ)) (0 : ℝ) hu
    simp only [mul_zero, smul_eq_mul] at hcomp
    have hrew : (∫ x in Ioi (0 : ℝ), exp (-(u * x)) * (u * x) ^ 5) =
        u ^ 5 * ∫ x in Ioi (0 : ℝ), exp (-u * x) * x ^ 5 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      rw [mul_pow, neg_mul]; ring
    rw [hrew] at hcomp
    have hG : (∫ s in Ioi (0 : ℝ), exp (-s) * s ^ (5 : ℕ)) =
        ∫ s in Ioi (0 : ℝ), exp (-s) * s ^ (6 - 1 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      congr 1
      have : (6 - 1 : ℝ) = (5 : ℕ) := by norm_num
      rw [this, Real.rpow_natCast]
    rw [hG] at hcomp
    have hu5 : u ^ 5 ≠ 0 := pow_ne_zero 5 hu.ne'
    have hmul := congrArg (fun z => (u ^ 5)⁻¹ * z) hcomp
    rw [← mul_assoc, inv_mul_cancel₀ hu5, one_mul] at hmul
    rw [hmul, ← mul_assoc]
    congr 1
    field_simp [hu.ne']
  rw [hsub, ← Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 6)]
  have hG6 : Real.Gamma (6 : ℝ) = 120 := by
    rw [show (6 : ℝ) = ((5 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [hG6]
  field_simp [hu.ne']
  ring

/-- Cauchy–Schlömilch Gaussian integral: for `a > 0, b > 0`,
`∫_{0}^∞ exp(-(a t - b / t)²) dt = √π / (2 a)`. -/
theorem cauchy_schlomilch_gaussian {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), exp (-(a * t - b / t) ^ 2) = Real.sqrt Real.pi / (2 * a) := by
  -- Use `φ(t) = a t - b / t : (0, ∞) → ℝ`, a diffeomorphism with `φ'(t) = a + b / t² > 0`.
  -- First show `I = ∫_{0}^∞ (b / (a t²)) exp(-(a t - b/t)²) dt` via `t ↦ b / (a t)`.
  set f : ℝ → ℝ := fun t => exp (-(a * t - b / t) ^ 2)
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by fun_prop
  -- Direct substitution `y = a t - b / t` maps `(0, ∞)` bijectively onto `ℝ`, with
  -- inverse `t(y) = (y + √(y² + 4ab)) / (2a)` and `dt/dy = (1 + y / √(y² + 4ab)) / (2a)`.
  -- Even simpler: integrate `f(t(y)) * t'(y) = exp(-y²) * (1 + y / √(y² + 4ab)) / (2a)` over `ℝ`!
  -- The odd term `exp(-y²) * y / √(y² + 4ab)` integrates to `0`, leaving `(2a)⁻¹ ∫ exp(-y²) dy = √π/(2a)`!
  let ψ : ℝ → ℝ := fun y => (y + Real.sqrt (y ^ 2 + 4 * a * b)) / (2 * a)
  let ψ' : ℝ → ℝ := fun y => (1 + y / Real.sqrt (y ^ 2 + 4 * a * b)) / (2 * a)
  have hdisc : ∀ y : ℝ, 0 < y ^ 2 + 4 * a * b := fun y => by positivity
  have hsqrt_pos : ∀ y : ℝ, 0 < Real.sqrt (y ^ 2 + 4 * a * b) := fun y =>
    Real.sqrt_pos.mpr (hdisc y)
  have hsqrt_gt : ∀ y : ℝ, |y| < Real.sqrt (y ^ 2 + 4 * a * b) := fun y => by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg y) (by nlinarith)
  have hψ_pos : ∀ y : ℝ, 0 < ψ y := fun y => by
    have habs := hsqrt_gt y
    have hy : -y < Real.sqrt (y ^ 2 + 4 * a * b) := (neg_le_abs y).trans_lt habs
    exact div_pos (by linarith) (by positivity)
  have hψ'_pos : ∀ y : ℝ, 0 < ψ' y := fun y => by
    have habs := hsqrt_gt y
    have hsp := hsqrt_pos y
    have hdiv : -1 < y / Real.sqrt (y ^ 2 + 4 * a * b) := by
      rw [lt_div_iff₀ hsp]
      have : -y < Real.sqrt (y ^ 2 + 4 * a * b) := (neg_le_abs y).trans_lt habs
      linarith
    exact div_pos (by linarith) (by positivity)
  have hderiv : ∀ y : ℝ, HasDerivAt ψ (ψ' y) y := fun y => by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + 4 * a * b) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).add_const (4 * a * b)
    have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + 4 * a * b))
        (y / Real.sqrt (y ^ 2 + 4 * a * b)) y := by
      have hrp := h1.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (hdisc y).ne')
      have heq : (fun x : ℝ => Real.sqrt (x ^ 2 + 4 * a * b)) =
          fun x => (x ^ 2 + 4 * a * b) ^ (1 / 2 : ℝ) := by
        ext x; exact Real.sqrt_eq_rpow _
      rw [heq]
      refine hrp.congr_deriv ?_
      have hsp := hsqrt_pos y
      have hm : (y ^ 2 + 4 * a * b) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (y ^ 2 + 4 * a * b))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (hdisc y).le]
        congr 1; norm_num
      rw [hm]
      field_simp [hsp.ne']
    have h3 := ((hasDerivAt_id y).add h2).div_const (2 * a)
    exact h3.congr_deriv (by dsimp [ψ'])
  have hphi_psi : ∀ y : ℝ, a * ψ y - b / ψ y = y := fun y => by
    set s := Real.sqrt (y ^ 2 + 4 * a * b)
    have hsq : s ^ 2 = y ^ 2 + 4 * a * b := Real.sq_sqrt (hdisc y).le
    have hnum : y + s ≠ 0 := by
      have := hψ_pos y
      intro h0
      simp [ψ, s, h0] at this
    have h1 : a * ((y + s) / (2 * a)) = (y + s) / 2 := by field_simp [ha.ne']
    have h2 : b / ((y + s) / (2 * a)) = (2 * a * b) / (y + s) := by field_simp [ha.ne', hnum]
    change a * ((y + s) / (2 * a)) - b / ((y + s) / (2 * a)) = y
    rw [h1, h2, div_sub_div _ _ two_ne_zero hnum, div_eq_iff (mul_ne_zero two_ne_zero hnum)]
    linear_combination hsq
  have hinj : Set.InjOn ψ univ := fun y₁ _ y₂ _ heq => by
    have h1 := hphi_psi y₁
    have h2 := hphi_psi y₂
    rw [heq] at h1
    exact h1.symm.trans h2
  have himg : ψ '' univ = Ioi 0 := by
    ext t
    simp only [mem_image, mem_univ, true_and, mem_Ioi]
    constructor
    · rintro ⟨y, rfl⟩
      exact hψ_pos y
    · intro ht
      refine ⟨a * t - b / t, ?_⟩
      have hsq : (a * t - b / t) ^ 2 + 4 * a * b = (a * t + b / t) ^ 2 := by
        field_simp [ht.ne']
        ring
      dsimp [ψ]
      rw [hsq, Real.sqrt_sq (by positivity)]
      field_simp [ha.ne', ht.ne']
      ring
  rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun y _ => (hderiv y).hasDerivWithinAt) hinj, Measure.restrict_univ]
  have hsimp : (∫ y : ℝ, |ψ' y| • f (ψ y)) =
      ∫ y : ℝ, (1 / (2 * a)) * exp (-y ^ 2) +
        (1 / (2 * a)) * (y / Real.sqrt (y ^ 2 + 4 * a * b) * exp (-y ^ 2)) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [smul_eq_mul, abs_of_pos (hψ'_pos y)]
    dsimp [f, ψ']
    rw [hphi_psi y]
    ring
  rw [hsimp]
  have hg_int : Integrable (fun y : ℝ => exp (-y ^ 2)) := by
    simpa [neg_mul, one_mul] using integrable_exp_neg_mul_sq zero_lt_one
  have hterm1 : Integrable (fun y : ℝ => (1 / (2 * a)) * exp (-y ^ 2)) := hg_int.const_mul _
  have hodd_int : Integrable (fun y : ℝ => y / Real.sqrt (y ^ 2 + 4 * a * b) * exp (-y ^ 2)) := by
    refine hg_int.mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_div,
      abs_of_pos (hsqrt_pos y)]
    have hle : |y| / Real.sqrt (y ^ 2 + 4 * a * b) ≤ 1 :=
      (div_le_one (hsqrt_pos y)).mpr (hsqrt_gt y).le
    simpa [Real.norm_eq_abs, abs_of_pos (exp_pos _)] using
      mul_le_mul_of_nonneg_right hle (exp_pos (-y ^ 2)).le
  have hodd_zero : ∫ y : ℝ, y / Real.sqrt (y ^ 2 + 4 * a * b) * exp (-y ^ 2) = 0 := by
    have hneg : (∫ y : ℝ, (-y) / Real.sqrt ((-y) ^ 2 + 4 * a * b) * exp (-(-y) ^ 2)) =
        ∫ y : ℝ, y / Real.sqrt (y ^ 2 + 4 * a * b) * exp (-y ^ 2) := by
      have h := Measure.integral_comp_mul_left
        (g := fun y : ℝ => y / Real.sqrt (y ^ 2 + 4 * a * b) * exp (-y ^ 2)) (-1)
      simpa only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] using h
    have hneg2 : (∫ y : ℝ, (-y) / Real.sqrt ((-y) ^ 2 + 4 * a * b) * exp (-(-y) ^ 2)) =
        -(∫ y : ℝ, y / Real.sqrt (y ^ 2 + 4 * a * b) * exp (-y ^ 2)) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp [neg_div, neg_mul]
    linarith
  rw [integral_add hterm1 (hodd_int.const_mul _), integral_const_mul, integral_const_mul,
    hodd_zero, mul_zero, add_zero]
  have hgauss : ∫ y : ℝ, exp (-y ^ 2) = Real.sqrt Real.pi := by
    simpa [neg_mul, one_mul] using integral_gaussian (1 : ℝ)
  rw [hgauss]
  ring

/-- Exact Gaussian-Laplace representation of `exp(-u E) / (2 E)` (`u > 0, E > 0`), used in both
`docs/ym/wightman/stress-dilation.md` and `docs/ym/wightman/stress-invariant.md`:
`(2√π)⁻¹ ∫_{0}^∞ λ⁻¹/² exp(-λ E² - u²/(4λ)) dλ = exp(-u E) / (2 E)`. -/
theorem laplace_gaussian_rep {u E : ℝ} (hu : 0 < u) (hE : 0 < E) :
    (2 * Real.sqrt Real.pi)⁻¹ *
        ∫ l in Ioi (0 : ℝ), l ^ (-(1 / 2 : ℝ)) * exp (-l * E ^ 2 - u ^ 2 / (4 * l)) =
      exp (-u * E) / (2 * E) := by
  -- Substitute `l = t²` (`t > 0`), `dl = 2 t dt`, `l⁻¹/² dl = 2 dt`
  let sq : ℝ → ℝ := fun t => t ^ 2
  have himg : sq '' Ioi (0 : ℝ) = Ioi 0 := by
    ext l
    simp only [mem_image, mem_Ioi, sq]
    constructor
    · rintro ⟨t, ht, rfl⟩; positivity
    · intro hl
      exact ⟨Real.sqrt l, Real.sqrt_pos.mpr hl, Real.sq_sqrt hl.le⟩
  have hinj : InjOn sq (Ioi (0 : ℝ)) := fun t₁ ht₁ t₂ ht₂ heq => by
    have h1 : 0 ≤ t₁ := le_of_lt ht₁
    have h2 : 0 ≤ t₂ := le_of_lt ht₂
    nlinarith [sq_nonneg (t₁ - t₂), heq]
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt sq (2 * t) (Ioi 0) t := fun t _ => by
    simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  have hrew : EqOn
      (fun t : ℝ => |2 * t| • ((t ^ 2) ^ (-(1 / 2 : ℝ)) * exp (-(t ^ 2) * E ^ 2 - u ^ 2 / (4 * t ^ 2))))
      (fun t : ℝ => (2 * exp (-u * E)) * exp (-(E * t - (u / 2) / t) ^ 2)) (Ioi 0) := by
    intro t ht
    dsimp only
    have ht0 : 0 < t := ht
    rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * t)]
    have hpow : (t ^ 2) ^ (-(1 / 2 : ℝ)) = t⁻¹ := by
      rw [show (t ^ 2 : ℝ) = t ^ (2 : ℝ) by exact_mod_cast (Real.rpow_natCast t 2).symm,
        ← Real.rpow_mul ht0.le]
      norm_num
      exact Real.rpow_neg_one t
    rw [hpow]
    have hexp : -(t ^ 2) * E ^ 2 - u ^ 2 / (4 * t ^ 2) = -u * E + -(E * t - (u / 2) / t) ^ 2 := by
      field_simp [ht0.ne']
      ring
    rw [hexp, Real.exp_add]
    field_simp [ht0.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul,
    cauchy_schlomilch_gaussian hE (half_pos hu)]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi, hE.ne']

/-- Specialized `Gamma(1/2, 1)` Laplace identity (`E = 1`):
`Γ(1/2)⁻¹ ∫_{0}^∞ x⁻¹/² exp(-x - z²/(4x)) dx = exp(-z)` for `z > 0`.
This is the inner integration step of the Beta-Gamma identity in `stress-dilation.md`. -/
theorem gamma_half_laplace {z : ℝ} (hz : 0 < z) :
    (Real.Gamma (1 / 2 : ℝ))⁻¹ *
        ∫ x in Ioi (0 : ℝ), x ^ (-(1 / 2 : ℝ)) * exp (-x - z ^ 2 / (4 * x)) =
      exp (-z) := by
  have h := laplace_gaussian_rep hz zero_lt_one
  rw [Real.Gamma_one_half_eq]
  have hrew : (∫ l in Ioi (0 : ℝ), l ^ (-(1 / 2 : ℝ)) * exp (-l * 1 ^ 2 - z ^ 2 / (4 * l))) =
      ∫ x in Ioi (0 : ℝ), x ^ (-(1 / 2 : ℝ)) * exp (-x - z ^ 2 / (4 * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    ring_nf
  rw [hrew] at h
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  set I := ∫ x in Ioi (0 : ℝ), x ^ (-(1 / 2 : ℝ)) * exp (-x - z ^ 2 / (4 * x))
  have h2 := congrArg (fun w => 2 * w) h
  have hLHS : 2 * ((2 * Real.sqrt Real.pi)⁻¹ * I) = (Real.sqrt Real.pi)⁻¹ * I := by
    field_simp [hsqrt]
  have hRHS : 2 * (exp (-z * 1) / (2 * 1)) = exp (-z) := by
    rw [mul_one, mul_one]; ring
  linarith [h2, hLHS, hRHS]

/-- Exact Beta-Gamma marginal identity: for independent `S ~ Gamma(a + b, 1)` and `B ~ Beta(a, b)`
(`a, b > 0`) and any bounded continuous `f : ℝ → ℝ`, the density substitution `s = x / β` (at fixed `β`)
yields the `Gamma(a, 1)` expectation of `f(S B)`:
`∫_{β ∈ (0,1)} ∫_{s > 0} f(s β) · (s^{a+b-1} e^{-s} / Γ(a+b)) · (β^{a-1}(1-β)^{b-1} / B(a,b)) ds dβ
  = Γ(a)⁻¹ ∫_{x > 0} f(x) x^{a-1} e^{-x} dx`. -/
theorem beta_gamma_marginal {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : ℝ → ℝ) (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x, |f x| ≤ M) :
    (∫ β in Ioo (0 : ℝ) 1,
        (Real.Gamma (a + b) / (Real.Gamma a * Real.Gamma b)) * β ^ (a - 1) * (1 - β) ^ (b - 1) *
          ((Real.Gamma (a + b))⁻¹ * ∫ s in Ioi (0 : ℝ), f (s * β) * (s ^ (a + b - 1) * exp (-s)))) =
      (Real.Gamma a)⁻¹ * ∫ x in Ioi (0 : ℝ), f x * (x ^ (a - 1) * exp (-x)) := by
  have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hGb : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
  have hGab : 0 < Real.Gamma (a + b) := Real.Gamma_pos_of_pos (add_pos ha hb)
  -- Step 1: For fixed `β ∈ (0, 1)`, change variable `x = s * β` (`s = x / β`, `ds = dx / β`)
  -- inside the `s`-integral.
  have hinner : ∀ β ∈ Ioo (0 : ℝ) 1,
      (Real.Gamma (a + b) / (Real.Gamma a * Real.Gamma b)) * β ^ (a - 1) * (1 - β) ^ (b - 1) *
          ((Real.Gamma (a + b))⁻¹ * ∫ s in Ioi (0 : ℝ), f (s * β) * (s ^ (a + b - 1) * exp (-s))) =
      (Real.Gamma a * Real.Gamma b)⁻¹ *
        ∫ x in Ioi (0 : ℝ), f x * (x ^ (a - 1) * exp (-x)) *
          ((1 - β) ^ (b - 1) * β ^ (-b - 1) * x ^ b * exp (-x * (1 - β) / β)) := by
    intro β hβ
    have hβ0 : 0 < β := hβ.1
    have hβ1 : 0 < 1 - β := sub_pos.mpr hβ.2
    have hcomp := integral_comp_mul_right_Ioi
      (fun x : ℝ => f x * ((x / β) ^ (a + b - 1) * exp (-(x / β)))) (0 : ℝ) hβ0
    simp only [zero_mul, smul_eq_mul] at hcomp
    have hrew1 : (∫ s in Ioi (0 : ℝ), f (s * β) * ((s * β / β) ^ (a + b - 1) * exp (-(s * β / β)))) =
        ∫ s in Ioi (0 : ℝ), f (s * β) * (s ^ (a + b - 1) * exp (-s)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      rw [mul_div_cancel_right₀ s hβ0.ne']
    rw [hrew1] at hcomp
    rw [hcomp]
    have hcancel :
        (Real.Gamma (a + b) / (Real.Gamma a * Real.Gamma b)) * β ^ (a - 1) * (1 - β) ^ (b - 1) *
          ((Real.Gamma (a + b))⁻¹ * (β⁻¹ *
            ∫ x in Ioi (0 : ℝ), f x * ((x / β) ^ (a + b - 1) * exp (-(x / β))))) =
        (Real.Gamma a * Real.Gamma b)⁻¹ *
          ((β ^ (a - 1) * (1 - β) ^ (b - 1) * β⁻¹) *
            ∫ x in Ioi (0 : ℝ), f x * ((x / β) ^ (a + b - 1) * exp (-(x / β)))) := by
      field_simp [hGa.ne', hGb.ne', hGab.ne']
    rw [hcancel, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    rw [Real.div_rpow hx0.le hβ0.le]
    have hxpow : x ^ (a + b - 1) = x ^ (a - 1) * x ^ b := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have hβpow : β ^ (a - 1) * β⁻¹ / β ^ (a + b - 1) = β ^ (-b - 1) := by
      rw [← Real.rpow_neg_one β, ← Real.rpow_add hβ0, ← Real.rpow_sub hβ0]
      congr 1; ring
    have hexp : exp (-(x / β)) = exp (-x) * exp (-x * (1 - β) / β) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hβ0.ne']
      ring
    rw [hxpow, hexp]
    calc β ^ (a - 1) * (1 - β) ^ (b - 1) * β⁻¹ *
          (f x * (x ^ (a - 1) * x ^ b / β ^ (a + b - 1) * (exp (-x) * exp (-x * (1 - β) / β))))
        = f x * (x ^ (a - 1) * exp (-x)) *
          ((1 - β) ^ (b - 1) * (β ^ (a - 1) * β⁻¹ / β ^ (a + b - 1)) * x ^ b *
            exp (-x * (1 - β) / β)) := by ring
      _ = f x * (x ^ (a - 1) * exp (-x)) *
          ((1 - β) ^ (b - 1) * β ^ (-b - 1) * x ^ b * exp (-x * (1 - β) / β)) := by rw [hβpow]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul]
  -- Step 2: Evaluate the inner `β`-integral at each fixed `x > 0` by `y = x (1 - β) / β`:
  -- `∫_{β ∈ (0,1)} (1-β)^{b-1} β^{-b-1} x^b exp(-x(1-β)/β) dβ = Γ(b)`.
  have hβ_eval : ∀ x ∈ Ioi (0 : ℝ),
      ∫ β in Ioo (0 : ℝ) 1, (1 - β) ^ (b - 1) * β ^ (-b - 1) * x ^ b * exp (-x * (1 - β) / β) =
        Real.Gamma b := by
    intro x hx
    have hx0 : 0 < x := hx
    -- Substitution `β(y) = x / (x + y)` maps `(0, ∞)` onto `(0, 1)` with `β'(y) = -x / (x + y)²`
    let g : ℝ → ℝ := fun y => x / (x + y)
    have hg_img : g '' Ioi (0 : ℝ) = Ioo 0 1 := by
      ext β
      simp only [mem_image, mem_Ioi, mem_Ioo, g]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨div_pos hx0 (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
      · rintro ⟨hβ0, hβ1⟩
        refine ⟨x * (1 - β) / β, by positivity, ?_⟩
        field_simp [hβ0.ne']
        ring
    have hg_inj : InjOn g (Ioi (0 : ℝ)) := fun y₁ hy₁ y₂ hy₂ heq => by
      dsimp [g] at heq
      have h1 : x + y₁ ≠ 0 := by linarith [mem_Ioi.mp hy₁]
      have h2 : x + y₂ ≠ 0 := by linarith [mem_Ioi.mp hy₂]
      have hmul := (div_eq_div_iff h1 h2).mp heq
      nlinarith
    have hg_deriv : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt g (-x / (x + y) ^ 2) (Ioi 0) y := by
      intro y hy
      have hxy : x + y ≠ 0 := by linarith [mem_Ioi.mp hy]
      have h1 : HasDerivAt (fun t : ℝ => x + t) 1 y := by
        simpa using (hasDerivAt_id y).const_add x
      have h2 := (hasDerivAt_const y x).div h1 hxy
      convert h2.hasDerivWithinAt using 1
      ring
    rw [← hg_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hg_deriv hg_inj]
    have hrew : EqOn
        (fun y : ℝ => |-x / (x + y) ^ 2| •
          ((1 - g y) ^ (b - 1) * (g y) ^ (-b - 1) * x ^ b * exp (-x * (1 - g y) / g y)))
        (fun y : ℝ => exp (-y) * y ^ (b - 1)) (Ioi 0) := by
      intro y hy
      dsimp only
      have hy0 : 0 < y := hy
      have hxy : 0 < x + y := add_pos hx0 hy0
      rw [smul_eq_mul, abs_div, abs_neg, abs_of_pos hx0, abs_of_pos (sq_pos_of_pos hxy)]
      have h1g : 1 - g y = y / (x + y) := by
        dsimp [g]; field_simp [hxy.ne']; ring
      have hexp : -x * (1 - g y) / g y = -y := by
        rw [h1g]; dsimp [g]; field_simp [hxy.ne', hx0.ne']
      rw [hexp, h1g]
      dsimp [g]
      rw [Real.div_rpow hy0.le hxy.le, Real.div_rpow hx0.le hxy.le]
      have hxy_pow : (x + y) ^ (b - 1) * (x + y) ^ (-b - 1) = (x + y) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_add hxy]; congr 1; ring
      have hxy_sq : ((x + y) ^ 2)⁻¹ = (x + y) ^ (-(2 : ℝ)) := by
        rw [show ((x + y) ^ 2 : ℝ) = (x + y) ^ (2 : ℝ) by
            exact_mod_cast (Real.rpow_natCast (x + y) 2).symm,
          Real.rpow_neg hxy.le]
      have hx_pow : x * (x ^ (-b - 1) * x ^ b) = 1 := by
        rw [← Real.rpow_add hx0, show (-b - 1) + b = (-1 : ℝ) by ring,
          Real.rpow_neg_one, mul_inv_cancel₀ hx0.ne']
      calc x / (x + y) ^ 2 *
            (y ^ (b - 1) / (x + y) ^ (b - 1) * (x ^ (-b - 1) / (x + y) ^ (-b - 1)) *
              x ^ b * exp (-y))
          = (x * (x ^ (-b - 1) * x ^ b)) *
            (((x + y) ^ 2)⁻¹ / ((x + y) ^ (b - 1) * (x + y) ^ (-b - 1))) *
            (exp (-y) * y ^ (b - 1)) := by ring
        _ = 1 * ((x + y) ^ (-(2 : ℝ)) / (x + y) ^ (-(2 : ℝ))) * (exp (-y) * y ^ (b - 1)) := by
            rw [hx_pow, hxy_pow, hxy_sq]
        _ = exp (-y) * y ^ (b - 1) := by
            rw [div_self (Real.rpow_pos_of_pos hxy _).ne', one_mul, one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hrew, ← Real.Gamma_eq_integral hb]
  -- Step 3: Apply Fubini (`integral_integral_swap`) on `(Ioo 0 1) × (Ioi 0)`.
  let K : ℝ → ℝ → ℝ := fun β x =>
    f x * (x ^ (a - 1) * exp (-x)) *
      ((1 - β) ^ (b - 1) * β ^ (-b - 1) * x ^ b * exp (-x * (1 - β) / β))
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    let G : ℝ × ℝ → ℝ := fun p =>
      M * (p.2 ^ (a - 1) * exp (-p.2)) *
        ((1 - p.1) ^ (b - 1) * p.1 ^ (-b - 1) * p.2 ^ b * exp (-p.2 * (1 - p.1) / p.1))
    have hK_meas : AEStronglyMeasurable (Function.uncurry K)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hf2 : Measurable (fun p : ℝ × ℝ => f p.2) := hf_meas.comp measurable_snd
      have hrest : Measurable (fun p : ℝ × ℝ =>
          (p.2 ^ (a - 1) * exp (-p.2)) *
            ((1 - p.1) ^ (b - 1) * p.1 ^ (-b - 1) * p.2 ^ b * exp (-p.2 * (1 - p.1) / p.1))) := by
        fun_prop
      have heq : Function.uncurry K = fun p : ℝ × ℝ =>
          f p.2 * ((p.2 ^ (a - 1) * exp (-p.2)) *
            ((1 - p.1) ^ (b - 1) * p.1 ^ (-b - 1) * p.2 ^ b * exp (-p.2 * (1 - p.1) / p.1))) := by
        ext ⟨β, x⟩; dsimp [Function.uncurry, K]; ring
      rw [heq]
      exact (hf2.mul hrest).aestronglyMeasurable
    have hG_meas : AEStronglyMeasurable G
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      fun_prop
    have hG_int : Integrable G
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rw [integrable_prod_iff' hG_meas]
      constructor
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := hx
        have hinner_int : IntegrableOn
            (fun β : ℝ => (1 - β) ^ (b - 1) * β ^ (-b - 1) * x ^ b * exp (-x * (1 - β) / β))
            (Ioo 0 1) := by
          let g : ℝ → ℝ := fun y => x / (x + y)
          have hg_img : g '' Ioi (0 : ℝ) = Ioo 0 1 := by
            ext β
            simp only [mem_image, mem_Ioi, mem_Ioo, g]
            constructor
            · rintro ⟨y, hy, rfl⟩
              exact ⟨div_pos hx0 (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
            · rintro ⟨hβ0, hβ1⟩
              refine ⟨x * (1 - β) / β, by positivity, ?_⟩
              field_simp [hβ0.ne']; ring
          have hg_inj : InjOn g (Ioi (0 : ℝ)) := fun y₁ hy₁ y₂ hy₂ heq => by
            dsimp [g] at heq
            have h1 : x + y₁ ≠ 0 := by linarith [mem_Ioi.mp hy₁]
            have h2 : x + y₂ ≠ 0 := by linarith [mem_Ioi.mp hy₂]
            nlinarith [(div_eq_div_iff h1 h2).mp heq]
          have hg_deriv : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt g (-x / (x + y) ^ 2) (Ioi 0) y := by
            intro y hy
            have hxy : x + y ≠ 0 := by linarith [mem_Ioi.mp hy]
            have h1 : HasDerivAt (fun t : ℝ => x + t) 1 y := by
              simpa using (hasDerivAt_id y).const_add x
            exact (((hasDerivAt_const y x).div h1 hxy).congr_deriv (by ring)).hasDerivWithinAt
          rw [← hg_img,
            integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hg_deriv hg_inj]
          refine (Real.GammaIntegral_convergent hb).congr_fun ?_ measurableSet_Ioi
          intro y hy
          dsimp only
          have hy0 : 0 < y := hy
          have hxy : 0 < x + y := add_pos hx0 hy0
          rw [smul_eq_mul, abs_div, abs_neg, abs_of_pos hx0, abs_of_pos (sq_pos_of_pos hxy)]
          have h1g : 1 - g y = y / (x + y) := by dsimp [g]; field_simp [hxy.ne']; ring
          have hexp : -x * (1 - g y) / g y = -y := by
            rw [h1g]; dsimp [g]; field_simp [hxy.ne', hx0.ne']
          rw [hexp, h1g]
          dsimp [g]
          rw [Real.div_rpow hy0.le hxy.le, Real.div_rpow hx0.le hxy.le]
          have hxy_pow : (x + y) ^ (b - 1) * (x + y) ^ (-b - 1) = (x + y) ^ (-(2 : ℝ)) := by
            rw [← Real.rpow_add hxy]; congr 1; ring
          have hxy_sq : ((x + y) ^ 2)⁻¹ = (x + y) ^ (-(2 : ℝ)) := by
            rw [show ((x + y) ^ 2 : ℝ) = (x + y) ^ (2 : ℝ) by
                exact_mod_cast (Real.rpow_natCast (x + y) 2).symm,
              Real.rpow_neg hxy.le]
          have hx_pow : x * (x ^ (-b - 1) * x ^ b) = 1 := by
            rw [← Real.rpow_add hx0, show (-b - 1) + b = (-1 : ℝ) by ring,
              Real.rpow_neg_one, mul_inv_cancel₀ hx0.ne']
          symm
          calc x / (x + y) ^ 2 *
                (y ^ (b - 1) / (x + y) ^ (b - 1) * (x ^ (-b - 1) / (x + y) ^ (-b - 1)) *
                  x ^ b * exp (-y))
              = (x * (x ^ (-b - 1) * x ^ b)) *
                (((x + y) ^ 2)⁻¹ / ((x + y) ^ (b - 1) * (x + y) ^ (-b - 1))) *
                (exp (-y) * y ^ (b - 1)) := by ring
            _ = 1 * ((x + y) ^ (-(2 : ℝ)) / (x + y) ^ (-(2 : ℝ))) * (exp (-y) * y ^ (b - 1)) := by
                rw [hx_pow, hxy_pow, hxy_sq]
            _ = exp (-y) * y ^ (b - 1) := by
                rw [div_self (Real.rpow_pos_of_pos hxy _).ne', one_mul, one_mul]
        exact hinner_int.const_mul (M * (x ^ (a - 1) * exp (-x)))
      · have hnorm : ∀ x ∈ Ioi (0 : ℝ),
            (∫ β in Ioo (0 : ℝ) 1, ‖G (β, x)‖) =
              M * Real.Gamma b * (exp (-x) * x ^ (a - 1)) := by
          intro x hx
          have hx0 : 0 < x := hx
          have hrew : EqOn (fun β : ℝ => ‖G (β, x)‖)
              (fun β : ℝ => M * (x ^ (a - 1) * exp (-x)) *
                ((1 - β) ^ (b - 1) * β ^ (-b - 1) * x ^ b * exp (-x * (1 - β) / β))) (Ioo 0 1) := by
            intro β hβ
            dsimp only
            have hβ0 : 0 < β := hβ.1
            have hβ1 : 0 < 1 - β := sub_pos.mpr hβ.2
            have hnn : 0 ≤ G (β, x) := by
              dsimp [G]
              exact mul_nonneg (mul_nonneg hM (mul_nonneg (Real.rpow_nonneg hx0.le _) (exp_pos _).le))
                (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ1.le _)
                  (Real.rpow_nonneg hβ0.le _)) (Real.rpow_nonneg hx0.le _)) (exp_pos _).le)
            rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          rw [setIntegral_congr_fun measurableSet_Ioo hrew, integral_const_mul, hβ_eval x hx]
          ring
        have hdom_a : IntegrableOn (fun x : ℝ => M * Real.Gamma b * (exp (-x) * x ^ (a - 1)))
            (Ioi 0) := (Real.GammaIntegral_convergent ha).const_mul (M * Real.Gamma b)
        exact hdom_a.congr_fun (fun x hx => (hnorm x hx).symm) measurableSet_Ioi
    refine hG_int.mono' hK_meas ?_
    have hmem : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))),
        p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioi (0 : ℝ) := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)
    filter_upwards [hmem] with p ⟨hβ, hx⟩
    have hβ0 : 0 < p.1 := hβ.1
    have hβ1 : 0 < 1 - p.1 := sub_pos.mpr hβ.2
    have hx0 : 0 < p.2 := hx
    have hfac : 0 ≤ (p.2 ^ (a - 1) * exp (-p.2)) *
        ((1 - p.1) ^ (b - 1) * p.1 ^ (-b - 1) * p.2 ^ b * exp (-p.2 * (1 - p.1) / p.1)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (exp_pos _).le)
        (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ1.le _)
          (Real.rpow_nonneg hβ0.le _)) (Real.rpow_nonneg hx0.le _)) (exp_pos _).le)
    dsimp [Function.uncurry, K, G]
    rw [show f p.2 * (p.2 ^ (a - 1) * exp (-p.2)) *
        ((1 - p.1) ^ (b - 1) * p.1 ^ (-b - 1) * p.2 ^ b * exp (-p.2 * (1 - p.1) / p.1)) =
      f p.2 * ((p.2 ^ (a - 1) * exp (-p.2)) *
        ((1 - p.1) ^ (b - 1) * p.1 ^ (-b - 1) * p.2 ^ b * exp (-p.2 * (1 - p.1) / p.1))) by ring,
      abs_mul, abs_of_nonneg hfac]
    calc |f p.2| * ((p.2 ^ (a - 1) * exp (-p.2)) *
          ((1 - p.1) ^ (b - 1) * p.1 ^ (-b - 1) * p.2 ^ b * exp (-p.2 * (1 - p.1) / p.1)))
        ≤ M * ((p.2 ^ (a - 1) * exp (-p.2)) *
          ((1 - p.1) ^ (b - 1) * p.1 ^ (-b - 1) * p.2 ^ b * exp (-p.2 * (1 - p.1) / p.1))) :=
          mul_le_mul_of_nonneg_right (hf_bd p.2) hfac
      _ = M * (p.2 ^ (a - 1) * exp (-p.2)) *
          ((1 - p.1) ^ (b - 1) * p.1 ^ (-b - 1) * p.2 ^ b * exp (-p.2 * (1 - p.1) / p.1)) := by ring
  have hswap := integral_integral_swap hK_int
  change (Real.Gamma a * Real.Gamma b)⁻¹ *
      ∫ β in Ioo (0 : ℝ) 1, ∫ x in Ioi (0 : ℝ), K β x = _
  rw [hswap]
  have houter : EqOn (fun x : ℝ => ∫ β in Ioo (0 : ℝ) 1, K β x)
      (fun x : ℝ => Real.Gamma b * (f x * (x ^ (a - 1) * exp (-x)))) (Ioi 0) := by
    intro x hx
    dsimp [K]
    rw [integral_const_mul, hβ_eval x hx]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi houter, integral_const_mul]
  field_simp [hGa.ne', hGb.ne']

/-- Full Beta-Gamma collapse for `S ~ Gamma(3, 1)` and `B ~ Beta(1/2, 5/2)` (`stress-dilation.md`):
`E_{S, B}[exp(-(t m)² / (4 S B))] = exp(-t m)` for `t * m > 0`. -/
theorem beta_gamma_collapse {z : ℝ} (hz : 0 < z) :
    (∫ β in Ioo (0 : ℝ) 1,
        (Real.Gamma (3 : ℝ) / (Real.Gamma (1 / 2 : ℝ) * Real.Gamma (5 / 2 : ℝ))) *
          β ^ ((1 / 2 : ℝ) - 1) * (1 - β) ^ ((5 / 2 : ℝ) - 1) *
          ((Real.Gamma (3 : ℝ))⁻¹ *
            ∫ s in Ioi (0 : ℝ), exp (-z ^ 2 / (4 * (s * β))) * (s ^ ((3 : ℝ) - 1) * exp (-s)))) =
      exp (-z) := by
  let f : ℝ → ℝ := fun x => if 0 < x then exp (-z ^ 2 / (4 * x)) else 0
  have hf_meas : Measurable f := by
    refine Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have hf_bd : ∀ x, |f x| ≤ 1 := fun x => by
    dsimp [f]
    split_ifs with hx
    · rw [abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
    · simp
  have hbm := beta_gamma_marginal (a := (1 / 2 : ℝ)) (b := (5 / 2 : ℝ))
    (by norm_num) (by norm_num) f hf_meas zero_le_one hf_bd
  have hab : (1 / 2 : ℝ) + 5 / 2 = 3 := by norm_num
  rw [hab] at hbm
  have hLHS :
      (∫ β in Ioo (0 : ℝ) 1,
        (Real.Gamma (3 : ℝ) / (Real.Gamma (1 / 2 : ℝ) * Real.Gamma (5 / 2 : ℝ))) *
          β ^ ((1 / 2 : ℝ) - 1) * (1 - β) ^ ((5 / 2 : ℝ) - 1) *
          ((Real.Gamma (3 : ℝ))⁻¹ *
            ∫ s in Ioi (0 : ℝ), exp (-z ^ 2 / (4 * (s * β))) * (s ^ ((3 : ℝ) - 1) * exp (-s)))) =
      (∫ β in Ioo (0 : ℝ) 1,
        (Real.Gamma (3 : ℝ) / (Real.Gamma (1 / 2 : ℝ) * Real.Gamma (5 / 2 : ℝ))) *
          β ^ ((1 / 2 : ℝ) - 1) * (1 - β) ^ ((5 / 2 : ℝ) - 1) *
          ((Real.Gamma (3 : ℝ))⁻¹ *
            ∫ s in Ioi (0 : ℝ), f (s * β) * (s ^ ((3 : ℝ) - 1) * exp (-s)))) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun β hβ => ?_
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hsb : 0 < s * β := mul_pos hs hβ.1
    simp [f, hsb]
  rw [hLHS, hbm]
  have hRHS : (∫ x in Ioi (0 : ℝ), f x * (x ^ ((1 / 2 : ℝ) - 1) * exp (-x))) =
      ∫ x in Ioi (0 : ℝ), x ^ (-(1 / 2 : ℝ)) * exp (-x - z ^ 2 / (4 * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    simp only [f, hx0, ↓reduceIte]
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
      show -x - z ^ 2 / (4 * x) = -x + (-z ^ 2 / (4 * x)) by ring, Real.exp_add]
    ring
  rw [hRHS]
  exact gamma_half_laplace hz

/-! ## Section 3: Pointwise and mixture differentiation (`H = ⟨h⟩`, `H' = ⟨R⟩ - Var(h)`) -/

section TiltedMixture

/-- Pointwise derivative identities for `q(z) = exp(-z) (1 - a₀(z))`:
given `a₀' = a₀ - a₁` and `a₁' = a₁ - a₂`, the log-slope `h(t) = m (1 - a₁(tm))/(1 - a₀(tm))`
satisfies `q'(tm) · m = -h(t) q(tm)` and `h'(t) = R(t)`. -/
theorem pointwise_shell_derivatives {m t : ℝ} {a₀ a₁ a₂ : ℝ → ℝ}
    (ha₀_lt : a₀ (t * m) < 1)
    (hd₀ : HasDerivAt a₀ (a₀ (t * m) - a₁ (t * m)) (t * m))
    (hd₁ : HasDerivAt a₁ (a₁ (t * m) - a₂ (t * m)) (t * m)) :
    let q := fun u : ℝ => exp (-(u * m)) * (1 - a₀ (u * m))
    let h := fun u : ℝ => m * ((1 - a₁ (u * m)) / (1 - a₀ (u * m)))
    let R := m ^ 2 * ((a₂ (t * m) - 2 * a₁ (t * m) + a₀ (t * m)) / (1 - a₀ (t * m)) +
      ((a₁ (t * m) - a₀ (t * m)) / (1 - a₀ (t * m))) ^ 2)
    HasDerivAt q (-h t * q t) t ∧ HasDerivAt h R t := by
  intro q h R
  have hden : 1 - a₀ (t * m) ≠ 0 := (sub_pos.mpr ha₀_lt).ne'
  have hlin : HasDerivAt (fun u : ℝ => u * m) m t := by
    simpa using (hasDerivAt_id t).mul_const m
  have hda₀ : HasDerivAt (fun u : ℝ => a₀ (u * m)) ((a₀ (t * m) - a₁ (t * m)) * m) t :=
    hd₀.comp t hlin
  have hda₁ : HasDerivAt (fun u : ℝ => a₁ (u * m)) ((a₁ (t * m) - a₂ (t * m)) * m) t :=
    hd₁.comp t hlin
  have hexp : HasDerivAt (fun u : ℝ => exp (-(u * m))) (-m * exp (-(t * m))) t :=
    ((hlin.neg).exp).congr_deriv (by simp only [Pi.neg_apply]; ring)
  constructor
  · refine (hexp.mul (hda₀.const_sub 1)).congr_deriv ?_
    dsimp only [h, q]
    set A0 := a₀ (t * m)
    set A1 := a₁ (t * m)
    set E := exp (-(t * m))
    have hden' : 1 - A0 ≠ 0 := hden
    field_simp [hden']
    ring
  · have hnum : HasDerivAt (fun u : ℝ => 1 - a₁ (u * m)) (-((a₁ (t * m) - a₂ (t * m)) * m)) t :=
      hda₁.const_sub 1
    have hdenom : HasDerivAt (fun u : ℝ => 1 - a₀ (u * m)) (-((a₀ (t * m) - a₁ (t * m)) * m)) t :=
      hda₀.const_sub 1
    refine ((hnum.div hdenom hden).const_mul m).congr_deriv ?_
    dsimp [R]
    field_simp [hden]
    ring

/-- Mixture derivative identity `H = -Q'/Q = ⟨h⟩` and `H' = ⟨R⟩ - Var(h)` for any positive
tilted mixture `Q(t) = ∫ q(t, x) dν(x)` whose first two derivatives differentiate under the
integral sign. -/
theorem effective_cost_deriv {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {Q Q' Q'' : ℝ → ℝ} {t : ℝ} (hQpos : 0 < Q t)
    (hdQ : HasDerivAt Q (Q' t) t) (hdQ' : HasDerivAt Q' (Q'' t) t)
    (q h R : X → ℝ)
    (hq_int : Integrable q ν)
    (hh_int : Integrable (fun x => h x * q x) ν)
    (hh2_int : Integrable (fun x => h x ^ 2 * q x) ν)
    (hR_int : Integrable (fun x => R x * q x) ν)
    (hQ_eq : Q t = ∫ x, q x ∂ν)
    (hQ'_eq : Q' t = -∫ x, h x * q x ∂ν)
    (hQ''_eq : Q'' t = ∫ x, (h x ^ 2 - R x) * q x ∂ν) :
    let H := fun u => -Q' u / Q u
    let H_mean := (∫ x, h x * q x ∂ν) / Q t
    let R_mean := (∫ x, R x * q x ∂ν) / Q t
    let h_var := (∫ x, (h x - H_mean) ^ 2 * q x ∂ν) / Q t
    H t = H_mean ∧ HasDerivAt H (R_mean - h_var) t := by
  intro H H_mean R_mean h_var
  have hQne : Q t ≠ 0 := hQpos.ne'
  have hHt : H t = H_mean := by
    dsimp [H, H_mean]
    rw [hQ'_eq, neg_neg]
  refine ⟨hHt, ?_⟩
  have hdH : HasDerivAt H ((-Q'' t * Q t - (-Q' t) * Q' t) / (Q t) ^ 2) t :=
    (hdQ'.neg).div hdQ hQne
  convert hdH using 1
  -- Expand `h_var = (∫ h² q)/Q - H_mean²`
  have hvar_eq : h_var = (∫ x, h x ^ 2 * q x ∂ν) / Q t - H_mean ^ 2 := by
    dsimp [h_var]
    have hexp : ∀ x, (h x - H_mean) ^ 2 * q x =
        h x ^ 2 * q x - 2 * H_mean * (h x * q x) + H_mean ^ 2 * q x := fun x => by ring
    simp_rw [hexp]
    have i1 : Integrable (fun x => h x ^ 2 * q x - 2 * H_mean * (h x * q x)) ν :=
      hh2_int.sub (hh_int.const_mul _)
    rw [integral_add i1 (hq_int.const_mul _), integral_sub hh2_int (hh_int.const_mul _),
      integral_const_mul, integral_const_mul, ← hQ_eq]
    dsimp [H_mean]
    field_simp [hQne]
    ring
  have hQ''_split : Q'' t = (∫ x, h x ^ 2 * q x ∂ν) - (∫ x, R x * q x ∂ν) := by
    rw [hQ''_eq]
    have hsub : ∀ x, (h x ^ 2 - R x) * q x = h x ^ 2 * q x - R x * q x := fun x => by ring
    simp_rw [hsub]
    exact integral_sub hh2_int hR_int
  rw [hvar_eq, hQ''_split, hQ'_eq]
  dsimp [H_mean, R_mean]
  field_simp [hQne]
  ring

/-! ## Section 4: Tilted mean convergence `H(t) → Γ` and redistribution sandwich -/

/-- Tilted mass mean convergence: if `ν` is supported on `[Γ, ∞)` (`Γ ≥ 0`), puts positive
measure on every `[Γ, Γ + δ]` (`δ > 0`), and `q(z)` satisfies `1 - ρ ≤ q(z) exp(z) ≤ 1` (`ρ < 1`),
then the `q(tm)`-tilted mean of `m` converges to `Γ` as `t → ∞`. -/
theorem tilted_mass_tendsto {ν : Measure ℝ} {Γ ρ t₀ : ℝ}
    (hΓ : 0 ≤ Γ) (_hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ht₀ : 0 < t₀)
    (hsupp : ∀ᵐ m ∂ν, Γ ≤ m)
    (hpos : ∀ δ > 0, 0 < ν (Icc Γ (Γ + δ)))
    (hfin_loc : ∀ δ > 0, ν (Icc Γ (Γ + δ)) ≠ ⊤)
    (q : ℝ → ℝ) (hq_meas : Measurable q)
    (hq_lo : ∀ z ≥ 0, (1 - ρ) * exp (-z) ≤ q z)
    (hq_hi : ∀ z ≥ 0, q z ≤ exp (-z))
    (hint0 : Integrable (fun m => exp (-t₀ * m)) ν)
    (hint1 : Integrable (fun m => m * exp (-t₀ * m)) ν) :
    Tendsto (fun t : ℝ => (∫ m, m * q (t * m) ∂ν) / (∫ m, q (t * m) ∂ν)) atTop (𝓝 Γ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Split the numerator above and below `Γ + ε / 2` and compare the tail against `[Γ, Γ + ε / 4]`.
  set δ := ε / 4
  have hδ : 0 < δ := by positivity
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hμδ_pos : 0 < ν.real (Icc Γ (Γ + δ)) :=
    ENNReal.toReal_pos (hpos δ hδ).ne' (hfin_loc δ hδ)
  -- For `t ≥ t₀ + 1`, `∫_{m > Γ + 2δ} (m - Γ) exp(-tm) dν ≤ exp(-(t - t₀)(Γ + 2δ)) * I_tail`
  -- while `∫ q(tm) dν ≥ (1 - ρ) * exp(-t(Γ + δ)) * ν.real [Γ, Γ + δ]`.
  -- Their ratio is at most `C * exp(-t δ) → 0`.
  set I₁ : ℝ := ∫ m, |m - Γ| * exp (-t₀ * m) ∂ν
  have hI₁_int : Integrable (fun m => |m - Γ| * exp (-t₀ * m)) ν := by
    have hlin : Integrable (fun m => (m - Γ) * exp (-t₀ * m)) ν := by
      have : (fun m => (m - Γ) * exp (-t₀ * m)) = fun m => m * exp (-t₀ * m) - Γ * exp (-t₀ * m) := by
        ext m; ring
      rw [this]
      exact hint1.sub (hint0.const_mul Γ)
    refine hlin.norm.congr (Eventually.of_forall fun m => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun m => mul_nonneg (abs_nonneg _) (exp_pos _).le
  set A : ℝ := I₁ * exp (t₀ * (Γ + 2 * δ)) / ((1 - ρ) * ν.real (Icc Γ (Γ + δ)))
  have hA_nn : 0 ≤ A := div_nonneg (mul_nonneg hI₁_nn (exp_pos _).le) (mul_pos h1ρ hμδ_pos).le
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, ∀ t ≥ T₀, A * exp (-t * δ) < ε / 2 := by
    have hlim : Tendsto (fun t : ℝ => A * exp (-t * δ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => t * δ) atTop atTop :=
        Tendsto.atTop_mul_const hδ tendsto_id
      have hneg : Tendsto (fun t : ℝ => -t * δ) atTop atBot := by
        simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp h1
      simpa using (tendsto_exp_atBot.comp hneg).const_mul A
    have hev := hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))
    rwa [eventually_atTop] at hev
  refine ⟨max t₀ T₀, fun t ht => ?_⟩
  have ht_t₀ : t₀ ≤ t := le_trans (le_max_left _ _) ht
  have ht_T₀ : T₀ ≤ t := le_trans (le_max_right _ _) ht
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht_t₀
  -- Integrability of `q(tm)` and `m * q(tm)` for `t ≥ t₀`
  have hq_nn : ∀ᵐ m ∂ν, 0 ≤ q (t * m) := by
    filter_upwards [hsupp] with m hm
    exact le_trans (mul_nonneg h1ρ.le (exp_pos _).le) (hq_lo _ (mul_nonneg ht_pos.le (hΓ.trans hm)))
  have hq_le_t₀ : ∀ᵐ m ∂ν, q (t * m) ≤ exp (-t₀ * m) := by
    filter_upwards [hsupp] with m hm
    have hm0 : 0 ≤ m := hΓ.trans hm
    exact (hq_hi _ (mul_nonneg ht_pos.le hm0)).trans (exp_le_exp.mpr (by nlinarith))
  have hq_int : Integrable (fun m => q (t * m)) ν := by
    refine hint0.mono' (hq_meas.comp (measurable_const.mul measurable_id)).aestronglyMeasurable ?_
    filter_upwards [hq_nn, hq_le_t₀] with m hnn hle
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hle
  have hmq_int : Integrable (fun m => m * q (t * m)) ν := by
    refine hint1.mono' (measurable_id.mul (hq_meas.comp (measurable_const.mul measurable_id))).aestronglyMeasurable ?_
    filter_upwards [hsupp, hq_nn, hq_le_t₀] with m hm hnn hle
    have hm0 : 0 ≤ m := hΓ.trans hm
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm0 hnn)]
    exact mul_le_mul_of_nonneg_left hle hm0
  -- Denominator lower bound: `∫ q(tm) dν ≥ (1 - ρ) * exp(-t(Γ + δ)) * ν.real [Γ, Γ + δ] > 0`
  have hden_lo : (1 - ρ) * exp (-t * (Γ + δ)) * ν.real (Icc Γ (Γ + δ)) ≤ ∫ m, q (t * m) ∂ν := by
    have hset : ∫ m in Icc Γ (Γ + δ), q (t * m) ∂ν ≤ ∫ m, q (t * m) ∂ν :=
      setIntegral_le_integral hq_int hq_nn
    have hconst : (1 - ρ) * exp (-t * (Γ + δ)) * ν.real (Icc Γ (Γ + δ)) ≤
        ∫ m in Icc Γ (Γ + δ), q (t * m) ∂ν := by
      have hci : IntegrableOn (fun _ : ℝ => (1 - ρ) * exp (-t * (Γ + δ))) (Icc Γ (Γ + δ)) ν :=
        integrableOn_const (hfin_loc δ hδ)
      have hpw : ∀ m ∈ Icc Γ (Γ + δ), (1 - ρ) * exp (-t * (Γ + δ)) ≤ q (t * m) := fun m hm => by
        have hm0 : 0 ≤ m := hΓ.trans hm.1
        have hexp : exp (-t * (Γ + δ)) ≤ exp (-(t * m)) := exp_le_exp.mpr (by nlinarith [hm.2])
        exact (mul_le_mul_of_nonneg_left hexp h1ρ.le).trans (hq_lo _ (mul_nonneg ht_pos.le hm0))
      have := setIntegral_mono_on hci hq_int.integrableOn measurableSet_Icc hpw
      simpa [setIntegral_const, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using this
    exact hconst.trans hset
  have hden_pos : 0 < ∫ m, q (t * m) ∂ν :=
    lt_of_lt_of_le (mul_pos (mul_pos h1ρ (exp_pos _)) hμδ_pos) hden_lo
  -- Lower bound: `(∫ m q(tm)) / (∫ q(tm)) ≥ Γ`
  have hmean_ge : Γ ≤ (∫ m, m * q (t * m) ∂ν) / (∫ m, q (t * m) ∂ν) := by
    rw [le_div_iff₀ hden_pos, ← integral_const_mul]
    refine integral_mono_ae (hq_int.const_mul Γ) hmq_int ?_
    filter_upwards [hsupp, hq_nn] with m hm hnn
    exact mul_le_mul_of_nonneg_right hm hnn
  -- Upper bound: `∫ (m - Γ) q(tm) dν ≤ 2δ * ∫ q(tm) dν + ∫_{m > Γ + 2δ} (m - Γ) exp(-tm) dν`
  have hdiff_int : Integrable (fun m => (m - Γ) * q (t * m)) ν := by
    have : (fun m => (m - Γ) * q (t * m)) = fun m => m * q (t * m) - Γ * q (t * m) := by
      ext m; ring
    rw [this]
    exact hmq_int.sub (hq_int.const_mul Γ)
  have hnum_upper : ∫ m, (m - Γ) * q (t * m) ∂ν ≤
      2 * δ * (∫ m, q (t * m) ∂ν) + exp (-(t - t₀) * (Γ + 2 * δ)) * I₁ := by
    have hmaj : Integrable (fun m => 2 * δ * q (t * m) +
        exp (-(t - t₀) * (Γ + 2 * δ)) * (|m - Γ| * exp (-t₀ * m))) ν :=
      (hq_int.const_mul _).add (hI₁_int.const_mul _)
    have hpw : ∀ᵐ m ∂ν, (m - Γ) * q (t * m) ≤
        2 * δ * q (t * m) + exp (-(t - t₀) * (Γ + 2 * δ)) * (|m - Γ| * exp (-t₀ * m)) := by
      filter_upwards [hsupp, hq_nn] with m hm hnn
      have hm0 : 0 ≤ m := hΓ.trans hm
      by_cases hle : m ≤ Γ + 2 * δ
      · have h1 : (m - Γ) * q (t * m) ≤ 2 * δ * q (t * m) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
        have h2 : 0 ≤ exp (-(t - t₀) * (Γ + 2 * δ)) * (|m - Γ| * exp (-t₀ * m)) :=
          mul_nonneg (exp_pos _).le (mul_nonneg (abs_nonneg _) (exp_pos _).le)
        linarith
      · push Not at hle
        have hqhi := hq_hi (t * m) (mul_nonneg ht_pos.le hm0)
        have hexp : exp (-(t * m)) ≤ exp (-(t - t₀) * (Γ + 2 * δ)) * exp (-t₀ * m) := by
          rw [← Real.exp_add]
          exact exp_le_exp.mpr (by nlinarith)
        have habs : |m - Γ| = m - Γ := abs_of_nonneg (by linarith)
        have h1 : (m - Γ) * q (t * m) ≤
            exp (-(t - t₀) * (Γ + 2 * δ)) * (|m - Γ| * exp (-t₀ * m)) := by
          rw [habs]
          have hmΓ : 0 ≤ m - Γ := by linarith
          calc (m - Γ) * q (t * m) ≤ (m - Γ) * exp (-(t * m)) :=
                mul_le_mul_of_nonneg_left hqhi hmΓ
            _ ≤ (m - Γ) * (exp (-(t - t₀) * (Γ + 2 * δ)) * exp (-t₀ * m)) :=
                mul_le_mul_of_nonneg_left hexp hmΓ
            _ = exp (-(t - t₀) * (Γ + 2 * δ)) * ((m - Γ) * exp (-t₀ * m)) := by ring
        have h2 : 0 ≤ 2 * δ * q (t * m) := mul_nonneg (by positivity) hnn
        linarith
    have hint_le := integral_mono_ae hdiff_int hmaj hpw
    rw [integral_add (hq_int.const_mul _) (hI₁_int.const_mul _),
      integral_const_mul, integral_const_mul] at hint_le
    exact hint_le
  have hmean_sub : (∫ m, m * q (t * m) ∂ν) / (∫ m, q (t * m) ∂ν) - Γ =
      (∫ m, (m - Γ) * q (t * m) ∂ν) / (∫ m, q (t * m) ∂ν) := by
    have hsplit : ∫ m, (m - Γ) * q (t * m) ∂ν =
        (∫ m, m * q (t * m) ∂ν) - Γ * ∫ m, q (t * m) ∂ν := by
      have : (fun m => (m - Γ) * q (t * m)) = fun m => m * q (t * m) - Γ * q (t * m) := by
        ext m; ring
      rw [this, integral_sub hmq_int (hq_int.const_mul Γ), integral_const_mul]
    rw [hsplit, sub_div, mul_div_cancel_right₀ Γ hden_pos.ne']
  have htail_le : exp (-(t - t₀) * (Γ + 2 * δ)) * I₁ / (∫ m, q (t * m) ∂ν) ≤ A * exp (-t * δ) := by
    have hnum_nn : 0 ≤ exp (-(t - t₀) * (Γ + 2 * δ)) * I₁ :=
      mul_nonneg (exp_pos _).le hI₁_nn
    calc exp (-(t - t₀) * (Γ + 2 * δ)) * I₁ / (∫ m, q (t * m) ∂ν)
        ≤ exp (-(t - t₀) * (Γ + 2 * δ)) * I₁ /
            ((1 - ρ) * exp (-t * (Γ + δ)) * ν.real (Icc Γ (Γ + δ))) :=
          div_le_div_of_nonneg_left hnum_nn (mul_pos (mul_pos h1ρ (exp_pos _)) hμδ_pos) hden_lo
      _ = A * exp (-t * δ) := by
          dsimp [A]
          have hexp_eq : exp (-(t - t₀) * (Γ + 2 * δ)) / exp (-t * (Γ + δ)) =
              exp (t₀ * (Γ + 2 * δ)) * exp (-t * δ) := by
            rw [← Real.exp_sub, ← Real.exp_add]
            congr 1; ring
          have hstep : exp (-(t - t₀) * (Γ + 2 * δ)) * I₁ /
                ((1 - ρ) * exp (-t * (Γ + δ)) * ν.real (Icc Γ (Γ + δ))) =
              (exp (-(t - t₀) * (Γ + 2 * δ)) / exp (-t * (Γ + δ))) *
                (I₁ / ((1 - ρ) * ν.real (Icc Γ (Γ + δ)))) := by
            field_simp [h1ρ.ne', hμδ_pos.ne', (exp_pos _).ne']
          rw [hstep, hexp_eq]
          ring
  have hdist : (∫ m, m * q (t * m) ∂ν) / (∫ m, q (t * m) ∂ν) - Γ < ε := by
    rw [hmean_sub]
    have h1 : (∫ m, (m - Γ) * q (t * m) ∂ν) / (∫ m, q (t * m) ∂ν) ≤
        2 * δ + exp (-(t - t₀) * (Γ + 2 * δ)) * I₁ / (∫ m, q (t * m) ∂ν) := by
      calc (∫ m, (m - Γ) * q (t * m) ∂ν) / (∫ m, q (t * m) ∂ν)
          ≤ (2 * δ * (∫ m, q (t * m) ∂ν) + exp (-(t - t₀) * (Γ + 2 * δ)) * I₁) /
              (∫ m, q (t * m) ∂ν) :=
            div_le_div_of_nonneg_right hnum_upper hden_pos.le
        _ = 2 * δ + exp (-(t - t₀) * (Γ + 2 * δ)) * I₁ / (∫ m, q (t * m) ∂ν) := by
            field_simp [hden_pos.ne']
    have h2 := hT₀ t ht_T₀
    dsimp [δ] at h1 h2 ⊢
    linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmean_ge)]
  exact hdist

/-- If `H(t) = ⟨m⟩_t - ⟨m - h⟩_t` where `⟨m⟩_t → Γ` and `0 ≤ ⟨m - h⟩_t ≤ c / t`,
then `H(t) → Γ` as `t → ∞`. -/
theorem effective_cost_tendsto {M H : ℝ → ℝ} {Γ c : ℝ} (_hc : 0 ≤ c)
    (hM : Tendsto M atTop (𝓝 Γ))
    (hdiff : ∀ᶠ t : ℝ in atTop, 0 ≤ M t - H t ∧ M t - H t ≤ c / t) :
    Tendsto H atTop (𝓝 Γ) := by
  have hlo : Tendsto (fun t : ℝ => M t - c / t) atTop (𝓝 Γ) := by
    simpa using hM.sub (tendsto_const_nhds.div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hM ?_ ?_
  · filter_upwards [hdiff] with t ht; linarith
  · filter_upwards [hdiff] with t ht; linarith

/-- Integrated redistribution sandwich (`docs/ym/wightman/stress-dilation.md`):
given `H'(t) = Rbar(t) - V(t)` on `[T, ∞)`, `0 ≤ Rbar(t) ≤ C / t²`, `0 ≤ V(t)`,
and `H(t) → Γ`, the redistribution variance `V` is integrable on `[T, ∞)` and satisfies
`H(T) - ∫_T^∞ V(t) dt ≤ Γ ≤ H(T) + C / T - ∫_T^∞ V(t) dt`. -/
theorem integrated_redistribution_sandwich {H Rbar V : ℝ → ℝ} {T Γ C : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C)
    (hderiv : ∀ t ≥ T, HasDerivAt H (Rbar t - V t) t)
    (hR_int : ∀ U ≥ T, IntervalIntegrable Rbar volume T U)
    (hV_int : ∀ U ≥ T, IntervalIntegrable V volume T U)
    (hR_nn : ∀ t ≥ T, 0 ≤ Rbar t)
    (hR_le : ∀ t ≥ T, Rbar t ≤ C / t ^ 2)
    (hV_nn : ∀ t ≥ T, 0 ≤ V t)
    (hH_lim : Tendsto H atTop (𝓝 Γ)) :
    (∀ U ≥ T, H T - ∫ t in T..U, V t ≤ H U ∧ H U ≤ H T + C * (1 / T - 1 / U) - ∫ t in T..U, V t) ∧
    (∃ I : ℝ, Tendsto (fun U => ∫ t in T..U, V t) atTop (𝓝 I) ∧
      H T - I ≤ Γ ∧ Γ ≤ H T + C / T - I) := by
  have hfinite : ∀ U ≥ T,
      H T - ∫ t in T..U, V t ≤ H U ∧ H U ≤ H T + C * (1 / T - 1 / U) - ∫ t in T..U, V t := by
    intro U hU
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hderiv t (by rw [Set.uIcc_of_le hU] at ht; exact ht.1))
      ((hR_int U hU).sub (hV_int U hU))
    rw [intervalIntegral.integral_sub (hR_int U hU) (hV_int U hU)] at hftc
    have hR0 : 0 ≤ ∫ t in T..U, Rbar t :=
      intervalIntegral.integral_nonneg hU (fun t ht => hR_nn t ht.1)
    have hinv_int : ∫ t in T..U, C / t ^ 2 = C * (1 / T - 1 / U) := by
      have hderiv_inv : ∀ t ∈ Set.uIcc T U, HasDerivAt (fun x : ℝ => -C / x) (C / t ^ 2) t := by
        intro t ht
        rw [Set.uIcc_of_le hU] at ht
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hT ht.1).ne'
        have hd := (hasDerivAt_const t (-C)).div (hasDerivAt_id t) ht0
        exact hd.congr_deriv (by simp only [id_eq]; field_simp [ht0]; ring)
      have hcont : ContinuousOn (fun t : ℝ => C / t ^ 2) (Set.uIcc T U) := by
        intro t ht
        rw [Set.uIcc_of_le hU] at ht
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hT ht.1).ne'
        exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht0)).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_inv
        (hcont.intervalIntegrable)]
      ring
    have hR_upper : ∫ t in T..U, Rbar t ≤ C * (1 / T - 1 / U) := by
      rw [← hinv_int]
      have hcont : ContinuousOn (fun t : ℝ => C / t ^ 2) (Set.uIcc T U) := by
        intro t ht
        rw [Set.uIcc_of_le hU] at ht
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hT ht.1).ne'
        exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht0)).continuousWithinAt
      exact intervalIntegral.integral_mono_on hU (hR_int U hU) hcont.intervalIntegrable
        (fun t ht => hR_le t ht.1)
    constructor <;> linarith
  refine ⟨hfinite, ?_⟩
  -- Monotonicity and upper boundedness of `F(U) = ∫_T^U V t dt` on `[T, ∞)` gives a limit `I`.
  let F : ℝ → ℝ := fun U => ∫ t in T..U, V t
  -- Obtain a finite upper bound on `F` from `H(U) → Γ`
  have hH_bdd : ∃ B : ℝ, ∀ U ≥ T, B ≤ H U := by
    have hev := hH_lim.eventually (lt_mem_nhds (by linarith : Γ - 1 < Γ))
    rw [eventually_atTop] at hev
    obtain ⟨U₀, hU₀⟩ := hev
    have hcontH : ContinuousOn H (Icc T (max T U₀)) := fun t ht =>
      (hderiv t ht.1).continuousAt.continuousWithinAt
    obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (le_max_left T U₀)) hcontH
    refine ⟨min (H B₀) (Γ - 1), fun U hU => ?_⟩
    by_cases hle : U ≤ max T U₀
    · exact le_trans (min_le_left _ _) (hB₀.2 ⟨hU, hle⟩)
    · push Not at hle
      exact le_trans (min_le_right _ _) (hU₀ U (le_trans (le_max_right _ _) hle.le)).le
  obtain ⟨B, hB⟩ := hH_bdd
  -- Restrict `F` to `[T, ∞)` by clamping at `T` so `tendsto_atTop_ciSup` applies directly
  let G : ℝ → ℝ := fun U => ∫ t in T..(max T U), V t
  have hG_mono : Monotone G := fun U₁ U₂ hle => by
    dsimp [G]
    have h1 : T ≤ max T U₁ := le_max_left _ _
    have h2 : max T U₁ ≤ max T U₂ := max_le_max_left T hle
    have hT2 : T ≤ max T U₂ := h1.trans h2
    have hV2 : IntervalIntegrable V volume (max T U₁) (max T U₂) :=
      (hV_int (max T U₂) hT2).mono_set (by
        rw [Set.uIcc_of_le hT2, Set.uIcc_of_le h2]
        exact Set.Icc_subset_Icc_left h1)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hV_int (max T U₁) h1) hV2
    have hnn : 0 ≤ ∫ t in (max T U₁)..(max T U₂), V t :=
      intervalIntegral.integral_nonneg h2 (fun t ht => hV_nn t (h1.trans ht.1))
    linarith
  have hG_bdd : BddAbove (Set.range G) := by
    refine ⟨H T + C / T - B, ?_⟩
    rintro _ ⟨U, rfl⟩
    dsimp [G]
    have hU : T ≤ max T U := le_max_left _ _
    have h2 := (hfinite (max T U) hU).2
    have hB' := hB (max T U) hU
    have hUpos : 0 < max T U := lt_of_lt_of_le hT hU
    have hsub : 1 / T - 1 / max T U ≤ 1 / T := by
      have : 0 ≤ 1 / max T U := by positivity
      linarith
    have hCmul : C * (1 / T - 1 / max T U) ≤ C / T := by
      calc C * (1 / T - 1 / max T U) ≤ C * (1 / T) := mul_le_mul_of_nonneg_left hsub hC
        _ = C / T := by ring
    linarith
  set I := ⨆ U, G U
  have hG_lim : Tendsto G atTop (𝓝 I) := tendsto_atTop_ciSup hG_mono hG_bdd
  have hF_lim : Tendsto F atTop (𝓝 I) := by
    refine hG_lim.congr' ?_
    filter_upwards [eventually_ge_atTop T] with U hU
    simp [F, G, max_eq_right hU]
  refine ⟨I, hF_lim, ?_, ?_⟩
  · have hlim_lhs : Tendsto (fun U => H T - F U) atTop (𝓝 (H T - I)) :=
      tendsto_const_nhds.sub hF_lim
    exact le_of_tendsto_of_tendsto hlim_lhs hH_lim
      (by filter_upwards [eventually_ge_atTop T] with U hU; exact (hfinite U hU).1)
  · have hlim_rhs : Tendsto (fun U => H T + C * (1 / T - 1 / U) - F U) atTop
        (𝓝 (H T + C / T - I)) := by
      have h1U : Tendsto (fun U : ℝ => (1 : ℝ) / U) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hC_lim : Tendsto (fun U : ℝ => C * (1 / T - 1 / U)) atTop (𝓝 (C / T)) := by
        have hsub : Tendsto (fun U : ℝ => (1 : ℝ) / T - 1 / U) atTop (𝓝 (1 / T - 0)) :=
          (tendsto_const_nhds (x := (1 : ℝ) / T)).sub h1U
        simpa [sub_zero, div_eq_mul_inv] using hsub.const_mul C
      exact (tendsto_const_nhds.add hC_lim).sub hF_lim
    exact le_of_tendsto_of_tendsto hH_lim hlim_rhs
      (by filter_upwards [eventually_ge_atTop T] with U hU; exact (hfinite U hU).2)

/-! ## Section 5: Exact power-law spectral control (`m^{p-1} dm`) -/

/-- Scaling law for a power-law spectral density `m^{p-1} dm` (`p > 0`):
`Q(t) = ∫_{0}^∞ q(t m) m^{p-1} dm = c_p · t⁻ᵖ` where `c_p = ∫_{0}^∞ q(z) z^{p-1} dz`. -/
theorem power_density_scaling (q : ℝ → ℝ) {p t : ℝ} (ht : 0 < t) :
    (∫ m in Ioi (0 : ℝ), q (t * m) * m ^ (p - 1)) =
      t ^ (-p) * ∫ z in Ioi (0 : ℝ), q z * z ^ (p - 1) := by
  have hcomp := integral_comp_mul_left_Ioi (fun z : ℝ => q z * z ^ (p - 1)) (0 : ℝ) ht
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hrew : (∫ m in Ioi (0 : ℝ), q (t * m) * (t * m) ^ (p - 1)) =
      t ^ (p - 1) * ∫ m in Ioi (0 : ℝ), q (t * m) * m ^ (p - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun m hm => ?_
    rw [Real.mul_rpow ht.le (le_of_lt hm)]
    ring
  rw [hrew] at hcomp
  have htpow_pos : 0 < t ^ (p - 1) := Real.rpow_pos_of_pos ht _
  have hmul := congrArg (fun w => (t ^ (p - 1))⁻¹ * w) hcomp
  rw [← mul_assoc, inv_mul_cancel₀ htpow_pos.ne', one_mul] at hmul
  rw [hmul, ← mul_assoc]
  congr 1
  rw [← Real.rpow_neg ht.le, ← Real.rpow_neg_one t, ← Real.rpow_add ht]
  congr 1; ring

/-- Exact effective cost and redistribution variance for a power-law observable `Q(t) = c · t⁻ᵖ`
(`c > 0`, `t > 0`): `H(t) = -Q'(t)/Q(t) = p / t`, `H'(t) = -p / t²`, and therefore
`H'(t) = Rbar - V` implies `V = Rbar + p / t²` identically (`docs/ym/wightman/stress-dilation.md`). -/
theorem power_density_variance {c p t Rbar V : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hH' : HasDerivAt (fun u : ℝ => -(c * (-p * u ^ (-p - 1))) / (c * u ^ (-p))) (Rbar - V) t) :
    -(c * (-p * t ^ (-p - 1))) / (c * t ^ (-p)) = p / t ∧
    V = Rbar + p / t ^ 2 := by
  have hsimp : ∀ u ∈ Ioi (0 : ℝ),
      -(c * (-p * u ^ (-p - 1))) / (c * u ^ (-p)) = p / u := by
    intro u hu
    have hu0 : 0 < u := hu
    have hpow : u ^ (-p - 1) = u ^ (-p) * u⁻¹ := by
      rw [← Real.rpow_neg_one u, ← Real.rpow_add hu0]; congr 1
    rw [hpow]
    have hup : u ^ (-p) ≠ 0 := (Real.rpow_pos_of_pos hu0 _).ne'
    field_simp [hc.ne', hup, hu0.ne']
  have hH_val : -(c * (-p * t ^ (-p - 1))) / (c * t ^ (-p)) = p / t := hsimp t ht
  have hderiv_pu : HasDerivAt (fun u : ℝ => p / u) (-p / t ^ 2) t := by
    exact ((hasDerivAt_const t p).div (hasDerivAt_id t) ht.ne').congr_deriv
      (by simp only [id_eq]; field_simp [ht.ne']; ring)
  have hderiv_eq : HasDerivAt (fun u : ℝ => -(c * (-p * u ^ (-p - 1))) / (c * u ^ (-p)))
      (-p / t ^ 2) t := by
    refine hderiv_pu.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact hsimp u hu
  have heq := hH'.unique hderiv_eq
  rw [neg_div] at heq
  exact ⟨hH_val, by linarith⟩

end TiltedMixture

end YMMassGap.DilationAnalytic
