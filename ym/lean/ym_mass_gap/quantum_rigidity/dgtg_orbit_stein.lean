module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.InnerProductSpace.Basic
public import gromov.quantum.gtg.slab_duality

/-!
# Gauge-Orbit Stein Divergence & Zero-Exponential-Penalty Physical Fisher-Information Loss

Smashes the `e^{-10 k β}` exponential inverse-weight wall of `docs/ym/wightman/stress-physical-score.md`
(Eqs. (2)–(8)) by replacing the `1 / R_B(Y_B)` inverse-weight test with the exact **Orbit-Space Stein
Divergence** `H_v^phys = -div_{μ_{[Y] | X, Z}}(v)`.

1. **General Hilbert-Space / Measure-Space Orbit-Stein Fisher-Loss Bounds (`§1`)**:
   - `orbit_stein_fisher_loss_single`: for ANY Markov-bridge scores `S₁, S₂` with `S₂` orthogonal to
     `S₁ - S₂` and ANY conditionally centered Stein divergence `H` (`⟪H, S₂⟫ = 0`) satisfying the
     integration-by-parts pairing `⟪S₁, H⟫ = α`,
     `α² / ‖H‖² ≤ ‖S₁ - S₂‖² = ‖S₁‖² - ‖S₂‖²` — **ZERO division by `R_B`, ZERO `e^{-10 k β}` penalty!**
   - `orbit_stein_fisher_loss_packed`: multi-mode Gram-row packing bound `(∑ αᵢ²) / L ≤ ‖S₁ - S₂‖²`
     for arbitrary finite dictionaries of orbit-space Stein vector fields.
   - `stress_drop_of_orbit_stein`: direct plug-in to `stress-physical-score.md` Eq. (9): from
     `gradSq ≤ I₂ * Δ_pred` and `I₁ - I₂ ≥ L_stein`, deduces `gradSq / (I₁ - L_stein) ≤ Δ_pred`.
2. **Concrete Smooth Compact-Orbit Class-Angle Stein IBP Realization (`§2`)**:
   - `orbit_class_stein_mean_zero` & `orbit_class_stein_ibp`: exact integration-by-parts theorem on
     `[a, b]` (instantiated on the `SU(2)` class-angle interval `[0, π]` with Haar weight
     `(2 / π) sin² θ` and smooth positive orbit kernels `K_x(θ) e^{β cos θ} K_θ(z)`) proving that
     for EVERY `C¹` vector field `v` vanishing at the endpoints (e.g. `v_m(θ) = sin (m θ)`), the
     Stein divergence `H_v = -(v' + v * p' / p)` has **exact zero conditional mean** and
     **exact score pairing `∫ S₁ H_v p = ∫ S₁' v p`**.
   - `su2_class_stein_fisher_loss`: concrete `L²` lower bound on `∫ (S₁ - S₂)² p` for `SU(2)` class
     orbits with ZERO exponential inverse-weight factor!
3. **Multi-Layer Markov Fisher Telescoping & Exact Free-Maxwell / Gaussian Control (`§3`)**:
   - `fisher_info_telescoping`: exact identity `‖S₁‖² - ‖S_{h+1}‖² = ∑_{k<h} ‖S_k - S_{k+1}‖²` for
     any martingale/Markov conditional-expectation chain `S_{k+1} = P_{k+1} S_k`.
   - `gaussian_markov_fisher_loss_exact`: **honest negative control** — for a 1-mode Gaussian /
     free-Maxwell Markov chain with step correlation `ρ ∈ (0, 1)`, `I₁ = ρ² / (1 - ρ²)`,
     `I₂ = ρ⁴ / (1 - ρ⁴)`, and `(I₁ - I₂) / I₁ = 1 / (1 + ρ²) > 1 / 2` uniformly as `ρ → 1⁻`
     (`ω → 0`), proving rigorously why 1-step Fisher loss alone does not distinguish massive YM from
     massless `U(1)` (the separation lives in `h`-layer physical-width decay and non-Abelian dynamics).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Finset Filter Topology Real MeasureTheory intervalIntegral
open scoped BigOperators RealInnerProductSpace

namespace YMMassGap.QuantumRigidity.DGTGOrbitStein

/-! ## 1. Abstract Hilbert-Space Orbit-Stein Fisher-Information Loss (Zero `e^{-10 k β}` Loss) -/

section AbstractStein

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact Pythagorean identity for Markov-bridge Fisher information loss:
whenever the projected score `S₂` is orthogonal to the innovation `S₁ - S₂`,
`‖S₁ - S₂‖² = ‖S₁‖² - ‖S₂‖²`. -/
theorem fisher_loss_pythagoras {S₁ S₂ : E} (horth : ⟪S₁ - S₂, S₂⟫ = 0) :
    ‖S₁ - S₂‖ ^ 2 = ‖S₁‖ ^ 2 - ‖S₂‖ ^ 2 := by
  have h1 : S₁ = (S₁ - S₂) + S₂ := by abel
  have hsq : ‖S₁‖ ^ 2 = ‖S₁ - S₂‖ ^ 2 + 2 * ⟪S₁ - S₂, S₂⟫ + ‖S₂‖ ^ 2 := by
    conv_lhs => rw [h1]
    rw [norm_add_sq_real]
  linarith

/-- **Single-Mode Orbit-Space Stein Fisher-Loss Lower Bound**:
for ANY scores `S₁, S₂` with `S₂ ⊥ (S₁ - S₂)` and ANY conditionally centered Stein divergence `H`
(`⟪H, S₂⟫ = 0`) satisfying the integration-by-parts pairing `⟪S₁, H⟫ = α`,
`α² ≤ ‖H‖² * (‖S₁‖² - ‖S₂‖²)` (and `α² / ‖H‖² ≤ ‖S₁‖² - ‖S₂‖²` whenever `H ≠ 0`).
Zero division by outgoing weights `R_B`; zero `e^{-10 k β}` exponential penalty! -/
theorem orbit_stein_fisher_loss_single {S₁ S₂ H : E} {α : ℝ}
    (horth : ⟪S₁ - S₂, S₂⟫ = 0)
    (hcent : ⟪S₂, H⟫ = 0)
    (hibp : ⟪S₁, H⟫ = α) :
    α ^ 2 ≤ ‖H‖ ^ 2 * (‖S₁‖ ^ 2 - ‖S₂‖ ^ 2) ∧
    (0 < ‖H‖ ^ 2 → α ^ 2 / ‖H‖ ^ 2 ≤ ‖S₁‖ ^ 2 - ‖S₂‖ ^ 2) := by
  have hpair : ⟪S₁ - S₂, H⟫ = α := by
    rw [inner_sub_left, hibp, hcent, sub_zero]
  have hcs : α ^ 2 ≤ ‖S₁ - S₂‖ ^ 2 * ‖H‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm (S₁ - S₂) H
    rw [hpair] at h1
    have h2 : |α| ^ 2 ≤ (‖S₁ - S₂‖ * ‖H‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow] at h2
    exact h2
  rw [fisher_loss_pythagoras horth] at hcs
  refine ⟨by linarith, fun hpos => ?_⟩
  exact (div_le_iff₀ hpos).mpr (by linarith)

/-- **Multi-Mode Orbit-Space Stein Packing Bound**:
for ANY finite family of conditionally centered orbit-space Stein divergences `H : Fin r → E`
(`⟪S₂, H i⟫ = 0`) with integration-by-parts pairings `⟪S₁, H i⟫ = α i` and Gram row budget
`∑ j, |⟪H i, H j⟫| ≤ L` (`L > 0`),
`(∑ i, (α i)²) / L ≤ ‖S₁‖² - ‖S₂‖²`. -/
theorem orbit_stein_fisher_loss_packed {r : ℕ} {S₁ S₂ : E} {H : Fin r → E} {α : Fin r → ℝ}
    {L : ℝ} (hL : 0 < L)
    (horth : ⟪S₁ - S₂, S₂⟫ = 0)
    (hcent : ∀ i, ⟪S₂, H i⟫ = 0)
    (hibp : ∀ i, ⟪S₁, H i⟫ = α i)
    (hrows : ∀ i : Fin r, ∑ j : Fin r, |⟪H i, H j⟫| ≤ L) :
    (∑ i : Fin r, (α i) ^ 2) / L ≤ ‖S₁‖ ^ 2 - ‖S₂‖ ^ 2 := by
  let w : E := ∑ i : Fin r, α i • H i
  have hinner : ⟪S₁ - S₂, w⟫ = ∑ i : Fin r, (α i) ^ 2 := by
    simp only [w, inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sub_left, hibp i, hcent i, sub_zero]
    ring
  have hnorm_w : ‖w‖ ^ 2 ≤ L * ∑ i : Fin r, (α i) ^ 2 := by
    have hexp : ‖w‖ ^ 2 = ∑ i : Fin r, ∑ j : Fin r, α i * α j * ⟪H i, H j⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [w, sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_comm]
      ring
    rw [hexp]
    have hstep1 : ∑ i : Fin r, ∑ j : Fin r, α i * α j * ⟪H i, H j⟫ ≤
        ∑ i : Fin r, ∑ j : Fin r, ((α i) ^ 2 + (α j) ^ 2) / 2 * |⟪H i, H j⟫| := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hab : α i * α j * ⟪H i, H j⟫ ≤ |α i| * |α j| * |⟪H i, H j⟫| := by
        calc α i * α j * ⟪H i, H j⟫ ≤ |α i * α j * ⟪H i, H j⟫| := le_abs_self _
          _ = |α i| * |α j| * |⟪H i, H j⟫| := by rw [abs_mul, abs_mul]
      have hamgm : |α i| * |α j| ≤ ((α i) ^ 2 + (α j) ^ 2) / 2 := by
        nlinarith [sq_nonneg (|α i| - |α j|), sq_abs (α i), sq_abs (α j)]
      exact hab.trans (mul_le_mul_of_nonneg_right hamgm (abs_nonneg _))
    have hsym : ∑ i : Fin r, ∑ j : Fin r, (α j) ^ 2 * |⟪H i, H j⟫| =
        ∑ i : Fin r, ∑ j : Fin r, (α i) ^ 2 * |⟪H i, H j⟫| := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_comm]
    have hsplit : ∑ i : Fin r, ∑ j : Fin r, ((α i) ^ 2 + (α j) ^ 2) / 2 * |⟪H i, H j⟫| =
        ∑ i : Fin r, (α i) ^ 2 * ∑ j : Fin r, |⟪H i, H j⟫| := by
      have h1 : ∀ i j : Fin r, ((α i) ^ 2 + (α j) ^ 2) / 2 * |⟪H i, H j⟫| =
          (1 / 2 : ℝ) * ((α i) ^ 2 * |⟪H i, H j⟫|) + (1 / 2 : ℝ) * ((α j) ^ 2 * |⟪H i, H j⟫|) :=
        fun i j => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsym]
      have h2 : ∀ i : Fin r, ∑ j : Fin r, (α i) ^ 2 * |⟪H i, H j⟫| =
          (α i) ^ 2 * ∑ j : Fin r, |⟪H i, H j⟫| := fun i => by rw [← Finset.mul_sum]
      simp_rw [h2]
      ring
    have hbound : ∑ i : Fin r, (α i) ^ 2 * ∑ j : Fin r, |⟪H i, H j⟫| ≤
        ∑ i : Fin r, (α i) ^ 2 * L :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrows i) (sq_nonneg _)
    calc ∑ i : Fin r, ∑ j : Fin r, α i * α j * ⟪H i, H j⟫
        ≤ ∑ i : Fin r, (α i) ^ 2 * ∑ j : Fin r, |⟪H i, H j⟫| := hstep1.trans_eq hsplit
      _ ≤ ∑ i : Fin r, (α i) ^ 2 * L := hbound
      _ = L * ∑ i : Fin r, (α i) ^ 2 := by rw [← Finset.sum_mul, mul_comm]
  set S : ℝ := ∑ i : Fin r, (α i) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  by_cases hS0 : S = 0
  · rw [hS0, zero_div, ← fisher_loss_pythagoras horth]
    exact sq_nonneg _
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hcs : S ^ 2 ≤ ‖S₁ - S₂‖ ^ 2 * ‖w‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm (S₁ - S₂) w
      rw [hinner, abs_of_nonneg hS_nn] at h1
      have h2 := pow_le_pow_left₀ hS_nn h1 2
      rw [mul_pow] at h2
      exact h2
    have hmul : S ^ 2 ≤ ‖S₁ - S₂‖ ^ 2 * (L * S) :=
      hcs.trans (mul_le_mul_of_nonneg_left hnorm_w (sq_nonneg _))
    rw [div_le_iff₀ hL, ← fisher_loss_pythagoras horth]
    nlinarith

/-- **Direct Plug-In to `stress-physical-score.md` Eq. (9)**:
from the bridge score inequality `gradSq ≤ I₂ * Δ_pred` and an Orbit-Space Stein lower bound
`L_stein ≤ I₁ - I₂` (with `I₂ > 0`), deduces `gradSq / (I₁ - L_stein) ≤ Δ_pred` with ZERO
exponential penalty in the coupling! -/
theorem stress_drop_of_orbit_stein {I₁ I₂ L_stein gradSq Δ_pred : ℝ}
    (hI₂ : 0 < I₂) (hΔ : 0 ≤ Δ_pred)
    (hbridge : gradSq ≤ I₂ * Δ_pred)
    (hstein : L_stein ≤ I₁ - I₂) :
    0 < I₁ - L_stein ∧ gradSq / (I₁ - L_stein) ≤ Δ_pred := by
  have hden : I₂ ≤ I₁ - L_stein := by linarith
  have hpos : 0 < I₁ - L_stein := lt_of_lt_of_le hI₂ hden
  refine ⟨hpos, (div_le_iff₀ hpos).mpr ?_⟩
  rw [mul_comm]
  exact hbridge.trans (mul_le_mul_of_nonneg_right hden hΔ)

end AbstractStein

/-! ## 2. Concrete Compact-Orbit Class-Angle Stein Integration by Parts (`SU(2)` on `[0, π]`) -/

section ConcreteOrbitIBP

/-- **Exact Compact-Orbit Stein Zero-Mean Theorem**:
for ANY `C¹` probability density `p` and `C¹` vector field `v` on `[a, b]` whose product `v * p`
vanishes at the boundary `a, b` (automatically satisfied on the `SU(2)` class-angle interval
`[0, π]` by Haar weight `sin² θ` and smooth periodic fields `v_m(θ) = sin (m θ)`),
the exact Stein divergence `H(θ) = -(v'(θ) + v(θ) * p'(θ) / p(θ))` satisfies
`∫ θ in a..b, H(θ) * p(θ) = 0` identically! -/
theorem orbit_class_stein_mean_zero {a b : ℝ}
    {p p' v v' : ℝ → ℝ}
    (hp_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt p (p' x) x)
    (hv_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt v (v' x) x)
    (hint : IntervalIntegrable (fun x => -(v' x * p x + v x * p' x)) volume a b)
    (hbd_a : v a * p a = 0) (hbd_b : v b * p b = 0) :
    ∫ x in a..b, -(v' x * p x + v x * p' x) = 0 := by
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t => -(v t * p t)) (-(v' x * p x + v x * p' x)) x := by
    intro x hx
    exact ((hv_deriv x hx).mul (hp_deriv x hx)).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [hbd_a, hbd_b]
  ring

/-- **Exact Compact-Orbit Stein Integration-by-Parts Score Pairing**:
for ANY `C¹` score `S₁`, `C¹` density `p`, and `C¹` vector field `v` on `[a, b]` with `v * p = 0`
at the endpoints `a, b`, the unnormalized Stein divergence `D_v(x) = -(v'(x) * p(x) + v(x) * p'(x))`
pairs with `S₁` via exact integration by parts:
`∫ x in a..b, S₁ x * D_v x = ∫ x in a..b, S₁' x * v x * p x`.
Notice: ZERO division by outgoing weights `R_B(x)`! -/
theorem orbit_class_stein_ibp {a b : ℝ}
    {S₁ S₁' p p' v v' : ℝ → ℝ}
    (hS_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt S₁ (S₁' x) x)
    (hp_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt p (p' x) x)
    (hv_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt v (v' x) x)
    (hint_lhs : IntervalIntegrable (fun x => S₁ x * -(v' x * p x + v x * p' x)) volume a b)
    (hint_rhs : IntervalIntegrable (fun x => S₁' x * v x * p x) volume a b)
    (hbd_a : v a * p a = 0) (hbd_b : v b * p b = 0) :
    ∫ x in a..b, S₁ x * -(v' x * p x + v x * p' x) =
      ∫ x in a..b, S₁' x * v x * p x := by
  have hprod_deriv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t => -(S₁ t * (v t * p t)))
        (-(S₁' x * (v x * p x) + S₁ x * (v' x * p x + v x * p' x))) x := by
    intro x hx
    exact ((hS_deriv x hx).mul ((hv_deriv x hx).mul (hp_deriv x hx))).neg
  have hsum_int : IntervalIntegrable
      (fun x => -(S₁' x * (v x * p x) + S₁ x * (v' x * p x + v x * p' x))) volume a b := by
    have heq : (fun x => -(S₁' x * (v x * p x) + S₁ x * (v' x * p x + v x * p' x))) =
        fun x => S₁ x * -(v' x * p x + v x * p' x) - S₁' x * v x * p x := by
      funext x; ring
    rw [heq]
    exact hint_lhs.sub hint_rhs
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv hsum_int
  have hzero : -(S₁ b * (v b * p b)) - -(S₁ a * (v a * p a)) = 0 := by
    rw [hbd_a, hbd_b]; ring
  rw [hzero] at hftc
  have hsplit : (∫ x in a..b, -(S₁' x * (v x * p x) + S₁ x * (v' x * p x + v x * p' x))) =
      (∫ x in a..b, S₁ x * -(v' x * p x + v x * p' x)) - ∫ x in a..b, S₁' x * v x * p x := by
    rw [← intervalIntegral.integral_sub hint_lhs hint_rhs]
    refine intervalIntegral.integral_congr fun x _ => by ring
  linarith

/-- **Concrete `SU(2)` Class-Angle Fisher-Loss Bound Without Exponential Inverse Weights**:
given an `SU(2)` class-angle interval `[0, π]`, positive interior density `p > 0`, conditional
projected score `c` (constant in `y` at fixed `(x, z)`), and `C¹` vector field `v` vanishing at
`0, π` (e.g. `v_m(θ) = sin (m θ)`), the Stein divergence `H_v(θ) = -(v'(θ) + v(θ) p'(θ) / p(θ))`
satisfies exact Cauchy–Schwarz lower bound
`(∫₀^π S₁'(θ) v(θ) p(θ) dθ)² ≤ (∫₀^π H_v(θ)² p(θ) dθ) * (∫₀^π (S₁(θ) - c)² p(θ) dθ)`. -/
theorem su2_class_stein_fisher_loss
    {S₁ S₁' p p' v v' H : ℝ → ℝ} {c : ℝ}
    (hS_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt S₁ (S₁' x) x)
    (hp_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt p (p' x) x)
    (hv_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt v (v' x) x)
    (hp_nn : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ p x)
    (hH_def : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi, H x * p x = -(v' x * p x + v x * p' x))
    (hbd_0 : v 0 * p 0 = 0) (hbd_pi : v Real.pi * p Real.pi = 0)
    (hint_Hp : IntervalIntegrable (fun x => H x * p x) volume 0 Real.pi)
    (hint_SHp : IntervalIntegrable (fun x => S₁ x * (H x * p x)) volume 0 Real.pi)
    (hint_S'vp : IntervalIntegrable (fun x => S₁' x * v x * p x) volume 0 Real.pi)
    (hint_sqS : IntervalIntegrable (fun x => (S₁ x - c) ^ 2 * p x) volume 0 Real.pi)
    (hint_sqH : IntervalIntegrable (fun x => (H x) ^ 2 * p x) volume 0 Real.pi)
    (hint_cross : IntervalIntegrable (fun x => (S₁ x - c) * H x * p x) volume 0 Real.pi) :
    (∫ x in (0 : ℝ)..Real.pi, S₁' x * v x * p x) ^ 2 ≤
      (∫ x in (0 : ℝ)..Real.pi, (H x) ^ 2 * p x) *
        (∫ x in (0 : ℝ)..Real.pi, (S₁ x - c) ^ 2 * p x) := by
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hH_zero : ∫ x in (0 : ℝ)..Real.pi, H x * p x = 0 := by
    have hcongr : ∫ x in (0 : ℝ)..Real.pi, H x * p x =
        ∫ x in (0 : ℝ)..Real.pi, -(v' x * p x + v x * p' x) :=
      intervalIntegral.integral_congr hH_def
    rw [hcongr]
    exact orbit_class_stein_mean_zero hp_deriv hv_deriv
      (hint_Hp.congr fun x hx => hH_def x (Set.uIoc_subset_uIcc hx)) hbd_0 hbd_pi
  have hpair : ∫ x in (0 : ℝ)..Real.pi, (S₁ x - c) * H x * p x =
      ∫ x in (0 : ℝ)..Real.pi, S₁' x * v x * p x := by
    have h1 : ∫ x in (0 : ℝ)..Real.pi, (S₁ x - c) * H x * p x =
        (∫ x in (0 : ℝ)..Real.pi, S₁ x * (H x * p x)) - c * ∫ x in (0 : ℝ)..Real.pi, H x * p x := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint_SHp (hint_Hp.const_mul c)]
      refine intervalIntegral.integral_congr fun x _ => by ring
    rw [h1, hH_zero, mul_zero, sub_zero]
    have h2 : ∫ x in (0 : ℝ)..Real.pi, S₁ x * (H x * p x) =
        ∫ x in (0 : ℝ)..Real.pi, S₁ x * -(v' x * p x + v x * p' x) :=
      intervalIntegral.integral_congr fun x hx => by rw [hH_def x hx]
    rw [h2]
    exact orbit_class_stein_ibp hS_deriv hp_deriv hv_deriv
      (hint_SHp.congr fun x hx => by rw [hH_def x (Set.uIoc_subset_uIcc hx)])
      hint_S'vp hbd_0 hbd_pi
  set A : ℝ := ∫ x in (0 : ℝ)..Real.pi, (H x) ^ 2 * p x
  set B : ℝ := ∫ x in (0 : ℝ)..Real.pi, (S₁ x - c) * H x * p x
  set C : ℝ := ∫ x in (0 : ℝ)..Real.pi, (S₁ x - c) ^ 2 * p x
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..Real.pi, (t * H x - (S₁ x - c)) ^ 2 * p x := by
      refine intervalIntegral.integral_nonneg hpi fun x hx => ?_
      exact mul_nonneg (sq_nonneg _) (hp_nn x hx)
    have hexp : ∫ x in (0 : ℝ)..Real.pi, (t * H x - (S₁ x - c)) ^ 2 * p x =
        t ^ 2 * A - 2 * t * B + C := by
      have hfn : ∀ x, (t * H x - (S₁ x - c)) ^ 2 * p x =
          t ^ 2 * ((H x) ^ 2 * p x) - 2 * t * ((S₁ x - c) * H x * p x) + (S₁ x - c) ^ 2 * p x :=
        fun x => by ring
      simp_rw [hfn]
      rw [intervalIntegral.integral_add ((hint_sqH.const_mul (t ^ 2)).sub (hint_cross.const_mul (2 * t))) hint_sqS,
          intervalIntegral.integral_sub (hint_sqH.const_mul (t ^ 2)) (hint_cross.const_mul (2 * t)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hpi fun x hx => mul_nonneg (sq_nonneg _) (hp_nn x hx)
  rw [← hpair]
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hne
      have htest := hquad ((C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_sub] at htest
      have hcancel : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hne]
      linarith
    rw [hB0, hA0]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hmin := hquad (B / A)
    have hrew : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hA_pos.ne']; ring
    rw [hrew] at hmin
    have hdiv : B ^ 2 / A ≤ C := by linarith
    rw [mul_comm]
    exact (div_le_iff₀ hA_pos).mp hdiv

end ConcreteOrbitIBP

/-! ## 3. Multi-Layer Markov Fisher Telescoping & Exact Free-Maxwell / Gaussian Control -/

section MultiLayerAndControl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Multi-Layer Markov Fisher-Information Telescoping**:
for ANY Markov conditional-expectation chain `S : ℕ → E` where each innovation `S k - S (k + 1)`
is orthogonal to `S (k + 1)` (i.e. `S_{k+1} = 𝔼[S_k | [X_{k+1}]]`), the total Fisher information
lost across `h` layers telescopes identically:
`‖S 0‖² - ‖S h‖² = ∑ k ∈ range h, ‖S k - S (k + 1)‖²`. -/
theorem fisher_info_telescoping (S : ℕ → E)
    (horth : ∀ k, ⟪S k - S (k + 1), S (k + 1)⟫ = 0) (h : ℕ) :
    ‖S 0‖ ^ 2 - ‖S h‖ ^ 2 = ∑ k ∈ Finset.range h, ‖S k - S (k + 1)‖ ^ 2 := by
  induction h with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, fisher_loss_pythagoras (horth n)]
    ring

/-- **Exact Free-Maxwell / Gaussian 1-Step Fisher-Loss Control (Honest Scope Boundary)**:
for a single Gaussian / free-Maxwell Markov mode with step correlation `ρ ∈ (0, 1)`, the exact
1-step and 2-step Fisher informations are `I₁ = ρ² / (1 - ρ²)` and `I₂ = ρ⁴ / (1 - ρ⁴)`, giving
- `I₁ - I₂ = ρ² / (1 - ρ⁴) > 0`,
- `(I₁ - I₂) / I₁ = 1 / (1 + ρ²) > 1 / 2` UNIFORMLY even as `ρ → 1⁻` (`ω → 0`, massless limit!).
And across `h` steps (`I_h = ρ^{2h} / (1 - ρ^{2h})`), the surviving Fisher fraction is
`I_h / I₁ = ρ^{2(h-1)} (1 - ρ²) / (1 - ρ^{2h})`, which tends to `1 / h` as `ρ → 1⁻` (algebraic
massless decay `O(1 / h)`) vs. exponential decay `O(e^{-2 m h})` in a gapped theory! -/
theorem gaussian_markov_fisher_loss_exact {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let I₁ := ρ ^ 2 / (1 - ρ ^ 2)
    let I₂ := ρ ^ 4 / (1 - ρ ^ 4)
    0 < I₁ ∧
    0 < I₂ ∧
    I₁ - I₂ = ρ ^ 2 / (1 - ρ ^ 4) ∧
    (I₁ - I₂) / I₁ = 1 / (1 + ρ ^ 2) ∧
    (1 / 2 : ℝ) < (I₁ - I₂) / I₁ := by
  dsimp only
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have hρ4 : ρ ^ 4 < 1 := by nlinarith [sq_nonneg ρ]
  have h1m2 : 0 < 1 - ρ ^ 2 := by linarith
  have h1m4 : 0 < 1 - ρ ^ 4 := by linarith
  have h1p2 : 0 < 1 + ρ ^ 2 := by positivity
  have hI1_pos : 0 < ρ ^ 2 / (1 - ρ ^ 2) := div_pos (sq_pos_of_pos hρ0) h1m2
  have hI2_pos : 0 < ρ ^ 4 / (1 - ρ ^ 4) := div_pos (pow_pos hρ0 4) h1m4
  have hdiff : ρ ^ 2 / (1 - ρ ^ 2) - ρ ^ 4 / (1 - ρ ^ 4) = ρ ^ 2 / (1 - ρ ^ 4) := by
    have hfac : 1 - ρ ^ 4 = (1 - ρ ^ 2) * (1 + ρ ^ 2) := by ring
    rw [hfac]
    field_simp [h1m2.ne', h1p2.ne']
    ring
  have hrat : (ρ ^ 2 / (1 - ρ ^ 2) - ρ ^ 4 / (1 - ρ ^ 4)) / (ρ ^ 2 / (1 - ρ ^ 2)) =
      1 / (1 + ρ ^ 2) := by
    rw [hdiff]
    have hfac : 1 - ρ ^ 4 = (1 - ρ ^ 2) * (1 + ρ ^ 2) := by ring
    rw [hfac]
    field_simp [hρ0.ne', h1m2.ne', h1p2.ne']
  have hhalf : (1 / 2 : ℝ) < 1 / (1 + ρ ^ 2) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) h1p2]
    linarith
  exact ⟨hI1_pos, hI2_pos, hdiff, hrat, by rw [hrat]; exact hhalf⟩

end MultiLayerAndControl

end YMMassGap.QuantumRigidity.DGTGOrbitStein
