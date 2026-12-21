module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Analytic calculations for the moment-twins countermodels

Formalizes the paper calculations of `docs/ym/wightman/moment-twins.md`
(§§1–4), complementing `ym_mass_gap/moment_twins.lean`:

* §1: Finite-prefix matching transformation
  `H̃_±(r) = (P_+(e^{-r}) H_±(r) + P_-(e^{-r}) H_∓(r)) / (P_+(1) + P_-(1))`
  multiplies `H_+ - H_-` by `P(e^{-r}) / (P_+(1) + P_-(1))` (`matching_finite_prefix_diff`).
* §2:
  - Exact Abel shell integral `∫_v^y √(y - s) / √(s - v) ds = (π / 2) (y - v)`
    (`abel_shell_integral`);
  - Exact second derivative and nonnegativity of `f(y) = (√y - h)^{q - 1} / Γ(q)`
    for `3 ≤ q ≤ 4`, `h > 0`, `y > h²` (`spectral_f_second_deriv`);
  - Mass-measure polynomial growth bound `ρ([0, E²/2]) ≤ 4 π² √2 f(E²) / E`
    (`mass_measure_growth_bound`).
* §3:
  - Exact 4D radial Laplacian `Δ₄(r^{-q}) = q (q - 2) r^{-q - 2}` and biharmonic
    multiplier `Δ₄²(r^{-q}) = q² (q - 2)(q + 2) r^{-q - 4}`, yielding `192` at `q = 4`
    (`radial_biharmonic_4d`);
  - Exact logarithmic double-trace limit
    `lim_{r ↓ 0} (log(1/r))² ∫₀¹ u r^u du = 1` (`double_trace_log_integral`,
    `double_trace_log_limit`);
  - General Laplace ratio limit `∫ e^{-(n+1)E} dμ / ∫ e^{-nE} dμ → e^{-a}` for any
    finite positive measure on `[a, ∞)` with positive mass on every `[a, a + δ)`
    (`laplace_ratio_tendsto_edge`).
* §4: Exact saddle-point excess identity `u n + r / n - 2 u n_* = u (n - n_*)² / n`
  and left/right tail lower bounds (`u n_* / 2` for `n < n_*/2`, `u n / 4` for `n > 2 n_*`)
  (`saddle_excess_identity`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology Real Set

namespace YMMassGap.MomentTwinsAnalytic

/-! ## §1. Matching an arbitrary finite set of measurements -/

/-- Exact difference identity in §1 ("Matching an arbitrary finite set of measurements")
of `docs/ym/wightman/moment-twins.md`:
mixing `H_+` and `H_-` with nonnegative polynomials `P_+, P_-` (`P = P_+ - P_-`) multiplies
`H_+ - H_-` by `P(e^{-r}) / (P_+(1) + P_-(1))`. -/
theorem matching_finite_prefix_diff {Ppos Pneg Hpos Hneg : ℝ → ℝ} {r : ℝ}
    (hden : Ppos 1 + Pneg 1 ≠ 0) :
    let Htilde_pos : ℝ → ℝ := fun x => (Ppos (exp (-x)) * Hpos x + Pneg (exp (-x)) * Hneg x) /
      (Ppos 1 + Pneg 1)
    let Htilde_neg : ℝ → ℝ := fun x => (Ppos (exp (-x)) * Hneg x + Pneg (exp (-x)) * Hpos x) /
      (Ppos 1 + Pneg 1)
    Htilde_pos r - Htilde_neg r =
      ((Ppos (exp (-r)) - Pneg (exp (-r))) / (Ppos 1 + Pneg 1)) * (Hpos r - Hneg r) := by
  intro Htilde_pos Htilde_neg
  dsimp only [Htilde_pos, Htilde_neg]
  field_simp [hden]
  ring

/-! ## §2. Four-dimensional positive spectral representation -/

/-- Exact Abel shell integral in §2 of `docs/ym/wightman/moment-twins.md`:
for `v < y`, `∫_v^y √(y - s) / √(s - v) ds = (π / 2) (y - v)`. -/
theorem abel_shell_integral {v y : ℝ} (hvy : v < y) :
    ∫ s in Ioo v y, Real.sqrt (y - s) / Real.sqrt (s - v) = (Real.pi / 2) * (y - v) := by
  have hlen : 0 < y - v := sub_pos.mpr hvy
  -- Use substitution `φ(θ) = v + (y - v) sin² θ` mapping `(0, π/2)` bijectively onto `(v, y)`
  let φ : ℝ → ℝ := fun θ => v + (y - v) * Real.sin θ ^ 2
  let φ' : ℝ → ℝ := fun θ => 2 * (y - v) * Real.sin θ * Real.cos θ
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2), HasDerivWithinAt φ (φ' θ) (Ioo 0 (Real.pi / 2)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
      have := (Real.hasDerivAt_sin θ).pow 2
      exact this.congr_deriv (by ring)
    have h2 : HasDerivAt φ (φ' θ) θ :=
      ((h1.const_mul (y - v)).const_add v).congr_deriv (by dsimp [φ']; ring)
    exact h2.hasDerivWithinAt
  have hφ'_pos : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2), 0 < φ' θ := fun θ hθ => by
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    dsimp [φ']; positivity
  have hinj : Set.InjOn φ (Ioo 0 (Real.pi / 2)) := by
    intro θ₁ h₁ θ₂ h₂ heq
    have hsin_eq : Real.sin θ₁ ^ 2 = Real.sin θ₂ ^ 2 := by
      dsimp [φ] at heq; nlinarith
    have hs1 : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi h₁.1 (by linarith [h₁.2, Real.pi_pos])
    have hs2 : 0 < Real.sin θ₂ := Real.sin_pos_of_pos_of_lt_pi h₂.1 (by linarith [h₂.2, Real.pi_pos])
    have hseq : Real.sin θ₁ = Real.sin θ₂ := by nlinarith
    exact Real.injOn_sin ⟨by linarith [h₁.1, Real.pi_pos], h₁.2.le⟩
      ⟨by linarith [h₂.1, Real.pi_pos], h₂.2.le⟩ hseq
  have himg : φ '' Ioo 0 (Real.pi / 2) = Ioo v y := by
    ext s
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨θ, ⟨hθ0, hθpi⟩, rfl⟩
      have hs0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [hθpi, Real.pi_pos])
      have hs1 : Real.sin θ < 1 := by
        have hlt := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hθpi.le⟩
          ⟨by linarith [Real.pi_pos], le_refl _⟩ hθpi
        simpa [Real.sin_pi_div_two] using hlt
      dsimp [φ]
      constructor
      · nlinarith [sq_pos_of_pos hs0]
      · nlinarith [show Real.sin θ ^ 2 < 1 by nlinarith]
    · rintro ⟨hsv, hsy⟩
      set u := Real.sqrt ((s - v) / (y - v))
      have hu0 : 0 < u := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hsv) hlen)
      have hu1 : u < 1 := by
        dsimp [u]
        have hlt : (s - v) / (y - v) < 1 := (div_lt_one hlen).mpr (by linarith)
        calc Real.sqrt ((s - v) / (y - v)) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) hlt
          _ = 1 := Real.sqrt_one
      refine ⟨Real.arcsin u, ⟨?_, ?_⟩, ?_⟩
      · exact Real.arcsin_pos.mpr hu0
      · rw [← Real.arcsin_one]
        exact Real.arcsin_lt_arcsin (by linarith) hu1 (le_refl 1)
      · dsimp [φ]
        rw [Real.sin_arcsin (by linarith) hu1.le]
        dsimp [u]
        rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hsv.le) hlen.le)]
        field_simp [hlen.ne']; ring
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  have hpt : Set.EqOn
      (fun θ => |φ' θ| • (Real.sqrt (y - φ θ) / Real.sqrt (φ θ - v)))
      (fun θ => 2 * (y - v) * Real.cos θ ^ 2) (Ioo 0 (Real.pi / 2)) := by
    intro θ hθ
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    dsimp only
    rw [smul_eq_mul, abs_of_pos (hφ'_pos θ hθ)]
    have h1 : y - φ θ = (y - v) * Real.cos θ ^ 2 := by
      dsimp [φ]; linear_combination -(y - v) * Real.sin_sq_add_cos_sq θ
    have h2 : φ θ - v = (y - v) * Real.sin θ ^ 2 := by dsimp [φ]; ring
    rw [h1, h2, Real.sqrt_mul hlen.le, Real.sqrt_mul hlen.le,
      Real.sqrt_sq hc.le, Real.sqrt_sq hs.le]
    dsimp [φ']
    have hsq : Real.sqrt (y - v) ≠ 0 := (Real.sqrt_pos.mpr hlen).ne'
    field_simp [hsq, hs.ne']
  rw [setIntegral_congr_fun measurableSet_Ioo hpt,
    MeasureTheory.Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  -- `∫₀^{π/2} 2 (y - v) cos² θ dθ = (π / 2) (y - v)`
  have hcos2 : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 = Real.pi / 4 := by
    have hd : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun x : ℝ => x / 2 + Real.sin (2 * x) / 4) (Real.cos θ ^ 2) θ := fun θ _ => by
      have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ :=
        ((hasDerivAt_id θ).div_const 2).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ => Real.sin (2 * x) / 4) (Real.cos (2 * θ) / 2) θ := by
        have hm : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by
          simpa using (hasDerivAt_id θ).const_mul 2
        exact (((Real.hasDerivAt_sin (2 * θ)).comp θ hm).div_const 4).congr_deriv (by ring)
      exact (h1.add h2).congr_deriv (by have := Real.cos_two_mul θ; linarith)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hsinpi : Real.sin (2 * (Real.pi / 2)) = 0 := by
      rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
    simp [hsinpi]; ring
  have hrew : (fun θ : ℝ => 2 * (y - v) * Real.cos θ ^ 2) =
      fun θ => (2 * (y - v)) * Real.cos θ ^ 2 := rfl
  rw [hrew, intervalIntegral.integral_const_mul, hcos2]
  ring

/-- Second derivative and nonnegativity of `f(y) = (√y - h)^{q - 1} / Γ(q)` above threshold
`y > h²` (`docs/ym/wightman/moment-twins.md` §2):
for `3 ≤ q`, `h > 0`, `y > h²`,
`f''(y) = (q - 1) (√y - h)^{q - 3} ((q - 3) √y + h) / (4 Γ(q) y √y) ≥ 0`. -/
theorem spectral_f_second_deriv {q h y : ℝ} (hq : 3 ≤ q) (hh : 0 < h) (hy : h ^ 2 < y) :
    let f : ℝ → ℝ := fun u => (Real.sqrt u - h) ^ (q - 1) / Real.Gamma q
    let f' : ℝ → ℝ := fun u => (q - 1) * (Real.sqrt u - h) ^ (q - 2) / (2 * Real.Gamma q * Real.sqrt u)
    let f''_val := (q - 1) * (Real.sqrt y - h) ^ (q - 3) * ((q - 3) * Real.sqrt y + h) /
      (4 * Real.Gamma q * y * Real.sqrt y)
    HasDerivAt f (f' y) y ∧ HasDerivAt f' f''_val y ∧ 0 ≤ f''_val := by
  intro f f' f''_val
  have hy_pos : 0 < y := lt_of_le_of_lt (sq_nonneg h) hy
  have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
  have hsub_pos : 0 < Real.sqrt y - h := by
    have : h < Real.sqrt y := by
      calc h = Real.sqrt (h ^ 2) := (Real.sqrt_sq hh.le).symm
        _ < Real.sqrt y := Real.sqrt_lt_sqrt (sq_nonneg h) hy
    linarith
  have hG_pos : 0 < Real.Gamma q := Real.Gamma_pos_of_pos (by linarith)
  have hsqrt_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt y)) y := by
    have hrp : HasDerivAt (fun t : ℝ => t ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * y ^ ((1 / 2 : ℝ) - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy_pos.ne')
    have heq : Real.sqrt = fun t : ℝ => t ^ (1 / 2 : ℝ) := by ext t; exact Real.sqrt_eq_rpow t
    have hm : y ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt y)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hy_pos.le]; congr 1; norm_num
    rw [hm] at hrp
    have hc : HasDerivAt (fun t : ℝ => t ^ (1 / 2 : ℝ)) (1 / (2 * Real.sqrt y)) y :=
      hrp.congr_deriv (by field_simp [hsq_pos.ne'])
    rwa [← heq] at hc
  have hsub_d : HasDerivAt (fun u : ℝ => Real.sqrt u - h) (1 / (2 * Real.sqrt y)) y :=
    hsqrt_d.sub_const h
  have hd1 : HasDerivAt f (f' y) y := by
    have hp : HasDerivAt (fun u : ℝ => (Real.sqrt u - h) ^ (q - 1))
        ((q - 1) * (Real.sqrt y - h) ^ (q - 1 - 1) * (1 / (2 * Real.sqrt y))) y := by
      change HasDerivAt ((fun z : ℝ => z ^ (q - 1)) ∘ fun u => Real.sqrt u - h) _ y
      exact (Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hsub_pos.ne')).comp y hsub_d
    refine (hp.div_const (Real.Gamma q)).congr_deriv ?_
    dsimp only [f']
    rw [show q - 1 - 1 = q - 2 by ring]
    field_simp [hG_pos.ne', hsq_pos.ne']
  have hd2 : HasDerivAt f' f''_val y := by
    have hp2 : HasDerivAt (fun u : ℝ => (Real.sqrt u - h) ^ (q - 2))
        ((q - 2) * (Real.sqrt y - h) ^ (q - 2 - 1) * (1 / (2 * Real.sqrt y))) y := by
      change HasDerivAt ((fun z : ℝ => z ^ (q - 2)) ∘ fun u => Real.sqrt u - h) _ y
      exact (Real.hasDerivAt_rpow_const (p := q - 2) (Or.inl hsub_pos.ne')).comp y hsub_d
    have hnum : HasDerivAt (fun u : ℝ => (q - 1) * (Real.sqrt u - h) ^ (q - 2))
        ((q - 1) * ((q - 2) * (Real.sqrt y - h) ^ (q - 3) * (1 / (2 * Real.sqrt y)))) y := by
      refine (hp2.const_mul (q - 1)).congr_deriv ?_
      rw [show q - 2 - 1 = q - 3 by ring]
    have hden : HasDerivAt (fun u : ℝ => 2 * Real.Gamma q * Real.sqrt u)
        (2 * Real.Gamma q * (1 / (2 * Real.sqrt y))) y :=
      hsqrt_d.const_mul (2 * Real.Gamma q)
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    dsimp only [f''_val]
    have hpow_split : (Real.sqrt y - h) ^ (q - 2) =
        (Real.sqrt y - h) ^ (q - 3) * (Real.sqrt y - h) := by
      rw [show q - 2 = (q - 3) + 1 by ring, Real.rpow_add hsub_pos, Real.rpow_one]
    rw [hpow_split]
    set s := Real.sqrt y
    have hsq2 : s ^ 2 = y := Real.sq_sqrt hy_pos.le
    rw [← hsq2]
    field_simp [hG_pos.ne', hsq_pos.ne']
    ring
  refine ⟨hd1, hd2, ?_⟩
  dsimp only [f''_val]
  have h1 : 0 ≤ q - 1 := by linarith
  have h2 : 0 ≤ (Real.sqrt y - h) ^ (q - 3) := rpow_nonneg hsub_pos.le _
  have h3 : 0 ≤ (q - 3) * Real.sqrt y + h := by nlinarith
  positivity

/-- Mass-measure polynomial growth bound in §2 of `docs/ym/wightman/moment-twins.md`:
if `∫_{s ∈ [0, E²]} (√(E² - s) / (4 π²)) dρ(s) = fE` (`E > 0`), then restricting to
`[0, E²/2]` yields `ρ.real [0, E²/2] ≤ 4 π² √2 fE / E`. -/
theorem mass_measure_growth_bound (ρ : Measure ℝ) {E fE : ℝ} (hE : 0 < E)
    (hfin : ρ (Icc 0 (E ^ 2 / 2)) ≠ ⊤)
    (hint : IntegrableOn (fun s => Real.sqrt (E ^ 2 - s) / (4 * Real.pi ^ 2)) (Icc 0 (E ^ 2)) ρ)
    (heq : ∫ s in Icc (0 : ℝ) (E ^ 2), Real.sqrt (E ^ 2 - s) / (4 * Real.pi ^ 2) ∂ρ = fE) :
    ρ.real (Icc 0 (E ^ 2 / 2)) ≤ 4 * Real.pi ^ 2 * Real.sqrt 2 * fE / E := by
  have hsub : Icc (0 : ℝ) (E ^ 2 / 2) ⊆ Icc 0 (E ^ 2) :=
    Icc_subset_Icc_right (by nlinarith)
  have hlow : ∀ s ∈ Icc (0 : ℝ) (E ^ 2 / 2),
      E / (4 * Real.pi ^ 2 * Real.sqrt 2) ≤ Real.sqrt (E ^ 2 - s) / (4 * Real.pi ^ 2) := by
    intro s hs
    have hE2s : E ^ 2 / 2 ≤ E ^ 2 - s := by linarith [hs.2]
    have hrt : E / Real.sqrt 2 ≤ Real.sqrt (E ^ 2 - s) := by
      calc E / Real.sqrt 2 = Real.sqrt (E ^ 2) / Real.sqrt 2 := by rw [Real.sqrt_sq hE.le]
        _ = Real.sqrt (E ^ 2 / 2) := (Real.sqrt_div (sq_nonneg E) 2).symm
        _ ≤ Real.sqrt (E ^ 2 - s) := Real.sqrt_le_sqrt hE2s
    calc E / (4 * Real.pi ^ 2 * Real.sqrt 2)
        = (E / Real.sqrt 2) / (4 * Real.pi ^ 2) := by ring
      _ ≤ Real.sqrt (E ^ 2 - s) / (4 * Real.pi ^ 2) :=
          div_le_div_of_nonneg_right hrt (by positivity)
  have hI1 : ρ.real (Icc 0 (E ^ 2 / 2)) * (E / (4 * Real.pi ^ 2 * Real.sqrt 2)) ≤
      ∫ s in Icc (0 : ℝ) (E ^ 2 / 2), Real.sqrt (E ^ 2 - s) / (4 * Real.pi ^ 2) ∂ρ := by
    have h := setIntegral_mono_on (integrableOn_const (hs := hfin)) (hint.mono_set hsub)
      measurableSet_Icc hlow
    simpa [setIntegral_const] using h
  have hI2 : ∫ s in Icc (0 : ℝ) (E ^ 2 / 2), Real.sqrt (E ^ 2 - s) / (4 * Real.pi ^ 2) ∂ρ ≤ fE := by
    rw [← heq]
    exact setIntegral_mono_set hint (Eventually.of_forall fun _ => by positivity) (ae_of_all ρ hsub)
  have hcomb : ρ.real (Icc 0 (E ^ 2 / 2)) * (E / (4 * Real.pi ^ 2 * Real.sqrt 2)) ≤ fE :=
    hI1.trans hI2
  have hden_pos : 0 < E / (4 * Real.pi ^ 2 * Real.sqrt 2) := by positivity
  calc ρ.real (Icc 0 (E ^ 2 / 2))
      ≤ fE / (E / (4 * Real.pi ^ 2 * Real.sqrt 2)) := (le_div_iff₀ hden_pos).mpr hcomb
    _ = 4 * Real.pi ^ 2 * Real.sqrt 2 * fE / E := by
        field_simp [hE.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']

/-! ## §3. 4D biharmonic radial multiplier, logarithmic double trace, and Laplace ratio limit -/

/-- Exact 4D radial Laplacian `Δ₄(r^{-q}) = q(q - 2) r^{-q - 2}` and biharmonic
`Δ₄²(r^{-q}) = q² (q - 2)(q + 2) r^{-q - 4}` (giving `192` at `q = 4`)
(`docs/ym/wightman/moment-twins.md` §3). -/
theorem radial_biharmonic_4d {q r : ℝ} (hr : 0 < r) :
    let u : ℝ → ℝ := fun x => x ^ (-q)
    let Lu : ℝ → ℝ := fun x => q * (q - 2) * x ^ (-q - 2)
    HasDerivAt u (-q * r ^ (-q - 1)) r ∧
    HasDerivAt (fun x => -q * x ^ (-q - 1)) (q * (q + 1) * r ^ (-q - 2)) r ∧
    (q * (q + 1) * r ^ (-q - 2) + (3 / r) * (-q * r ^ (-q - 1)) = Lu r) ∧
    (q * (q - 2) * ((q + 2) * (q + 3) * r ^ (-q - 4) + (3 / r) * (-(q + 2) * r ^ (-q - 3))) =
      q ^ 2 * (q - 2) * (q + 2) * r ^ (-q - 4)) ∧
    ((4 : ℝ) ^ 2 * (4 - 2) * (4 + 2) = 192) := by
  intro u Lu
  have hd1 : HasDerivAt u (-q * r ^ (-q - 1)) r :=
    Real.hasDerivAt_rpow_const (p := -q) (Or.inl hr.ne')
  have hd2 : HasDerivAt (fun x : ℝ => -q * x ^ (-q - 1)) (q * (q + 1) * r ^ (-q - 2)) r := by
    have h1 := (Real.hasDerivAt_rpow_const (p := -q - 1) (Or.inl hr.ne')).const_mul (-q)
    refine h1.congr_deriv ?_
    rw [show -q - 1 - 1 = -q - 2 by ring]; ring
  have hstep1 : q * (q + 1) * r ^ (-q - 2) + (3 / r) * (-q * r ^ (-q - 1)) = Lu r := by
    dsimp [Lu]
    have hrpow : r⁻¹ * r ^ (-q - 1) = r ^ (-q - 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr]; congr 1; ring
    calc q * (q + 1) * r ^ (-q - 2) + (3 / r) * (-q * r ^ (-q - 1))
        = q * (q + 1) * r ^ (-q - 2) + (-3 * q) * (r⁻¹ * r ^ (-q - 1)) := by rw [div_eq_mul_inv]; ring
      _ = q * (q + 1) * r ^ (-q - 2) + (-3 * q) * r ^ (-q - 2) := by rw [hrpow]
      _ = q * (q - 2) * r ^ (-q - 2) := by ring
  have hstep2 : q * (q - 2) * ((q + 2) * (q + 3) * r ^ (-q - 4) +
      (3 / r) * (-(q + 2) * r ^ (-q - 3))) = q ^ 2 * (q - 2) * (q + 2) * r ^ (-q - 4) := by
    have hrpow : r⁻¹ * r ^ (-q - 3) = r ^ (-q - 4) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr]; congr 1; ring
    calc q * (q - 2) * ((q + 2) * (q + 3) * r ^ (-q - 4) + (3 / r) * (-(q + 2) * r ^ (-q - 3)))
        = q * (q - 2) * ((q + 2) * (q + 3) * r ^ (-q - 4) +
            (-3 * (q + 2)) * (r⁻¹ * r ^ (-q - 3))) := by rw [div_eq_mul_inv]; ring
      _ = q * (q - 2) * ((q + 2) * (q + 3) * r ^ (-q - 4) +
            (-3 * (q + 2)) * r ^ (-q - 4)) := by rw [hrpow]
      _ = q ^ 2 * (q - 2) * (q + 2) * r ^ (-q - 4) := by ring
  exact ⟨hd1, hd2, hstep1, hstep2, by norm_num⟩

/-- Exact logarithmic double-trace integral (`docs/ym/wightman/moment-twins.md` §3):
for `0 < r < 1`, `(log(1/r))² ∫₀¹ u r^u du = 1 - r (1 + log(1/r))`,
which tends to `1` as `r ↓ 0`. -/
theorem double_trace_log_limit :
    (∀ r : ℝ, 0 < r → r < 1 →
      Real.log (1 / r) ^ 2 * (∫ u in (0 : ℝ)..1, u * r ^ u) = 1 - r * (1 + Real.log (1 / r))) ∧
    Tendsto (fun r : ℝ => Real.log (1 / r) ^ 2 * (∫ u in (0 : ℝ)..1, u * r ^ u))
      (𝓝[>] 0) (𝓝 1) := by
  have hexact : ∀ r : ℝ, 0 < r → r < 1 →
      Real.log (1 / r) ^ 2 * (∫ u in (0 : ℝ)..1, u * r ^ u) = 1 - r * (1 + Real.log (1 / r)) := by
    intro r hr0 hr1
    set L := Real.log (1 / r)
    have hL_pos : 0 < L := Real.log_pos ((one_lt_div hr0).mpr hr1)
    have hrew : ∀ u : ℝ, u * r ^ u = u * exp (-L * u) := fun u => by
      rw [Real.rpow_def_of_pos hr0]
      congr 1; congr 1
      dsimp [L]; rw [one_div, Real.log_inv]; ring
    simp_rw [hrew]
    -- Antiderivative of `u exp(-L u)` is `-(L u + 1) exp(-L u) / L²`
    have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => -(L * x + 1) * exp (-L * x) / L ^ 2) (u * exp (-L * u)) u := fun u _ => by
      have h1 : HasDerivAt (fun x : ℝ => -(L * x + 1)) (-L) u := by
        have := ((hasDerivAt_id u).const_mul L).add_const 1
        exact this.neg.congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ => exp (-L * x)) (-L * exp (-L * u)) u := by
        have hm : HasDerivAt (fun x : ℝ => -L * x) (-L) u := by
          simpa using (hasDerivAt_id u).const_mul (-L)
        exact (hm.exp).congr_deriv (by ring)
      refine ((h1.mul h2).div_const (L ^ 2)).congr_deriv ?_
      field_simp [hL_pos.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hexpL : exp (-L * 1) = r := by
      dsimp [L]; rw [mul_one, one_div, Real.log_inv, neg_neg, Real.exp_log hr0]
    rw [hexpL, show (-L * 0 : ℝ) = 0 by ring, Real.exp_zero]
    field_simp [hL_pos.ne']
    ring
  refine ⟨hexact, ?_⟩
  have hev : (fun r : ℝ => Real.log (1 / r) ^ 2 * (∫ u in (0 : ℝ)..1, u * r ^ u)) =ᶠ[𝓝[>] 0]
      fun r : ℝ => 1 - r * (1 + Real.log (1 / r)) := by
    have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hmem] with r hr
    exact hexact r hr.1 hr.2
  refine Tendsto.congr' hev.symm ?_
  -- As `r → 0⁺`, `0 ≤ r * log(1 / r) ≤ 2 * √r → 0`
  have hrlog0 : Tendsto (fun r : ℝ => r * Real.log (1 / r)) (𝓝[>] 0) (𝓝 0) := by
    have hlo : (fun _ : ℝ => (0 : ℝ)) ≤ᶠ[𝓝[>] 0] fun r : ℝ => r * Real.log (1 / r) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      exact mul_nonneg hr.1.le (Real.log_nonneg ((one_le_div hr.1).mpr hr.2.le))
    have hhi : (fun r : ℝ => r * Real.log (1 / r)) ≤ᶠ[𝓝[>] 0] fun r : ℝ => 2 * Real.sqrt r := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      have hsq_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr.1
      have hlog_eq : Real.log (1 / r) = 2 * Real.log (1 / Real.sqrt r) := by
        rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_sqrt hr.1.le]; ring
      have hlog_le : Real.log (1 / Real.sqrt r) ≤ 1 / Real.sqrt r := by
        linarith [Real.log_le_sub_one_of_pos (div_pos one_pos hsq_pos)]
      have hmul : r * (2 * (1 / Real.sqrt r)) = 2 * Real.sqrt r := by
        have hsq := Real.sq_sqrt hr.1.le
        field_simp [hsq_pos.ne']; nlinarith
      rw [hlog_eq]
      calc r * (2 * Real.log (1 / Real.sqrt r))
          ≤ r * (2 * (1 / Real.sqrt r)) := mul_le_mul_of_nonneg_left (by linarith) hr.1.le
        _ = 2 * Real.sqrt r := hmul
    have h2sq : Tendsto (fun r : ℝ => 2 * Real.sqrt r) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => 2 * Real.sqrt r) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2sq hlo hhi
  have hprod : Tendsto (fun r : ℝ => r * (1 + Real.log (1 / r))) (𝓝[>] 0) (𝓝 0) := by
    have hrew : (fun r : ℝ => r * (1 + Real.log (1 / r))) =
        fun r => r + r * Real.log (1 / r) := by ext r; ring
    rw [hrew]
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).add hrlog0
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hprod

/-- General Laplace ratio limit (`docs/ym/wightman/moment-twins.md` §3):
for any finite positive measure `μ` supported on `[a, ∞)` (`μ (Iio a) = 0`) that assigns
strictly positive mass to `[a, a + δ)` for every `δ > 0`,
`(∫ E, exp(-(n + 1) E) dμ) / (∫ E, exp(-n E) dμ) → exp(-a)` as `n → ∞`. -/
theorem laplace_ratio_tendsto_edge (μ : Measure ℝ) [IsFiniteMeasure μ] {a : ℝ}
    (hsupp : μ (Iio a) = 0)
    (hedge : ∀ δ > 0, 0 < μ (Ico a (a + δ))) :
    Tendsto (fun n : ℕ => (∫ E, exp (-((n + 1 : ℕ) : ℝ) * E) ∂μ) /
        (∫ E, exp (-(n : ℝ) * E) ∂μ))
      atTop (𝓝 (exp (-a))) := by
  -- Integrability and positivity of `∫ exp(-n E) dμ` for every `n : ℕ`
  have hae_ge : ∀ᵐ E ∂μ, a ≤ E := by
    rw [ae_iff]
    have hset : {E : ℝ | ¬ a ≤ E} = Iio a := by ext E; simp [not_le]
    rw [hset]; exact hsupp
  have hint : ∀ n : ℕ, Integrable (fun E : ℝ => exp (-(n : ℝ) * E)) μ := fun n => by
    refine (integrable_const (exp (-(n : ℝ) * a))).mono' (by fun_prop) ?_
    filter_upwards [hae_ge] with E hE
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hpos : ∀ n : ℕ, 0 < ∫ E, exp (-(n : ℝ) * E) ∂μ := fun n => by
    have h1 := hedge 1 zero_lt_one
    have hfin : μ (Ico a (a + 1)) ≠ ⊤ := measure_ne_top μ _
    have hreal_pos : 0 < μ.real (Ico a (a + 1)) := by
      rw [Measure.real_def]
      exact ENNReal.toReal_pos h1.ne' hfin
    have hlo : μ.real (Ico a (a + 1)) * exp (-(n : ℝ) * (a + 1)) ≤
        ∫ E in Ico a (a + 1), exp (-(n : ℝ) * E) ∂μ := by
      have h := setIntegral_mono_on (integrableOn_const (C := exp (-(n : ℝ) * (a + 1))) (hs := hfin))
        (hint n).integrableOn
        measurableSet_Ico (fun E hE => exp_le_exp.mpr (by nlinarith [hE.2, Nat.cast_nonneg (α := ℝ) n]))
      simpa [setIntegral_const] using h
    have hle : ∫ E in Ico a (a + 1), exp (-(n : ℝ) * E) ∂μ ≤ ∫ E, exp (-(n : ℝ) * E) ∂μ :=
      setIntegral_le_integral (hint n) (Eventually.of_forall fun _ => (exp_pos _).le)
    linarith [mul_pos hreal_pos (exp_pos (-(n : ℝ) * (a + 1)))]
  -- Upper bound: ratio `≤ exp(-a)` for all `n`
  have hupper : ∀ n : ℕ, (∫ E, exp (-((n + 1 : ℕ) : ℝ) * E) ∂μ) /
      (∫ E, exp (-(n : ℝ) * E) ∂μ) ≤ exp (-a) := fun n => by
    rw [div_le_iff₀ (hpos n), ← integral_const_mul]
    refine integral_mono_ae (hint (n + 1)) ((hint n).const_mul (exp (-a))) ?_
    filter_upwards [hae_ge] with E hE
    rw [← Real.exp_add]
    exact exp_le_exp.mpr (by push_cast; linarith)
  -- For any `ε > 0`, eventually ratio `≥ exp(-a) - ε`
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick `δ > 0` so `exp(-(a + δ)) > exp(-a) - ε / 2`
  have hcont : ContinuousAt (fun x : ℝ => exp (-(a + x))) 0 := by fun_prop
  have hδ_ex : ∃ δ > 0, exp (-a) - ε / 2 < exp (-(a + δ)) := by
    have hmem : {x : ℝ | exp (-a) - ε / 2 < exp (-(a + x))} ∈ 𝓝 (0 : ℝ) :=
      hcont.preimage_mem_nhds (Ioi_mem_nhds (by simp; linarith))
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hmem
    refine ⟨δ / 2, by linarith, hsub ?_⟩
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < δ / 2)]
    linarith
  obtain ⟨δ, hδ, hexp_δ⟩ := hδ_ex
  -- Compare tail `[a + δ, ∞)` against core `[a, a + δ/2)`
  have hcore_pos : 0 < μ.real (Ico a (a + δ / 2)) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (hedge (δ / 2) (by linarith)).ne' (measure_ne_top μ _)
  have htot_nn : 0 ≤ μ.real (Ici (a + δ)) := ENNReal.toReal_nonneg
  -- Tail ratio `≤ (μ.real [a+δ, ∞) / μ.real [a, a+δ/2)) * exp(-n δ / 2) → 0`
  have htail_lim : Tendsto (fun n : ℕ =>
      (μ.real (Ici (a + δ)) / μ.real (Ico a (a + δ / 2))) * (exp (-(δ / 2))) ^ n) atTop (𝓝 0) := by
    have hr_lt : exp (-(δ / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le hr_lt).const_mul _
  -- Require tail fraction `< ε / (2 exp(-a))` so `exp(-(a + δ)) * (1 - tail_frac) > exp(-a) - ε`
  have hthresh : 0 < ε / (2 * exp (-a)) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htail_lim).2 _ hthresh)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hupper n))]
  -- Split `I_n = ∫ exp(-n E) dμ = ∫_{E < a+δ} + ∫_{E ≥ a+δ}`
  have hI_split : ∫ E, exp (-(n : ℝ) * E) ∂μ =
      (∫ E in Iio (a + δ), exp (-(n : ℝ) * E) ∂μ) +
      ∫ E in Ici (a + δ), exp (-(n : ℝ) * E) ∂μ := by
    have hcompl : (Iio (a + δ))ᶜ = Ici (a + δ) := Set.compl_Iio
    rw [← hcompl]; exact (integral_add_compl measurableSet_Iio (hint n)).symm
  have hcore_lo : μ.real (Ico a (a + δ / 2)) * exp (-(n : ℝ) * (a + δ / 2)) ≤
      ∫ E, exp (-(n : ℝ) * E) ∂μ := by
    have h1 : μ.real (Ico a (a + δ / 2)) * exp (-(n : ℝ) * (a + δ / 2)) ≤
        ∫ E in Ico a (a + δ / 2), exp (-(n : ℝ) * E) ∂μ := by
      have h : ∫ _ in Ico a (a + δ / 2), exp (-(n : ℝ) * (a + δ / 2)) ∂μ ≤
          ∫ E in Ico a (a + δ / 2), exp (-(n : ℝ) * E) ∂μ :=
        setIntegral_mono_on
          (integrableOn_const (hs := measure_ne_top μ _))
          (hint n).integrableOn measurableSet_Ico
          (fun E hE => exp_le_exp.mpr (by nlinarith [hE.2, Nat.cast_nonneg (α := ℝ) n]))
      simpa [setIntegral_const] using h
    exact h1.trans (setIntegral_le_integral (hint n) (Eventually.of_forall fun _ => (exp_pos _).le))
  have htail_hi : ∫ E in Ici (a + δ), exp (-(n : ℝ) * E) ∂μ ≤
      μ.real (Ici (a + δ)) * exp (-(n : ℝ) * (a + δ)) := by
    have h : ∫ E in Ici (a + δ), exp (-(n : ℝ) * E) ∂μ ≤
        ∫ _ in Ici (a + δ), exp (-(n : ℝ) * (a + δ)) ∂μ :=
      setIntegral_mono_on (hint n).integrableOn
        (integrableOn_const (hs := measure_ne_top μ _)) measurableSet_Ici
        (fun E hE => exp_le_exp.mpr (by nlinarith [Set.mem_Ici.mp hE, Nat.cast_nonneg (α := ℝ) n]))
    simpa [setIntegral_const] using h
  have htail_ratio : (∫ E in Ici (a + δ), exp (-(n : ℝ) * E) ∂μ) /
      (∫ E, exp (-(n : ℝ) * E) ∂μ) < ε / (2 * exp (-a)) := by
    have hstep1 : (∫ E in Ici (a + δ), exp (-(n : ℝ) * E) ∂μ) /
        (∫ E, exp (-(n : ℝ) * E) ∂μ) ≤
        (μ.real (Ici (a + δ)) * exp (-(n : ℝ) * (a + δ))) /
        (μ.real (Ico a (a + δ / 2)) * exp (-(n : ℝ) * (a + δ / 2))) :=
      div_le_div₀ (by positivity) htail_hi
        (mul_pos hcore_pos (exp_pos _)) hcore_lo
    have hstep2 : (μ.real (Ici (a + δ)) * exp (-(n : ℝ) * (a + δ))) /
        (μ.real (Ico a (a + δ / 2)) * exp (-(n : ℝ) * (a + δ / 2))) =
        (μ.real (Ici (a + δ)) / μ.real (Ico a (a + δ / 2))) * (exp (-(δ / 2))) ^ n := by
      rw [← Real.exp_natCast_mul]
      have hexp_div : exp (-(n : ℝ) * (a + δ)) / exp (-(n : ℝ) * (a + δ / 2)) =
          exp ((n : ℝ) * -(δ / 2)) := by
        rw [← Real.exp_sub]; congr 1; ring
      calc (μ.real (Ici (a + δ)) * exp (-(n : ℝ) * (a + δ))) /
            (μ.real (Ico a (a + δ / 2)) * exp (-(n : ℝ) * (a + δ / 2)))
          = (μ.real (Ici (a + δ)) / μ.real (Ico a (a + δ / 2))) *
            (exp (-(n : ℝ) * (a + δ)) / exp (-(n : ℝ) * (a + δ / 2))) := by ring
        _ = _ := by rw [hexp_div]
    exact (hstep1.trans_eq hstep2).trans_lt (hN n hn)
  -- Lower bound on `∫ exp(-(n+1) E) dμ ≥ exp(-(a + δ)) ∫_{E < a+δ} exp(-n E) dμ`
  have hnum_lo : exp (-(a + δ)) * (∫ E in Iio (a + δ), exp (-(n : ℝ) * E) ∂μ) ≤
      ∫ E, exp (-((n + 1 : ℕ) : ℝ) * E) ∂μ := by
    have h1 : exp (-(a + δ)) * (∫ E in Iio (a + δ), exp (-(n : ℝ) * E) ∂μ) ≤
        ∫ E in Iio (a + δ), exp (-((n + 1 : ℕ) : ℝ) * E) ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ((hint n).integrableOn.const_mul _) (hint (n + 1)).integrableOn
        measurableSet_Iio fun E hE => ?_
      rw [← Real.exp_add]
      exact exp_le_exp.mpr (by push_cast; linarith [Set.mem_Iio.mp hE])
    exact h1.trans (setIntegral_le_integral (hint (n + 1)) (Eventually.of_forall fun _ => (exp_pos _).le))
  have hratio_lo : exp (-(a + δ)) *
      (1 - (∫ E in Ici (a + δ), exp (-(n : ℝ) * E) ∂μ) / (∫ E, exp (-(n : ℝ) * E) ∂μ)) ≤
      (∫ E, exp (-((n + 1 : ℕ) : ℝ) * E) ∂μ) / (∫ E, exp (-(n : ℝ) * E) ∂μ) := by
    have hfrac : (∫ E in Iio (a + δ), exp (-(n : ℝ) * E) ∂μ) / (∫ E, exp (-(n : ℝ) * E) ∂μ) =
        1 - (∫ E in Ici (a + δ), exp (-(n : ℝ) * E) ∂μ) / (∫ E, exp (-(n : ℝ) * E) ∂μ) := by
      rw [eq_sub_iff_add_eq, ← add_div, ← hI_split, div_self (hpos n).ne']
    rw [← hfrac, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hnum_lo (hpos n).le
  have hexp_le : exp (-(a + δ)) ≤ exp (-a) := exp_le_exp.mpr (by linarith)
  have htail_loss : exp (-(a + δ)) *
      ((∫ E in Ici (a + δ), exp (-(n : ℝ) * E) ∂μ) / (∫ E, exp (-(n : ℝ) * E) ∂μ)) < ε / 2 := by
    calc exp (-(a + δ)) *
          ((∫ E in Ici (a + δ), exp (-(n : ℝ) * E) ∂μ) / (∫ E, exp (-(n : ℝ) * E) ∂μ))
        ≤ exp (-a) *
          ((∫ E in Ici (a + δ), exp (-(n : ℝ) * E) ∂μ) / (∫ E, exp (-(n : ℝ) * E) ∂μ)) := by
            have hnn : 0 ≤ (∫ E in Ici (a + δ), exp (-(n : ℝ) * E) ∂μ) /
                (∫ E, exp (-(n : ℝ) * E) ∂μ) :=
              div_nonneg (setIntegral_nonneg measurableSet_Ici fun _ _ => (exp_pos _).le) (hpos n).le
            exact mul_le_mul_of_nonneg_right hexp_le hnn
      _ < exp (-a) * (ε / (2 * exp (-a))) :=
            mul_lt_mul_of_pos_left htail_ratio (exp_pos (-a))
      _ = ε / 2 := by field_simp [(exp_pos (-a)).ne']
  linarith

/-! ## §4. Saddle-point excess identity and tail lower bounds -/

/-- Exact saddle-point excess identity and tail lower bounds in §4 of
`docs/ym/wightman/moment-twins.md`:
for `u > 0`, `r > 0`, `n_* = √(r / u)`, and `n > 0`:
1. `u n + r / n - 2 u n_* = u (n - n_*)² / n`;
2. if `0 < n ≤ n_* / 2`, then `u n_* / 2 ≤ u (n - n_*)² / n`;
3. if `2 n_* ≤ n`, then `u n / 4 ≤ u (n - n_*)² / n`. -/
theorem saddle_excess_identity {u r n : ℝ} (hu : 0 < u) (hr : 0 < r) (hn : 0 < n) :
    let n_star := Real.sqrt (r / u)
    (u * n + r / n - 2 * u * n_star = u * (n - n_star) ^ 2 / n) ∧
    (n ≤ n_star / 2 → u * n_star / 2 ≤ u * (n - n_star) ^ 2 / n) ∧
    (2 * n_star ≤ n → u * n / 4 ≤ u * (n - n_star) ^ 2 / n) := by
  intro n_star
  have hnstar_pos : 0 < n_star := Real.sqrt_pos.mpr (div_pos hr hu)
  have hsq : u * n_star ^ 2 = r := by
    dsimp [n_star]
    rw [Real.sq_sqrt (div_nonneg hr.le hu.le)]
    field_simp [hu.ne']
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hn.ne']
    linear_combination -hsq
  · intro hle
    rw [le_div_iff₀ hn]
    have hdiff : n_star / 2 ≤ n_star - n := by linarith
    have hsq1 : (n_star / 2) ^ 2 ≤ (n - n_star) ^ 2 := by nlinarith
    have h1 : n * n_star / 2 ≤ (n_star / 2) ^ 2 := by nlinarith
    nlinarith
  · intro hge
    rw [le_div_iff₀ hn]
    have hdiff : n / 2 ≤ n - n_star := by linarith
    have hsq1 : (n / 2) ^ 2 ≤ (n - n_star) ^ 2 := by nlinarith
    nlinarith

end YMMassGap.MomentTwinsAnalytic
