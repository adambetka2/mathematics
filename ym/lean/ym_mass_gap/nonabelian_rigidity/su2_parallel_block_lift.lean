module

public import ym_mass_gap.nonabelian_rigidity.su2_chordal_w1

/-!
# 5-Link & 7-Link Parallel-Neighbor Multi-Link Dobrushin–Shlosman Lift for 4D `SU(2)`

Pure-analytic, zero-MC, straight-chord-in-`ℝ⁴` multi-link Dobrushin–Shlosman lift via the
**5-Link Temporal-Gauge Spatial Cross Block** and **7-Link Isotropic 4D Parallel-Neighbor Block**,
pushing the unconditional Lean 4 4D `SU(2)` mass-gap contraction threshold strictly past the
single-link chordal `W₁` ceilings (`2/9 ≈ 0.22222` isotropic, `2/7 ≈ 0.28571` temporal gauge):

- **Isotropic 4D `SU(2)` (ZERO gauge fixing!)**: `0 < β ≤ 31 / 100 = 0.310`
  (`su2Block7Contraction (31/100) ≈ 0.9955 < 1`, strictly beating single-link temporal-gauge `2/7`
  with ZERO gauge fixing, `+39.5%` past `2/9`, `+61.1%` past `√3 / 9`).
- **Temporal-Gauge 4D `SU(2)` (`R_time = 1`)**: `0 < β ≤ 73 / 200 = 0.365`
  (`su2Block5Contraction (73/200) ≈ 0.9881 < 1`, `+27.8%` past `2/7`, `+47.5%` past `√3 / 7`,
  `26.28×` past `1/72`, `6.57×` past `1/18`, `4.38×` past `1/12`).

## Proof Architecture (Pure Real Analysis, Zero `rpow`, Standard Axioms Only)
1. **Perfect-Cube Riccati Subsolution (`§1`)**:
   - Proves `su2MeanCos_cubic_lower`: `κ / √(16 + (4/3) κ²) ≤ su2MeanCos κ` for all `κ > 0`,
     via the exact perfect-cube Riccati defect `-(w - 4)³ / (4 w³) < 0` (`w = √(16 + (4/3) κ²)`).
2. **Exact Derivatives & Sharp Bounds on `su2Psi s = log (su2Z1 (√s))` (`§2`)**:
   - Proves `HasDerivAt su2Psi (su2Psi1 s) s`, `HasDerivAt su2Psi1 (su2Psi2 s) s`,
     `HasDerivAt su2Psi2 (su2Psi3 s) s` for all `s > 0`, and global sharp bounds:
     `0 < su2Psi1 s ≤ 1/8`, `-1/192 ≤ su2Psi2 s ≤ 0`, `-1/3072 ≤ su2Psi3 s ≤ 1/1152`.
3. **Exact Opposite-Sign Cancellation, `vMF + O(β⁴)` Oscillation & Holley–Stroock Perturbed `W₁` (`§3`)**:
   - Proves `0 < su2Psi1 s + 2 s su2Psi2 s ≤ su2Psi1 s` via the exact positive variance integral
     `m'(κ) = Var_{p_κ}(x) > 0`, giving opposite-sign norm cancellation `≤ (1/8)²`,
   - Proves the `vMF + O(β⁴)` remainder bound `-(25/96) β⁴ ≤ su2Psi s - su2Psi s₀ - su2Psi1 s₀ (s - s₀) ≤ 0`,
   - Proves the exact straight-chord remainder bounds `r₁ = (5/48) β⁴ + (125/288) β⁶` and `r₂ = (5/8) β⁴`,
   - Proves the measure-theoretic Holley–Stroock Poincaré (`λ_HS = 3 e^{-oscR}`) and perturbed
     chordal `W₁` covariance bound `c_W1 = 1/4 + (epsR + epsR²) / (2 √3)`.
4. **Exact Rigorous Contraction Thresholds (`§4`)**:
   - `su2Block5Contraction_lt_one_at_73_200` (`β ≤ 73/200 = 0.365`),
   - `su2Block7Contraction_lt_one_at_31_100` (`β ≤ 31/100 = 0.310`),
   - Full threshold hierarchy strictly dominating `1/72, 1/18, 1/12, √3/9, 2/9, √3/7, 2/7`.
5. **Exact 4D Lattice Combinatorics on `Link4 L T` (`4 ≤ L, 4 ≤ T`) (`§5`)**:
   - Proves pairwise non-interaction of the `6` parallel satellites (`parallelSatellites6_pairwise_noninteracting`),
     exact satellite staple count `= 5`, exact boundary incidence counts `(0, 90, 12)` with `|Δt| ≤ 2`
     for the 7-link isotropic block and `(2, 44, 8)` with `|Δt| ≤ 1` for the 5-link temporal-gauge block.
6. **Abstract `block_dlr_exponential_decay`, 4D `SU(2)` Instantiations & Gate-1 `U(1)` Contrast (`§6`)**:
   - Proves `block_dlr_exponential_decay` on arbitrary finite index sets with distance `dist` and radius `R ≥ 1`,
   - Instantiates for Isotropic 4D `SU(2)` (`β ≤ 31/100`, `R = 2`) and Temporal-Gauge 4D `SU(2)` (`β ≤ 73/200`, `R = 1`),
   - Proves Gate-1 `U(1)` contrast (`u1_parallel_block_breaks_well_below_coulomb`): `6×` on `|Ψ''|`
     (`1/32` vs `1/192`), `2×` on `c_W1` (`1/2` vs `1/4`), breaking strictly below `0.19 ≪ 1.01`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Real MeasureTheory intervalIntegral Set Filter Topology
open scoped BigOperators

namespace YMMassGap.NonabelianRigidity

/-! ## 1. Perfect-Cube Riccati Subsolution (`su2MeanCos_cubic_lower`) -/

section PerfectCubeSubsolution

/-- Elementary left-derivative sign at a minimum on `[0, κ₁]` attained at `c ∈ (0, κ₁]`. -/
private lemma deriv_nonpos_of_isMinOn_Icc' {f : ℝ → ℝ} {κ₁ c f' : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ κ₁)
    (hmin : ∀ x ∈ Icc 0 κ₁, f c ≤ f x)
    (hderiv : HasDerivAt f f' c) : f' ≤ 0 := by
  have htend := hderiv.tendsto_slope_zero_left
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hc0)] with h hh
  have hmem : c + h ∈ Icc 0 κ₁ := ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hfc : f c ≤ f (c + h) := hmin (c + h) hmem
  have hneg : h⁻¹ < 0 := inv_lt_zero.mpr hh.2
  have hdiff : 0 ≤ f (c + h) - f c := sub_nonneg.mpr hfc
  simpa [smul_eq_mul] using mul_nonpos_of_nonpos_of_nonneg hneg.le hdiff

/-- **Exact Perfect-Cube Riccati Subsolution (`su2MeanCos_cubic_lower`)**:
For every `κ > 0`, `κ / √(16 + (4/3) κ²) ≤ su2MeanCos κ`.
Its Riccati defect is the exact perfect cube `-(w - 4)³ / (4 w³) < 0` where
`w = √(16 + (4/3) κ²) > 4`. -/
theorem su2MeanCos_cubic_lower {κ : ℝ} (hκ : 0 < κ) :
    κ / Real.sqrt (16 + (4 / 3) * κ ^ 2) ≤ su2MeanCos κ := by
  let y2 : ℝ → ℝ := fun c => c / Real.sqrt (16 + (4 / 3) * c ^ 2)
  have hy2_cont : Continuous y2 := by
    apply Continuous.div continuous_id (by fun_prop)
    intro c
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hy2_deriv : ∀ c : ℝ, 0 < c →
      HasDerivAt y2 (16 / Real.sqrt (16 + (4 / 3) * c ^ 2) ^ 3) c := by
    intro c hc
    have hrad : 0 < 16 + (4 / 3) * c ^ 2 := by positivity
    have hw_pos : 0 < Real.sqrt (16 + (4 / 3) * c ^ 2) := Real.sqrt_pos.mpr hrad
    have hw_sq : Real.sqrt (16 + (4 / 3) * c ^ 2) ^ 2 = 16 + (4 / 3) * c ^ 2 :=
      Real.sq_sqrt hrad.le
    have hpoly : HasDerivAt (fun t : ℝ => 16 + (4 / 3) * t ^ 2) ((8 / 3) * c) c := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * c) c := by
        convert (hasDerivAt_id' c).pow 2 using 1; ring
      convert (hsq.const_mul (4 / 3 : ℝ)).const_add (16 : ℝ) using 1; ring
    have hw_d : HasDerivAt (fun t : ℝ => Real.sqrt (16 + (4 / 3) * t ^ 2))
        (((8 / 3) * c) / (2 * Real.sqrt (16 + (4 / 3) * c ^ 2))) c :=
      hpoly.sqrt hrad.ne'
    have hd := (hasDerivAt_id' c).div hw_d hw_pos.ne'
    convert hd using 1
    set w : ℝ := Real.sqrt (16 + (4 / 3) * c ^ 2)
    field_simp [hw_pos.ne']
    nlinarith [hw_sq]
  by_contra hlt
  push Not at hlt
  let e : ℝ → ℝ := fun c => su2MeanCos c - y2 c
  have he_cont : ContinuousOn e (Icc 0 κ) := (continuous_su2MeanCos.sub hy2_cont).continuousOn
  obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hκ.le) he_cont
  have he0 : e 0 = 0 := by simp [e, y2, su2MeanCos_zero]
  have hec : e c < 0 := lt_of_le_of_lt (hc_min ⟨hκ.le, le_rfl⟩) (by dsimp only [e]; linarith)
  have hc_pos : 0 < c := lt_of_le_of_ne hc_mem.1 (fun h => by rw [← h, he0] at hec; linarith)
  have he_deriv := (hasDerivAt_su2MeanCos hc_pos).sub (hy2_deriv c hc_pos)
  have hdn : (1 - 3 * su2MeanCos c / c - (su2MeanCos c) ^ 2) -
      16 / Real.sqrt (16 + (4 / 3) * c ^ 2) ^ 3 ≤ 0 :=
    deriv_nonpos_of_isMinOn_Icc' hc_pos hc_mem.2 (fun x hx => hc_min hx) he_deriv
  set w : ℝ := Real.sqrt (16 + (4 / 3) * c ^ 2)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have hw_sq : w ^ 2 = 16 + (4 / 3) * c ^ 2 := Real.sq_sqrt (by positivity)
  have hw_gt4 : 4 < w := by
    have : (4 : ℝ) ^ 2 < 16 + (4 / 3) * c ^ 2 := by nlinarith
    nlinarith
  have hc2_eq : c ^ 2 = (3 / 4) * (w ^ 2 - 16) := by linarith
  have hy2_def : 16 / w ^ 3 - (1 - 3 * y2 c / c - (y2 c) ^ 2) =
      -((w - 4) ^ 3 / (4 * w ^ 3)) := by
    have hy2c : y2 c = c / w := rfl
    rw [hy2c]
    field_simp [hc_pos.ne', hw_pos.ne']
    nlinarith [hc2_eq]
  have hdef_neg : 16 / w ^ 3 < 1 - 3 * y2 c / c - (y2 c) ^ 2 := by
    have hcube : 0 < (w - 4) ^ 3 / (4 * w ^ 3) :=
      div_pos (pow_pos (by linarith) 3) (by positivity)
    linarith
  have hm_pos : 0 < su2MeanCos c := su2MeanCos_pos hc_pos
  have hy2_pos : 0 < y2 c := div_pos hc_pos hw_pos
  have hdiff_pos : 0 < y2 c - su2MeanCos c := by dsimp only [e] at hec; linarith
  have hfac : (1 - 3 * su2MeanCos c / c - (su2MeanCos c) ^ 2) -
      (1 - 3 * y2 c / c - (y2 c) ^ 2) =
      (y2 c - su2MeanCos c) * (3 / c + y2 c + su2MeanCos c) := by ring
  have hpos : 0 < (y2 c - su2MeanCos c) * (3 / c + y2 c + su2MeanCos c) :=
    mul_pos hdiff_pos (by positivity)
  linarith

/-- Corollary of `su2MeanCos_cubic_lower` in `s = κ²` variables:
`1 / √(16 + (4/3) s) ≤ su2CPerp (√s)` for every `s > 0`. -/
lemma su2CPerp_ge_cubic {s : ℝ} (hs : 0 < s) :
    1 / Real.sqrt (16 + (4 / 3) * s) ≤ su2CPerp (Real.sqrt s) := by
  have hκ : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  rw [su2CPerp_eq_meanCos_div hκ, le_div_iff₀ hκ]
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have hlo := su2MeanCos_cubic_lower hκ
  rw [hsq] at hlo
  calc 1 / Real.sqrt (16 + (4 / 3) * s) * Real.sqrt s
      = Real.sqrt s / Real.sqrt (16 + (4 / 3) * s) := by ring
    _ ≤ su2MeanCos (Real.sqrt s) := hlo

/-- Lower and upper bounds on `su2CPerp (√s)` from `su2MeanCos_enclosure` for every `s > 0`. -/
lemma su2CPerp_enclosure_sqrt {s : ℝ} (hs : 0 < s) :
    1 / (2 + Real.sqrt (4 + s)) ≤ su2CPerp (Real.sqrt s) ∧
    su2CPerp (Real.sqrt s) ≤ 1 / (1 + Real.sqrt (9 + s)) := by
  have hκ : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  obtain ⟨hlo, hhi⟩ := su2MeanCos_enclosure hκ
  rw [hsq] at hlo hhi
  rw [su2CPerp_eq_meanCos_div hκ]
  constructor
  · rw [le_div_iff₀ hκ]
    calc 1 / (2 + Real.sqrt (4 + s)) * Real.sqrt s = Real.sqrt s / (2 + Real.sqrt (4 + s)) := by ring
      _ ≤ su2MeanCos (Real.sqrt s) := hlo
  · rw [div_le_iff₀ hκ]
    calc su2MeanCos (Real.sqrt s) ≤ Real.sqrt s / (1 + Real.sqrt (9 + s)) := hhi
      _ = 1 / (1 + Real.sqrt (9 + s)) * Real.sqrt s := by ring

end PerfectCubeSubsolution

/-! ## 2. Exact Derivatives & Tight Bounds on `su2Psi (s) = log (su2Z1 (√s))` -/

section SU2PsiDerivatives

/-- Effective satellite log-partition potential `Ψ(s) = log Z₁(√s)` as a function of squared
staple norm `s = ‖β B u₀ + H‖²`. -/
def su2Psi (s : ℝ) : ℝ :=
  Real.log (su2Z1 (Real.sqrt s))

/-- First derivative `Ψ'(s) = c_⊥(√s) / 2`. -/
def su2Psi1 (s : ℝ) : ℝ :=
  su2CPerp (Real.sqrt s) / 2

/-- Second derivative `Ψ''(s) = (1 - 4 q - s q²) / (4 s)` where `q = c_⊥(√s)`. -/
def su2Psi2 (s : ℝ) : ℝ :=
  (1 - 4 * su2CPerp (Real.sqrt s) - s * (su2CPerp (Real.sqrt s)) ^ 2) / (4 * s)

/-- Third derivative `Ψ'''(s) = (-3 + 12 q - s q + 6 s q² + s² q³) / (4 s²)` where `q = c_⊥(√s)`. -/
def su2Psi3 (s : ℝ) : ℝ :=
  let q := su2CPerp (Real.sqrt s)
  (-3 + 12 * q - s * q + 6 * s * q ^ 2 + s ^ 2 * q ^ 3) / (4 * s ^ 2)

/-- Continuity of the numerator of `su2CPerp` via differentiation under the integral sign. -/
private lemma hasDerivAt_su2CPerp_num (κ : ℝ) :
    HasDerivAt
      (fun c : ℝ => ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (c * x))
      (∫ x in (-1 : ℝ)..1, x * (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) κ := by
  let s : Set ℝ := Ioo (κ - 1) (κ + 1)
  have hs : s ∈ 𝓝 κ := Ioo_mem_nhds (by linarith) (by linarith)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (-1 : ℝ)) (b := 1) (x₀ := κ) (s := s) (μ := volume)
    (F := fun c x => (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (c * x))
    (F' := fun c x => x * (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (c * x))
    (bound := fun _ => Real.exp (|κ| + 1))
    hs
    (Eventually.of_forall fun c => (by fun_prop : Continuous _).aestronglyMeasurable)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).aestronglyMeasurable)
    (Eventually.of_forall fun x hx c hc => by
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have hxabs : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2⟩
      have h1x_nn : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have h1x_le : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
      have hsq : Real.sqrt (1 - x ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; exact h1x_le
      have hcx : c * x ≤ |κ| + 1 := by
        have hcabs : |c| ≤ |κ| + 1 := by
          rw [abs_le]
          constructor <;> linarith [hc.1, hc.2, neg_abs_le κ, le_abs_self κ]
        calc c * x ≤ |c * x| := le_abs_self _
          _ = |c| * |x| := abs_mul c x
          _ ≤ (|κ| + 1) * 1 := mul_le_mul hcabs hxabs (abs_nonneg x) (by positivity)
          _ = |κ| + 1 := mul_one _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg h1x_nn,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
      have h1 : |x| * (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) ≤ 1 := by
        have ha : |x| * (1 - x ^ 2) ≤ 1 * 1 := mul_le_mul hxabs h1x_le h1x_nn (by norm_num)
        calc |x| * (1 - x ^ 2) * Real.sqrt (1 - x ^ 2)
            ≤ 1 * 1 := mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
      calc |x| * (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (c * x)
          ≤ 1 * Real.exp (|κ| + 1) :=
            mul_le_mul h1 (Real.exp_le_exp.mpr hcx) (Real.exp_pos _).le (by norm_num)
        _ = Real.exp (|κ| + 1) := one_mul _)
    intervalIntegrable_const
    (Eventually.of_forall fun x _ c _ => by
      have hlin : HasDerivAt (fun u : ℝ => u * x) x c := by
        simpa using (hasDerivAt_id c).mul_const x
      have hexp : HasDerivAt (fun u : ℝ => Real.exp (u * x)) (Real.exp (c * x) * x) c := hlin.exp
      convert hexp.const_mul ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2)) using 1; ring)
  exact h.2

/-- Continuity of `su2Z1`, `su2CPerp`, `su2Psi`, and `su2Psi1` on all of `ℝ`. -/
lemma continuous_su2Z1 : Continuous su2Z1 :=
  continuous_iff_continuousAt.mpr fun κ => (hasDerivAt_su2Z1 κ).continuousAt

lemma continuous_su2CPerp : Continuous su2CPerp := by
  unfold su2CPerp
  exact Continuous.div
    (continuous_iff_continuousAt.mpr fun κ => (hasDerivAt_su2CPerp_num κ).continuousAt)
    (continuous_const.mul continuous_su2Z1)
    fun κ => mul_ne_zero (by norm_num) (su2Z1_pos κ).ne'

lemma continuous_su2Psi : Continuous su2Psi := by
  unfold su2Psi
  exact Continuous.log (continuous_su2Z1.comp Real.continuous_sqrt)
    fun s => (su2Z1_pos _).ne'

lemma continuous_su2Psi1 : Continuous su2Psi1 := by
  unfold su2Psi1
  exact (continuous_su2CPerp.comp Real.continuous_sqrt).div_const 2

lemma continuousOn_su2Psi2 : ContinuousOn su2Psi2 (Ioi 0) := by
  unfold su2Psi2
  refine ContinuousOn.div ?_ (continuousOn_const.mul continuousOn_id) fun s hs => by
    exact mul_ne_zero (by norm_num) (ne_of_gt hs)
  have hq : Continuous (fun s => su2CPerp (Real.sqrt s)) :=
    continuous_su2CPerp.comp Real.continuous_sqrt
  exact (by fun_prop : Continuous fun s => 1 - 4 * su2CPerp (Real.sqrt s) -
    s * (su2CPerp (Real.sqrt s)) ^ 2).continuousOn

/-- Exact value at `s = 0`: `su2CPerp 0 = 1 / 4` and `su2Psi1 0 = 1 / 8`. -/
lemma su2CPerp_zero : su2CPerp 0 = 1 / 4 := by
  have hsep := su2_l2_vs_chordal_w1_separation.2.1
  unfold su2CPerp
  have hcongr : (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (0 * x)) =
      ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x _; simp
  rw [hcongr]
  have hZ : su2Z1 0 ≠ 0 := (su2Z1_pos 0).ne'
  have hnum : (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2)) = (3 / 4) * su2Z1 0 :=
    (div_eq_iff hZ).mp hsep
  rw [hnum]
  field_simp [hZ]

lemma su2Psi1_zero : su2Psi1 0 = 1 / 8 := by
  unfold su2Psi1
  rw [Real.sqrt_zero, su2CPerp_zero]
  norm_num

/-- **Exact 1st Derivative of `su2Psi`**: `HasDerivAt su2Psi (su2Psi1 s) s` for all `s > 0`. -/
theorem hasDerivAt_su2Psi {s : ℝ} (hs : 0 < s) :
    HasDerivAt su2Psi (su2Psi1 s) s := by
  have hκ : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hZpos : 0 < su2Z1 (Real.sqrt s) := su2Z1_pos _
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s := by
    simpa [one_div] using Real.hasDerivAt_sqrt hs.ne'
  have hcomp : HasDerivAt (fun t : ℝ => su2Z1 (Real.sqrt t))
      (su2M1 (Real.sqrt s) * (1 / (2 * Real.sqrt s))) s :=
    (hasDerivAt_su2Z1 (Real.sqrt s)).comp s hsqrt
  have hlog : HasDerivAt su2Psi
      (su2M1 (Real.sqrt s) * (1 / (2 * Real.sqrt s)) / su2Z1 (Real.sqrt s)) s :=
    hcomp.log hZpos.ne'
  convert hlog using 1
  unfold su2Psi1
  rw [su2CPerp_eq_meanCos_div hκ]
  unfold su2MeanCos
  field_simp [hκ.ne', hZpos.ne']

/-- Exact derivative of `q(s) = su2CPerp (√s)` for `s > 0`: `q'(s) = (1 - 4 q - s q²) / (2 s)`. -/
lemma hasDerivAt_su2CPerp_sqrt {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => su2CPerp (Real.sqrt t))
      ((1 - 4 * su2CPerp (Real.sqrt s) - s * (su2CPerp (Real.sqrt s)) ^ 2) / (2 * s)) s := by
  have hκ : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s := by
    simpa [one_div] using Real.hasDerivAt_sqrt hs.ne'
  have hm : HasDerivAt (fun t : ℝ => su2MeanCos (Real.sqrt t))
      ((1 - 3 * su2MeanCos (Real.sqrt s) / Real.sqrt s - (su2MeanCos (Real.sqrt s)) ^ 2) *
        (1 / (2 * Real.sqrt s))) s :=
    (hasDerivAt_su2MeanCos hκ).comp s hsqrt
  have hdiv : HasDerivAt (fun t : ℝ => su2MeanCos (Real.sqrt t) / Real.sqrt t)
      ((((1 - 3 * su2MeanCos (Real.sqrt s) / Real.sqrt s - (su2MeanCos (Real.sqrt s)) ^ 2) *
          (1 / (2 * Real.sqrt s))) * Real.sqrt s -
        su2MeanCos (Real.sqrt s) * (1 / (2 * Real.sqrt s))) / Real.sqrt s ^ 2) s :=
    hm.div hsqrt hκ.ne'
  have heq : (fun t : ℝ => su2CPerp (Real.sqrt t)) =ᶠ[𝓝 s]
      (fun t : ℝ => su2MeanCos (Real.sqrt t) / Real.sqrt t) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact su2CPerp_eq_meanCos_div (Real.sqrt_pos.mpr ht)
  have hfinal := hdiv.congr_of_eventuallyEq heq
  convert hfinal using 1
  rw [su2CPerp_eq_meanCos_div hκ, hsq]
  field_simp [hκ.ne', hs.ne']
  nlinarith [hsq]

/-- **Exact 2nd Derivative of `su2Psi`**: `HasDerivAt su2Psi1 (su2Psi2 s) s` for all `s > 0`. -/
theorem hasDerivAt_su2Psi1 {s : ℝ} (hs : 0 < s) :
    HasDerivAt su2Psi1 (su2Psi2 s) s := by
  have h := (hasDerivAt_su2CPerp_sqrt hs).div_const 2
  exact h.congr_deriv (by unfold su2Psi2; ring)

/-- **Exact 3rd Derivative of `su2Psi`**: `HasDerivAt su2Psi2 (su2Psi3 s) s` for all `s > 0`. -/
theorem hasDerivAt_su2Psi2 {s : ℝ} (hs : 0 < s) :
    HasDerivAt su2Psi2 (su2Psi3 s) s := by
  set q : ℝ := su2CPerp (Real.sqrt s)
  set q' : ℝ := (1 - 4 * q - s * q ^ 2) / (2 * s)
  have hq : HasDerivAt (fun t : ℝ => su2CPerp (Real.sqrt t)) q' s :=
    hasDerivAt_su2CPerp_sqrt hs
  have hq2 : HasDerivAt (fun t : ℝ => (su2CPerp (Real.sqrt t)) ^ 2) (2 * q * q') s := by
    convert hq.pow 2 using 1; ring
  have hsq2 : HasDerivAt (fun t : ℝ => t * (su2CPerp (Real.sqrt t)) ^ 2)
      (1 * q ^ 2 + s * (2 * q * q')) s :=
    (hasDerivAt_id' s).mul hq2
  have hnum : HasDerivAt
      (fun t : ℝ => 1 - 4 * su2CPerp (Real.sqrt t) - t * (su2CPerp (Real.sqrt t)) ^ 2)
      (0 - 4 * q' - (1 * q ^ 2 + s * (2 * q * q'))) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub (hq.const_mul 4)).sub hsq2
  have hden : HasDerivAt (fun t : ℝ => 4 * t) 4 s := by
    simpa using (hasDerivAt_id' s).const_mul (4 : ℝ)
  have hdiv := hnum.div hden (mul_ne_zero (by norm_num) hs.ne')
  exact hdiv.congr_deriv (by
    unfold su2Psi3
    dsimp only [q, q']
    field_simp [hs.ne']
    ring)

/-- **Tight Bounds on `su2Psi1`**: `0 < su2Psi1 s ∧ su2Psi1 s ≤ 1 / 8` (in fact `< 1 / 8`) for `s > 0`. -/
theorem su2Psi1_bounds {s : ℝ} (hs : 0 < s) :
    0 < su2Psi1 s ∧ su2Psi1 s ≤ 1 / 8 := by
  have hq := su2CPerp_lt_quarter (Real.sqrt_pos.mpr hs)
  unfold su2Psi1
  exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

lemma su2Psi1_lt_eighth {s : ℝ} (hs : 0 < s) : su2Psi1 s < 1 / 8 := by
  have hq := (su2CPerp_lt_quarter (Real.sqrt_pos.mpr hs)).2
  unfold su2Psi1; linarith

/-- **Tight Bounds on `su2Psi2`**: `-1 / 192 ≤ su2Psi2 s ∧ su2Psi2 s ≤ 0` for all `s > 0`. -/
theorem su2Psi2_bounds {s : ℝ} (hs : 0 < s) :
    -(1 / 192 : ℝ) ≤ su2Psi2 s ∧ su2Psi2 s ≤ 0 := by
  set q : ℝ := su2CPerp (Real.sqrt s)
  obtain ⟨hq_lo, hq_hi⟩ := su2CPerp_enclosure_sqrt hs
  have hq_pos : 0 < q := (su2CPerp_lt_quarter (Real.sqrt_pos.mpr hs)).1
  constructor
  · -- Lower bound: `su2Psi2 s ≥ -1 / 192` via `q ≤ q_hi = 1 / (1 + √(9 + s))`
    set s3 : ℝ := Real.sqrt (9 + s)
    set qhi : ℝ := 1 / (1 + s3)
    have hs3_sq : s3 ^ 2 = 9 + s := Real.sq_sqrt (by positivity)
    have hs3_gt3 : 3 < s3 := by
      have : (3 : ℝ) ^ 2 < 9 + s := by linarith
      nlinarith [Real.sqrt_nonneg (9 + s)]
    have h1s3_pos : 0 < 1 + s3 := by linarith
    have hs3_3_pos : 0 < s3 + 3 := by linarith
    have hs_fac : s = (s3 - 3) * (s3 + 3) := by nlinarith [hs3_sq]
    have hmono : 1 - 4 * qhi - s * qhi ^ 2 ≤ 1 - 4 * q - s * q ^ 2 := by
      have hdiff : (1 - 4 * q - s * q ^ 2) - (1 - 4 * qhi - s * qhi ^ 2) =
          (qhi - q) * (4 + s * (qhi + q)) := by ring
      have hqhi_pos : 0 < qhi := div_pos one_pos h1s3_pos
      have hge : 0 ≤ (qhi - q) * (4 + s * (qhi + q)) :=
        mul_nonneg (sub_nonneg.mpr hq_hi) (by positivity)
      linarith
    have hid : (1 - 4 * qhi - s * qhi ^ 2) / (4 * s) =
        -(1 / (2 * (s3 + 3) * (1 + s3) ^ 2)) := by
      dsimp only [qhi]
      field_simp [hs.ne', h1s3_pos.ne', hs3_3_pos.ne']
      nlinarith [hs3_sq]
    have hdiv : (1 - 4 * qhi - s * qhi ^ 2) / (4 * s) ≤ su2Psi2 s :=
      div_le_div_of_nonneg_right hmono (by positivity)
    have h192 : -(1 / 192 : ℝ) ≤ -(1 / (2 * (s3 + 3) * (1 + s3) ^ 2)) := by
      have hden : (192 : ℝ) < 2 * (s3 + 3) * (1 + s3) ^ 2 := by nlinarith
      have hlt : 1 / (2 * (s3 + 3) * (1 + s3) ^ 2) < 1 / 192 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    linarith
  · -- Upper bound: `su2Psi2 s ≤ 0` via `q ≥ q_lo = 1 / (2 + √(4 + s))`
    set r2 : ℝ := Real.sqrt (4 + s)
    set qlo : ℝ := 1 / (2 + r2)
    have hr2_sq : r2 ^ 2 = 4 + s := Real.sq_sqrt (by positivity)
    have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr (by positivity)
    have h2r2_pos : 0 < 2 + r2 := by linarith
    have hqlo_pos : 0 < qlo := div_pos one_pos h2r2_pos
    have hzero : 1 - 4 * qlo - s * qlo ^ 2 = 0 := by
      dsimp only [qlo]
      field_simp [h2r2_pos.ne']
      nlinarith [hr2_sq]
    have hdiff : 1 - 4 * q - s * q ^ 2 =
        (1 - 4 * qlo - s * qlo ^ 2) - (q - qlo) * (4 + s * (q + qlo)) := by ring
    have hnonpos : 1 - 4 * q - s * q ^ 2 ≤ 0 := by
      rw [hdiff, hzero, zero_sub]
      exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hq_lo) (by positivity))
    exact div_nonpos_of_nonpos_of_nonneg hnonpos (by positivity)

/-- **Tight Bounds on `su2Psi3`**: `-1 / 3072 ≤ su2Psi3 s ∧ su2Psi3 s ≤ 1 / 1152` for all `s > 0`.
Uses pure polynomial algebra on `P(q) = -3 + 12 q - s q + 6 s q² + s² q³`, whose difference
`P(a) - P(b)` is strictly positive for all `a > b ≥ q_lo2 = 1 / √(16 + (4/3) s)`. -/
theorem su2Psi3_bounds {s : ℝ} (hs : 0 < s) :
    -(1 / 3072 : ℝ) ≤ su2Psi3 s ∧ su2Psi3 s ≤ 1 / 1152 := by
  set q : ℝ := su2CPerp (Real.sqrt s)
  set w : ℝ := Real.sqrt (16 + (4 / 3) * s)
  set qlo2 : ℝ := 1 / w
  set s3 : ℝ := Real.sqrt (9 + s)
  set qhi : ℝ := 1 / (1 + s3)
  have hq_ge : qlo2 ≤ q := su2CPerp_ge_cubic hs
  have hq_le : q ≤ qhi := (su2CPerp_enclosure_sqrt hs).2
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have hw_sq : w ^ 2 = 16 + (4 / 3) * s := Real.sq_sqrt (by positivity)
  have hw_gt4 : 4 < w := by
    have : (4 : ℝ) ^ 2 < 16 + (4 / 3) * s := by linarith
    nlinarith [Real.sqrt_nonneg (16 + (4 / 3) * s)]
  have hs_w : s = (3 / 4) * (w ^ 2 - 16) := by linarith
  have hqlo2_pos : 0 < qlo2 := div_pos one_pos hw_pos
  -- Algebraic monotonicity of P(u) = -3 + 12 u - s u + 6 s u² + s² u³ on [qlo2, ∞)
  let P : ℝ → ℝ := fun u => -3 + 12 * u - s * u + 6 * s * u ^ 2 + s ^ 2 * u ^ 3
  have hdP_pos : 0 < 12 - s + 12 * s * qlo2 + 3 * s ^ 2 * qlo2 ^ 2 := by
    set t : ℝ := w - 4
    have ht : 0 < t := by dsimp only [t]; linarith
    have hw_t : w = t + 4 := by dsimp only [t]; ring
    have hpoly : (12 - s + 12 * s * qlo2 + 3 * s ^ 2 * qlo2 ^ 2) * (16 * w ^ 2) =
        15 * t ^ 4 + 384 * t ^ 3 + 2688 * t ^ 2 + 4608 * t + 3072 := by
      dsimp only [qlo2]
      field_simp [hw_pos.ne']
      rw [hs_w, hw_t]
      ring
    have hrhs_pos : 0 < 15 * t ^ 4 + 384 * t ^ 3 + 2688 * t ^ 2 + 4608 * t + 3072 := by positivity
    nlinarith [sq_pos_of_pos hw_pos]
  have hP_mono : ∀ a b : ℝ, qlo2 ≤ b → b ≤ a → P b ≤ P a := by
    intro a b hb hab
    have hfac : P a - P b = (a - b) * (12 - s + 6 * s * (a + b) + s ^ 2 * (a ^ 2 + a * b + b ^ 2)) := by
      dsimp only [P]; ring
    have hsum : 2 * qlo2 ≤ a + b := by linarith
    have hsq : 3 * qlo2 ^ 2 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith
    have hslope : 12 - s + 12 * s * qlo2 + 3 * s ^ 2 * qlo2 ^ 2 ≤
        12 - s + 6 * s * (a + b) + s ^ 2 * (a ^ 2 + a * b + b ^ 2) := by
      nlinarith [sq_pos_of_pos hs]
    have hge : 0 ≤ (a - b) * (12 - s + 6 * s * (a + b) + s ^ 2 * (a ^ 2 + a * b + b ^ 2)) :=
      mul_nonneg (sub_nonneg.mpr hab) (by linarith)
    linarith
  have hPlo : P qlo2 ≤ P q := hP_mono q qlo2 le_rfl hq_ge
  have hPhi : P q ≤ P qhi := hP_mono qhi q hq_ge hq_le
  constructor
  · -- Lower bound: `P qlo2 / (4 s²) = (48 - w²) / (12 w³ (w + 4)²) ≥ -1 / 3072`
    set t : ℝ := w - 4
    have ht : 0 < t := by dsimp only [t]; linarith
    have hw_t : w = t + 4 := by dsimp only [t]; ring
    have hPlo_id : P qlo2 / (4 * s ^ 2) = (48 - w ^ 2) / (12 * w ^ 3 * (w + 4) ^ 2) := by
      dsimp only [P, qlo2]
      have hw4 : w + 4 ≠ 0 := by linarith
      field_simp [hs.ne', hw_pos.ne', hw4]
      rw [hs_w]
      ring
    have hPlo_ge : -(1 / 3072 : ℝ) ≤ (48 - w ^ 2) / (12 * w ^ 3 * (w + 4) ^ 2) := by
      have hw4 : 0 < w + 4 := by linarith
      have hden : 0 < 3072 * w ^ 3 * (w + 4) ^ 2 := by positivity
      have hdiff : (48 - w ^ 2) / (12 * w ^ 3 * (w + 4) ^ 2) + 1 / 3072 =
          (t ^ 5 + 28 * t ^ 4 + 304 * t ^ 3 + 1344 * t ^ 2 + 2048 * t + 12288) /
            (3072 * w ^ 3 * (w + 4) ^ 2) := by
        field_simp [hw_pos.ne', hw4.ne']
        rw [hw_t]
        ring
      have hpos : 0 < (t ^ 5 + 28 * t ^ 4 + 304 * t ^ 3 + 1344 * t ^ 2 + 2048 * t + 12288) /
          (3072 * w ^ 3 * (w + 4) ^ 2) := by positivity
      linarith
    have hdiv : P qlo2 / (4 * s ^ 2) ≤ su2Psi3 s :=
      div_le_div_of_nonneg_right hPlo (by positivity)
    linarith
  · -- Upper bound: `P qhi / (4 s²) = (s3 + 5) / (4 (s3 + 3)² (1 + s3)³) ≤ 1 / 1152`
    have hs3_sq : s3 ^ 2 = 9 + s := Real.sq_sqrt (by positivity)
    have hs3_gt3 : 3 < s3 := by
      have : (3 : ℝ) ^ 2 < 9 + s := by linarith
      nlinarith [Real.sqrt_nonneg (9 + s)]
    set u : ℝ := s3 - 3
    have hu : 0 < u := by dsimp only [u]; linarith
    have hs3_u : s3 = u + 3 := by dsimp only [u]; ring
    have hs_u : s = s3 ^ 2 - 9 := by linarith
    have h1s3 : 0 < 1 + s3 := by linarith
    have hs3_3 : 0 < s3 + 3 := by linarith
    have hPhi_id : P qhi / (4 * s ^ 2) = (s3 + 5) / (4 * (s3 + 3) ^ 2 * (1 + s3) ^ 3) := by
      dsimp only [P, qhi]
      field_simp [hs.ne', h1s3.ne', hs3_3.ne']
      rw [hs_u]
      ring
    have hPhi_le : (s3 + 5) / (4 * (s3 + 3) ^ 2 * (1 + s3) ^ 3) ≤ 1 / 1152 := by
      have hdiff : 1 / 1152 - (s3 + 5) / (4 * (s3 + 3) ^ 2 * (1 + s3) ^ 3) =
          (u ^ 5 + 24 * u ^ 4 + 228 * u ^ 3 + 1072 * u ^ 2 + 2208 * u) /
            (1152 * (s3 + 3) ^ 2 * (1 + s3) ^ 3) := by
        field_simp [h1s3.ne', hs3_3.ne']
        rw [hs3_u]
        ring
      have hpos : 0 < (u ^ 5 + 24 * u ^ 4 + 228 * u ^ 3 + 1072 * u ^ 2 + 2208 * u) /
          (1152 * (s3 + 3) ^ 2 * (1 + s3) ^ 3) := by positivity
      linarith
    have hdiv : su2Psi3 s ≤ P qhi / (4 * s ^ 2) :=
      div_le_div_of_nonneg_right hPhi (by positivity)
    linarith

/-- Immediate corollary: `|su2Psi3 s| ≤ 1 / 1152` for all `s > 0`. -/
theorem abs_su2Psi3_le {s : ℝ} (hs : 0 < s) :
    |su2Psi3 s| ≤ 1 / 1152 := by
  obtain ⟨hlo, hhi⟩ := su2Psi3_bounds hs
  exact abs_le.mpr ⟨by linarith, hhi⟩

end SU2PsiDerivatives

/-! ## 3. Exact Opposite-Sign Cancellation, `vMF + O(β⁴)` Oscillation & Holley–Stroock Perturbed `W₁` -/

section CancellationAndPerturbedW1

/-- Exact strict positivity of the axial variance `m'(κ) = 1 - 3 m(κ)/κ - m(κ)² > 0` for ALL `κ > 0`,
proved directly from the exact integral identity `∫_{-1}^1 (x - m)² √(1 - x²) e^{κx} dx = Z₁ m'(κ) > 0`. -/
theorem su2MeanCos_deriv_pos {κ : ℝ} (hκ : 0 < κ) :
    0 < 1 - 3 * su2MeanCos κ / κ - (su2MeanCos κ) ^ 2 := by
  set m : ℝ := su2MeanCos κ
  have hZpos : 0 < su2Z1 κ := su2Z1_pos κ
  have hm_pos : 0 < m := su2MeanCos_pos hκ
  have hvar_pos : 0 < ∫ x in (-1 : ℝ)..1, (x - m) ^ 2 * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) := by
    apply intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
    · exact (by fun_prop : Continuous _).continuousOn
    · intro x _; positivity
    · refine ⟨0, by norm_num, ?_⟩
      have : (0 - m) ^ 2 * Real.sqrt (1 - 0 ^ 2) * Real.exp (κ * 0) = m ^ 2 := by norm_num
      rw [this]
      exact sq_pos_of_pos hm_pos
  have h1 : IntervalIntegrable (fun x => Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h2 : IntervalIntegrable
      (fun x => (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hx2 : (∫ x in (-1 : ℝ)..1, x ^ 2 * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) =
      su2Z1 κ - 3 * su2Z1 κ * su2CPerp κ := by
    have heq : (∫ x in (-1 : ℝ)..1, x ^ 2 * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) =
        (∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) -
        (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) := by
      rw [← intervalIntegral.integral_sub h1 h2]
      apply intervalIntegral.integral_congr
      intro x _; ring
    rw [heq]
    have h3 : (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) =
        3 * su2Z1 κ * su2CPerp κ := by
      unfold su2CPerp
      exact (mul_div_cancel₀ _ (by positivity : (3 * su2Z1 κ : ℝ) ≠ 0)).symm
    change su2Z1 κ - _ = _
    rw [h3]
  have hi_x2 : IntervalIntegrable (fun x => x ^ 2 * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))
      volume (-1) 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi_x1 : IntervalIntegrable
      (fun x => (2 * m) * (x * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi_x0 : IntervalIntegrable
      (fun x => m ^ 2 * (Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hexpand : (∫ x in (-1 : ℝ)..1, (x - m) ^ 2 * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) =
      su2Z1 κ * (1 - 3 * m / κ - m ^ 2) := by
    have hcongr : (∫ x in (-1 : ℝ)..1, (x - m) ^ 2 * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) =
        ∫ x in (-1 : ℝ)..1,
          (x ^ 2 * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) -
            (2 * m) * (x * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) +
            m ^ 2 * (Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))) := by
      apply intervalIntegral.integral_congr
      intro x _; ring
    rw [hcongr, intervalIntegral.integral_add (hi_x2.sub hi_x1) hi_x0,
      intervalIntegral.integral_sub hi_x2 hi_x1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change (∫ x in (-1 : ℝ)..1, x ^ 2 * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) -
        2 * m * su2M1 κ + m ^ 2 * su2Z1 κ = _
    rw [hx2, su2CPerp_eq_meanCos_div hκ]
    have hm1 : su2M1 κ = m * su2Z1 κ := by
      dsimp only [m]; unfold su2MeanCos; exact (div_mul_cancel₀ _ hZpos.ne').symm
    rw [hm1]
    dsimp only [m]
    ring
  rw [hexpand] at hvar_pos
  exact (mul_pos_iff_of_pos_left hZpos).mp hvar_pos

/-- **Exact Opposite-Sign Cancellation Core**:
`0 < su2Psi1 s + 2 * s * su2Psi2 s ∧ su2Psi1 s + 2 * s * su2Psi2 s ≤ su2Psi1 s` for all `s > 0`. -/
theorem su2Psi1_add_two_mul_su2Psi2_bounds {s : ℝ} (hs : 0 < s) :
    0 < su2Psi1 s + 2 * s * su2Psi2 s ∧
    su2Psi1 s + 2 * s * su2Psi2 s ≤ su2Psi1 s := by
  have hκ : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have hid : su2Psi1 s + 2 * s * su2Psi2 s =
      (1 - 3 * su2MeanCos (Real.sqrt s) / Real.sqrt s - (su2MeanCos (Real.sqrt s)) ^ 2) / 2 := by
    unfold su2Psi1 su2Psi2
    rw [su2CPerp_eq_meanCos_div hκ]
    field_simp [hs.ne', hκ.ne']
    nlinarith [hsq]
  refine ⟨?_, ?_⟩
  · rw [hid]
    exact div_pos (su2MeanCos_deriv_pos hκ) (by norm_num)
  · have h2 := (su2Psi2_bounds hs).2
    nlinarith

/-- **Exact Opposite-Sign Norm Cancellation Lemma**:
For ANY `s > 0`, ANY `0 ≤ h² ≤ s`, and ANY unit vector decomposed as `d_par² + d_perp² = 1`:
`(su2Psi1 s + 2 * h² * su2Psi2 s)² * d_par² + (su2Psi1 s)² * d_perp² ≤ (su2Psi1 s)² ≤ (1/8)²`. -/
theorem su2_opposite_sign_cancellation {s h2 d_par d_perp : ℝ}
    (hs : 0 < s) (hh0 : 0 ≤ h2) (hhs : h2 ≤ s) (hd : d_par ^ 2 + d_perp ^ 2 = 1) :
    (su2Psi1 s + 2 * h2 * su2Psi2 s) ^ 2 * d_par ^ 2 + (su2Psi1 s) ^ 2 * d_perp ^ 2 ≤
      (su2Psi1 s) ^ 2 ∧
    (su2Psi1 s) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
  have h1 := su2Psi1_bounds hs
  have h2_le := (su2Psi2_bounds hs).2
  have hcomb := (su2Psi1_add_two_mul_su2Psi2_bounds hs).1
  have hlo : 0 < su2Psi1 s + 2 * h2 * su2Psi2 s := by nlinarith
  have hhi : su2Psi1 s + 2 * h2 * su2Psi2 s ≤ su2Psi1 s := by nlinarith
  have hsq_le : (su2Psi1 s + 2 * h2 * su2Psi2 s) ^ 2 ≤ (su2Psi1 s) ^ 2 :=
    pow_le_pow_left₀ hlo.le hhi 2
  constructor
  · calc (su2Psi1 s + 2 * h2 * su2Psi2 s) ^ 2 * d_par ^ 2 + (su2Psi1 s) ^ 2 * d_perp ^ 2
        ≤ (su2Psi1 s) ^ 2 * d_par ^ 2 + (su2Psi1 s) ^ 2 * d_perp ^ 2 := by
          nlinarith [sq_nonneg d_par]
      _ = (su2Psi1 s) ^ 2 * (d_par ^ 2 + d_perp ^ 2) := by ring
      _ = (su2Psi1 s) ^ 2 := by rw [hd, mul_one]
  · exact pow_le_pow_left₀ h1.1.le h1.2 2

/-- `su2Psi1` is antitone on `[0, ∞)` and `su2Psi1 s + s / 192` is monotone on `[0, ∞)`. -/
lemma su2Psi1_antitoneOn_Ici : AntitoneOn su2Psi1 (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0) continuous_su2Psi1.continuousOn
  · intro s hs
    rw [interior_Ici] at hs
    exact (hasDerivAt_su2Psi1 hs).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    rw [(hasDerivAt_su2Psi1 hs).deriv]
    exact (su2Psi2_bounds hs).2

lemma su2Psi1_add_linear_monotoneOn_Ici :
    MonotoneOn (fun s : ℝ => su2Psi1 s + s / 192) (Ici 0) := by
  have hcont : Continuous (fun s : ℝ => su2Psi1 s + s / 192) :=
    continuous_su2Psi1.add (continuous_id.div_const 192)
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
  · intro s hs
    rw [interior_Ici] at hs
    have hd : HasDerivAt (fun t : ℝ => su2Psi1 t + t / 192) (su2Psi2 s + 1 / 192) s :=
      (hasDerivAt_su2Psi1 hs).add ((hasDerivAt_id' s).div_const 192)
    exact hd.differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hd : HasDerivAt (fun t : ℝ => su2Psi1 t + t / 192) (su2Psi2 s + 1 / 192) s :=
      (hasDerivAt_su2Psi1 hs).add ((hasDerivAt_id' s).div_const 192)
    rw [hd.deriv]
    linarith [(su2Psi2_bounds hs).1]

/-- Global `1/192`-Lipschitz bound on `su2Psi1` for all `0 ≤ s, 0 ≤ s₀`. -/
theorem su2Psi1_lipschitz {s s₀ : ℝ} (hs : 0 ≤ s) (hs₀ : 0 ≤ s₀) :
    |su2Psi1 s - su2Psi1 s₀| ≤ (1 / 192) * |s - s₀| := by
  rcases le_total s₀ s with hle | hle
  · have h1 : su2Psi1 s ≤ su2Psi1 s₀ := su2Psi1_antitoneOn_Ici hs₀ hs hle
    have h2 : su2Psi1 s₀ + s₀ / 192 ≤ su2Psi1 s + s / 192 :=
      su2Psi1_add_linear_monotoneOn_Ici hs₀ hs hle
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have h1 : su2Psi1 s₀ ≤ su2Psi1 s := su2Psi1_antitoneOn_Ici hs hs₀ hle
    have h2 : su2Psi1 s + s / 192 ≤ su2Psi1 s₀ + s₀ / 192 :=
      su2Psi1_add_linear_monotoneOn_Ici hs hs₀ hle
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Exact 2nd-Order Taylor Enclosure on `su2Psi`** for ALL `0 ≤ s, 0 ≤ s₀`:
`-(1/384) * (s - s₀)² ≤ su2Psi s - su2Psi s₀ - su2Psi1 s₀ * (s - s₀) ≤ 0`. -/
theorem su2Psi_taylor_bounds {s s₀ : ℝ} (hs : 0 ≤ s) (hs₀ : 0 ≤ s₀) :
    -(1 / 384 : ℝ) * (s - s₀) ^ 2 ≤ su2Psi s - su2Psi s₀ - su2Psi1 s₀ * (s - s₀) ∧
    su2Psi s - su2Psi s₀ - su2Psi1 s₀ * (s - s₀) ≤ 0 := by
  let g : ℝ → ℝ := fun t => su2Psi t - su2Psi s₀ - su2Psi1 s₀ * (t - s₀)
  let h : ℝ → ℝ := fun t => su2Psi t - su2Psi s₀ - su2Psi1 s₀ * (t - s₀) + (1 / 384) * (t - s₀) ^ 2
  have hg_cont : Continuous g := by
    dsimp only [g]; exact (continuous_su2Psi.sub continuous_const).sub (by fun_prop)
  have hh_cont : Continuous h := by
    dsimp only [h]; exact hg_cont.add (by fun_prop)
  have hg_deriv : ∀ t : ℝ, 0 < t → HasDerivAt g (su2Psi1 t - su2Psi1 s₀) t := by
    intro t ht
    have hlin : HasDerivAt (fun u : ℝ => su2Psi1 s₀ * (u - s₀)) (su2Psi1 s₀) t := by
      simpa using ((hasDerivAt_id' t).sub_const s₀).const_mul (su2Psi1 s₀)
    convert ((hasDerivAt_su2Psi ht).sub_const (su2Psi s₀)).sub hlin using 1
  have hh_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt h ((su2Psi1 t + t / 192) - (su2Psi1 s₀ + s₀ / 192)) t := by
    intro t ht
    have hq : HasDerivAt (fun u : ℝ => (1 / 384 : ℝ) * (u - s₀) ^ 2) ((1 / 192) * (t - s₀)) t := by
      have hp : HasDerivAt (fun u : ℝ => (u - s₀) ^ 2) (2 * (t - s₀)) t := by
        convert ((hasDerivAt_id' t).sub_const s₀).pow 2 using 1; ring
      convert hp.const_mul (1 / 384 : ℝ) using 1; ring
    convert (hg_deriv t ht).add hq using 1; ring
  have hg0 : g s₀ = 0 := by simp [g]
  have hh0 : h s₀ = 0 := by simp [h]
  rcases le_total s₀ s with hle | hle
  · -- Case `s₀ ≤ s`: `g` antitone on `[s₀, ∞)`, `h` monotone on `[s₀, ∞)`
    have hg_anti : AntitoneOn g (Ici s₀) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici s₀) hg_cont.continuousOn
      · intro t ht
        rw [interior_Ici] at ht
        exact (hg_deriv t (lt_of_le_of_lt hs₀ ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht0 : 0 < t := lt_of_le_of_lt hs₀ ht
        rw [(hg_deriv t ht0).deriv]
        have := su2Psi1_antitoneOn_Ici hs₀ ht0.le (le_of_lt ht)
        linarith
    have hh_mono : MonotoneOn h (Ici s₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici s₀) hh_cont.continuousOn
      · intro t ht
        rw [interior_Ici] at ht
        exact (hh_deriv t (lt_of_le_of_lt hs₀ ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht0 : 0 < t := lt_of_le_of_lt hs₀ ht
        rw [(hh_deriv t ht0).deriv]
        have := su2Psi1_add_linear_monotoneOn_Ici hs₀ ht0.le (le_of_lt ht)
        linarith
    have hg_le : g s ≤ g s₀ := hg_anti (le_refl s₀) hle hle
    have hh_ge : h s₀ ≤ h s := hh_mono (le_refl s₀) hle hle
    dsimp only [g, h] at hg_le hh_ge hg0 hh0
    exact ⟨by linarith, by linarith⟩
  · -- Case `0 ≤ s ≤ s₀`: `g` monotone on `[0, s₀]`, `h` antitone on `[0, s₀]`
    have hg_mono : MonotoneOn g (Icc 0 s₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s₀) hg_cont.continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        exact (hg_deriv t ht.1).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hg_deriv t ht.1).deriv]
        have := su2Psi1_antitoneOn_Ici ht.1.le hs₀ ht.2.le
        linarith
    have hh_anti : AntitoneOn h (Icc 0 s₀) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 s₀) hh_cont.continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        exact (hh_deriv t ht.1).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hh_deriv t ht.1).deriv]
        have := su2Psi1_add_linear_monotoneOn_Ici ht.1.le hs₀ ht.2.le
        linarith
    have hg_le : g s ≤ g s₀ := hg_mono ⟨hs, hle⟩ ⟨hs₀, le_refl s₀⟩ hle
    have hh_ge : h s₀ ≤ h s := hh_anti ⟨hs, hle⟩ ⟨hs₀, le_refl s₀⟩ hle
    dsimp only [g, h] at hg_le hh_ge hg0 hh0
    exact ⟨by linarith, by linarith⟩

/-- **Exact `vMF + O(β⁴)` Remainder Oscillation Bound**:
Whenever `0 ≤ s, 0 ≤ s₀` and `|s - s₀| ≤ 10 * β²`:
`-(25 / 96) * β⁴ ≤ su2Psi s - su2Psi s₀ - su2Psi1 s₀ * (s - s₀) ≤ 0`. -/
theorem su2Psi_vmf_oscillation_bound {β s s₀ : ℝ}
    (hs : 0 ≤ s) (hs₀ : 0 ≤ s₀) (hdiff : |s - s₀| ≤ 10 * β ^ 2) :
    -(25 / 96 : ℝ) * β ^ 4 ≤ su2Psi s - su2Psi s₀ - su2Psi1 s₀ * (s - s₀) ∧
    su2Psi s - su2Psi s₀ - su2Psi1 s₀ * (s - s₀) ≤ 0 := by
  obtain ⟨hlo, hhi⟩ := su2Psi_taylor_bounds hs hs₀
  have hsq : (s - s₀) ^ 2 ≤ 100 * β ^ 4 := by
    have h1 : |s - s₀| ^ 2 ≤ (10 * β ^ 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    rw [sq_abs] at h1
    linarith
  exact ⟨by linarith, hhi⟩

/-- **Euclidean Staple Norm-Difference Bound (`|s - s₀| ≤ 10 β²`)**:
For `B, H ∈ ℝ⁴` with `‖B‖ ≤ 1` (`euclidSq B ≤ 1`), `‖H‖ ≤ 5 β` (`euclidSq H ≤ (5 β)²`), `0 ≤ β`,
`s = ‖β B + H‖²`, and `s₀ = β² ‖B‖² + ‖H‖²`, we have `|s - s₀| ≤ 10 β²`. -/
theorem su2_staple_norm_sq_diff_le {β : ℝ} (hβ : 0 ≤ β) {B H : Fin 4 → ℝ}
    (hB : euclidSq B ≤ 1) (hH : euclidSq H ≤ (5 * β) ^ 2) :
    |euclidSq (fun i => β * B i + H i) - (β ^ 2 * euclidSq B + euclidSq H)| ≤ 10 * β ^ 2 := by
  have hdiff : euclidSq (fun i => β * B i + H i) - (β ^ 2 * euclidSq B + euclidSq H) =
      2 * β * (B 0 * H 0 + B 1 * H 1 + B 2 * H 2 + B 3 * H 3) := by
    unfold euclidSq; ring
  rw [hdiff]
  have hcs : (B 0 * H 0 + B 1 * H 1 + B 2 * H 2 + B 3 * H 3) ^ 2 ≤ euclidSq B * euclidSq H := by
    unfold euclidSq
    nlinarith [sq_nonneg (B 0 * H 1 - B 1 * H 0), sq_nonneg (B 0 * H 2 - B 2 * H 0),
      sq_nonneg (B 0 * H 3 - B 3 * H 0), sq_nonneg (B 1 * H 2 - B 2 * H 1),
      sq_nonneg (B 1 * H 3 - B 3 * H 1), sq_nonneg (B 2 * H 3 - B 3 * H 2)]
  have hprod : euclidSq B * euclidSq H ≤ (5 * β) ^ 2 := by
    calc euclidSq B * euclidSq H ≤ 1 * (5 * β) ^ 2 :=
          mul_le_mul hB hH (euclidSq_nonneg H) (by norm_num)
      _ = (5 * β) ^ 2 := one_mul _
  have hdot : |B 0 * H 0 + B 1 * H 1 + B 2 * H 2 + B 3 * H 3| ≤ 5 * β := by
    have hsq : (B 0 * H 0 + B 1 * H 1 + B 2 * H 2 + B 3 * H 3) ^ 2 ≤ (5 * β) ^ 2 := hcs.trans hprod
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * β)]
  nlinarith

/-- Exact 2nd-order Taylor bound on `su2Psi1` from `|su2Psi3| ≤ 1 / 1152`:
for all `0 < s₀` and `0 ≤ s`:
`|su2Psi1 s - su2Psi1 s₀ - su2Psi2 s₀ * (s - s₀)| ≤ (1 / 2304) * (s - s₀)²`. -/
theorem su2Psi1_taylor2_bound {s s₀ : ℝ} (hs : 0 ≤ s) (hs₀ : 0 < s₀) :
    |su2Psi1 s - su2Psi1 s₀ - su2Psi2 s₀ * (s - s₀)| ≤ (1 / 2304 : ℝ) * (s - s₀) ^ 2 := by
  have hanti2 : AntitoneOn (fun t : ℝ => su2Psi2 t - t / 1152) (Ioi 0) := by
    have hcont : ContinuousOn (fun t : ℝ => su2Psi2 t - t / 1152) (Ioi 0) :=
      continuousOn_su2Psi2.sub (continuous_id.div_const 1152).continuousOn
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcont
    · intro t ht
      rw [interior_Ioi] at ht
      have hd : HasDerivAt (fun u : ℝ => su2Psi2 u - u / 1152) (su2Psi3 t - 1 / 1152) t :=
        (hasDerivAt_su2Psi2 ht).sub ((hasDerivAt_id' t).div_const 1152)
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      have hd : HasDerivAt (fun u : ℝ => su2Psi2 u - u / 1152) (su2Psi3 t - 1 / 1152) t :=
        (hasDerivAt_su2Psi2 ht).sub ((hasDerivAt_id' t).div_const 1152)
      rw [hd.deriv]
      linarith [(su2Psi3_bounds ht).2]
  have hmono2 : MonotoneOn (fun t : ℝ => su2Psi2 t + t / 1152) (Ioi 0) := by
    have hcont : ContinuousOn (fun t : ℝ => su2Psi2 t + t / 1152) (Ioi 0) :=
      continuousOn_su2Psi2.add (continuous_id.div_const 1152).continuousOn
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0) hcont
    · intro t ht
      rw [interior_Ioi] at ht
      have hd : HasDerivAt (fun u : ℝ => su2Psi2 u + u / 1152) (su2Psi3 t + 1 / 1152) t :=
        (hasDerivAt_su2Psi2 ht).add ((hasDerivAt_id' t).div_const 1152)
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      have hd : HasDerivAt (fun u : ℝ => su2Psi2 u + u / 1152) (su2Psi3 t + 1 / 1152) t :=
        (hasDerivAt_su2Psi2 ht).add ((hasDerivAt_id' t).div_const 1152)
      rw [hd.deriv]
      linarith [(su2Psi3_bounds ht).1]
  let fu : ℝ → ℝ := fun t =>
    su2Psi1 t - su2Psi1 s₀ - su2Psi2 s₀ * (t - s₀) - (1 / 2304) * (t - s₀) ^ 2
  let fl : ℝ → ℝ := fun t =>
    su2Psi1 t - su2Psi1 s₀ - su2Psi2 s₀ * (t - s₀) + (1 / 2304) * (t - s₀) ^ 2
  have hfu_cont : Continuous fu := by
    dsimp only [fu]; exact ((continuous_su2Psi1.sub continuous_const).sub (by fun_prop)).sub (by fun_prop)
  have hfl_cont : Continuous fl := by
    dsimp only [fl]; exact ((continuous_su2Psi1.sub continuous_const).sub (by fun_prop)).add (by fun_prop)
  have hfu_d : ∀ t : ℝ, 0 < t →
      HasDerivAt fu ((su2Psi2 t - t / 1152) - (su2Psi2 s₀ - s₀ / 1152)) t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℝ => su2Psi2 s₀ * (u - s₀)) (su2Psi2 s₀) t := by
      simpa using ((hasDerivAt_id' t).sub_const s₀).const_mul (su2Psi2 s₀)
    have h2 : HasDerivAt (fun u : ℝ => (1 / 2304 : ℝ) * (u - s₀) ^ 2) ((1 / 1152) * (t - s₀)) t := by
      have hp : HasDerivAt (fun u : ℝ => (u - s₀) ^ 2) (2 * (t - s₀)) t := by
        convert ((hasDerivAt_id' t).sub_const s₀).pow 2 using 1; ring
      convert hp.const_mul (1 / 2304 : ℝ) using 1; ring
    convert (((hasDerivAt_su2Psi1 ht).sub_const (su2Psi1 s₀)).sub h1).sub h2 using 1; ring
  have hfl_d : ∀ t : ℝ, 0 < t →
      HasDerivAt fl ((su2Psi2 t + t / 1152) - (su2Psi2 s₀ + s₀ / 1152)) t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℝ => su2Psi2 s₀ * (u - s₀)) (su2Psi2 s₀) t := by
      simpa using ((hasDerivAt_id' t).sub_const s₀).const_mul (su2Psi2 s₀)
    have h2 : HasDerivAt (fun u : ℝ => (1 / 2304 : ℝ) * (u - s₀) ^ 2) ((1 / 1152) * (t - s₀)) t := by
      have hp : HasDerivAt (fun u : ℝ => (u - s₀) ^ 2) (2 * (t - s₀)) t := by
        convert ((hasDerivAt_id' t).sub_const s₀).pow 2 using 1; ring
      convert hp.const_mul (1 / 2304 : ℝ) using 1; ring
    convert (((hasDerivAt_su2Psi1 ht).sub_const (su2Psi1 s₀)).sub h1).add h2 using 1; ring
  have hfu0 : fu s₀ = 0 := by simp [fu]
  have hfl0 : fl s₀ = 0 := by simp [fl]
  rcases le_total s₀ s with hle | hle
  · have hfu_anti : AntitoneOn fu (Ici s₀) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici s₀) hfu_cont.continuousOn
      · intro t ht; rw [interior_Ici] at ht
        exact (hfu_d t (lt_trans hs₀ ht)).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ici] at ht
        have ht0 : 0 < t := lt_trans hs₀ ht
        rw [(hfu_d t ht0).deriv]
        have := hanti2 hs₀ ht0 ht.le
        linarith
    have hfl_mono : MonotoneOn fl (Ici s₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici s₀) hfl_cont.continuousOn
      · intro t ht; rw [interior_Ici] at ht
        exact (hfl_d t (lt_trans hs₀ ht)).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ici] at ht
        have ht0 : 0 < t := lt_trans hs₀ ht
        rw [(hfl_d t ht0).deriv]
        have := hmono2 hs₀ ht0 ht.le
        linarith
    have h1 : fu s ≤ fu s₀ := hfu_anti (le_refl s₀) hle hle
    have h2 : fl s₀ ≤ fl s := hfl_mono (le_refl s₀) hle hle
    dsimp only [fu, fl] at h1 h2 hfu0 hfl0
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hfu_mono : MonotoneOn fu (Icc 0 s₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s₀) hfu_cont.continuousOn
      · intro t ht; rw [interior_Icc] at ht
        exact (hfu_d t ht.1).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        rw [(hfu_d t ht.1).deriv]
        have := hanti2 ht.1 hs₀ ht.2.le
        linarith
    have hfl_anti : AntitoneOn fl (Icc 0 s₀) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 s₀) hfl_cont.continuousOn
      · intro t ht; rw [interior_Icc] at ht
        exact (hfl_d t ht.1).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        rw [(hfl_d t ht.1).deriv]
        have := hmono2 ht.1 hs₀ ht.2.le
        linarith
    have h1 : fu s ≤ fu s₀ := hfu_mono ⟨hs, hle⟩ ⟨hs₀.le, le_refl s₀⟩ hle
    have h2 : fl s₀ ≤ fl s := hfl_anti ⟨hs, hle⟩ ⟨hs₀.le, le_refl s₀⟩ hle
    dsimp only [fu, fl] at h1 h2 hfu0 hfl0
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Straight-chord exterior-staple remainder bound `r₁(β) = (5/48) β⁴ + (125/288) β⁶`. -/
def su2ChordRem1 (β : ℝ) : ℝ :=
  (5 / 48) * β ^ 4 + (125 / 288) * β ^ 6

/-- Straight-chord shared-plaquette side-link remainder bound `r₂(β) = (5/8) β⁴`. -/
def su2ChordRem2 (β : ℝ) : ℝ :=
  (5 / 8) * β ^ 4

/-- **Exact Derivation of Straight-Chord Exterior-Staple Remainder `r₁`**:
Combines `su2Psi1_lipschitz` (`1/192`) and `su2Psi1_taylor2_bound` (`1/2304`) with `|s - s₀| ≤ 10 β²`
and `|⟨H, Δ⟩| ≤ 5 β`, `|⟨B u₀, Δ⟩| ≤ 1` to bound the nonlinear perturbation remainder by `su2ChordRem1 β`. -/
theorem su2_straight_chord_r1_bound {β s s₀ cB cH : ℝ} (hβ : 0 ≤ β)
    (hs : 0 ≤ s) (hs₀ : 0 < s₀) (hdiff : |s - s₀| ≤ 10 * β ^ 2)
    (hcB : |cB| ≤ 1) (hcH : |cH| ≤ 5 * β) :
    |2 * β ^ 2 * (su2Psi1 s - su2Psi1 s₀) * cB +
      2 * β * (su2Psi1 s - su2Psi1 s₀ - su2Psi2 s₀ * (s - s₀)) * cH| ≤
      su2ChordRem1 β := by
  have hlip := su2Psi1_lipschitz hs hs₀.le
  have ht2 := su2Psi1_taylor2_bound hs hs₀
  have h1 : |2 * β ^ 2 * (su2Psi1 s - su2Psi1 s₀) * cB| ≤ (5 / 48) * β ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * β ^ 2)]
    have ha : |su2Psi1 s - su2Psi1 s₀| ≤ (5 / 96) * β ^ 2 := by linarith
    have hb : |su2Psi1 s - su2Psi1 s₀| * |cB| ≤ ((5 / 96) * β ^ 2) * 1 :=
      mul_le_mul ha hcB (abs_nonneg _) (by positivity)
    calc 2 * β ^ 2 * |su2Psi1 s - su2Psi1 s₀| * |cB|
        = 2 * β ^ 2 * (|su2Psi1 s - su2Psi1 s₀| * |cB|) := by ring
      _ ≤ 2 * β ^ 2 * (((5 / 96) * β ^ 2) * 1) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (5 / 48) * β ^ 4 := by ring
  have h2 : |2 * β * (su2Psi1 s - su2Psi1 s₀ - su2Psi2 s₀ * (s - s₀)) * cH| ≤ (125 / 288) * β ^ 6 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * β)]
    have hsq : (s - s₀) ^ 2 ≤ 100 * β ^ 4 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      rw [sq_abs] at this; linarith
    have ha : |su2Psi1 s - su2Psi1 s₀ - su2Psi2 s₀ * (s - s₀)| ≤ (25 / 576) * β ^ 4 := by linarith
    have hb : |su2Psi1 s - su2Psi1 s₀ - su2Psi2 s₀ * (s - s₀)| * |cH| ≤
        ((25 / 576) * β ^ 4) * (5 * β) :=
      mul_le_mul ha hcH (abs_nonneg _) (by positivity)
    calc 2 * β * |su2Psi1 s - su2Psi1 s₀ - su2Psi2 s₀ * (s - s₀)| * |cH|
        = 2 * β * (|su2Psi1 s - su2Psi1 s₀ - su2Psi2 s₀ * (s - s₀)| * |cH|) := by ring
      _ ≤ 2 * β * (((25 / 576) * β ^ 4) * (5 * β)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (125 / 288) * β ^ 6 := by ring
  exact (abs_add_le _ _).trans (by unfold su2ChordRem1; linarith)

/-- **Exact Derivation of Straight-Chord Side-Link Remainder `r₂`**:
Bounds the nonlinear perturbation remainder for a side link in `B_a` by `su2ChordRem2 β = (5/8) β⁴`. -/
theorem su2_straight_chord_r2_bound {β s s₀ cB cH : ℝ} (hβ : 0 ≤ β)
    (hs : 0 ≤ s) (hs₀ : 0 ≤ s₀) (hdiff : |s - s₀| ≤ 10 * β ^ 2)
    (hcB : |cB| ≤ 1) (hcH : |cH| ≤ 5 * β) :
    |2 * β ^ 2 * (su2Psi1 s - su2Psi1 s₀) * cB +
      2 * β * (su2Psi1 s - su2Psi1 s₀) * cH| ≤
      su2ChordRem2 β := by
  have hlip := su2Psi1_lipschitz hs hs₀
  have ha : |su2Psi1 s - su2Psi1 s₀| ≤ (5 / 96) * β ^ 2 := by linarith
  have h1 : |2 * β ^ 2 * (su2Psi1 s - su2Psi1 s₀) * cB| ≤ (5 / 48) * β ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * β ^ 2)]
    have hb : |su2Psi1 s - su2Psi1 s₀| * |cB| ≤ ((5 / 96) * β ^ 2) * 1 :=
      mul_le_mul ha hcB (abs_nonneg _) (by positivity)
    calc 2 * β ^ 2 * |su2Psi1 s - su2Psi1 s₀| * |cB|
        = 2 * β ^ 2 * (|su2Psi1 s - su2Psi1 s₀| * |cB|) := by ring
      _ ≤ 2 * β ^ 2 * (((5 / 96) * β ^ 2) * 1) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (5 / 48) * β ^ 4 := by ring
  have h2 : |2 * β * (su2Psi1 s - su2Psi1 s₀) * cH| ≤ (25 / 48) * β ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * β)]
    have hb : |su2Psi1 s - su2Psi1 s₀| * |cH| ≤ ((5 / 96) * β ^ 2) * (5 * β) :=
      mul_le_mul ha hcH (abs_nonneg _) (by positivity)
    calc 2 * β * |su2Psi1 s - su2Psi1 s₀| * |cH|
        = 2 * β * (|su2Psi1 s - su2Psi1 s₀| * |cH|) := by ring
      _ ≤ 2 * β * (((5 / 96) * β ^ 2) * (5 * β)) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (25 / 48) * β ^ 4 := by ring
  exact (abs_add_le _ _).trans (by unfold su2ChordRem2; linarith)

/-- **Exact Side-Link Linear Coefficient Bound**:
For `0 < β`, `0 ≤ h ≤ 5 β`, and `h² ≤ s₀`, the side-link linear coefficient `2 β su2Psi1(s₀) h`
is bounded by `β * (5 β / (1 + √(9 + 25 β²)))`. -/
theorem su2_side_link_linear_bound {β h s₀ : ℝ} (hβ : 0 < β) (hh0 : 0 ≤ h) (hh5 : h ≤ 5 * β)
    (hs₀ : h ^ 2 ≤ s₀) :
    2 * β * su2Psi1 s₀ * h ≤ β * (5 * β / (1 + Real.sqrt (9 + 25 * β ^ 2))) := by
  have hanti : su2Psi1 s₀ ≤ su2Psi1 (h ^ 2) :=
    su2Psi1_antitoneOn_Ici (sq_nonneg h) (le_trans (sq_nonneg h) hs₀) hs₀
  have h2psi : 2 * su2Psi1 (h ^ 2) * h = su2MeanCos h := by
    rcases eq_or_lt_of_le hh0 with rfl | hh_pos
    · simp [su2MeanCos_zero]
    · unfold su2Psi1
      rw [Real.sqrt_sq hh_pos.le, su2CPerp_eq_meanCos_div hh_pos]
      field_simp [hh_pos.ne']
  have hm_mono : MonotoneOn su2MeanCos (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) continuous_su2MeanCos.continuousOn
    · intro c hc; rw [interior_Ici] at hc
      exact (hasDerivAt_su2MeanCos hc).differentiableAt.differentiableWithinAt
    · intro c hc; rw [interior_Ici] at hc
      rw [(hasDerivAt_su2MeanCos hc).deriv]
      exact (su2MeanCos_deriv_pos hc).le
  have hm_le : su2MeanCos h ≤ su2MeanCos (5 * β) := hm_mono hh0 (show (0 : ℝ) ≤ 5 * β by positivity) hh5
  have hm_ub := (su2MeanCos_enclosure (show 0 < 5 * β by positivity)).2
  have h5sq : (5 * β) ^ 2 = 25 * β ^ 2 := by ring
  rw [h5sq] at hm_ub
  calc 2 * β * su2Psi1 s₀ * h
      = β * (2 * su2Psi1 s₀ * h) := by ring
    _ ≤ β * (2 * su2Psi1 (h ^ 2) * h) := by
        apply mul_le_mul_of_nonneg_left _ hβ.le
        nlinarith
    _ = β * su2MeanCos h := by rw [h2psi]
    _ ≤ β * su2MeanCos (5 * β) := mul_le_mul_of_nonneg_left hm_le hβ.le
    _ ≤ β * (5 * β / (1 + Real.sqrt (9 + 25 * β ^ 2))) :=
        mul_le_mul_of_nonneg_left hm_ub hβ.le

/-- Holley–Stroock & perturbed chordal `W₁` constants for `n_nbr` parallel satellites. -/
def su2OscR (n_nbr β : ℝ) : ℝ :=
  n_nbr * (25 / 96) * β ^ 4

def su2LamHS (n_nbr β : ℝ) : ℝ :=
  3 * Real.exp (-(su2OscR n_nbr β))

def su2EpsR (n_nbr β : ℝ) : ℝ :=
  Real.exp (su2OscR n_nbr β) - 1

def su2PerturbedCW1 (n_nbr β : ℝ) : ℝ :=
  1 / 4 + (su2EpsR n_nbr β + (su2EpsR n_nbr β) ^ 2) / (2 * Real.sqrt 3)

/-- **Measure-Theoretic Holley–Stroock Poincaré & Perturbed Chordal `W₁` Covariance Lemma**:
For ANY probability measure `μ₀` on `Ω` and ANY bounded measurable potential perturbation `R` with
`-oscR ≤ R ω ≤ 0` (`oscR ≥ 0`), setting `Z_R = ∫ exp (R ω) ∂μ₀` and density `w ω = exp (R ω) / Z_R`:
1. `e^{-oscR} ≤ Z_R ≤ 1` and `∀ ω, |w ω - 1| ≤ e^{oscR} - 1`,
2. **Holley–Stroock Poincaré**: `Var_{μ₀}(f) ≤ (1/3) E_{μ₀}[G]` (`G ≥ 0`) implies
   `Var_μ(f) ≤ (1 / (3 e^{-oscR})) E_μ[G]`,
3. **Perturbed Chordal `W₁` Covariance**: `|Cov_{μ₀}(f, g)| ≤ 1/4`, `Var_{μ₀}(f) ≤ 1/3`,
   `Var_{μ₀}(g) ≤ 1/4` implies `|Cov_μ(f, g)| ≤ 1/4 + (epsR + epsR²) / (2 √3)`,
4. **Remainder Covariance**: `Var_μ(f) ≤ 1 / (3 e^{-oscR})` and `Var_μ(r) ≤ r_bd²` implies
   `|Cov_μ(f, r)| ≤ r_bd / √(3 e^{-oscR})`. -/
theorem holley_stroock_poincare_and_perturbed_w1_cov
    {Ω : Type*} [MeasurableSpace Ω] (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀]
    {R : Ω → ℝ} {oscR : ℝ} (hosc : 0 ≤ oscR)
    (hR_meas : Measurable R) (hR_bounds : ∀ ω, -oscR ≤ R ω ∧ R ω ≤ 0) :
    let Z_R : ℝ := ∫ ω, Real.exp (R ω) ∂μ₀
    let w : Ω → ℝ := fun ω => Real.exp (R ω) / Z_R
    let epsR : ℝ := Real.exp oscR - 1
    let lamHS : ℝ := 3 * Real.exp (-oscR)
    (Real.exp (-oscR) ≤ Z_R ∧ Z_R ≤ 1) ∧
    (∀ ω, |w ω - 1| ≤ epsR) ∧
    (∀ (f G : Ω → ℝ),
      Integrable (fun ω => (f ω - ∫ x, f x ∂μ₀) ^ 2) μ₀ →
      Integrable (fun ω => w ω * f ω) μ₀ →
      Integrable (fun ω => w ω * (f ω) ^ 2) μ₀ →
      Integrable G μ₀ → (∀ ω, 0 ≤ G ω) →
      (∫ ω, (f ω - ∫ x, f x ∂μ₀) ^ 2 ∂μ₀ ≤ (1 / 3) * ∫ ω, G ω ∂μ₀) →
      ∫ ω, w ω * (f ω - ∫ x, w x * f x ∂μ₀) ^ 2 ∂μ₀ ≤
        (1 / lamHS) * ∫ ω, w ω * G ω ∂μ₀) ∧
    (∀ (f g : Ω → ℝ),
      let f0 : Ω → ℝ := fun ω => f ω - ∫ x, f x ∂μ₀
      let g0 : Ω → ℝ := fun ω => g ω - ∫ x, g x ∂μ₀
      Integrable f0 μ₀ → Integrable g0 μ₀ →
      Integrable (fun ω => f0 ω ^ 2) μ₀ → Integrable (fun ω => g0 ω ^ 2) μ₀ →
      Integrable (fun ω => f0 ω * g0 ω) μ₀ →
      Integrable (fun ω => (w ω - 1) * (f0 ω * g0 ω)) μ₀ →
      Integrable (fun ω => (w ω - 1) * f0 ω) μ₀ →
      Integrable (fun ω => (w ω - 1) * g0 ω) μ₀ →
      |∫ ω, f0 ω * g0 ω ∂μ₀| ≤ 1 / 4 →
      ∫ ω, f0 ω ^ 2 ∂μ₀ ≤ 1 / 3 →
      ∫ ω, g0 ω ^ 2 ∂μ₀ ≤ 1 / 4 →
      |(∫ ω, w ω * (f0 ω * g0 ω) ∂μ₀) - (∫ ω, w ω * f0 ω ∂μ₀) * (∫ ω, w ω * g0 ω ∂μ₀)| ≤
        1 / 4 + (epsR + epsR ^ 2) / (2 * Real.sqrt 3)) ∧
    (∀ (f r : Ω → ℝ) (r_bd : ℝ), 0 ≤ r_bd →
      let fm : Ω → ℝ := fun ω => f ω - ∫ x, w x * f x ∂μ₀
      let rm : Ω → ℝ := fun ω => r ω - ∫ x, w x * r x ∂μ₀
      Integrable (fun ω => w ω * (fm ω * rm ω)) μ₀ →
      Integrable (fun ω => w ω * fm ω ^ 2) μ₀ →
      Integrable (fun ω => w ω * rm ω ^ 2) μ₀ →
      ∫ ω, w ω * fm ω ^ 2 ∂μ₀ ≤ 1 / lamHS →
      ∫ ω, w ω * rm ω ^ 2 ∂μ₀ ≤ r_bd ^ 2 →
      |∫ ω, w ω * (fm ω * rm ω) ∂μ₀| ≤ r_bd / Real.sqrt lamHS) := by
  dsimp only
  set Z_R : ℝ := ∫ ω, Real.exp (R ω) ∂μ₀
  let w : Ω → ℝ := fun ω => Real.exp (R ω) / Z_R
  set epsR : ℝ := Real.exp oscR - 1
  set lamHS : ℝ := 3 * Real.exp (-oscR)
  have hexp_meas : Measurable (fun ω => Real.exp (R ω)) := Real.continuous_exp.measurable.comp hR_meas
  have hexp_bd : ∀ ω, Real.exp (-oscR) ≤ Real.exp (R ω) ∧ Real.exp (R ω) ≤ 1 := fun ω =>
    ⟨Real.exp_le_exp.mpr (hR_bounds ω).1, (Real.exp_le_exp.mpr (hR_bounds ω).2).trans (by simp)⟩
  have hexp_int : Integrable (fun ω => Real.exp (R ω)) μ₀ :=
    Integrable.of_bound hexp_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact (hexp_bd ω).2)
  have hZ_lo : Real.exp (-oscR) ≤ Z_R := by
    have h1 := integral_mono (integrable_const (Real.exp (-oscR))) hexp_int (fun ω => (hexp_bd ω).1)
    simpa [Z_R] using h1
  have hZ_hi : Z_R ≤ 1 := by
    have h1 := integral_mono hexp_int (integrable_const (1 : ℝ)) (fun ω => (hexp_bd ω).2)
    simpa [Z_R] using h1
  have hZ_pos : 0 < Z_R := lt_of_lt_of_le (Real.exp_pos _) hZ_lo
  have hw_pos : ∀ ω, 0 < w ω := fun ω => div_pos (Real.exp_pos _) hZ_pos
  have hw_lo : ∀ ω, Real.exp (-oscR) ≤ w ω := fun ω => by
    dsimp only [w]
    calc Real.exp (-oscR) = Real.exp (-oscR) / 1 := (div_one _).symm
      _ ≤ Real.exp (R ω) / Z_R := div_le_div₀ (Real.exp_pos _).le (hexp_bd ω).1 hZ_pos hZ_hi
  have hw_hi : ∀ ω, w ω ≤ Real.exp oscR := fun ω => by
    dsimp only [w]
    rw [div_le_iff₀ hZ_pos]
    calc Real.exp (R ω) ≤ 1 := (hexp_bd ω).2
      _ = Real.exp oscR * Real.exp (-oscR) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ Real.exp oscR * Z_R := mul_le_mul_of_nonneg_left hZ_lo (Real.exp_pos _).le
  have hw_abs : ∀ ω, |w ω - 1| ≤ epsR := fun ω => by
    have he1 : 1 ≤ Real.exp oscR := Real.one_le_exp hosc
    have hlow : 1 - Real.exp (-oscR) ≤ Real.exp oscR - 1 := by
      have hpos : 0 < Real.exp oscR := Real.exp_pos oscR
      have hinv : Real.exp (-oscR) = (Real.exp oscR)⁻¹ := Real.exp_neg oscR
      rw [hinv]
      have hsq : 0 ≤ (Real.exp oscR - 1) ^ 2 * (Real.exp oscR)⁻¹ :=
        mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hpos.le)
      have hid : (Real.exp oscR - 1) ^ 2 * (Real.exp oscR)⁻¹ =
          (Real.exp oscR - 1) - (1 - (Real.exp oscR)⁻¹) := by field_simp [hpos.ne']
      linarith
    exact abs_le.mpr ⟨by linarith [hw_lo ω], by linarith [hw_hi ω]⟩
  have hw_int : Integrable w μ₀ := hexp_int.div_const Z_R
  have hw_sum : ∫ ω, w ω ∂μ₀ = 1 := by
    change (∫ ω, Real.exp (R ω) / Z_R ∂μ₀) = 1
    rw [MeasureTheory.integral_div, div_self hZ_pos.ne']
  refine ⟨⟨hZ_lo, hZ_hi⟩, hw_abs, ?_, ?_, ?_⟩
  · -- Part 3: Holley–Stroock Poincaré
    intro f G hf0_int hwf_int hwf2_int hG_int hG_nn hpoinc
    set m0 : ℝ := ∫ x, f x ∂μ₀
    set m1 : ℝ := ∫ x, w x * f x ∂μ₀
    have hw_meas : Measurable w := hexp_meas.div_const Z_R
    have hshift : ∫ ω, w ω * (f ω - m1) ^ 2 ∂μ₀ ≤ ∫ ω, w ω * (f ω - m0) ^ 2 ∂μ₀ := by
      have h1 : Integrable (fun ω => w ω * (f ω - m1) ^ 2) μ₀ := by
        have heq : (fun ω => w ω * (f ω - m1) ^ 2) =
            fun ω => w ω * f ω ^ 2 - (2 * m1) * (w ω * f ω) + m1 ^ 2 * w ω := by
          funext ω; ring
        rw [heq]
        exact (hwf2_int.sub (hwf_int.const_mul _)).add (hw_int.const_mul _)
      have h2 : Integrable (fun ω => w ω * (f ω - m0) ^ 2) μ₀ := by
        have heq : (fun ω => w ω * (f ω - m0) ^ 2) =
            fun ω => w ω * f ω ^ 2 - (2 * m0) * (w ω * f ω) + m0 ^ 2 * w ω := by
          funext ω; ring
        rw [heq]
        exact (hwf2_int.sub (hwf_int.const_mul _)).add (hw_int.const_mul _)
      have hdiff : (∫ ω, w ω * (f ω - m0) ^ 2 ∂μ₀) - (∫ ω, w ω * (f ω - m1) ^ 2 ∂μ₀) =
          (m1 - m0) ^ 2 := by
        rw [← integral_sub h2 h1]
        have hcongr : (fun ω => w ω * (f ω - m0) ^ 2 - w ω * (f ω - m1) ^ 2) =
            fun ω => (2 * (m1 - m0)) * (w ω * f ω) + (m0 ^ 2 - m1 ^ 2) * w ω := by
          funext ω; ring
        rw [hcongr, integral_add (hwf_int.const_mul _) (hw_int.const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hw_sum]
        dsimp only [m1]; ring
      linarith [sq_nonneg (m1 - m0)]
    have hupper : ∫ ω, w ω * (f ω - m0) ^ 2 ∂μ₀ ≤ (1 / Z_R) * ∫ ω, (f ω - m0) ^ 2 ∂μ₀ := by
      rw [← MeasureTheory.integral_const_mul]
      have hint2 : Integrable (fun ω => w ω * (f ω - m0) ^ 2) μ₀ := by
        have heq : (fun ω => w ω * (f ω - m0) ^ 2) =
            fun ω => w ω * f ω ^ 2 - (2 * m0) * (w ω * f ω) + m0 ^ 2 * w ω := by
          funext ω; ring
        rw [heq]
        exact (hwf2_int.sub (hwf_int.const_mul _)).add (hw_int.const_mul _)
      refine integral_mono hint2 (hf0_int.const_mul (1 / Z_R)) fun ω => ?_
      have hw_le : w ω ≤ 1 / Z_R := div_le_div_of_nonneg_right (hexp_bd ω).2 hZ_pos.le
      exact mul_le_mul_of_nonneg_right hw_le (sq_nonneg _)
    have hwG_int : Integrable (fun ω => w ω * G ω) μ₀ := by
      refine Integrable.mono' (hG_int.const_mul (Real.exp oscR))
        (hw_meas.aestronglyMeasurable.mul hG_int.aestronglyMeasurable)
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_pos ω).le (hG_nn ω))]
      exact mul_le_mul_of_nonneg_right (hw_hi ω) (hG_nn ω)
    have hG_lower : (Real.exp (-oscR) / Z_R) * ∫ ω, G ω ∂μ₀ ≤ ∫ ω, w ω * G ω ∂μ₀ := by
      rw [← MeasureTheory.integral_const_mul]
      refine integral_mono (hG_int.const_mul _) hwG_int fun ω => ?_
      have hwl : Real.exp (-oscR) / Z_R ≤ w ω :=
        div_le_div_of_nonneg_right (hexp_bd ω).1 hZ_pos.le
      exact mul_le_mul_of_nonneg_right hwl (hG_nn ω)
    have h1 : ∫ ω, w ω * (f ω - m1) ^ 2 ∂μ₀ ≤ (1 / (3 * Z_R)) * ∫ ω, G ω ∂μ₀ := by
      calc ∫ ω, w ω * (f ω - m1) ^ 2 ∂μ₀
          ≤ (1 / Z_R) * ∫ ω, (f ω - m0) ^ 2 ∂μ₀ := hshift.trans hupper
        _ ≤ (1 / Z_R) * ((1 / 3) * ∫ ω, G ω ∂μ₀) :=
            mul_le_mul_of_nonneg_left hpoinc (by positivity)
        _ = (1 / (3 * Z_R)) * ∫ ω, G ω ∂μ₀ := by ring
    have h2 : (1 / (3 * Z_R)) * ∫ ω, G ω ∂μ₀ ≤ (1 / lamHS) * ∫ ω, w ω * G ω ∂μ₀ := by
      have hfac : 1 / (3 * Z_R) = (1 / lamHS) * (Real.exp (-oscR) / Z_R) := by
        dsimp only [lamHS]
        field_simp [hZ_pos.ne', (Real.exp_pos (-oscR)).ne']
      rw [hfac, mul_assoc]
      exact mul_le_mul_of_nonneg_left hG_lower (by positivity)
    exact h1.trans h2
  · -- Part 4: Perturbed Chordal W1 Covariance
    intro f g hf0 hg0 hf02 hg02 hfg hwf0g0 hwf0 hwg0 hcov0 hvf hvg
    let f0 : Ω → ℝ := fun ω => f ω - ∫ x, f x ∂μ₀
    let g0 : Ω → ℝ := fun ω => g ω - ∫ x, g x ∂μ₀
    change Integrable f0 μ₀ at hf0
    change Integrable g0 μ₀ at hg0
    change Integrable (fun ω => f0 ω ^ 2) μ₀ at hf02
    change Integrable (fun ω => g0 ω ^ 2) μ₀ at hg02
    change Integrable (fun ω => f0 ω * g0 ω) μ₀ at hfg
    change Integrable (fun ω => (w ω - 1) * (f0 ω * g0 ω)) μ₀ at hwf0g0
    change Integrable (fun ω => (w ω - 1) * f0 ω) μ₀ at hwf0
    change Integrable (fun ω => (w ω - 1) * g0 ω) μ₀ at hwg0
    change |∫ ω, f0 ω * g0 ω ∂μ₀| ≤ 1 / 4 at hcov0
    change ∫ ω, f0 ω ^ 2 ∂μ₀ ≤ 1 / 3 at hvf
    change ∫ ω, g0 ω ^ 2 ∂μ₀ ≤ 1 / 4 at hvg
    change |(∫ ω, w ω * (f0 ω * g0 ω) ∂μ₀) - (∫ ω, w ω * f0 ω ∂μ₀) * (∫ ω, w ω * g0 ω ∂μ₀)| ≤
      1 / 4 + (epsR + epsR ^ 2) / (2 * Real.sqrt 3)
    have hf0_mean : ∫ ω, f0 ω ∂μ₀ = 0 := by
      have hconst : Integrable (fun _ : Ω => ∫ x, f x ∂μ₀) μ₀ := integrable_const _
      have hf_int : Integrable f μ₀ := by
        have : f = fun ω => f0 ω + ∫ x, f x ∂μ₀ := by funext ω; dsimp only [f0]; ring
        rw [this]; exact hf0.add hconst
      dsimp only [f0]
      rw [integral_sub hf_int hconst]; simp
    have hg0_mean : ∫ ω, g0 ω ∂μ₀ = 0 := by
      have hconst : Integrable (fun _ : Ω => ∫ x, g x ∂μ₀) μ₀ := integrable_const _
      have hg_int : Integrable g μ₀ := by
        have : g = fun ω => g0 ω + ∫ x, g x ∂μ₀ := by funext ω; dsimp only [g0]; ring
        rw [this]; exact hg0.add hconst
      dsimp only [g0]
      rw [integral_sub hg_int hconst]; simp
    have hsplit_fg : ∫ ω, w ω * (f0 ω * g0 ω) ∂μ₀ =
        (∫ ω, f0 ω * g0 ω ∂μ₀) + ∫ ω, (w ω - 1) * (f0 ω * g0 ω) ∂μ₀ := by
      rw [← integral_add hfg hwf0g0]
      congr 1; funext ω; ring
    have hsplit_f : ∫ ω, w ω * f0 ω ∂μ₀ = ∫ ω, (w ω - 1) * f0 ω ∂μ₀ := by
      have hadd : ∫ ω, w ω * f0 ω ∂μ₀ = (∫ ω, f0 ω ∂μ₀) + ∫ ω, (w ω - 1) * f0 ω ∂μ₀ := by
        rw [← integral_add hf0 hwf0]; congr 1; funext ω; ring
      rw [hadd, hf0_mean, zero_add]
    have hsplit_g : ∫ ω, w ω * g0 ω ∂μ₀ = ∫ ω, (w ω - 1) * g0 ω ∂μ₀ := by
      have hadd : ∫ ω, w ω * g0 ω ∂μ₀ = (∫ ω, g0 ω ∂μ₀) + ∫ ω, (w ω - 1) * g0 ω ∂μ₀ := by
        rw [← integral_add hg0 hwg0]; congr 1; funext ω; ring
      rw [hadd, hg0_mean, zero_add]
    -- Cauchy-Schwarz helper: ∫ |u| |v| ≤ √(∫ u²) √(∫ v²) via AM-GM for all t > 0
    have hcs_abs : ∀ (u v : Ω → ℝ), Integrable (fun ω => |u ω| * |v ω|) μ₀ →
        Integrable (fun ω => u ω ^ 2) μ₀ → Integrable (fun ω => v ω ^ 2) μ₀ →
        (∫ ω, |u ω| * |v ω| ∂μ₀) ^ 2 ≤ (∫ ω, u ω ^ 2 ∂μ₀) * (∫ ω, v ω ^ 2 ∂μ₀) := by
      intro u v huv hu2 hv2
      set A : ℝ := ∫ ω, u ω ^ 2 ∂μ₀
      set B : ℝ := ∫ ω, v ω ^ 2 ∂μ₀
      set C : ℝ := ∫ ω, |u ω| * |v ω| ∂μ₀
      have hA_nn : 0 ≤ A := integral_nonneg fun ω => sq_nonneg _
      have hB_nn : 0 ≤ B := integral_nonneg fun ω => sq_nonneg _
      have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
        intro t
        have hint : Integrable (fun ω => (t * |u ω| - |v ω|) ^ 2) μ₀ := by
          have heq : (fun ω => (t * |u ω| - |v ω|) ^ 2) =
              fun ω => t ^ 2 * u ω ^ 2 - (2 * t) * (|u ω| * |v ω|) + v ω ^ 2 := by
            funext ω; rw [sub_sq, mul_pow, sq_abs, sq_abs]; ring
          rw [heq]
          exact ((hu2.const_mul _).sub (huv.const_mul _)).add hv2
        have hnn : 0 ≤ ∫ ω, (t * |u ω| - |v ω|) ^ 2 ∂μ₀ := integral_nonneg fun ω => sq_nonneg _
        have hexp : ∫ ω, (t * |u ω| - |v ω|) ^ 2 ∂μ₀ = t ^ 2 * A - 2 * t * C + B := by
          have heq : (fun ω => (t * |u ω| - |v ω|) ^ 2) =
              fun ω => t ^ 2 * u ω ^ 2 - (2 * t) * (|u ω| * |v ω|) + v ω ^ 2 := by
            funext ω; rw [sub_sq, mul_pow, sq_abs, sq_abs]; ring
          have hsub_int : Integrable (fun ω => t ^ 2 * u ω ^ 2 - (2 * t) * (|u ω| * |v ω|)) μ₀ :=
            (hu2.const_mul _).sub (huv.const_mul _)
          rw [heq, integral_add hsub_int hv2,
            integral_sub (hu2.const_mul _) (huv.const_mul _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
        linarith
      rcases eq_or_lt_of_le hA_nn with hA0 | hApos
      · have hC0 : C = 0 := by
          by_contra hne
          have hlt := hquad ((B + 1) / (2 * C))
          rw [← hA0, mul_zero, zero_sub] at hlt
          have : -(2 * ((B + 1) / (2 * C)) * C) + B = -1 := by field_simp [hne]; ring
          linarith
        rw [hC0, ← hA0]; norm_num
      · have hmin := hquad (C / A)
        have hid : (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A := by
          field_simp [hApos.ne']; ring
        rw [hid, div_nonneg_iff] at hmin
        rcases hmin with ⟨h, _⟩ | ⟨_, h⟩
        · linarith
        · linarith
    have habs_fg_int : Integrable (fun ω => |f0 ω| * |g0 ω|) μ₀ := by
      have heq : (fun ω => |f0 ω| * |g0 ω|) = fun ω => |f0 ω * g0 ω| := by
        funext ω; exact (abs_mul _ _).symm
      rw [heq]; exact hfg.abs
    have hprod_bound : ∫ ω, |f0 ω| * |g0 ω| ∂μ₀ ≤ 1 / (2 * Real.sqrt 3) := by
      have hcs := hcs_abs f0 g0 habs_fg_int hf02 hg02
      have hmul : (∫ ω, f0 ω ^ 2 ∂μ₀) * (∫ ω, g0 ω ^ 2 ∂μ₀) ≤ (1 / 3) * (1 / 4) :=
        mul_le_mul hvf hvg (integral_nonneg fun _ => sq_nonneg _) (by positivity)
      have hsq_le : (∫ ω, |f0 ω| * |g0 ω| ∂μ₀) ^ 2 ≤ (1 / (2 * Real.sqrt 3)) ^ 2 := by
        have h3 : (1 / (2 * Real.sqrt 3)) ^ 2 = (1 / 3) * (1 / 4) := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
        linarith
      exact le_of_sq_le_sq hsq_le (by positivity)
    have hf_l1 : ∫ ω, |f0 ω| ∂μ₀ ≤ 1 / Real.sqrt 3 := by
      have hcs := hcs_abs f0 (fun _ => 1)
        (by simpa [abs_one, mul_one] using hf0.abs) hf02
        (by simp)
      simp only [abs_one, mul_one, one_pow, MeasureTheory.integral_const, probReal_univ,
        smul_eq_mul] at hcs
      have hsq_le : (∫ ω, |f0 ω| ∂μ₀) ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; linarith
      exact le_of_sq_le_sq hsq_le (by positivity)
    have hg_l1 : ∫ ω, |g0 ω| ∂μ₀ ≤ 1 / 2 := by
      have hcs := hcs_abs g0 (fun _ => 1)
        (by simpa [abs_one, mul_one] using hg0.abs) hg02
        (by simp)
      simp only [abs_one, mul_one, one_pow, MeasureTheory.integral_const, probReal_univ,
        smul_eq_mul] at hcs
      have hsq_le : (∫ ω, |g0 ω| ∂μ₀) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith
      exact le_of_sq_le_sq hsq_le (by positivity)
    have heps_nn : 0 ≤ epsR := sub_nonneg.mpr (Real.one_le_exp hosc)
    have hb1 : |∫ ω, (w ω - 1) * (f0 ω * g0 ω) ∂μ₀| ≤ epsR / (2 * Real.sqrt 3) := by
      calc |∫ ω, (w ω - 1) * (f0 ω * g0 ω) ∂μ₀|
          ≤ ∫ ω, |(w ω - 1) * (f0 ω * g0 ω)| ∂μ₀ := abs_integral_le_integral_abs
        _ ≤ ∫ ω, epsR * (|f0 ω| * |g0 ω|) ∂μ₀ := by
            refine integral_mono hwf0g0.abs (habs_fg_int.const_mul epsR) fun ω => ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right (hw_abs ω) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = epsR * ∫ ω, |f0 ω| * |g0 ω| ∂μ₀ := MeasureTheory.integral_const_mul _ _
        _ ≤ epsR * (1 / (2 * Real.sqrt 3)) := mul_le_mul_of_nonneg_left hprod_bound heps_nn
        _ = epsR / (2 * Real.sqrt 3) := by ring
    have hb2 : |∫ ω, (w ω - 1) * f0 ω ∂μ₀| ≤ epsR / Real.sqrt 3 := by
      calc |∫ ω, (w ω - 1) * f0 ω ∂μ₀|
          ≤ ∫ ω, |(w ω - 1) * f0 ω| ∂μ₀ := abs_integral_le_integral_abs
        _ ≤ ∫ ω, epsR * |f0 ω| ∂μ₀ := by
            refine integral_mono hwf0.abs (hf0.abs.const_mul epsR) fun ω => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hw_abs ω) (abs_nonneg _)
        _ = epsR * ∫ ω, |f0 ω| ∂μ₀ := MeasureTheory.integral_const_mul _ _
        _ ≤ epsR * (1 / Real.sqrt 3) := mul_le_mul_of_nonneg_left hf_l1 heps_nn
        _ = epsR / Real.sqrt 3 := by ring
    have hb3 : |∫ ω, (w ω - 1) * g0 ω ∂μ₀| ≤ epsR / 2 := by
      calc |∫ ω, (w ω - 1) * g0 ω ∂μ₀|
          ≤ ∫ ω, |(w ω - 1) * g0 ω| ∂μ₀ := abs_integral_le_integral_abs
        _ ≤ ∫ ω, epsR * |g0 ω| ∂μ₀ := by
            refine integral_mono hwg0.abs (hg0.abs.const_mul epsR) fun ω => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hw_abs ω) (abs_nonneg _)
        _ = epsR * ∫ ω, |g0 ω| ∂μ₀ := MeasureTheory.integral_const_mul _ _
        _ ≤ epsR * (1 / 2) := mul_le_mul_of_nonneg_left hg_l1 heps_nn
        _ = epsR / 2 := by ring
    have hb23 : |(∫ ω, (w ω - 1) * f0 ω ∂μ₀) * (∫ ω, (w ω - 1) * g0 ω ∂μ₀)| ≤
        epsR ^ 2 / (2 * Real.sqrt 3) := by
      rw [abs_mul]
      calc |∫ ω, (w ω - 1) * f0 ω ∂μ₀| * |∫ ω, (w ω - 1) * g0 ω ∂μ₀|
          ≤ (epsR / Real.sqrt 3) * (epsR / 2) :=
            mul_le_mul hb2 hb3 (abs_nonneg _) (by positivity)
        _ = epsR ^ 2 / (2 * Real.sqrt 3) := by ring
    rw [hsplit_fg, hsplit_f, hsplit_g]
    have htri : |(∫ ω, f0 ω * g0 ω ∂μ₀) + (∫ ω, (w ω - 1) * (f0 ω * g0 ω) ∂μ₀) -
        (∫ ω, (w ω - 1) * f0 ω ∂μ₀) * (∫ ω, (w ω - 1) * g0 ω ∂μ₀)| ≤
        |∫ ω, f0 ω * g0 ω ∂μ₀| + |∫ ω, (w ω - 1) * (f0 ω * g0 ω) ∂μ₀| +
        |(∫ ω, (w ω - 1) * f0 ω ∂μ₀) * (∫ ω, (w ω - 1) * g0 ω ∂μ₀)| := by
      calc |(∫ ω, f0 ω * g0 ω ∂μ₀) + (∫ ω, (w ω - 1) * (f0 ω * g0 ω) ∂μ₀) -
              (∫ ω, (w ω - 1) * f0 ω ∂μ₀) * (∫ ω, (w ω - 1) * g0 ω ∂μ₀)|
          ≤ |(∫ ω, f0 ω * g0 ω ∂μ₀) + (∫ ω, (w ω - 1) * (f0 ω * g0 ω) ∂μ₀)| +
            |(∫ ω, (w ω - 1) * f0 ω ∂μ₀) * (∫ ω, (w ω - 1) * g0 ω ∂μ₀)| := abs_sub _ _
        _ ≤ |∫ ω, f0 ω * g0 ω ∂μ₀| + |∫ ω, (w ω - 1) * (f0 ω * g0 ω) ∂μ₀| +
            |(∫ ω, (w ω - 1) * f0 ω ∂μ₀) * (∫ ω, (w ω - 1) * g0 ω ∂μ₀)| := by
            linarith [abs_add_le (∫ ω, f0 ω * g0 ω ∂μ₀) (∫ ω, (w ω - 1) * (f0 ω * g0 ω) ∂μ₀)]
    calc |(∫ ω, f0 ω * g0 ω ∂μ₀) + (∫ ω, (w ω - 1) * (f0 ω * g0 ω) ∂μ₀) -
            (∫ ω, (w ω - 1) * f0 ω ∂μ₀) * (∫ ω, (w ω - 1) * g0 ω ∂μ₀)|
        ≤ 1 / 4 + epsR / (2 * Real.sqrt 3) + epsR ^ 2 / (2 * Real.sqrt 3) := by linarith
      _ = 1 / 4 + (epsR + epsR ^ 2) / (2 * Real.sqrt 3) := by ring
  · -- Part 5: Remainder Covariance
    intro f r r_bd hrbd hfr hf2 hr2 hvf hvr
    let fm : Ω → ℝ := fun ω => f ω - ∫ x, w x * f x ∂μ₀
    let rm : Ω → ℝ := fun ω => r ω - ∫ x, w x * r x ∂μ₀
    change Integrable (fun ω => w ω * (fm ω * rm ω)) μ₀ at hfr
    change Integrable (fun ω => w ω * fm ω ^ 2) μ₀ at hf2
    change Integrable (fun ω => w ω * rm ω ^ 2) μ₀ at hr2
    change ∫ ω, w ω * fm ω ^ 2 ∂μ₀ ≤ 1 / lamHS at hvf
    change ∫ ω, w ω * rm ω ^ 2 ∂μ₀ ≤ r_bd ^ 2 at hvr
    change |∫ ω, w ω * (fm ω * rm ω) ∂μ₀| ≤ r_bd / Real.sqrt lamHS
    set A : ℝ := ∫ ω, w ω * fm ω ^ 2 ∂μ₀
    set B : ℝ := ∫ ω, w ω * rm ω ^ 2 ∂μ₀
    set C : ℝ := ∫ ω, w ω * (fm ω * rm ω) ∂μ₀
    have hA_nn : 0 ≤ A := integral_nonneg fun ω => mul_nonneg (hw_pos ω).le (sq_nonneg _)
    have hB_nn : 0 ≤ B := integral_nonneg fun ω => mul_nonneg (hw_pos ω).le (sq_nonneg _)
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
      intro t
      have hint : Integrable (fun ω => w ω * (t * fm ω - rm ω) ^ 2) μ₀ := by
        have heq : (fun ω => w ω * (t * fm ω - rm ω) ^ 2) =
            fun ω => t ^ 2 * (w ω * fm ω ^ 2) - (2 * t) * (w ω * (fm ω * rm ω)) +
              w ω * rm ω ^ 2 := by funext ω; ring
        rw [heq]; exact ((hf2.const_mul _).sub (hfr.const_mul _)).add hr2
      have hnn : 0 ≤ ∫ ω, w ω * (t * fm ω - rm ω) ^ 2 ∂μ₀ :=
        integral_nonneg fun ω => mul_nonneg (hw_pos ω).le (sq_nonneg _)
      have hexp : ∫ ω, w ω * (t * fm ω - rm ω) ^ 2 ∂μ₀ = t ^ 2 * A - 2 * t * C + B := by
        have heq : (fun ω => w ω * (t * fm ω - rm ω) ^ 2) =
            fun ω => t ^ 2 * (w ω * fm ω ^ 2) - (2 * t) * (w ω * (fm ω * rm ω)) +
              w ω * rm ω ^ 2 := by funext ω; ring
        have hsub_int : Integrable (fun ω =>
            t ^ 2 * (w ω * fm ω ^ 2) - (2 * t) * (w ω * (fm ω * rm ω))) μ₀ :=
          (hf2.const_mul _).sub (hfr.const_mul _)
        rw [heq, integral_add hsub_int hr2,
          integral_sub (hf2.const_mul _) (hfr.const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      linarith
    have hcs : C ^ 2 ≤ A * B := by
      rcases eq_or_lt_of_le hA_nn with hA0 | hApos
      · have hC0 : C = 0 := by
          by_contra hne
          have hlt := hquad ((B + 1) / (2 * C))
          rw [← hA0, mul_zero, zero_sub] at hlt
          have : -(2 * ((B + 1) / (2 * C)) * C) + B = -1 := by field_simp [hne]; ring
          linarith
        rw [hC0, ← hA0]; norm_num
      · have hmin := hquad (C / A)
        have hid : (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A := by
          field_simp [hApos.ne']; ring
        rw [hid, div_nonneg_iff] at hmin
        rcases hmin with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
    have hlam_pos : 0 < lamHS := by dsimp only [lamHS]; positivity
    have hprod : A * B ≤ (1 / lamHS) * r_bd ^ 2 :=
      mul_le_mul hvf hvr hB_nn (by positivity)
    have hsq : |C| ^ 2 ≤ (r_bd / Real.sqrt lamHS) ^ 2 := by
      rw [sq_abs, div_pow, Real.sq_sqrt hlam_pos.le]
      have : (1 / lamHS) * r_bd ^ 2 = r_bd ^ 2 / lamHS := by ring
      linarith
    exact le_of_sq_le_sq hsq (div_nonneg hrbd (Real.sqrt_nonneg _))

end CancellationAndPerturbedW1

/-! ## 4. Exact 5-Link & 7-Link Contraction Thresholds (`β ≤ 73/200`, `β ≤ 31/100`) -/

section BlockContractionThresholds

/-- Exact 5-link temporal-gauge spatial cross block Dobrushin–Shlosman contraction factor
(`(2, 44, 8)` boundary incidences, `4` spatial parallel satellites, `|Δt| ≤ 1`). -/
def su2Block5Contraction (β : ℝ) : ℝ :=
  (2 * β + 44 * (β ^ 2 / 4) + 8 * (β * (5 * β / (1 + Real.sqrt (9 + 25 * β ^ 2))))) *
    su2PerturbedCW1 4 β +
  (44 * su2ChordRem1 β + 8 * su2ChordRem2 β) / Real.sqrt (su2LamHS 4 β)

/-- Exact 7-link isotropic 4D parallel-neighbor block Dobrushin–Shlosman contraction factor
(`(0, 90, 12)` boundary incidences, `6` parallel satellites, `|Δt| ≤ 2`, ZERO gauge fixing!). -/
def su2Block7Contraction (β : ℝ) : ℝ :=
  (90 * (β ^ 2 / 4) + 12 * (β * (5 * β / (1 + Real.sqrt (9 + 25 * β ^ 2))))) *
    su2PerturbedCW1 6 β +
  (90 * su2ChordRem1 β + 12 * su2ChordRem2 β) / Real.sqrt (su2LamHS 6 β)

lemma su2Block5Contraction_pos {β : ℝ} (hβ : 0 < β) : 0 < su2Block5Contraction β := by
  unfold su2Block5Contraction su2PerturbedCW1 su2EpsR su2LamHS su2ChordRem1 su2ChordRem2
  unfold su2OscR
  have heps : 0 ≤ Real.exp (4 * (25 / 96) * β ^ 4) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hc : 0 < 1 / 4 + ((Real.exp (4 * (25 / 96) * β ^ 4) - 1) +
      (Real.exp (4 * (25 / 96) * β ^ 4) - 1) ^ 2) / (2 * Real.sqrt 3) := by positivity
  have h1 : 0 < 2 * β + 44 * (β ^ 2 / 4) +
      8 * (β * (5 * β / (1 + Real.sqrt (9 + 25 * β ^ 2)))) := by positivity
  have h2 : 0 ≤ (44 * ((5 / 48) * β ^ 4 + (125 / 288) * β ^ 6) + 8 * ((5 / 8) * β ^ 4)) /
      Real.sqrt (3 * Real.exp (-(4 * (25 / 96) * β ^ 4))) := by positivity
  nlinarith

lemma su2Block7Contraction_pos {β : ℝ} (hβ : 0 < β) : 0 < su2Block7Contraction β := by
  unfold su2Block7Contraction su2PerturbedCW1 su2EpsR su2LamHS su2ChordRem1 su2ChordRem2
  unfold su2OscR
  have heps : 0 ≤ Real.exp (6 * (25 / 96) * β ^ 4) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hc : 0 < 1 / 4 + ((Real.exp (6 * (25 / 96) * β ^ 4) - 1) +
      (Real.exp (6 * (25 / 96) * β ^ 4) - 1) ^ 2) / (2 * Real.sqrt 3) := by positivity
  have h1 : 0 < 90 * (β ^ 2 / 4) +
      12 * (β * (5 * β / (1 + Real.sqrt (9 + 25 * β ^ 2)))) := by positivity
  have h2 : 0 ≤ (90 * ((5 / 48) * β ^ 4 + (125 / 288) * β ^ 6) + 12 * ((5 / 8) * β ^ 4)) /
      Real.sqrt (3 * Real.exp (-(6 * (25 / 96) * β ^ 4))) := by positivity
  nlinarith

/-- Helper: `5 β / (1 + √(9 + 25 β²))` is monotone increasing on `(0, ∞)`. -/
private lemma five_beta_div_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    5 * a / (1 + Real.sqrt (9 + 25 * a ^ 2)) ≤ 5 * b / (1 + Real.sqrt (9 + 25 * b ^ 2)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hd1 : 0 < 1 + Real.sqrt (9 + 25 * a ^ 2) := by positivity
  have hd2 : 0 < 1 + Real.sqrt (9 + 25 * b ^ 2) := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hsq : (a * Real.sqrt (9 + 25 * b ^ 2)) ^ 2 ≤ (b * Real.sqrt (9 + 25 * a ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg a, sq_nonneg b]
  have hroot : a * Real.sqrt (9 + 25 * b ^ 2) ≤ b * Real.sqrt (9 + 25 * a ^ 2) :=
    le_of_sq_le_sq hsq (by positivity)
  nlinarith

/-- Monotonicity of `su2PerturbedCW1 n β` and `1 / √(su2LamHS n β)` in `β ≥ 0`. -/
private lemma su2PerturbedCW1_mono {n a b : ℝ} (hn : 0 ≤ n) (ha : 0 ≤ a) (hab : a ≤ b) :
    su2PerturbedCW1 n a ≤ su2PerturbedCW1 n b := by
  unfold su2PerturbedCW1 su2EpsR su2OscR
  have hpow : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ ha hab 4
  have hosc : n * (25 / 96) * a ^ 4 ≤ n * (25 / 96) * b ^ 4 := by nlinarith
  have he : Real.exp (n * (25 / 96) * a ^ 4) ≤ Real.exp (n * (25 / 96) * b ^ 4) :=
    Real.exp_le_exp.mpr hosc
  have he1 : 0 ≤ Real.exp (n * (25 / 96) * a ^ 4) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hdiff : Real.exp (n * (25 / 96) * a ^ 4) - 1 ≤ Real.exp (n * (25 / 96) * b ^ 4) - 1 := by
    linarith
  have hsq : (Real.exp (n * (25 / 96) * a ^ 4) - 1) ^ 2 ≤
      (Real.exp (n * (25 / 96) * b ^ 4) - 1) ^ 2 :=
    pow_le_pow_left₀ he1 hdiff 2
  have hden : 0 < 2 * Real.sqrt 3 := by positivity
  linarith [div_le_div_of_nonneg_right (add_le_add hdiff hsq) hden.le]

private lemma su2LamHS_antitone {n a b : ℝ} (hn : 0 ≤ n) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.sqrt (su2LamHS n b) ≤ Real.sqrt (su2LamHS n a) := by
  apply Real.sqrt_le_sqrt
  unfold su2LamHS su2OscR
  have hpow : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ ha hab 4
  have hosc : -(n * (25 / 96) * b ^ 4) ≤ -(n * (25 / 96) * a ^ 4) := by nlinarith
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hosc) (by norm_num)

lemma su2Block5Contraction_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    su2Block5Contraction a ≤ su2Block5Contraction b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  unfold su2Block5Contraction
  have hlin : 2 * a + 44 * (a ^ 2 / 4) + 8 * (a * (5 * a / (1 + Real.sqrt (9 + 25 * a ^ 2)))) ≤
      2 * b + 44 * (b ^ 2 / 4) + 8 * (b * (5 * b / (1 + Real.sqrt (9 + 25 * b ^ 2)))) := by
    have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.le hab 2
    have hm := five_beta_div_mono ha hab
    have hprod : a * (5 * a / (1 + Real.sqrt (9 + 25 * a ^ 2))) ≤
        b * (5 * b / (1 + Real.sqrt (9 + 25 * b ^ 2))) :=
      mul_le_mul hab hm (by positivity) hb.le
    linarith
  have hcw := su2PerturbedCW1_mono (n := 4) (by norm_num) ha.le hab
  have hcw_nn : 0 ≤ su2PerturbedCW1 4 a := by
    unfold su2PerturbedCW1 su2EpsR su2OscR
    have : 0 ≤ Real.exp (4 * (25 / 96) * a ^ 4) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (by positivity))
    positivity
  have ht1 := mul_le_mul hlin hcw hcw_nn (by positivity)
  have hrem : 44 * su2ChordRem1 a + 8 * su2ChordRem2 a ≤
      44 * su2ChordRem1 b + 8 * su2ChordRem2 b := by
    unfold su2ChordRem1 su2ChordRem2
    have h4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ ha.le hab 4
    have h6 : a ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ ha.le hab 6
    linarith
  have hlam := su2LamHS_antitone (n := 4) (by norm_num) ha.le hab
  have hlam_pos : 0 < Real.sqrt (su2LamHS 4 b) := Real.sqrt_pos.mpr (by unfold su2LamHS; positivity)
  have ht2 := div_le_div₀ (by unfold su2ChordRem1 su2ChordRem2; positivity) hrem hlam_pos hlam
  linarith

lemma su2Block7Contraction_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    su2Block7Contraction a ≤ su2Block7Contraction b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  unfold su2Block7Contraction
  have hlin : 90 * (a ^ 2 / 4) + 12 * (a * (5 * a / (1 + Real.sqrt (9 + 25 * a ^ 2)))) ≤
      90 * (b ^ 2 / 4) + 12 * (b * (5 * b / (1 + Real.sqrt (9 + 25 * b ^ 2)))) := by
    have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.le hab 2
    have hm := five_beta_div_mono ha hab
    have hprod : a * (5 * a / (1 + Real.sqrt (9 + 25 * a ^ 2))) ≤
        b * (5 * b / (1 + Real.sqrt (9 + 25 * b ^ 2))) :=
      mul_le_mul hab hm (by positivity) hb.le
    linarith
  have hcw := su2PerturbedCW1_mono (n := 6) (by norm_num) ha.le hab
  have hcw_nn : 0 ≤ su2PerturbedCW1 6 a := by
    unfold su2PerturbedCW1 su2EpsR su2OscR
    have : 0 ≤ Real.exp (6 * (25 / 96) * a ^ 4) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (by positivity))
    positivity
  have ht1 := mul_le_mul hlin hcw hcw_nn (by positivity)
  have hrem : 90 * su2ChordRem1 a + 12 * su2ChordRem2 a ≤
      90 * su2ChordRem1 b + 12 * su2ChordRem2 b := by
    unfold su2ChordRem1 su2ChordRem2
    have h4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ ha.le hab 4
    have h6 : a ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ ha.le hab 6
    linarith
  have hlam := su2LamHS_antitone (n := 6) (by norm_num) ha.le hab
  have hlam_pos : 0 < Real.sqrt (su2LamHS 6 b) := Real.sqrt_pos.mpr (by unfold su2LamHS; positivity)
  have ht2 := div_le_div₀ (by unfold su2ChordRem1 su2ChordRem2; positivity) hrem hlam_pos hlam
  linarith

/-- Elementary one-line upper bound `exp x ≤ 1 / (1 - x)` for `x < 1` via `1 - x ≤ exp (-x)`. -/
private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) :
    Real.exp x ≤ 1 / (1 - x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)
  have hpos : 0 < 1 - x := sub_pos.mpr hx
  rw [le_div_iff₀ hpos]
  have hmul : Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
    mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul

/-- Elementary lower bound `1732 / 1000 ≤ √3`. -/
private lemma sqrt_three_ge_1732 : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

/-- **EXACT RIGOROUS TEMPORAL-GAUGE 5-LINK CONTRACTION THRESHOLD (`β ≤ 73/200 = 0.365`)**:
Proves `su2Block5Contraction β < 1` for EVERY `0 < β ≤ 73 / 200` (`TOTAL ≈ 0.9881 < 1`). -/
theorem su2Block5Contraction_lt_one_at_73_200 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 73 / 200) :
    su2Block5Contraction β < 1 := by
  refine lt_of_le_of_lt (su2Block5Contraction_mono hβ0 hβ1) ?_
  unfold su2Block5Contraction su2PerturbedCW1 su2EpsR su2LamHS su2OscR su2ChordRem1 su2ChordRem2
  set b : ℝ := 73 / 200
  set osc : ℝ := 4 * (25 / 96) * b ^ 4
  have hosc_lt : osc < 1 := by dsimp only [osc, b]; norm_num
  have hosc_nn : 0 ≤ osc := by dsimp only [osc, b]; norm_num
  have h1mo : 0 < 1 - osc := sub_pos.mpr hosc_lt
  have hexp_ub : Real.exp osc ≤ 1 / (1 - osc) := exp_le_inv_one_sub hosc_lt
  have heps_nn : 0 ≤ Real.exp osc - 1 := sub_nonneg.mpr (Real.one_le_exp hosc_nn)
  have heps_ub : Real.exp osc - 1 ≤ osc / (1 - osc) := by
    have : 1 / (1 - osc) - 1 = osc / (1 - osc) := by field_simp [h1mo.ne']; ring
    linarith
  have heps_sq : (Real.exp osc - 1) ^ 2 ≤ (osc / (1 - osc)) ^ 2 :=
    pow_le_pow_left₀ heps_nn heps_ub 2
  have hs3 : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := sqrt_three_ge_1732
  have hcw_ub : 1 / 4 + ((Real.exp osc - 1) + (Real.exp osc - 1) ^ 2) / (2 * Real.sqrt 3) ≤
      1 / 4 + (osc / (1 - osc) + (osc / (1 - osc)) ^ 2) / (2 * (1732 / 1000)) := by
    have hdiv := div_le_div₀ (by positivity) (add_le_add heps_ub heps_sq)
      (by norm_num : (0 : ℝ) < 2 * (1732 / 1000)) (show 2 * (1732 / 1000 : ℝ) ≤ 2 * Real.sqrt 3 by linarith)
    linarith
  have hs9 : (3511 / 1000 : ℝ) ≤ Real.sqrt (9 + 25 * b ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by dsimp only [b]; norm_num)]
    dsimp only [b]; norm_num
  have hlin_ub : 2 * b + 44 * (b ^ 2 / 4) + 8 * (b * (5 * b / (1 + Real.sqrt (9 + 25 * b ^ 2)))) ≤
      2 * b + 44 * (b ^ 2 / 4) + 8 * (b * (5 * b / (1 + 3511 / 1000))) := by
    have hdiv := div_le_div_of_nonneg_left (by dsimp only [b]; norm_num : (0 : ℝ) ≤ 5 * b)
      (by norm_num : (0 : ℝ) < 1 + 3511 / 1000)
      (show 1 + (3511 / 1000 : ℝ) ≤ 1 + Real.sqrt (9 + 25 * b ^ 2) by linarith)
    have hmul : b * (5 * b / (1 + Real.sqrt (9 + 25 * b ^ 2))) ≤ b * (5 * b / (1 + 3511 / 1000)) :=
      mul_le_mul_of_nonneg_left hdiv (by dsimp only [b]; norm_num)
    linarith
  have hlam_lb : (1732 / 1000 : ℝ) * (1 - osc / 2) ≤ Real.sqrt (3 * Real.exp (-osc)) := by
    have hexp_half : 1 - osc / 2 ≤ Real.exp (-(osc / 2)) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(osc / 2))
    have hsqrt_exp : Real.sqrt (Real.exp (-osc)) = Real.exp (-(osc / 2)) := by
      rw [show -osc = -(osc / 2) + -(osc / 2) by ring, Real.exp_add, ← sq,
        Real.sqrt_sq (Real.exp_pos _).le]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), hsqrt_exp]
    exact mul_le_mul hs3 hexp_half (by dsimp only [osc, b]; norm_num) (by positivity)
  have ht1 : (2 * b + 44 * (b ^ 2 / 4) + 8 * (b * (5 * b / (1 + Real.sqrt (9 + 25 * b ^ 2))))) *
      (1 / 4 + ((Real.exp osc - 1) + (Real.exp osc - 1) ^ 2) / (2 * Real.sqrt 3)) ≤
      (2 * b + 44 * (b ^ 2 / 4) + 8 * (b * (5 * b / (1 + 3511 / 1000)))) *
      (1 / 4 + (osc / (1 - osc) + (osc / (1 - osc)) ^ 2) / (2 * (1732 / 1000))) :=
    mul_le_mul hlin_ub hcw_ub (by positivity) (by dsimp only [b]; norm_num)
  have ht2 : (44 * ((5 / 48) * b ^ 4 + (125 / 288) * b ^ 6) + 8 * ((5 / 8) * b ^ 4)) /
      Real.sqrt (3 * Real.exp (-osc)) ≤
      (44 * ((5 / 48) * b ^ 4 + (125 / 288) * b ^ 6) + 8 * ((5 / 8) * b ^ 4)) /
      ((1732 / 1000) * (1 - osc / 2)) :=
    div_le_div_of_nonneg_left (by dsimp only [b]; norm_num)
      (by dsimp only [osc, b]; norm_num) hlam_lb
  have hnum : (2 * b + 44 * (b ^ 2 / 4) + 8 * (b * (5 * b / (1 + 3511 / 1000)))) *
      (1 / 4 + (osc / (1 - osc) + (osc / (1 - osc)) ^ 2) / (2 * (1732 / 1000))) +
      (44 * ((5 / 48) * b ^ 4 + (125 / 288) * b ^ 6) + 8 * ((5 / 8) * b ^ 4)) /
      ((1732 / 1000) * (1 - osc / 2)) < 1 := by
    dsimp only [osc, b]; norm_num
  linarith

/-- **EXACT RIGOROUS ISOTROPIC 4D 7-LINK CONTRACTION THRESHOLD (`β ≤ 31/100 = 0.310`, ZERO GAUGE FIXING!)**:
Proves `su2Block7Contraction β < 1` for EVERY `0 < β ≤ 31 / 100` (`TOTAL ≈ 0.9955 < 1`). -/
theorem su2Block7Contraction_lt_one_at_31_100 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 31 / 100) :
    su2Block7Contraction β < 1 := by
  refine lt_of_le_of_lt (su2Block7Contraction_mono hβ0 hβ1) ?_
  unfold su2Block7Contraction su2PerturbedCW1 su2EpsR su2LamHS su2OscR su2ChordRem1 su2ChordRem2
  set b : ℝ := 31 / 100
  set osc : ℝ := 6 * (25 / 96) * b ^ 4
  have hosc_lt : osc < 1 := by dsimp only [osc, b]; norm_num
  have hosc_nn : 0 ≤ osc := by dsimp only [osc, b]; norm_num
  have h1mo : 0 < 1 - osc := sub_pos.mpr hosc_lt
  have hexp_ub : Real.exp osc ≤ 1 / (1 - osc) := exp_le_inv_one_sub hosc_lt
  have heps_nn : 0 ≤ Real.exp osc - 1 := sub_nonneg.mpr (Real.one_le_exp hosc_nn)
  have heps_ub : Real.exp osc - 1 ≤ osc / (1 - osc) := by
    have : 1 / (1 - osc) - 1 = osc / (1 - osc) := by field_simp [h1mo.ne']; ring
    linarith
  have heps_sq : (Real.exp osc - 1) ^ 2 ≤ (osc / (1 - osc)) ^ 2 :=
    pow_le_pow_left₀ heps_nn heps_ub 2
  have hs3 : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := sqrt_three_ge_1732
  have hcw_ub : 1 / 4 + ((Real.exp osc - 1) + (Real.exp osc - 1) ^ 2) / (2 * Real.sqrt 3) ≤
      1 / 4 + (osc / (1 - osc) + (osc / (1 - osc)) ^ 2) / (2 * (1732 / 1000)) := by
    have hdiv := div_le_div₀ (by positivity) (add_le_add heps_ub heps_sq)
      (by norm_num : (0 : ℝ) < 2 * (1732 / 1000)) (show 2 * (1732 / 1000 : ℝ) ≤ 2 * Real.sqrt 3 by linarith)
    linarith
  have hs9 : (3376 / 1000 : ℝ) ≤ Real.sqrt (9 + 25 * b ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by dsimp only [b]; norm_num)]
    dsimp only [b]; norm_num
  have hlin_ub : 90 * (b ^ 2 / 4) + 12 * (b * (5 * b / (1 + Real.sqrt (9 + 25 * b ^ 2)))) ≤
      90 * (b ^ 2 / 4) + 12 * (b * (5 * b / (1 + 3376 / 1000))) := by
    have hdiv := div_le_div_of_nonneg_left (by dsimp only [b]; norm_num : (0 : ℝ) ≤ 5 * b)
      (by norm_num : (0 : ℝ) < 1 + 3376 / 1000)
      (show 1 + (3376 / 1000 : ℝ) ≤ 1 + Real.sqrt (9 + 25 * b ^ 2) by linarith)
    have hmul : b * (5 * b / (1 + Real.sqrt (9 + 25 * b ^ 2))) ≤ b * (5 * b / (1 + 3376 / 1000)) :=
      mul_le_mul_of_nonneg_left hdiv (by dsimp only [b]; norm_num)
    linarith
  have hlam_lb : (1732 / 1000 : ℝ) * (1 - osc / 2) ≤ Real.sqrt (3 * Real.exp (-osc)) := by
    have hexp_half : 1 - osc / 2 ≤ Real.exp (-(osc / 2)) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(osc / 2))
    have hsqrt_exp : Real.sqrt (Real.exp (-osc)) = Real.exp (-(osc / 2)) := by
      rw [show -osc = -(osc / 2) + -(osc / 2) by ring, Real.exp_add, ← sq,
        Real.sqrt_sq (Real.exp_pos _).le]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), hsqrt_exp]
    exact mul_le_mul hs3 hexp_half (by dsimp only [osc, b]; norm_num) (by positivity)
  have ht1 : (90 * (b ^ 2 / 4) + 12 * (b * (5 * b / (1 + Real.sqrt (9 + 25 * b ^ 2))))) *
      (1 / 4 + ((Real.exp osc - 1) + (Real.exp osc - 1) ^ 2) / (2 * Real.sqrt 3)) ≤
      (90 * (b ^ 2 / 4) + 12 * (b * (5 * b / (1 + 3376 / 1000)))) *
      (1 / 4 + (osc / (1 - osc) + (osc / (1 - osc)) ^ 2) / (2 * (1732 / 1000))) :=
    mul_le_mul hlin_ub hcw_ub (by positivity) (by dsimp only [b]; norm_num)
  have ht2 : (90 * ((5 / 48) * b ^ 4 + (125 / 288) * b ^ 6) + 12 * ((5 / 8) * b ^ 4)) /
      Real.sqrt (3 * Real.exp (-osc)) ≤
      (90 * ((5 / 48) * b ^ 4 + (125 / 288) * b ^ 6) + 12 * ((5 / 8) * b ^ 4)) /
      ((1732 / 1000) * (1 - osc / 2)) :=
    div_le_div_of_nonneg_left (by dsimp only [b]; norm_num)
      (by dsimp only [osc, b]; norm_num) hlam_lb
  have hnum : (90 * (b ^ 2 / 4) + 12 * (b * (5 * b / (1 + 3376 / 1000)))) *
      (1 / 4 + (osc / (1 - osc) + (osc / (1 - osc)) ^ 2) / (2 * (1732 / 1000))) +
      (90 * ((5 / 48) * b ^ 4 + (125 / 288) * b ^ 6) + 12 * ((5 / 8) * b ^ 4)) /
      ((1732 / 1000) * (1 - osc / 2)) < 1 := by
    dsimp only [osc, b]; norm_num
  linarith

/-- **Complete 4D `SU(2)` Unconditional Threshold Hierarchy**:
Isotropic zero-gauge `31/100` strictly beats single-link temporal-gauge `2/7`, and temporal-gauge
`73/200` pushes `+27.8%` past `2/7`, `26.28×` past `1/72`, `6.57×` past `1/18`, `4.38×` past `1/12`. -/
theorem su2_parallel_block_threshold_hierarchy :
    (1 / 72 : ℝ) < 1 / 18 ∧
    (1 / 18 : ℝ) < 1 / 12 ∧
    (1 / 12 : ℝ) < Real.sqrt 3 / 9 ∧
    Real.sqrt 3 / 9 < 2 / 9 ∧
    (2 / 9 : ℝ) < Real.sqrt 3 / 7 ∧
    Real.sqrt 3 / 7 < 2 / 7 ∧
    (2 / 7 : ℝ) < 31 / 100 ∧
    (31 / 100 : ℝ) < 73 / 200 ∧
    (31 / 100 : ℝ) / (2 / 9) = 279 / 200 ∧
    (73 / 200 : ℝ) / (2 / 7) = 511 / 400 ∧
    (73 / 200 : ℝ) / (1 / 72) = 657 / 25 ∧
    (73 / 200 : ℝ) / (1 / 18) = 657 / 100 ∧
    (73 / 200 : ℝ) / (1 / 12) = 219 / 50 := by
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨by norm_num, by norm_num, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end BlockContractionThresholds

/-! ## 5. Exact 4D Lattice Combinatorics on `Link4 L T` (`4 ≤ L`, `4 ≤ T`) -/

section Lattice4DBlockCombinatorics

/-- Elementary modular arithmetic lemmas on `Fin n` for `4 ≤ n`. -/
private lemma finSuccMod_val_lt {n : ℕ} [NeZero n] (a : Fin n) :
    (finSuccMod a).val = if a.val + 1 < n then a.val + 1 else 0 := by
  change (a.val + 1) % n = _
  have ha := a.isLt
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show a.val + 1 = n by omega, Nat.mod_self]

private lemma finPredMod_val_lt {n : ℕ} [NeZero n] (a : Fin n) :
    (finPredMod a).val = if a.val = 0 then n - 1 else a.val - 1 := by
  change (a.val + n - 1) % n = _
  have ha := a.isLt
  split_ifs with h
  · rw [show a.val + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_sub_mod (by omega), show a.val + n - 1 - n = a.val - 1 by omega,
      Nat.mod_eq_of_lt (by omega)]

private lemma finSuccMod_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) :
    finSuccMod a ≠ a := by
  intro h
  have hv := congrArg Fin.val h
  rw [finSuccMod_val_lt] at hv
  have ha := a.isLt
  split_ifs at hv <;> omega

private lemma finPredMod_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) :
    finPredMod a ≠ a := by
  intro h
  have hv := congrArg Fin.val h
  rw [finPredMod_val_lt] at hv
  have ha := a.isLt
  split_ifs at hv <;> omega

private lemma finSuccMod_ne_finPredMod {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Fin n) :
    finSuccMod a ≠ finPredMod a := by
  intro h
  have hv := congrArg Fin.val h
  rw [finSuccMod_val_lt, finPredMod_val_lt] at hv
  have ha := a.isLt
  split_ifs at hv <;> omega

private lemma finSuccMod_finSuccMod_ne_finPredMod {n : ℕ} [NeZero n] (hn : 4 ≤ n) (a : Fin n) :
    finSuccMod (finSuccMod a) ≠ finPredMod a := by
  intro h
  have hv := congrArg Fin.val h
  rw [finSuccMod_val_lt, finSuccMod_val_lt, finPredMod_val_lt] at hv
  have ha := a.isLt
  split_ifs at hv <;> omega

private lemma finPredMod_finPredMod_ne_finSuccMod {n : ℕ} [NeZero n] (hn : 4 ≤ n) (a : Fin n) :
    finPredMod (finPredMod a) ≠ finSuccMod a := by
  intro h
  have h1 := congrArg finSuccMod h
  rw [finSuccMod_finPredMod] at h1
  exact finSuccMod_finSuccMod_ne_finPredMod hn a h1.symm

private lemma torusDist_finSuccMod_finPredMod {n : ℕ} [NeZero n] (hn : 4 ≤ n) (a : Fin n) :
    torusDist (finSuccMod a) (finPredMod a) = 2 := by
  unfold torusDist
  rw [finSuccMod_val_lt, finPredMod_val_lt]
  have ha := a.isLt
  split_ifs <;> omega

private lemma torusDist_finSuccMod_eq_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) :
    torusDist a (finSuccMod a) = 1 := by
  unfold torusDist
  rw [finSuccMod_val_lt]
  have ha := a.isLt
  split_ifs <;> omega

private lemma torusDist_finPredMod_eq_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) :
    torusDist a (finPredMod a) = 1 := by
  have h : torusDist a (finPredMod a) = torusDist (finPredMod a) (finSuccMod (finPredMod a)) := by
    rw [torusDist_comm, finSuccMod_finPredMod]
  rw [h]
  exact torusDist_finSuccMod_eq_one hn (finPredMod a)

/-- Coordinate extractor for `Site4 L T`. -/
private lemma stepSite4_ne_self {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 4 ≤ L) (hT : 4 ≤ T) (x : Site4 L T) (μ : Fin 4) :
    stepSite4 x μ ≠ x := by
  rcases x with ⟨x0, x1, x2, x3⟩
  intro h
  fin_cases μ <;> simp only [stepSite4, Prod.mk.injEq] at h
  · exact finSuccMod_ne_self (by omega) x0 h.1
  · exact finSuccMod_ne_self (by omega) x1 h.2.1
  · exact finSuccMod_ne_self (by omega) x2 h.2.2.1
  · exact finSuccMod_ne_self (by omega) x3 h.2.2.2

private lemma backSite4_ne_self {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 4 ≤ L) (hT : 4 ≤ T) (x : Site4 L T) (μ : Fin 4) :
    backSite4 x μ ≠ x := by
  rcases x with ⟨x0, x1, x2, x3⟩
  intro h
  fin_cases μ <;> simp only [backSite4, Prod.mk.injEq] at h
  · exact finPredMod_ne_self (by omega) x0 h.1
  · exact finPredMod_ne_self (by omega) x1 h.2.1
  · exact finPredMod_ne_self (by omega) x2 h.2.2.1
  · exact finPredMod_ne_self (by omega) x3 h.2.2.2

private lemma stepSite4_ne_backSite4 {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 4 ≤ L) (hT : 4 ≤ T) (x : Site4 L T) (μ : Fin 4) :
    stepSite4 x μ ≠ backSite4 x μ := by
  intro h
  fin_cases μ <;> simp only [stepSite4, backSite4, Prod.mk.injEq] at h
  · exact finSuccMod_ne_finPredMod (by omega) x.1 h.1
  · exact finSuccMod_ne_finPredMod (by omega) x.2.1 h.2.1
  · exact finSuccMod_ne_finPredMod (by omega) x.2.2.1 h.2.2.1
  · exact finSuccMod_ne_finPredMod (by omega) x.2.2.2 h.2.2.2

private lemma stepSite4_comm {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 L T) (μ ν : Fin 4) :
    stepSite4 (stepSite4 x μ) ν = stepSite4 (stepSite4 x ν) μ := by
  fin_cases μ <;> fin_cases ν <;> simp [stepSite4]

private lemma backSite4_comm {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 L T) (μ ν : Fin 4) :
    backSite4 (backSite4 x μ) ν = backSite4 (backSite4 x ν) μ := by
  fin_cases μ <;> fin_cases ν <;> simp [backSite4]

private lemma stepSite4_backSite4_comm {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 L T) {μ ν : Fin 4} (hne : μ ≠ ν) :
    stepSite4 (backSite4 x μ) ν = backSite4 (stepSite4 x ν) μ := by
  fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl hne | simp [stepSite4, backSite4]

/-- The 6 parallel neighbors `{e₀ ± e_ν : ν ≠ μ}` of any link `e₀ = (x, μ)` on `Link4 L T`. -/
def parallelSatellites6 {L T : ℕ} [NeZero L] [NeZero T] (e₀ : Link4 L T) : Finset (Link4 L T) :=
  (Finset.univ.filter fun ν : Fin 4 => ν ≠ e₀.2).biUnion fun ν =>
    {(stepSite4 e₀.1 ν, e₀.2), (backSite4 e₀.1 ν, e₀.2)}

/-- The 7-link isotropic 4D parallel-neighbor block `{e₀} ∪ parallelSatellites6 e₀`. -/
def block7Links {L T : ℕ} [NeZero L] [NeZero T] (e₀ : Link4 L T) : Finset (Link4 L T) :=
  insert e₀ (parallelSatellites6 e₀)

/-- The 4 spatial parallel neighbors `{e₀ ± e_ν : ν ≠ μ, ν ≠ 3}` of a spatial link `e₀ = (x, μ)`. -/
def parallelSatellites4 {L T : ℕ} [NeZero L] [NeZero T] (e₀ : Link4 L T) : Finset (Link4 L T) :=
  (Finset.univ.filter fun ν : Fin 4 => ν ≠ e₀.2 ∧ ν ≠ 3).biUnion fun ν =>
    {(stepSite4 e₀.1 ν, e₀.2), (backSite4 e₀.1 ν, e₀.2)}

/-- The 5-link temporal-gauge spatial cross block `{e₀} ∪ parallelSatellites4 e₀`. -/
def block5Links {L T : ℕ} [NeZero L] [NeZero T] (e₀ : Link4 L T) : Finset (Link4 L T) :=
  insert e₀ (parallelSatellites4 e₀)

/-- Two shifts of `x` along distinct directions `ν₁ ≠ ν₂` are always distinct when `4 ≤ L, T`. -/
private lemma shift_ne_of_dir_ne {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 4 ≤ L) (hT : 4 ≤ T) (x : Site4 L T) {ν₁ ν₂ : Fin 4} (hne : ν₁ ≠ ν₂) :
    stepSite4 x ν₁ ≠ stepSite4 x ν₂ ∧
    stepSite4 x ν₁ ≠ backSite4 x ν₂ ∧
    backSite4 x ν₁ ≠ stepSite4 x ν₂ ∧
    backSite4 x ν₁ ≠ backSite4 x ν₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; fin_cases ν₁ <;> fin_cases ν₂ <;>
      first | exact absurd rfl hne |
        (simp only [stepSite4, Prod.mk.injEq] at h;
         first | exact finSuccMod_ne_self (by omega) _ h.1
               | exact finSuccMod_ne_self (by omega) _ h.2.1
               | exact finSuccMod_ne_self (by omega) _ h.2.2.1
               | exact finSuccMod_ne_self (by omega) _ h.2.2.2)
  · intro h; fin_cases ν₁ <;> fin_cases ν₂ <;>
      first | exact absurd rfl hne |
        (simp only [stepSite4, backSite4, Prod.mk.injEq] at h;
         first | exact finSuccMod_ne_self (by omega) _ h.1
               | exact finSuccMod_ne_self (by omega) _ h.2.1
               | exact finSuccMod_ne_self (by omega) _ h.2.2.1
               | exact finSuccMod_ne_self (by omega) _ h.2.2.2)
  · intro h; fin_cases ν₁ <;> fin_cases ν₂ <;>
      first | exact absurd rfl hne |
        (simp only [stepSite4, backSite4, Prod.mk.injEq] at h;
         first | exact finPredMod_ne_self (by omega) _ h.1
               | exact finPredMod_ne_self (by omega) _ h.2.1
               | exact finPredMod_ne_self (by omega) _ h.2.2.1
               | exact finPredMod_ne_self (by omega) _ h.2.2.2)
  · intro h; fin_cases ν₁ <;> fin_cases ν₂ <;>
      first | exact absurd rfl hne |
        (simp only [backSite4, Prod.mk.injEq] at h;
         first | exact finPredMod_ne_self (by omega) _ h.1
               | exact finPredMod_ne_self (by omega) _ h.2.1
               | exact finPredMod_ne_self (by omega) _ h.2.2.1
               | exact finPredMod_ne_self (by omega) _ h.2.2.2)

/-- Exact cardinalities: `|parallelSatellites6 e₀| = 6`, `e₀ ∉ parallelSatellites6 e₀`,
and `|block7Links e₀| = 7` for `4 ≤ L, 4 ≤ T`. -/
theorem card_parallelSatellites6 {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 4 ≤ L) (hT : 4 ≤ T) (e₀ : Link4 L T) :
    (parallelSatellites6 e₀).card = 6 ∧
    e₀ ∉ parallelSatellites6 e₀ ∧
    (block7Links e₀).card = 7 := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter fun ν : Fin 4 => ν ≠ e₀.2) : Set (Fin 4))
      (fun ν => ({(stepSite4 e₀.1 ν, e₀.2), (backSite4 e₀.1 ν, e₀.2)} : Finset (Link4 L T))) := by
    intro ν₁ _ ν₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2
    have hs := shift_ne_of_dir_ne hL hT e₀.1 hne
    rcases ha1 with rfl | rfl <;> rcases ha2 with h | h <;> simp only [Prod.mk.injEq] at h
    · exact hs.1 h.1
    · exact hs.2.1 h.1
    · exact hs.2.2.1 h.1
    · exact hs.2.2.2 h.1
  have hcard6 : (parallelSatellites6 e₀).card = 6 := by
    unfold parallelSatellites6
    rw [Finset.card_biUnion hdisj]
    have h2 : ∀ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e₀.2),
        ({(stepSite4 e₀.1 ν, e₀.2), (backSite4 e₀.1 ν, e₀.2)} : Finset (Link4 L T)).card = 2 := by
      intro ν _
      rw [Finset.card_pair]
      intro h; simp only [Prod.mk.injEq] at h
      exact stepSite4_ne_backSite4 hL hT e₀.1 ν h.1
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
    have h3 : ∀ μ : Fin 4, (Finset.univ.filter fun ν : Fin 4 => ν ≠ μ).card = 3 := by
      intro μ; fin_cases μ <;> decide
    rw [h3 e₀.2]
  have hnot : e₀ ∉ parallelSatellites6 e₀ := by
    simp only [parallelSatellites6, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton, not_exists, not_and]
    intro ν _ h
    rcases h with h | h
    · exact stepSite4_ne_self hL hT e₀.1 ν (congrArg Prod.fst h).symm
    · exact backSite4_ne_self hL hT e₀.1 ν (congrArg Prod.fst h).symm
  refine ⟨hcard6, hnot, ?_⟩
  unfold block7Links
  rw [Finset.card_insert_of_notMem hnot, hcard6]

/-- Exact cardinalities for temporal-gauge spatial cross block (`e₀.2 ≠ 3`):
`|parallelSatellites4 e₀| = 4`, `e₀ ∉ parallelSatellites4 e₀`, `|block5Links e₀| = 5`. -/
theorem card_parallelSatellites4 {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 4 ≤ L) (hT : 4 ≤ T) {e₀ : Link4 L T} (hsp : e₀.2 ≠ 3) :
    (parallelSatellites4 e₀).card = 4 ∧
    e₀ ∉ parallelSatellites4 e₀ ∧
    (block5Links e₀).card = 5 := by
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.univ.filter fun ν : Fin 4 => ν ≠ e₀.2 ∧ ν ≠ 3) : Set (Fin 4))
      (fun ν => ({(stepSite4 e₀.1 ν, e₀.2), (backSite4 e₀.1 ν, e₀.2)} : Finset (Link4 L T))) := by
    intro ν₁ _ ν₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2
    have hs := shift_ne_of_dir_ne hL hT e₀.1 hne
    rcases ha1 with rfl | rfl <;> rcases ha2 with h | h <;> simp only [Prod.mk.injEq] at h
    · exact hs.1 h.1
    · exact hs.2.1 h.1
    · exact hs.2.2.1 h.1
    · exact hs.2.2.2 h.1
  have hcard4 : (parallelSatellites4 e₀).card = 4 := by
    unfold parallelSatellites4
    rw [Finset.card_biUnion hdisj]
    have h2 : ∀ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e₀.2 ∧ ν ≠ 3),
        ({(stepSite4 e₀.1 ν, e₀.2), (backSite4 e₀.1 ν, e₀.2)} : Finset (Link4 L T)).card = 2 := by
      intro ν _
      rw [Finset.card_pair]
      intro h; simp only [Prod.mk.injEq] at h
      exact stepSite4_ne_backSite4 hL hT e₀.1 ν h.1
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
    have h2c : ∀ μ : Fin 4, μ ≠ 3 → (Finset.univ.filter fun ν : Fin 4 => ν ≠ μ ∧ ν ≠ 3).card = 2 := by
      intro μ hμ; fin_cases μ <;> first | decide | exact absurd rfl hμ
    rw [h2c e₀.2 hsp]
  have hsub : parallelSatellites4 e₀ ⊆ parallelSatellites6 e₀ := by
    intro a ha
    simp only [parallelSatellites4, parallelSatellites6, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and] at ha ⊢
    rcases ha with ⟨ν, ⟨h1, _⟩, hmem⟩
    exact ⟨ν, h1, hmem⟩
  have hnot : e₀ ∉ parallelSatellites4 e₀ :=
    fun h => (card_parallelSatellites6 hL hT e₀).2.1 (hsub h)
  refine ⟨hcard4, hnot, ?_⟩
  unfold block5Links
  rw [Finset.card_insert_of_notMem hnot, hcard4]

/-- Structural lemma: if two links `(y₁, μ)` and `(y₂, μ)` of the SAME orientation `μ` both lie
in a valid plaquette `qp = (z, (α, β))` (`α < β`), then either `y₁ = y₂`, or `y₂ = stepSite4 y₁ γ`,
or `y₁ = stepSite4 y₂ γ` for some `γ ≠ μ`. -/
private lemma same_orient_in_plaq_step {L T : ℕ} [NeZero L] [NeZero T]
    {z y₁ y₂ : Site4 L T} {μ α β : Fin 4} (hlt : α < β)
    (h1 : (y₁, μ) ∈ plaqLinks4 z α β) (h2 : (y₂, μ) ∈ plaqLinks4 z α β) :
    y₁ = y₂ ∨ ∃ γ : Fin 4, γ ≠ μ ∧ (y₂ = stepSite4 y₁ γ ∨ y₁ = stepSite4 y₂ γ) := by
  have hne : α ≠ β := ne_of_lt hlt
  simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with ⟨hy, hμ⟩ | ⟨hy, hμ⟩ | ⟨hy, hμ⟩ | ⟨hy, hμ⟩
  · exact Or.inl hy.symm
  · exact absurd hμ hne
  · exact Or.inr ⟨β, hne.symm, Or.inl hy⟩
  · exact absurd hμ hne
  · exact absurd hμ.symm hne
  · exact Or.inl hy.symm
  · exact absurd hμ.symm hne
  · exact Or.inr ⟨α, hne, Or.inr (by rw [hy])⟩
  · exact Or.inr ⟨β, hne.symm, Or.inr (by rw [hy])⟩
  · exact absurd hμ hne
  · exact Or.inl hy.symm
  · exact absurd hμ hne
  · exact absurd hμ.symm hne
  · exact Or.inr ⟨α, hne, Or.inl hy⟩
  · exact absurd hμ.symm hne
  · exact Or.inl hy.symm

/-- Helper: coordinate difference lemma for `Fin n` (`4 ≤ n`) covering all shift equations. -/
private lemma shift_fin_cases {n : ℕ} [NeZero n] (hn : 4 ≤ n) (a : Fin n) :
    finSuccMod a ≠ a ∧ a ≠ finSuccMod a ∧
    finPredMod a ≠ a ∧ a ≠ finPredMod a ∧
    finSuccMod (finSuccMod a) ≠ finPredMod a ∧ finPredMod a ≠ finSuccMod (finSuccMod a) ∧
    finSuccMod (finSuccMod a) ≠ finSuccMod a ∧ finSuccMod a ≠ finSuccMod (finSuccMod a) :=
  ⟨finSuccMod_ne_self (by omega) a, (finSuccMod_ne_self (by omega) a).symm,
   finPredMod_ne_self (by omega) a, (finPredMod_ne_self (by omega) a).symm,
   finSuccMod_finSuccMod_ne_finPredMod hn a, (finSuccMod_finSuccMod_ne_finPredMod hn a).symm,
   finSuccMod_ne_self (by omega) (finSuccMod a), (finSuccMod_ne_self (by omega) (finSuccMod a)).symm⟩

/-- Two single-step shifts of `x` (either `stepSite4` or `backSite4` in directions `ν₁, ν₂`)
cannot be `stepSite4` of each other on a torus of size `4 ≤ L, 4 ≤ T`! -/
private lemma shift_not_stepSite4_of_shift {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 4 ≤ L) (hT : 4 ≤ T) (x : Site4 L T) (ν₁ ν₂ γ : Fin 4) :
    (stepSite4 x ν₂ ≠ stepSite4 (stepSite4 x ν₁) γ) ∧
    (backSite4 x ν₂ ≠ stepSite4 (stepSite4 x ν₁) γ) ∧
    (stepSite4 x ν₂ ≠ stepSite4 (backSite4 x ν₁) γ) ∧
    (backSite4 x ν₂ ≠ stepSite4 (backSite4 x ν₁) γ) := by
  have c0 := shift_fin_cases hL x.1
  have c1 := shift_fin_cases hL x.2.1
  have c2 := shift_fin_cases hL x.2.2.1
  have c3 := shift_fin_cases hT x.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    fin_cases ν₁ <;> fin_cases ν₂ <;> fin_cases γ <;>
      simp only [stepSite4, Prod.mk.injEq] at h <;>
      tauto
  · intro h
    fin_cases ν₁ <;> fin_cases ν₂ <;> fin_cases γ <;>
      simp only [stepSite4, backSite4, Prod.mk.injEq] at h <;>
      tauto
  · intro h
    fin_cases ν₁ <;> fin_cases ν₂ <;> fin_cases γ <;>
      simp only [stepSite4, backSite4, finSuccMod_finPredMod, Prod.mk.injEq] at h <;>
      tauto
  · intro h
    fin_cases ν₁ <;> fin_cases ν₂ <;> fin_cases γ <;>
      simp only [stepSite4, backSite4, finSuccMod_finPredMod, Prod.mk.injEq] at h <;>
      tauto

/-- **Exact Pairwise Non-Interaction of Parallel Satellites (`parallelSatellites6_pairwise_noninteracting`)**:
On ANY 4D torus `L × L × L × T` with `4 ≤ L` and `4 ≤ T`, NO plaquette contains two distinct
parallel satellites `a ≠ b` in `parallelSatellites6 e₀`! -/
theorem parallelSatellites6_pairwise_noninteracting {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 4 ≤ L) (hT : 4 ≤ T) (e₀ : Link4 L T) :
    ∀ a ∈ parallelSatellites6 e₀, ∀ b ∈ parallelSatellites6 e₀,
      a ≠ b → Disjoint (incidentPlaqs4 a) (incidentPlaqs4 b) := by
  intro a ha b hb hab
  rw [Finset.disjoint_left]
  intro qp hqpa hqpb
  obtain ⟨ha_in, hp⟩ := mem_plaqLinks4_of_mem_incidentPlaqs4 hqpa
  obtain ⟨hb_in, _⟩ := mem_plaqLinks4_of_mem_incidentPlaqs4 hqpb
  have hlt : qp.2.1 < qp.2.2 := (Finset.mem_filter.mp hp).2
  simp only [parallelSatellites6, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with ⟨ν₁, _, rfl | rfl⟩ <;> rcases hb with ⟨ν₂, _, rfl | rfl⟩
  all_goals
    have hstep := same_orient_in_plaq_step hlt ha_in hb_in
    rcases hstep with heq | ⟨γ, _, h1 | h2⟩
    · exact hab (Prod.ext heq rfl)
    · first
      | exact (shift_not_stepSite4_of_shift hL hT e₀.1 ν₁ ν₂ γ).1 h1
      | exact (shift_not_stepSite4_of_shift hL hT e₀.1 ν₁ ν₂ γ).2.1 h1
      | exact (shift_not_stepSite4_of_shift hL hT e₀.1 ν₁ ν₂ γ).2.2.1 h1
      | exact (shift_not_stepSite4_of_shift hL hT e₀.1 ν₁ ν₂ γ).2.2.2 h1
    · first
      | exact (shift_not_stepSite4_of_shift hL hT e₀.1 ν₂ ν₁ γ).1 h2
      | exact (shift_not_stepSite4_of_shift hL hT e₀.1 ν₂ ν₁ γ).2.1 h2
      | exact (shift_not_stepSite4_of_shift hL hT e₀.1 ν₂ ν₁ γ).2.2.1 h2
      | exact (shift_not_stepSite4_of_shift hL hT e₀.1 ν₂ ν₁ γ).2.2.2 h2

/-- Exact cardinality `|incidentPlaqs4 e| = 6` on any 4D torus with `4 ≤ L, 4 ≤ T`. -/
lemma card_incidentPlaqs4_eq_six {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 4 ≤ L) (hT : 4 ≤ T) (e : Link4 L T) :
    (incidentPlaqs4 e).card = 6 := by
  unfold incidentPlaqs4
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter fun γ : Fin 4 => γ ≠ e.2) : Set (Fin 4))
      (fun γ =>
        let p : Fin 4 × Fin 4 := if e.2 < γ then (e.2, γ) else (γ, e.2)
        ({(e.1, p), (backSite4 e.1 γ, p)} : Finset (Site4 L T × (Fin 4 × Fin 4)))) := by
    intro γ₁ hγ₁ γ₂ hγ₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro qp h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hγ₁' : γ₁ ≠ e.2 := (Finset.mem_filter.mp hγ₁).2
    have hγ₂' : γ₂ ≠ e.2 := (Finset.mem_filter.mp hγ₂).2
    have hp_eq : (if e.2 < γ₁ then (e.2, γ₁) else (γ₁, e.2)) =
        (if e.2 < γ₂ then (e.2, γ₂) else (γ₂, e.2)) := by
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> exact congrArg Prod.snd h
    split_ifs at hp_eq with c1 c2
    · exact hne (congrArg Prod.snd hp_eq)
    · exact hγ₂' (congrArg Prod.fst hp_eq).symm
    · exact hγ₁' (congrArg Prod.fst hp_eq)
    · exact hne (congrArg Prod.fst hp_eq)
  rw [Finset.card_biUnion hdisj]
  have h2 : ∀ γ ∈ Finset.univ.filter (fun γ : Fin 4 => γ ≠ e.2),
      ({(e.1, if e.2 < γ then (e.2, γ) else (γ, e.2)),
        (backSite4 e.1 γ, if e.2 < γ then (e.2, γ) else (γ, e.2))} :
          Finset (Site4 L T × (Fin 4 × Fin 4))).card = 2 := by
    intro γ _
    rw [Finset.card_pair]
    intro h
    exact backSite4_ne_self hL hT e.1 γ (congrArg Prod.fst h).symm
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
  have h3 : ∀ μ : Fin 4, (Finset.univ.filter fun γ : Fin 4 => γ ≠ μ).card = 3 := by
    intro μ; fin_cases μ <;> decide
  rw [h3 e.2]

/-- Exact cardinality `|plaqLinks4 x α β| = 4` whenever `α ≠ β` and `4 ≤ L, 4 ≤ T`. -/
lemma card_plaqLinks4_eq_four {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 4 ≤ L) (hT : 4 ≤ T) (x : Site4 L T) {α β : Fin 4} (hne : α ≠ β) :
    (plaqLinks4 x α β).card = 4 := by
  unfold plaqLinks4
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp only [Finset.mem_singleton, Prod.mk.injEq, not_and]
    intro _ h; exact hne h
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun ⟨_, h⟩ => hne.symm h, fun ⟨h, _⟩ => stepSite4_ne_self hL hT x α h⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun ⟨_, h⟩ => hne h,
      ⟨fun ⟨h, _⟩ => stepSite4_ne_self hL hT x β h.symm, fun ⟨_, h⟩ => hne h⟩⟩

/-- Unique shared plaquette between `e₀ = (x, μ)` and any parallel satellite `a ∈ parallelSatellites6 e₀`,
plus exact exterior staple count `= 5`. -/
theorem parallelSatellites6_shared_and_ext_plaqs {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 4 ≤ L) (hT : 4 ≤ T) (e₀ : Link4 L T) :
    ∀ a ∈ parallelSatellites6 e₀,
      (incidentPlaqs4 a ∩ incidentPlaqs4 e₀).card = 1 ∧
      (incidentPlaqs4 a \ incidentPlaqs4 e₀).card = 5 := by
  intro a ha
  have hcard6 : (incidentPlaqs4 a).card = 6 := card_incidentPlaqs4_eq_six hL hT a
  -- Identify the unique shared plaquette explicitly!
  simp only [parallelSatellites6, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with ⟨ν, hν, rfl | rfl⟩
  · -- Case `a = (stepSite4 e₀.1 ν, e₀.2)`: unique shared plaquette is `(e₀.1, pair(e₀.2, ν))`
    let p : Fin 4 × Fin 4 := if e₀.2 < ν then (e₀.2, ν) else (ν, e₀.2)
    have huniq : incidentPlaqs4 (stepSite4 e₀.1 ν, e₀.2) ∩ incidentPlaqs4 e₀ = {(e₀.1, p)} := by
      ext qp
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        simp only [incidentPlaqs4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with ⟨γ₁, hγ₁, h1'⟩
        rcases h2 with ⟨γ₂, hγ₂, h2'⟩
        have hpeq : (if e₀.2 < γ₁ then (e₀.2, γ₁) else (γ₁, e₀.2)) =
            (if e₀.2 < γ₂ then (e₀.2, γ₂) else (γ₂, e₀.2)) := by
          rcases h1' with rfl | rfl <;> rcases h2' with h | h <;> exact congrArg Prod.snd h
        have hγ : γ₁ = γ₂ := by
          split_ifs at hpeq with c1 c2
          · exact congrArg Prod.snd hpeq
          · exact absurd (congrArg Prod.fst hpeq).symm hγ₂
          · exact absurd (congrArg Prod.fst hpeq) hγ₁
          · exact congrArg Prod.fst hpeq
        subst hγ
        rcases h1' with rfl | rfl <;> rcases h2' with h | h
        · exact absurd (congrArg Prod.fst h) (stepSite4_ne_self hL hT e₀.1 ν)
        · have hfst := congrArg Prod.fst h
          by_cases hγν : γ₁ = ν
          · subst hγν; exact absurd hfst (stepSite4_ne_backSite4 hL hT e₀.1 γ₁)
          · exact absurd hfst (shift_ne_of_dir_ne hL hT e₀.1 (Ne.symm hγν)).2.1
        · have hfst := congrArg Prod.fst h
          by_cases hγν : γ₁ = ν
          · subst hγν; exact h
          · exfalso
            have hstep := congrArg (fun z => stepSite4 z γ₁) hfst
            rw [stepSite4_backSite4] at hstep
            exact (shift_ne_of_dir_ne hL hT e₀.1 (Ne.symm hγν)).1 hstep
        · have hfst := congrArg Prod.fst h
          have hstep := congrArg (fun z => stepSite4 z γ₁) hfst
          rw [stepSite4_backSite4, stepSite4_backSite4] at hstep
          exact absurd hstep (stepSite4_ne_self hL hT e₀.1 ν)
      · rintro rfl
        simp only [incidentPlaqs4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨⟨ν, hν, Or.inr ?_⟩, ⟨ν, hν, Or.inl rfl⟩⟩
        simp [p, backSite4_stepSite4]
    have h1 : (incidentPlaqs4 (stepSite4 e₀.1 ν, e₀.2) ∩ incidentPlaqs4 e₀).card = 1 := by
      rw [huniq, Finset.card_singleton]
    have hsum := Finset.card_sdiff_add_card_inter
      (incidentPlaqs4 (stepSite4 e₀.1 ν, e₀.2)) (incidentPlaqs4 e₀)
    exact ⟨h1, by omega⟩
  · -- Case `a = (backSite4 e₀.1 ν, e₀.2)`: unique shared plaquette is `(backSite4 e₀.1 ν, pair(e₀.2, ν))`
    let p : Fin 4 × Fin 4 := if e₀.2 < ν then (e₀.2, ν) else (ν, e₀.2)
    have huniq : incidentPlaqs4 (backSite4 e₀.1 ν, e₀.2) ∩ incidentPlaqs4 e₀ =
        {(backSite4 e₀.1 ν, p)} := by
      ext qp
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        simp only [incidentPlaqs4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with ⟨γ₁, hγ₁, h1'⟩
        rcases h2 with ⟨γ₂, hγ₂, h2'⟩
        have hpeq : (if e₀.2 < γ₁ then (e₀.2, γ₁) else (γ₁, e₀.2)) =
            (if e₀.2 < γ₂ then (e₀.2, γ₂) else (γ₂, e₀.2)) := by
          rcases h1' with rfl | rfl <;> rcases h2' with h | h <;> exact congrArg Prod.snd h
        have hγ : γ₁ = γ₂ := by
          split_ifs at hpeq with c1 c2
          · exact congrArg Prod.snd hpeq
          · exact absurd (congrArg Prod.fst hpeq).symm hγ₂
          · exact absurd (congrArg Prod.fst hpeq) hγ₁
          · exact congrArg Prod.fst hpeq
        subst hγ
        rcases h1' with rfl | rfl <;> rcases h2' with h | h
        · exact absurd (congrArg Prod.fst h) (backSite4_ne_self hL hT e₀.1 ν)
        · have hfst := congrArg Prod.fst h
          by_cases hγν : γ₁ = ν
          · subst hγν; simp [p]
          · exact absurd hfst (shift_ne_of_dir_ne hL hT e₀.1 (Ne.symm hγν)).2.2.2
        · have hfst := congrArg Prod.fst h
          exfalso
          have hstep := congrArg (fun z => stepSite4 z γ₁) hfst
          rw [stepSite4_backSite4] at hstep
          by_cases hγν : γ₁ = ν
          · subst hγν; exact (stepSite4_ne_backSite4 hL hT e₀.1 γ₁) hstep.symm
          · exact (shift_ne_of_dir_ne hL hT e₀.1 (Ne.symm hγν)).2.2.1 hstep
        · have hfst := congrArg Prod.fst h
          have hstep := congrArg (fun z => stepSite4 z γ₁) hfst
          rw [stepSite4_backSite4, stepSite4_backSite4] at hstep
          exact absurd hstep (backSite4_ne_self hL hT e₀.1 ν)
      · rintro rfl
        simp only [incidentPlaqs4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨⟨ν, hν, Or.inl rfl⟩, ⟨ν, hν, Or.inr rfl⟩⟩
    have h1 : (incidentPlaqs4 (backSite4 e₀.1 ν, e₀.2) ∩ incidentPlaqs4 e₀).card = 1 := by
      rw [huniq, Finset.card_singleton]
    have hsum := Finset.card_sdiff_add_card_inter
      (incidentPlaqs4 (backSite4 e₀.1 ν, e₀.2)) (incidentPlaqs4 e₀)
    exact ⟨h1, by omega⟩

/-- **Exact Isotropic 7-Link Block Combinatorics (`(0, 90, 12)` boundary incidences & `|Δt| ≤ 2`)**:
On ANY 4D torus `Link4 L T` (`4 ≤ L, 4 ≤ T`):
1. Every plaquette incident to `e₀` is shared with one of the 6 satellites (`0` direct exterior plaquettes);
2. Total exterior-staple link incidences across the 6 satellites `= 90` (`6 × 5 × 3`);
3. Total shared-plaquette side-link incidences across the 6 satellites `= 12` (`6 × 1 × 2`);
4. Every boundary link `f` in any plaquette incident to `block7Links e₀` satisfies
   `torusDist f.1.2.2.2 e₀.1.2.2.2 ≤ 2`. -/
theorem block7_exact_combinatorics {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 4 ≤ L) (hT : 4 ≤ T) (e₀ : Link4 L T) :
    (incidentPlaqs4 e₀ \ (parallelSatellites6 e₀).biUnion incidentPlaqs4).card = 0 ∧
    (∑ a ∈ parallelSatellites6 e₀,
      ∑ qp ∈ (incidentPlaqs4 a \ incidentPlaqs4 e₀),
        (plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {a}).card) = 90 ∧
    (∑ a ∈ parallelSatellites6 e₀,
      ∑ qp ∈ (incidentPlaqs4 a ∩ incidentPlaqs4 e₀),
        (plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {e₀, a}).card) = 12 ∧
    (∀ b ∈ block7Links e₀, ∀ qp ∈ incidentPlaqs4 b, ∀ f ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2,
      torusDist f.1.2.2.2 e₀.1.2.2.2 ≤ 2) := by
  have hcard6 := (card_parallelSatellites6 hL hT e₀).1
  have hnot := (card_parallelSatellites6 hL hT e₀).2.1
  have hsat := parallelSatellites6_shared_and_ext_plaqs hL hT e₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Zero direct exterior plaquettes on e₀
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro qp hqp
    simp only [incidentPlaqs4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton] at hqp
    rcases hqp with ⟨ν, hν, rfl | rfl⟩
    · refine Finset.mem_biUnion.mpr ⟨(stepSite4 e₀.1 ν, e₀.2), ?_, ?_⟩
      · simp only [parallelSatellites6, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨ν, hν, Or.inl rfl⟩
      · simp only [incidentPlaqs4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨ν, hν, Or.inr (by simp [backSite4_stepSite4])⟩
    · refine Finset.mem_biUnion.mpr ⟨(backSite4 e₀.1 ν, e₀.2), ?_, ?_⟩
      · simp only [parallelSatellites6, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨ν, hν, Or.inr rfl⟩
      · simp only [incidentPlaqs4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨ν, hν, Or.inl rfl⟩
  · -- (2) Exterior-staple link incidences = 90
    have hinner : ∀ a ∈ parallelSatellites6 e₀,
        (∑ qp ∈ (incidentPlaqs4 a \ incidentPlaqs4 e₀),
          (plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {a}).card) = 15 := by
      intro a ha
      have hterm : ∀ qp ∈ (incidentPlaqs4 a \ incidentPlaqs4 e₀),
          (plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {a}).card = 3 := by
        intro qp hqp
        have ha_inc := (Finset.mem_sdiff.mp hqp).1
        obtain ⟨ha_in, hp⟩ := mem_plaqLinks4_of_mem_incidentPlaqs4 ha_inc
        have hne : qp.2.1 ≠ qp.2.2 := ne_of_lt (Finset.mem_filter.mp hp).2
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ha_in,
          card_plaqLinks4_eq_four hL hT qp.1 hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, (hsat a ha).2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hcard6]
  · -- (3) Shared-plaquette side-link incidences = 12
    have hinner : ∀ a ∈ parallelSatellites6 e₀,
        (∑ qp ∈ (incidentPlaqs4 a ∩ incidentPlaqs4 e₀),
          (plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {e₀, a}).card) = 2 := by
      intro a ha
      have hne_ea : e₀ ≠ a := fun h => hnot (h ▸ ha)
      have hterm : ∀ qp ∈ (incidentPlaqs4 a ∩ incidentPlaqs4 e₀),
          (plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {e₀, a}).card = 2 := by
        intro qp hqp
        obtain ⟨ha_inc, he_inc⟩ := Finset.mem_inter.mp hqp
        obtain ⟨ha_in, hp⟩ := mem_plaqLinks4_of_mem_incidentPlaqs4 ha_inc
        obtain ⟨he_in, _⟩ := mem_plaqLinks4_of_mem_incidentPlaqs4 he_inc
        have hne : qp.2.1 ≠ qp.2.2 := ne_of_lt (Finset.mem_filter.mp hp).2
        have hsub : ({e₀, a} : Finset (Link4 L T)) ⊆ plaqLinks4 qp.1 qp.2.1 qp.2.2 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
          Finset.card_pair hne_ea, card_plaqLinks4_eq_four hL hT qp.1 hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, (hsat a ha).1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hcard6]
  · -- (4) Temporal range |Δt| ≤ 2
    intro b hb qp hqp f hf
    obtain ⟨hb_in, hp⟩ := mem_plaqLinks4_of_mem_incidentPlaqs4 hqp
    have hne : qp.2.1 ≠ qp.2.2 := ne_of_lt (Finset.mem_filter.mp hp).2
    have hd_fb : siteDist4 f.1 b.1 ≤ 1 := siteDist4_le_one_of_mem_plaqLinks4 hne hf hb_in
    have ht_fb : torusDist f.1.2.2.2 b.1.2.2.2 ≤ 1 :=
      (torusDist_time_le_siteDist4 f.1 b.1).trans hd_fb
    have ht_be : torusDist b.1.2.2.2 e₀.1.2.2.2 ≤ 1 := by
      unfold block7Links at hb
      rcases Finset.mem_insert.mp hb with rfl | hsatb
      · simp [torusDist_self]
      · simp only [parallelSatellites6, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton] at hsatb
        rcases hsatb with ⟨ν, _, rfl | rfl⟩
        · rw [torusDist_comm]
          exact (torusDist_time_le_siteDist4 _ _).trans (siteDist4_stepSite4_le e₀.1 ν)
        · fin_cases ν <;>
            simp [backSite4, torusDist_self, torusDist_comm, torusDist_finPredMod_le]
    exact (torusDist_triangle f.1.2.2.2 b.1.2.2.2 e₀.1.2.2.2).trans (by omega)

/-- **Exact Temporal-Gauge 5-Link Spatial Cross Block Combinatorics (`(2, 44, 8)` & `|Δt| ≤ 1`)**:
For any spatial link `e₀` (`e₀.2 ≠ 3`) on `Link4 L T` (`4 ≤ L, 4 ≤ T`), restricting to dynamical
spatial links (`f.2 ≠ 3`, since temporal links `f.2 = 3` are fixed to `1` in temporal gauge):
1. Direct exterior spatial link incidences on `e₀`'s unblocked (temporal) plaquettes `= 2`;
2. Exterior dynamical link incidences across the 4 spatial satellites `= 44` (`4 × 11`);
3. Shared-plaquette dynamical side-link incidences across the 4 spatial satellites `= 8` (`4 × 2`);
4. Every boundary link `f` in any plaquette incident to `block5Links e₀` satisfies
   `torusDist f.1.2.2.2 e₀.1.2.2.2 ≤ 1`. -/
theorem block5_exact_temporal_gauge_combinatorics {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 4 ≤ L) (hT : 4 ≤ T) {e₀ : Link4 L T} (hsp : e₀.2 ≠ 3) :
    (∑ qp ∈ (incidentPlaqs4 e₀ \ (parallelSatellites4 e₀).biUnion incidentPlaqs4),
      ((plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {e₀}).filter fun f => f.2 ≠ 3).card) = 2 ∧
    (∑ a ∈ parallelSatellites4 e₀,
      ∑ qp ∈ (incidentPlaqs4 a \ incidentPlaqs4 e₀),
        ((plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {a}).filter fun f => f.2 ≠ 3).card) = 44 ∧
    (∑ a ∈ parallelSatellites4 e₀,
      ∑ qp ∈ (incidentPlaqs4 a ∩ incidentPlaqs4 e₀),
        ((plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {e₀, a}).filter fun f => f.2 ≠ 3).card) = 8 ∧
    (∀ b ∈ block5Links e₀, ∀ qp ∈ incidentPlaqs4 b, ∀ f ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2,
      torusDist f.1.2.2.2 e₀.1.2.2.2 ≤ 1) := by
  have hsub46 : parallelSatellites4 e₀ ⊆ parallelSatellites6 e₀ := by
    intro a ha
    simp only [parallelSatellites4, parallelSatellites6, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and] at ha ⊢
    rcases ha with ⟨ν, ⟨h1, _⟩, hmem⟩
    exact ⟨ν, h1, hmem⟩
  have hcard4 := (card_parallelSatellites4 hL hT hsp).1
  have hnot4 := (card_parallelSatellites4 hL hT hsp).2.1
  have hsat := parallelSatellites6_shared_and_ext_plaqs hL hT e₀
  -- Helper: number of spatial links (`f.2 ≠ 3`) in a plaquette `(z, (α, β))` (`α < β`):
  -- 4 if `β ≠ 3`, and 2 if `β = 3`!
  have hplaq_spat_card : ∀ (z : Site4 L T) (α β : Fin 4), α < β →
      ((plaqLinks4 z α β).filter fun f => f.2 ≠ 3).card = if β = 3 then 2 else 4 := by
    intro z α β hlt
    have hne : α ≠ β := ne_of_lt hlt
    by_cases hβ : β = 3
    · subst hβ
      have hα3 : α ≠ 3 := hne
      have hfil : (plaqLinks4 z α 3).filter (fun f => f.2 ≠ 3) = {(z, α), (stepSite4 z 3, α)} := by
        ext f
        simp only [Finset.mem_filter, plaqLinks4, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hf⟩
          · exact Or.inl rfl
          · exact absurd rfl hf
          · exact Or.inr rfl
          · exact absurd rfl hf
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hα3⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα3⟩
      rw [ite_eq_left rfl, hfil, Finset.card_pair]
      intro h
      exact stepSite4_ne_self hL hT z 3 (congrArg Prod.fst h).symm
    · rw [ite_eq_right hβ]
      have hα3 : α ≠ 3 := by
        intro h; subst h
        have : ¬ (3 : Fin 4) < β := by fin_cases β <;> decide
        exact this hlt
      have hfil : (plaqLinks4 z α β).filter (fun f => f.2 ≠ 3) = plaqLinks4 z α β := by
        rw [Finset.filter_eq_self]
        intro f hf
        simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> assumption
      rw [hfil, card_plaqLinks4_eq_four hL hT z hne]
  have hlt3_of_ne3 : ∀ μ : Fin 4, μ ≠ 3 → μ < 3 := by
    intro μ hμ; fin_cases μ <;> first | decide | exact absurd rfl hμ
  have hlt3 : e₀.2 < 3 := hlt3_of_ne3 e₀.2 hsp
  have hfil_sdiff : ∀ (s t : Finset (Link4 L T)),
      (s \ t).filter (fun f => f.2 ≠ 3) = s.filter (fun f => f.2 ≠ 3) \ t := by
    intro s t; ext f; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Direct unblocked plaquettes of e₀ are the 2 temporal plaquettes {(e₀.1, (e₀.2, 3)), (backSite4 e₀.1 3, (e₀.2, 3))}
    have hunblk : incidentPlaqs4 e₀ \ (parallelSatellites4 e₀).biUnion incidentPlaqs4 =
        {(e₀.1, (e₀.2, 3)), (backSite4 e₀.1 3, (e₀.2, 3))} := by
      ext qp
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hinc, hnot⟩
        simp only [incidentPlaqs4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton] at hinc
        rcases hinc with ⟨γ, hγ, rfl | rfl⟩
        · by_cases hγ3 : γ = 3
          · subst hγ3; left; simp [hlt3]
          · exfalso; apply hnot
            refine Finset.mem_biUnion.mpr ⟨(stepSite4 e₀.1 γ, e₀.2), ?_, ?_⟩
            · simp only [parallelSatellites4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨γ, ⟨hγ, hγ3⟩, Or.inl rfl⟩
            · simp only [incidentPlaqs4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨γ, hγ, Or.inr (by simp [backSite4_stepSite4])⟩
        · by_cases hγ3 : γ = 3
          · subst hγ3; right; simp [hlt3]
          · exfalso; apply hnot
            refine Finset.mem_biUnion.mpr ⟨(backSite4 e₀.1 γ, e₀.2), ?_, ?_⟩
            · simp only [parallelSatellites4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨γ, ⟨hγ, hγ3⟩, Or.inr rfl⟩
            · simp only [incidentPlaqs4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨γ, hγ, Or.inl rfl⟩
      · rintro (rfl | rfl)
        · refine ⟨?_, ?_⟩
          · simp only [incidentPlaqs4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨3, hsp.symm, Or.inl (by simp [hlt3])⟩
          · intro hmem
            rcases Finset.mem_biUnion.mp hmem with ⟨a, ha4, hqa⟩
            have ha_in := (mem_plaqLinks4_of_mem_incidentPlaqs4 hqa).1
            simp only [parallelSatellites4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton] at ha4
            rcases ha4 with ⟨ν, ⟨hνe, hν3⟩, rfl | rfl⟩
            · simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ha_in
              rcases ha_in with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
              · exact stepSite4_ne_self hL hT e₀.1 ν h1
              · exact hsp h2
              · exact (shift_ne_of_dir_ne hL hT e₀.1 hν3).1 h1
              · exact hsp h2
            · simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ha_in
              rcases ha_in with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
              · exact backSite4_ne_self hL hT e₀.1 ν h1
              · exact hsp h2
              · exact (shift_ne_of_dir_ne hL hT e₀.1 hν3).2.2.1 h1
              · exact hsp h2
        · refine ⟨?_, ?_⟩
          · simp only [incidentPlaqs4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨3, hsp.symm, Or.inr (by simp [hlt3])⟩
          · intro hmem
            rcases Finset.mem_biUnion.mp hmem with ⟨a, ha4, hqa⟩
            have ha_in := (mem_plaqLinks4_of_mem_incidentPlaqs4 hqa).1
            simp only [parallelSatellites4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton] at ha4
            rcases ha4 with ⟨ν, ⟨hνe, hν3⟩, rfl | rfl⟩
            · simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
                stepSite4_backSite4] at ha_in
              rcases ha_in with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
              · exact (shift_ne_of_dir_ne hL hT e₀.1 hν3).2.1 h1
              · exact hsp h2
              · exact stepSite4_ne_self hL hT e₀.1 ν h1
              · exact hsp h2
            · simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
                stepSite4_backSite4] at ha_in
              rcases ha_in with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
              · exact (shift_ne_of_dir_ne hL hT e₀.1 hν3).2.2.2 h1
              · exact hsp h2
              · exact backSite4_ne_self hL hT e₀.1 ν h1
              · exact hsp h2
    rw [hunblk, Finset.sum_pair]
    · have hterm1 : (((plaqLinks4 e₀.1 e₀.2 3 \ {e₀}).filter fun f => f.2 ≠ 3)).card = 1 := by
        rw [hfil_sdiff, Finset.sdiff_singleton_eq_erase]
        have he_mem : e₀ ∈ (plaqLinks4 e₀.1 e₀.2 3).filter (fun f => f.2 ≠ 3) :=
          Finset.mem_filter.mpr ⟨by simp [plaqLinks4], hsp⟩
        rw [Finset.card_erase_of_mem he_mem, hplaq_spat_card e₀.1 e₀.2 3 hlt3, ite_eq_left rfl]
      have hterm2 : (((plaqLinks4 (backSite4 e₀.1 3) e₀.2 3 \ {e₀}).filter fun f => f.2 ≠ 3)).card = 1 := by
        rw [hfil_sdiff, Finset.sdiff_singleton_eq_erase]
        have he_mem : e₀ ∈ (plaqLinks4 (backSite4 e₀.1 3) e₀.2 3).filter (fun f => f.2 ≠ 3) :=
          Finset.mem_filter.mpr ⟨by simp [plaqLinks4, stepSite4_backSite4], hsp⟩
        rw [Finset.card_erase_of_mem he_mem, hplaq_spat_card _ e₀.2 3 hlt3, ite_eq_left rfl]
      rw [hterm1, hterm2]
    · intro h; exact backSite4_ne_self hL hT e₀.1 3 (congrArg Prod.fst h).symm
  · -- (2) Exterior dynamical link incidences across the 4 satellites = 44 (4 × 11)
    have hinner : ∀ a ∈ parallelSatellites4 e₀,
        (∑ qp ∈ (incidentPlaqs4 a \ incidentPlaqs4 e₀),
          ((plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {a}).filter fun f => f.2 ≠ 3).card) = 11 := by
      intro a ha4
      have ha6 := hsub46 ha4
      have ha_sp : a.2 ≠ 3 := by
        simp only [parallelSatellites4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton] at ha4
        rcases ha4 with ⟨_, _, rfl | rfl⟩ <;> exact hsp
      have hterm : ∀ qp ∈ (incidentPlaqs4 a \ incidentPlaqs4 e₀),
          ((plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {a}).filter fun f => f.2 ≠ 3).card =
            if qp.2.2 = 3 then 1 else 3 := by
        intro qp hqp
        obtain ⟨ha_in, hp⟩ := mem_plaqLinks4_of_mem_incidentPlaqs4 (Finset.mem_sdiff.mp hqp).1
        have hlt : qp.2.1 < qp.2.2 := (Finset.mem_filter.mp hp).2
        rw [hfil_sdiff, Finset.sdiff_singleton_eq_erase]
        have ha_mem : a ∈ (plaqLinks4 qp.1 qp.2.1 qp.2.2).filter (fun f => f.2 ≠ 3) :=
          Finset.mem_filter.mpr ⟨ha_in, ha_sp⟩
        rw [Finset.card_erase_of_mem ha_mem, hplaq_spat_card qp.1 qp.2.1 qp.2.2 hlt]
        split_ifs <;> rfl
      rw [Finset.sum_congr rfl hterm]
      -- Split `incidentPlaqs4 a \ incidentPlaqs4 e₀` into temporal (`qp.2.2 = 3`, card 2) and spatial (`qp.2.2 ≠ 3`, card 3)!
      have htemp_set : (incidentPlaqs4 a \ incidentPlaqs4 e₀).filter (fun qp => qp.2.2 = 3) =
          {(a.1, (a.2, 3)), (backSite4 a.1 3, (a.2, 3))} := by
        have ha_lt3 : a.2 < 3 := hlt3_of_ne3 a.2 ha_sp
        ext qp
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hinc, _⟩, h3⟩
          simp only [incidentPlaqs4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_insert, Finset.mem_singleton] at hinc
          rcases hinc with ⟨γ, hγ, rfl | rfl⟩
          · have hγ3 : γ = 3 := by
              dsimp only at h3
              split_ifs at h3 with hlt
              · exact h3
              · exact absurd h3 ha_sp
            subst hγ3; left; simp [ha_lt3]
          · have hγ3 : γ = 3 := by
              dsimp only at h3
              split_ifs at h3 with hlt
              · exact h3
              · exact absurd h3 ha_sp
            subst hγ3; right; simp [ha_lt3]
        · rintro (rfl | rfl)
          · refine ⟨⟨?_, ?_⟩, rfl⟩
            · simp only [incidentPlaqs4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨3, ha_sp.symm, Or.inl (by simp [ha_lt3])⟩
            · intro he_inc
              have he_in := (mem_plaqLinks4_of_mem_incidentPlaqs4 he_inc).1
              simp only [parallelSatellites4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_insert, Finset.mem_singleton] at ha4
              rcases ha4 with ⟨ν, ⟨_, hν3⟩, rfl | rfl⟩
              · simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at he_in
                rcases he_in with h | h | h | h
                · exact stepSite4_ne_self hL hT e₀.1 ν (congrArg Prod.fst h).symm
                · exact hsp (congrArg Prod.snd h)
                · have hstep := congrArg (fun z => backSite4 z 3) (congrArg Prod.fst h)
                  rw [backSite4_stepSite4] at hstep
                  exact (shift_ne_of_dir_ne hL hT e₀.1 hν3).2.1 hstep.symm
                · exact hsp (congrArg Prod.snd h)
              · simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at he_in
                rcases he_in with h | h | h | h
                · exact backSite4_ne_self hL hT e₀.1 ν (congrArg Prod.fst h).symm
                · exact hsp (congrArg Prod.snd h)
                · have hstep := congrArg (fun z => backSite4 z 3) (congrArg Prod.fst h)
                  rw [backSite4_stepSite4] at hstep
                  exact (shift_ne_of_dir_ne hL hT e₀.1 hν3).2.2.2 hstep.symm
                · exact hsp (congrArg Prod.snd h)
          · refine ⟨⟨?_, ?_⟩, rfl⟩
            · simp only [incidentPlaqs4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨3, ha_sp.symm, Or.inr (by simp [ha_lt3])⟩
            · intro he_inc
              have he_in := (mem_plaqLinks4_of_mem_incidentPlaqs4 he_inc).1
              simp only [parallelSatellites4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_insert, Finset.mem_singleton] at ha4
              rcases ha4 with ⟨ν, ⟨_, hν3⟩, rfl | rfl⟩
              · simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton,
                  stepSite4_backSite4] at he_in
                rcases he_in with h | h | h | h
                · have hstep := congrArg (fun z => stepSite4 z 3) (congrArg Prod.fst h)
                  rw [stepSite4_backSite4] at hstep
                  exact (shift_ne_of_dir_ne hL hT e₀.1 hν3).1 hstep.symm
                · exact hsp (congrArg Prod.snd h)
                · exact stepSite4_ne_self hL hT e₀.1 ν (congrArg Prod.fst h).symm
                · exact hsp (congrArg Prod.snd h)
              · simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton,
                  stepSite4_backSite4] at he_in
                rcases he_in with h | h | h | h
                · have hstep := congrArg (fun z => stepSite4 z 3) (congrArg Prod.fst h)
                  rw [stepSite4_backSite4] at hstep
                  exact (shift_ne_of_dir_ne hL hT e₀.1 hν3).2.2.1 hstep.symm
                · exact hsp (congrArg Prod.snd h)
                · exact backSite4_ne_self hL hT e₀.1 ν (congrArg Prod.fst h).symm
                · exact hsp (congrArg Prod.snd h)
      have htemp_card : ((incidentPlaqs4 a \ incidentPlaqs4 e₀).filter (fun qp => qp.2.2 = 3)).card = 2 := by
        rw [htemp_set, Finset.card_pair]
        intro h; exact backSite4_ne_self hL hT a.1 3 (congrArg Prod.fst h).symm
      have htot5 : (incidentPlaqs4 a \ incidentPlaqs4 e₀).card = 5 := (hsat a ha6).2
      have hspat_card : ((incidentPlaqs4 a \ incidentPlaqs4 e₀).filter (fun qp => ¬ qp.2.2 = 3)).card = 3 := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := incidentPlaqs4 a \ incidentPlaqs4 e₀) (p := fun qp => qp.2.2 = 3)
        omega
      rw [← Finset.sum_filter_add_sum_filter_not (incidentPlaqs4 a \ incidentPlaqs4 e₀)
        (fun qp => qp.2.2 = 3)]
      have hs1 : (∑ qp ∈ (incidentPlaqs4 a \ incidentPlaqs4 e₀).filter (fun qp => qp.2.2 = 3),
          if qp.2.2 = 3 then (1 : ℕ) else 3) = 2 := by
        rw [Finset.sum_congr rfl fun qp hqp => ite_eq_left (Finset.mem_filter.mp hqp).2,
          Finset.sum_const, smul_eq_mul, htemp_card]
      have hs2 : (∑ qp ∈ (incidentPlaqs4 a \ incidentPlaqs4 e₀).filter (fun qp => ¬ qp.2.2 = 3),
          if qp.2.2 = 3 then (1 : ℕ) else 3) = 9 := by
        rw [Finset.sum_congr rfl fun qp hqp => ite_eq_right (Finset.mem_filter.mp hqp).2,
          Finset.sum_const, smul_eq_mul, hspat_card]
      rw [hs1, hs2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hcard4]
  · -- (3) Shared-plaquette dynamical side-link incidences across the 4 satellites = 8 (4 × 2)
    have hinner : ∀ a ∈ parallelSatellites4 e₀,
        (∑ qp ∈ (incidentPlaqs4 a ∩ incidentPlaqs4 e₀),
          ((plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {e₀, a}).filter fun f => f.2 ≠ 3).card) = 2 := by
      intro a ha4
      have ha6 := hsub46 ha4
      have hne_ea : e₀ ≠ a := fun h => hnot4 (h ▸ ha4)
      have ha_sp : a.2 ≠ 3 := by
        simp only [parallelSatellites4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton] at ha4
        rcases ha4 with ⟨_, _, rfl | rfl⟩ <;> exact hsp
      have hterm : ∀ qp ∈ (incidentPlaqs4 a ∩ incidentPlaqs4 e₀),
          ((plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {e₀, a}).filter fun f => f.2 ≠ 3).card = 2 := by
        intro qp hqp
        obtain ⟨ha_inc, he_inc⟩ := Finset.mem_inter.mp hqp
        obtain ⟨ha_in, hp⟩ := mem_plaqLinks4_of_mem_incidentPlaqs4 ha_inc
        obtain ⟨he_in, _⟩ := mem_plaqLinks4_of_mem_incidentPlaqs4 he_inc
        have hlt : qp.2.1 < qp.2.2 := (Finset.mem_filter.mp hp).2
        have hnot3 : qp.2.2 ≠ 3 := by
          intro h3
          have he_mem : e₀ = (qp.1, qp.2.1) ∨ e₀ = (stepSite4 qp.1 3, qp.2.1) := by
            simp only [plaqLinks4, h3, Finset.mem_insert, Finset.mem_singleton] at he_in
            rcases he_in with h | h | h | h
            · exact Or.inl h
            · exact absurd (congrArg Prod.snd h) hsp
            · exact Or.inr h
            · exact absurd (congrArg Prod.snd h) hsp
          have ha_mem : a = (qp.1, qp.2.1) ∨ a = (stepSite4 qp.1 3, qp.2.1) := by
            simp only [plaqLinks4, h3, Finset.mem_insert, Finset.mem_singleton] at ha_in
            rcases ha_in with h | h | h | h
            · exact Or.inl h
            · exact absurd (congrArg Prod.snd h) ha_sp
            · exact Or.inr h
            · exact absurd (congrArg Prod.snd h) ha_sp
          have htime_eq : a.1.2.2.2 = e₀.1.2.2.2 := by
            simp only [parallelSatellites4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton] at ha4
            rcases ha4 with ⟨ν, ⟨_, hν3⟩, rfl | rfl⟩ <;> fin_cases ν <;>
              first | exact absurd rfl hν3 | simp [stepSite4, backSite4]
          rcases he_mem with he1 | he2 <;> rcases ha_mem with ha1 | ha2
          · exact hne_ea (he1.trans ha1.symm)
          · have : a.1.2.2.2 = finSuccMod e₀.1.2.2.2 := by
              rw [ha2, he1]; rfl
            exact finSuccMod_ne_self (by omega) e₀.1.2.2.2 (this.symm.trans htime_eq)
          · have : e₀.1.2.2.2 = finSuccMod a.1.2.2.2 := by
              rw [he2, ha1]; rfl
            exact finSuccMod_ne_self (by omega) a.1.2.2.2 (this.symm.trans htime_eq.symm)
          · exact hne_ea (he2.trans ha2.symm)
        rw [hfil_sdiff, Finset.card_sdiff]
        have hsub : ({e₀, a} : Finset (Link4 L T)) ⊆
            (plaqLinks4 qp.1 qp.2.1 qp.2.2).filter (fun f => f.2 ≠ 3) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨he_in, hsp⟩
          · exact Finset.mem_filter.mpr ⟨ha_in, ha_sp⟩
        rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair hne_ea,
          hplaq_spat_card qp.1 qp.2.1 qp.2.2 hlt, ite_eq_right hnot3]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, (hsat a ha6).1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hcard4]
  · -- (4) Temporal range |Δt| ≤ 1 (every link in block5Links lies in the SAME time slice as e₀!)
    intro b hb qp hqp f hf
    obtain ⟨hb_in, hp⟩ := mem_plaqLinks4_of_mem_incidentPlaqs4 hqp
    have hne : qp.2.1 ≠ qp.2.2 := ne_of_lt (Finset.mem_filter.mp hp).2
    have ht_fb : torusDist f.1.2.2.2 b.1.2.2.2 ≤ 1 :=
      (torusDist_time_le_siteDist4 f.1 b.1).trans (siteDist4_le_one_of_mem_plaqLinks4 hne hf hb_in)
    have ht_be : b.1.2.2.2 = e₀.1.2.2.2 := by
      unfold block5Links at hb
      rcases Finset.mem_insert.mp hb with rfl | hsatb
      · rfl
      · simp only [parallelSatellites4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton] at hsatb
        rcases hsatb with ⟨ν, ⟨_, hν3⟩, rfl | rfl⟩ <;> fin_cases ν <;>
          first | exact absurd rfl hν3 | simp [stepSite4, backSite4]
    rwa [← ht_be]

/-- Every link in `block7Links e₀` shares the orientation `e₀.2`. -/
private lemma block7Links_snd_eq {L T : ℕ} [NeZero L] [NeZero T]
    {e₀ b : Link4 L T} (hb : b ∈ block7Links e₀) : b.2 = e₀.2 := by
  unfold block7Links at hb
  rcases Finset.mem_insert.mp hb with rfl | hsat
  · rfl
  · simp only [parallelSatellites6, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton] at hsat
    rcases hsat with ⟨_, _, rfl | rfl⟩ <;> rfl

/-- In any valid plaquette `(z, (α, β))` (`α < β`), if two distinct links `e₀ ≠ a` of the SAME
orientation `e₀.2 = a.2` lie in `plaqLinks4 z α β`, then every remaining link
`f ∈ plaqLinks4 z α β \ {e₀, a}` has orientation `f.2 ≠ e₀.2`. -/
private lemma plaqLinks4_side_orient_ne {L T : ℕ} [NeZero L] [NeZero T]
    {z : Site4 L T} {α β : Fin 4} (hlt : α < β)
    {e₀ a f : Link4 L T} (hne : e₀ ≠ a) (hor : a.2 = e₀.2)
    (he₀ : e₀ ∈ plaqLinks4 z α β) (ha : a ∈ plaqLinks4 z α β)
    (hf : f ∈ plaqLinks4 z α β \ {e₀, a}) : f.2 ≠ e₀.2 := by
  have hαβ : α ≠ β := ne_of_lt hlt
  obtain ⟨hf_in, hf_not⟩ := Finset.mem_sdiff.mp hf
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf_not
  simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at he₀ ha hf_in
  rcases he₀ with rfl | rfl | rfl | rfl <;>
    rcases ha with ha | ha | ha | ha <;>
    rcases hf_in with rfl | rfl | rfl | rfl
  all_goals
    first
    | exact absurd ha.symm hne
    | exact absurd rfl hf_not.1
    | exact absurd ha.symm hf_not.2
    | exact hαβ
    | exact hαβ.symm
    | (rw [ha] at hor; exact absurd hor hαβ)
    | (rw [ha] at hor; exact absurd hor hαβ.symm)

/-- **Block-7 Boundary Disjointness (`block7_boundary_disjoint_from_block`)**:
On any 4D torus `Link4 L T` (`4 ≤ L, 4 ≤ T`), EVERY exterior-plaquette link of a parallel satellite
and EVERY shared-plaquette side link lies strictly OUTSIDE `block7Links e₀` (zero self-coupling or
hidden interior double-counting!). -/
theorem block7_boundary_disjoint_from_block {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 4 ≤ L) (hT : 4 ≤ T) (e₀ : Link4 L T) :
    (∀ a ∈ parallelSatellites6 e₀, ∀ qp ∈ (incidentPlaqs4 a \ incidentPlaqs4 e₀),
      ∀ f ∈ (plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {a}), f ∉ block7Links e₀) ∧
    (∀ a ∈ parallelSatellites6 e₀, ∀ qp ∈ (incidentPlaqs4 a ∩ incidentPlaqs4 e₀),
      ∀ f ∈ (plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {e₀, a}), f ∉ block7Links e₀) := by
  have hnonint := parallelSatellites6_pairwise_noninteracting hL hT e₀
  have hnot := (card_parallelSatellites6 hL hT e₀).2.1
  constructor
  · intro a ha qp hqp f hf hfb
    obtain ⟨hqa, hqe_not⟩ := Finset.mem_sdiff.mp hqp
    obtain ⟨hf_in, hfa⟩ := Finset.mem_sdiff.mp hf
    have hfa_ne : f ≠ a := by simpa [Finset.mem_singleton] using hfa
    have hp := (mem_plaqLinks4_of_mem_incidentPlaqs4 hqa).2
    have hqf : qp ∈ incidentPlaqs4 f := mem_incidentPlaqs4_of_mem_plaqLinks4 hp hf_in
    unfold block7Links at hfb
    rcases Finset.mem_insert.mp hfb with rfl | hfsat
    · exact hqe_not hqf
    · exact Finset.disjoint_left.mp (hnonint a ha f hfsat hfa_ne.symm) hqa hqf
  · intro a ha qp hqp f hf hfb
    obtain ⟨hqa, hqe⟩ := Finset.mem_inter.mp hqp
    obtain ⟨ha_in, hp⟩ := mem_plaqLinks4_of_mem_incidentPlaqs4 hqa
    obtain ⟨he_in, _⟩ := mem_plaqLinks4_of_mem_incidentPlaqs4 hqe
    have hlt : qp.2.1 < qp.2.2 := (Finset.mem_filter.mp hp).2
    have hne : e₀ ≠ a := fun h => hnot (h ▸ ha)
    have hor : a.2 = e₀.2 := block7Links_snd_eq (Finset.mem_insert_of_mem ha)
    have hne_or := plaqLinks4_side_orient_ne hlt hne hor he_in ha_in hf
    exact hne_or (block7Links_snd_eq hfb)

/-- **Block-5 Temporal-Gauge Boundary Disjointness (`block5_boundary_disjoint_from_block`)**:
For any spatial link `e₀` (`e₀.2 ≠ 3`) on `Link4 L T` (`4 ≤ L, 4 ≤ T`), EVERY direct unblocked
spatial link, exterior dynamical link, and shared-plaquette side link lies strictly OUTSIDE
`block5Links e₀`. -/
theorem block5_boundary_disjoint_from_block {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 4 ≤ L) (hT : 4 ≤ T) {e₀ : Link4 L T} (_hsp : e₀.2 ≠ 3) :
    (∀ qp ∈ (incidentPlaqs4 e₀ \ (parallelSatellites4 e₀).biUnion incidentPlaqs4),
      ∀ f ∈ ((plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {e₀}).filter fun g => g.2 ≠ 3), f ∉ block5Links e₀) ∧
    (∀ a ∈ parallelSatellites4 e₀, ∀ qp ∈ (incidentPlaqs4 a \ incidentPlaqs4 e₀),
      ∀ f ∈ ((plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {a}).filter fun g => g.2 ≠ 3), f ∉ block5Links e₀) ∧
    (∀ a ∈ parallelSatellites4 e₀, ∀ qp ∈ (incidentPlaqs4 a ∩ incidentPlaqs4 e₀),
      ∀ f ∈ ((plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {e₀, a}).filter fun g => g.2 ≠ 3), f ∉ block5Links e₀) := by
  have hsub46 : parallelSatellites4 e₀ ⊆ parallelSatellites6 e₀ := by
    intro a ha
    simp only [parallelSatellites4, parallelSatellites6, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and] at ha ⊢
    rcases ha with ⟨ν, ⟨h1, _⟩, hmem⟩
    exact ⟨ν, h1, hmem⟩
  have hsub57 : block5Links e₀ ⊆ block7Links e₀ :=
    Finset.insert_subset_insert e₀ hsub46
  have hdisj7 := block7_boundary_disjoint_from_block hL hT e₀
  refine ⟨?_, ?_, ?_⟩
  · intro qp hqp f hf hfb
    obtain ⟨hqe, hqnot⟩ := Finset.mem_sdiff.mp hqp
    have hf_sd := (Finset.mem_filter.mp hf).1
    obtain ⟨hf_in, hfe⟩ := Finset.mem_sdiff.mp hf_sd
    have hfe_ne : f ≠ e₀ := by simpa [Finset.mem_singleton] using hfe
    have hp := (mem_plaqLinks4_of_mem_incidentPlaqs4 hqe).2
    have hqf : qp ∈ incidentPlaqs4 f := mem_incidentPlaqs4_of_mem_plaqLinks4 hp hf_in
    unfold block5Links at hfb
    rcases Finset.mem_insert.mp hfb with rfl | hfsat
    · exact hfe_ne rfl
    · exact hqnot (Finset.mem_biUnion.mpr ⟨f, hfsat, hqf⟩)
  · intro a ha4 qp hqp f hf hfb
    exact hdisj7.1 a (hsub46 ha4) qp hqp f (Finset.mem_filter.mp hf).1 (hsub57 hfb)
  · intro a ha4 qp hqp f hf hfb
    exact hdisj7.2 a (hsub46 ha4) qp hqp f (Finset.mem_filter.mp hf).1 (hsub57 hfb)

end Lattice4DBlockCombinatorics

/-! ## 6. Abstract Block-DLR Exponential Decay, 4D `SU(2)` Instantiations & Gate-1 `U(1)` Contrast -/

section BlockDLRExponentialDecay

/-- Distance from an index `e : E` to a nonempty finset `B : Finset E`. -/
def distToFinset {E : Type*} (dist : E → E → ℕ) (B : Finset E) (hB : B.Nonempty) (e : E) : ℕ :=
  B.inf' hB fun b => dist e b

lemma distToFinset_triangle {E : Type*} {dist : E → E → ℕ}
    (htri : ∀ e f g, dist e g ≤ dist e f + dist f g)
    (B : Finset E) (hB : B.Nonempty) (e f : E) :
    distToFinset dist B hB e ≤ dist e f + distToFinset dist B hB f := by
  obtain ⟨b, hb, hbf⟩ := Finset.exists_mem_eq_inf' hB (fun b => dist f b)
  have h1 : distToFinset dist B hB e ≤ dist e b := Finset.inf'_le _ hb
  have h2 : dist e b ≤ dist e f + dist f b := htri e f b
  have h3 : distToFinset dist B hB f = dist f b := hbf
  omega

/-- **Abstract Multi-Link Block-DLR Exponential Decay Theorem (`block_dlr_exponential_decay`)**:
For ANY finite index set `E` with triangle-inequality distance `dist : E → E → ℕ`, block radius
`R ≥ 1`, contraction factor `0 ≤ γ < 1`, and per-link block sensitivity matrix `C_blk e f ≥ 0`
supported on `dist e f ≤ R` with row sums `∑ f, C_blk e f ≤ γ`:
ANY nonnegative profile `Δ : E → ℝ` bounded by `D_max` satisfying
`∀ e, distToFinset dist B hB e > 0 → Δ e ≤ ∑ f, C_blk e f * Δ f`
obeys:
1. `∀ e, Δ e ≤ D_max * γ ^ (distToFinset dist B hB e / R)`;
2. Whenever `0 < γ`, strict exponential decay with rate `Real.log (1 / γ) / R > 0`:
   `∀ e, Δ e ≤ (D_max / γ) * Real.exp (-(Real.log (1 / γ) / (R : ℝ)) * (distToFinset dist B hB e : ℝ))`. -/
theorem block_dlr_exponential_decay {E : Type*} [Fintype E]
    (dist : E → E → ℕ) (htri : ∀ e f g, dist e g ≤ dist e f + dist f g)
    (B : Finset E) (hB : B.Nonempty)
    {R : ℕ} (hR : 1 ≤ R)
    {γ D_max : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hD_nn : 0 ≤ D_max)
    (C_blk : E → E → ℝ) (hC_nn : ∀ e f, 0 ≤ C_blk e f)
    (hC_supp : ∀ e f, R < dist e f → C_blk e f = 0)
    (hC_row : ∀ e, ∑ f : E, C_blk e f ≤ γ)
    (Δ : E → ℝ) (_hΔ_nn : ∀ e, 0 ≤ Δ e) (hΔ_bd : ∀ e, Δ e ≤ D_max)
    (hDLR : ∀ e, 0 < distToFinset dist B hB e → Δ e ≤ ∑ f : E, C_blk e f * Δ f) :
    (∀ e : E, Δ e ≤ D_max * γ ^ (distToFinset dist B hB e / R)) ∧
    (0 < γ →
      0 < Real.log (1 / γ) / (R : ℝ) ∧
      ∀ e : E, Δ e ≤ (D_max / γ) *
        Real.exp (-(Real.log (1 / γ) / (R : ℝ)) * (distToFinset dist B hB e : ℝ))) := by
  have hind : ∀ n : ℕ, ∀ e : E, n * R ≤ distToFinset dist B hB e → Δ e ≤ D_max * γ ^ n := by
    intro n
    induction n with
    | zero =>
      intro e _
      simpa using hΔ_bd e
    | succ n ih =>
      intro e he
      have hpos : 0 < distToFinset dist B hB e := by
        have : 1 ≤ (n + 1) * R := by nlinarith
        omega
      have hterm : ∀ f : E, C_blk e f * Δ f ≤ C_blk e f * (D_max * γ ^ n) := by
        intro f
        by_cases hdist : R < dist e f
        · rw [hC_supp e f hdist, zero_mul, zero_mul]
        · have hdf : dist e f ≤ R := Nat.not_lt.mp hdist
          have htri_ef := distToFinset_triangle htri B hB e f
          have hf_ge : n * R ≤ distToFinset dist B hB f := by
            have : (n + 1) * R = n * R + R := by ring
            omega
          exact mul_le_mul_of_nonneg_left (ih f hf_ge) (hC_nn e f)
      calc Δ e
          ≤ ∑ f : E, C_blk e f * Δ f := hDLR e hpos
        _ ≤ ∑ f : E, C_blk e f * (D_max * γ ^ n) := Finset.sum_le_sum fun f _ => hterm f
        _ = (∑ f : E, C_blk e f) * (D_max * γ ^ n) := (Finset.sum_mul _ _ _).symm
        _ ≤ γ * (D_max * γ ^ n) :=
            mul_le_mul_of_nonneg_right (hC_row e) (mul_nonneg hD_nn (pow_nonneg hγ0 n))
        _ = D_max * γ ^ (n + 1) := by rw [pow_succ']; ring
  have hpow_bd : ∀ e : E, Δ e ≤ D_max * γ ^ (distToFinset dist B hB e / R) := fun e =>
    hind (distToFinset dist B hB e / R) e (Nat.div_mul_le_self _ R)
  refine ⟨hpow_bd, fun hγ_pos => ?_⟩
  have hlog_pos : 0 < Real.log (1 / γ) := Real.log_pos ((one_lt_div hγ_pos).mpr hγ1)
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨div_pos hlog_pos hR_pos, fun e => ?_⟩
  set d : ℕ := distToFinset dist B hB e
  have hdiv_lt : d < (d / R + 1) * R := by
    have := Nat.div_add_mod d R
    have := Nat.mod_lt d (by omega : 0 < R)
    nlinarith
  have hdiv_real : (d : ℝ) / (R : ℝ) - 1 ≤ ((d / R : ℕ) : ℝ) := by
    have hlt_r : (d : ℝ) < (((d / R : ℕ) : ℝ) + 1) * (R : ℝ) := by exact_mod_cast hdiv_lt
    have hdiv_r : (d : ℝ) / (R : ℝ) < ((d / R : ℕ) : ℝ) + 1 := (div_lt_iff₀ hR_pos).mpr hlt_r
    linarith
  have hγ_exp : γ ^ (d / R) = Real.exp (-(Real.log (1 / γ)) * ((d / R : ℕ) : ℝ)) := by
    have h1 : γ = Real.exp (-(Real.log (1 / γ))) := by
      rw [Real.exp_neg, Real.exp_log (div_pos one_pos hγ_pos), one_div, inv_inv]
    conv_lhs => rw [h1, ← Real.exp_natCast_mul]
    congr 1; ring
  have hexp_le : γ ^ (d / R) ≤
      (1 / γ) * Real.exp (-(Real.log (1 / γ) / (R : ℝ)) * (d : ℝ)) := by
    rw [hγ_exp]
    have h1 : (1 / γ) * Real.exp (-(Real.log (1 / γ) / (R : ℝ)) * (d : ℝ)) =
        Real.exp (-(Real.log (1 / γ)) * ((d : ℝ) / (R : ℝ) - 1)) := by
      have hinv : 1 / γ = Real.exp (Real.log (1 / γ)) := (Real.exp_log (div_pos one_pos hγ_pos)).symm
      calc (1 / γ) * Real.exp (-(Real.log (1 / γ) / (R : ℝ)) * (d : ℝ))
          = Real.exp (Real.log (1 / γ)) * Real.exp (-(Real.log (1 / γ) / (R : ℝ)) * (d : ℝ)) := by
            rw [← hinv]
        _ = Real.exp (Real.log (1 / γ) + -(Real.log (1 / γ) / (R : ℝ)) * (d : ℝ)) := by
            rw [← Real.exp_add]
        _ = Real.exp (-(Real.log (1 / γ)) * ((d : ℝ) / (R : ℝ) - 1)) := by
            congr 1; field_simp [hR_pos.ne']; ring
    rw [h1]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc Δ e
      ≤ D_max * γ ^ (d / R) := hpow_bd e
    _ ≤ D_max * ((1 / γ) * Real.exp (-(Real.log (1 / γ) / (R : ℝ)) * (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_le hD_nn
    _ = (D_max / γ) * Real.exp (-(Real.log (1 / γ) / (R : ℝ)) * (d : ℝ)) := by ring

/-- **Instantiation 1 — Isotropic 4D `SU(2)` 7-Link Parallel-Neighbor Exponential Decay
(`0 < β ≤ 31/100 = 0.310`, `R = 2`, ZERO GAUGE FIXING!)**:
Beats single-link temporal-gauge `2/7` unconditionally with ZERO gauge fixing on every 4D torus
`Link4 L T` (`4 ≤ L, 4 ≤ T`)! -/
theorem isotropic_4d_su2_block7_exponential_decay {L T : ℕ} [NeZero L] [NeZero T]
    (_hL : 4 ≤ L) (_hT : 4 ≤ T)
    {β D_max : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 31 / 100) (hD_nn : 0 ≤ D_max)
    (B : Finset (Link4 L T)) (hB : B.Nonempty)
    (C_blk : Link4 L T → Link4 L T → ℝ) (hC_nn : ∀ e f, 0 ≤ C_blk e f)
    (hC_supp : ∀ e f, 2 < torusDist e.1.2.2.2 f.1.2.2.2 → C_blk e f = 0)
    (hC_row : ∀ e, ∑ f : Link4 L T, C_blk e f ≤ su2Block7Contraction β)
    (Δ : Link4 L T → ℝ) (hΔ_nn : ∀ e, 0 ≤ Δ e) (hΔ_bd : ∀ e, Δ e ≤ D_max)
    (hDLR : ∀ e, 0 < distToFinset (fun u v => torusDist u.1.2.2.2 v.1.2.2.2) B hB e →
      Δ e ≤ ∑ f : Link4 L T, C_blk e f * Δ f) :
    0 < Real.log (1 / su2Block7Contraction β) / 2 ∧
    (∀ e : Link4 L T, Δ e ≤ D_max * (su2Block7Contraction β) ^
      (distToFinset (fun u v => torusDist u.1.2.2.2 v.1.2.2.2) B hB e / 2)) ∧
    (∀ e : Link4 L T, Δ e ≤ (D_max / su2Block7Contraction β) *
      Real.exp (-(Real.log (1 / su2Block7Contraction β) / 2) *
        (distToFinset (fun u v => torusDist u.1.2.2.2 v.1.2.2.2) B hB e : ℝ))) := by
  have hγ_pos := su2Block7Contraction_pos hβ0
  have hγ_lt := su2Block7Contraction_lt_one_at_31_100 hβ0 hβ1
  have hdec := block_dlr_exponential_decay
    (fun u v : Link4 L T => torusDist u.1.2.2.2 v.1.2.2.2)
    (fun u v w => torusDist_triangle u.1.2.2.2 v.1.2.2.2 w.1.2.2.2)
    B hB (R := 2) (by norm_num) hγ_pos.le hγ_lt hD_nn C_blk hC_nn hC_supp hC_row Δ hΔ_nn hΔ_bd hDLR
  obtain ⟨hrate, hexp⟩ := hdec.2 hγ_pos
  exact ⟨by simpa using hrate, hdec.1, by simpa using hexp⟩

/-- Spatial links on `Link4 L T` (dynamical links in temporal gauge `U_t = 1`). -/
abbrev SpatialLink4 (L T : ℕ) := {e : Link4 L T // e.2 ≠ 3}

/-- **Instantiation 2 — Temporal-Gauge 4D `SU(2)` 5-Link Spatial Cross Exponential Decay
(`0 < β ≤ 73/200 = 0.365`, `R = 1`)**:
Pushes unconditional temporal-gauge exponential decay `+27.8%` past `2/7` on every 4D torus
`Link4 L T` (`4 ≤ L, 4 ≤ T`) with exact unit temporal radius `R = 1`! -/
theorem temporal_gauge_4d_su2_block5_exponential_decay {L T : ℕ} [NeZero L] [NeZero T]
    (_hL : 4 ≤ L) (_hT : 4 ≤ T)
    {β D_max : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 73 / 200) (hD_nn : 0 ≤ D_max)
    (B : Finset (SpatialLink4 L T)) (hB : B.Nonempty)
    (C_blk : SpatialLink4 L T → SpatialLink4 L T → ℝ) (hC_nn : ∀ e f, 0 ≤ C_blk e f)
    (hC_supp : ∀ e f, 1 < torusDist e.1.1.2.2.2 f.1.1.2.2.2 → C_blk e f = 0)
    (hC_row : ∀ e, ∑ f : SpatialLink4 L T, C_blk e f ≤ su2Block5Contraction β)
    (Δ : SpatialLink4 L T → ℝ) (hΔ_nn : ∀ e, 0 ≤ Δ e) (hΔ_bd : ∀ e, Δ e ≤ D_max)
    (hDLR : ∀ e, 0 < distToFinset (fun u v => torusDist u.1.1.2.2.2 v.1.1.2.2.2) B hB e →
      Δ e ≤ ∑ f : SpatialLink4 L T, C_blk e f * Δ f) :
    0 < Real.log (1 / su2Block5Contraction β) ∧
    (∀ e : SpatialLink4 L T, Δ e ≤ D_max * (su2Block5Contraction β) ^
      (distToFinset (fun u v => torusDist u.1.1.2.2.2 v.1.1.2.2.2) B hB e)) ∧
    (∀ e : SpatialLink4 L T, Δ e ≤ (D_max / su2Block5Contraction β) *
      Real.exp (-(Real.log (1 / su2Block5Contraction β)) *
        (distToFinset (fun u v => torusDist u.1.1.2.2.2 v.1.1.2.2.2) B hB e : ℝ))) := by
  have hγ_pos := su2Block5Contraction_pos hβ0
  have hγ_lt := su2Block5Contraction_lt_one_at_73_200 hβ0 hβ1
  have hdec := block_dlr_exponential_decay
    (fun u v : SpatialLink4 L T => torusDist u.1.1.2.2.2 v.1.1.2.2.2)
    (fun u v w => torusDist_triangle u.1.1.2.2.2 v.1.1.2.2.2 w.1.1.2.2.2)
    B hB (R := 1) (by norm_num) hγ_pos.le hγ_lt hD_nn C_blk hC_nn hC_supp hC_row Δ hΔ_nn hΔ_bd hDLR
  obtain ⟨hrate, hexp⟩ := hdec.2 hγ_pos
  exact ⟨by simpa using hrate, by simpa using hdec.1, by simpa using hexp⟩

/-! ### Concrete Literal-4D Incidence-Weighted Block Sensitivity Matrices & End-to-End Decay -/

/-- Per-incidence analytic straight-chord sensitivity weights for exterior staple links,
shared-plaquette side links, and direct unblocked temporal-plaquette links. -/
def su2ExtIncWeight (n_nbr β : ℝ) : ℝ :=
  (β ^ 2 / 4) * su2PerturbedCW1 n_nbr β + su2ChordRem1 β / Real.sqrt (su2LamHS n_nbr β)

def su2SideIncWeight (n_nbr β : ℝ) : ℝ :=
  (β * (5 * β / (1 + Real.sqrt (9 + 25 * β ^ 2)))) * su2PerturbedCW1 n_nbr β +
    su2ChordRem2 β / Real.sqrt (su2LamHS n_nbr β)

def su2DirectIncWeight (n_nbr β : ℝ) : ℝ :=
  β * su2PerturbedCW1 n_nbr β

/-- Literal 4D plaquette-incidence multiplicities for the 7-link isotropic parallel-neighbor block. -/
def block7ExtMult {L T : ℕ} [NeZero L] [NeZero T] (e₀ f : Link4 L T) : ℕ :=
  ∑ a ∈ parallelSatellites6 e₀,
    ∑ qp ∈ (incidentPlaqs4 a \ incidentPlaqs4 e₀),
      if f ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {a} then 1 else 0

def block7SideMult {L T : ℕ} [NeZero L] [NeZero T] (e₀ f : Link4 L T) : ℕ :=
  ∑ a ∈ parallelSatellites6 e₀,
    ∑ qp ∈ (incidentPlaqs4 a ∩ incidentPlaqs4 e₀),
      if f ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {e₀, a} then 1 else 0

/-- Concrete 4D isotropic 7-link parallel-neighbor block sensitivity matrix on `Link4 L T`,
constructed literally from the 4D plaquette-incidence multiplicities and analytic chordal weights. -/
def su2Block7Matrix {L T : ℕ} [NeZero L] [NeZero T] (β : ℝ) (e₀ f : Link4 L T) : ℝ :=
  (block7ExtMult e₀ f : ℝ) * su2ExtIncWeight 6 β +
  (block7SideMult e₀ f : ℝ) * su2SideIncWeight 6 β

/-- Literal 4D plaquette-incidence multiplicities for the 5-link temporal-gauge spatial cross block. -/
def block5DirectMult {L T : ℕ} [NeZero L] [NeZero T] (e₀ f : SpatialLink4 L T) : ℕ :=
  ∑ qp ∈ (incidentPlaqs4 e₀.1 \ (parallelSatellites4 e₀.1).biUnion incidentPlaqs4),
    if f.1 ∈ (plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {e₀.1}).filter (fun g => g.2 ≠ 3) then 1 else 0

def block5ExtMult {L T : ℕ} [NeZero L] [NeZero T] (e₀ f : SpatialLink4 L T) : ℕ :=
  ∑ a ∈ parallelSatellites4 e₀.1,
    ∑ qp ∈ (incidentPlaqs4 a \ incidentPlaqs4 e₀.1),
      if f.1 ∈ (plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {a}).filter (fun g => g.2 ≠ 3) then 1 else 0

def block5SideMult {L T : ℕ} [NeZero L] [NeZero T] (e₀ f : SpatialLink4 L T) : ℕ :=
  ∑ a ∈ parallelSatellites4 e₀.1,
    ∑ qp ∈ (incidentPlaqs4 a ∩ incidentPlaqs4 e₀.1),
      if f.1 ∈ (plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {e₀.1, a}).filter (fun g => g.2 ≠ 3) then 1 else 0

/-- Concrete 4D temporal-gauge 5-link spatial cross sensitivity matrix on `SpatialLink4 L T`. -/
def su2Block5Matrix {L T : ℕ} [NeZero L] [NeZero T] (β : ℝ) (e₀ f : SpatialLink4 L T) : ℝ :=
  (block5DirectMult e₀ f : ℝ) * su2DirectIncWeight 4 β +
  (block5ExtMult e₀ f : ℝ) * su2ExtIncWeight 4 β +
  (block5SideMult e₀ f : ℝ) * su2SideIncWeight 4 β

private lemma su2ExtIncWeight_nonneg {n β : ℝ} (hn : 0 ≤ n) (_hβ : 0 ≤ β) :
    0 ≤ su2ExtIncWeight n β := by
  unfold su2ExtIncWeight su2PerturbedCW1 su2EpsR su2OscR su2ChordRem1 su2LamHS
  have : 0 ≤ Real.exp (n * (25 / 96) * β ^ 4) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  positivity

private lemma su2SideIncWeight_nonneg {n β : ℝ} (hn : 0 ≤ n) (hβ : 0 ≤ β) :
    0 ≤ su2SideIncWeight n β := by
  unfold su2SideIncWeight su2PerturbedCW1 su2EpsR su2OscR su2ChordRem2 su2LamHS
  have : 0 ≤ Real.exp (n * (25 / 96) * β ^ 4) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  positivity

private lemma su2DirectIncWeight_nonneg {n β : ℝ} (hn : 0 ≤ n) (hβ : 0 ≤ β) :
    0 ≤ su2DirectIncWeight n β := by
  unfold su2DirectIncWeight su2PerturbedCW1 su2EpsR su2OscR
  have : 0 ≤ Real.exp (n * (25 / 96) * β ^ 4) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  positivity

private lemma sum_indicator_eq_card {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    (∑ f : α, if f ∈ s then (1 : ℕ) else 0) = s.card := by
  simp

private lemma sum_spatial_indicator_eq_card {L T : ℕ} [NeZero L] [NeZero T]
    (s : Finset (Link4 L T)) (hs : ∀ g ∈ s, g.2 ≠ 3) :
    (∑ f : SpatialLink4 L T, if f.1 ∈ s then (1 : ℕ) else 0) = s.card := by
  rw [Finset.sum_boole]
  change (Finset.univ.filter fun f : SpatialLink4 L T => f.1 ∈ s).card = s.card
  refine Finset.card_bij (fun f _ => f.1) ?_ ?_ ?_
  · intro f hf; exact (Finset.mem_filter.mp hf).2
  · intro f₁ _ f₂ _ h; exact Subtype.ext h
  · intro g hg; exact ⟨⟨g, hs g hg⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, rfl⟩

/-- **Exact Properties of the Concrete 4D Isotropic 7-Link Sensitivity Matrix**:
Genuinely derives nonnegativity, strict block-interior exclusion (`f ∈ block7Links e₀ → C = 0`),
exact `|Δt| ≤ 2` support, and EXACT row sum `∑ f, su2Block7Matrix β e₀ f = su2Block7Contraction β`
from `block7_exact_combinatorics` and `block7_boundary_disjoint_from_block` (`4 ≤ L, 4 ≤ T`)! -/
theorem su2Block7Matrix_props {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 4 ≤ L) (hT : 4 ≤ T) {β : ℝ} (hβ : 0 ≤ β) :
    (∀ e₀ f : Link4 L T, 0 ≤ su2Block7Matrix β e₀ f) ∧
    (∀ e₀ f : Link4 L T, f ∈ block7Links e₀ → su2Block7Matrix β e₀ f = 0) ∧
    (∀ e₀ f : Link4 L T, 2 < torusDist e₀.1.2.2.2 f.1.2.2.2 → su2Block7Matrix β e₀ f = 0) ∧
    (∀ e₀ : Link4 L T, ∑ f : Link4 L T, su2Block7Matrix β e₀ f = su2Block7Contraction β) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e₀ f
    unfold su2Block7Matrix
    have h1 := su2ExtIncWeight_nonneg (n := 6) (by norm_num) hβ
    have h2 := su2SideIncWeight_nonneg (n := 6) (by norm_num) hβ
    positivity
  · intro e₀ f hfb
    have hdisj := block7_boundary_disjoint_from_block hL hT e₀
    have h1 : block7ExtMult e₀ f = 0 := by
      unfold block7ExtMult
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun qp hqp => ?_
      rw [ite_eq_right (fun hf => hdisj.1 a ha qp hqp f hf hfb)]
    have h2 : block7SideMult e₀ f = 0 := by
      unfold block7SideMult
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun qp hqp => ?_
      rw [ite_eq_right (fun hf => hdisj.2 a ha qp hqp f hf hfb)]
    simp [su2Block7Matrix, h1, h2]
  · intro e₀ f hdist
    have hcomb := (block7_exact_combinatorics hL hT e₀).2.2.2
    have h1 : block7ExtMult e₀ f = 0 := by
      unfold block7ExtMult
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun qp hqp => ?_
      rw [ite_eq_right]
      intro hf
      have hle := hcomb a (Finset.mem_insert_of_mem ha) qp (Finset.mem_sdiff.mp hqp).1 f
        (Finset.mem_sdiff.mp hf).1
      rw [torusDist_comm] at hle
      omega
    have h2 : block7SideMult e₀ f = 0 := by
      unfold block7SideMult
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun qp hqp => ?_
      rw [ite_eq_right]
      intro hf
      have hle := hcomb a (Finset.mem_insert_of_mem ha) qp (Finset.mem_inter.mp hqp).1 f
        (Finset.mem_sdiff.mp hf).1
      rw [torusDist_comm] at hle
      omega
    simp [su2Block7Matrix, h1, h2]
  · intro e₀
    have hcomb := block7_exact_combinatorics hL hT e₀
    have hsum_ext : (∑ f : Link4 L T, block7ExtMult e₀ f) = 90 := by
      unfold block7ExtMult
      rw [Finset.sum_comm]
      have hinner : ∀ a ∈ parallelSatellites6 e₀,
          (∑ f : Link4 L T, ∑ qp ∈ (incidentPlaqs4 a \ incidentPlaqs4 e₀),
            if f ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {a} then (1 : ℕ) else 0) =
          ∑ qp ∈ (incidentPlaqs4 a \ incidentPlaqs4 e₀), (plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {a}).card := by
        intro a _
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun qp _ => sum_indicator_eq_card _
      rw [Finset.sum_congr rfl hinner]
      exact hcomb.2.1
    have hsum_side : (∑ f : Link4 L T, block7SideMult e₀ f) = 12 := by
      unfold block7SideMult
      rw [Finset.sum_comm]
      have hinner : ∀ a ∈ parallelSatellites6 e₀,
          (∑ f : Link4 L T, ∑ qp ∈ (incidentPlaqs4 a ∩ incidentPlaqs4 e₀),
            if f ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {e₀, a} then (1 : ℕ) else 0) =
          ∑ qp ∈ (incidentPlaqs4 a ∩ incidentPlaqs4 e₀), (plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {e₀, a}).card := by
        intro a _
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun qp _ => sum_indicator_eq_card _
      rw [Finset.sum_congr rfl hinner]
      exact hcomb.2.2.1
    unfold su2Block7Matrix
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    have hc1 : (∑ f : Link4 L T, (block7ExtMult e₀ f : ℝ)) = 90 := by exact_mod_cast hsum_ext
    have hc2 : (∑ f : Link4 L T, (block7SideMult e₀ f : ℝ)) = 12 := by exact_mod_cast hsum_side
    rw [hc1, hc2]
    unfold su2ExtIncWeight su2SideIncWeight su2Block7Contraction
    ring

/-- **Exact Properties of the Concrete 4D Temporal-Gauge 5-Link Sensitivity Matrix**:
Genuinely derives nonnegativity, strict block-interior exclusion (`f.1 ∈ block5Links e₀.1 → C = 0`),
exact `|Δt| ≤ 1` support, and EXACT row sum `∑ f, su2Block5Matrix β e₀ f = su2Block5Contraction β`
from `block5_exact_temporal_gauge_combinatorics` and `block5_boundary_disjoint_from_block` (`4 ≤ L, 4 ≤ T`)! -/
theorem su2Block5Matrix_props {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 4 ≤ L) (hT : 4 ≤ T) {β : ℝ} (hβ : 0 ≤ β) :
    (∀ e₀ f : SpatialLink4 L T, 0 ≤ su2Block5Matrix β e₀ f) ∧
    (∀ e₀ f : SpatialLink4 L T, f.1 ∈ block5Links e₀.1 → su2Block5Matrix β e₀ f = 0) ∧
    (∀ e₀ f : SpatialLink4 L T, 1 < torusDist e₀.1.1.2.2.2 f.1.1.2.2.2 → su2Block5Matrix β e₀ f = 0) ∧
    (∀ e₀ : SpatialLink4 L T, ∑ f : SpatialLink4 L T, su2Block5Matrix β e₀ f = su2Block5Contraction β) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e₀ f
    unfold su2Block5Matrix
    have h0 := su2DirectIncWeight_nonneg (n := 4) (by norm_num) hβ
    have h1 := su2ExtIncWeight_nonneg (n := 4) (by norm_num) hβ
    have h2 := su2SideIncWeight_nonneg (n := 4) (by norm_num) hβ
    positivity
  · intro e₀ f hfb
    have hdisj := block5_boundary_disjoint_from_block hL hT e₀.2
    have h0 : block5DirectMult e₀ f = 0 := by
      unfold block5DirectMult
      refine Finset.sum_eq_zero fun qp hqp => ?_
      rw [ite_eq_right (fun hf => hdisj.1 qp hqp f.1 hf hfb)]
    have h1 : block5ExtMult e₀ f = 0 := by
      unfold block5ExtMult
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun qp hqp => ?_
      rw [ite_eq_right (fun hf => hdisj.2.1 a ha qp hqp f.1 hf hfb)]
    have h2 : block5SideMult e₀ f = 0 := by
      unfold block5SideMult
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun qp hqp => ?_
      rw [ite_eq_right (fun hf => hdisj.2.2 a ha qp hqp f.1 hf hfb)]
    simp [su2Block5Matrix, h0, h1, h2]
  · intro e₀ f hdist
    have hcomb := (block5_exact_temporal_gauge_combinatorics hL hT e₀.2).2.2.2
    have h0 : block5DirectMult e₀ f = 0 := by
      unfold block5DirectMult
      refine Finset.sum_eq_zero fun qp hqp => ?_
      rw [ite_eq_right]
      intro hf
      have hle := hcomb e₀.1 (Finset.mem_insert_self _ _) qp (Finset.mem_sdiff.mp hqp).1 f.1
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hf).1).1
      rw [torusDist_comm] at hle
      omega
    have h1 : block5ExtMult e₀ f = 0 := by
      unfold block5ExtMult
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun qp hqp => ?_
      rw [ite_eq_right]
      intro hf
      have hle := hcomb a (Finset.mem_insert_of_mem ha) qp (Finset.mem_sdiff.mp hqp).1 f.1
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hf).1).1
      rw [torusDist_comm] at hle
      omega
    have h2 : block5SideMult e₀ f = 0 := by
      unfold block5SideMult
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun qp hqp => ?_
      rw [ite_eq_right]
      intro hf
      have hle := hcomb a (Finset.mem_insert_of_mem ha) qp (Finset.mem_inter.mp hqp).1 f.1
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hf).1).1
      rw [torusDist_comm] at hle
      omega
    simp [su2Block5Matrix, h0, h1, h2]
  · intro e₀
    have hcomb := block5_exact_temporal_gauge_combinatorics hL hT e₀.2
    have hsum_dir : (∑ f : SpatialLink4 L T, block5DirectMult e₀ f) = 2 := by
      unfold block5DirectMult
      rw [Finset.sum_comm]
      have hterm : ∀ qp ∈ (incidentPlaqs4 e₀.1 \ (parallelSatellites4 e₀.1).biUnion incidentPlaqs4),
          (∑ f : SpatialLink4 L T,
            if f.1 ∈ (plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {e₀.1}).filter (fun g => g.2 ≠ 3) then (1 : ℕ) else 0) =
          ((plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {e₀.1}).filter (fun g => g.2 ≠ 3)).card := fun qp _ =>
        sum_spatial_indicator_eq_card _ (fun g hg => (Finset.mem_filter.mp hg).2)
      rw [Finset.sum_congr rfl hterm]
      exact hcomb.1
    have hsum_ext : (∑ f : SpatialLink4 L T, block5ExtMult e₀ f) = 44 := by
      unfold block5ExtMult
      rw [Finset.sum_comm]
      have hinner : ∀ a ∈ parallelSatellites4 e₀.1,
          (∑ f : SpatialLink4 L T, ∑ qp ∈ (incidentPlaqs4 a \ incidentPlaqs4 e₀.1),
            if f.1 ∈ (plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {a}).filter (fun g => g.2 ≠ 3) then (1 : ℕ) else 0) =
          ∑ qp ∈ (incidentPlaqs4 a \ incidentPlaqs4 e₀.1),
            ((plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {a}).filter (fun g => g.2 ≠ 3)).card := by
        intro a _
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun qp _ =>
          sum_spatial_indicator_eq_card _ (fun g hg => (Finset.mem_filter.mp hg).2)
      rw [Finset.sum_congr rfl hinner]
      exact hcomb.2.1
    have hsum_side : (∑ f : SpatialLink4 L T, block5SideMult e₀ f) = 8 := by
      unfold block5SideMult
      rw [Finset.sum_comm]
      have hinner : ∀ a ∈ parallelSatellites4 e₀.1,
          (∑ f : SpatialLink4 L T, ∑ qp ∈ (incidentPlaqs4 a ∩ incidentPlaqs4 e₀.1),
            if f.1 ∈ (plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {e₀.1, a}).filter (fun g => g.2 ≠ 3) then (1 : ℕ) else 0) =
          ∑ qp ∈ (incidentPlaqs4 a ∩ incidentPlaqs4 e₀.1),
            ((plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {e₀.1, a}).filter (fun g => g.2 ≠ 3)).card := by
        intro a _
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun qp _ =>
          sum_spatial_indicator_eq_card _ (fun g hg => (Finset.mem_filter.mp hg).2)
      rw [Finset.sum_congr rfl hinner]
      exact hcomb.2.2.1
    unfold su2Block5Matrix
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    have hc0 : (∑ f : SpatialLink4 L T, (block5DirectMult e₀ f : ℝ)) = 2 := by exact_mod_cast hsum_dir
    have hc1 : (∑ f : SpatialLink4 L T, (block5ExtMult e₀ f : ℝ)) = 44 := by exact_mod_cast hsum_ext
    have hc2 : (∑ f : SpatialLink4 L T, (block5SideMult e₀ f : ℝ)) = 8 := by exact_mod_cast hsum_side
    rw [hc0, hc1, hc2]
    unfold su2DirectIncWeight su2ExtIncWeight su2SideIncWeight su2Block5Contraction
    ring

/-- **Concrete End-to-End Isotropic 4D `SU(2)` 7-Link Decay (`0 < β ≤ 31/100`, `R = 2`)**:
Eliminates abstract `C_blk`, `hC_supp`, `hC_row` hypotheses — derives ALL matrix properties
directly from `su2Block7Matrix_props` on `Link4 L T` (`4 ≤ L, 4 ≤ T`)! -/
theorem isotropic_4d_su2_block7_concrete_decay {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 4 ≤ L) (hT : 4 ≤ T)
    {β D_max : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 31 / 100) (hD_nn : 0 ≤ D_max)
    (B : Finset (Link4 L T)) (hB : B.Nonempty)
    (Δ : Link4 L T → ℝ) (hΔ_nn : ∀ e, 0 ≤ Δ e) (hΔ_bd : ∀ e, Δ e ≤ D_max)
    (hDLR : ∀ e, 0 < distToFinset (fun u v => torusDist u.1.2.2.2 v.1.2.2.2) B hB e →
      Δ e ≤ ∑ f : Link4 L T, su2Block7Matrix β e f * Δ f) :
    0 < Real.log (1 / su2Block7Contraction β) / 2 ∧
    (∀ e : Link4 L T, Δ e ≤ D_max * (su2Block7Contraction β) ^
      (distToFinset (fun u v => torusDist u.1.2.2.2 v.1.2.2.2) B hB e / 2)) ∧
    (∀ e : Link4 L T, Δ e ≤ (D_max / su2Block7Contraction β) *
      Real.exp (-(Real.log (1 / su2Block7Contraction β) / 2) *
        (distToFinset (fun u v => torusDist u.1.2.2.2 v.1.2.2.2) B hB e : ℝ))) := by
  obtain ⟨hnn, _, hsupp, hrow⟩ := su2Block7Matrix_props hL hT hβ0.le
  exact isotropic_4d_su2_block7_exponential_decay hL hT hβ0 hβ1 hD_nn B hB
    (su2Block7Matrix β) hnn hsupp (fun e => (hrow e).le) Δ hΔ_nn hΔ_bd hDLR

/-- **Concrete End-to-End Temporal-Gauge 4D `SU(2)` 5-Link Decay (`0 < β ≤ 73/200`, `R = 1`)**:
Eliminates abstract `C_blk`, `hC_supp`, `hC_row` hypotheses — derives ALL matrix properties
directly from `su2Block5Matrix_props` on `SpatialLink4 L T` (`4 ≤ L, 4 ≤ T`)! -/
theorem temporal_gauge_4d_su2_block5_concrete_decay {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 4 ≤ L) (hT : 4 ≤ T)
    {β D_max : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 73 / 200) (hD_nn : 0 ≤ D_max)
    (B : Finset (SpatialLink4 L T)) (hB : B.Nonempty)
    (Δ : SpatialLink4 L T → ℝ) (hΔ_nn : ∀ e, 0 ≤ Δ e) (hΔ_bd : ∀ e, Δ e ≤ D_max)
    (hDLR : ∀ e, 0 < distToFinset (fun u v => torusDist u.1.1.2.2.2 v.1.1.2.2.2) B hB e →
      Δ e ≤ ∑ f : SpatialLink4 L T, su2Block5Matrix β e f * Δ f) :
    0 < Real.log (1 / su2Block5Contraction β) ∧
    (∀ e : SpatialLink4 L T, Δ e ≤ D_max * (su2Block5Contraction β) ^
      (distToFinset (fun u v => torusDist u.1.1.2.2.2 v.1.1.2.2.2) B hB e)) ∧
    (∀ e : SpatialLink4 L T, Δ e ≤ (D_max / su2Block5Contraction β) *
      Real.exp (-(Real.log (1 / su2Block5Contraction β)) *
        (distToFinset (fun u v => torusDist u.1.1.2.2.2 v.1.1.2.2.2) B hB e : ℝ))) := by
  obtain ⟨hnn, _, hsupp, hrow⟩ := su2Block5Matrix_props hL hT hβ0.le
  exact temporal_gauge_4d_su2_block5_exponential_decay hL hT hβ0 hβ1 hD_nn B hB
    (su2Block5Matrix β) hnn hsupp (fun e => (hrow e).le) Δ hΔ_nn hΔ_bd hDLR

/-- Abelian 4D `U(1)` (`S¹`) exact counterparts of the 5-link and 7-link parallel-block contraction
budgets (`Ψ'_{U(1)}(0) = 1/4` vs `SU(2)` `1/8`, `|Ψ''_{U(1)}(0)| = 1/32` vs `1/192` [`6×`],
`Ψ'''_{U(1)}(0) = 1/96` vs `1/1152` [`12×`], `c_{W1}^{U(1)} = 1/2` vs `1/4` [`2×`],
`λ₁^{U(1)} = 1` vs `3` [`3×`], `m_{U(1)}(κ) ≤ κ / √(4 + κ²)`).
Exact straight-chord remainders:
- `r₁^{U(1)} = 2 β² (1/32)(10 β²) + 2 β (1/192)(10 β²)²(5 β) = (5/8) β⁴ + (125/24) β⁶`,
- `r₂^{U(1)} = 2 β² (1/32)(10 β²) + 2 β (1/32)(10 β²)(5 β) = (15/4) β⁴`. -/
def u1OscR (n_nbr β : ℝ) : ℝ :=
  n_nbr * (25 / 16) * β ^ 4

def u1PerturbedCW1 (n_nbr β : ℝ) : ℝ :=
  let eps := Real.exp (u1OscR n_nbr β) - 1
  1 / 2 + (eps + eps ^ 2) / Real.sqrt 2

def u1Block5Contraction (β : ℝ) : ℝ :=
  let r1 := (5 / 8) * β ^ 4 + (125 / 24) * β ^ 6
  let r2 := (15 / 4) * β ^ 4
  (2 * β + 44 * (β ^ 2 / 2) + 8 * (β * (5 * β / Real.sqrt (4 + 25 * β ^ 2)))) *
    u1PerturbedCW1 4 β +
  (44 * r1 + 8 * r2) / Real.sqrt (Real.exp (-(u1OscR 4 β)))

def u1Block7Contraction (β : ℝ) : ℝ :=
  let r1 := (5 / 8) * β ^ 4 + (125 / 24) * β ^ 6
  let r2 := (15 / 4) * β ^ 4
  (90 * (β ^ 2 / 2) + 12 * (β * (5 * β / Real.sqrt (4 + 25 * β ^ 2)))) *
    u1PerturbedCW1 6 β +
  (90 * r1 + 12 * r2) / Real.sqrt (Real.exp (-(u1OscR 6 β)))

/-- **Gate-1 `U(1)` Negative-Control Contrast (`u1_parallel_block_breaks_well_below_coulomb`)**:
Quantifies the exact non-Abelian geometric advantages of `SU(2) ≅ S³` over `U(1) ≅ S¹`:
- `|Ψ''_{U(1)}(0)| / |Ψ''_{SU(2)}(0)| = (1/32) / (1/192) = 6` (`6×` smaller vMF curvature defect),
- `c_{W1}^{U(1)} / c_{W1}^{SU(2)} = (1/2) / (1/4) = 2` (`2×` sharper single-link chordal `W₁`),
- `Ψ'_{U(1)}(0) / Ψ'_{SU(2)}(0) = (1/4) / (1/8) = 2`,
and proves that BOTH `u1Block7Contraction (19/100) > 1` (already `> 1` at `16/100 = 0.16`) and
`u1Block5Contraction (19/100) > 1` break strictly below `β = 0.19 ≪ 1.01` (the 4D `U(1)` Coulomb
phase transition), while `SU(2)` stays strictly contractive through `31/100 = 0.310` (isotropic)
and `73/200 = 0.365` (temporal gauge)! -/
theorem u1_parallel_block_breaks_well_below_coulomb :
    ((1 / 32 : ℝ) / (1 / 192) = 6) ∧
    ((1 / 2 : ℝ) / (1 / 4) = 2) ∧
    ((1 / 4 : ℝ) / (1 / 8) = 2) ∧
    (1 < u1Block7Contraction (4 / 25)) ∧
    (1 < u1Block7Contraction (19 / 100)) ∧
    (1 < u1Block5Contraction (19 / 100)) ∧
    ((19 / 100 : ℝ) < 101 / 100) ∧
    (su2Block7Contraction (31 / 100) < 1) ∧
    (su2Block5Contraction (73 / 200) < 1) := by
  have hsu2_7 : su2Block7Contraction (31 / 100) < 1 :=
    su2Block7Contraction_lt_one_at_31_100 (by norm_num) le_rfl
  have hsu2_5 : su2Block5Contraction (73 / 200) < 1 :=
    su2Block5Contraction_lt_one_at_73_200 (by norm_num) le_rfl
  have h16 : 1 < u1Block7Contraction (4 / 25) := by
    unfold u1Block7Contraction u1PerturbedCW1 u1OscR
    set b : ℝ := 4 / 25
    have hcw : (1 / 2 : ℝ) ≤ 1 / 2 +
        ((Real.exp (6 * (25 / 16) * b ^ 4) - 1) + (Real.exp (6 * (25 / 16) * b ^ 4) - 1) ^ 2) /
          Real.sqrt 2 := by
      have : 0 ≤ Real.exp (6 * (25 / 16) * b ^ 4) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (by dsimp only [b]; norm_num))
      have : 0 ≤ ((Real.exp (6 * (25 / 16) * b ^ 4) - 1) +
          (Real.exp (6 * (25 / 16) * b ^ 4) - 1) ^ 2) / Real.sqrt 2 := by positivity
      linarith
    have hs4 : Real.sqrt (4 + 25 * b ^ 2) ≤ 216 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]; dsimp only [b]; norm_num
    have hrem_lb : (90 * ((5 / 8) * b ^ 4 + (125 / 24) * b ^ 6) + 12 * ((15 / 4) * b ^ 4)) ≤
        (90 * ((5 / 8) * b ^ 4 + (125 / 24) * b ^ 6) + 12 * ((15 / 4) * b ^ 4)) /
          Real.sqrt (Real.exp (-(6 * (25 / 16) * b ^ 4))) := by
      have hexp : Real.exp (-(6 * (25 / 16) * b ^ 4)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by dsimp only [b]; norm_num)
      have hsq : Real.sqrt (Real.exp (-(6 * (25 / 16) * b ^ 4))) ≤ 1 := by
        rw [Real.sqrt_le_one]; exact hexp
      exact (le_div_iff₀ (Real.sqrt_pos.mpr (Real.exp_pos _))).mpr
        (by nlinarith [show (0 : ℝ) ≤ 90 * ((5 / 8) * b ^ 4 + (125 / 24) * b ^ 6) +
          12 * ((15 / 4) * b ^ 4) by dsimp only [b]; norm_num])
    have hdiv : 5 * b / (216 / 100) ≤ 5 * b / Real.sqrt (4 + 25 * b ^ 2) :=
      div_le_div_of_nonneg_left (by dsimp only [b]; norm_num)
        (Real.sqrt_pos.mpr (by dsimp only [b]; norm_num)) hs4
    have hlin : 90 * (b ^ 2 / 2) + 12 * (b * (5 * b / (216 / 100))) ≤
        90 * (b ^ 2 / 2) + 12 * (b * (5 * b / Real.sqrt (4 + 25 * b ^ 2))) := by
      have : b * (5 * b / (216 / 100)) ≤ b * (5 * b / Real.sqrt (4 + 25 * b ^ 2)) :=
        mul_le_mul_of_nonneg_left hdiv (by dsimp only [b]; norm_num)
      linarith
    have ht1 : (90 * (b ^ 2 / 2) + 12 * (b * (5 * b / (216 / 100)))) * (1 / 2) ≤
        (90 * (b ^ 2 / 2) + 12 * (b * (5 * b / Real.sqrt (4 + 25 * b ^ 2)))) *
          (1 / 2 + ((Real.exp (6 * (25 / 16) * b ^ 4) - 1) +
            (Real.exp (6 * (25 / 16) * b ^ 4) - 1) ^ 2) / Real.sqrt 2) :=
      mul_le_mul hlin hcw (by norm_num) (by positivity)
    have hnum : 1 < (90 * (b ^ 2 / 2) + 12 * (b * (5 * b / (216 / 100)))) * (1 / 2) +
        (90 * ((5 / 8) * b ^ 4 + (125 / 24) * b ^ 6) + 12 * ((15 / 4) * b ^ 4)) := by
      dsimp only [b]; norm_num
    linarith
  have h19_7 : 1 < u1Block7Contraction (19 / 100) := by
    unfold u1Block7Contraction u1PerturbedCW1 u1OscR
    set b : ℝ := 19 / 100
    have hcw : (1 / 2 : ℝ) ≤ 1 / 2 +
        ((Real.exp (6 * (25 / 16) * b ^ 4) - 1) + (Real.exp (6 * (25 / 16) * b ^ 4) - 1) ^ 2) /
          Real.sqrt 2 := by
      have : 0 ≤ Real.exp (6 * (25 / 16) * b ^ 4) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (by dsimp only [b]; norm_num))
      have : 0 ≤ ((Real.exp (6 * (25 / 16) * b ^ 4) - 1) +
          (Real.exp (6 * (25 / 16) * b ^ 4) - 1) ^ 2) / Real.sqrt 2 := by positivity
      linarith
    have hs4 : Real.sqrt (4 + 25 * b ^ 2) ≤ 222 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]; dsimp only [b]; norm_num
    have hdiv : 5 * b / (222 / 100) ≤ 5 * b / Real.sqrt (4 + 25 * b ^ 2) :=
      div_le_div_of_nonneg_left (by dsimp only [b]; norm_num)
        (Real.sqrt_pos.mpr (by dsimp only [b]; norm_num)) hs4
    have hlin : 90 * (b ^ 2 / 2) + 12 * (b * (5 * b / (222 / 100))) ≤
        90 * (b ^ 2 / 2) + 12 * (b * (5 * b / Real.sqrt (4 + 25 * b ^ 2))) := by
      have : b * (5 * b / (222 / 100)) ≤ b * (5 * b / Real.sqrt (4 + 25 * b ^ 2)) :=
        mul_le_mul_of_nonneg_left hdiv (by dsimp only [b]; norm_num)
      linarith
    have ht1 : (90 * (b ^ 2 / 2) + 12 * (b * (5 * b / (222 / 100)))) * (1 / 2) ≤
        (90 * (b ^ 2 / 2) + 12 * (b * (5 * b / Real.sqrt (4 + 25 * b ^ 2)))) *
          (1 / 2 + ((Real.exp (6 * (25 / 16) * b ^ 4) - 1) +
            (Real.exp (6 * (25 / 16) * b ^ 4) - 1) ^ 2) / Real.sqrt 2) :=
      mul_le_mul hlin hcw (by norm_num) (by positivity)
    have hrem_nn : 0 ≤ (90 * ((5 / 8) * b ^ 4 + (125 / 24) * b ^ 6) + 12 * ((15 / 4) * b ^ 4)) /
        Real.sqrt (Real.exp (-(6 * (25 / 16) * b ^ 4))) := by
      dsimp only [b]; positivity
    have hnum : 1 < (90 * (b ^ 2 / 2) + 12 * (b * (5 * b / (222 / 100)))) * (1 / 2) := by
      dsimp only [b]; norm_num
    linarith
  have h19_5 : 1 < u1Block5Contraction (19 / 100) := by
    unfold u1Block5Contraction u1PerturbedCW1 u1OscR
    set b : ℝ := 19 / 100
    set osc : ℝ := 4 * (25 / 16) * b ^ 4
    have heps_lb : osc ≤ Real.exp osc - 1 := by linarith [Real.add_one_le_exp osc]
    have hs2 : Real.sqrt 2 ≤ 142 / 100 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hcw : 1 / 2 + osc / (142 / 100) ≤
        1 / 2 + ((Real.exp osc - 1) + (Real.exp osc - 1) ^ 2) / Real.sqrt 2 := by
      have hnum_le : osc ≤ (Real.exp osc - 1) + (Real.exp osc - 1) ^ 2 := by
        nlinarith [sq_nonneg (Real.exp osc - 1)]
      have hdiv := div_le_div₀
        (by
          have : 0 ≤ Real.exp osc - 1 := sub_nonneg.mpr (Real.one_le_exp (by dsimp only [osc, b]; norm_num))
          positivity)
        hnum_le (Real.sqrt_pos.mpr (by norm_num)) hs2
      linarith
    have hs4 : Real.sqrt (4 + 25 * b ^ 2) ≤ 222 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]; dsimp only [b]; norm_num
    have hdiv : 5 * b / (222 / 100) ≤ 5 * b / Real.sqrt (4 + 25 * b ^ 2) :=
      div_le_div_of_nonneg_left (by dsimp only [b]; norm_num)
        (Real.sqrt_pos.mpr (by dsimp only [b]; norm_num)) hs4
    have hlin : 2 * b + 44 * (b ^ 2 / 2) + 8 * (b * (5 * b / (222 / 100))) ≤
        2 * b + 44 * (b ^ 2 / 2) + 8 * (b * (5 * b / Real.sqrt (4 + 25 * b ^ 2))) := by
      have : b * (5 * b / (222 / 100)) ≤ b * (5 * b / Real.sqrt (4 + 25 * b ^ 2)) :=
        mul_le_mul_of_nonneg_left hdiv (by dsimp only [b]; norm_num)
      linarith
    have ht1 : (2 * b + 44 * (b ^ 2 / 2) + 8 * (b * (5 * b / (222 / 100)))) *
        (1 / 2 + osc / (142 / 100)) ≤
        (2 * b + 44 * (b ^ 2 / 2) + 8 * (b * (5 * b / Real.sqrt (4 + 25 * b ^ 2)))) *
          (1 / 2 + ((Real.exp osc - 1) + (Real.exp osc - 1) ^ 2) / Real.sqrt 2) :=
      mul_le_mul hlin hcw (by dsimp only [osc, b]; norm_num) (by positivity)
    have hrem_lb : (44 * ((5 / 8) * b ^ 4 + (125 / 24) * b ^ 6) + 8 * ((15 / 4) * b ^ 4)) ≤
        (44 * ((5 / 8) * b ^ 4 + (125 / 24) * b ^ 6) + 8 * ((15 / 4) * b ^ 4)) /
          Real.sqrt (Real.exp (-osc)) := by
      have hexp : Real.exp (-osc) ≤ 1 := Real.exp_le_one_iff.mpr (by dsimp only [osc, b]; norm_num)
      have hsq : Real.sqrt (Real.exp (-osc)) ≤ 1 := by rw [Real.sqrt_le_one]; exact hexp
      exact (le_div_iff₀ (Real.sqrt_pos.mpr (Real.exp_pos _))).mpr
        (mul_le_of_le_one_right (by dsimp only [b]; norm_num) hsq)
    have hnum : 1 < (2 * b + 44 * (b ^ 2 / 2) + 8 * (b * (5 * b / (222 / 100)))) *
        (1 / 2 + osc / (142 / 100)) +
        (44 * ((5 / 8) * b ^ 4 + (125 / 24) * b ^ 6) + 8 * ((15 / 4) * b ^ 4)) := by
      dsimp only [osc, b]; norm_num
    linarith
  exact ⟨by norm_num, by norm_num, by norm_num, h16, h19_7, h19_5, by norm_num, hsu2_7, hsu2_5⟩

end BlockDLRExponentialDecay

end YMMassGap.NonabelianRigidity
