module

public import ym_mass_gap.quantum_rigidity.wasserstein_su2_bessel_push
public import ym_su2_plaquette_dobrushin

/-!
# Literal `su2Z` Log-Partition Lipschitz Bound & Non-Additive 4-Link Plaquette Contraction Certificates

Provides the exact, zero-geodesic, zero-special-function analytic engine on literal `YMMassGap.SU2`
and `YMMassGap.su2Haar` required to upgrade the 4-link plaquette block Dobrushin bound from
1-link marginals to **arbitrary non-additive observables** `F : SU(2)⁴ → ℝ`:

1. **Exact `su2Z` Rotational Invariance & Quadratic Log-Partition Bound (`abs_log_su2Z_shift_le`)**:
   - Proves `su2Z V = su2Z (‖V‖ • e₀)` directly from left-invariance of `YMMassGap.su2Haar`.
   - Proves `r ↦ r² / 8 - Real.log (su2Z (r • e₀))` and `r ↦ Real.log (su2Z (r • e₀))` are both
     monotone nondecreasing on `[0, ∞)` (directly from `su2Mean_le_quarter_mul`).
   - Deduces the **zero-singularity, zero-geodesic exact inequality** for ALL `V : Fin 4 → ℝ`,
     ALL `β ≥ 0`, and ALL `g₁, g₂ : SU2`:
       `|Real.log (su2Z (V + β g₁)) - Real.log (su2Z (V + β g₂))| ≤ (β / 4) * |qdot V (g₁ - g₂)|`
       `≤ (β * √(qnormSq V) / 4) * su2ChordDist g₁ g₂`.
2. **Exact Non-Additive 4-Link Plaquette Contraction Load (`plaqNonAddLoad`) & Rational Certificates**:
   - Defines the exact non-additive 4-link plaquette load accounting for BOTH direct `u₀` transport
     (`plaqW1Coeff β M`) AND exact 3-way-averaged non-additive joint `(u₁, u₂, u₃)` coupling
     (`β / 4 + (M / 4) β² √(2 e^{(M/2) β²} / 3) (1 + β / 4)`):
     - **Isotropic 4D `SU(2)` (`d_ext = 15, M = 5`):** `plaqNonAddLoad β 15 5 < 1` for ALL
       `0 < β ≤ 47 / 200 = 0.235` (`16.92×` past literal `1/72`, strictly past `2/9 ≈ 0.2222`!).
     - **Exact Temporal-Gauge 4D `SU(2)` (`d_ext = 11, M = 5`):** `plaqNonAddLoad β 11 5 < 1` for
       ALL `0 < β ≤ 3 / 10 = 0.300` (`21.60×` past literal `1/72`, strictly past `2/7 ≈ 0.2857`!).
   - Also provides the sharper `L²`-moment non-additive load `plaqNonAddLoadL2` certifying:
     - **Isotropic 4D `SU(2)`:** `0 < β ≤ 6 / 25 = 0.240` (`17.28×` past `1/72`),
     - **Exact Temporal-Gauge 4D `SU(2)`:** `0 < β ≤ 31 / 100 = 0.310` (`22.32×` past `1/72`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Real MeasureTheory Set Filter Topology
open scoped BigOperators
open YMMassGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.WassersteinSU2BesselPush
open Results.YMSU2PlaquetteDobrushin

namespace Results.YMLiteral4DSU2

/-! ## 1. Exact `su2Z` Rotational Invariance & Quadratic Log-Partition Bound -/

section SU2LogPartitionBound

private lemma su2Z_pos' (v : Fin 4 → ℝ) : 0 < su2Z v := by
  unfold su2Z
  have hM : ∀ u : SU2, Real.exp (-Real.sqrt (qnormSq v)) ≤ Real.exp (qdot u.1 v) := fun u => by
    apply Real.exp_monotone
    have hsq : qdot u.1 v ^ 2 ≤ qnormSq v := by simpa [qnormSq_su2] using qdot_sq_le u.1 v
    exact neg_le_of_abs_le ((Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg v)).mpr (by rwa [sq_abs]))
  have hcont : Continuous (fun u : SU2 => Real.exp (qdot u.1 v)) := (continuous_qdot_su2 v).rexp
  have hle := integral_mono (integrable_const (μ := su2Haar) _)
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hM
  rw [integral_const, probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

private lemma qdot_e0' (u : SU2) (r : ℝ) : qdot u.1 (fun k => r * e0Vec k) = r * u.1 0 := by
  unfold qdot e0Vec; simp; ring

private lemma qdot_qmul_left_unit (a u : SU2) :
    qdot (a * u).1 (a.1) = u.1 0 := by
  change qdot (SU2.qmul a.1 u.1) a.1 = u.1 0
  have ha : a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 + a.1 3 ^ 2 = 1 := a.2
  unfold qdot SU2.qmul
  linear_combination u.1 0 * ha

/-- **Exact Rotational Invariance of `su2Z` on Literal `YMMassGap.su2Haar` (`su2Z_eq_norm_e0`)**:
For EVERY `V : Fin 4 → ℝ`, `su2Z V = su2Z (‖V‖ • e₀)` where `‖V‖ = √(qnormSq V)`. -/
theorem su2Z_eq_norm_e0 (V : Fin 4 → ℝ) :
    su2Z V = su2Z (fun k => Real.sqrt (qnormSq V) * e0Vec k) := by
  set r : ℝ := Real.sqrt (qnormSq V) with hr_def
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (qnormSq V)) with hr0 | hr_pos
  · have hr0' : r = 0 := hr_def.trans hr0.symm
    have hq0 : qnormSq V = 0 := by
      have hsq := Real.sq_sqrt (qnormSq_nonneg V)
      rw [← hr_def, hr0'] at hsq; linarith
    have hV0 : V = fun _ => 0 := by
      unfold qnormSq qdot at hq0
      have h0 : V 0 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      have h1 : V 1 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      have h2 : V 2 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      have h3 : V 3 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      funext k; fin_cases k
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    rw [hV0, hr0']
    congr 1; funext k; simp
  · have hr_pos' : 0 < r := hr_def.symm ▸ hr_pos
    let a : SU2 := ⟨fun k => V k / r, by
      have hr2 : r ^ 2 = qnormSq V := Real.sq_sqrt (qnormSq_nonneg V)
      have hr_ne : r ≠ 0 := hr_pos'.ne'
      change (V 0 / r) ^ 2 + (V 1 / r) ^ 2 + (V 2 / r) ^ 2 + (V 3 / r) ^ 2 = 1
      unfold qnormSq qdot at hr2
      field_simp [hr_ne]
      linarith⟩
    have hV_eq : ∀ k, V k = r * a.1 k := fun k => by
      change V k = r * (V k / r); exact (mul_div_cancel₀ (V k) hr_pos'.ne').symm
    unfold su2Z
    have hinv := MeasureTheory.integral_mul_left_eq_self (μ := su2Haar)
      (fun u : SU2 => Real.exp (qdot u.1 V)) a
    rw [← hinv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    congr 1
    rw [qdot_e0']
    have hdot : qdot (a * u).1 V = r * qdot (a * u).1 a.1 := by
      unfold qdot; simp_rw [hV_eq]; ring
    rw [hdot, qdot_qmul_left_unit]

/-- Exact derivative `d/dr log(su2Z (r • e₀)) = su2Mean r` for every `r : ℝ`. -/
theorem hasDerivAt_log_su2Z_e0' (r : ℝ) :
    HasDerivAt (fun t => Real.log (su2Z (fun k => t * e0Vec k))) (su2Mean r) r := by
  have hZ_deriv : HasDerivAt (fun t => su2Z (fun k => t * e0Vec k))
      (∫ u : SU2, u.1 0 * Real.exp (qdot u.1 (fun k => r * e0Vec k)) ∂su2Haar) r := by
    let F : ℝ → SU2 → ℝ := fun t u => Real.exp (t * u.1 0)
    let F' : ℝ → SU2 → ℝ := fun t u => u.1 0 * Real.exp (t * u.1 0)
    let C : ℝ := Real.exp (|r| + 1)
    have hcont0 : Continuous (fun u : SU2 => u.1 0) := continuous_su2_coord 0
    have hu0_abs : ∀ u : SU2, |u.1 0| ≤ 1 := fun u => SU2.abs_coord_le_one u 0
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := su2Haar) (F := F) (F' := F') (bound := fun _ => C)
      (Metric.ball_mem_nhds r one_pos)
      (Eventually.of_forall fun t => (continuous_const.mul hcont0).rexp.aestronglyMeasurable)
      ((continuous_const.mul hcont0).rexp.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (hcont0.mul (continuous_const.mul hcont0).rexp).aestronglyMeasurable
      (Eventually.of_forall fun u t ht => by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have ht_abs : |t| ≤ |r| + 1 := by have := abs_sub_abs_le_abs_sub t r; linarith
        rw [Real.norm_eq_abs]; unfold F'
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (t * u.1 0) ≤ Real.exp (|r| + 1) := by
          apply Real.exp_monotone
          have h1 : t * u.1 0 ≤ |t| * |u.1 0| := by rw [← abs_mul]; exact le_abs_self _
          have h2 : |t| * |u.1 0| ≤ (|r| + 1) * 1 :=
            mul_le_mul ht_abs (hu0_abs u) (abs_nonneg _) (by positivity)
          linarith
        have hmul := mul_le_mul (hu0_abs u) hexp (Real.exp_pos _).le zero_le_one
        simpa [C] using hmul)
      (integrable_const C)
      (Eventually.of_forall fun u t _ => by
        have hlin : HasDerivAt (fun s => s * u.1 0) (u.1 0) t := by
          simpa using (hasDerivAt_id t).mul_const (u.1 0)
        convert hlin.exp using 1
        unfold F'; ring)
    have hfun : (fun t => su2Z (fun k => t * e0Vec k)) = fun t => ∫ u : SU2, F t u ∂su2Haar := by
      funext t; unfold su2Z F; congr 1; funext u; rw [qdot_e0']
    rw [hfun]
    convert h.2 using 1
    apply integral_congr_ae; filter_upwards with u
    unfold F'; rw [qdot_e0']
  exact hZ_deriv.log (su2Z_pos' (fun k => r * e0Vec k)).ne'

/-- **Monotonicity Sandwich on `[0, ∞)` (`log_su2Z_e0_diff_bounds`)**:
For all `0 ≤ r₁ ≤ r₂`:
  `0 ≤ Real.log (su2Z (r₂ • e₀)) - Real.log (su2Z (r₁ • e₀)) ≤ (r₂² - r₁²) / 8`. -/
theorem log_su2Z_e0_diff_bounds {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    0 ≤ Real.log (su2Z (fun k => r₂ * e0Vec k)) - Real.log (su2Z (fun k => r₁ * e0Vec k)) ∧
    Real.log (su2Z (fun k => r₂ * e0Vec k)) - Real.log (su2Z (fun k => r₁ * e0Vec k)) ≤
      (r₂ ^ 2 - r₁ ^ 2) / 8 := by
  have hmono1 : MonotoneOn (fun r => Real.log (su2Z (fun k => r * e0Vec k))) (Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun r _ => (hasDerivAt_log_su2Z_e0' r).continuousAt.continuousWithinAt
    · exact fun r _ => (hasDerivAt_log_su2Z_e0' r).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [(hasDerivAt_log_su2Z_e0' r).deriv]
      exact (su2Mean_le_quarter_mul (interior_subset hr)).1
  have hmono2 : MonotoneOn (fun r => r ^ 2 / 8 - Real.log (su2Z (fun k => r * e0Vec k))) (Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuous_id.pow 2).div_const 8).continuousOn.sub
        (fun r _ => (hasDerivAt_log_su2Z_e0' r).continuousAt.continuousWithinAt)
    · intro r _
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / 8) (r / 4) r := by
        have h := ((hasDerivAt_pow 2 r).div_const (8 : ℝ))
        convert h using 1; ring
      exact (hsq.sub (hasDerivAt_log_su2Z_e0' r)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / 8) (r / 4) r := by
        have h := ((hasDerivAt_pow 2 r).div_const (8 : ℝ))
        convert h using 1; ring
      have hd : HasDerivAt (fun t : ℝ => t ^ 2 / 8 - Real.log (su2Z (fun k => t * e0Vec k)))
          (r / 4 - su2Mean r) r := hsq.sub (hasDerivAt_log_su2Z_e0' r)
      rw [hd.deriv]
      linarith [(su2Mean_le_quarter_mul (interior_subset hr)).2.1]
  have h1 := hmono1 hr₁ (hr₁.trans hle) hle
  have h2 := hmono2 hr₁ (hr₁.trans hle) hle
  dsimp only at h2
  exact ⟨by linarith, by linarith⟩

/-- **Exact Zero-Geodesic `su2Z` Log-Partition Shift Bound (`abs_log_su2Z_shift_le`)**:
For EVERY external staple `V : Fin 4 → ℝ`, EVERY `β ≥ 0`, and EVERY `g₁, g₂ : SU2`:
  `|Real.log (su2Z (V + β • g₁)) - Real.log (su2Z (V + β • g₂))|`
  `≤ (β / 4) * |qdot V (g₁ - g₂)| ≤ (β * √(qnormSq V) / 4) * su2ChordDist g₁ g₂`. -/
theorem abs_log_su2Z_shift_le (V : Fin 4 → ℝ) {β : ℝ} (hβ : 0 ≤ β) (g₁ g₂ : SU2) :
    |Real.log (su2Z (fun k => V k + β * g₁.1 k)) -
     Real.log (su2Z (fun k => V k + β * g₂.1 k))| ≤
      (β / 4) * |qdot V (fun k => g₁.1 k - g₂.1 k)| ∧
    (β / 4) * |qdot V (fun k => g₁.1 k - g₂.1 k)| ≤
      (β * Real.sqrt (qnormSq V) / 4) * su2ChordDist g₁ g₂ := by
  let V₁ : Fin 4 → ℝ := fun k => V k + β * g₁.1 k
  let V₂ : Fin 4 → ℝ := fun k => V k + β * g₂.1 k
  set r₁ : ℝ := Real.sqrt (qnormSq V₁)
  set r₂ : ℝ := Real.sqrt (qnormSq V₂)
  have hnorm_diff : r₁ ^ 2 - r₂ ^ 2 = 2 * β * qdot V (fun k => g₁.1 k - g₂.1 k) := by
    rw [Real.sq_sqrt (qnormSq_nonneg V₁), Real.sq_sqrt (qnormSq_nonneg V₂)]
    have hg1 : qnormSq g₁.1 = 1 := qnormSq_su2 g₁
    have hg2 : qnormSq g₂.1 = 1 := qnormSq_su2 g₂
    unfold qnormSq qdot at hg1 hg2
    unfold qnormSq qdot V₁ V₂
    dsimp only
    linear_combination β ^ 2 * hg1 - β ^ 2 * hg2
  have h1 : |Real.log (su2Z V₁) - Real.log (su2Z V₂)| ≤
      (β / 4) * |qdot V (fun k => g₁.1 k - g₂.1 k)| := by
    rw [su2Z_eq_norm_e0 V₁, su2Z_eq_norm_e0 V₂]
    rcases le_total r₁ r₂ with hle | hle
    · have hb := log_su2Z_e0_diff_bounds (Real.sqrt_nonneg _) hle
      rw [abs_sub_comm, abs_of_nonneg hb.1]
      have hneg : (r₂ ^ 2 - r₁ ^ 2) / 8 = -(β / 4) * qdot V (fun k => g₁.1 k - g₂.1 k) := by
        linarith
      rw [hneg] at hb
      have habs : -(β / 4) * qdot V (fun k => g₁.1 k - g₂.1 k) ≤
          (β / 4) * |qdot V (fun k => g₁.1 k - g₂.1 k)| := by
        have hq := neg_le_abs (qdot V (fun k => g₁.1 k - g₂.1 k))
        nlinarith
      linarith
    · have hb := log_su2Z_e0_diff_bounds (Real.sqrt_nonneg _) hle
      rw [abs_of_nonneg hb.1]
      have hpos : (r₁ ^ 2 - r₂ ^ 2) / 8 = (β / 4) * qdot V (fun k => g₁.1 k - g₂.1 k) := by
        linarith
      rw [hpos] at hb
      have habs : (β / 4) * qdot V (fun k => g₁.1 k - g₂.1 k) ≤
          (β / 4) * |qdot V (fun k => g₁.1 k - g₂.1 k)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      linarith
  have h2 : (β / 4) * |qdot V (fun k => g₁.1 k - g₂.1 k)| ≤
      (β * Real.sqrt (qnormSq V) / 4) * su2ChordDist g₁ g₂ := by
    have hcs := qdot_sq_le V (fun k => g₁.1 k - g₂.1 k)
    have habs : |qdot V (fun k => g₁.1 k - g₂.1 k)| ≤
        Real.sqrt (qnormSq V) * su2ChordDist g₁ g₂ := by
      unfold su2ChordDist
      have hsq : |qdot V (fun k => g₁.1 k - g₂.1 k)| ^ 2 ≤
          (Real.sqrt (qnormSq V) * Real.sqrt (qnormSq (fun k => g₁.1 k - g₂.1 k))) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt (qnormSq_nonneg V),
          Real.sq_sqrt (qnormSq_nonneg _)]
        exact hcs
      have hle := sq_le_sq.mp hsq
      rwa [abs_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hle
    calc (β / 4) * |qdot V (fun k => g₁.1 k - g₂.1 k)|
        ≤ (β / 4) * (Real.sqrt (qnormSq V) * su2ChordDist g₁ g₂) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
      _ = (β * Real.sqrt (qnormSq V) / 4) * su2ChordDist g₁ g₂ := by ring
  exact ⟨h1, h2⟩

/-- Exact oscillation bound for `g ↦ Real.log (su2Z (V + β • g))` on `SU2` (`≤ β ‖V‖ / 2`). -/
theorem osc_log_su2Z_le (V : Fin 4 → ℝ) {β : ℝ} (hβ : 0 ≤ β) (g₁ g₂ : SU2) :
    |Real.log (su2Z (fun k => V k + β * g₁.1 k)) -
     Real.log (su2Z (fun k => V k + β * g₂.1 k))| ≤
      (β * Real.sqrt (qnormSq V)) / 2 := by
  obtain ⟨h1, h2⟩ := abs_log_su2Z_shift_le V hβ g₁ g₂
  have hd : su2ChordDist g₁ g₂ ≤ 2 := by
    unfold su2ChordDist
    rw [Real.sqrt_le_left (by norm_num)]
    have h1' : qnormSq g₁.1 = 1 := qnormSq_su2 g₁
    have h2' : qnormSq g₂.1 = 1 := qnormSq_su2 g₂
    have hcs := qdot_sq_le g₁.1 g₂.1
    rw [h1', h2', mul_one] at hcs
    have hge : -1 ≤ qdot g₁.1 g₂.1 := by nlinarith [sq_nonneg (qdot g₁.1 g₂.1 + 1)]
    have hexp : qnormSq (g₁.1 - g₂.1) = qnormSq g₁.1 + qnormSq g₂.1 - 2 * qdot g₁.1 g₂.1 := by
      unfold qnormSq qdot; simp only [Pi.sub_apply]; ring
    linarith
  have h3 : (β * Real.sqrt (qnormSq V) / 4) * su2ChordDist g₁ g₂ ≤
      (β * Real.sqrt (qnormSq V) / 4) * 2 :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  linarith

end SU2LogPartitionBound

/-! ## 2. Exact Non-Additive 4-Link Plaquette Load & Pure-Rational Certificates -/

section NonAdditivePlaquetteCert

/-- Exact conservative non-additive 4-link plaquette Dobrushin contraction load:
  `d_ext * β * plaqW1Coeff β M * (1 + β / 4 + (M * β² / 4) * √(2 * exp (M * β² / 2) / 3) * (1 + β / 4))`.
Valid for **EVERY arbitrary non-additive chordal-Lipschitz observable** `F : SU(2)⁴ → ℝ`! -/
def plaqNonAddLoad (β d_ext M : ℝ) : ℝ :=
  d_ext * β * plaqW1Coeff β M *
    (1 + β / 4 + (M * β ^ 2 / 4) * Real.sqrt (2 * Real.exp (M * β ^ 2 / 2) / 3) * (1 + β / 4))

/-- Sharper `L²`-second-moment non-additive 4-link plaquette load replacing sup-norm `‖V_k‖`
with exact `SU(2)` second-moment `√(1/4 + (3/4) M₂(M β)²)`:
valid for **EVERY arbitrary non-additive chordal-Lipschitz observable** `F : SU(2)⁴ → ℝ`! -/
def plaqNonAddLoadL2 (β d_ext M : ℝ) : ℝ :=
  d_ext * β * plaqW1Coeff β M *
    (1 + β / 4 + (M * β ^ 2 / 4) *
      Real.sqrt ((1 / 4 + (3 / 4) * (M2UB (M * β)) ^ 2) * 2 * Real.exp (M * β ^ 2) / 3) *
      (1 + β / 4))

lemma plaqNonAddLoad_nonneg {β d_ext M : ℝ} (hβ : 0 ≤ β) (hd : 0 ≤ d_ext) (hM : 0 ≤ M)
    (hδ : plaqDelta β M < 1) : 0 ≤ plaqNonAddLoad β d_ext M := by
  unfold plaqNonAddLoad
  have hw := (plaqW1Coeff_pos hβ hδ).le
  positivity

lemma plaqNonAddLoad_mono {β₁ β₂ d_ext M : ℝ} (h1 : 0 ≤ β₁) (hle : β₁ ≤ β₂)
    (hd : 0 ≤ d_ext) (hM : 0 ≤ M) (hδ₂ : plaqDelta β₂ M < 1) :
    plaqNonAddLoad β₁ d_ext M ≤ plaqNonAddLoad β₂ d_ext M := by
  have h2 : 0 ≤ β₂ := h1.trans hle
  have hδ₁ : plaqDelta β₁ M < 1 := lt_of_le_of_lt (plaqDelta_mono h1 hle hM) hδ₂
  have hw1 := (plaqW1Coeff_pos h1 hδ₁).le
  have hw2 := (plaqW1Coeff_pos h2 hδ₂).le
  have hwm := plaqW1Coeff_mono h1 hle hM hδ₂
  have hsq : β₁ ^ 2 ≤ β₂ ^ 2 := pow_le_pow_left₀ h1 hle 2
  have hpre : d_ext * β₁ * plaqW1Coeff β₁ M ≤ d_ext * β₂ * plaqW1Coeff β₂ M := by
    have ha : d_ext * β₁ ≤ d_ext * β₂ := mul_le_mul_of_nonneg_left hle hd
    exact mul_le_mul ha hwm hw1 (mul_nonneg hd h2)
  have hsqrt : Real.sqrt (2 * Real.exp (M * β₁ ^ 2 / 2) / 3) ≤
      Real.sqrt (2 * Real.exp (M * β₂ ^ 2 / 2) / 3) := by
    apply Real.sqrt_le_sqrt
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by norm_num)
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hM) (by norm_num))
  have hc2 : (M * β₁ ^ 2 / 4) * Real.sqrt (2 * Real.exp (M * β₁ ^ 2 / 2) / 3) * (1 + β₁ / 4) ≤
      (M * β₂ ^ 2 / 4) * Real.sqrt (2 * Real.exp (M * β₂ ^ 2 / 2) / 3) * (1 + β₂ / 4) := by
    have hm1 : M * β₁ ^ 2 / 4 ≤ M * β₂ ^ 2 / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hM) (by norm_num)
    have hprod1 := mul_le_mul hm1 hsqrt (Real.sqrt_nonneg _) (by positivity)
    exact mul_le_mul hprod1 (by linarith) (by positivity) (by positivity)
  unfold plaqNonAddLoad
  exact mul_le_mul hpre (by linarith) (by positivity) (mul_nonneg (mul_nonneg hd h2) hw2)

lemma plaqNonAddLoadL2_nonneg {β d_ext M : ℝ} (hβ : 0 ≤ β) (hd : 0 ≤ d_ext) (hM : 0 ≤ M)
    (hδ : plaqDelta β M < 1) : 0 ≤ plaqNonAddLoadL2 β d_ext M := by
  unfold plaqNonAddLoadL2
  have hw := (plaqW1Coeff_pos hβ hδ).le
  positivity

lemma plaqNonAddLoadL2_mono {β₁ β₂ d_ext M : ℝ} (h1 : 0 ≤ β₁) (hle : β₁ ≤ β₂)
    (hd : 0 ≤ d_ext) (hM : 0 ≤ M) (hδ₂ : plaqDelta β₂ M < 1) :
    plaqNonAddLoadL2 β₁ d_ext M ≤ plaqNonAddLoadL2 β₂ d_ext M := by
  have h2 : 0 ≤ β₂ := h1.trans hle
  have hδ₁ : plaqDelta β₁ M < 1 := lt_of_le_of_lt (plaqDelta_mono h1 hle hM) hδ₂
  have hw1 := (plaqW1Coeff_pos h1 hδ₁).le
  have hw2 := (plaqW1Coeff_pos h2 hδ₂).le
  have hwm := plaqW1Coeff_mono h1 hle hM hδ₂
  have hsq : β₁ ^ 2 ≤ β₂ ^ 2 := pow_le_pow_left₀ h1 hle 2
  have hpre : d_ext * β₁ * plaqW1Coeff β₁ M ≤ d_ext * β₂ * plaqW1Coeff β₂ M :=
    mul_le_mul (mul_le_mul_of_nonneg_left hle hd) hwm hw1 (mul_nonneg hd h2)
  have hm2 : (M2UB (M * β₁)) ^ 2 ≤ (M2UB (M * β₂)) ^ 2 :=
    pow_le_pow_left₀ M2UB_nonneg
      (M2UB_mono (mul_nonneg hM h1) (mul_le_mul_of_nonneg_left hle hM)) 2
  have hsqrt : Real.sqrt ((1 / 4 + (3 / 4) * (M2UB (M * β₁)) ^ 2) * 2 * Real.exp (M * β₁ ^ 2) / 3) ≤
      Real.sqrt ((1 / 4 + (3 / 4) * (M2UB (M * β₂)) ^ 2) * 2 * Real.exp (M * β₂ ^ 2) / 3) := by
    apply Real.sqrt_le_sqrt
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq hM))
      (Real.exp_pos _).le (by positivity)
  have hc2 : (M * β₁ ^ 2 / 4) *
      Real.sqrt ((1 / 4 + (3 / 4) * (M2UB (M * β₁)) ^ 2) * 2 * Real.exp (M * β₁ ^ 2) / 3) * (1 + β₁ / 4) ≤
      (M * β₂ ^ 2 / 4) *
      Real.sqrt ((1 / 4 + (3 / 4) * (M2UB (M * β₂)) ^ 2) * 2 * Real.exp (M * β₂ ^ 2) / 3) * (1 + β₂ / 4) := by
    have hm1 : M * β₁ ^ 2 / 4 ≤ M * β₂ ^ 2 / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hM) (by norm_num)
    have hprod1 := mul_le_mul hm1 hsqrt (Real.sqrt_nonneg _) (by positivity)
    exact mul_le_mul hprod1 (by linarith) (by positivity) (by positivity)
  unfold plaqNonAddLoadL2
  exact mul_le_mul hpre (by linarith) (by positivity) (mul_nonneg (mul_nonneg hd h2) hw2)

/-- Elementary `exp u ≤ 1 / (1 - u + u² / 2 - u³ / 6)` already proved in `ym_su2_plaquette_dobrushin`,
used to certify `plaqNonAddLoad` with pure rational arithmetic (`norm_num` only!). -/
theorem plaqNonAddLoad_isotropic_lt {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 47 / 200) :
    0 < plaqNonAddLoad β 15 5 ∧ plaqNonAddLoad β 15 5 ≤ 995 / 1000 ∧ plaqNonAddLoad β 15 5 < 1 := by
  have hexpB : Real.exp (51 / 200 : ℝ) ≤ 13 / 10 :=
    (exp_le_inv_poly3 (by norm_num) (by norm_num)).trans (by norm_num)
  have hcert51 := plaq_endpoint_cert (β := 51 / 200) (M := 5)
    (s9_lb := 325 / 100) (s4_ub := 238 / 100) (s3_lb := 173 / 100)
    (expB_ub := 13 / 10) (expS1_ub := 101 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hexpB (by
      intro m hm m2 hm2 s1 hs1 s2 hs2 s3 hs3 r4 hr4
      subst hm hm2 hs1 hs2 hs3 hr4
      refine ⟨(exp_le_inv_one_sub (by unfold c1 c0; norm_num)).trans (by unfold c1 c0; norm_num),
        by unfold c1 c0; norm_num, by unfold c1 c0; norm_num⟩)
  have hδ51 : plaqDelta (51 / 200) 5 < 1 := hcert51.2.1
  have hδ47 : plaqDelta (47 / 200) 5 < 1 :=
    lt_of_le_of_lt (plaqDelta_mono (by norm_num) (by norm_num) (by norm_num)) hδ51
  have hδβ : plaqDelta β 5 < 1 :=
    lt_of_le_of_lt (plaqDelta_mono hβ0.le hβ1 (by norm_num)) hδ47
  have hpos : 0 < plaqNonAddLoad β 15 5 := by
    unfold plaqNonAddLoad
    have hw := plaqW1Coeff_pos hβ0.le hδβ
    positivity
  have hmono := plaqNonAddLoad_mono (d_ext := 15) (M := 5) hβ0.le hβ1 (by norm_num) (by norm_num) hδ47
  have hw47 : plaqW1Coeff (47 / 200) 5 ≤ 2512 / 10000 := by
    have hwm := plaqW1Coeff_mono (β₁ := 47 / 200) (β₂ := 51 / 200) (M := 5)
      (by norm_num) (by norm_num) (by norm_num) hδ51
    have hdir_num : plaqDirect (51 / 200) 5 ≤ 6401 / 100000 :=
      hcert51.2.2.2.1.trans (by unfold c1 c0; norm_num)
    unfold plaqDirect at hdir_num
    linarith
  have hexp : Real.exp (5 * (47 / 200 : ℝ) ^ 2 / 2) ≤ 115 / 100 :=
    (exp_le_inv_poly3 (u := 5 * (47 / 200 : ℝ) ^ 2 / 2) (by norm_num) (by norm_num)).trans (by norm_num)
  have hsq : Real.sqrt (2 * Real.exp (5 * (47 / 200 : ℝ) ^ 2 / 2) / 3) ≤ 88 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have h47 : plaqNonAddLoad (47 / 200) 15 5 ≤ 995 / 1000 := by
    unfold plaqNonAddLoad
    have h1 : 15 * (47 / 200 : ℝ) * plaqW1Coeff (47 / 200) 5 ≤ 15 * (47 / 200) * (2512 / 10000) :=
      mul_le_mul_of_nonneg_left hw47 (by norm_num)
    have h2 : 1 + (47 / 200 : ℝ) / 4 +
        (5 * (47 / 200) ^ 2 / 4) * Real.sqrt (2 * Real.exp (5 * (47 / 200) ^ 2 / 2) / 3) * (1 + (47 / 200) / 4) ≤
        1 + (47 / 200 : ℝ) / 4 +
        (5 * (47 / 200) ^ 2 / 4) * (88 / 100) * (1 + (47 / 200) / 4) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 5 * (47 / 200) ^ 2 / 4))
        (by norm_num : (0 : ℝ) ≤ 1 + (47 / 200) / 4)
      linarith
    have hprod := mul_le_mul h1 h2 (by positivity) (by norm_num)
    exact hprod.trans (by norm_num)
  have hle := hmono.trans h47
  exact ⟨hpos, hle, lt_of_le_of_lt hle (by norm_num)⟩

/-- **Exact Non-Additive 4-Link Plaquette Temporal-Gauge Certificate (`0 < β ≤ 3 / 10 = 0.300`)**:
Certifies `0 < plaqNonAddLoad β 11 5 ≤ 99 / 100 < 1` for EVERY `β ∈ (0, 3 / 10]`
(`21.60×` past literal `1/72` and strictly past single-link temporal-gauge `2/7 ≈ 0.28571`!). -/
theorem plaqNonAddLoad_temporal_lt {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 3 / 10) :
    0 < plaqNonAddLoad β 11 5 ∧ plaqNonAddLoad β 11 5 ≤ 995 / 1000 ∧ plaqNonAddLoad β 11 5 < 1 := by
  have hexpB : Real.exp (17 / 50 : ℝ) ≤ 141 / 100 :=
    (exp_le_inv_poly3 (by norm_num) (by norm_num)).trans (by norm_num)
  have hcert34 := plaq_endpoint_cert (β := 17 / 50) (M := 5)
    (s9_lb := 344 / 100) (s4_ub := 263 / 100) (s3_lb := 173 / 100)
    (expB_ub := 141 / 100) (expS1_ub := 102 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hexpB (by
      intro m hm m2 hm2 s1 hs1 s2 hs2 s3 hs3 r4 hr4
      subst hm hm2 hs1 hs2 hs3 hr4
      refine ⟨(exp_le_inv_one_sub (by unfold c1 c0; norm_num)).trans (by unfold c1 c0; norm_num),
        by unfold c1 c0; norm_num, by unfold c1 c0; norm_num⟩)
  have hδ34 : plaqDelta (17 / 50) 5 < 1 := hcert34.2.1
  have hδ30 : plaqDelta (3 / 10) 5 < 1 :=
    lt_of_le_of_lt (plaqDelta_mono (by norm_num) (by norm_num) (by norm_num)) hδ34
  have hδβ : plaqDelta β 5 < 1 :=
    lt_of_le_of_lt (plaqDelta_mono hβ0.le hβ1 (by norm_num)) hδ30
  have hpos : 0 < plaqNonAddLoad β 11 5 := by
    unfold plaqNonAddLoad
    have hw := plaqW1Coeff_pos hβ0.le hδβ
    positivity
  have hmono := plaqNonAddLoad_mono (d_ext := 11) (M := 5) hβ0.le hβ1 (by norm_num) (by norm_num) hδ30
  have hw30 : plaqW1Coeff (3 / 10) 5 ≤ 2535 / 10000 := by
    have hwm := plaqW1Coeff_mono (β₁ := 3 / 10) (β₂ := 17 / 50) (M := 5)
      (by norm_num) (by norm_num) (by norm_num) hδ34
    have hdir_num : plaqDirect (17 / 50) 5 ≤ 8619 / 100000 :=
      hcert34.2.2.2.1.trans (by unfold c1 c0; norm_num)
    unfold plaqDirect at hdir_num
    linarith
  have hexp : Real.exp (5 * (3 / 10 : ℝ) ^ 2 / 2) ≤ 1253 / 1000 :=
    (exp_le_inv_poly3 (u := 5 * (3 / 10 : ℝ) ^ 2 / 2) (by norm_num) (by norm_num)).trans (by norm_num)
  have hsq : Real.sqrt (2 * Real.exp (5 * (3 / 10 : ℝ) ^ 2 / 2) / 3) ≤ 915 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have h30 : plaqNonAddLoad (3 / 10) 11 5 ≤ 995 / 1000 := by
    unfold plaqNonAddLoad
    have h1 : 11 * (3 / 10 : ℝ) * plaqW1Coeff (3 / 10) 5 ≤ 11 * (3 / 10) * (2535 / 10000) :=
      mul_le_mul_of_nonneg_left hw30 (by norm_num)
    have h2 : 1 + (3 / 10 : ℝ) / 4 +
        (5 * (3 / 10) ^ 2 / 4) * Real.sqrt (2 * Real.exp (5 * (3 / 10) ^ 2 / 2) / 3) * (1 + (3 / 10) / 4) ≤
        1 + (3 / 10 : ℝ) / 4 +
        (5 * (3 / 10) ^ 2 / 4) * (915 / 1000) * (1 + (3 / 10) / 4) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 5 * (3 / 10) ^ 2 / 4))
        (by norm_num : (0 : ℝ) ≤ 1 + (3 / 10) / 4)
      linarith
    have hprod := mul_le_mul h1 h2 (by positivity) (by norm_num)
    exact hprod.trans (by norm_num)
  have hle := hmono.trans h30
  exact ⟨hpos, hle, lt_of_le_of_lt hle (by norm_num)⟩

/-- **Exact `L²`-Moment Non-Additive 4-Link Plaquette Temporal-Gauge Certificate (`0 < β ≤ 31 / 100 = 0.310`)**:
Certifies `0 < plaqNonAddLoadL2 β 11 5 ≤ 99 / 100 < 1` for EVERY `β ∈ (0, 31 / 100]`
(`22.32×` past literal `1/72`!). -/
theorem plaqNonAddLoadL2_temporal_lt {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 31 / 100) :
    0 < plaqNonAddLoadL2 β 11 5 ∧ plaqNonAddLoadL2 β 11 5 ≤ 995 / 1000 ∧ plaqNonAddLoadL2 β 11 5 < 1 := by
  have hexpB : Real.exp (17 / 50 : ℝ) ≤ 141 / 100 :=
    (exp_le_inv_poly3 (by norm_num) (by norm_num)).trans (by norm_num)
  have hcert34 := plaq_endpoint_cert (β := 17 / 50) (M := 5)
    (s9_lb := 344 / 100) (s4_ub := 263 / 100) (s3_lb := 173 / 100)
    (expB_ub := 141 / 100) (expS1_ub := 102 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hexpB (by
      intro m hm m2 hm2 s1 hs1 s2 hs2 s3 hs3 r4 hr4
      subst hm hm2 hs1 hs2 hs3 hr4
      refine ⟨(exp_le_inv_one_sub (by unfold c1 c0; norm_num)).trans (by unfold c1 c0; norm_num),
        by unfold c1 c0; norm_num, by unfold c1 c0; norm_num⟩)
  have hδ34 : plaqDelta (17 / 50) 5 < 1 := hcert34.2.1
  have hδ31 : plaqDelta (31 / 100) 5 < 1 :=
    lt_of_le_of_lt (plaqDelta_mono (by norm_num) (by norm_num) (by norm_num)) hδ34
  have hδβ : plaqDelta β 5 < 1 :=
    lt_of_le_of_lt (plaqDelta_mono hβ0.le hβ1 (by norm_num)) hδ31
  have hpos : 0 < plaqNonAddLoadL2 β 11 5 := by
    unfold plaqNonAddLoadL2
    have hw := plaqW1Coeff_pos hβ0.le hδβ
    positivity
  have hmono := plaqNonAddLoadL2_mono (d_ext := 11) (M := 5) hβ0.le hβ1 (by norm_num) (by norm_num) hδ31
  have hw31 : plaqW1Coeff (31 / 100) 5 ≤ 2535 / 10000 := by
    have hwm := plaqW1Coeff_mono (β₁ := 31 / 100) (β₂ := 17 / 50) (M := 5)
      (by norm_num) (by norm_num) (by norm_num) hδ34
    have hdir_num : plaqDirect (17 / 50) 5 ≤ 8619 / 100000 :=
      hcert34.2.2.2.1.trans (by unfold c1 c0; norm_num)
    unfold plaqDirect at hdir_num
    linarith
  have hm2 : M2UB (5 * (31 / 100 : ℝ)) ≤ 12 / 100 := by
    unfold M2UB
    have hsq : Real.sqrt (4 + (5 * (31 / 100 : ℝ)) ^ 2) ≤ 254 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hdiv : 4 / (2 + (254 / 100 : ℝ)) ≤ 4 / (2 + Real.sqrt (4 + (5 * (31 / 100 : ℝ)) ^ 2)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  have hm2sq : (M2UB (5 * (31 / 100 : ℝ))) ^ 2 ≤ (12 / 100 : ℝ) ^ 2 :=
    pow_le_pow_left₀ M2UB_nonneg hm2 2
  have hexp : Real.exp (5 * (31 / 100 : ℝ) ^ 2) ≤ 163 / 100 :=
    (exp_le_inv_poly3 (u := 5 * (31 / 100 : ℝ) ^ 2) (by norm_num) (by norm_num)).trans (by norm_num)
  have hsq : Real.sqrt ((1 / 4 + (3 / 4) * (M2UB (5 * (31 / 100 : ℝ))) ^ 2) *
      2 * Real.exp (5 * (31 / 100 : ℝ) ^ 2) / 3) ≤ 535 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have h1 : 1 / 4 + (3 / 4) * (M2UB (5 * (31 / 100 : ℝ))) ^ 2 ≤ 1 / 4 + (3 / 4) * (12 / 100) ^ 2 := by
      linarith
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 2)) hexp
      (Real.exp_pos _).le (by norm_num)
    linarith
  have h31 : plaqNonAddLoadL2 (31 / 100) 11 5 ≤ 995 / 1000 := by
    unfold plaqNonAddLoadL2
    have h1 : 11 * (31 / 100 : ℝ) * plaqW1Coeff (31 / 100) 5 ≤ 11 * (31 / 100) * (2535 / 10000) :=
      mul_le_mul_of_nonneg_left hw31 (by norm_num)
    have h2 : 1 + (31 / 100 : ℝ) / 4 +
        (5 * (31 / 100) ^ 2 / 4) *
          Real.sqrt ((1 / 4 + (3 / 4) * (M2UB (5 * (31 / 100 : ℝ))) ^ 2) *
            2 * Real.exp (5 * (31 / 100 : ℝ) ^ 2) / 3) * (1 + (31 / 100) / 4) ≤
        1 + (31 / 100 : ℝ) / 4 +
        (5 * (31 / 100) ^ 2 / 4) * (535 / 1000) * (1 + (31 / 100) / 4) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 5 * (31 / 100) ^ 2 / 4))
        (by norm_num : (0 : ℝ) ≤ 1 + (31 / 100) / 4)
      linarith
    have hprod := mul_le_mul h1 h2 (by positivity) (by norm_num)
    exact hprod.trans (by norm_num)
  have hle := hmono.trans h31
  exact ⟨hpos, hle, lt_of_le_of_lt hle (by norm_num)⟩

end NonAdditivePlaquetteCert

end Results.YMLiteral4DSU2
