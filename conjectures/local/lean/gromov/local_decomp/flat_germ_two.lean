module

public import gromov.local_decomp.multiplier24
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
Explicit smooth flat regular germ `f₀ : ℝ² → S³ ⊂ ℝ⁴` (`n = 2, q = s_2 + 1 = 4`):
the Hopf-lift flat surfaces `hopfMap b` for `b ∈ [43/50, 1)`.

Using the orthonormal moving frame `Q = [f, Jf, ∂₀f, J∂₀f]` and `denom_total`,
we evaluate `Multiplier24.hopfMultiplier24` along `hopfMap b` and prove it is
strictly positive everywhere on `ℝ²` for every `b ∈ [43/50, 1)`.
This yields `UniversalRegularFlatGerm 2 4`, `RegularFlatGerm 2 4`, and the
global regularity input reused for `T² → S³ ⊂ ℝ⁴` in `torus_perturb.lean`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Matrix
open Filter Metric Set Topology MvPolynomial
open Gromov Gromov.Jets Gromov.Universal Gromov.Targets Gromov.Nash
open Gromov.LocalDecomp.Multiplier24

namespace Gromov.LocalDecomp.FlatGermTwo

-- ============================================================================
-- Polar rotation helper (eliminates trig phase angles in all inner products)
-- ============================================================================

lemma polar_dot (a b c d φ : ℝ) :
    (a * Real.cos φ - b * Real.sin φ) * (c * Real.cos φ - d * Real.sin φ) +
      (a * Real.sin φ + b * Real.cos φ) * (c * Real.sin φ + d * Real.cos φ) =
      a * c + b * d := by
  calc
    (a * Real.cos φ - b * Real.sin φ) * (c * Real.cos φ - d * Real.sin φ) +
        (a * Real.sin φ + b * Real.cos φ) * (c * Real.sin φ + d * Real.cos φ)
      = (a * c + b * d) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
    _ = a * c + b * d := by rw [Real.sin_sq_add_cos_sq, mul_one]

lemma hasDerivAt_polar_cos {a b θ : ℝ → ℝ} {a' b' θ' s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) (hθ : HasDerivAt θ θ' s) :
    HasDerivAt (fun u => a u * Real.cos (θ u) - b u * Real.sin (θ u))
      ((a' - b s * θ') * Real.cos (θ s) - (b' + a s * θ') * Real.sin (θ s)) s := by
  have hc : HasDerivAt (fun u => Real.cos (θ u)) (-Real.sin (θ s) * θ') s :=
    (Real.hasDerivAt_cos (θ s)).comp s hθ
  have hs : HasDerivAt (fun u => Real.sin (θ u)) (Real.cos (θ s) * θ') s :=
    (Real.hasDerivAt_sin (θ s)).comp s hθ
  convert (ha.mul hc).sub (hb.mul hs) using 1
  ring

lemma hasDerivAt_polar_sin {a b θ : ℝ → ℝ} {a' b' θ' s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) (hθ : HasDerivAt θ θ' s) :
    HasDerivAt (fun u => a u * Real.sin (θ u) + b u * Real.cos (θ u))
      ((a' - b s * θ') * Real.sin (θ s) + (b' + a s * θ') * Real.cos (θ s)) s := by
  have hc : HasDerivAt (fun u => Real.cos (θ u)) (-Real.sin (θ s) * θ') s :=
    (Real.hasDerivAt_cos (θ s)).comp s hθ
  have hs : HasDerivAt (fun u => Real.sin (θ u)) (Real.cos (θ s) * θ') s :=
    (Real.hasDerivAt_sin (θ s)).comp s hθ
  convert (ha.mul hs).add (hb.mul hc) using 1
  ring

-- ============================================================================
-- Hopf flat surface family `hopfMap b : ℝ² → S³ ⊂ ℝ⁴` (`0 < b < 1`)
-- ============================================================================

def hopfQ (b s : ℝ) : ℝ := 4 - b ^ 2 - 3 * b ^ 2 * (Real.sin s) ^ 2
def hopfD (b s : ℝ) : ℝ := 1 - b ^ 2 * (Real.sin s) ^ 2
def hopfR1 (b s : ℝ) : ℝ := Real.sqrt ((1 + b * Real.sin s) / 2)
def hopfR2 (b s : ℝ) : ℝ := Real.sqrt ((1 - b * Real.sin s) / 2)
def hopfPhiDeriv (b s : ℝ) : ℝ := Real.sqrt (hopfQ b s) / hopfD b s
def hopfAlphaDeriv (b s : ℝ) : ℝ := -((1 - b * Real.sin s) / 2) * hopfPhiDeriv b s
def hopfBetaDeriv (b s : ℝ) : ℝ := ((1 + b * Real.sin s) / 2) * hopfPhiDeriv b s
def hopfAlpha (b s : ℝ) : ℝ := ∫ u in (0 : ℝ)..s, hopfAlphaDeriv b u
def hopfBeta (b s : ℝ) : ℝ := ∫ u in (0 : ℝ)..s, hopfBetaDeriv b u

/-- The Hopf-lift flat surface `hopfMap b : ℝ² → S³ ⊂ ℝ⁴`. -/
def hopfMap (b : ℝ) (x : R 2) : R 4 :=
  fun r =>
    match r with
    | ⟨0, _⟩ => hopfR1 b (x 0) * Real.cos (hopfAlpha b (x 0) + x 1)
    | ⟨1, _⟩ => hopfR1 b (x 0) * Real.sin (hopfAlpha b (x 0) + x 1)
    | ⟨2, _⟩ => hopfR2 b (x 0) * Real.cos (hopfBeta b (x 0) + x 1)
    | ⟨3, _⟩ => hopfR2 b (x 0) * Real.sin (hopfBeta b (x 0) + x 1)

/-- The geodesic curvature function `κ_b(s) = 3 b sin s / √(hopfQ b s)`. -/
def hopfKappa (b s : ℝ) : ℝ := 3 * b * Real.sin s / Real.sqrt (hopfQ b s)

section Positivity
variable {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)

lemma sin_sq_le_one (s : ℝ) : (Real.sin s) ^ 2 ≤ 1 := Real.sin_sq_le_one s

lemma hopfQ_pos (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) : 0 < hopfQ b s := by
  unfold hopfQ
  have h1 : b ^ 2 < 1 := by nlinarith
  have h2 : (Real.sin s) ^ 2 ≤ 1 := Real.sin_sq_le_one s
  have h3 : b ^ 2 * (Real.sin s) ^ 2 ≤ b ^ 2 := by nlinarith [sq_nonneg b]
  linarith

lemma hopfD_pos (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) : 0 < hopfD b s := by
  unfold hopfD
  have h1 : b ^ 2 < 1 := by nlinarith
  have h2 : (Real.sin s) ^ 2 ≤ 1 := Real.sin_sq_le_one s
  have h3 : b ^ 2 * (Real.sin s) ^ 2 ≤ b ^ 2 := by nlinarith [sq_nonneg b]
  linarith

lemma one_add_bsin_pos (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) : 0 < (1 + b * Real.sin s) / 2 := by
  have h1 : -1 ≤ Real.sin s := Real.neg_one_le_sin s
  nlinarith

lemma one_sub_bsin_pos (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) : 0 < (1 - b * Real.sin s) / 2 := by
  have h1 : Real.sin s ≤ 1 := Real.sin_le_one s
  nlinarith

lemma hopfR1_pos (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) : 0 < hopfR1 b s :=
  Real.sqrt_pos.mpr (one_add_bsin_pos hb0 hb1 s)

lemma hopfR2_pos (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) : 0 < hopfR2 b s :=
  Real.sqrt_pos.mpr (one_sub_bsin_pos hb0 hb1 s)

lemma hopfR1_sq (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) :
    (hopfR1 b s) ^ 2 = (1 + b * Real.sin s) / 2 :=
  Real.sq_sqrt (le_of_lt (one_add_bsin_pos hb0 hb1 s))

lemma hopfR2_sq (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) :
    (hopfR2 b s) ^ 2 = (1 - b * Real.sin s) / 2 :=
  Real.sq_sqrt (le_of_lt (one_sub_bsin_pos hb0 hb1 s))

lemma hopfR1_sq_add_R2_sq (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) :
    (hopfR1 b s) ^ 2 + (hopfR2 b s) ^ 2 = 1 := by
  rw [hopfR1_sq hb0 hb1 s, hopfR2_sq hb0 hb1 s]; ring

lemma hopfR1_sq_mul_R2_sq (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) :
    (hopfR1 b s) ^ 2 * (hopfR2 b s) ^ 2 = hopfD b s / 4 := by
  rw [hopfR1_sq hb0 hb1 s, hopfR2_sq hb0 hb1 s]; unfold hopfD; ring

end Positivity

-- ============================================================================
-- Smoothness and Derivatives of Scalar Profiles
-- ============================================================================

private lemma contDiff_sqrt_pos {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hpos : ∀ s, 0 < f s) :
    ContDiff ℝ ∞ (fun s => Real.sqrt (f s)) := by
  have heq : (fun s => Real.sqrt (f s)) = fun s => (f s) ^ (1 / 2 : ℝ) := by
    funext s; exact Real.sqrt_eq_rpow (f s)
  rw [heq]
  exact hf.rpow_const_of_ne fun s => ne_of_gt (hpos s)

lemma contDiff_hopfQ (b : ℝ) : ContDiff ℝ ∞ (hopfQ b) := by
  unfold hopfQ
  exact ((contDiff_const.sub contDiff_const).sub
    (contDiff_const.mul (Real.contDiff_sin.pow 2)))

lemma contDiff_hopfD (b : ℝ) : ContDiff ℝ ∞ (hopfD b) := by
  unfold hopfD
  exact contDiff_const.sub (contDiff_const.mul (Real.contDiff_sin.pow 2))

lemma contDiff_hopfR1 {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : ContDiff ℝ ∞ (hopfR1 b) :=
  contDiff_sqrt_pos
    (((contDiff_const.add (contDiff_const.mul Real.contDiff_sin)).div_const 2))
    (one_add_bsin_pos hb0 hb1)

lemma contDiff_hopfR2 {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : ContDiff ℝ ∞ (hopfR2 b) :=
  contDiff_sqrt_pos
    (((contDiff_const.sub (contDiff_const.mul Real.contDiff_sin)).div_const 2))
    (one_sub_bsin_pos hb0 hb1)

lemma contDiff_hopfPhiDeriv {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ContDiff ℝ ∞ (hopfPhiDeriv b) :=
  (contDiff_sqrt_pos (contDiff_hopfQ b) (hopfQ_pos hb0 hb1)).div
    (contDiff_hopfD b) (fun s => ne_of_gt (hopfD_pos hb0 hb1 s))

lemma contDiff_hopfAlphaDeriv {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ContDiff ℝ ∞ (hopfAlphaDeriv b) := by
  unfold hopfAlphaDeriv
  exact (((contDiff_const.sub (contDiff_const.mul Real.contDiff_sin)).div_const 2).neg).mul
    (contDiff_hopfPhiDeriv hb0 hb1)

lemma contDiff_hopfBetaDeriv {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ContDiff ℝ ∞ (hopfBetaDeriv b) := by
  unfold hopfBetaDeriv
  exact ((contDiff_const.add (contDiff_const.mul Real.contDiff_sin)).div_const 2).mul
    (contDiff_hopfPhiDeriv hb0 hb1)

lemma hasDerivAt_hopfAlpha {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) :
    HasDerivAt (hopfAlpha b) (hopfAlphaDeriv b s) s := by
  have hc := (contDiff_hopfAlphaDeriv hb0 hb1).continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 s)
    (hc.stronglyMeasurableAtFilter _ _)
    hc.continuousAt

lemma hasDerivAt_hopfBeta {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) :
    HasDerivAt (hopfBeta b) (hopfBetaDeriv b s) s := by
  have hc := (contDiff_hopfBetaDeriv hb0 hb1).continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 s)
    (hc.stronglyMeasurableAtFilter _ _)
    hc.continuousAt

lemma contDiff_hopfAlpha {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ContDiff ℝ ∞ (hopfAlpha b) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (hasDerivAt_hopfAlpha hb0 hb1 s).differentiableAt, ?_⟩
  have h : deriv (hopfAlpha b) = hopfAlphaDeriv b :=
    funext fun s => (hasDerivAt_hopfAlpha hb0 hb1 s).deriv
  rw [h]
  exact contDiff_hopfAlphaDeriv hb0 hb1

lemma contDiff_hopfBeta {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ContDiff ℝ ∞ (hopfBeta b) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (hasDerivAt_hopfBeta hb0 hb1 s).differentiableAt, ?_⟩
  have h : deriv (hopfBeta b) = hopfBetaDeriv b :=
    funext fun s => (hasDerivAt_hopfBeta hb0 hb1 s).deriv
  rw [h]
  exact contDiff_hopfBetaDeriv hb0 hb1

theorem hopfMap_smooth {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ContDiff ℝ ∞ (hopfMap b) := by
  have hp0 : ContDiff ℝ ∞ (fun x : R 2 => x 0) := contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0
  have hp1 : ContDiff ℝ ∞ (fun x : R 2 => x 1) := contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1
  refine contDiff_pi.mpr fun r => ?_
  fin_cases r
  · exact ((contDiff_hopfR1 hb0 hb1).comp hp0).mul
      (Real.contDiff_cos.comp (((contDiff_hopfAlpha hb0 hb1).comp hp0).add hp1))
  · exact ((contDiff_hopfR1 hb0 hb1).comp hp0).mul
      (Real.contDiff_sin.comp (((contDiff_hopfAlpha hb0 hb1).comp hp0).add hp1))
  · exact ((contDiff_hopfR2 hb0 hb1).comp hp0).mul
      (Real.contDiff_cos.comp (((contDiff_hopfBeta hb0 hb1).comp hp0).add hp1))
  · exact ((contDiff_hopfR2 hb0 hb1).comp hp0).mul
      (Real.contDiff_sin.comp (((contDiff_hopfBeta hb0 hb1).comp hp0).add hp1))

-- Explicit 1st and 2nd derivatives of `r₁, r₂, ϕ', α', β'`
lemma hasDerivAt_hopfQ (b s : ℝ) :
    HasDerivAt (hopfQ b) (-6 * b ^ 2 * Real.sin s * Real.cos s) s := by
  unfold hopfQ
  have hs := ((Real.hasDerivAt_sin s).pow 2).const_mul (3 * b ^ 2)
  convert ((hasDerivAt_const s (4 - b ^ 2)).sub hs) using 1
  ring

lemma hasDerivAt_hopfD (b s : ℝ) :
    HasDerivAt (hopfD b) (-2 * b ^ 2 * Real.sin s * Real.cos s) s := by
  unfold hopfD
  have hs := ((Real.hasDerivAt_sin s).pow 2).const_mul (b ^ 2)
  convert ((hasDerivAt_const s (1 : ℝ)).sub hs) using 1
  ring

lemma hasDerivAt_hopfR1 {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) :
    HasDerivAt (hopfR1 b) (b * Real.cos s / (4 * hopfR1 b s)) s := by
  have h1 : HasDerivAt (fun u => (1 + b * Real.sin u) / 2) (b * Real.cos s / 2) s := by
    exact (((hasDerivAt_const s (1 : ℝ)).add ((Real.hasDerivAt_sin s).const_mul b)).div_const 2).congr_deriv (by ring)
  have hsq := (Real.hasDerivAt_sqrt (ne_of_gt (one_add_bsin_pos hb0 hb1 s))).comp s h1
  refine hsq.congr_deriv ?_
  have hr : hopfR1 b s ≠ 0 := ne_of_gt (hopfR1_pos hb0 hb1 s)
  unfold hopfR1 at hr ⊢
  field_simp; ring

lemma hasDerivAt_hopfR2 {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) :
    HasDerivAt (hopfR2 b) (-b * Real.cos s / (4 * hopfR2 b s)) s := by
  have h1 : HasDerivAt (fun u => (1 - b * Real.sin u) / 2) (-b * Real.cos s / 2) s := by
    exact (((hasDerivAt_const s (1 : ℝ)).sub ((Real.hasDerivAt_sin s).const_mul b)).div_const 2).congr_deriv (by ring)
  have hsq := (Real.hasDerivAt_sqrt (ne_of_gt (one_sub_bsin_pos hb0 hb1 s))).comp s h1
  refine hsq.congr_deriv ?_
  have hr : hopfR2 b s ≠ 0 := ne_of_gt (hopfR2_pos hb0 hb1 s)
  unfold hopfR2 at hr ⊢
  field_simp; ring

lemma hasDerivAt_hopfR1_deriv {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) :
    HasDerivAt (fun u => b * Real.cos u / (4 * hopfR1 b u))
      ((-b * Real.sin s * (4 * hopfR1 b s) - b * Real.cos s * (b * Real.cos s / hopfR1 b s)) /
        (4 * hopfR1 b s) ^ 2) s := by
  have hnum : HasDerivAt (fun u => b * Real.cos u) (-b * Real.sin s) s :=
    ((Real.hasDerivAt_cos s).const_mul b).congr_deriv (by ring)
  have hden : HasDerivAt (fun u => 4 * hopfR1 b u) (b * Real.cos s / hopfR1 b s) s :=
    ((hasDerivAt_hopfR1 hb0 hb1 s).const_mul 4).congr_deriv (by
      have hr := ne_of_gt (hopfR1_pos hb0 hb1 s); field_simp)
  have hne : 4 * hopfR1 b s ≠ 0 := by linarith [hopfR1_pos hb0 hb1 s]
  exact hnum.div hden hne

lemma hasDerivAt_hopfR2_deriv {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) :
    HasDerivAt (fun u => -b * Real.cos u / (4 * hopfR2 b u))
      ((b * Real.sin s * (4 * hopfR2 b s) - (-b * Real.cos s) * (-b * Real.cos s / hopfR2 b s)) /
        (4 * hopfR2 b s) ^ 2) s := by
  have hnum : HasDerivAt (fun u => -b * Real.cos u) (b * Real.sin s) s :=
    ((Real.hasDerivAt_cos s).const_mul (-b)).congr_deriv (by ring)
  have hden : HasDerivAt (fun u => 4 * hopfR2 b u) (-b * Real.cos s / hopfR2 b s) s :=
    ((hasDerivAt_hopfR2 hb0 hb1 s).const_mul 4).congr_deriv (by
      have hr := ne_of_gt (hopfR2_pos hb0 hb1 s); field_simp)
  have hne : 4 * hopfR2 b s ≠ 0 := by linarith [hopfR2_pos hb0 hb1 s]
  exact hnum.div hden hne

def hopfPhiDDeriv (b s : ℝ) : ℝ :=
  b ^ 2 * Real.sin s * Real.cos s * (2 * hopfQ b s - 3 * hopfD b s) /
    ((hopfD b s) ^ 2 * Real.sqrt (hopfQ b s))

lemma hasDerivAt_hopfPhiDeriv {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) :
    HasDerivAt (hopfPhiDeriv b) (hopfPhiDDeriv b s) s := by
  have hQpos := hopfQ_pos hb0 hb1 s
  have hDpos := hopfD_pos hb0 hb1 s
  have hsqQ : HasDerivAt (fun u => Real.sqrt (hopfQ b u))
      (-3 * b ^ 2 * Real.sin s * Real.cos s / Real.sqrt (hopfQ b s)) s := by
    refine ((Real.hasDerivAt_sqrt (ne_of_gt hQpos)).comp s (hasDerivAt_hopfQ b s)).congr_deriv ?_
    have hsq := ne_of_gt (Real.sqrt_pos.mpr hQpos)
    field_simp; ring
  have hdiv : HasDerivAt (hopfPhiDeriv b) _ s := hsqQ.div (hasDerivAt_hopfD b s) (ne_of_gt hDpos)
  refine hdiv.congr_deriv ?_
  unfold hopfPhiDDeriv
  have hsq := ne_of_gt (Real.sqrt_pos.mpr hQpos)
  have hDne := ne_of_gt hDpos
  have hsq2 : Real.sqrt (hopfQ b s) ^ 2 = hopfQ b s := Real.sq_sqrt (le_of_lt hQpos)
  field_simp
  rw [hsq2]
  ring

def hopfAlphaDDeriv (b s : ℝ) : ℝ :=
  (b * Real.cos s / 2) * hopfPhiDeriv b s -
    ((1 - b * Real.sin s) / 2) * hopfPhiDDeriv b s

def hopfBetaDDeriv (b s : ℝ) : ℝ :=
  (b * Real.cos s / 2) * hopfPhiDeriv b s +
    ((1 + b * Real.sin s) / 2) * hopfPhiDDeriv b s

lemma hasDerivAt_hopfAlphaDeriv {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) :
    HasDerivAt (hopfAlphaDeriv b) (hopfAlphaDDeriv b s) s := by
  have h1 : HasDerivAt (fun u => -((1 - b * Real.sin u) / 2)) (b * Real.cos s / 2) s :=
    ((((hasDerivAt_const s (1 : ℝ)).sub
      ((Real.hasDerivAt_sin s).const_mul b)).div_const 2).neg).congr_deriv (by ring)
  have hmul : HasDerivAt (hopfAlphaDeriv b) _ s := h1.mul (hasDerivAt_hopfPhiDeriv hb0 hb1 s)
  refine hmul.congr_deriv ?_
  unfold hopfAlphaDDeriv; ring

lemma hasDerivAt_hopfBetaDeriv {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) :
    HasDerivAt (hopfBetaDeriv b) (hopfBetaDDeriv b s) s := by
  have h1 : HasDerivAt (fun u => (1 + b * Real.sin u) / 2) (b * Real.cos s / 2) s :=
    (((hasDerivAt_const s (1 : ℝ)).add
      ((Real.hasDerivAt_sin s).const_mul b)).div_const 2).congr_deriv (by ring)
  have hmul : HasDerivAt (hopfBetaDeriv b) _ s := h1.mul (hasDerivAt_hopfPhiDeriv hb0 hb1 s)
  refine hmul.congr_deriv ?_
  unfold hopfBetaDDeriv; ring

-- ============================================================================
-- Partial derivatives of `hopfMap b` and flatness
-- ============================================================================

/-- Complex structure `J` on `ℝ⁴ ≅ ℂ²`. -/
def hopfJ (v : R 4) : R 4 :=
  fun r =>
    match r with
    | ⟨0, _⟩ => -v 1
    | ⟨1, _⟩ => v 0
    | ⟨2, _⟩ => -v 3
    | ⟨3, _⟩ => v 2

/-- Explicit `∂₀(hopfMap b)` vector field. -/
def hopfD0 (b : ℝ) (x : R 2) : R 4 :=
  let s := x 0
  let t := x 1
  let r1 := hopfR1 b s
  let r2 := hopfR2 b s
  let r1' := b * Real.cos s / (4 * r1)
  let r2' := -b * Real.cos s / (4 * r2)
  let α := hopfAlpha b s + t
  let β := hopfBeta b s + t
  let α' := hopfAlphaDeriv b s
  let β' := hopfBetaDeriv b s
  fun r =>
    match r with
    | ⟨0, _⟩ => r1' * Real.cos α - (r1 * α') * Real.sin α
    | ⟨1, _⟩ => r1' * Real.sin α + (r1 * α') * Real.cos α
    | ⟨2, _⟩ => r2' * Real.cos β - (r2 * β') * Real.sin β
    | ⟨3, _⟩ => r2' * Real.sin β + (r2 * β') * Real.cos β

/-- Explicit `∂₀²(hopfMap b)` vector field. -/
def hopfD00 (b : ℝ) (x : R 2) : R 4 :=
  let s := x 0
  let t := x 1
  let r1 := hopfR1 b s
  let r2 := hopfR2 b s
  let r1' := b * Real.cos s / (4 * r1)
  let r2' := -b * Real.cos s / (4 * r2)
  let r1'' := (-b * Real.sin s * (4 * r1) - b * Real.cos s * (b * Real.cos s / r1)) / (4 * r1) ^ 2
  let r2'' := (b * Real.sin s * (4 * r2) - (-b * Real.cos s) * (-b * Real.cos s / r2)) / (4 * r2) ^ 2
  let α := hopfAlpha b s + t
  let β := hopfBeta b s + t
  let α' := hopfAlphaDeriv b s
  let β' := hopfBetaDeriv b s
  let α'' := hopfAlphaDDeriv b s
  let β'' := hopfBetaDDeriv b s
  fun r =>
    match r with
    | ⟨0, _⟩ => (r1'' - r1 * α' ^ 2) * Real.cos α - (2 * r1' * α' + r1 * α'') * Real.sin α
    | ⟨1, _⟩ => (r1'' - r1 * α' ^ 2) * Real.sin α + (2 * r1' * α' + r1 * α'') * Real.cos α
    | ⟨2, _⟩ => (r2'' - r2 * β' ^ 2) * Real.cos β - (2 * r2' * β' + r2 * β'') * Real.sin β
    | ⟨3, _⟩ => (r2'' - r2 * β' ^ 2) * Real.sin β + (2 * r2' * β' + r2 * β'') * Real.cos β

/-- Helper computing partial derivative of `g : R 2 → ℝ` along `basisVector i` from 1D `HasDerivAt`. -/
lemma fderiv_basis_of_slice {g : R 2 → ℝ} {x : R 2} (hg : DifferentiableAt ℝ g x) {i : Fin 2} {d : ℝ}
    (hd : HasDerivAt (fun u : ℝ => g (x + u • basisVector i)) d 0) :
    fderiv ℝ g x (basisVector i) = d := by
  have hline : HasDerivAt (fun u : ℝ => x + u • basisVector i) (basisVector i) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (basisVector i)).const_add x).congr_deriv (one_smul ℝ _)
  have h0 : x + (0 : ℝ) • basisVector i = x := by simp
  have hfg : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • basisVector i) := by
    rw [h0]; exact hg.hasFDerivAt
  have hcomp : HasDerivAt (fun u : ℝ => g (x + u • basisVector i))
      (fderiv ℝ g x (basisVector i)) 0 :=
    hfg.comp_hasDerivAt 0 hline
  exact hcomp.unique hd

private lemma fderiv_proj_eq {f : R 2 → R 4} (hf : ContDiff ℝ ∞ f) (x : R 2) (i : Fin 2) (r : Fin 4) :
    fderiv ℝ f x (basisVector i) r = fderiv ℝ (fun y => f y r) x (basisVector i) := by
  have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) r).hasFDerivAt.comp
    x (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  exact (congrArg (fun L : R 2 →L[ℝ] ℝ => L (basisVector i)) h1).symm

private lemma hasDerivAt_shift {f : ℝ → ℝ} {f' a : ℝ} (hf : HasDerivAt f f' a) :
    HasDerivAt (fun u : ℝ => f (a + u)) f' 0 := by
  have h0 : HasDerivAt (fun u : ℝ => a + u) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add a
  have h1 : HasDerivAt (f ∘ fun u => a + u) (f' * 1) 0 := by
    have : a + (0 : ℝ) = a := add_zero a
    exact (this ▸ hf).comp 0 h0
  exact h1.congr_deriv (mul_one f')

lemma hopfMap_fderiv_0 {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (x : R 2) (r : Fin 4) :
    fderiv ℝ (hopfMap b) x (basisVector 0) r = hopfD0 b x r := by
  rw [fderiv_proj_eq (hopfMap_smooth hb0 hb1) x 0 r]
  have hdiff : DifferentiableAt ℝ (fun y => hopfMap b y r) x :=
    ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) r).comp (hopfMap_smooth hb0 hb1)).differentiable
      (by simp) x
  apply fderiv_basis_of_slice hdiff
  have hx0 (u : ℝ) : (x + u • basisVector (0 : Fin 2)) 0 = x 0 + u := by simp [basisVector]
  have hx1 (u : ℝ) : (x + u • basisVector (0 : Fin 2)) 1 = x 1 := by simp [basisVector]
  have hr1 := hasDerivAt_shift (hasDerivAt_hopfR1 hb0 hb1 (x 0))
  have hr2 := hasDerivAt_shift (hasDerivAt_hopfR2 hb0 hb1 (x 0))
  have hα := (hasDerivAt_shift (hasDerivAt_hopfAlpha hb0 hb1 (x 0))).add_const (x 1)
  have hβ := (hasDerivAt_shift (hasDerivAt_hopfBeta hb0 hb1 (x 0))).add_const (x 1)
  fin_cases r <;> dsimp only [hopfMap, hopfD0]
  · have h := hasDerivAt_polar_cos hr1 (hasDerivAt_const (0 : ℝ) (0 : ℝ)) hα
    have hfun : (fun u : ℝ => hopfR1 b ((x + u • basisVector (0 : Fin 2)) 0) *
          Real.cos (hopfAlpha b ((x + u • basisVector (0 : Fin 2)) 0) + (x + u • basisVector (0 : Fin 2)) 1)) =
        fun u : ℝ => hopfR1 b (x 0 + u) * Real.cos (hopfAlpha b (x 0 + u) + x 1) -
          (0 : ℝ) * Real.sin (hopfAlpha b (x 0 + u) + x 1) := by
      funext u; rw [hx0, hx1]; ring
    rw [hfun]; exact h.congr_deriv (by simp)
  · have h := hasDerivAt_polar_sin hr1 (hasDerivAt_const (0 : ℝ) (0 : ℝ)) hα
    have hfun : (fun u : ℝ => hopfR1 b ((x + u • basisVector (0 : Fin 2)) 0) *
          Real.sin (hopfAlpha b ((x + u • basisVector (0 : Fin 2)) 0) + (x + u • basisVector (0 : Fin 2)) 1)) =
        fun u : ℝ => hopfR1 b (x 0 + u) * Real.sin (hopfAlpha b (x 0 + u) + x 1) +
          (0 : ℝ) * Real.cos (hopfAlpha b (x 0 + u) + x 1) := by
      funext u; rw [hx0, hx1]; ring
    rw [hfun]; exact h.congr_deriv (by simp)
  · have h := hasDerivAt_polar_cos hr2 (hasDerivAt_const (0 : ℝ) (0 : ℝ)) hβ
    have hfun : (fun u : ℝ => hopfR2 b ((x + u • basisVector (0 : Fin 2)) 0) *
          Real.cos (hopfBeta b ((x + u • basisVector (0 : Fin 2)) 0) + (x + u • basisVector (0 : Fin 2)) 1)) =
        fun u : ℝ => hopfR2 b (x 0 + u) * Real.cos (hopfBeta b (x 0 + u) + x 1) -
          (0 : ℝ) * Real.sin (hopfBeta b (x 0 + u) + x 1) := by
      funext u; rw [hx0, hx1]; ring
    rw [hfun]; exact h.congr_deriv (by simp)
  · have h := hasDerivAt_polar_sin hr2 (hasDerivAt_const (0 : ℝ) (0 : ℝ)) hβ
    have hfun : (fun u : ℝ => hopfR2 b ((x + u • basisVector (0 : Fin 2)) 0) *
          Real.sin (hopfBeta b ((x + u • basisVector (0 : Fin 2)) 0) + (x + u • basisVector (0 : Fin 2)) 1)) =
        fun u : ℝ => hopfR2 b (x 0 + u) * Real.sin (hopfBeta b (x 0 + u) + x 1) +
          (0 : ℝ) * Real.cos (hopfBeta b (x 0 + u) + x 1) := by
      funext u; rw [hx0, hx1]; ring
    rw [hfun]; exact h.congr_deriv (by simp)

lemma hopfMap_fderiv_1 {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (x : R 2) (r : Fin 4) :
    fderiv ℝ (hopfMap b) x (basisVector 1) r = hopfJ (hopfMap b x) r := by
  rw [fderiv_proj_eq (hopfMap_smooth hb0 hb1) x 1 r]
  have hdiff : DifferentiableAt ℝ (fun y => hopfMap b y r) x :=
    ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) r).comp (hopfMap_smooth hb0 hb1)).differentiable
      (by simp) x
  apply fderiv_basis_of_slice hdiff
  have hx0 (u : ℝ) : (x + u • basisVector (1 : Fin 2)) 0 = x 0 := by simp [basisVector]
  have hx1 (u : ℝ) : (x + u • basisVector (1 : Fin 2)) 1 = x 1 + u := by simp [basisVector]
  fin_cases r <;> dsimp only [hopfMap, hopfJ]
  · have hfun : (fun u : ℝ => hopfR1 b ((x + u • basisVector (1 : Fin 2)) 0) *
          Real.cos (hopfAlpha b ((x + u • basisVector (1 : Fin 2)) 0) + (x + u • basisVector (1 : Fin 2)) 1)) =
        fun u : ℝ => hopfR1 b (x 0) * Real.cos ((hopfAlpha b (x 0) + x 1) + u) := by
      funext u; rw [hx0, hx1, add_assoc]
    rw [hfun]
    exact ((hasDerivAt_shift (Real.hasDerivAt_cos (hopfAlpha b (x 0) + x 1))).const_mul
      (hopfR1 b (x 0))).congr_deriv (by ring)
  · have hfun : (fun u : ℝ => hopfR1 b ((x + u • basisVector (1 : Fin 2)) 0) *
          Real.sin (hopfAlpha b ((x + u • basisVector (1 : Fin 2)) 0) + (x + u • basisVector (1 : Fin 2)) 1)) =
        fun u : ℝ => hopfR1 b (x 0) * Real.sin ((hopfAlpha b (x 0) + x 1) + u) := by
      funext u; rw [hx0, hx1, add_assoc]
    rw [hfun]
    exact ((hasDerivAt_shift (Real.hasDerivAt_sin (hopfAlpha b (x 0) + x 1))).const_mul
      (hopfR1 b (x 0)))
  · have hfun : (fun u : ℝ => hopfR2 b ((x + u • basisVector (1 : Fin 2)) 0) *
          Real.cos (hopfBeta b ((x + u • basisVector (1 : Fin 2)) 0) + (x + u • basisVector (1 : Fin 2)) 1)) =
        fun u : ℝ => hopfR2 b (x 0) * Real.cos ((hopfBeta b (x 0) + x 1) + u) := by
      funext u; rw [hx0, hx1, add_assoc]
    rw [hfun]
    exact ((hasDerivAt_shift (Real.hasDerivAt_cos (hopfBeta b (x 0) + x 1))).const_mul
      (hopfR2 b (x 0))).congr_deriv (by ring)
  · have hfun : (fun u : ℝ => hopfR2 b ((x + u • basisVector (1 : Fin 2)) 0) *
          Real.sin (hopfBeta b ((x + u • basisVector (1 : Fin 2)) 0) + (x + u • basisVector (1 : Fin 2)) 1)) =
        fun u : ℝ => hopfR2 b (x 0) * Real.sin ((hopfBeta b (x 0) + x 1) + u) := by
      funext u; rw [hx0, hx1, add_assoc]
    rw [hfun]
    exact ((hasDerivAt_shift (Real.hasDerivAt_sin (hopfBeta b (x 0) + x 1))).const_mul
      (hopfR2 b (x 0)))

lemma hopfMap_fderiv_00 {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (x : R 2) (r : Fin 4) :
    fderiv ℝ (fun y => fderiv ℝ (hopfMap b) y (basisVector 0) r) x (basisVector 0) =
      hopfD00 b x r := by
  have hfn : (fun y => fderiv ℝ (hopfMap b) y (basisVector 0) r) = fun y => hopfD0 b y r :=
    funext fun y => hopfMap_fderiv_0 hb0 hb1 y r
  rw [hfn]
  have hdiff : DifferentiableAt ℝ (fun y => hopfD0 b y r) x := by
    have hsm : ContDiff ℝ ∞ (fun y => fderiv ℝ (hopfMap b) y (basisVector 0) r) :=
      ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) r).comp
        ((ContinuousLinearMap.apply ℝ (R 4) (basisVector (0 : Fin 2))).contDiff.comp
          ((hopfMap_smooth hb0 hb1).fderiv_right (by simp))))
    rw [hfn] at hsm
    exact hsm.differentiable (by simp) x
  apply fderiv_basis_of_slice hdiff
  have hx0 (u : ℝ) : (x + u • basisVector (0 : Fin 2)) 0 = x 0 + u := by simp [basisVector]
  have hx1 (u : ℝ) : (x + u • basisVector (0 : Fin 2)) 1 = x 1 := by simp [basisVector]
  have hr1 := hasDerivAt_shift (hasDerivAt_hopfR1 hb0 hb1 (x 0))
  have hr2 := hasDerivAt_shift (hasDerivAt_hopfR2 hb0 hb1 (x 0))
  have hr1' := hasDerivAt_shift (hasDerivAt_hopfR1_deriv hb0 hb1 (x 0))
  have hr2' := hasDerivAt_shift (hasDerivAt_hopfR2_deriv hb0 hb1 (x 0))
  have hα := (hasDerivAt_shift (hasDerivAt_hopfAlpha hb0 hb1 (x 0))).add_const (x 1)
  have hβ := (hasDerivAt_shift (hasDerivAt_hopfBeta hb0 hb1 (x 0))).add_const (x 1)
  have hα' := hasDerivAt_shift (hasDerivAt_hopfAlphaDeriv hb0 hb1 (x 0))
  have hβ' := hasDerivAt_shift (hasDerivAt_hopfBetaDeriv hb0 hb1 (x 0))
  have hb1' : HasDerivAt (fun u => hopfR1 b (x 0 + u) * hopfAlphaDeriv b (x 0 + u))
      ((b * Real.cos (x 0) / (4 * hopfR1 b (x 0))) * hopfAlphaDeriv b (x 0) +
        hopfR1 b (x 0) * hopfAlphaDDeriv b (x 0)) 0 :=
    (hr1.fun_mul hα').congr_deriv (by simp)
  have hb2' : HasDerivAt (fun u => hopfR2 b (x 0 + u) * hopfBetaDeriv b (x 0 + u))
      ((-b * Real.cos (x 0) / (4 * hopfR2 b (x 0))) * hopfBetaDeriv b (x 0) +
        hopfR2 b (x 0) * hopfBetaDDeriv b (x 0)) 0 :=
    (hr2.fun_mul hβ').congr_deriv (by simp)
  fin_cases r <;> dsimp only [hopfD0, hopfD00]
  · have h := hasDerivAt_polar_cos hr1' hb1' hα
    have hfun : (fun u : ℝ => b * Real.cos ((x + u • basisVector (0 : Fin 2)) 0) / (4 * hopfR1 b ((x + u • basisVector (0 : Fin 2)) 0)) *
            Real.cos (hopfAlpha b ((x + u • basisVector (0 : Fin 2)) 0) + (x + u • basisVector (0 : Fin 2)) 1) -
          hopfR1 b ((x + u • basisVector (0 : Fin 2)) 0) * hopfAlphaDeriv b ((x + u • basisVector (0 : Fin 2)) 0) *
            Real.sin (hopfAlpha b ((x + u • basisVector (0 : Fin 2)) 0) + (x + u • basisVector (0 : Fin 2)) 1)) =
        fun u : ℝ => (b * Real.cos (x 0 + u) / (4 * hopfR1 b (x 0 + u))) *
            Real.cos (hopfAlpha b (x 0 + u) + x 1) -
          (hopfR1 b (x 0 + u) * hopfAlphaDeriv b (x 0 + u)) *
            Real.sin (hopfAlpha b (x 0 + u) + x 1) := by
      funext u; rw [hx0, hx1]
    rw [hfun]; exact h.congr_deriv (by simp only [add_zero]; ring)
  · have h := hasDerivAt_polar_sin hr1' hb1' hα
    have hfun : (fun u : ℝ => b * Real.cos ((x + u • basisVector (0 : Fin 2)) 0) / (4 * hopfR1 b ((x + u • basisVector (0 : Fin 2)) 0)) *
            Real.sin (hopfAlpha b ((x + u • basisVector (0 : Fin 2)) 0) + (x + u • basisVector (0 : Fin 2)) 1) +
          hopfR1 b ((x + u • basisVector (0 : Fin 2)) 0) * hopfAlphaDeriv b ((x + u • basisVector (0 : Fin 2)) 0) *
            Real.cos (hopfAlpha b ((x + u • basisVector (0 : Fin 2)) 0) + (x + u • basisVector (0 : Fin 2)) 1)) =
        fun u : ℝ => (b * Real.cos (x 0 + u) / (4 * hopfR1 b (x 0 + u))) *
            Real.sin (hopfAlpha b (x 0 + u) + x 1) +
          (hopfR1 b (x 0 + u) * hopfAlphaDeriv b (x 0 + u)) *
            Real.cos (hopfAlpha b (x 0 + u) + x 1) := by
      funext u; rw [hx0, hx1]
    rw [hfun]; exact h.congr_deriv (by simp only [add_zero]; ring)
  · have h := hasDerivAt_polar_cos hr2' hb2' hβ
    have hfun : (fun u : ℝ => -b * Real.cos ((x + u • basisVector (0 : Fin 2)) 0) / (4 * hopfR2 b ((x + u • basisVector (0 : Fin 2)) 0)) *
            Real.cos (hopfBeta b ((x + u • basisVector (0 : Fin 2)) 0) + (x + u • basisVector (0 : Fin 2)) 1) -
          hopfR2 b ((x + u • basisVector (0 : Fin 2)) 0) * hopfBetaDeriv b ((x + u • basisVector (0 : Fin 2)) 0) *
            Real.sin (hopfBeta b ((x + u • basisVector (0 : Fin 2)) 0) + (x + u • basisVector (0 : Fin 2)) 1)) =
        fun u : ℝ => (-b * Real.cos (x 0 + u) / (4 * hopfR2 b (x 0 + u))) *
            Real.cos (hopfBeta b (x 0 + u) + x 1) -
          (hopfR2 b (x 0 + u) * hopfBetaDeriv b (x 0 + u)) *
            Real.sin (hopfBeta b (x 0 + u) + x 1) := by
      funext u; rw [hx0, hx1]
    rw [hfun]; exact h.congr_deriv (by simp only [add_zero]; ring)
  · have h := hasDerivAt_polar_sin hr2' hb2' hβ
    have hfun : (fun u : ℝ => -b * Real.cos ((x + u • basisVector (0 : Fin 2)) 0) / (4 * hopfR2 b ((x + u • basisVector (0 : Fin 2)) 0)) *
            Real.sin (hopfBeta b ((x + u • basisVector (0 : Fin 2)) 0) + (x + u • basisVector (0 : Fin 2)) 1) +
          hopfR2 b ((x + u • basisVector (0 : Fin 2)) 0) * hopfBetaDeriv b ((x + u • basisVector (0 : Fin 2)) 0) *
            Real.cos (hopfBeta b ((x + u • basisVector (0 : Fin 2)) 0) + (x + u • basisVector (0 : Fin 2)) 1)) =
        fun u : ℝ => (-b * Real.cos (x 0 + u) / (4 * hopfR2 b (x 0 + u))) *
            Real.sin (hopfBeta b (x 0 + u) + x 1) +
          (hopfR2 b (x 0 + u) * hopfBetaDeriv b (x 0 + u)) *
            Real.cos (hopfBeta b (x 0 + u) + x 1) := by
      funext u; rw [hx0, hx1]
    rw [hfun]; exact h.congr_deriv (by simp only [add_zero]; ring)

lemma hopfMap_fderiv_01 {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (x : R 2) (r : Fin 4) :
    fderiv ℝ (fun y => fderiv ℝ (hopfMap b) y (basisVector 1) r) x (basisVector 0) =
      hopfJ (hopfD0 b x) r := by
  have hfn : (fun y => fderiv ℝ (hopfMap b) y (basisVector 1) r) =
      fun y => hopfJ (hopfMap b y) r :=
    funext fun y => hopfMap_fderiv_1 hb0 hb1 y r
  rw [hfn]
  have hlin (s : Fin 4) : fderiv ℝ (fun y => hopfMap b y s) x (basisVector 0) = hopfD0 b x s := by
    rw [← fderiv_proj_eq (hopfMap_smooth hb0 hb1) x 0 s]
    exact hopfMap_fderiv_0 hb0 hb1 x s
  fin_cases r
  · change fderiv ℝ (fun y => -(hopfMap b y 1)) x (basisVector 0) = -(hopfD0 b x 1)
    rw [fderiv_fun_neg]; exact congrArg Neg.neg (hlin 1)
  · change fderiv ℝ (fun y => hopfMap b y 0) x (basisVector 0) = hopfD0 b x 0
    exact hlin 0
  · change fderiv ℝ (fun y => -(hopfMap b y 3)) x (basisVector 0) = -(hopfD0 b x 3)
    rw [fderiv_fun_neg]; exact congrArg Neg.neg (hlin 3)
  · change fderiv ℝ (fun y => hopfMap b y 2) x (basisVector 0) = hopfD0 b x 2
    exact hlin 2

lemma hopfMap_fderiv_11 {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (x : R 2) (r : Fin 4) :
    fderiv ℝ (fun y => fderiv ℝ (hopfMap b) y (basisVector 1) r) x (basisVector 1) =
      -(hopfMap b x r) := by
  have hfn : (fun y => fderiv ℝ (hopfMap b) y (basisVector 1) r) =
      fun y => hopfJ (hopfMap b y) r :=
    funext fun y => hopfMap_fderiv_1 hb0 hb1 y r
  rw [hfn]
  have hlin (s : Fin 4) : fderiv ℝ (fun y => hopfMap b y s) x (basisVector 1) =
      hopfJ (hopfMap b x) s := by
    rw [← fderiv_proj_eq (hopfMap_smooth hb0 hb1) x 1 s]
    exact hopfMap_fderiv_1 hb0 hb1 x s
  fin_cases r
  · change fderiv ℝ (fun y => -(hopfMap b y 1)) x (basisVector 1) = -(hopfMap b x 0)
    rw [fderiv_fun_neg]; exact congrArg Neg.neg (hlin 1)
  · change fderiv ℝ (fun y => hopfMap b y 0) x (basisVector 1) = -(hopfMap b x 1)
    exact hlin 0
  · change fderiv ℝ (fun y => -(hopfMap b y 3)) x (basisVector 1) = -(hopfMap b x 2)
    rw [fderiv_fun_neg]; exact congrArg Neg.neg (hlin 3)
  · change fderiv ℝ (fun y => hopfMap b y 2) x (basisVector 1) = -(hopfMap b x 3)
    exact hlin 2

-- ============================================================================
-- Inner products of the moving frame `Q = [f, Jf, ∂₀f, J∂₀f]` and `∂₀²f`
-- ============================================================================

def dot4 (u v : R 4) : ℝ := ∑ r : Fin 4, u r * v r

lemma dot4_J_self (u : R 4) : dot4 u (hopfJ u) = 0 := by
  unfold dot4; rw [Fin.sum_univ_four]; simp [hopfJ]; ring

lemma dot4_J_J (u v : R 4) : dot4 (hopfJ u) (hopfJ v) = dot4 u v := by
  unfold dot4; rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp [hopfJ]; ring

lemma dot4_self_J_swap (u v : R 4) : dot4 u (hopfJ v) = -dot4 (hopfJ u) v := by
  unfold dot4; rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp [hopfJ]; ring

lemma hopf_norm_sq {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (x : R 2) :
    dot4 (hopfMap b x) (hopfMap b x) = 1 := by
  unfold dot4; rw [Fin.sum_univ_four]
  have h1 := polar_dot (hopfR1 b (x 0)) 0 (hopfR1 b (x 0)) 0 (hopfAlpha b (x 0) + x 1)
  have h2 := polar_dot (hopfR2 b (x 0)) 0 (hopfR2 b (x 0)) 0 (hopfBeta b (x 0) + x 1)
  simp only [zero_mul, sub_zero, add_zero] at h1 h2
  have hsum : (hopfMap b x 0 * hopfMap b x 0 + hopfMap b x 1 * hopfMap b x 1) +
      (hopfMap b x 2 * hopfMap b x 2 + hopfMap b x 3 * hopfMap b x 3) =
      (hopfR1 b (x 0)) ^ 2 + (hopfR2 b (x 0)) ^ 2 := by
    simp only [hopfMap]
    linarith [h1, h2]
  rw [show hopfMap b x 0 * hopfMap b x 0 + hopfMap b x 1 * hopfMap b x 1 +
      hopfMap b x 2 * hopfMap b x 2 + hopfMap b x 3 * hopfMap b x 3 =
      (hopfMap b x 0 * hopfMap b x 0 + hopfMap b x 1 * hopfMap b x 1) +
      (hopfMap b x 2 * hopfMap b x 2 + hopfMap b x 3 * hopfMap b x 3) by ring,
    hsum, hopfR1_sq_add_R2_sq hb0 hb1]

lemma hopf_dot_f_D0 {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (x : R 2) :
    dot4 (hopfMap b x) (hopfD0 b x) = 0 := by
  unfold dot4; rw [Fin.sum_univ_four]
  set s := x 0
  have h1 := polar_dot (hopfR1 b s) 0 (b * Real.cos s / (4 * hopfR1 b s))
    (hopfR1 b s * hopfAlphaDeriv b s) (hopfAlpha b s + x 1)
  have h2 := polar_dot (hopfR2 b s) 0 (-b * Real.cos s / (4 * hopfR2 b s))
    (hopfR2 b s * hopfBetaDeriv b s) (hopfBeta b s + x 1)
  simp only [zero_mul, sub_zero, add_zero] at h1 h2
  have hr1 := ne_of_gt (hopfR1_pos hb0 hb1 s)
  have hr2 := ne_of_gt (hopfR2_pos hb0 hb1 s)
  have hval : hopfR1 b s * (b * Real.cos s / (4 * hopfR1 b s)) +
      hopfR2 b s * (-b * Real.cos s / (4 * hopfR2 b s)) = 0 := by
    field_simp; ring
  have hsplit : hopfMap b x 0 * hopfD0 b x 0 + hopfMap b x 1 * hopfD0 b x 1 +
      hopfMap b x 2 * hopfD0 b x 2 + hopfMap b x 3 * hopfD0 b x 3 =
      (hopfMap b x 0 * hopfD0 b x 0 + hopfMap b x 1 * hopfD0 b x 1) +
      (hopfMap b x 2 * hopfD0 b x 2 + hopfMap b x 3 * hopfD0 b x 3) := by ring
  rw [hsplit]
  simp only [hopfMap, hopfD0]
  linarith [h1, h2, hval]

lemma hopf_dot_Jf_D0 {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (x : R 2) :
    dot4 (hopfJ (hopfMap b x)) (hopfD0 b x) = 0 := by
  unfold dot4; rw [Fin.sum_univ_four]
  let s := x 0
  have h1 := polar_dot 0 (hopfR1 b s) (b * Real.cos s / (4 * hopfR1 b s))
    (hopfR1 b s * hopfAlphaDeriv b s) (hopfAlpha b s + x 1)
  have h2 := polar_dot 0 (hopfR2 b s) (-b * Real.cos s / (4 * hopfR2 b s))
    (hopfR2 b s * hopfBetaDeriv b s) (hopfBeta b s + x 1)
  have hval : hopfR1 b s * (hopfR1 b s * hopfAlphaDeriv b s) +
      hopfR2 b s * (hopfR2 b s * hopfBetaDeriv b s) = 0 := by
    have h1sq := hopfR1_sq hb0 hb1 s
    have h2sq := hopfR2_sq hb0 hb1 s
    unfold hopfAlphaDeriv hopfBetaDeriv
    have hrew : hopfR1 b s * (hopfR1 b s * (-((1 - b * Real.sin s) / 2) * hopfPhiDeriv b s)) +
        hopfR2 b s * (hopfR2 b s * ((1 + b * Real.sin s) / 2 * hopfPhiDeriv b s)) =
        (hopfR1 b s ^ 2 * (-((1 - b * Real.sin s) / 2)) +
          hopfR2 b s ^ 2 * ((1 + b * Real.sin s) / 2)) * hopfPhiDeriv b s := by ring
    rw [hrew, h1sq, h2sq]; ring
  have hp1 : hopfJ (hopfMap b x) 0 * hopfD0 b x 0 + hopfJ (hopfMap b x) 1 * hopfD0 b x 1 =
      hopfR1 b s * (hopfR1 b s * hopfAlphaDeriv b s) := by
    dsimp only [hopfJ, hopfMap, hopfD0]; linarith [h1]
  have hp2 : hopfJ (hopfMap b x) 2 * hopfD0 b x 2 + hopfJ (hopfMap b x) 3 * hopfD0 b x 3 =
      hopfR2 b s * (hopfR2 b s * hopfBetaDeriv b s) := by
    dsimp only [hopfJ, hopfMap, hopfD0]; linarith [h2]
  linarith [hp1, hp2, hval]

lemma hopf_dot_D0_D0 {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (x : R 2) :
    dot4 (hopfD0 b x) (hopfD0 b x) = 1 := by
  unfold dot4; rw [Fin.sum_univ_four]
  let s := x 0
  have h1 := polar_dot (b * Real.cos s / (4 * hopfR1 b s)) (hopfR1 b s * hopfAlphaDeriv b s)
    (b * Real.cos s / (4 * hopfR1 b s)) (hopfR1 b s * hopfAlphaDeriv b s) (hopfAlpha b s + x 1)
  have h2 := polar_dot (-b * Real.cos s / (4 * hopfR2 b s)) (hopfR2 b s * hopfBetaDeriv b s)
    (-b * Real.cos s / (4 * hopfR2 b s)) (hopfR2 b s * hopfBetaDeriv b s) (hopfBeta b s + x 1)
  have hr1 := ne_of_gt (hopfR1_pos hb0 hb1 s)
  have hr2 := ne_of_gt (hopfR2_pos hb0 hb1 s)
  have hD := ne_of_gt (hopfD_pos hb0 hb1 s)
  have hQsq : Real.sqrt (hopfQ b s) ^ 2 = hopfQ b s := Real.sq_sqrt (le_of_lt (hopfQ_pos hb0 hb1 s))
  have h1sq := hopfR1_sq hb0 hb1 s
  have h2sq := hopfR2_sq hb0 hb1 s
  have htrig : Real.cos s ^ 2 = 1 - Real.sin s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
  have hval :
      (b * Real.cos s / (4 * hopfR1 b s)) * (b * Real.cos s / (4 * hopfR1 b s)) +
      (hopfR1 b s * hopfAlphaDeriv b s) * (hopfR1 b s * hopfAlphaDeriv b s) +
      ((-b * Real.cos s / (4 * hopfR2 b s)) * (-b * Real.cos s / (4 * hopfR2 b s)) +
      (hopfR2 b s * hopfBetaDeriv b s) * (hopfR2 b s * hopfBetaDeriv b s)) = 1 := by
    unfold hopfAlphaDeriv hopfBetaDeriv hopfPhiDeriv
    field_simp
    have hr14 : hopfR1 b s ^ 4 = (hopfR1 b s ^ 2) ^ 2 := by ring
    have hr24 : hopfR2 b s ^ 4 = (hopfR2 b s ^ 2) ^ 2 := by ring
    rw [hr14, hr24, hQsq, h1sq, h2sq, htrig]
    unfold hopfQ hopfD
    ring
  have hp1 : hopfD0 b x 0 * hopfD0 b x 0 + hopfD0 b x 1 * hopfD0 b x 1 =
      (b * Real.cos s / (4 * hopfR1 b s)) * (b * Real.cos s / (4 * hopfR1 b s)) +
      (hopfR1 b s * hopfAlphaDeriv b s) * (hopfR1 b s * hopfAlphaDeriv b s) := by
    dsimp only [hopfD0]; exact h1
  have hp2 : hopfD0 b x 2 * hopfD0 b x 2 + hopfD0 b x 3 * hopfD0 b x 3 =
      (-b * Real.cos s / (4 * hopfR2 b s)) * (-b * Real.cos s / (4 * hopfR2 b s)) +
      (hopfR2 b s * hopfBetaDeriv b s) * (hopfR2 b s * hopfBetaDeriv b s) := by
    dsimp only [hopfD0]; exact h2
  linarith [hp1, hp2, hval]

/-- Every `hopfMap b` (`0 < b < 1`) is a global flat isometry `ℝ² → ℝ⁴`. -/
theorem hopfMap_flat {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (x : R 2) :
    phi (hopfMap b) x = Torus.flatMetric 2 := by
  funext i j
  fin_cases i <;> fin_cases j
  · change dot4 (fun r => fderiv ℝ (hopfMap b) x (basisVector 0) r)
      (fun r => fderiv ℝ (hopfMap b) x (basisVector 0) r) = 1
    simp_rw [hopfMap_fderiv_0 hb0 hb1 x]
    exact hopf_dot_D0_D0 hb0 hb1 x
  · change dot4 (fun r => fderiv ℝ (hopfMap b) x (basisVector 0) r)
      (fun r => fderiv ℝ (hopfMap b) x (basisVector 1) r) = 0
    simp_rw [hopfMap_fderiv_0 hb0 hb1 x, hopfMap_fderiv_1 hb0 hb1 x]
    have := hopf_dot_Jf_D0 hb0 hb1 x
    unfold dot4 at this ⊢
    simpa [mul_comm] using this
  · change dot4 (fun r => fderiv ℝ (hopfMap b) x (basisVector 1) r)
      (fun r => fderiv ℝ (hopfMap b) x (basisVector 0) r) = 0
    simp_rw [hopfMap_fderiv_0 hb0 hb1 x, hopfMap_fderiv_1 hb0 hb1 x]
    exact hopf_dot_Jf_D0 hb0 hb1 x
  · change dot4 (fun r => fderiv ℝ (hopfMap b) x (basisVector 1) r)
      (fun r => fderiv ℝ (hopfMap b) x (basisVector 1) r) = 1
    simp_rw [hopfMap_fderiv_1 hb0 hb1 x]
    rw [dot4_J_J]
    exact hopf_norm_sq hb0 hb1 x

/-- Product rule for constant `dot4` along `basisVector 0` via 1D slice `HasDerivAt`. -/
private lemma dot4_const_deriv0 {u v : R 2 → R 4} {du dv : R 4} {c : ℝ} {x : R 2}
    (hu : ∀ r, DifferentiableAt ℝ (fun y => u y r) x)
    (hv : ∀ r, DifferentiableAt ℝ (fun y => v y r) x)
    (hdu : ∀ r, fderiv ℝ (fun y => u y r) x (basisVector 0) = du r)
    (hdv : ∀ r, fderiv ℝ (fun y => v y r) x (basisVector 0) = dv r)
    (hconst : ∀ y, dot4 (u y) (v y) = c) :
    dot4 du (v x) + dot4 (u x) dv = 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • basisVector (0 : Fin 2)) (basisVector 0) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (basisVector 0)).const_add x).congr_deriv (one_smul ℝ _)
  have h0 : x + (0 : ℝ) • basisVector (0 : Fin 2) = x := by simp
  have hterm (r : Fin 4) :
      HasDerivAt (fun t : ℝ => u (x + t • basisVector 0) r * v (x + t • basisVector 0) r)
        (du r * v x r + u x r * dv r) 0 := by
    have ha : HasDerivAt (fun t : ℝ => u (x + t • basisVector 0) r) (du r) 0 := by
      rw [← hdu r]
      have hf : HasFDerivAt (fun y => u y r) (fderiv ℝ (fun y => u y r) x)
          (x + (0 : ℝ) • basisVector 0) := by rw [h0]; exact (hu r).hasFDerivAt
      exact hf.comp_hasDerivAt 0 hline
    have hb : HasDerivAt (fun t : ℝ => v (x + t • basisVector 0) r) (dv r) 0 := by
      rw [← hdv r]
      have hf : HasFDerivAt (fun y => v y r) (fderiv ℝ (fun y => v y r) x)
          (x + (0 : ℝ) • basisVector 0) := by rw [h0]; exact (hv r).hasFDerivAt
      exact hf.comp_hasDerivAt 0 hline
    exact (ha.fun_mul hb).congr_deriv (by simp)
  have hsum : HasDerivAt (fun t : ℝ => ∑ r : Fin 4, u (x + t • basisVector 0) r * v (x + t • basisVector 0) r)
      (∑ r : Fin 4, (du r * v x r + u x r * dv r)) 0 :=
    HasDerivAt.fun_sum fun r _ => hterm r
  have hc : HasDerivAt (fun t : ℝ => ∑ r : Fin 4, u (x + t • basisVector 0) r * v (x + t • basisVector 0) r) 0 0 := by
    have heq : (fun t : ℝ => ∑ r : Fin 4, u (x + t • basisVector 0) r * v (x + t • basisVector 0) r) =
        fun _ => c := funext fun t => hconst (x + t • basisVector 0)
    rw [heq]; exact hasDerivAt_const 0 c
  have heq0 := hsum.unique hc
  rw [Finset.sum_add_distrib] at heq0
  exact heq0

private lemma hopfD0_smooth_coord {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (r : Fin 4) :
    ContDiff ℝ ∞ (fun y => hopfD0 b y r) := by
  have hsm : ContDiff ℝ ∞ (fun y => fderiv ℝ (hopfMap b) y (basisVector 0) r) :=
    ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) r).comp
      ((ContinuousLinearMap.apply ℝ (R 4) (basisVector (0 : Fin 2))).contDiff.comp
        ((hopfMap_smooth hb0 hb1).fderiv_right (by simp))))
  have heq : (fun y => fderiv ℝ (hopfMap b) y (basisVector 0) r) = fun y => hopfD0 b y r :=
    funext fun y => hopfMap_fderiv_0 hb0 hb1 y r
  rwa [heq] at hsm

-- Four dot products of `∂₀²f` with the orthonormal frame `[f, Jf, ∂₀f, J∂₀f]`
lemma hopf_dot_f_D00 {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (x : R 2) :
    dot4 (hopfMap b x) (hopfD00 b x) = -1 := by
  have h := dot4_const_deriv0 (u := hopfMap b) (v := hopfD0 b)
    (du := hopfD0 b x) (dv := hopfD00 b x) (c := 0) (x := x)
    (fun r => ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) r).comp (hopfMap_smooth hb0 hb1)).differentiable (by simp) x)
    (fun r => (hopfD0_smooth_coord hb0 hb1 r).differentiable (by simp) x)
    (fun r => by rw [← fderiv_proj_eq (hopfMap_smooth hb0 hb1) x 0 r]; exact hopfMap_fderiv_0 hb0 hb1 x r)
    (fun r => by
      have heq : (fun y => hopfD0 b y r) = fun y => fderiv ℝ (hopfMap b) y (basisVector 0) r :=
        funext fun y => (hopfMap_fderiv_0 hb0 hb1 y r).symm
      rw [heq]; exact hopfMap_fderiv_00 hb0 hb1 x r)
    (hopf_dot_f_D0 hb0 hb1)
  linarith [hopf_dot_D0_D0 hb0 hb1 x]

lemma hopf_dot_Jf_D00 {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (x : R 2) :
    dot4 (hopfJ (hopfMap b x)) (hopfD00 b x) = 0 := by
  have hJ_sm (r : Fin 4) : ContDiff ℝ ∞ (fun y => hopfJ (hopfMap b y) r) := by
    have hsm := hopfMap_smooth hb0 hb1
    fin_cases r
    · exact ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).comp hsm).neg
    · exact (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).comp hsm
    · exact ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 3).comp hsm).neg
    · exact (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 2).comp hsm
  have h := dot4_const_deriv0 (u := fun y => hopfJ (hopfMap b y)) (v := hopfD0 b)
    (du := hopfJ (hopfD0 b x)) (dv := hopfD00 b x) (c := 0) (x := x)
    (fun r => (hJ_sm r).differentiable (by simp) x)
    (fun r => (hopfD0_smooth_coord hb0 hb1 r).differentiable (by simp) x)
    (fun r => by
      have heq : (fun y => hopfJ (hopfMap b y) r) = fun y => fderiv ℝ (hopfMap b) y (basisVector 1) r :=
        funext fun y => (hopfMap_fderiv_1 hb0 hb1 y r).symm
      rw [heq]; exact hopfMap_fderiv_01 hb0 hb1 x r)
    (fun r => by
      have heq : (fun y => hopfD0 b y r) = fun y => fderiv ℝ (hopfMap b) y (basisVector 0) r :=
        funext fun y => (hopfMap_fderiv_0 hb0 hb1 y r).symm
      rw [heq]; exact hopfMap_fderiv_00 hb0 hb1 x r)
    (hopf_dot_Jf_D0 hb0 hb1)
  have hJ0 : dot4 (hopfJ (hopfD0 b x)) (hopfD0 b x) = 0 := by
    have := dot4_J_self (hopfD0 b x)
    unfold dot4 at this ⊢
    simpa [mul_comm] using this
  linarith

lemma hopf_dot_D0_D00 {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (x : R 2) :
    dot4 (hopfD0 b x) (hopfD00 b x) = 0 := by
  have h := dot4_const_deriv0 (u := hopfD0 b) (v := hopfD0 b)
    (du := hopfD00 b x) (dv := hopfD00 b x) (c := 1) (x := x)
    (fun r => (hopfD0_smooth_coord hb0 hb1 r).differentiable (by simp) x)
    (fun r => (hopfD0_smooth_coord hb0 hb1 r).differentiable (by simp) x)
    (fun r => by
      have heq : (fun y => hopfD0 b y r) = fun y => fderiv ℝ (hopfMap b) y (basisVector 0) r :=
        funext fun y => (hopfMap_fderiv_0 hb0 hb1 y r).symm
      rw [heq]; exact hopfMap_fderiv_00 hb0 hb1 x r)
    (fun r => by
      have heq : (fun y => hopfD0 b y r) = fun y => fderiv ℝ (hopfMap b) y (basisVector 0) r :=
        funext fun y => (hopfMap_fderiv_0 hb0 hb1 y r).symm
      rw [heq]; exact hopfMap_fderiv_00 hb0 hb1 x r)
    (hopf_dot_D0_D0 hb0 hb1)
  have hcomm : dot4 (hopfD00 b x) (hopfD0 b x) = dot4 (hopfD0 b x) (hopfD00 b x) := by
    unfold dot4; exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  linarith

private lemma hopf_v2_eq (b s : ℝ) :
    (b * Real.cos s) ^ 2 = 4 * hopfD b s - hopfQ b s := by
  unfold hopfD hopfQ
  nlinarith [Real.sin_sq_add_cos_sq s]

private lemma hopf_kappa_combine {u' v' Q' D' sQ' : ℝ}
    (hD' : D' ≠ 0) (hsQ' : sQ' ≠ 0) (hv' : v' ^ 2 = 4 * D' - Q') :
    u' * Q' ^ 2 / (4 * D' ^ 2 * sQ') + -(u' * v' ^ 2 * (2 * Q' - 3 * D')) / (4 * D' ^ 2 * sQ') +
      (-u' * D' * Q' + 3 * u' * v' ^ 2 * Q') / (4 * D' ^ 2 * sQ') = 3 * u' / sQ' := by
  field_simp
  rw [hv']
  ring

/-- Key geometric identity: `⟨J ∂₀f, ∂₀²f⟩ = 3 b sin s / √(hopfQ b s) = hopfKappa b s`. -/
lemma hopf_dot_JD0_D00 {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (x : R 2) :
    dot4 (hopfJ (hopfD0 b x)) (hopfD00 b x) = hopfKappa b (x 0) := by
  unfold dot4; rw [Fin.sum_univ_four]
  set s := x 0
  set r1 := hopfR1 b s
  set r2 := hopfR2 b s
  set r1' := b * Real.cos s / (4 * r1)
  set r2' := -b * Real.cos s / (4 * r2)
  set r1'' := (-b * Real.sin s * (4 * r1) - b * Real.cos s * (b * Real.cos s / r1)) / (4 * r1) ^ 2
  set r2'' := (b * Real.sin s * (4 * r2) - (-b * Real.cos s) * (-b * Real.cos s / r2)) / (4 * r2) ^ 2
  set α' := hopfAlphaDeriv b s
  set β' := hopfBetaDeriv b s
  set α'' := hopfAlphaDDeriv b s
  set β'' := hopfBetaDDeriv b s
  have h1 := polar_dot (-(r1 * α')) r1' (r1'' - r1 * α' ^ 2) (2 * r1' * α' + r1 * α'')
    (hopfAlpha b s + x 1)
  have h2 := polar_dot (-(r2 * β')) r2' (r2'' - r2 * β' ^ 2) (2 * r2' * β' + r2 * β'')
    (hopfBeta b s + x 1)
  have hsplit :
      hopfJ (hopfD0 b x) 0 * hopfD00 b x 0 + hopfJ (hopfD0 b x) 1 * hopfD00 b x 1 +
      hopfJ (hopfD0 b x) 2 * hopfD00 b x 2 + hopfJ (hopfD0 b x) 3 * hopfD00 b x 3 =
      (hopfJ (hopfD0 b x) 0 * hopfD00 b x 0 + hopfJ (hopfD0 b x) 1 * hopfD00 b x 1) +
      (hopfJ (hopfD0 b x) 2 * hopfD00 b x 2 + hopfJ (hopfD0 b x) 3 * hopfD00 b x 3) := by ring
  have hpair1 : hopfJ (hopfD0 b x) 0 * hopfD00 b x 0 + hopfJ (hopfD0 b x) 1 * hopfD00 b x 1 =
      -(r1 * α') * (r1'' - r1 * α' ^ 2) + r1' * (2 * r1' * α' + r1 * α'') := by
    rw [← h1]; simp only [hopfJ, hopfD0, hopfD00]; ring
  have hpair2 : hopfJ (hopfD0 b x) 2 * hopfD00 b x 2 + hopfJ (hopfD0 b x) 3 * hopfD00 b x 3 =
      -(r2 * β') * (r2'' - r2 * β' ^ 2) + r2' * (2 * r2' * β' + r2 * β'') := by
    rw [← h2]; simp only [hopfJ, hopfD0, hopfD00]; ring
  rw [hsplit, hpair1, hpair2]
  have hr1_ne : r1 ≠ 0 := ne_of_gt (hopfR1_pos hb0 hb1 s)
  have hr2_ne : r2 ≠ 0 := ne_of_gt (hopfR2_pos hb0 hb1 s)
  have hD_ne : hopfD b s ≠ 0 := ne_of_gt (hopfD_pos hb0 hb1 s)
  have hQ_pos : 0 < hopfQ b s := hopfQ_pos hb0 hb1 s
  have hsqQ_ne : Real.sqrt (hopfQ b s) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hQ_pos)
  have hsqQ_sq : Real.sqrt (hopfQ b s) ^ 2 = hopfQ b s := Real.sq_sqrt (le_of_lt hQ_pos)
  have hr1_sq : r1 ^ 2 = (1 + b * Real.sin s) / 2 := hopfR1_sq hb0 hb1 s
  have hr2_sq : r2 ^ 2 = (1 - b * Real.sin s) / 2 := hopfR2_sq hb0 hb1 s
  set u := b * Real.sin s
  set v := b * Real.cos s
  set Q := hopfQ b s
  set D := hopfD b s
  set sQ := Real.sqrt Q
  have hD_eq : D = 1 - u ^ 2 := by unfold D hopfD u; ring
  have hsq4 : sQ ^ 4 = Q ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsqQ_sq]
  have hstep1 :
      -(r1 * α') * (r1'' - r1 * α' ^ 2) + r1' * (2 * r1' * α' + r1 * α'') +
      (-(r2 * β') * (r2'' - r2 * β' ^ 2) + r2' * (2 * r2' * β' + r2 * β'')) =
      (r1 ^ 2 * α' ^ 3 + r2 ^ 2 * β' ^ 3) +
      (r1 * r1' * α'' + r2 * r2' * β'') +
      ((2 * r1' ^ 2 - r1 * r1'') * α' + (2 * r2' ^ 2 - r2 * r2'') * β') := by ring
  rw [hstep1]
  have hterm1 : r1 ^ 2 * α' ^ 3 + r2 ^ 2 * β' ^ 3 = u * Q ^ 2 / (4 * D ^ 2 * sQ) := by
    change r1 ^ 2 * (-((1 - u) / 2) * (sQ / D)) ^ 3 + r2 ^ 2 * (((1 + u) / 2) * (sQ / D)) ^ 3 = _
    field_simp
    rw [hr1_sq, hr2_sq, hD_eq, hsq4]
    ring
  have hterm2 : r1 * r1' * α'' + r2 * r2' * β'' =
      -(u * v ^ 2 * (2 * Q - 3 * D)) / (4 * D ^ 2 * sQ) := by
    have hrr1 : r1 * r1' = v / 4 := by unfold r1' v; field_simp
    have hrr2 : r2 * r2' = -(v / 4) := by unfold r2' v; field_simp
    have hsub : α'' - β'' = -hopfPhiDDeriv b s := by
      unfold α'' β'' hopfAlphaDDeriv hopfBetaDDeriv; ring
    rw [hrr1, hrr2]
    have hlhs : v / 4 * α'' + -(v / 4) * β'' = -(v / 4) * hopfPhiDDeriv b s := by
      linarith [congrArg (fun z => (v / 4) * z) hsub]
    rw [hlhs]
    unfold hopfPhiDDeriv
    change -(v / 4) * (b ^ 2 * Real.sin s * Real.cos s * (2 * Q - 3 * D) / (D ^ 2 * sQ)) = _
    have huv : b ^ 2 * Real.sin s * Real.cos s = u * v := by unfold u v; ring
    rw [huv]; field_simp
  have hterm3 : (2 * r1' ^ 2 - r1 * r1'') * α' + (2 * r2' ^ 2 - r2 * r2'') * β' =
      (-u * D * Q + 3 * u * v ^ 2 * Q) / (4 * D ^ 2 * sQ) := by
    have hp1 : 2 * r1' ^ 2 - r1 * r1'' = u / 4 + 3 * v ^ 2 / (16 * r1 ^ 2) := by
      unfold r1' r1'' u v; field_simp; ring
    have hp2 : 2 * r2' ^ 2 - r2 * r2'' = -u / 4 + 3 * v ^ 2 / (16 * r2 ^ 2) := by
      unfold r2' r2'' u v; field_simp; ring
    rw [hp1, hp2]
    change (u / 4 + 3 * v ^ 2 / (16 * r1 ^ 2)) * (-((1 - u) / 2) * (sQ / D)) +
      (-u / 4 + 3 * v ^ 2 / (16 * r2 ^ 2)) * (((1 + u) / 2) * (sQ / D)) = _
    rw [hr1_sq, hr2_sq]
    have h1u : 1 + u ≠ 0 := by linarith [one_add_bsin_pos hb0 hb1 s]
    have h2u : 1 - u ≠ 0 := by linarith [one_sub_bsin_pos hb0 hb1 s]
    field_simp
    rw [hD_eq, hsqQ_sq]
    ring
  rw [hterm1, hterm2, hterm3]
  have hkap : hopfKappa b s = 3 * u / sQ := by
    change 3 * b * Real.sin s / Real.sqrt (hopfQ b s) = 3 * (b * Real.sin s) / Real.sqrt (hopfQ b s)
    ring
  rw [hkap]
  exact hopf_kappa_combine hD_ne hsqQ_ne (hopf_v2_eq b s)

-- ============================================================================
-- Moving frame determinant and evaluation of `c₀, c₁, c₂, c₃, c₄`
-- ============================================================================

/-- The `4 × 4` orthogonal moving frame matrix `Q(x) = [f, Jf, ∂₀f, J∂₀f]`. -/
def hopfFrame (b : ℝ) (x : R 2) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c =>
    match c with
    | ⟨0, _⟩ => hopfMap b x r
    | ⟨1, _⟩ => hopfJ (hopfMap b x) r
    | ⟨2, _⟩ => hopfD0 b x r
    | ⟨3, _⟩ => hopfJ (hopfD0 b x) r

lemma hopfFrame_ortho {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (x : R 2) :
    (hopfFrame b x)ᵀ * hopfFrame b x = 1 := by
  ext i j
  change dot4 (fun r => hopfFrame b x r i) (fun r => hopfFrame b x r j) = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
  have hcomm : ∀ u v : R 4, dot4 u v = dot4 v u := fun u v => by
    unfold dot4; exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  have h1 : dot4 (hopfMap b x) (hopfMap b x) = 1 := hopf_norm_sq hb0 hb1 x
  have h2 : dot4 (hopfD0 b x) (hopfD0 b x) = 1 := hopf_dot_D0_D0 hb0 hb1 x
  have h3 : dot4 (hopfMap b x) (hopfD0 b x) = 0 := hopf_dot_f_D0 hb0 hb1 x
  have h4 : dot4 (hopfJ (hopfMap b x)) (hopfD0 b x) = 0 := hopf_dot_Jf_D0 hb0 hb1 x
  fin_cases i <;> fin_cases j <;> simp only [hopfFrame, Matrix.of_apply, Matrix.one_apply,
    Fin.mk.injEq, ↓reduceIte, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff]
  · exact h1
  · exact dot4_J_self _
  · exact h3
  · rw [dot4_self_J_swap, h4, neg_zero]
  · rw [hcomm]; exact dot4_J_self _
  · rw [dot4_J_J]; exact h1
  · exact h4
  · rw [dot4_J_J]; exact h3
  · rw [hcomm]; exact h3
  · rw [hcomm]; exact h4
  · exact h2
  · exact dot4_J_self _
  · rw [hcomm, dot4_self_J_swap, h4, neg_zero]
  · rw [dot4_J_J, hcomm]; exact h3
  · rw [hcomm]; exact dot4_J_self _
  · rw [dot4_J_J]; exact h2

lemma hopfFrame_det_sq {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (x : R 2) :
    (hopfFrame b x).det ^ 2 = 1 := by
  have h := congrArg Matrix.det (hopfFrame_ortho hb0 hb1 x)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  linarith [sq (hopfFrame b x).det]

lemma hopfFrame_det_const {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ∀ x : R 2, (hopfFrame b x).det = (hopfFrame b 0).det := by
  have hcont : Continuous (fun x : R 2 => (hopfFrame b x).det) := by
    apply Continuous.matrix_det
    refine continuous_matrix fun r c => ?_
    have hsm := hopfMap_smooth hb0 hb1
    have hD0_sm (s : Fin 4) : ContDiff ℝ ∞ (fun y => hopfD0 b y s) := by
      have h1 : ContDiff ℝ ∞ (fun y => fderiv ℝ (hopfMap b) y (basisVector 0) s) :=
        ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) s).comp
          ((ContinuousLinearMap.apply ℝ (R 4) (basisVector (0 : Fin 2))).contDiff.comp
            (hsm.fderiv_right (by simp))))
      have heq : (fun y => fderiv ℝ (hopfMap b) y (basisVector 0) s) = fun y => hopfD0 b y s :=
        funext fun y => hopfMap_fderiv_0 hb0 hb1 y s
      rwa [heq] at h1
    fin_cases c
    · exact ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) r).comp hsm).continuous
    · fin_cases r
      · exact ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).comp hsm).neg.continuous
      · exact ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).comp hsm).continuous
      · exact ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 3).comp hsm).neg.continuous
      · exact ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 2).comp hsm).continuous
    · exact (hD0_sm r).continuous
    · fin_cases r
      · exact (hD0_sm 1).neg.continuous
      · exact (hD0_sm 0).continuous
      · exact (hD0_sm 3).neg.continuous
      · exact (hD0_sm 2).continuous
  intro x
  have hmem : ∀ y : R 2, (hopfFrame b y).det = 1 ∨ (hopfFrame b y).det = -1 := fun y =>
    sq_eq_one_iff.mp (hopfFrame_det_sq hb0 hb1 y)
  have hclopen : IsClopen {y : R 2 | (hopfFrame b y).det = (hopfFrame b 0).det} := by
    constructor
    · exact isClosed_eq hcont continuous_const
    · have heq : {y : R 2 | (hopfFrame b y).det = (hopfFrame b 0).det} =
          {y : R 2 | (hopfFrame b y).det ≠ -(hopfFrame b 0).det} := by
        ext y
        rcases hmem 0 with h0 | h0 <;> rcases hmem y with hy | hy <;> norm_num [h0, hy]
      rw [heq]
      exact isOpen_ne_fun hcont continuous_const
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · exfalso
    have : (0 : R 2) ∈ ({y : R 2 | (hopfFrame b y).det = (hopfFrame b 0).det} : Set (R 2)) := rfl
    rw [hemp] at this
    exact this
  · have : x ∈ ({y : R 2 | (hopfFrame b y).det = (hopfFrame b 0).det} : Set (R 2)) := by
      rw [huniv]; trivial
    exact this

/-- Model `4 × 5` matrix `A(κ) = Qᵀ M_eval`. -/
def modelMatA (κ : ℝ) : Matrix (Fin 4) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 0 then -1
    else if i.val = 0 ∧ j.val = 2 then -1
    else if i.val = 1 ∧ j.val = 4 then 1
    else if i.val = 2 ∧ j.val = 3 then 1
    else if i.val = 3 ∧ j.val = 0 then κ
    else if i.val = 3 ∧ j.val = 1 then 2
    else 0

lemma hopf_eval_matM {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (x : R 2) :
    (hopfFrame b x)ᵀ *
      Matrix.of (fun r k => denom (matM r k) 5 (jet 5 (hopfMap b) x)) =
      modelMatA (hopfKappa b (x 0)) := by
  have hsm := hopfMap_smooth hb0 hb1
  have hcol (r : Fin 4) (k : Fin 5) :
      denom (matM r k) 5 (jet 5 (hopfMap b) x) =
        match k with
        | ⟨0, _⟩ => hopfD00 b x r
        | ⟨1, _⟩ => 2 * hopfJ (hopfD0 b x) r
        | ⟨2, _⟩ => -(hopfMap b x r)
        | ⟨3, _⟩ => hopfD0 b x r
        | ⟨4, _⟩ => hopfJ (hopfMap b x) r := by
    fin_cases k
    · change denom (total 4 0 (U (n := 2) (q := 4) r 0)) 5 (jet 5 (hopfMap b) x) = _
      simp only [denom, U, total_X, aeval_X]
      rw [gather_pair (by decide : 2 ≤ 5) hsm x r 0 0, hopfMap_fderiv_00 hb0 hb1 x r]
    · change denom (2 * total 4 0 (U (n := 2) (q := 4) r 1)) 5 (jet 5 (hopfMap b) x) = _
      simp only [denom, U, total_X, map_mul, map_ofNat, aeval_X]
      rw [gather_pair (by decide : 2 ≤ 5) hsm x r 0 1, hopfMap_fderiv_01 hb0 hb1 x r]
    · change denom (total 4 1 (U (n := 2) (q := 4) r 1)) 5 (jet 5 (hopfMap b) x) = _
      simp only [denom, U, total_X, aeval_X]
      rw [gather_pair (by decide : 2 ≤ 5) hsm x r 1 1, hopfMap_fderiv_11 hb0 hb1 x r]
    · change denom (U (n := 2) (q := 4) r 0) 5 (jet 5 (hopfMap b) x) = _
      simp only [denom, U, aeval_X]
      rw [gather_unitMI (by decide : 1 ≤ 5) hsm x r 0, hopfMap_fderiv_0 hb0 hb1 x r]
    · change denom (U (n := 2) (q := 4) r 1) 5 (jet 5 (hopfMap b) x) = _
      simp only [denom, U, aeval_X]
      rw [gather_unitMI (by decide : 1 ≤ 5) hsm x r 1, hopfMap_fderiv_1 hb0 hb1 x r]
  have hcomm : ∀ u v : R 4, dot4 u v = dot4 v u := fun u v => by
    unfold dot4; exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, hcol]
  have h1 := hopf_norm_sq hb0 hb1 x
  have h2 := hopf_dot_D0_D0 hb0 hb1 x
  have h3 := hopf_dot_f_D0 hb0 hb1 x
  have h4 := hopf_dot_Jf_D0 hb0 hb1 x
  have hd0 := hopf_dot_f_D00 hb0 hb1 x
  have hd1 := hopf_dot_Jf_D00 hb0 hb1 x
  have hd2 := hopf_dot_D0_D00 hb0 hb1 x
  have hd3 := hopf_dot_JD0_D00 hb0 hb1 x
  have hscale2 (u v : R 4) : (∑ r : Fin 4, u r * (2 * v r)) = 2 * dot4 u v := by
    unfold dot4; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
  have hneg (u v : R 4) : (∑ r : Fin 4, u r * -(v r)) = -dot4 u v := by
    unfold dot4; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
  fin_cases i <;> fin_cases j <;> simp only [hopfFrame, modelMatA, Matrix.of_apply,
    Fin.isValue, and_self, and_false, false_and, ↓reduceIte, OfNat.zero_ne_ofNat,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff]
  -- Row 0 (f)
  · exact hd0
  · rw [hscale2, dot4_self_J_swap, h4]; ring
  · rw [hneg, h1]
  · exact h3
  · exact dot4_J_self _
  -- Row 1 (Jf)
  · exact hd1
  · rw [hscale2, dot4_J_J, h3]; ring
  · rw [hneg, hcomm, dot4_J_self]; ring
  · exact h4
  · rw [show (∑ r : Fin 4, hopfJ (hopfMap b x) r * hopfJ (hopfMap b x) r) =
      dot4 (hopfJ (hopfMap b x)) (hopfJ (hopfMap b x)) from rfl, dot4_J_J, h1]
  -- Row 2 (∂₀f)
  · exact hd2
  · rw [hscale2, dot4_J_self]; ring
  · rw [hneg, hcomm, h3]; ring
  · exact h2
  · rw [show (∑ r : Fin 4, hopfD0 b x r * hopfJ (hopfMap b x) r) =
      dot4 (hopfD0 b x) (hopfJ (hopfMap b x)) from rfl, hcomm, h4]
  -- Row 3 (J ∂₀f)
  · exact hd3
  · rw [hscale2, dot4_J_J, h2]; ring
  · rw [hneg, hcomm, dot4_self_J_swap, h4]; ring
  · rw [show (∑ r : Fin 4, hopfJ (hopfD0 b x) r * hopfD0 b x r) =
      dot4 (hopfJ (hopfD0 b x)) (hopfD0 b x) from rfl, hcomm, dot4_J_self]
  · rw [show (∑ r : Fin 4, hopfJ (hopfD0 b x) r * hopfJ (hopfMap b x) r) =
      dot4 (hopfJ (hopfD0 b x)) (hopfJ (hopfMap b x)) from rfl, dot4_J_J, hcomm, h3]

lemma modelMatA_minors (κ : ℝ) :
    ((modelMatA κ).submatrix id (Fin.succAbove 0)).det = -2 ∧
    ((modelMatA κ).submatrix id (Fin.succAbove 1)).det = -κ ∧
    ((modelMatA κ).submatrix id (Fin.succAbove 2)).det = 2 ∧
    ((modelMatA κ).submatrix id (Fin.succAbove 3)).det = 0 ∧
    ((modelMatA κ).submatrix id (Fin.succAbove 4)).det = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, modelMatA, Fin.succAbove]

lemma hopf_eval_cMinors {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (x : R 2) :
    let σ := (hopfFrame b 0).det
    denom c0 5 (jet 5 (hopfMap b) x) = -2 * σ ∧
    denom c1 5 (jet 5 (hopfMap b) x) = σ * hopfKappa b (x 0) ∧
    denom c2 5 (jet 5 (hopfMap b) x) = 2 * σ ∧
    denom c3 5 (jet 5 (hopfMap b) x) = 0 ∧
    denom c4 5 (jet 5 (hopfMap b) x) = 0 := by
  set σ := (hopfFrame b 0).det
  have hdet (k : Fin 5) :
      denom (cMinor k) 5 (jet 5 (hopfMap b) x) =
        (-1 : ℝ) ^ k.val * σ * ((modelMatA (hopfKappa b (x 0))).submatrix id k.succAbove).det := by
    let ev : RingX 2 4 →ₐ[ℝ] ℝ := MvPolynomial.aeval (gather 5 (jet 5 (hopfMap b) x))
    have hmap : ev (delCol k).det = ((delCol k).map ev.toRingHom).det :=
      RingHom.map_det ev.toRingHom (delCol k)
    have hM : Matrix.of (fun r j => denom (matM r j) 5 (jet 5 (hopfMap b) x)) =
        hopfFrame b x * modelMatA (hopfKappa b (x 0)) := by
      have hQT := hopf_eval_matM hb0 hb1 x
      have hortho := hopfFrame_ortho hb0 hb1 x
      have hQQT : hopfFrame b x * (hopfFrame b x)ᵀ = 1 :=
        mul_eq_one_comm.mp hortho
      calc
        Matrix.of (fun r j => denom (matM r j) 5 (jet 5 (hopfMap b) x))
          = 1 * Matrix.of (fun r j => denom (matM r j) 5 (jet 5 (hopfMap b) x)) :=
            (Matrix.one_mul _).symm
        _ = (hopfFrame b x * (hopfFrame b x)ᵀ) *
              Matrix.of (fun r j => denom (matM r j) 5 (jet 5 (hopfMap b) x)) := by rw [hQQT]
        _ = hopfFrame b x *
              ((hopfFrame b x)ᵀ * Matrix.of (fun r j => denom (matM r j) 5 (jet 5 (hopfMap b) x))) :=
            Matrix.mul_assoc _ _ _
        _ = hopfFrame b x * modelMatA (hopfKappa b (x 0)) := by rw [hQT]
    have hsub : (delCol k).map ev.toRingHom =
        hopfFrame b x * (modelMatA (hopfKappa b (x 0))).submatrix id k.succAbove := by
      ext r j
      have hEntry := congrFun (congrFun hM r) (k.succAbove j)
      simpa [ev, delCol, denom, Matrix.mul_apply] using hEntry
    unfold cMinor denom
    change ev ((-1 : RingX 2 4) ^ k.val * (delCol k).det) = _
    rw [map_mul, map_pow, map_neg, map_one, hmap, hsub, Matrix.det_mul, hopfFrame_det_const hb0 hb1 x]
    ring
  obtain ⟨m0, m1, m2, m3, m4⟩ := modelMatA_minors (hopfKappa b (x 0))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change denom (cMinor 0) _ _ = _; rw [hdet 0, m0]; norm_num; ring
  · change denom (cMinor 1) _ _ = _; rw [hdet 1, m1]; norm_num
  · change denom (cMinor 2) _ _ = _; rw [hdet 2, m2]; norm_num; ring
  · change denom (cMinor 3) _ _ = _; rw [hdet 3, m3]; norm_num
  · change denom (cMinor 4) _ _ = _; rw [hdet 4, m4]; norm_num

-- ============================================================================
-- Evaluation of `Ω₂₄`, `Ω₂₄,₁` via `denom_total` and strict positivity
-- ============================================================================

/-- Profile `g_b(s) = 2 κ'_b(s) / (4 + κ_b(s)^2) = 6 b (4 - b^2) cos s / (√Q(s) R(s))`. -/
def hopfR (b s : ℝ) : ℝ := 16 - 4 * b ^ 2 - 3 * b ^ 2 * (Real.sin s) ^ 2

def hopfG (b s : ℝ) : ℝ := 6 * b * (4 - b ^ 2) / (Real.sqrt (hopfQ b s) * hopfR b s)

def hopfProf (b s : ℝ) : ℝ := hopfG b s * Real.cos s

def hopfH (b t : ℝ) : ℝ :=
  b ^ 2 * (1 - t) * (3 / (4 - b ^ 2 - 3 * b ^ 2 * t) + 6 / (16 - 4 * b ^ 2 - 3 * b ^ 2 * t)) - 1

lemma hopfR_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) : 0 < hopfR b s := by
  unfold hopfR
  have h1 : b ^ 2 < 1 := by nlinarith
  have h2 : (Real.sin s) ^ 2 ≤ 1 := Real.sin_sq_le_one s
  have h3 : b ^ 2 * (Real.sin s) ^ 2 ≤ b ^ 2 := by nlinarith [sq_nonneg b]
  linarith

lemma hopfG_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) : 0 < hopfG b s := by
  unfold hopfG
  have h1 : 0 < 6 * b * (4 - b ^ 2) := by nlinarith
  have h2 : 0 < Real.sqrt (hopfQ b s) * hopfR b s :=
    mul_pos (Real.sqrt_pos.mpr (hopfQ_pos hb0 hb1 s)) (hopfR_pos hb0 hb1 s)
  exact div_pos h1 h2

lemma four_add_kappa_sq {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) :
    4 + (hopfKappa b s) ^ 2 = hopfR b s / hopfQ b s := by
  unfold hopfKappa hopfR
  have hQpos := hopfQ_pos hb0 hb1 s
  have hQne := ne_of_gt hQpos
  have hsq : Real.sqrt (hopfQ b s) ^ 2 = hopfQ b s := Real.sq_sqrt (le_of_lt hQpos)
  rw [div_pow, hsq]
  unfold hopfQ at hQne ⊢
  field_simp
  ring

lemma hasDerivAt_hopfKappa {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) :
    HasDerivAt (hopfKappa b) (3 * b * (4 - b ^ 2) * Real.cos s / (hopfQ b s * Real.sqrt (hopfQ b s))) s := by
  have hQpos := hopfQ_pos hb0 hb1 s
  have hsqPos := Real.sqrt_pos.mpr hQpos
  have hnum : HasDerivAt (fun u => 3 * b * Real.sin u) (3 * b * Real.cos s) s := by
    simpa using (Real.hasDerivAt_sin s).const_mul (3 * b)
  have hden : HasDerivAt (fun u => Real.sqrt (hopfQ b u))
      (-3 * b ^ 2 * Real.sin s * Real.cos s / Real.sqrt (hopfQ b s)) s := by
    refine ((Real.hasDerivAt_sqrt (ne_of_gt hQpos)).comp s (hasDerivAt_hopfQ b s)).congr_deriv ?_
    have hsq := ne_of_gt hsqPos
    field_simp; ring
  have hdiv : HasDerivAt (hopfKappa b) _ s := hnum.div hden (ne_of_gt hsqPos)
  refine hdiv.congr_deriv ?_
  have hsq : Real.sqrt (hopfQ b s) ^ 2 = hopfQ b s := Real.sq_sqrt (le_of_lt hQpos)
  have hQne := ne_of_gt hQpos
  have hsqne := ne_of_gt hsqPos
  field_simp
  rw [hsq]
  unfold hopfQ
  ring

lemma hopfProf_eq {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) :
    hopfProf b s = 2 * deriv (hopfKappa b) s / (4 + (hopfKappa b s) ^ 2) := by
  rw [(hasDerivAt_hopfKappa hb0 hb1 s).deriv, four_add_kappa_sq hb0 hb1 s]
  unfold hopfProf hopfG
  have hQne := ne_of_gt (hopfQ_pos hb0 hb1 s)
  have hRne := ne_of_gt (hopfR_pos hb0 hb1 s)
  have hsqne := ne_of_gt (Real.sqrt_pos.mpr (hopfQ_pos hb0 hb1 s))
  field_simp; ring

lemma hasDerivAt_hopfR (b s : ℝ) :
    HasDerivAt (hopfR b) (-6 * b ^ 2 * Real.sin s * Real.cos s) s := by
  unfold hopfR
  have hs := ((Real.hasDerivAt_sin s).pow 2).const_mul (3 * b ^ 2)
  exact ((hasDerivAt_const s (16 - 4 * b ^ 2)).sub hs).congr_deriv (by ring)

lemma hasDerivAt_hopfProf {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (s : ℝ) :
    HasDerivAt (hopfProf b)
      (hopfG b s * Real.sin s * hopfH b ((Real.sin s) ^ 2)) s := by
  have hQpos := hopfQ_pos hb0 hb1 s
  have hRpos := hopfR_pos hb0 hb1 s
  have hsqPos := Real.sqrt_pos.mpr hQpos
  have hsqQ : HasDerivAt (fun u => Real.sqrt (hopfQ b u))
      (-3 * b ^ 2 * Real.sin s * Real.cos s / Real.sqrt (hopfQ b s)) s := by
    refine ((Real.hasDerivAt_sqrt (ne_of_gt hQpos)).comp s (hasDerivAt_hopfQ b s)).congr_deriv ?_
    have hsq := ne_of_gt hsqPos
    field_simp; ring
  have hden : HasDerivAt (fun u => Real.sqrt (hopfQ b u) * hopfR b u)
      ((-3 * b ^ 2 * Real.sin s * Real.cos s / Real.sqrt (hopfQ b s)) * hopfR b s +
        Real.sqrt (hopfQ b s) * (-6 * b ^ 2 * Real.sin s * Real.cos s)) s :=
    hsqQ.mul (hasDerivAt_hopfR b s)
  have hG : HasDerivAt (hopfG b)
      (hopfG b s * b ^ 2 * Real.sin s * Real.cos s * (3 / hopfQ b s + 6 / hopfR b s)) s := by
    have hinv : HasDerivAt (hopfG b) _ s :=
      (hasDerivAt_const s (6 * b * (4 - b ^ 2))).div hden (ne_of_gt (mul_pos hsqPos hRpos))
    refine hinv.congr_deriv ?_
    unfold hopfG
    have hQne := ne_of_gt hQpos
    have hRne := ne_of_gt hRpos
    have hsqne := ne_of_gt hsqPos
    have hsq : Real.sqrt (hopfQ b s) ^ 2 = hopfQ b s := Real.sq_sqrt (le_of_lt hQpos)
    field_simp
    rw [hsq]
    ring
  have hmul : HasDerivAt (hopfProf b) _ s := hG.mul (Real.hasDerivAt_cos s)
  refine hmul.congr_deriv ?_
  unfold hopfH hopfQ hopfR
  have htrig : (Real.cos s) ^ 2 = 1 - (Real.sin s) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq s]
  calc
    hopfG b s * b ^ 2 * Real.sin s * Real.cos s *
        (3 / (4 - b ^ 2 - 3 * b ^ 2 * Real.sin s ^ 2) +
          6 / (16 - 4 * b ^ 2 - 3 * b ^ 2 * Real.sin s ^ 2)) * Real.cos s +
        hopfG b s * -Real.sin s
      = hopfG b s * Real.sin s *
          (b ^ 2 * (Real.cos s) ^ 2 *
            (3 / (4 - b ^ 2 - 3 * b ^ 2 * Real.sin s ^ 2) +
              6 / (16 - 4 * b ^ 2 - 3 * b ^ 2 * Real.sin s ^ 2)) - 1) := by ring
    _ = hopfG b s * Real.sin s *
          (b ^ 2 * (1 - Real.sin s ^ 2) *
            (3 / (4 - b ^ 2 - 3 * b ^ 2 * Real.sin s ^ 2) +
              6 / (16 - 4 * b ^ 2 - 3 * b ^ 2 * Real.sin s ^ 2)) - 1) := by rw [htrig]

lemma hasDerivAt_hopfH {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasDerivAt (hopfH b)
      (b ^ 2 * (3 * (-4 * (1 - b ^ 2)) / (4 - b ^ 2 - 3 * b ^ 2 * t) ^ 2 +
        6 * (7 * b ^ 2 - 16) / (16 - 4 * b ^ 2 - 3 * b ^ 2 * t) ^ 2)) t := by
  have hb2 : b ^ 2 < 1 := by nlinarith
  have hd1 : 0 < 4 - b ^ 2 - 3 * b ^ 2 * t := by nlinarith
  have hd2 : 0 < 16 - 4 * b ^ 2 - 3 * b ^ 2 * t := by nlinarith
  have h1 : HasDerivAt (fun u => (1 - u) * (3 / (4 - b ^ 2 - 3 * b ^ 2 * u)))
      (3 * (-4 * (1 - b ^ 2)) / (4 - b ^ 2 - 3 * b ^ 2 * t) ^ 2) t := by
    have ha : HasDerivAt (fun u => 3 * (1 - u)) (-3) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul 3).congr_deriv (by ring)
    have hb : HasDerivAt (fun u => 4 - b ^ 2 - 3 * b ^ 2 * u) (-3 * b ^ 2) t :=
      ((hasDerivAt_const t (4 - b ^ 2)).sub ((hasDerivAt_id t).const_mul (3 * b ^ 2))).congr_deriv (by ring)
    have heq : (fun u => (1 - u) * (3 / (4 - b ^ 2 - 3 * b ^ 2 * u))) =
        fun u => 3 * (1 - u) / (4 - b ^ 2 - 3 * b ^ 2 * u) := by funext u; ring
    rw [heq]
    refine (ha.div hb (ne_of_gt hd1)).congr_deriv ?_
    have hne := ne_of_gt hd1; field_simp; ring
  have h2 : HasDerivAt (fun u => (1 - u) * (6 / (16 - 4 * b ^ 2 - 3 * b ^ 2 * u)))
      (6 * (7 * b ^ 2 - 16) / (16 - 4 * b ^ 2 - 3 * b ^ 2 * t) ^ 2) t := by
    have ha : HasDerivAt (fun u => 6 * (1 - u)) (-6) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul 6).congr_deriv (by ring)
    have hb : HasDerivAt (fun u => 16 - 4 * b ^ 2 - 3 * b ^ 2 * u) (-3 * b ^ 2) t :=
      ((hasDerivAt_const t (16 - 4 * b ^ 2)).sub ((hasDerivAt_id t).const_mul (3 * b ^ 2))).congr_deriv (by ring)
    have heq : (fun u => (1 - u) * (6 / (16 - 4 * b ^ 2 - 3 * b ^ 2 * u))) =
        fun u => 6 * (1 - u) / (16 - 4 * b ^ 2 - 3 * b ^ 2 * u) := by funext u; ring
    rw [heq]
    refine (ha.div hb (ne_of_gt hd2)).congr_deriv ?_
    have hne := ne_of_gt hd2; field_simp; ring
  have hfull : hopfH b = fun u =>
      b ^ 2 * ((1 - u) * (3 / (4 - b ^ 2 - 3 * b ^ 2 * u)) +
        (1 - u) * (6 / (16 - 4 * b ^ 2 - 3 * b ^ 2 * u))) - 1 := by
    funext u; unfold hopfH; ring
  rw [hfull]
  exact (((h1.add h2).const_mul (b ^ 2)).sub_const 1)

/-- Core non-degeneracy theorem: for `b ∈ [43/50, 1)`, `hopfProf'` and `hopfProf''`
never vanish simultaneously anywhere on `ℝ`. -/
lemma hopfProf_deriv_ne_zero {b : ℝ} (hb_lo : (43 : ℝ) / 50 ≤ b) (hb1 : b < 1) (s : ℝ) :
    deriv (hopfProf b) s ≠ 0 ∨ deriv (deriv (hopfProf b)) s ≠ 0 := by
  have hb0 : 0 < b := by linarith
  have hp1 : ∀ u, deriv (hopfProf b) u = hopfG b u * Real.sin u * hopfH b ((Real.sin u) ^ 2) :=
    fun u => (hasDerivAt_hopfProf hb0 hb1 u).deriv
  by_cases hz : deriv (hopfProf b) s = 0
  · right
    rw [hp1 s] at hz
    have hGpos := hopfG_pos hb0 hb1 s
    have hfac : Real.sin s = 0 ∨ hopfH b ((Real.sin s) ^ 2) = 0 := by
      rcases mul_eq_zero.mp hz with h1 | h2
      · rcases mul_eq_zero.mp h1 with hG0 | hsin0
        · exact (ne_of_gt hGpos hG0).elim
        · exact Or.inl hsin0
      · exact Or.inr h2
    have hG_diff : DifferentiableAt ℝ (hopfG b) s := by
      unfold hopfG
      exact (differentiableAt_const _).div
        (((contDiff_sqrt_pos (contDiff_hopfQ b) (hopfQ_pos hb0 hb1)).differentiable
          (by simp) s).mul (hasDerivAt_hopfR b s).differentiableAt)
        (ne_of_gt (mul_pos (Real.sqrt_pos.mpr (hopfQ_pos hb0 hb1 s)) (hopfR_pos hb0 hb1 s)))
    have hH_at : HasDerivAt (fun u => hopfH b ((Real.sin u) ^ 2))
        ((b ^ 2 * (3 * (-4 * (1 - b ^ 2)) / (4 - b ^ 2 - 3 * b ^ 2 * (Real.sin s) ^ 2) ^ 2 +
          6 * (7 * b ^ 2 - 16) / (16 - 4 * b ^ 2 - 3 * b ^ 2 * (Real.sin s) ^ 2) ^ 2)) *
          (2 * Real.sin s * Real.cos s)) s := by
      have hsq : HasDerivAt (fun u => (Real.sin u) ^ 2) (2 * Real.sin s * Real.cos s) s :=
        ((Real.hasDerivAt_sin s).pow 2).congr_deriv (by ring)
      exact (hasDerivAt_hopfH hb0 hb1 (sq_nonneg _) (Real.sin_sq_le_one s)).comp s hsq
    have hGs_at : HasDerivAt (fun u => hopfG b u * Real.sin u)
        (deriv (hopfG b) s * Real.sin s + hopfG b s * Real.cos s) s :=
      hG_diff.hasDerivAt.mul (Real.hasDerivAt_sin s)
    have hprod : HasDerivAt (deriv (hopfProf b))
        ((deriv (hopfG b) s * Real.sin s + hopfG b s * Real.cos s) * hopfH b ((Real.sin s) ^ 2) +
          (hopfG b s * Real.sin s) *
            ((b ^ 2 * (3 * (-4 * (1 - b ^ 2)) / (4 - b ^ 2 - 3 * b ^ 2 * (Real.sin s) ^ 2) ^ 2 +
              6 * (7 * b ^ 2 - 16) / (16 - 4 * b ^ 2 - 3 * b ^ 2 * (Real.sin s) ^ 2) ^ 2)) *
              (2 * Real.sin s * Real.cos s))) s := by
      have heq : deriv (hopfProf b) = fun u => (hopfG b u * Real.sin u) * hopfH b ((Real.sin u) ^ 2) :=
        funext hp1
      rw [heq]
      exact hGs_at.mul hH_at
    rw [hprod.deriv]
    have hH0_pos : 0 < hopfH b 0 := by
      unfold hopfH
      have h4 : 0 < 4 - b ^ 2 := by nlinarith
      have h4ne : 4 - b ^ 2 ≠ 0 := ne_of_gt h4
      have hval : b ^ 2 * (1 - 0) * (3 / (4 - b ^ 2 - 3 * b ^ 2 * 0) +
          6 / (16 - 4 * b ^ 2 - 3 * b ^ 2 * 0)) - 1 =
          (11 * b ^ 2 - 8) / (2 * (4 - b ^ 2)) := by
        simp only [mul_zero, sub_zero]
        rw [show 16 - 4 * b ^ 2 = 4 * (4 - b ^ 2) by ring]
        field_simp; ring
      rw [hval]
      exact div_pos (by nlinarith) (by linarith)
    rcases hfac with hsin0 | hH0
    · have hcos_ne : Real.cos s ≠ 0 := by
        intro hc; have := Real.sin_sq_add_cos_sq s; rw [hsin0, hc] at this; norm_num at this
      simp only [hsin0, mul_zero, zero_add, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
      exact mul_ne_zero (mul_ne_zero (ne_of_gt hGpos) hcos_ne) (ne_of_gt hH0_pos)
    · by_cases hsin0 : Real.sin s = 0
      · exfalso
        rw [hsin0, zero_pow (by decide : 2 ≠ 0)] at hH0
        exact ne_of_gt hH0_pos hH0
      · have hcos_ne : Real.cos s ≠ 0 := by
          intro hc
          have hsin2 : (Real.sin s) ^ 2 = 1 := by
            have := Real.sin_sq_add_cos_sq s; rw [hc] at this; linarith
          rw [hsin2] at hH0
          unfold hopfH at hH0; norm_num at hH0
        have hH'_neg :
            b ^ 2 * (3 * (-4 * (1 - b ^ 2)) / (4 - b ^ 2 - 3 * b ^ 2 * (Real.sin s) ^ 2) ^ 2 +
              6 * (7 * b ^ 2 - 16) / (16 - 4 * b ^ 2 - 3 * b ^ 2 * (Real.sin s) ^ 2) ^ 2) < 0 := by
          have hd1 : 0 < (4 - b ^ 2 - 3 * b ^ 2 * (Real.sin s) ^ 2) ^ 2 :=
            sq_pos_of_pos (hopfQ_pos hb0 hb1 s)
          have hd2 : 0 < (16 - 4 * b ^ 2 - 3 * b ^ 2 * (Real.sin s) ^ 2) ^ 2 :=
            sq_pos_of_pos (hopfR_pos hb0 hb1 s)
          have t1 : 3 * (-4 * (1 - b ^ 2)) / (4 - b ^ 2 - 3 * b ^ 2 * (Real.sin s) ^ 2) ^ 2 < 0 :=
            div_neg_of_neg_of_pos (by nlinarith) hd1
          have t2 : 6 * (7 * b ^ 2 - 16) / (16 - 4 * b ^ 2 - 3 * b ^ 2 * (Real.sin s) ^ 2) ^ 2 < 0 :=
            div_neg_of_neg_of_pos (by nlinarith) hd2
          exact mul_neg_of_pos_of_neg (sq_pos_of_pos hb0) (by linarith)
        rw [hH0, mul_zero, zero_add]
        exact mul_ne_zero (mul_ne_zero (ne_of_gt hGpos) hsin0)
          (mul_ne_zero (ne_of_lt hH'_neg) (mul_ne_zero (mul_ne_zero two_ne_zero hsin0) hcos_ne))
  · exact Or.inl hz

-- Helper: partial derivative of `y ↦ φ (y 0)` along `basisVector 0` and `basisVector 1`
private lemma fderiv_comp_proj0_0 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : R 2) :
    fderiv ℝ (fun y : R 2 => φ (y 0)) x (basisVector 0) = deriv φ (x 0) := by
  let p0 : R 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
  have hp0 : p0 (basisVector 0) = 1 := by simp [p0, basisVector]
  have h := ((hφ.differentiable (by simp) (p0 x)).hasDerivAt.comp_hasFDerivAt x p0.hasFDerivAt).fderiv
  change fderiv ℝ (φ ∘ p0) x (basisVector 0) = _
  rw [h]
  change deriv φ (p0 x) * p0 (basisVector 0) = _
  rw [hp0, mul_one]; rfl

private lemma fderiv_comp_proj0_1 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : R 2) :
    fderiv ℝ (fun y : R 2 => φ (y 0)) x (basisVector 1) = 0 := by
  let p0 : R 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
  have hp0 : p0 (basisVector 1) = 0 := by simp [p0, basisVector]
  have h := ((hφ.differentiable (by simp) (p0 x)).hasDerivAt.comp_hasFDerivAt x p0.hasFDerivAt).fderiv
  change fderiv ℝ (φ ∘ p0) x (basisVector 1) = _
  rw [h]
  change deriv φ (p0 x) * p0 (basisVector 1) = _
  rw [hp0, mul_zero]

lemma contDiff_hopfKappa {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : ContDiff ℝ ∞ (hopfKappa b) := by
  unfold hopfKappa
  exact (contDiff_const.mul Real.contDiff_sin).div
    (contDiff_sqrt_pos (contDiff_hopfQ b) (hopfQ_pos hb0 hb1))
    (fun s => ne_of_gt (Real.sqrt_pos.mpr (hopfQ_pos hb0 hb1 s)))

/-- Evaluating `hopfMultiplier24` along `hopfMap b` (`b ∈ [43/50, 1)`) gives a strictly
nonzero value at EVERY `x ∈ ℝ²`. -/
theorem hopfMap_multiplier_ne_zero {b : ℝ} (hb_lo : (43 : ℝ) / 50 ≤ b) (hb1 : b < 1) (x : R 2) :
    denom hopfMultiplier24 5 (jet 5 (hopfMap b) x) ≠ 0 := by
  have hb0 : 0 < b := by linarith
  have hsm := hopfMap_smooth hb0 hb1
  have hκ_sm := contDiff_hopfKappa hb0 hb1
  have hκ'_sm : ContDiff ℝ ∞ (deriv (hopfKappa b)) := (contDiff_infty_iff_deriv.mp hκ_sm).2
  set σ := (hopfFrame b 0).det
  have hσ2 : σ ^ 2 = 1 := hopfFrame_det_sq hb0 hb1 0
  have hσ_ne : σ ≠ 0 := by intro h; rw [h] at hσ2; norm_num at hσ2
  -- Evaluate `c_k` and their first partial derivatives
  have hc0 (y : R 2) : denom c0 5 (jet 5 (hopfMap b) y) = -2 * σ := (hopf_eval_cMinors hb0 hb1 y).1
  have hc1 (y : R 2) : denom c1 5 (jet 5 (hopfMap b) y) = σ * hopfKappa b (y 0) :=
    (hopf_eval_cMinors hb0 hb1 y).2.1
  have hc2 (y : R 2) : denom c2 5 (jet 5 (hopfMap b) y) = 2 * σ := (hopf_eval_cMinors hb0 hb1 y).2.2.1
  have hc3 (y : R 2) : denom c3 5 (jet 5 (hopfMap b) y) = 0 := (hopf_eval_cMinors hb0 hb1 y).2.2.2.1
  have hc4 (y : R 2) : denom c4 5 (jet 5 (hopfMap b) y) = 0 := (hopf_eval_cMinors hb0 hb1 y).2.2.2.2
  have hD0_c0 (y : R 2) : denom (D0 c0) 5 (jet 5 (hopfMap b) y) = 0 := by
    rw [D0, denom_total hsm (show c0 ∈ coeffs 2 4 2 from cMinor_mem 0) (by decide : 2 + 1 ≤ 5) 0 y]
    simp_rw [hc0]; rw [fderiv_const_apply]; rfl
  have hD1_c0 (y : R 2) : denom (D1 c0) 5 (jet 5 (hopfMap b) y) = 0 := by
    rw [D1, denom_total hsm (show c0 ∈ coeffs 2 4 2 from cMinor_mem 0) (by decide : 2 + 1 ≤ 5) 1 y]
    simp_rw [hc0]; rw [fderiv_const_apply]; rfl
  have hD1_c2 (y : R 2) : denom (D1 c2) 5 (jet 5 (hopfMap b) y) = 0 := by
    rw [D1, denom_total hsm (show c2 ∈ coeffs 2 4 2 from cMinor_mem 2) (by decide : 2 + 1 ≤ 5) 1 y]
    simp_rw [hc2]; rw [fderiv_const_apply]; rfl
  have hD0_c1 (y : R 2) : denom (D0 c1) 5 (jet 5 (hopfMap b) y) = σ * deriv (hopfKappa b) (y 0) := by
    rw [D0, denom_total hsm (show c1 ∈ coeffs 2 4 2 from cMinor_mem 1) (by decide : 2 + 1 ≤ 5) 0 y]
    simp_rw [hc1]
    rw [fderiv_comp_proj0_0 (contDiff_const.mul hκ_sm) y, deriv_const_mul _ (hκ_sm.differentiable (by simp) _)]
  have hD1_c1 (y : R 2) : denom (D1 c1) 5 (jet 5 (hopfMap b) y) = 0 := by
    rw [D1, denom_total hsm (show c1 ∈ coeffs 2 4 2 from cMinor_mem 1) (by decide : 2 + 1 ≤ 5) 1 y]
    simp_rw [hc1]
    exact fderiv_comp_proj0_1 (contDiff_const.mul hκ_sm) y
  -- Evaluate `P1, P2, Δ24, W0, W1`
  have hP1 (y : R 2) : denom P1 5 (jet 5 (hopfMap b) y) = 0 := by
    unfold P1 denom
    simp only [map_sub, map_mul]
    change denom c0 5 _ * denom (D1 c1) 5 _ - denom c1 5 _ * denom (D1 c0) 5 _ -
      denom c0 5 _ * denom c3 5 _ = 0
    rw [hc0, hD1_c1, hc1, hD1_c0, hc3]; ring
  have hP2 (y : R 2) : denom P2 5 (jet 5 (hopfMap b) y) = -2 * deriv (hopfKappa b) (y 0) := by
    unfold P2 denom
    simp only [map_sub, map_add, map_mul]
    change denom c0 5 _ * denom (D0 c1) 5 _ - denom c1 5 _ * denom (D0 c0) 5 _ +
      denom c0 5 _ * denom (D1 c2) 5 _ - denom c2 5 _ * denom (D1 c0) 5 _ -
      denom c0 5 _ * denom c4 5 _ = _
    rw [hc0, hD0_c1, hc1, hD0_c0, hD1_c2, hc2, hD1_c0, hc4]
    rcases sq_eq_one_iff.mp hσ2 with hσ | hσ <;> rw [hσ] <;> ring
  have hΔ (y : R 2) : denom Δ24 5 (jet 5 (hopfMap b) y) = 2 * σ * (4 + (hopfKappa b (y 0)) ^ 2) := by
    unfold Δ24 denom
    simp only [map_mul, map_sub, map_pow]
    change denom c0 5 _ * (denom c0 5 _ * denom c2 5 _ - (denom c1 5 _) ^ 2) = _
    rw [hc0, hc2, hc1]
    rcases sq_eq_one_iff.mp hσ2 with hσ | hσ <;> rw [hσ] <;> ring
  have hW0 (y : R 2) : denom W0 5 (jet 5 (hopfMap b) y) =
      2 * σ * hopfKappa b (y 0) * deriv (hopfKappa b) (y 0) := by
    unfold W0 denom
    simp only [map_sub, map_mul]
    change denom c2 5 _ * denom P1 5 _ - denom c1 5 _ * denom P2 5 _ = _
    rw [hc2, hP1, hc1, hP2]; ring
  have hW1 (y : R 2) : denom W1 5 (jet 5 (hopfMap b) y) = 4 * σ * deriv (hopfKappa b) (y 0) := by
    unfold W1 denom
    simp only [map_sub, map_mul]
    change denom c0 5 _ * denom P2 5 _ - denom c1 5 _ * denom P1 5 _ = _
    rw [hc0, hP2, hc1, hP1]; ring
  -- Evaluate derivatives of `Δ24, W0, W1`
  have hD0_Δ (y : R 2) : denom (D0 Δ24) 5 (jet 5 (hopfMap b) y) =
      4 * σ * hopfKappa b (y 0) * deriv (hopfKappa b) (y 0) := by
    rw [D0, denom_total hsm Δ24_mem (by decide : 2 + 1 ≤ 5) 0 y]
    simp_rw [hΔ]
    have hsmΔ : ContDiff ℝ ∞ (fun s => 2 * σ * (4 + (hopfKappa b s) ^ 2)) :=
      contDiff_const.mul (contDiff_const.add (hκ_sm.pow 2))
    rw [fderiv_comp_proj0_0 hsmΔ y]
    have hd : HasDerivAt (fun s => 2 * σ * (4 + (hopfKappa b s) ^ 2))
        (4 * σ * hopfKappa b (y 0) * deriv (hopfKappa b) (y 0)) (y 0) := by
      have hk := (hκ_sm.differentiable (by simp) (y 0)).hasDerivAt
      exact (((hasDerivAt_const (y 0) (4 : ℝ)).add (hk.pow 2)).const_mul (2 * σ)).congr_deriv (by ring)
    exact hd.deriv
  have hD1_Δ (y : R 2) : denom (D1 Δ24) 5 (jet 5 (hopfMap b) y) = 0 := by
    rw [D1, denom_total hsm Δ24_mem (by decide : 2 + 1 ≤ 5) 1 y]
    simp_rw [hΔ]
    exact fderiv_comp_proj0_1 (contDiff_const.mul (contDiff_const.add (hκ_sm.pow 2))) y
  have hD1_W0 (y : R 2) : denom (D1 W0) 5 (jet 5 (hopfMap b) y) = 0 := by
    rw [D1, denom_total hsm W0_mem (by decide : 3 + 1 ≤ 5) 1 y]
    simp_rw [hW0]
    exact fderiv_comp_proj0_1 ((contDiff_const.mul hκ_sm).mul hκ'_sm) y
  have hD0_W1 (y : R 2) : denom (D0 W1) 5 (jet 5 (hopfMap b) y) =
      4 * σ * deriv (deriv (hopfKappa b)) (y 0) := by
    rw [D0, denom_total hsm W1_mem (by decide : 3 + 1 ≤ 5) 0 y]
    simp_rw [hW1]
    rw [fderiv_comp_proj0_0 (contDiff_const.mul hκ'_sm) y,
      deriv_const_mul _ (hκ'_sm.differentiable (by simp) _)]
  -- Evaluate `Ω24` and connect to `deriv (hopfProf b)`
  have hΩ (y : R 2) : denom Ω24 5 (jet 5 (hopfMap b) y) =
      -4 * (4 + (hopfKappa b (y 0)) ^ 2) ^ 2 * deriv (hopfProf b) (y 0) := by
    have hΩraw : denom Ω24 5 (jet 5 (hopfMap b) y) =
        -8 * ((4 + (hopfKappa b (y 0)) ^ 2) * deriv (deriv (hopfKappa b)) (y 0) -
          2 * hopfKappa b (y 0) * (deriv (hopfKappa b) (y 0)) ^ 2) := by
      unfold Ω24 denom
      simp only [map_add, map_sub, map_mul]
      change denom Δ24 5 _ * (denom (D1 W0) 5 _ - denom (D0 W1) 5 _) -
        denom (D1 Δ24) 5 _ * denom W0 5 _ + denom (D0 Δ24) 5 _ * denom W1 5 _ = _
      rw [hΔ, hD1_W0, hD0_W1, hD1_Δ, hW0, hD0_Δ, hW1]
      rcases sq_eq_one_iff.mp hσ2 with hσ | hσ <;> rw [hσ] <;> ring
    rw [hΩraw]
    have hprof_deriv : deriv (hopfProf b) (y 0) =
        2 * ((4 + (hopfKappa b (y 0)) ^ 2) * deriv (deriv (hopfKappa b)) (y 0) -
          2 * hopfKappa b (y 0) * (deriv (hopfKappa b) (y 0)) ^ 2) /
          (4 + (hopfKappa b (y 0)) ^ 2) ^ 2 := by
      have heq : hopfProf b = fun s => 2 * deriv (hopfKappa b) s / (4 + (hopfKappa b s) ^ 2) :=
        funext (hopfProf_eq hb0 hb1)
      rw [heq]
      have hnum : HasDerivAt (fun s => 2 * deriv (hopfKappa b) s)
          (2 * deriv (deriv (hopfKappa b)) (y 0)) (y 0) :=
        (hκ'_sm.differentiable (by simp) (y 0)).hasDerivAt.const_mul 2
      have hden : HasDerivAt (fun s => 4 + (hopfKappa b s) ^ 2)
          (2 * hopfKappa b (y 0) * deriv (hopfKappa b) (y 0)) (y 0) :=
        ((hasDerivAt_const (y 0) (4 : ℝ)).add
          (((hκ_sm.differentiable (by simp) (y 0)).hasDerivAt).pow 2)).congr_deriv (by ring)
      have hne : 4 + (hopfKappa b (y 0)) ^ 2 ≠ 0 := by positivity
      have hd := (hnum.div hden hne).deriv
      change deriv (fun s => 2 * deriv (hopfKappa b) s / (4 + (hopfKappa b s) ^ 2)) (y 0) = _ at hd
      rw [hd]
      ring
    rw [hprof_deriv]
    have hne : 4 + (hopfKappa b (y 0)) ^ 2 ≠ 0 := by positivity
    field_simp; ring
  -- Evaluate `hopfMultiplier24 = (c0 * Ω24)^2 + (c0 * Ω24_1)^2`
  have hmult : denom hopfMultiplier24 5 (jet 5 (hopfMap b) x) =
      (denom c0 5 (jet 5 (hopfMap b) x) * denom Ω24 5 (jet 5 (hopfMap b) x)) ^ 2 +
      (denom c0 5 (jet 5 (hopfMap b) x) * denom Ω24_1 5 (jet 5 (hopfMap b) x)) ^ 2 := by
    unfold hopfMultiplier24 denom; simp only [map_add, map_pow, map_mul]
  rw [hmult]
  intro hzero
  have htermA : denom c0 5 (jet 5 (hopfMap b) x) * denom Ω24 5 (jet 5 (hopfMap b) x) = 0 := by
    nlinarith [sq_nonneg (denom c0 5 (jet 5 (hopfMap b) x) * denom Ω24 5 (jet 5 (hopfMap b) x)),
      sq_nonneg (denom c0 5 (jet 5 (hopfMap b) x) * denom Ω24_1 5 (jet 5 (hopfMap b) x))]
  have htermB : denom c0 5 (jet 5 (hopfMap b) x) * denom Ω24_1 5 (jet 5 (hopfMap b) x) = 0 := by
    nlinarith [sq_nonneg (denom c0 5 (jet 5 (hopfMap b) x) * denom Ω24 5 (jet 5 (hopfMap b) x)),
      sq_nonneg (denom c0 5 (jet 5 (hopfMap b) x) * denom Ω24_1 5 (jet 5 (hopfMap b) x))]
  have hc0_ne : denom c0 5 (jet 5 (hopfMap b) x) ≠ 0 := by rw [hc0]; exact mul_ne_zero (by norm_num) hσ_ne
  have hΩ_zero : denom Ω24 5 (jet 5 (hopfMap b) x) = 0 := (mul_eq_zero.mp htermA).resolve_left hc0_ne
  have hΩ1_zero : denom Ω24_1 5 (jet 5 (hopfMap b) x) = 0 := (mul_eq_zero.mp htermB).resolve_left hc0_ne
  have hprof1_zero : deriv (hopfProf b) (x 0) = 0 := by
    rw [hΩ x] at hΩ_zero
    have hcoef : -4 * (4 + (hopfKappa b (x 0)) ^ 2) ^ 2 ≠ 0 :=
      mul_ne_zero (by norm_num) (by positivity)
    exact (mul_eq_zero.mp hΩ_zero).resolve_left hcoef
  -- Compute `Ω24_1` at `x` when `deriv (hopfProf b) (x 0) = 0`
  have hprof_sm : ContDiff ℝ ∞ (hopfProf b) := by
    have heq : hopfProf b = fun s => 2 * deriv (hopfKappa b) s / (4 + (hopfKappa b s) ^ 2) :=
      funext (hopfProf_eq hb0 hb1)
    rw [heq]
    exact (contDiff_const.mul hκ'_sm).div (contDiff_const.add (hκ_sm.pow 2)) (fun s => by positivity)
  have hprof'_sm : ContDiff ℝ ∞ (deriv (hopfProf b)) := (contDiff_infty_iff_deriv.mp hprof_sm).2
  have hD0_Ω : denom (D0 Ω24) 5 (jet 5 (hopfMap b) x) =
      -4 * (4 + (hopfKappa b (x 0)) ^ 2) ^ 2 * deriv (deriv (hopfProf b)) (x 0) := by
    rw [D0, denom_total hsm Ω24_mem (by decide : 4 + 1 ≤ 5) 0 x]
    simp_rw [hΩ]
    have hsmΩ : ContDiff ℝ ∞ (fun s => -4 * (4 + (hopfKappa b s) ^ 2) ^ 2 * deriv (hopfProf b) s) :=
      (contDiff_const.mul ((contDiff_const.add (hκ_sm.pow 2)).pow 2)).mul hprof'_sm
    rw [fderiv_comp_proj0_0 hsmΩ x]
    have ha : DifferentiableAt ℝ (fun s => -4 * (4 + (hopfKappa b s) ^ 2) ^ 2) (x 0) :=
      (contDiff_const.mul ((contDiff_const.add (hκ_sm.pow 2)).pow 2)).differentiable (by simp) (x 0)
    have hb : DifferentiableAt ℝ (deriv (hopfProf b)) (x 0) :=
      hprof'_sm.differentiable (by simp) (x 0)
    rw [deriv_fun_mul ha hb, hprof1_zero, mul_zero, zero_add]
  have hΩ1_val : denom Ω24_1 5 (jet 5 (hopfMap b) x) =
      -8 * σ * (4 + (hopfKappa b (x 0)) ^ 2) ^ 3 * deriv (deriv (hopfProf b)) (x 0) := by
    unfold Ω24_1 denom
    simp only [map_sub, map_mul]
    change denom Δ24 5 _ * denom (D0 Ω24) 5 _ - denom Ω24 5 _ * denom W0 5 _ = _
    rw [hΔ, hD0_Ω, hΩ_zero, zero_mul, sub_zero]
    ring
  rw [hΩ1_val] at hΩ1_zero
  have hprof2_zero : deriv (deriv (hopfProf b)) (x 0) = 0 := by
    have hcoef : -8 * σ * (4 + (hopfKappa b (x 0)) ^ 2) ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hσ_ne) (by positivity)
    exact (mul_eq_zero.mp hΩ1_zero).resolve_left hcoef
  rcases hopfProf_deriv_ne_zero hb_lo hb1 (x 0) with h1 | h2
  · exact h1 hprof1_zero
  · exact h2 hprof2_zero

-- ============================================================================
-- Main Theorems for Goal 1 (n = 2, q = 4)
-- ============================================================================

/-- Global non-vanishing of `Gromov.Universal.denominator 2 4 (limit 2)` along
every Hopf surface `hopfMap b` (`b ∈ [43/50, 1)`). Reused by `torus_perturb.lean`! -/
theorem hopfMap_universal_regular {b : ℝ} (hb_lo : (43 : ℝ) / 50 ≤ b) (hb1 : b < 1) :
    ∃ b₀ ∈ coeffs 2 4 (limit 2), b₀ ∈ ideal 2 4 ∧
      (∀ p : Point 2 4 ℝ, 0 ≤ p b₀ ∧ (p b₀ = 0 ↔ Bad p (limit 2))) ∧
      ∀ x : R 2, denom b₀ (limit 2) (jet (limit 2) (hopfMap b) x) ≠ 0 := by
  obtain ⟨b₀, hb_c, hb_i, hb_p⟩ := denominator 2 4 (limit 2)
  refine ⟨b₀, hb_c, hb_i, hb_p, fun x => ?_⟩
  exact universal_denom_ne_zero limit_two_ge_five hopfMultiplier24_mem_coeffs
    hopfMultiplier24_mem_ideal hb_p (hopfMap b) x (hopfMap_multiplier_ne_zero hb_lo hb1 x)

/-- Unconditional 2D universal regular flat germ into `ℝ⁴` (`q = s_2 + 1 = 4`). -/
theorem universalRegularFlatGerm_two : UniversalRegularFlatGerm 2 4 := by
  have hb_lo : (43 : ℝ) / 50 ≤ (43 : ℝ) / 50 := le_rfl
  have hb0 : (0 : ℝ) < (43 : ℝ) / 50 := by norm_num
  have hb1 : (43 : ℝ) / 50 < 1 := by norm_num
  obtain ⟨b₀, hb_c, hb_i, hb_p, hne⟩ := hopfMap_universal_regular hb_lo hb1
  exact ⟨b₀, hb_c, hb_i, hb_p, hopfMap ((43 : ℝ) / 50), 1, one_pos,
    hopfMap_smooth hb0 hb1, fun x _ => hopfMap_flat hb0 hb1 x, fun x _ => hne x⟩

theorem regularFlatGerm_two : RegularFlatGerm 2 4 :=
  regularFlatGerm_of_universal universalRegularFlatGerm_two

end Gromov.LocalDecomp.FlatGermTwo
end
