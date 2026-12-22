module

public import MassGap.ScaleAnomaly.ChordalRicci

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Real

namespace YMMassGap.ScaleAnomaly

section S3SymmetrizedStaple

structure Vec4 where
  w : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

def v4Add (a b : Vec4) : Vec4 := ⟨a.w + b.w, a.x + b.x, a.y + b.y, a.z + b.z⟩
def v4Sub (a b : Vec4) : Vec4 := ⟨a.w - b.w, a.x - b.x, a.y - b.y, a.z - b.z⟩
def v4Smul (c : ℝ) (a : Vec4) : Vec4 := ⟨c * a.w, c * a.x, c * a.y, c * a.z⟩
def v4Dot (a b : Vec4) : ℝ := a.w * b.w + a.x * b.x + a.y * b.y + a.z * b.z
def v4NormSq (a : Vec4) : ℝ := v4Dot a a

theorem s3_wilson_symmetrized_staple_identity {q q' s s' : Vec4}
    (hq : v4NormSq q = 1) (hq' : v4NormSq q' = 1)
    (hs : v4NormSq s = 1) (hs' : v4NormSq s' = 1) :
    let s_bar := v4Smul (1 / 2 : ℝ) (v4Add s s')
    let ds := v4Sub s s'
    let c := v4Dot q q'
    ((v4Dot s q' - v4Dot q s * c) + (v4Dot q s' - v4Dot q' s' * c) =
      (1 - c) * v4Dot (v4Add q q') s_bar + (1 / 2 : ℝ) * (1 + c) * v4Dot (v4Sub q' q) ds) ∧
    (v4NormSq s_bar + (1 / 4 : ℝ) * v4NormSq ds = 1) ∧
    (v4NormSq (v4Add q q') = 2 * (1 + c)) ∧
    (v4NormSq (v4Sub q' q) = 2 * (1 - c)) := by
  intro s_bar ds c
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold s_bar ds c v4Smul v4Add v4Sub v4Dot; ring
  · have hpara : v4NormSq s_bar + (1 / 4 : ℝ) * v4NormSq ds =
        (1 / 2 : ℝ) * (v4NormSq s + v4NormSq s') := by
      unfold s_bar ds v4NormSq v4Smul v4Add v4Sub v4Dot; ring
    linarith
  · have hid : v4NormSq (v4Add q q') = v4NormSq q + v4NormSq q' + 2 * c := by
      unfold c v4NormSq v4Add v4Dot; ring
    linarith
  · have hid : v4NormSq (v4Sub q' q) = v4NormSq q + v4NormSq q' - 2 * c := by
      unfold c v4NormSq v4Sub v4Dot; ring
    linarith

end S3SymmetrizedStaple

section ChordalRadialGenerator

theorem s3_chordal_radial_generator_eq {f f' : ℝ → ℝ} {f2 r : ℝ}
    (hr0 : 0 < r) (hrpi : r < Real.pi)
    (hf1 : HasDerivAt f (f' (chordalS3 r)) (chordalS3 r))
    (hf2 : HasDerivAt f' f2 (chordalS3 r)) :
    let ρ : ℝ := chordalS3 r
    let g1 : ℝ := f' ρ * Real.cos (r / 2)
    let g2 : ℝ := f2 * Real.cos (r / 2) ^ 2 - (1 / 2 : ℝ) * f' ρ * Real.sin (r / 2)
    HasDerivAt (fun t => f (chordalS3 t)) g1 r ∧
    HasDerivAt (fun t => f' (chordalS3 t) * Real.cos (t / 2)) g2 r ∧
    (4 * g2 - 4 * Real.tan (r / 2) * g1 = (4 - ρ ^ 2) * f2 - 3 * ρ * f' ρ) ∧
    (4 * g2 = (4 - ρ ^ 2) * f2 - ρ * f' ρ) := by
  intro ρ g1 g2
  have hch := (s3_chordal_reflection_eigenfunction_exact).1 r
  have hg1 : HasDerivAt (fun t => f (chordalS3 t)) g1 r := hf1.comp r hch.1
  have hg2 : HasDerivAt (fun t => f' (chordalS3 t) * Real.cos (t / 2)) g2 r := by
    have hcomp : HasDerivAt (fun t => f' (chordalS3 t)) (f2 * Real.cos (r / 2)) r := hf2.comp r hch.1
    convert hcomp.mul hch.2 using 1
    dsimp only [g2, ρ]
    ring
  have hc_pos : 0 < Real.cos (r / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsc : Real.sin (r / 2) ^ 2 + Real.cos (r / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (r / 2)
  have h4rho : 4 - ρ ^ 2 = 4 * Real.cos (r / 2) ^ 2 := by
    dsimp only [ρ]; unfold chordalS3; nlinarith [hsc]
  refine ⟨hg1, hg2, ?_, ?_⟩
  · dsimp only [g1, g2, ρ] at h4rho ⊢
    rw [Real.tan_eq_sin_div_cos, h4rho]
    unfold chordalS3
    field_simp [hc_pos.ne']
    ring
  · dsimp only [g2]
    rw [h4rho]
    dsimp only [ρ]
    unfold chordalS3
    ring

end ChordalRadialGenerator

section CubicMetricLift

def s3CubicMetric (ρ : ℝ) : ℝ := ρ - (1 / 112 : ℝ) * ρ ^ 3

def s3CubicMetricDeriv (ρ : ℝ) : ℝ := 1 - (3 / 112 : ℝ) * ρ ^ 2

def s3CubicMetricDeriv2 (ρ : ℝ) : ℝ := -(6 / 112 : ℝ) * ρ

lemma hasDerivAt_s3CubicMetric (ρ : ℝ) :
    HasDerivAt s3CubicMetric (s3CubicMetricDeriv ρ) ρ ∧
    HasDerivAt s3CubicMetricDeriv (s3CubicMetricDeriv2 ρ) ρ := by
  constructor
  · have h1 : HasDerivAt (fun t : ℝ => t - (1 / 112 : ℝ) * t ^ 3)
        (1 - (1 / 112 : ℝ) * (3 * ρ ^ (3 - 1))) ρ :=
      (hasDerivAt_id ρ).sub ((hasDerivAt_pow 3 ρ).const_mul (1 / 112 : ℝ))
    unfold s3CubicMetric s3CubicMetricDeriv
    convert h1 using 1
    norm_num
    ring
  · have h2 : HasDerivAt (fun t : ℝ => (1 : ℝ) - (3 / 112 : ℝ) * t ^ 2)
        (0 - (3 / 112 : ℝ) * (2 * ρ ^ (2 - 1))) ρ :=
      (hasDerivAt_const ρ (1 : ℝ)).sub ((hasDerivAt_pow 2 ρ).const_mul (3 / 112 : ℝ))
    unfold s3CubicMetricDeriv s3CubicMetricDeriv2
    convert h2 using 1
    norm_num
    ring

lemma sqrt_one_sub_quarter_sq_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2) :
    Real.sqrt (1 - ρ ^ 2 / 4) ≤ 1 - ρ ^ 2 / 8 - ρ ^ 4 / 128 := by
  have hx : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hx4 : ρ ^ 2 ≤ 4 := by nlinarith
  have hrhs_nn : 0 ≤ 1 - ρ ^ 2 / 8 - ρ ^ 4 / 128 := by nlinarith
  rw [← Real.sqrt_sq hrhs_nn]
  apply Real.sqrt_le_sqrt
  have hid : (1 - ρ ^ 2 / 8 - ρ ^ 4 / 128) ^ 2 - (1 - ρ ^ 2 / 4) =
      ρ ^ 6 / 512 + ρ ^ 8 / 16384 := by ring
  have hnn : 0 ≤ ρ ^ 6 / 512 + ρ ^ 8 / 16384 := by positivity
  linarith

theorem s3_cubic_metric_beats_one_eighth :
    (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 2 →
      (27 / 28 : ℝ) * ρ ≤ s3CubicMetric ρ ∧ s3CubicMetric ρ ≤ ρ ∧
      (25 / 28 : ℝ) ≤ s3CubicMetricDeriv ρ ∧ s3CubicMetricDeriv ρ ≤ 1 ∧
      (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ ≤ 1) ∧
    (∀ β ρ : ℝ, 0 ≤ β → β ≤ 2 / 15 → 0 ≤ ρ → ρ ≤ 2 →
      (4 - ρ ^ 2) * s3CubicMetricDeriv2 ρ - 3 * ρ * s3CubicMetricDeriv ρ +
        6 * β * ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ + 18 * β * ρ ≤
        -(3 / 3640 : ℝ) * s3CubicMetric ρ) ∧
    (∀ β ρ : ℝ, 0 ≤ β → β ≤ 4 / 25 → 0 ≤ ρ → ρ ≤ 2 →
      (4 - ρ ^ 2) * s3CubicMetricDeriv2 ρ - 3 * ρ * s3CubicMetricDeriv ρ +
        5 * β * ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ + 15 * β * ρ ≤
        -(3 / 3640 : ℝ) * s3CubicMetric ρ) ∧
    ((1 / 8 : ℝ) < 2 / 15 ∧ (3 / 20 : ℝ) < 4 / 25 ∧ (0 : ℝ) < -1 + 24 * (2 / 15 : ℝ)) := by

  have hcore : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 2 →
      (4 - ρ ^ 2) * s3CubicMetricDeriv2 ρ - 3 * ρ * s3CubicMetricDeriv ρ +
        (4 / 5 : ℝ) * ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ + (12 / 5 : ℝ) * ρ ≤
        -(3 / 3640 : ℝ) * s3CubicMetric ρ := by
    intro ρ hρ0 hρ2
    set x : ℝ := ρ ^ 2
    have hx0 : 0 ≤ x := sq_nonneg ρ
    have hx4 : x ≤ 4 := by dsimp only [x]; nlinarith
    have hf1_nn : 0 ≤ s3CubicMetricDeriv ρ := by
      unfold s3CubicMetricDeriv; nlinarith
    have hsq := sqrt_one_sub_quarter_sq_le hρ0 hρ2
    have hstep1 :
        (4 / 5 : ℝ) * ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ ≤
        (4 / 5 : ℝ) * ρ * (1 - x / 8 - x ^ 2 / 128) * s3CubicMetricDeriv ρ := by
      have hfac : 0 ≤ (4 / 5 : ℝ) * ρ * s3CubicMetricDeriv ρ := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsq hfac
      have hl : (4 / 5 : ℝ) * ρ * s3CubicMetricDeriv ρ * Real.sqrt (1 - ρ ^ 2 / 4) =
          (4 / 5 : ℝ) * ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ := by ring
      have hr : (4 / 5 : ℝ) * ρ * s3CubicMetricDeriv ρ * (1 - ρ ^ 2 / 8 - ρ ^ 4 / 128) =
          (4 / 5 : ℝ) * ρ * (1 - x / 8 - x ^ 2 / 128) * s3CubicMetricDeriv ρ := by
        dsimp only [x]; ring
      linarith

    have hpoly_eq :
        (4 - ρ ^ 2) * s3CubicMetricDeriv2 ρ - 3 * ρ * s3CubicMetricDeriv ρ +
          (4 / 5 : ℝ) * ρ * (1 - x / 8 - x ^ 2 / 128) * s3CubicMetricDeriv ρ + (12 / 5 : ℝ) * ρ =
        ρ * (-(1 / 70 : ℝ) + (1 / 80 : ℝ) * x - (1 / 280 : ℝ) * x ^ 2 + (3 / 17920 : ℝ) * x ^ 3) := by
      unfold s3CubicMetricDeriv s3CubicMetricDeriv2
      dsimp only [x]
      ring

    have hPx :
        -(1 / 70 : ℝ) + (1 / 80 : ℝ) * x - (1 / 280 : ℝ) * x ^ 2 + (3 / 17920 : ℝ) * x ^ 3 ≤
        -(3 / 3640 : ℝ) := by
      have hx3 : x ^ 3 ≤ 4 * x ^ 2 := by nlinarith [sq_nonneg x]
      have hquad :
          -(1 / 70 : ℝ) + (1 / 80 : ℝ) * x - (13 / 4480 : ℝ) * x ^ 2 =
          -(3 / 3640 : ℝ) - (13 / 4480 : ℝ) * (x - 28 / 13) ^ 2 := by ring
      nlinarith [sq_nonneg (x - 28 / 13)]
    have hf_le_ρ : s3CubicMetric ρ ≤ ρ := by
      unfold s3CubicMetric
      have : 0 ≤ (1 / 112 : ℝ) * ρ ^ 3 := by positivity
      linarith
    have hmul_ρ := mul_le_mul_of_nonneg_left hPx hρ0
    linarith
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · intro ρ hρ0 hρ2
    have hρ2_le : ρ ^ 2 ≤ 4 := by nlinarith
    have hρ3_le : ρ ^ 3 ≤ 4 * ρ := by nlinarith
    unfold s3CubicMetric s3CubicMetricDeriv
    refine ⟨by nlinarith, by nlinarith [pow_nonneg hρ0 3], by nlinarith, by nlinarith [sq_nonneg ρ], ?_⟩
    have h1 : 0 ≤ 1 - ρ ^ 2 / 4 := by nlinarith
    have h2 : 1 - ρ ^ 2 / 4 ≤ 1 := by nlinarith [sq_nonneg ρ]
    have h3 : 0 ≤ 1 - 3 / 112 * ρ ^ 2 := by nlinarith
    have h4 : 1 - 3 / 112 * ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
    nlinarith
  · intro β ρ hβ0 hβ_hi hρ0 hρ2
    have hf1_nn : 0 ≤ s3CubicMetricDeriv ρ := by unfold s3CubicMetricDeriv; nlinarith
    have hmono1 : 6 * β * ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ ≤
        (4 / 5 : ℝ) * ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ := by
      have hcoef : 6 * β ≤ 4 / 5 := by linarith
      have hfac : 0 ≤ ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ := by positivity
      have hm := mul_le_mul_of_nonneg_right hcoef hfac
      linarith
    have hmono2 : 18 * β * ρ ≤ (12 / 5 : ℝ) * ρ := by nlinarith
    linarith [hcore ρ hρ0 hρ2]
  · intro β ρ hβ0 hβ_hi hρ0 hρ2
    have hf1_nn : 0 ≤ s3CubicMetricDeriv ρ := by unfold s3CubicMetricDeriv; nlinarith
    have hmono1 : 5 * β * ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ ≤
        (4 / 5 : ℝ) * ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ := by
      have hcoef : 5 * β ≤ 4 / 5 := by linarith
      have hfac : 0 ≤ ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ := by positivity
      have hm := mul_le_mul_of_nonneg_right hcoef hfac
      linarith
    have hmono2 : 15 * β * ρ ≤ (12 / 5 : ℝ) * ρ := by nlinarith
    linarith [hcore ρ hρ0 hρ2]

end CubicMetricLift

end YMMassGap.ScaleAnomaly
