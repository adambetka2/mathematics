module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real MeasureTheory intervalIntegral

namespace YMMassGap.NonabelianRigidity.SU2SpectralGap

def radialWeight (κ θ : ℝ) : ℝ :=
  (Real.sin θ) ^ 2 * Real.exp (κ * Real.cos θ)

def VTrans (κ θ : ℝ) : ℝ :=
  2 / (Real.sin θ) ^ 2 + κ ^ 2 / 4 * (Real.sin θ) ^ 2 - 3 * κ / 2 * Real.cos θ - 1

def VZonal (κ θ : ℝ) : ℝ :=
  VTrans κ θ + κ * Real.cos θ

def VU1 (κ θ : ℝ) : ℝ :=
  κ ^ 2 / 4 * (Real.sin θ) ^ 2 - κ / 2 * Real.cos θ

def su2GapLower (κ : ℝ) : ℝ :=
  max 3 (7 / 4 + 3 * κ / 4)

lemma su2GapLower_ge_three (κ : ℝ) : (3 : ℝ) ≤ su2GapLower κ :=
  le_max_left _ _

lemma su2GapLower_ge_linear (κ : ℝ) : 7 / 4 + 3 * κ / 4 ≤ su2GapLower κ :=
  le_max_right _ _

lemma su2GapLower_pos (κ : ℝ) : 0 < su2GapLower κ :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (su2GapLower_ge_three κ)

lemma radialWeight_pos {κ θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    0 < radialWeight κ θ := by
  unfold radialWeight
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  positivity

def phiSinSq (a θ : ℝ) : ℝ :=
  (Real.sin θ) ^ 2 * Real.exp (a * Real.cos θ)

def phiSinSqDeriv (a θ : ℝ) : ℝ :=
  Real.sin θ * (2 * Real.cos θ - a * (Real.sin θ) ^ 2) * Real.exp (a * Real.cos θ)

def phiSinSqDeriv2 (a θ : ℝ) : ℝ :=
  (2 * (Real.cos θ) ^ 2 - 2 * (Real.sin θ) ^ 2 - 5 * a * (Real.sin θ) ^ 2 * Real.cos θ +
    a ^ 2 * (Real.sin θ) ^ 4) * Real.exp (a * Real.cos θ)

lemma phiSinSq_pos {a θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    0 < phiSinSq a θ := by
  unfold phiSinSq
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  positivity

lemma hasDerivAt_sq {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t => (f t) ^ 2) (2 * f x * f') x := by
  have hmul := h.mul h
  have hfun : f * f = fun t => (f t) ^ 2 := by
    funext t; simp [sq]
  rw [hfun] at hmul
  convert hmul using 1
  ring

lemma hasDerivAt_phiSinSq (a θ : ℝ) :
    HasDerivAt (phiSinSq a) (phiSinSqDeriv a θ) θ := by
  unfold phiSinSq phiSinSqDeriv
  have h1 : HasDerivAt (fun t => (Real.sin t) ^ 2) (2 * Real.sin θ * Real.cos θ) θ :=
    hasDerivAt_sq (Real.hasDerivAt_sin θ)
  have h2 : HasDerivAt (fun t => Real.exp (a * Real.cos t))
      (Real.exp (a * Real.cos θ) * (a * (-Real.sin θ))) θ :=
    ((Real.hasDerivAt_cos θ).const_mul a).exp
  convert h1.mul h2 using 1
  ring

lemma hasDerivAt_phiSinSqDeriv (a θ : ℝ) :
    HasDerivAt (phiSinSqDeriv a) (phiSinSqDeriv2 a θ) θ := by
  unfold phiSinSqDeriv phiSinSqDeriv2
  have hs := Real.hasDerivAt_sin θ
  have hc := Real.hasDerivAt_cos θ
  have hmid : HasDerivAt (fun t => 2 * Real.cos t - a * (Real.sin t) ^ 2)
      (2 * (-Real.sin θ) - a * (2 * Real.sin θ * Real.cos θ)) θ :=
    (hc.const_mul 2).sub ((hasDerivAt_sq hs).const_mul a)
  have hprod : HasDerivAt (fun t => Real.sin t * (2 * Real.cos t - a * (Real.sin t) ^ 2))
      (Real.cos θ * (2 * Real.cos θ - a * (Real.sin θ) ^ 2) +
        Real.sin θ * (2 * (-Real.sin θ) - a * (2 * Real.sin θ * Real.cos θ))) θ :=
    hs.mul hmid
  have hexp : HasDerivAt (fun t => Real.exp (a * Real.cos t))
      (Real.exp (a * Real.cos θ) * (a * (-Real.sin θ))) θ :=
    (hc.const_mul a).exp
  convert hprod.mul hexp using 1
  ring

theorem schrodinger_phiSinSq_trans (κ a θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    -phiSinSqDeriv2 a θ + VTrans κ θ * phiSinSq a θ =
      (3 + (5 * a - 3 * κ / 2) * Real.cos θ + (κ ^ 2 / 4 - a ^ 2) * (Real.sin θ) ^ 2) *
        phiSinSq a θ := by
  unfold phiSinSqDeriv2 VTrans phiSinSq
  have hsc : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hs2 : (Real.sin θ) ^ 2 ≠ 0 := pow_ne_zero 2 hsin
  field_simp [hs2]
  rw [hsc]
  ring

theorem lyapunov_transverse_const (κ θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    3 * phiSinSq (3 * κ / 10) θ ≤
      -phiSinSqDeriv2 (3 * κ / 10) θ + VTrans κ θ * phiSinSq (3 * κ / 10) θ := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  rw [schrodinger_phiSinSq_trans κ (3 * κ / 10) θ hsin]
  have hphi : 0 < phiSinSq (3 * κ / 10) θ := phiSinSq_pos hθ
  have hcoef : (3 : ℝ) ≤
      3 + (5 * (3 * κ / 10) - 3 * κ / 2) * Real.cos θ +
        (κ ^ 2 / 4 - (3 * κ / 10) ^ 2) * (Real.sin θ) ^ 2 := by
    have hsimp :
        3 + (5 * (3 * κ / 10) - 3 * κ / 2) * Real.cos θ +
          (κ ^ 2 / 4 - (3 * κ / 10) ^ 2) * (Real.sin θ) ^ 2 =
        3 + 4 / 25 * κ ^ 2 * (Real.sin θ) ^ 2 := by ring
    rw [hsimp]
    exact le_add_of_nonneg_right (by positivity)
  exact mul_le_mul_of_nonneg_right hcoef hphi.le

theorem lyapunov_zonal_const (κ θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    3 * phiSinSq (κ / 10) θ ≤
      -phiSinSqDeriv2 (κ / 10) θ + VZonal κ θ * phiSinSq (κ / 10) θ := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  unfold VZonal
  have htr := schrodinger_phiSinSq_trans κ (κ / 10) θ hsin
  have heq : -phiSinSqDeriv2 (κ / 10) θ + (VTrans κ θ + κ * Real.cos θ) * phiSinSq (κ / 10) θ =
      (3 + 6 / 25 * κ ^ 2 * (Real.sin θ) ^ 2) * phiSinSq (κ / 10) θ := by
    calc
      -phiSinSqDeriv2 (κ / 10) θ + (VTrans κ θ + κ * Real.cos θ) * phiSinSq (κ / 10) θ
          = (-phiSinSqDeriv2 (κ / 10) θ + VTrans κ θ * phiSinSq (κ / 10) θ) +
              κ * Real.cos θ * phiSinSq (κ / 10) θ := by ring
      _ = (3 + (5 * (κ / 10) - 3 * κ / 2) * Real.cos θ +
            (κ ^ 2 / 4 - (κ / 10) ^ 2) * (Real.sin θ) ^ 2) * phiSinSq (κ / 10) θ +
            κ * Real.cos θ * phiSinSq (κ / 10) θ := by rw [htr]
      _ = (3 + 6 / 25 * κ ^ 2 * (Real.sin θ) ^ 2) * phiSinSq (κ / 10) θ := by ring
  rw [heq]
  have hphi : 0 < phiSinSq (κ / 10) θ := phiSinSq_pos hθ
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hphi.le

def phiHalf (a θ : ℝ) : ℝ :=
  Real.sin θ * Real.sin (θ / 2) * Real.exp (a * Real.cos θ)

def phiHalfDeriv (a θ : ℝ) : ℝ :=
  (Real.cos θ * Real.sin (θ / 2) + Real.sin θ * Real.cos (θ / 2) / 2 -
    a * (Real.sin θ) ^ 2 * Real.sin (θ / 2)) * Real.exp (a * Real.cos θ)

def phiHalfDeriv2 (a θ : ℝ) : ℝ :=
  let t := θ / 2
  ((Real.sin t) ^ 2 * Real.cos t *
    (2 * a ^ 2 * (Real.sin θ) ^ 2 - 8 * a * Real.cos θ - 2 * a - 9 / 2) +
    Real.cos t) * Real.exp (a * Real.cos θ)

lemma phiHalf_pos {a θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    0 < phiHalf a θ := by
  unfold phiHalf
  have h1 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have h2 : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  positivity

lemma hasDerivAt_phiHalf (a θ : ℝ) :
    HasDerivAt (phiHalf a) (phiHalfDeriv a θ) θ := by
  unfold phiHalf phiHalfDeriv
  have hs1 := Real.hasDerivAt_sin θ
  have hs2 : HasDerivAt (fun x => Real.sin (x / 2)) (Real.cos (θ / 2) * (1 / 2)) θ := by
    have hh : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ := by
      simpa using (hasDerivAt_id θ).div_const (2 : ℝ)
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (θ / 2)).comp θ hh
  have hp := hs1.mul hs2
  have hexp : HasDerivAt (fun x => Real.exp (a * Real.cos x))
      (Real.exp (a * Real.cos θ) * (a * (-Real.sin θ))) θ :=
    ((Real.hasDerivAt_cos θ).const_mul a).exp
  convert hp.mul hexp using 1
  simp only [Pi.mul_apply]
  ring

lemma hasDerivAt_phiHalfDeriv (a θ : ℝ) :
    HasDerivAt (phiHalfDeriv a) (phiHalfDeriv2 a θ) θ := by
  unfold phiHalfDeriv phiHalfDeriv2
  have hs := Real.hasDerivAt_sin θ
  have hc := Real.hasDerivAt_cos θ
  have hh : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ := by
    simpa using (hasDerivAt_id θ).div_const (2 : ℝ)
  have hs2 : HasDerivAt (fun x => Real.sin (x / 2)) (Real.cos (θ / 2) * (1 / 2)) θ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (θ / 2)).comp θ hh
  have hc2 : HasDerivAt (fun x => Real.cos (x / 2)) ((-Real.sin (θ / 2)) * (1 / 2)) θ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (θ / 2)).comp θ hh
  have ht1 : HasDerivAt (fun x => Real.cos x * Real.sin (x / 2))
      ((-Real.sin θ) * Real.sin (θ / 2) + Real.cos θ * (Real.cos (θ / 2) * (1 / 2))) θ :=
    hc.mul hs2
  have ht2 : HasDerivAt (fun x => Real.sin x * Real.cos (x / 2) / 2)
      ((Real.cos θ * Real.cos (θ / 2) + Real.sin θ * ((-Real.sin (θ / 2)) * (1 / 2))) / 2) θ :=
    (hs.mul hc2).div_const 2
  have hss : HasDerivAt (fun x => (Real.sin x) ^ 2) (2 * Real.sin θ * Real.cos θ) θ :=
    hasDerivAt_sq hs
  have ht3 : HasDerivAt (fun x => a * (Real.sin x) ^ 2 * Real.sin (x / 2))
      ((a * (2 * Real.sin θ * Real.cos θ)) * Real.sin (θ / 2) +
        (a * (Real.sin θ) ^ 2) * (Real.cos (θ / 2) * (1 / 2))) θ :=
    (hss.const_mul a).mul hs2
  have hpre := (ht1.add ht2).sub ht3
  have hexp : HasDerivAt (fun x => Real.exp (a * Real.cos x))
      (Real.exp (a * Real.cos θ) * (a * (-Real.sin θ))) θ :=
    (hc.const_mul a).exp
  convert hpre.mul hexp using 1
  dsimp only
  simp only [Pi.sub_apply, Pi.add_apply]
  have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [two_mul, add_halves] using Real.sin_two_mul (θ / 2)
  have hcos2 : Real.cos θ = (Real.cos (θ / 2)) ^ 2 - (Real.sin (θ / 2)) ^ 2 := by
    simpa [two_mul, add_halves] using Real.cos_two_mul' (θ / 2)
  have hc2eq : (Real.cos (θ / 2)) ^ 2 = 1 - (Real.sin (θ / 2)) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hsin2, hcos2]
  set s := Real.sin (θ / 2)
  set c := Real.cos (θ / 2)
  set E := Real.exp (a * (c ^ 2 - s ^ 2))
  symm
  calc
    (((-(2 * s * c) * s + (c ^ 2 - s ^ 2) * (c * (1 / 2))) +
        ((c ^ 2 - s ^ 2) * c + 2 * s * c * (-s * (1 / 2))) / 2 -
        (a * (2 * (2 * s * c) * (c ^ 2 - s ^ 2)) * s +
          a * (2 * s * c) ^ 2 * (c * (1 / 2)))) * E +
      ((c ^ 2 - s ^ 2) * s + 2 * s * c * c / 2 - a * (2 * s * c) ^ 2 * s) *
        (E * (a * -(2 * s * c))))
      = c * E *
        (c ^ 2 - 7 / 2 * s ^ 2 - 10 * a * s ^ 2 * c ^ 2 + 6 * a * s ^ 4 +
          8 * a ^ 2 * s ^ 4 * c ^ 2) := by ring
    _ = c * E *
        ((1 - s ^ 2) - 7 / 2 * s ^ 2 - 10 * a * s ^ 2 * (1 - s ^ 2) + 6 * a * s ^ 4 +
          8 * a ^ 2 * s ^ 4 * (1 - s ^ 2)) := by rw [hc2eq]
    _ = c * E *
        (s ^ 2 * (8 * a ^ 2 * s ^ 2 * (1 - s ^ 2) - 8 * a * ((1 - s ^ 2) - s ^ 2) - 2 * a - 9 / 2) + 1) := by
          ring
    _ = (s ^ 2 * c *
          (2 * a ^ 2 * (2 * s * c) ^ 2 - 8 * a * (c ^ 2 - s ^ 2) - 2 * a - 9 / 2) + c) * E := by
          rw [← hc2eq]; ring

theorem schrodinger_phiHalf_trans (κ a θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    -phiHalfDeriv2 a θ + VTrans κ θ * phiHalf a θ =
      (7 / 4 + (1 - (Real.cos (θ / 2)) ^ 2) / (2 * (Real.cos (θ / 2)) ^ 2) + a +
        (4 * a - 3 * κ / 2) * (2 * (Real.cos (θ / 2)) ^ 2 - 1) +
        (κ ^ 2 - 4 * a ^ 2) * (Real.cos (θ / 2)) ^ 2 * (1 - (Real.cos (θ / 2)) ^ 2)) *
        phiHalf a θ := by
  set v := (Real.cos (θ / 2)) ^ 2
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hcos_h : Real.cos (θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩).ne'
  have hv_ne : v ≠ 0 := pow_ne_zero 2 hcos_h
  have h2v_ne : 2 * v ≠ 0 := mul_ne_zero two_ne_zero hv_ne
  have hs2 : (Real.sin θ) ^ 2 ≠ 0 := pow_ne_zero 2 hsin
  have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [two_mul, add_halves] using Real.sin_two_mul (θ / 2)
  have hcos2 : Real.cos θ = 2 * v - 1 := by
    have h := Real.cos_two_mul (θ / 2)
    simpa [v, two_mul, add_halves] using h
  have hs2h : (Real.sin (θ / 2)) ^ 2 = 1 - v := by
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hc2h : (Real.cos (θ / 2)) ^ 2 = v := rfl
  have hpow4 : (Real.sin (θ / 2)) ^ 4 = (1 - v) ^ 2 := by
    calc (Real.sin (θ / 2)) ^ 4 = ((Real.sin (θ / 2)) ^ 2) ^ 2 := by ring
      _ = (1 - v) ^ 2 := by rw [hs2h]
  have hc4 : (Real.cos (θ / 2)) ^ 4 = v ^ 2 := by
    calc (Real.cos (θ / 2)) ^ 4 = ((Real.cos (θ / 2)) ^ 2) ^ 2 := by ring
      _ = v ^ 2 := by rw [hc2h]
  apply mul_right_cancel₀ (mul_ne_zero hs2 h2v_ne)
  unfold phiHalfDeriv2 VTrans phiHalf
  dsimp only
  have hlhs_clear :
      (-((Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2) *
            (2 * a ^ 2 * Real.sin θ ^ 2 - 8 * a * Real.cos θ - 2 * a - 9 / 2) +
          Real.cos (θ / 2)) * Real.exp (a * Real.cos θ)) +
        (2 / Real.sin θ ^ 2 + κ ^ 2 / 4 * Real.sin θ ^ 2 - 3 * κ / 2 * Real.cos θ - 1) *
          (Real.sin θ * Real.sin (θ / 2) * Real.exp (a * Real.cos θ))) *
        (Real.sin θ ^ 2 * (2 * v)) =
      (-(Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2) *
            (2 * a ^ 2 * Real.sin θ ^ 2 - 8 * a * Real.cos θ - 2 * a - 9 / 2) +
          Real.cos (θ / 2)) * Real.exp (a * Real.cos θ) * Real.sin θ ^ 2 +
        (2 + κ ^ 2 / 4 * Real.sin θ ^ 4 - 3 * κ / 2 * Real.cos θ * Real.sin θ ^ 2 -
          Real.sin θ ^ 2) * (Real.sin θ * Real.sin (θ / 2) * Real.exp (a * Real.cos θ))) *
        (2 * v) := by
    field_simp [hs2]
  have hrhs_clear :
      (7 / 4 + (1 - v) / (2 * v) + a + (4 * a - 3 * κ / 2) * (2 * v - 1) +
        (κ ^ 2 - 4 * a ^ 2) * v * (1 - v)) *
        (Real.sin θ * Real.sin (θ / 2) * Real.exp (a * Real.cos θ)) *
        (Real.sin θ ^ 2 * (2 * v)) =
      ((7 / 4 * (2 * v) + (1 - v) + a * (2 * v) +
        (4 * a - 3 * κ / 2) * (2 * v - 1) * (2 * v) +
        (κ ^ 2 - 4 * a ^ 2) * v * (1 - v) * (2 * v)) *
        (Real.sin θ * Real.sin (θ / 2) * Real.exp (a * Real.cos θ))) * Real.sin θ ^ 2 := by
    field_simp [h2v_ne]
  rw [hlhs_clear, hrhs_clear, hsin2, hcos2]
  set s := Real.sin (θ / 2)
  set c := Real.cos (θ / 2)
  set E := Real.exp (a * (2 * v - 1))
  calc
    (-(s ^ 2 * c * (2 * a ^ 2 * (2 * s * c) ^ 2 - 8 * a * (2 * v - 1) - 2 * a - 9 / 2) + c) * E *
        (2 * s * c) ^ 2 +
      (2 + κ ^ 2 / 4 * (2 * s * c) ^ 4 -
        3 * κ / 2 * (2 * v - 1) * (2 * s * c) ^ 2 - (2 * s * c) ^ 2) *
        (2 * s * c * s * E)) * (2 * v)
      = c * E * (2 * v) *
        (-(s ^ 2 * (8 * a ^ 2 * s ^ 2 * c ^ 2 - 8 * a * (2 * v - 1) - 2 * a - 9 / 2) + 1) *
            (4 * s ^ 2 * c ^ 2) +
          (2 + 4 * κ ^ 2 * s ^ 4 * c ^ 4 - 6 * κ * (2 * v - 1) * s ^ 2 * c ^ 2 -
            4 * s ^ 2 * c ^ 2) * (2 * s ^ 2)) := by ring
    _ = c * E * (2 * v) *
        (-((1 - v) * (8 * a ^ 2 * (1 - v) * v - 8 * a * (2 * v - 1) - 2 * a - 9 / 2) + 1) *
            (4 * (1 - v) * v) +
          (2 + 4 * κ ^ 2 * (1 - v) ^ 2 * v ^ 2 - 6 * κ * (2 * v - 1) * (1 - v) * v -
            4 * (1 - v) * v) * (2 * (1 - v))) := by rw [hs2h, hc2h, hpow4, hc4]
    _ = c * E *
        ((7 / 4 * (2 * v) + (1 - v) + a * (2 * v) +
          (4 * a - 3 * κ / 2) * (2 * v - 1) * (2 * v) +
          (κ ^ 2 - 4 * a ^ 2) * v * (1 - v) * (2 * v)) *
          (8 * (1 - v) ^ 2 * v)) := by ring
    _ = ((7 / 4 * (2 * v) + (1 - v) + a * (2 * v) +
          (4 * a - 3 * κ / 2) * (2 * v - 1) * (2 * v) +
          (κ ^ 2 - 4 * a ^ 2) * v * (1 - v) * (2 * v)) *
          (2 * s * c * s * E)) * (2 * s * c) ^ 2 := by
          have : 8 * (1 - v) ^ 2 * v = 8 * s ^ 4 * c ^ 2 := by rw [hpow4, hc2h]
          rw [this]; ring

theorem lyapunov_transverse_linear {κ θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    (7 / 4 + 3 * κ / 4) * phiHalf (9 * κ / 20) θ ≤
      -phiHalfDeriv2 (9 * κ / 20) θ + VTrans κ θ * phiHalf (9 * κ / 20) θ := by
  have hq := schrodinger_phiHalf_trans κ (9 * κ / 20) θ hθ
  rw [hq]
  have hphi : 0 < phiHalf (9 * κ / 20) θ := phiHalf_pos hθ
  set v := (Real.cos (θ / 2)) ^ 2
  have hv_pos : 0 < v :=
    sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩)
  have h1mv : 0 ≤ 1 - v := by
    have := Real.sin_sq_add_cos_sq (θ / 2)
    nlinarith [sq_nonneg (Real.sin (θ / 2))]
  have hcoef : 7 / 4 + 3 * κ / 4 ≤
      7 / 4 + (1 - v) / (2 * v) + 9 * κ / 20 +
        (4 * (9 * κ / 20) - 3 * κ / 2) * (2 * v - 1) +
        (κ ^ 2 - 4 * (9 * κ / 20) ^ 2) * v * (1 - v) := by

    have hdiff :
        (7 / 4 + (1 - v) / (2 * v) + 9 * κ / 20 +
          (4 * (9 * κ / 20) - 3 * κ / 2) * (2 * v - 1) +
          (κ ^ 2 - 4 * (9 * κ / 20) ^ 2) * v * (1 - v)) - (7 / 4 + 3 * κ / 4) =
        (1 - v) * ((1 - 3 / 5 * κ * v) ^ 2 / (2 * v) + 1 / 100 * κ ^ 2 * v) := by
      field_simp [hv_pos.ne']
      ring
    have hnn : 0 ≤ (1 - v) * ((1 - 3 / 5 * κ * v) ^ 2 / (2 * v) + 1 / 100 * κ ^ 2 * v) := by
      positivity
    linarith
  exact mul_le_mul_of_nonneg_right hcoef hphi.le

theorem lyapunov_zonal_linear {κ θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    (7 / 4 + 3 * κ / 4) * phiHalf (κ / 4) θ ≤
      -phiHalfDeriv2 (κ / 4) θ + VZonal κ θ * phiHalf (κ / 4) θ := by
  unfold VZonal
  have hq := schrodinger_phiHalf_trans κ (κ / 4) θ hθ
  set v := (Real.cos (θ / 2)) ^ 2
  have hcos2 : Real.cos θ = 2 * v - 1 := by
    have h := Real.cos_two_mul (θ / 2)
    simpa [v, two_mul, add_halves] using h
  have heq :
      -phiHalfDeriv2 (κ / 4) θ + (VTrans κ θ + κ * Real.cos θ) * phiHalf (κ / 4) θ =
      (7 / 4 + (1 - v) / (2 * v) + κ / 4 +
        (4 * (κ / 4) - κ / 2) * (2 * v - 1) +
        (κ ^ 2 - 4 * (κ / 4) ^ 2) * v * (1 - v)) * phiHalf (κ / 4) θ := by
    calc
      -phiHalfDeriv2 (κ / 4) θ + (VTrans κ θ + κ * Real.cos θ) * phiHalf (κ / 4) θ
          = (-phiHalfDeriv2 (κ / 4) θ + VTrans κ θ * phiHalf (κ / 4) θ) +
              κ * Real.cos θ * phiHalf (κ / 4) θ := by ring
      _ = (7 / 4 + (1 - v) / (2 * v) + κ / 4 +
            (4 * (κ / 4) - 3 * κ / 2) * (2 * v - 1) +
            (κ ^ 2 - 4 * (κ / 4) ^ 2) * v * (1 - v)) * phiHalf (κ / 4) θ +
            κ * (2 * v - 1) * phiHalf (κ / 4) θ := by rw [hq, hcos2]
      _ = _ := by ring
  rw [heq]
  have hphi : 0 < phiHalf (κ / 4) θ := phiHalf_pos hθ
  have hv_pos : 0 < v :=
    sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩)
  have h1mv : 0 ≤ 1 - v := by
    have := Real.sin_sq_add_cos_sq (θ / 2)
    nlinarith [sq_nonneg (Real.sin (θ / 2))]
  have hcoef : 7 / 4 + 3 * κ / 4 ≤
      7 / 4 + (1 - v) / (2 * v) + κ / 4 +
        (4 * (κ / 4) - κ / 2) * (2 * v - 1) +
        (κ ^ 2 - 4 * (κ / 4) ^ 2) * v * (1 - v) := by
    have hdiff :
        (7 / 4 + (1 - v) / (2 * v) + κ / 4 +
          (4 * (κ / 4) - κ / 2) * (2 * v - 1) +
          (κ ^ 2 - 4 * (κ / 4) ^ 2) * v * (1 - v)) - (7 / 4 + 3 * κ / 4) =
        (1 - v) * ((1 - κ * v) ^ 2 / (2 * v) + 1 / 4 * κ ^ 2 * v) := by
      field_simp [hv_pos.ne']
      ring
    have hnn : 0 ≤ (1 - v) * ((1 - κ * v) ^ 2 / (2 * v) + 1 / 4 * κ ^ 2 * v) := by
      positivity
    linarith
  exact mul_le_mul_of_nonneg_right hcoef hphi.le

def phiU1 (κ θ : ℝ) : ℝ :=
  Real.sin θ * Real.exp ((κ / 6) * Real.cos θ)

def phiU1Deriv (κ θ : ℝ) : ℝ :=
  (Real.cos θ - (κ / 6) * (Real.sin θ) ^ 2) * Real.exp ((κ / 6) * Real.cos θ)

def phiU1Deriv2 (κ θ : ℝ) : ℝ :=
  (-Real.sin θ - 3 * (κ / 6) * Real.sin θ * Real.cos θ +
    (κ / 6) ^ 2 * (Real.sin θ) ^ 3) * Real.exp ((κ / 6) * Real.cos θ)

lemma hasDerivAt_phiU1 (κ θ : ℝ) : HasDerivAt (phiU1 κ) (phiU1Deriv κ θ) θ := by
  unfold phiU1 phiU1Deriv
  have hs := Real.hasDerivAt_sin θ
  have hexp : HasDerivAt (fun t => Real.exp ((κ / 6) * Real.cos t))
      (Real.exp ((κ / 6) * Real.cos θ) * ((κ / 6) * (-Real.sin θ))) θ :=
    ((Real.hasDerivAt_cos θ).const_mul (κ / 6)).exp
  convert hs.mul hexp using 1
  ring

lemma hasDerivAt_phiU1Deriv (κ θ : ℝ) : HasDerivAt (phiU1Deriv κ) (phiU1Deriv2 κ θ) θ := by
  unfold phiU1Deriv phiU1Deriv2
  have hs := Real.hasDerivAt_sin θ
  have hc := Real.hasDerivAt_cos θ
  have hss : HasDerivAt (fun t => (Real.sin t) ^ 2) (2 * Real.sin θ * Real.cos θ) θ :=
    hasDerivAt_sq hs
  have hpre := hc.sub (hss.const_mul (κ / 6))
  have hexp : HasDerivAt (fun t => Real.exp ((κ / 6) * Real.cos t))
      (Real.exp ((κ / 6) * Real.cos θ) * ((κ / 6) * (-Real.sin θ))) θ :=
    (hc.const_mul (κ / 6)).exp
  convert hpre.mul hexp using 1
  simp only [Pi.sub_apply]
  ring

theorem lyapunov_u1_const (κ θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    1 * phiU1 κ θ ≤ -phiU1Deriv2 κ θ + VU1 κ θ * phiU1 κ θ := by
  unfold phiU1Deriv2 VU1 phiU1
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have heq :
      -((-Real.sin θ - 3 * (κ / 6) * Real.sin θ * Real.cos θ +
          (κ / 6) ^ 2 * (Real.sin θ) ^ 3) * Real.exp ((κ / 6) * Real.cos θ)) +
        (κ ^ 2 / 4 * (Real.sin θ) ^ 2 - κ / 2 * Real.cos θ) *
          (Real.sin θ * Real.exp ((κ / 6) * Real.cos θ)) =
      (1 + 2 / 9 * κ ^ 2 * (Real.sin θ) ^ 2) * (Real.sin θ * Real.exp ((κ / 6) * Real.cos θ)) := by
    ring
  rw [heq]
  have hpos : 0 < Real.sin θ * Real.exp ((κ / 6) * Real.cos θ) := by positivity
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hpos.le

lemma picone_pointwise {u u' φ φ' φ'' V : ℝ} (hφ : φ ≠ 0) :
    u' ^ 2 + V * u ^ 2 =
      (u' - (φ' / φ) * u) ^ 2 + ((-φ'' + V * φ) / φ) * u ^ 2 +
        (2 * u * u' * (φ' / φ) + u ^ 2 * ((φ'' * φ - φ' ^ 2) / φ ^ 2)) := by
  field_simp [hφ]
  ring

lemma hasDerivAt_picone_flux {u u' φ φ' φ'' : ℝ → ℝ} {t : ℝ}
    (hu : HasDerivAt u (u' t) t) (hφ : HasDerivAt φ (φ' t) t)
    (hφ' : HasDerivAt φ' (φ'' t) t) (hφ0 : φ t ≠ 0) :
    HasDerivAt (fun s => (u s) ^ 2 * (φ' s / φ s))
      (2 * u t * u' t * (φ' t / φ t) + (u t) ^ 2 * ((φ'' t * φ t - (φ' t) ^ 2) / (φ t) ^ 2)) t := by
  have h1 : HasDerivAt (fun s => (u s) ^ 2) (2 * u t * u' t) t := hasDerivAt_sq hu
  have h2 : HasDerivAt (fun s => φ' s / φ s) ((φ'' t * φ t - φ' t * φ' t) / (φ t) ^ 2) t :=
    hφ'.div hφ hφ0
  convert h1.mul h2 using 1
  ring

theorem sturm_liouville_lower_bound {a b lam : ℝ} (hab : a ≤ b)
    {u u' φ φ' φ'' V : ℝ → ℝ}
    (hu_a : u a = 0) (hu_b : u b = 0)
    (hu : ∀ t ∈ Set.uIcc a b, HasDerivAt u (u' t) t)
    (hφ : ∀ t ∈ Set.uIcc a b, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Set.uIcc a b, HasDerivAt φ' (φ'' t) t)
    (hφ_pos : ∀ t ∈ Set.uIcc a b, 0 < φ t)
    (hsuper : ∀ t ∈ Set.uIcc a b, lam * φ t ≤ -φ'' t + V t * φ t)
    (hInt_lhs : IntervalIntegrable (fun t => (u' t) ^ 2 + V t * (u t) ^ 2) volume a b)
    (hInt_rhs : IntervalIntegrable (fun t => lam * (u t) ^ 2) volume a b)
    (hInt_flux : IntervalIntegrable (fun t =>
      2 * u t * u' t * (φ' t / φ t) + (u t) ^ 2 * ((φ'' t * φ t - (φ' t) ^ 2) / (φ t) ^ 2)) volume a b) :
    lam * ∫ t in a..b, (u t) ^ 2 ≤ ∫ t in a..b, ((u' t) ^ 2 + V t * (u t) ^ 2) := by
  have hflux_zero :
      ∫ t in a..b, (2 * u t * u' t * (φ' t / φ t) +
        (u t) ^ 2 * ((φ'' t * φ t - (φ' t) ^ 2) / (φ t) ^ 2)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => (u s) ^ 2 * (φ' s / φ s))
      (fun t ht => hasDerivAt_picone_flux (hu t ht) (hφ t ht) (hφ' t ht) (hφ_pos t ht).ne')
      hInt_flux]
    simp [hu_a, hu_b]
  have hpt : ∀ t ∈ Set.Icc a b,
      lam * (u t) ^ 2 +
        (2 * u t * u' t * (φ' t / φ t) +
          (u t) ^ 2 * ((φ'' t * φ t - (φ' t) ^ 2) / (φ t) ^ 2)) ≤
      (u' t) ^ 2 + V t * (u t) ^ 2 := by
    intro t ht
    have ht' : t ∈ Set.uIcc a b := Set.Icc_subset_uIcc ht
    have hpos := hφ_pos t ht'
    rw [picone_pointwise (u := u t) (u' := u' t) (φ := φ t) (φ' := φ' t) (φ'' := φ'' t)
      (V := V t) hpos.ne']
    have hlam_le : lam ≤ (-φ'' t + V t * φ t) / φ t :=
      (le_div_iff₀ hpos).2 (hsuper t ht')
    have hsq : 0 ≤ (u' t - φ' t / φ t * u t) ^ 2 := sq_nonneg _
    have hmul : lam * (u t) ^ 2 ≤ (-φ'' t + V t * φ t) / φ t * (u t) ^ 2 :=
      mul_le_mul_of_nonneg_right hlam_le (sq_nonneg _)
    linarith
  have hint := intervalIntegral.integral_mono_on hab (hInt_rhs.add hInt_flux) hInt_lhs hpt
  rw [intervalIntegral.integral_add hInt_rhs hInt_flux, hflux_zero, add_zero,
    intervalIntegral.integral_const_mul] at hint
  exact hint

theorem transverse_energy_lower_bound {κ a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi)
    {u u' : ℝ → ℝ} (hu_a : u a = 0) (hu_b : u b = 0)
    (hu : ∀ t ∈ Set.uIcc a b, HasDerivAt u (u' t) t)
    (hu_cont : ContinuousOn u (Set.uIcc a b))
    (hu'_cont : ContinuousOn u' (Set.uIcc a b)) :
    su2GapLower κ * ∫ t in a..b, (u t) ^ 2 ≤
      ∫ t in a..b, ((u' t) ^ 2 + VTrans κ t * (u t) ^ 2) := by
  have hsub : Set.uIcc a b ⊆ Set.Ioo (0 : ℝ) Real.pi := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
  have hV_cont : ContinuousOn (VTrans κ) (Set.uIcc a b) := by
    unfold VTrans
    refine (((continuousOn_const.div
      ((Real.continuous_sin.continuousOn).pow 2)
      (fun t ht => pow_ne_zero 2 (Real.sin_pos_of_pos_of_lt_pi (hsub ht).1 (hsub ht).2).ne')).add
      (continuousOn_const.mul ((Real.continuous_sin.continuousOn).pow 2))).sub
      (continuousOn_const.mul Real.continuous_cos.continuousOn)).sub continuousOn_const
  have hInt_lhs : IntervalIntegrable (fun t => (u' t) ^ 2 + VTrans κ t * (u t) ^ 2) volume a b :=
    ((hu'_cont.pow 2).add (hV_cont.mul (hu_cont.pow 2))).intervalIntegrable
  have hInt_u2 : IntervalIntegrable (fun t => (u t) ^ 2) volume a b :=
    (hu_cont.pow 2).intervalIntegrable

  have h3 : 3 * ∫ t in a..b, (u t) ^ 2 ≤ ∫ t in a..b, ((u' t) ^ 2 + VTrans κ t * (u t) ^ 2) := by
    have hφ_cont : ContinuousOn (phiSinSq (3 * κ / 10)) (Set.uIcc a b) := by
      unfold phiSinSq; fun_prop
    have hφ'_cont : ContinuousOn (phiSinSqDeriv (3 * κ / 10)) (Set.uIcc a b) := by
      unfold phiSinSqDeriv; fun_prop
    have hφ''_cont : ContinuousOn (phiSinSqDeriv2 (3 * κ / 10)) (Set.uIcc a b) := by
      unfold phiSinSqDeriv2; fun_prop
    have hφ_ne : ∀ t ∈ Set.uIcc a b, phiSinSq (3 * κ / 10) t ≠ 0 :=
      fun t ht => (phiSinSq_pos (hsub ht)).ne'
    have hInt_flux : IntervalIntegrable (fun t =>
        2 * u t * u' t * (phiSinSqDeriv (3 * κ / 10) t / phiSinSq (3 * κ / 10) t) +
        (u t) ^ 2 * ((phiSinSqDeriv2 (3 * κ / 10) t * phiSinSq (3 * κ / 10) t -
          (phiSinSqDeriv (3 * κ / 10) t) ^ 2) / (phiSinSq (3 * κ / 10) t) ^ 2)) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (((continuousOn_const.mul hu_cont).mul hu'_cont).mul
        (hφ'_cont.div hφ_cont hφ_ne)).add ((hu_cont.pow 2).mul
        (((hφ''_cont.mul hφ_cont).sub (hφ'_cont.pow 2)).div (hφ_cont.pow 2)
          (fun t ht => pow_ne_zero 2 (hφ_ne t ht))))
    exact sturm_liouville_lower_bound hab hu_a hu_b hu
      (fun t _ => hasDerivAt_phiSinSq _ t)
      (fun t _ => hasDerivAt_phiSinSqDeriv _ t)
      (fun t ht => phiSinSq_pos (hsub ht))
      (fun t ht => lyapunov_transverse_const κ t (hsub ht))
      hInt_lhs (hInt_u2.const_mul 3) hInt_flux
  have hlin : (7 / 4 + 3 * κ / 4) * ∫ t in a..b, (u t) ^ 2 ≤
      ∫ t in a..b, ((u' t) ^ 2 + VTrans κ t * (u t) ^ 2) := by
    have hφ_cont : ContinuousOn (phiHalf (9 * κ / 20)) (Set.uIcc a b) := by
      unfold phiHalf; fun_prop
    have hφ'_cont : ContinuousOn (phiHalfDeriv (9 * κ / 20)) (Set.uIcc a b) := by
      unfold phiHalfDeriv; fun_prop
    have hφ''_cont : ContinuousOn (phiHalfDeriv2 (9 * κ / 20)) (Set.uIcc a b) := by
      unfold phiHalfDeriv2; fun_prop
    have hφ_ne : ∀ t ∈ Set.uIcc a b, phiHalf (9 * κ / 20) t ≠ 0 :=
      fun t ht => (phiHalf_pos (hsub ht)).ne'
    have hInt_flux : IntervalIntegrable (fun t =>
        2 * u t * u' t * (phiHalfDeriv (9 * κ / 20) t / phiHalf (9 * κ / 20) t) +
        (u t) ^ 2 * ((phiHalfDeriv2 (9 * κ / 20) t * phiHalf (9 * κ / 20) t -
          (phiHalfDeriv (9 * κ / 20) t) ^ 2) / (phiHalf (9 * κ / 20) t) ^ 2)) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (((continuousOn_const.mul hu_cont).mul hu'_cont).mul
        (hφ'_cont.div hφ_cont hφ_ne)).add ((hu_cont.pow 2).mul
        (((hφ''_cont.mul hφ_cont).sub (hφ'_cont.pow 2)).div (hφ_cont.pow 2)
          (fun t ht => pow_ne_zero 2 (hφ_ne t ht))))
    exact sturm_liouville_lower_bound hab hu_a hu_b hu
      (fun t _ => hasDerivAt_phiHalf _ t)
      (fun t _ => hasDerivAt_phiHalfDeriv _ t)
      (fun t ht => phiHalf_pos (hsub ht))
      (fun t ht => lyapunov_transverse_linear (hsub ht))
      hInt_lhs (hInt_u2.const_mul _) hInt_flux
  unfold su2GapLower
  rcases le_total (3 : ℝ) (7 / 4 + 3 * κ / 4) with h | h
  · rw [max_eq_right h]; exact hlin
  · rw [max_eq_left h]; exact h3

theorem zonal_partner_energy_lower_bound {κ a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi)
    {v v' : ℝ → ℝ} (hv_a : v a = 0) (hv_b : v b = 0)
    (hv : ∀ t ∈ Set.uIcc a b, HasDerivAt v (v' t) t)
    (hv_cont : ContinuousOn v (Set.uIcc a b))
    (hv'_cont : ContinuousOn v' (Set.uIcc a b)) :
    su2GapLower κ * ∫ t in a..b, (v t) ^ 2 ≤
      ∫ t in a..b, ((v' t) ^ 2 + VZonal κ t * (v t) ^ 2) := by
  have hsub : Set.uIcc a b ⊆ Set.Ioo (0 : ℝ) Real.pi := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
  have hV_cont : ContinuousOn (VZonal κ) (Set.uIcc a b) := by
    unfold VZonal VTrans
    refine ((((continuousOn_const.div
      ((Real.continuous_sin.continuousOn).pow 2)
      (fun t ht => pow_ne_zero 2 (Real.sin_pos_of_pos_of_lt_pi (hsub ht).1 (hsub ht).2).ne')).add
      (continuousOn_const.mul ((Real.continuous_sin.continuousOn).pow 2))).sub
      (continuousOn_const.mul Real.continuous_cos.continuousOn)).sub continuousOn_const).add
      (continuousOn_const.mul Real.continuous_cos.continuousOn)
  have hInt_lhs : IntervalIntegrable (fun t => (v' t) ^ 2 + VZonal κ t * (v t) ^ 2) volume a b :=
    ((hv'_cont.pow 2).add (hV_cont.mul (hv_cont.pow 2))).intervalIntegrable
  have hInt_v2 : IntervalIntegrable (fun t => (v t) ^ 2) volume a b :=
    (hv_cont.pow 2).intervalIntegrable
  have h3 : 3 * ∫ t in a..b, (v t) ^ 2 ≤ ∫ t in a..b, ((v' t) ^ 2 + VZonal κ t * (v t) ^ 2) := by
    have hφ_cont : ContinuousOn (phiSinSq (κ / 10)) (Set.uIcc a b) := by unfold phiSinSq; fun_prop
    have hφ'_cont : ContinuousOn (phiSinSqDeriv (κ / 10)) (Set.uIcc a b) := by
      unfold phiSinSqDeriv; fun_prop
    have hφ''_cont : ContinuousOn (phiSinSqDeriv2 (κ / 10)) (Set.uIcc a b) := by
      unfold phiSinSqDeriv2; fun_prop
    have hφ_ne : ∀ t ∈ Set.uIcc a b, phiSinSq (κ / 10) t ≠ 0 :=
      fun t ht => (phiSinSq_pos (hsub ht)).ne'
    have hInt_flux : IntervalIntegrable (fun t =>
        2 * v t * v' t * (phiSinSqDeriv (κ / 10) t / phiSinSq (κ / 10) t) +
        (v t) ^ 2 * ((phiSinSqDeriv2 (κ / 10) t * phiSinSq (κ / 10) t -
          (phiSinSqDeriv (κ / 10) t) ^ 2) / (phiSinSq (κ / 10) t) ^ 2)) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (((continuousOn_const.mul hv_cont).mul hv'_cont).mul
        (hφ'_cont.div hφ_cont hφ_ne)).add ((hv_cont.pow 2).mul
        (((hφ''_cont.mul hφ_cont).sub (hφ'_cont.pow 2)).div (hφ_cont.pow 2)
          (fun t ht => pow_ne_zero 2 (hφ_ne t ht))))
    exact sturm_liouville_lower_bound hab hv_a hv_b hv
      (fun t _ => hasDerivAt_phiSinSq _ t)
      (fun t _ => hasDerivAt_phiSinSqDeriv _ t)
      (fun t ht => phiSinSq_pos (hsub ht))
      (fun t ht => lyapunov_zonal_const κ t (hsub ht))
      hInt_lhs (hInt_v2.const_mul 3) hInt_flux
  have hlin : (7 / 4 + 3 * κ / 4) * ∫ t in a..b, (v t) ^ 2 ≤
      ∫ t in a..b, ((v' t) ^ 2 + VZonal κ t * (v t) ^ 2) := by
    have hφ_cont : ContinuousOn (phiHalf (κ / 4)) (Set.uIcc a b) := by unfold phiHalf; fun_prop
    have hφ'_cont : ContinuousOn (phiHalfDeriv (κ / 4)) (Set.uIcc a b) := by
      unfold phiHalfDeriv; fun_prop
    have hφ''_cont : ContinuousOn (phiHalfDeriv2 (κ / 4)) (Set.uIcc a b) := by
      unfold phiHalfDeriv2; fun_prop
    have hφ_ne : ∀ t ∈ Set.uIcc a b, phiHalf (κ / 4) t ≠ 0 :=
      fun t ht => (phiHalf_pos (hsub ht)).ne'
    have hInt_flux : IntervalIntegrable (fun t =>
        2 * v t * v' t * (phiHalfDeriv (κ / 4) t / phiHalf (κ / 4) t) +
        (v t) ^ 2 * ((phiHalfDeriv2 (κ / 4) t * phiHalf (κ / 4) t -
          (phiHalfDeriv (κ / 4) t) ^ 2) / (phiHalf (κ / 4) t) ^ 2)) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (((continuousOn_const.mul hv_cont).mul hv'_cont).mul
        (hφ'_cont.div hφ_cont hφ_ne)).add ((hv_cont.pow 2).mul
        (((hφ''_cont.mul hφ_cont).sub (hφ'_cont.pow 2)).div (hφ_cont.pow 2)
          (fun t ht => pow_ne_zero 2 (hφ_ne t ht))))
    exact sturm_liouville_lower_bound hab hv_a hv_b hv
      (fun t _ => hasDerivAt_phiHalf _ t)
      (fun t _ => hasDerivAt_phiHalfDeriv _ t)
      (fun t ht => phiHalf_pos (hsub ht))
      (fun t ht => lyapunov_zonal_linear (hsub ht))
      hInt_lhs (hInt_v2.const_mul _) hInt_flux
  unfold su2GapLower
  rcases le_total (3 : ℝ) (7 / 4 + 3 * κ / 4) with h | h
  · rw [max_eq_right h]; exact hlin
  · rw [max_eq_left h]; exact h3

def sqrtWeight (κ θ : ℝ) : ℝ :=
  Real.sin θ * Real.exp ((κ / 2) * Real.cos θ)

lemma sqrtWeight_sq (κ θ : ℝ) : (sqrtWeight κ θ) ^ 2 = radialWeight κ θ := by
  unfold sqrtWeight radialWeight
  rw [mul_pow, ← Real.exp_natCast_mul]
  congr 1
  congr 1
  ring

lemma sqrtWeight_pos {κ θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    0 < sqrtWeight κ θ := by
  unfold sqrtWeight
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  positivity

def halfLogWeightDeriv (κ θ : ℝ) : ℝ :=
  Real.cos θ / Real.sin θ - κ / 2 * Real.sin θ

lemma hasDerivAt_sqrtWeight (κ θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    HasDerivAt (sqrtWeight κ) (halfLogWeightDeriv κ θ * sqrtWeight κ θ) θ := by
  unfold sqrtWeight halfLogWeightDeriv
  have hs := Real.hasDerivAt_sin θ
  have hexp : HasDerivAt (fun t => Real.exp ((κ / 2) * Real.cos t))
      (Real.exp ((κ / 2) * Real.cos θ) * ((κ / 2) * (-Real.sin θ))) θ :=
    ((Real.hasDerivAt_cos θ).const_mul (κ / 2)).exp
  convert hs.mul hexp using 1
  field_simp [hsin]
  ring

lemma darboux_adjoint_sq_pointwise {κ θ v v' : ℝ} (hsin : Real.sin θ ≠ 0) :
    (v' + halfLogWeightDeriv κ θ * v) ^ 2 =
      v' ^ 2 + VZonal κ θ * v ^ 2 +
        (2 * v * v' * halfLogWeightDeriv κ θ +
          v ^ 2 * (-1 / (Real.sin θ) ^ 2 - κ / 2 * Real.cos θ)) := by
  unfold halfLogWeightDeriv VZonal VTrans
  have hsc : (Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hs2 : (Real.sin θ) ^ 2 ≠ 0 := pow_ne_zero 2 hsin
  field_simp [hs2]
  linear_combination (16 * v ^ 2) * hsc

lemma hasDerivAt_halfLogWeightDeriv (κ θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    HasDerivAt (halfLogWeightDeriv κ) (-1 / (Real.sin θ) ^ 2 - κ / 2 * Real.cos θ) θ := by
  unfold halfLogWeightDeriv
  have h1 : HasDerivAt (fun t => Real.cos t / Real.sin t)
      (((-Real.sin θ) * Real.sin θ - Real.cos θ * Real.cos θ) / (Real.sin θ) ^ 2) θ :=
    (Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hsin
  have h2 : HasDerivAt (fun t => κ / 2 * Real.sin t) (κ / 2 * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul (κ / 2)
  convert h1.sub h2 using 1
  have hsc : (Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  field_simp [pow_ne_zero 2 hsin]
  linarith

theorem zonal_poincare_Icc {κ a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi)
    {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.uIcc a b, HasDerivAt f (f' t) t)
    (hf_cont : ContinuousOn f (Set.uIcc a b))
    (hf'_cont : ContinuousOn f' (Set.uIcc a b))
    (hmean : ∫ t in a..b, f t * radialWeight κ t = 0) :
    su2GapLower κ * ∫ t in a..b, (f t) ^ 2 * radialWeight κ t ≤
      ∫ t in a..b, (f' t) ^ 2 * radialWeight κ t := by
  have hsub : Set.uIcc a b ⊆ Set.Ioo (0 : ℝ) Real.pi := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
  have hw_cont : ContinuousOn (radialWeight κ) (Set.uIcc a b) := by
    unfold radialWeight; fun_prop
  have hs_cont : ContinuousOn (sqrtWeight κ) (Set.uIcc a b) := by
    unfold sqrtWeight; fun_prop
  have hs_ne : ∀ t ∈ Set.uIcc a b, sqrtWeight κ t ≠ 0 :=
    fun t ht => (sqrtWeight_pos (hsub ht)).ne'
  have hsin_ne : ∀ t ∈ Set.uIcc a b, Real.sin t ≠ 0 :=
    fun t ht => (Real.sin_pos_of_pos_of_lt_pi (hsub ht).1 (hsub ht).2).ne'

  let fw_ext : ℝ → ℝ := fun x =>
    f (Set.projIcc a b hab x) * radialWeight κ (Set.projIcc a b hab x)
  have hfw_ext_cont : Continuous fw_ext := by
    have hproj : Continuous (fun x : ℝ => (Set.projIcc a b hab x : ℝ)) :=
      continuous_subtypeVal.comp continuous_projIcc
    have hmem : ∀ x : ℝ, (Set.projIcc a b hab x : ℝ) ∈ Set.uIcc a b := fun x => by
      rw [Set.uIcc_of_le hab]; exact (Set.projIcc a b hab x).2
    exact (hf_cont.comp_continuous hproj hmem).mul (hw_cont.comp_continuous hproj hmem)
  have hfw_ext_eq : ∀ x ∈ Set.uIcc a b, fw_ext x = f x * radialWeight κ x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    simp only [fw_ext, Set.projIcc_of_mem hab hx]
  let F : ℝ → ℝ := fun t => ∫ x in a..t, fw_ext x
  have hF_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (f t * radialWeight κ t) t := by
    intro t ht
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hfw_ext_cont.intervalIntegrable a t)
      (hfw_ext_cont.stronglyMeasurableAtFilter volume (nhds t))
      hfw_ext_cont.continuousAt
    simpa [hfw_ext_eq t ht] using hd
  have hF_a : F a = 0 := intervalIntegral.integral_same
  have hF_b : F b = 0 := by
    change ∫ x in a..b, fw_ext x = 0
    rw [intervalIntegral.integral_congr hfw_ext_eq, hmean]

  let v : ℝ → ℝ := fun t => -F t / sqrtWeight κ t
  let v' : ℝ → ℝ := fun t => -(f t * sqrtWeight κ t) - halfLogWeightDeriv κ t * v t
  have hv_a : v a = 0 := by simp [v, hF_a]
  have hv_b : v b = 0 := by simp [v, hF_b]
  have hv_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt v (v' t) t := by
    intro t ht
    have hFt := hF_deriv t ht
    have hst := hasDerivAt_sqrtWeight κ t (hsin_ne t ht)
    have hdiv := hFt.neg.div hst (hs_ne t ht)
    convert hdiv using 1
    have hs0 : sqrtWeight κ t ≠ 0 := hs_ne t ht
    have hsq : radialWeight κ t = (sqrtWeight κ t) ^ 2 := (sqrtWeight_sq κ t).symm
    simp only [v, v', Pi.neg_apply]
    rw [hsq]
    field_simp [hs0]
  have hF_cont : ContinuousOn F (Set.uIcc a b) :=
    fun t ht => (hF_deriv t ht).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v (Set.uIcc a b) := hF_cont.neg.div hs_cont hs_ne
  have hhld_cont : ContinuousOn (halfLogWeightDeriv κ) (Set.uIcc a b) := by
    unfold halfLogWeightDeriv
    exact (Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn hsin_ne).sub
      (continuousOn_const.mul Real.continuous_sin.continuousOn)
  have hv'_cont : ContinuousOn v' (Set.uIcc a b) :=
    (hf_cont.mul hs_cont).neg.sub (hhld_cont.mul hv_cont)

  have hdarboux_eq :
      ∫ t in a..b, (f t) ^ 2 * radialWeight κ t =
      ∫ t in a..b, ((v' t) ^ 2 + VZonal κ t * (v t) ^ 2) := by
    have hpt : ∀ t ∈ Set.uIcc a b,
        (f t) ^ 2 * radialWeight κ t =
          ((v' t) ^ 2 + VZonal κ t * (v t) ^ 2) +
            (2 * v t * v' t * halfLogWeightDeriv κ t +
              (v t) ^ 2 * (-1 / (Real.sin t) ^ 2 - κ / 2 * Real.cos t)) := by
      intro t ht
      have hsq : (f t) ^ 2 * radialWeight κ t = (v' t + halfLogWeightDeriv κ t * v t) ^ 2 := by
        have hv'sum : v' t + halfLogWeightDeriv κ t * v t = -(f t * sqrtWeight κ t) := by
          simp only [v']; ring
        rw [hv'sum, neg_sq, mul_pow, sqrtWeight_sq]
      rw [hsq, darboux_adjoint_sq_pointwise (hsin_ne t ht)]
    have hflux_deriv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun s => (v s) ^ 2 * halfLogWeightDeriv κ s)
          (2 * v t * v' t * halfLogWeightDeriv κ t +
            (v t) ^ 2 * (-1 / (Real.sin t) ^ 2 - κ / 2 * Real.cos t)) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => (v s) ^ 2) (2 * v t * v' t) t :=
        hasDerivAt_sq (hv_deriv t ht)
      have h2 := hasDerivAt_halfLogWeightDeriv κ t (hsin_ne t ht)
      convert h1.mul h2 using 1
    have hV_cont : ContinuousOn (VZonal κ) (Set.uIcc a b) := by
      unfold VZonal VTrans
      refine ((((continuousOn_const.div
        ((Real.continuous_sin.continuousOn).pow 2)
        (fun t ht => pow_ne_zero 2 (hsin_ne t ht))).add
        (continuousOn_const.mul ((Real.continuous_sin.continuousOn).pow 2))).sub
        (continuousOn_const.mul Real.continuous_cos.continuousOn)).sub continuousOn_const).add
        (continuousOn_const.mul Real.continuous_cos.continuousOn)
    have hInt1 : IntervalIntegrable (fun t => (v' t) ^ 2 + VZonal κ t * (v t) ^ 2) volume a b :=
      ((hv'_cont.pow 2).add (hV_cont.mul (hv_cont.pow 2))).intervalIntegrable
    have hInt2 : IntervalIntegrable (fun t =>
        2 * v t * v' t * halfLogWeightDeriv κ t +
          (v t) ^ 2 * (-1 / (Real.sin t) ^ 2 - κ / 2 * Real.cos t)) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (((continuousOn_const.mul hv_cont).mul hv'_cont).mul hhld_cont).add
        ((hv_cont.pow 2).mul ((continuousOn_const.div ((Real.continuous_sin.continuousOn).pow 2)
          (fun t ht => pow_ne_zero 2 (hsin_ne t ht))).sub
          (continuousOn_const.mul Real.continuous_cos.continuousOn)))
    have hflux_zero :
        ∫ t in a..b, (2 * v t * v' t * halfLogWeightDeriv κ t +
          (v t) ^ 2 * (-1 / (Real.sin t) ^ 2 - κ / 2 * Real.cos t)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hflux_deriv hInt2]
      simp [hv_a, hv_b]
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_add hInt1 hInt2,
      hflux_zero, add_zero]
  have hv_energy : su2GapLower κ * ∫ t in a..b, (v t) ^ 2 ≤
      ∫ t in a..b, (f t) ^ 2 * radialWeight κ t := by
    rw [hdarboux_eq]
    exact zonal_partner_energy_lower_bound ha hab hb hv_a hv_b hv_deriv hv_cont hv'_cont

  have hibp :
      ∫ t in a..b, (f t) ^ 2 * radialWeight κ t =
      ∫ t in a..b, v t * (f' t * sqrtWeight κ t) := by
    have hprod_deriv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun s => F s * f s) ((f t) ^ 2 * radialWeight κ t + F t * f' t) t := by
      intro t ht
      convert (hF_deriv t ht).mul (hf t ht) using 1
      ring
    have hInt_f2w : IntervalIntegrable (fun t => (f t) ^ 2 * radialWeight κ t) volume a b :=
      ((hf_cont.pow 2).mul hw_cont).intervalIntegrable
    have hInt_Ff' : IntervalIntegrable (fun t => F t * f' t) volume a b :=
      (hF_cont.mul hf'_cont).intervalIntegrable
    have hzero : ∫ t in a..b, ((f t) ^ 2 * radialWeight κ t + F t * f' t) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (hInt_f2w.add hInt_Ff')]
      simp [hF_a, hF_b]
    rw [intervalIntegral.integral_add hInt_f2w hInt_Ff'] at hzero
    have hneg : ∫ t in a..b, (f t) ^ 2 * radialWeight κ t = ∫ t in a..b, -(F t * f' t) := by
      rw [intervalIntegral.integral_neg]; linarith
    rw [hneg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have hs0 : sqrtWeight κ t ≠ 0 := hs_ne t ht
    simp only [v]
    field_simp [hs0]

  have hcs :
      (∫ t in a..b, v t * (f' t * sqrtWeight κ t)) ^ 2 ≤
      (∫ t in a..b, (v t) ^ 2) * (∫ t in a..b, (f' t) ^ 2 * radialWeight κ t) := by
    set A := ∫ t in a..b, (v t) ^ 2
    set B := ∫ t in a..b, v t * (f' t * sqrtWeight κ t)
    set C := ∫ t in a..b, (f' t) ^ 2 * radialWeight κ t
    have hIntA : IntervalIntegrable (fun t => (v t) ^ 2) volume a b := (hv_cont.pow 2).intervalIntegrable
    have hIntB : IntervalIntegrable (fun t => v t * (f' t * sqrtWeight κ t)) volume a b :=
      (hv_cont.mul (hf'_cont.mul hs_cont)).intervalIntegrable
    have hIntC : IntervalIntegrable (fun t => (f' t) ^ 2 * radialWeight κ t) volume a b :=
      ((hf'_cont.pow 2).mul hw_cont).intervalIntegrable
    have hquad : ∀ c : ℝ, 0 ≤ c ^ 2 * A - 2 * c * B + C := by
      intro c
      have hpt : ∀ t ∈ Set.Icc a b,
          0 ≤ c ^ 2 * (v t) ^ 2 - 2 * c * (v t * (f' t * sqrtWeight κ t)) +
            (f' t) ^ 2 * radialWeight κ t := by
        intro t _
        have hsq : c ^ 2 * (v t) ^ 2 - 2 * c * (v t * (f' t * sqrtWeight κ t)) +
            (f' t) ^ 2 * radialWeight κ t = (c * v t - f' t * sqrtWeight κ t) ^ 2 := by
          rw [← sqrtWeight_sq]; ring
        rw [hsq]; exact sq_nonneg _
      have hint : 0 ≤ ∫ t in a..b, (c ^ 2 * (v t) ^ 2 - 2 * c * (v t * (f' t * sqrtWeight κ t)) +
            (f' t) ^ 2 * radialWeight κ t) := intervalIntegral.integral_nonneg hab hpt
      have hsplit :
          ∫ t in a..b, (c ^ 2 * (v t) ^ 2 - 2 * c * (v t * (f' t * sqrtWeight κ t)) +
            (f' t) ^ 2 * radialWeight κ t) = c ^ 2 * A - 2 * c * B + C := by
        rw [intervalIntegral.integral_add ((hIntA.const_mul _).sub (hIntB.const_mul _)) hIntC,
          intervalIntegral.integral_sub (hIntA.const_mul _) (hIntB.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      linarith
    have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
    have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg hab fun t ht =>
      mul_nonneg (sq_nonneg _) (radialWeight_pos (hsub (Set.Icc_subset_uIcc ht))).le
    by_cases hA0 : A = 0
    · by_contra hlt
      push Not at hlt
      have hB_ne : B ≠ 0 := by intro hB0; rw [hA0, hB0] at hlt; linarith
      have hq := hquad ((C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_sub] at hq
      have hsimp : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hB_ne]
      linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hq := hquad (B / A)
      have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
        field_simp [hA_pos.ne']; ring
      rw [hsimp, le_div_iff₀ hA_pos] at hq
      linarith

  set I := ∫ t in a..b, (f t) ^ 2 * radialWeight κ t
  set D := ∫ t in a..b, (f' t) ^ 2 * radialWeight κ t
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hab fun t ht =>
    mul_nonneg (sq_nonneg _) (radialWeight_pos (hsub (Set.Icc_subset_uIcc ht))).le
  have hD_nn : 0 ≤ D := intervalIntegral.integral_nonneg hab fun t ht =>
    mul_nonneg (sq_nonneg _) (radialWeight_pos (hsub (Set.Icc_subset_uIcc ht))).le
  have hlam_pos : 0 < su2GapLower κ := su2GapLower_pos κ
  by_cases hI0 : I = 0
  · rw [hI0, mul_zero]; exact hD_nn
  · have hI_pos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hI0)
    rw [← hibp] at hcs
    have hmul : su2GapLower κ * I ^ 2 ≤ I * D := by
      have h1 := mul_le_mul_of_nonneg_left hcs hlam_pos.le
      have h2 := mul_le_mul_of_nonneg_right hv_energy hD_nn
      linarith
    have hcancel : su2GapLower κ * I * I ≤ D * I := by linarith
    exact le_of_mul_le_mul_right hcancel hI_pos

theorem transverse_weighted_poincare_Icc {κ a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi)
    {g g' : ℝ → ℝ} (hg_a : g a = 0) (hg_b : g b = 0)
    (hg : ∀ t ∈ Set.uIcc a b, HasDerivAt g (g' t) t)
    (hg_cont : ContinuousOn g (Set.uIcc a b))
    (hg'_cont : ContinuousOn g' (Set.uIcc a b)) :
    su2GapLower κ * ∫ t in a..b, (g t) ^ 2 * radialWeight κ t ≤
      ∫ t in a..b, ((g' t) ^ 2 + 2 / (Real.sin t) ^ 2 * (g t) ^ 2) * radialWeight κ t := by
  have hsub : Set.uIcc a b ⊆ Set.Ioo (0 : ℝ) Real.pi := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
  have hsin_ne : ∀ t ∈ Set.uIcc a b, Real.sin t ≠ 0 :=
    fun t ht => (Real.sin_pos_of_pos_of_lt_pi (hsub ht).1 (hsub ht).2).ne'
  have hs_cont : ContinuousOn (sqrtWeight κ) (Set.uIcc a b) := by unfold sqrtWeight; fun_prop
  have hhld_cont : ContinuousOn (halfLogWeightDeriv κ) (Set.uIcc a b) := by
    unfold halfLogWeightDeriv
    exact (Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn hsin_ne).sub
      (continuousOn_const.mul Real.continuous_sin.continuousOn)
  let u : ℝ → ℝ := fun t => g t * sqrtWeight κ t
  let u' : ℝ → ℝ := fun t => g' t * sqrtWeight κ t + halfLogWeightDeriv κ t * u t
  have hu_a : u a = 0 := by simp [u, hg_a]
  have hu_b : u b = 0 := by simp [u, hg_b]
  have hu_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt u (u' t) t := by
    intro t ht
    convert (hg t ht).mul (hasDerivAt_sqrtWeight κ t (hsin_ne t ht)) using 1
    simp only [u, u']; ring
  have hu_cont : ContinuousOn u (Set.uIcc a b) := hg_cont.mul hs_cont
  have hu'_cont : ContinuousOn u' (Set.uIcc a b) :=
    (hg'_cont.mul hs_cont).add (hhld_cont.mul hu_cont)
  have hpt : ∀ t ∈ Set.uIcc a b,
      ((g' t) ^ 2 + 2 / (Real.sin t) ^ 2 * (g t) ^ 2) * radialWeight κ t =
      ((u' t) ^ 2 + VTrans κ t * (u t) ^ 2) -
        (2 * u t * u' t * halfLogWeightDeriv κ t +
          (u t) ^ 2 * (-1 / (Real.sin t) ^ 2 - κ / 2 * Real.cos t)) := by
    intro t ht
    have hs2 : (Real.sin t) ^ 2 ≠ 0 := pow_ne_zero 2 (hsin_ne t ht)
    have hsc : (Real.sin t) ^ 2 + (Real.cos t) ^ 2 = 1 := Real.sin_sq_add_cos_sq t
    have hgp : g' t * sqrtWeight κ t = u' t - halfLogWeightDeriv κ t * u t := by
      simp only [u']; ring
    have hlhs : ((g' t) ^ 2 + 2 / (Real.sin t) ^ 2 * (g t) ^ 2) * radialWeight κ t =
        (u' t - halfLogWeightDeriv κ t * u t) ^ 2 + 2 / (Real.sin t) ^ 2 * (u t) ^ 2 := by
      rw [← sqrtWeight_sq]
      calc ((g' t) ^ 2 + 2 / (Real.sin t) ^ 2 * (g t) ^ 2) * (sqrtWeight κ t) ^ 2
          = (g' t * sqrtWeight κ t) ^ 2 + 2 / (Real.sin t) ^ 2 * (g t * sqrtWeight κ t) ^ 2 := by
            ring
        _ = (u' t - halfLogWeightDeriv κ t * u t) ^ 2 + 2 / (Real.sin t) ^ 2 * (u t) ^ 2 := by
            rw [hgp]
    rw [hlhs]
    unfold halfLogWeightDeriv VTrans
    field_simp [hsin_ne t ht]
    linear_combination (16 * (u t) ^ 2) * hsc
  have hV_cont : ContinuousOn (VTrans κ) (Set.uIcc a b) := by
    unfold VTrans
    refine (((continuousOn_const.div
      ((Real.continuous_sin.continuousOn).pow 2)
      (fun t ht => pow_ne_zero 2 (hsin_ne t ht))).add
      (continuousOn_const.mul ((Real.continuous_sin.continuousOn).pow 2))).sub
      (continuousOn_const.mul Real.continuous_cos.continuousOn)).sub continuousOn_const
  have hInt1 : IntervalIntegrable (fun t => (u' t) ^ 2 + VTrans κ t * (u t) ^ 2) volume a b :=
    ((hu'_cont.pow 2).add (hV_cont.mul (hu_cont.pow 2))).intervalIntegrable
  have hInt2 : IntervalIntegrable (fun t =>
      2 * u t * u' t * halfLogWeightDeriv κ t +
        (u t) ^ 2 * (-1 / (Real.sin t) ^ 2 - κ / 2 * Real.cos t)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (((continuousOn_const.mul hu_cont).mul hu'_cont).mul hhld_cont).add
      ((hu_cont.pow 2).mul ((continuousOn_const.div ((Real.continuous_sin.continuousOn).pow 2)
        (fun t ht => pow_ne_zero 2 (hsin_ne t ht))).sub
        (continuousOn_const.mul Real.continuous_cos.continuousOn)))
  have hflux_deriv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s => (u s) ^ 2 * halfLogWeightDeriv κ s)
        (2 * u t * u' t * halfLogWeightDeriv κ t +
          (u t) ^ 2 * (-1 / (Real.sin t) ^ 2 - κ / 2 * Real.cos t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => (u s) ^ 2) (2 * u t * u' t) t :=
      hasDerivAt_sq (hu_deriv t ht)
    exact h1.mul (hasDerivAt_halfLogWeightDeriv κ t (hsin_ne t ht))
  have hflux_zero :
      ∫ t in a..b, (2 * u t * u' t * halfLogWeightDeriv κ t +
        (u t) ^ 2 * (-1 / (Real.sin t) ^ 2 - κ / 2 * Real.cos t)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hflux_deriv hInt2]
    simp [hu_a, hu_b]
  have hnorm_eq : ∫ t in a..b, (g t) ^ 2 * radialWeight κ t = ∫ t in a..b, (u t) ^ 2 := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [u, ← sqrtWeight_sq]; ring
  rw [hnorm_eq, intervalIntegral.integral_congr hpt, intervalIntegral.integral_sub hInt1 hInt2,
    hflux_zero, sub_zero]
  exact transverse_energy_lower_bound ha hab hb hu_a hu_b hu_deriv hu_cont hu'_cont

theorem su2_orthogonal_poincare {κ varF varBar varG dirF dirBar dirG : ℝ}
    (hvar : varF = varBar + varG)
    (hdir : dirBar + dirG ≤ dirF)
    (hzonal : su2GapLower κ * varBar ≤ dirBar)
    (htrans : su2GapLower κ * varG ≤ dirG) :
    su2GapLower κ * varF ≤ dirF := by
  rw [hvar]
  linarith

theorem su2_coord_var_le {κ varH meanH : ℝ} (hκ : 0 ≤ κ)
    (hpoin : su2GapLower κ * varH ≤ 1 - varH - meanH ^ 2) :
    varH ≤ 1 / (su2GapLower κ + 1) ∧
    varH ≤ 1 / 4 ∧
    varH ≤ 4 / (11 + 3 * κ) := by
  have hlam : 3 ≤ su2GapLower κ := su2GapLower_ge_three κ
  have hlin : 7 / 4 + 3 * κ / 4 ≤ su2GapLower κ := su2GapLower_ge_linear κ
  have hden_pos : 0 < su2GapLower κ + 1 := by linarith
  have h1 : varH ≤ 1 / (su2GapLower κ + 1) := by
    rw [le_div_iff₀ hden_pos]
    nlinarith [sq_nonneg meanH]
  have h2 : 1 / (su2GapLower κ + 1) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have h3 : 1 / (su2GapLower κ + 1) ≤ 4 / (11 + 3 * κ) := by
    rw [div_le_div_iff₀ hden_pos (by linarith : (0 : ℝ) < 11 + 3 * κ)]
    linarith
  exact ⟨h1, h1.trans h2, h1.trans h3⟩

theorem su2_interaction_ratio_le {κ varH meanH : ℝ} (hκ : 0 ≤ κ)
    (hpoin : su2GapLower κ * varH ≤ 1 - varH - meanH ^ 2) :
    Real.sqrt (varH / su2GapLower κ) ≤ 1 / (2 * Real.sqrt 3) ∧
    Real.sqrt (varH / su2GapLower κ) ≤ 4 / Real.sqrt ((7 + 3 * κ) * (11 + 3 * κ)) := by
  obtain ⟨_, hv4, hvlin⟩ := su2_coord_var_le hκ hpoin
  have hlam3 : 3 ≤ su2GapLower κ := su2GapLower_ge_three κ
  have hlam_lin : 7 / 4 + 3 * κ / 4 ≤ su2GapLower κ := su2GapLower_ge_linear κ
  have hlam_pos : 0 < su2GapLower κ := su2GapLower_pos κ
  constructor
  · have hsq : varH / su2GapLower κ ≤ (1 / (2 * Real.sqrt 3)) ^ 2 := by
      have h12 : (1 / (2 * Real.sqrt 3)) ^ 2 = 1 / 12 := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      rw [h12, div_le_div_iff₀ hlam_pos (by norm_num : (0 : ℝ) < 12)]
      nlinarith
    calc Real.sqrt (varH / su2GapLower κ)
        ≤ Real.sqrt ((1 / (2 * Real.sqrt 3)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 1 / (2 * Real.sqrt 3) := Real.sqrt_sq (by positivity)
  · have hprod_pos : 0 < (7 + 3 * κ) * (11 + 3 * κ) := by positivity
    have hsq : varH / su2GapLower κ ≤ (4 / Real.sqrt ((7 + 3 * κ) * (11 + 3 * κ))) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hprod_pos.le, div_le_div_iff₀ hlam_pos hprod_pos]
      have h1 : varH * (11 + 3 * κ) ≤ 4 :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 11 + 3 * κ)).1 hvlin
      have h2 : (7 + 3 * κ) ≤ 4 * su2GapLower κ := by linarith
      nlinarith
    calc Real.sqrt (varH / su2GapLower κ)
        ≤ Real.sqrt ((4 / Real.sqrt ((7 + 3 * κ) * (11 + 3 * κ))) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 4 / Real.sqrt ((7 + 3 * κ) * (11 + 3 * κ)) := Real.sqrt_sq (by positivity)

theorem su2_beats_bakry_emery {κ : ℝ} (hκ : 0 ≤ κ) :
    2 - κ < su2GapLower κ ∧ (2 ≤ κ → 2 - κ ≤ 0 ∧ 3 < su2GapLower κ) := by
  have h3 := su2GapLower_ge_three κ
  have hl := su2GapLower_ge_linear κ
  exact ⟨by linarith, fun h2 => ⟨by linarith, by linarith⟩⟩

theorem su2_beats_holley_stroock {κ : ℝ} (hκ : 0 < κ) :
    3 * Real.exp (-2 * κ) < su2GapLower κ := by
  have hexp : Real.exp (-2 * κ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith [su2GapLower_ge_three κ]

theorem su2_nonabelian_advantage_over_u1 :
    (1 / Real.sqrt 2) / (1 / (2 * Real.sqrt 3)) = Real.sqrt 6 := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [h6]
  field_simp [h2.ne', h3.ne']
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end YMMassGap.NonabelianRigidity.SU2SpectralGap
