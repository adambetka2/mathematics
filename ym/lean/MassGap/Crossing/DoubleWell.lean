module

public import MassGap.Crossing.Rotor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Real Filter Topology MeasureTheory
open YMMassGap.Crossing

namespace YMMassGap.Crossing.DoubleWell

private lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have hmono : MonotoneOn (fun t : ℝ => t - Real.sin t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ => ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t)).differentiableAt.differentiableWithinAt)
      fun t _ => ?_
    have hd : HasDerivAt (fun s : ℝ => s - Real.sin s) (1 - Real.cos t) t :=
      (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
    rw [hd.deriv]; linarith [Real.cos_le_one t]
  have h0 := hmono (le_refl 0) hx hx
  simp only [Real.sin_zero, sub_zero] at h0
  linarith

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hmono : MonotoneOn (fun t : ℝ => Real.cos t - 1 + t ^ 2 / 2) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ => (((Real.hasDerivAt_cos t).sub_const 1).add ((hasDerivAt_pow 2 t).div_const 2)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt (fun s : ℝ => Real.cos s - 1 + s ^ 2 / 2) (t - Real.sin t) t := by
      convert ((Real.hasDerivAt_cos t).sub_const 1).add ((hasDerivAt_pow 2 t).div_const 2) using 1
      ring
    rw [hd.deriv]; linarith [sin_le_self_of_nonneg ht.le]
  have h0 := hmono (le_refl 0) hx hx
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_self, add_zero] at h0
  linarith

private lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have hmono : MonotoneOn (fun t : ℝ => Real.sin t - t + t ^ 3 / 6) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ => (((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 3 t).div_const 6)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt (fun s : ℝ => Real.sin s - s + s ^ 3 / 6) (Real.cos t - 1 + t ^ 2 / 2) t := by
      convert ((Real.hasDerivAt_sin t).fun_sub (hasDerivAt_id' t)).fun_add
        ((hasDerivAt_pow 3 t).div_const 6) using 1
      ring
    rw [hd.deriv]; linarith [one_sub_sq_div_two_le_cos ht.le]
  have h0 := hmono (le_refl 0) hx hx
  simp only [Real.sin_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero] at h0
  linarith

private lemma cos_le_one_sub_sq_add_pow4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hmono : MonotoneOn (fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ => ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s)
        (Real.sin t - t + t ^ 3 / 6) t := by
      convert (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t) using 1
      ring
    rw [hd.deriv]; linarith [sub_cube_div_six_le_sin ht.le]
  have h0 := hmono (le_refl 0) hx hx
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero, add_zero,
    Real.cos_zero, sub_self] at h0
  linarith

def wDens (θ : ℝ) : ℝ := (1 - Real.cos θ) / Real.pi

def rhoDens (b θ : ℝ) : ℝ := Real.exp (2 * b * (Real.cos θ) ^ 4) * wDens θ

lemma wDens_nonneg (θ : ℝ) : 0 ≤ wDens θ :=
  div_nonneg (by linarith [Real.cos_le_one θ]) Real.pi_pos.le

lemma wDens_pos {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) : 0 < wDens θ := by
  unfold wDens
  refine div_pos ?_ Real.pi_pos
  have hlt : Real.cos θ < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
  rw [Real.cos_zero] at hlt
  linarith

lemma wDens_le (θ : ℝ) : wDens θ ≤ 2 / Real.pi := by
  unfold wDens
  exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos θ]) Real.pi_pos.le

lemma wDens_continuous : Continuous wDens := by unfold wDens; fun_prop

lemma rhoDens_nonneg (b θ : ℝ) : 0 ≤ rhoDens b θ :=
  mul_nonneg (Real.exp_pos _).le (wDens_nonneg θ)

lemma rhoDens_pos (b : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) : 0 < rhoDens b θ :=
  mul_pos (Real.exp_pos _) (wDens_pos hθ)

lemma rhoDens_continuous (b : ℝ) : Continuous (rhoDens b) := by
  unfold rhoDens wDens; fun_prop

theorem wDens_integral_eq_one : ∫ θ in Icc (0 : ℝ) Real.pi, wDens θ = 1 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hd : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ => (t - Real.sin t) / Real.pi) (wDens θ) θ := fun θ _ => by
    unfold wDens
    exact ((hasDerivAt_id θ).sub (Real.hasDerivAt_sin θ)).div_const Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (wDens_continuous.intervalIntegrable 0 Real.pi)]
  simp only [Real.sin_pi, sub_zero, Real.sin_zero, zero_div]
  exact div_self Real.pi_pos.ne'

private lemma setIntegral_Icc_pos_of_continuous {f : ℝ → ℝ}
    (hf : Continuous f) (hnn : ∀ θ ∈ Icc (0 : ℝ) Real.pi, 0 ≤ f θ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) Real.pi) (hpos : 0 < f θ₀) :
    0 < ∫ θ in Icc (0 : ℝ) Real.pi, f θ := by
  have hev := Metric.tendsto_nhds.mp (hf.continuousAt (x := θ₀)).tendsto (f θ₀ / 2) (by linarith)
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨r, hr, hball⟩
  let δ : ℝ := min (r / 2) (min (θ₀ / 2) ((Real.pi - θ₀) / 2))
  have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith [hθ₀.1]) (by linarith [hθ₀.2]))
  have hsub : Icc (θ₀ - δ) (θ₀ + δ) ⊆ Icc (0 : ℝ) Real.pi := fun θ hθ => by
    have h1 : δ ≤ θ₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : δ ≤ (Real.pi - θ₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    exact ⟨by linarith [hθ.1, hθ₀.1], by linarith [hθ.2, hθ₀.2]⟩
  have hlo : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), f θ₀ / 2 ≤ f θ := fun θ hθ => by
    have hdist : dist θ θ₀ < r := by
      rw [Real.dist_eq, abs_lt]
      have hr2 : δ ≤ r / 2 := min_le_left _ _
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hlt := hball hdist
    rw [Real.dist_eq, abs_lt] at hlt
    linarith [hlt.1]
  have h1 : ∫ θ in Icc (θ₀ - δ) (θ₀ + δ), (f θ₀ / 2) ≤ ∫ θ in Icc (θ₀ - δ) (θ₀ + δ), f θ :=
    setIntegral_mono_on (continuous_const (y := f θ₀ / 2)).integrableOn_Icc hf.integrableOn_Icc measurableSet_Icc hlo
  have h2 : ∫ θ in Icc (θ₀ - δ) (θ₀ + δ), f θ ≤ ∫ θ in Icc (0 : ℝ) Real.pi, f θ :=
    setIntegral_mono_set hf.integrableOn_Icc (ae_restrict_of_forall_mem measurableSet_Icc hnn)
      (Eventually.of_forall hsub)
  have hconst : ∫ θ in Icc (θ₀ - δ) (θ₀ + δ), (f θ₀ / 2) = δ * f θ₀ := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    simp only [smul_eq_mul]; ring
  linarith [mul_pos hδ hpos]

def ZVal (b : ℝ) : ℝ := ∫ θ in Icc (0 : ℝ) Real.pi, rhoDens b θ

lemma ZVal_pos (b : ℝ) : 0 < ZVal b := by
  refine setIntegral_Icc_pos_of_continuous (rhoDens_continuous b)
    (fun θ _ => rhoDens_nonneg b θ) (θ₀ := Real.pi / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ?_
  exact rhoDens_pos b ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

def JForm (b : ℝ) (f' : ℝ → ℝ) : ℝ :=
  ∫ θ in Icc (0 : ℝ) Real.pi, (f' θ) ^ 2 * rhoDens b θ

def BForm (b : ℝ) (f' : ℝ → ℝ) : ℝ :=
  ∫ θ in Icc (0 : ℝ) Real.pi, radial b (Real.cos θ) * ((f' θ) ^ 2 * rhoDens b θ)

def ResSqForm (b : ℝ) (f' : ℝ → ℝ) : ℝ :=
  ∫ θ in Icc (0 : ℝ) Real.pi, (radial b (Real.cos θ)) ^ 2 * ((f' θ) ^ 2 * rhoDens b θ)

def L2Form (b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ θ in Icc (0 : ℝ) Real.pi, (f θ) ^ 2 * rhoDens b θ

theorem radial_zero_forces_const {b : ℝ} (hb : 0 < b) {f' : ℝ → ℝ} (hf' : Continuous f')
    (hzero : ResSqForm b f' = 0) :
    ∀ θ ∈ Icc (0 : ℝ) Real.pi, f' θ = 0 := by
  have hcont : Continuous (fun θ : ℝ => (radial b (Real.cos θ)) ^ 2 * ((f' θ) ^ 2 * rhoDens b θ)) := by
    unfold radial rhoDens wDens; fun_prop
  have hnn : ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      0 ≤ (radial b (Real.cos θ)) ^ 2 * ((f' θ) ^ 2 * rhoDens b θ) := fun θ _ =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (rhoDens_nonneg b θ))
  have hpt : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, radial b (Real.cos θ) * f' θ = 0 := fun θ hθ => by
    by_contra hne
    have hpos : 0 < (radial b (Real.cos θ)) ^ 2 * ((f' θ) ^ 2 * rhoDens b θ) := by
      have hsq : 0 < (radial b (Real.cos θ) * f' θ) ^ 2 := sq_pos_of_ne_zero hne
      have hrho := rhoDens_pos b hθ
      have heq : (radial b (Real.cos θ)) ^ 2 * ((f' θ) ^ 2 * rhoDens b θ) =
          (radial b (Real.cos θ) * f' θ) ^ 2 * rhoDens b θ := by ring
      rw [heq]; exact mul_pos hsq hrho
    have := setIntegral_Icc_pos_of_continuous hcont hnn hθ hpos
    unfold ResSqForm at hzero
    linarith
  have hgood : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      Real.cos θ ≠ 0 → 4 * (Real.cos θ) ^ 2 - 3 ≠ 0 → f' θ = 0 := fun θ hθ hc0 hc3 => by
    have hrad_ne : radial b (Real.cos θ) ≠ 0 := by
      unfold radial
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb.ne') (pow_ne_zero 2 hc0)) hc3
    exact (mul_eq_zero.mp (hpt θ hθ)).resolve_left hrad_ne
  intro θ₀ hθ₀
  by_contra hne
  have hev := Metric.tendsto_nhds.mp (hf'.continuousAt (x := θ₀)).tendsto (|f' θ₀| / 2)
    (div_pos (abs_pos.mpr hne) (by norm_num))
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨r, hr, hball⟩

  let a : ℝ := max 0 (θ₀ - r / 2)
  let c : ℝ := min Real.pi (θ₀ + r / 2)
  have hac : a < c := by
    simp only [a, c, lt_min_iff, max_lt_iff]
    exact ⟨⟨Real.pi_pos, by linarith [hθ₀.2]⟩, ⟨by linarith [hθ₀.1], by linarith⟩⟩

  let x : Fin 4 → ℝ := fun k => a + ((k.val + 1 : ℕ) : ℝ) / 5 * (c - a)
  have hx_mem : ∀ k : Fin 4, x k ∈ Ioo a c := fun k => by
    have hk1 : (1 : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k.val
    have hk4 : ((k.val + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show k.val + 1 ≤ 4 by omega)
    constructor
    · dsimp only [x]; nlinarith
    · dsimp only [x]; nlinarith
  have hx_Ioo : ∀ k : Fin 4, x k ∈ Ioo (0 : ℝ) Real.pi := fun k =>
    ⟨lt_of_le_of_lt (le_max_left _ _) (hx_mem k).1, lt_of_lt_of_le (hx_mem k).2 (min_le_left _ _)⟩
  have hx_inj : Function.Injective (fun k : Fin 4 => Real.cos (x k)) := fun i j hij => by
    by_contra hne_ij
    have hx_ne : x i ≠ x j := by
      intro hEq
      have : ((i.val + 1 : ℕ) : ℝ) = ((j.val + 1 : ℕ) : ℝ) := by
        dsimp only [x] at hEq
        have h1 : ((i.val + 1 : ℕ) : ℝ) / 5 * (c - a) = ((j.val + 1 : ℕ) : ℝ) / 5 * (c - a) := by linarith
        have h2 : ((i.val + 1 : ℕ) : ℝ) / 5 = ((j.val + 1 : ℕ) : ℝ) / 5 :=
          mul_right_cancel₀ (sub_pos.mpr hac).ne' h1
        linarith
      exact hne_ij (Fin.ext (by exact_mod_cast Nat.succ.inj (Nat.cast_injective this)))
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · have := Real.strictAntiOn_cos ⟨(hx_Ioo i).1.le, (hx_Ioo i).2.le⟩
        ⟨(hx_Ioo j).1.le, (hx_Ioo j).2.le⟩ hlt
      linarith
    · have := Real.strictAntiOn_cos ⟨(hx_Ioo j).1.le, (hx_Ioo j).2.le⟩
        ⟨(hx_Ioo i).1.le, (hx_Ioo i).2.le⟩ hgt
      linarith
  have hex_good : ∃ k : Fin 4, Real.cos (x k) ≠ 0 ∧ 4 * (Real.cos (x k)) ^ 2 - 3 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbad : ∀ k : Fin 4, Real.cos (x k) ∈ ({0, Real.sqrt 3 / 2, -(Real.sqrt 3 / 2)} : Finset ℝ) := fun k => by
      by_cases h0 : Real.cos (x k) = 0
      · simp [h0]
      · have hsq : (Real.cos (x k)) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
          have := hall k h0
          rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
        · simp [hpos]
        · simp [hneg]
    have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 4)))
      (t := ({0, Real.sqrt 3 / 2, -(Real.sqrt 3 / 2)} : Finset ℝ))
      (fun k : Fin 4 => Real.cos (x k))
      (fun k _ => hbad k) (fun i _ j _ hij => hx_inj hij)
    have h4 : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
    have h3 : ({0, Real.sqrt 3 / 2, -(Real.sqrt 3 / 2)} : Finset ℝ).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    omega
  rcases hex_good with ⟨k, hc0, hc3⟩
  have hf0 : f' (x k) = 0 := hgood (x k) (hx_Ioo k) hc0 hc3
  have hdist : dist (x k) θ₀ < r := by
    rw [Real.dist_eq, abs_lt]
    have h1 : θ₀ - r / 2 < x k := lt_of_le_of_lt (le_max_right _ _) (hx_mem k).1
    have h2 : x k < θ₀ + r / 2 := lt_of_lt_of_le (hx_mem k).2 (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  have hlt := hball hdist
  rw [hf0, Real.dist_eq, zero_sub, abs_neg] at hlt
  linarith [abs_pos.mpr hne]

def stepS (t : ℝ) : ℝ :=
  if t ≤ -1 then 0
  else if 1 ≤ t then 1
  else (t + 1) ^ 2 * (2 - t) / 4

def stepS' (t : ℝ) : ℝ :=
  if t ≤ -1 then 0
  else if 1 ≤ t then 0
  else (3 / 4 : ℝ) * (1 - t ^ 2)

lemma stepS_of_le_neg_one {t : ℝ} (ht : t ≤ -1) : stepS t = 0 := by simp [stepS, ht]

lemma stepS_of_one_le {t : ℝ} (ht : 1 ≤ t) : stepS t = 1 := by
  have h1 : ¬ t ≤ -1 := by linarith
  simp [stepS, h1, ht]

lemma stepS_nonneg (t : ℝ) : 0 ≤ stepS t := by
  unfold stepS
  split_ifs with h1 h2
  · exact le_refl 0
  · norm_num
  · push Not at h1 h2
    have : 0 ≤ 2 - t := by linarith
    positivity

lemma stepS'_of_le_neg_one {t : ℝ} (ht : t ≤ -1) : stepS' t = 0 := by simp [stepS', ht]

lemma stepS'_of_one_le {t : ℝ} (ht : 1 ≤ t) : stepS' t = 0 := by
  have h1 : ¬ t ≤ -1 := by linarith
  simp [stepS', h1, ht]

lemma stepS'_eq_of_mem_Ioo {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    stepS' t = (3 / 4 : ℝ) * (1 - t ^ 2) := by
  simp [stepS', not_le.mpr h1, not_le.mpr h2]

lemma stepS'_nonneg (t : ℝ) : 0 ≤ stepS' t := by
  unfold stepS'
  split_ifs with h1 h2
  · exact le_refl 0
  · exact le_refl 0
  · push Not at h1 h2
    nlinarith

lemma stepS'_le (t : ℝ) : stepS' t ≤ 3 / 4 := by
  unfold stepS'
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · nlinarith [sq_nonneg t]

lemma stepS'_ne_zero_iff (t : ℝ) : stepS' t ≠ 0 ↔ -1 < t ∧ t < 1 := by
  unfold stepS'
  split_ifs with h1 h2
  · constructor
    · intro h; exact (h rfl).elim
    · rintro ⟨hlt, _⟩; linarith
  · constructor
    · intro h; exact (h rfl).elim
    · rintro ⟨_, hlt⟩; linarith
  · push Not at h1 h2
    constructor
    · intro _; exact ⟨h1, h2⟩
    · intro _; nlinarith

lemma stepS_hasDerivAt (t : ℝ) : HasDerivAt stepS (stepS' t) t := by
  by_cases hlt1 : t < -1
  · have hev : stepS =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      (eventually_lt_nhds hlt1).mono fun s hs => stepS_of_le_neg_one hs.le
    rw [stepS'_of_le_neg_one hlt1.le]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hgt1 : 1 < t
    · have hev : stepS =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
        (eventually_gt_nhds hgt1).mono fun s hs => stepS_of_one_le hs.le
      rw [stepS'_of_one_le hgt1.le]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
    · by_cases heq1 : t = -1
      · subst heq1
        rw [stepS'_of_le_neg_one (le_refl (-1)), hasDerivAt_iff_tendsto_slope_zero]
        have hlim : Tendsto (fun s : ℝ => (3 / 4 : ℝ) * |s|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
          have hc : Continuous (fun s : ℝ => (3 / 4 : ℝ) * |s|) := by fun_prop
          simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        refine squeeze_zero_norm' ?_ hlim
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        refine ⟨1, by norm_num, fun s hs hne => ?_⟩
        rw [Real.dist_eq, sub_zero] at hs
        rw [Real.norm_eq_abs, smul_eq_mul, stepS_of_le_neg_one (le_refl (-1)), sub_zero]
        by_cases hsle : s ≤ 0
        · rw [stepS_of_le_neg_one (by linarith), mul_zero, abs_zero]
          positivity
        · push Not at hsle
          have hs1 : ¬ -1 + s ≤ -1 := by linarith
          have hs2 : ¬ 1 ≤ -1 + s := by linarith [(abs_lt.mp hs).2]
          simp only [stepS, hs1, ↓reduceIte, hs2]
          have hval : s⁻¹ * ((-1 + s + 1) ^ 2 * (2 - (-1 + s)) / 4) = s * (3 - s) / 4 := by
            field_simp; ring
          rw [hval, abs_of_nonneg (by nlinarith [(abs_lt.mp hs).2]), abs_of_pos hsle]
          nlinarith
      · by_cases heq2 : t = 1
        · subst heq2
          rw [stepS'_of_one_le (le_refl 1), hasDerivAt_iff_tendsto_slope_zero]
          have hlim : Tendsto (fun s : ℝ => (3 / 4 : ℝ) * |s|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
            have hc : Continuous (fun s : ℝ => (3 / 4 : ℝ) * |s|) := by fun_prop
            simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
          refine squeeze_zero_norm' ?_ hlim
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
          refine ⟨1, by norm_num, fun s hs hne => ?_⟩
          have hs_ne : s ≠ 0 := hne
          rw [Real.dist_eq, sub_zero] at hs
          rw [Real.norm_eq_abs, smul_eq_mul, stepS_of_one_le (le_refl 1)]
          by_cases hsge : 0 ≤ s
          · rw [stepS_of_one_le (by linarith), sub_self, mul_zero, abs_zero]
            positivity
          · push Not at hsge
            have hs1 : ¬ 1 + s ≤ -1 := by linarith [(abs_lt.mp hs).1]
            have hs2 : ¬ 1 ≤ 1 + s := by linarith
            simp only [stepS, hs1, ↓reduceIte, hs2]
            have hval : s⁻¹ * ((1 + s + 1) ^ 2 * (2 - (1 + s)) / 4 - 1) = -s * (3 + s) / 4 := by
              field_simp; ring
            rw [hval, abs_of_nonneg (by nlinarith [(abs_lt.mp hs).1]), abs_of_neg hsge]
            nlinarith
        · have hlo : -1 < t := lt_of_le_of_ne (not_lt.mp hlt1) (Ne.symm heq1)
          have hhi : t < 1 := lt_of_le_of_ne (not_lt.mp hgt1) heq2
          rw [stepS'_eq_of_mem_Ioo hlo hhi]
          have hev : stepS =ᶠ[𝓝 t] fun s => (s + 1) ^ 2 * (2 - s) / 4 := by
            refine ((eventually_gt_nhds hlo).and (eventually_lt_nhds hhi)).mono fun s ⟨h1, h2⟩ => ?_
            simp [stepS, not_le.mpr h1, not_le.mpr h2]
          have hd : HasDerivAt (fun s : ℝ => (s + 1) ^ 2 * (2 - s) / 4) ((3 / 4 : ℝ) * (1 - t ^ 2)) t := by
            have ha : HasDerivAt (fun s : ℝ => (s + 1) ^ 2) (2 * (t + 1)) t := by
              convert ((hasDerivAt_id' t).add_const 1).pow 2 using 1
              ring
            have hb : HasDerivAt (fun s : ℝ => 2 - s) (-1) t := by
              convert (hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id' t) using 1
              ring
            convert (ha.fun_mul hb).div_const 4 using 1; ring
          exact hd.congr_of_eventuallyEq hev

lemma stepS_continuous : Continuous stepS :=
  continuous_iff_continuousAt.mpr fun t => (stepS_hasDerivAt t).continuousAt

lemma stepS'_continuous : Continuous stepS' := by
  have heq : stepS' = fun t : ℝ => max 0 ((3 / 4 : ℝ) * (1 - t ^ 2)) := by
    funext t
    unfold stepS'
    split_ifs with h1 h2
    · symm; exact max_eq_left (by nlinarith)
    · symm; exact max_eq_left (by nlinarith)
    · push Not at h1 h2; symm; exact max_eq_right (by nlinarith)
  rw [heq]; fun_prop

def pFunc (b θ : ℝ) : ℝ := stepS (b ^ 2 * Real.cos θ)

def pDeriv (b θ : ℝ) : ℝ := -(b ^ 2) * Real.sin θ * stepS' (b ^ 2 * Real.cos θ)

def gFunc (θ : ℝ) : ℝ := stepS (32 * Real.cos θ - 30)

def gDeriv (θ : ℝ) : ℝ := -32 * Real.sin θ * stepS' (32 * Real.cos θ - 30)

lemma pFunc_hasDerivAt (b θ : ℝ) : HasDerivAt (pFunc b) (pDeriv b θ) θ := by
  have harg : HasDerivAt (fun t : ℝ => b ^ 2 * Real.cos t) (-(b ^ 2) * Real.sin θ) θ := by
    convert (Real.hasDerivAt_cos θ).const_mul (b ^ 2) using 1; ring
  have hcomp := (stepS_hasDerivAt (b ^ 2 * Real.cos θ)).comp θ harg
  convert hcomp using 1
  · rfl
  · unfold pDeriv; ring

lemma gFunc_hasDerivAt (θ : ℝ) : HasDerivAt gFunc (gDeriv θ) θ := by
  have harg : HasDerivAt (fun t : ℝ => 32 * Real.cos t - 30) (-32 * Real.sin θ) θ := by
    convert ((Real.hasDerivAt_cos θ).const_mul 32).sub_const 30 using 1; ring
  have hcomp := (stepS_hasDerivAt (32 * Real.cos θ - 30)).comp θ harg
  convert hcomp using 1
  · rfl
  · unfold gDeriv; ring

lemma pFunc_continuous (b : ℝ) : Continuous (pFunc b) :=
  stepS_continuous.comp (continuous_const.mul Real.continuous_cos)

lemma gFunc_continuous : Continuous gFunc :=
  stepS_continuous.comp ((continuous_const.mul Real.continuous_cos).sub continuous_const)

lemma pDeriv_continuous (b : ℝ) : Continuous (pDeriv b) := by
  unfold pDeriv
  exact (continuous_const.mul Real.continuous_sin).mul
    (stepS'_continuous.comp (continuous_const.mul Real.continuous_cos))

lemma gDeriv_continuous : Continuous gDeriv := by
  unfold gDeriv
  exact (continuous_const.mul Real.continuous_sin).mul
    (stepS'_continuous.comp ((continuous_const.mul Real.continuous_cos).sub continuous_const))

lemma pDeriv_support {b θ : ℝ} (hb : 2 ≤ b) (h : pDeriv b θ ≠ 0) :
    |Real.cos θ| ≤ 1 / b ^ 2 := by
  have hs : stepS' (b ^ 2 * Real.cos θ) ≠ 0 := fun hz => h (by simp [pDeriv, hz])
  obtain ⟨h1, h2⟩ := (stepS'_ne_zero_iff _).mp hs
  have hb2 : 0 < b ^ 2 := by nlinarith
  rw [abs_le]
  constructor
  · rw [show -(1 / b ^ 2) = (-1) / b ^ 2 by ring, div_le_iff₀ hb2]; nlinarith
  · rw [le_div_iff₀ hb2]; nlinarith

lemma gDeriv_support {θ : ℝ} (h : gDeriv θ ≠ 0) :
    29 / 32 ≤ Real.cos θ ∧ Real.cos θ ≤ 31 / 32 := by
  have hs : stepS' (32 * Real.cos θ - 30) ≠ 0 := fun hz => h (by simp [gDeriv, hz])
  obtain ⟨h1, h2⟩ := (stepS'_ne_zero_iff _).mp hs
  constructor <;> linarith

lemma pDeriv_mul_gDeriv_eq_zero {b : ℝ} (hb : 2 ≤ b) (θ : ℝ) :
    pDeriv b θ * gDeriv θ = 0 := by
  by_cases hp : pDeriv b θ = 0
  · simp [hp]
  · by_cases hg : gDeriv θ = 0
    · simp [hg]
    · exfalso
      have h1 := pDeriv_support hb hp
      have h2 := gDeriv_support hg
      have hle : 1 / b ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      linarith [(abs_le.mp h1).2, h2.1]

lemma JForm_p_pos {b : ℝ} (hb : 2 ≤ b) : 0 < JForm b (pDeriv b) := by
  have hcont : Continuous (fun θ : ℝ => (pDeriv b θ) ^ 2 * rhoDens b θ) :=
    ((pDeriv_continuous b).pow 2).mul (rhoDens_continuous b)
  let z₀ : ℝ := 1 / (2 * b ^ 2)
  have hz₀_pos : 0 < z₀ := by positivity
  have hz₀_lt : z₀ < 1 := by dsimp only [z₀]; rw [div_lt_one (by positivity)]; nlinarith
  let θ₀ : ℝ := Real.arccos z₀
  have hθ₀_mem : θ₀ ∈ Ioo (0 : ℝ) Real.pi := by
    constructor
    · exact Real.arccos_pos.mpr hz₀_lt
    · exact Real.arccos_lt_pi.mpr (by linarith)
  have hcos : Real.cos θ₀ = z₀ := Real.cos_arccos (by linarith) hz₀_lt.le
  have hsin : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀_mem.1 hθ₀_mem.2
  have harg : b ^ 2 * Real.cos θ₀ = 1 / 2 := by
    rw [hcos]; dsimp only [z₀]; field_simp
  have hpd : pDeriv b θ₀ ≠ 0 := by
    unfold pDeriv
    rw [harg, stepS'_eq_of_mem_Ioo (by norm_num) (by norm_num)]
    have hb2 : b ^ 2 ≠ 0 := by nlinarith
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb2) hsin.ne') (by norm_num)
  exact setIntegral_Icc_pos_of_continuous hcont
    (fun θ _ => mul_nonneg (sq_nonneg _) (rhoDens_nonneg b θ))
    hθ₀_mem (mul_pos (sq_pos_of_ne_zero hpd) (rhoDens_pos b hθ₀_mem))

lemma JForm_g_pos (b : ℝ) : 0 < JForm b gDeriv := by
  have hcont : Continuous (fun θ : ℝ => (gDeriv θ) ^ 2 * rhoDens b θ) :=
    (gDeriv_continuous.pow 2).mul (rhoDens_continuous b)
  let θ₁ : ℝ := Real.arccos (30 / 32)
  have hθ₁_mem : θ₁ ∈ Ioo (0 : ℝ) Real.pi :=
    ⟨Real.arccos_pos.mpr (by norm_num), Real.arccos_lt_pi.mpr (by norm_num)⟩
  have hcos : Real.cos θ₁ = 30 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsin : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi hθ₁_mem.1 hθ₁_mem.2
  have harg : 32 * Real.cos θ₁ - 30 = 0 := by rw [hcos]; norm_num
  have hgd : gDeriv θ₁ ≠ 0 := by
    unfold gDeriv
    rw [harg, stepS'_eq_of_mem_Ioo (by norm_num) (by norm_num)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hsin.ne') (by norm_num)
  exact setIntegral_Icc_pos_of_continuous hcont
    (fun θ _ => mul_nonneg (sq_nonneg _) (rhoDens_nonneg b θ))
    hθ₁_mem (mul_pos (sq_pos_of_ne_zero hgd) (rhoDens_pos b hθ₁_mem))

lemma BForm_p_bounds {b : ℝ} (hb : 2 ≤ b) :
    -(24 / b ^ 3) * JForm b (pDeriv b) ≤ BForm b (pDeriv b) ∧ BForm b (pDeriv b) < 0 := by
  have hw_cont : Continuous (fun θ : ℝ => (pDeriv b θ) ^ 2 * rhoDens b θ) :=
    ((pDeriv_continuous b).pow 2).mul (rhoDens_continuous b)
  have hBw_cont : Continuous (fun θ : ℝ => radial b (Real.cos θ) * ((pDeriv b θ) ^ 2 * rhoDens b θ)) :=
    (by unfold radial; fun_prop : Continuous fun θ => radial b (Real.cos θ)).mul hw_cont
  constructor
  · unfold BForm JForm
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hw_cont.const_mul _).integrableOn_Icc hBw_cont.integrableOn_Icc
      measurableSet_Icc fun θ _ => ?_
    by_cases hp : pDeriv b θ = 0
    · simp [hp]
    · have hc := Crossing.central hb (pDeriv_support hb hp)
      exact mul_le_mul_of_nonneg_right hc.1 (mul_nonneg (sq_nonneg _) (rhoDens_nonneg b θ))
  · have hneg_pos : 0 < ∫ θ in Icc (0 : ℝ) Real.pi, -(radial b (Real.cos θ) * ((pDeriv b θ) ^ 2 * rhoDens b θ)) := by
      let z₀ : ℝ := 1 / (2 * b ^ 2)
      have hz₀_pos : 0 < z₀ := by positivity
      have hz₀_lt : z₀ < 1 := by dsimp only [z₀]; rw [div_lt_one (by positivity)]; nlinarith
      let θ₀ : ℝ := Real.arccos z₀
      have hθ₀_mem : θ₀ ∈ Ioo (0 : ℝ) Real.pi :=
        ⟨Real.arccos_pos.mpr hz₀_lt, Real.arccos_lt_pi.mpr (by linarith)⟩
      have hcos : Real.cos θ₀ = z₀ := Real.cos_arccos (by linarith) hz₀_lt.le
      have hsin : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀_mem.1 hθ₀_mem.2
      have harg : b ^ 2 * Real.cos θ₀ = 1 / 2 := by rw [hcos]; dsimp only [z₀]; field_simp
      have hpd : pDeriv b θ₀ ≠ 0 := by
        unfold pDeriv
        rw [harg, stepS'_eq_of_mem_Ioo (by norm_num) (by norm_num)]
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by nlinarith)) hsin.ne') (by norm_num)
      have hrad_neg : radial b (Real.cos θ₀) < 0 := by
        unfold radial; rw [hcos]
        have hz_pos : 0 < z₀ := by positivity
        have hz_le : z₀ ≤ 1 / 8 := by
          dsimp only [z₀]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have h4 : 4 * z₀ ^ 2 - 3 < 0 := by nlinarith
        exact mul_neg_of_pos_of_neg (by positivity) h4
      refine setIntegral_Icc_pos_of_continuous hBw_cont.neg (fun θ _ => ?_) hθ₀_mem ?_
      · by_cases hp : pDeriv b θ = 0
        · simp [hp]
        · have hc := Crossing.central hb (pDeriv_support hb hp)
          exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hc.2 (mul_nonneg (sq_nonneg _) (rhoDens_nonneg b θ)))
      · exact neg_pos.mpr (mul_neg_of_neg_of_pos hrad_neg (mul_pos (sq_pos_of_ne_zero hpd) (rhoDens_pos b hθ₀_mem)))
    rw [integral_neg] at hneg_pos
    unfold BForm
    linarith

lemma BForm_g_lower {b : ℝ} (hb : 2 ≤ b) :
    b * JForm b gDeriv ≤ BForm b gDeriv := by
  have hw_cont : Continuous (fun θ : ℝ => (gDeriv θ) ^ 2 * rhoDens b θ) :=
    (gDeriv_continuous.pow 2).mul (rhoDens_continuous b)
  have hBw_cont : Continuous (fun θ : ℝ => radial b (Real.cos θ) * ((gDeriv θ) ^ 2 * rhoDens b θ)) :=
    (by unfold radial; fun_prop : Continuous fun θ => radial b (Real.cos θ)).mul hw_cont
  unfold BForm JForm
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hw_cont.const_mul b).integrableOn_Icc hBw_cont.integrableOn_Icc
    measurableSet_Icc fun θ _ => ?_
  by_cases hg : gDeriv θ = 0
  · simp [hg]
  · have hs := Crossing.shoulder hb (gDeriv_support hg).1 ((gDeriv_support hg).2.trans (by norm_num))
    exact mul_le_mul_of_nonneg_right hs.1 (mul_nonneg (sq_nonneg _) (rhoDens_nonneg b θ))

def alphaVal (b : ℝ) : ℝ := Real.sqrt (-BForm b (pDeriv b) / BForm b gDeriv)

def meanVal (b : ℝ) : ℝ :=
  (∫ θ in Icc (0 : ℝ) Real.pi, (pFunc b θ + alphaVal b * gFunc θ) * rhoDens b θ) / ZVal b

def fFunc (b θ : ℝ) : ℝ := pFunc b θ + alphaVal b * gFunc θ - meanVal b

def fDeriv (b θ : ℝ) : ℝ := pDeriv b θ + alphaVal b * gDeriv θ

lemma fFunc_hasDerivAt (b θ : ℝ) : HasDerivAt (fFunc b) (fDeriv b θ) θ := by
  unfold fFunc fDeriv
  exact ((pFunc_hasDerivAt b θ).fun_add ((gFunc_hasDerivAt θ).const_mul (alphaVal b))).sub_const (meanVal b)

lemma fFunc_continuous (b : ℝ) : Continuous (fFunc b) := by
  unfold fFunc
  exact ((pFunc_continuous b).add (continuous_const.mul gFunc_continuous)).sub continuous_const

lemma fDeriv_continuous (b : ℝ) : Continuous (fDeriv b) := by
  unfold fDeriv
  exact (pDeriv_continuous b).add (continuous_const.mul gDeriv_continuous)

lemma fFunc_orth_vac (b : ℝ) :
    ∫ θ in Icc (0 : ℝ) Real.pi, fFunc b θ * rhoDens b θ = 0 := by
  have h1 : Continuous (fun θ : ℝ => (pFunc b θ + alphaVal b * gFunc θ) * rhoDens b θ) :=
    ((pFunc_continuous b).add (continuous_const.mul gFunc_continuous)).mul (rhoDens_continuous b)
  have h2 : Continuous (fun θ : ℝ => meanVal b * rhoDens b θ) :=
    continuous_const.mul (rhoDens_continuous b)
  have heq : (fun θ : ℝ => fFunc b θ * rhoDens b θ) =
      fun θ => (pFunc b θ + alphaVal b * gFunc θ) * rhoDens b θ - meanVal b * rhoDens b θ := by
    funext θ; unfold fFunc; ring
  rw [heq, integral_sub h1.integrableOn_Icc h2.integrableOn_Icc, integral_const_mul]
  unfold meanVal ZVal
  have hZ : (∫ θ in Icc (0 : ℝ) Real.pi, rhoDens b θ) ≠ 0 := (ZVal_pos b).ne'
  field_simp; ring

lemma fDeriv_sq_split {b : ℝ} (hb : 2 ≤ b) (θ : ℝ) :
    (fDeriv b θ) ^ 2 = (pDeriv b θ) ^ 2 + (alphaVal b) ^ 2 * (gDeriv θ) ^ 2 := by
  unfold fDeriv
  have h0 := pDeriv_mul_gDeriv_eq_zero hb θ
  have h1 : (pDeriv b θ + alphaVal b * gDeriv θ) ^ 2 =
      (pDeriv b θ) ^ 2 + (alphaVal b) ^ 2 * (gDeriv θ) ^ 2 + 2 * alphaVal b * (pDeriv b θ * gDeriv θ) := by ring
  rw [h1, h0]; ring

lemma JForm_f_split {b : ℝ} (hb : 2 ≤ b) :
    JForm b (fDeriv b) = JForm b (pDeriv b) + (alphaVal b) ^ 2 * JForm b gDeriv := by
  unfold JForm
  have hp_c : Continuous (fun θ : ℝ => (pDeriv b θ) ^ 2 * rhoDens b θ) :=
    ((pDeriv_continuous b).pow 2).mul (rhoDens_continuous b)
  have hg_c : Continuous (fun θ : ℝ => (alphaVal b) ^ 2 * ((gDeriv θ) ^ 2 * rhoDens b θ)) :=
    continuous_const.mul ((gDeriv_continuous.pow 2).mul (rhoDens_continuous b))
  have heq : (fun θ : ℝ => (fDeriv b θ) ^ 2 * rhoDens b θ) =
      fun θ => (pDeriv b θ) ^ 2 * rhoDens b θ + (alphaVal b) ^ 2 * ((gDeriv θ) ^ 2 * rhoDens b θ) := by
    funext θ; rw [fDeriv_sq_split hb θ]; ring
  rw [heq, integral_add hp_c.integrableOn_Icc hg_c.integrableOn_Icc, integral_const_mul]

lemma BForm_f_split {b : ℝ} (hb : 2 ≤ b) :
    BForm b (fDeriv b) = BForm b (pDeriv b) + (alphaVal b) ^ 2 * BForm b gDeriv := by
  unfold BForm
  have hrad : Continuous (fun θ : ℝ => radial b (Real.cos θ)) := by unfold radial; fun_prop
  have hp_c : Continuous (fun θ : ℝ => radial b (Real.cos θ) * ((pDeriv b θ) ^ 2 * rhoDens b θ)) :=
    hrad.mul (((pDeriv_continuous b).pow 2).mul (rhoDens_continuous b))
  have hg_c : Continuous (fun θ : ℝ => (alphaVal b) ^ 2 * (radial b (Real.cos θ) * ((gDeriv θ) ^ 2 * rhoDens b θ))) :=
    continuous_const.mul (hrad.mul ((gDeriv_continuous.pow 2).mul (rhoDens_continuous b)))
  have heq : (fun θ : ℝ => radial b (Real.cos θ) * ((fDeriv b θ) ^ 2 * rhoDens b θ)) =
      fun θ => radial b (Real.cos θ) * ((pDeriv b θ) ^ 2 * rhoDens b θ) +
        (alphaVal b) ^ 2 * (radial b (Real.cos θ) * ((gDeriv θ) ^ 2 * rhoDens b θ)) := by
    funext θ; rw [fDeriv_sq_split hb θ]; ring
  rw [heq, integral_add hp_c.integrableOn_Icc hg_c.integrableOn_Icc, integral_const_mul]

theorem mixing_exact {b : ℝ} (hb : 2 ≤ b) :
    0 < alphaVal b ∧
    BForm b (fDeriv b) = 0 ∧
    JForm b (fDeriv b) ≤ (1 + 24 / b ^ 4) * JForm b (pDeriv b) := by
  have hJp := JForm_p_pos hb
  have hJg := JForm_g_pos b
  obtain ⟨hBp_lo, hBp_neg⟩ := BForm_p_bounds hb
  have hBg_lo := BForm_g_lower hb
  have hBg_pos : 0 < BForm b gDeriv := lt_of_lt_of_le (mul_pos (by linarith) hJg) hBg_lo
  obtain ⟨α, hα_pos, hα_zero, hα_J⟩ := Crossing.rotor_mix hb hJp hJg hBp_lo hBp_neg hBg_lo
  have hα_eq : α = alphaVal b := by
    have hsq : α ^ 2 = -BForm b (pDeriv b) / BForm b gDeriv := by
      rw [eq_div_iff hBg_pos.ne']; linarith
    have h1 : α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα_pos.le).symm
    rw [h1, hsq]; rfl
  rw [hα_eq] at hα_pos hα_zero hα_J
  rw [BForm_f_split hb, JForm_f_split hb]
  exact ⟨hα_pos, hα_zero, hα_J⟩

theorem residual_bound {b : ℝ} (hb : 2 ≤ b) :
    ResSqForm b (fDeriv b) ≤ (192 / b ^ 2) * JForm b (fDeriv b) := by
  have hrad : Continuous (fun θ : ℝ => radial b (Real.cos θ)) := by unfold radial; fun_prop
  have hw_cont : Continuous (fun θ : ℝ => (fDeriv b θ) ^ 2 * rhoDens b θ) :=
    ((fDeriv_continuous b).pow 2).mul (rhoDens_continuous b)
  have hres := Crossing.residual (volume.restrict (Icc (0 : ℝ) Real.pi))
    (T := fun θ => radial b (Real.cos θ))
    (w := fun θ => (fDeriv b θ) ^ 2 * rhoDens b θ)
    (a := 24 / b ^ 3) (c := 8 * b)
    hw_cont.integrableOn_Icc
    (hrad.mul hw_cont).integrableOn_Icc
    ((hrad.pow 2).mul hw_cont).integrableOn_Icc
    (ae_of_all _ fun θ => by
      refine ⟨mul_nonneg (sq_nonneg _) (rhoDens_nonneg b θ), fun hne => ?_⟩
      have hfd : fDeriv b θ ≠ 0 := fun hz => hne (by simp [hz])
      by_cases hp : pDeriv b θ ≠ 0
      · have hc := Crossing.central hb (pDeriv_support hb hp)
        exact ⟨hc.1, hc.2.trans (by linarith)⟩
      · push Not at hp
        have hg : gDeriv θ ≠ 0 := fun hz => hfd (by simp [fDeriv, hp, hz])
        have hs := Crossing.shoulder hb (gDeriv_support hg).1 ((gDeriv_support hg).2.trans (by norm_num))
        exact ⟨by have : (0 : ℝ) ≤ 24 / b ^ 3 := by positivity
                  linarith [hs.1], hs.2⟩)
    (mixing_exact hb).2.1
  rw [Crossing.residual_rate hb] at hres
  exact hres

lemma JForm_p_upper {b : ℝ} (hb : 2 ≤ b) :
    JForm b (pDeriv b) ≤ (9 * Real.exp 1 / 4) * b ^ 2 := by
  have hδ_pos : 0 < 2 / b ^ 2 := by positivity
  have hδ_le : 2 / b ^ 2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hsin_gt : 1 / b ^ 2 < Real.sin (2 / b ^ 2) := by
    have h1 := sub_cube_div_six_le_sin hδ_pos.le
    have hcub : (2 / b ^ 2) ^ 3 / 6 ≤ (1 / 24 : ℝ) * (2 / b ^ 2) := by
      have hsq : (2 / b ^ 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hδ_pos.le hδ_le 2
      have : (2 / b ^ 2) ^ 3 = (2 / b ^ 2) ^ 2 * (2 / b ^ 2) := by ring
      rw [this]; nlinarith
    have h2 : 2 / b ^ 2 = 2 * (1 / b ^ 2) := by ring
    linarith
  let lo : ℝ := Real.pi / 2 - 2 / b ^ 2
  let hi : ℝ := Real.pi / 2 + 2 / b ^ 2
  have hlo_pos : 0 < lo := by dsimp only [lo]; linarith [Real.pi_gt_three]
  have hhi_lt : hi < Real.pi := by dsimp only [hi]; linarith [Real.pi_gt_three]
  have hsub : Icc lo hi ⊆ Icc (0 : ℝ) Real.pi := fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hzero_out : ∀ θ ∈ Icc (0 : ℝ) Real.pi, θ ∉ Icc lo hi → pDeriv b θ = 0 := fun θ hθ hout => by
    by_contra hp
    have habs := pDeriv_support hb hp
    have h1 : θ < lo ∨ hi < θ := by
      simp only [mem_Icc, not_and_or, not_le] at hout; exact hout
    rcases h1 with hlt | hgt
    · have hcos := Real.strictAntiOn_cos hθ (hsub ⟨le_refl lo, by dsimp only [lo, hi]; linarith⟩) hlt
      have hcos_lo : Real.cos lo = Real.sin (2 / b ^ 2) := by dsimp only [lo]; exact Real.cos_pi_div_two_sub _
      linarith [(abs_le.mp habs).2]
    · have hcos := Real.strictAntiOn_cos (hsub ⟨by dsimp only [lo, hi]; linarith, le_refl hi⟩) hθ hgt
      have hcos_hi : Real.cos hi = -Real.sin (2 / b ^ 2) := by
        dsimp only [hi]; rw [add_comm]; exact Real.cos_add_pi_div_two _
      linarith [(abs_le.mp habs).1]
  have hpt_bd : ∀ θ : ℝ, (pDeriv b θ) ^ 2 * rhoDens b θ ≤ (9 / 16 : ℝ) * Real.exp 1 * b ^ 4 := fun θ => by
    by_cases hp : pDeriv b θ = 0
    · simp only [hp, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    · have habs := pDeriv_support hb hp
      have hpd_sq : (pDeriv b θ) ^ 2 ≤ (9 / 16 : ℝ) * b ^ 4 := by
        unfold pDeriv
        have hs1 : (Real.sin θ) ^ 2 ≤ 1 := Real.sin_sq_le_one θ
        have hs2 : (stepS' (b ^ 2 * Real.cos θ)) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (stepS'_nonneg _) (stepS'_le _) 2
        have heq : (-(b ^ 2) * Real.sin θ * stepS' (b ^ 2 * Real.cos θ)) ^ 2 =
            b ^ 4 * (Real.sin θ) ^ 2 * (stepS' (b ^ 2 * Real.cos θ)) ^ 2 := by ring
        rw [heq]
        have hmul := mul_le_mul hs1 hs2 (sq_nonneg _) (by norm_num)
        have hb4 : 0 ≤ b ^ 4 := by positivity
        nlinarith
      have hrho_le : rhoDens b θ ≤ Real.exp 1 := by
        unfold rhoDens
        have hcos4 : 2 * b * (Real.cos θ) ^ 4 ≤ 1 := by
          have hc4 : (Real.cos θ) ^ 4 ≤ (1 / b ^ 2) ^ 4 := by
            have := pow_le_pow_left₀ (abs_nonneg _) habs 4
            rwa [show |Real.cos θ| ^ 4 = (Real.cos θ) ^ 4 by
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] at this
          have hb_pos : 0 < b := by linarith
          calc 2 * b * (Real.cos θ) ^ 4
              ≤ 2 * b * (1 / b ^ 2) ^ 4 := mul_le_mul_of_nonneg_left hc4 (by positivity)
            _ = 2 / b ^ 7 := by field_simp
            _ ≤ 2 / 2 ^ 7 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
                (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hb 7)
            _ ≤ 1 := by norm_num
        have hw1 : wDens θ ≤ 1 := (wDens_le θ).trans (by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three])
        calc Real.exp (2 * b * (Real.cos θ) ^ 4) * wDens θ
            ≤ Real.exp 1 * 1 := mul_le_mul (Real.exp_le_exp.mpr hcos4) hw1 (wDens_nonneg θ) (Real.exp_pos 1).le
          _ = Real.exp 1 := mul_one _
      calc (pDeriv b θ) ^ 2 * rhoDens b θ
          ≤ ((9 / 16 : ℝ) * b ^ 4) * Real.exp 1 :=
            mul_le_mul hpd_sq hrho_le (rhoDens_nonneg b θ) (by positivity)
        _ = (9 / 16 : ℝ) * Real.exp 1 * b ^ 4 := by ring

  have hsupp_eq : ∫ θ in Icc (0 : ℝ) Real.pi, (pDeriv b θ) ^ 2 * rhoDens b θ =
      ∫ θ in Icc lo hi, (pDeriv b θ) ^ 2 * rhoDens b θ := by
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
    congr 1; funext θ
    by_cases h1 : θ ∈ Icc lo hi
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hsub h1)]
    · rw [Set.indicator_of_notMem h1]
      by_cases h2 : θ ∈ Icc (0 : ℝ) Real.pi
      · rw [Set.indicator_of_mem h2, hzero_out θ h2 h1]; ring
      · rw [Set.indicator_of_notMem h2]
  unfold JForm
  rw [hsupp_eq]
  have hle : ∫ θ in Icc lo hi, (pDeriv b θ) ^ 2 * rhoDens b θ ≤
      ∫ θ in Icc lo hi, ((9 / 16 : ℝ) * Real.exp 1 * b ^ 4) :=
    setIntegral_mono_on
      (((pDeriv_continuous b).pow 2).mul (rhoDens_continuous b)).integrableOn_Icc
      (continuous_const (y := (9 / 16 : ℝ) * Real.exp 1 * b ^ 4)).integrableOn_Icc
      measurableSet_Icc (fun θ _ => hpt_bd θ)
  rw [setIntegral_const, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (by dsimp only [lo, hi]; linarith)] at hle
  simp only [smul_eq_mul] at hle
  have hlen : hi - lo = 4 / b ^ 2 := by dsimp only [lo, hi]; ring
  rw [hlen] at hle
  have hb2 : b ^ 2 ≠ 0 := by nlinarith
  have hsimp : 4 / b ^ 2 * ((9 / 16 : ℝ) * Real.exp 1 * b ^ 4) = (9 * Real.exp 1 / 4) * b ^ 2 := by
    field_simp; ring
  linarith

lemma L2Form_f_lower {b : ℝ} (hb : 2 ≤ b) :
    (3 / (320 * Real.pi)) * Real.exp (81 * b / 128) ≤ L2Form b (fFunc b) := by
  let IR : Set ℝ := Icc (1 / 2 : ℝ) (7 / 10 : ℝ)
  let IL : Set ℝ := Icc (Real.pi - 7 / 10 : ℝ) (Real.pi - 1 / 2 : ℝ)
  have hIR_sub : IR ⊆ Icc (0 : ℝ) Real.pi := fun θ hθ =>
    ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_gt_three]⟩
  have hIL_sub : IL ⊆ Icc (0 : ℝ) Real.pi := fun θ hθ =>
    ⟨by linarith [hθ.1, Real.pi_gt_three], by linarith [hθ.2]⟩
  have hdisj : Disjoint IR IL := Set.disjoint_left.mpr fun θ hR hL => by
    linarith [hR.2, hL.1, Real.pi_gt_three]
  have hcos_half : Real.cos (1 / 2 : ℝ) < 29 / 32 := by
    have := cos_le_one_sub_sq_add_pow4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have hcos_710 : 3 / 4 < Real.cos (7 / 10 : ℝ) := by
    have := one_sub_sq_div_two_le_cos (by norm_num : (0 : ℝ) ≤ 7 / 10)
    linarith
  have hIR_cos : ∀ θ ∈ IR, 3 / 4 < Real.cos θ ∧ Real.cos θ < 29 / 32 := fun θ hθ => by
    have hanti := Real.strictAntiOn_cos.antitoneOn
    have h1 : Real.cos (7 / 10) ≤ Real.cos θ :=
      hanti (hIR_sub hθ) ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ hθ.2
    have h2 : Real.cos θ ≤ Real.cos (1 / 2) :=
      hanti ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ (hIR_sub hθ) hθ.1
    exact ⟨by linarith, by linarith⟩
  have hIL_cos : ∀ θ ∈ IL, -(29 / 32 : ℝ) < Real.cos θ ∧ Real.cos θ < -(3 / 4 : ℝ) := fun θ hθ => by
    have hmem : Real.pi - θ ∈ IR := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have hc := hIR_cos (Real.pi - θ) hmem
    rw [Real.cos_pi_sub] at hc
    exact ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have hIR_val : ∀ θ ∈ IR, fFunc b θ = 1 - meanVal b := fun θ hθ => by
    have hc := hIR_cos θ hθ
    unfold fFunc pFunc gFunc
    have hp : stepS (b ^ 2 * Real.cos θ) = 1 := stepS_of_one_le (by nlinarith)
    have hg : stepS (32 * Real.cos θ - 30) = 0 := stepS_of_le_neg_one (by linarith)
    rw [hp, hg]; ring
  have hIL_val : ∀ θ ∈ IL, fFunc b θ = 0 - meanVal b := fun θ hθ => by
    have hc := hIL_cos θ hθ
    unfold fFunc pFunc gFunc
    have hp : stepS (b ^ 2 * Real.cos θ) = 0 := stepS_of_le_neg_one (by nlinarith)
    have hg : stepS (32 * Real.cos θ - 30) = 0 := stepS_of_le_neg_one (by linarith)
    rw [hp, hg]; ring
  have hIR_rho : ∀ θ ∈ IR, (3 / (32 * Real.pi)) * Real.exp (81 * b / 128) ≤ rhoDens b θ := fun θ hθ => by
    have hc := hIR_cos θ hθ
    unfold rhoDens wDens
    have hcos4 : 81 * b / 128 ≤ 2 * b * (Real.cos θ) ^ 4 := by
      have h4 : (3 / 4 : ℝ) ^ 4 ≤ (Real.cos θ) ^ 4 := pow_le_pow_left₀ (by norm_num) hc.1.le 4
      nlinarith
    have hw : 3 / (32 * Real.pi) ≤ (1 - Real.cos θ) / Real.pi := by
      rw [show 3 / (32 * Real.pi) = (3 / 32 : ℝ) / Real.pi by ring]
      exact div_le_div_of_nonneg_right (by linarith [hc.2]) Real.pi_pos.le
    calc (3 / (32 * Real.pi)) * Real.exp (81 * b / 128)
        = Real.exp (81 * b / 128) * (3 / (32 * Real.pi)) := by ring
      _ ≤ Real.exp (2 * b * (Real.cos θ) ^ 4) * ((1 - Real.cos θ) / Real.pi) :=
          mul_le_mul (Real.exp_le_exp.mpr hcos4) hw (by positivity) (Real.exp_pos _).le
  have hIL_rho : ∀ θ ∈ IL, (3 / (32 * Real.pi)) * Real.exp (81 * b / 128) ≤ rhoDens b θ := fun θ hθ => by
    have hc := hIL_cos θ hθ
    unfold rhoDens wDens
    have hcos4 : 81 * b / 128 ≤ 2 * b * (Real.cos θ) ^ 4 := by
      have h4 : (3 / 4 : ℝ) ^ 4 ≤ (-Real.cos θ) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [hc.2]) 4
      have heven : (-Real.cos θ) ^ 4 = (Real.cos θ) ^ 4 := by ring
      rw [heven] at h4
      nlinarith
    have hw : 3 / (32 * Real.pi) ≤ (1 - Real.cos θ) / Real.pi := by
      rw [show 3 / (32 * Real.pi) = (3 / 32 : ℝ) / Real.pi by ring]
      exact div_le_div_of_nonneg_right (by linarith [hc.2]) Real.pi_pos.le
    calc (3 / (32 * Real.pi)) * Real.exp (81 * b / 128)
        = Real.exp (81 * b / 128) * (3 / (32 * Real.pi)) := by ring
      _ ≤ Real.exp (2 * b * (Real.cos θ) ^ 4) * ((1 - Real.cos θ) / Real.pi) :=
          mul_le_mul (Real.exp_le_exp.mpr hcos4) hw (by positivity) (Real.exp_pos _).le
  let m : ℝ := (3 / (160 * Real.pi)) * Real.exp (81 * b / 128)
  have hm_nn : 0 ≤ m := by positivity
  have hint_cont : Continuous (fun θ : ℝ => (fFunc b θ) ^ 2 * rhoDens b θ) :=
    ((fFunc_continuous b).pow 2).mul (rhoDens_continuous b)
  have hsub_union : IR ∪ IL ⊆ Icc (0 : ℝ) Real.pi := Set.union_subset hIR_sub hIL_sub
  have htot_ge : (∫ θ in IR, (fFunc b θ) ^ 2 * rhoDens b θ) +
      (∫ θ in IL, (fFunc b θ) ^ 2 * rhoDens b θ) ≤ L2Form b (fFunc b) := by
    unfold L2Form
    rw [← setIntegral_union hdisj measurableSet_Icc hint_cont.integrableOn_Icc hint_cont.integrableOn_Icc]
    exact setIntegral_mono_set hint_cont.integrableOn_Icc
      (ae_restrict_of_forall_mem measurableSet_Icc fun θ _ => mul_nonneg (sq_nonneg _) (rhoDens_nonneg b θ))
      (Eventually.of_forall hsub_union)
  have hIR_ge : m * (1 - meanVal b) ^ 2 ≤ ∫ θ in IR, (fFunc b θ) ^ 2 * rhoDens b θ := by
    have h1 := setIntegral_mono_on
      ((continuous_const (y := (1 - meanVal b) ^ 2 * ((3 / (32 * Real.pi)) * Real.exp (81 * b / 128)))).integrableOn_Icc (μ := volume))
      hint_cont.integrableOn_Icc measurableSet_Icc fun θ hθ => by
        rw [hIR_val θ hθ]
        exact mul_le_mul_of_nonneg_left (hIR_rho θ hθ) (sq_nonneg _)
    rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)] at h1
    simp only [smul_eq_mul] at h1
    have hEq : (7 / 10 - 1 / 2 : ℝ) * ((1 - meanVal b) ^ 2 * ((3 / (32 * Real.pi)) * Real.exp (81 * b / 128))) =
        m * (1 - meanVal b) ^ 2 := by dsimp only [m]; ring
    linarith
  have hIL_ge : m * (0 - meanVal b) ^ 2 ≤ ∫ θ in IL, (fFunc b θ) ^ 2 * rhoDens b θ := by
    have h1 := setIntegral_mono_on
      ((continuous_const (y := (0 - meanVal b) ^ 2 * ((3 / (32 * Real.pi)) * Real.exp (81 * b / 128)))).integrableOn_Icc (μ := volume))
      hint_cont.integrableOn_Icc measurableSet_Icc fun θ hθ => by
        rw [hIL_val θ hθ]
        exact mul_le_mul_of_nonneg_left (hIL_rho θ hθ) (sq_nonneg _)
    rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)] at h1
    simp only [smul_eq_mul] at h1
    have hEq : (Real.pi - 1 / 2 - (Real.pi - 7 / 10)) * ((0 - meanVal b) ^ 2 * ((3 / (32 * Real.pi)) * Real.exp (81 * b / 128))) =
        m * (0 - meanVal b) ^ 2 := by dsimp only [m]; ring
    linarith
  have hcap := Crossing.cap_variance (x := 0) (y := 1) (c := meanVal b) hm_nn (by norm_num)
  have hm2 : m / 2 = (3 / (320 * Real.pi)) * Real.exp (81 * b / 128) := by dsimp only [m]; ring
  linarith

theorem double_well_soft_cancellation {b : ℝ} (hb : 2 ≤ b) :
    (∀ θ, HasDerivAt (fFunc b) (fDeriv b θ) θ) ∧
    (∫ θ in Icc (0 : ℝ) Real.pi, fFunc b θ * rhoDens b θ = 0) ∧
    0 < JForm b (fDeriv b) ∧
    0 < L2Form b (fFunc b) ∧
    BForm b (fDeriv b) = 0 ∧
    ResSqForm b (fDeriv b) / JForm b (fDeriv b) ≤ 192 / b ^ 2 ∧
    JForm b (fDeriv b) / L2Form b (fFunc b) ≤
      (600 * Real.pi * Real.exp 1) * b ^ 2 * Real.exp (-((81 / 128 : ℝ) * b)) := by
  obtain ⟨hα_pos, hB_zero, hJ_mix⟩ := mixing_exact hb
  have hJp_pos := JForm_p_pos hb
  have hJg_pos := JForm_g_pos b
  have hJf_pos : 0 < JForm b (fDeriv b) := by
    rw [JForm_f_split hb]
    exact add_pos_of_pos_of_nonneg hJp_pos (mul_nonneg (sq_nonneg _) hJg_pos.le)
  have hL2_lo := L2Form_f_lower hb
  have hL2_pos : 0 < L2Form b (fFunc b) := lt_of_lt_of_le (by positivity) hL2_lo
  have hres := residual_bound hb
  have hJ_up : JForm b (fDeriv b) ≤ (45 * Real.exp 1 / 8) * b ^ 2 := by
    have hfac : 1 + 24 / b ^ 4 ≤ 5 / 2 := by
      have hb4 : (16 : ℝ) ≤ b ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hb 4
        linarith
      have hdiv : 24 / b ^ 4 ≤ 24 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb4
      linarith
    calc JForm b (fDeriv b)
        ≤ (1 + 24 / b ^ 4) * JForm b (pDeriv b) := hJ_mix
      _ ≤ (5 / 2 : ℝ) * ((9 * Real.exp 1 / 4) * b ^ 2) :=
          mul_le_mul hfac (JForm_p_upper hb) hJp_pos.le (by norm_num)
      _ = (45 * Real.exp 1 / 8) * b ^ 2 := by ring
  refine ⟨fFunc_hasDerivAt b, fFunc_orth_vac b, hJf_pos, hL2_pos, hB_zero,
    (div_le_iff₀ hJf_pos).mpr hres, ?_⟩
  rw [div_le_iff₀ hL2_pos]
  have hmul : (600 * Real.pi * Real.exp 1) * b ^ 2 * Real.exp (-((81 / 128 : ℝ) * b)) *
      ((3 / (320 * Real.pi)) * Real.exp (81 * b / 128)) = (45 * Real.exp 1 / 8) * b ^ 2 := by
    have hexp : Real.exp (-((81 / 128 : ℝ) * b)) * Real.exp (81 * b / 128) = 1 := by
      rw [← Real.exp_add, show -((81 / 128 : ℝ) * b) + 81 * b / 128 = 0 by ring, Real.exp_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    calc (600 * Real.pi * Real.exp 1) * b ^ 2 * Real.exp (-((81 / 128 : ℝ) * b)) *
          ((3 / (320 * Real.pi)) * Real.exp (81 * b / 128))
        = (600 * Real.pi * Real.exp 1 * b ^ 2 * (3 / (320 * Real.pi))) *
          (Real.exp (-((81 / 128 : ℝ) * b)) * Real.exp (81 * b / 128)) := by ring
      _ = (600 * Real.pi * Real.exp 1 * b ^ 2 * (3 / (320 * Real.pi))) * 1 := by rw [hexp]
      _ = (45 * Real.exp 1 / 8) * b ^ 2 := by field_simp; ring
  calc JForm b (fDeriv b)
      ≤ (45 * Real.exp 1 / 8) * b ^ 2 := hJ_up
    _ = (600 * Real.pi * Real.exp 1) * b ^ 2 * Real.exp (-((81 / 128 : ℝ) * b)) *
        ((3 / (320 * Real.pi)) * Real.exp (81 * b / 128)) := hmul.symm
    _ ≤ (600 * Real.pi * Real.exp 1) * b ^ 2 * Real.exp (-((81 / 128 : ℝ) * b)) *
        L2Form b (fFunc b) := by
          exact mul_le_mul_of_nonneg_left hL2_lo (by positivity)

theorem double_well_soft_limit :
    Tendsto (fun b : ℝ => ResSqForm b (fDeriv b) / JForm b (fDeriv b)) atTop (𝓝 0) ∧
    Tendsto (fun b : ℝ => JForm b (fDeriv b) / L2Form b (fFunc b)) atTop (𝓝 0) := by
  constructor
  · have hup : Tendsto (fun b : ℝ => 192 / b ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun b : ℝ => b ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
      simpa using tendsto_const_nhds.div_atTop hsq
    refine squeeze_zero' (eventually_atTop.mpr ⟨2, fun b hb => ?_⟩)
      (eventually_atTop.mpr ⟨2, fun b hb => (double_well_soft_cancellation hb).2.2.2.2.2.1⟩) hup
    have hJf := (double_well_soft_cancellation hb).2.2.1
    have hnn : 0 ≤ ResSqForm b (fDeriv b) :=
      setIntegral_nonneg measurableSet_Icc fun θ _ =>
        mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (rhoDens_nonneg b θ))
    exact div_nonneg hnn hJf.le
  · have hup := Crossing.decaying_cost (600 * Real.pi * Real.exp 1) (by norm_num : (0 : ℝ) < 81 / 128)
    refine squeeze_zero' (eventually_atTop.mpr ⟨2, fun b hb => ?_⟩)
      (eventually_atTop.mpr ⟨2, fun b hb => (double_well_soft_cancellation hb).2.2.2.2.2.2⟩) hup
    have h := double_well_soft_cancellation hb
    exact div_nonneg h.2.2.1.le h.2.2.2.1.le

end YMMassGap.Crossing.DoubleWell
