module

public import SU2U1Separation.SU2Haar
public import SU2U1Separation.Section01
public import Decimation3D.HalfOpenGeometry

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators Classical
open MeasureTheory Set Real Topology Filter Finset
open YMMassGap SU2Separation

namespace YM3DDecimation

private lemma abs_normTrace_le_one (g : SU2) : |SU2.normTrace g| ≤ 1 := by
  have hsq := g.2
  have h0sq : g.1 0 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (g.1 1), sq_nonneg (g.1 2), sq_nonneg (g.1 3)]
  change |g.1 0| ≤ 1
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem su2_wilson_conv_haar_exact (β₁ β₂ : ℝ) (a b : SU2) :
    (∫ y : SU2, Real.exp (β₁ * SU2.normTrace (a * y)) * Real.exp (β₂ * SU2.normTrace (y⁻¹ * b))
      ∂su2Haar) =
      ∑' m : ℕ, (wilsonCharCoeff β₁ m * wilsonCharCoeff β₂ m / ((m : ℝ) + 1)) *
        su2Char m (a * b) := by
  have h1 : ∀ y : SU2,
      Real.exp (β₁ * SU2.normTrace (a * y)) * Real.exp (β₂ * SU2.normTrace (y⁻¹ * b)) =
      ∑' m : ℕ, (wilsonCharCoeff β₁ m * su2Char m (a * y)) *
        Real.exp (β₂ * SU2.normTrace (y⁻¹ * b)) := fun y => by
    rw [su2_wilson_boltzmann_char_expansion β₁ (a * y), ← tsum_mul_right]
  simp_rw [h1]
  have hB2 : ∀ y : SU2, |Real.exp (β₂ * SU2.normTrace (y⁻¹ * b))| ≤ Real.exp |β₂| := fun y => by
    rw [abs_of_pos (Real.exp_pos _)]
    have hle : β₂ * SU2.normTrace (y⁻¹ * b) ≤ |β₂| := by
      calc β₂ * SU2.normTrace (y⁻¹ * b)
          ≤ |β₂ * SU2.normTrace (y⁻¹ * b)| := le_abs_self _
        _ = |β₂| * |SU2.normTrace (y⁻¹ * b)| := abs_mul _ _
        _ ≤ |β₂| * 1 := mul_le_mul_of_nonneg_left (abs_normTrace_le_one _) (abs_nonneg _)
        _ = |β₂| := mul_one _
    exact Real.exp_le_exp.mpr hle
  have hbound : ∀ m : ℕ, ∀ y : SU2,
      ‖(wilsonCharCoeff β₁ m * su2Char m (a * y)) * Real.exp (β₂ * SU2.normTrace (y⁻¹ * b))‖ ≤
        (((m : ℝ) + 1) * |wilsonCharCoeff β₁ m|) * Real.exp |β₂| := fun m y => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hch : |su2Char m (a * y)| ≤ (m : ℝ) + 1 :=
      abs_chebyshevU_le_of_abs_le_one m (abs_normTrace_le_one _)
    calc |wilsonCharCoeff β₁ m| * |su2Char m (a * y)| * |Real.exp (β₂ * SU2.normTrace (y⁻¹ * b))|
        ≤ |wilsonCharCoeff β₁ m| * ((m : ℝ) + 1) * Real.exp |β₂| :=
          mul_le_mul (mul_le_mul_of_nonneg_left hch (abs_nonneg _)) (hB2 y)
            (abs_nonneg _) (by positivity)
      _ = (((m : ℝ) + 1) * |wilsonCharCoeff β₁ m|) * Real.exp |β₂| := by ring
  have hint_m : ∀ m : ℕ, Integrable (fun y : SU2 =>
      (wilsonCharCoeff β₁ m * su2Char m (a * y)) * Real.exp (β₂ * SU2.normTrace (y⁻¹ * b))) su2Haar := fun m =>
    (((continuous_const.mul ((chebyshevU_continuous m).comp
      (SU2.continuous_normTrace.comp (continuous_const.mul continuous_id)))).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (SU2.continuous_normTrace.comp (continuous_inv.mul continuous_const)))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum_norm : Summable (fun m : ℕ =>
      ∫ y : SU2, ‖(wilsonCharCoeff β₁ m * su2Char m (a * y)) *
        Real.exp (β₂ * SU2.normTrace (y⁻¹ * b))‖ ∂su2Haar) := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_)
      ((wilsonCharCoeff_summable β₁).mul_right (Real.exp |β₂|))
    calc ∫ y : SU2, ‖(wilsonCharCoeff β₁ m * su2Char m (a * y)) *
            Real.exp (β₂ * SU2.normTrace (y⁻¹ * b))‖ ∂su2Haar
        ≤ ∫ _y : SU2, (((m : ℝ) + 1) * |wilsonCharCoeff β₁ m|) * Real.exp |β₂| ∂su2Haar :=
          integral_mono (hint_m m).norm (integrable_const _) (hbound m)
      _ = (((m : ℝ) + 1) * |wilsonCharCoeff β₁ m|) * Real.exp |β₂| := by
          rw [integral_const, probReal_univ, one_smul]
  rw [← integral_tsum_of_summable_integral_norm hint_m hsum_norm]
  refine tsum_congr fun m => ?_
  have h2 : ∀ y : SU2,
      (wilsonCharCoeff β₁ m * su2Char m (a * y)) * Real.exp (β₂ * SU2.normTrace (y⁻¹ * b)) =
      ∑' k : ℕ, (wilsonCharCoeff β₁ m * wilsonCharCoeff β₂ k) *
        (su2Char m (a * y) * su2Char k (y⁻¹ * b)) := fun y => by
    rw [su2_wilson_boltzmann_char_expansion β₂ (y⁻¹ * b), ← tsum_mul_left]
    refine tsum_congr fun k => by ring
  simp_rw [h2]
  have hbound2 : ∀ k : ℕ, ∀ y : SU2,
      ‖(wilsonCharCoeff β₁ m * wilsonCharCoeff β₂ k) * (su2Char m (a * y) * su2Char k (y⁻¹ * b))‖ ≤
        (|wilsonCharCoeff β₁ m| * ((m : ℝ) + 1)) * (((k : ℝ) + 1) * |wilsonCharCoeff β₂ k|) := fun k y => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have hch1 : |su2Char m (a * y)| ≤ (m : ℝ) + 1 :=
      abs_chebyshevU_le_of_abs_le_one m (abs_normTrace_le_one _)
    have hch2 : |su2Char k (y⁻¹ * b)| ≤ (k : ℝ) + 1 :=
      abs_chebyshevU_le_of_abs_le_one k (abs_normTrace_le_one _)
    calc |wilsonCharCoeff β₁ m| * |wilsonCharCoeff β₂ k| * (|su2Char m (a * y)| * |su2Char k (y⁻¹ * b)|)
        ≤ |wilsonCharCoeff β₁ m| * |wilsonCharCoeff β₂ k| * (((m : ℝ) + 1) * ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hch1 hch2 (abs_nonneg _) (by positivity)) (by positivity)
      _ = (|wilsonCharCoeff β₁ m| * ((m : ℝ) + 1)) * (((k : ℝ) + 1) * |wilsonCharCoeff β₂ k|) := by ring
  have hint_k : ∀ k : ℕ, Integrable (fun y : SU2 =>
      (wilsonCharCoeff β₁ m * wilsonCharCoeff β₂ k) *
        (su2Char m (a * y) * su2Char k (y⁻¹ * b))) su2Haar := fun k =>
    (continuous_const.mul (((chebyshevU_continuous m).comp
      (SU2.continuous_normTrace.comp (continuous_const.mul continuous_id))).mul
      ((chebyshevU_continuous k).comp
        (SU2.continuous_normTrace.comp (continuous_inv.mul continuous_const))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum_k : Summable (fun k : ℕ =>
      ∫ y : SU2, ‖(wilsonCharCoeff β₁ m * wilsonCharCoeff β₂ k) *
        (su2Char m (a * y) * su2Char k (y⁻¹ * b))‖ ∂su2Haar) := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
      ((wilsonCharCoeff_summable β₂).mul_left (|wilsonCharCoeff β₁ m| * ((m : ℝ) + 1)))
    calc ∫ y : SU2, ‖(wilsonCharCoeff β₁ m * wilsonCharCoeff β₂ k) *
            (su2Char m (a * y) * su2Char k (y⁻¹ * b))‖ ∂su2Haar
        ≤ ∫ _y : SU2, (|wilsonCharCoeff β₁ m| * ((m : ℝ) + 1)) *
            (((k : ℝ) + 1) * |wilsonCharCoeff β₂ k|) ∂su2Haar :=
          integral_mono (hint_k k).norm (integrable_const _) (hbound2 k)
      _ = (|wilsonCharCoeff β₁ m| * ((m : ℝ) + 1)) * (((k : ℝ) + 1) * |wilsonCharCoeff β₂ k|) := by
          rw [integral_const, probReal_univ, one_smul]
  rw [← integral_tsum_of_summable_integral_norm hint_k hsum_k]
  have heval_k : ∀ k : ℕ,
      (∫ y : SU2, (wilsonCharCoeff β₁ m * wilsonCharCoeff β₂ k) *
        (su2Char m (a * y) * su2Char k (y⁻¹ * b)) ∂su2Haar) =
      if k = m then (wilsonCharCoeff β₁ m * wilsonCharCoeff β₂ m / ((m : ℝ) + 1)) *
        su2Char m (a * b) else 0 := fun k => by
    rw [integral_const_mul, su2Char_conv_haar m k a b]
    by_cases hkm : k = m
    · subst hkm; simp; ring
    · have hmk : m ≠ k := Ne.symm hkm
      simp [hkm, hmk]
  simp_rw [heval_k]
  rw [tsum_ite_eq]

theorem su2_wilson_conv_ratio_eq_mul {β₁ β₂ : ℝ} (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) (m : ℕ) :
    (wilsonCharCoeff β₁ m * wilsonCharCoeff β₂ m / ((m : ℝ) + 1)) /
      (((m : ℝ) + 1) * (wilsonCharCoeff β₁ 0 * wilsonCharCoeff β₂ 0)) =
      su2WilsonRatio β₁ m * su2WilsonRatio β₂ m := by
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hc0 : ∀ {β : ℝ}, β ≠ 0 → wilsonCharCoeff β 0 = 2 * su2BesselI 1 β / β := fun {β} hβ => by
    have h := wilsonCharCoeff_eq_besselI hβ 0
    simp only [Nat.cast_zero, zero_add, mul_one] at h
    rw [h]; ring
  have hcm : ∀ {β : ℝ}, β ≠ 0 →
      wilsonCharCoeff β m = ((m : ℝ) + 1) * (2 * su2BesselI (m + 1) β / β) := fun {β} hβ => by
    rw [wilsonCharCoeff_eq_besselI hβ m]; ring
  rw [hcm hβ₁, hcm hβ₂, hc0 hβ₁, hc0 hβ₂,
    su2WilsonRatio_eq_besselI_div hβ₁ m, su2WilsonRatio_eq_besselI_div hβ₂ m]
  have hI1_ne : ∀ {β : ℝ}, β ≠ 0 → su2BesselI 1 β ≠ 0 := fun {β} hβ => by
    by_cases hp : 0 < β
    · exact (su2BesselI_pos 1 hp).ne'
    · have hn : 0 < -β := by
        rcases lt_or_gt_of_ne hβ with h | h <;> linarith
      have hodd : su2BesselI 1 β = -su2BesselI 1 (-β) := by
        rw [su2BesselI_eq_tsum_besselTerm, su2BesselI_eq_tsum_besselTerm, ← tsum_neg]
        refine tsum_congr fun k => ?_
        unfold besselTerm
        have hpow : (β / 2) ^ (2 * k + 1) = -((-β / 2) ^ (2 * k + 1)) := by
          rw [show β / 2 = -(-β / 2) by ring, neg_pow, Odd.neg_one_pow ⟨k, rfl⟩]; ring
        rw [hpow]; ring
      rw [hodd]; exact neg_ne_zero.mpr (su2BesselI_pos 1 hn).ne'
  have hI1 : su2BesselI 1 β₁ ≠ 0 := hI1_ne hβ₁
  have hI2 : su2BesselI 1 β₂ ≠ 0 := hI1_ne hβ₂
  field_simp [hm, hβ₁, hβ₂, hI1, hI2]

theorem su2_center_negOne_char_parity (m : ℕ) (g : SU2) :
    su2Char m (SU2.negOne * g) = (-1 : ℝ) ^ m * su2Char m g := by
  have hnt : SU2.normTrace (SU2.negOne * g) = -SU2.normTrace g := by
    change SU2.qmul SU2.negOne.1 g.1 0 = -g.1 0
    simp [SU2.negOne, SU2.qmul]
  change chebyshevU m (SU2.normTrace (SU2.negOne * g)) = (-1 : ℝ) ^ m * chebyshevU m (SU2.normTrace g)
  rw [hnt, chebyshevU_neg]

theorem tilted_su2_link_variance_le_half {u12 u1 : ℝ}
    (hu1_nn : 0 ≤ u1) (h34 : 3 * u1 ≤ 4 * u12 ^ 2) :
    (1 - u1) / 2 ≤ 1 / 2 ∧ (1 + 3 * u1) / 2 - 2 * u12 ^ 2 ≤ 1 / 2 := by
  constructor <;> linarith

def skel2DQuotMul (w : Fin 6 → ℝ) (v : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  w i * ∑ j : Fin 6, (skel2DQuotMat i j : ℝ) * v j

private lemma skel2DQuotMul_scale (w v : Fin 6 → ℝ) (c : ℝ) (i : Fin 6) :
    skel2DQuotMul w (fun j => c * v j) i = c * skel2DQuotMul w v i := by
  unfold skel2DQuotMul
  have hsum : (∑ j : Fin 6, (skel2DQuotMat i j : ℝ) * (c * v j)) =
      c * ∑ j : Fin 6, (skel2DQuotMat i j : ℝ) * v j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]; ring

theorem skel2D_cw_upper_pow {w v : Fin 6 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : 0 ≤ ρ)
    (hstep : ∀ i, skel2DQuotMul w v i ≤ ρ * v i) :
    ∀ (n : ℕ) (i : Fin 6), (skel2DQuotMul w)^[n] v i ≤ ρ ^ n * v i := by
  intro n
  induction n with
  | zero => intro i; simp
  | succ k ih =>
    intro i
    rw [Function.iterate_succ_apply']
    have hmono : skel2DQuotMul w ((skel2DQuotMul w)^[k] v) i ≤
        skel2DQuotMul w (fun j => ρ ^ k * v j) i := by
      unfold skel2DQuotMul
      refine mul_le_mul_of_nonneg_left ?_ (hw i)
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (ih j) (Nat.cast_nonneg _)
    calc skel2DQuotMul w ((skel2DQuotMul w)^[k] v) i
        ≤ ρ ^ k * skel2DQuotMul w v i := hmono.trans_eq (skel2DQuotMul_scale w v (ρ ^ k) i)
      _ ≤ ρ ^ k * (ρ * v i) := mul_le_mul_of_nonneg_left (hstep i) (pow_nonneg hρ k)
      _ = ρ ^ (k + 1) * v i := by rw [pow_succ]; ring

theorem skel2D_cw_lower_pow {w v : Fin 6 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : 0 ≤ ρ)
    (hstep : ∀ i, ρ * v i ≤ skel2DQuotMul w v i) :
    ∀ (n : ℕ) (i : Fin 6), ρ ^ n * v i ≤ (skel2DQuotMul w)^[n] v i := by
  intro n
  induction n with
  | zero => intro i; simp
  | succ k ih =>
    intro i
    rw [Function.iterate_succ_apply']
    have hmono : skel2DQuotMul w (fun j => ρ ^ k * v j) i ≤
        skel2DQuotMul w ((skel2DQuotMul w)^[k] v) i := by
      unfold skel2DQuotMul
      refine mul_le_mul_of_nonneg_left ?_ (hw i)
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (ih j) (Nat.cast_nonneg _)
    calc ρ ^ (k + 1) * v i = ρ ^ k * (ρ * v i) := by rw [pow_succ]; ring
      _ ≤ ρ ^ k * skel2DQuotMul w v i := mul_le_mul_of_nonneg_left (hstep i) (pow_nonneg hρ k)
      _ = skel2DQuotMul w (fun j => ρ ^ k * v j) i := (skel2DQuotMul_scale w v (ρ ^ k) i).symm
      _ ≤ skel2DQuotMul w ((skel2DQuotMul w)^[k] v) i := hmono

end YM3DDecimation
