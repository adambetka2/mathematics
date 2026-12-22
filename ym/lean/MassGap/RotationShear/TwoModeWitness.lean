module

public import MassGap.RotationShear.CriticalWindow

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology Real
open Gromov.Quantum.Transfer
open YMMassGap.Bending YMMassGap.Response YMMassGap.Vacuum YMMassGap.Vacuum.Assembly
open scoped RealInnerProductSpace

namespace YMMassGap.RotationShear

def twoModeSpectrum (E₁ E₂ : ℝ) (h1 : 0 < E₁) (h12 : E₁ < E₂) : Spectrum where
  μ := Measure.dirac E₁ + Measure.dirac E₂
  edge := E₁
  cut := 0
  cut_nonneg := le_rfl
  nonneg := h1.le
  lower := by
    rw [ae_add_measure_iff]
    exact ⟨by simp, by simp [h12.le]⟩
  thick := by
    intro B hB
    simp only [FunLike.coe_add, Pi.add_apply, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_apply, Set.mem_Iic, hB.le, ↓reduceIte]
    exact add_pos_of_pos_of_nonneg zero_lt_one zero_le
  finite := by
    intro t _
    exact Integrable.add_measure (integrable_dirac (by finiteness))
      (integrable_dirac (by finiteness))

theorem twoModeSpectrum_D (E₁ E₂ : ℝ) (h1 : 0 < E₁) (h12 : E₁ < E₂) (t : ℝ) :
    (twoModeSpectrum E₁ E₂ h1 h12).D t = exp (-t * E₁) + exp (-t * E₂) := by
  unfold Spectrum.D twoModeSpectrum
  rw [integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
    integral_dirac, integral_dirac]

theorem twoModeSpectrum_N (E₁ E₂ : ℝ) (h1 : 0 < E₁) (h12 : E₁ < E₂) (t : ℝ) :
    (twoModeSpectrum E₁ E₂ h1 h12).N t = E₁ * exp (-t * E₁) + E₂ * exp (-t * E₂) := by
  unfold Spectrum.N twoModeSpectrum
  rw [integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
    integral_dirac, integral_dirac]

theorem twoModeSpectrum_second (E₁ E₂ : ℝ) (h1 : 0 < E₁) (h12 : E₁ < E₂) (t : ℝ) :
    second (twoModeSpectrum E₁ E₂ h1 h12) t = E₁ ^ 2 * exp (-t * E₁) + E₂ ^ 2 * exp (-t * E₂) := by
  unfold second twoModeSpectrum
  rw [integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
    integral_dirac, integral_dirac]
  ring

theorem twoModeSpectrum_pos_variance (E₁ E₂ : ℝ) (h1 : 0 < E₁) (h12 : E₁ < E₂) (t : ℝ) :
    (twoModeSpectrum E₁ E₂ h1 h12).M t ^ 2 <
      second (twoModeSpectrum E₁ E₂ h1 h12) t / (twoModeSpectrum E₁ E₂ h1 h12).D t := by
  unfold Spectrum.M
  rw [twoModeSpectrum_D, twoModeSpectrum_N, twoModeSpectrum_second]
  set e1 := exp (-t * E₁)
  set e2 := exp (-t * E₂)
  have he1 : 0 < e1 := exp_pos _
  have he2 : 0 < e2 := exp_pos _
  have hD : 0 < e1 + e2 := add_pos he1 he2
  rw [div_pow, div_lt_div_iff₀ (sq_pos_of_pos hD) hD]
  have hdiff : 0 < (E₂ - E₁) ^ 2 * e1 * e2 := by
    have hne : 0 < E₂ - E₁ := sub_pos.mpr h12
    positivity
  nlinarith [hdiff, hD]

def basis3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single i (1 : ℝ)

private lemma basis3_apply (i j : Fin 3) :
    (basis3 i) j = if j = i then 1 else 0 := by
  simp [basis3, EuclideanSpace.single]

def twoModeOp (E₁ E₂ h : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v =>
        (v 0) • basis3 0 + (exp (-h * E₁) * v 1) • basis3 1 + (exp (-h * E₂) * v 2) • basis3 2
      map_add' := fun v w => by
        ext i
        fin_cases i <;> simp [basis3_apply] <;> ring
      map_smul' := fun c v => by
        ext i
        fin_cases i <;> simp [basis3_apply] <;> ring }

private lemma twoModeOp_apply (E₁ E₂ h : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (twoModeOp E₁ E₂ h v) 0 = v 0 ∧
    (twoModeOp E₁ E₂ h v) 1 = exp (-h * E₁) * v 1 ∧
    (twoModeOp E₁ E₂ h v) 2 = exp (-h * E₂) * v 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [twoModeOp, basis3_apply]

private lemma inner_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

def twoModeState (E₁ E₂ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.sqrt (exp (-t * E₁) / (exp (-t * E₁) + exp (-t * E₂))) • basis3 1 +
  Real.sqrt (exp (-t * E₂) / (exp (-t * E₁) + exp (-t * E₂))) • basis3 2

private lemma twoModeState_apply (E₁ E₂ t : ℝ) :
    (twoModeState E₁ E₂ t) 0 = 0 ∧
    (twoModeState E₁ E₂ t) 1 = Real.sqrt (exp (-t * E₁) / (exp (-t * E₁) + exp (-t * E₂))) ∧
    (twoModeState E₁ E₂ t) 2 = Real.sqrt (exp (-t * E₂) / (exp (-t * E₁) + exp (-t * E₂))) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [twoModeState, basis3_apply]

private lemma twoModeOp_iter_apply (E₁ E₂ h : ℝ) (k : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    ((twoModeOp E₁ E₂ h)^[k] v) 0 = v 0 ∧
    ((twoModeOp E₁ E₂ h)^[k] v) 1 = exp (-h * E₁) ^ k * v 1 ∧
    ((twoModeOp E₁ E₂ h)^[k] v) 2 = exp (-h * E₂) ^ k * v 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hs := twoModeOp_apply E₁ E₂ h ((twoModeOp E₁ E₂ h)^[k] v)
    rw [hs.1, hs.2.1, hs.2.2, ih.1, ih.2.1, ih.2.2, pow_succ', pow_succ']
    exact ⟨rfl, by ring, by ring⟩

private lemma twoMode_moment_match (E₁ E₂ : ℝ) (h1 : 0 < E₁) (h12 : E₁ < E₂)
    (t h : ℝ) (k : ℕ) :
    Feedback.tilted (twoModeSpectrum E₁ E₂ h1 h12) t ((k : ℝ) * h) =
      ⟪twoModeState E₁ E₂ t, (twoModeOp E₁ E₂ h)^[k] (twoModeState E₁ E₂ t)⟫ := by
  unfold Feedback.tilted
  rw [twoModeSpectrum_D, twoModeSpectrum_D, inner_fin3]
  have hx := twoModeState_apply E₁ E₂ t
  have hit := twoModeOp_iter_apply E₁ E₂ h k (twoModeState E₁ E₂ t)
  rw [hit.1, hit.2.1, hit.2.2, hx.1, hx.2.1, hx.2.2]
  have hD : 0 < exp (-t * E₁) + exp (-t * E₂) := add_pos (exp_pos _) (exp_pos _)
  set w1 := exp (-t * E₁) / (exp (-t * E₁) + exp (-t * E₂))
  set w2 := exp (-t * E₂) / (exp (-t * E₁) + exp (-t * E₂))
  have hsq1 : Real.sqrt w1 * (exp (-h * E₁) ^ k * Real.sqrt w1) = exp (-h * E₁) ^ k * w1 := by
    rw [mul_left_comm, Real.mul_self_sqrt (by positivity)]
  have hsq2 : Real.sqrt w2 * (exp (-h * E₂) ^ k * Real.sqrt w2) = exp (-h * E₂) ^ k * w2 := by
    rw [mul_left_comm, Real.mul_self_sqrt (by positivity)]
  rw [zero_mul, zero_add, hsq1, hsq2]
  have e1 : exp (-(t + (k : ℝ) * h) * E₁) = exp (-h * E₁) ^ k * exp (-t * E₁) := by
    rw [← exp_natCast_mul, ← exp_add]; congr 1; ring
  have e2 : exp (-(t + (k : ℝ) * h) * E₂) = exp (-h * E₂) ^ k * exp (-t * E₂) := by
    rw [← exp_natCast_mul, ← exp_add]; congr 1; ring
  rw [e1, e2]
  dsimp only [w1, w2]
  field_simp [hD.ne']

def twoModeSemigroupPrediction (E₁ E₂ : ℝ) (h1 : 0 < E₁) (h12 : E₁ < E₂) (t : ℝ) :
    SemigroupPrediction (twoModeSpectrum E₁ E₂ h1 h12) t where
  H := EuclideanSpace ℝ (Fin 3)
  Ω := basis3 0
  x := twoModeState E₁ E₂ t
  unit := by
    have hD : 0 < exp (-t * E₁) + exp (-t * E₂) := add_pos (exp_pos _) (exp_pos _)
    have hsq : ‖twoModeState E₁ E₂ t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_fin3]
      have hx := twoModeState_apply E₁ E₂ t
      rw [hx.1, hx.2.1, hx.2.2, zero_mul, zero_add,
        Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]
      field_simp [hD.ne']
    have hnn : 0 ≤ ‖twoModeState E₁ E₂ t‖ := norm_nonneg _
    nlinarith
  U := twoModeOp E₁ E₂
  block := fun h hh => by
    have hE2 : 0 < E₂ := h1.trans h12
    have hle1 : exp (-h * E₁) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    have hle2 : exp (-h * E₂) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hsq : ‖basis3 0‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, inner_fin3]
        simp [basis3_apply]
      have hnn : 0 ≤ ‖basis3 0‖ := norm_nonneg _
      nlinarith
    · ext i; fin_cases i <;> simp [twoModeOp, basis3_apply]
    · intro u v
      rw [inner_fin3, inner_fin3]
      have hu := twoModeOp_apply E₁ E₂ h u
      have hv := twoModeOp_apply E₁ E₂ h v
      rw [hu.1, hu.2.1, hu.2.2, hv.1, hv.2.1, hv.2.2]
      ring
    · intro u
      rw [inner_fin3]
      have hu := twoModeOp_apply E₁ E₂ h u
      rw [hu.1, hu.2.1, hu.2.2]
      have h1nn : 0 ≤ exp (-h * E₁) := (exp_pos _).le
      have h2nn : 0 ≤ exp (-h * E₂) := (exp_pos _).le
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    · intro u
      rw [inner_fin3, ← real_inner_self_eq_norm_sq, inner_fin3]
      have hu := twoModeOp_apply E₁ E₂ h u
      rw [hu.1, hu.2.1, hu.2.2]
      nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
  single := fun h _ => by
    simpa using twoMode_moment_match E₁ E₂ h1 h12 t h 1
  twice := fun h _ => by
    simpa using twoMode_moment_match E₁ E₂ h1 h12 t h 2
  triple := fun h _ => by
    simpa using twoMode_moment_match E₁ E₂ h1 h12 t h 3
  quad := fun h _ => by
    simpa using twoMode_moment_match E₁ E₂ h1 h12 t h 4

theorem twoMode_semigroup_vs_adversarial_slope (E₁ E₂ : ℝ) (h1 : 0 < E₁) (h12 : E₁ < E₂)
    {t : ℝ} (ht : 0 < t) :
    let S := twoModeSpectrum E₁ E₂ h1 h12
    Tendsto (fun h => (S.M t - (twoModeSemigroupPrediction E₁ E₂ h1 h12 t).toPrediction.rate h) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun h => (S.M t - (adversarialPrediction S ht).rate h) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 ((second S t / S.D t - S.M t ^ 2) / 2)) ∧
    0 < (second S t / S.D t - S.M t ^ 2) / 2 := by
  dsimp only
  let S := twoModeSpectrum E₁ E₂ h1 h12
  refine ⟨?_, adversarialPrediction_slope S ht, ?_⟩
  · have hupper : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        (S.M t - (twoModeSemigroupPrediction E₁ E₂ h1 h12 t).toPrediction.rate h) / h ≤
          (h / 3) * (third S t / S.D t) + (h ^ 2 / 2) * (fourth S t / S.D t) := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hq := (twoModeSemigroupPrediction E₁ E₂ h1 h12 t).gap_upper_quadratic ht hh
      have hdiv := div_le_div_of_nonneg_right hq hh.le
      refine hdiv.trans (le_of_eq ?_)
      dsimp only [S]
      field_simp [hh.ne']
    have hlower : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        0 ≤ (S.M t - (twoModeSemigroupPrediction E₁ E₂ h1 h12 t).toPrediction.rate h) / h := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact div_nonneg (sub_nonneg.mpr
        ((twoModeSemigroupPrediction E₁ E₂ h1 h12 t).toPrediction.rate_le ht hh)) hh.le
    have hrhs : Tendsto (fun h : ℝ =>
        (h / 3) * (third S t / S.D t) + (h ^ 2 / 2) * (fourth S t / S.D t))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hid : Tendsto (fun h : ℝ => h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have h1 := (hid.div_const 3).mul_const (third S t / S.D t)
      have h2 := ((hid.pow 2).div_const 2).mul_const (fourth S t / S.D t)
      simpa using h1.add h2
    exact squeeze_zero' hlower hupper hrhs
  · linarith [twoModeSpectrum_pos_variance E₁ E₂ h1 h12 t]

end YMMassGap.RotationShear
