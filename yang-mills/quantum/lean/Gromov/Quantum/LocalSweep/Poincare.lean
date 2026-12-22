module

public import Gromov.Quantum.GaussianBridge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Real Set Filter
namespace Gromov.Quantum.LocalSweep

theorem tanh_half_eq (δ : ℝ) :
    Real.tanh (δ / 2) = (Real.exp δ - 1) / (Real.exp δ + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp (δ / 2) * Real.exp (δ / 2) = Real.exp δ := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(δ / 2)) * Real.exp (δ / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpos : Real.exp (δ / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hd1 : Real.exp (δ / 2) + Real.exp (-(δ / 2)) ≠ 0 := by positivity
  have hd2 : Real.exp δ + 1 ≠ 0 := by positivity
  field_simp [hd1, hd2]
  have h3 : (Real.exp (δ / 2) - Real.exp (-(δ / 2))) * Real.exp (δ / 2) = Real.exp δ - 1 := by
    rw [sub_mul, h1, h2]
  have h4 : (Real.exp (δ / 2) + Real.exp (-(δ / 2))) * Real.exp (δ / 2) = Real.exp δ + 1 := by
    rw [add_mul, h1, h2]
  apply mul_right_cancel₀ hpos
  linear_combination (Real.exp δ + 1) * h3 - (Real.exp δ - 1) * h4

theorem odds_bound_tanh {v x y δ : ℝ} (hd : 0 ≤ δ)
    (hx : 0 ≤ x) (hxv : x ≤ v) (hy : 0 ≤ y)
    (h : x * (v - y) ≤ Real.exp δ ^ 2 * (y * (v - x))) :
    x - y ≤ Real.tanh (δ / 2) * v := by
  have hv : 0 ≤ v := hx.trans hxv
  have hk : 1 ≤ Real.exp δ := Real.one_le_exp hd
  have hs : (v + (x - y)) ^ 2 ≤ (Real.exp δ * (v - (x - y))) ^ 2 := by
    have hsq := mul_le_mul_of_nonneg_right (one_le_pow₀ hk (n := 2)) (sq_nonneg (v - x - y))
    nlinarith only [h, hsq]
  have hl := le_of_sq_le_sq hs (mul_nonneg (Real.exp_pos δ).le (by linarith))
  rw [tanh_half_eq, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < Real.exp δ + 1)]
  linarith

section TVSharp

variable {U : Type*} [MeasurableSpace U] {μ : Measure U}

theorem tv_upper_tanh {p q f : U → ℝ} {v d : ℝ} (hd : 0 ≤ d)
    (hp : Integrable p μ) (hq : Integrable q μ)
    (np : ∀ u, 0 ≤ p u) (nq : ∀ u, 0 ≤ q u)
    (sp : ∫ u, p u ∂μ = 1) (hq1 : ∫ u, q u ∂μ = 1)
    (hosc : ∀ u u', p u * q u' ≤ Real.exp d * (p u' * q u))
    (fp : Integrable (fun u => f u * p u) μ) (fq : Integrable (fun u => f u * q u) μ)
    (hf : ∀ u, 0 ≤ f u) (hfv : ∀ u, f u ≤ v) :
    (∫ u, f u * p u ∂μ) - (∫ u, f u * q u ∂μ) ≤ Real.tanh (d / 4) * v := by
  let x := ∫ u, f u * p u ∂μ
  let y := ∫ u, f u * q u ∂μ
  have hx : 0 ≤ x := integral_nonneg fun u => mul_nonneg (hf u) (np u)
  have hy : 0 ≤ y := integral_nonneg fun u => mul_nonneg (hf u) (nq u)
  have hxv : x ≤ v := by
    have h := integral_mono fp (hp.const_mul v) (fun u => mul_le_mul_of_nonneg_right (hfv u) (np u))
    rwa [integral_const_mul, sp, mul_one] at h
  have hpoint (u : U) : p u * (v - y) ≤ Real.exp d * (q u * (v - x)) := by
    have hq_int : Integrable (fun u' => p u * ((v - f u') * q u')) μ := by
      have : (fun u' => p u * ((v - f u') * q u')) = fun u' => p u * (v * q u' - f u' * q u') := by
        funext u'; ring
      rw [this]; exact ((hq.const_mul v).sub fq).const_mul (p u)
    have hp_int : Integrable (fun u' => Real.exp d * (q u * ((v - f u') * p u'))) μ := by
      have : (fun u' => Real.exp d * (q u * ((v - f u') * p u'))) =
          fun u' => Real.exp d * (q u * (v * p u' - f u' * p u')) := by
        funext u'; ring
      rw [this]; exact (((hp.const_mul v).sub fp).const_mul (q u)).const_mul (Real.exp d)
    have hmono := integral_mono hq_int hp_int fun u' => by
      have hvf : 0 ≤ v - f u' := sub_nonneg.mpr (hfv u')
      have hmul := mul_le_mul_of_nonneg_left (hosc u u') hvf
      linarith only [hmul]
    rw [integral_const_mul, integral_const_mul, integral_const_mul] at hmono
    have hsub_q : (∫ u', (v - f u') * q u' ∂μ) = v - y := by
      have heq : (fun u' => (v - f u') * q u') = fun u' => v * q u' - f u' * q u' := by
        funext u'; ring
      rw [heq, integral_sub (hq.const_mul v) fq, integral_const_mul, hq1, mul_one]
    have hsub_p : (∫ u', (v - f u') * p u' ∂μ) = v - x := by
      have heq : (fun u' => (v - f u') * p u') = fun u' => v * p u' - f u' * p u' := by
        funext u'; ring
      rw [heq, integral_sub (hp.const_mul v) fp, integral_const_mul, sp, mul_one]
    rw [hsub_q, hsub_p] at hmono
    exact hmono
  have hodds : x * (v - y) ≤ Real.exp (d / 2) ^ 2 * (y * (v - x)) := by
    have hexp : Real.exp (d / 2) ^ 2 = Real.exp d := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [hexp]
    have hint1 : Integrable (fun u => f u * (p u * (v - y))) μ := by
      have : (fun u => f u * (p u * (v - y))) = fun u => (v - y) * (f u * p u) := by
        funext u; ring
      rw [this]; exact fp.const_mul (v - y)
    have hint2 : Integrable (fun u => f u * (Real.exp d * (q u * (v - x)))) μ := by
      have : (fun u => f u * (Real.exp d * (q u * (v - x)))) =
          fun u => (Real.exp d * (v - x)) * (f u * q u) := by
        funext u; ring
      rw [this]; exact fq.const_mul (Real.exp d * (v - x))
    have hmono := integral_mono hint1 hint2 fun u => mul_le_mul_of_nonneg_left (hpoint u) (hf u)
    have hlhs : (∫ u, f u * (p u * (v - y)) ∂μ) = x * (v - y) := by
      have : (fun u => f u * (p u * (v - y))) = fun u => (v - y) * (f u * p u) := by
        funext u; ring
      rw [this, integral_const_mul]; ring
    have hrhs : (∫ u, f u * (Real.exp d * (q u * (v - x))) ∂μ) = Real.exp d * (y * (v - x)) := by
      have : (fun u => f u * (Real.exp d * (q u * (v - x)))) =
          fun u => (Real.exp d * (v - x)) * (f u * q u) := by
        funext u; ring
      rw [this, integral_const_mul]; ring
    rw [hlhs, hrhs] at hmono
    exact hmono
  have ht := odds_bound_tanh (by linarith : 0 ≤ d / 2) hx hxv hy hodds
  simpa only [show d / 2 / 2 = d / 4 by ring] using ht

theorem tv_le_tanh_of_log_osc [Nonempty U] {p q f : U → ℝ} {v d : ℝ} (hd : 0 ≤ d)
    (hp : Integrable p μ) (hq : Integrable q μ)
    (np : ∀ u, 0 ≤ p u) (nq : ∀ u, 0 ≤ q u)
    (sp : ∫ u, p u ∂μ = 1) (sq : ∫ u, q u ∂μ = 1)
    (hosc : ∀ u u', p u * q u' ≤ Real.exp d * (p u' * q u))
    (fp : Integrable (fun u => f u * p u) μ) (fq : Integrable (fun u => f u * q u) μ)
    (osc : ∀ u u', |f u - f u'| ≤ v) :
    |(∫ u, f u * p u ∂μ) - (∫ u, f u * q u ∂μ)| ≤ Real.tanh (d / 4) * v := by
  let c := sInf (range f)
  have bd (u) : f u - v ≤ c :=
    le_csInf (range_nonempty f) (by rintro _ ⟨z, rfl⟩; linarith [(abs_le.mp (osc u z)).2])
  have low (u) : c ≤ f u := by
    refine csInf_le ⟨f u - v, ?_⟩ (mem_range_self u)
    rintro _ ⟨z, rfl⟩
    linarith [(abs_le.mp (osc u z)).2]
  let g := fun u => f u - c
  have g0 (u) : 0 ≤ g u := sub_nonneg.mpr (low u)
  have gv (u) : g u ≤ v := by dsimp [g]; linarith [bd u]
  have hsub (r : U → ℝ) : (fun u => g u * r u) = fun u => f u * r u - c * r u := by
    funext u; exact sub_mul _ _ _
  have gp : Integrable (fun u => g u * p u) μ := by rw [hsub]; exact fp.sub (hp.const_mul c)
  have gq : Integrable (fun u => g u * q u) μ := by rw [hsub]; exact fq.sub (hq.const_mul c)
  have hosc_symm : ∀ u u', q u * p u' ≤ Real.exp d * (q u' * p u) := fun u u' => by
    simpa only [mul_comm] using hosc u' u
  have h1 := tv_upper_tanh hd hp hq np nq sp sq hosc gp gq g0 gv
  have h2 := tv_upper_tanh hd hq hp nq np sq sp hosc_symm gq gp g0 gv
  rw [hsub, hsub, integral_sub fp (hp.const_mul c), integral_sub fq (hq.const_mul c),
    integral_const_mul, integral_const_mul, sp, sq] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tv_tanh_sharp {d : ℝ} (hd : 0 ≤ d) :
    let e := Real.exp (d / 2)
    let p : Bool → ℝ := fun b => if b then e / (1 + e) else 1 / (1 + e)
    let q : Bool → ℝ := fun b => if b then 1 / (1 + e) else e / (1 + e)
    let f : Bool → ℝ := fun b => if b then 1 else 0
    (∀ b, 0 ≤ p b) ∧ (∀ b, 0 ≤ q b) ∧
    (∑ b : Bool, p b = 1) ∧ (∑ b : Bool, q b = 1) ∧
    (∀ b₁ b₂ : Bool, p b₁ * q b₂ ≤ Real.exp d * (p b₂ * q b₁)) ∧
    |(∑ b : Bool, f b * p b) - (∑ b : Bool, f b * q b)| = Real.tanh (d / 4) := by
  dsimp only
  let e := Real.exp (d / 2)
  have he_pos : 0 < e := Real.exp_pos _
  have he_ge : 1 ≤ e := Real.one_le_exp (by linarith)
  have h1e : 0 < 1 + e := by positivity
  have he2 : e * e = Real.exp d := by dsimp only [e]; rw [← Real.exp_add]; ring_nf
  have h_ed : 1 ≤ Real.exp d := Real.one_le_exp hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b; cases b <;> positivity
  · intro b; cases b <;> positivity
  · simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    field_simp [h1e.ne']; ring
  · simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    field_simp [h1e.ne']
  · intro b₁ b₂
    cases b₁ <;> cases b₂
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnn : 0 ≤ (1 / (1 + e)) * (e / (1 + e)) := by positivity
      nlinarith
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change 1 / (1 + e) * (1 / (1 + e)) ≤ Real.exp d * (e / (1 + e) * (e / (1 + e)))
      rw [← he2]
      have he4 : 1 ≤ e ^ 4 := one_le_pow₀ he_ge (n := 4)
      field_simp [h1e.ne']; nlinarith
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have heq : e / (1 + e) * (e / (1 + e)) = Real.exp d * (1 / (1 + e) * (1 / (1 + e))) := by
        rw [← he2]; ring
      exact heq.le
    · simp only [↓reduceIte]
      have hnn : 0 ≤ (e / (1 + e)) * (1 / (1 + e)) := by positivity
      nlinarith
  · rw [Fintype.sum_bool, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, add_zero]
    have hdiff : e / (1 + e) - 1 / (1 + e) = (e - 1) / (e + 1) := by field_simp [h1e.ne']; ring
    rw [hdiff, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
    simpa only [show d / 2 / 2 = d / 4 by ring, e] using (tanh_half_eq (d / 2)).symm

end TVSharp

def s3Weight (d : ℕ) (k θ : ℝ) : ℝ :=
  Real.sin θ ^ d * Real.exp (k * Real.cos θ)

theorem s3Weight_nonneg {d : ℕ} {k θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    0 ≤ s3Weight d k θ := by
  unfold s3Weight
  exact mul_nonneg (pow_nonneg (Real.sin_nonneg_of_mem_Icc hθ) d) (Real.exp_pos _).le

theorem s3_ibp_square (d : ℕ) (k c : ℝ) {v v' : ℝ → ℝ}
    (hv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt v (v' θ) θ)
    (hvc : ContinuousOn v' (Set.uIcc (0 : ℝ) Real.pi)) :
    (∫ θ in (0 : ℝ)..Real.pi,
      (2 * c * k * Real.sin θ * v θ * v' θ +
        (((d : ℝ) + 1) * c * k * Real.cos θ - c * k ^ 2 * Real.sin θ ^ 2) * v θ ^ 2) *
        s3Weight d k θ) = 0 := by
  let F : ℝ → ℝ := fun θ => c * k * Real.sin θ ^ (d + 1) * Real.exp (k * Real.cos θ) * v θ ^ 2
  have hF_deriv (θ : ℝ) (hθ : θ ∈ Set.uIcc (0 : ℝ) Real.pi) :
      HasDerivAt F
        ((2 * c * k * Real.sin θ * v θ * v' θ +
          (((d : ℝ) + 1) * c * k * Real.cos θ - c * k ^ 2 * Real.sin θ ^ 2) * v θ ^ 2) *
          s3Weight d k θ) θ := by
    have hsin : HasDerivAt (fun t => Real.sin t ^ (d + 1))
        (((d + 1 : ℕ) : ℝ) * Real.sin θ ^ d * Real.cos θ) θ := by
      simpa using (Real.hasDerivAt_sin θ).fun_pow (d + 1)
    have hexp : HasDerivAt (fun t => Real.exp (k * Real.cos t))
        (Real.exp (k * Real.cos θ) * (k * (-Real.sin θ))) θ :=
      ((Real.hasDerivAt_cos θ).const_mul k).exp
    have hv2 : HasDerivAt (fun t => v t ^ 2) (2 * v θ ^ 1 * v' θ) θ :=
      (hv θ hθ).fun_pow 2
    have hprod := (((hsin.const_mul (c * k)).fun_mul hexp).fun_mul hv2)
    convert hprod using 1
    unfold s3Weight
    push_cast
    rw [pow_succ, pow_one]
    ring
  have hv_cont : ContinuousOn v (Set.uIcc (0 : ℝ) Real.pi) :=
    fun θ hθ => (hv θ hθ).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable
      (fun θ => (2 * c * k * Real.sin θ * v θ * v' θ +
        (((d : ℝ) + 1) * c * k * Real.cos θ - c * k ^ 2 * Real.sin θ ^ 2) * v θ ^ 2) *
        s3Weight d k θ) volume 0 Real.pi := by
    apply ContinuousOn.intervalIntegrable
    unfold s3Weight
    fun_prop (disch := assumption)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint
  have hF0 : F 0 = 0 := by simp [F]
  have hFpi : F Real.pi = 0 := by simp [F]
  rw [hFpi, hF0, sub_self] at hftc
  exact hftc

theorem s3_radial_poincare_four_thirds (k : ℝ) {w w' : ℝ → ℝ}
    (hw : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt w (w' θ) θ)
    (hwc : ContinuousOn w' (Set.uIcc (0 : ℝ) Real.pi)) :
    let v : ℝ → ℝ := fun θ => Real.sin θ * w θ
    let v' : ℝ → ℝ := fun θ => Real.cos θ * w θ + Real.sin θ * w' θ
    (4 / 3 * k) * (∫ θ in (0 : ℝ)..Real.pi, v θ ^ 2 * s3Weight 2 k θ) ≤
      ∫ θ in (0 : ℝ)..Real.pi,
        (v' θ ^ 2 + 2 * w θ ^ 2 + k * Real.cos θ * v θ ^ 2) * s3Weight 2 k θ := by
  dsimp only
  let v : ℝ → ℝ := fun θ => Real.sin θ * w θ
  let v' : ℝ → ℝ := fun θ => Real.cos θ * w θ + Real.sin θ * w' θ
  have hw_cont : ContinuousOn w (Set.uIcc (0 : ℝ) Real.pi) :=
    fun θ hθ => (hw θ hθ).continuousAt.continuousWithinAt
  have hv_deriv (θ : ℝ) (hθ : θ ∈ Set.uIcc (0 : ℝ) Real.pi) : HasDerivAt v (v' θ) θ :=
    (Real.hasDerivAt_sin θ).mul (hw θ hθ)
  have hvc : ContinuousOn v' (Set.uIcc (0 : ℝ) Real.pi) := by
    unfold v'; fun_prop (disch := assumption)
  have hv_cont : ContinuousOn v (Set.uIcc (0 : ℝ) Real.pi) :=
    fun θ hθ => (hv_deriv θ hθ).continuousAt.continuousWithinAt
  have hibp := s3_ibp_square 2 k (1 / 3) hv_deriv hvc
  have hint_lhs : IntervalIntegrable (fun θ => (4 / 3 * k) * (v θ ^ 2 * s3Weight 2 k θ)) volume 0 Real.pi := by
    apply ContinuousOn.intervalIntegrable; unfold s3Weight; fun_prop (disch := assumption)
  have hint_rhs : IntervalIntegrable
      (fun θ => (v' θ ^ 2 + 2 * w θ ^ 2 + k * Real.cos θ * v θ ^ 2) * s3Weight 2 k θ) volume 0 Real.pi := by
    apply ContinuousOn.intervalIntegrable; unfold s3Weight; fun_prop (disch := assumption)
  have hint_ibp : IntervalIntegrable
      (fun θ => (2 * (1 / 3) * k * Real.sin θ * v θ * v' θ +
        (((2 : ℕ) : ℝ) + 1) * (1 / 3) * k * Real.cos θ * v θ ^ 2 -
        (1 / 3) * k ^ 2 * Real.sin θ ^ 2 * v θ ^ 2) * s3Weight 2 k θ) volume 0 Real.pi := by
    apply ContinuousOn.intervalIntegrable; unfold s3Weight; fun_prop (disch := assumption)
  have hdiff_nonneg : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi,
      ((v' θ ^ 2 + 2 * w θ ^ 2 + k * Real.cos θ * v θ ^ 2) * s3Weight 2 k θ -
       (2 * (1 / 3) * k * Real.sin θ * v θ * v' θ +
         (((2 : ℕ) : ℝ) + 1) * (1 / 3) * k * Real.cos θ * v θ ^ 2 -
         (1 / 3) * k ^ 2 * Real.sin θ ^ 2 * v θ ^ 2) * s3Weight 2 k θ -
       (4 / 3 * k) * (v θ ^ 2 * s3Weight 2 k θ)) := by
    apply intervalIntegral.integral_nonneg Real.pi_pos.le
    intro θ hθ
    have hwt : 0 ≤ s3Weight 2 k θ := s3Weight_nonneg hθ
    have hid :
        (v' θ ^ 2 + 2 * w θ ^ 2 + k * Real.cos θ * v θ ^ 2) -
        (2 * (1 / 3) * k * Real.sin θ * v θ * v' θ +
          (((2 : ℕ) : ℝ) + 1) * (1 / 3) * k * Real.cos θ * v θ ^ 2 -
          (1 / 3) * k ^ 2 * Real.sin θ ^ 2 * v θ ^ 2) -
        (4 / 3 * k) * v θ ^ 2 =
        (v' θ - (1 / 3) * k * Real.sin θ * v θ) ^ 2 +
        (Real.sqrt 2 * w θ - (Real.sqrt 2 / 3) * k * Real.sin θ * v θ) ^ 2 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      dsimp only [v]
      push_cast
      nlinarith [hsq2]
    have hnn : 0 ≤ (v' θ - (1 / 3) * k * Real.sin θ * v θ) ^ 2 +
        (Real.sqrt 2 * w θ - (Real.sqrt 2 / 3) * k * Real.sin θ * v θ) ^ 2 := by positivity
    have hcomb :
        (v' θ ^ 2 + 2 * w θ ^ 2 + k * Real.cos θ * v θ ^ 2) * s3Weight 2 k θ -
        (2 * (1 / 3) * k * Real.sin θ * v θ * v' θ +
          (((2 : ℕ) : ℝ) + 1) * (1 / 3) * k * Real.cos θ * v θ ^ 2 -
          (1 / 3) * k ^ 2 * Real.sin θ ^ 2 * v θ ^ 2) * s3Weight 2 k θ -
        (4 / 3 * k) * (v θ ^ 2 * s3Weight 2 k θ) =
        ((v' θ - (1 / 3) * k * Real.sin θ * v θ) ^ 2 +
         (Real.sqrt 2 * w θ - (Real.sqrt 2 / 3) * k * Real.sin θ * v θ) ^ 2) * s3Weight 2 k θ := by
      rw [← hid]; ring
    rw [hcomb]
    exact mul_nonneg hnn hwt
  have hibp' : (∫ θ in (0 : ℝ)..Real.pi,
      (2 * (1 / 3) * k * Real.sin θ * v θ * v' θ +
        (((2 : ℕ) : ℝ) + 1) * (1 / 3) * k * Real.cos θ * v θ ^ 2 -
        (1 / 3) * k ^ 2 * Real.sin θ ^ 2 * v θ ^ 2) * s3Weight 2 k θ) = 0 := by
    have heq : (fun θ => (2 * (1 / 3) * k * Real.sin θ * v θ * v' θ +
        (((2 : ℕ) : ℝ) + 1) * (1 / 3) * k * Real.cos θ * v θ ^ 2 -
        (1 / 3) * k ^ 2 * Real.sin θ ^ 2 * v θ ^ 2) * s3Weight 2 k θ) =
        fun θ => (2 * (1 / 3) * k * Real.sin θ * v θ * v' θ +
          ((((2 : ℕ) : ℝ) + 1) * (1 / 3) * k * Real.cos θ -
            (1 / 3) * k ^ 2 * Real.sin θ ^ 2) * v θ ^ 2) * s3Weight 2 k θ := by
      funext θ; ring
    rw [heq]
    exact hibp
  rw [intervalIntegral.integral_sub (hint_rhs.sub hint_ibp) hint_lhs,
    intervalIntegral.integral_sub hint_rhs hint_ibp, hibp', sub_zero,
    intervalIntegral.integral_const_mul] at hdiff_nonneg
  linarith

theorem s3_poincare_three {b : ℝ} (hb0 : -1 ≤ b) (hb1 : b ≤ 4) (k : ℝ) {w w' : ℝ → ℝ}
    (hw : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt w (w' θ) θ)
    (hwc : ContinuousOn w' (Set.uIcc (0 : ℝ) Real.pi)) :
    let v : ℝ → ℝ := fun θ => Real.sin θ * w θ
    let v' : ℝ → ℝ := fun θ => Real.cos θ * w θ + Real.sin θ * w' θ
    3 * (∫ θ in (0 : ℝ)..Real.pi, v θ ^ 2 * s3Weight 2 k θ) ≤
      ∫ θ in (0 : ℝ)..Real.pi,
        (v' θ ^ 2 + 2 * w θ ^ 2 + b * k * Real.cos θ * v θ ^ 2) * s3Weight 2 k θ := by
  dsimp only
  let v : ℝ → ℝ := fun θ => Real.sin θ * w θ
  let v' : ℝ → ℝ := fun θ => Real.cos θ * w θ + Real.sin θ * w' θ
  have hw_cont : ContinuousOn w (Set.uIcc (0 : ℝ) Real.pi) :=
    fun θ hθ => (hw θ hθ).continuousAt.continuousWithinAt

  let G : ℝ → ℝ := fun θ => Real.sin θ ^ 3 * Real.cos θ * Real.exp (k * Real.cos θ) * w θ ^ 2
  have hG_deriv (θ : ℝ) (hθ : θ ∈ Set.uIcc (0 : ℝ) Real.pi) :
      HasDerivAt G
        ((2 * Real.sin θ * Real.cos θ * w θ * w' θ +
          (3 * Real.cos θ ^ 2 - Real.sin θ ^ 2 - k * Real.sin θ ^ 2 * Real.cos θ) * w θ ^ 2) *
          s3Weight 2 k θ) θ := by
    have hsin3 : HasDerivAt (fun t => Real.sin t ^ 3) (3 * Real.sin θ ^ 2 * Real.cos θ) θ := by
      simpa using (Real.hasDerivAt_sin θ).fun_pow 3
    have hcos : HasDerivAt Real.cos (-Real.sin θ) θ := Real.hasDerivAt_cos θ
    have hexp : HasDerivAt (fun t => Real.exp (k * Real.cos t))
        (Real.exp (k * Real.cos θ) * (k * (-Real.sin θ))) θ :=
      ((Real.hasDerivAt_cos θ).const_mul k).exp
    have hw2 : HasDerivAt (fun t => w t ^ 2) (2 * w θ ^ 1 * w' θ) θ := (hw θ hθ).fun_pow 2
    convert (((hsin3.fun_mul hcos).fun_mul hexp).fun_mul hw2) using 1
    unfold s3Weight
    rw [pow_one]
    ring
  have hG_int : IntervalIntegrable
      (fun θ => (2 * Real.sin θ * Real.cos θ * w θ * w' θ +
        (3 * Real.cos θ ^ 2 - Real.sin θ ^ 2 - k * Real.sin θ ^ 2 * Real.cos θ) * w θ ^ 2) *
        s3Weight 2 k θ) volume 0 Real.pi := by
    apply ContinuousOn.intervalIntegrable; unfold s3Weight; fun_prop (disch := assumption)
  have hG_zero : (∫ θ in (0 : ℝ)..Real.pi,
      (2 * Real.sin θ * Real.cos θ * w θ * w' θ +
        (3 * Real.cos θ ^ 2 - Real.sin θ ^ 2 - k * Real.sin θ ^ 2 * Real.cos θ) * w θ ^ 2) *
        s3Weight 2 k θ) = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hG_int
    have h0 : G 0 = 0 := by simp [G]
    have hpi : G Real.pi = 0 := by simp [G]
    rwa [hpi, h0, sub_self] at h

  let c : ℝ := (1 + b) / 5
  have hc0 : 0 ≤ c := by dsimp only [c]; linarith
  have hc1 : c ≤ 1 := by dsimp only [c]; linarith
  have hibp4 := s3_ibp_square 4 k c hw hwc
  have hint_ibp4 : IntervalIntegrable
      (fun θ => (2 * c * k * Real.sin θ * w θ * w' θ +
        (((4 : ℕ) : ℝ) + 1) * c * k * Real.cos θ * w θ ^ 2 -
        c * k ^ 2 * Real.sin θ ^ 2 * w θ ^ 2) * s3Weight 4 k θ) volume 0 Real.pi := by
    apply ContinuousOn.intervalIntegrable; unfold s3Weight; fun_prop (disch := assumption)
  have hibp4' : (∫ θ in (0 : ℝ)..Real.pi,
      (2 * c * k * Real.sin θ * w θ * w' θ +
        (((4 : ℕ) : ℝ) + 1) * c * k * Real.cos θ * w θ ^ 2 -
        c * k ^ 2 * Real.sin θ ^ 2 * w θ ^ 2) * s3Weight 4 k θ) = 0 := by
    have heq : (fun θ => (2 * c * k * Real.sin θ * w θ * w' θ +
        (((4 : ℕ) : ℝ) + 1) * c * k * Real.cos θ * w θ ^ 2 -
        c * k ^ 2 * Real.sin θ ^ 2 * w θ ^ 2) * s3Weight 4 k θ) =
        fun θ => (2 * c * k * Real.sin θ * w θ * w' θ +
          ((((4 : ℕ) : ℝ) + 1) * c * k * Real.cos θ -
            c * k ^ 2 * Real.sin θ ^ 2) * w θ ^ 2) * s3Weight 4 k θ := by
      funext θ; ring
    rw [heq]
    exact hibp4
  have hint_lhs : IntervalIntegrable (fun θ => 3 * (v θ ^ 2 * s3Weight 2 k θ)) volume 0 Real.pi := by
    apply ContinuousOn.intervalIntegrable; unfold v s3Weight; fun_prop (disch := assumption)
  have hint_rhs : IntervalIntegrable
      (fun θ => (v' θ ^ 2 + 2 * w θ ^ 2 + b * k * Real.cos θ * v θ ^ 2) * s3Weight 2 k θ) volume 0 Real.pi := by
    apply ContinuousOn.intervalIntegrable; unfold v v' s3Weight; fun_prop (disch := assumption)
  have hdiff_nn : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi,
      ((v' θ ^ 2 + 2 * w θ ^ 2 + b * k * Real.cos θ * v θ ^ 2) * s3Weight 2 k θ -
       (2 * Real.sin θ * Real.cos θ * w θ * w' θ +
         (3 * Real.cos θ ^ 2 - Real.sin θ ^ 2 - k * Real.sin θ ^ 2 * Real.cos θ) * w θ ^ 2) *
         s3Weight 2 k θ -
       (2 * c * k * Real.sin θ * w θ * w' θ +
         (((4 : ℕ) : ℝ) + 1) * c * k * Real.cos θ * w θ ^ 2 -
         c * k ^ 2 * Real.sin θ ^ 2 * w θ ^ 2) * s3Weight 4 k θ -
       3 * (v θ ^ 2 * s3Weight 2 k θ)) := by
    apply intervalIntegral.integral_nonneg Real.pi_pos.le
    intro θ hθ
    have hwt4 : 0 ≤ s3Weight 4 k θ := s3Weight_nonneg hθ
    have hpyth : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hcomb :
        (v' θ ^ 2 + 2 * w θ ^ 2 + b * k * Real.cos θ * v θ ^ 2) * s3Weight 2 k θ -
        (2 * Real.sin θ * Real.cos θ * w θ * w' θ +
          (3 * Real.cos θ ^ 2 - Real.sin θ ^ 2 - k * Real.sin θ ^ 2 * Real.cos θ) * w θ ^ 2) *
          s3Weight 2 k θ -
        (2 * c * k * Real.sin θ * w θ * w' θ +
          (((4 : ℕ) : ℝ) + 1) * c * k * Real.cos θ * w θ ^ 2 -
          c * k ^ 2 * Real.sin θ ^ 2 * w θ ^ 2) * s3Weight 4 k θ -
        3 * (v θ ^ 2 * s3Weight 2 k θ) =
        ((w' θ - c * k * Real.sin θ * w θ) ^ 2 +
          c * (1 - c) * k ^ 2 * Real.sin θ ^ 2 * w θ ^ 2) * s3Weight 4 k θ := by
      unfold v v' s3Weight
      have h5c : (((4 : ℕ) : ℝ) + 1) * c = 1 + b := by dsimp only [c]; push_cast; ring
      have hs4 : Real.sin θ ^ 4 = Real.sin θ ^ 2 * Real.sin θ ^ 2 := by ring
      have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
      rw [h5c, hs4]
      linear_combination -(2 * w θ ^ 2 * Real.sin θ ^ 2 * Real.exp (k * Real.cos θ)) * hcos2
    rw [hcomb]
    have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc1
    exact mul_nonneg (by positivity) hwt4
  rw [intervalIntegral.integral_sub ((hint_rhs.sub hG_int).sub hint_ibp4) hint_lhs,
    intervalIntegral.integral_sub (hint_rhs.sub hG_int) hint_ibp4,
    intervalIntegral.integral_sub hint_rhs hG_int, hG_zero, hibp4', sub_zero, sub_zero,
    intervalIntegral.integral_const_mul] at hdiff_nn
  linarith

theorem s3_angular_poincare_linear (k : ℝ) {w w' : ℝ → ℝ}
    (hw : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt w (w' θ) θ)
    (hwc : ContinuousOn w' (Set.uIcc (0 : ℝ) Real.pi)) :
    let v : ℝ → ℝ := fun θ => Real.sin θ * w θ
    let v' : ℝ → ℝ := fun θ => Real.cos θ * w θ + Real.sin θ * w' θ
    (k + 1 / 2) * (∫ θ in (0 : ℝ)..Real.pi, v θ ^ 2 * s3Weight 2 k θ) ≤
      ∫ θ in (0 : ℝ)..Real.pi, (v' θ ^ 2 + 2 * w θ ^ 2) * s3Weight 2 k θ := by
  dsimp only
  let v : ℝ → ℝ := fun θ => Real.sin θ * w θ
  let v' : ℝ → ℝ := fun θ => Real.cos θ * w θ + Real.sin θ * w' θ
  have hw_cont : ContinuousOn w (Set.uIcc (0 : ℝ) Real.pi) :=
    fun θ hθ => (hw θ hθ).continuousAt.continuousWithinAt
  have hv_deriv (θ : ℝ) (hθ : θ ∈ Set.uIcc (0 : ℝ) Real.pi) : HasDerivAt v (v' θ) θ :=
    (Real.hasDerivAt_sin θ).mul (hw θ hθ)
  let H : ℝ → ℝ := fun θ => Real.sin θ * Real.exp (k * Real.cos θ) * v θ ^ 2
  have hH_deriv (θ : ℝ) (hθ : θ ∈ Set.uIcc (0 : ℝ) Real.pi) :
      HasDerivAt H
        ((2 * w θ * v' θ + (Real.cos θ - k * Real.sin θ ^ 2) * w θ ^ 2) * s3Weight 2 k θ) θ := by
    have hsin : HasDerivAt Real.sin (Real.cos θ) θ := Real.hasDerivAt_sin θ
    have hexp : HasDerivAt (fun t => Real.exp (k * Real.cos t))
        (Real.exp (k * Real.cos θ) * (k * (-Real.sin θ))) θ :=
      ((Real.hasDerivAt_cos θ).const_mul k).exp
    have hv2 : HasDerivAt (fun t => v t ^ 2) (2 * v θ ^ 1 * v' θ) θ := (hv_deriv θ hθ).fun_pow 2
    convert ((hsin.fun_mul hexp).fun_mul hv2) using 1
    unfold v s3Weight
    rw [pow_one]
    ring
  have hH_int : IntervalIntegrable
      (fun θ => (2 * w θ * v' θ + (Real.cos θ - k * Real.sin θ ^ 2) * w θ ^ 2) *
        s3Weight 2 k θ) volume 0 Real.pi := by
    apply ContinuousOn.intervalIntegrable; unfold v' s3Weight; fun_prop (disch := assumption)
  have hH_zero : (∫ θ in (0 : ℝ)..Real.pi,
      (2 * w θ * v' θ + (Real.cos θ - k * Real.sin θ ^ 2) * w θ ^ 2) * s3Weight 2 k θ) = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hH_int
    have h0 : H 0 = 0 := by simp [H]
    have hpi : H Real.pi = 0 := by simp [H]
    rwa [hpi, h0, sub_self] at h
  have hint_lhs : IntervalIntegrable
      (fun θ => (k + 1 / 2) * (v θ ^ 2 * s3Weight 2 k θ)) volume 0 Real.pi := by
    apply ContinuousOn.intervalIntegrable; unfold v s3Weight; fun_prop (disch := assumption)
  have hint_rhs : IntervalIntegrable
      (fun θ => (v' θ ^ 2 + 2 * w θ ^ 2) * s3Weight 2 k θ) volume 0 Real.pi := by
    apply ContinuousOn.intervalIntegrable; unfold v' s3Weight; fun_prop (disch := assumption)
  have hdiff_nn : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi,
      ((v' θ ^ 2 + 2 * w θ ^ 2) * s3Weight 2 k θ -
       (2 * w θ * v' θ + (Real.cos θ - k * Real.sin θ ^ 2) * w θ ^ 2) * s3Weight 2 k θ -
       (k + 1 / 2) * (v θ ^ 2 * s3Weight 2 k θ)) := by
    apply intervalIntegral.integral_nonneg Real.pi_pos.le
    intro θ hθ
    have hwt : 0 ≤ s3Weight 2 k θ := s3Weight_nonneg hθ
    have hpyth : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hcomb :
        (v' θ ^ 2 + 2 * w θ ^ 2) * s3Weight 2 k θ -
        (2 * w θ * v' θ + (Real.cos θ - k * Real.sin θ ^ 2) * w θ ^ 2) * s3Weight 2 k θ -
        (k + 1 / 2) * (v θ ^ 2 * s3Weight 2 k θ) =
        ((v' θ - w θ) ^ 2 + ((1 - Real.cos θ) ^ 2 / 2) * w θ ^ 2) * s3Weight 2 k θ := by
      unfold v
      linear_combination -(1 / 2 * w θ ^ 2 * s3Weight 2 k θ) * hpyth
    rw [hcomb]
    exact mul_nonneg (by positivity) hwt
  rw [intervalIntegral.integral_sub (hint_rhs.sub hH_int) hint_lhs,
    intervalIntegral.integral_sub hint_rhs hH_int, hH_zero, sub_zero,
    intervalIntegral.integral_const_mul] at hdiff_nn
  linarith

theorem s3_one_link_gap (k : ℝ) {w w' : ℝ → ℝ}
    (hw : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt w (w' θ) θ)
    (hwc : ContinuousOn w' (Set.uIcc (0 : ℝ) Real.pi)) :
    let v : ℝ → ℝ := fun θ => Real.sin θ * w θ
    let v' : ℝ → ℝ := fun θ => Real.cos θ * w θ + Real.sin θ * w' θ
    let I : ℝ := ∫ θ in (0 : ℝ)..Real.pi, v θ ^ 2 * s3Weight 2 k θ
    max 3 (k + 1 / 2) * I ≤
      ∫ θ in (0 : ℝ)..Real.pi, (v' θ ^ 2 + 2 * w θ ^ 2) * s3Weight 2 k θ ∧
    max 3 (k + 1 / 2) * I ≤
      ∫ θ in (0 : ℝ)..Real.pi, (v' θ ^ 2 + 2 * w θ ^ 2 + k * Real.cos θ * v θ ^ 2) * s3Weight 2 k θ := by
  dsimp only
  let v : ℝ → ℝ := fun θ => Real.sin θ * w θ
  let I : ℝ := ∫ θ in (0 : ℝ)..Real.pi, v θ ^ 2 * s3Weight 2 k θ
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg Real.pi_pos.le fun θ hθ =>
    mul_nonneg (sq_nonneg _) (s3Weight_nonneg hθ)
  have hang3 := s3_poincare_three (b := 0) (by norm_num) (by norm_num) k hw hwc
  simp only [zero_mul, add_zero] at hang3
  have hang_lin := s3_angular_poincare_linear k hw hwc
  have hrad3 := s3_poincare_three (b := 1) (by norm_num) (by norm_num) k hw hwc
  simp only [one_mul] at hrad3
  have hrad43 := s3_radial_poincare_four_thirds k hw hwc
  constructor
  · rcases le_total 3 (k + 1 / 2) with h | h
    · rw [max_eq_right h]; exact hang_lin
    · rw [max_eq_left h]; exact hang3
  · rcases le_total 3 (k + 1 / 2) with h | h
    · rw [max_eq_right h]
      exact (mul_le_mul_of_nonneg_right (by linarith) hI_nn).trans hrad43
    · rw [max_eq_left h]; exact hrad3

end Gromov.Quantum.LocalSweep
