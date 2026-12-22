module

public import MassGap.Vacuum.Prediction
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Real Filter Topology MeasureTheory Gromov.Quantum.Transfer
open YMMassGap.ContinuumTarget YMMassGap.Bending YMMassGap.Response
open scoped RealInnerProductSpace

namespace YMMassGap.Vacuum.Assembly

def phi (z : ℝ) : ℝ :=
  z - 3 / 2 + 2 * exp (-z) - exp (-(2 * z)) / 2

theorem hasDerivAt_phi (z : ℝ) : HasDerivAt phi ((1 - exp (-z)) ^ 2) z := by
  have h1 : HasDerivAt (fun x : ℝ => x - 3 / 2) 1 z :=
    (hasDerivAt_id' z).sub_const (3 / 2 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => 2 * exp (-x)) (-2 * exp (-z)) z := by
    have he : HasDerivAt (fun x : ℝ => 2 * exp (-x)) (2 * (exp (-z) * -1)) z :=
      (((hasDerivAt_id' z).neg).exp).const_mul (2 : ℝ)
    exact he.congr_deriv (by ring)
  have h3 : HasDerivAt (fun x : ℝ => exp (-(2 * x)) / 2) (-exp (-(2 * z))) z := by
    have he : HasDerivAt (fun x : ℝ => exp (-(2 * x)) / 2)
        (exp (-(2 * z)) * -(2 * 1) / 2) z :=
      ((((hasDerivAt_id' z).const_mul (2 : ℝ)).neg).exp).div_const (2 : ℝ)
    exact he.congr_deriv (by ring)
  have h : HasDerivAt phi (1 + -2 * exp (-z) - -exp (-(2 * z))) z := (h1.add h2).sub h3
  have hexp : exp (-(2 * z)) = exp (-z) ^ 2 := by
    rw [sq, ← exp_add]; congr 1; ring
  exact h.congr_deriv (by rw [hexp]; ring)

theorem phi_zero : phi 0 = 0 := by
  simp [phi]; norm_num

theorem phi_lower {z : ℝ} (hz : 0 ≤ z) : z ^ 3 / (3 * (1 + z) ^ 2) ≤ phi z := by
  let f : ℝ → ℝ := fun x => phi x - x ^ 3 / (3 * (1 + x) ^ 2)
  have hf0 : f 0 = 0 := by simp [f, phi_zero]
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt f
      ((1 - exp (-x)) ^ 2 - x ^ 2 * (3 + x) / (3 * (1 + x) ^ 3)) x := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := hx
    have h1x : 0 < 1 + x := by linarith
    have hnum : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
      simpa using (hasDerivAt_pow 3 x)
    have hden : HasDerivAt (fun y : ℝ => 3 * (1 + y) ^ 2) (6 * (1 + x)) x := by
      have ha : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id' x).const_add 1
      have hb : HasDerivAt (fun y : ℝ => 3 * (1 + y) ^ 2)
          (3 * (↑(2 : ℕ) * (1 + x) ^ (2 - 1) * 1)) x := (ha.pow 2).const_mul (3 : ℝ)
      exact hb.congr_deriv (by norm_num; ring)
    have hq := hnum.div hden (by positivity)
    exact ((hasDerivAt_phi x).sub hq).congr_deriv (by field_simp [h1x.ne']; ring)
  have hnonneg : ∀ x ∈ Ici (0 : ℝ),
      0 ≤ (1 - exp (-x)) ^ 2 - x ^ 2 * (3 + x) / (3 * (1 + x) ^ 3) := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := hx
    have h1x : 0 < 1 + x := by linarith
    have hinv : exp (-x) ≤ (1 + x)⁻¹ := by
      have h1 : 1 + x ≤ exp x := by linarith [add_one_le_exp x]
      rw [exp_neg]
      exact inv_anti₀ h1x h1
    have hsub : x / (1 + x) ≤ 1 - exp (-x) := by
      have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [h1x.ne']; ring
      linarith
    have hsq : (x / (1 + x)) ^ 2 ≤ (1 - exp (-x)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsub 2
    have hdiff : x ^ 2 * (3 + x) / (3 * (1 + x) ^ 3) ≤ (x / (1 + x)) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg x, pow_nonneg hx0 3]
    linarith
  have hmono : MonotoneOn f (Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hderiv x (interior_subset hx)).deriv]
        exact hnonneg x (interior_subset hx))
  have hle := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hz hz
  rw [hf0] at hle
  dsimp [f] at hle
  linarith

theorem phi_upper {z : ℝ} (hz : 0 ≤ z) : phi z ≤ z ^ 3 / 3 := by
  let g : ℝ → ℝ := fun x => x ^ 3 / 3 - phi x
  have hg0 : g 0 = 0 := by simp [g, phi_zero]
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (x ^ 2 - (1 - exp (-x)) ^ 2) x := by
    intro x _
    have hp : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x :=
      ((hasDerivAt_pow 3 x).div_const (3 : ℝ)).congr_deriv (by ring)
    exact hp.sub (hasDerivAt_phi x)
  have hmono : MonotoneOn g (Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx0 : 0 ≤ x := interior_subset hx
        rw [(hderiv x hx0).deriv]
        have h1 : 0 ≤ 1 - exp (-x) := by
          linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hx0)]
        have h2 : 1 - exp (-x) ≤ x := by
          linarith [add_one_le_exp (-x)]
        nlinarith [pow_le_pow_left₀ h1 h2 2])
  have hle := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hz hz
  rw [hg0] at hle
  dsimp [g] at hle
  linarith

theorem phi_div_mono : MonotoneOn (fun z : ℝ => phi z / z) (Ioi (0 : ℝ)) := by
  have hnum_nonneg : ∀ z : ℝ, 0 ≤ z → 0 ≤ z * (1 - exp (-z)) ^ 2 - phi z := by
    let N : ℝ → ℝ := fun x => x * (1 - exp (-x)) ^ 2 - phi x
    have hN0 : N 0 = 0 := by simp [N, phi_zero]
    have hNd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt N (2 * x * exp (-x) * (1 - exp (-x))) x := by
      intro x _
      have he : HasDerivAt (fun y : ℝ => 1 - exp (-y)) (exp (-x)) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).neg.exp)).congr_deriv (by simp)
      have h1 : HasDerivAt (fun y : ℝ => y * (1 - exp (-y)) ^ 2)
          ((1 - exp (-x)) ^ 2 + 2 * x * (1 - exp (-x)) * exp (-x)) x :=
        ((hasDerivAt_id' x).mul (he.pow 2)).congr_deriv (by norm_num; ring)
      exact (h1.sub (hasDerivAt_phi x)).congr_deriv (by ring)
    have hmonoN : MonotoneOn N (Ici (0 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x hx => (hNd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hNd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have hx0 : 0 ≤ x := interior_subset hx
          rw [(hNd x hx0).deriv]
          have h1 : 0 ≤ 1 - exp (-x) := by linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hx0)]
          positivity)
    intro z hz
    have hle := hmonoN (show (0 : ℝ) ∈ Ici 0 from le_rfl) hz hz
    rwa [hN0] at hle
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun z : ℝ => phi z / z) ((x * (1 - exp (-x)) ^ 2 - phi x) / x ^ 2) x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    exact ((hasDerivAt_phi x).div (hasDerivAt_id' x) hx0.ne').congr_deriv (by ring)
  exact monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hx0 : (0 : ℝ) < x := interior_subset hx
      rw [(hderiv x hx0).deriv]
      exact div_nonneg (hnum_nonneg x hx0.le) (sq_nonneg x))

theorem exp_quad_upper {z : ℝ} (hz : 0 ≤ z) : z - (1 - exp (-z)) ≤ z ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x => x ^ 2 / 2 - x + 1 - exp (-x)
  have hg0 : g 0 = 0 := by simp [g]
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (x - 1 + exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2 - y + 1) (x - 1) x :=
      ((((hasDerivAt_pow 2 x).div_const (2 : ℝ)).sub (hasDerivAt_id' x)).add_const
        (1 : ℝ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ => exp (-y)) (-exp (-x)) x :=
      ((hasDerivAt_id' x).neg.exp).congr_deriv (by simp)
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn g (Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx0 : 0 ≤ x := interior_subset hx
        rw [(hd x hx0).deriv]
        linarith [add_one_le_exp (-x)])
  have hle := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hz hz
  rw [hg0] at hle
  dsimp [g] at hle
  linarith

theorem exp_cubic_lower {z : ℝ} (hz : 0 ≤ z) :
    z ^ 2 / 2 - z ^ 3 / 6 ≤ z - (1 - exp (-z)) := by
  let g : ℝ → ℝ := fun x => x - 1 + exp (-x) - x ^ 2 / 2 + x ^ 3 / 6
  have hg0 : g 0 = 0 := by simp [g]
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (x ^ 2 / 2 - x + 1 - exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id' x).sub_const 1
    have h2 : HasDerivAt (fun y : ℝ => exp (-y)) (-exp (-x)) x :=
      ((hasDerivAt_id' x).neg.exp).congr_deriv (by simp)
    have h3 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x :=
      ((hasDerivAt_pow 2 x).div_const (2 : ℝ)).congr_deriv (by ring)
    have h4 : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (x ^ 2 / 2) x :=
      ((hasDerivAt_pow 3 x).div_const (6 : ℝ)).congr_deriv (by ring)
    exact (((h1.add h2).sub h3).add h4).congr_deriv (by ring)
  have hmono : MonotoneOn g (Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx0 : 0 ≤ x := interior_subset hx
        rw [(hd x hx0).deriv]
        linarith [exp_quad_upper hx0])
  have hle := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hz hz
  rw [hg0] at hle
  dsimp [g] at hle
  linarith

def third (S : Spectrum) (t : ℝ) : ℝ :=
  ∫ E, E * (E * (E * exp (-t * E))) ∂S.μ

private lemma cube_mul_exp_le {c E : ℝ} (hc : 0 < c) (hE : 0 ≤ E) :
    E ^ 3 * exp (-c * E) ≤ (3 / (exp 1 * c)) ^ 3 := by
  have hu : 0 ≤ c * E / 3 := by positivity
  have h1 : c * E / 3 ≤ exp (c * E / 3 - 1) := by
    linarith [add_one_le_exp (c * E / 3 - 1)]
  have h2 : (c * E / 3) ^ 3 ≤ exp (c * E / 3 - 1) ^ 3 :=
    pow_le_pow_left₀ hu h1 3
  have hexp : exp (c * E / 3 - 1) ^ 3 = exp (c * E) / exp 1 ^ 3 := by
    rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_sub]
    congr 1; norm_num; ring
  rw [hexp] at h2
  have h3 : (c * E / 3) ^ 3 * exp (-c * E) ≤ (exp (c * E) / exp 1 ^ 3) * exp (-c * E) :=
    mul_le_mul_of_nonneg_right h2 (exp_pos _).le
  have hcancel : (exp (c * E) / exp 1 ^ 3) * exp (-c * E) = 1 / exp 1 ^ 3 := by
    rw [div_mul_eq_mul_div, ← exp_add, show c * E + -c * E = 0 by ring, exp_zero]
  rw [hcancel] at h3
  have hc3 : 0 < (c / 3) ^ 3 := by positivity
  have hrew : E ^ 3 * exp (-c * E) = ((c * E / 3) ^ 3 * exp (-c * E)) / (c / 3) ^ 3 := by
    field_simp [hc.ne']
  rw [hrew]
  calc
    ((c * E / 3) ^ 3 * exp (-c * E)) / (c / 3) ^ 3
        ≤ (1 / exp 1 ^ 3) / (c / 3) ^ 3 := div_le_div_of_nonneg_right h3 hc3.le
    _ = (3 / (exp 1 * c)) ^ 3 := by
      have he1 : exp 1 ≠ 0 := (exp_pos 1).ne'
      field_simp [hc.ne', he1]

theorem third_integrable (S : Spectrum) {t : ℝ} (ht : S.cut < t) :
    Integrable (fun E => E * (E * (E * exp (-t * E)))) S.μ := by
  obtain ⟨a, ha, hat⟩ := exists_between ht
  have hc : 0 < t - a := sub_pos.mpr hat
  refine ((S.finite a ha).const_mul ((3 / (exp 1 * (t - a))) ^ 3)).mono'
    (by fun_prop : Continuous (fun E : ℝ => E * (E * (E * exp (-t * E))))).aestronglyMeasurable ?_
  filter_upwards [S.lower] with E hE
  have hE0 : 0 ≤ E := S.nonneg.trans hE
  rw [Real.norm_of_nonneg (by positivity)]
  have hbound := cube_mul_exp_le hc hE0
  have heq : E * (E * (E * exp (-t * E))) = (E ^ 3 * exp (-(t - a) * E)) * exp (-a * E) := by
    rw [mul_assoc, ← exp_add]
    have hpow : E * (E * (E * exp (-t * E))) = E ^ 3 * exp (-t * E) := by ring
    rw [hpow]; congr 2; ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right hbound (exp_pos _).le

theorem third_nonneg (S : Spectrum) {t : ℝ} : 0 ≤ third S t := by
  unfold third
  refine integral_nonneg_of_ae ?_
  filter_upwards [S.lower] with E hE
  have hE0 : 0 ≤ E := S.nonneg.trans hE
  positivity

theorem third_le (S : Spectrum) {a t : ℝ} (ha : S.cut < a) (hat : a < t) :
    third S t ≤ (3 / (exp 1 * (t - a))) ^ 3 * S.D a := by
  have hc : 0 < t - a := sub_pos.mpr hat
  unfold third Spectrum.D
  rw [← integral_const_mul]
  refine integral_mono_ae (third_integrable S (ha.trans hat))
    ((S.finite a ha).const_mul _) ?_
  filter_upwards [S.lower] with E hE
  have hE0 : 0 ≤ E := S.nonneg.trans hE
  have heq : E * (E * (E * exp (-t * E))) = (E ^ 3 * exp (-(t - a) * E)) * exp (-a * E) := by
    rw [mul_assoc, ← exp_add]
    have hpow : E * (E * (E * exp (-t * E))) = E ^ 3 * exp (-t * E) := by ring
    rw [hpow]; congr 2; ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (cube_mul_exp_le hc hE0) (exp_pos _).le

theorem third_half_le (S : Spectrum) {t : ℝ} (ht : S.cut < t / 2) (ht0 : 0 < t) :
    third S t / S.D t ≤ (6 / (exp 1 * t)) ^ 3 * (S.D (t / 2) / S.D t) := by
  have h1 := third_le S ht (show t / 2 < t by linarith)
  have hd : 0 < S.D t := S.pos (by linarith)
  have hrew : (3 / (exp 1 * (t - t / 2))) ^ 3 = (6 / (exp 1 * t)) ^ 3 := by
    congr 1; field_simp [ht0.ne', (exp_pos 1).ne']; ring
  rw [hrew] at h1
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h1 hd.le

theorem third_ratio_eventually_bdd {A : ℕ → Spectrum} {S : Spectrum}
    (R : Refinement A S) {t : ℝ} (ht : S.cut < t) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, third (A n) t / (A n).D t ≤ B := by
  obtain ⟨a, ha, hat⟩ := exists_between ht
  let C : ℝ := (3 / (exp 1 * (t - a))) ^ 3
  have hC : 0 < C := by
    have : 0 < t - a := sub_pos.mpr hat
    positivity
  have hlim : Tendsto (fun n => (A n).D a / (A n).D t) atTop (𝓝 (S.D a / S.D t)) :=
    (R.corr a ha).div (R.corr t ht) (S.pos ht).ne'
  refine ⟨C * (S.D a / S.D t + 1), by
    have hda : 0 < S.D a := S.pos ha
    have hdt : 0 < S.D t := S.pos ht
    positivity, ?_⟩
  filter_upwards [hlim.eventually_lt_const (lt_add_one (S.D a / S.D t))] with n hn
  have hna : (A n).cut < a := (R.cut n).trans_lt ha
  have hnt : (A n).cut < t := (R.cut n).trans_lt ht
  have hle := third_le (A n) hna hat
  have hdt : 0 < (A n).D t := (A n).pos hnt
  calc
    third (A n) t / (A n).D t
        ≤ C * (A n).D a / (A n).D t := div_le_div_of_nonneg_right hle hdt.le
    _ = C * ((A n).D a / (A n).D t) := by rw [mul_div_assoc]
    _ ≤ C * (S.D a / S.D t + 1) := mul_le_mul_of_nonneg_left hn.le hC.le

theorem second_pos_of_excited (S : Spectrum) (live : S.Excited) {t : ℝ} (ht : S.cut < t) :
    0 < second S t := by
  have h := (Crossing.weightedLaw S live).moment_pos
    ((withDensity_absolutelyContinuous _ _).ae_le live) ht
  have heq : (Crossing.weightedLaw S live).N t = second S t := by
    unfold Spectrum.N second
    rw [Crossing.weighted_integral live]
  rwa [heq] at h

theorem second_nonneg (S : Spectrum) {t : ℝ} : 0 ≤ second S t := by
  unfold second
  refine integral_nonneg_of_ae ?_
  filter_upwards [S.lower] with E hE
  have hE0 : 0 ≤ E := S.nonneg.trans hE
  positivity

theorem Prediction.rate_le_trial {S : Spectrum} {t h : ℝ} (P : Prediction S t) (hh : 0 < h) :
    P.rate h ≤ Feedback.trial S t h / h := by
  have he := upper (P.block h hh) (P.optimal hh)
  rw [P.unit, one_pow, mul_one, ← P.single h hh, ← P.twice h hh] at he
  exact div_le_div_of_nonneg_right he hh.le

private lemma lin_defect_integral (S : Spectrum) {t h : ℝ} (ht : S.cut < t) (hh : 0 < h) :
    Integrable (fun E => (h * E - (1 - exp (-(h * E)))) * exp (-t * E)) S.μ ∧
    h * S.N t - (S.D t - S.D (t + h)) =
      ∫ E, (h * E - (1 - exp (-(h * E)))) * exp (-t * E) ∂S.μ := by
  have h0 := S.finite t ht
  have h1 := S.finite (t + h) (by linarith)
  have h01 : Integrable (fun E => exp (-t * E) - exp (-(t + h) * E)) S.μ := h0.sub h1
  have hfull : Integrable (fun E => h * (E * exp (-t * E)) -
      (exp (-t * E) - exp (-(t + h) * E))) S.μ := ((S.moment ht).const_mul h).sub h01
  have heq : (fun E => (h * E - (1 - exp (-(h * E)))) * exp (-t * E)) =
      fun E => h * (E * exp (-t * E)) - (exp (-t * E) - exp (-(t + h) * E)) := by
    ext E
    have e1 : exp (-(t + h) * E) = exp (-(h * E)) * exp (-t * E) := by
      rw [← exp_add]; congr 1; ring
    rw [e1]; ring
  refine ⟨heq ▸ hfull, ?_⟩
  rw [heq, integral_sub ((S.moment ht).const_mul h) h01, integral_sub h0 h1, integral_const_mul]
  rfl

private lemma lin_defect_lower (S : Spectrum) {t h : ℝ} (ht : S.cut < t) (hh : 0 < h) :
    (h ^ 2 / 2) * second S t - (h ^ 3 / 6) * third S t ≤
      h * S.N t - (S.D t - S.D (t + h)) := by
  obtain ⟨hint, heq⟩ := lin_defect_integral S ht hh
  rw [heq]
  have hlhs_int : Integrable (fun E => (h ^ 2 / 2) * (E * (E * exp (-t * E))) -
      (h ^ 3 / 6) * (E * (E * (E * exp (-t * E))))) S.μ :=
    ((second_deriv S ht).1.const_mul (h ^ 2 / 2)).sub ((third_integrable S ht).const_mul (h ^ 3 / 6))
  have hlhs_eq : (h ^ 2 / 2) * second S t - (h ^ 3 / 6) * third S t =
      ∫ E, ((h ^ 2 / 2) * (E * (E * exp (-t * E))) -
        (h ^ 3 / 6) * (E * (E * (E * exp (-t * E))))) ∂S.μ := by
    rw [integral_sub ((second_deriv S ht).1.const_mul (h ^ 2 / 2))
        ((third_integrable S ht).const_mul (h ^ 3 / 6)),
      integral_const_mul, integral_const_mul]
    rfl
  rw [hlhs_eq]
  refine integral_mono_ae hlhs_int hint ?_
  filter_upwards [S.lower] with E hE
  have hE0 : 0 ≤ E := S.nonneg.trans hE
  have hm := mul_le_mul_of_nonneg_right (exp_cubic_lower (mul_nonneg hh.le hE0))
    (exp_pos (-t * E)).le
  refine le_trans (le_of_eq ?_) hm
  ring

private lemma lin_defect_upper (S : Spectrum) {t h : ℝ} (ht : S.cut < t) (hh : 0 < h) :
    h * S.N t - (S.D t - S.D (t + h)) ≤ (h ^ 2 / 2) * second S t := by
  obtain ⟨hint, heq⟩ := lin_defect_integral S ht hh
  rw [heq]
  change _ ≤ (h ^ 2 / 2) * ∫ E, E * (E * exp (-t * E)) ∂S.μ
  rw [← integral_const_mul]
  refine integral_mono_ae hint ((second_deriv S ht).1.const_mul (h ^ 2 / 2)) ?_
  filter_upwards [S.lower] with E hE
  have hE0 : 0 ≤ E := S.nonneg.trans hE
  have hm := mul_le_mul_of_nonneg_right (exp_quad_upper (mul_nonneg hh.le hE0))
    (exp_pos (-t * E)).le
  refine hm.trans (le_of_eq ?_)
  ring

theorem Prediction.gap_lower {S : Spectrum} {t h : ℝ} (P : Prediction S t)
    (ht : S.cut < t) (hh : 0 < h) (hM : 0 < S.M t) :
    h ^ 2 * (second S t / S.D t) ^ 2 /
      (3 * (S.M t + 2 * h * (second S t / S.D t) + h ^ 2 * (third S t / S.D t))) ≤
      S.M t - P.rate h := by
  have hD : 0 < S.D t := S.pos ht
  have hN : 0 < S.N t := by
    rw [← S.mul_mean ht]; exact mul_pos hM hD
  have h0 := S.finite t ht
  have h1 := S.finite (t + h) (by linarith)
  have h2 := S.finite (t + 2 * h) (by linarith)
  have hi1 : Integrable (fun E => h * (E * exp (-t * E)) - (3 / 2 : ℝ) * exp (-t * E)) S.μ :=
    ((S.moment ht).const_mul h).sub (h0.const_mul (3 / 2 : ℝ))
  have hi2 : Integrable (fun E => (h * (E * exp (-t * E)) - (3 / 2 : ℝ) * exp (-t * E)) +
      2 * exp (-(t + h) * E)) S.μ := hi1.add (h1.const_mul (2 : ℝ))
  have hphi_eq_fun : (fun E => phi (h * E) * exp (-t * E)) =
      fun E => ((h * (E * exp (-t * E)) - (3 / 2 : ℝ) * exp (-t * E)) +
        2 * exp (-(t + h) * E)) - (1 / 2 : ℝ) * exp (-(t + 2 * h) * E) := by
    ext E
    have e1 : exp (-(t + h) * E) = exp (-(h * E)) * exp (-t * E) := by
      rw [← exp_add]; congr 1; ring
    have e2 : exp (-(t + 2 * h) * E) = exp (-(2 * (h * E))) * exp (-t * E) := by
      rw [← exp_add]; congr 1; ring
    simp only [phi, e1, e2]; ring
  have hphi_int : Integrable (fun E => phi (h * E) * exp (-t * E)) S.μ := by
    rw [hphi_eq_fun]; exact hi2.sub (h2.const_mul (1 / 2 : ℝ))
  have hphi_eq : ∫ E, phi (h * E) * exp (-t * E) ∂S.μ =
      h * S.N t - (3 / 2 * S.D t - 2 * S.D (t + h) + S.D (t + 2 * h) / 2) := by
    rw [hphi_eq_fun, integral_sub hi2 (h2.const_mul (1 / 2 : ℝ)),
      integral_add hi1 (h1.const_mul (2 : ℝ)),
      integral_sub ((S.moment ht).const_mul h) (h0.const_mul (3 / 2 : ℝ)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    unfold Spectrum.D Spectrum.N
    ring
  let fw : ℝ → ℝ := fun E => (E ^ 3 / (1 + h * E) ^ 2) * exp (-t * E)
  let fu : ℝ → ℝ := fun E => E * (1 + h * E) ^ 2 * exp (-t * E)
  have hfw_meas : Measurable fw := by unfold fw; fun_prop
  have hfw_int : Integrable fw S.μ := by
    refine (third_integrable S ht).mono' hfw_meas.aestronglyMeasurable ?_
    filter_upwards [S.lower] with E hE
    have hE0 : 0 ≤ E := S.nonneg.trans hE
    have h1h : 1 ≤ (1 + h * E) ^ 2 := by nlinarith [mul_nonneg hh.le hE0]
    rw [Real.norm_of_nonneg (by unfold fw; positivity)]
    have hdiv : E ^ 3 / (1 + h * E) ^ 2 ≤ E ^ 3 := div_le_self (by positivity) h1h
    have hmul := mul_le_mul_of_nonneg_right hdiv (exp_pos (-t * E)).le
    have heq : E ^ 3 * exp (-t * E) = E * (E * (E * exp (-t * E))) := by ring
    simpa only [fw, heq] using hmul
  have hfu_i1 : Integrable (fun E => E * exp (-t * E) +
      (2 * h) * (E * (E * exp (-t * E)))) S.μ :=
    (S.moment ht).add ((second_deriv S ht).1.const_mul (2 * h))
  have hfu_eq_fun : fu = fun E => (E * exp (-t * E) + (2 * h) * (E * (E * exp (-t * E)))) +
      h ^ 2 * (E * (E * (E * exp (-t * E)))) := by
    ext E; unfold fu; ring
  have hfu_int : Integrable fu S.μ := by
    rw [hfu_eq_fun]; exact hfu_i1.add ((third_integrable S ht).const_mul (h ^ 2))
  have hIu_eq : ∫ E, fu E ∂S.μ = S.N t + 2 * h * second S t + h ^ 2 * third S t := by
    rw [hfu_eq_fun, integral_add hfu_i1 ((third_integrable S ht).const_mul (h ^ 2)),
      integral_add (S.moment ht) ((second_deriv S ht).1.const_mul (2 * h)),
      integral_const_mul, integral_const_mul]
    rfl
  let Iw : ℝ := ∫ E, fw E ∂S.μ
  let I2 : ℝ := second S t
  let Iu : ℝ := ∫ E, fu E ∂S.μ
  have hIu_pos : 0 < Iu := by
    have hI2nn : 0 ≤ second S t := second_nonneg S
    have hI3nn : 0 ≤ third S t := third_nonneg S
    change 0 < ∫ E, fu E ∂S.μ
    rw [hIu_eq]
    nlinarith [mul_nonneg hh.le hI2nn, mul_nonneg (sq_nonneg h) hI3nn]
  have hcs_i1 : Integrable (fun E => Iu ^ 2 * fw E -
      (2 * Iu * I2) * (E * (E * exp (-t * E)))) S.μ :=
    (hfw_int.const_mul (Iu ^ 2)).sub ((second_deriv S ht).1.const_mul (2 * Iu * I2))
  have hcs_nonneg : 0 ≤ Iu ^ 2 * Iw - 2 * Iu * I2 ^ 2 + I2 ^ 2 * Iu := by
    have hnn : 0 ≤ ∫ E, ((Iu ^ 2 * fw E - (2 * Iu * I2) * (E * (E * exp (-t * E)))) +
        I2 ^ 2 * fu E) ∂S.μ := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [S.lower] with E hE
      have hE0 : 0 ≤ E := S.nonneg.trans hE
      have h1h : 0 < 1 + h * E := by nlinarith [mul_nonneg hh.le hE0]
      have hid : Iu ^ 2 * fw E - (2 * Iu * I2) * (E * (E * exp (-t * E))) + I2 ^ 2 * fu E =
          E * exp (-t * E) * (Iu * (E / (1 + h * E)) - I2 * (1 + h * E)) ^ 2 := by
        unfold fw fu
        field_simp [h1h.ne']
        ring
      rw [hid]
      positivity
    rw [integral_add hcs_i1 (hfu_int.const_mul (I2 ^ 2)),
      integral_sub (hfw_int.const_mul (Iu ^ 2)) ((second_deriv S ht).1.const_mul (2 * Iu * I2)),
      integral_const_mul, integral_const_mul, integral_const_mul] at hnn
    change 0 ≤ Iu ^ 2 * Iw - (2 * Iu * I2) * I2 + I2 ^ 2 * Iu at hnn
    linarith
  have hIw_ge : I2 ^ 2 / Iu ≤ Iw := by
    rw [div_le_iff₀ hIu_pos]
    nlinarith [hcs_nonneg, hIu_pos]
  have hphi_ge : (h ^ 3 / 3) * Iw ≤ ∫ E, phi (h * E) * exp (-t * E) ∂S.μ := by
    change (h ^ 3 / 3) * (∫ E, fw E ∂S.μ) ≤ _
    rw [← integral_const_mul]
    refine integral_mono_ae (hfw_int.const_mul (h ^ 3 / 3)) hphi_int ?_
    filter_upwards [S.lower] with E hE
    have hE0 : 0 ≤ E := S.nonneg.trans hE
    have hp := phi_lower (mul_nonneg hh.le hE0)
    have hmul := mul_le_mul_of_nonneg_right hp (exp_pos (-t * E)).le
    refine le_trans (le_of_eq ?_) hmul
    unfold fw
    have h1h : 1 + h * E ≠ 0 := by linarith [mul_nonneg hh.le hE0]
    field_simp [h1h]
  have htrial_gap : h ^ 2 * (second S t / S.D t) ^ 2 /
      (3 * (S.M t + 2 * h * (second S t / S.D t) + h ^ 2 * (third S t / S.D t))) ≤
      S.M t - Feedback.trial S t h / h := by
    have hstep1 : (h ^ 3 / 3) * (I2 ^ 2 / Iu) ≤
        h * S.N t - (3 / 2 * S.D t - 2 * S.D (t + h) + S.D (t + 2 * h) / 2) := by
      rw [← hphi_eq]
      exact (mul_le_mul_of_nonneg_left hIw_ge (by positivity)).trans hphi_ge
    have hstep2 := div_le_div_of_nonneg_right hstep1 (mul_pos hh hD).le
    have hIu_div : Iu / S.D t =
        S.M t + 2 * h * (second S t / S.D t) + h ^ 2 * (third S t / S.D t) := by
      change (∫ E, fu E ∂S.μ) / S.D t = _
      rw [hIu_eq, Spectrum.M]
      field_simp [hD.ne']
    have hden_pos : 0 < S.M t + 2 * h * (second S t / S.D t) + h ^ 2 * (third S t / S.D t) := by
      rw [← hIu_div]; exact div_pos hIu_pos hD
    have hlhs : (h ^ 3 / 3) * (I2 ^ 2 / Iu) / (h * S.D t) =
        h ^ 2 * (second S t / S.D t) ^ 2 /
          (3 * (S.M t + 2 * h * (second S t / S.D t) + h ^ 2 * (third S t / S.D t))) := by
      rw [← hIu_div]
      change (h ^ 3 / 3) * (second S t ^ 2 / Iu) / (h * S.D t) = _
      field_simp [hh.ne', hD.ne', hIu_pos.ne']
    have hrhs : (h * S.N t - (3 / 2 * S.D t - 2 * S.D (t + h) + S.D (t + 2 * h) / 2)) /
        (h * S.D t) = S.M t - Feedback.trial S t h / h := by
      unfold Feedback.trial Feedback.tilted Spectrum.M
      field_simp [hh.ne', hD.ne']
    rw [hlhs, hrhs] at hstep2
    exact hstep2
  linarith [htrial_gap, Prediction.rate_le_trial P hh]

theorem Prediction.gap_upper_linear {S : Spectrum} {t h : ℝ} (P : Prediction S t)
    (ht : S.cut < t) (hh : 0 < h) :
    S.M t - P.rate h ≤ (h / 2) * (second S t / S.D t) := by
  have hD : 0 < S.D t := S.pos ht
  have hlow := Response.lower (P.block h hh) P.x (P.fit h)
  rw [P.unit, one_pow, ← P.single h hh] at hlow
  have hrate_ge : (1 - Feedback.tilted S t h) / h ≤ P.rate h :=
    div_le_div_of_nonneg_right hlow hh.le
  have hdiv := div_le_div_of_nonneg_right (lin_defect_upper S ht hh) (mul_pos hh hD).le
  have hlhs : (h * S.N t - (S.D t - S.D (t + h))) / (h * S.D t) =
      S.M t - (1 - Feedback.tilted S t h) / h := by
    unfold Feedback.tilted Spectrum.M
    field_simp [hh.ne', hD.ne']
  have hrhs : (h ^ 2 / 2) * second S t / (h * S.D t) = (h / 2) * (second S t / S.D t) := by
    field_simp [hh.ne', hD.ne']
  rw [hlhs, hrhs] at hdiv
  linarith

theorem midpoint_sub_loss_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {Ω : H} (B : Block T Ω) {x u : H} (hu : normal T x u) :
    loss T x ((1 / 2 : ℝ) • x) - loss T x u ≤ ‖x - (2 : ℝ) • T x + T (T x)‖ ^ 2 / 2 := by
  let w : H := (1 / 2 : ℝ) • x - u
  let r : H := x - (2 : ℝ) • T x + T (T x)
  have hrem : loss T x ((1 / 2 : ℝ) • x) - loss T x u = 2 * ‖w‖ ^ 2 + 2 * ‖T w‖ ^ 2 := by
    have h := remainder B hu ((1 / 2 : ℝ) • x)
    linarith
  have heq : (2 : ℝ) • (w + T (T w)) = r := by
    have hnorm : u + T (T u) = T x := hu
    have hw : T (T w) = (1 / 2 : ℝ) • T (T x) - T (T u) := by
      simp only [w, map_sub, map_smul]
    calc
      (2 : ℝ) • (w + T (T w))
          = (2 : ℝ) • ((1 / 2 : ℝ) • x - u + ((1 / 2 : ℝ) • T (T x) - T (T u))) := by rw [hw]
      _ = (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • T (T x) - (u + T (T u))) := by
            congr 1; abel
      _ = (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • T (T x) - T x) := by rw [hnorm]
      _ = x + T (T x) - (2 : ℝ) • T x := by
            simp only [smul_sub, smul_add, smul_smul]
            norm_num
      _ = r := by dsimp [r]; abel
  have hinner : ⟪w, r⟫ = 2 * ‖w‖ ^ 2 + 2 * ‖T w‖ ^ 2 := by
    rw [← heq, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
      ← B.symm, real_inner_self_eq_norm_sq]
    ring
  have hsq : 0 ≤ ‖(2 : ℝ) • w - r‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    real_inner_smul_left, hinner] at hsq
  rw [hrem]
  nlinarith [sq_nonneg ‖T w‖]

private lemma quad_frac_mono {M R B x y : ℝ} (hM : 0 < M) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hx : 0 < x) (hxy : x ≤ y) :
    x ^ 2 / (M + 2 * x * R + x ^ 2 * B) ≤ y ^ 2 / (M + 2 * y * R + y ^ 2 * B) := by
  have hy : 0 < y := hx.trans_le hxy
  have hdx : 0 < M + 2 * x * R + x ^ 2 * B := by positivity
  have hdy : 0 < M + 2 * y * R + y ^ 2 * B := by positivity
  rw [div_le_div_iff₀ hdx hdy]
  have h2 : x ^ 2 * (2 * y * R) ≤ y ^ 2 * (2 * x * R) := by
    have : 0 ≤ 2 * x * y * R * (y - x) := by
      have : 0 ≤ y - x := sub_nonneg.mpr hxy
      positivity
    linarith
  have h3 : x ^ 2 * M ≤ y ^ 2 * M :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hxy 2) hM.le
  nlinarith

theorem prediction_time_quadratic_bound {S : Spectrum} (live : S.Excited)
    (E : Experiment S) {t : ℝ} (p : ∀ n, Prediction (E.cutoff n) t)
    {spacing : ℕ → ℝ} {δ α : ℝ} (ht : S.cut < t) (hα : 0 < α)
    (hk : Tendsto E.κ atTop atTop)
    (hsched : ∀ᶠ n in atTop, 0 < spacing n ∧ δ ≤ E.κ n / 2 ∧ α ≤ E.κ n * spacing n ^ 2)
    (hfreq : ∃ᶠ n in atTop,
      0 ≤ E.split.bend n t + E.split.vacuum n t + (E.κ n / 2 - δ) * (p n).rate (spacing n)) :
    let s := second S t / S.N t
    δ ≤ s - (α / 6) * s ^ 2 ∧ s - (α / 6) * s ^ 2 ≤ 3 / (2 * α) := by
  have hD : 0 < S.D t := S.pos ht
  have hN : 0 < S.N t := S.moment_pos live ht
  have hM : 0 < S.M t := div_pos hN hD
  have hR : 0 < second S t / S.D t := div_pos (second_pos_of_excited S live ht) hD
  obtain ⟨B, hBpos, hB⟩ := third_ratio_eventually_bdd E.refinement ht
  have h_eps : ∀ ε : ℝ, 0 < ε →
      (α / 6) * (second S t / S.D t) ^ 2 /
        (S.M t + 2 * ε * (second S t / S.D t) + ε ^ 2 * B) ≤
      second S t / S.D t - δ * S.M t := by
    intro ε hε
    let L : ℕ → ℝ := fun n =>
      ((1 / 2 - δ / E.κ n) * α) * (second (E.cutoff n) t / (E.cutoff n).D t) ^ 2 /
        (3 * ((E.cutoff n).M t + 2 * ε * (second (E.cutoff n) t / (E.cutoff n).D t) + ε ^ 2 * B))
    let U : ℕ → ℝ := fun n => E.net n t - δ * (E.cutoff n).M t
    have hL_lim : Tendsto L atTop (𝓝 ((α / 6) * (second S t / S.D t) ^ 2 /
        (S.M t + 2 * ε * (second S t / S.D t) + ε ^ 2 * B))) := by
      have hκ_inv : Tendsto (fun n => 1 / 2 - δ / E.κ n) atTop (𝓝 (1 / 2 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
          ((tendsto_const_nhds (x := δ)).div_atTop hk)
      have hnum : Tendsto (fun n => ((1 / 2 - δ / E.κ n) * α) *
          (second (E.cutoff n) t / (E.cutoff n).D t) ^ 2) atTop
          (𝓝 (((1 / 2 : ℝ) * α) * (second S t / S.D t) ^ 2)) :=
        (hκ_inv.mul_const α).mul ((square_convergence E.refinement ht).pow 2)
      have hden : Tendsto (fun n => 3 * ((E.cutoff n).M t +
          2 * ε * (second (E.cutoff n) t / (E.cutoff n).D t) + ε ^ 2 * B)) atTop
          (𝓝 (3 * (S.M t + 2 * ε * (second S t / S.D t) + ε ^ 2 * B))) :=
        (((mean_convergence E.refinement ht).add
          ((square_convergence E.refinement ht).const_mul (2 * ε))).add_const
          (ε ^ 2 * B)).const_mul 3
      have hden_ne : 3 * (S.M t + 2 * ε * (second S t / S.D t) + ε ^ 2 * B) ≠ 0 := by
        positivity
      have hq := hnum.div hden hden_ne
      have hlim_eq : ((1 / 2 : ℝ) * α) * (second S t / S.D t) ^ 2 /
          (3 * (S.M t + 2 * ε * (second S t / S.D t) + ε ^ 2 * B)) =
          (α / 6) * (second S t / S.D t) ^ 2 /
            (S.M t + 2 * ε * (second S t / S.D t) + ε ^ 2 * B) := by
        have hden0 : S.M t + 2 * ε * (second S t / S.D t) + ε ^ 2 * B ≠ 0 := by positivity
        field_simp [hden0]
        ring
      rwa [hlim_eq] at hq
    have hU_lim : Tendsto U atTop (𝓝 (second S t / S.D t - δ * S.M t)) :=
      (E.net_limit ht).sub ((mean_convergence E.refinement ht).const_mul δ)
    have hM_ev : ∀ᶠ n in atTop, 0 < (E.cutoff n).M t :=
      (mean_convergence E.refinement ht).eventually_const_lt hM
    have hκ_pos : ∀ᶠ n in atTop, 0 < E.κ n := hk.eventually (eventually_gt_atTop 0)
    have hκ_eps : ∀ᶠ n in atTop, α ≤ E.κ n * ε ^ 2 := by
      filter_upwards [hk.eventually (eventually_ge_atTop (α / ε ^ 2))] with n hn
      exact (div_le_iff₀ (sq_pos_of_pos hε)).mp hn
    have hle_freq : ∃ᶠ n in atTop, L n ≤ U n := by
      refine (hfreq.and_eventually
        (hsched.and (hM_ev.and (hB.and (hκ_pos.and hκ_eps))))).mono ?_
      rintro n ⟨hs, ⟨hhn, hδκ, hακ⟩, hMn, hBn, hκn, hκe⟩
      have hct : (E.cutoff n).cut < t := (E.refinement.cut n).trans_lt ht
      have hRn_nn : 0 ≤ second (E.cutoff n) t / (E.cutoff n).D t :=
        div_nonneg (second_nonneg _) ((E.cutoff n).pos hct).le
      have hgap := Prediction.gap_lower (p n) hct hhn hMn
      let z := min (spacing n) ε
      have hz_pos : 0 < z := lt_min hhn hε
      have hz_le_h : z ≤ spacing n := min_le_left _ _
      have hz_le_e : z ≤ ε := min_le_right _ _
      have hαz : α ≤ E.κ n * z ^ 2 := by
        rcases le_total (spacing n) ε with hle | hle
        · simpa [z, min_eq_left hle] using hακ
        · simpa [z, min_eq_right hle] using hκe
      have hfrac1 : z ^ 2 / ((E.cutoff n).M t + 2 * z * (second (E.cutoff n) t / (E.cutoff n).D t) +
          z ^ 2 * B) ≤
          spacing n ^ 2 / ((E.cutoff n).M t +
            2 * spacing n * (second (E.cutoff n) t / (E.cutoff n).D t) +
            spacing n ^ 2 * (third (E.cutoff n) t / (E.cutoff n).D t)) := by
        have hm1 := quad_frac_mono hMn hRn_nn hBpos.le hz_pos hz_le_h
        have hden_le : (E.cutoff n).M t +
            2 * spacing n * (second (E.cutoff n) t / (E.cutoff n).D t) +
            spacing n ^ 2 * (third (E.cutoff n) t / (E.cutoff n).D t) ≤
            (E.cutoff n).M t + 2 * spacing n * (second (E.cutoff n) t / (E.cutoff n).D t) +
            spacing n ^ 2 * B := by
          nlinarith [sq_nonneg (spacing n)]
        have hden_pos : 0 < (E.cutoff n).M t +
            2 * spacing n * (second (E.cutoff n) t / (E.cutoff n).D t) +
            spacing n ^ 2 * (third (E.cutoff n) t / (E.cutoff n).D t) := by
          have h3nn : 0 ≤ third (E.cutoff n) t / (E.cutoff n).D t :=
            div_nonneg (third_nonneg _) ((E.cutoff n).pos hct).le
          positivity
        exact hm1.trans (div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le)
      have hfrac2 : z ^ 2 / ((E.cutoff n).M t + 2 * ε * (second (E.cutoff n) t / (E.cutoff n).D t) +
          ε ^ 2 * B) ≤
          z ^ 2 / ((E.cutoff n).M t + 2 * z * (second (E.cutoff n) t / (E.cutoff n).D t) +
          z ^ 2 * B) := by
        refine div_le_div_of_nonneg_left (sq_nonneg z) (by positivity) ?_
        nlinarith [pow_le_pow_left₀ hz_pos.le hz_le_e 2]
      have hgap_z : z ^ 2 * (second (E.cutoff n) t / (E.cutoff n).D t) ^ 2 /
          (3 * ((E.cutoff n).M t + 2 * ε * (second (E.cutoff n) t / (E.cutoff n).D t) +
            ε ^ 2 * B)) ≤ (E.cutoff n).M t - (p n).rate (spacing n) := by
        have hc := hfrac2.trans hfrac1
        have hm := mul_le_mul_of_nonneg_right hc
          (div_nonneg (sq_nonneg (second (E.cutoff n) t / (E.cutoff n).D t))
            (by norm_num : (0 : ℝ) ≤ 3))
        have hdenA : (E.cutoff n).M t + 2 * ε * (second (E.cutoff n) t / (E.cutoff n).D t) +
            ε ^ 2 * B ≠ 0 := by positivity
        have hdenB : (E.cutoff n).M t +
            2 * spacing n * (second (E.cutoff n) t / (E.cutoff n).D t) +
            spacing n ^ 2 * (third (E.cutoff n) t / (E.cutoff n).D t) ≠ 0 := by
          have h3nn : 0 ≤ third (E.cutoff n) t / (E.cutoff n).D t :=
            div_nonneg (third_nonneg _) ((E.cutoff n).pos hct).le
          positivity
        refine le_trans (le_of_eq ?_) (hm.trans (le_trans (le_of_eq ?_) hgap))
        · field_simp [hdenA]
        · field_simp [hdenB]
      have hcoeff : (1 / 2 - δ / E.κ n) * α ≤ (E.κ n / 2 - δ) * z ^ 2 := by
        have hrew : (1 / 2 - δ / E.κ n) * (E.κ n * z ^ 2) = (E.κ n / 2 - δ) * z ^ 2 := by
          field_simp [hκn.ne']
        have h12 : 0 ≤ 1 / 2 - δ / E.κ n := by
          rw [sub_nonneg, div_le_iff₀ hκn]; linarith
        rw [← hrew]
        exact mul_le_mul_of_nonneg_left hαz h12
      have hstep_L : L n ≤ (E.κ n / 2 - δ) * ((E.cutoff n).M t - (p n).rate (spacing n)) := by
        have h1 := mul_le_mul_of_nonneg_right hcoeff
          (div_nonneg (sq_nonneg (second (E.cutoff n) t / (E.cutoff n).D t))
            (show 0 ≤ 3 * ((E.cutoff n).M t + 2 * ε * (second (E.cutoff n) t / (E.cutoff n).D t) +
              ε ^ 2 * B) by positivity))
        have h2 := mul_le_mul_of_nonneg_left hgap_z (sub_nonneg.mpr hδκ)
        refine le_trans (le_of_eq ?_) (h1.trans (le_trans (le_of_eq ?_) h2))
        · dsimp [L]; ring
        · ring
      have hstep_U : (E.κ n / 2 - δ) * ((E.cutoff n).M t - (p n).rate (spacing n)) ≤ U n := by
        dsimp [U, Experiment.net]
        linarith
      exact hstep_L.trans hstep_U
    by_contra! hlt
    have hdiff := hU_lim.sub hL_lim
    have hev : ∀ᶠ n in atTop, U n - L n < 0 := hdiff.eventually_lt_const (sub_neg.mpr hlt)
    obtain ⟨n, hle, hneg⟩ := (hle_freq.and_eventually hev).exists
    linarith
  have hlimit_zero :
      (α / 6) * (second S t / S.D t) ^ 2 / S.M t ≤ second S t / S.D t - δ * S.M t := by
    have htend : Tendsto (fun ε : ℝ =>
        (α / 6) * (second S t / S.D t) ^ 2 /
          (S.M t + 2 * ε * (second S t / S.D t) + ε ^ 2 * B))
        (𝓝[>] (0 : ℝ)) (𝓝 ((α / 6) * (second S t / S.D t) ^ 2 / S.M t)) := by
      have hden : Tendsto (fun ε : ℝ => S.M t + 2 * ε * (second S t / S.D t) + ε ^ 2 * B)
          (𝓝[>] (0 : ℝ)) (𝓝 (S.M t)) := by
        have hcont : Continuous (fun ε : ℝ => S.M t + 2 * ε * (second S t / S.D t) + ε ^ 2 * B) := by
          fun_prop
        have ht0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using ht0
      exact tendsto_const_nhds.div hden hM.ne'
    exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε => h_eps ε hε)
  have hs_eq : second S t / S.N t = (second S t / S.D t) / S.M t := by
    rw [Spectrum.M, div_div_div_cancel_right₀ hD.ne']
  have h1 : δ ≤ second S t / S.N t - (α / 6) * (second S t / S.N t) ^ 2 := by
    have hdiv := div_le_div_of_nonneg_right hlimit_zero hM.le
    rw [hs_eq]
    have hlhs : (α / 6) * (second S t / S.D t) ^ 2 / S.M t / S.M t =
        (α / 6) * ((second S t / S.D t) / S.M t) ^ 2 := by
      field_simp [hM.ne']
    have hrhs : (second S t / S.D t - δ * S.M t) / S.M t =
        (second S t / S.D t) / S.M t - δ := by
      field_simp [hM.ne']
    rw [hlhs, hrhs] at hdiv
    linarith
  have h2 : second S t / S.N t - (α / 6) * (second S t / S.N t) ^ 2 ≤ 3 / (2 * α) := by
    have hsq : 0 ≤ (α * (second S t / S.N t) - 3) ^ 2 := sq_nonneg _
    have hmul : α * (second S t / S.N t - (α / 6) * (second S t / S.N t) ^ 2) ≤ 3 / 2 := by
      nlinarith
    have := div_le_div_of_nonneg_right hmul hα.le
    rw [mul_div_cancel_left₀ _ hα.ne', div_div] at this
    exact this
  exact ⟨h1, h2⟩

lemma tilted_pos (S : Spectrum) {t h : ℝ} (ht : S.cut < t) (hh : 0 < h) :
    0 < Feedback.tilted S t h :=
  div_pos (S.pos (by linarith)) (S.pos ht)

lemma tilted_le_one (S : Spectrum) {t h : ℝ} (ht : S.cut < t) (hh : 0 < h) :
    Feedback.tilted S t h ≤ 1 := by
  unfold Feedback.tilted
  rw [div_le_one (S.pos ht)]
  have h1 := S.shifted_upper ht (show t ≤ t + h by linarith)
  have hexp : exp ((t - (t + h)) * S.edge) ≤ 1 := by
    rw [exp_le_one_iff]
    have : 0 ≤ h * S.edge := mul_nonneg hh.le S.nonneg
    linarith
  nlinarith [S.pos ht]

lemma tilted_two_le (S : Spectrum) {t h : ℝ} (ht : S.cut < t) (hh : 0 < h) :
    Feedback.tilted S t (2 * h) ≤ Feedback.tilted S t h := by
  unfold Feedback.tilted
  refine div_le_div_of_nonneg_right ?_ (S.pos ht).le
  have h1 := S.shifted_upper (show S.cut < t + h by linarith) (show t + h ≤ t + 2 * h by linarith)
  have hexp : exp ((t + h - (t + 2 * h)) * S.edge) ≤ 1 := by
    rw [exp_le_one_iff]
    have : 0 ≤ h * S.edge := mul_nonneg hh.le S.nonneg
    linarith
  nlinarith [S.pos (show S.cut < t + h by linarith)]

lemma tilted_sq_le_two (S : Spectrum) {t h : ℝ} (ht : S.cut < t) (hh : 0 < h) :
    Feedback.tilted S t h ^ 2 ≤ Feedback.tilted S t (2 * h) := by
  have hD : 0 < S.D t := S.pos ht
  have h0 := S.finite t ht
  have h1 := S.finite (t + h) (by linarith)
  have h2 := S.finite (t + 2 * h) (by linarith)
  have hi1 : Integrable (fun E => S.D t ^ 2 * exp (-(t + 2 * h) * E) -
      (2 * S.D t * S.D (t + h)) * exp (-(t + h) * E)) S.μ :=
    (h2.const_mul (S.D t ^ 2)).sub (h1.const_mul (2 * S.D t * S.D (t + h)))
  have hcs : 0 ≤ S.D t ^ 2 * S.D (t + 2 * h) - 2 * S.D t * S.D (t + h) ^ 2 +
      S.D (t + h) ^ 2 * S.D t := by
    have hnn : 0 ≤ ∫ E, ((S.D t ^ 2 * exp (-(t + 2 * h) * E) -
        (2 * S.D t * S.D (t + h)) * exp (-(t + h) * E)) +
        S.D (t + h) ^ 2 * exp (-t * E)) ∂S.μ := by
      refine integral_nonneg_of_ae (Eventually.of_forall fun E => ?_)
      dsimp only
      have e1 : exp (-(t + h) * E) = exp (-(h * E)) * exp (-t * E) := by
        rw [← exp_add]; congr 1; ring
      have e2 : exp (-(t + 2 * h) * E) = exp (-(h * E)) ^ 2 * exp (-t * E) := by
        rw [sq, ← exp_add, ← exp_add]; congr 1; ring
      have hid : (S.D t ^ 2 * exp (-(t + 2 * h) * E) -
          (2 * S.D t * S.D (t + h)) * exp (-(t + h) * E)) +
          S.D (t + h) ^ 2 * exp (-t * E) =
          (S.D t * exp (-(h * E)) - S.D (t + h)) ^ 2 * exp (-t * E) := by
        rw [e1, e2]; ring
      rw [hid]; positivity
    rw [integral_add hi1 (h0.const_mul (S.D (t + h) ^ 2)),
      integral_sub (h2.const_mul (S.D t ^ 2)) (h1.const_mul (2 * S.D t * S.D (t + h))),
      integral_const_mul, integral_const_mul, integral_const_mul] at hnn
    change 0 ≤ S.D t ^ 2 * S.D (t + 2 * h) - (2 * S.D t * S.D (t + h)) * S.D (t + h) +
      S.D (t + h) ^ 2 * S.D t at hnn
    linarith
  unfold Feedback.tilted
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hD) hD]
  nlinarith

def advE (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)

lemma inner_advE (i : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
    ⟪advE i, y⟫ = y i := by
  simp [advE, EuclideanSpace.inner_single_left]

lemma norm_advE (i : Fin 3) : ‖advE i‖ = 1 := by
  simp [advE]

lemma advE_apply (i j : Fin 3) :
    advE i j = if j = i then 1 else 0 := by
  simp [advE, EuclideanSpace.single]

def advVec (S : Spectrum) (t h : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.sqrt (Feedback.tilted S t h) • advE 1 +
    Real.sqrt ((Feedback.tilted S t (2 * h) - Feedback.tilted S t h ^ 2) /
      Feedback.tilted S t h) • advE 2

def advOp (S : Spectrum) (t h : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (innerSL ℝ (advE 0)).smulRight (advE 0) +
    (innerSL ℝ (advVec S t h)).smulRight (advVec S t h)

lemma advOp_apply (S : Spectrum) (t h : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    advOp S t h y = ⟪advE 0, y⟫ • advE 0 + ⟪advVec S t h, y⟫ • advVec S t h := rfl

lemma advVec_inner_e0 (S : Spectrum) (t h : ℝ) : ⟪advVec S t h, advE 0⟫ = 0 := by
  rw [real_inner_comm, inner_advE]
  simp [advVec, advE_apply]

lemma advVec_inner_e1 (S : Spectrum) (t h : ℝ) :
    ⟪advVec S t h, advE 1⟫ = Real.sqrt (Feedback.tilted S t h) := by
  rw [real_inner_comm, inner_advE]
  simp [advVec, advE_apply]

lemma advVec_norm_sq (S : Spectrum) {t h : ℝ} (ht : S.cut < t) (hh : 0 < h) :
    ‖advVec S t h‖ ^ 2 = Feedback.tilted S t (2 * h) / Feedback.tilted S t h := by
  have hc1 : 0 < Feedback.tilted S t h := tilted_pos S ht hh
  have hvar : 0 ≤ (Feedback.tilted S t (2 * h) - Feedback.tilted S t h ^ 2) /
      Feedback.tilted S t h :=
    div_nonneg (sub_nonneg.mpr (tilted_sq_le_two S ht hh)) hc1.le
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, advVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    advE_apply, Real.norm_eq_abs, sq_abs]
  norm_num
  rw [Real.sq_sqrt hc1.le, Real.sq_sqrt hvar]
  field_simp [hc1.ne']
  ring

def adversarialPrediction (S : Spectrum) {t : ℝ} (ht : S.cut < t) : Prediction S t where
  H := EuclideanSpace ℝ (Fin 3)
  Ω := advE 0
  x := advE 1
  unit := norm_advE 1
  U := advOp S t
  block := fun h hh => by
    have hc1 : 0 < Feedback.tilted S t h := tilted_pos S ht hh
    have hle : Feedback.tilted S t (2 * h) / Feedback.tilted S t h ≤ 1 :=
      (div_le_one hc1).mpr (tilted_two_le S ht hh)
    have hvar : 0 ≤ (Feedback.tilted S t (2 * h) - Feedback.tilted S t h ^ 2) /
        Feedback.tilted S t h :=
      div_nonneg (sub_nonneg.mpr (tilted_sq_le_two S ht hh)) hc1.le
    refine ⟨norm_advE 0, ?_, ?_, ?_, ?_⟩
    · rw [advOp_apply, inner_advE, advE_apply, advVec_inner_e0]
      simp
    · intro y z
      rw [advOp_apply, advOp_apply, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (advE 0) y, real_inner_comm (advVec S t h) y]
      ring
    · intro y
      rw [advOp_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (advE 0) y, real_inner_comm (advVec S t h) y]
      nlinarith [sq_nonneg ⟪advE 0, y⟫, sq_nonneg ⟪advVec S t h, y⟫]
    · intro y
      rw [advOp_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (advE 0) y, real_inner_comm (advVec S t h) y, inner_advE]
      have hv : ⟪advVec S t h, y⟫ =
          Real.sqrt (Feedback.tilted S t h) * y 1 +
          Real.sqrt ((Feedback.tilted S t (2 * h) - Feedback.tilted S t h ^ 2) /
            Feedback.tilted S t h) * y 2 := by
        simp only [advVec, inner_add_left, real_inner_smul_left, inner_advE]
      rw [hv, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      set a := Real.sqrt (Feedback.tilted S t h)
      set b := Real.sqrt ((Feedback.tilted S t (2 * h) - Feedback.tilted S t h ^ 2) /
        Feedback.tilted S t h)
      have hab : a ^ 2 + b ^ 2 ≤ 1 := by
        rw [Real.sq_sqrt hc1.le, Real.sq_sqrt hvar]
        have : Feedback.tilted S t h +
            (Feedback.tilted S t (2 * h) - Feedback.tilted S t h ^ 2) / Feedback.tilted S t h =
            Feedback.tilted S t (2 * h) / Feedback.tilted S t h := by
          field_simp [hc1.ne']; ring
        linarith
      nlinarith [sq_nonneg (a * y 2 - b * y 1), sq_nonneg (y 1), sq_nonneg (y 2)]
  single := fun h hh => by
    have hc1 : 0 < Feedback.tilted S t h := tilted_pos S ht hh
    rw [advOp_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_advE, advE_apply, real_inner_comm (advVec S t h) (advE 1), advVec_inner_e1]
    norm_num
    rw [← sq, Real.sq_sqrt hc1.le]
  twice := fun h hh => by
    have hc1 : 0 < Feedback.tilted S t h := tilted_pos S ht hh
    have hu1 : advOp S t h (advE 1) = Real.sqrt (Feedback.tilted S t h) • advVec S t h := by
      rw [advOp_apply, inner_advE, advE_apply, advVec_inner_e1]
      simp
    have huv : advOp S t h (advVec S t h) =
        (Feedback.tilted S t (2 * h) / Feedback.tilted S t h) • advVec S t h := by
      rw [advOp_apply, real_inner_comm (advVec S t h) (advE 0), advVec_inner_e0,
        zero_smul, zero_add, real_inner_self_eq_norm_sq, advVec_norm_sq S ht hh]
    rw [hu1, map_smul, huv, smul_smul, real_inner_smul_right,
      real_inner_comm (advVec S t h) (advE 1), advVec_inner_e1]
    have hmul : Real.sqrt (Feedback.tilted S t h) *
        (Feedback.tilted S t (2 * h) / Feedback.tilted S t h) *
        Real.sqrt (Feedback.tilted S t h) =
        Real.sqrt (Feedback.tilted S t h) ^ 2 *
        (Feedback.tilted S t (2 * h) / Feedback.tilted S t h) := by ring
    rw [hmul, Real.sq_sqrt hc1.le]
    field_simp [hc1.ne']

theorem adversarialPrediction_rate (S : Spectrum) {t h : ℝ} (ht : S.cut < t) (hh : 0 < h) :
    (adversarialPrediction S ht).rate h =
      (1 - 2 * Feedback.tilted S t h ^ 2 * Feedback.tilted S t (2 * h) /
        (Feedback.tilted S t h ^ 2 + Feedback.tilted S t (2 * h) ^ 2)) / h := by
  set c₁ := Feedback.tilted S t h
  set c₂ := Feedback.tilted S t (2 * h)
  have hc1 : 0 < c₁ := tilted_pos S ht hh
  have hc2 : 0 < c₂ := tilted_pos S ht (by linarith)
  set lam := c₂ / c₁
  have hlam_pos : 0 < lam := div_pos hc2 hc1
  have hu1 : advOp S t h (advE 1) = Real.sqrt c₁ • advVec S t h := by
    rw [advOp_apply, inner_advE, advE_apply, advVec_inner_e1]
    simp [c₁]
  have huv : advOp S t h (advVec S t h) = lam • advVec S t h := by
    rw [advOp_apply, real_inner_comm (advVec S t h) (advE 0), advVec_inner_e0,
      zero_smul, zero_add, real_inner_self_eq_norm_sq, advVec_norm_sq S ht hh]
  let u : EuclideanSpace ℝ (Fin 3) := (Real.sqrt c₁ / (1 + lam ^ 2)) • advVec S t h
  have hnorm : normal ((adversarialPrediction S ht).U h) (adversarialPrediction S ht).x u := by
    change u + advOp S t h (advOp S t h u) = advOp S t h (advE 1)
    rw [hu1]
    simp only [u, map_smul, huv, smul_smul, ← add_smul]
    congr 1
    have hden : (1 : ℝ) + lam ^ 2 ≠ 0 := by positivity
    field_simp [hden]
  have hfit : (adversarialPrediction S ht).fit h = u :=
    Response.unique ((adversarialPrediction S ht).block h hh)
      ((adversarialPrediction S ht).optimal hh) hnorm
  change loss ((adversarialPrediction S ht).U h) (adversarialPrediction S ht).x
      ((adversarialPrediction S ht).fit h) / h = _
  rw [hfit]
  congr 1
  change ‖advE 1‖ ^ 2 - 4 * ⟪advOp S t h (advE 1), u⟫ + 2 * ‖u‖ ^ 2 +
    2 * ‖advOp S t h u‖ ^ 2 = _
  rw [norm_advE 1, hu1]
  have hv_sq : ‖advVec S t h‖ ^ 2 = lam := advVec_norm_sq S ht hh
  have hiu : ⟪Real.sqrt c₁ • advVec S t h, u⟫ = c₁ * lam / (1 + lam ^ 2) := by
    simp only [u, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_sq]
    have : Real.sqrt c₁ / (1 + lam ^ 2) * (Real.sqrt c₁ * lam) =
        Real.sqrt c₁ ^ 2 * lam / (1 + lam ^ 2) := by ring
    rw [this, Real.sq_sqrt hc1.le]
  have hnu : ‖u‖ ^ 2 = c₁ * lam / (1 + lam ^ 2) ^ 2 := by
    simp only [u, norm_smul,
      Real.norm_of_nonneg (show 0 ≤ Real.sqrt c₁ / (1 + lam ^ 2) by positivity),
      mul_pow, hv_sq, div_pow, Real.sq_sqrt hc1.le]
    ring
  have hnuU : ‖advOp S t h u‖ ^ 2 = c₁ * lam ^ 3 / (1 + lam ^ 2) ^ 2 := by
    have : advOp S t h u = (Real.sqrt c₁ / (1 + lam ^ 2) * lam) • advVec S t h := by
      simp only [u, map_smul, huv, smul_smul]
    rw [this, norm_smul,
      Real.norm_of_nonneg (show 0 ≤ Real.sqrt c₁ / (1 + lam ^ 2) * lam by positivity),
      mul_pow, mul_pow, div_pow, Real.sq_sqrt hc1.le, hv_sq]
    ring
  rw [hiu, hnu, hnuU]
  have hden1 : (1 : ℝ) + lam ^ 2 ≠ 0 := by positivity
  have hden2 : c₁ ^ 2 + c₂ ^ 2 ≠ 0 := by positivity
  dsimp only [lam]
  field_simp [hc1.ne', hden1, hden2]
  ring

theorem adversarialPrediction_gap_div_ge (S : Spectrum) {t h : ℝ}
    (ht : S.cut < t) (hh : 0 < h) (hsmall : 2 * h * S.M t < 1) :
    (second S t / S.D t) / 2 - (h / 6) * (third S t / S.D t) -
      S.M t ^ 2 / (2 * (1 - 2 * h * S.M t) ^ 2) ≤
      (S.M t - (adversarialPrediction S ht).rate h) / h := by
  set c₁ := Feedback.tilted S t h
  set c₂ := Feedback.tilted S t (2 * h)
  have hD : 0 < S.D t := S.pos ht
  have hc1_pos : 0 < c₁ := tilted_pos S ht hh
  have hc1_le : c₁ ≤ 1 := tilted_le_one S ht hh
  have hc2_le : c₂ ≤ c₁ := tilted_two_le S ht hh
  have hsplit : 1 - 2 * c₁ ^ 2 * c₂ / (c₁ ^ 2 + c₂ ^ 2) =
      (1 - c₁) + c₁ * (c₁ - c₂) ^ 2 / (c₁ ^ 2 + c₂ ^ 2) := by
    have hden : c₁ ^ 2 + c₂ ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hlin_lo : (h ^ 2 / 2) * (second S t / S.D t) - (h ^ 3 / 6) * (third S t / S.D t) ≤
      h * S.M t - (1 - c₁) := by
    have hdiv := div_le_div_of_nonneg_right (lin_defect_lower S ht hh) hD.le
    refine le_trans (le_of_eq ?_) (hdiv.trans (le_of_eq ?_))
    · field_simp [hD.ne']
    · unfold c₁ Feedback.tilted Spectrum.M
      field_simp [hD.ne']
  have hdiff_le : c₁ - c₂ ≤ h * S.M t := by
    have h1 := S.finite (t + h) (by linarith)
    have h2 := S.finite (t + 2 * h) (by linarith)
    have hint : S.D (t + h) - S.D (t + 2 * h) ≤ h * S.N t := by
      unfold Spectrum.D Spectrum.N
      rw [← integral_sub h1 h2, ← integral_const_mul]
      refine integral_mono_ae (h1.sub h2) ((S.moment ht).const_mul h) ?_
      filter_upwards [S.lower] with E hE
      have hE0 : 0 ≤ E := S.nonneg.trans hE
      have e1 : exp (-(t + h) * E) = exp (-(h * E)) * exp (-t * E) := by
        rw [← exp_add]; congr 1; ring
      have e2 : exp (-(t + 2 * h) * E) = exp (-(h * E)) * exp (-(h * E)) * exp (-t * E) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      have hle1 : exp (-(h * E)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hh.le hE0))
      have hle2 : 1 - exp (-(h * E)) ≤ h * E := by linarith [add_one_le_exp (-(h * E))]
      have hprod : exp (-(h * E)) * (1 - exp (-(h * E))) ≤ h * E := by
        nlinarith [exp_pos (-(h * E)), mul_nonneg hh.le hE0]
      rw [e1, e2]
      have hm := mul_le_mul_of_nonneg_right hprod (exp_pos (-t * E)).le
      linarith
    have hdiv := div_le_div_of_nonneg_right hint hD.le
    unfold c₁ c₂ Feedback.tilted Spectrum.M
    rw [sub_div] at hdiv
    simpa [mul_div_assoc] using hdiv
  have hc2_ge : 1 - 2 * h * S.M t ≤ c₂ := by
    have h0 := S.finite t ht
    have h2 := S.finite (t + 2 * h) (by linarith)
    have hint : S.D t - 2 * h * S.N t ≤ S.D (t + 2 * h) := by
      unfold Spectrum.D Spectrum.N
      rw [← integral_const_mul, ← integral_sub h0 ((S.moment ht).const_mul (2 * h))]
      refine integral_mono_ae (h0.sub ((S.moment ht).const_mul (2 * h))) h2 ?_
      filter_upwards [S.lower] with E _
      have e2 : exp (-(t + 2 * h) * E) = exp (-(2 * h * E)) * exp (-t * E) := by
        rw [← exp_add]; congr 1; ring
      have h1 : 1 - 2 * h * E ≤ exp (-(2 * h * E)) := by
        linarith [add_one_le_exp (-(2 * h * E))]
      rw [e2]
      have hm := mul_le_mul_of_nonneg_right h1 (exp_pos (-t * E)).le
      linarith
    have hdiv := div_le_div_of_nonneg_right hint hD.le
    unfold c₂ Feedback.tilted Spectrum.M
    refine le_trans (le_of_eq ?_) hdiv
    field_simp [hD.ne']
  have h1m_pos : 0 < 1 - 2 * h * S.M t := sub_pos.mpr hsmall
  have hden_ge : 2 * (1 - 2 * h * S.M t) ^ 2 ≤ c₁ ^ 2 + c₂ ^ 2 := by
    have h2sq : (1 - 2 * h * S.M t) ^ 2 ≤ c₂ ^ 2 := pow_le_pow_left₀ h1m_pos.le hc2_ge 2
    have h1sq : c₂ ^ 2 ≤ c₁ ^ 2 := pow_le_pow_left₀ (h1m_pos.le.trans hc2_ge) hc2_le 2
    linarith
  have hnum_le : c₁ * (c₁ - c₂) ^ 2 ≤ (h * S.M t) ^ 2 := by
    have hsq : (c₁ - c₂) ^ 2 ≤ (h * S.M t) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hc2_le) hdiff_le 2
    nlinarith [sq_nonneg (c₁ - c₂), sq_nonneg (h * S.M t)]
  have hquad_le : c₁ * (c₁ - c₂) ^ 2 / (c₁ ^ 2 + c₂ ^ 2) ≤
      (h * S.M t) ^ 2 / (2 * (1 - 2 * h * S.M t) ^ 2) :=
    div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
  rw [adversarialPrediction_rate S ht hh, hsplit]
  have heq_goal : (S.M t - ((1 - c₁) + c₁ * (c₁ - c₂) ^ 2 / (c₁ ^ 2 + c₂ ^ 2)) / h) / h =
      (h * S.M t - (1 - c₁)) / h ^ 2 -
        (c₁ * (c₁ - c₂) ^ 2 / (c₁ ^ 2 + c₂ ^ 2)) / h ^ 2 := by
    have hden : c₁ ^ 2 + c₂ ^ 2 ≠ 0 := by positivity
    field_simp [hh.ne', hden]; ring
  rw [heq_goal]
  have h1 := div_le_div_of_nonneg_right hlin_lo (sq_pos_of_pos hh).le
  have h2 := div_le_div_of_nonneg_right hquad_le (sq_pos_of_pos hh).le
  have hl1 : ((h ^ 2 / 2) * (second S t / S.D t) - (h ^ 3 / 6) * (third S t / S.D t)) / h ^ 2 =
      (second S t / S.D t) / 2 - (h / 6) * (third S t / S.D t) := by
    field_simp [hh.ne']
  have hr2 : (h * S.M t) ^ 2 / (2 * (1 - 2 * h * S.M t) ^ 2) / h ^ 2 =
      S.M t ^ 2 / (2 * (1 - 2 * h * S.M t) ^ 2) := by
    field_simp [hh.ne', h1m_pos.ne']
  rw [hl1] at h1
  rw [hr2] at h2
  linarith

theorem adversarialPrediction_slope (S : Spectrum) {t : ℝ} (ht : S.cut < t) :
    Tendsto (fun h => (S.M t - (adversarialPrediction S ht).rate h) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 ((second S t / S.D t - S.M t ^ 2) / 2)) := by
  have hD : 0 < S.D t := S.pos ht
  have hA : Tendsto (fun h => (h * S.M t - (1 - Feedback.tilted S t h)) / h ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((second S t / S.D t) / 2)) := by
    have hlo : Tendsto (fun h => (second S t / S.D t) / 2 - (h / 6) * (third S t / S.D t))
        (𝓝[>] (0 : ℝ)) (𝓝 ((second S t / S.D t) / 2)) := by
      have hc : Continuous (fun h : ℝ => (second S t / S.D t) / 2 - (h / 6) * (third S t / S.D t)) := by
        fun_prop
      have ht0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using ht0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : 0 < h := hh
      have hdiv := div_le_div_of_nonneg_right (lin_defect_lower S ht hh')
        (mul_pos (sq_pos_of_pos hh') hD).le
      refine le_trans (le_of_eq ?_) (hdiv.trans (le_of_eq ?_))
      · field_simp [hh'.ne', hD.ne']
      · unfold Feedback.tilted Spectrum.M; field_simp [hh'.ne', hD.ne']
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : 0 < h := hh
      have hdiv := div_le_div_of_nonneg_right (lin_defect_upper S ht hh')
        (mul_pos (sq_pos_of_pos hh') hD).le
      refine le_trans (le_of_eq ?_) (hdiv.trans (le_of_eq ?_))
      · unfold Feedback.tilted Spectrum.M; field_simp [hh'.ne', hD.ne']
      · field_simp [hh'.ne', hD.ne']
  have hc1_lim : Tendsto (fun h => Feedback.tilted S t h) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h0 : HasDerivAt S.D (-S.N t) (t + (0 : ℝ)) := by simpa using S.deriv ht
    have hd : ContinuousAt (Feedback.tilted S t) 0 :=
      ((h0.comp 0 ((hasDerivAt_const (0 : ℝ) t).add (hasDerivAt_id' (0 : ℝ)))).div_const
        (S.D t)).continuousAt
    have hval : Feedback.tilted S t 0 = 1 := by simp [Feedback.tilted, hD.ne']
    simpa [hval] using hd.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h2_map : Tendsto (fun h : ℝ => 2 * h) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun h : ℝ => 2 * h) := by fun_prop
      have ht0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using ht0
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact mul_pos (by norm_num) hh
  have hc2_lim : Tendsto (fun h => Feedback.tilted S t (2 * h)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    hc1_lim.comp h2_map
  have hslope1 : Tendsto (fun h => (1 - Feedback.tilted S t h) / h) (𝓝[>] (0 : ℝ)) (𝓝 (S.M t)) := by
    have hs := Feedback.tilted_cost S ht
    refine hs.congr' (eventually_nhdsWithin_of_forall fun h _ => ?_)
    simp [Feedback.slopeCost, Feedback.tilted, hD.ne']
  have hslope2 : Tendsto (fun h => (1 - Feedback.tilted S t (2 * h)) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * S.M t)) := by
    have hs := (hslope1.comp h2_map).const_mul (2 : ℝ)
    refine hs.congr' (eventually_nhdsWithin_of_forall fun h hh => ?_)
    have hh' : 0 < h := hh
    dsimp [Function.comp_def]
    field_simp [hh'.ne']
  have hdiff_lim : Tendsto (fun h => (Feedback.tilted S t h - Feedback.tilted S t (2 * h)) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (S.M t)) := by
    have h := hslope2.sub hslope1
    rw [show 2 * S.M t - S.M t = S.M t by ring] at h
    refine h.congr' (eventually_nhdsWithin_of_forall fun h _ => ?_)
    ring
  have hB : Tendsto (fun h => Feedback.tilted S t h *
      ((Feedback.tilted S t h - Feedback.tilted S t (2 * h)) / h) ^ 2 /
      (Feedback.tilted S t h ^ 2 + Feedback.tilted S t (2 * h) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (S.M t ^ 2 / 2)) := by
    have hq := (hc1_lim.mul (hdiff_lim.pow 2)).div
      ((hc1_lim.pow 2).add (hc2_lim.pow 2)) (by norm_num)
    convert hq using 2
    ring
  have hAB := hA.sub hB
  rw [show (second S t / S.D t) / 2 - S.M t ^ 2 / 2 =
    (second S t / S.D t - S.M t ^ 2) / 2 by ring] at hAB
  refine hAB.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  have hc1_pos : 0 < Feedback.tilted S t h := tilted_pos S ht hh'
  have hden : Feedback.tilted S t h ^ 2 + Feedback.tilted S t (2 * h) ^ 2 ≠ 0 := by positivity
  rw [adversarialPrediction_rate S ht hh']
  field_simp [hh'.ne', hden]
  ring

end YMMassGap.Vacuum.Assembly
