module

public import ym_mass_gap.quantum_rigidity.detector_pair
public import Mathlib.MeasureTheory.Integral.Prod

/-!
Massless pair trial from detector-coupling.md. The equal coefficient c may
depend on age, including c=s/8. The gain estimate uses the actual loss form
on the two continuous radii. Its positivity applies to every linear combination.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Set Filter
open scoped Topology
namespace YMMassGap.DetectorLightTrial
open DetectorRadial DetectorPair

def u (s c a b t x : ℝ) :=
  -(x^2) - (a*s+t)*x - b*(2*s*c*x^2)

def L (s c a b : ℝ) := pair (u s c a b 0) - pair (u s c a b 2)

def trial (s c : ℝ) := L s c 1 1 ^ 2 / (raw 0 s 2 0 0 * L s c 0 2)

private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)
private def ν := μ.prod μ

private def W (v : ℝ → ℝ) (z : ℝ × ℝ) :=
  4 * (z.1^4 * exp (v z.1) * (z.2^2 * exp (v z.2)))

private theorem rep {s c a b t : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    Integrable (W (u s c a b t)) ν ∧
    (∫ z, W (u s c a b t) z ∂ν) = pair (u s c a b t) := by
  have H : Continuous (u s c a b t) := by unfold u; fun_prop
  have G : ∀ x : ℝ, 0 < x → u s c a b t x ≤ -(x^2) := by
    intro x hx
    unfold u
    exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
  constructor
  · exact ((finite 4 H G).integrable.mul_prod (finite 2 H G).integrable).const_mul 4
  · unfold W ν μ
    rw [integral_const_mul, integral_prod_mul (fun x => x^4 * exp (u s c a b t x))
      (fun x => x^2 * exp (u s c a b t x)), factor H G, ← mul_assoc]
    rfl

private def D (s c a b : ℝ) (z : ℝ × ℝ) := W (u s c a b 0) z - W (u s c a b 2) z

private theorem form_rep {s c a b : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Integrable (D s c a b) ν ∧ (∫ z, D s c a b z ∂ν) = L s c a b := by
  obtain ⟨i,p⟩ := rep hs hc ha hb (t := 0) le_rfl
  obtain ⟨j,q⟩ := rep hs hc ha hb (t := 2) (by norm_num)
  exact ⟨i.sub j, by unfold D L; rw [integral_sub i j, p, q]⟩

private def weight (z : ℝ × ℝ) :=
  4 * z.1^4 * z.2^2 * exp (-(z.1^2)-z.2^2) * (1-exp (-2*(z.1+z.2)))

private theorem split (s c : ℝ) (a b : ℕ) (z : ℝ × ℝ) :
    D s c a b z = weight z * exp (-s*(z.1+z.2))^a *
      exp (-2*s*c*(z.1^2+z.2^2))^b := by
  have e (t : ℝ) : W (u s c a b t) z =
      4 * z.1^4 * z.2^2 * exp (-(z.1^2)-z.2^2) * exp (-t*(z.1+z.2)) *
      exp (-s*(z.1+z.2))^a * exp (-2*s*c*(z.1^2+z.2^2))^b := by
    unfold W u
    rw [← exp_natCast_mul, ← exp_natCast_mul, mul_mul_mul_comm (z.1^4) _ (z.2^2),
      ← exp_add, ← mul_assoc, mul_assoc (4 * _ * _) (exp _) _, ← exp_add]
    simp only [mul_assoc, ← exp_add]
    congr 4
    ring
  unfold D weight
  rw [e, e, neg_zero, zero_mul, exp_zero]
  ring

theorem quadratic {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (r t : ℝ) :
    0 ≤ r^2 * L s c 2 0 - (2*r*t) * L s c 1 1 + t^2 * L s c 0 2 := by
  obtain ⟨i,p⟩ := form_rep hs hc (a := 2) (b := 0) (by norm_num) le_rfl
  obtain ⟨j,q⟩ := form_rep hs hc (a := 1) (b := 1) zero_le_one zero_le_one
  obtain ⟨k,v⟩ := form_rep hs hc (a := 0) (b := 2) le_rfl (by norm_num)
  rw [← p, ← q, ← v, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (i.const_mul _) (j.const_mul _),
    ← integral_add (f := fun z => r^2 * D s c 2 0 z - 2*r*t * D s c 1 1 z)
      ((i.const_mul (r^2)).sub (j.const_mul (2*r*t))) (k.const_mul _)]
  apply integral_nonneg_of_ae
  have H : ∀ᵐ z ∂ν, 0 < z.1 ∧ 0 < z.2 :=
    (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := μ)
      (p := fun z => 0 < z.1 ∧ 0 < z.2)
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd))).mpr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact ⟨hx,hy⟩)
  filter_upwards [H] with z hz
  have hw : 0 ≤ weight z := by
    have he := sub_nonneg.mpr (exp_le_one_iff.mpr
      (show -2*(z.1+z.2) ≤ 0 by linarith [hz.1,hz.2]))
    unfold weight
    positivity
  have h := mul_nonneg hw (sq_nonneg (r*exp (-s*(z.1+z.2)) -
    t*exp (-2*s*c*(z.1^2+z.2^2))))
  have h₁ := split s c 2 0 z
  have h₂ := split s c 1 1 z
  have h₃ := split s c 0 2 z
  norm_num at h₁ h₂ h₃ h
  rw [h₁,h₂,h₃]
  simp only [Pi.zero_apply]
  linarith only [h]

theorem bound {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) :
    0 ≤ trial s c ∧ trial s c ≤ loss 0 s := by
  have h : L s c 2 0 = form 0 s 2 0 := by
    have e (t : ℝ) : pair (u s c 2 0 t) = pair (profile 0 s 2 0 t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      change 0 < x at hx
      change 0 < y at hy
      simp [u, profile, Real.sqrt_sq hx.le, Real.sqrt_sq hy.le]
    simp only [L, form, raw, e, mul_zero, exp_zero, one_mul]
  have hv : 0 ≤ L s c 0 2 := by simpa using quadratic hs hc 0 1
  have hf : 0 ≤ L s c 2 0 := by simpa using quadratic hs hc 1 0
  have hb : 0 ≤ raw 0 s 2 0 0 := by
    rw [product le_rfl hs (by norm_num) le_rfl le_rfl]
    unfold moment
    exact mul_nonneg (mul_nonneg (by norm_num) (integral_nonneg (fun _ => by positivity)))
      (integral_nonneg (fun _ => by positivity))
  unfold trial loss
  rw [← h, mul_comm (raw _ _ _ _ _), div_mul_eq_div_div]
  refine ⟨by positivity, div_le_div_of_nonneg_right ?_ hb⟩
  rcases hv.eq_or_lt with he|hp
  · rw [← he, div_zero]
    exact hf
  apply (div_le_iff₀ hp).mpr
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [quadratic hs hc (L s c 0 2) (L s c 1 1)]

theorem vanishes (c : ℝ → ℝ) (hc : ∀ᶠ s in atTop, 0 ≤ c s) :
    Tendsto (fun s => trial s (c s)) atTop (𝓝 0) := by
  have h : Tendsto (loss 0) atTop (𝓝 0) := by
    have H := light_limit.mul tendsto_inv_atTop_zero
    rw [mul_zero] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    field_simp
  have H := (eventually_ge_atTop (0 : ℝ)).and hc
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (H.mono fun _ h => (bound h.1 h.2).1) (H.mono fun _ h => (bound h.1 h.2).2)

theorem growing_width : Tendsto (fun s => trial s (s/8)) atTop (𝓝 0) := by
  apply vanishes
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  positivity

end YMMassGap.DetectorLightTrial
