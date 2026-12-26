module

public import MinimumWidth.Powers.LinearSystem
public import MinimumWidth.Powers.Convergence

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

def axis : Sheet →+* Curve := PowerSeries.map constantCoeff

lemma axis_initial (f : Sheet) : constantCoeff (axis f) = constantCoeff (initial f) := by
  rw [← coeff_zero_eq_constantCoeff, axis, coeff_map, coeff_zero_eq_constantCoeff, coeff_zero_eq_constantCoeff]
  rfl

lemma axis_Dx (f : Sheet) : derivative (axis f) = axis (Dx f) := by
  apply PowerSeries.ext
  intro n
  simp only [axis, coeff_derivative, coeff_map, coeff_Dx, map_mul, map_add, map_natCast, map_one]

lemma axis_real (r : ℝ) : axis (real r) = C r := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0 <;> simp [axis, real, coeff_C, hn]

lemma rescale_derivative (δ : ℝ) (f : Curve) :
    derivative (rescale δ f) = C δ * rescale δ (derivative f) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, coeff_C_mul, coeff_rescale, coeff_rescale, coeff_derivative, pow_succ]
  ring

lemma rescale_constant (δ r : ℝ) : rescale δ (C r) = C r := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0 <;> simp [coeff_C, hn]

lemma series_rescale (δ : ℝ) (f : Curve) :
    series (rescale δ f) = sscale δ (series f) :=
  funext fun n => coeff_rescale f δ n

lemma summable_axis {f : Sheet} {ε : ℝ} (h : Converges f ε) : WMem (ε/2) (series (axis f)) := by
  obtain ⟨hr,he,M,hm,hf⟩ := h
  have hh : Summable fun n : ℕ => M * ((1/2 : ℝ)^n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2 : ℝ) < 1)).mul_left _
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ hh
  intro n
  have h0 : series (axis f) n = rows f n 0 := by
    simp [series, axis, rows, coeff_map, coeff_zero_eq_constantCoeff]
  have hl := (mul_le_mul_of_nonneg_right (abs_eval0_le_wnorm hr.le (hf n).1)
    (pow_nonneg he.le n)).trans (hf n).2
  rw [h0, div_eq_mul_one_div ε, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hl (by positivity)

lemma rescale_good {f : Sheet} {ε δ : ℝ} (h : Converges f ε) (hd : 0 < δ)
    (hle : δ * (R0+1) ≤ ε/2) :
    WMem (R0+1) (series (rescale δ (axis f))) := by
  rw [series_rescale]
  exact (wmem_and_wnorm_sscale hd.le (by have := Rpos; positivity) (half_pos h.2.1)
    hle (summable_axis h)).1

def Prepared (f : Curve) : Prop := Good f ∧ Good (derivative f) ∧ Good (derivative (derivative f))

lemma prepared {f : Sheet} {ε δ : ℝ} (h : Converges f ε) (hd : 0 < δ)
    (hle : δ * (R0+1) ≤ ε/2) : Prepared (rescale δ (axis f)) := by
  have h0 := rescale_good h hd hle
  have hR := Rpos
  have h1 := wmem_sderiv (r := R0+1/2) (by positivity) (by linarith) h0
  refine ⟨wmem_mono hR.le (by linarith) h0, ?_, ?_⟩
  · rw [Good, series_derivative]
    exact wmem_mono hR.le (by linarith) h1
  rw [Good, series_derivative, series_derivative]
  exact wmem_sderiv hR.le (by linarith) h1

lemma common_scaling {ι : Type} {f : ι → Sheet} {ε : ℝ}
    (hε : 0 < ε) (h : ∀ i, Converges (f i) ε) :
    ∃ δ > 0, ∀ i, Prepared (rescale δ (axis (f i))) := by
  have hR := Rpos
  have he : 0 < R0+1 := by positivity
  exact ⟨ε/2/(R0+1), by positivity, fun i => prepared (h i) (by positivity)
    (div_mul_cancel₀ _ he.ne').le⟩

end Wave3.Width.Powers
end
