module

public import gromov.quantum.gtg.fields.surface
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ENNReal Topology
open Set Real MeasureTheory Measure
namespace Gromov.Quantum.GTG.Fields

set_option linter.unusedSectionVars false

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable (H : Measure G) [IsProbabilityMeasure H] [H.IsMulLeftInvariant] [H.IsMulRightInvariant]

/-- Transport is untouched with probability exp(-κt) and uniform otherwise. -/
def jumpLaw (κ t : ℝ) : Measure G :=
  ENNReal.ofReal (exp (-κ*t)) • dirac 1 + ENNReal.ofReal (1-exp (-κ*t)) • H

theorem uniform_square : H ∗ₘ H = H := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_mconv hf]
  simp [lintegral_mul_left_eq_self]

theorem uniform_central (g : G) : H.map (fun h => g*h*g⁻¹) = H := by
  have h1 : Measurable fun x : G => g*x := (continuous_const_mul g).measurable
  have h2 : Measurable fun x : G => x*g⁻¹ := (continuous_mul_const g⁻¹).measurable
  have e : (fun h => g*h*g⁻¹) = (fun x : G => x*g⁻¹) ∘ fun x => g*x := rfl
  rw [e, ← Measure.map_map h2 h1, map_mul_left_eq_self, map_mul_right_eq_self]

/-- A pure-jump planar gauge theory on every compact group. It is not the Gaussian
Yang–Mills law, whose transport is a Brownian motion on the group. -/
def jump (κ : ℝ) (hκ : 0 ≤ κ) : Surface G where
  law := jumpLaw H κ
  prob t ht := ⟨by
    have h : exp (-κ*t) ≤ 1 := exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hκ ht])
    simp only [jumpLaw, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (exp_pos _).le (sub_nonneg.mpr h)]
    simp⟩
  zero := by simp [jumpLaw]
  glue s t hs ht := by
    have h1 : 0 ≤ 1-exp (-κ*s) := sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hκ hs]))
    have h2 : 0 ≤ 1-exp (-κ*t) := sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hκ ht]))
    have p1 := (exp_pos (-κ*s)).le
    have p2 := (exp_pos (-κ*t)).le
    have : IsFiniteMeasure (ENNReal.ofReal (exp (-κ*s)) • dirac (1:G)) :=
      (dirac (1:G)).smul_finite ENNReal.ofReal_ne_top
    have : IsFiniteMeasure (ENNReal.ofReal (exp (-κ*t)) • dirac (1:G)) :=
      (dirac (1:G)).smul_finite ENNReal.ofReal_ne_top
    have : IsFiniteMeasure (ENNReal.ofReal (1-exp (-κ*s)) • H) := H.smul_finite ENNReal.ofReal_ne_top
    have : IsFiniteMeasure (ENNReal.ofReal (1-exp (-κ*t)) • H) := H.smul_finite ENNReal.ofReal_ne_top
    have e1 : ENNReal.ofReal (exp (-κ*(s+t))) =
        ENNReal.ofReal (exp (-κ*s)) * ENNReal.ofReal (exp (-κ*t)) := by
      rw [← ENNReal.ofReal_mul p1, ← exp_add]
      ring_nf
    have e2 : ENNReal.ofReal (1-exp (-κ*(s+t))) =
        ENNReal.ofReal (exp (-κ*s)) * ENNReal.ofReal (1-exp (-κ*t)) +
        (ENNReal.ofReal (1-exp (-κ*s)) * ENNReal.ofReal (exp (-κ*t)) +
          ENNReal.ofReal (1-exp (-κ*s)) * ENNReal.ofReal (1-exp (-κ*t))) := by
      rw [← ENNReal.ofReal_mul p1, ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h1,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        show -κ*(s+t) = -κ*s+-κ*t by ring, exp_add]
      congr 1
      ring
    unfold jumpLaw
    rw [add_mconv, mconv_add, mconv_add]
    simp only [mconv_smul_left, mconv_smul_right, dirac_one_mconv, mconv_dirac_one,
      uniform_square H, smul_smul]
    rw [e1, e2, add_smul, add_smul, add_assoc]
    simp only [mul_comm (ENNReal.ofReal (exp (-κ*t))), mul_comm (ENNReal.ofReal (1-exp (-κ*t)))]
  central t _ g := by
    have hm : Measurable fun x : G => g*x*g⁻¹ :=
      (by fun_prop : Continuous fun x : G => g*x*g⁻¹).measurable
    unfold jumpLaw
    rw [Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
      map_dirac' hm, uniform_central H]
    simp

theorem jump_spreads {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) :
    (jump H κ hκ.le).Spreads H a (1-exp (-κ*a)) :=
  ⟨ha,sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith only [mul_pos hκ ha])),
    sub_le_self _ (exp_pos _).le,_,add_comm _ _⟩

/-- Every centered reading decays at exactly the rate κ per unit area. -/
theorem jump_exact {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t) {f : G → ℝ} (hf : Continuous f) (g : G) :
    (jump H κ hκ).move t f g-∫ x, f x ∂H = exp (-κ*t)*(f g-∫ x, f x ∂H) := by
  have h : 0 ≤ 1-exp (-κ*t) := sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hκ ht]))
  have hg : Continuous fun h => f (g*h) := hf.comp (continuous_const_mul g)
  have : IsFiniteMeasure (ENNReal.ofReal (exp (-κ*t)) • dirac (1:G)) :=
    (dirac (1:G)).smul_finite ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ENNReal.ofReal (1-exp (-κ*t)) • H) := H.smul_finite ENNReal.ofReal_ne_top
  change (∫ h, f (g*h) ∂jumpLaw H κ t)-_ = _
  unfold jumpLaw
  rw [integral_add_measure (Surface.integrable hg) (Surface.integrable hg),
    integral_smul_measure, integral_smul_measure, integral_dirac' _ _ hg.stronglyMeasurable,
    integral_mul_left_eq_self f g, ENNReal.toReal_ofReal (exp_pos _).le, ENNReal.toReal_ofReal h,
    mul_one, smul_eq_mul, smul_eq_mul]
  ring

end Gromov.Quantum.GTG.Fields
