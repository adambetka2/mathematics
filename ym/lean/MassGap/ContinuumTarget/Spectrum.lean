module

public import MassGap.ContinuumTarget.Probe
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Topology Filter
open Gromov.Physics

namespace YMMassGap.ContinuumTarget.Sector

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (S : Sector H) {Δ : ℝ}

def dualPoint (L : StrongDual ℝ X) : X := fun i => sign i * L (eVec i)

theorem mink_dual (L : StrongDual ℝ X) (p : X) : mink p (dualPoint L) = L p := by
  have he : (∑ i, p i • (eVec i : X)) = p := by
    ext j
    simp [Finset.sum_apply, eVec, Pi.single_apply]
  calc
    _ = ∑ i, L (p i • (eVec i : X)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      simp only [dualPoint, sign]
      split <;> ring
    _ = L p := by rw [← map_sum, he]

theorem characteristic (x : H) (L : StrongDual ℝ X) :
    charFunDual (S.law x) L = inner ℂ x (S.U (dualPoint L) x) := by
  rw [charFunDual_apply,S.fourier]
  simp_rw [mink_dual, mul_comm Complex.I]

theorem unique_law (x : H) (μ : Measure X) [IsFiniteMeasure μ]
    (h : ∀ a, inner ℂ x (S.U a x) =
      ∫ p, Complex.exp (Complex.I * (mink p a : ℂ)) ∂μ) : μ = S.law x := by
  have := S.finite x
  apply Measure.ext_of_charFunDual
  funext L
  rw [S.characteristic, h, charFunDual_apply]
  simp_rw [mink_dual, mul_comm Complex.I]

theorem split_coefficient (x : H) (a : X) :
    inner ℂ x (S.U a x) =
      inner ℂ (S.center x) (S.U a (S.center x)) + ((‖inner ℂ S.Ω x‖^2 : ℝ) : ℂ) := by
  have he : inner ℂ S.Ω (S.U a x) = inner ℂ S.Ω x := by
    simpa only [S.u_vac] using (S.U a).inner_map_map S.Ω x
  rw [show inner ℂ (S.center x) (S.U a (S.center x)) =
      inner ℂ (S.center x) (S.U a x) by
        conv_lhs => arg 3; rw [center, map_sub, map_smul, S.u_vac]
        rw [inner_sub_right,inner_smul_right, ← inner_conj_symm (S.center x) S.Ω, S.centered]
        simp]
  rw [center, inner_sub_left, inner_smul_left, he, Complex.conj_mul', Complex.ofReal_pow]
  ring

theorem law_split (x : H) :
    S.law x = S.law (S.center x) +
      ENNReal.ofReal (‖inner ℂ S.Ω x‖^2) • Measure.dirac 0 := by
  have := S.finite x
  have hc := S.finite (S.center x)
  have hd : IsFiniteMeasure (ENNReal.ofReal (‖inner ℂ S.Ω x‖^2) • Measure.dirac (0 : X)) :=
    ⟨by simp⟩
  apply Measure.ext_of_charFunDual
  funext L
  have hi (μ : Measure X) [IsFiniteMeasure μ] :
      Integrable (fun p => Complex.exp ((L p : ℂ)*Complex.I)) μ := by
    refine (integrable_const (1:ℝ)).mono'
      (show Continuous (fun p => Complex.exp ((L p : ℂ)*Complex.I)) by fun_prop).aestronglyMeasurable ?_
    exact Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le
  rw [S.characteristic, S.split_coefficient, ← S.characteristic,
    charFunDual_apply, charFunDual_apply, integral_add_measure (hi _) (hi _),
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _)]
  simp

def OpenGap (Δ : ℝ) : Prop :=
  0 < Δ ∧ ∀ x, S.law x {p | 0 < p 0 ∧ p 0 < Δ} = 0

theorem gap_iff_open : S.HasGap Δ ↔ S.OpenGap Δ := by
  constructor
  · intro h
    refine ⟨h.1,fun x => ?_⟩
    have hc := ae_iff.mp (h.2 (S.center x) (S.centered x))
    have hz : S.law (S.center x) {p | 0 < p 0 ∧ p 0 < Δ} = 0 :=
      measure_mono_null (fun _ hp => hp.2.not_ge) hc
    rw [S.law_split x, add_apply, hz, zero_add, smul_apply]
    simp
  · intro h
    refine ⟨h.1,fun x hx => ?_⟩
    have hn : ∀ᵐ p ∂S.law x, ¬ (0 < p 0 ∧ p 0 < Δ) := by
      simpa only [ae_iff,not_not] using h.2 x
    filter_upwards [S.no_extra_zero hx,hn] with p hp h' using
      le_of_not_gt (fun hl => h' ⟨hp,hl⟩)

end YMMassGap.ContinuumTarget.Sector
