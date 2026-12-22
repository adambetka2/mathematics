module

public import MassGap.Axis.Window
public import MassGap.Quantum.OSReconstruction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Set
namespace YMMassGap.Axis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {S : ContinuousOSSystem} {N : ℕ} {s : ℝ} {ι : OSContHilbert S →ₗᵢ[ℝ] H}
  {U : Descent.Channel (H →L[ℝ] H) N}
  {p h : H →L[ℝ] H} {B M : ℝ}

structure Spectral (S : ContinuousOSSystem) (ι : OSContHilbert S →ₗᵢ[ℝ] H) (s : ℝ)
    (U : Descent.Channel (H →L[ℝ] H) N)
    (h : H →L[ℝ] H) where
  scale : 0 < s
  μ : OSContHilbert S → Measure ℝ
  finite : ∀ x, IsFiniteMeasure (μ x)
  positive : ∀ x, inner ℝ x (osContVac S) = 0 → ∀ᵐ e ∂μ x, 0 < e
  laplace : ∀ x, inner ℝ x (osContVac S) = 0 → ∀ t : ℝ, 0 ≤ t →
    inner ℝ x (osContSemigroup S t x) = ∫ e, Real.exp (-(s*e)*t) ∂μ x
  moment : ∀ x, inner ℝ x (osContVac S) = 0 → ∀ j,
    inner ℝ (U.cut.P j (ι x)) (h (U.cut.P j (ι x))) =
      ∫ e in Ioc 0 (Descent.window j), e ∂μ x

namespace Spectral

variable (D : Spectral S ι s U h) {x : OSContHilbert S}
include D

theorem mass (hx : inner ℝ x (osContVac S) = 0) : (D.μ x).real univ = ‖x‖^2 := by
  have he := D.laplace x hx 0 le_rfl
  simpa only [osContSemigroup_zero, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    mul_zero, Real.exp_zero, integral_const, smul_eq_mul, mul_one] using he.symm

theorem integrable (hx : inner ℝ x (osContVac S) = 0) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun e => Real.exp (-(s*e)*t)) (D.μ x) := by
  have := D.finite x
  refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
  filter_upwards [D.positive x hx] with e he
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_pos D.scale he).le) ht

theorem exclusion (t : U.BandTest B M) (W : Local U (ι (osContVac S)) p) (R : Boost U p h)
    (hx : inner ℝ x (osContVac S) = 0) : ∀ᵐ e ∂D.μ x, 1/2 < e := by
  have := D.finite x
  have hm := first_moment t W R (ι x)
  simp_rw [D.moment x hx] at hm
  filter_upwards [no_light_weight (D.μ x) hm, D.positive x hx] with e he hp using he hp

theorem gap (test : U.BandTest B M) (W : Local U (ι (osContVac S)) p) (R : Boost U p h) :
    HasContinuousGap (osContSemigroup S) (osContVac S) (s/2) := by
  refine ⟨half_pos D.scale,osContVac_norm S,osContSemigroup_zero S,
    fun hs ht => osContSemigroup_add S hs ht,fun ht => osContSemigroup_vac S ht,
    fun ht => osContSemigroup_symm S ht,fun ht => osContSemigroup_nonneg S ht,
    fun ht => osContSemigroup_le_one S ht,?_⟩
  intro t ht x hx
  have := D.finite x
  rw [D.laplace x hx t ht]
  calc
    _ ≤ ∫ _e, Real.exp (-(s/2)*t) ∂D.μ x := by
      refine integral_mono_ae (D.integrable hx ht) (integrable_const _) ?_
      filter_upwards [D.exclusion test W R hx] with e he
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (neg_le_neg (by
        linarith only [mul_le_mul_of_nonneg_left he.le D.scale.le])) ht
    _ = _ := by rw [integral_const, D.mass hx, smul_eq_mul, mul_comm]

theorem decay (test : U.BandTest B M) (W : Local U (ι (osContVac S)) p) (R : Boost U p h) :
    OSContHasExpDecay S (s/2) :=
  (os_continuous_mass_gap_iff_exp_decay S _).mp (D.gap test W R)

theorem survival (hx : inner ℝ x (osContVac S) = 0) (hn : x ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) : 0 < inner ℝ x (osContSemigroup S t x) := by
  have := D.finite x
  rw [D.laplace x hx t ht]
  refine (integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) (D.integrable hx ht)).mpr ?_
  have hu : Function.support (fun e => Real.exp (-(s*e)*t)) = univ :=
    Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
  rw [hu]
  exact pos_iff_ne_zero.mpr fun he =>
    (sq_pos_of_pos (norm_pos_iff.mpr hn)).ne' ((D.mass hx).symm.trans
      (by simp [Measure.real, he]))

theorem bounded (hx : inner ℝ x (osContVac S) = 0) (hn : x ≠ 0) :
    BddAbove {m | HasContinuousGap (osContSemigroup S) (osContVac S) m} := by
  let c := inner ℝ x (osContSemigroup S 1 x) / ‖x‖^2
  have hnorm := sq_pos_of_pos (norm_pos_iff.mpr hn)
  have hc : 0 < c := div_pos (D.survival hx hn zero_le_one) hnorm
  refine ⟨-Real.log c, ?_⟩
  intro m hm
  obtain ⟨_,_,_,_,_,_,_,_,hbound⟩ := hm
  have hle : c ≤ Real.exp (-m) := (div_le_iff₀ hnorm).mpr (by
    simpa using hbound zero_le_one x hx)
  have hl := Real.log_le_log hc hle
  rw [Real.log_exp] at hl
  linarith

end Spectral
end YMMassGap.Axis
