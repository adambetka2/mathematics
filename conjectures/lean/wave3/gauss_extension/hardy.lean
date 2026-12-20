module
public import wave3.gauss_extension.scaling
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.FieldSimp
@[expose] public section
noncomputable section
namespace Wave3.Gauss
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ω : Set X} {R : ℝ} {φ : X → E} {A : Field E}

def scaled (R : ℝ) (φ : X → E) (x : X) := (weight R x)⁻¹ • φ x
def energy (R : ℝ) (φ : X → E) (x : X) := ‖φ x‖^2 / (R^2 + ‖x‖^2)

lemma weight_pos (hR : 0 < R) (x : X) : 0 < weight R x := by unfold weight; positivity
lemma weight_cont (R : ℝ) : Continuous (weight R) := by unfold weight; fun_prop

lemma scaled_sq (hR : 0 < R) (x : X) : ‖scaled R φ x‖^2 = energy R φ x := by
  rw [scaled,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (weight_pos hR x)),
    mul_pow,inv_pow,weight,Real.sq_sqrt (by positivity),energy,div_eq_inv_mul]

lemma Test.scaled_mem (h : Test φ) (hR : 0 < R) (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    MemLp (scaled R φ) 2 μ :=
  (((weight_cont R).inv₀ (fun x => (weight_pos hR x).ne')).smul h.1.continuous).memLp_of_hasCompactSupport
    h.2.smul_left

lemma Test.energy_smooth (h : Test φ) (hR : 0 < R) : ContDiff ℝ 1 (energy R φ) :=
  ((h.1.norm_sq ℝ).of_le (by simp)).div (contDiff_const.add (contDiff_id.norm_sq ℝ))
    (fun x => ne_of_gt (by positivity))

lemma Test.energy_support (h : Test φ) (R : ℝ) : HasCompactSupport (energy R φ) := by
  apply HasCompactSupport.of_support_subset_isCompact h.2.isCompact
  intro x hx
  apply subset_closure
  exact Function.mem_support.mpr fun hz => hx (by simp [energy,hz])

lemma Test.energy_deriv (h : Test φ) (hR : 0 < R) (x : X) :
    fderiv ℝ (energy R φ) x x =
      (2 * ⟪φ x,fderiv ℝ φ x x⟫ * (R^2 + ‖x‖^2) - ‖φ x‖^2 * (2 * ‖x‖^2)) /
        (R^2 + ‖x‖^2)^2 := by
  have ray : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const x
  have p := ((h.1.differentiable (by simp) ((1:ℝ) • x)).hasFDerivAt.comp_hasDerivAt 1 ray).norm_sq
  have q := ray.norm_sq.const_add (R^2)
  have he := ((h.energy_smooth hR).differentiable (by simp) ((1:ℝ) • x)).hasFDerivAt.comp_hasDerivAt 1 ray
  have hh := he.unique (p.div q (by dsimp; positivity))
  simpa only [one_smul,Function.comp_apply,real_inner_self_eq_norm_sq] using hh

lemma test_bound (hA : Skew A) (h : Test φ) (hR : 0 < R) (x : X) :
    ‖scaled R φ x‖^2 - ‖radial R A φ x‖^2 ≤
      4 * energy R φ x + fderiv ℝ (energy R φ) x x := by
  let d := fderiv ℝ φ x x + A x x (φ x)
  have he : ‖radial R A φ x‖^2 = ‖d‖^2 / (R^2 + ‖x‖^2) :=
    scaled_sq (φ := fun _ => d) hR x
  have hd : ⟪φ x,d⟫ = ⟪φ x,fderiv ℝ φ x x⟫ := by simp [d,inner_add_right,hA x x]
  have hq := sq_nonneg ‖φ x + d‖
  rw [norm_add_sq_real,hd] at hq
  rw [scaled_sq hR,he,h.energy_deriv hR,energy]
  have hp : 0 < R^2 + ‖x‖^2 := by positivity
  field_simp
  linarith only [mul_nonneg hq hp.le,mul_nonneg (sq_nonneg ‖φ x‖) (sq_nonneg R)]

lemma sq_integral {μ : Measure X} {f : X → E} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖^2 ∂μ) = ‖hf.toLp f‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

/-- Covariant Hardy inequality without a smallness restriction. -/
theorem hardy (ho : Exterior Ω) (hR : 0 < R) (hA : Skew A) (h : Test φ)
    (hr : MemLp (radial R A φ) 2 (volume.restrict Ω)) :
    ‖(h.scaled_mem hR (volume.restrict Ω)).toLp _‖ ≤ ‖hr.toLp _‖ := by
  have hs := h.scaled_mem hR (volume.restrict Ω)
  have h₁ := h.energy_smooth hR
  have h₂ := h.energy_support R
  have hi := (scaling_deriv (volume.restrict Ω) h₁ h₂).1
  have he : Integrable (energy R φ) (volume.restrict Ω) :=
    h₁.continuous.integrable_of_hasCompactSupport h₂
  have hsi := hs.integrable_norm_pow (p := 2) (by decide)
  have hri := hr.integrable_norm_pow (p := 2) (by decide)
  have hm := integral_mono (hsi.sub hri) ((he.const_mul 4).add hi) (test_bound hA h hR)
  rw [integral_sub' hsi hri,integral_add' (he.const_mul 4) hi,integral_const_mul,
    sq_integral hs,sq_integral hr] at hm
  have hc := scaling ho h₁ h₂ (fun x => by unfold energy; positivity)
  exact le_of_sq_le_sq (sub_nonpos.mp (hm.trans hc)) (norm_nonneg _)
end Wave3.Gauss
