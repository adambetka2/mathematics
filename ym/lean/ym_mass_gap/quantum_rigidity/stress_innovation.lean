module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Optimal odd trials and the two pin losses (stress-innovation.md §§2–3)

Use complex path-space geometry. In (3), S represents all slab observables
and R is the reflection of the slab. In (4), P represents the common
endpoints. The probabilistic identifications of these projections with
conditional means are separate from the geometry below.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ComplexInnerProductSpace
namespace YMMassGap.StressInnovation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def score (M W : E) := 2 * ‖⟪W, M⟫‖^2 / ‖W‖^2

section Slab
variable (S : Submodule ℂ E) [S.HasOrthogonalProjection] (R : E →ₗᵢ[ℂ] E)

def difference (M : E) := S.starProjection M - R (S.starProjection M)

theorem odd_pairing (M W : E) (hw : W ∈ S) (ho : R W = -W) :
    ⟪W, difference S R M⟫ = 2 * ⟪W, M⟫ := by
  have p := S.inner_starProjection_left_eq_right W M
  rw [Submodule.starProjection_eq_self_iff.mpr hw] at p
  have e := R.inner_map_map W (S.starProjection M)
  rw [ho, inner_neg_left, ← p] at e
  rw [difference, inner_sub_right, ← p, sub_eq_add_neg, e, two_mul]

/-- Equation (3) is a maximum, even if the maximizing difference is zero. -/
theorem slab_optimum (M : E) (inv : Function.Involutive R)
    (stable : ∀ X ∈ S, R X ∈ S) :
    IsGreatest {r : ℝ | ∃ W ∈ S, R W = -W ∧ score M W = r}
      (‖difference S R M‖^2 / 2) := by
  let A := difference S R M
  have mem : A ∈ S := S.sub_mem (S.starProjection_apply_mem M)
    (stable _ (S.starProjection_apply_mem M))
  have odd : R A = -A := by simp only [A, difference, map_sub, inv _, neg_sub]
  have eq (W : E) (hw : W ∈ S) (ho : R W = -W) :
      ‖⟪W,A⟫‖ = 2 * ‖⟪W,M⟫‖ := by
    rw [show A = difference S R M from rfl, odd_pairing S R M W hw ho, norm_mul]
    norm_num
  constructor
  · refine ⟨A, mem, odd, ?_⟩
    change score M A = ‖A‖^2 / 2
    by_cases h : A = 0
    · simp [score,h]
    have e := eq A mem odd
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg A)] at e
    unfold score
    field_simp
    nlinarith only [congrArg (fun x : ℝ => x^2) e]
  · rintro r ⟨W,hw,ho,rfl⟩
    by_cases h : W = 0
    · simp only [score,h,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,div_zero]
      positivity
    have e := norm_inner_le_norm (𝕜 := ℂ) W A
    rw [eq W hw ho] at e
    change score M W ≤ ‖A‖^2 / 2
    unfold score
    field_simp
    nlinarith only [pow_le_pow_left₀ (by positivity) e 2]

end Slab

section Pins
variable (P : Submodule ℂ E) [P.HasOrthogonalProjection]

/-- Equation (4) retains the loss from the far boundary with its negative sign. -/
theorem pin_difference (F H : E) (common : P.starProjection F = P.starProjection H) :
    ‖F‖^2 - ‖H‖^2 = ‖F - P.starProjection F‖^2 - ‖H - P.starProjection F‖^2 := by
  have split (X : E) : ‖X‖^2 = ‖X-P.starProjection X‖^2 + ‖P.starProjection X‖^2 := by
    simpa only [sub_add_cancel,sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      _ _ (Submodule.starProjection_inner_eq_zero X _ (P.starProjection_apply_mem X))
  have h := split H
  rw [← common] at h
  linarith only [split F,h]

/-- The gap in the lower test is the sum of two explicit squared errors. -/
theorem pin_remainder (F H Z g : E) (common : P.starProjection F = P.starProjection H)
    (hz : Z ∈ Pᗮ) (hg : g ∈ P) :
    ‖F‖^2 - ‖H‖^2 - (2 * (⟪Z,F⟫).re - ‖Z‖^2 - ‖H-g‖^2) =
      ‖Z - (F-P.starProjection F)‖^2 + ‖P.starProjection F-g‖^2 := by
  have orth : ⟪Z,P.starProjection F⟫ = 0 :=
    (P.mem_orthogonal' _).mp hz _ (P.starProjection_apply_mem F)
  have e : ⟪H - P.starProjection F, P.starProjection F-g⟫ = 0 := by
    rw [common]
    exact Submodule.starProjection_inner_eq_zero H _ (P.sub_mem (P.starProjection_apply_mem H) hg)
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ e
  simp only [sub_add_sub_cancel, ← sq] at h
  rw [pin_difference P F H common, h, norm_sub_sq (𝕜 := ℂ) Z, inner_sub_right, orth, sub_zero]
  change _ = ‖Z‖^2 - 2 * (⟪Z,F⟫).re + _ + _
  ring

theorem pin_lower (F H Z g : E) (common : P.starProjection F = P.starProjection H)
    (hz : Z ∈ Pᗮ) (hg : g ∈ P) :
    2 * (⟪Z,F⟫).re - ‖Z‖^2 - ‖H-g‖^2 ≤ ‖F‖^2 - ‖H‖^2 := by
  rw [← sub_nonneg, pin_remainder P F H Z g common hz hg]
  positivity

/-- The lower test is sharp for the near residual and the common predictor. -/
theorem pin_optimum (F H : E) (common : P.starProjection F = P.starProjection H) :
    IsGreatest {r : ℝ | ∃ Z ∈ Pᗮ, ∃ g ∈ P,
      2 * (⟪Z,F⟫).re - ‖Z‖^2 - ‖H-g‖^2 = r} (‖F‖^2 - ‖H‖^2) := by
  constructor
  · have hz : F - P.starProjection F ∈ Pᗮ := Submodule.sub_starProjection_mem_orthogonal F
    have hg := P.starProjection_apply_mem F
    refine ⟨_, hz, _, hg, ?_⟩
    symm
    apply sub_eq_zero.mp
    rw [pin_remainder P F H _ _ common hz hg]
    simp
  · rintro r ⟨Z,hz,g,hg,rfl⟩
    exact pin_lower P F H Z g common hz hg

end Pins
end YMMassGap.StressInnovation
