module

public import MassGap.Bending.Spectrum
public import MassGap.Descent.Transfer
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Filter Topology YMMassGap.Bending
open scoped RealInnerProductSpace
namespace YMMassGap.Feedback

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (K : Submodule ℝ H) [K.HasOrthogonalProjection]

def flexibility (x : H) := ‖x - K.starProjection x‖^2

theorem fitted (x : H) : K.starProjection x ∈ K :=
  (K.orthogonalProjectionOnto x).property

theorem split (x : H) : ‖K.starProjection x‖^2 + flexibility K x = ‖x‖^2 := by
  have he := (K.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal
    (K:=K) x) _ (fitted K x)
  have he' := norm_add_sq_real (K.starProjection x) (x-K.starProjection x)
  rw [he,add_sub_cancel] at he'
  unfold flexibility
  linarith

theorem predictor {x y : H} (hy : y ∈ K) :
    ⟪y,x⟫^2 ≤ ‖y‖^2 * (‖x‖^2 - flexibility K x) := by
  have he := (K.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal
    (K:=K) x) _ hy
  rw [inner_sub_right] at he
  rw [sub_eq_zero.mp he,← split K x,add_sub_cancel_right,sq]
  simpa only [real_inner_self_eq_norm_sq] using real_inner_mul_inner_self_le y (K.starProjection x)

theorem resample (U : H →ₗᵢ[ℝ] H) (hu : ∀ p ∈ K, U p = p) (x : H) :
    ‖U x - x‖^2 ≤ 4 * flexibility K x := by
  have h := norm_sub_le_norm_sub_add_norm_sub (U x) (K.starProjection x) x
  have h₁ : ‖U x - K.starProjection x‖ = ‖x-K.starProjection x‖ := by
    conv_lhs => rhs; rw [← hu _ (fitted K x)]
    rw [← map_sub,LinearIsometry.norm_map]
  rw [h₁,norm_sub_rev (K.starProjection x)] at h
  unfold flexibility
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2]

structure Slice (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Submodule ℝ H) (a b : ℝ) where
  left : H
  mid : H
  right : H
  lmem : left ∈ K
  rmem : right ∈ K
  lu : ‖left‖ = 1
  mu : ‖mid‖ = 1
  ru : ‖right‖ = 1
  lm : ⟪left,mid⟫ = a
  rm : ⟪right,mid⟫ = a
  lr : ⟪left,right⟫ = b

variable {K} {a b : ℝ}

theorem Slice.bound (B : Slice H K a b) :
    2*a^2 ≤ (1+b)*(1-flexibility K B.mid) := by
  have h := predictor K (x:=B.mid) (K.add_mem B.lmem B.rmem)
  rw [inner_add_left,B.lm,B.rm,norm_add_sq_real,B.lu,B.ru,B.lr,B.mu] at h
  linarith only [h]

def corr (S : Spectrum) (h t : ℝ) := S.D (t+h) / S.D t

abbrev Path (S : Spectrum) (K : Submodule ℝ H) (h : ℝ) :=
  ∀ t : ℝ, S.cut < t → Slice H K (corr S h t) (corr S (2*h) t)

theorem corr_limit (S : Spectrum) {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (corr S h) atTop (𝓝 (exp (-h*S.edge))) := by
  apply S.moving_ratio (r := fun t => t+h) (Eventually.of_forall fun _ => le_add_of_nonneg_right hh)
  simp

variable {S : Spectrum} {h η : ℝ}

end YMMassGap.Feedback
