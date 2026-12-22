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

def Retains (B : Path S K h) (η : ℝ) : Prop :=
  ∃ᶠ t in atTop, ∃ ht : S.cut < t, η ≤ flexibility K (B t ht).mid

theorem ratio (B : Path S K h) (hh : 0 < h) (hf : Retains B η) :
    (1+η) * exp (-(2*h*S.edge)) ≤ 1-η := by
  have h₁ := corr_limit S hh.le
  have h₂ := corr_limit S (show 0 ≤ 2*h by positivity)
  have h₃ := ((h₁.pow 2).const_mul 2).sub ((h₂.const_add 1).mul_const (1-η))
  have hu : 2 * exp (-h*S.edge)^2 - (1 + exp (-(2*h)*S.edge))*(1-η) ≤ 0 := by
    by_contra! hfail
    obtain ⟨t,⟨ht,hflex⟩,ht'⟩ := (hf.and_eventually (h₃.eventually_const_lt hfail)).exists
    have hc : 0 ≤ corr S (2*h) t :=
      div_nonneg (S.pos (by linarith : S.cut < t+2*h)).le (S.pos ht).le
    have hm := mul_le_mul_of_nonneg_left hflex (show 0 ≤ 1+corr S (2*h) t by linarith)
    change 0 < 2 * corr S h t ^2 - (1+corr S (2*h) t)*(1-η) at ht'
    linarith only [(B t ht).bound,hm,ht']
  rw [sq,← exp_add,show -h*S.edge+-h*S.edge = -(2*h*S.edge) by ring,
      show -(2*h)*S.edge = -(2*h*S.edge) by ring] at hu
  linarith only [hu]

theorem detector (B : Path S K h) (hh : 0 < h) (hf : Retains B η)
    (hi : 0 < η) (hl : η < 1) :
    log ((1+η)/(1-η))/(2*h) ≤ S.edge := by
  have he := ratio B hh hf
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at he
  rw [div_le_iff₀ (by positivity),Real.log_le_iff_le_exp (by
    exact div_pos (by linarith) (by linarith)),div_le_iff₀ (by linarith)]
  rwa [mul_comm S.edge,mul_comm _ (1-η)]

theorem sector {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    {m : ℝ} (B : Path S K h) (hh : 0 < h) (hf : Retains B η)
    (hi : 0 < η) (hl : η < 1) (hp : Descent.Completion.HasPackets V m S.edge) :
    0 < log ((1+η)/(1-η))/(4*h) ∧ log ((1+η)/(1-η))/(4*h) ≤ m := by
  have hl' : 0 < log ((1+η)/(1-η)) := log_pos
    ((one_lt_div (by linarith : 0 < 1-η)).mpr (by linarith))
  refine ⟨by positivity,?_⟩
  have he := detector B hh hf hi hl
  rw [div_le_iff₀ (by positivity)] at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_right (Descent.Completion.threshold hp) hh.le]

theorem free_edge (B : Path S K h) (hh : 0 < h) (hz : S.edge = 0)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ t in atTop, ∀ ht : S.cut < t, flexibility K (B t ht).mid < ε := by
  by_contra hn
  have hf : Retains B ε := (not_eventually.mp hn).mono (by
    intro t ht
    push Not at ht
    exact ht)
  have he' := ratio B hh hf
  rw [hz,mul_zero,neg_zero,exp_zero] at he'
  linarith

theorem by_resampling (B : Path S K h) (hh : 0 < h)
    (hi : 0 < η) (hl : η < 1)
    (hr : ∃ᶠ t in atTop, ∃ (ht : S.cut < t) (U : H →ₗᵢ[ℝ] H),
      (∀ p ∈ K, U p = p) ∧ 4*η ≤ ‖U (B t ht).mid - (B t ht).mid‖^2) :
    log ((1+η)/(1-η))/(2*h) ≤ S.edge := by
  refine detector B hh ?_ hi hl
  apply hr.mono
  rintro t ⟨ht,U,hu,hchange⟩
  exact ⟨ht,by linarith only [hchange,resample K U hu (B t ht).mid]⟩

end YMMassGap.Feedback
