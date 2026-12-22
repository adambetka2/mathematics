module

public import MassGap.Feedback.Bridge

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Filter Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Feedback

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (K : Submodule ℝ H) [K.HasOrthogonalProjection]

def correction (l y r : H) := ‖K.starProjection ((2:ℝ) • y - (l+r))‖^2

theorem midpoint {l y r : H} {d a b : ℝ} (hl : l ∈ K) (hr : r ∈ K)
    (nl : ‖l‖^2 = d) (ny : ‖y‖^2 = d) (nr : ‖r‖^2 = d)
    (hy : ⟪l,y⟫ = a) (hz : ⟪r,y⟫ = a) (hb : ⟪l,r⟫ = b) :
    flexibility K y + correction K l y r / 4 = 3*d/2 - 2*a + b/2 := by
  have he := split K ((2:ℝ) • y - (l+r))
  have hs : flexibility K ((2:ℝ) • y - (l+r)) = 4 * flexibility K y := by
    unfold flexibility
    rw [map_sub,map_smul,Submodule.starProjection_eq_self_iff.mpr (K.add_mem hl hr),
      sub_sub_sub_cancel_right,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [hs,norm_sub_sq_real,real_inner_smul_left,real_inner_comm (l+r) y,inner_add_left,hy,hz,
    norm_add_sq_real,nl,nr,hb,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    mul_pow,ny] at he
  unfold correction
  linarith only [he]

theorem exchange_error {l y r y' : H} {A B h : ℝ}
    (hs : ‖K.starProjection (y'-y)‖ ≤ A*h)
    (hm : ‖y+y'-(l+r)‖ ≤ B*h) :
    correction K l y r ≤ ((A+B)*h)^2 := by
  unfold correction
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [show (2:ℝ) • y - (l+r) = (y+y'-(l+r)) - (y'-y) by rw [two_smul]; abel,
      map_sub _ _ (y'-y),add_mul,add_comm (A*h)]
  exact (norm_sub_le _ _).trans (add_le_add
    ((K.norm_starProjection_apply_le _).trans hm) hs)

def slopeCost (c : ℝ → ℝ) (h : ℝ) := (c 0-c h)/h

def Short (c F : ℝ → ℝ) (M h : ℝ) : Prop :=
  0 ≤ 3*c 0/2 - 2*c h + c (2*h)/2 - F h ∧
  3*c 0/2 - 2*c h + c (2*h)/2 - F h ≤ (M*h)^2/4

theorem exchange {l y r y' : H} {c F : ℝ → ℝ} {A B h : ℝ}
    (hl : l ∈ K) (hr : r ∈ K)
    (nl : ‖l‖^2 = c 0) (ny : ‖y‖^2 = c 0) (nr : ‖r‖^2 = c 0)
    (hy : ⟪l,y⟫ = c h) (hz : ⟪r,y⟫ = c h) (hb : ⟪l,r⟫ = c (2*h))
    (hf : F h = flexibility K y)
    (hs : ‖K.starProjection (y'-y)‖ ≤ A*h)
    (hm : ‖y+y'-(l+r)‖ ≤ B*h) :
    Short c F (A+B) h := by
  unfold Short
  rw [hf,← midpoint K hl hr nl ny nr hy hz hb,add_sub_cancel_left]
  exact ⟨div_nonneg (sq_nonneg _) (by norm_num),div_le_div_of_nonneg_right
    (exchange_error K hs hm) (by norm_num)⟩

theorem infinitesimal {c F : ℝ → ℝ} {E M : ℝ}
    (hd : Tendsto (slopeCost c) (𝓝[>] 0) (𝓝 E))
    (hs : ∀ᶠ h in 𝓝[>] (0:ℝ), Short c F M h) :
    Tendsto (fun h => F h/h) (𝓝[>] (0:ℝ)) (𝓝 E) := by
  have hp : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  have hz : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h₂ : Tendsto (fun h : ℝ => 2*h) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hz.const_mul 2,
      hp.mono fun _ hh => mul_pos (by norm_num) hh⟩
  have hu : Tendsto (fun h => 2 * slopeCost c h - slopeCost c (2*h)) (𝓝[>] 0) (𝓝 E) := by
    simpa only [Function.comp_def,show 2*E-E=E by ring] using (hd.const_mul 2).sub (hd.comp h₂)
  have hlo := hu.sub ((hz.const_mul (M^2)).div_const 4)
  simp only [mul_zero,zero_div,sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hu
  · filter_upwards [hp,hs] with h hh hshort
    dsimp [slopeCost]
    field_simp
    linarith only [hshort.2]
  · filter_upwards [hp,hs] with h hh hshort
    dsimp [slopeCost]
    field_simp
    rw [mul_comm h 2]
    linarith only [hshort.1]

end YMMassGap.Feedback
