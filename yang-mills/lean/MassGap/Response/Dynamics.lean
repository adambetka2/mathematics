module

public import MassGap.Response.Floor
public import MassGap.Feedback.Edge

@[expose] public section
noncomputable section
set_option autoImplicit false
open Gromov.Quantum.Transfer Real Filter Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Response

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : H →L[ℝ] H} {Ω : H}

theorem lower (B : Block T Ω) (x u : H) :
    ‖x‖^2 - ⟪x,T x⟫ ≤ loss T x u := by
  have he := B.pos (x - (2:ℝ) • u)
  rw [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,← B.symm x u,real_inner_comm (T x) u] at he
  have hu := sq_nonneg ‖u-T u‖
  rw [norm_sub_sq_real] at hu
  unfold loss
  linarith only [he,hu]

theorem midpoint_loss (B : Block T Ω) (x : H) :
    loss T x ((1/2:ℝ) • x) = 3*‖x‖^2/2 - 2*⟪x,T x⟫ + ⟪x,T (T x)⟫/2 := by
  rw [loss,real_inner_smul_right,real_inner_comm x (T x),map_smul,norm_smul,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),← B.symm x (T x),real_inner_self_eq_norm_sq]
  ring

theorem upper (B : Block T Ω) {x u : H} (hu : normal T x u) :
    loss T x u ≤ 3*‖x‖^2/2 - 2*⟪x,T x⟫ + ⟪x,T (T x)⟫/2 := by
  rw [← midpoint_loss B,remainder B hu ((1/2:ℝ) • x)]
  linarith only [sq_nonneg ‖(1/2:ℝ) • x - u‖,sq_nonneg ‖T ((1/2:ℝ) • x - u)‖]

theorem conditional_split {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] (x u : H)
    (l y r : E) (hl : l ∈ K) (hr : r ∈ K)
    (nl : ‖l‖ = ‖u‖) (nr : ‖r‖ = ‖u‖) (ny : ‖y‖ = ‖x‖)
    (hy : ⟪l,y⟫ = ⟪T x,u⟫) (hz : ⟪r,y⟫ = ⟪T x,u⟫) (hb : ⟪l,r⟫ = ‖T u‖^2) :
    loss T x u = Feedback.flexibility K y + ‖K.starProjection y - (l+r)‖^2 := by
  have he := Feedback.split K (y-(l+r))
  have hs : Feedback.flexibility K (y-(l+r)) = Feedback.flexibility K y := by
    unfold Feedback.flexibility
    rw [map_sub,Submodule.starProjection_eq_self_iff.mpr (K.add_mem hl hr),sub_sub_sub_cancel_right]
  rw [hs,map_sub,Submodule.starProjection_eq_self_iff.mpr (K.add_mem hl hr),
    norm_sub_sq_real y,real_inner_comm (l+r) y,inner_add_left,hy,hz,
    norm_add_sq_real,nl,nr,hb,ny] at he
  unfold loss
  linarith only [he]

theorem quantum_slope {U : ℝ → H →L[ℝ] H} (x : H) (u : ℝ → H) (c : ℝ → ℝ) {E : ℝ}
    (h₀ : c 0 = ‖x‖^2) (hd : Tendsto (Feedback.slopeCost c) (𝓝[>] 0) (𝓝 E))
    (hs : ∀ᶠ h in 𝓝[>] (0:ℝ), Block (U h) Ω ∧ normal (U h) x (u h) ∧
      c h = ⟪x,U h x⟫ ∧ c (2*h) = ⟪x,U h (U h x)⟫) :
    Tendsto (fun h => loss (U h) x (u h)/h) (𝓝[>] (0:ℝ)) (𝓝 E) := by
  let f (h : ℝ) := 3*c 0/2 - 2*c h + c (2*h)/2
  have hu : Tendsto (fun h => f h/h) (𝓝[>] (0:ℝ)) (𝓝 E) :=
    Feedback.infinitesimal (M:=0) hd (Eventually.of_forall fun _ => by simp [Feedback.Short,f])
  have hp : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hd hu
  · filter_upwards [hp,hs] with h hh hspec
    rw [Feedback.slopeCost,h₀,hspec.2.2.1]
    exact div_le_div_of_nonneg_right (lower hspec.1 x (u h)) hh.le
  · filter_upwards [hp,hs] with h hh hspec
    unfold f
    rw [h₀,hspec.2.2.1,hspec.2.2.2]
    exact div_le_div_of_nonneg_right (upper hspec.1 hspec.2.1) hh.le

end YMMassGap.Response
