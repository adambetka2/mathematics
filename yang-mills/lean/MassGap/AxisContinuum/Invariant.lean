module

public import MassGap.AxisContinuum.Weak
public import MassGap.AxisContinuum.Translate
public import MassGap.ContinuumTarget.Spectrum

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open YMMassGap.ContinuumTarget

namespace YMMassGap.AxisContinuum

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {g : Gauge} {S : Sector H} {F : Fields g S} {T : Stress F} {P : Profiles}
  {N : ℕ} {U : Descent.Channel (H →L[ℝ] H) N} {s B M : ℝ} {x : H}

theorem translate_law (S : Sector H) (a : X) (x : H) : S.law (S.U a x) = S.law x := by
  have := S.finite x
  symm
  apply S.unique_law
  intro b
  rw [← S.fourier,← S.u_add,add_comm,S.u_add,(S.U a).inner_map_map]

theorem constant_pair {y d : H}
    (hd : ∀ (v : F.D) (t : ℝ), HasDerivAt
      (fun z : ℝ => inner ℂ (v : H) (S.U (space z) y))
      (inner ℂ (v : H) (S.U (space t) d)) t)
    (hz : ∀ t, inner ℂ x (S.U (space t) d) = 0) (t : ℝ) :
    inner ℂ x (S.U (space t) y) = inner ℂ x y := by
  let A := {v : H | ‖inner ℂ v (S.U (space t) y) - inner ℂ v y‖ ≤
    ‖v - x‖ * ‖d‖ * ‖t‖}
  have closed : IsClosed A :=
    isClosed_le (by exact ((continuous_id.inner continuous_const).sub
      (continuous_id.inner continuous_const)).norm) (by fun_prop)
  have incl : (F.D : Set H) ⊆ A := by
    intro w hw
    let v : F.D := ⟨w,hw⟩
    let f (z : ℝ) := inner ℂ (v : H) (S.U (space z) y)
    have bound (z : ℝ) (_ : z ∈ univ) : ‖deriv f z‖ ≤ ‖w-x‖ * ‖d‖ := by
      rw [show deriv f z = _ from (hd v z).deriv]
      have h := norm_inner_le_norm (𝕜 := ℂ) (w - x) (S.U (space z) d)
      rw [inner_sub_left,hz,sub_zero,(S.U (space z)).norm_map] at h
      exact h
    have h := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hd v z).differentiableAt) bound (mem_univ 0) (mem_univ t)
    have h0 : space 0 = 0 := zero_smul _ _
    rw [h0,S.u_zero,sub_zero] at h
    exact h
  have he : ‖inner ℂ x (S.U (space t) y) - inner ℂ x y‖ ≤
      ‖x - x‖ * ‖d‖ * ‖t‖ := closure_minimal incl closed (F.dense x)
  simpa [sub_eq_zero] using he

end YMMassGap.AxisContinuum
