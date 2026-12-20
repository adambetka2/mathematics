module

public import gromov.quantum.gtg.collective
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
namespace Gromov.Quantum.GTG

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
variable {ι : Type*} [Fintype ι] {L : ℝ} {w : ι → K} {j : ι → H}

theorem project (U : Submodule ℝ H) [U.HasOrthogonalProjection] (x : H) :
    Best U x (U.starProjection x) :=
  ⟨U.starProjection_apply_mem x, fun y hy => U.starProjection_inner_eq_zero x y hy⟩

/-- Exact dual alternative for attained least squares. -/
theorem Best.obstructed {U : Submodule ℝ H} {x u : H} (h : Best U x u) :
    x ∉ U ↔ ∃ z : H, (∀ y ∈ U, ⟪z,y⟫ = 0) ∧ 0 < ⟪z,x⟫ := by
  constructor
  · intro hn
    have hz : x-u ≠ 0 := sub_ne_zero.mpr (fun he => hn (he.symm ▸ h.mem))
    refine ⟨x-u,h.normal,?_⟩
    have he := real_inner_self_eq_norm_sq (x-u)
    rw [inner_sub_right, h.normal _ h.mem, sub_zero] at he
    rw [he]
    exact pow_pos (norm_pos_iff.mpr hz) _
  · rintro ⟨z,hz,hp⟩ hx
    exact (ne_of_gt hp) (hz x hx)

/-- When B is the quadratic coefficient along a tangent, this bounds every
second-order repair, even if the range of D is not closed. -/
theorem quartic (D : K →ₗ[ℝ] H) (B : K →ₗ[ℝ] K →ₗ[ℝ] H)
    (hw : Overlap j L) (hL : 0 ≤ L) (null : ∀ i y, ⟪j i,D y⟫ = 0)
    (v y : K) (t : ℝ) :
    t^4 * power (response j (B v v)) ≤ L * ‖B (t • v) (t • v) + D y‖^2 := by
  have he := hw.residual hL (U := LinearMap.range D)
    (fun i _ ⟨z,hz⟩ => hz ▸ null i z) (B (t • v) (t • v))
    (show -D y ∈ LinearMap.range D from ⟨-y,map_neg D y⟩)
  rw [sub_neg_eq_add] at he
  refine le_trans (le_of_eq ?_) he
  simp only [power, response, map_smul, LinearMap.smul_apply, real_inner_smul_right, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end Gromov.Quantum.GTG
