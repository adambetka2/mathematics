module

public import MassGap.Bending.Helix
public import MassGap.Bending.Boost
public import MassGap.Bending.Correction
public import MassGap.Descent.Stencil

@[expose] public section
noncomputable section
set_option autoImplicit false
open Gromov.Targets Gromov.Physics.Einstein.FlatCorrection
open YMMassGap.Bending

namespace YMMassGap.Descent
variable {A : Type*} [AddCommGroup A] [Module ℝ A]

theorem odd (J : Jet A) (u : ℝ) :
    J.spatial u - J.spatial (-u) = (4*u) • J.T01 := by
  unfold Jet.spatial
  module

def pair (J : Jet A) := J.spatial (1/4) - J.spatial (-(1/4))

theorem pair_eq (J : Jet A) : pair J = J.T01 := by
  rw [pair,odd,show (4:ℝ)*(1/4) = 1 by norm_num,one_smul]

theorem helical_pair (J : Jet A) {a ω : ℝ} (d : ℝ) (ha : a ≠ 0) (ho : ω ≠ 0)
    {w : R 4 → ℝ} {x : R 4} (hw : DifferentiableAt ℝ w x) :
    variation (Helix.X a ω d) (Helix.Y (Helix.lift a ω w) ω) x 1 1 • pair J =
      (w x) • J.T01 := by
  rw [Helix.right_inverse d ha ho hw,pair_eq]
  simp [basisVector]

theorem corrected (f : ℕ → L2B ℝ) (n : ℕ)
    (h : ∀ i, momentH i (f (n+2)) + momentH i (f n) =
      momentH i (f (n+1)) + momentH i (f (n+1))) :
    weakLinH (S_H (bend f n)) = zeroExt (bend f n) ∧
    ‖S_H (bend f n)‖ ≤ C_H * ‖bend f n‖ := by
  have he : bend f n = f (n+2)-f (n+1)-f (n+1)+f n := by
    unfold bend diff
    rw [sub_sub_eq_add_sub]
    abel
  rw [he]
  exact ⟨Correction.corners _ _ _ _ h,S_H_norm_le _⟩

end YMMassGap.Descent
