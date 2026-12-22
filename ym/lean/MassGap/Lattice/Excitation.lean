module

public import MassGap.Lattice.Excitation.Defs
public import MassGap.Lattice.Excitation.HaarMoments
public import MassGap.Lattice.Excitation.Variance
public import MassGap.Lattice.Excitation.OneStep

@[expose] public section

set_option autoImplicit false
noncomputable section

open Filter Topology
open scoped RealInnerProductSpace

namespace YMMassGap.Excitation

theorem wilson4D_excitation :
    (∀ {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72),
      plaqExcitedVec β hβ ≠ 0 ∧
      inner ℝ (plaqExcitedVec β hβ) (osVac (wilson4DInfiniteOS β hβ)) = 0 ∧
      (1 / 4 : ℝ) * Real.exp (-12 * β) ≤ ‖plaqExcitedVec β hβ‖ ^ 2) ∧
    (inner ℝ zeroPlaqVec (osVac wilson4DZeroCouplingOS) = 0 ∧
      ‖zeroPlaqVec‖ ^ 2 = 1 / 4 ∧
      zeroPlaqVec ≠ 0 ∧
      inner ℝ zeroPlaqVec (osTransfer wilson4DZeroCouplingOS zeroPlaqVec) = 0 ∧
      osTransfer wilson4DZeroCouplingOS zeroPlaqVec = 0) ∧
    (0 < betaStar ∧ betaStar ≤ 1 / 72) ∧
    (∀ {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72), β < betaStar →
      (1 / 4096 : ℝ) * β ^ 4 ≤
          inner ℝ (plaqExcitedVec β hβ)
            (osTransfer (wilson4DInfiniteOS β hβ) (plaqExcitedVec β hβ)) ∧
        inner ℝ (plaqExcitedVec β hβ)
            (osTransfer (wilson4DInfiniteOS β hβ) (plaqExcitedVec β hβ)) ≤
          72 * β * ‖plaqExcitedVec β hβ‖ ^ 2 ∧
        osTransfer (wilson4DInfiniteOS β hβ) (plaqExcitedVec β hβ) ≠ 0 ∧
        (∀ k : ℕ, inner ℝ (plaqExcitedVec β hβ)
            ((osTransfer (wilson4DInfiniteOS β hβ))^[k] (plaqExcitedVec β hβ)) ≤
          (72 * β) ^ k * ‖plaqExcitedVec β hβ‖ ^ 2) ∧
        (∀ (S : ContinuousOSSystem) (a : ℕ → ℝ),
          Survival.Scaling S (fun _ => wilson4DInfiniteOS β hβ) a → ¬ Survival.Survives S)) := by
  refine ⟨fun hβ => wilson4D_plaq_excited_nonzero hβ,
    wilson4D_zero_coupling_control,
    ⟨betaStar_pos, betaStar_le⟩,
    fun hβ hsmall => ?_⟩
  have hfs := wilson4D_fixed_lattice_vs_physical_survival hβ hsmall
  have hpos := wilson4D_plaq_one_step_pos hβ hsmall
  exact ⟨hfs.1, hfs.2.1, hpos.2, hfs.2.2.1, hfs.2.2.2⟩

end YMMassGap.Excitation
end
