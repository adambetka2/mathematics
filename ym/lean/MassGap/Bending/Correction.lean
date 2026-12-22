module

public import Gromov.Physics.Einstein.FlatCorrection.Solver
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false
open Gromov.Physics.Einstein.FlatCorrection
namespace YMMassGap.Bending.Correction

theorem transverse {h : H02 Sym2Tensor} {D : Fin 3 → Fin 3 → L2R3 ℝ}
    (hr : ∀ a b i j : Fin 3, compL2R3 (Sym2Tensor.entryCLM i j) (h.1.d2 a b) =
      if i = 0 ∧ j = 0 then D a b else 0) :
    weakLinH h = -(D 1 1 + D 2 2) := by
  rw [weakLinH_apply]
  simp [hr,Fin.sum_univ_succ]

theorem admissible {q : L2B ℝ} (h : ∀ i, momentH i q = 0) :
    weakLinH (S_H q) = zeroExt q := by
  rw [weakLinH_S_H,projH_apply]
  simp [h]

theorem range_iff (q : L2B ℝ) :
    (∃ h : H02 Sym2Tensor, weakLinH h = zeroExt q) ↔ ∀ i, momentH i q = 0 := by
  constructor
  · rintro ⟨h,hh⟩ i
    simpa only [hh,restrictB_zeroExt] using weakLinH_moment_eq_zero h i
  · exact fun h => ⟨S_H q,admissible h⟩

def visible (h : H02 Sym2Tensor) := S_H (restrictB (weakLinH h))

theorem same_source (h : H02 Sym2Tensor) : weakLinH (visible h) = weakLinH h := by
  rw [visible,admissible (weakLinH_moment_eq_zero h)]
  exact zeroExt_restrictB_of_supportedInB (weakLinH_supportedInB h)

theorem split (h : H02 Sym2Tensor) :
    visible (visible h) = visible h ∧ weakLinH (h-visible h) = 0 ∧
    ‖visible h‖ ≤ C_H * ‖restrictB (weakLinH h)‖ := by
  refine ⟨?_,?_,S_H_norm_le _⟩
  · change S_H (restrictB (weakLinH (visible h))) = _
    rw [same_source];rfl
  · rw [map_sub,same_source,sub_self]

theorem family {ι : Type*} [Fintype ι] (q : ι → L2B ℝ) (h : ∀ j i, momentH i (q j) = 0) :
    (∀ j, weakLinH (S_H (q j)) = zeroExt (q j)) ∧
    ∑ j, ‖S_H (q j)‖^2 ≤ C_H^2 * ∑ j, ‖q j‖^2 := by
  refine ⟨fun j => admissible (h j),?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (S_H_norm_le _) _

theorem corners (a b c d : L2B ℝ)
    (h : ∀ i, momentH i a + momentH i d = momentH i b + momentH i c) :
    weakLinH (S_H (a-b-c+d)) = zeroExt (a-b-c+d) := by
  apply admissible
  intro i
  simp only [map_add,map_sub]
  linarith only [h i]

end YMMassGap.Bending.Correction
