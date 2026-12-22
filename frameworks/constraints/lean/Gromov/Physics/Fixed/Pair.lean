module

public import Gromov.Physics.Fixed.Estimate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Fixed
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Frames
open Projected Projected.Bridge Projected.Transfer Projected.Channels
open CostLaw

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

theorem pair (f : Source) (d : ℕ) (h₀ : Allowed f 0 d) (h₁ : Allowed f 1 d) :
    ∀ j, d + 1 < level j → basis f j = 0 := by
  intro j h
  rw [← selected_raw]
  fin_cases j
  · change d + 1 < 8 at h
    have a := h₀ 6 2 (by norm_num [index]; omega)
    simpa [row,selected] using a
  · change d + 1 < 8 at h
    have a := h₀ 7 2 (by norm_num [index]; omega)
    simpa [row,selected] using a
  · change d + 1 < 6 at h
    have a := h₀ 4 2 (by norm_num [index]; omega)
    simpa [row,selected] using a
  · change d + 1 < 6 at h
    have a := h₀ 5 2 (by norm_num [index]; omega)
    simpa [row,selected] using a
  · change d + 1 < 6 at h
    have a := h₀ 6 4 (by norm_num [index]; omega)
    simpa [row,selected] using a
  · change d + 1 < 6 at h
    have a := h₀ 7 4 (by norm_num [index]; omega)
    simpa [row,selected] using a
  · change d + 1 < 6 at h
    have a := h₀ 8 4 (by norm_num [index]; omega)
    simpa [row,selected] using a
  · change d + 1 < 6 at h
    have a := h₀ 9 4 (by norm_num [index]; omega)
    simpa [row,selected] using a
  · change d + 1 < 5 at h
    have a := h₀ 8 4 (by norm_num [index]; omega)
    have b := h₁ 8 4 (by norm_num [index]; omega)
    norm_num [row,selected] at a b ⊢
    linarith
  · change d + 1 < 5 at h
    have a := h₀ 9 4 (by norm_num [index]; omega)
    have b := h₁ 9 4 (by norm_num [index]; omega)
    norm_num [row,selected] at a b ⊢
    linarith
  · change d + 1 < 4 at h
    have a := h₀ 4 4 (by norm_num [index]; omega)
    simpa [row,selected] using a
  · change d + 1 < 4 at h
    have a := h₀ 6 6 (by norm_num [index]; omega)
    simpa [row,selected] using a
  · change d + 1 < 4 at h
    have a := h₀ 7 6 (by norm_num [index]; omega)
    simpa [row,selected] using a
  · change d + 1 < 4 at h
    have a := h₀ 8 6 (by norm_num [index]; omega)
    simpa [row,selected] using a
  · change d + 1 < 4 at h
    have a := h₀ 9 6 (by norm_num [index]; omega)
    simpa [row,selected] using a
  · change d + 1 < 3 at h
    have a := h₀ 8 6 (by norm_num [index]; omega)
    have b := h₁ 8 6 (by norm_num [index]; omega)
    norm_num [row,selected] at a b ⊢
    linarith
  · change d + 1 < 2 at h
    have a := h₀ 3 6 (by norm_num [index]; omega)
    simpa [row,selected] using a
  · change d + 1 < 2 at h
    have a := h₀ 4 6 (by norm_num [index]; omega)
    simpa [row,selected] using a
  · change d + 1 < 2 at h
    have a := h₀ 4 6 (by norm_num [index]; omega)
    have b := h₁ 4 6 (by norm_num [index]; omega)
    norm_num [row,selected] at a b ⊢
    linarith
  · change d + 1 < 2 at h
    have a := h₀ 6 8 (by norm_num [index]; omega)
    simpa [row,selected] using a
  · change d + 1 < 2 at h
    have a := h₀ 7 6 (by norm_num [index]; omega)
    have b := h₁ 7 6 (by norm_num [index]; omega)
    norm_num [row,selected] at a b ⊢
    linarith
  · change d + 1 < 2 at h
    have a := h₀ 7 8 (by norm_num [index]; omega)
    simpa [row,selected] using a
  · change d + 1 < 2 at h
    have a := h₀ 8 8 (by norm_num [index]; omega)
    simpa [row,selected] using a
  · change d + 1 < 2 at h
    have a := h₀ 9 8 (by norm_num [index]; omega)
    simpa [row,selected] using a
  · change d + 1 < 1 at h; omega
  · change d + 1 < 1 at h; omega

end Gromov.Physics.Fixed
