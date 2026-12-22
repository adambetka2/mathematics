module

public import Gromov.Physics.Modes.Packet

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Modes
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology
open Filter

def a (n : ℕ) := (n:ℝ)+1

theorem a_ge (n : ℕ) : 1 ≤ a n := le_add_of_nonneg_left (Nat.cast_nonneg _)
theorem a_pos (n : ℕ) : 0 < a n := lt_of_lt_of_le one_pos (a_ge n)
theorem grow : Tendsto a atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

def sequence (h : Test) (n : ℕ) := pulse (a_ge n) h

theorem val_limit (h : Test) :
    Tendsto (fun n => embedL2R3 (copy (a_ge n) (a n)⁻¹ h)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have he (n) : ‖embedL2R3 (copy (a_ge n) (a n)⁻¹ h)‖ =
      ((a n)⁻¹)^4 * ‖embedL2R3 h‖ := by
    have hp := a_pos n
    rw [norm_copy (a_ge n) (by positivity)]
    ring
  simp_rw [he]
  simpa using ((tendsto_inv_atTop_zero.comp grow).pow 4).mul_const ‖embedL2R3 h‖

theorem grad_limit (h : Test) (i : Fin 3) :
    Tendsto (fun n => embedL2R3 (pderivCcInfB i (copy (a_ge n) (a n)⁻¹ h))) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have he (n) : ‖embedL2R3 (pderivCcInfB i (copy (a_ge n) (a n)⁻¹ h))‖ =
      ((a n)⁻¹)^2 * ‖embedL2R3 (pderivCcInfB i h)‖ := by
    have hp := a_pos n
    rw [copy_derivative,norm_copy (a_ge n) (by positivity)]
    field_simp
  simp_rw [he]
  simpa using ((tendsto_inv_atTop_zero.comp grow).pow 2).mul_const ‖embedL2R3 (pderivCcInfB i h)‖

theorem components_limit (h : Test) : Tendsto (fun n => components (sequence h n)) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact val_limit h
  · change Tendsto (fun _ : ℕ => embedL2R3 (0 : Test)) atTop (𝓝 0)
    rw [map_zero]; exact tendsto_const_nhds
  · exact grad_limit h 0
  · exact grad_limit h 1
  · exact grad_limit h 2

theorem jet_limit (h : Test) : Tendsto (fun n => Shrinking.jet (sequence h n)) atTop (𝓝 0) := by
  have he := ((Shrinking.join (ι := Fin 5) (W := Sym2Tensor)).continuous.tendsto 0).comp
    (components_limit h)
  rw [map_zero] at he
  exact he

theorem constraint_limit (t r : ℝ) {h : Test} (hh : field h = curl potential) :
    Tendsto (fun n => L t r (sequence h n)) atTop (𝓝 0) := by
  let T : L2B J →L[ℝ] Y := (multiply (fun x => (coeff r (bg t r) x).1)).prod
    (multiply (fun x => (coeff r (bg t r) x).2))
  have he (n : ℕ) : L t r (sequence h n) = r • T (Shrinking.jet (sequence h n)) := by
    change flat (sequence h n) + r • T (Shrinking.jet (sequence h n)) = _
    rw [sequence,Modes.flat_zero _ hh,zero_add]
  simp_rw [he]
  have hu := ((T.continuous.tendsto 0).comp (jet_limit h)).const_smul r
  rw [map_zero,smul_zero] at hu
  exact hu

end Gromov.Physics.Modes
