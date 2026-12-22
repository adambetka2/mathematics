module

public import Gromov.Physics.Moments.Low
public import Gromov.Physics.Moments.Evaluate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Moments
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Sensors

open Projected.Dipole Projected.MomentTable Projected.Channels Projected.Bridge

set_option maxHeartbeats 2800000 in
lemma high_zero (r : ℝ) (z : State) (j : Fin 66) : raw (low r z) (j.natAdd 16) = 0 := by
  fin_cases j <;> norm_num [raw,low,atom]

def early (v : Fin 82 → ℝ) (i : Fin 10) (s t : ℝ) : ℝ :=
  ∑ l : Fin 16, if (addr (l.castAdd 66)).mode = i then
    v (l.castAdd 66) * t^(addr (l.castAdd 66)).parameter.val * s^(addr (l.castAdd 66)).radius.val
    else 0

lemma drop_high (s t : ℝ) (z : State) (i : Fin 10) :
    polynomial (raw (low (s^2) z)) i s t = early (raw (low (s^2) z)) i s t := by
  rw [polynomial,evaluation,Fin.sum_univ_add (a := 16) (b := 66)]
  simp only [high_zero,zero_mul,ite_self,sum_const_zero,add_zero]
  rfl

set_option maxHeartbeats 2000000 in
lemma early_formula (s t : ℝ) (z : State) (i : Fin 10) :
    early (raw (low (s^2) z)) i s t =
      s^2 * (s^2 * (z ⬝ᵥ centre t (Pi.single i 1))) := by
  unfold early
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  fin_cases i <;>
    norm_num [addr,raw,low,atom,dotProduct,centre,Pi.single_apply,Fin.sum_univ_succ] <;> ring

lemma calibrated_entry {F : ℝ → ℝ → Y →L[ℝ] State} {ε : ℝ} (hm : Matches F table ε)
    {φ : Bump} (h : Centred φ) {s t : ℝ} (hs : 0 < s) (hs' : s ≤ ε) (ht : |t| ≤ 1)
    (i j : Fin 10) :
    F t (s^2) (column t (s^2) φ j) i = s^2 * (Pi.single j (1 : ℝ) : State) i := by
  have he : D4 t j ⬝ᵥ centre t (Pi.single i 1) = (Pi.single i 1 : State) j :=
    congrFun ((D4_exact _ _).trans (centre_recover _ _)) j
  apply mul_left_cancel₀ (pow_pos hs 2).ne'
  rw [hm s hs hs' t ht,table_column h,drop_high,early_formula,he]
  simp [Pi.single_apply,eq_comm]

theorem calibrated_real {F : ℝ → ℝ → Y →L[ℝ] State} {ε : ℝ} (hm : Matches F table ε)
    {φ : Bump} (h : Centred φ) {r t : ℝ} (hr : 0 < r) (hr' : r ≤ ε^2) (he : 0 < ε)
    (ht : |t| ≤ 1) : Calibrated t r (F t r) φ := by
  have hh : Calibrated t ((Real.sqrt r)^2) (F t ((Real.sqrt r)^2)) φ :=
    calibrated (calibrated_entry hm h (Real.sqrt_pos.mpr hr) (Real.sqrt_le_iff.mpr ⟨he.le,hr'⟩) ht)
  simpa only [Real.sq_sqrt hr.le] using hh

theorem solve_tests {F : ℝ → ℝ → Y →L[ℝ] State} {ε δ C : ℝ}
    (hm : Matches F table ε) (he : 0 < ε) (hd : 0 < δ)
    (hr : ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ → Residual t r C (F t r)) :
    ∃ η K, 0 < η ∧ 1 ≤ K ∧ HasTests L F η K := by
  obtain ⟨φ,hφ⟩ := centred
  apply sufficient φ F (lt_min hd (pow_pos he 2))
  intro t r ht h h'
  exact ⟨calibrated_real hm hφ h (h'.trans (min_le_right _ _)) he ht,
    hr t r ht h (h'.trans (min_le_left _ _))⟩

end Gromov.Physics.Moments
