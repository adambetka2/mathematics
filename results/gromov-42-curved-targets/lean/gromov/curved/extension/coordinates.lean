module

public import gromov.curved.extension.formal

@[expose] public section

/-! Identify the independent Taylor coefficients and the target pullback.
The map entry and substitution operations are independent of which
connection table was used to define them. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Extension
open Gromov.Jets Ambient MvPolynomial

variable {n q : ℕ} {S : Type} [CommRing S]

abbrev Germ (n : ℕ) := Series n ℝ

variable (a : Table q ℝ) (v : MapTable n q)

theorem substitute_independent : substitute a v = substitute 0 v := rfl

def target : Germ q →+* Germ n := (substitute 0 v).comp C

theorem target_value (s : Germ q) : MvPowerSeries.constantCoeff (target v s) =
    MvPowerSeries.constantCoeff s := by
  rw [target,RingHom.comp_apply,constant_substitute]
  simp [atCenter]

def position (r : Fin q) := mapEntry 0 v r 0

def tangent (r : Fin q) (i : Fin n) := mapEntry 0 v r (unitMI i)

theorem tangent_eq (r : Fin q) (i : Fin n) :
    MvPowerSeries.pderiv i (position v r) = tangent v r i := by
  unfold position tangent mapEntry
  rw [derivative_variable,zero_add]

theorem target_derivative (s : Germ q) (i : Fin n) :
    MvPowerSeries.pderiv i (target v s) =
      ∑ r : Fin q, target v (MvPowerSeries.pderiv r s) * tangent v r i :=
  derivative_target 0 v i s

theorem target_variable (r : Fin q) :
    target v (MvPowerSeries.X r) = position v r - MvPowerSeries.C (v (r,0)) := by
  apply MvPowerSeries.pderiv.ext
  · intro i
    rw [target_derivative,map_sub,tangent_eq,MvPowerSeries.pderiv_C,sub_zero,
      Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
    · simp
    · intro l _ hl
      rw [MvPowerSeries.pderiv_X_of_ne (Ne.symm hl),map_zero,zero_mul]
  · rw [target_value,position,mapEntry, map_sub,constant_substitute]
    simp [atCenter]

theorem map_coeff (r : Fin q) (b : MI n) (c : Slice.Power (Fin n)) :
    MvPowerSeries.coeff c (mapEntry a v r b) =
      v (r,b + (fun i => c i)) / (Slice.fact c : ℝ) := by
  induction c using Slice.power_induction generalizing b with
  | base =>
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,mapEntry,constant_substitute]
    have hb : b + (fun _ => 0) = b := add_zero b
    simpa [atCenter,Slice.fact] using congrArg (fun u => v (r,u)) hb.symm
  | step c i ih =>
    have hh := ih (b + unitMI i)
    unfold mapEntry at hh ⊢
    rw [← derivative_variable,MvPowerSeries.coeff_pderiv] at hh
    have hu : b + (fun j => (c + Slice.unit i) j) = b + unitMI i + (fun j => c j) := by
      funext j
      by_cases h : j = i
      · simp [h,Slice.unit,unitMI,add_assoc,add_comm]
      simp [h,unitMI,Slice.unit]
    rw [hu, Slice.fact_step,Nat.cast_mul,Nat.cast_add,Nat.cast_one, mul_comm ((c i : ℝ)+1),
      ← div_div,← hh]
    exact (mul_div_cancel_right₀ _ (by positivity)).symm

theorem position_coeff (r : Fin q) (c : Slice.Power (Fin n)) :
    MvPowerSeries.coeff c (position v r) = v (r,fun i => c i) / (Slice.fact c : ℝ) := by
  rw [position,map_coeff,zero_add]

/-- Supply an arbitrary connection as formal functions rather than a derivative table. -/
def asTable (f : Component q → Germ q) : Table q ℝ := fun g b =>
  let c := Finsupp.equivFunOnFinite.symm b
  MvPowerSeries.coeff c (f g) * (Slice.fact c : ℝ)

theorem asTable_exact (f : Component q → Germ q) (g : Component q) :
    series (asTable f) g 0 = f g := by
  ext c
  rw [series_coeff,zero_add]
  have hc : Finsupp.equivFunOnFinite.symm (fun i => c i) = c :=
    Finsupp.equivFunOnFinite.symm_apply_apply _
  simp only [asTable,hc]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Slice.fact_pos c).ne')

theorem connection_eq (f : Component q → Germ q) (r u w : Fin q) :
    connection (asTable f) v r u w = target v (f (r,u,w)) := by
  rw [connection,asTable_exact]
  rfl

end Gromov.Curved.Conormal.Extension
