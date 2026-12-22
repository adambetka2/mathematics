module

public import Gromov.Physics.Sensors.Lift
public import Gromov.Physics.Projected.Bridge

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Sensors
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Scaling Shrinking Projected.Channels Transition

open Projected.Transfer

variable {t r C : ℝ} {Γ : State →L[ℝ] Y} {E : Y →L[ℝ] State}

def remove (r : ℝ) (Γ : State →L[ℝ] Y) (E : Y →L[ℝ] State) (T : X →L[ℝ] Y) :=
  T - r⁻¹ • (Γ.comp (E.comp T))

theorem remove_null (hr : 0 < r) (he : ∀ z, E (Γ z) = r • z) (T : X →L[ℝ] Y)
    {x : X} {z : State} (h : T x = Γ z) : remove r Γ E T x = 0 := by
  change T x - r⁻¹ • Γ (E (T x)) = 0
  rw [h,he,map_smul,inv_smul_smul₀ hr.ne',sub_self]

theorem remove_bound (hr : 0 < r) (T : X →L[ℝ] Y) (hc : 0 ≤ C)
    (hu : ‖Γ‖ ≤ C) (he : ‖E.comp T‖ ≤ 2*C*r^3) :
    ‖T - remove r Γ E T‖ ≤ 2*C^2*r^2 := by
  rw [remove,sub_sub_cancel]
  have hk : ‖Γ.comp (E.comp T)‖ ≤ C * (2*C*r^3) :=
    (Γ.opNorm_comp_le _).trans (mul_le_mul hu he (norm_nonneg (E.comp T)) hc)
  let A := Γ.comp (E.comp T)
  refine (r⁻¹ • A).opNorm_le_bound (by positivity) fun x => ?_
  change ‖r⁻¹ • A x‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  have he' := (A.le_opNorm x).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg x))
  exact (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ r⁻¹)).trans (le_of_eq
    (by field_simp))

lemma weight_le (ht : |t| ≤ 1) (i : Fin 10) : |weights t i| ≤ 1 := by
  fin_cases i <;> simp [weights,ht,abs_pow]

def Residual (t r C : ℝ) (E : Y →L[ℝ] State) : Prop :=
  ∀ x i, |E (L t r x) i| ≤ scale r (weights t i) * (C * ‖x‖)

theorem Residual.bound (h : Residual t r C E) (hc : 0 ≤ C)
    (ht : |t| ≤ 1) (hr : 0 < r) (hr' : r ≤ 1) :
    ‖E.comp (L t r)‖ ≤ 2*C*r^3 := by
  refine (E.comp (L t r)).opNorm_le_bound (by positivity) fun x => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*C*r^3*‖x‖)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  refine (h x i).trans ?_
  have hw : |weights t i|+r ≤ 2 := by linarith [weight_le ht i]
  unfold Projected.Transfer.scale
  calc
    _ ≤ r^3*2*(C*‖x‖) := by gcongr
    _ = _ := by ring

def Calibrated (t r : ℝ) (E : Y →L[ℝ] State) (φ : Bump) :=
  ∀ z, E (columns t r φ z) = r • z

theorem calibrated {φ : Bump} (h : ∀ i j,
    E (column t r φ j) i = r * (Pi.single j (1 : ℝ) : State) i) : Calibrated t r E φ := by
  intro z
  have he (j) : E (column t r φ j) = r • (Pi.single j 1 : State) := funext fun i => h i j
  rw [columns,assemble_eq,map_sum]
  simp only [map_smul,he]
  funext i
  simp [Pi.single_apply,mul_comm]

theorem remove_flat (hr : 0 < r) (hr' : r ≤ 1)
    (T : X →L[ℝ] Y) (hc : 1 ≤ C) (hs : ‖S‖ ≤ C)
    (hu : ‖Γ‖ ≤ C) (he : ‖E.comp T‖ ≤ 2*C*r^3) (ht : ‖T-flat‖ ≤ C*r)
    (hsmall : r*(3*C^3) ≤ 1/2) :
    ∃ (G : Y →L[ℝ] X) (D : Y →L[ℝ] State), Reduction (remove r Γ E T) G D := by
  have hc' : 0 < C := lt_of_lt_of_le one_pos hc
  have h := remove_bound hr T hc'.le hu he
  have h' := (norm_sub_rev (remove r Γ E T) T).le.trans h
  apply reduction
  have ha := (norm_sub_le_norm_sub_add_norm_sub (remove r Γ E T) T flat).trans (add_le_add h' ht)
  calc
    _ ≤ (2*C^2*r^2 + C*r)*C := mul_le_mul ha hs (norm_nonneg S) (by positivity)
    _ ≤ (2*C^2*r + C^2*r)*C := by
      have hh : r^2 ≤ r := by nlinarith
      have hh' : C ≤ C^2 := by nlinarith
      gcongr
    _ = r*(3*C^3) := by ring
    _ ≤ _ := hsmall

end Gromov.Physics.Sensors
