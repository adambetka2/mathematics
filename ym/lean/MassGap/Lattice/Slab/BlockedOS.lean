module

public import MassGap.Lattice.Slab.Block

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation

variable (S : DiscreteOSSystem) (A : S.Obs →ₗ[ℝ] S.Obs)
    (hv : A S.vac = S.vac)
    (ht : ∀ k F, A (S.shift^[k] F) = S.shift^[2*k] (A F))

def pullSystem (S : DiscreteOSSystem) (A : S.Obs →ₗ[ℝ] S.Obs)
    (hv : A S.vac = S.vac)
    (ht : ∀ k F, A (S.shift^[k] F) = S.shift^[2*k] (A F)) : DiscreteOSSystem where
  Obs := S.Obs
  vac := S.vac
  osForm F G := S.osForm (A F) (A G)
  osForm_add_left F G H := by rw [map_add, S.osForm_add_left]
  osForm_smul_left c F G := by rw [map_smul, S.osForm_smul_left]
  osForm_symm F G := S.osForm_symm _ _
  osForm_nonneg F := S.osForm_nonneg _
  osForm_vac := by rw [hv, S.osForm_vac]
  shift := S.shift
  shift_vac := S.shift_vac
  shift_symm F G := by
    have e (H) : A (S.shift H) = S.shift (S.shift (A H)) := ht 1 H
    rw [e, e, S.shift_symm, S.shift_symm]
  shift_nonneg F := by
    rw [show A (S.shift F) = S.shift (S.shift (A F)) from ht 1 F, ← S.shift_symm]
    exact S.osForm_nonneg _
  shift_le F := by
    rw [show A (S.shift F) = S.shift (S.shift (A F)) from ht 1 F, ← S.shift_symm]
    exact S.osForm_shift_le _

theorem pull_correlations (F G : S.Obs) (k : ℕ) :
    OSConnectedTwoPoint (pullSystem S A hv ht) F G k =
      OSConnectedTwoPoint S (A F) (A G) (2*k) := by
  change S.osForm (A F) (A (S.shift^[k] G)) -
    S.osForm (A F) (A S.vac) * S.osForm (A S.vac) (A G) = _
  rw [ht, hv]; rfl

theorem pull_gap {m : ℝ} (h : HasTransferGap (osTransfer S) (osVac S) m) :
    HasTransferGap (osTransfer (pullSystem S A hv ht)) (osVac (pullSystem S A hv ht)) (2*m) := by
  have he := (os_discrete_mass_gap_iff_exp_decay S m).mp h
  refine hasTransferGap_of_connected_exp_decay_const _ (mul_pos (by norm_num) he.1) ?_
  intro F
  let c := Real.sqrt (S.osForm (osCenter S (A F)) (osCenter S (A F)))
  refine ⟨c*c,fun k => ?_⟩
  rw [pull_correlations S A hv ht F F k, show -(2*m)*(k : ℝ) = -m*((2*k : ℕ) : ℝ) by push_cast; ring]
  exact he.2 _ _ _

variable {b : ℝ}

def blockedOS (b : ℝ) (hb : Window b) :=
  pullSystem (wilson4DInfiniteOS b hb) lift rfl lift_translate

theorem blocked_form (hb : Window b) (F G : PosLocalGaugeObs4) :
    (blockedOS b hb).osForm F G = blocked (fun U => F.1 (thetaSiteZ4 U) * G.1 U) b := by
  rw [blocked, mean_eq _ hb]
  change wilson4DInfExpect b hb
    (fun U => F.1 (decimate (thetaSiteZ4 U)) * G.1 (decimate U)) = _
  simp only [reflection_block, Function.comp_def]

theorem blocked_connected (hb : Window b) (F G : PosLocalGaugeObs4) (n : ℕ) :
    OSConnectedTwoPoint (blockedOS b hb) F G n =
      OSConnectedTwoPoint (wilson4DInfiniteOS b hb) (lift F) (lift G) (2*n) :=
  pull_correlations (wilson4DInfiniteOS b hb) lift rfl lift_translate F G n

theorem blocked_gap (hb : Window b) :
    HasTransferGap (osTransfer (blockedOS b hb)) (osVac (blockedOS b hb))
      (2 * -Real.log (18*b)) :=
  pull_gap (wilson4DInfiniteOS b hb) lift rfl lift_translate (wilson_gap hb).1

theorem blocked_norm (hb : Window b) (n : ℕ) (x : OSHilbert (blockedOS b hb))
    (hx : ⟪x,osVac (blockedOS b hb)⟫ = 0) :
    ‖(osTransfer (blockedOS b hb))^[n] x‖ ≤ (18*b)^(2*n)*‖x‖ := by
  have h := hasTransferGap_iter_norm (blocked_gap hb) n hx
  rwa [show -(2 * -Real.log (18*b)) * (n : ℝ) =
    ((2*n : ℕ) : ℝ) * Real.log (18*b) by push_cast; ring, Real.exp_natCast_mul,
    Real.exp_log (mul_pos (by norm_num) hb.1)] at h

theorem blocked_moment (hb : Window b) (n : ℕ) :
    moment (blockedOS b hb)
      (osEmbed _ (osCenter (blockedOS b hb) spatialPlaqPosObs)) n = covariance b (2*n) := by
  rw [centered_moment (blockedOS b hb) spatialPlaqPosObs n, covariance_eq hb]
  change _ = moment _ (osEmbed _ (osCenter (wilson4DInfiniteOS b hb) spatialPlaqPosObs)) _
  rw [centered_moment (wilson4DInfiniteOS b hb) spatialPlaqPosObs (2*n)]
  let Q := wilson4DInfiniteOS b hb
  change Q.osForm (lift spatialPlaqPosObs) (lift (posLocalGaugeShift4^[n] spatialPlaqPosObs)) -
    (Q.osForm (lift spatialPlaqPosObs) (lift posLocalGaugeVac4))^2 = _
  rw [lift_translate, lift_plaquette]
  rfl

end YMMassGap.Slab
end
