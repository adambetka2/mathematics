import null_dust.flat
import null_dust.null_dust_source
import null_dust.kid_elimination
import null_dust.coupled_nonlinear
noncomputable section
namespace Wave3.Dust
open Gromov.Physics.Einstein.FlatCorrection
open scoped ContDiff

example : OscillatoryRepair := repair

example (A : Coeff) (v : Field) (x : X) :
    energy A v x = ∑ i : I, ∑ j : I, A (.inr (i,j)) x *
      (FreeTori.D v i x * FreeTori.D v j x) := by
  simp [energy,Fintype.sum_sum_type,Fintype.sum_prod_type,principal]

example (A : Coeff) {J : Type} [Fintype J] (m : Channels → J → Mode)
    (l : ℝ) (x : X) (i : I) : vector A m l x i = -defect A (m (some i)) l x := rfl

#print axioms Wave3.Dust.expansion
#print axioms Wave3.Dust.repair
#print axioms Wave3.Dust.finite_beams
#print axioms Wave3.Dust.reactive
#print axioms Wave3.Dust.patch_beams
#print axioms Wave3.Dust.nonlinear

-- Goal 2A: Explicit derivation of the four oscillatory channels from TT null-dust beams
#print axioms Wave3.Dust.linHam_wave_expansion
#print axioms Wave3.Dust.linMom_wave_expansion
#print axioms Wave3.Dust.hamiltonian_null_dust_cancellation
#print axioms Wave3.Dust.momentum_null_dust_cancellation
#print axioms Wave3.Dust.null_dust_parametrix_and_patch

-- Goal 2B: Exact elimination of all 10 Killing Initial Data (KID) moments
#print axioms Wave3.Dust.eliminate_kid_general
#print axioms Wave3.Dust.momentMatrix_dualBumpData
#print axioms Wave3.Dust.eliminate_kid_dualBumps
#print axioms Wave3.Dust.integral_unitBall_odd
#print axioms Wave3.Dust.kidGram_diagonal_pos
#print axioms Wave3.Dust.linHamiltonian_kidMetricH
#print axioms Wave3.Dust.linMomentum_kidExtK
#print axioms Wave3.Dust.geometric_kid_elimination
#print axioms Wave3.Dust.global_patch_beams_no_kid
#print axioms Wave3.Dust.global_null_dust_no_kid

-- Goal 2C: Coupled oscillating-metric bounds & concrete Einstein nonlinear contractions
#print axioms Wave3.Dust.posDef_add_pert
#print axioms Wave3.Dust.inv_pert_frob_le
#print axioms Wave3.Dust.oscMetric_posDef_and_inv_bound
#print axioms Wave3.Dust.oscMetric_tt_drift_bound
#print axioms Wave3.Dust.metricLinPert_opNorm_le
#print axioms Wave3.Dust.driftLinPert_opNorm_le
#print axioms Wave3.Dust.oscMetricInvDefect_eq_on_unitBall
#print axioms Wave3.Dust.isOscMetricPert_unique
#print axioms Wave3.Dust.oscMetric_operator_pert_bound
#print axioms Wave3.Dust.conformalRem_lipschitz
#print axioms Wave3.Dust.extrinsicQuad_lipschitz
#print axioms Wave3.Dust.einsteinNLMap_lipschitz
#print axioms Wave3.Dust.conformal_extrinsic_contraction
#print axioms Wave3.Dust.coupled_osc_nonlinear_repair
#print axioms Wave3.Dust.coupled_null_dust_global_repair
end Wave3.Dust
