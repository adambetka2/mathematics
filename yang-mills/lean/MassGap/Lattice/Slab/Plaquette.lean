module

public import MassGap.Lattice.Slab.Moments
public import MassGap.Lattice.Slab.Continuity

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation

def covariance (b : ℝ) (n : ℕ) :=
  mean (fun U => spatialPlaqObs U * spatialPlaqObs (timeShiftZ4 (n : ℤ) U)) b -
    mean spatialPlaqObs b ^ 2

def signal (b : ℝ) (n : ℕ) := covariance b n / covariance b 0

lemma centered_moment (S : DiscreteOSSystem) (F : S.Obs) (n : ℕ) :
    moment S (osEmbed S (osCenter S F)) n =
      S.osForm F (S.shift^[n] F) - (S.osForm F S.vac)^2 := by
  let c := S.osForm F S.vac
  have iter : (osTransfer S)^[n] (osEmbed S (osCenter S F)) =
      (osTransfer S)^[n] (osEmbed S F) - c • osVac S := by
    induction n with
    | zero =>
      simp only [Function.iterate_zero_apply, osCenter, map_sub, map_smul]
      rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_sub, map_smul, osTransfer_vac,
        Function.iterate_succ_apply']
  have hv : ⟪osVac S, (osTransfer S)^[n] (osEmbed S F)⟫ = c := by
    rw [real_inner_comm, move, Function.iterate_fixed (osTransfer_vac S), osVac, osEmbed_inner]
  have h0 : ⟪osVac S, osVac S⟫ = 1 := by rw [real_inner_self_eq_norm_sq, osVac_norm, one_pow]
  have h1 : ⟪osEmbed S F, osVac S⟫ = c := osEmbed_inner S F S.vac
  unfold moment
  rw [iter, show osEmbed S (osCenter S F) = osEmbed S F - c • osVac S by
        unfold osCenter; rw [map_sub, map_smul]; rfl,
    inner_sub_left, inner_sub_right, real_inner_smul_left, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, h0, h1, hv, osTransfer_iterate_embed,
    osEmbed_inner]
  unfold c
  ring

variable {b : ℝ}

theorem covariance_eq (hb : Window b) (n : ℕ) :
    covariance b n = moment (wilson4DInfiniteOS b hb) (plaqExcitedVec b hb) n := by
  rw [covariance, mean_eq _ hb, mean_eq _ hb]
  change _ = moment (wilson4DInfiniteOS b hb)
    (osEmbed _ (osCenter (wilson4DInfiniteOS b hb) spatialPlaqPosObs)) n
  rw [centered_moment (wilson4DInfiniteOS b hb) spatialPlaqPosObs n]
  have hv : (wilson4DInfiniteOS b hb).osForm spatialPlaqPosObs (wilson4DInfiniteOS b hb).vac =
      wilson4DInfExpect b hb spatialPlaqObs := osForm_spatialPlaqPosObs_vac hb
  rw [hv]
  change _ - _ = wilson4DInfExpect b hb (fun U =>
    spatialPlaqObs (thetaSiteZ4 U) * (posLocalGaugeShift4^[n] spatialPlaqPosObs).1 U) - _
  simp only [posLocalGaugeShift4_iterate, spatialPlaqObs_thetaSiteZ4, spatialPlaqPosObs_val]

lemma variance_eq (hb : Window b) :
    covariance b 0 = ‖plaqExcitedVec b hb‖^2 := by
  rw [covariance_eq hb, moment, Function.iterate_zero_apply, real_inner_self_eq_norm_sq]

theorem variance_pos (hb : Window b) : 0 < covariance b 0 := by
  rw [variance_eq hb]
  exact sq_pos_of_pos (wilson4D_plaq_os_norm_pos hb)

theorem variance_le (hb : Window b) : covariance b 0 ≤ 1 := by
  rw [variance_eq hb, plaqExcitedVec_norm_sq_eq hb]
  have hloc : IsLocalObs4 (fun U => spatialPlaqObs U ^ 2) := by
    simp only [sq]
    exact isLocalObs4_mul spatialPlaqObs_isLocalObs4 spatialPlaqObs_isLocalObs4
  have h := abs_wilson4DInfExpect_le hb hloc (M := 1) (fun U => by
    rw [abs_pow]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (spatialPlaqObs_abs_le_one U) 2)
  exact (sub_le_self _ (sq_nonneg _)).trans (le_of_abs_le h)

lemma signal_zero (hb : Window b) : signal b 0 = 1 := div_self (variance_pos hb).ne'

lemma signal_nonneg (hb : Window b) (n : ℕ) : 0 ≤ signal b n := by
  rw [signal, covariance_eq hb n]
  exact div_nonneg (moment_nonneg _ _ _) (variance_pos hb).le

theorem signal_upper (hb : Window b) (n : ℕ) :
    signal b n ≤ (18*b)^n := by
  apply (div_le_iff₀ (variance_pos hb)).mpr
  rw [variance_eq hb, covariance_eq hb n]
  exact upper_of_norm _ n (wilson_norm hb n (plaqExcitedVec_orth_vac hb))

theorem doubling (hb : Window b) (n : ℕ) :
    signal b n ^ 2 ≤ signal b (2*n) ∧
    signal b (2*n) ≤ (18*b)^n * signal b n := by
  let S := wilson4DInfiniteOS b hb
  let x := plaqExcitedVec b hb
  have h := moment_cs S x 0 n
  rw [zero_add, ← two_mul] at h
  have hv := variance_pos hb
  constructor
  · unfold signal
    rw [div_pow, div_le_div_iff₀ (pow_pos hv 2) hv]
    rw [covariance_eq hb n, covariance_eq hb (2*n), covariance_eq hb 0]
    change moment S x n ^ 2 * moment S x 0 ≤ moment S x (2*n) * moment S x 0 ^ 2
    rw [covariance_eq hb 0] at hv
    linarith only [mul_le_mul_of_nonneg_right h hv.le]
  · unfold signal
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hv.le
    rw [covariance_eq hb (2*n), covariance_eq hb n]
    exact moment_twice S n (pow_nonneg (mul_pos (by norm_num) hb.1).le _)
      (wilson_norm hb n (iter_vacuum_orth S (plaqExcitedVec_orth_vac hb) n))

theorem signal_lower (hb : Window b) (hs : b < betaStar) (n : ℕ) :
    (b^4 / 4096)^n ≤ signal b n := by
  have hp : 0 < b^4 / 4096 := div_pos (pow_pos hb.1 _) (by norm_num)
  apply (le_div_iff₀ (variance_pos hb)).mpr
  rw [covariance_eq hb 0, covariance_eq hb n]
  refine moment_lower _ hp ((covariance_eq hb 0) ▸ variance_pos hb) ?_ n
  rw [← covariance_eq hb 0]
  have h1 : b^4 / 4096 ≤ moment (wilson4DInfiniteOS b hb) (plaqExcitedVec b hb) 1 := by
    rw [moment, Function.iterate_one]
    linarith only [wilson4D_plaq_one_step_lower hb hs]
  exact (mul_le_of_le_one_right hp.le (variance_le hb)).trans h1

theorem signal_pos (hb : Window b) (hs : b < betaStar) (n : ℕ) :
    0 < signal b n :=
  lt_of_lt_of_le (pow_pos (div_pos (pow_pos hb.1 _) (by norm_num)) n) (signal_lower hb hs n)

theorem continuous_signal {a : ℝ} (ha : 0 < a) (hb : b < 1 / 72) (hab : a ≤ b) (n : ℕ) :
    ContinuousOn (fun x => signal x n) (Icc a b) := by
  have cc (k : ℕ) : ContinuousOn (fun x => covariance x k) (Icc a b) :=
    (continuous_mean (isLocalObs4_mul spatialPlaqObs_isLocalObs4
      (isLocalObs4_timeShiftZ4 (k : ℤ) spatialPlaqObs_isLocalObs4)) ha hb hab).sub
        ((continuous_mean spatialPlaqObs_isLocalObs4 ha hb hab).pow 2)
  exact (cc n).div (cc 0) (fun _ hx => (variance_pos ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩).ne')

end YMMassGap.Slab
end
