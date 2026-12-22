import Gromov.Physics.Einstein.FlatCorrection.Statement

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology RealInnerProductSpace
open Filter Topology Set MeasureTheory
open Gromov.Physics Gromov.Physics.Einstein Gromov.Physics.Einstein.FlatCorrection

namespace FlatCorrectionStatementAudit

theorem unitBall_matches_mathlib_euclidean_ball (x : Vec 3) :
    x ∈ unitBall ↔ toE3 x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  mem_unitBall_iff_toE3 x

theorem unitBall_ne_linfty_cube :
    let p : Vec 3 := ![3 / 4, 3 / 4, 0]
    p ∈ Metric.ball (0 : Vec 3) 1 ∧ p ∉ unitBall := by
  intro p
  constructor
  · rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff one_pos]
    intro i
    fin_cases i <;> norm_num [p]
  · simp only [unitBall, mem_ofPred_eq, euclNormSq, Fin.sum_univ_three, p]
    norm_num

theorem unitBall_geometric_properties :
    IsOpen unitBall ∧ Convex ℝ unitBall ∧ 0 < volume unitBall ∧ volume unitBall < ⊤ :=
  ⟨unitBall_isOpen, unitBall_convex, unitBall_volume_pos, unitBall_volume_lt_top⟩

theorem dualBumps_strictly_supported_inside_B :
    (∀ α : Fin 4, ContDiff ℝ ∞ (dualBumpH α) ∧ HasCompactSupport (dualBumpH α) ∧
      tsupport (dualBumpH α) ⊆ closedBallE (1 / 2) ∧ tsupport (dualBumpH α) ⊆ unitBall) ∧
    (∀ β : Fin 6, ContDiff ℝ ∞ (dualBumpM β) ∧ HasCompactSupport (dualBumpM β) ∧
      tsupport (dualBumpM β) ⊆ closedBallE (1 / 2) ∧ tsupport (dualBumpM β) ⊆ unitBall) :=
  ⟨fun α => ⟨dualBumpH_contDiff α, dualBumpH_hasCompactSupport α,
      dualBumpH_tsupport_subset α, dualBumpH_tsupport_subset_unitBall α⟩,
   fun β => ⟨dualBumpM_contDiff β, dualBumpM_hasCompactSupport β,
      dualBumpM_tsupport_subset β, dualBumpM_tsupport_subset_unitBall β⟩⟩

theorem dualBumps_nonzero :
    (∀ α : Fin 4, dualBumpHL2 α ≠ 0) ∧ (∀ β : Fin 6, dualBumpML2 β ≠ 0) := by
  constructor
  · intro α h0
    have h1 := momentH_dualBumpHL2 α α
    rw [h0, map_zero] at h1
    simp at h1
  · intro β h0
    have h1 := momentM_dualBumpML2 β β
    rw [h0, map_zero] at h1
    simp at h1

theorem linEinstein_flat_audit {h k : Vec 3 → SMat 3}
    (hh : ContDiff ℝ ∞ h) (hk : ContDiff ℝ ∞ k) (hks : ∀ x, IsSymm (k x)) (x : Vec 3) :
    linEinstein flatMetric zeroExtrinsic h k x = (flatLinH h x, flatLinM k x) :=
  linEinstein_flat_eq hh hk hks x

theorem adjEinstein_flat_audit (N : Vec 3 → ℝ) (Y : Vec 3 → Vec 3) (x : Vec 3) :
    adjEinstein flatMetric zeroExtrinsic N Y x = (flatAdjH N x, flatAdjK Y x) :=
  adjEinstein_flat_eq N Y x

theorem operator_sign_and_factor_witness :
    let h : Vec 3 → SMat 3 := fun x i j => if i = 0 ∧ j = 0 then (x 1) ^ 2 else 0
    let k : Vec 3 → SMat 3 := fun x i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then x 1 else 0
    linHamiltonian flatMetric zeroExtrinsic h k 0 = -2 ∧
    linMomentum flatMetric zeroExtrinsic h k 0 0 = 2 ∧
    linMomentum flatMetric zeroExtrinsic h k 0 1 = 0 ∧
    linMomentum flatMetric zeroExtrinsic h k 0 2 = 0 := by
  intro h k
  have hsq_d1 : ∀ a : Fin 3, pderiv a (fun y : Vec 3 => (y 1) ^ 2) = fun y => if a = 1 then 2 * y 1 else 0 := by
    intro a; funext y
    have h1 : (fun z : Vec 3 => (z 1) ^ 2) = fun z => z 1 * z 1 := funext fun z => sq (z 1)
    rw [h1, pderiv_mul a (differentiableAt_pi.mp differentiableAt_id 1)
      (differentiableAt_pi.mp differentiableAt_id 1), pderiv_coord]
    split_ifs <;> ring
  have hsq_d2 : ∀ a b : Fin 3, pderiv a (fun y => pderiv b (fun z : Vec 3 => (z 1) ^ 2) y) 0 =
      if a = 1 ∧ b = 1 then 2 else 0 := by
    intro a b
    rw [hsq_d1 b]
    by_cases hb : b = 1
    · subst hb
      simp only [↓reduceIte, and_true]
      rw [pderiv_const_mul a 2 (differentiableAt_pi.mp differentiableAt_id 1), pderiv_coord]
      split_ifs <;> ring
    · simp [hb, pderiv_const]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [linHamiltonian_flat_entrywise]
    have hterm : ∀ a b i j : Fin 3,
        pderiv a (fun y => pderiv b (fun z => h z i j) y) 0 =
          if i = 0 ∧ j = 0 ∧ a = 1 ∧ b = 1 then 2 else 0 := fun a b i j => by
      by_cases hij : i = 0 ∧ j = 0
      · rcases hij with ⟨rfl, rfl⟩
        simp only [h, true_and, ↓reduceIte]
        exact hsq_d2 a b
      · have hz : (fun z : Vec 3 => h z i j) = fun _ => 0 := funext fun z => by simp [h, hij]
        rw [hz]
        have h1 : (fun y => pderiv b (fun _ : Vec 3 => (0 : ℝ)) y) = fun _ => 0 :=
          funext fun y => pderiv_const b 0 y
        rw [h1, pderiv_const]
        have hcond : ¬(i = 0 ∧ j = 0 ∧ a = 1 ∧ b = 1) := fun hc => hij ⟨hc.1, hc.2.1⟩
        simp [hcond]
    simp_rw [hterm]
    simp [Fin.sum_univ_three]
  all_goals
    have hk_cd : ContDiff ℝ ∞ k := contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => by
      by_cases hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
      · simpa [k, hij] using contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1
      · simpa [k, hij] using (contDiff_const (c := (0 : ℝ)))
    have hk_sym : ∀ x, IsSymm (k x) := fun x i j => by
      simp only [k]
      by_cases h1 : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
      · have h2 : (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 0) := by tauto
        simp [h1, h2]
      · have h2 : ¬((j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 0)) := by tauto
        simp [h1, h2]
    rw [linMomentum_flat_eq hk_cd hk_sym 0]
    unfold flatLinM
    have htr0 : (fun y : Vec 3 => ∑ a : Fin 3, k y a a) = fun _ => 0 := funext fun y => by
      simp [k, Fin.sum_univ_three]
    rw [htr0, pderiv_const, sub_zero, Fin.sum_univ_three]
    simp [k, pderiv_const, pderiv_coord]

theorem kernel_dimensions_and_converse_audit :
    Module.finrank ℝ FlatLapseKernelL2 = 4 ∧
    Module.finrank ℝ FlatShiftKernelL2 = 6 ∧
    Module.finrank ℝ FlatKIDKernelL2 = 10 ∧
    (∀ N Y, IsKID flatMetric zeroExtrinsic unitBall N Y ↔
      ContDiff ℝ ∞ N ∧ ContDiff ℝ ∞ Y ∧
        (∃! a : Fin 4 → ℝ, ∀ x ∈ unitBall, N x = ∑ α : Fin 4, a α * affineLapse α x) ∧
        (∃! b : Fin 6 → ℝ, ∀ x ∈ unitBall, Y x = ∑ β : Fin 6, b β • killingShift β x)) :=
  ⟨finrank_flatLapseKernelL2, finrank_flatShiftKernelL2, finrank_flatKIDKernelL2,
    fun _ _ => isKID_flat_unitBall_iff⟩

theorem projection_audit :
    proj0.comp proj0 = proj0 ∧
    (∀ α β : Fin 4, momentH β (dualBumpHL2 α) = if α = β then 1 else 0) ∧
    (∀ α β : Fin 6, momentM β (dualBumpML2 α) = if α = β then 1 else 0) ∧
    (∀ (γ : Fin 10) (f : L2B ℝ × L2B EuclVec), moment0 γ (f - proj0 f) = 0) :=
  ⟨proj0_idempotent, momentH_dualBumpHL2, momentM_dualBumpML2, moment0_sub_proj0⟩

def bumpEtaCcInf : CcInfB ℝ :=
  ⟨bumpEta, bumpEta_contDiff, bumpEta_hasCompactSupport, bumpEta_tsupport_subset_unitBall⟩

lemma bumpEta_L2R3_ne_zero : embedL2R3 bumpEtaCcInf ≠ 0 := by
  intro h0
  have hae1 : bumpEta =ᵐ[volume] ((embedL2R3 bumpEtaCcInf : L2R3 ℝ) : Vec 3 → ℝ) :=
    (embedL2R3_coeFn bumpEtaCcInf).symm
  rw [h0] at hae1
  have hae0 : bumpEta =ᵐ[volume] (0 : Vec 3 → ℝ) := hae1.trans (Lp.coeFn_zero ℝ 2 volume)
  have hint0 : ∫ x : Vec 3, bumpEta x = 0 := by
    rw [integral_congr_ae hae0]; simp
  linarith [bumpEta_integral]

theorem homNormH1_ne_norm :
    ∃ u : H01 ℝ, H01.homNorm u ≠ ‖u‖ := by
  refine ⟨embedH01 bumpEtaCcInf, ?_⟩
  intro heq
  have hsq : (H01.homNorm (embedH01 bumpEtaCcInf)) ^ 2 = ‖embedH01 bumpEtaCcInf‖ ^ 2 := by rw [heq]
  have h1 : ‖(embedH01 bumpEtaCcInf).1‖ ^ 2 =
      ‖(embedH01 bumpEtaCcInf).1.val‖ ^ 2 + (H01.homNorm (embedH01 bumpEtaCcInf)) ^ 2 :=
    H1Space.norm_sq_eq_val_add_homNorm _
  have hval0 : ‖(embedH01 bumpEtaCcInf).1.val‖ ^ 2 = 0 := by
    change ‖embedH01 bumpEtaCcInf‖ ^ 2 = _ at h1; linarith
  exact bumpEta_L2R3_ne_zero (norm_eq_zero.mp (sq_eq_zero_iff.mp hval0))

theorem homNormH2_ne_norm :
    ∃ u : H02 ℝ, H02.homNorm u ≠ ‖u‖ := by
  refine ⟨embedH02 bumpEtaCcInf, ?_⟩
  intro heq
  have hsq : (H02.homNorm (embedH02 bumpEtaCcInf)) ^ 2 = ‖embedH02 bumpEtaCcInf‖ ^ 2 := by rw [heq]
  have h1 : ‖(embedH02 bumpEtaCcInf).1‖ ^ 2 =
      ‖(embedH02 bumpEtaCcInf).1.toH1‖ ^ 2 + (H02.homNorm (embedH02 bumpEtaCcInf)) ^ 2 :=
    H2Space.norm_sq_eq_toH1_add_homNorm _
  have hH10 : ‖(embedH02 bumpEtaCcInf).1.toH1‖ ^ 2 = 0 := by
    change ‖embedH02 bumpEtaCcInf‖ ^ 2 = _ at h1; linarith
  have hH1_zero : ‖(embedH02 bumpEtaCcInf).1.toH1‖ = 0 := sq_eq_zero_iff.mp hH10
  have hval_le : ‖(embedH02 bumpEtaCcInf).1.val‖ ≤ 0 :=
    (H1Space.norm_val_le_norm (embedH02 bumpEtaCcInf).1.toH1).trans hH1_zero.le
  have hval_zero : (embedH02 bumpEtaCcInf).1.val = 0 :=
    norm_eq_zero.mp (le_antisymm hval_le (norm_nonneg _))
  exact bumpEta_L2R3_ne_zero hval_zero

def exampleH : CcInfB Sym2Tensor :=
  let E00 : Sym2Tensor := ⟨fun i j => if i = 0 ∧ j = 0 then 1 else 0, fun i j => by
    by_cases h : i = 0 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬(j = 0 ∧ i = 0) := fun ⟨hj, hi⟩ => h ⟨hi, hj⟩
      simp [h, h']⟩
  ⟨fun x => bumpEta x • E00,
   bumpEta_contDiff.smul contDiff_const,
   bumpEta_hasCompactSupport.smul_right,
   (tsupport_smul_subset_left bumpEta (fun _ => E00)).trans bumpEta_tsupport_subset_unitBall⟩

def exampleK : CcInfB Sym2Tensor :=
  let E01 : Sym2Tensor := ⟨fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0, fun i j => by
    by_cases h : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
    · have h' : (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 0) := by tauto
      simp [h, h']
    · have h' : ¬((j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 0)) := by tauto
      simp [h, h']⟩
  ⟨fun x => bumpEta x • E01,
   bumpEta_contDiff.smul contDiff_const,
   bumpEta_hasCompactSupport.smul_right,
   (tsupport_smul_subset_left bumpEta (fun _ => E01)).trans bumpEta_tsupport_subset_unitBall⟩

theorem target_nonvacuous_example (htarget : FlatCorrectionTarget) :
    ∃ (f : L2B ℝ × L2B EuclVec),
      f.1 - projH f.1 ≠ 0 ∧ f.2 - projM f.2 ≠ 0 ∧
      ∃ (S₀ : L2B ℝ × L2B EuclVec →L[ℝ] H02 Sym2Tensor × H01 Sym2Tensor),
        weakLin0 (S₀ f) = (zeroExt (f.1 - projH f.1), zeroExt (f.2 - projM f.2)) ∧
        (S₀ f).1 ≠ 0 ∧ (S₀ f).2 ≠ 0 ∧
        0 < H02.homNorm (S₀ f).1 ∧ 0 < H01.homNorm (S₀ f).2 := by
  rcases htarget with ⟨S₀, C_H, C_M, C_H_hom, C_M_hom, _, _, _, _, _, hmain, _⟩
  let f : L2B ℝ × L2B EuclVec :=
    (restrictB (weakLinH (embedH02 exampleH)), restrictB (weakLinM (embedH01 exampleK)))
  have hprojH0 : projH f.1 = 0 := by
    rw [projH_apply]
    exact Finset.sum_eq_zero fun α _ => by rw [weakLinH_moment_eq_zero (embedH02 exampleH) α, zero_smul]
  have hprojM0 : projM f.2 = 0 := by
    rw [projM_apply]
    exact Finset.sum_eq_zero fun β _ => by rw [weakLinM_moment_eq_zero (embedH01 exampleK) β, zero_smul]
  have hf1_ne : f.1 ≠ 0 := by
    intro h0
    change restrictB (weakLinH (embedH02 exampleH)) = 0 at h0
    have hzero : weakLinH (embedH02 exampleH) = 0 := by
      rw [← zeroExt_restrictB_of_supportedInB (weakLinH_supportedInB (embedH02 exampleH)), h0, map_zero]

    have hN : ContDiff ℝ ∞ (fun x : Vec 3 => (x 1) ^ 2) := (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).pow 2
    have hdist := weakLinH_distributional (embedH02 exampleH) hN
    rw [hzero] at hdist
    have hlhs0 : ∫ x : Vec 3, ((0 : L2R3 ℝ) : Vec 3 → ℝ) x * (x 1) ^ 2 = 0 := by
      have hae0 : (fun x : Vec 3 => ((0 : L2R3 ℝ) : Vec 3 → ℝ) x * (x 1) ^ 2) =ᵐ[volume] fun _ => (0 : ℝ) :=
        (Lp.coeFn_zero ℝ 2 volume).mono fun x hx => by dsimp only; rw [hx, Pi.zero_apply, zero_mul]
      rw [integral_congr_ae hae0, integral_zero]
    have hflat_adj : ∀ x : Vec 3, flatAdjH (fun y : Vec 3 => (y 1) ^ 2) x 0 0 = -2 := fun x => by
      have hd1 : ∀ a : Fin 3, pderiv a (fun y : Vec 3 => (y 1) ^ 2) = fun y => if a = 1 then 2 * y 1 else 0 := by
        intro a; funext y
        have h1 : (fun z : Vec 3 => (z 1) ^ 2) = fun z => z 1 * z 1 := funext fun z => sq (z 1)
        rw [h1, pderiv_mul a (differentiableAt_pi.mp differentiableAt_id 1)
          (differentiableAt_pi.mp differentiableAt_id 1), pderiv_coord]
        split_ifs <;> ring
      have hd2 : ∀ a b : Fin 3, pderiv a (pderiv b (fun y : Vec 3 => (y 1) ^ 2)) x =
          if a = 1 ∧ b = 1 then 2 else 0 := fun a b => by
        rw [hd1 b]
        by_cases hb : b = 1
        · subst hb; simp only [↓reduceIte, and_true]
          rw [pderiv_const_mul a 2 (differentiableAt_pi.mp differentiableAt_id 1), pderiv_coord]
          split_ifs <;> ring
        · simp [hb, pderiv_const]
      unfold flatAdjH matOne
      simp [hd2]
    have hrhs : ∫ x : Vec 3, ∑ i : Fin 3, ∑ j : Fin 3,
        (((embedH02 exampleH).1.val : Vec 3 → Sym2Tensor) x).val i j *
          flatAdjH (fun y : Vec 3 => (y 1) ^ 2) x i j = -2 := by
      have hae : (fun x : Vec 3 => ∑ i : Fin 3, ∑ j : Fin 3,
            (((embedH02 exampleH).1.val : Vec 3 → Sym2Tensor) x).val i j *
              flatAdjH (fun y : Vec 3 => (y 1) ^ 2) x i j) =ᵐ[volume]
          fun x => -2 * bumpEta x := by
        filter_upwards [embedL2R3_coeFn exampleH] with x hx
        change ∑ i : Fin 3, ∑ j : Fin 3,
            ((embedL2R3 exampleH : Vec 3 → Sym2Tensor) x).val i j *
              flatAdjH (fun y : Vec 3 => (y 1) ^ 2) x i j = _
        rw [hx]
        simp only [exampleH, Sym2Tensor.smul_val, Fin.sum_univ_three]
        simp [hflat_adj x]; ring
      rw [integral_congr_ae hae, integral_const_mul, bumpEta_integral]; ring
    linarith
  have hf2_ne : f.2 ≠ 0 := by
    intro h0
    change restrictB (weakLinM (embedH01 exampleK)) = 0 at h0
    have hzero : weakLinM (embedH01 exampleK) = 0 := by
      rw [← zeroExt_restrictB_of_supportedInB (weakLinM_supportedInB (embedH01 exampleK)), h0, map_zero]

    let Y : Vec 3 → Vec 3 := fun x => ![x 1, 0, 0]
    have hY : ContDiff ℝ ∞ Y := contDiff_pi.mpr fun j => by
      fin_cases j
      · exact contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1
      · exact contDiff_const
      · exact contDiff_const
    have hdist := weakLinM_distributional (embedH01 exampleK) hY
    rw [hzero] at hdist
    have hlhs0 : ∫ x : Vec 3, ⟪((0 : L2R3 EuclVec) : Vec 3 → EuclVec) x, toE3 (Y x)⟫ = 0 := by
      have hae0 : (fun x : Vec 3 => ⟪((0 : L2R3 EuclVec) : Vec 3 → EuclVec) x, toE3 (Y x)⟫) =ᵐ[volume] fun _ => (0 : ℝ) :=
        (Lp.coeFn_zero EuclVec 2 volume).mono fun x hx => by dsimp only; rw [hx, Pi.zero_apply, inner_zero_left]
      rw [integral_congr_ae hae0, integral_zero]
    have hflat_adj : ∀ x : Vec 3, ∀ i j : Fin 3,
        flatAdjK Y x i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -1 else 0 := fun x i j => by
      unfold flatAdjK matOne
      fin_cases i <;> fin_cases j <;>
        simp [Y, Fin.sum_univ_three, pderiv_const, pderiv_coord]
    have hrhs : ∫ x : Vec 3, ∑ i : Fin 3, ∑ j : Fin 3,
        (((embedH01 exampleK).1.val : Vec 3 → Sym2Tensor) x).val i j * flatAdjK Y x i j = -2 := by
      have hae : (fun x : Vec 3 => ∑ i : Fin 3, ∑ j : Fin 3,
            (((embedH01 exampleK).1.val : Vec 3 → Sym2Tensor) x).val i j * flatAdjK Y x i j) =ᵐ[volume]
          fun x => -2 * bumpEta x := by
        filter_upwards [embedL2R3_coeFn exampleK] with x hx
        change ∑ i : Fin 3, ∑ j : Fin 3,
            ((embedL2R3 exampleK : Vec 3 → Sym2Tensor) x).val i j * flatAdjK Y x i j = _
        rw [hx]
        simp only [exampleK, Sym2Tensor.smul_val, Fin.sum_univ_three, hflat_adj]
        norm_num; ring
      rw [integral_congr_ae hae, integral_const_mul, bumpEta_integral]; ring
    linarith
  have hsub1_ne : f.1 - projH f.1 ≠ 0 := by rwa [hprojH0, sub_zero]
  have hsub2_ne : f.2 - projM f.2 ≠ 0 := by rwa [hprojM0, sub_zero]
  obtain ⟨hsol, _, _, _, _, _, _, _⟩ := hmain f
  have h1_ne : (S₀ f).1 ≠ 0 := by
    intro h0
    have hfst : weakLinH (S₀ f).1 = zeroExt (f.1 - projH f.1) := congrArg Prod.fst hsol
    rw [h0, map_zero] at hfst
    exact hsub1_ne (zeroExt.injective (by rw [map_zero]; exact hfst.symm))
  have h2_ne : (S₀ f).2 ≠ 0 := by
    intro h0
    have hsnd : weakLinM (S₀ f).2 = zeroExt (f.2 - projM f.2) := congrArg Prod.snd hsol
    rw [h0, map_zero] at hsnd
    exact hsub2_ne (zeroExt.injective (by rw [map_zero]; exact hsnd.symm))
  have hhom1_pos : 0 < H02.homNorm (S₀ f).1 := by
    by_contra hle
    push Not at hle
    have h0 : ‖(S₀ f).1‖ ≤ 0 := (H02.norm_le_five_homNorm (S₀ f).1).trans (by linarith)
    exact h1_ne (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
  have hhom2_pos : 0 < H01.homNorm (S₀ f).2 := by
    by_contra hle
    push Not at hle
    have h0 : ‖(S₀ f).2‖ ≤ 0 := (H01.norm_le_sqrt5_homNorm (S₀ f).2).trans
      (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hle)
    exact h2_ne (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
  exact ⟨f, hsub1_ne, hsub2_ne, S₀, hsol, h1_ne, h2_ne, hhom1_pos, hhom2_pos⟩

theorem target_implies_distributional_problem (htarget : FlatCorrectionTarget) :
    ∃ (S₀ : L2B ℝ × L2B EuclVec →L[ℝ] H02 Sym2Tensor × H01 Sym2Tensor) (C : ℝ), 0 < C ∧
      proj0.comp proj0 = proj0 ∧
      (∀ f : L2B ℝ × L2B EuclVec,
        ‖(S₀ f).1‖ ≤ C * ‖f.1‖ ∧ ‖(S₀ f).2‖ ≤ C * ‖f.2‖ ∧
        SupportedInB (S₀ f).1.1.val ∧ SupportedInB (S₀ f).2.1.val ∧
        ∀ (N : Vec 3 → ℝ) (Y : Vec 3 → Vec 3),
          ContDiff ℝ ∞ N → ContDiff ℝ ∞ Y → HasCompactSupport N → HasCompactSupport Y →
          ∫ x : Vec 3, (innerMat flatMetric (((S₀ f).1.1.val : Vec 3 → Sym2Tensor) x).val
              (adjEinsteinH flatMetric zeroExtrinsic N Y x) x +
            innerMat flatMetric (((S₀ f).2.1.val : Vec 3 → Sym2Tensor) x).val
              (adjEinsteinK flatMetric zeroExtrinsic N Y x) x) * volDensity flatMetric x =
          ∫ x in unitBall, (((f.1 - projH f.1 : L2B ℝ) : Vec 3 → ℝ) x * N x +
            ⟪((f.2 - projM f.2 : L2B EuclVec) : Vec 3 → EuclVec) x, toE3 (Y x)⟫)) := by
  rcases htarget with ⟨S₀, C_H, C_M, _, _, hCH, hCM, _, _, hproj, hmain, _⟩
  refine ⟨S₀, max C_H C_M, lt_max_of_lt_left hCH, hproj, fun f => ?_⟩
  obtain ⟨_, hs1, hs2, hb1, hb2, _, _, hdist⟩ := hmain f
  refine ⟨hb1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    hb2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),
    hs1, hs2, fun N Y hN hY _ _ => hdist N Y hN hY⟩

end FlatCorrectionStatementAudit

#print axioms FlatCorrectionStatementAudit.unitBall_matches_mathlib_euclidean_ball
#print axioms FlatCorrectionStatementAudit.unitBall_ne_linfty_cube
#print axioms FlatCorrectionStatementAudit.unitBall_geometric_properties
#print axioms FlatCorrectionStatementAudit.dualBumps_strictly_supported_inside_B
#print axioms FlatCorrectionStatementAudit.dualBumps_nonzero
#print axioms FlatCorrectionStatementAudit.linEinstein_flat_audit
#print axioms FlatCorrectionStatementAudit.adjEinstein_flat_audit
#print axioms FlatCorrectionStatementAudit.operator_sign_and_factor_witness
#print axioms FlatCorrectionStatementAudit.kernel_dimensions_and_converse_audit
#print axioms FlatCorrectionStatementAudit.projection_audit
#print axioms FlatCorrectionStatementAudit.homNormH1_ne_norm
#print axioms FlatCorrectionStatementAudit.homNormH2_ne_norm
#print axioms FlatCorrectionStatementAudit.target_nonvacuous_example
#print axioms FlatCorrectionStatementAudit.target_implies_distributional_problem
