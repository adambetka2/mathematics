module

public import MassGap.Lattice.Slab.Sweep
public import MassGap.Lattice.Survival

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

lemma matrix_four {L T : ℕ} [NeZero L] [NeZero T] (β : ℝ) (i j : Link4 L T) :
    4 * wilson4DMatrix (β/4) i j = wilson4DMatrix β i j := by
  unfold wilson4DMatrix
  split_ifs
  · exact mul_zero _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> ring

theorem finite_decay (L T : ℕ) [NeZero L] [NeZero T]
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 18)
    (A B : Finset (Link4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : Config4 L T → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    {v : Link4 L T → ℝ} (hF_lip : IsLinkLip F v) (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hG_meas : Measurable G) (hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG)
    (hG_dep : ∀ U V, (∀ e ∈ B, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |wilsonCov4 L T β F G| ≤
      (∑ e ∈ A, v e) * oscG *
        Real.exp (-(-Real.log (18 * β)) * (linkFinsetDist4 A B hA hB : ℝ)) := by
  rw [wilsonCov4_eq_gibbsCov]
  have hS_eq := wilsonAction4_eq_weighted (L := L) (T := T) β
  have hS_meas : Measurable (wilsonAction4 (L := L) (T := T) β) :=
    (continuous_wilsonAction4 β).measurable
  have hS_bd : ∃ B0 : ℝ, ∀ U : Config4 L T, |wilsonAction4 β U| ≤ B0 := by
    rw [hS_eq]; exact bounded_wilsonWeightedAction4 _
  have hα_pos : 0 < 18 * β := by linarith
  have hα_lt : 18 * β < 1 := by linarith
  have hvar : ∀ e : Link4 L T, HasSingleLinkVarBound (wilsonAction4 β) (fun i j => 4 * wilson4DMatrix (β/4) i j) e := by
    intro e
    simp_rw [matrix_four]
    rw [hS_eq]
    exact hasSingleLinkVarBound_wilsonWeightedAction4 (fun _ _ => by rw [abs_of_pos hβ_pos]) e
  let d : Link4 L T → ℝ := fun e => (linkSetDist4 A hA e : ℝ)
  have hd_lip : ∀ e, e ∉ B → ∀ e', wilson4DMatrix (β/4) e e' ≠ 0 → d e' ≤ d e + 1 := by
    intro e _ e' hne
    have hstep : linkDist4 e e' ≤ 1 := siteDist4_of_wilson4DMatrix_ne_zero hne
    have hnat := linkSetDist4_lip A hA hstep
    dsimp only [d]
    exact_mod_cast hnat
  have hD : ∀ e ∈ B, (linkFinsetDist4 A B hA hB : ℝ) ≤ d e := fun e he => by
    dsimp only [d]
    exact_mod_cast Finset.inf'_le (fun b => linkSetDist4 A hA b) he
  have hdec := cov_four hS_meas hS_bd B hα_pos hα_lt
    (wilson4DMatrix_nonneg (show 0 ≤ β/4 by linarith)) (wilson4DMatrix_diag (β/4))
    (fun e _ => le_trans (wilson4DMatrix_row_sum_le (show 0 ≤ β/4 by linarith) e) (by linarith))
    (fun e _ => hvar e) hd_lip hD hF_meas hF_bd hF_lip hG_meas hG_bd hG_dep hoscG
  have hpref : ∑ e : Link4 L T, Real.exp ((-Real.log (18 * β)) * d e) * v e = ∑ e ∈ A, v e := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun e he => ?_
      have hd0 : d e = 0 := by
        dsimp only [d]
        exact_mod_cast linkSetDist4_eq_zero_of_mem hA he
      simp [hd0]
    · intro e _ heA
      simp [hv_supp e heA]
  rwa [hpref] at hdec

lemma time_decay {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72)
    {F G : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) (hG : IsLocalObs4 G)
    (hF_pos : ∀ U V, (∀ e : LinkZ4, 0 ≤ e.1.2.2.2 → U e = V e) → F U = F V)
    (hG_pos : ∀ U V, (∀ e : LinkZ4, 0 ≤ e.1.2.2.2 → U e = V e) → G U = G V) :
    ∃ C : ℝ, ∀ k : ℕ,
      |wilson4DInfExpect β hβ (fun U => F (thetaSiteZ4 U) * G (timeShiftZ4 (k : ℤ) U)) -
          wilson4DInfExpect β hβ F * wilson4DInfExpect β hβ G| ≤
        C * Real.exp (-(-Real.log (18 * β)) * (k : ℝ)) := by
  rcases hF with ⟨RF, MF, hFm, hFb, hFd⟩
  rcases hG with ⟨RG, MG, hGm, hGb, hGd⟩
  have hFloc : IsLocalObs4 F := ⟨RF, MF, hFm, hFb, hFd⟩
  have hGloc : IsLocalObs4 G := ⟨RG, MG, hGm, hGb, hGd⟩
  let lam : ℝ := -Real.log (18 * β)
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  refine ⟨(2 * max MF 0 * (Fintype.card (CubeLink (RF + 1)) : ℝ)) * (2 * max MG 0), fun k => ?_⟩
  let Fth : ConfigZ4 → ℝ := fun U => F (thetaSiteZ4 U)
  let Gsh : ConfigZ4 → ℝ := fun U => G (timeShiftZ4 (k : ℤ) U)
  have hFth_loc : IsLocalObs4 Fth := isLocalObs4_thetaSiteZ4 hFloc
  have hGsh_loc : IsLocalObs4 Gsh := isLocalObs4_timeShiftZ4 (k : ℤ) hGloc
  have hlim_prod := (wilson4D_infinite_volume_exists hβ (isLocalObs4_mul hFth_loc hGsh_loc)).1
  have hlim_Fth := (wilson4D_infinite_volume_exists hβ hFth_loc).1
  have hlim_Gsh := (wilson4D_infinite_volume_exists hβ hGsh_loc).1
  rw [wilson4DInfExpect_thetaSite hβ hFloc] at hlim_Fth
  rw [wilson4DInfExpect_timeShift hβ (k : ℤ) hGloc] at hlim_Gsh
  have hlim_cov :
      Tendsto (fun N : ℕ =>
          |wilsonPeriodicBoxExpect N β (fun U => Fth U * Gsh U) -
            wilsonPeriodicBoxExpect N β Fth * wilsonPeriodicBoxExpect N β Gsh|)
        atTop
        (nhds |wilson4DInfExpect β hβ (fun U => Fth U * Gsh U) -
          wilson4DInfExpect β hβ F * wilson4DInfExpect β hβ G|) :=
    (hlim_prod.sub (hlim_Fth.mul hlim_Gsh)).abs
  refine le_of_tendsto hlim_cov ?_
  rw [Filter.eventually_atTop]
  refine ⟨RF + RG + k + 2, fun N hN => ?_⟩
  have : NeZero (2 * N + 3) := ⟨by omega⟩
  have : NeZero (2 * (N + 2)) := ⟨by omega⟩
  let L := 2 * N + 3
  let T := 2 * (N + 2)
  let π := projPeriodic L T
  let Fbox : Config4 L T → ℝ := fun U => Fth (pullbackConfig π U)
  let Gbox : Config4 L T → ℝ := fun U => Gsh (pullbackConfig π U)
  change |wilsonCov4 L T β Fbox Gbox| ≤ _
  let A : Finset (Link4 L T) :=
    (Finset.univ.filter fun c : CubeLink (RF + 1) => (cubeToZ4 (RF + 1) c.1).2.2.2 ≤ 0).image
      fun c => (π (cubeToZ4 (RF + 1) c.1), c.2)
  let B : Finset (Link4 L T) :=
    (Finset.univ.filter fun c : CubeLink RG => 0 ≤ (cubeToZ4 RG c.1).2.2.2).image
      fun c =>
        let z := cubeToZ4 RG c.1
        (π (z.1, z.2.1, z.2.2.1, z.2.2.2 + (k : ℤ)), c.2)
  have hA : A.Nonempty := by
    let z0 : SiteZ4 := (0, 0, 0, 0)
    have hz0 : siteZ4Norm z0 ≤ RF + 1 := by simp [siteZ4Norm, z0]
    let c0 : CubeLink (RF + 1) := (z4ToCube (RF + 1) z0 hz0, 0)
    refine ⟨(π (cubeToZ4 (RF + 1) c0.1), c0.2), Finset.mem_image.mpr ⟨c0, ?_, rfl⟩⟩
    simp [c0, cubeToZ4_z4ToCube (RF + 1) z0 hz0, z0]
  have hB : B.Nonempty := by
    let z0 : SiteZ4 := (0, 0, 0, 0)
    have hz0 : siteZ4Norm z0 ≤ RG := by simp [siteZ4Norm, z0]
    let c0 : CubeLink RG := (z4ToCube RG z0 hz0, 0)
    refine ⟨(π (0, 0, 0, (0 : ℤ) + (k : ℤ)), (0 : Fin 4)), Finset.mem_image.mpr ⟨c0, ?_, ?_⟩⟩
    · simp [c0, cubeToZ4_z4ToCube RG z0 hz0, z0]
    · simp [c0, cubeToZ4_z4ToCube RG z0 hz0, z0]
  have hFbox_dep : ∀ U V : Config4 L T, (∀ e ∈ A, U e = V e) → Fbox U = Fbox V := by
    intro U V hUV
    dsimp only [Fbox, Fth]
    let W : ConfigZ4 := fun e =>
      if 0 ≤ e.1.2.2.2 then thetaSiteZ4 (pullbackConfig π U) e
      else thetaSiteZ4 (pullbackConfig π V) e
    have h1 : F (thetaSiteZ4 (pullbackConfig π U)) = F W :=
      hF_pos _ _ fun e he => by simp [W, he]
    have h2 : F W = F (thetaSiteZ4 (pullbackConfig π V)) := by
      refine hFd _ _ fun ⟨⟨x0, x1, x2, t⟩, μ⟩ hz => ?_
      have ⟨h0, h1', h2', h3⟩ := (siteZ4Norm_le_iff (x0, x1, x2, t) RF).mp hz
      dsimp only at h0 h1' h2' h3
      by_cases ht : 0 ≤ t
      · simp only [W, ht, ↓reduceIte, thetaSiteZ4, pullbackConfig]
        by_cases hμ : μ.val < 3
        · simp only [hμ, ↓reduceIte]
          let z' : SiteZ4 := (x0, x1, x2, -t)
          have hz' : siteZ4Norm z' ≤ RF + 1 := by
            rw [siteZ4Norm_le_iff]; dsimp only [z']; exact ⟨by omega, by omega, by omega, by omega⟩
          let c' : CubeLink (RF + 1) := (z4ToCube (RF + 1) z' hz', μ)
          have hc'_mem : (π z', μ) ∈ A := by
            refine Finset.mem_image.mpr ⟨c', ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, c',
                cubeToZ4_z4ToCube (RF + 1) z' hz', z']
              omega
            · simp [c', cubeToZ4_z4ToCube (RF + 1) z' hz']
          exact hUV (π z', μ) hc'_mem
        · simp only [hμ, ↓reduceIte]
          congr 1
          let z' : SiteZ4 := (x0, x1, x2, -(t + 1))
          have hz' : siteZ4Norm z' ≤ RF + 1 := by
            rw [siteZ4Norm_le_iff]; dsimp only [z']; exact ⟨by omega, by omega, by omega, by omega⟩
          let c' : CubeLink (RF + 1) := (z4ToCube (RF + 1) z' hz', 3)
          have hc'_mem : (π z', 3) ∈ A := by
            refine Finset.mem_image.mpr ⟨c', ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, c',
                cubeToZ4_z4ToCube (RF + 1) z' hz', z']
              omega
            · simp [c', cubeToZ4_z4ToCube (RF + 1) z' hz']
          exact hUV (π z', 3) hc'_mem
      · simp only [W, ht, ↓reduceIte]
    exact h1.trans h2
  have hGbox_dep : ∀ U V : Config4 L T, (∀ e ∈ B, U e = V e) → Gbox U = Gbox V := by
    intro U V hUV
    dsimp only [Gbox, Gsh]
    let W : ConfigZ4 := fun e =>
      if 0 ≤ e.1.2.2.2 then timeShiftZ4 (k : ℤ) (pullbackConfig π U) e
      else timeShiftZ4 (k : ℤ) (pullbackConfig π V) e
    have h1 : G (timeShiftZ4 (k : ℤ) (pullbackConfig π U)) = G W :=
      hG_pos _ _ fun e he => by simp [W, he]
    have h2 : G W = G (timeShiftZ4 (k : ℤ) (pullbackConfig π V)) := by
      refine hGd _ _ fun ⟨⟨x0, x1, x2, t⟩, μ⟩ hz => ?_
      dsimp only at hz
      by_cases ht : 0 ≤ t
      · simp only [W, ht, ↓reduceIte, timeShiftZ4, pullbackConfig]
        let c' : CubeLink RG := (z4ToCube RG (x0, x1, x2, t) hz, μ)
        have hc'_mem : (π (x0, x1, x2, t + (k : ℤ)), μ) ∈ B := by
          refine Finset.mem_image.mpr ⟨c', ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, c',
              cubeToZ4_z4ToCube RG (x0, x1, x2, t) hz]
            exact ht
          · simp [c', cubeToZ4_z4ToCube RG (x0, x1, x2, t) hz]
        exact hUV _ hc'_mem
      · simp only [W, ht, ↓reduceIte]
    exact h1.trans h2
  have hFbox_bd : ∀ U : Config4 L T, |Fbox U| ≤ max MF 0 := fun U =>
    (hFb _).trans (le_max_left _ _)
  have hGbox_bd : ∀ U : Config4 L T, |Gbox U| ≤ max MG 0 := fun U =>
    (hGb _).trans (le_max_left _ _)
  have hFbox_lip := IsLinkLip.of_support_bound A (le_max_right MF 0) hFbox_bd hFbox_dep
  have hoscG : ∀ U V : Config4 L T, |Gbox U - Gbox V| ≤ 2 * max MG 0 := fun U V => by
    calc
      |Gbox U - Gbox V| ≤ |Gbox U| + |Gbox V| := abs_sub _ _
      _ ≤ max MG 0 + max MG 0 := add_le_add (hGbox_bd U) (hGbox_bd V)
      _ = 2 * max MG 0 := by ring
  have hdec := finite_decay L T hβ.1 (by linarith) A B hA hB
    (hFm.comp (measurable_thetaSiteZ4.comp (measurable_pullbackConfig π))) ⟨max MF 0, hFbox_bd⟩
    hFbox_lip (fun e he => by simp [he])
    (hGm.comp ((measurable_timeShiftZ4 (k : ℤ)).comp (measurable_pullbackConfig π)))
    ⟨max MG 0, hGbox_bd⟩ hGbox_dep hoscG
  have hdist : k ≤ linkFinsetDist4 A B hA hB := by
    refine Finset.le_inf' hB _ fun b hb => ?_
    refine Finset.le_inf' hA _ fun a ha => ?_
    rcases Finset.mem_image.mp ha with ⟨ca, hca, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨cb, hcb, rfl⟩
    have hta_le : (cubeToZ4 (RF + 1) ca.1).2.2.2 ≤ 0 := (Finset.mem_filter.mp hca).2
    have hta_abs : (cubeToZ4 (RF + 1) ca.1).2.2.2.natAbs ≤ RF + 1 :=
      ((siteZ4Norm_le_iff _ _).mp (siteZ4Norm_cubeToZ4_le (RF + 1) ca.1)).2.2.2
    have htb_ge : 0 ≤ (cubeToZ4 RG cb.1).2.2.2 := (Finset.mem_filter.mp hcb).2
    have htb_abs : (cubeToZ4 RG cb.1).2.2.2.natAbs ≤ RG :=
      ((siteZ4Norm_le_iff _ _).mp (siteZ4Norm_cubeToZ4_le RG cb.1)).2.2.2
    have htd : k ≤ torusDist (intModFin T (cubeToZ4 (RF + 1) ca.1).2.2.2)
        (intModFin T ((cubeToZ4 RG cb.1).2.2.2 + (k : ℤ))) := by
      let t1 : ℤ := (cubeToZ4 (RF + 1) ca.1).2.2.2
      let t2 : ℤ := (cubeToZ4 RG cb.1).2.2.2 + (k : ℤ)
      have ht2_val : (intModFin T t2).val = t2.toNat := by
        dsimp only [intModFin, T, t2]
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
      by_cases ht1_zero : t1 = 0
      · have ht1_val : (intModFin T t1).val = 0 := by simp [intModFin, ht1_zero]
        unfold torusDist
        rw [ht1_val, ht2_val]
        dsimp only [T, t2]
        split_ifs <;> omega
      · have ht1_neg : t1 < 0 := lt_of_le_of_ne hta_le ht1_zero
        have ht1_val : (intModFin T t1).val = (t1 + (T : ℤ)).toNat := by
          dsimp only [intModFin]
          have hmod : t1 % (T : ℤ) = t1 + (T : ℤ) := by
            have h1 : t1 = (T : ℤ) * (-1) + (t1 + (T : ℤ)) := by ring
            conv_lhs => rw [h1]
            rw [Int.mul_add_emod_self_left,
              Int.emod_eq_of_lt (by dsimp only [T, t1]; omega) (by dsimp only [T, t1]; omega)]
          rw [hmod]
        unfold torusDist
        rw [ht1_val, ht2_val]
        dsimp only [T, t1, t2]
        split_ifs <;> omega
    exact htd.trans (by
      simpa [linkDist4, π, projPeriodic] using
        torusDist_time_le_siteDist4 (L := L) (T := T)
          (π (cubeToZ4 (RF + 1) ca.1))
          (π ((cubeToZ4 RG cb.1).1, (cubeToZ4 RG cb.1).2.1, (cubeToZ4 RG cb.1).2.2.1,
            (cubeToZ4 RG cb.1).2.2.2 + (k : ℤ))))
  have hsumA : ∑ e ∈ A, (if e ∈ A then 2 * max MF 0 else 0) ≤
      2 * max MF 0 * (Fintype.card (CubeLink (RF + 1)) : ℝ) := by
    have hcard : A.card ≤ Fintype.card (CubeLink (RF + 1)) := by
      calc
        A.card ≤ (Finset.univ.filter fun c : CubeLink (RF + 1) =>
            (cubeToZ4 (RF + 1) c.1).2.2.2 ≤ 0).card := Finset.card_image_le
        _ ≤ (Finset.univ : Finset (CubeLink (RF + 1))).card := Finset.card_filter_le _ _
        _ = Fintype.card (CubeLink (RF + 1)) := Finset.card_univ
    calc
      ∑ e ∈ A, (if e ∈ A then 2 * max MF 0 else 0) = (A.card : ℝ) * (2 * max MF 0) := by
        rw [Finset.sum_congr rfl (g := fun _ => 2 * max MF 0) fun e he => by simp [he],
          Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card (CubeLink (RF + 1)) : ℝ) * (2 * max MF 0) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 2 * max MF 0 * (Fintype.card (CubeLink (RF + 1)) : ℝ) := mul_comm _ _
  have hexp_le : Real.exp (-lam * (linkFinsetDist4 A B hA hB : ℝ)) ≤
      Real.exp (-lam * (k : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hk : (k : ℝ) ≤ (linkFinsetDist4 A B hA hB : ℝ) := by exact_mod_cast hdist
    nlinarith
  calc
    |wilsonCov4 L T β Fbox Gbox|
        ≤ (∑ e ∈ A, if e ∈ A then 2 * max MF 0 else 0) * (2 * max MG 0) *
            Real.exp (-lam * (linkFinsetDist4 A B hA hB : ℝ)) := hdec
    _ ≤ (2 * max MF 0 * (Fintype.card (CubeLink (RF + 1)) : ℝ)) * (2 * max MG 0) *
          Real.exp (-lam * (k : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hsumA (by positivity)) hexp_le
          (Real.exp_pos _).le (by positivity)

theorem wilson_gap {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) :
    HasTransferGap (osTransfer (wilson4DInfiniteOS β hβ))
      (osVac (wilson4DInfiniteOS β hβ)) (-Real.log (18 * β)) ∧
    0 < -Real.log (18 * β) := by
  have hΔ : 0 < -Real.log (18 * β) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  refine ⟨hasTransferGap_of_connected_exp_decay_const (wilson4DInfiniteOS β hβ) hΔ
    fun (F : PosLocalGaugeObs4) => ?_, hΔ⟩
  obtain ⟨C, hC⟩ := time_decay hβ F.2.1 F.2.1 F.2.2.1 F.2.2.1
  refine ⟨C, fun k => ?_⟩
  have hconn : OSConnectedTwoPoint (wilson4DInfiniteOS β hβ) F F k =
      wilson4DInfExpect β hβ (fun U => F.1 (thetaSiteZ4 U) * F.1 (timeShiftZ4 (k : ℤ) U)) -
        wilson4DInfExpect β hβ F.1 * wilson4DInfExpect β hβ F.1 := by
    unfold OSConnectedTwoPoint wilson4DInfiniteOS
    dsimp only
    rw [posLocalGaugeShift4_iterate k F]
    have hvacL : wilson4DInfExpect β hβ (fun U => F.1 (thetaSiteZ4 U) * posLocalGaugeVac4.1 U) =
        wilson4DInfExpect β hβ F.1 := by
      have h1 : (fun U => F.1 (thetaSiteZ4 U) * posLocalGaugeVac4.1 U) =
          fun U => F.1 (thetaSiteZ4 U) := by funext U; simp [posLocalGaugeVac4]
      rw [h1]
      exact wilson4DInfExpect_thetaSite hβ F.2.1
    have hvacR : wilson4DInfExpect β hβ (fun U => posLocalGaugeVac4.1 (thetaSiteZ4 U) * F.1 U) =
        wilson4DInfExpect β hβ F.1 := by
      have h1 : (fun U => posLocalGaugeVac4.1 (thetaSiteZ4 U) * F.1 U) = F.1 := by
        funext U; simp [posLocalGaugeVac4]
      rw [h1]
    rw [hvacL, hvacR]
  rw [hconn]
  exact hC k

end YMMassGap.Slab
end
