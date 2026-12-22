module

public import MassGap.Feedback.Directions

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Feedback

theorem time_decay {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72)
    {F G : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) (hG : IsLocalObs4 G)
    (hF_pos : ∀ U V, (∀ e : LinkZ4, 0 ≤ e.1.2.2.2 → U e = V e) → F U = F V)
    (hG_pos : ∀ U V, (∀ e : LinkZ4, 0 ≤ e.1.2.2.2 → U e = V e) → G U = G V) :
    ∃ C : ℝ, ∀ k : ℕ,
      |wilson4DInfExpect β hβ (fun U => F (thetaSiteZ4 U) * G (timeShiftZ4 (k : ℤ) U)) -
          wilson4DInfExpect β hβ F * wilson4DInfExpect β hβ G| ≤
        C * Real.exp (-(rate β) * (k : ℝ)) := by
  rcases hF with ⟨RF, MF, hFm, hFb, hFd⟩
  rcases hG with ⟨RG, MG, hGm, hGb, hGd⟩
  have hFloc : IsLocalObs4 F := ⟨RF, MF, hFm, hFb, hFd⟩
  have hGloc : IsLocalObs4 G := ⟨RG, MG, hGm, hGb, hGd⟩
  have hb : Good β := ⟨hβ.1,by linarith [hβ.2]⟩
  refine ⟨(2 * max MF 0 * (Fintype.card (CubeLink (RF + 1)) : ℝ)) * (2 * max MG 0) * cap β (RF+1), fun k => ?_⟩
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
  have ha (e : Link4 L T) (he : e ∈ A) : dist e.1.2.2.2 ≤ RF+1 := by
    rcases Finset.mem_image.mp he with ⟨c,_,rfl⟩
    have hc := ((siteZ4Norm_le_iff _ _).mp (siteZ4Norm_cubeToZ4_le (RF+1) c.1)).2.2.2
    exact (wrapped (T:=T) hc (by unfold T; omega)).le.trans hc
  have hd (e : Link4 L T) (he : e ∈ B) : k ≤ dist e.1.2.2.2 := by
    rcases Finset.mem_image.mp he with ⟨c,hc,rfl⟩
    have hp : 0 ≤ (cubeToZ4 RG c.1).2.2.2 := (Finset.mem_filter.mp hc).2
    have hu := ((siteZ4Norm_le_iff _ _).mp (siteZ4Norm_cubeToZ4_le RG c.1)).2.2.2
    have hh : ((cubeToZ4 RG c.1).2.2.2 + (k:ℤ)).natAbs ≤ RG + k := by omega
    exact (show k ≤ ((cubeToZ4 RG c.1).2.2.2 + (k:ℤ)).natAbs by omega).trans
      (wrapped (T:=T) hh (by unfold T; omega)).ge
  have hdec := finite hb A B ha hd
    (hFm.comp (measurable_thetaSiteZ4.comp (measurable_pullbackConfig π))) ⟨max MF 0, hFbox_bd⟩
    hFbox_lip (fun e he => by simp [he])
    (hGm.comp ((measurable_timeShiftZ4 (k : ℤ)).comp (measurable_pullbackConfig π)))
    ⟨max MG 0, hGbox_bd⟩ hGbox_dep hoscG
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
  exact hdec.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsumA (by positivity))
      (cap_pos hb _).le) (Real.exp_pos _).le)

theorem wilson_gap {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) :
    HasTransferGap (osTransfer (wilson4DInfiniteOS β hβ))
      (osVac (wilson4DInfiniteOS β hβ)) (rate β) ∧
    0 < rate β := by
  have hΔ : 0 < rate β := gap_pos (Good.pos ⟨hβ.1,by linarith [hβ.2]⟩)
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

end YMMassGap.Feedback
end
