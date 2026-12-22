module

public import MassGap.Lattice.Excitation.Defs
public import MassGap.Lattice.Excitation.HaarMoments

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators RealInnerProductSpace
open Filter MeasureTheory Topology

namespace YMMassGap.Excitation

theorem integral_su2Haar_normTrace_sub_sq (c : ℝ) :
    ∫ g : SU2, (SU2.normTrace g - c) ^ 2 ∂su2Haar = 1 / 4 + c ^ 2 := by
  have hexp : (fun g : SU2 => (SU2.normTrace g - c) ^ 2) =
      fun g => ((SU2.normTrace g) ^ 2 + (-2 * c) * SU2.normTrace g) + c ^ 2 := by
    funext g; ring
  have h1 : Integrable (fun g : SU2 => (SU2.normTrace g) ^ 2) su2Haar :=
    su2Coord_integrable_pow 0 2
  have hnt : Integrable SU2.normTrace su2Haar := by
    change Integrable (fun g : SU2 => g.1 0) su2Haar
    simpa only [pow_one] using su2Coord_integrable_pow 0 1
  have h2 : Integrable (fun g : SU2 => (-2 * c) * SU2.normTrace g) su2Haar :=
    hnt.const_mul (-2 * c)
  have h12 : Integrable (fun g : SU2 => (SU2.normTrace g) ^ 2 + (-2 * c) * SU2.normTrace g) su2Haar :=
    h1.add h2
  rw [hexp, integral_add h12 (integrable_const (c ^ 2)), integral_add h1 h2,
    integral_const_mul, integral_su2Haar_normTrace_sq, integral_su2Haar_normTrace,
    integral_const, probReal_univ, one_smul]
  ring

private lemma gibbsExpect_mono {E : Type*} [Fintype E] {S F G : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ C : ℝ, ∀ U, |S U| ≤ C)
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    (hG_meas : Measurable G) (hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG)
    (hFG : ∀ U, F U ≤ G U) :
    gibbsExpect S F ≤ gibbsExpect S G := by
  have hZ : 0 < gibbsPartition S := gibbsPartition_pos hS_meas hS_bd
  unfold gibbsExpect
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hZ).le
  refine integral_mono (integrable_mul_gibbsWeight hS_meas hS_bd hF_meas hF_bd)
    (integrable_mul_gibbsWeight hS_meas hS_bd hG_meas hG_bd) fun U => ?_
  exact mul_le_mul_of_nonneg_right (hFG U) (Real.exp_pos _).le

theorem gibbsExpect_lower_of_singleLink_osc {E : Type*} [Fintype E] [DecidableEq E]
    {S F : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ C : ℝ, ∀ U, |S U| ≤ C)
    (hF_meas : Measurable F) (hF_bd : ∃ M : ℝ, ∀ U, |F U| ≤ M)
    (hF_nn : ∀ U, 0 ≤ F U)
    (e : E) {B m : ℝ} (_hB : 0 ≤ B)
    (hosc : ∀ U : E → SU2, ∃ S₀ : ℝ, ∀ u : SU2, |S (Function.update U e u) - S₀| ≤ B)
    (hm : ∀ U : E → SU2, m ≤ ∫ u : SU2, F (Function.update U e u) ∂su2Haar) :
    m * Real.exp (-2 * B) ≤ gibbsExpect S F := by
  rcases hS_bd with ⟨C, hC⟩
  rcases hF_bd with ⟨M, hM⟩
  have hcond_ge : ∀ U : E → SU2, m * Real.exp (-2 * B) ≤ singleLinkCond S e F U := by
    intro U
    rcases hosc U with ⟨S₀, hS₀⟩
    have hupd : Measurable (fun u : SU2 => Function.update U e u) :=
      (measurable_update_prod e).comp (measurable_const.prodMk measurable_id)
    have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM U)
    have hint_F : Integrable (fun u : SU2 => F (Function.update U e u)) su2Haar :=
      Integrable.of_bound (hF_meas.comp hupd).aestronglyMeasurable M
        (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hM _)
    have hint_w : Integrable (fun u : SU2 => Real.exp (S (Function.update U e u))) su2Haar :=
      Integrable.of_bound (Real.continuous_exp.measurable.comp (hS_meas.comp hupd)).aestronglyMeasurable
        (Real.exp C) (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hC _)))
    have hint_fw : Integrable
        (fun u : SU2 => F (Function.update U e u) * Real.exp (S (Function.update U e u)))
        su2Haar :=
      Integrable.of_bound
        ((hF_meas.comp hupd).mul
          (Real.continuous_exp.measurable.comp (hS_meas.comp hupd))).aestronglyMeasurable
        (M * Real.exp C) (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (hM _) (Real.exp_le_exp.mpr ((le_abs_self _).trans (hC _)))
            (Real.exp_pos _).le hM_nn)
    have hZ_pos : 0 < singleLinkZ S e U := singleLinkZ_pos hS_meas ⟨C, hC⟩ e U
    have hZ_le : singleLinkZ S e U ≤ Real.exp (S₀ + B) := by
      unfold singleLinkZ
      calc
        ∫ u : SU2, Real.exp (S (Function.update U e u)) ∂su2Haar
            ≤ ∫ _u : SU2, Real.exp (S₀ + B) ∂su2Haar :=
              integral_mono hint_w (integrable_const _) fun u => by
                refine Real.exp_le_exp.mpr ?_
                have hle := (abs_le.mp (hS₀ u)).2
                linarith
        _ = Real.exp (S₀ + B) := by simp [integral_const]
    have hnum_ge : Real.exp (S₀ - B) * (∫ u : SU2, F (Function.update U e u) ∂su2Haar) ≤
        ∫ u : SU2, F (Function.update U e u) * Real.exp (S (Function.update U e u)) ∂su2Haar := by
      rw [← integral_const_mul]
      refine integral_mono (hint_F.const_mul _) hint_fw fun u => ?_
      rw [mul_comm (Real.exp (S₀ - B))]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hF_nn _)
      have hge := (abs_le.mp (hS₀ u)).1
      linarith
    have hI_nn : 0 ≤ ∫ u : SU2, F (Function.update U e u) ∂su2Haar :=
      integral_nonneg fun u => hF_nn _
    have hinv_ge : (Real.exp (S₀ + B))⁻¹ ≤ (singleLinkZ S e U)⁻¹ :=
      inv_anti₀ hZ_pos hZ_le
    have hratio : (Real.exp (S₀ + B))⁻¹ * Real.exp (S₀ - B) = Real.exp (-2 * B) := by
      rw [← Real.exp_neg, ← Real.exp_add]
      congr 1; ring
    unfold singleLinkCond
    calc
      m * Real.exp (-2 * B)
          ≤ (∫ u : SU2, F (Function.update U e u) ∂su2Haar) * Real.exp (-2 * B) :=
            mul_le_mul_of_nonneg_right (hm U) (Real.exp_pos _).le
      _ = (Real.exp (S₀ + B))⁻¹ *
            (Real.exp (S₀ - B) * ∫ u : SU2, F (Function.update U e u) ∂su2Haar) := by
            rw [← mul_assoc, hratio, mul_comm]
      _ ≤ (singleLinkZ S e U)⁻¹ *
            ∫ u : SU2, F (Function.update U e u) * Real.exp (S (Function.update U e u)) ∂su2Haar :=
            mul_le_mul hinv_ge hnum_ge (mul_nonneg (Real.exp_pos _).le hI_nn) (inv_pos.mpr hZ_pos).le
  have hconst_eq : m * Real.exp (-2 * B) = gibbsExpect S (fun _ => m * Real.exp (-2 * B)) :=
    (gibbsExpect_const hS_meas ⟨C, hC⟩ (m * Real.exp (-2 * B))).symm
  have hsingle_eq : gibbsExpect S (singleLinkCond S e F) = gibbsExpect S F :=
    gibbsExpect_singleLinkCond hS_meas ⟨C, hC⟩ hF_meas ⟨M, hM⟩ e
  rw [hconst_eq, ← hsingle_eq]
  exact gibbsExpect_mono hS_meas ⟨C, hC⟩ measurable_const ⟨|m * Real.exp (-2 * B)|, fun _ => le_rfl⟩
    (measurable_singleLinkCond hS_meas hF_meas e)
    ⟨M, fun U => abs_singleLinkCond_le hS_meas ⟨C, hC⟩ hF_meas hM e U⟩ hcond_ge

private lemma card_cubePlaqSet_touching_origin0 (K : ℕ) :
    ((cubePlaqSet K).filter fun q =>
      ((0, 0, 0, 0), (0 : Fin 4)) ∈ plaqLinksZ4 (cubeToZ4 K q.1) q.2.1 q.2.2).card ≤ 6 := by
  let S6 : Finset (SiteZ4 × (Fin 4 × Fin 4)) :=
    {((0, 0, 0, 0), (0, 1)), ((0, 0, 0, 0), (0, 2)), ((0, 0, 0, 0), (0, 3)),
     ((0, -1, 0, 0), (0, 1)), ((0, 0, -1, 0), (0, 2)), ((0, 0, 0, -1), (0, 3))}
  have hS6_card : S6.card ≤ 6 := by
    dsimp only [S6]
    exact (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ (by simp)
  have hcard_le : ((cubePlaqSet K).filter fun q =>
      ((0, 0, 0, 0), (0 : Fin 4)) ∈ plaqLinksZ4 (cubeToZ4 K q.1) q.2.1 q.2.2).card ≤ S6.card := by
    refine Finset.card_le_card_of_injOn (fun q => (cubeToZ4 K q.1, q.2)) ?_ ?_
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_filter] at hq
      rw [Finset.mem_coe]
      rcases hq with ⟨hq_set, he⟩
      have hp : q.2.1 < q.2.2 := (mem_plaqPairs4_iff q.2).mp (Finset.mem_filter.mp hq_set).2.1
      rcases hz : cubeToZ4 K q.1 with ⟨a0, a1, a2, a3⟩
      rcases hqp : q.2 with ⟨μ, ν⟩
      dsimp only
      rw [hz, hqp] at he ⊢
      rw [hqp] at hp
      simp only [plaqLinksZ4, Finset.mem_insert, Finset.mem_singleton] at he
      fin_cases μ <;> fin_cases ν <;> simp at hp <;>
        simp only [stepSiteZ4, Prod.mk.injEq] at he
      · rcases he with ⟨⟨rfl, rfl, rfl, rfl⟩, _⟩ | ⟨_, h⟩ | ⟨⟨rfl, h1, rfl, rfl⟩, _⟩ | ⟨_, h⟩
        · simp [S6]
        · exact absurd h (by decide)
        · have ha1 : a1 = -1 := by omega
          subst ha1; simp [S6]
        · exact absurd h (by decide)
      · rcases he with ⟨⟨rfl, rfl, rfl, rfl⟩, _⟩ | ⟨_, h⟩ | ⟨⟨rfl, rfl, h2, rfl⟩, _⟩ | ⟨_, h⟩
        · simp [S6]
        · exact absurd h (by decide)
        · have ha2 : a2 = -1 := by omega
          subst ha2; simp [S6]
        · exact absurd h (by decide)
      · rcases he with ⟨⟨rfl, rfl, rfl, rfl⟩, _⟩ | ⟨_, h⟩ | ⟨⟨rfl, rfl, rfl, h3⟩, _⟩ | ⟨_, h⟩
        · simp [S6]
        · exact absurd h (by decide)
        · have ha3 : a3 = -1 := by omega
          subst ha3; simp [S6]
        · exact absurd h (by decide)
      · rcases he with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
      · rcases he with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
      · rcases he with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
    · intro q₁ _ q₂ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (cubeToZ4_injective K h1) h2
  exact hcard_le.trans hS6_card

theorem wilsonCubeExpect_plaq_second_moment_sub_ge (K : ℕ) (hK : 1 ≤ K) (β c : ℝ) :
    (1 / 4 : ℝ) * Real.exp (-12 * |β|) ≤
      wilsonCubeExpect K β (fun U => (spatialPlaqObs U - c) ^ 2) := by
  unfold wilsonCubeExpect
  have hz0 : siteZ4Norm (0, 0, 0, 0) ≤ K := by simp [siteZ4Norm]
  let e₀ : CubeLink K := (z4ToCube K (0, 0, 0, 0) hz0, 0)
  have he₀_z4 : (cubeToZ4 K e₀.1, e₀.2) = ((0, 0, 0, 0), (0 : Fin 4)) := by
    simp [e₀, cubeToZ4_z4ToCube]
  have hF_meas : Measurable (fun W : CubeLink K → SU2 => (spatialPlaqObs (extendCubeConfig K W) - c) ^ 2) :=
    ((spatialPlaqObs_measurable.comp (measurable_extendCubeConfig K)).sub measurable_const).pow_const 2
  have hF_bd : ∃ M : ℝ, ∀ W : CubeLink K → SU2,
      |(spatialPlaqObs (extendCubeConfig K W) - c) ^ 2| ≤ M := by
    refine ⟨(1 + |c|) ^ 2, fun W => ?_⟩
    rw [abs_pow]
    have h1 : |spatialPlaqObs (extendCubeConfig K W) - c| ≤ 1 + |c| :=
      (abs_sub _ _).trans (add_le_add (spatialPlaqObs_abs_le_one _) le_rfl)
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hosc : ∀ W : CubeLink K → SU2, ∃ S₀ : ℝ, ∀ u : SU2,
      |wilsonCubeAction K β (Function.update W e₀ u) - S₀| ≤ 6 * |β| := by
    intro W
    let T := (cubePlaqSet K).filter fun q =>
      ((0, 0, 0, 0), (0 : Fin 4)) ∈ plaqLinksZ4 (cubeToZ4 K q.1) q.2.1 q.2.2
    let Tc := (cubePlaqSet K).filter fun q =>
      ((0, 0, 0, 0), (0 : Fin 4)) ∉ plaqLinksZ4 (cubeToZ4 K q.1) q.2.1 q.2.2
    refine ⟨β * ∑ q ∈ Tc, cubePlaqVal K q W, fun u => ?_⟩
    have hsplit : wilsonCubeAction K β (Function.update W e₀ u) =
        β * ∑ q ∈ T, cubePlaqVal K q (Function.update W e₀ u) +
        β * ∑ q ∈ Tc, cubePlaqVal K q (Function.update W e₀ u) := by
      rw [wilsonCubeAction_eq_mul_sum, ← Finset.sum_filter_add_sum_filter_not (cubePlaqSet K)
        (fun q => ((0, 0, 0, 0), (0 : Fin 4)) ∈ plaqLinksZ4 (cubeToZ4 K q.1) q.2.1 q.2.2),
        mul_add]
    have hTc_eq : ∑ q ∈ Tc, cubePlaqVal K q (Function.update W e₀ u) =
        ∑ q ∈ Tc, cubePlaqVal K q W := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hnot : (cubeToZ4 K e₀.1, e₀.2) ∉ plaqLinksZ4 (cubeToZ4 K q.1) q.2.1 q.2.2 := by
        rw [he₀_z4]
        exact (Finset.mem_filter.mp hq).2
      exact cubePlaqVal_update_indep hnot W u
    rw [hsplit, hTc_eq, add_sub_cancel_right, abs_mul]
    calc
      |β| * |∑ q ∈ T, cubePlaqVal K q (Function.update W e₀ u)|
          ≤ |β| * ∑ q ∈ T, |cubePlaqVal K q (Function.update W e₀ u)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ ≤ |β| * ∑ _q ∈ T, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun q _ => abs_cubePlaqVal_le_one K q _) (abs_nonneg _)
      _ = |β| * (T.card : ℝ) := by simp
      _ ≤ |β| * 6 := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact_mod_cast card_cubePlaqSet_touching_origin0 K
      _ = 6 * |β| := by ring
  have hm : ∀ W : CubeLink K → SU2,
      (1 / 4 : ℝ) ≤ ∫ u : SU2,
        (spatialPlaqObs (extendCubeConfig K (Function.update W e₀ u)) - c) ^ 2 ∂su2Haar := by
    intro W
    have he₀_mem : (cubeToZ4 K e₀.1, e₀.2) ∈
        plaqLinksZ4 (cubeToZ4 K (unitPlaq0 K hK).1) (unitPlaq0 K hK).2.1 (unitPlaq0 K hK).2.2 := by
      simp [e₀, unitPlaq0, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4]
    have hfun : (fun u : SU2 =>
        (spatialPlaqObs (extendCubeConfig K (Function.update W e₀ u)) - c) ^ 2) =
        fun u => (cubePlaqVal K (unitPlaq0 K hK) (Function.update W e₀ u) - c) ^ 2 := by
      funext u; rw [cubePlaqVal_unitPlaq0 hK]
    rw [hfun, integral_su2Haar_cubePlaqVal_pow (unitPlaq0_mem hK) he₀_mem W (fun x => (x - c) ^ 2),
      integral_su2Haar_normTrace_sub_sq c]
    nlinarith [sq_nonneg c]
  have hlow := gibbsExpect_lower_of_singleLink_osc
    (measurable_wilsonCubeAction K β) (bounded_wilsonCubeAction K β)
    hF_meas hF_bd (fun W => sq_nonneg _) e₀ (by positivity : 0 ≤ 6 * |β|) hosc hm
  simpa only [show -2 * (6 * |β|) = -12 * |β| by ring] using hlow

theorem wilsonCubeExpect_plaq_var_ge (K : ℕ) (hK : 1 ≤ K) (β : ℝ) :
    (1 / 4 : ℝ) * Real.exp (-12 * |β|) ≤
      wilsonCubeExpect K β (fun U => spatialPlaqObs U ^ 2) -
        (wilsonCubeExpect K β spatialPlaqObs) ^ 2 := by
  let c : ℝ := wilsonCubeExpect K β spatialPlaqObs
  have hlow := wilsonCubeExpect_plaq_second_moment_sub_ge K hK β c
  have hP_meas : Measurable (fun W : CubeLink K → SU2 => spatialPlaqObs (extendCubeConfig K W)) :=
    spatialPlaqObs_measurable.comp (measurable_extendCubeConfig K)
  have hcov := gibbsCov_eq_expect_centered
    (measurable_wilsonCubeAction K β) (bounded_wilsonCubeAction K β)
    hP_meas ⟨1, fun W => spatialPlaqObs_abs_le_one _⟩
    hP_meas ⟨1, fun W => spatialPlaqObs_abs_le_one _⟩ c
  have hlhs : gibbsCov (wilsonCubeAction K β)
      (fun W => spatialPlaqObs (extendCubeConfig K W))
      (fun W => spatialPlaqObs (extendCubeConfig K W)) =
      wilsonCubeExpect K β (fun U => spatialPlaqObs U ^ 2) -
        (wilsonCubeExpect K β spatialPlaqObs) ^ 2 := by
    unfold gibbsCov wilsonCubeExpect
    simp only [sq]
  have hrhs : gibbsExpect (wilsonCubeAction K β)
      (fun W => (spatialPlaqObs (extendCubeConfig K W) - c) *
        (spatialPlaqObs (extendCubeConfig K W) -
          gibbsExpect (wilsonCubeAction K β) (fun W => spatialPlaqObs (extendCubeConfig K W)))) =
      wilsonCubeExpect K β (fun U => (spatialPlaqObs U - c) ^ 2) := by
    unfold wilsonCubeExpect
    congr 1; funext W; dsimp only [c, wilsonCubeExpect]; ring
  rw [← hlhs, hcov, hrhs]
  exact hlow

theorem wilsonExpect4_plaq_second_moment_sub_ge (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 3 ≤ L) (hT : 3 ≤ T) (β c : ℝ) :
    (1 / 4 : ℝ) * Real.exp (-12 * |β|) ≤
      wilsonExpect4 L T β
        (fun U => (spatialPlaqObs (pullbackConfig (projPeriodic L T) U) - c) ^ 2) := by
  rw [wilsonExpect4_eq_gibbsExpect]
  let x₀ : Site4 L T := projPeriodic L T originZ4
  let e₀ : Link4 L T := (x₀, 0)
  have hS_meas : Measurable (wilsonAction4 (L := L) (T := T) β) :=
    (continuous_wilsonAction4 β).measurable
  have hS_bd : ∃ C : ℝ, ∀ U : Config4 L T, |wilsonAction4 (L := L) (T := T) β U| ≤ C := by
    rw [wilsonAction4_eq_weighted]
    exact bounded_wilsonWeightedAction4 (fun _ _ => β)
  have hplaq_eq : ∀ U : Config4 L T,
      spatialPlaqObs (pullbackConfig (projPeriodic L T) U) =
        SU2.normTrace (plaquetteHol4 U x₀ 0 1) := fun U => by
    unfold spatialPlaqObs plaquetteHolZ4 plaquetteHol4 pullbackConfig
    simp only [x₀, stepSite4_projPeriodic]
  have hF_meas : Measurable
      (fun U : Config4 L T => (spatialPlaqObs (pullbackConfig (projPeriodic L T) U) - c) ^ 2) :=
    ((spatialPlaqObs_measurable.comp (measurable_pullbackConfig (projPeriodic L T))).sub
      measurable_const).pow_const 2
  have hF_bd : ∃ M : ℝ, ∀ U : Config4 L T,
      |(spatialPlaqObs (pullbackConfig (projPeriodic L T) U) - c) ^ 2| ≤ M := by
    refine ⟨(1 + |c|) ^ 2, fun U => ?_⟩
    rw [abs_pow]
    have h1 : |spatialPlaqObs (pullbackConfig (projPeriodic L T) U) - c| ≤ 1 + |c| :=
      (abs_sub _ _).trans (add_le_add (spatialPlaqObs_abs_le_one _) le_rfl)
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hosc : ∀ U : Config4 L T, ∃ S₀ : ℝ, ∀ u : SU2,
      |wilsonAction4 (L := L) (T := T) β (Function.update U e₀ u) - S₀| ≤ 6 * |β| := by
    intro U
    let P : Finset (Site4 L T × (Fin 4 × Fin 4)) := (Finset.univ : Finset (Site4 L T)) ×ˢ plaqPairs4
    let Pin := P.filter fun qp => qp ∈ incidentPlaqs4 e₀
    let Pout := P.filter fun qp => qp ∉ incidentPlaqs4 e₀
    have hact_sum : ∀ V : Config4 L T,
        wilsonAction4 (L := L) (T := T) β V =
          β * ∑ qp ∈ P, SU2.normTrace (plaquetteHol4 V qp.1 qp.2.1 qp.2.2) := fun V => by
      unfold wilsonAction4
      congr 1
      rw [Finset.sum_product]
    refine ⟨β * ∑ qp ∈ Pout, SU2.normTrace (plaquetteHol4 U qp.1 qp.2.1 qp.2.2), fun u => ?_⟩
    have hsplit : wilsonAction4 (L := L) (T := T) β (Function.update U e₀ u) =
        β * ∑ qp ∈ Pin, SU2.normTrace (plaquetteHol4 (Function.update U e₀ u) qp.1 qp.2.1 qp.2.2) +
        β * ∑ qp ∈ Pout, SU2.normTrace (plaquetteHol4 (Function.update U e₀ u) qp.1 qp.2.1 qp.2.2) := by
      rw [hact_sum, ← Finset.sum_filter_add_sum_filter_not P (fun qp => qp ∈ incidentPlaqs4 e₀),
        mul_add]
    have hPout_eq : ∑ qp ∈ Pout,
          SU2.normTrace (plaquetteHol4 (Function.update U e₀ u) qp.1 qp.2.1 qp.2.2) =
        ∑ qp ∈ Pout, SU2.normTrace (plaquetteHol4 U qp.1 qp.2.1 qp.2.2) := by
      refine Finset.sum_congr rfl fun qp hqp => ?_
      rw [Finset.mem_filter, Finset.mem_product] at hqp
      have he₀_not : e₀ ∉ plaqLinks4 qp.1 qp.2.1 qp.2.2 := fun h =>
        hqp.2 (mem_incidentPlaqs4_of_mem_plaqLinks4 hqp.1.2 h)
      congr 1
      refine plaquetteHol4_congr_plaqLinks4 fun l hl => ?_
      have hne : l ≠ e₀ := fun h => he₀_not (h ▸ hl)
      simp [Function.update, hne]
    rw [hsplit, hPout_eq, add_sub_cancel_right, abs_mul]
    have hPin_card : Pin.card ≤ 6 :=
      (Finset.card_le_card fun qp hqp => (Finset.mem_filter.mp hqp).2).trans
        (card_incidentPlaqs4_le e₀)
    calc
      |β| * |∑ qp ∈ Pin, SU2.normTrace (plaquetteHol4 (Function.update U e₀ u) qp.1 qp.2.1 qp.2.2)|
          ≤ |β| * ∑ qp ∈ Pin,
              |SU2.normTrace (plaquetteHol4 (Function.update U e₀ u) qp.1 qp.2.1 qp.2.2)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ ≤ |β| * ∑ _qp ∈ Pin, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun _ _ => SU2.abs_normTrace_le_one _) (abs_nonneg _)
      _ = |β| * (Pin.card : ℝ) := by simp
      _ ≤ |β| * 6 := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact_mod_cast hPin_card
      _ = 6 * |β| := by ring
  have hm : ∀ U : Config4 L T,
      (1 / 4 : ℝ) ≤ ∫ u : SU2,
        (spatialPlaqObs (pullbackConfig (projPeriodic L T) (Function.update U e₀ u)) - c) ^ 2
          ∂su2Haar := by
    intro U
    have hne2 : (stepSite4 x₀ 0, (1 : Fin 4)) ≠ e₀ := fun h => by
      have h' := congrArg Prod.snd h
      simp [e₀] at h'
    have hne3 : (stepSite4 x₀ 1, (0 : Fin 4)) ≠ e₀ := fun h =>
      stepSite4_ne_self (by omega) (by omega) x₀ 1 (congrArg Prod.fst h)
    have hne4 : (x₀, (1 : Fin 4)) ≠ e₀ := fun h => by
      have h' := congrArg Prod.snd h
      simp [e₀] at h'
    let R : SU2 := U (stepSite4 x₀ 0, 1) * (U (stepSite4 x₀ 1, 0))⁻¹ * (U (x₀, 1))⁻¹
    have hfun : (fun u : SU2 =>
        (spatialPlaqObs (pullbackConfig (projPeriodic L T) (Function.update U e₀ u)) - c) ^ 2) =
        fun u => (SU2.normTrace (u * R) - c) ^ 2 := by
      funext u
      rw [hplaq_eq]
      unfold plaquetteHol4
      have h1 : Function.update U e₀ u (x₀, 0) = u := by simp [e₀]
      have h2 : Function.update U e₀ u (stepSite4 x₀ 0, 1) = U (stepSite4 x₀ 0, 1) := by
        simp [Function.update, hne2]
      have h3 : Function.update U e₀ u (stepSite4 x₀ 1, 0) = U (stepSite4 x₀ 1, 0) := by
        simp [Function.update, hne3]
      have h4 : Function.update U e₀ u (x₀, 1) = U (x₀, 1) := by
        simp [Function.update, hne4]
      rw [h1, h2, h3, h4]
      dsimp only [R]
      congr 3; group
    rw [hfun, integral_su2Haar_mul_right R (fun g => (SU2.normTrace g - c) ^ 2),
      integral_su2Haar_normTrace_sub_sq c]
    nlinarith [sq_nonneg c]
  have hlow := gibbsExpect_lower_of_singleLink_osc
    hS_meas hS_bd hF_meas hF_bd (fun U => sq_nonneg _) e₀ (by positivity : 0 ≤ 6 * |β|) hosc hm
  simpa only [show -2 * (6 * |β|) = -12 * |β| by ring] using hlow

theorem wilsonExpect4_plaq_var_ge (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 3 ≤ L) (hT : 3 ≤ T) (β : ℝ) :
    (1 / 4 : ℝ) * Real.exp (-12 * |β|) ≤
      wilsonExpect4 L T β
          (fun U => spatialPlaqObs (pullbackConfig (projPeriodic L T) U) ^ 2) -
        (wilsonExpect4 L T β
          (fun U => spatialPlaqObs (pullbackConfig (projPeriodic L T) U))) ^ 2 := by
  let c : ℝ := wilsonExpect4 L T β (fun U => spatialPlaqObs (pullbackConfig (projPeriodic L T) U))
  have hlow := wilsonExpect4_plaq_second_moment_sub_ge L T hL hT β c
  have hS_meas : Measurable (wilsonAction4 (L := L) (T := T) β) :=
    (continuous_wilsonAction4 β).measurable
  have hS_bd : ∃ C : ℝ, ∀ U : Config4 L T, |wilsonAction4 (L := L) (T := T) β U| ≤ C := by
    rw [wilsonAction4_eq_weighted]
    exact bounded_wilsonWeightedAction4 (fun _ _ => β)
  have hP_meas : Measurable (fun U : Config4 L T => spatialPlaqObs (pullbackConfig (projPeriodic L T) U)) :=
    spatialPlaqObs_measurable.comp (measurable_pullbackConfig (projPeriodic L T))
  have hcov := gibbsCov_eq_expect_centered hS_meas hS_bd
    hP_meas ⟨1, fun U => spatialPlaqObs_abs_le_one _⟩
    hP_meas ⟨1, fun U => spatialPlaqObs_abs_le_one _⟩ c
  have hlhs : gibbsCov (wilsonAction4 (L := L) (T := T) β)
      (fun U => spatialPlaqObs (pullbackConfig (projPeriodic L T) U))
      (fun U => spatialPlaqObs (pullbackConfig (projPeriodic L T) U)) =
      wilsonExpect4 L T β (fun U => spatialPlaqObs (pullbackConfig (projPeriodic L T) U) ^ 2) -
        (wilsonExpect4 L T β (fun U => spatialPlaqObs (pullbackConfig (projPeriodic L T) U))) ^ 2 := by
    rw [← wilsonCov4_eq_gibbsCov]
    unfold wilsonCov4
    simp only [sq]
  have hrhs : gibbsExpect (wilsonAction4 (L := L) (T := T) β)
      (fun U => (spatialPlaqObs (pullbackConfig (projPeriodic L T) U) - c) *
        (spatialPlaqObs (pullbackConfig (projPeriodic L T) U) -
          gibbsExpect (wilsonAction4 (L := L) (T := T) β)
            (fun U => spatialPlaqObs (pullbackConfig (projPeriodic L T) U)))) =
      wilsonExpect4 L T β
        (fun U => (spatialPlaqObs (pullbackConfig (projPeriodic L T) U) - c) ^ 2) := by
    rw [wilsonExpect4_eq_gibbsExpect]
    congr 1; funext U; dsimp only [c]; rw [wilsonExpect4_eq_gibbsExpect]; ring
  rw [← hlhs, hcov, hrhs]
  exact hlow

private lemma spatialPlaqObs_sq_isLocalObs4 : IsLocalObs4 (fun U => spatialPlaqObs U ^ 2) := by
  have hsq : (fun U => spatialPlaqObs U ^ 2) = fun U => spatialPlaqObs U * spatialPlaqObs U := by
    funext U; ring
  rw [hsq]
  exact isLocalObs4_mul spatialPlaqObs_isLocalObs4 spatialPlaqObs_isLocalObs4

theorem wilson4D_plaq_var_ge {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) :
    (1 / 4 : ℝ) * Real.exp (-12 * β) ≤
      wilson4DInfExpect β hβ (fun U => spatialPlaqObs U ^ 2) -
        (wilson4DInfExpect β hβ spatialPlaqObs) ^ 2 := by
  have h1 := wilson4DInfExpect_tendsto_cube hβ spatialPlaqObs_isLocalObs4
  have h2 := wilson4DInfExpect_tendsto_cube hβ spatialPlaqObs_sq_isLocalObs4
  have hvar : Tendsto
      (fun K => wilsonCubeExpect K β (fun U => spatialPlaqObs U ^ 2) -
        (wilsonCubeExpect K β spatialPlaqObs) ^ 2)
      atTop
      (nhds (wilson4DInfExpect β hβ (fun U => spatialPlaqObs U ^ 2) -
        (wilson4DInfExpect β hβ spatialPlaqObs) ^ 2)) :=
    h2.sub (h1.pow 2)
  refine ge_of_tendsto hvar ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hle := wilsonCubeExpect_plaq_var_ge K hK β
  rwa [abs_of_pos hβ.1] at hle

theorem wilson4D_plaq_os_norm_sq_ge {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) :
    (1 / 4 : ℝ) * Real.exp (-12 * β) ≤ ‖plaqExcitedVec β hβ‖ ^ 2 := by
  rw [plaqExcitedVec_norm_sq_eq hβ]
  exact wilson4D_plaq_var_ge hβ

theorem wilson4D_plaq_os_norm_pos {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) :
    0 < ‖plaqExcitedVec β hβ‖ := by
  have hsq : 0 < ‖plaqExcitedVec β hβ‖ ^ 2 :=
    lt_of_lt_of_le (by positivity) (wilson4D_plaq_os_norm_sq_ge hβ)
  nlinarith [norm_nonneg (plaqExcitedVec β hβ)]

theorem wilson4D_plaq_excited_nonzero {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) :
    plaqExcitedVec β hβ ≠ 0 ∧
    inner ℝ (plaqExcitedVec β hβ) (osVac (wilson4DInfiniteOS β hβ)) = 0 ∧
    (1 / 4 : ℝ) * Real.exp (-12 * β) ≤ ‖plaqExcitedVec β hβ‖ ^ 2 :=
  ⟨norm_pos_iff.mp (wilson4D_plaq_os_norm_pos hβ),
   plaqExcitedVec_orth_vac hβ,
   wilson4D_plaq_os_norm_sq_ge hβ⟩

theorem wilsonCubeExpect_zero_plaq_mean (K : ℕ) (hK : 1 ≤ K) :
    wilsonCubeExpect K 0 spatialPlaqObs = 0 := by
  rw [wilsonCubeExpect_zero_eq_integral]
  have hfun : (fun W => spatialPlaqObs (extendCubeConfig K W)) = cubePlaqVal K (unitPlaq0 K hK) :=
    funext fun W => (cubePlaqVal_unitPlaq0 hK W).symm
  rw [hfun]
  let e₀ : CubeLink K := (z4ToCube K (0, 0, 0, 0) (by simp [siteZ4Norm]), 0)
  refine integral_piHaar_eq_zero_of_negOne_flip e₀ fun W => ?_
  rw [cubePlaqVal_update_negOne (unitPlaq0_mem hK) e₀ W]
  have hmem : (cubeToZ4 K e₀.1, e₀.2) ∈
      plaqLinksZ4 (cubeToZ4 K (unitPlaq0 K hK).1) (unitPlaq0 K hK).2.1 (unitPlaq0 K hK).2.2 := by
    simp [e₀, unitPlaq0, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4]
  simp [hmem]

theorem wilsonCubeExpect_zero_plaq_sq (K : ℕ) (hK : 1 ≤ K) :
    wilsonCubeExpect K 0 (fun U => spatialPlaqObs U ^ 2) = 1 / 4 := by
  rw [wilsonCubeExpect_zero_eq_integral]
  have hfun : (fun W => spatialPlaqObs (extendCubeConfig K W) ^ 2) =
      fun W => (cubePlaqVal K (unitPlaq0 K hK) W) ^ 2 :=
    funext fun W => by rw [cubePlaqVal_unitPlaq0 hK]
  rw [hfun]
  exact integral_cubePlaqVal_sq (unitPlaq0_mem hK)

theorem wilsonCubeExpect_zero_plaq_one_step (K : ℕ) (hK : 1 ≤ K) :
    wilsonCubeExpect K 0 (fun U => spatialPlaqObs U * spatialPlaqObsShift1 U) = 0 := by
  rw [wilsonCubeExpect_zero_eq_integral]
  have hfun : (fun W =>
        spatialPlaqObs (extendCubeConfig K W) * spatialPlaqObsShift1 (extendCubeConfig K W)) =
      fun W => cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W :=
    funext fun W => by rw [cubePlaqVal_unitPlaq0 hK, cubePlaqVal_unitPlaq1 hK]
  rw [hfun]
  let e₀ : CubeLink K := (z4ToCube K (0, 0, 0, 0) (by simp [siteZ4Norm]), 0)
  refine integral_piHaar_eq_zero_of_negOne_flip e₀ fun W => ?_
  rw [cubePlaqVal_update_negOne (unitPlaq0_mem hK) e₀ W,
    cubePlaqVal_update_negOne (unitPlaq1_mem hK) e₀ W]
  have hmem0 : (cubeToZ4 K e₀.1, e₀.2) ∈
      plaqLinksZ4 (cubeToZ4 K (unitPlaq0 K hK).1) (unitPlaq0 K hK).2.1 (unitPlaq0 K hK).2.2 := by
    simp [e₀, unitPlaq0, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4]
  have hnot1 : (cubeToZ4 K e₀.1, e₀.2) ∉
      plaqLinksZ4 (cubeToZ4 K (unitPlaq1 K hK).1) (unitPlaq1 K hK).2.1 (unitPlaq1 K hK).2.2 := by
    simp [e₀, unitPlaq1, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4]
  simp [hmem0, hnot1]

private lemma spatialPlaqObs_sq_abs_le_one (U : ConfigZ4) : |spatialPlaqObs U ^ 2| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (spatialPlaqObs_abs_le_one U)

private lemma spatialPlaqObs_mul_shift1_abs_le_one (U : ConfigZ4) :
    |spatialPlaqObs U * spatialPlaqObsShift1 U| ≤ 1 := by
  rw [abs_mul]
  have h0 := spatialPlaqObs_abs_le_one U
  have h1 := spatialPlaqObsShift1_abs_le_one U
  nlinarith [abs_nonneg (spatialPlaqObs U), abs_nonneg (spatialPlaqObsShift1 U)]

theorem wilsonPeriodicBoxExpect_zero_plaq_moments (N : ℕ) (hN : 1 ≤ N) :
    wilsonPeriodicBoxExpect N 0 spatialPlaqObs = 0 ∧
    wilsonPeriodicBoxExpect N 0 (fun U => spatialPlaqObs U ^ 2) = 1 / 4 ∧
    wilsonPeriodicBoxExpect N 0 (fun U => spatialPlaqObs U * spatialPlaqObsShift1 U) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [wilsonPeriodicBoxExpect_zero_eq_cube N 1 hN spatialPlaqObs_measurable
      spatialPlaqObs_abs_le_one spatialPlaqObs_dep_radius_one]
    exact wilsonCubeExpect_zero_plaq_mean 1 le_rfl
  · rw [wilsonPeriodicBoxExpect_zero_eq_cube N 1 hN (spatialPlaqObs_measurable.pow_const 2)
      spatialPlaqObs_sq_abs_le_one (fun U V h => by rw [spatialPlaqObs_dep_radius_one U V h])]
    exact wilsonCubeExpect_zero_plaq_sq 1 le_rfl
  · have hm : Measurable (fun U : ConfigZ4 => spatialPlaqObs U * spatialPlaqObsShift1 U) :=
      spatialPlaqObs_measurable.mul spatialPlaqObsShift1_measurable
    rw [wilsonPeriodicBoxExpect_zero_eq_cube N 1 hN hm
      spatialPlaqObs_mul_shift1_abs_le_one
      (fun U V h => by
        rw [spatialPlaqObs_dep_radius_one U V h, spatialPlaqObsShift1_dep_radius_one U V h])]
    exact wilsonCubeExpect_zero_plaq_one_step 1 le_rfl

theorem wilson4DZeroExpect_plaq_mean :
    wilson4DZeroExpect spatialPlaqObs = 0 := by
  rw [wilson4DZeroExpect_eq_cube (K := 1) spatialPlaqObs_measurable
    spatialPlaqObs_abs_le_one spatialPlaqObs_dep_radius_one]
  exact wilsonCubeExpect_zero_plaq_mean 1 le_rfl

theorem wilson4DZeroExpect_plaq_sq :
    wilson4DZeroExpect (fun U => spatialPlaqObs U ^ 2) = 1 / 4 := by
  rw [wilson4DZeroExpect_eq_cube (K := 1) (spatialPlaqObs_measurable.pow_const 2)
    spatialPlaqObs_sq_abs_le_one (fun U V h => by rw [spatialPlaqObs_dep_radius_one U V h])]
  exact wilsonCubeExpect_zero_plaq_sq 1 le_rfl

theorem wilson4DZeroExpect_plaq_one_step :
    wilson4DZeroExpect (fun U => spatialPlaqObs U * spatialPlaqObsShift1 U) = 0 := by
  have hm : Measurable (fun U : ConfigZ4 => spatialPlaqObs U * spatialPlaqObsShift1 U) :=
    spatialPlaqObs_measurable.mul spatialPlaqObsShift1_measurable
  rw [wilson4DZeroExpect_eq_cube (K := 1) hm
    spatialPlaqObs_mul_shift1_abs_le_one
    (fun U V h => by
      rw [spatialPlaqObs_dep_radius_one U V h, spatialPlaqObsShift1_dep_radius_one U V h])]
  exact wilsonCubeExpect_zero_plaq_one_step 1 le_rfl

def zeroPlaqVec : OSHilbert wilson4DZeroCouplingOS :=
  osEmbed wilson4DZeroCouplingOS (osCenter wilson4DZeroCouplingOS spatialPlaqPosObs)

theorem zeroPlaqVec_eq_osEmbed :
    zeroPlaqVec = osEmbed wilson4DZeroCouplingOS spatialPlaqPosObs := by
  have hvac : wilson4DZeroCouplingOS.osForm spatialPlaqPosObs wilson4DZeroCouplingOS.vac = 0 := by
    change wilson4DZeroExpect (fun U => spatialPlaqObs (thetaSiteZ4 U) * posLocalGaugeVac4.1 U) = 0
    have hfun : (fun U => spatialPlaqObs (thetaSiteZ4 U) * posLocalGaugeVac4.1 U) = spatialPlaqObs := by
      funext U; rw [spatialPlaqObs_thetaSiteZ4]; simp [posLocalGaugeVac4]
    rw [hfun]
    exact wilson4DZeroExpect_plaq_mean
  let f0 : wilson4DZeroCouplingOS.Obs := spatialPlaqPosObs
  have hcenter : osCenter wilson4DZeroCouplingOS f0 = f0 := by
    unfold osCenter
    change f0 - wilson4DZeroCouplingOS.osForm spatialPlaqPosObs wilson4DZeroCouplingOS.vac •
      wilson4DZeroCouplingOS.vac = f0
    rw [hvac, zero_smul, sub_zero]
  exact congrArg (osEmbed wilson4DZeroCouplingOS) hcenter

private lemma osTransfer_eq_zero_of_inner_eq_zero (S : DiscreteOSSystem) (v : OSHilbert S)
    (h : inner ℝ v (osTransfer S v) = 0) : osTransfer S v = 0 := by
  let B : OSHilbert S → OSHilbert S → ℝ := fun x y => inner ℝ x (osTransfer S y)
  have hB_add : ∀ x y z, B (x + y) z = B x z + B y z := fun x y z =>
    inner_add_left x y (osTransfer S z)
  have hB_smul : ∀ (c : ℝ) x y, B (c • x) y = c * B x y := fun c x y =>
    real_inner_smul_left x (osTransfer S y) c
  have hB_symm : ∀ x y, B x y = B y x := fun x y => by
    dsimp only [B]
    rw [← osTransfer_symm S x y, real_inner_comm]
  have hB_nn : ∀ x, 0 ≤ B x x := osTransfer_nonneg S
  have hBvTv : B v (osTransfer S v) = 0 :=
    psdBilin_eq_zero_of_self_eq_zero B hB_add hB_smul hB_symm hB_nn h (osTransfer S v)
  have hnorm_sq : ‖osTransfer S v‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, osTransfer_symm S v (osTransfer S v)]
    exact hBvTv
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)

theorem wilson4D_zero_coupling_control :
    inner ℝ zeroPlaqVec (osVac wilson4DZeroCouplingOS) = 0 ∧
    ‖zeroPlaqVec‖ ^ 2 = 1 / 4 ∧
    zeroPlaqVec ≠ 0 ∧
    inner ℝ zeroPlaqVec (osTransfer wilson4DZeroCouplingOS zeroPlaqVec) = 0 ∧
    osTransfer wilson4DZeroCouplingOS zeroPlaqVec = 0 := by
  let f0 : wilson4DZeroCouplingOS.Obs := spatialPlaqPosObs
  have horth : inner ℝ zeroPlaqVec (osVac wilson4DZeroCouplingOS) = 0 :=
    osEmbed_center_orth_vac wilson4DZeroCouplingOS f0
  have hnorm_sq : ‖zeroPlaqVec‖ ^ 2 = 1 / 4 := by
    rw [zeroPlaqVec_eq_osEmbed]
    change ‖osEmbed wilson4DZeroCouplingOS f0‖ ^ 2 = 1 / 4
    rw [osEmbed_norm_sq]
    change wilson4DZeroExpect (fun U => spatialPlaqObs (thetaSiteZ4 U) * spatialPlaqObs U) = 1 / 4
    have hfun : (fun U => spatialPlaqObs (thetaSiteZ4 U) * spatialPlaqObs U) =
        fun U => spatialPlaqObs U ^ 2 := by
      funext U; rw [spatialPlaqObs_thetaSiteZ4, sq]
    rw [hfun]
    exact wilson4DZeroExpect_plaq_sq
  have hne : zeroPlaqVec ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_sq
    norm_num at hnorm_sq
  have hinner_T : inner ℝ zeroPlaqVec (osTransfer wilson4DZeroCouplingOS zeroPlaqVec) = 0 := by
    rw [zeroPlaqVec_eq_osEmbed]
    change inner ℝ (osEmbed wilson4DZeroCouplingOS f0)
      (osTransfer wilson4DZeroCouplingOS (osEmbed wilson4DZeroCouplingOS f0)) = 0
    rw [osTransfer_embed, osEmbed_inner]
    change wilson4DZeroExpect (fun U => spatialPlaqObs (thetaSiteZ4 U) * spatialPlaqObsShift1 U) = 0
    have hfun : (fun U => spatialPlaqObs (thetaSiteZ4 U) * spatialPlaqObsShift1 U) =
        fun U => spatialPlaqObs U * spatialPlaqObsShift1 U := by
      funext U; rw [spatialPlaqObs_thetaSiteZ4]
    rw [hfun]
    exact wilson4DZeroExpect_plaq_one_step
  have hT0 : osTransfer wilson4DZeroCouplingOS zeroPlaqVec = 0 :=
    osTransfer_eq_zero_of_inner_eq_zero wilson4DZeroCouplingOS zeroPlaqVec hinner_T
  exact ⟨horth, hnorm_sq, hne, hinner_T, hT0⟩

end YMMassGap.Excitation
end
