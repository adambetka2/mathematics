module

public import ym_mass_gap.lattice.wilson4_d
public import ym_mass_gap.volume_gap.strong_coupling
public import ym_mass_gap.quantum_rigidity.wasserstein_su2_bessel_push

/-!
# Temporal-Gauge Haar Reduction & Chordal-Lipschitz Block Dobrushin Engine on Literal 4D SU(2)

Provides the unconditional measure-theoretic and Dobrushin foundation directly on the literal
4D periodic $SU(2)$ Wilson lattice gauge theory (`Config4 L T`, `wilsonAction4`, `wilsonPartition4`,
`wilsonExpect4`, `wilsonCov4`, `gibbsPartition`, `gibbsExpect`, `gibbsCov`):

1. **Exact Temporal-Gauge Haar Identity on Literal 4D Periodic Tori**:
   - `TempLink4 L T tSeam`, `embedTempConfig`, `wilsonTempAction4`, `wilsonTempExpect4`,
   - `wilsonPartition4_eq_temporalGaugePartition`, `wilsonPartitionRect_eq_temporalGaugePartition`,
   - `wilsonExpect4_eq_temporalGaugeExpect`, `wilsonCov4_eq_temporalGaugeCov`,
   - Exact bulk neighbor count (`tempBulk_incident_plaq_link_sum_le_14`,
     `card_tempNeighborLinks4_le_14`): every spatial link away from the seam slice `tSeam` and
     its immediate successor `finSuccMod tSeam` touches at most `14` other links in `TempLink4`.

2. **Chordal-Lipschitz Metric Utilities & `IsChordalLip`**:
   - `su2ChordDist_le_two`, `su2ChordDist_triangle`, `abs_normTrace_sub_le_su2ChordDist`,
   - `IsChordalLip`, `osc_le_two_mul_chordalLip`, `IsChordalLip.to_isLinkLip`.

3. **Literal Finite-Block Conditional Expectation `blockCond` on `(E → SU2)`**:
   - `blockUpdate`, `blockZ`, `blockCond`,
   - `blockZ_pos`, `measurable_blockCond`, `abs_blockCond_le`, `blockCond_update_indep`,
     `blockCond_eq_of_diff_eq`, `gibbsExpect_blockCond_mul`, `gibbsExpect_blockCond`,
     `gibbsCov_blockCond`, `blockCond_singleton_eq_singleLinkCond`.

4. **General Finite-Graph Chordal-Lipschitz Block & Single-Link Dobrushin Engine**:
   - `blockDobrushinUpdate`, `blockAggMatrix`,
   - `block_dobrushin_chordal_boundary_comparison`, `block_dobrushin_chordal_cov_exp_decay`,
   - `singleLink_dobrushin_chordal_boundary_comparison`,
     `singleLink_dobrushin_chordal_cov_exp_decay`.

5. **1-Sweep Measurable-to-Chordal-Lipschitz Regularization**:
   - `HasSingleLinkChordalTVBound`, `HasSingleLinkChordalActionBound`,
   - `HasSingleLinkChordalActionBound.to_chordalTVBound`,
   - `single_sweep_regularize_chordalLip`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators ENNReal NNReal
open MeasureTheory Filter Topology Set
open YMMassGap
open YMMassGap.QuantumRigidity.WassersteinSU2BesselPush

namespace Results.YMLiteral4DSU2

/-! ### 1. Exact Temporal-Gauge Haar Identity & Bulk Neighbor Count on Literal 4D Periodic Tori -/

section TemporalGauge

/-- Reduced temporal-gauge link index type: all spatial links `(x, μ)` (`μ ≠ 3`) together with
only the single time-slice of seam temporal links `(x, 3)` at `x.2.2.2 = tSeam`. -/
abbrev TempLink4 (L T : ℕ) (tSeam : Fin T) : Type :=
  { e : Link4 L T // e.2 ≠ 3 ∨ e.1.2.2.2 = tSeam }

/-- Complement of `TempLink4 L T tSeam`: the bulk temporal links `(x, 3)` with `x.2.2.2 ≠ tSeam`. -/
abbrev BulkTempLink4 (L T : ℕ) (tSeam : Fin T) : Type :=
  { e : Link4 L T // ¬(e.2 ≠ 3 ∨ e.1.2.2.2 = tSeam) }

/-- Canonical embedding of a temporal-gauge configuration into `Config4 L T`, setting every bulk
temporal link to `1 : SU2`. -/
def embedTempConfig {L T : ℕ} (tSeam : Fin T) (U : TempLink4 L T tSeam → SU2) : Config4 L T :=
  fun e => if h : e.2 ≠ 3 ∨ e.1.2.2.2 = tSeam then U ⟨e, h⟩ else 1

/-- Temporal-gauge 4D Wilson action `wilsonAction4 β (embedTempConfig tSeam U)`. -/
def wilsonTempAction4 {L T : ℕ} [NeZero L] [NeZero T]
    (tSeam : Fin T) (β : ℝ) (U : TempLink4 L T tSeam → SU2) : ℝ :=
  wilsonAction4 β (embedTempConfig tSeam U)

/-- Temporal-gauge 4D Wilson Gibbs expectation of a full-lattice observable `F : Config4 L T → ℝ`. -/
def wilsonTempExpect4 (L T : ℕ) [NeZero L] [NeZero T]
    (tSeam : Fin T) (β : ℝ) (F : Config4 L T → ℝ) : ℝ :=
  gibbsExpect (wilsonTempAction4 (L := L) (T := T) tSeam β)
    (fun U => F (embedTempConfig tSeam U))

lemma continuous_embedTempConfig {L T : ℕ} (tSeam : Fin T) :
    Continuous (embedTempConfig (L := L) (T := T) tSeam) := by
  refine continuous_pi fun e => ?_
  dsimp only [embedTempConfig]
  split_ifs with h
  · exact continuous_apply (⟨e, h⟩ : TempLink4 L T tSeam)
  · exact continuous_const

lemma continuous_wilsonTempAction4 {L T : ℕ} [NeZero L] [NeZero T]
    (tSeam : Fin T) (β : ℝ) :
    Continuous (wilsonTempAction4 (L := L) (T := T) tSeam β) :=
  (continuous_wilsonAction4 β).comp (continuous_embedTempConfig tSeam)

lemma measurable_wilsonTempAction4 {L T : ℕ} [NeZero L] [NeZero T]
    (tSeam : Fin T) (β : ℝ) :
    Measurable (wilsonTempAction4 (L := L) (T := T) tSeam β) :=
  (continuous_wilsonTempAction4 tSeam β).measurable

lemma bounded_wilsonTempAction4 {L T : ℕ} [NeZero L] [NeZero T]
    (tSeam : Fin T) (β : ℝ) :
    ∃ B : ℝ, ∀ U : TempLink4 L T tSeam → SU2, |wilsonTempAction4 tSeam β U| ≤ B :=
  ⟨|β| * ((Fintype.card (Site4 L T) * plaqPairs4.card : ℕ) : ℝ),
    fun U => wilsonAction4_abs_le β (embedTempConfig tSeam U)⟩

/-- Forward shift by `k` time steps starting at `finSuccMod tSeam`. -/
private def shiftTime {T : ℕ} [NeZero T] (tSeam : Fin T) (k : ℕ) : Fin T :=
  ⟨((finSuccMod tSeam).val + k) % T, Nat.mod_lt _ (NeZero.pos T)⟩

/-- Number of forward time steps in `{0, …, T - 1}` from `finSuccMod tSeam` to `τ`. -/
private def stepsFromStart {T : ℕ} [NeZero T] (tSeam τ : Fin T) : ℕ :=
  (τ.val + T - (finSuccMod tSeam).val) % T

private lemma stepsFromStart_lt {T : ℕ} [NeZero T] (tSeam τ : Fin T) :
    stepsFromStart tSeam τ < T :=
  Nat.mod_lt _ (NeZero.pos T)

private lemma shiftTime_stepsFromStart {T : ℕ} [NeZero T] (tSeam τ : Fin T) :
    shiftTime tSeam (stepsFromStart tSeam τ) = τ := by
  apply Fin.ext
  have hT := NeZero.pos T
  have hτ := τ.isLt
  have hs := (finSuccMod tSeam).isLt
  simp only [shiftTime, stepsFromStart, Nat.add_mod_mod]
  have hadd : (finSuccMod tSeam).val + (τ.val + T - (finSuccMod tSeam).val) = τ.val + T := by
    omega
  rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hτ]

private lemma stepsFromStart_shiftTime {T : ℕ} [NeZero T] (tSeam : Fin T) {k : ℕ} (hk : k < T) :
    stepsFromStart tSeam (shiftTime tSeam k) = k := by
  have hs := (finSuccMod tSeam).isLt
  simp only [stepsFromStart, shiftTime]
  have h1 : (((finSuccMod tSeam).val + k) % T + T - (finSuccMod tSeam).val) % T = k % T := by
    have hmod_le : ((finSuccMod tSeam).val + k) % T < T := Nat.mod_lt _ (NeZero.pos T)
    have hrew : ((finSuccMod tSeam).val + k) % T + T - (finSuccMod tSeam).val =
        ((finSuccMod tSeam).val + k) % T + (T - (finSuccMod tSeam).val) := by omega
    rw [hrew, Nat.mod_add_mod]
    have hsum : (finSuccMod tSeam).val + k + (T - (finSuccMod tSeam).val) = k + T := by omega
    rw [hsum, Nat.add_mod_right]
  rw [h1, Nat.mod_eq_of_lt hk]

private lemma shiftTime_succ {T : ℕ} [NeZero T] (tSeam : Fin T) (k : ℕ) :
    shiftTime tSeam (k + 1) = finSuccMod (shiftTime tSeam k) := by
  apply Fin.ext
  simp only [shiftTime, finSuccMod, Nat.mod_add_mod]
  rfl

private lemma shiftTime_pred_T {T : ℕ} [NeZero T] (tSeam : Fin T) :
    shiftTime tSeam (T - 1) = tSeam := by
  apply Fin.ext
  have hT := NeZero.pos T
  have ht := tSeam.isLt
  simp only [shiftTime, finSuccMod, Nat.mod_add_mod]
  have hsum : tSeam.val + 1 + (T - 1) = tSeam.val + T := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ht]

private lemma stepsFromStart_finSuccMod_of_ne {T : ℕ} [NeZero T]
    {tSeam τ : Fin T} (hτ : τ ≠ tSeam) :
    stepsFromStart tSeam (finSuccMod τ) = stepsFromStart tSeam τ + 1 := by
  have hk_lt : stepsFromStart tSeam τ < T := stepsFromStart_lt tSeam τ
  have hk_ne : stepsFromStart tSeam τ ≠ T - 1 := by
    intro hEq
    have h1 := shiftTime_stepsFromStart tSeam τ
    rw [hEq, shiftTime_pred_T] at h1
    exact hτ h1.symm
  have hk1_lt : stepsFromStart tSeam τ + 1 < T := by omega
  have hsh : shiftTime tSeam (stepsFromStart tSeam τ + 1) = finSuccMod τ := by
    rw [shiftTime_succ, shiftTime_stepsFromStart]
  rw [← hsh, stepsFromStart_shiftTime tSeam hk1_lt]

/-- Explicit temporal-gauge chain walking forward from `finSuccMod tSeam` using only bulk
temporal links `Ubulk`. -/
private def tempGaugeChain {L T : ℕ} [NeZero L] [NeZero T] (tSeam : Fin T)
    (Ubulk : BulkTempLink4 L T tSeam → SU2) (x0 : Fin L × Fin L × Fin L) : ℕ → SU2
  | 0 => 1
  | n + 1 =>
    let τ := shiftTime tSeam n
    if h : ¬((3 : Fin 4) ≠ 3 ∨ τ = tSeam) then
      tempGaugeChain tSeam Ubulk x0 n * Ubulk ⟨((x0.1, x0.2.1, x0.2.2, τ), 3), h⟩
    else
      tempGaugeChain tSeam Ubulk x0 n

/-- Explicit gauge transformation `g : Site4 L T → SU2` depending solely on the bulk temporal links
`Ubulk`, chosen so that `gaugeTransform4 g U` sets every bulk temporal link to `1 : SU2`. -/
private def tempGauge {L T : ℕ} [NeZero L] [NeZero T] (tSeam : Fin T)
    (Ubulk : BulkTempLink4 L T tSeam → SU2) (x : Site4 L T) : SU2 :=
  tempGaugeChain tSeam Ubulk (x.1, x.2.1, x.2.2.1) (stepsFromStart tSeam x.2.2.2)

private lemma tempGauge_step_time_of_ne {L T : ℕ} [NeZero L] [NeZero T] (tSeam : Fin T)
    (Ubulk : BulkTempLink4 L T tSeam → SU2) (x : Site4 L T)
    (h : ¬((3 : Fin 4) ≠ 3 ∨ x.2.2.2 = tSeam)) :
    tempGauge tSeam Ubulk (stepSite4 x 3) =
      tempGauge tSeam Ubulk x * Ubulk ⟨(x, 3), h⟩ := by
  have hτ : x.2.2.2 ≠ tSeam := fun heq => h (Or.inr heq)
  unfold tempGauge
  have hstep : stepSite4 x 3 = (x.1, x.2.1, x.2.2.1, finSuccMod x.2.2.2) := rfl
  rw [hstep]
  dsimp only
  rw [stepsFromStart_finSuccMod_of_ne hτ]
  simp only [tempGaugeChain, shiftTime_stepsFromStart]
  rw [dite_eq_left_of_eq_true (eq_true h)]

/-- Measure-preserving splitting of `Config4 L T` into temporal-gauge links `TempLink4 L T tSeam`
and bulk temporal links `BulkTempLink4 L T tSeam`. -/
def tempSplitEquiv {L T : ℕ} (tSeam : Fin T) :
    Config4 L T ≃ᵐ (TempLink4 L T tSeam → SU2) × (BulkTempLink4 L T tSeam → SU2) :=
  (YMMassGap.VolumeGap.piEquiv
    (Equiv.sumCompl (fun e : Link4 L T => e.2 ≠ 3 ∨ e.1.2.2.2 = tSeam))).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => SU2))

lemma measurePreserving_tempSplitEquiv {L T : ℕ} (tSeam : Fin T) :
    MeasurePreserving (tempSplitEquiv (L := L) (T := T) tSeam)
      (configHaar4 L T)
      ((piHaar (TempLink4 L T tSeam)).prod (piHaar (BulkTempLink4 L T tSeam))) := by
  unfold tempSplitEquiv configHaar4
  exact (measurePreserving_sumPiEquivProdPi (fun _ => su2Haar)).comp
    (YMMassGap.VolumeGap.measurePreserving_piHaar_equiv _)

private lemma tempSplitEquiv_symm_apply {L T : ℕ} (tSeam : Fin T)
    (Utemp : TempLink4 L T tSeam → SU2) (Ubulk : BulkTempLink4 L T tSeam → SU2) (e : Link4 L T) :
    (tempSplitEquiv tSeam).symm (Utemp, Ubulk) e =
      if h : e.2 ≠ 3 ∨ e.1.2.2.2 = tSeam then Utemp ⟨e, h⟩ else Ubulk ⟨e, h⟩ := by
  change (MeasurableEquiv.sumPiEquivProdPi (fun _ => SU2)).symm (Utemp, Ubulk)
      ((Equiv.sumCompl (fun e : Link4 L T => e.2 ≠ 3 ∨ e.1.2.2.2 = tSeam)).symm e) = _
  by_cases h : e.2 ≠ 3 ∨ e.1.2.2.2 = tSeam
  · simp [h, Equiv.sumCompl_symm_apply_of_pos, MeasurableEquiv.sumPiEquivProdPi]
  · simp [h, Equiv.sumCompl_symm_apply_of_neg, MeasurableEquiv.sumPiEquivProdPi]

private lemma gaugeTransform4_tempGauge_combine {L T : ℕ} [NeZero L] [NeZero T] (tSeam : Fin T)
    (Utemp : TempLink4 L T tSeam → SU2) (Ubulk : BulkTempLink4 L T tSeam → SU2) :
    gaugeTransform4 (tempGauge tSeam Ubulk) ((tempSplitEquiv tSeam).symm (Utemp, Ubulk)) =
      embedTempConfig tSeam
        (piMulEquiv
          (fun e : TempLink4 L T tSeam => tempGauge tSeam Ubulk e.1.1)
          (fun e : TempLink4 L T tSeam => (tempGauge tSeam Ubulk (stepSite4 e.1.1 e.1.2))⁻¹)
          Utemp) := by
  funext e
  by_cases h : e.2 ≠ 3 ∨ e.1.2.2.2 = tSeam
  · simp only [gaugeTransform4, embedTempConfig, tempSplitEquiv_symm_apply, h, ↓reduceDIte,
      piMulEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  · rcases e with ⟨x, μ⟩
    have hμ : μ = 3 := by
      by_contra hne
      exact h (Or.inl hne)
    subst hμ
    simp only [gaugeTransform4, embedTempConfig, tempSplitEquiv_symm_apply, h, ↓reduceDIte]
    rw [tempGauge_step_time_of_ne tSeam Ubulk x h]
    group

/-- **Core Temporal-Gauge Haar Reduction Identity**: for EVERY `L, T ≥ 1`, EVERY seam time-slice
`tSeam : Fin T`, and EVERY integrable gauge-invariant function `H : Config4 L T → ℝ`, the full
4D product Haar integral equals the reduced temporal-gauge product Haar integral. -/
theorem integral_configHaar4_eq_temporalGauge {L T : ℕ} [NeZero L] [NeZero T]
    (tSeam : Fin T) {H : Config4 L T → ℝ}
    (hH_int : Integrable H (configHaar4 L T))
    (hH_inv : ∀ (g : Site4 L T → SU2) (U : Config4 L T), H (gaugeTransform4 g U) = H U) :
    ∫ U, H U ∂configHaar4 L T =
      ∫ U, H (embedTempConfig tSeam U) ∂piHaar (TempLink4 L T tSeam) := by
  have hmp := (measurePreserving_tempSplitEquiv (L := L) (T := T) tSeam).symm
  rw [← hmp.integral_comp' (g := H)]
  have hint_prod : Integrable
      (fun p : (TempLink4 L T tSeam → SU2) × (BulkTempLink4 L T tSeam → SU2) =>
        H ((tempSplitEquiv tSeam).symm p))
      ((piHaar (TempLink4 L T tSeam)).prod (piHaar (BulkTempLink4 L T tSeam))) :=
    hmp.integrable_comp_emb (tempSplitEquiv tSeam).symm.measurableEmbedding |>.mpr hH_int
  rw [integral_prod_symm _ hint_prod]
  have hinner : ∀ Ubulk : BulkTempLink4 L T tSeam → SU2,
      (∫ Utemp, H ((tempSplitEquiv tSeam).symm (Utemp, Ubulk)) ∂piHaar (TempLink4 L T tSeam)) =
        ∫ Utemp, H (embedTempConfig tSeam Utemp) ∂piHaar (TempLink4 L T tSeam) := by
    intro Ubulk
    let a : TempLink4 L T tSeam → SU2 := fun e => tempGauge tSeam Ubulk e.1.1
    let b : TempLink4 L T tSeam → SU2 := fun e => (tempGauge tSeam Ubulk (stepSite4 e.1.1 e.1.2))⁻¹
    have hmul := (measurePreserving_piHaar_mul a b).integral_comp'
      (g := fun Utemp => H (embedTempConfig tSeam Utemp))
    rw [← hmul]
    refine integral_congr_ae (Eventually.of_forall fun Utemp => ?_)
    dsimp only
    rw [← hH_inv (tempGauge tSeam Ubulk) ((tempSplitEquiv tSeam).symm (Utemp, Ubulk)),
      gaugeTransform4_tempGauge_combine]
  simp_rw [hinner]
  simp [integral_const]

/-- **Exact Temporal-Gauge Partition Function Identity on Literal 4D Periodic Tori**:
for EVERY `L, T ≥ 1`, EVERY seam time-slice `tSeam : Fin T`, and EVERY coupling `β : ℝ`,
`wilsonPartition4 L T β = gibbsPartition (wilsonTempAction4 tSeam β)`. -/
theorem wilsonPartition4_eq_temporalGaugePartition (L T : ℕ) [NeZero L] [NeZero T]
    (tSeam : Fin T) (β : ℝ) :
    wilsonPartition4 L T β = gibbsPartition (wilsonTempAction4 (L := L) (T := T) tSeam β) := by
  unfold wilsonPartition4 gibbsPartition
  have hint : Integrable (wilsonWeight4 (L := L) (T := T) β) (configHaar4 L T) :=
    (Real.continuous_exp.comp (continuous_wilsonAction4 β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hinv : ∀ (g : Site4 L T → SU2) (U : Config4 L T),
      wilsonWeight4 β (gaugeTransform4 g U) = wilsonWeight4 β U := fun g U => by
    unfold wilsonWeight4
    rw [wilsonAction4_gauge_invariant]
  exact integral_configHaar4_eq_temporalGauge tSeam hint hinv

/-- Exact temporal-gauge partition identity for `wilsonPartitionRect L L L T β`. -/
theorem wilsonPartitionRect_eq_temporalGaugePartition (L T : ℕ) [NeZero L] [NeZero T]
    (tSeam : Fin T) (β : ℝ) :
    YMMassGap.VolumeGap.wilsonPartitionRect L L L T β =
      gibbsPartition (wilsonTempAction4 (L := L) (T := T) tSeam β) := by
  rw [YMMassGap.VolumeGap.wilsonPartitionRect_eq_wilsonPartition4]
  exact wilsonPartition4_eq_temporalGaugePartition L T tSeam β

/-- **Exact Temporal-Gauge Expectation Identity on Literal 4D Periodic Tori**:
for EVERY `L, T ≥ 1`, EVERY seam time-slice `tSeam : Fin T`, EVERY `β : ℝ`, and EVERY
gauge-invariant bounded measurable observable `F : Config4 L T → ℝ`,
`wilsonExpect4 L T β F = gibbsExpect (wilsonTempAction4 tSeam β) (fun U => F (embedTempConfig tSeam U))`. -/
theorem wilsonExpect4_eq_temporalGaugeExpect (L T : ℕ) [NeZero L] [NeZero T]
    (tSeam : Fin T) (β : ℝ) {F : Config4 L T → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ M : ℝ, ∀ U, |F U| ≤ M)
    (hF_inv : ∀ (g : Site4 L T → SU2) (U : Config4 L T), F (gaugeTransform4 g U) = F U) :
    wilsonExpect4 L T β F =
      gibbsExpect (wilsonTempAction4 (L := L) (T := T) tSeam β)
        (fun U => F (embedTempConfig tSeam U)) := by
  unfold wilsonExpect4 gibbsExpect
  rw [wilsonPartition4_eq_temporalGaugePartition L T tSeam β]
  congr 1
  have hS_bd : ∃ B : ℝ, ∀ U : Config4 L T, |wilsonAction4 β U| ≤ B :=
    ⟨|β| * ((Fintype.card (Site4 L T) * plaqPairs4.card : ℕ) : ℝ), wilsonAction4_abs_le β⟩
  have hint : Integrable (fun U => F U * wilsonWeight4 β U) (configHaar4 L T) :=
    integrable_mul_gibbsWeight (continuous_wilsonAction4 β).measurable hS_bd hF_meas hF_bd
  have hinv : ∀ (g : Site4 L T → SU2) (U : Config4 L T),
      F (gaugeTransform4 g U) * wilsonWeight4 β (gaugeTransform4 g U) =
        F U * wilsonWeight4 β U := fun g U => by
    rw [hF_inv g U]
    unfold wilsonWeight4
    rw [wilsonAction4_gauge_invariant]
  exact integral_configHaar4_eq_temporalGauge tSeam hint hinv

theorem wilsonExpect4_eq_wilsonTempExpect4 (L T : ℕ) [NeZero L] [NeZero T]
    (tSeam : Fin T) (β : ℝ) {F : Config4 L T → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ M : ℝ, ∀ U, |F U| ≤ M)
    (hF_inv : ∀ (g : Site4 L T → SU2) (U : Config4 L T), F (gaugeTransform4 g U) = F U) :
    wilsonExpect4 L T β F = wilsonTempExpect4 L T tSeam β F :=
  wilsonExpect4_eq_temporalGaugeExpect L T tSeam β hF_meas hF_bd hF_inv

/-- **Exact Temporal-Gauge Covariance Identity on Literal 4D Periodic Tori**:
for any two gauge-invariant bounded measurable observables `F, G : Config4 L T → ℝ`,
`wilsonCov4 L T β F G` equals the temporal-gauge `gibbsCov`. -/
theorem wilsonCov4_eq_temporalGaugeCov (L T : ℕ) [NeZero L] [NeZero T]
    (tSeam : Fin T) (β : ℝ) {F G : Config4 L T → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    (hF_inv : ∀ (g : Site4 L T → SU2) (U : Config4 L T), F (gaugeTransform4 g U) = F U)
    (hG_meas : Measurable G) (hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG)
    (hG_inv : ∀ (g : Site4 L T → SU2) (U : Config4 L T), G (gaugeTransform4 g U) = G U) :
    wilsonCov4 L T β F G =
      gibbsCov (wilsonTempAction4 (L := L) (T := T) tSeam β)
        (fun U => F (embedTempConfig tSeam U))
        (fun U => G (embedTempConfig tSeam U)) := by
  rcases hF_bd with ⟨MF, hMF⟩
  rcases hG_bd with ⟨MG, hMG⟩
  have hFG_bd : ∃ M : ℝ, ∀ U, |F U * G U| ≤ M :=
    ⟨max MF 0 * max MG 0, fun U => by
      rw [abs_mul]
      exact mul_le_mul ((hMF U).trans (le_max_left _ _)) ((hMG U).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _)⟩
  have hFG_meas : Measurable (fun U : Config4 L T => F U * G U) := hF_meas.mul hG_meas
  have hFG_inv : ∀ (g : Site4 L T → SU2) (U : Config4 L T),
      F (gaugeTransform4 g U) * G (gaugeTransform4 g U) = F U * G U := fun g U => by
    rw [hF_inv g U, hG_inv g U]
  unfold wilsonCov4 gibbsCov
  rw [wilsonExpect4_eq_temporalGaugeExpect L T tSeam β hFG_meas hFG_bd hFG_inv,
    wilsonExpect4_eq_temporalGaugeExpect L T tSeam β hF_meas ⟨MF, hMF⟩ hF_inv,
    wilsonExpect4_eq_temporalGaugeExpect L T tSeam β hG_meas ⟨MG, hMG⟩ hG_inv]

/-- Links of plaquette `(x, μ, ν)` belonging to the temporal-gauge index type `TempLink4 L T tSeam`. -/
def tempPlaqLinks4 {L T : ℕ} [NeZero L] [NeZero T] (tSeam : Fin T)
    (x : Site4 L T) (μ ν : Fin 4) : Finset (TempLink4 L T tSeam) :=
  Finset.univ.filter fun l : TempLink4 L T tSeam => l.1 ∈ plaqLinks4 x μ ν

/-- Finset of all other links in `TempLink4 L T tSeam` sharing at least one plaquette with `e`. -/
def tempNeighborLinks4 {L T : ℕ} [NeZero L] [NeZero T] (tSeam : Fin T)
    (e : TempLink4 L T tSeam) : Finset (TempLink4 L T tSeam) :=
  ((incidentPlaqs4 e.1).biUnion fun qp => tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2).erase e

lemma finPredMod_ne_iff_ne_finSuccMod {T : ℕ} [NeZero T] (t tSeam : Fin T) :
    finPredMod t ≠ tSeam ↔ t ≠ finSuccMod tSeam := by
  constructor
  · intro h heq
    apply h
    rw [heq, finPredMod_finSuccMod]
  · intro h heq
    apply h
    rw [← heq, finSuccMod_finPredMod]

private lemma card_tempPlaqLinks4_erase_le_three {L T : ℕ} [NeZero L] [NeZero T]
    (tSeam : Fin T) (e : TempLink4 L T tSeam) {x : Site4 L T} {μ ν : Fin 4}
    (he : e.1 ∈ plaqLinks4 x μ ν) :
    ((tempPlaqLinks4 tSeam x μ ν).erase e).card ≤ 3 := by
  have hsub : ((tempPlaqLinks4 tSeam x μ ν).erase e).image Subtype.val ⊆
      (plaqLinks4 x μ ν).erase e.1 := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨l', hl', rfl⟩
    rw [Finset.mem_erase] at hl' ⊢
    refine ⟨fun h => hl'.1 (Subtype.ext h), ?_⟩
    exact (Finset.mem_filter.mp hl'.2).2
  have hinj : ((tempPlaqLinks4 tSeam x μ ν).erase e).card =
      (((tempPlaqLinks4 tSeam x μ ν).erase e).image Subtype.val).card :=
    (Finset.card_image_of_injective _ Subtype.val_injective).symm
  rw [hinj]
  have hcard4 := card_plaqLinks4_le x μ ν
  have hcard3 : ((plaqLinks4 x μ ν).erase e.1).card ≤ 3 := by
    rw [Finset.card_erase_of_mem he]
    omega
  exact (Finset.card_le_card hsub).trans hcard3

private lemma stepSite4_time_of_ne_three {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 L T) {μ : Fin 4} (hμ : μ ≠ 3) :
    (stepSite4 x μ).2.2.2 = x.2.2.2 := by
  fin_cases μ
  · rfl
  · rfl
  · rfl
  · exact absurd rfl hμ

private lemma card_tempPlaqLinks4_temporal_fwd_le_one {L T : ℕ} [NeZero L] [NeZero T]
    (tSeam : Fin T) (e : TempLink4 L T tSeam)
    (hμ : e.1.2 ≠ 3) (ht1 : e.1.1.2.2.2 ≠ tSeam) :
    ((tempPlaqLinks4 tSeam e.1.1 e.1.2 3).erase e).card ≤ 1 := by
  let x := e.1.1
  let μ := e.1.2
  have hsub : (tempPlaqLinks4 tSeam x μ 3).erase e ⊆
      {⟨(stepSite4 x 3, μ), Or.inl hμ⟩} := by
    intro l hl
    rw [Finset.mem_erase, tempPlaqLinks4, Finset.mem_filter] at hl
    have hmem : l.1 ∈ plaqLinks4 x μ 3 := hl.2.2
    simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2 | h3 | h4
    · exact absurd (Subtype.ext h1) hl.1
    · exfalso
      have hdir : l.1.2 = 3 := congrArg Prod.snd h2
      have htime : l.1.1.2.2.2 = x.2.2.2 := by
        rw [congrArg Prod.fst h2]
        exact stepSite4_time_of_ne_three x hμ
      rcases l.2 with hne3 | hts
      · exact hne3 hdir
      · exact ht1 (htime.symm.trans hts)
    · rw [Finset.mem_singleton]
      exact Subtype.ext h3
    · exfalso
      have hdir : l.1.2 = 3 := congrArg Prod.snd h4
      have htime : l.1.1.2.2.2 = x.2.2.2 := congrArg (fun p => p.1.2.2.2) h4
      rcases l.2 with hne3 | hts
      · exact hne3 hdir
      · exact ht1 (htime.symm.trans hts)
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma card_tempPlaqLinks4_temporal_bwd_le_one {L T : ℕ} [NeZero L] [NeZero T]
    (tSeam : Fin T) (e : TempLink4 L T tSeam)
    (hμ : e.1.2 ≠ 3) (ht2 : finPredMod e.1.1.2.2.2 ≠ tSeam) :
    ((tempPlaqLinks4 tSeam (backSite4 e.1.1 3) e.1.2 3).erase e).card ≤ 1 := by
  let x := e.1.1
  let μ := e.1.2
  let y := backSite4 x 3
  have hy_time : y.2.2.2 = finPredMod x.2.2.2 := rfl
  have hsub : (tempPlaqLinks4 tSeam y μ 3).erase e ⊆
      {⟨(y, μ), Or.inl hμ⟩} := by
    intro l hl
    rw [Finset.mem_erase, tempPlaqLinks4, Finset.mem_filter] at hl
    have hmem : l.1 ∈ plaqLinks4 y μ 3 := hl.2.2
    simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2 | h3 | h4
    · rw [Finset.mem_singleton]
      exact Subtype.ext h1
    · exfalso
      have hdir : l.1.2 = 3 := congrArg Prod.snd h2
      have htime : l.1.1.2.2.2 = finPredMod x.2.2.2 := by
        rw [congrArg Prod.fst h2, stepSite4_time_of_ne_three y hμ, hy_time]
      rcases l.2 with hne3 | hts
      · exact hne3 hdir
      · exact ht2 (htime.symm.trans hts)
    · exfalso
      have hstep : stepSite4 y 3 = x := stepSite4_backSite4 x 3
      rw [hstep] at h3
      exact hl.1 (Subtype.ext h3)
    · exfalso
      have hdir : l.1.2 = 3 := congrArg Prod.snd h4
      have htime : l.1.1.2.2.2 = finPredMod x.2.2.2 := by
        rw [congrArg Prod.fst h4, hy_time]
      rcases l.2 with hne3 | hts
      · exact hne3 hdir
      · exact ht2 (htime.symm.trans hts)
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma sum_biUnion_le_nat {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℕ) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    omega

/-- **Exact Bulk Temporal-Gauge Plaquette-Link Multiplicity Bound (`≤ 14`)**:
for EVERY spatial link `e = (x, μ)` (`μ ≠ 3`) whose time coordinate `x.2.2.2` is neither `tSeam`
nor `finSuccMod tSeam` (equivalently `finPredMod x.2.2.2 ≠ tSeam`), summing the count of other
links in `TempLink4 L T tSeam` over all 6 incident plaquettes yields at most
`4 × 3 + 2 × 1 = 14`. -/
theorem tempBulk_incident_plaq_link_sum_le_14 {L T : ℕ} [NeZero L] [NeZero T]
    (tSeam : Fin T) (e : TempLink4 L T tSeam)
    (hμ : e.1.2 ≠ 3) (ht1 : e.1.1.2.2.2 ≠ tSeam) (ht2 : e.1.1.2.2.2 ≠ finSuccMod tSeam) :
    ∑ qp ∈ incidentPlaqs4 e.1, ((tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2).erase e).card ≤ 14 := by
  have ht2' : finPredMod e.1.1.2.2.2 ≠ tSeam :=
    (finPredMod_ne_iff_ne_finSuccMod e.1.1.2.2.2 tSeam).mpr ht2
  let f : Site4 L T × (Fin 4 × Fin 4) → ℕ :=
    fun qp => ((tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2).erase e).card
  change ∑ qp ∈ incidentPlaqs4 e.1, f qp ≤ 14
  have hbi : ∑ qp ∈ incidentPlaqs4 e.1, f qp ≤
      ∑ γ ∈ Finset.univ.filter (fun γ : Fin 4 => γ ≠ e.1.2),
        ∑ qp ∈ ({(e.1.1, if e.1.2 < γ then (e.1.2, γ) else (γ, e.1.2)),
          (backSite4 e.1.1 γ, if e.1.2 < γ then (e.1.2, γ) else (γ, e.1.2))} :
          Finset (Site4 L T × (Fin 4 × Fin 4))), f qp := by
    unfold incidentPlaqs4
    exact sum_biUnion_le_nat _ _ _
  have hterm : ∀ γ ∈ Finset.univ.filter (fun γ : Fin 4 => γ ≠ e.1.2),
      ∑ qp ∈ ({(e.1.1, if e.1.2 < γ then (e.1.2, γ) else (γ, e.1.2)),
        (backSite4 e.1.1 γ, if e.1.2 < γ then (e.1.2, γ) else (γ, e.1.2))} :
        Finset (Site4 L T × (Fin 4 × Fin 4))), f qp ≤
      if γ = 3 then 2 else 6 := by
    intro γ hγ
    have hγne : γ ≠ e.1.2 := (Finset.mem_filter.mp hγ).2
    let p : Fin 4 × Fin 4 := if e.1.2 < γ then (e.1.2, γ) else (γ, e.1.2)
    change ∑ qp ∈ ({(e.1.1, p), (backSite4 e.1.1 γ, p)} :
        Finset (Site4 L T × (Fin 4 × Fin 4))), f qp ≤ if γ = 3 then 2 else 6
    have hpair_le : ∑ qp ∈ ({(e.1.1, p), (backSite4 e.1.1 γ, p)} :
        Finset (Site4 L T × (Fin 4 × Fin 4))), f qp ≤ f (e.1.1, p) + f (backSite4 e.1.1 γ, p) := by
      by_cases heq : (e.1.1, p) = (backSite4 e.1.1 γ, p)
      · rw [heq, Finset.pair_eq_singleton, Finset.sum_singleton]
        omega
      · rw [Finset.sum_pair heq]
    by_cases hγ3 : γ = 3
    · subst hγ3
      simp only [↓reduceIte]
      have hlt : e.1.2 < (3 : Fin 4) := lt_of_le_of_ne (Fin.le_last e.1.2) hμ
      have hp : p = (e.1.2, 3) := by simp [p, hlt]
      have h1 : f (e.1.1, p) ≤ 1 := by
        rw [hp]
        exact card_tempPlaqLinks4_temporal_fwd_le_one tSeam e hμ ht1
      have h2 : f (backSite4 e.1.1 3, p) ≤ 1 := by
        rw [hp]
        exact card_tempPlaqLinks4_temporal_bwd_le_one tSeam e hμ ht2'
      omega
    · simp only [hγ3, ↓reduceIte]
      have hm1 : (e.1.1, p) ∈ incidentPlaqs4 e.1 := by
        simp only [incidentPlaqs4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨γ, hγne, Or.inl rfl⟩
      have hm2 : (backSite4 e.1.1 γ, p) ∈ incidentPlaqs4 e.1 := by
        simp only [incidentPlaqs4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨γ, hγne, Or.inr rfl⟩
      have h1 : f (e.1.1, p) ≤ 3 :=
        card_tempPlaqLinks4_erase_le_three tSeam e (mem_plaqLinks4_of_mem_incidentPlaqs4 hm1).1
      have h2 : f (backSite4 e.1.1 γ, p) ≤ 3 :=
        card_tempPlaqLinks4_erase_le_three tSeam e (mem_plaqLinks4_of_mem_incidentPlaqs4 hm2).1
      omega
  have hsum14 : ∑ γ ∈ Finset.univ.filter (fun γ : Fin 4 => γ ≠ e.1.2),
      (if γ = (3 : Fin 4) then (2 : ℕ) else 6) = 14 := by
    have haux : ∀ μ : Fin 4, μ ≠ 3 →
        ∑ γ ∈ Finset.univ.filter (fun γ : Fin 4 => γ ≠ μ),
          (if γ = (3 : Fin 4) then (2 : ℕ) else 6) = 14 := by
      intro μ hμ'
      fin_cases μ
      · decide
      · decide
      · decide
      · exact absurd rfl hμ'
    exact haux e.1.2 hμ
  exact hbi.trans ((Finset.sum_le_sum hterm).trans (le_of_eq hsum14))

/-- **Exact Bulk Temporal-Gauge Neighbor Count (`≤ 14`)**: every bulk spatial link `e`
(`e.1.2 ≠ 3`, `e.1.1.2.2.2 ≠ tSeam`, `e.1.1.2.2.2 ≠ finSuccMod tSeam`) touches at most `14`
other links in `TempLink4 L T tSeam`. -/
theorem card_tempNeighborLinks4_le_14 {L T : ℕ} [NeZero L] [NeZero T]
    (tSeam : Fin T) (e : TempLink4 L T tSeam)
    (hμ : e.1.2 ≠ 3) (ht1 : e.1.1.2.2.2 ≠ tSeam) (ht2 : e.1.1.2.2.2 ≠ finSuccMod tSeam) :
    (tempNeighborLinks4 tSeam e).card ≤ 14 := by
  have hsub : tempNeighborLinks4 tSeam e ⊆
      (incidentPlaqs4 e.1).biUnion fun qp => (tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2).erase e := by
    intro l hl
    rw [tempNeighborLinks4, Finset.mem_erase, Finset.mem_biUnion] at hl
    rcases hl with ⟨hne, qp, hqp, hlmem⟩
    exact Finset.mem_biUnion.mpr ⟨qp, hqp, Finset.mem_erase.mpr ⟨hne, hlmem⟩⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans (tempBulk_incident_plaq_link_sum_le_14 tSeam e hμ ht1 ht2))

/-- Universal plaquette-link multiplicity bound (`≤ 18`) for EVERY link in `TempLink4 L T tSeam`
(including seam links). -/
theorem tempPlaq_incident_link_sum_le_18 {L T : ℕ} [NeZero L] [NeZero T]
    (tSeam : Fin T) (e : TempLink4 L T tSeam) :
    ∑ qp ∈ incidentPlaqs4 e.1, ((tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2).erase e).card ≤ 18 := by
  calc
    ∑ qp ∈ incidentPlaqs4 e.1, ((tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2).erase e).card
        ≤ ∑ _qp ∈ incidentPlaqs4 e.1, 3 :=
          Finset.sum_le_sum fun qp hqp =>
            card_tempPlaqLinks4_erase_le_three tSeam e (mem_plaqLinks4_of_mem_incidentPlaqs4 hqp).1
    _ = (incidentPlaqs4 e.1).card * 3 := by simp
    _ ≤ 6 * 3 := Nat.mul_le_mul_right 3 (card_incidentPlaqs4_le e.1)
    _ = 18 := by norm_num

lemma siteDist4_of_mem_tempNeighborLinks4 {L T : ℕ} [NeZero L] [NeZero T]
    {tSeam : Fin T} {e e' : TempLink4 L T tSeam} (h : e' ∈ tempNeighborLinks4 tSeam e) :
    siteDist4 e.1.1 e'.1.1 ≤ 1 := by
  rw [tempNeighborLinks4, Finset.mem_erase, Finset.mem_biUnion] at h
  rcases h with ⟨_, qp, hqp, hlmem⟩
  have h1 := mem_plaqLinks4_of_mem_incidentPlaqs4 hqp
  have h2 : e'.1 ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 := (Finset.mem_filter.mp hlmem).2
  have hpne : qp.2.1 ≠ qp.2.2 := ne_of_lt (Finset.mem_filter.mp h1.2).2
  exact siteDist4_le_one_of_mem_plaqLinks4 hpne h1.1 h2

end TemporalGauge

/-! ### 2. Chordal-Lipschitz Metric Utilities & `IsChordalLip` -/

section ChordalLip

lemma su2ChordDist_nonneg (u v : SU2) : 0 ≤ su2ChordDist u v :=
  (su2_chordal_metric_biinvariant 1 u v).2.2.2.2

lemma su2ChordDist_symm (u v : SU2) : su2ChordDist u v = su2ChordDist v u :=
  (su2_chordal_metric_biinvariant 1 u v).2.2.2.1

lemma su2ChordDist_self (u : SU2) : su2ChordDist u u = 0 := by
  unfold su2ChordDist YMMassGap.MasterAssembly.SU2SchwingerDyson.qnormSq
    YMMassGap.MasterAssembly.SU2SchwingerDyson.qdot
  simp

/-- The chordal diameter of `SU2 = S³` is at most `2`: `su2ChordDist u v ≤ 2` for all `u, v`. -/
lemma su2ChordDist_le_two (u v : SU2) : su2ChordDist u v ≤ 2 := by
  unfold su2ChordDist
  have hsq : YMMassGap.MasterAssembly.SU2SchwingerDyson.qnormSq (u.1 - v.1) ≤ 4 := by
    unfold YMMassGap.MasterAssembly.SU2SchwingerDyson.qnormSq
      YMMassGap.MasterAssembly.SU2SchwingerDyson.qdot
    have hu := u.2
    have hv := v.2
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (u.1 0 + v.1 0), sq_nonneg (u.1 1 + v.1 1),
      sq_nonneg (u.1 2 + v.1 2), sq_nonneg (u.1 3 + v.1 3)]
  calc
    Real.sqrt (YMMassGap.MasterAssembly.SU2SchwingerDyson.qnormSq (u.1 - v.1))
        ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (2 ^ 2) := by norm_num
    _ = 2 := Real.sqrt_sq (by norm_num)

lemma su2ChordDist_triangle (u v w : SU2) :
    su2ChordDist u w ≤ su2ChordDist u v + su2ChordDist v w := by
  unfold su2ChordDist
  set a := YMMassGap.MasterAssembly.SU2SchwingerDyson.qnormSq (u.1 - v.1)
  set b := YMMassGap.MasterAssembly.SU2SchwingerDyson.qnormSq (v.1 - w.1)
  set c := YMMassGap.MasterAssembly.SU2SchwingerDyson.qnormSq (u.1 - w.1)
  have ha : 0 ≤ a := by
    unfold a YMMassGap.MasterAssembly.SU2SchwingerDyson.qnormSq
      YMMassGap.MasterAssembly.SU2SchwingerDyson.qdot
    nlinarith [sq_nonneg ((u.1 - v.1) 0), sq_nonneg ((u.1 - v.1) 1),
      sq_nonneg ((u.1 - v.1) 2), sq_nonneg ((u.1 - v.1) 3)]
  have hb : 0 ≤ b := by
    unfold b YMMassGap.MasterAssembly.SU2SchwingerDyson.qnormSq
      YMMassGap.MasterAssembly.SU2SchwingerDyson.qdot
    nlinarith [sq_nonneg ((v.1 - w.1) 0), sq_nonneg ((v.1 - w.1) 1),
      sq_nonneg ((v.1 - w.1) 2), sq_nonneg ((v.1 - w.1) 3)]
  have hcs : YMMassGap.MasterAssembly.SU2SchwingerDyson.qdot (u.1 - v.1) (v.1 - w.1) ≤
      Real.sqrt a * Real.sqrt b := by
    have hsq : (YMMassGap.MasterAssembly.SU2SchwingerDyson.qdot (u.1 - v.1) (v.1 - w.1)) ^ 2 ≤
        a * b := by
      unfold a b YMMassGap.MasterAssembly.SU2SchwingerDyson.qnormSq
        YMMassGap.MasterAssembly.SU2SchwingerDyson.qdot
      set x0 := (u.1 - v.1) 0; set x1 := (u.1 - v.1) 1
      set x2 := (u.1 - v.1) 2; set x3 := (u.1 - v.1) 3
      set y0 := (v.1 - w.1) 0; set y1 := (v.1 - w.1) 1
      set y2 := (v.1 - w.1) 2; set y3 := (v.1 - w.1) 3
      nlinarith [sq_nonneg (x0 * y1 - x1 * y0), sq_nonneg (x0 * y2 - x2 * y0),
        sq_nonneg (x0 * y3 - x3 * y0), sq_nonneg (x1 * y2 - x2 * y1),
        sq_nonneg (x1 * y3 - x3 * y1), sq_nonneg (x2 * y3 - x3 * y2)]
    have hnn : 0 ≤ Real.sqrt a * Real.sqrt b := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hmul : (Real.sqrt a * Real.sqrt b) ^ 2 = a * b := by
      rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
    nlinarith
  have hexp : c = a + b + 2 * YMMassGap.MasterAssembly.SU2SchwingerDyson.qdot (u.1 - v.1) (v.1 - w.1) := by
    unfold a b c YMMassGap.MasterAssembly.SU2SchwingerDyson.qnormSq
      YMMassGap.MasterAssembly.SU2SchwingerDyson.qdot
    simp only [Pi.sub_apply]
    ring
  have hcle : c ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith
  calc
    Real.sqrt c ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := Real.sqrt_le_sqrt hcle
    _ = Real.sqrt a + Real.sqrt b :=
      Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma abs_normTrace_sub_le_su2ChordDist (u v : SU2) :
    |SU2.normTrace u - SU2.normTrace v| ≤ su2ChordDist u v := by
  unfold su2ChordDist SU2.normTrace
  have hsq : (u.1 0 - v.1 0) ^ 2 ≤ YMMassGap.MasterAssembly.SU2SchwingerDyson.qnormSq (u.1 - v.1) := by
    unfold YMMassGap.MasterAssembly.SU2SchwingerDyson.qnormSq
      YMMassGap.MasterAssembly.SU2SchwingerDyson.qdot
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (u.1 1 - v.1 1), sq_nonneg (u.1 2 - v.1 2), sq_nonneg (u.1 3 - v.1 3)]
  calc
    |u.1 0 - v.1 0| = Real.sqrt ((u.1 0 - v.1 0) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (YMMassGap.MasterAssembly.SU2SchwingerDyson.qnormSq (u.1 - v.1)) :=
      Real.sqrt_le_sqrt hsq

/-- Coordinatewise chordal-Lipschitz bound on `(E → SU2)`:
`|F U - F V| ≤ v e * su2ChordDist (U e) (V e)` whenever `U` and `V` differ only at link `e`. -/
def IsChordalLip {E : Type*} (F : (E → SU2) → ℝ) (v : E → ℝ) : Prop :=
  (∀ e, 0 ≤ v e) ∧
  ∀ (U V : E → SU2) (e : E), (∀ x, x ≠ e → U x = V x) →
    |F U - F V| ≤ v e * su2ChordDist (U e) (V e)

lemma IsChordalLip.mono {E : Type*} {F : (E → SU2) → ℝ} {v w : E → ℝ}
    (hF : IsChordalLip F v) (hvw : ∀ e, v e ≤ w e) : IsChordalLip F w :=
  ⟨fun e => (hF.1 e).trans (hvw e), fun U V e hUV =>
    (hF.2 U V e hUV).trans (mul_le_mul_of_nonneg_right (hvw e) (su2ChordDist_nonneg _ _))⟩

lemma IsChordalLip.to_isLinkLip {E : Type*} {F : (E → SU2) → ℝ} {v : E → ℝ}
    (hF : IsChordalLip F v) : IsLinkLip F (fun e => 2 * v e) :=
  ⟨fun e => by linarith [hF.1 e], fun U V e hUV =>
    (hF.2 U V e hUV).trans <| by
      have h2 := su2ChordDist_le_two (U e) (V e)
      nlinarith [hF.1 e]⟩

lemma IsChordalLip.abs_sub_le_finset_weighted {E : Type*} [DecidableEq E]
    {F : (E → SU2) → ℝ} {v : E → ℝ} (hF : IsChordalLip F v) (s : Finset E) :
    ∀ U V : E → SU2, (∀ e, e ∉ s → U e = V e) →
      |F U - F V| ≤ ∑ e ∈ s, v e * su2ChordDist (U e) (V e) := by
  induction s using Finset.induction_on with
  | empty =>
    intro U V hUV
    have heq : U = V := funext fun e => hUV e (Finset.notMem_empty e)
    simp [heq]
  | @insert a s ha ih =>
    intro U V hUV
    let W : E → SU2 := Function.update U a (V a)
    have hUW : |F U - F W| ≤ v a * su2ChordDist (U a) (V a) := by
      have h := hF.2 U W a fun x hx => by simp [W, hx]
      simpa [W] using h
    have hWV : |F W - F V| ≤ ∑ e ∈ s, v e * su2ChordDist (U e) (V e) := by
      have h1 := ih W V fun e he => by
        by_cases hea : e = a
        · subst hea; simp [W]
        · simp only [W, Function.update_of_ne hea]
          exact hUV e (by simp [hea, he])
      refine h1.trans (le_of_eq (Finset.sum_congr rfl fun e he => ?_))
      have hea : e ≠ a := fun h => ha (h ▸ he)
      simp [W, hea]
    rw [Finset.sum_insert ha]
    calc
      |F U - F V| = |(F U - F W) + (F W - F V)| := by ring_nf
      _ ≤ |F U - F W| + |F W - F V| := abs_add_le _ _
      _ ≤ v a * su2ChordDist (U a) (V a) + ∑ e ∈ s, v e * su2ChordDist (U e) (V e) :=
        add_le_add hUW hWV

/-- Oscillation bound from `IsChordalLip`: `|F U - F V| ≤ 2 * ∑ e, v e`. -/
lemma osc_le_two_mul_chordalLip {E : Type*} [Fintype E] [DecidableEq E]
    {F : (E → SU2) → ℝ} {v : E → ℝ} (hF : IsChordalLip F v) (U V : E → SU2) :
    |F U - F V| ≤ 2 * ∑ e : E, v e := by
  have h := hF.to_isLinkLip.abs_sub_le U V
  simpa [Finset.mul_sum] using h

lemma IsChordalLip.const_mul {E : Type*} {F : (E → SU2) → ℝ} {v : E → ℝ}
    (hF : IsChordalLip F v) {c : ℝ} (hc : 0 ≤ c) :
    IsChordalLip (fun U => c * F U) (fun e => c * v e) :=
  ⟨fun e => mul_nonneg hc (hF.1 e), fun U V e hUV => by
    rw [← mul_sub, abs_mul, abs_of_nonneg hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hF.2 U V e hUV) hc⟩

lemma IsChordalLip.finset_sum {E ι : Type*} (s : Finset ι)
    {F : ι → (E → SU2) → ℝ} {v : ι → E → ℝ}
    (hF : ∀ i ∈ s, IsChordalLip (F i) (v i)) :
    IsChordalLip (fun U => ∑ i ∈ s, F i U) (fun e => ∑ i ∈ s, v i e) := by
  refine ⟨fun e => Finset.sum_nonneg fun i hi => (hF i hi).1 e, fun U V e hUV => ?_⟩
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi => (hF i hi).2 U V e hUV)

end ChordalLip

/-! ### 3. Literal Finite-Block Conditional Expectation `blockCond` on `(E → SU2)` -/

section BlockConditional

/-- Replace all link values inside `B : Finset E` with `u : B → SU2`, leaving links outside `B`
unchanged. -/
def blockUpdate {E : Type*} [DecidableEq E] (U : E → SU2) (B : Finset E)
    (u : B → SU2) : E → SU2 :=
  fun e => if h : e ∈ B then u ⟨e, h⟩ else U e

/-- Finite-block conditional partition function `Z_B(U) = ∫ exp(S(blockUpdate U B u)) du`. -/
def blockZ {E : Type*} [DecidableEq E] (S : (E → SU2) → ℝ) (B : Finset E) (U : E → SU2) : ℝ :=
  ∫ u : B → SU2, Real.exp (S (blockUpdate U B u)) ∂piHaar B

/-- Finite-block conditional expectation operator `(Γ_B F)(U) = 𝔼_S[F | U_{E \ B}]`. -/
def blockCond {E : Type*} [DecidableEq E] (S : (E → SU2) → ℝ) (B : Finset E)
    (F : (E → SU2) → ℝ) (U : E → SU2) : ℝ :=
  (∫ u : B → SU2, F (blockUpdate U B u) * Real.exp (S (blockUpdate U B u)) ∂piHaar B) /
    blockZ S B U

/-- Measurable equivalence splitting `(E → SU2)` into links outside `B` and links inside `B`. -/
def piBlockEquiv {E : Type*} [DecidableEq E] (B : Finset E) :
    (E → SU2) ≃ᵐ ({ e : E // e ∉ B } → SU2) × (B → SU2) where
  toFun U := (fun x => U x.1, fun x => U x.1)
  invFun p e := if h : e ∈ B then p.2 ⟨e, h⟩ else p.1 ⟨e, h⟩
  left_inv U := by
    funext e
    by_cases h : e ∈ B <;> simp [h]
  right_inv p := by
    apply Prod.ext
    · funext ⟨e, h⟩; simp [h]
    · funext ⟨e, h⟩; simp [h]
  measurable_toFun :=
    (measurable_pi_iff.mpr fun x => measurable_pi_apply x.1).prodMk
      (measurable_pi_iff.mpr fun x => measurable_pi_apply x.1)
  measurable_invFun := measurable_pi_iff.mpr fun e => by
    change Measurable (fun p : ({ e : E // e ∉ B } → SU2) × (B → SU2) =>
      if h : e ∈ B then p.2 ⟨e, h⟩ else p.1 ⟨e, h⟩)
    by_cases h : e ∈ B
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply (⟨e, h⟩ : B)).comp measurable_snd
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply (⟨e, h⟩ : { e : E // e ∉ B })).comp measurable_fst

lemma blockUpdate_blockUpdate {E : Type*} [DecidableEq E] (U : E → SU2) (B : Finset E)
    (u v : B → SU2) :
    blockUpdate (blockUpdate U B u) B v = blockUpdate U B v := by
  funext e
  by_cases h : e ∈ B <;> simp [blockUpdate, h]

lemma blockUpdate_update_of_mem {E : Type*} [DecidableEq E] (U : E → SU2) (B : Finset E)
    {e : E} (he : e ∈ B) (w : SU2) (u : B → SU2) :
    blockUpdate (Function.update U e w) B u = blockUpdate U B u := by
  funext x
  by_cases hx : x ∈ B
  · simp [blockUpdate, hx]
  · have hxe : x ≠ e := fun h => hx (h ▸ he)
    simp [blockUpdate, hx, Function.update, hxe]

lemma piBlockEquiv_symm_blockUpdate {E : Type*} [DecidableEq E] (B : Finset E)
    (Urest : { e : E // e ∉ B } → SU2) (u v : B → SU2) :
    blockUpdate ((piBlockEquiv B).symm (Urest, u)) B v =
      (piBlockEquiv B).symm (Urest, v) := by
  funext e
  by_cases h : e ∈ B <;> simp [blockUpdate, piBlockEquiv, h]

lemma measurePreserving_piBlockEquiv {E : Type*} [Fintype E] [DecidableEq E] (B : Finset E) :
    MeasurePreserving (piBlockEquiv B) (piHaar E)
      ((piHaar { e : E // e ∉ B }).prod (piHaar B)) := by
  have hsymm : MeasurePreserving (piBlockEquiv B).symm
      ((piHaar { e : E // e ∉ B }).prod (piHaar B)) (piHaar E) := by
    refine ⟨(piBlockEquiv B).symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (piBlockEquiv B).symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (piBlockEquiv B).symm ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi (fun x : { e : E // e ∉ B } => s x.1)) ×ˢ
          (Set.univ.pi (fun x : B => s x.1)) := by
      ext ⟨Urest, u⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
        piBlockEquiv, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk]
      constructor
      · intro h
        exact ⟨fun ⟨e, he⟩ => by simpa [he] using h e, fun ⟨e, he⟩ => by simpa [he] using h e⟩
      · rintro ⟨h1, h2⟩ e
        by_cases he : e ∈ B
        · simpa [he] using h2 ⟨e, he⟩
        · simpa [he] using h1 ⟨e, he⟩
    rw [hpre, Measure.prod_prod, piHaar, piHaar, Measure.pi_pi, Measure.pi_pi, mul_comm]
    convert Fintype.prod_subtype_mul_prod_subtype (fun e : E => e ∈ B) (fun e => su2Haar (s e))
  exact hsymm.symm

lemma integral_piHaar_blockUpdate {E : Type*} [Fintype E] [DecidableEq E] (B : Finset E)
    {H : (E → SU2) → ℝ} (hH_meas : Measurable H) (hH_bd : ∃ M : ℝ, ∀ U, |H U| ≤ M) :
    ∫ U, H U ∂piHaar E =
      ∫ Urest, (∫ u : B → SU2, H ((piBlockEquiv B).symm (Urest, u)) ∂piHaar B)
        ∂piHaar { e : E // e ∉ B } := by
  have hcomp := (measurePreserving_piBlockEquiv B).symm.integral_comp' (g := H)
  rw [← hcomp]
  rcases hH_bd with ⟨M, hM⟩
  have hint : Integrable (fun p : ({ e : E // e ∉ B } → SU2) × (B → SU2) =>
      H ((piBlockEquiv B).symm p)) ((piHaar { e : E // e ∉ B }).prod (piHaar B)) :=
    Integrable.of_bound
      (hH_meas.comp (piBlockEquiv B).symm.measurable).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hM _)
  exact integral_prod _ hint

lemma measurable_blockUpdate_prod {E : Type*} [DecidableEq E] (B : Finset E) :
    Measurable (fun p : (E → SU2) × (B → SU2) => blockUpdate p.1 B p.2) := by
  refine measurable_pi_iff.mpr fun e => ?_
  change Measurable (fun p : (E → SU2) × (B → SU2) =>
    if h : e ∈ B then p.2 ⟨e, h⟩ else p.1 e)
  by_cases h : e ∈ B
  · simp only [h, ↓reduceDIte]
    exact (measurable_pi_apply (⟨e, h⟩ : B)).comp measurable_snd
  · simp only [h, ↓reduceDIte]
    exact (measurable_pi_apply e).comp measurable_fst

lemma blockZ_pos {E : Type*} [DecidableEq E] {S : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ Bbd : ℝ, ∀ U, |S U| ≤ Bbd)
    (B : Finset E) (U : E → SU2) :
    0 < blockZ S B U := by
  rcases hS_bd with ⟨Bbd, hB⟩
  have hupd : Measurable (fun u : B → SU2 => blockUpdate U B u) :=
    (measurable_blockUpdate_prod B).comp (measurable_const.prodMk measurable_id)
  have hint : Integrable (fun u : B → SU2 => Real.exp (S (blockUpdate U B u))) (piHaar B) :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp (hS_meas.comp hupd)).aestronglyMeasurable
      (Real.exp Bbd) (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _)))
  have hle : ∫ _ : B → SU2, Real.exp (-Bbd) ∂piHaar B ≤ blockZ S B U :=
    integral_mono (integrable_const _) hint fun u =>
      Real.exp_le_exp.mpr (neg_le_of_abs_le (hB _))
  have hc : ∫ _ : B → SU2, Real.exp (-Bbd) ∂piHaar B = Real.exp (-Bbd) := by
    simp [integral_const]
  rw [hc] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

lemma measurable_blockZ {E : Type*} [DecidableEq E] {S : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (B : Finset E) :
    Measurable (blockZ S B) := by
  have hsm : StronglyMeasurable
      (fun p : (E → SU2) × (B → SU2) => Real.exp (S (blockUpdate p.1 B p.2))) :=
    (Real.continuous_exp.measurable.comp
      (hS_meas.comp (measurable_blockUpdate_prod B))).stronglyMeasurable
  exact (hsm.integral_prod_right' (ν := piHaar B)).measurable

lemma measurable_blockCond {E : Type*} [DecidableEq E] {S F : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hF_meas : Measurable F) (B : Finset E) :
    Measurable (blockCond S B F) := by
  unfold blockCond
  have hnum : StronglyMeasurable
      (fun p : (E → SU2) × (B → SU2) =>
        F (blockUpdate p.1 B p.2) * Real.exp (S (blockUpdate p.1 B p.2))) :=
    ((hF_meas.comp (measurable_blockUpdate_prod B)).mul
      (Real.continuous_exp.measurable.comp
        (hS_meas.comp (measurable_blockUpdate_prod B)))).stronglyMeasurable
  exact (hnum.integral_prod_right' (ν := piHaar B)).measurable.div (measurable_blockZ hS_meas B)

lemma abs_blockCond_le {E : Type*} [DecidableEq E] {S F : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ Bbd : ℝ, ∀ U, |S U| ≤ Bbd)
    (hF_meas : Measurable F) {M : ℝ} (hM : ∀ U, |F U| ≤ M)
    (B : Finset E) (U : E → SU2) :
    |blockCond S B F U| ≤ M := by
  rcases hS_bd with ⟨Bbd, hB⟩
  have hZ : 0 < blockZ S B U := blockZ_pos hS_meas ⟨Bbd, hB⟩ B U
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM U)
  have hupd : Measurable (fun u : B → SU2 => blockUpdate U B u) :=
    (measurable_blockUpdate_prod B).comp (measurable_const.prodMk measurable_id)
  have hint_w : Integrable (fun u : B → SU2 => Real.exp (S (blockUpdate U B u))) (piHaar B) :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp (hS_meas.comp hupd)).aestronglyMeasurable
      (Real.exp Bbd) (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _)))
  have hint_fw : Integrable
      (fun u : B → SU2 => F (blockUpdate U B u) * Real.exp (S (blockUpdate U B u)))
      (piHaar B) :=
    Integrable.of_bound
      ((hF_meas.comp hupd).mul
        (Real.continuous_exp.measurable.comp (hS_meas.comp hupd))).aestronglyMeasurable
      (M * Real.exp Bbd) (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (hM _) (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _)))
          (Real.exp_pos _).le hM_nn)
  unfold blockCond
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  calc
    |∫ u : B → SU2, F (blockUpdate U B u) * Real.exp (S (blockUpdate U B u)) ∂piHaar B|
        ≤ ∫ u : B → SU2, |F (blockUpdate U B u) * Real.exp (S (blockUpdate U B u))| ∂piHaar B :=
          abs_integral_le_integral_abs
    _ ≤ ∫ u : B → SU2, M * Real.exp (S (blockUpdate U B u)) ∂piHaar B :=
          integral_mono hint_fw.abs (hint_w.const_mul M) fun u => by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right (hM _) (Real.exp_pos _).le
    _ = M * blockZ S B U := integral_const_mul M _

lemma blockCond_update_indep {E : Type*} [DecidableEq E]
    (S : (E → SU2) → ℝ) (B : Finset E) (F : (E → SU2) → ℝ) (U : E → SU2) (u : B → SU2) :
    blockCond S B F (blockUpdate U B u) = blockCond S B F U := by
  unfold blockCond blockZ
  simp_rw [blockUpdate_blockUpdate]

lemma blockCond_single_update_indep {E : Type*} [DecidableEq E]
    (S : (E → SU2) → ℝ) (B : Finset E) (F : (E → SU2) → ℝ) (U : E → SU2)
    {e : E} (he : e ∈ B) (w : SU2) :
    blockCond S B F (Function.update U e w) = blockCond S B F U := by
  unfold blockCond blockZ
  simp_rw [blockUpdate_update_of_mem U B he w]

lemma blockCond_eq_of_diff_eq {E : Type*} [DecidableEq E]
    {S₁ S₂ : (E → SU2) → ℝ} (B : Finset E) (F : (E → SU2) → ℝ)
    (hdiff : ∀ (U : E → SU2) (u v : B → SU2),
      S₁ (blockUpdate U B u) - S₁ (blockUpdate U B v) =
        S₂ (blockUpdate U B u) - S₂ (blockUpdate U B v)) :
    blockCond S₁ B F = blockCond S₂ B F := by
  funext U
  let u0 : B → SU2 := fun _ => 1
  let d : ℝ := S₁ (blockUpdate U B u0) - S₂ (blockUpdate U B u0)
  have hrel : ∀ u : B → SU2, Real.exp (S₁ (blockUpdate U B u)) =
      Real.exp d * Real.exp (S₂ (blockUpdate U B u)) := fun u => by
    rw [← Real.exp_add]
    congr 1
    have h := hdiff U u u0
    dsimp only [d]; linarith
  unfold blockCond blockZ
  simp_rw [hrel]
  have h1 : (fun u : B → SU2 => F (blockUpdate U B u) *
      (Real.exp d * Real.exp (S₂ (blockUpdate U B u)))) =
      fun u => Real.exp d *
        (F (blockUpdate U B u) * Real.exp (S₂ (blockUpdate U B u))) := by
    funext u; ring
  have hexp : Real.exp d ≠ 0 := ne_of_gt (Real.exp_pos d)
  rw [h1, integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hexp]

/-- Single-link conditional difference equality on every `e ∈ B` implies block conditional
difference equality on `B`. -/
lemma block_diff_eq_of_singleLink_diff_eq {E : Type*} [DecidableEq E]
    {S₁ S₂ : (E → SU2) → ℝ} (B : Finset E)
    (hsingle : ∀ e ∈ B, ∀ (U : E → SU2) (a b : SU2),
      S₁ (Function.update U e a) - S₁ (Function.update U e b) =
        S₂ (Function.update U e a) - S₂ (Function.update U e b)) :
    ∀ (U : E → SU2) (u v : B → SU2),
      S₁ (blockUpdate U B u) - S₁ (blockUpdate U B v) =
        S₂ (blockUpdate U B u) - S₂ (blockUpdate U B v) := by
  have hgen : ∀ (s : Finset E), s ⊆ B →
      ∀ (U V : E → SU2), (∀ e, e ∉ s → U e = V e) →
        S₁ U - S₁ V = S₂ U - S₂ V := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      intro U V hUV
      have heq : U = V := funext fun e => hUV e (Finset.notMem_empty e)
      simp [heq]
    | @insert a s ha ih =>
      intro U V hUV
      have haB : a ∈ B := hs (Finset.mem_insert_self a s)
      have hsB : s ⊆ B := Finset.Subset.trans (Finset.subset_insert a s) hs
      let W : E → SU2 := Function.update U a (V a)
      have hU_eq : U = Function.update U a (U a) := (Function.update_eq_self a U).symm
      have h1 : S₁ U - S₁ W = S₂ U - S₂ W := by
        conv_lhs => rw [hU_eq]
        conv_rhs => rw [hU_eq]
        exact hsingle a haB U (U a) (V a)
      have h2 : S₁ W - S₁ V = S₂ W - S₂ V := by
        refine ih hsB W V fun e he => ?_
        by_cases hea : e = a
        · subst hea; simp [W]
        · simp only [W, Function.update_of_ne hea]
          exact hUV e (by simp [hea, he])
      linarith
  intro U u v
  refine hgen B (Finset.Subset.refl B) (blockUpdate U B u) (blockUpdate U B v) fun e he => ?_
  simp [blockUpdate, he]

/-- Linearity of `gibbsExpect` over finite sums of bounded measurable observables. -/
lemma gibbsExpect_finset_sum {E ι : Type*} [Fintype E] {S : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (s : Finset ι) {F : ι → (E → SU2) → ℝ}
    (hF_meas : ∀ i ∈ s, Measurable (F i))
    (hF_bd : ∀ i ∈ s, ∃ M : ℝ, ∀ U, |F i U| ≤ M) :
    gibbsExpect S (fun U => ∑ i ∈ s, F i U) = ∑ i ∈ s, gibbsExpect S (F i) := by
  unfold gibbsExpect
  rw [← Finset.mul_sum]
  congr 1
  have hrew : (fun U => (∑ i ∈ s, F i U) * gibbsWeight S U) =
      fun U => ∑ i ∈ s, F i U * gibbsWeight S U := by
    funext U; rw [Finset.sum_mul]
  rw [hrew]
  exact integral_finsetSum s fun i hi =>
    integrable_mul_gibbsWeight hS_meas hS_bd (hF_meas i hi) (hF_bd i hi)

/-- Tower property of the finite-block conditional expectation `blockCond` against any observable
`G` independent of `B`. -/
lemma gibbsExpect_blockCond_mul {E : Type*} [Fintype E] [DecidableEq E]
    {S F G : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ Bbd : ℝ, ∀ U, |S U| ≤ Bbd)
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    (hG_meas : Measurable G) (hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG)
    (B : Finset E) (hG_indep : ∀ (U : E → SU2) (u : B → SU2), G (blockUpdate U B u) = G U) :
    gibbsExpect S (fun U => blockCond S B F U * G U) =
      gibbsExpect S (fun U => F U * G U) := by
  rcases hS_bd with ⟨Bbd, hB⟩
  rcases hF_bd with ⟨MF, hMF⟩
  rcases hG_bd with ⟨MG, hMG⟩
  have hMF_nn : 0 ≤ MF := (abs_nonneg _).trans (hMF (fun _ => 1))
  have hMG_nn : 0 ≤ MG := (abs_nonneg _).trans (hMG (fun _ => 1))
  unfold gibbsExpect
  congr 1
  have hH1_meas : Measurable (fun U => blockCond S B F U * G U * gibbsWeight S U) :=
    ((measurable_blockCond hS_meas hF_meas B).mul hG_meas).mul
      (Real.continuous_exp.measurable.comp hS_meas)
  have hH1_bd : ∃ M : ℝ, ∀ U, |blockCond S B F U * G U * gibbsWeight S U| ≤ M :=
    ⟨MF * MG * Real.exp Bbd, fun U => by
      rw [abs_mul, abs_mul, gibbsWeight, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul ?_ (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB U)))
        (Real.exp_pos _).le (mul_nonneg hMF_nn hMG_nn)
      exact mul_le_mul (abs_blockCond_le hS_meas ⟨Bbd, hB⟩ hF_meas hMF B U)
        (hMG U) (abs_nonneg _) hMF_nn⟩
  have hH2_meas : Measurable (fun U => F U * G U * gibbsWeight S U) :=
    (hF_meas.mul hG_meas).mul (Real.continuous_exp.measurable.comp hS_meas)
  have hH2_bd : ∃ M : ℝ, ∀ U, |F U * G U * gibbsWeight S U| ≤ M :=
    ⟨MF * MG * Real.exp Bbd, fun U => by
      rw [abs_mul, abs_mul, gibbsWeight, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul (mul_le_mul (hMF U) (hMG U) (abs_nonneg _) hMF_nn)
        (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB U)))
        (Real.exp_pos _).le (mul_nonneg hMF_nn hMG_nn)⟩
  rw [integral_piHaar_blockUpdate B hH1_meas hH1_bd, integral_piHaar_blockUpdate B hH2_meas hH2_bd]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Urest => ?_)
  let U0 : E → SU2 := (piBlockEquiv B).symm (Urest, fun _ => 1)
  have hupd_eq : ∀ u : B → SU2, (piBlockEquiv B).symm (Urest, u) = blockUpdate U0 B u :=
    fun u => (piBlockEquiv_symm_blockUpdate B Urest (fun _ => 1) u).symm
  simp_rw [hupd_eq, blockCond_update_indep, hG_indep]
  have hconst : (fun u : B → SU2 =>
      blockCond S B F U0 * G U0 * gibbsWeight S (blockUpdate U0 B u)) =
      fun u => (blockCond S B F U0 * G U0) * Real.exp (S (blockUpdate U0 B u)) := rfl
  rw [hconst, integral_const_mul]
  change (blockCond S B F U0 * G U0) * blockZ S B U0 =
    ∫ u : B → SU2, F (blockUpdate U0 B u) * G U0 * Real.exp (S (blockUpdate U0 B u)) ∂piHaar B
  have hZ : blockZ S B U0 ≠ 0 := ne_of_gt (blockZ_pos hS_meas ⟨Bbd, hB⟩ B U0)
  have hmul : (fun u : B → SU2 =>
      F (blockUpdate U0 B u) * G U0 * Real.exp (S (blockUpdate U0 B u))) =
      fun u => G U0 * (F (blockUpdate U0 B u) * Real.exp (S (blockUpdate U0 B u))) := by
    funext u; ring
  rw [hmul, integral_const_mul]
  unfold blockCond
  field_simp [hZ]

lemma gibbsExpect_blockCond {E : Type*} [Fintype E] [DecidableEq E]
    {S F : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ Bbd : ℝ, ∀ U, |S U| ≤ Bbd)
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    (B : Finset E) :
    gibbsExpect S (blockCond S B F) = gibbsExpect S F := by
  have h := gibbsExpect_blockCond_mul (G := fun _ => (1 : ℝ))
    hS_meas hS_bd hF_meas hF_bd measurable_const ⟨1, fun _ => by norm_num⟩ B (fun _ _ => rfl)
  simpa using h

lemma gibbsCov_blockCond {E : Type*} [Fintype E] [DecidableEq E]
    {S F G : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ Bbd : ℝ, ∀ U, |S U| ≤ Bbd)
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    (hG_meas : Measurable G) (hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG)
    (B : Finset E) (hG_indep : ∀ (U : E → SU2) (u : B → SU2), G (blockUpdate U B u) = G U) :
    gibbsCov S (blockCond S B F) G = gibbsCov S F G := by
  unfold gibbsCov
  rw [gibbsExpect_blockCond_mul hS_meas hS_bd hF_meas hF_bd hG_meas hG_bd B hG_indep,
    gibbsExpect_blockCond hS_meas hS_bd hF_meas hF_bd B]

/-- Measurable equivalence identifying `({e} → SU2)` with `SU2`. -/
private def singletonBlockEquiv {E : Type*} [DecidableEq E] (e : E) :
    (({ x : E // x ∈ ({e} : Finset E) }) → SU2) ≃ᵐ SU2 where
  toFun u := u ⟨e, Finset.mem_singleton_self e⟩
  invFun w _ := w
  left_inv u := by
    funext ⟨x, hx⟩
    have hxe : x = e := Finset.mem_singleton.mp hx
    subst hxe
    rfl
  right_inv _ := rfl
  measurable_toFun :=
    measurable_pi_apply (⟨e, Finset.mem_singleton_self e⟩ : { x : E // x ∈ ({e} : Finset E) })
  measurable_invFun := measurable_pi_iff.mpr fun _ => measurable_id

private lemma measurePreserving_singletonBlockEquiv {E : Type*} [DecidableEq E] (e : E) :
    MeasurePreserving (singletonBlockEquiv e)
      (piHaar ({e} : Finset E)) su2Haar := by
  have hsymm : MeasurePreserving (singletonBlockEquiv e).symm su2Haar
      (piHaar ({e} : Finset E)) := by
    refine ⟨(singletonBlockEquiv e).symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (singletonBlockEquiv e).symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (singletonBlockEquiv e).symm ⁻¹' (Set.univ.pi s) =
        s ⟨e, Finset.mem_singleton_self e⟩ := by
      ext w
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        singletonBlockEquiv, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk]
      constructor
      · intro h; exact h ⟨e, Finset.mem_singleton_self e⟩
      · intro h ⟨x, hx⟩
        have hxe : x = e := Finset.mem_singleton.mp hx
        subst hxe
        exact h
    rw [hpre]
    have huniv : (Finset.univ : Finset { x : E // x ∈ ({e} : Finset E) }) =
        {⟨e, Finset.mem_singleton_self e⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact Finset.mem_singleton.mp hx
    rw [huniv, Finset.prod_singleton]
  exact hsymm.symm

private lemma blockUpdate_singleton_eq_update {E : Type*} [DecidableEq E]
    (U : E → SU2) (e : E) (w : SU2) :
    blockUpdate U {e} ((singletonBlockEquiv e).symm w) = Function.update U e w := by
  funext x
  by_cases h : x = e
  · subst h; simp [blockUpdate, singletonBlockEquiv]
  · simp [blockUpdate, h, Function.update]

lemma blockZ_singleton_eq_singleLinkZ {E : Type*} [DecidableEq E]
    (S : (E → SU2) → ℝ) (e : E) (U : E → SU2) :
    blockZ S {e} U = singleLinkZ S e U := by
  unfold blockZ singleLinkZ
  rw [← (measurePreserving_singletonBlockEquiv e).symm.integral_comp'
    (g := fun u => Real.exp (S (blockUpdate U {e} u)))]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [blockUpdate_singleton_eq_update]

lemma blockCond_singleton_eq_singleLinkCond {E : Type*} [DecidableEq E]
    (S : (E → SU2) → ℝ) (e : E) (F : (E → SU2) → ℝ) :
    blockCond S {e} F = singleLinkCond S e F := by
  funext U
  unfold blockCond singleLinkCond
  rw [blockZ_singleton_eq_singleLinkZ, div_eq_inv_mul]
  congr 1
  rw [← (measurePreserving_singletonBlockEquiv e).symm.integral_comp'
    (g := fun u => F (blockUpdate U {e} u) * Real.exp (S (blockUpdate U {e} u)))]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [blockUpdate_singleton_eq_update]

end BlockConditional

/-! ### 4. General Finite-Graph Chordal-Lipschitz Block & Single-Link Dobrushin Engine -/

section BlockDobrushin

/-- Chordal-Lipschitz vector update under applying block conditional expectation on `B = supp i`. -/
def blockDobrushinUpdate {E ι : Type*} [DecidableEq E]
    (CB : ι → E → E → ℝ) (i : ι) (B : Finset E) (v : E → ℝ) : E → ℝ :=
  fun e' => if e' ∈ B then 0 else v e' + ∑ e ∈ B, CB i e e' * v e

/-- Aggregated block Dobrushin matrix over an interior family `ιInt` covering each exterior link
with multiplicity `m > 0`:
`aggC e e' = (1 / m) * ∑_{i ∈ ιInt, e ∈ supp i, e' ∉ supp i} CB i e e'`. -/
def blockAggMatrix {E ι : Type*} [DecidableEq E]
    (supp : ι → Finset E) (ιInt : Finset ι) (m : ℕ) (CB : ι → E → E → ℝ)
    (e e' : E) : ℝ :=
  (1 / (m : ℝ)) * ∑ i ∈ ιInt, if e ∈ supp i ∧ e' ∉ supp i then CB i e e' else 0

lemma blockAggMatrix_nonneg {E ι : Type*} [DecidableEq E]
    {supp : ι → Finset E} {ιInt : Finset ι} {m : ℕ} {CB : ι → E → E → ℝ}
    (hCB_nn : ∀ i ∈ ιInt, ∀ e e', 0 ≤ CB i e e') (e e' : E) :
    0 ≤ blockAggMatrix supp ιInt m CB e e' := by
  unfold blockAggMatrix
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i hi => ?_)
  split_ifs
  · exact hCB_nn i hi e e'
  · exact le_rfl

lemma blockAggMatrix_diag {E ι : Type*} [DecidableEq E]
    (supp : ι → Finset E) (ιInt : Finset ι) (m : ℕ) (CB : ι → E → E → ℝ) (e : E) :
    blockAggMatrix supp ιInt m CB e e = 0 := by
  unfold blockAggMatrix
  simp

lemma blockAggMatrix_eq_zero_of_mem_Bset {E ι : Type*} [DecidableEq E]
    {supp : ι → Finset E} {Bset : Finset E} {ιInt : Finset ι} {m : ℕ} {CB : ι → E → E → ℝ}
    (hdisj : ∀ i ∈ ιInt, Disjoint (supp i) Bset) {e : E} (he : e ∈ Bset) (e' : E) :
    blockAggMatrix supp ιInt m CB e e' = 0 := by
  unfold blockAggMatrix
  have hzero : ∀ i ∈ ιInt, (if e ∈ supp i ∧ e' ∉ supp i then CB i e e' else 0) = 0 := fun i hi => by
    have hnot : e ∉ supp i := Finset.disjoint_right.mp (hdisj i hi) he
    simp [hnot]
  rw [Finset.sum_eq_zero hzero, mul_zero]

/-- Averaged single-sweep block conditional operator `(Q F)(U) = |ιInt|⁻¹ ∑_{i ∈ ιInt} Γ_{B_i} F(U)`. -/
private def blockAvgOp {E ι : Type*} [DecidableEq E]
    (S : (E → SU2) → ℝ) (supp : ι → Finset E) (ιInt : Finset ι)
    (F : (E → SU2) → ℝ) (U : E → SU2) : ℝ :=
  (1 / (ιInt.card : ℝ)) * ∑ i ∈ ιInt, blockCond S (supp i) F U

/-- Averaged chordal-Lipschitz vector update corresponding to `blockAvgOp`. -/
private def blockAvgVec {E ι : Type*} [DecidableEq E]
    (supp : ι → Finset E) (ιInt : Finset ι) (CB : ι → E → E → ℝ)
    (v : E → ℝ) (e' : E) : ℝ :=
  (1 / (ιInt.card : ℝ)) * ∑ i ∈ ιInt, blockDobrushinUpdate CB i (supp i) v e'

private lemma blockAvgVec_sub_eq {E ι : Type*} [Fintype E] [DecidableEq E]
    {supp : ι → Finset E} {Bset : Finset E} {ιInt : Finset ι}
    {m : ℕ} (hm : 0 < m) (hcard : 0 < ιInt.card)
    {CB : ι → E → E → ℝ}
    (hdisj : ∀ i ∈ ιInt, Disjoint (supp i) Bset)
    (hcov : ∀ e : E, e ∉ Bset → (ιInt.filter (fun i => e ∈ supp i)).card = m)
    (v : E → ℝ) (e' : E) :
    blockAvgVec supp ιInt CB v e' - v e' =
      ((m : ℝ) / (ιInt.card : ℝ)) *
        ((∑ e ∈ Finset.univ \ Bset, blockAggMatrix supp ιInt m CB e e' * v e) -
          if e' ∈ Finset.univ \ Bset then v e' else 0) := by
  let N : ℝ := (ιInt.card : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr hcard
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  -- Split `blockDobrushinUpdate` into self-retention and neighbor-inflow terms.
  have hsplit : ∑ i ∈ ιInt, blockDobrushinUpdate CB i (supp i) v e' =
      (∑ i ∈ ιInt, if e' ∉ supp i then v e' else 0) +
        ∑ i ∈ ιInt, if e' ∉ supp i then ∑ e ∈ supp i, CB i e e' * v e else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold blockDobrushinUpdate
    by_cases h : e' ∈ supp i <;> simp [h]
  -- Evaluate self-retention term using `hdisj` and `hcov`.
  have hterm1 : (1 / N) * (∑ i ∈ ιInt, if e' ∉ supp i then v e' else 0) - v e' =
      -((m : ℝ) / N) * (if e' ∈ Finset.univ \ Bset then v e' else 0) := by
    by_cases he' : e' ∈ Bset
    · have hall : ∀ i ∈ ιInt, (if e' ∉ supp i then v e' else 0) = v e' := fun i hi => by
        have hnot : e' ∉ supp i := Finset.disjoint_right.mp (hdisj i hi) he'
        simp [hnot]
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul]
      have hnot_rest : e' ∉ Finset.univ \ Bset := by simp [he']
      simp only [hnot_rest, ↓reduceIte, mul_zero]
      change (1 / N) * (N * v e') - v e' = 0
      field_simp [hN_ne]
      ring
    · have hmem_rest : e' ∈ Finset.univ \ Bset := by simp [he']
      simp only [hmem_rest, ↓reduceIte]
      have hsum_part : (∑ i ∈ ιInt, if e' ∈ supp i then v e' else 0) +
          (∑ i ∈ ιInt, if e' ∉ supp i then v e' else 0) = N * v e' := by
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ i ∈ ιInt,
            (if e' ∈ supp i then v e' else 0) + (if e' ∉ supp i then v e' else 0) = v e' :=
          fun i _ => by by_cases h : e' ∈ supp i <;> simp [h]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
      have hsum_in : (∑ i ∈ ιInt, if e' ∈ supp i then v e' else 0) = (m : ℝ) * v e' := by
        rw [← Finset.sum_filter, Finset.sum_const, hcov e' he', nsmul_eq_mul]
      have hsum_out : (∑ i ∈ ιInt, if e' ∉ supp i then v e' else 0) = (N - (m : ℝ)) * v e' := by
        linarith
      rw [hsum_out]
      field_simp [hN_ne]
      ring
  -- Evaluate neighbor-inflow term via `blockAggMatrix`.
  have hterm2 : (1 / N) * (∑ i ∈ ιInt, if e' ∉ supp i then ∑ e ∈ supp i, CB i e e' * v e else 0) =
      ((m : ℝ) / N) * ∑ e ∈ Finset.univ \ Bset, blockAggMatrix supp ιInt m CB e e' * v e := by
    have hrew1 : ∀ i ∈ ιInt,
        (if e' ∉ supp i then ∑ e ∈ supp i, CB i e e' * v e else 0) =
        ∑ e : E, if e ∈ supp i ∧ e' ∉ supp i then CB i e e' * v e else 0 := fun i _ => by
      by_cases h : e' ∈ supp i
      · simp [h]
      · simp only [h, not_false_eq_true, and_true, ↓reduceIte, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_congr rfl hrew1, Finset.sum_comm]
    have hrew2 : ∀ e : E,
        (∑ i ∈ ιInt, if e ∈ supp i ∧ e' ∉ supp i then CB i e e' * v e else 0) =
        (m : ℝ) * (blockAggMatrix supp ιInt m CB e e' * v e) := fun e => by
      unfold blockAggMatrix
      have hmul : (∑ i ∈ ιInt, if e ∈ supp i ∧ e' ∉ supp i then CB i e e' * v e else 0) =
          (∑ i ∈ ιInt, if e ∈ supp i ∧ e' ∉ supp i then CB i e e' else 0) * v e := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      rw [hmul]
      field_simp [hm_ne]
    simp_rw [hrew2, ← Finset.mul_sum]
    have hsum_rest : (∑ e : E, blockAggMatrix supp ιInt m CB e e' * v e) =
        ∑ e ∈ Finset.univ \ Bset, blockAggMatrix supp ιInt m CB e e' * v e := by
      have hunion : (Finset.univ : Finset E) = Bset ∪ (Finset.univ \ Bset) :=
        (Finset.union_sdiff_of_subset (Finset.subset_univ Bset)).symm
      conv_lhs => rw [hunion]
      rw [Finset.sum_union Finset.disjoint_sdiff]
      have hBzero : ∑ e ∈ Bset, blockAggMatrix supp ιInt m CB e e' * v e = 0 :=
        Finset.sum_eq_zero fun e he => by
          rw [blockAggMatrix_eq_zero_of_mem_Bset hdisj he e', zero_mul]
      rw [hBzero, zero_add]
    rw [hsum_rest]
    ring
  unfold blockAvgVec
  change (1 / N) * (∑ i ∈ ιInt, blockDobrushinUpdate CB i (supp i) v e') - v e' = _
  rw [hsplit, mul_add]
  linarith

private lemma blockAvgVec_lyapunov_le {E ι : Type*} [Fintype E] [DecidableEq E]
    {supp : ι → Finset E} {Bset : Finset E} {ιInt : Finset ι}
    {m : ℕ} (hm : 0 < m) (hcard : 0 < ιInt.card)
    {CB : ι → E → E → ℝ} {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (hdisj : ∀ i ∈ ιInt, Disjoint (supp i) Bset)
    (hcov : ∀ e : E, e ∉ Bset → (ιInt.filter (fun i => e ∈ supp i)).card = m)
    (hCB_nn : ∀ i ∈ ιInt, ∀ e e', 0 ≤ CB i e e')
    (hagg_sum : ∀ e : E, e ∉ Bset → ∑ e' : E, blockAggMatrix supp ιInt m CB e e' ≤ α)
    {d : E → ℝ}
    (hd_lip : ∀ e : E, e ∉ Bset → ∀ e' : E,
      blockAggMatrix supp ιInt m CB e e' ≠ 0 → d e' ≤ d e + 1)
    {v : E → ℝ} (hv_nn : ∀ e, 0 ≤ v e) :
    ∑ e' : E, Real.exp ((-Real.log α) * d e') * blockAvgVec supp ιInt CB v e' ≤
      ∑ e' : E, Real.exp ((-Real.log α) * d e') * v e' := by
  let lam : ℝ := -Real.log α
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  have hexp_lam : Real.exp lam = α⁻¹ := by
    dsimp only [lam]
    rw [Real.exp_neg, Real.exp_log hα_pos]
  let rest : Finset E := Finset.univ \ Bset
  have hdiff :
      ∑ e' : E, Real.exp (lam * d e') * blockAvgVec supp ιInt CB v e' -
        ∑ e' : E, Real.exp (lam * d e') * v e' =
      ((m : ℝ) / (ιInt.card : ℝ)) *
        ∑ e ∈ rest, v e *
          ((∑ e' : E, Real.exp (lam * d e') * blockAggMatrix supp ιInt m CB e e') -
            Real.exp (lam * d e)) := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ e' : E,
        Real.exp (lam * d e') * blockAvgVec supp ιInt CB v e' -
          Real.exp (lam * d e') * v e' =
        ((m : ℝ) / (ιInt.card : ℝ)) *
          ((∑ e ∈ rest, Real.exp (lam * d e') * (blockAggMatrix supp ιInt m CB e e' * v e)) -
            if e' ∈ rest then Real.exp (lam * d e') * v e' else 0) := fun e' => by
      rw [← mul_sub, blockAvgVec_sub_eq hm hcard hdisj hcov v e']
      change Real.exp (lam * d e') *
          (((m : ℝ) / (ιInt.card : ℝ)) *
            ((∑ e ∈ rest, blockAggMatrix supp ιInt m CB e e' * v e) -
              if e' ∈ rest then v e' else 0)) = _
      have h1 : Real.exp (lam * d e') *
          (∑ e ∈ rest, blockAggMatrix supp ιInt m CB e e' * v e) =
          ∑ e ∈ rest, Real.exp (lam * d e') * (blockAggMatrix supp ιInt m CB e e' * v e) :=
        Finset.mul_sum _ _ _
      by_cases he' : e' ∈ rest
      · simp only [he', ↓reduceIte]
        rw [mul_sub, mul_sub]
        have : Real.exp (lam * d e') * (((m : ℝ) / (ιInt.card : ℝ)) *
            ∑ e ∈ rest, blockAggMatrix supp ιInt m CB e e' * v e) =
            ((m : ℝ) / (ιInt.card : ℝ)) * (Real.exp (lam * d e') *
              ∑ e ∈ rest, blockAggMatrix supp ιInt m CB e e' * v e) := by ring
        rw [this, h1]
        ring
      · simp only [he', ↓reduceIte, sub_zero]
        have : Real.exp (lam * d e') * (((m : ℝ) / (ιInt.card : ℝ)) *
            ∑ e ∈ rest, blockAggMatrix supp ιInt m CB e e' * v e) =
            ((m : ℝ) / (ιInt.card : ℝ)) * (Real.exp (lam * d e') *
              ∑ e ∈ rest, blockAggMatrix supp ιInt m CB e e' * v e) := by ring
        rw [this, h1]
    rw [Finset.sum_congr rfl (fun e' _ => hpt e'), ← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    have hsub_ite : (∑ e' : E, if e' ∈ rest then Real.exp (lam * d e') * v e' else 0) =
        ∑ e ∈ rest, v e * Real.exp (lam * d e) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun e _ => mul_comm _ _
    rw [hsub_ite, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e' _ => by ring
  have hnonpos : ∑ e ∈ rest, v e *
      ((∑ e' : E, Real.exp (lam * d e') * blockAggMatrix supp ιInt m CB e e') -
        Real.exp (lam * d e)) ≤ 0 := by
    refine Finset.sum_nonpos fun e he => ?_
    have he_notB : e ∉ Bset := (Finset.mem_sdiff.mp he).2
    refine mul_nonpos_of_nonneg_of_nonpos (hv_nn e) (sub_nonpos.mpr ?_)
    calc
      ∑ e' : E, Real.exp (lam * d e') * blockAggMatrix supp ιInt m CB e e'
          ≤ ∑ e' : E, (Real.exp lam * Real.exp (lam * d e)) *
              blockAggMatrix supp ιInt m CB e e' := by
            refine Finset.sum_le_sum fun e' _ => ?_
            by_cases h0 : blockAggMatrix supp ιInt m CB e e' = 0
            · simp [h0]
            · refine mul_le_mul_of_nonneg_right ?_ (blockAggMatrix_nonneg hCB_nn e e')
              rw [← Real.exp_add]
              refine Real.exp_le_exp.mpr ?_
              have h := hd_lip e he_notB e' h0
              nlinarith
      _ = Real.exp lam * Real.exp (lam * d e) *
            ∑ e' : E, blockAggMatrix supp ιInt m CB e e' := by
            rw [← Finset.mul_sum]
      _ ≤ Real.exp lam * Real.exp (lam * d e) * α :=
            mul_le_mul_of_nonneg_left (hagg_sum e he_notB)
              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = Real.exp (lam * d e) := by
            rw [hexp_lam]
            field_simp [ne_of_gt hα_pos]
  have hle : ((m : ℝ) / (ιInt.card : ℝ)) *
      ∑ e ∈ rest, v e *
        ((∑ e' : E, Real.exp (lam * d e') * blockAggMatrix supp ιInt m CB e e') -
          Real.exp (lam * d e)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonpos
  dsimp only [lam] at hdiff hle
  linarith

private lemma blockAvgVec_rest_contraction {E ι : Type*} [Fintype E] [DecidableEq E]
    {supp : ι → Finset E} {Bset : Finset E} {ιInt : Finset ι}
    {m : ℕ} (hm : 0 < m) (hcard : 0 < ιInt.card)
    {CB : ι → E → E → ℝ} {α : ℝ}
    (hdisj : ∀ i ∈ ιInt, Disjoint (supp i) Bset)
    (hcov : ∀ e : E, e ∉ Bset → (ιInt.filter (fun i => e ∈ supp i)).card = m)
    (hCB_nn : ∀ i ∈ ιInt, ∀ e e', 0 ≤ CB i e e')
    (hagg_sum : ∀ e : E, e ∉ Bset → ∑ e' : E, blockAggMatrix supp ιInt m CB e e' ≤ α)
    {v : E → ℝ} (hv_nn : ∀ e, 0 ≤ v e) :
    ∑ e' ∈ Finset.univ \ Bset, blockAvgVec supp ιInt CB v e' ≤
      (1 - (m : ℝ) * (1 - α) / (ιInt.card : ℝ)) * ∑ e' ∈ Finset.univ \ Bset, v e' := by
  let rest : Finset E := Finset.univ \ Bset
  have hdiff :
      ∑ e' ∈ rest, blockAvgVec supp ιInt CB v e' - ∑ e' ∈ rest, v e' =
      ((m : ℝ) / (ιInt.card : ℝ)) *
        ∑ e ∈ rest, v e * ((∑ e' ∈ rest, blockAggMatrix supp ιInt m CB e e') - 1) := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ e' ∈ rest, blockAvgVec supp ιInt CB v e' - v e' =
        ((m : ℝ) / (ιInt.card : ℝ)) *
          ((∑ e ∈ rest, blockAggMatrix supp ιInt m CB e e' * v e) - v e') := fun e' he' => by
      rw [blockAvgVec_sub_eq hm hcard hdisj hcov v e']
      simp [rest, he']
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_sub, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e' _ => mul_comm _ _
  have hle_sum : ∑ e ∈ rest, v e * ((∑ e' ∈ rest, blockAggMatrix supp ιInt m CB e e') - 1) ≤
      (α - 1) * ∑ e ∈ rest, v e := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have he_notB : e ∉ Bset := (Finset.mem_sdiff.mp he).2
    have hrest_le : ∑ e' ∈ rest, blockAggMatrix supp ιInt m CB e e' ≤ α :=
      (Finset.sum_le_univ_sum_of_nonneg (blockAggMatrix_nonneg hCB_nn e)).trans
        (hagg_sum e he_notB)
    nlinarith [hv_nn e]
  have hmul : ((m : ℝ) / (ιInt.card : ℝ)) *
      ∑ e ∈ rest, v e * ((∑ e' ∈ rest, blockAggMatrix supp ιInt m CB e e') - 1) ≤
      ((m : ℝ) / (ιInt.card : ℝ)) * ((α - 1) * ∑ e ∈ rest, v e) :=
    mul_le_mul_of_nonneg_left hle_sum (by positivity)
  have hfinal : (∑ e' ∈ rest, v e') +
      ((m : ℝ) / (ιInt.card : ℝ)) * ((α - 1) * ∑ e ∈ rest, v e) =
      (1 - (m : ℝ) * (1 - α) / (ιInt.card : ℝ)) * ∑ e ∈ rest, v e := by ring
  linarith

/-- Iterated averaged block-Dobrushin sweep preserving expectations and covariances, preserving
the weighted chordal-Lipschitz Lyapunov functional, and geometrically contracting the interior
chordal-Lipschitz mass `∑_{e ∉ Bset} v_n e` to `0`. -/
private lemma block_dobrushin_chordal_sweep_exists {E ι : Type*} [Fintype E] [DecidableEq E]
    {S₁ : (E → SU2) → ℝ} (hS₁_meas : Measurable S₁) (hS₁_bd : ∃ Bbd : ℝ, ∀ U, |S₁ U| ≤ Bbd)
    (supp : ι → Finset E) (Bset : Finset E) (ιInt : Finset ι)
    {m : ℕ} (hm : 0 < m) (hrest_ne : (Finset.univ \ Bset).Nonempty)
    (hdisj : ∀ i ∈ ιInt, Disjoint (supp i) Bset)
    (hcov : ∀ e : E, e ∉ Bset → (ιInt.filter (fun i => e ∈ supp i)).card = m)
    {CB : ι → E → E → ℝ} {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (hCB_nn : ∀ i ∈ ιInt, ∀ e e', 0 ≤ CB i e e')
    (hblock_lip : ∀ i ∈ ιInt, ∀ (F : (E → SU2) → ℝ) (v : E → ℝ),
      Measurable F → (∃ MF : ℝ, ∀ U, |F U| ≤ MF) → IsChordalLip F v →
      IsChordalLip (blockCond S₁ (supp i) F) (blockDobrushinUpdate CB i (supp i) v))
    (hagg_sum : ∀ e : E, e ∉ Bset → ∑ e' : E, blockAggMatrix supp ιInt m CB e e' ≤ α)
    {d : E → ℝ}
    (hd_lip : ∀ e : E, e ∉ Bset → ∀ e' : E,
      blockAggMatrix supp ιInt m CB e e' ≠ 0 → d e' ≤ d e + 1)
    {F₀ : (E → SU2) → ℝ} (hF₀_meas : Measurable F₀)
    {MF : ℝ} (hF₀_bd : ∀ U, |F₀ U| ≤ MF)
    {v₀ : E → ℝ} (hF₀_lip : IsChordalLip F₀ v₀) :
    let q : ℝ := 1 - (m : ℝ) * (1 - α) / (ιInt.card : ℝ)
    0 ≤ q ∧ q < 1 ∧
    ∀ n : ℕ, ∃ (Fn : (E → SU2) → ℝ) (vn : E → ℝ),
      Measurable Fn ∧
      (∀ U, |Fn U| ≤ MF) ∧
      IsChordalLip Fn vn ∧
      (∑ e : E, Real.exp ((-Real.log α) * d e) * vn e ≤
        ∑ e : E, Real.exp ((-Real.log α) * d e) * v₀ e) ∧
      (∑ e ∈ Finset.univ \ Bset, vn e ≤ q ^ n * ∑ e ∈ Finset.univ \ Bset, v₀ e) ∧
      (∀ (G : (E → SU2) → ℝ), Measurable G → (∃ MG : ℝ, ∀ U, |G U| ≤ MG) →
        (∀ U V, (∀ e ∈ Bset, U e = V e) → G U = G V) →
        gibbsExpect S₁ (fun U => Fn U * G U) = gibbsExpect S₁ (fun U => F₀ U * G U)) ∧
      (∀ (S₂ : (E → SU2) → ℝ), Measurable S₂ → (∃ B₂ : ℝ, ∀ U, |S₂ U| ≤ B₂) →
        (∀ i ∈ ιInt, ∀ (U : E → SU2) (u v : supp i → SU2),
          S₁ (blockUpdate U (supp i) u) - S₁ (blockUpdate U (supp i) v) =
            S₂ (blockUpdate U (supp i) u) - S₂ (blockUpdate U (supp i) v)) →
        gibbsExpect S₂ Fn = gibbsExpect S₂ F₀) := by
  rcases hrest_ne with ⟨e0, he0⟩
  have he0_notB : e0 ∉ Bset := (Finset.mem_sdiff.mp he0).2
  have hm_le_card : m ≤ ιInt.card := by
    rw [← hcov e0 he0_notB]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hcard : 0 < ιInt.card := lt_of_lt_of_le hm hm_le_card
  have hcard_pos : (0 : ℝ) < (ιInt.card : ℝ) := Nat.cast_pos.mpr hcard
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_le_real : (m : ℝ) ≤ (ιInt.card : ℝ) := by exact_mod_cast hm_le_card
  intro q
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have h1 : (m : ℝ) / (ιInt.card : ℝ) ≤ 1 := (div_le_one hcard_pos).mpr hm_le_real
    have h2 : (m : ℝ) * (1 - α) / (ιInt.card : ℝ) = ((m : ℝ) / (ιInt.card : ℝ)) * (1 - α) := by ring
    rw [h2]
    nlinarith
  have hq_lt : q < 1 := by
    dsimp only [q]
    have hpos : 0 < (m : ℝ) * (1 - α) / (ιInt.card : ℝ) :=
      div_pos (mul_pos hm_pos (by linarith)) hcard_pos
    linarith
  refine ⟨hq_nn, hq_lt, fun n => ?_⟩
  induction n with
  | zero =>
    exact ⟨F₀, v₀, hF₀_meas, hF₀_bd, hF₀_lip, le_rfl, by simp, fun _ _ _ _ => rfl,
      fun _ _ _ _ => rfl⟩
  | succ n ih =>
    rcases ih with ⟨Fn, vn, hFn_meas, hFn_bd, hFn_lip, hlyap, hrem, hGinv, hS2inv⟩
    let Fn1 := blockAvgOp S₁ supp ιInt Fn
    let vn1 := blockAvgVec supp ιInt CB vn
    have hMF_nn : 0 ≤ MF := (abs_nonneg _).trans (hFn_bd (fun _ => 1))
    refine ⟨Fn1, vn1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact measurable_const.mul
        (Finset.measurable_sum ιInt fun i _ => measurable_blockCond hS₁_meas hFn_meas (supp i))
    · intro U
      dsimp only [Fn1, blockAvgOp]
      rw [abs_mul, abs_of_pos (div_pos one_pos hcard_pos)]
      calc
        (1 / (ιInt.card : ℝ)) * |∑ i ∈ ιInt, blockCond S₁ (supp i) Fn U|
            ≤ (1 / (ιInt.card : ℝ)) * ∑ i ∈ ιInt, |blockCond S₁ (supp i) Fn U| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (ιInt.card : ℝ)) * ∑ _i ∈ ιInt, MF :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun i _ =>
                  abs_blockCond_le hS₁_meas hS₁_bd hFn_meas hFn_bd (supp i) U)
                (by positivity)
        _ = (1 / (ιInt.card : ℝ)) * ((ιInt.card : ℝ) * MF) := by simp
        _ = MF := by field_simp [ne_of_gt hcard_pos]
    · have hsum_lip : IsChordalLip (fun U => ∑ i ∈ ιInt, blockCond S₁ (supp i) Fn U)
          (fun e' => ∑ i ∈ ιInt, blockDobrushinUpdate CB i (supp i) vn e') :=
        IsChordalLip.finset_sum ιInt fun i hi =>
          hblock_lip i hi Fn vn hFn_meas ⟨MF, hFn_bd⟩ hFn_lip
      exact hsum_lip.const_mul (by positivity : (0 : ℝ) ≤ 1 / (ιInt.card : ℝ))
    · exact (blockAvgVec_lyapunov_le hm hcard hα_pos hα_lt hdisj hcov hCB_nn hagg_sum hd_lip
        hFn_lip.1).trans hlyap
    · calc
        ∑ e ∈ Finset.univ \ Bset, vn1 e
            ≤ q * ∑ e ∈ Finset.univ \ Bset, vn e :=
              blockAvgVec_rest_contraction hm hcard hdisj hcov hCB_nn hagg_sum hFn_lip.1
        _ ≤ q * (q ^ n * ∑ e ∈ Finset.univ \ Bset, v₀ e) :=
              mul_le_mul_of_nonneg_left hrem hq_nn
        _ = q ^ (n + 1) * ∑ e ∈ Finset.univ \ Bset, v₀ e := by rw [pow_succ']; ring
    · intro G hG_meas hG_bd hG_dep
      rcases hG_bd with ⟨MG, hMG⟩
      have hMG_nn : 0 ≤ MG := (abs_nonneg _).trans (hMG (fun _ => 1))
      have hrew : (fun U => Fn1 U * G U) =
          fun U => (1 / (ιInt.card : ℝ)) * ∑ i ∈ ιInt, blockCond S₁ (supp i) Fn U * G U := by
        funext U; dsimp only [Fn1, blockAvgOp]; rw [mul_assoc, Finset.sum_mul]
      rw [hrew, gibbsExpect_const_mul,
        gibbsExpect_finset_sum hS₁_meas hS₁_bd ιInt
          (F := fun i U => blockCond S₁ (supp i) Fn U * G U)
          (fun i _ => (measurable_blockCond hS₁_meas hFn_meas (supp i)).mul hG_meas)
          (fun i _ => ⟨MF * MG, fun U => by
            rw [abs_mul]
            exact mul_le_mul (abs_blockCond_le hS₁_meas hS₁_bd hFn_meas hFn_bd (supp i) U)
              (hMG U) (abs_nonneg _) hMF_nn⟩)]
      have hterm : ∀ i ∈ ιInt,
          gibbsExpect S₁ (fun U => blockCond S₁ (supp i) Fn U * G U) =
            gibbsExpect S₁ (fun U => Fn U * G U) := fun i hi => by
        refine gibbsExpect_blockCond_mul hS₁_meas hS₁_bd hFn_meas ⟨MF, hFn_bd⟩
          hG_meas ⟨MG, hMG⟩ (supp i) fun U u => ?_
        refine hG_dep _ _ fun e he => ?_
        have hnot : e ∉ supp i := Finset.disjoint_right.mp (hdisj i hi) he
        simp [blockUpdate, hnot]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        hGinv G hG_meas ⟨MG, hMG⟩ hG_dep]
      field_simp [ne_of_gt hcard_pos]
    · intro S₂ hS₂_meas hS₂_bd hdiff
      change gibbsExpect S₂
          (fun U => (1 / (ιInt.card : ℝ)) * ∑ i ∈ ιInt, blockCond S₁ (supp i) Fn U) =
        gibbsExpect S₂ F₀
      rw [gibbsExpect_const_mul,
        gibbsExpect_finset_sum hS₂_meas hS₂_bd ιInt
          (F := fun i => blockCond S₁ (supp i) Fn)
          (fun i _ => measurable_blockCond hS₁_meas hFn_meas (supp i))
          (fun i _ => ⟨MF, fun U => abs_blockCond_le hS₁_meas hS₁_bd hFn_meas hFn_bd (supp i) U⟩)]
      have hterm : ∀ i ∈ ιInt, gibbsExpect S₂ (blockCond S₁ (supp i) Fn) = gibbsExpect S₂ Fn :=
        fun i hi => by
          rw [blockCond_eq_of_diff_eq (supp i) Fn (hdiff i hi),
            gibbsExpect_blockCond hS₂_meas hS₂_bd hFn_meas ⟨MF, hFn_bd⟩ (supp i)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        hS2inv S₂ hS₂_meas hS₂_bd hdiff]
      field_simp [ne_of_gt hcard_pos]

/-- **General Finite-Graph Chordal-Lipschitz Block Dobrushin Boundary Comparison Theorem**:
If two Gibbs actions `S₁, S₂` on `(E → SU2)` agree on every interior block `i ∈ ιInt` (disjoint
from `Bset`, covering `E \ Bset` with multiplicity `m > 0`), and the aggregated chordal-Lipschitz
block contraction matrix satisfies `∑_{e'} aggC e e' ≤ α < 1` with step-1 distance `d` bounded
below by `D` on `Bset`, then for every bounded measurable chordal-Lipschitz observable `F`:
`|𝔼_{S₁}[F] - 𝔼_{S₂}[F]| ≤ 2 * (∑_e exp((-log α) d(e)) v(e)) * exp(-(-log α) D)`. -/
theorem block_dobrushin_chordal_boundary_comparison {E ι : Type*} [Fintype E] [DecidableEq E]
    {S₁ S₂ : (E → SU2) → ℝ}
    (hS₁_meas : Measurable S₁) (hS₁_bd : ∃ Bbd : ℝ, ∀ U, |S₁ U| ≤ Bbd)
    (hS₂_meas : Measurable S₂) (hS₂_bd : ∃ Bbd : ℝ, ∀ U, |S₂ U| ≤ Bbd)
    (supp : ι → Finset E) (Bset : Finset E) (ιInt : Finset ι)
    {m : ℕ} (hm : 0 < m)
    (hdisj : ∀ i ∈ ιInt, Disjoint (supp i) Bset)
    (hcov : ∀ e : E, e ∉ Bset → (ιInt.filter (fun i => e ∈ supp i)).card = m)
    (hdiff : ∀ i ∈ ιInt, ∀ (U : E → SU2) (u v : supp i → SU2),
      S₁ (blockUpdate U (supp i) u) - S₁ (blockUpdate U (supp i) v) =
        S₂ (blockUpdate U (supp i) u) - S₂ (blockUpdate U (supp i) v))
    {CB : ι → E → E → ℝ} {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (hCB_nn : ∀ i ∈ ιInt, ∀ e e', 0 ≤ CB i e e')
    (hblock_lip : ∀ i ∈ ιInt, ∀ (F : (E → SU2) → ℝ) (v : E → ℝ),
      Measurable F → (∃ MF : ℝ, ∀ U, |F U| ≤ MF) → IsChordalLip F v →
      IsChordalLip (blockCond S₁ (supp i) F) (blockDobrushinUpdate CB i (supp i) v))
    (hagg_sum : ∀ e : E, e ∉ Bset → ∑ e' : E, blockAggMatrix supp ιInt m CB e e' ≤ α)
    {d : E → ℝ}
    (hd_lip : ∀ e : E, e ∉ Bset → ∀ e' : E,
      blockAggMatrix supp ιInt m CB e e' ≠ 0 → d e' ≤ d e + 1)
    {D : ℝ} (hD : ∀ e ∈ Bset, D ≤ d e)
    {F : (E → SU2) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    {v : E → ℝ} (hF_lip : IsChordalLip F v) :
    |gibbsExpect S₁ F - gibbsExpect S₂ F| ≤
      2 * (∑ e : E, Real.exp ((-Real.log α) * d e) * v e) *
        Real.exp (-(-Real.log α) * D) := by
  rcases hF_bd with ⟨MF, hMF⟩
  let lam : ℝ := -Real.log α
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  let rest : Finset E := Finset.univ \ Bset
  by_cases hrest : rest.Nonempty
  · obtain ⟨hq_nn, hq_lt, hsweep⟩ := block_dobrushin_chordal_sweep_exists hS₁_meas hS₁_bd
      supp Bset ιInt hm hrest hdisj hcov hα_pos hα_lt hCB_nn hblock_lip hagg_sum hd_lip
      hF_meas hMF hF_lip
    let q : ℝ := 1 - (m : ℝ) * (1 - α) / (ιInt.card : ℝ)
    have hstep : ∀ n : ℕ, |gibbsExpect S₁ F - gibbsExpect S₂ F| ≤
        2 * ((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
          q ^ n * ∑ e ∈ rest, v e) := by
      intro n
      obtain ⟨Fn, vn, hFn_meas, hFn_bd, hFn_lip, hlyap, hrem, _, hS2inv⟩ := hsweep n
      have h1 : gibbsExpect S₁ Fn = gibbsExpect S₁ F :=
        hS2inv S₁ hS₁_meas hS₁_bd (fun _ _ _ _ _ => rfl)
      have h2 : gibbsExpect S₂ Fn = gibbsExpect S₂ F :=
        hS2inv S₂ hS₂_meas hS₂_bd hdiff
      rw [← h1, ← h2]
      have heq : gibbsExpect S₁ Fn - gibbsExpect S₂ Fn =
          gibbsExpect S₁ (fun U => Fn U - gibbsExpect S₂ Fn) := by
        rw [gibbsExpect_sub hS₁_meas hS₁_bd hFn_meas ⟨MF, hFn_bd⟩
          measurable_const ⟨|gibbsExpect S₂ Fn|, fun _ => le_rfl⟩,
          gibbsExpect_const hS₁_meas hS₁_bd]
      rw [heq]
      have hB_le : ∑ e ∈ Bset, vn e ≤
          (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := by
        have hmul : Real.exp (lam * D) * ∑ e ∈ Bset, vn e ≤
            ∑ e : E, Real.exp (lam * d e) * v e := by
          rw [Finset.mul_sum]
          calc
            ∑ e ∈ Bset, Real.exp (lam * D) * vn e
                ≤ ∑ e ∈ Bset, Real.exp (lam * d e) * vn e :=
                  Finset.sum_le_sum fun e he =>
                    mul_le_mul_of_nonneg_right
                      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hD e he) hlam_pos.le))
                      (hFn_lip.1 e)
            _ ≤ ∑ e : E, Real.exp (lam * d e) * vn e :=
                  Finset.sum_le_univ_sum_of_nonneg fun e =>
                    mul_nonneg (Real.exp_pos _).le (hFn_lip.1 e)
            _ ≤ ∑ e : E, Real.exp (lam * d e) * v e := hlyap
        calc
          ∑ e ∈ Bset, vn e = Real.exp (-lam * D) * (Real.exp (lam * D) * ∑ e ∈ Bset, vn e) := by
            rw [← mul_assoc, ← Real.exp_add]
            have h0 : -lam * D + lam * D = 0 := by ring
            rw [h0, Real.exp_zero, one_mul]
          _ ≤ Real.exp (-lam * D) * ∑ e : E, Real.exp (lam * d e) * v e :=
            mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
          _ = (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := mul_comm _ _
      have hsum_split : ∑ e : E, vn e = (∑ e ∈ Bset, vn e) + ∑ e ∈ rest, vn e := by
        dsimp only [rest]
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ Bset)]
      refine abs_gibbsExpect_le hS₁_meas hS₁_bd (hFn_meas.sub measurable_const) fun U => ?_
      calc
        |Fn U - gibbsExpect S₂ Fn| ≤ 2 * ∑ e : E, vn e :=
          gibbsExpect_sub_le_of_osc hS₂_meas hS₂_bd hFn_meas ⟨MF, hFn_bd⟩
            (fun U' V' => osc_le_two_mul_chordalLip hFn_lip U' V') U
        _ = 2 * ((∑ e ∈ Bset, vn e) + ∑ e ∈ rest, vn e) := by rw [hsum_split]
        _ ≤ 2 * ((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
            q ^ n * ∑ e ∈ rest, v e) := by linarith
    have hlim : Tendsto
        (fun n : ℕ => 2 * ((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
          q ^ n * ∑ e ∈ rest, v e))
        atTop
        (nhds (2 * ((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
          0 * ∑ e ∈ rest, v e))) :=
      (((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const _).const_add _).const_mul 2
    have hle := ge_of_tendsto' hlim hstep
    simp only [zero_mul, add_zero] at hle
    linarith
  · -- `rest = ∅`: every link belongs to `Bset`, so `D ≤ d e` for all `e : E`.
    have hempty : rest = ∅ := Finset.not_nonempty_iff_eq_empty.mp hrest
    have hall : ∀ e : E, e ∈ Bset := fun e => by
      by_contra hnot
      have hmem : e ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, hnot⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty e hmem
    have hsum_le : ∑ e : E, v e ≤
        (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := by
      have hmul : Real.exp (lam * D) * ∑ e : E, v e ≤ ∑ e : E, Real.exp (lam * d e) * v e := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ =>
          mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hD e (hall e)) hlam_pos.le))
            (hF_lip.1 e)
      calc
        ∑ e : E, v e = Real.exp (-lam * D) * (Real.exp (lam * D) * ∑ e : E, v e) := by
          rw [← mul_assoc, ← Real.exp_add]
          have h0 : -lam * D + lam * D = 0 := by ring
          rw [h0, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-lam * D) * ∑ e : E, Real.exp (lam * d e) * v e :=
          mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := mul_comm _ _
    have heq : gibbsExpect S₁ F - gibbsExpect S₂ F =
        gibbsExpect S₁ (fun U => F U - gibbsExpect S₂ F) := by
      rw [gibbsExpect_sub hS₁_meas hS₁_bd hF_meas ⟨MF, hMF⟩
        measurable_const ⟨|gibbsExpect S₂ F|, fun _ => le_rfl⟩,
        gibbsExpect_const hS₁_meas hS₁_bd]
    rw [heq]
    refine abs_gibbsExpect_le hS₁_meas hS₁_bd (hF_meas.sub measurable_const) fun U => ?_
    calc
      |F U - gibbsExpect S₂ F| ≤ 2 * ∑ e : E, v e :=
        gibbsExpect_sub_le_of_osc hS₂_meas hS₂_bd hF_meas ⟨MF, hMF⟩
          (fun U' V' => osc_le_two_mul_chordalLip hF_lip U' V') U
      _ ≤ 2 * (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := by linarith

/-- **General Finite-Graph Chordal-Lipschitz Block Dobrushin Covariance Exponential Decay Theorem**:
Under the block chordal-Lipschitz contraction condition `∑_{e'} aggC e e' ≤ α < 1` on `E \ Bset`,
for every bounded measurable chordal-Lipschitz `F` and every bounded measurable `G` supported on
`Bset` with oscillation `≤ oscG`:
`|Cov_{S₁}(F, G)| ≤ 2 * (∑_e exp((-log α) d(e)) v(e)) * oscG * exp(-(-log α) D)`. -/
theorem block_dobrushin_chordal_cov_exp_decay {E ι : Type*} [Fintype E] [DecidableEq E]
    {S₁ : (E → SU2) → ℝ}
    (hS₁_meas : Measurable S₁) (hS₁_bd : ∃ Bbd : ℝ, ∀ U, |S₁ U| ≤ Bbd)
    (supp : ι → Finset E) (Bset : Finset E) (ιInt : Finset ι)
    {m : ℕ} (hm : 0 < m)
    (hdisj : ∀ i ∈ ιInt, Disjoint (supp i) Bset)
    (hcov : ∀ e : E, e ∉ Bset → (ιInt.filter (fun i => e ∈ supp i)).card = m)
    {CB : ι → E → E → ℝ} {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (hCB_nn : ∀ i ∈ ιInt, ∀ e e', 0 ≤ CB i e e')
    (hblock_lip : ∀ i ∈ ιInt, ∀ (F : (E → SU2) → ℝ) (v : E → ℝ),
      Measurable F → (∃ MF : ℝ, ∀ U, |F U| ≤ MF) → IsChordalLip F v →
      IsChordalLip (blockCond S₁ (supp i) F) (blockDobrushinUpdate CB i (supp i) v))
    (hagg_sum : ∀ e : E, e ∉ Bset → ∑ e' : E, blockAggMatrix supp ιInt m CB e e' ≤ α)
    {d : E → ℝ}
    (hd_lip : ∀ e : E, e ∉ Bset → ∀ e' : E,
      blockAggMatrix supp ιInt m CB e e' ≠ 0 → d e' ≤ d e + 1)
    {D : ℝ} (hD : ∀ e ∈ Bset, D ≤ d e)
    {F G : (E → SU2) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    {v : E → ℝ} (hF_lip : IsChordalLip F v)
    (hG_meas : Measurable G) (hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG)
    (hG_dep : ∀ U V, (∀ e ∈ Bset, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |gibbsCov S₁ F G| ≤
      2 * (∑ e : E, Real.exp ((-Real.log α) * d e) * v e) * oscG *
        Real.exp (-(-Real.log α) * D) := by
  rcases hF_bd with ⟨MF, hMF⟩
  let lam : ℝ := -Real.log α
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  have hoscG_nn : 0 ≤ oscG := (abs_nonneg _).trans (hoscG (fun _ => 1) (fun _ => 1))
  let rest : Finset E := Finset.univ \ Bset
  by_cases hrest : rest.Nonempty
  · obtain ⟨hq_nn, hq_lt, hsweep⟩ := block_dobrushin_chordal_sweep_exists hS₁_meas hS₁_bd
      supp Bset ιInt hm hrest hdisj hcov hα_pos hα_lt hCB_nn hblock_lip hagg_sum hd_lip
      hF_meas hMF hF_lip
    let q : ℝ := 1 - (m : ℝ) * (1 - α) / (ιInt.card : ℝ)
    have hstep : ∀ n : ℕ, |gibbsCov S₁ F G| ≤
        2 * ((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
          q ^ n * ∑ e ∈ rest, v e) * oscG := by
      intro n
      obtain ⟨Fn, vn, hFn_meas, hFn_bd, hFn_lip, hlyap, hrem, hGinv, hS2inv⟩ := hsweep n
      have hFn_exp : gibbsExpect S₁ Fn = gibbsExpect S₁ F :=
        hS2inv S₁ hS₁_meas hS₁_bd (fun _ _ _ _ _ => rfl)
      have hcov_eq : gibbsCov S₁ F G = gibbsCov S₁ Fn G := by
        unfold gibbsCov
        rw [hGinv G hG_meas hG_bd hG_dep, hFn_exp]
      let U0 : E → SU2 := fun _ => 1
      rw [hcov_eq, gibbsCov_eq_expect_centered hS₁_meas hS₁_bd hFn_meas ⟨MF, hFn_bd⟩
        hG_meas hG_bd (Fn U0)]
      have hB_le : ∑ e ∈ Bset, vn e ≤
          (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := by
        have hmul : Real.exp (lam * D) * ∑ e ∈ Bset, vn e ≤
            ∑ e : E, Real.exp (lam * d e) * v e := by
          rw [Finset.mul_sum]
          calc
            ∑ e ∈ Bset, Real.exp (lam * D) * vn e
                ≤ ∑ e ∈ Bset, Real.exp (lam * d e) * vn e :=
                  Finset.sum_le_sum fun e he =>
                    mul_le_mul_of_nonneg_right
                      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hD e he) hlam_pos.le))
                      (hFn_lip.1 e)
            _ ≤ ∑ e : E, Real.exp (lam * d e) * vn e :=
                  Finset.sum_le_univ_sum_of_nonneg fun e =>
                    mul_nonneg (Real.exp_pos _).le (hFn_lip.1 e)
            _ ≤ ∑ e : E, Real.exp (lam * d e) * v e := hlyap
        calc
          ∑ e ∈ Bset, vn e = Real.exp (-lam * D) * (Real.exp (lam * D) * ∑ e ∈ Bset, vn e) := by
            rw [← mul_assoc, ← Real.exp_add]
            have h0 : -lam * D + lam * D = 0 := by ring
            rw [h0, Real.exp_zero, one_mul]
          _ ≤ Real.exp (-lam * D) * ∑ e : E, Real.exp (lam * d e) * v e :=
            mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
          _ = (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := mul_comm _ _
      have hsum_split : ∑ e : E, vn e = (∑ e ∈ Bset, vn e) + ∑ e ∈ rest, vn e := by
        dsimp only [rest]
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ Bset)]
      have hbd_integrand : ∀ U : E → SU2,
          |(Fn U - Fn U0) * (G U - gibbsExpect S₁ G)| ≤
            2 * ((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
              q ^ n * ∑ e ∈ rest, v e) * oscG := fun U => by
        rw [abs_mul]
        refine mul_le_mul ?_ (gibbsExpect_sub_le_of_osc hS₁_meas hS₁_bd hG_meas hG_bd hoscG U)
          (abs_nonneg _) ?_
        · calc
            |Fn U - Fn U0| ≤ 2 * ∑ e : E, vn e := osc_le_two_mul_chordalLip hFn_lip U U0
            _ = 2 * ((∑ e ∈ Bset, vn e) + ∑ e ∈ rest, vn e) := by rw [hsum_split]
            _ ≤ 2 * ((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
                q ^ n * ∑ e ∈ rest, v e) := by linarith
        · refine mul_nonneg (by norm_num) (add_nonneg ?_ (mul_nonneg (pow_nonneg hq_nn n)
            (Finset.sum_nonneg fun e _ => hF_lip.1 e)))
          exact mul_nonneg
            (Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_pos _).le (hF_lip.1 e))
            (Real.exp_pos _).le
      exact abs_gibbsExpect_le hS₁_meas hS₁_bd
        ((hFn_meas.sub measurable_const).mul (hG_meas.sub measurable_const)) hbd_integrand
    have hlim : Tendsto
        (fun n : ℕ => 2 * ((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
          q ^ n * ∑ e ∈ rest, v e) * oscG)
        atTop
        (nhds (2 * ((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
          0 * ∑ e ∈ rest, v e) * oscG)) :=
      ((((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const _).const_add _).const_mul 2).mul_const _
    have hle := ge_of_tendsto' hlim hstep
    simp only [zero_mul, add_zero] at hle
    calc
      |gibbsCov S₁ F G|
          ≤ 2 * ((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D)) * oscG := hle
      _ = 2 * (∑ e : E, Real.exp (lam * d e) * v e) * oscG * Real.exp (-lam * D) := by ring
  · have hempty : rest = ∅ := Finset.not_nonempty_iff_eq_empty.mp hrest
    have hall : ∀ e : E, e ∈ Bset := fun e => by
      by_contra hnot
      have hmem : e ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, hnot⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty e hmem
    have hsum_le : ∑ e : E, v e ≤
        (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := by
      have hmul : Real.exp (lam * D) * ∑ e : E, v e ≤ ∑ e : E, Real.exp (lam * d e) * v e := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ =>
          mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hD e (hall e)) hlam_pos.le))
            (hF_lip.1 e)
      calc
        ∑ e : E, v e = Real.exp (-lam * D) * (Real.exp (lam * D) * ∑ e : E, v e) := by
          rw [← mul_assoc, ← Real.exp_add]
          have h0 : -lam * D + lam * D = 0 := by ring
          rw [h0, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-lam * D) * ∑ e : E, Real.exp (lam * d e) * v e :=
          mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := mul_comm _ _
    let U0 : E → SU2 := fun _ => 1
    rw [gibbsCov_eq_expect_centered hS₁_meas hS₁_bd hF_meas ⟨MF, hMF⟩ hG_meas hG_bd (F U0)]
    refine abs_gibbsExpect_le hS₁_meas hS₁_bd
      ((hF_meas.sub measurable_const).mul (hG_meas.sub measurable_const)) fun U => ?_
    dsimp only [Pi.mul_apply, Pi.sub_apply]
    rw [abs_mul]
    have h1 : |F U - F U0| ≤ 2 * ((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D)) :=
      (osc_le_two_mul_chordalLip hF_lip U U0).trans (by linarith)
    have h2 := gibbsExpect_sub_le_of_osc hS₁_meas hS₁_bd hG_meas hG_bd hoscG U
    have hnn : 0 ≤ 2 * ((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D)) :=
      mul_nonneg (by norm_num)
        (mul_nonneg (Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_pos _).le (hF_lip.1 e))
          (Real.exp_pos _).le)
    calc
      |F U - F U0| * |G U - gibbsExpect S₁ G|
          ≤ 2 * ((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D)) * oscG :=
            mul_le_mul h1 h2 (abs_nonneg _) hnn
      _ = 2 * (∑ e : E, Real.exp (lam * d e) * v e) * oscG * Real.exp (-lam * D) := by ring

private lemma blockAggMatrix_singleton_eq {E : Type*} [Fintype E] [DecidableEq E]
    (Bset : Finset E) (C : E → E → ℝ) (hC_diag : ∀ e, C e e = 0)
    {e : E} (he : e ∉ Bset) (e' : E) :
    blockAggMatrix (fun x : E => ({x} : Finset E)) (Finset.univ \ Bset) 1 (fun _ => C) e e' =
      C e e' := by
  unfold blockAggMatrix
  simp only [Nat.cast_one, div_one, one_mul, Finset.mem_singleton]
  have he_mem : e ∈ Finset.univ \ Bset := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩
  by_cases h : e' = e
  · rw [h, hC_diag]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp
  · have hrew : ∀ i ∈ Finset.univ \ Bset,
        (if e = i ∧ ¬e' = i then C e e' else 0) = if i = e then C e e' else 0 := fun i _ => by
      by_cases hi : i = e
      · subst hi; simp [h]
      · have : e ≠ i := Ne.symm hi
        simp [hi, this]
    rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq' (Finset.univ \ Bset) e]
    simp [he_mem]

/-- **Single-Link Chordal-Lipschitz Dobrushin Boundary Comparison** (immediate singleton-block
corollary of `block_dobrushin_chordal_boundary_comparison`). -/
theorem singleLink_dobrushin_chordal_boundary_comparison {E : Type*} [Fintype E] [DecidableEq E]
    {S₁ S₂ : (E → SU2) → ℝ}
    (hS₁_meas : Measurable S₁) (hS₁_bd : ∃ Bbd : ℝ, ∀ U, |S₁ U| ≤ Bbd)
    (hS₂_meas : Measurable S₂) (hS₂_bd : ∃ Bbd : ℝ, ∀ U, |S₂ U| ≤ Bbd)
    (Bset : Finset E)
    (hdiff : ∀ e, e ∉ Bset → ∀ (U : E → SU2) (u v : SU2),
      S₁ (Function.update U e u) - S₁ (Function.update U e v) =
        S₂ (Function.update U e u) - S₂ (Function.update U e v))
    {C : E → E → ℝ} {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (hC_nn : ∀ e e', 0 ≤ C e e') (hC_diag : ∀ e, C e e = 0)
    (hsingle_lip : ∀ e, e ∉ Bset → ∀ (F : (E → SU2) → ℝ) (v : E → ℝ),
      Measurable F → (∃ MF : ℝ, ∀ U, |F U| ≤ MF) → IsChordalLip F v →
      IsChordalLip (singleLinkCond S₁ e F) (dobrushinUpdate C e v))
    (hC_sum : ∀ e, e ∉ Bset → ∑ e' : E, C e e' ≤ α)
    {d : E → ℝ} (hd_lip : ∀ e, e ∉ Bset → ∀ e', C e e' ≠ 0 → d e' ≤ d e + 1)
    {D : ℝ} (hD : ∀ e ∈ Bset, D ≤ d e)
    {F : (E → SU2) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    {v : E → ℝ} (hF_lip : IsChordalLip F v) :
    |gibbsExpect S₁ F - gibbsExpect S₂ F| ≤
      2 * (∑ e : E, Real.exp ((-Real.log α) * d e) * v e) *
        Real.exp (-(-Real.log α) * D) := by
  refine block_dobrushin_chordal_boundary_comparison hS₁_meas hS₁_bd hS₂_meas hS₂_bd
    (fun e : E => ({e} : Finset E)) Bset (Finset.univ \ Bset) (m := 1) Nat.one_pos
    (fun e he => Finset.disjoint_singleton_left.mpr (Finset.mem_sdiff.mp he).2)
    (fun e he => by
      have hfilt : (Finset.univ \ Bset).filter (fun i : E => e ∈ ({i} : Finset E)) = {e} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨he, rfl⟩
      rw [hfilt, Finset.card_singleton])
    (fun e he => block_diff_eq_of_singleLink_diff_eq {e} fun x hx => by
      rw [Finset.mem_singleton.mp hx]
      exact hdiff e (Finset.mem_sdiff.mp he).2)
    hα_pos hα_lt (fun _ _ e e' => hC_nn e e')
    (fun e he F' v' hFm hFb hFl => by
      rw [blockCond_singleton_eq_singleLinkCond]
      have hupd : blockDobrushinUpdate (fun _ => C) e {e} v' = dobrushinUpdate C e v' := by
        funext e'; simp [blockDobrushinUpdate, dobrushinUpdate]
      rw [hupd]
      exact hsingle_lip e (Finset.mem_sdiff.mp he).2 F' v' hFm hFb hFl)
    (fun e he => by
      simp_rw [blockAggMatrix_singleton_eq Bset C hC_diag he]
      exact hC_sum e he)
    (fun e he e' hne => by
      rw [blockAggMatrix_singleton_eq Bset C hC_diag he] at hne
      exact hd_lip e he e' hne)
    hD hF_meas hF_bd hF_lip

/-- **Single-Link Chordal-Lipschitz Dobrushin Covariance Exponential Decay** (immediate
singleton-block corollary of `block_dobrushin_chordal_cov_exp_decay`). -/
theorem singleLink_dobrushin_chordal_cov_exp_decay {E : Type*} [Fintype E] [DecidableEq E]
    {S₁ : (E → SU2) → ℝ}
    (hS₁_meas : Measurable S₁) (hS₁_bd : ∃ Bbd : ℝ, ∀ U, |S₁ U| ≤ Bbd)
    (Bset : Finset E)
    {C : E → E → ℝ} {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (hC_nn : ∀ e e', 0 ≤ C e e') (hC_diag : ∀ e, C e e = 0)
    (hsingle_lip : ∀ e, e ∉ Bset → ∀ (F : (E → SU2) → ℝ) (v : E → ℝ),
      Measurable F → (∃ MF : ℝ, ∀ U, |F U| ≤ MF) → IsChordalLip F v →
      IsChordalLip (singleLinkCond S₁ e F) (dobrushinUpdate C e v))
    (hC_sum : ∀ e, e ∉ Bset → ∑ e' : E, C e e' ≤ α)
    {d : E → ℝ} (hd_lip : ∀ e, e ∉ Bset → ∀ e', C e e' ≠ 0 → d e' ≤ d e + 1)
    {D : ℝ} (hD : ∀ e ∈ Bset, D ≤ d e)
    {F G : (E → SU2) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    {v : E → ℝ} (hF_lip : IsChordalLip F v)
    (hG_meas : Measurable G) (hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG)
    (hG_dep : ∀ U V, (∀ e ∈ Bset, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |gibbsCov S₁ F G| ≤
      2 * (∑ e : E, Real.exp ((-Real.log α) * d e) * v e) * oscG *
        Real.exp (-(-Real.log α) * D) := by
  refine block_dobrushin_chordal_cov_exp_decay hS₁_meas hS₁_bd
    (fun e : E => ({e} : Finset E)) Bset (Finset.univ \ Bset) (m := 1) Nat.one_pos
    (fun e he => Finset.disjoint_singleton_left.mpr (Finset.mem_sdiff.mp he).2)
    (fun e he => by
      have hfilt : (Finset.univ \ Bset).filter (fun i : E => e ∈ ({i} : Finset E)) = {e} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨he, rfl⟩
      rw [hfilt, Finset.card_singleton])
    hα_pos hα_lt (fun _ _ e e' => hC_nn e e')
    (fun e he F' v' hFm hFb hFl => by
      rw [blockCond_singleton_eq_singleLinkCond]
      have hupd : blockDobrushinUpdate (fun _ => C) e {e} v' = dobrushinUpdate C e v' := by
        funext e'; simp [blockDobrushinUpdate, dobrushinUpdate]
      rw [hupd]
      exact hsingle_lip e (Finset.mem_sdiff.mp he).2 F' v' hFm hFb hFl)
    (fun e he => by
      simp_rw [blockAggMatrix_singleton_eq Bset C hC_diag he]
      exact hC_sum e he)
    (fun e he e' hne => by
      rw [blockAggMatrix_singleton_eq Bset C hC_diag he] at hne
      exact hd_lip e he e' hne)
    hD hF_meas hF_bd hF_lip hG_meas hG_bd hG_dep hoscG

end BlockDobrushin

/-! ### 5. 1-Sweep Measurable-to-Chordal-Lipschitz Regularization -/

section Regularization

/-- Chordal total-variation sensitivity bound for `singleLinkCond S e` on bounded measurable
observables that do not vary across `(U, V)` at coordinate `e' ≠ e`. -/
def HasSingleLinkChordalTVBound {E : Type*} [DecidableEq E]
    (S : (E → SU2) → ℝ) (C_TV : E → E → ℝ) (e : E) : Prop :=
  ∀ e' : E, e' ≠ e → ∀ (F : (E → SU2) → ℝ) (M : ℝ),
    Measurable F → (∀ U, |F U| ≤ M) →
    ∀ U V : E → SU2, (∀ x, x ≠ e' → U x = V x) →
      (∀ u : SU2, F (Function.update U e u) = F (Function.update V e u)) →
      |singleLinkCond S e F U - singleLinkCond S e F V| ≤
        2 * M * C_TV e e' * su2ChordDist (U e') (V e')

/-- Chordal action-variation bound for `S` at link `e` with respect to neighbor link `e' ≠ e`. -/
def HasSingleLinkChordalActionBound {E : Type*} [DecidableEq E]
    (S : (E → SU2) → ℝ) (C_TV : E → E → ℝ) (e : E) : Prop :=
  ∀ e' : E, e' ≠ e → ∀ U V : E → SU2,
    (∀ x, x ≠ e' → U x = V x) →
    ∃ c : ℝ, ∀ u : SU2,
      |(S (Function.update U e u) - S (Function.update V e u)) - c| ≤
        (C_TV e e' / 2) * su2ChordDist (U e') (V e')

/-- Any Gibbs action satisfying `HasSingleLinkChordalActionBound S C_TV e` satisfies the
chordal total-variation bound `HasSingleLinkChordalTVBound S C_TV e`. -/
theorem HasSingleLinkChordalActionBound.to_chordalTVBound {E : Type*} [DecidableEq E]
    {S : (E → SU2) → ℝ} {C_TV : E → E → ℝ} {e : E}
    (hS_meas : Measurable S) (hS_bd : ∃ Bbd : ℝ, ∀ U, |S U| ≤ Bbd)
    (hC_nn : ∀ e', 0 ≤ C_TV e e')
    (hact : HasSingleLinkChordalActionBound S C_TV e) :
    HasSingleLinkChordalTVBound S C_TV e := by
  rcases hS_bd with ⟨Bbd, hB⟩
  intro e' he' F M hF_meas hMF U V hUV hF_eq
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hMF U)
  obtain ⟨c, hc⟩ := hact e' he' U V hUV
  let δ : ℝ := (C_TV e e' / 2) * su2ChordDist (U e') (V e')
  have hδ_nn : 0 ≤ δ := mul_nonneg (div_nonneg (hC_nn e') (by norm_num)) (su2ChordDist_nonneg _ _)
  let w1 : SU2 → ℝ := fun u => Real.exp (S (Function.update U e u) - c)
  let w2 : SU2 → ℝ := fun u => Real.exp (S (Function.update V e u))
  let Z1 : ℝ := ∫ u, w1 u ∂su2Haar
  let Z2 : ℝ := ∫ u, w2 u ∂su2Haar
  have hupdU : Measurable (fun u : SU2 => Function.update U e u) :=
    (measurable_update_prod e).comp (measurable_const.prodMk measurable_id)
  have hupdV : Measurable (fun u : SU2 => Function.update V e u) :=
    (measurable_update_prod e).comp (measurable_const.prodMk measurable_id)
  have hw1_meas : Measurable w1 :=
    Real.continuous_exp.measurable.comp ((hS_meas.comp hupdU).sub measurable_const)
  have hw2_meas : Measurable w2 :=
    Real.continuous_exp.measurable.comp (hS_meas.comp hupdV)
  have hw1_int : Integrable w1 su2Haar :=
    Integrable.of_bound hw1_meas.aestronglyMeasurable (Real.exp (Bbd - c))
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (sub_le_sub_right ((le_abs_self _).trans (hB _)) c))
  have hw2_int : Integrable w2 su2Haar :=
    Integrable.of_bound hw2_meas.aestronglyMeasurable (Real.exp Bbd)
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _)))
  have hZ1_eq : Z1 = Real.exp (-c) * singleLinkZ S e U := by
    dsimp only [Z1, w1, singleLinkZ]
    have h : (fun u => Real.exp (S (Function.update U e u) - c)) =
        fun u => Real.exp (-c) * Real.exp (S (Function.update U e u)) := by
      funext u; rw [← Real.exp_add]; congr 1; ring
    rw [h, integral_const_mul]
  have hZ1_pos : 0 < Z1 := by
    rw [hZ1_eq]
    exact mul_pos (Real.exp_pos _) (singleLinkZ_pos hS_meas ⟨Bbd, hB⟩ e U)
  have hZ2_pos : 0 < Z2 := singleLinkZ_pos hS_meas ⟨Bbd, hB⟩ e V
  let p1 : SU2 → ℝ := fun u => Z1⁻¹ * w1 u
  let p2 : SU2 → ℝ := fun u => Z2⁻¹ * w2 u
  have hp1_int : Integrable p1 su2Haar := hw1_int.const_mul Z1⁻¹
  have hp2_int : Integrable p2 su2Haar := hw2_int.const_mul Z2⁻¹
  have hp1_sum : ∫ u, p1 u ∂su2Haar = 1 := by
    dsimp only [p1]; rw [integral_const_mul, inv_mul_cancel₀ (ne_of_gt hZ1_pos)]
  have hp2_sum : ∫ u, p2 u ∂su2Haar = 1 := by
    dsimp only [p2]; rw [integral_const_mul, inv_mul_cancel₀ (ne_of_gt hZ2_pos)]
  let fV : SU2 → ℝ := fun u => F (Function.update V e u)
  have hfV_meas : Measurable fV := hF_meas.comp hupdV
  have hcondU : singleLinkCond S e F U = ∫ u, fV u * p1 u ∂su2Haar := by
    unfold singleLinkCond
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only [fV, p1, w1]
    rw [hF_eq u, hZ1_eq, mul_inv, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    have hpos : Real.exp (-c) ≠ 0 := ne_of_gt (Real.exp_pos _)
    field_simp [hpos]
  have hcondV : singleLinkCond S e F V = ∫ u, fV u * p2 u ∂su2Haar := by
    unfold singleLinkCond
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only [fV, p2, w2, Z2, singleLinkZ]; ring
  have hw_hi : ∀ u, w1 u ≤ Real.exp δ * w2 u := fun u => by
    dsimp only [w1, w2]; rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by have h := (abs_le.mp (hc u)).2; dsimp only [δ]; linarith)
  have hw_lo : ∀ u, Real.exp (-δ) * w2 u ≤ w1 u := fun u => by
    dsimp only [w1, w2]; rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by have h := (abs_le.mp (hc u)).1; dsimp only [δ]; linarith)
  have hZ_hi : Z1 ≤ Real.exp δ * Z2 := by
    dsimp only [Z1, Z2]; rw [← integral_const_mul]
    exact integral_mono hw1_int (hw2_int.const_mul _) hw_hi
  have hp_ratio : ∀ u, Real.exp (-2 * δ) * p2 u ≤ p1 u := fun u => by
    dsimp only [p1, p2]
    have hinv : (Real.exp δ * Z2)⁻¹ ≤ Z1⁻¹ := inv_anti₀ hZ1_pos hZ_hi
    calc
      Real.exp (-2 * δ) * (Z2⁻¹ * w2 u)
          = (Real.exp (-δ) * Z2⁻¹) * (Real.exp (-δ) * w2 u) := by
            have h2 : Real.exp (-2 * δ) = Real.exp (-δ) * Real.exp (-δ) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [h2]; ring
      _ = (Real.exp δ * Z2)⁻¹ * (Real.exp (-δ) * w2 u) := by rw [mul_inv, Real.exp_neg]
      _ ≤ Z1⁻¹ * w1 u :=
            mul_le_mul hinv (hw_lo u) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
              (inv_pos.mpr hZ1_pos).le
  have hint_V1 : Integrable (fun u => fV u * p1 u) su2Haar :=
    Integrable.of_bound (hfV_meas.mul (measurable_const.mul hw1_meas)).aestronglyMeasurable
      (M * (Z1⁻¹ * Real.exp (Bbd - c))) (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_pos (mul_pos (inv_pos.mpr hZ1_pos) (Real.exp_pos _))]
        exact mul_le_mul (hMF _)
          (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (sub_le_sub_right ((le_abs_self _).trans (hB _)) c))
            (inv_pos.mpr hZ1_pos).le)
          (mul_pos (inv_pos.mpr hZ1_pos) (Real.exp_pos _)).le hM_nn)
  have hint_V2 : Integrable (fun u => fV u * p2 u) su2Haar :=
    Integrable.of_bound (hfV_meas.mul (measurable_const.mul hw2_meas)).aestronglyMeasurable
      (M * (Z2⁻¹ * Real.exp Bbd)) (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_pos (mul_pos (inv_pos.mpr hZ2_pos) (Real.exp_pos _))]
        exact mul_le_mul (hMF _)
          (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _)))
            (inv_pos.mpr hZ2_pos).le)
          (mul_pos (inv_pos.mpr hZ2_pos) (Real.exp_pos _)).le hM_nn)
  let m : ℝ := ∫ u, fV u * p2 u ∂su2Haar
  have hm_abs : |m| ≤ M := by
    have heq : m = singleLinkCond S e F V := hcondV.symm
    rw [heq]
    exact abs_singleLinkCond_le hS_meas ⟨Bbd, hB⟩ hF_meas hMF e V
  have hoscV : ∀ u : SU2, |fV u - m| ≤ 2 * M := fun u => by
    calc
      |fV u - m| ≤ |fV u| + |m| := abs_sub _ _
      _ ≤ M + M := add_le_add (hMF _) hm_abs
      _ = 2 * M := by ring
  let q : SU2 → ℝ := fun u => p1 u - Real.exp (-2 * δ) * p2 u
  have hq_nn : ∀ u, 0 ≤ q u := fun u => sub_nonneg.mpr (hp_ratio u)
  have hq_int : Integrable q su2Haar := hp1_int.sub (hp2_int.const_mul _)
  have hq_sum : ∫ u, q u ∂su2Haar = 1 - Real.exp (-2 * δ) := by
    dsimp only [q]
    rw [integral_sub hp1_int (hp2_int.const_mul _), hp1_sum, integral_const_mul, hp2_sum, mul_one]
  have hiA : Integrable (fun u => fV u * p1 u - m * p1 u) su2Haar :=
    hint_V1.sub (hp1_int.const_mul m)
  have hiB1 : Integrable (fun u => Real.exp (-2 * δ) * (fV u * p2 u)) su2Haar :=
    hint_V2.const_mul _
  have hiB2 : Integrable (fun u => Real.exp (-2 * δ) * (m * p2 u)) su2Haar :=
    (hp2_int.const_mul m).const_mul _
  have hiB : Integrable
      (fun u => Real.exp (-2 * δ) * (fV u * p2 u) - Real.exp (-2 * δ) * (m * p2 u))
      su2Haar := hiB1.sub hiB2
  have hrew : singleLinkCond S e F U - singleLinkCond S e F V =
      ∫ u, (fV u - m) * q u ∂su2Haar := by
    rw [hcondU, hcondV]
    have h1 : (fun u => (fV u - m) * q u) =
        fun u => (fV u * p1 u - m * p1 u) -
          (Real.exp (-2 * δ) * (fV u * p2 u) - Real.exp (-2 * δ) * (m * p2 u)) := by
      funext u; dsimp only [q]; ring
    rw [h1, integral_sub hiA hiB, integral_sub hint_V1 (hp1_int.const_mul m),
      integral_sub hiB1 hiB2, integral_const_mul, hp1_sum, integral_const_mul,
      integral_const_mul, integral_const_mul, hp2_sum]
    dsimp only [m]
    ring
  have hint_mq : Integrable (fun u => (fV u - m) * q u) su2Haar := by
    have h1 : (fun u => (fV u - m) * q u) =
        fun u => (fV u * p1 u - m * p1 u) -
          (Real.exp (-2 * δ) * (fV u * p2 u) - Real.exp (-2 * δ) * (m * p2 u)) := by
      funext u; dsimp only [q]; ring
    rw [h1]
    exact hiA.sub hiB
  have hexp_le : 1 - Real.exp (-2 * δ) ≤ C_TV e e' * su2ChordDist (U e') (V e') := by
    have h := Real.add_one_le_exp (-2 * δ)
    dsimp only [δ] at h
    linarith
  rw [hrew]
  calc
    |∫ u, (fV u - m) * q u ∂su2Haar|
        ≤ ∫ u, |(fV u - m) * q u| ∂su2Haar := abs_integral_le_integral_abs
    _ ≤ ∫ u, (2 * M) * q u ∂su2Haar :=
        integral_mono hint_mq.abs (hq_int.const_mul (2 * M)) fun u => by
          rw [abs_mul, abs_of_nonneg (hq_nn u)]
          exact mul_le_mul_of_nonneg_right (hoscV u) (hq_nn u)
    _ = (2 * M) * (1 - Real.exp (-2 * δ)) := by rw [integral_const_mul, hq_sum]
    _ ≤ (2 * M) * (C_TV e e' * su2ChordDist (U e') (V e')) :=
        mul_le_mul_of_nonneg_left hexp_le (by linarith)
    _ = 2 * M * C_TV e e' * su2ChordDist (U e') (V e') := by ring

/-- **1-Sweep Measurable-to-Chordal-Lipschitz Regularization (`single_sweep_regularize_chordalLip`)**:
Sweeping `singleLinkCond S e` once over every `e ∈ A` converts ANY bounded measurable observable
`F` (`|F| ≤ M`) depending only on `A : Finset E` into a bounded measurable chordal-Lipschitz
observable `F_reg` with:
- identical Gibbs expectation `gibbsExpect S F_reg = gibbsExpect S F`,
- identical Gibbs expectation under every action `S₂` agreeing with `S` on `A`,
- identical Gibbs covariance `gibbsCov S F_reg G = gibbsCov S F G` against every observable `G`
  independent of `A`,
- `IsChordalLip F_reg v_reg` with `v_reg e' ≤ 2 * M * ∑ e ∈ A, C_TV e e'`, so in particular
  `v_reg e' = 0` for every `e'` with `∀ e ∈ A, C_TV e e' = 0` (outside `A ∪ N₁(A)`). -/
theorem single_sweep_regularize_chordalLip {E : Type*} [Fintype E] [DecidableEq E]
    {S : (E → SU2) → ℝ} (hS_meas : Measurable S) (hS_bd : ∃ Bbd : ℝ, ∀ U, |S U| ≤ Bbd)
    (A : Finset E)
    {C_TV : E → E → ℝ}
    (hC_nn : ∀ e ∈ A, ∀ e', 0 ≤ C_TV e e')
    (hTV : ∀ e ∈ A, HasSingleLinkChordalTVBound S C_TV e)
    {F : (E → SU2) → ℝ} (hF_meas : Measurable F)
    {M : ℝ} (hF_bd : ∀ U, |F U| ≤ M)
    (hF_dep : ∀ U V, (∀ e ∈ A, U e = V e) → F U = F V) :
    ∃ (F_reg : (E → SU2) → ℝ) (v_reg : E → ℝ),
      Measurable F_reg ∧
      (∀ U, |F_reg U| ≤ M) ∧
      IsChordalLip F_reg v_reg ∧
      (∀ e', v_reg e' ≤ 2 * M * ∑ e ∈ A, C_TV e e') ∧
      (∀ e', (∀ e ∈ A, C_TV e e' = 0) → v_reg e' = 0) ∧
      gibbsExpect S F_reg = gibbsExpect S F ∧
      (∀ (G : (E → SU2) → ℝ), Measurable G → (∃ MG : ℝ, ∀ U, |G U| ≤ MG) →
        (∀ e ∈ A, ∀ U u, G (Function.update U e u) = G U) →
        gibbsCov S F_reg G = gibbsCov S F G) ∧
      (∀ (S₂ : (E → SU2) → ℝ), Measurable S₂ → (∃ B₂ : ℝ, ∀ U, |S₂ U| ≤ B₂) →
        (∀ e ∈ A, ∀ U u v,
          S (Function.update U e u) - S (Function.update U e v) =
            S₂ (Function.update U e u) - S₂ (Function.update U e v)) →
        gibbsExpect S₂ F_reg = gibbsExpect S₂ F) := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hF_bd (fun _ => 1))
  have hind : ∀ (done : Finset E), done ⊆ A →
      ∃ (Fd : (E → SU2) → ℝ) (vd : E → ℝ),
        Measurable Fd ∧
        (∀ U, |Fd U| ≤ M) ∧
        (∀ e', 0 ≤ vd e') ∧
        (∀ e', e' ∉ A \ done → ∀ U V, (∀ x, x ≠ e' → U x = V x) →
          |Fd U - Fd V| ≤ vd e' * su2ChordDist (U e') (V e')) ∧
        (∀ e', vd e' ≤ 2 * M * ∑ e ∈ done, C_TV e e') ∧
        gibbsExpect S Fd = gibbsExpect S F ∧
        (∀ (G : (E → SU2) → ℝ), Measurable G → (∃ MG : ℝ, ∀ U, |G U| ≤ MG) →
          (∀ e ∈ A, ∀ U u, G (Function.update U e u) = G U) →
          gibbsCov S Fd G = gibbsCov S F G) ∧
        (∀ (S₂ : (E → SU2) → ℝ), Measurable S₂ → (∃ B₂ : ℝ, ∀ U, |S₂ U| ≤ B₂) →
          (∀ e ∈ A, ∀ U u v,
            S (Function.update U e u) - S (Function.update U e v) =
              S₂ (Function.update U e u) - S₂ (Function.update U e v)) →
          gibbsExpect S₂ Fd = gibbsExpect S₂ F) := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨F, fun _ => 0, hF_meas, hF_bd, fun _ => le_rfl, ?_, fun _ => by simp,
        rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
      intro e' he' U V hUV
      have he'_notA : e' ∉ A := by simpa using he'
      have heq : F U = F V := hF_dep U V fun e he => hUV e (fun h => he'_notA (h ▸ he))
      simp [heq]
    | @insert e done he_not_done ih =>
      intro hsub
      have heA : e ∈ A := hsub (Finset.mem_insert_self e done)
      have hdone_sub : done ⊆ A := Finset.Subset.trans (Finset.subset_insert e done) hsub
      obtain ⟨Fd, vd, hFd_meas, hFd_bd, hvd_nn, hFd_lip, hvd_le, hExp, hCov, hS2⟩ := ih hdone_sub
      let Fd' := singleLinkCond S e Fd
      let vd' : E → ℝ := fun e' => if e' = e then 0 else vd e' + 2 * M * C_TV e e'
      refine ⟨Fd', vd', measurable_singleLinkCond hS_meas hFd_meas e,
        fun U => abs_singleLinkCond_le hS_meas hS_bd hFd_meas hFd_bd e U, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e'
        dsimp only [vd']
        split_ifs
        · exact le_rfl
        · exact add_nonneg (hvd_nn e') (mul_nonneg (by linarith) (hC_nn e heA e'))
      · intro e' he' U V hUV
        dsimp only [Fd', vd']
        by_cases he'e : e' = e
        · subst he'e
          simp only [↓reduceIte, zero_mul]
          have hupd : ∀ u : SU2, Function.update U e' u = Function.update V e' u := fun u => by
            funext x
            by_cases hx : x = e'
            · subst hx; simp
            · simp [Function.update, hx, hUV x hx]
          unfold singleLinkCond singleLinkZ
          simp_rw [hupd]
          simp
        · simp only [he'e, ↓reduceIte]
          have he'_not_rem : e' ∉ A \ done := by
            intro hmem
            rw [Finset.mem_sdiff] at hmem
            exact he' (Finset.mem_sdiff.mpr ⟨hmem.1, by simp [he'e, hmem.2]⟩)
          let FV : (E → SU2) → ℝ := fun W => Fd (Function.update W e' (V e'))
          have hFV_meas : Measurable FV :=
            hFd_meas.comp ((measurable_update_prod e').comp (measurable_id.prodMk measurable_const))
          have hFV_bd : ∀ W, |FV W| ≤ M := fun W => hFd_bd _
          have hFV_eq : ∀ u : SU2,
              FV (Function.update U e u) = FV (Function.update V e u) := fun u => by
            dsimp only [FV]
            congr 1
            funext x
            by_cases hxe' : x = e'
            · subst hxe'; simp
            · by_cases hxe : x = e
              · subst hxe; simp [hxe']
              · simp [Function.update, hxe', hxe, hUV x hxe']
          have hFV_V_eq : ∀ u : SU2, FV (Function.update V e u) = Fd (Function.update V e u) :=
            fun u => by
              dsimp only [FV]
              congr 1
              funext x
              by_cases hxe' : x = e'
              · subst hxe'; simp [he'e]
              · simp [Function.update, hxe']
          have hcond_FV_V : singleLinkCond S e FV V = singleLinkCond S e Fd V := by
            unfold singleLinkCond
            congr 1
            exact integral_congr_ae (Eventually.of_forall fun u => by dsimp only; rw [hFV_V_eq u])
          have hterm1 : |singleLinkCond S e Fd U - singleLinkCond S e FV U| ≤
              vd e' * su2ChordDist (U e') (V e') := by
            have hsub_cond : singleLinkCond S e Fd U - singleLinkCond S e FV U =
                singleLinkCond S e (fun W => Fd W - FV W) U := by
              unfold singleLinkCond
              rw [← mul_sub]
              congr 1
              rcases hS_bd with ⟨Bbd, hB⟩
              have hupdU : Measurable (fun u : SU2 => Function.update U e u) :=
                (measurable_update_prod e).comp (measurable_const.prodMk measurable_id)
              have hi1 : Integrable
                  (fun u => Fd (Function.update U e u) * Real.exp (S (Function.update U e u)))
                  su2Haar :=
                Integrable.of_bound
                  ((hFd_meas.comp hupdU).mul
                    (Real.continuous_exp.measurable.comp (hS_meas.comp hupdU))).aestronglyMeasurable
                  (M * Real.exp Bbd) (Filter.Eventually.of_forall fun u => by
                    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
                    exact mul_le_mul (hFd_bd _)
                      (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _)))
                      (Real.exp_pos _).le hM_nn)
              have hi2 : Integrable
                  (fun u => FV (Function.update U e u) * Real.exp (S (Function.update U e u)))
                  su2Haar :=
                Integrable.of_bound
                  ((hFV_meas.comp hupdU).mul
                    (Real.continuous_exp.measurable.comp (hS_meas.comp hupdU))).aestronglyMeasurable
                  (M * Real.exp Bbd) (Filter.Eventually.of_forall fun u => by
                    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
                    exact mul_le_mul (hFV_bd _)
                      (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _)))
                      (Real.exp_pos _).le hM_nn)
              rw [← integral_sub hi1 hi2]
              refine integral_congr_ae (Eventually.of_forall fun u => by ring)
            rw [hsub_cond]
            rcases hS_bd with ⟨Bbd, hB⟩
            have hZ : 0 < singleLinkZ S e U := singleLinkZ_pos hS_meas ⟨Bbd, hB⟩ e U
            have hupdU : Measurable (fun u : SU2 => Function.update U e u) :=
              (measurable_update_prod e).comp (measurable_const.prodMk measurable_id)
            have hint_w : Integrable (fun u => Real.exp (S (Function.update U e u))) su2Haar :=
              Integrable.of_bound
                (Real.continuous_exp.measurable.comp (hS_meas.comp hupdU)).aestronglyMeasurable
                (Real.exp Bbd) (Filter.Eventually.of_forall fun u => by
                  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _)))
            have hint_d : Integrable
                (fun u => (Fd (Function.update U e u) - FV (Function.update U e u)) *
                  Real.exp (S (Function.update U e u))) su2Haar :=
              Integrable.of_bound
                (((hFd_meas.sub hFV_meas).comp hupdU).mul
                  (Real.continuous_exp.measurable.comp (hS_meas.comp hupdU))).aestronglyMeasurable
                ((2 * M) * Real.exp Bbd) (Filter.Eventually.of_forall fun u => by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
                  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _)))
                    (Real.exp_pos _).le (by linarith)
                  have h1 := hFd_bd (Function.update U e u)
                  have h2 := hFV_bd (Function.update U e u)
                  exact (abs_sub _ _).trans (by linarith))
            unfold singleLinkCond
            rw [abs_mul, abs_of_pos (inv_pos.mpr hZ)]
            have hpt_bd : ∀ u : SU2,
                |Fd (Function.update U e u) - FV (Function.update U e u)| ≤
                  vd e' * su2ChordDist (U e') (V e') := fun u => by
              rw [hFV_eq u, hFV_V_eq u]
              have hlip := hFd_lip e' he'_not_rem (Function.update U e u) (Function.update V e u)
                fun x hx => by
                  by_cases hxe : x = e
                  · subst hxe; simp
                  · simp [Function.update, hxe, hUV x hx]
              simpa [Function.update, he'e] using hlip
            have hint_le : |∫ u, (Fd (Function.update U e u) - FV (Function.update U e u)) *
                  Real.exp (S (Function.update U e u)) ∂su2Haar| ≤
                (vd e' * su2ChordDist (U e') (V e')) * singleLinkZ S e U := by
              calc
                |∫ u, (Fd (Function.update U e u) - FV (Function.update U e u)) *
                      Real.exp (S (Function.update U e u)) ∂su2Haar|
                    ≤ ∫ u, |(Fd (Function.update U e u) - FV (Function.update U e u)) *
                          Real.exp (S (Function.update U e u))| ∂su2Haar :=
                      abs_integral_le_integral_abs
                _ ≤ ∫ u, (vd e' * su2ChordDist (U e') (V e')) *
                      Real.exp (S (Function.update U e u)) ∂su2Haar :=
                      integral_mono hint_d.abs (hint_w.const_mul _) fun u => by
                        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                        exact mul_le_mul_of_nonneg_right (hpt_bd u) (Real.exp_pos _).le
                _ = (vd e' * su2ChordDist (U e') (V e')) * singleLinkZ S e U :=
                      integral_const_mul _ _
            calc
              (singleLinkZ S e U)⁻¹ *
                  |∫ u, (Fd (Function.update U e u) - FV (Function.update U e u)) *
                    Real.exp (S (Function.update U e u)) ∂su2Haar|
                  ≤ (singleLinkZ S e U)⁻¹ *
                      ((vd e' * su2ChordDist (U e') (V e')) * singleLinkZ S e U) :=
                    mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hZ).le
              _ = vd e' * su2ChordDist (U e') (V e') := by field_simp [ne_of_gt hZ]
          have hterm2 : |singleLinkCond S e FV U - singleLinkCond S e FV V| ≤
              2 * M * C_TV e e' * su2ChordDist (U e') (V e') :=
            hTV e heA e' he'e FV M hFV_meas hFV_bd U V hUV hFV_eq
          calc
            |singleLinkCond S e Fd U - singleLinkCond S e Fd V|
                = |(singleLinkCond S e Fd U - singleLinkCond S e FV U) +
                    (singleLinkCond S e FV U - singleLinkCond S e FV V)| := by
                  rw [hcond_FV_V]; ring_nf
            _ ≤ |singleLinkCond S e Fd U - singleLinkCond S e FV U| +
                |singleLinkCond S e FV U - singleLinkCond S e FV V| := abs_add_le _ _
            _ ≤ vd e' * su2ChordDist (U e') (V e') +
                2 * M * C_TV e e' * su2ChordDist (U e') (V e') := add_le_add hterm1 hterm2
            _ = (vd e' + 2 * M * C_TV e e') * su2ChordDist (U e') (V e') := by ring
      · intro e'
        rw [Finset.sum_insert he_not_done, mul_add]
        dsimp only [vd']
        split_ifs
        · exact add_nonneg (mul_nonneg (by linarith) (hC_nn e heA e'))
            (mul_nonneg (by linarith)
              (Finset.sum_nonneg fun x hx => hC_nn x (hdone_sub hx) e'))
        · linarith [hvd_le e']
      · rw [gibbsExpect_singleLinkCond hS_meas hS_bd hFd_meas ⟨M, hFd_bd⟩ e, hExp]
      · intro G hG_meas hG_bd hG_indep
        rw [gibbsCov_singleLinkCond hS_meas hS_bd hFd_meas ⟨M, hFd_bd⟩ hG_meas hG_bd e
          (hG_indep e heA), hCov G hG_meas hG_bd hG_indep]
      · intro S₂ hS₂_meas hS₂_bd hdiff
        dsimp only [Fd']
        rw [singleLinkCond_eq_of_diff_eq e Fd (hdiff e heA),
          gibbsExpect_singleLinkCond hS₂_meas hS₂_bd hFd_meas ⟨M, hFd_bd⟩ e,
          hS2 S₂ hS₂_meas hS₂_bd hdiff]
  obtain ⟨F_reg, v_reg, hmeas, hbd, hv_nn, hlip, hv_le, hExp, hCov, hS2⟩ :=
    hind A (Finset.Subset.refl A)
  refine ⟨F_reg, v_reg, hmeas, hbd, ⟨hv_nn, fun U V e' hUV => hlip e' (by simp) U V hUV⟩,
    hv_le, fun e' hzero => ?_, hExp, hCov, hS2⟩
  have h0 := hv_le e'
  rw [Finset.sum_eq_zero hzero, mul_zero] at h0
  linarith [hv_nn e']

lemma su2ChordDist_mul_le (a₁ a₂ b₁ b₂ : SU2) :
    su2ChordDist (a₁ * b₁) (a₂ * b₂) ≤ su2ChordDist a₁ a₂ + su2ChordDist b₁ b₂ := by
  calc
    su2ChordDist (a₁ * b₁) (a₂ * b₂)
        ≤ su2ChordDist (a₁ * b₁) (a₂ * b₁) + su2ChordDist (a₂ * b₁) (a₂ * b₂) :=
          su2ChordDist_triangle _ _ _
    _ = su2ChordDist a₁ a₂ + su2ChordDist b₁ b₂ := by
          rw [(su2_chordal_metric_biinvariant b₁ a₁ a₂).2.1,
            (su2_chordal_metric_biinvariant a₂ b₁ b₂).1]

lemma plaquetteHol4_chordDist_le_of_update {L T : ℕ} [NeZero L] [NeZero T]
    {U V : Config4 L T} {e' : Link4 L T} (hUV : ∀ l, l ≠ e' → U l = V l)
    {x : Site4 L T} {μ ν : Fin 4} (hμν : μ ≠ ν) :
    su2ChordDist (plaquetteHol4 U x μ ν) (plaquetteHol4 V x μ ν) ≤
      if e' ∈ plaqLinks4 x μ ν then 2 * su2ChordDist (U e') (V e') else 0 := by
  by_cases hmem : e' ∈ plaqLinks4 x μ ν
  · simp only [hmem, ↓reduceIte]
    have hslot : ∀ l : Link4 L T,
        su2ChordDist (U l) (V l) ≤ if l = e' then su2ChordDist (U e') (V e') else 0 := fun l => by
      by_cases h : l = e'
      · subst h; simp
      · simp [h, hUV l h, su2ChordDist_self]
    have h4 : su2ChordDist (plaquetteHol4 U x μ ν) (plaquetteHol4 V x μ ν) ≤
        su2ChordDist (U (x, μ)) (V (x, μ)) +
        su2ChordDist (U (stepSite4 x μ, ν)) (V (stepSite4 x μ, ν)) +
        su2ChordDist (U (stepSite4 x ν, μ)) (V (stepSite4 x ν, μ)) +
        su2ChordDist (U (x, ν)) (V (x, ν)) := by
      unfold plaquetteHol4
      have h1 := su2ChordDist_mul_le
        (U (x, μ) * U (stepSite4 x μ, ν) * (U (stepSite4 x ν, μ))⁻¹)
        (V (x, μ) * V (stepSite4 x μ, ν) * (V (stepSite4 x ν, μ))⁻¹)
        (U (x, ν))⁻¹ (V (x, ν))⁻¹
      have h2 := su2ChordDist_mul_le
        (U (x, μ) * U (stepSite4 x μ, ν)) (V (x, μ) * V (stepSite4 x μ, ν))
        (U (stepSite4 x ν, μ))⁻¹ (V (stepSite4 x ν, μ))⁻¹
      have h3 := su2ChordDist_mul_le
        (U (x, μ)) (V (x, μ)) (U (stepSite4 x μ, ν)) (V (stepSite4 x μ, ν))
      rw [(su2_chordal_metric_biinvariant 1 _ _).2.2.1] at h1 h2
      linarith
    have hdir : (if (x, μ) = e' then su2ChordDist (U e') (V e') else 0) +
        (if (stepSite4 x μ, ν) = e' then su2ChordDist (U e') (V e') else 0) +
        (if (stepSite4 x ν, μ) = e' then su2ChordDist (U e') (V e') else 0) +
        (if (x, ν) = e' then su2ChordDist (U e') (V e') else 0) ≤
        2 * su2ChordDist (U e') (V e') := by
      have hd_nn := su2ChordDist_nonneg (U e') (V e')
      by_cases heμ : e'.2 = μ
      · have hne2 : (stepSite4 x μ, ν) ≠ e' := fun h => hμν ((congrArg Prod.snd h).trans heμ).symm
        have hne4 : (x, ν) ≠ e' := fun h => hμν ((congrArg Prod.snd h).trans heμ).symm
        simp only [hne2, hne4, ↓reduceIte, add_zero]
        split_ifs <;> linarith
      · have hne1 : (x, μ) ≠ e' := fun h => heμ (congrArg Prod.snd h).symm
        have hne3 : (stepSite4 x ν, μ) ≠ e' := fun h => heμ (congrArg Prod.snd h).symm
        simp only [hne1, hne3, ↓reduceIte, zero_add, add_zero]
        split_ifs <;> linarith
    have hs1 := hslot (x, μ)
    have hs2 := hslot (stepSite4 x μ, ν)
    have hs3 := hslot (stepSite4 x ν, μ)
    have hs4 := hslot (x, ν)
    linarith
  · simp only [hmem, ↓reduceIte]
    have heq : plaquetteHol4 U x μ ν = plaquetteHol4 V x μ ν :=
      plaquetteHol4_congr_plaqLinks4 fun l hl => hUV l (fun h => hmem (h ▸ hl))
    rw [heq, su2ChordDist_self]

/-- Unconditional chordal action-variation bound for `wilsonTempAction4 tSeam β` on
`TempLink4 L T tSeam` (for all `L, T ≥ 1` and all `β : ℝ`), ready for
`HasSingleLinkChordalActionBound.to_chordalTVBound` and `single_sweep_regularize_chordalLip`. -/
lemma hasSingleLinkChordalActionBound_wilsonTempAction4 {L T : ℕ} [NeZero L] [NeZero T]
    (tSeam : Fin T) (β : ℝ) (e : TempLink4 L T tSeam) :
    HasSingleLinkChordalActionBound (wilsonTempAction4 (L := L) (T := T) tSeam β)
      (fun l l' =>
        if l' = l then 0
        else ∑ qp ∈ incidentPlaqs4 l.1,
          if l' ∈ tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2 then 4 * |β| else 0) e := by
  intro e' he' U V hUV
  have hUV_embed : ∀ l : Link4 L T, l ≠ e'.1 →
      embedTempConfig tSeam U l = embedTempConfig tSeam V l := fun l hl => by
    unfold embedTempConfig
    split_ifs with h
    · exact hUV ⟨l, h⟩ (fun heq => hl (congrArg Subtype.val heq))
    · rfl
  have hembed_upd : ∀ (W : TempLink4 L T tSeam → SU2) (u : SU2),
      embedTempConfig tSeam (Function.update W e u) =
        Function.update (embedTempConfig tSeam W) e.1 u := fun W u => by
    funext l
    by_cases hle : l = e.1
    · subst hle
      simp [embedTempConfig, e.2, Function.update]
    · unfold embedTempConfig
      split_ifs with h
      · have hne : (⟨l, h⟩ : TempLink4 L T tSeam) ≠ e := fun heq => hle (congrArg Subtype.val heq)
        simp [Function.update, hle, hne, h]
      · simp [Function.update, hle, h]
  refine ⟨∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
    if (x, p) ∈ incidentPlaqs4 e.1 then 0
    else β * (SU2.normTrace (plaquetteHol4 (embedTempConfig tSeam U) x p.1 p.2) -
      SU2.normTrace (plaquetteHol4 (embedTempConfig tSeam V) x p.1 p.2)), fun u => ?_⟩
  have hdiff : (wilsonTempAction4 tSeam β (Function.update U e u) -
        wilsonTempAction4 tSeam β (Function.update V e u)) -
      (∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
        if (x, p) ∈ incidentPlaqs4 e.1 then 0
        else β * (SU2.normTrace (plaquetteHol4 (embedTempConfig tSeam U) x p.1 p.2) -
          SU2.normTrace (plaquetteHol4 (embedTempConfig tSeam V) x p.1 p.2))) =
      ∑ qp ∈ incidentPlaqs4 e.1,
        β * (SU2.normTrace (plaquetteHol4 (Function.update (embedTempConfig tSeam U) e.1 u)
            qp.1 qp.2.1 qp.2.2) -
          SU2.normTrace (plaquetteHol4 (Function.update (embedTempConfig tSeam V) e.1 u)
            qp.1 qp.2.1 qp.2.2)) := by
    unfold wilsonTempAction4 wilsonAction4
    rw [hembed_upd U u, hembed_upd V u, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hinner : ∀ x : Site4 L T,
        (∑ p ∈ plaqPairs4, β * SU2.normTrace
            (plaquetteHol4 (Function.update (embedTempConfig tSeam U) e.1 u) x p.1 p.2) -
          ∑ p ∈ plaqPairs4, β * SU2.normTrace
            (plaquetteHol4 (Function.update (embedTempConfig tSeam V) e.1 u) x p.1 p.2)) -
        (∑ p ∈ plaqPairs4, if (x, p) ∈ incidentPlaqs4 e.1 then 0
          else β * (SU2.normTrace (plaquetteHol4 (embedTempConfig tSeam U) x p.1 p.2) -
            SU2.normTrace (plaquetteHol4 (embedTempConfig tSeam V) x p.1 p.2))) =
        ∑ p ∈ plaqPairs4, if (x, p) ∈ incidentPlaqs4 e.1 then
          β * (SU2.normTrace
              (plaquetteHol4 (Function.update (embedTempConfig tSeam U) e.1 u) x p.1 p.2) -
            SU2.normTrace
              (plaquetteHol4 (Function.update (embedTempConfig tSeam V) e.1 u) x p.1 p.2))
        else 0 := fun x => by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hinc : (x, p) ∈ incidentPlaqs4 e.1
      · simp only [hinc, ↓reduceIte]; ring
      · simp only [hinc, ↓reduceIte]
        have he_not : e.1 ∉ plaqLinks4 x p.1 p.2 := fun hmem =>
          hinc (mem_incidentPlaqs4_of_mem_plaqLinks4 hp hmem)
        have hUeq : plaquetteHol4 (Function.update (embedTempConfig tSeam U) e.1 u) x p.1 p.2 =
            plaquetteHol4 (embedTempConfig tSeam U) x p.1 p.2 :=
          plaquetteHol4_congr_plaqLinks4 fun l hl => by
            have hle : l ≠ e.1 := fun h => he_not (h ▸ hl)
            simp [Function.update, hle]
        have hVeq : plaquetteHol4 (Function.update (embedTempConfig tSeam V) e.1 u) x p.1 p.2 =
            plaquetteHol4 (embedTempConfig tSeam V) x p.1 p.2 :=
          plaquetteHol4_congr_plaqLinks4 fun l hl => by
            have hle : l ≠ e.1 := fun h => he_not (h ▸ hl)
            simp [Function.update, hle]
        rw [hUeq, hVeq]; ring
    simp_rw [hinner]
    rw [← Finset.sum_product']
    have hsub : incidentPlaqs4 e.1 ⊆ Finset.univ ×ˢ plaqPairs4 := fun qp hqp =>
      Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem_plaqLinks4_of_mem_incidentPlaqs4 hqp).2⟩
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  rw [hdiff]
  have hrhs : (if e' = e then (0 : ℝ)
      else ∑ qp ∈ incidentPlaqs4 e.1,
        if e' ∈ tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2 then 4 * |β| else 0) / 2 *
      su2ChordDist (U e') (V e') =
      ∑ qp ∈ incidentPlaqs4 e.1,
        if e' ∈ tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2 then
          2 * |β| * su2ChordDist (U e') (V e')
        else 0 := by
    simp only [he', ↓reduceIte, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun qp _ => by split_ifs <;> ring
  rw [hrhs]
  have hUV_upd : ∀ l : Link4 L T, l ≠ e'.1 →
      Function.update (embedTempConfig tSeam U) e.1 u l =
        Function.update (embedTempConfig tSeam V) e.1 u l := fun l hl => by
    by_cases hle : l = e.1
    · subst hle; simp
    · simp [Function.update, hle, hUV_embed l hl]
  have he'_ne_val : e'.1 ≠ e.1 := fun h => he' (Subtype.ext h)
  have hval_U : Function.update (embedTempConfig tSeam U) e.1 u e'.1 = U e' := by
    simp [Function.update, he'_ne_val, embedTempConfig, e'.2]
  have hval_V : Function.update (embedTempConfig tSeam V) e.1 u e'.1 = V e' := by
    simp [Function.update, he'_ne_val, embedTempConfig, e'.2]
  calc
    |∑ qp ∈ incidentPlaqs4 e.1,
        β * (SU2.normTrace (plaquetteHol4 (Function.update (embedTempConfig tSeam U) e.1 u)
            qp.1 qp.2.1 qp.2.2) -
          SU2.normTrace (plaquetteHol4 (Function.update (embedTempConfig tSeam V) e.1 u)
            qp.1 qp.2.1 qp.2.2))|
        ≤ ∑ qp ∈ incidentPlaqs4 e.1,
            |β * (SU2.normTrace (plaquetteHol4 (Function.update (embedTempConfig tSeam U) e.1 u)
                qp.1 qp.2.1 qp.2.2) -
              SU2.normTrace (plaquetteHol4 (Function.update (embedTempConfig tSeam V) e.1 u)
                qp.1 qp.2.1 qp.2.2))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ qp ∈ incidentPlaqs4 e.1,
          if e' ∈ tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2 then
            2 * |β| * su2ChordDist (U e') (V e')
          else 0 := by
          refine Finset.sum_le_sum fun qp hqp => ?_
          have hpair : qp.2 ∈ plaqPairs4 := (mem_plaqLinks4_of_mem_incidentPlaqs4 hqp).2
          have hμν : qp.2.1 ≠ qp.2.2 := ne_of_lt (Finset.mem_filter.mp hpair).2
          have htr := abs_normTrace_sub_le_su2ChordDist
            (plaquetteHol4 (Function.update (embedTempConfig tSeam U) e.1 u) qp.1 qp.2.1 qp.2.2)
            (plaquetteHol4 (Function.update (embedTempConfig tSeam V) e.1 u) qp.1 qp.2.1 qp.2.2)
          have hch := plaquetteHol4_chordDist_le_of_update (x := qp.1) hUV_upd hμν
          rw [hval_U, hval_V] at hch
          have hmem_iff : e' ∈ tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2 ↔
              e'.1 ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 := by
            simp [tempPlaqLinks4]
          rw [abs_mul]
          by_cases hm : e' ∈ tempPlaqLinks4 tSeam qp.1 qp.2.1 qp.2.2
          · have hm1 : e'.1 ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 := hmem_iff.mp hm
            simp only [hm, hm1, ↓reduceIte] at hch ⊢
            have hle := htr.trans hch
            calc
              |β| * |SU2.normTrace _ - SU2.normTrace _|
                  ≤ |β| * (2 * su2ChordDist (U e') (V e')) :=
                    mul_le_mul_of_nonneg_left hle (abs_nonneg β)
              _ = 2 * |β| * su2ChordDist (U e') (V e') := by ring
          · have hm1 : e'.1 ∉ plaqLinks4 qp.1 qp.2.1 qp.2.2 := fun h => hm (hmem_iff.mpr h)
            simp only [hm, hm1, ↓reduceIte] at hch ⊢
            have hle : |SU2.normTrace _ - SU2.normTrace _| = 0 :=
              le_antisymm (htr.trans hch) (abs_nonneg _)
            rw [hle, mul_zero]

end Regularization

end Results.YMLiteral4DSU2
end
