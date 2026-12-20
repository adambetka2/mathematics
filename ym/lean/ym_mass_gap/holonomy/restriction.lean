module

public import ym_mass_gap.holonomy.bulk
public import ym_mass_gap.holonomy.calibration

/-! The Wilson partition function with a nonnegative trace constraint
on every elementary face. The same Haar normalization is used on both sides. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real YMMassGap.SU2 Finset MeasureTheory Filter Topology
namespace YMMassGap.Holonomy
variable {L T : ℕ} [NeZero L] [NeZero T]

def allowed (L T : ℕ) [NeZero L] [NeZero T] : Set (Config4 L T) :=
  {U | ∀ x : Site4 L T, ∀ i j : Fin 4, i < j → 0 ≤ normTrace (plaquetteHol4 U x i j)}

def restrictedZ (L T : ℕ) [NeZero L] [NeZero T] (b : ℝ) :=
  ∫ U in allowed L T, wilsonWeight4 b U ∂configHaar4 L T

theorem allowed_meas : MeasurableSet (allowed L T) := by
  unfold allowed
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (continuous_normTrace.comp
        (continuous_plaquetteHol4 x i j)).measurable

theorem restricted_pos (L T : ℕ) [NeZero L] [NeZero T] (b : ℝ) :
    0 < restrictedZ L T b := by
  let A := {U : Config4 L T | ∀ x : Site4 L T, ∀ i j : Fin 4,
      0 < normTrace (plaquetteHol4 U x i j)}
  have sub : A ⊆ allowed L T := fun _ h x i j _ => (h x i j).le
  have one : (1 : Config4 L T) ∈ A := by
    intro x i j
    simp [plaquetteHol4,normTrace_one]
  have ho : IsOpen A := by
    unfold A
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun x => isOpen_iInter_of_finite fun i =>
      isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
        (continuous_normTrace.comp (continuous_plaquetteHol4 x i j))
  have hi : Integrable (wilsonWeight4 b) (configHaar4 L T) :=
    (continuous_wilsonAction4 b).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hμ : 0 < configHaar4 L T (allowed L T) := by
    unfold configHaar4 piHaar
    exact (ho.measure_pos _ ⟨_,one⟩).trans_le (measure_mono sub)
  rw [restrictedZ,← integral_indicator allowed_meas]
  apply (integral_pos_iff_support_of_nonneg
    (fun U => Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _) (hi.indicator allowed_meas)).mpr
  refine hμ.trans_le (measure_mono fun U hu => ?_)
  rw [Function.mem_support,Set.indicator_of_mem hu]
  exact (exp_pos _).ne'

theorem restricted_bound {B : Finset Frame} (m : Menu 1 B)
    (hL : 3 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b) :
    restrictedZ L T b / wilsonPartition4 L T b ≤
      exp (-(volume L T * exp (-(8*b))/(42*B.card))) := by
  let S : Finset (Site4 L T) := univ
  have h := m.few_le (opp 1) S hL hT hb 0
  rw [zero_sub] at h
  apply le_trans _ h
  have a : ∀ U ∈ allowed L T, hits (opp 1) 1 S U = 0 := by
    intro U hu
    refine sum_eq_zero fun x _ => ?_
    have l : 0 ≤ readFace U (center x) := hu x 0 1 (by decide)
    have e : normTrace (opp 1) = -1 := rfl
    rw [e]
    split
    · rename_i hbad
      linarith [(abs_lt.mp hbad).2]
    · rfl
  unfold few wilsonExpect4 restrictedZ
  rw [div_eq_inv_mul,← integral_indicator allowed_meas]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (wilsonPartition4_pos L T b).le)
  have hi : Integrable (wilsonWeight4 b) (configHaar4 L T) :=
    (continuous_wilsonAction4 b).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine integral_mono (hi.indicator allowed_meas) ?_ ?_
  · have hm := measurableSet_le (hits_meas (opp 1) 1 S) (measurable_const (a:=(0:ℝ)))
    convert hi.indicator hm using 1
    funext U; simp [Set.indicator,ite_mul]
  · intro U
    by_cases h : U ∈ allowed L T
    · simp [Set.indicator_of_mem h,a U h]
    rw [Set.indicator_of_notMem h]
    apply mul_nonneg _ (exp_pos _).le
    dsimp only; split <;> norm_num


/-- The free-energy cost per time step diverges at every fixed physical
    spatial side at least one, uniformly in the length of the time circle. -/
theorem restriction_cost {D : ℕ → ℕ} (mono : StrictMono D) {b : ℕ → ℝ}
    (run : Tendsto (fun n => b n / log (D n:ℝ)) atTop (𝓝 slope)) :
    ∀ᶠ n in atTop, ∀ {L T : ℕ} [NeZero L] [NeZero T], D n ≤ L → 2 ≤ T →
      exp (1/50*log (D n:ℝ)) ≤
        (log (wilsonPartition4 L T (b n)) - log (restrictedZ L T (b n))) / T := by
  obtain ⟨B,m⟩ := menu zero_lt_one
  filter_upwards [mono.tendsto_atTop.eventually (eventually_ge_atTop 3),
    m.enough mono run concrete_exponent] with n hn h
  intro L T _ _ hL hT
  have pd : 0 < (D n:ℝ) := by exact_mod_cast (show 0 < D n by omega)
  have size : exp (3*log (D n:ℝ)) ≤ (L:ℝ)^3 := by
    rw [← Nat.cast_ofNat (n:=3),exp_natCast_mul,exp_log pd]
    exact_mod_cast Nat.pow_le_pow_left hL 3
  have h1 := exp_le_exp.mp (h.2 _ size)
  have p := wilsonPartition4_pos L T (b n)
  have q := restricted_pos L T (b n)
  have h2 := log_le_log (div_pos q p) (restricted_bound m (hn.trans hL) hT h.1)
  have vol : volume L T = (L:ℝ)^3*T := by
    simp [volume,Site4]; ring
  rw [log_div q.ne' p.ne',log_exp,vol] at h2
  have tp : 0 < (T:ℝ) := by positivity
  have h3 : exp (1/50*log (D n:ℝ)) ≤ (L:ℝ)^3 * exp (-(8*b n))/(42*B.card) :=
    by linarith only [h1,exp_pos (1/50*log (D n:ℝ))]
  rw [le_div_iff₀ tp]
  refine (mul_le_mul_of_nonneg_right h3 tp.le).trans ?_
  rw [div_mul_eq_mul_div, mul_right_comm ((L:ℝ)^3)]
  linarith only [h2]

theorem partition_ceiling (L T : ℕ) [NeZero L] [NeZero T] {b : ℝ} (hb : 0 ≤ b) :
    log (wilsonPartition4 L T b) ≤ 6*b*volume L T := by
  apply (log_le_iff_le_exp (wilsonPartition4_pos L T b)).mpr
  have hi : Integrable (wilsonWeight4 b) (configHaar4 L T) :=
    (continuous_wilsonAction4 b).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (U : Config4 L T) : wilsonWeight4 b U ≤ exp (6*b*volume L T) := by
    apply exp_le_exp.mpr
    have hh := (abs_le.mp (wilsonAction4_abs_le b U)).2
    rw [abs_of_nonneg hb,show plaqPairs4.card = 6 by decide] at hh
    push_cast at hh
    unfold volume
    linarith only [hh]
  simpa only [wilsonPartition4,integral_const,probReal_univ,one_smul] using
    integral_mono hi (integrable_const _) he

/-- The same divergent cost is subleading compared to the full bare
action scale β times the four-volume. No estimate of a mass follows. -/
theorem restriction_subleading {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, ∀ L T : ℕ, ∀ [NeZero L] [NeZero T],
      log (wilsonPartition4 L T b) - log (restrictedZ L T b) ≤ ε*b*volume L T := by
  let d := min (ε/12) (1/2)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have h1 : d ≤ 1/2 := min_le_right _ _
  have h2 : d ≤ ε/12 := min_le_left _ _
  obtain ⟨C,hm,hq,hc⟩ := small_cube hd
  filter_upwards [eventually_ge_atTop (0:ℝ),
    (tendsto_id.atTop_mul_const he).eventually
      (eventually_ge_atTop (-(8*log (su2Haar.real C))))] with b hb h
  intro L T _ _
  have hw : Integrable (wilsonWeight4 b) (configHaar4 L T) :=
    (continuous_wilsonAction4 b).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have sub : Set.univ.pi (fun _ => C) ⊆ allowed L T := by
    intro U hu x i j _
    apply le_trans (show 0 ≤ 1-d by linarith)
    exact hc (frame U (x,i,j)) (fun k => by fin_cases k <;> exact hu _ (Set.mem_univ _))
  have small := (cube_lower (L:=L) (T:=T) hm hq hc hb).trans
    (setIntegral_mono_set hw.integrableOn (Eventually.of_forall fun _ => (exp_pos _).le)
      (Eventually.of_forall fun _ hU => sub hU))
  have low := log_le_log (exp_pos _) small
  rw [log_exp] at low
  change _ ≤ log (restrictedZ L T b) at low
  change -(8*log (su2Haar.real C)) ≤ b*ε at h
  have e : 6*b - (4*log (su2Haar.real C)+6*b*(1-d)) ≤ ε*b := by
    linarith only [h,mul_le_mul_of_nonneg_left h2 hb]
  have v := le_trans zero_le_one (volume_ge L T)
  linarith only [partition_ceiling L T hb,low,mul_le_mul_of_nonneg_right e v]

end YMMassGap.Holonomy
