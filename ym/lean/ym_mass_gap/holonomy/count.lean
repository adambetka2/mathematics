module

public import ym_mass_gap.holonomy.energy

/-! A lower-tail bound for the number of hits. The other links can be
arbitrarily correlated. The only change of variables used is Haar translation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real YMMassGap.SU2 Finset MeasureTheory
namespace YMMassGap.Holonomy

variable {L T : ℕ} [NeZero L] [NeZero T]
variable (y : SU2) (ε : ℝ) (s : Finset (Site4 L T))

def hits (U : Config4 L T) : ℝ := ∑ x ∈ s,
  if |readFace U (center x) - normTrace y| < ε then 1 else 0

def penalty (U : Config4 L T) : ℝ := exp (-hits y ε s U)

theorem hits_meas : Measurable (hits y ε s) := by
  refine Finset.measurable_fun_sum _ fun x _ => ?_
  have c : Continuous (fun U : Config4 L T => readFace U (center x)) :=
    continuous_normTrace.comp (continuous_plaquetteHol4 x 0 1)
  exact Measurable.ite (measurableSet_lt
    (c.sub (continuous_const (y:=normTrace y))).abs.measurable measurable_const) measurable_const measurable_const

theorem hits_nn (U : Config4 L T) : 0 ≤ hits y ε s U :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem penalty_le (U : Config4 L T) : penalty y ε s U ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (hits_nn y ε s U))

theorem penalty_mono {t : Finset (Site4 L T)} (ht : t ⊆ s) (U : Config4 L T) :
    penalty y ε s U ≤ penalty y ε t U := by
  apply exp_le_exp.mpr
  apply neg_le_neg
  exact sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by split <;> norm_num)

theorem penalty_remove (x : Site4 L T) (r : Frame) (U : Config4 L T) :
    penalty y ε (remove x s) (paint x r*U) = penalty y ε (remove x s) U := by
  unfold penalty hits
  congr 2
  refine sum_congr rfl fun z hz => ?_
  have hp : (center z).2 ∈ plaqPairs4 := by
    change ((0,1) : Fin 4 × Fin 4) ∈ plaqPairs4; decide
  rw [read_outside r U hp (mem_filter.mp hz).2]

theorem penalty_hit {x : Site4 L T} (hx : x ∈ s) (U : Config4 L T)
    (h : |readFace U (center x) - normTrace y| < ε) :
    2 * penalty y ε s U ≤ penalty y ε (remove x s) U := by
  have hn : x ∉ remove x s := by simp [remove,patch]
  have sub : insert x (remove x s) ⊆ s := insert_subset hx (filter_subset _ _)
  have he : hits y ε (insert x (remove x s)) U = 1+hits y ε (remove x s) U := by
    rw [hits,sum_insert hn,ite_eq_left h]; rfl
  refine (mul_le_mul_of_nonneg_left (penalty_mono y ε s sub U) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  unfold penalty
  rw [he]
  have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  apply (mul_le_mul_of_nonneg_right h2 (exp_pos _).le).trans
  rw [← exp_add]; exact exp_le_exp.mpr (by linarith)

variable (β : ℝ)

def tilted (U : Config4 L T) := penalty y ε s U * wilsonWeight4 β U


/-- A measurement unchanged by modifying the four links at any chosen square. -/
def Exterior (F : Config4 L T → ℝ) : Prop :=
  ∀ x ∈ s, ∀ (r : Frame) (U : Config4 L T), F (paint x r*U) = F U

/-- Integrability only against the actual Wilson weight is needed. -/
def Test (F : Config4 L T → ℝ) : Prop :=
  (∀ U, 0 ≤ F U) ∧ Integrable (fun U => F U * wilsonWeight4 β U) (configHaar4 L T)

theorem one_test : Test (L:=L) (T:=T) β (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one, ?_⟩
  simp only [one_mul]
  exact (continuous_wilsonAction4 β).rexp.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem Test.int {b : ℝ} {F : Config4 L T → ℝ} (hf : Test b F) :
    Integrable (fun U => F U * tilted y ε s b U) (configHaar4 L T) := by
  have e : (fun U => F U * tilted y ε s b U) = fun U =>
      penalty y ε s U * (F U * wilsonWeight4 b U) := by funext U; unfold tilted; ring
  rw [e]
  refine hf.2.mono' (((hits_meas y ε s).neg.exp.aestronglyMeasurable).mul
    hf.2.aestronglyMeasurable) (Filter.Eventually.of_forall fun U => ?_)
  have wp := mul_nonneg (hf.1 U) (show 0 ≤ wilsonWeight4 b U from (exp_pos _).le)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (show 0 ≤ penalty y ε s U from (exp_pos _).le) wp)]
  exact mul_le_of_le_one_left wp (penalty_le y ε s U)

theorem change_haar (x : Site4 L T) (r : Frame) (F : Config4 L T → ℝ) :
    ∫ U, F (paint x r * U) ∂configHaar4 L T = ∫ U, F U ∂configHaar4 L T := by
  have e (U : Config4 L T) : piMulEquiv (paint x r) 1 U = paint x r * U := by
    funext j
    change paint x r j * U j * 1 = _
    rw [mul_one,Pi.mul_apply]
  simp_rw [← e]
  exact (measurePreserving_piHaar_mul _ _).integral_comp' F

theorem int_shift (x : Site4 L T) (r : Frame) {F : Config4 L T → ℝ}
    (hi : Integrable F (configHaar4 L T)) :
    Integrable (fun U => F (paint x r * U)) (configHaar4 L T) := by
  have e (U : Config4 L T) : piMulEquiv (paint x r) 1 U = paint x r * U := by
    funext j
    change paint x r j * U j * 1 = _
    rw [mul_one,Pi.mul_apply]
  simp_rw [← e]
  exact (measurePreserving_piHaar_mul (paint x r) 1).integrable_comp_of_integrable hi


theorem price_weight {b : ℝ} (hb : 0 ≤ b) (U V : Config4 L T)
    (h : wilsonAction4 1 U - 8 ≤ wilsonAction4 1 V) :
    exp (-(8*b)) * wilsonWeight4 b U ≤ wilsonWeight4 b V := by
  have e (Z : Config4 L T) : wilsonWeight4 b Z = exp (b*wilsonAction4 1 Z) := by
    simp [wilsonWeight4,wilsonAction4]
  rw [e,e,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h hb]

theorem Menu.local_loss {ε : ℝ} {B : Finset Frame} (m : Menu ε B)
    (hL : 3 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b)
    {x : Site4 L T} (hx : x ∈ s) (U : Config4 L T) :
    exp (-(8*b)) * tilted y ε (remove x s) b U ≤
      ∑ r ∈ B, 2 * (tilted y ε (remove x s) b (paint x r*U) - tilted y ε s b (paint x r*U)) := by
  obtain ⟨r,hr,hit,low⟩ := m.change hL hT x U y
  have pp : 0 ≤ penalty y ε (remove x s) U := (exp_pos _).le
  have wp (V : Config4 L T) : 0 ≤ wilsonWeight4 b V := (exp_pos _).le
  refine le_trans ?_ (single_le_sum (f:=fun k =>
    2 * (tilted y ε (remove x s) b (paint x k*U) - tilted y ε s b (paint x k*U))) ?_ hr)
  · have hh := penalty_hit y ε s hx (paint x r*U) hit
    rw [penalty_remove] at hh
    unfold tilted
    rw [penalty_remove]
    linarith only [mul_le_mul_of_nonneg_right hh (wp (paint x r*U)),
      mul_le_mul_of_nonneg_left (price_weight hb _ _ low) pp]
  · intro k _
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (penalty_mono y ε s (show remove x s ⊆ s from filter_subset _ _) _) (wp _)))

theorem Menu.card_pos {δ : ℝ} {B : Finset Frame} (m : Menu δ B) :
    0 < (B.card:ℝ) := by
  obtain ⟨r,hr,_⟩ := m 1 1
  exact_mod_cast Finset.card_pos.mpr (show B.Nonempty from ⟨r,hr⟩)

def average (F : Config4 L T → ℝ) :=
  wilsonExpect4 L T β (fun U => F U * penalty y ε s U)

theorem average_nn {b : ℝ} {F : Config4 L T → ℝ} (hf : Test b F) : 0 ≤ average y ε s b F :=
  mul_nonneg (inv_nonneg.mpr (wilsonPartition4_pos L T b).le)
    (integral_nonneg (fun U => mul_nonneg (mul_nonneg (hf.1 U) (exp_pos _).le) (exp_pos _).le))

theorem Menu.step {δ : ℝ} {B : Finset Frame} (m : Menu δ B)
    (hL : 3 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b)
    {x : Site4 L T} (hx : x ∈ s) {F : Config4 L T → ℝ} (hf : Test b F) (ext : Exterior s F) :
    average y δ s b F ≤ (1-exp (-(8*b))/(2*B.card)) * average y δ (remove x s) b F := by
  let t := remove x s
  let W := fun U => F U * tilted y δ t b U
  let V := fun U => F U * tilted y δ s b U
  let μ := configHaar4 L T
  have iw : Integrable W μ := hf.int y δ t
  have iv : Integrable V μ := hf.int y δ s
  have is (r : Frame) : Integrable (fun U => 2 * (W (paint x r*U) - V (paint x r*U))) μ :=
    ((int_shift x r iw).sub (int_shift x r iv)).const_mul _
  have h : ∫ U, exp (-(8*b)) * W U ∂μ ≤
      ∫ U, ∑ r ∈ B, 2 * (W (paint x r*U) - V (paint x r*U)) ∂μ :=
    integral_mono (iw.const_mul _) (integrable_finsetSum _ (fun r _ => is r))
      (fun U => by
        have sub := mul_le_mul_of_nonneg_left (m.local_loss y s hL hT hb hx U) (hf.1 U)
        rw [mul_left_comm,Finset.mul_sum] at sub
        apply sub.trans
        refine sum_le_sum fun r _ => le_of_eq ?_
        dsimp only [W,V]
        rw [ext x hx r U]; unfold t; ring)
  rw [integral_const_mul,integral_finsetSum _ (fun r _ => is r)] at h
  have e (r : Frame) : ∫ U, 2 * (W (paint x r*U) - V (paint x r*U)) ∂μ =
      2 * (∫ U, W U ∂μ - ∫ U, V U ∂μ) := by
    rw [integral_const_mul,integral_sub (int_shift x r iw) (int_shift x r iv),
        change_haar,change_haar]
  simp only [e,sum_const,nsmul_eq_mul] at h
  have p := m.card_pos
  unfold average wilsonExpect4
  simp only [mul_assoc]
  change _⁻¹ * (∫ U, V U ∂μ) ≤ _ * (_⁻¹ * (∫ U, W U ∂μ))
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (wilsonPartition4_pos L T b).le)
  field_simp
  linarith only [h]

end YMMassGap.Holonomy
