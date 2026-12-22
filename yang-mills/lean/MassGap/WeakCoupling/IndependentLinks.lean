module

public import MassGap.WeakCoupling.WeightedCertificate
public import MassGap.RouteAssembly.SU2SchwingerDyson

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly
open YMMassGap.MasterAssembly.SU2SchwingerDyson (qdot qnormSq qdot_sq_le qnormSq_nonneg qnormSq_su2)

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T]

def fieldStrength (G : Fin 4 → ℝ) : ℝ := √(qnormSq G)

def quarterTurn (a : Fin 3) (G : Fin 4 → ℝ) : Fin 4 → ℝ :=
  match a with
  | 0 => ![G 1, -G 0, -G 3, G 2]
  | 1 => ![G 2, G 3, -G 0, -G 1]
  | 2 => ![G 3, -G 2, G 1, -G 0]

def slack (G : Fin 4 → ℝ) (u : SU2) : ℝ := (1 - (fieldStrength G)⁻¹ * qdot u.1 G) / 2

lemma fieldStrength_nonneg (G : Fin 4 → ℝ) : 0 ≤ fieldStrength G := Real.sqrt_nonneg _

lemma fieldStrength_sq (G : Fin 4 → ℝ) : fieldStrength G ^ 2 = qnormSq G :=
  Real.sq_sqrt (qnormSq_nonneg G)

lemma fieldStrength_zero : fieldStrength 0 = 0 := by
  unfold fieldStrength qnormSq qdot
  simp

lemma fieldStrength_scale {b : ℝ} (hb : 0 ≤ b) (G : Fin 4 → ℝ) :
    fieldStrength (fun k => b * G k) = b * fieldStrength G := by
  have e : qnormSq (fun k => b * G k) = b ^ 2 * qnormSq G := by
    unfold qnormSq qdot; ring
  unfold fieldStrength
  rw [e, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]

lemma continuous_qdot (G : Fin 4 → ℝ) : Continuous fun u : SU2 => qdot u.1 G := by
  unfold qdot
  exact ((((continuous_su2_coord 0).mul continuous_const).add
    ((continuous_su2_coord 1).mul continuous_const)).add
      ((continuous_su2_coord 2).mul continuous_const)).add
        ((continuous_su2_coord 3).mul continuous_const)

lemma qdot_deriv (a : Fin 3) (G : Fin 4 → ℝ) :
    HasSU2LeftDeriv a (fun u => qdot u.1 G) fun u => qdot u.1 (quarterTurn a G) := by
  refine ⟨continuous_qdot G, continuous_qdot _, fun u t => ?_⟩
  have d := fun i => ((hasSU2LeftDeriv_coord a i).2.2 u t).mul_const (G i)
  refine ((((d 0).add (d 1)).add (d 2)).add (d 3)).congr_deriv ?_
  fin_cases a <;> simp [quarterTurn, qdot, su2CoordLeftDeriv] <;> ring

lemma quarterTurn_twice (a : Fin 3) (G u : Fin 4 → ℝ) :
    qdot u (quarterTurn a (quarterTurn a G)) = -qdot u G := by
  fin_cases a <;> simp [quarterTurn, qdot] <;> ring

lemma quarterTurn_swap {a b : Fin 3} (h : a ≠ b) (G u : Fin 4 → ℝ) :
    qdot u (quarterTurn a (quarterTurn b G)) = -qdot u (quarterTurn b (quarterTurn a G)) := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | (simp [quarterTurn, qdot]; ring)

lemma quarterTurn_square (u : SU2) (G : Fin 4 → ℝ) :
    ∑ a, qdot u.1 (quarterTurn a G) ^ 2 = fieldStrength G ^ 2 - qdot u.1 G ^ 2 := by
  have h := u.2
  rw [fieldStrength_sq, Fin.sum_univ_three]
  simp only [quarterTurn, qdot, qnormSq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination (G 0 * G 0 + G 1 * G 1 + G 2 * G 2 + G 3 * G 3) * h

lemma one_link_rate {k s : ℝ} (hk : 0 ≤ k) (hs : s ^ 2 ≤ k ^ 2) :
    1 / 2 + k / 5 ≤ 1 + s + 1 / 2 * (-(k⁻¹ / 2) * (k ^ 2 - s ^ 2) - 3 * ((1 - k⁻¹ * s) / 2) * s +
      (1 - k⁻¹ * s) / 2 * (k ^ 2 - s ^ 2) - ((1 - k⁻¹ * s) / 2) ^ 2 * (k ^ 2 - s ^ 2)) := by
  rcases hk.eq_or_lt with zero | pos
  · subst zero
    have : s = 0 := by nlinarith
    subst this
    norm_num
  · obtain ⟨x, hx⟩ : ∃ x, x = k⁻¹ * s := ⟨_, rfl⟩
    have e : s = k * x := by rw [hx]; field_simp
    have inv : k⁻¹ * k = 1 := inv_mul_cancel₀ pos.ne'
    rw [← hx, e]
    have gap : 1 + k * x + 1 / 2 * (-(k⁻¹ / 2) * (k ^ 2 - (k * x) ^ 2) -
        3 * ((1 - x) / 2) * (k * x) + (1 - x) / 2 * (k ^ 2 - (k * x) ^ 2) -
          ((1 - x) / 2) ^ 2 * (k ^ 2 - (k * x) ^ 2)) - (1 / 2 + k / 5) =
        (k * (1 - x ^ 2) / 2 - 1) ^ 2 / 2 + k * ((x + 1 / 4) ^ 2 / 2 + 3 / 160) := by
      linear_combination -(k * (1 - x ^ 2) / 4) * inv
    have low : 0 ≤ (k * (1 - x ^ 2) / 2 - 1) ^ 2 / 2 + k * ((x + 1 / 4) ^ 2 / 2 + 3 / 160) := by
      positivity
    linarith

def fieldEnergy (I : Finset (Link4 L T)) (G : Link4 L T → Fin 4 → ℝ) (U : Config4 L T) : ℝ :=
  -∑ e ∈ I, qdot (U e).1 (G e)

lemma fieldEnergy_smooth (G : Link4 L T → Fin 4 → ℝ) :
    Smooth 4 (fieldEnergy (L := L) (T := T) Finset.univ G) := by
  have mem : (-∑ e, ∑ k, G e k • coordinate e k : C(Config4 L T, ℝ)) ∈ polynomials L T 1 := by
    unfold polynomials
    rw [pow_one]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun e _ => Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (coordinate_mem e k))
  have s := smooth_polynomial 4 mem
  have same : ⇑(-∑ e, ∑ k, G e k • coordinate e k : C(Config4 L T, ℝ)) =
      fieldEnergy Finset.univ G := by
    funext U
    simp only [FunLike.coe_neg, Pi.neg_apply, sum_apply, fieldEnergy, Fin.sum_univ_four, qdot]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun e _ => ?_)
    change G e 0 * (U e).1 0 + G e 1 * (U e).1 1 + G e 2 * (U e).1 2 + G e 3 * (U e).1 3 = _
    ring
  rwa [same] at s

def fieldAction (G : Link4 L T → Fin 4 → ℝ) : SmoothAction L T :=
  actionOf (fieldEnergy Finset.univ G) (fieldEnergy_smooth G)

lemma fieldAction_S (G : Link4 L T → Fin 4 → ℝ) : (fieldAction G).S = fieldEnergy Finset.univ G :=
  actionOf_S _

lemma fieldAction_D1 (G : Link4 L T → Fin 4 → ℝ) (i : Direction L T) :
    (fieldAction G).D1 i = fun U => -qdot (U i.1).1 (quarterTurn i.2 (G i.1)) := by
  have d := (fieldAction G).h1 i
  rw [fieldAction_S] at d
  have each : ∀ e : Link4 L T, HasLinkLeftDeriv i.1 i.2 (fun U : Config4 L T => qdot (U e).1 (G e))
      fun U => if e = i.1 then qdot (U e).1 (quarterTurn i.2 (G e)) else 0 := by
    intro e
    by_cases h : e = i.1
    · simp only [h, ite_true]
      exact link_lift (qdot_deriv i.2 (G i.1))
    · simp only [h, ite_false]
      exact link_far (continuous_qdot (G e)) h
  have c := link_scale (-1) (link_sum Finset.univ each)
  have same : (fun U : Config4 L T => -1 * ∑ e, qdot (U e).1 (G e)) = fieldEnergy Finset.univ G :=
    funext fun U => neg_one_mul _
  rw [same] at c
  rw [link_unique d c]
  funext U
  rw [Finset.sum_ite_eq' Finset.univ i.1 fun e => qdot (U e).1 (quarterTurn i.2 (G e)),
    ite_eq_left (Finset.mem_univ _), neg_one_mul]

lemma fieldAction_D2 (G : Link4 L T → Fin 4 → ℝ) (i j : Direction L T) (U : Config4 L T) :
    (fieldAction G).D2 i j U = if j.1 = i.1 then
      -qdot (U j.1).1 (quarterTurn i.2 (quarterTurn j.2 (G j.1))) else 0 := by
  have d := (fieldAction G).h2 i j
  rw [fieldAction_D1, show (fun U : Config4 L T => -qdot (U j.1).1 (quarterTurn j.2 (G j.1))) =
    fun U => -1 * qdot (U j.1).1 (quarterTurn j.2 (G j.1)) from funext fun U => (neg_one_mul _).symm] at d
  by_cases h : j.1 = i.1
  · rw [h] at d
    rw [ite_eq_left h, h, congrFun (link_unique d (link_scale (-1)
      (link_lift (qdot_deriv i.2 (quarterTurn j.2 (G i.1)))))) U, neg_one_mul]
  · rw [ite_eq_right h, congrFun (link_unique d (link_scale (-1)
      (link_far (continuous_qdot (quarterTurn j.2 (G j.1))) h))) U, mul_zero]

lemma fieldAction_bend (G : Link4 L T → Fin 4 → ℝ) (U : Config4 L T) (j k : Direction L T) :
    (fieldAction G).bend U j k = if j = k then qdot (U j.1).1 (G j.1) else 0 := by
  unfold SmoothAction.bend
  rw [fieldAction_D2, fieldAction_D2]
  obtain ⟨e, a⟩ := j
  obtain ⟨e', b⟩ := k
  by_cases h : e = e'
  · subst h
    by_cases h' : a = b
    · subst h'
      simp only [ite_true, quarterTurn_twice]
      ring
    · have ne : ((e, a) : Direction L T) ≠ (e, b) := fun q => h' (Prod.ext_iff.mp q).2
      simp only [ite_true, ite_eq_right ne]
      rw [quarterTurn_swap h']
      ring
  · have ne : ((e, a) : Direction L T) ≠ (e', b) := fun q => h (Prod.ext_iff.mp q).1
    simp only [ite_eq_right h, ite_eq_right (Ne.symm h), ite_eq_right ne]
    norm_num

lemma fieldAction_stiffness (G : Link4 L T → Fin 4 → ℝ) (U : Config4 L T) (v : Direction L T → ℝ) :
    (fieldAction G).stiffness U v = ∑ j, qdot (U j.1).1 (G j.1) * v j ^ 2 := by
  unfold SmoothAction.stiffness
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [fieldAction_bend, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

def linkDrift (G : Link4 L T → Fin 4 → ℝ) (j i : Direction L T) (U : Config4 L T) : ℝ :=
  if i.1 = j.1 then slack (G i.1) (U i.1) * qdot (U i.1).1 (quarterTurn i.2 (G i.1)) else 0

def linkDriftSlope (G : Link4 L T → Fin 4 → ℝ) (j i : Direction L T) (U : Config4 L T) : ℝ :=
  if i.1 = j.1 then -((fieldStrength (G i.1))⁻¹ / 2) * qdot (U i.1).1 (quarterTurn i.2 (G i.1)) ^ 2 -
    slack (G i.1) (U i.1) * qdot (U i.1).1 (G i.1) else 0

lemma linkDrift_deriv (G : Link4 L T → Fin 4 → ℝ) (j i : Direction L T) :
    HasLinkLeftDeriv i.1 i.2 (linkDrift G j i) (linkDriftSlope G j i) := by
  unfold linkDrift linkDriftSlope
  by_cases h : i.1 = j.1
  · simp only [ite_eq_left h]
    have p := link_lift (e := i.1) (L := L) (T := T) (qdot_deriv i.2 (G i.1))
    have q := link_lift (e := i.1) (L := L) (T := T) (qdot_deriv i.2 (quarterTurn i.2 (G i.1)))
    have w := link_mul (link_add (link_const (e := i.1) (a := i.2) (1 / 2 : ℝ))
      (link_scale (-((fieldStrength (G i.1))⁻¹ / 2)) p)) q
    convert w using 1
    · funext U
      unfold slack; ring
    · funext U
      rw [quarterTurn_twice]
      unfold slack; ring
  · simp only [ite_eq_right h]
    exact link_const 0

lemma linkDrift_escape (G : Link4 L T → Fin 4 → ℝ) (j : Direction L T) (U : Config4 L T) :
    escape (fieldAction G) (linkDrift G j) (linkDriftSlope G j) U =
      -((fieldStrength (G j.1))⁻¹ / 2) * (fieldStrength (G j.1) ^ 2 - qdot (U j.1).1 (G j.1) ^ 2) -
        3 * slack (G j.1) (U j.1) * qdot (U j.1).1 (G j.1) +
          slack (G j.1) (U j.1) * (fieldStrength (G j.1) ^ 2 - qdot (U j.1).1 (G j.1) ^ 2) -
            slack (G j.1) (U j.1) ^ 2 *
              (fieldStrength (G j.1) ^ 2 - qdot (U j.1).1 (G j.1) ^ 2) := by
  unfold escape
  rw [sum_on_link j.1 _ fun i h => by
    unfold linkDrift linkDriftSlope
    rw [ite_eq_right h, ite_eq_right h]; ring]
  rw [← quarterTurn_square]
  simp only [linkDrift, linkDriftSlope, ite_true, fieldAction_D1, Fin.sum_univ_three]
  ring

theorem field_gap (G : Link4 L T → Fin 4 → ℝ) {ρ : Link4 L T → ℝ} (hρ : ∀ e, 0 < ρ e)
    (rate : ∀ e, ρ e ≤ 1 / 2 + fieldStrength (G e) / 5 ∨ G e = 0 ∧ ρ e ≤ 1)
    {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) :
    ∫ U, (F U - (∫ V, F V * Real.exp (-fieldEnergy Finset.univ G V) ∂configHaar4 L T) /
        ∫ V, Real.exp (-fieldEnergy Finset.univ G V) ∂configHaar4 L T) ^ 2 *
          Real.exp (-fieldEnergy Finset.univ G U) ∂configHaar4 L T ≤
      ∫ U, (∑ e, ∑ a, 1 / ρ e * XF e a U ^ 2) * Real.exp (-fieldEnergy Finset.univ G U)
        ∂configHaar4 L T := by
  have h := weighted_certificate_gap (fieldAction G) (δ := 1 / 2) (by norm_num) (by norm_num)
    (ρ := fun j => ρ j.1) (fun j => hρ j.1) (linkDrift_deriv G) (fun U v => ?_) hF
  · rwa [fieldAction_S] at h
  · rw [fieldAction_stiffness, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [linkDrift_escape]
    have cs : qdot (U j.1).1 (G j.1) ^ 2 ≤ fieldStrength (G j.1) ^ 2 := by
      have := qdot_sq_le (U j.1).1 (G j.1)
      rwa [qnormSq_su2, one_mul, ← fieldStrength_sq] at this
    rcases rate j.1 with low | ⟨none, low⟩
    · have r := one_link_rate (fieldStrength_nonneg (G j.1)) cs
      unfold slack
      linarith
    · rw [none, fieldStrength_zero]
      have z : qdot (U j.1).1 0 = 0 := by unfold qdot; simp
      rw [z]
      norm_num
      exact low

def linkRate (I : Finset (Link4 L T)) (G : Link4 L T → Fin 4 → ℝ) (e : Link4 L T) : ℝ :=
  if e ∈ I then 1 / 2 + fieldStrength (G e) / 5 else 1

lemma linkRate_pos (I : Finset (Link4 L T)) (G : Link4 L T → Fin 4 → ℝ) (e : Link4 L T) :
    0 < linkRate I G e := by
  have := fieldStrength_nonneg (G e)
  unfold linkRate
  split_ifs <;> positivity

lemma fieldEnergy_extend (I : Finset (Link4 L T)) (G : Link4 L T → Fin 4 → ℝ) :
    fieldEnergy Finset.univ (fun e => if e ∈ I then G e else 0) = fieldEnergy I G := by
  funext U
  unfold fieldEnergy
  refine congrArg Neg.neg ?_
  rw [← Finset.sum_subset (Finset.subset_univ I) fun e _ h => by
    dsimp only
    rw [ite_eq_right h]; unfold qdot; simp]
  exact Finset.sum_congr rfl fun e h => by dsimp only; rw [ite_eq_left h]

theorem independent_links_gap (I : Finset (Link4 L T)) (G : Link4 L T → Fin 4 → ℝ)
    {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) :
    ∫ U, (F U - (∫ V, F V * Real.exp (-fieldEnergy I G V) ∂configHaar4 L T) /
        ∫ V, Real.exp (-fieldEnergy I G V) ∂configHaar4 L T) ^ 2 *
          Real.exp (-fieldEnergy I G U) ∂configHaar4 L T ≤
      ∫ U, (∑ e, ∑ a, 1 / linkRate I G e * XF e a U ^ 2) * Real.exp (-fieldEnergy I G U)
        ∂configHaar4 L T := by
  rw [← fieldEnergy_extend I G]
  refine field_gap _ (linkRate_pos I G) (fun e => ?_) hF
  unfold linkRate
  by_cases h : e ∈ I
  · left
    rw [ite_eq_left h, ite_eq_left h]
  · right
    rw [ite_eq_right h, ite_eq_right h]
    exact ⟨rfl, le_rfl⟩

lemma continuous_fieldEnergy (I : Finset (Link4 L T)) (G : Link4 L T → Fin 4 → ℝ) :
    Continuous (fieldEnergy I G) := by
  unfold fieldEnergy
  exact (continuous_finsetSum _ fun e _ => (continuous_qdot (G e)).comp (continuous_apply e)).neg

theorem independent_links_gap_of_rate (I : Finset (Link4 L T)) (G : Link4 L T → Fin 4 → ℝ)
    {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) {κ : ℝ} (hκ : 0 < κ)
    (rate : ∀ e, κ ≤ linkRate I G e ∨ ∀ a U, XF e a U = 0) :
    ∫ U, (F U - (∫ V, F V * Real.exp (-fieldEnergy I G V) ∂configHaar4 L T) /
        ∫ V, Real.exp (-fieldEnergy I G V) ∂configHaar4 L T) ^ 2 *
          Real.exp (-fieldEnergy I G U) ∂configHaar4 L T ≤
      1 / κ * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-fieldEnergy I G U) ∂configHaar4 L T := by
  have cw : Continuous fun U => Real.exp (-fieldEnergy I G U) :=
    Real.continuous_exp.comp (continuous_fieldEnergy I G).neg
  refine (independent_links_gap I G hF).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (integrable_of_continuous ((continuous_finsetSum _ fun e _ =>
      continuous_finsetSum _ fun a _ => continuous_const.mul ((hF e a).2.1.pow 2)).mul cw))
    (integrable_of_continuous (continuous_const.mul ((continuous_finsetSum _ fun e _ =>
      continuous_finsetSum _ fun a _ => (hF e a).2.1.pow 2).mul cw))) fun U => ?_
  dsimp only
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rcases rate e with h | h
  · exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hκ h) (sq_nonneg _)
  · rw [h a U]
    norm_num

theorem independent_links_uniform_gap (I : Finset (Link4 L T)) (G : Link4 L T → Fin 4 → ℝ)
    {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) :
    ∫ U, (F U - (∫ V, F V * Real.exp (-fieldEnergy I G V) ∂configHaar4 L T) /
        ∫ V, Real.exp (-fieldEnergy I G V) ∂configHaar4 L T) ^ 2 *
          Real.exp (-fieldEnergy I G U) ∂configHaar4 L T ≤
      2 * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-fieldEnergy I G U) ∂configHaar4 L T := by
  have h := independent_links_gap_of_rate I G hF (κ := 1 / 2) (by norm_num) fun e => Or.inl (by
    have := fieldStrength_nonneg (G e)
    unfold linkRate
    split_ifs <;> linarith)
  rwa [one_div_one_div] at h

theorem independent_links_strong_gap (I : Finset (Link4 L T)) (G : Link4 L T → Fin 4 → ℝ) {g : ℝ}
    (hg : 0 ≤ g) (strong : ∀ e ∈ I, g ≤ fieldStrength (G e))
    {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) :
    ∫ U, (F U - (∫ V, F V * Real.exp (-fieldEnergy I G V) ∂configHaar4 L T) /
        ∫ V, Real.exp (-fieldEnergy I G V) ∂configHaar4 L T) ^ 2 *
          Real.exp (-fieldEnergy I G U) ∂configHaar4 L T ≤
      1 / min 1 (1 / 2 + g / 5) * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) *
        Real.exp (-fieldEnergy I G U) ∂configHaar4 L T := by
  refine independent_links_gap_of_rate I G hF (lt_min one_pos (by positivity)) fun e => Or.inl ?_
  unfold linkRate
  split_ifs with h
  · exact (min_le_right _ _).trans (by linarith [strong e h])
  · exact min_le_left _ _

theorem independent_links_inner_gap (I : Finset (Link4 L T)) (G : Link4 L T → Fin 4 → ℝ) {g : ℝ}
    (hg : 0 ≤ g) (strong : ∀ e ∈ I, g ≤ fieldStrength (G e))
    {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) (inner : ∀ e ∉ I, ∀ a U, XF e a U = 0) :
    ∫ U, (F U - (∫ V, F V * Real.exp (-fieldEnergy I G V) ∂configHaar4 L T) /
        ∫ V, Real.exp (-fieldEnergy I G V) ∂configHaar4 L T) ^ 2 *
          Real.exp (-fieldEnergy I G U) ∂configHaar4 L T ≤
      1 / (1 / 2 + g / 5) * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) *
        Real.exp (-fieldEnergy I G U) ∂configHaar4 L T := by
  refine independent_links_gap_of_rate I G hF (by positivity) fun e => ?_
  by_cases h : e ∈ I
  · left
    unfold linkRate
    rw [ite_eq_left h]
    linarith [strong e h]
  · exact Or.inr (inner e h)

end YMMassGap.WeakCoupling
