module

public import MassGap.WeakCoupling.BoxPlacement

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T]

def freeLinks : Finset (Link4 8 1) :=
  Finset.univ.filter fun e => e.2 ∈ spaceAxes ∧ Within e.1

def freeSpace : Finset (Direction 8 1) := freeLinks ×ˢ Finset.univ

def SliceResting (δ c₀ : ℝ) : Prop :=
  ∀ U : Config4 8 1, (∀ i ∈ freeSpace, (sliceAction 8 1).D1 i U = 0) →
    ∃ P : Direction 8 1 → Direction 8 1 → ℝ, (∀ i ∈ freeSpace, ∀ k ∈ freeSpace, P i k = P k i) ∧
      (∀ i ∈ freeSpace, ∀ k ∈ freeSpace, ∑ m ∈ freeSpace, P i m * P m k = P i k) ∧
      ∀ v : Direction 8 1 → ℝ, c₀ * ∑ e ∈ cubeLinks, ∑ a, v (e, a) ^ 2 ≤
        ∑ e ∈ cubeLinks, 2 * SU2.normTrace (U e) * ∑ a, v (e, a) ^ 2 +
          2 * ∑ q ∈ cubeFaces, (plaquetteAction q.1 q.2).stiffness U v +
          δ * (∑ e ∈ cubeLinks, ∑ a, v (e, a) ^ 2) *
            -∑ i ∈ freeSpace, ∑ k ∈ freeSpace, P i k * (sliceAction 8 1).D2 i k U

lemma mem_freeLinks {e : Link4 8 1} : e ∈ freeLinks ↔ e.2 ∈ spaceAxes ∧ Within e.1 := by
  unfold freeLinks
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

attribute [local irreducible] cubeLinks cubeFaces freeLinks

def clock : Link4 8 1 := (centre, 3)

def clockSpan : Finset (Direction 8 1) := {clock} ×ˢ Finset.univ

lemma mem_freeSpace {i : Direction 8 1} : i ∈ freeSpace ↔ i.1 ∈ freeLinks := by
  unfold freeSpace
  simp only [Finset.mem_product, Finset.mem_univ, and_true]

lemma mem_clockSpan {i : Direction 8 1} : i ∈ clockSpan ↔ i.1 = clock := by
  unfold clockSpan
  simp only [Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_singleton]

lemma clock_apart : Disjoint freeSpace clockSpan := by
  rw [Finset.disjoint_left]
  intro i h k
  have a := (mem_freeLinks.mp (mem_freeSpace.mp h)).1
  rw [mem_clockSpan.mp k] at a
  exact axis_ne a rfl

lemma clock_outside : clock ∉ cubeLinks := fun h => axis_ne (mem_cubeLinks.mp h).1 rfl

lemma join_projector {α : Type*} [DecidableEq α] {A B : Finset α} (apart : Disjoint A B)
    {Q : α → α → ℝ} {σ : ℝ} (hσ : σ * σ = σ) (symm : ∀ i ∈ A, ∀ k ∈ A, Q i k = Q k i)
    (idem : ∀ i ∈ A, ∀ k ∈ A, ∑ m ∈ A, Q i m * Q m k = Q i k) :
    ∃ P : α → α → ℝ, (∀ i ∈ A ∪ B, ∀ k ∈ A ∪ B, P i k = P k i) ∧
      (∀ i ∈ A ∪ B, ∀ k ∈ A ∪ B, ∑ m ∈ A ∪ B, P i m * P m k = P i k) ∧
      ∀ D : α → α → ℝ, ∑ i ∈ A ∪ B, ∑ k ∈ A ∪ B, P i k * D i k =
        ∑ i ∈ A, ∑ k ∈ A, Q i k * D i k + σ * ∑ i ∈ B, D i i := by
  have out : ∀ i ∈ A, i ∉ B := fun i h k => Finset.disjoint_left.mp apart h k
  let P : α → α → ℝ := fun i k => if i ∈ B ∨ k ∈ B then (if i = k then σ else 0) else Q i k
  have aa : ∀ i ∈ A, ∀ k ∈ A, P i k = Q i k := fun i hi k hk =>
    ite_eq_right (not_or.mpr ⟨out i hi, out k hk⟩)
  have ab : ∀ i ∈ A, ∀ k ∈ B, P i k = 0 := fun i hi k hk =>
    (ite_eq_left (Or.inr hk)).trans (ite_eq_right fun e : i = k => out i hi (e.symm ▸ hk))
  have ba : ∀ i ∈ B, ∀ k ∈ A, P i k = 0 := fun i hi k hk =>
    (ite_eq_left (Or.inl hi)).trans (ite_eq_right fun e : i = k => out k hk (e ▸ hi))
  have bb : ∀ i ∈ B, ∀ k, P i k = if i = k then σ else 0 := fun i hi k => ite_eq_left (Or.inl hi)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro i hi k hk
    rcases Finset.mem_union.mp hi with hi | hi <;> rcases Finset.mem_union.mp hk with hk | hk
    · rw [aa i hi k hk, aa k hk i hi, symm i hi k hk]
    · rw [ab i hi k hk, ba k hk i hi]
    · rw [ba i hi k hk, ab k hk i hi]
    · rw [bb i hi, bb k hk]
      by_cases e : i = k
      · rw [ite_eq_left e, ite_eq_left e.symm]
      · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
  · intro i hi k hk
    rw [Finset.sum_union apart]
    rcases Finset.mem_union.mp hi with hi | hi <;> rcases Finset.mem_union.mp hk with hk | hk
    · rw [aa i hi k hk, ← idem i hi k hk, Finset.sum_eq_zero (s := B) fun m hm => by
        rw [ab i hi m hm, zero_mul], add_zero]
      exact Finset.sum_congr rfl fun m hm => by rw [aa i hi m hm, aa m hm k hk]
    · rw [ab i hi k hk, Finset.sum_eq_zero fun m hm => by rw [ab m hm k hk, mul_zero],
        Finset.sum_eq_zero fun m hm => by rw [ab i hi m hm, zero_mul], add_zero]
    · rw [ba i hi k hk, Finset.sum_eq_zero fun m hm => by rw [ba i hi m hm, zero_mul],
        Finset.sum_eq_zero fun m hm => by rw [ba m hm k hk, mul_zero], add_zero]
    · rw [Finset.sum_eq_zero fun m hm => by rw [ba i hi m hm, zero_mul], zero_add,
        Finset.sum_eq_single i, bb i hi i, bb i hi k, ite_eq_left rfl]
      · by_cases e : i = k
        · rw [ite_eq_left e, hσ]
        · rw [ite_eq_right e, mul_zero]
      · exact fun m _ ne => by rw [bb i hi m, ite_eq_right (Ne.symm ne), zero_mul]
      · exact fun h => absurd hi h
  · intro D
    rw [Finset.sum_union apart]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_union apart, Finset.sum_eq_zero (s := B) fun m hm => by
        rw [ab i hi m hm, zero_mul], add_zero]
      exact Finset.sum_congr rfl fun k hk => by rw [aa i hi k hk]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_eq_single i, bb i hi i, ite_eq_left rfl]
      · exact fun m _ ne => by rw [bb i hi m, ite_eq_right (Ne.symm ne), zero_mul]
      · exact fun h => absurd (Finset.mem_union_right A hi) h

lemma face_links {q : Site4 8 1 × (Fin 4 × Fin 4)} (h : q ∈ cubeFaces) :
    links q.1 q.2 ⊆ cubeLinks := by
  obtain ⟨hp, h0, h1, h2⟩ := mem_cubeFaces.mp h
  have ax := pair_axes hp
  have corner : InCube (stepSite4 (stepSite4 q.1 q.2.1) q.2.2) := by
    obtain ⟨x, p⟩ := q
    simp only [spacePairs, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨h1.1, h2.2.1, h0.2.2⟩
    · exact ⟨h1.1, h0.2.1, h2.2.2⟩
    · exact ⟨h0.1, h1.2.1, h2.2.2⟩
  intro e he
  simp only [links, Finset.mem_insert, Finset.mem_singleton] at he
  rw [mem_cubeLinks]
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨ax.1, h0, h1⟩
  · exact ⟨ax.2, h1, corner⟩
  · exact ⟨ax.1, h2, by rw [stepSite4_comm]; exact corner⟩
  · exact ⟨ax.2, h0, h2⟩

lemma box_free {e : Link4 8 1} (h : e ∉ cubeLinks) (k : e ≠ clock) : FreeOf e boxAction.S := by
  intro U g
  change ∑ x ∈ cubeLinks, 1 / 2 * (linkAction x).S _ +
    ∑ q ∈ cubeFaces, 1 / 2 * (plaquetteAction q.1 q.2).S _ + 2 * (linkAction clock).S _ =
      ∑ x ∈ cubeLinks, 1 / 2 * (linkAction x).S _ +
        ∑ q ∈ cubeFaces, 1 / 2 * (plaquetteAction q.1 q.2).S _ + 2 * (linkAction clock).S _
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx => ?_)
    (Finset.sum_congr rfl fun q hq => ?_)) ?_
  · rw [linkAction_free (e := x) (e' := e) (fun z => h (z ▸ hx)) U g]
  · rw [plaquetteAction_free (e := e) (fun z => h (face_links hq z)) U g]
  · rw [linkAction_free k U g]

lemma box_support (j k : Direction 8 1) (U : Config4 8 1) (h : boxWeight j = 0 ∨ boxWeight k = 0) :
    boxAction.bend U j k = 0 := by
  have free : ∀ i, boxWeight i = 0 → FreeOf i.1 boxAction.S := by
    intro i hi
    unfold boxWeight at hi
    by_cases m : i.1 ∈ cubeLinks
    · rw [ite_eq_left m] at hi; norm_num at hi
    · rw [ite_eq_right m] at hi
      by_cases c : i.1 = (centre, 3)
      · rw [ite_eq_left c] at hi; norm_num at hi
      · exact box_free m c
  exact SmoothAction.free_bend (h.imp (free j) (free k)) U

lemma box_lower : ∃ M : ℝ, ∀ (U : Config4 8 1) (v : Direction 8 1 → ℝ),
    -M * ∑ j, boxWeight j * v j ^ 2 ≤ ∑ j, ∑ k, boxAction.bend U j k * v j * v k := by
  have cb : Continuous fun U => ∑ j, ∑ k, |boxAction.bend U j k| :=
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
      (boxAction.continuous_bend j k).abs
  obtain ⟨W, _, top⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := Config4 8 1))
    cb.continuousOn
  refine ⟨(∑ j, (boxWeight j)⁻¹) * ∑ j, ∑ k, |boxAction.bend W j k|, fun U v => ?_⟩
  have b := (abs_le.mp (form_bound boxWeight_nonneg (fun j k => boxAction.bend U j k)
    (fun j k h => box_support j k U h) v)).1
  have k : 0 ≤ ∑ j, (boxWeight j)⁻¹ := Finset.sum_nonneg fun j _ => inv_nonneg.mpr (boxWeight_nonneg j)
  have w : 0 ≤ ∑ j, boxWeight j * v j ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (boxWeight_nonneg j) (sq_nonneg _)
  have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (top (Set.mem_univ U)) k) w
  dsimp only at m
  linarith

lemma box_weight_sum (v : Direction 8 1 → ℝ) : ∑ j, boxWeight j * v j ^ 2 =
    1 / 4 * ∑ e ∈ cubeLinks, ∑ a, v (e, a) ^ 2 + ∑ a, v (clock, a) ^ 2 := by
  rw [Fintype.sum_prod_type]
  have e : ∀ x : Link4 8 1, ∑ a, boxWeight (x, a) * v (x, a) ^ 2 =
      (if x ∈ cubeLinks then 1 / 4 * ∑ a, v (x, a) ^ 2 else 0) +
        if x = clock then ∑ a, v (x, a) ^ 2 else 0 := by
    intro x
    unfold boxWeight
    by_cases h : x ∈ cubeLinks
    · have n : x ≠ clock := fun z => clock_outside (z ▸ h)
      simp only [h, n, ite_true, ite_false, add_zero, ← Finset.mul_sum]
    · by_cases c : x = clock
      · have c' : x = (centre, 3) := c
        rw [ite_eq_right h, ite_eq_left c, zero_add]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [ite_eq_right h, ite_eq_left c', one_mul]
      · have c' : x ≠ (centre, 3) := c
        rw [ite_eq_right h, ite_eq_right c, zero_add]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [ite_eq_right h, ite_eq_right c', zero_mul]
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ clock), Finset.mul_sum]

lemma box_value (U : Config4 8 1) (v : Direction 8 1 → ℝ) : boxAction.stiffness U v =
    1 / 4 * (∑ e ∈ cubeLinks, 2 * SU2.normTrace (U e) * ∑ a, v (e, a) ^ 2 +
      2 * ∑ q ∈ cubeFaces, (plaquetteAction q.1 q.2).stiffness U v) +
        2 * SU2.normTrace (U clock) * ∑ a, v (clock, a) ^ 2 := by
  rw [boxAction_stiffness]
  simp only [linkAction_stiffness, clock]
  have e1 : ∑ e ∈ cubeLinks, 1 / 2 * (SU2.normTrace (U e) * ∑ a, v (e, a) ^ 2) =
      1 / 4 * ∑ e ∈ cubeLinks, 2 * SU2.normTrace (U e) * ∑ a, v (e, a) ^ 2 := by
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (Finset.mul_sum _ _ _).symm
    ring
  rw [e1, ← Finset.mul_sum]
  ring

lemma clock_rest {U : Config4 8 1} (h : ∀ i ∈ clockSpan, (sliceAction 8 1).D1 i U = 0) :
    SU2.normTrace (U clock) = 1 ∨ SU2.normTrace (U clock) = -1 := by
  have z : ∀ a : Fin 3, (U clock).1 a.succ = 0 := fun a => by
    have d := h (clock, a) (mem_clockSpan.mpr rfl)
    have e : (sliceAction 8 1).D1 (clock, a) U = 2 * (U clock).1 a.succ :=
      sliceAction_D1_time centre a U
    linarith
  have z1 : (U clock).1 1 = 0 := z 0
  have z2 : (U clock).1 2 = 0 := z 1
  have z3 : (U clock).1 3 = 0 := z 2
  have unit := (U clock).2
  rw [z1, z2, z3] at unit
  refine mul_self_eq_one_iff.mp ?_
  change (U clock).1 0 * (U clock).1 0 = 1
  linarith

theorem box_resting {δ c₀ : ℝ} (h0 : 1 / 3 < δ) (rest : SliceResting δ c₀) (U : Config4 8 1)
    (still : ∀ i ∈ freeSpace ∪ clockSpan, (sliceAction 8 1).D1 i U = 0) :
    ∃ P : Direction 8 1 → Direction 8 1 → ℝ,
      (∀ i ∈ freeSpace ∪ clockSpan, ∀ k ∈ freeSpace ∪ clockSpan, P i k = P k i) ∧
      (∀ i ∈ freeSpace ∪ clockSpan, ∀ k ∈ freeSpace ∪ clockSpan,
        ∑ m ∈ freeSpace ∪ clockSpan, P i m * P m k = P i k) ∧
      ∀ v : Direction 8 1 → ℝ, min c₀ (2 * min 1 (3 * δ - 1)) * ∑ j, boxWeight j * v j ^ 2 ≤
        ∑ j, ∑ k, boxAction.bend U j k * v j * v k + δ * (∑ j, boxWeight j * v j ^ 2) *
          -∑ i ∈ freeSpace ∪ clockSpan, ∑ k ∈ freeSpace ∪ clockSpan,
            P i k * (sliceAction 8 1).D2 i k U := by
  have hδ : 0 < δ := by linarith
  obtain ⟨Q, symm, idem, up, good⟩ : ∃ Q : Direction 8 1 → Direction 8 1 → ℝ,
      (∀ i ∈ freeSpace, ∀ k ∈ freeSpace, Q i k = Q k i) ∧
      (∀ i ∈ freeSpace, ∀ k ∈ freeSpace, ∑ m ∈ freeSpace, Q i m * Q m k = Q i k) ∧
      0 ≤ -∑ i ∈ freeSpace, ∑ k ∈ freeSpace, Q i k * (sliceAction 8 1).D2 i k U ∧
      ∀ v : Direction 8 1 → ℝ, c₀ * ∑ e ∈ cubeLinks, ∑ a, v (e, a) ^ 2 ≤
        ∑ e ∈ cubeLinks, 2 * SU2.normTrace (U e) * ∑ a, v (e, a) ^ 2 +
          2 * ∑ q ∈ cubeFaces, (plaquetteAction q.1 q.2).stiffness U v +
          δ * (∑ e ∈ cubeLinks, ∑ a, v (e, a) ^ 2) *
            -∑ i ∈ freeSpace, ∑ k ∈ freeSpace, Q i k * (sliceAction 8 1).D2 i k U := by
    obtain ⟨Q, symm, idem, good⟩ := rest U fun i hi => still i (Finset.mem_union_left _ hi)
    by_cases up : 0 ≤ -∑ i ∈ freeSpace, ∑ k ∈ freeSpace, Q i k * (sliceAction 8 1).D2 i k U
    · exact ⟨Q, symm, idem, up, good⟩
    · refine ⟨fun _ _ => 0, fun _ _ _ _ => rfl, fun _ _ _ _ => by simp, by simp, fun v => ?_⟩
      have W : 0 ≤ ∑ e ∈ cubeLinks, ∑ a, v (e, a) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have g := good v
      have s := mul_nonneg (mul_nonneg hδ.le W) (neg_nonneg.mpr (not_le.mp up).le)
      simp only [zero_mul, Finset.sum_const_zero, neg_zero, mul_zero, add_zero]
      linarith
  have value : ∀ v : Direction 8 1 → ℝ, ∑ j, ∑ k, boxAction.bend U j k * v j * v k =
      1 / 4 * (∑ e ∈ cubeLinks, 2 * SU2.normTrace (U e) * ∑ a, v (e, a) ^ 2 +
        2 * ∑ q ∈ cubeFaces, (plaquetteAction q.1 q.2).stiffness U v) +
          2 * SU2.normTrace (U clock) * ∑ a, v (clock, a) ^ 2 := box_value U
  have span : ∑ i ∈ clockSpan, (sliceAction 8 1).D2 i i U = 6 * SU2.normTrace (U clock) := by
    unfold clockSpan
    rw [Finset.sum_product, Finset.sum_singleton]
    have e : ∀ a : Fin 3, (sliceAction 8 1).D2 (clock, a) (clock, a) U =
        2 * SU2.normTrace (U clock) := fun a => sliceAction_D2_time centre a U
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have low1 : min c₀ (2 * min 1 (3 * δ - 1)) ≤ c₀ := min_le_left _ _
  have low2 : min c₀ (2 * min 1 (3 * δ - 1)) ≤ 2 := (min_le_right _ _).trans (by
    linarith [min_le_left 1 (3 * δ - 1)])
  have low3 : min c₀ (2 * min 1 (3 * δ - 1)) ≤ 2 * (3 * δ - 1) := (min_le_right _ _).trans (by
    linarith [min_le_right 1 (3 * δ - 1)])
  rcases clock_rest fun i hi => still i (Finset.mem_union_right _ hi) with one | minus
  · obtain ⟨P, p1, p2, p3⟩ := join_projector clock_apart (σ := 0) (by norm_num) symm idem
    refine ⟨P, p1, p2, fun v => ?_⟩
    have W : 0 ≤ ∑ e ∈ cubeLinks, ∑ a, v (e, a) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have V : 0 ≤ ∑ a, v (clock, a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [value v, p3 fun i k => (sliceAction 8 1).D2 i k U, box_weight_sum, one, zero_mul, add_zero]
    have g := good v
    have a1 := mul_le_mul_of_nonneg_right low1 W
    have a2 := mul_le_mul_of_nonneg_right low2 V
    have a3 := mul_nonneg (mul_nonneg hδ.le V) up
    nlinarith
  · obtain ⟨P, p1, p2, p3⟩ := join_projector clock_apart (σ := 1) (by norm_num) symm idem
    refine ⟨P, p1, p2, fun v => ?_⟩
    have W : 0 ≤ ∑ e ∈ cubeLinks, ∑ a, v (e, a) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have V : 0 ≤ ∑ a, v (clock, a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [value v, p3 fun i k => (sliceAction 8 1).D2 i k U, box_weight_sum, span, minus]
    have g := good v
    have a1 := mul_le_mul_of_nonneg_right low1 W
    have a2 := mul_le_mul_of_nonneg_right low3 V
    have a3 := mul_nonneg (mul_nonneg hδ.le V) up
    have a4 := mul_nonneg hδ.le W
    nlinarith

def placedForm (x : Site4 L T) (j k : Direction L T) (U : Config4 L T) : ℝ :=
  Function.extend (carry (placeLink x)) (fun j₀ => Function.extend (carry (placeLink x))
    (fun k₀ => boxAction.bend (pullLinks (placeLink x) U) j₀ k₀) 0 k) 0 j

lemma placedForm_near (hL : 8 ≤ L) (x : Site4 L T) (j k : Direction 8 1) (U : Config4 L T) :
    placedForm x (carry (placeLink x) j) (carry (placeLink x) k) U =
      boxAction.bend (pullLinks (placeLink x) U) j k := by
  have inj := carry_injective (placeLink_injective hL x)
  unfold placedForm
  rw [inj.extend_apply, inj.extend_apply]

lemma placedForm_far (hL : 8 ≤ L) (x : Site4 L T) (j k : Direction L T) (U : Config4 L T)
    (h : j.1 ∉ Set.range (placeLink x) ∨ k.1 ∉ Set.range (placeLink x)) : placedForm x j k U = 0 := by
  have inj := carry_injective (placeLink_injective hL x)
  unfold placedForm
  by_cases near : j ∈ Set.range (carry (placeLink x))
  · have far : k ∉ Set.range (carry (placeLink x)) := fun r =>
      h.elim (fun z => z (carry_range.mp near)) fun z => z (carry_range.mp r)
    obtain ⟨j, rfl⟩ := near
    rw [inj.extend_apply]
    exact Function.extend_apply' _ _ _ far
  · exact Function.extend_apply' _ _ _ near

lemma placedForm_share (hL : 8 ≤ L) (U : Config4 L T) (v : Direction L T → ℝ) :
    ∑ x, ∑ j, ∑ k, placedForm x j k U * v j * v k =
      ∑ j, ∑ k, (sliceAction L T).bend U j k * v j * v k := by
  refine (Finset.sum_congr rfl fun x _ => ?_).trans (boxes_share hL U v)
  have inj := placeLink_injective hL x
  rw [sum_carry inj _ fun j h => Finset.sum_eq_zero fun k _ => by
    rw [placedForm_far hL x j k U (Or.inl h)]; ring]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_carry inj _ fun k h => by rw [placedForm_far hL x _ k U (Or.inr h)]; ring]
  exact Finset.sum_congr rfl fun k _ => by rw [placedForm_near hL]

theorem slice_gap_of_resting_points {δ c₀ : ℝ} (h0 : 1 / 3 < δ) (h1 : δ ≤ 1) (hc : 0 < c₀)
    (rest : SliceResting δ c₀) :
    ∃ b₀ : ℝ, ∀ (L T : ℕ) [NeZero L] [NeZero T], 8 ≤ L → ∀ b, b₀ ≤ b →
      ∀ (F : Config4 L T → ℝ) (XF : Link4 L T → Fin 3 → Config4 L T → ℝ),
        (∀ e a, HasLinkLeftDeriv e a F (XF e a)) →
        ∫ U, (F U - (∫ V, F V * Real.exp (-(b * sliceEnergy V)) ∂configHaar4 L T) /
          ∫ V, Real.exp (-(b * sliceEnergy V)) ∂configHaar4 L T) ^ 2 *
            Real.exp (-(b * sliceEnergy U)) ∂configHaar4 L T ≤
        (1 / (2 * (1 - δ) + b * min c₀ (2 * min 1 (3 * δ - 1)) / 2)) *
          ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-(b * sliceEnergy U)) ∂configHaar4 L T := by
  obtain ⟨M, lower⟩ := box_lower
  have positive : 0 < min c₀ (2 * min 1 (3 * δ - 1)) :=
    lt_min hc (mul_pos two_pos (lt_min one_pos (by linarith)))
  obtain ⟨b₀, gap⟩ := uniform_resting_points_gap (sliceAction 8 1) (freeSpace ∪ clockSpan)
    (H₀ := fun j k U => boxAction.bend U j k) (fun j k => boxAction.continuous_bend j k)
    boxWeight_nonneg box_support (by linarith) h1 positive lower (box_resting h0 rest)
  refine ⟨b₀, fun L T _ _ hL b hb F XF hF => ?_⟩
  have within : ∀ i ∈ freeSpace ∪ clockSpan, Within i.1.1 := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact (mem_freeLinks.mp (mem_freeSpace.mp h)).2
    · rw [mem_clockSpan.mp h]
      exact cube_within ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
  have result := gap L T (sliceAction L T) (Site4 L T) placeLink placedWeight placedForm
    (placeLink_injective hL) (fun x i hi U => placed_force hL x (within i hi) U)
    (placedWeight_near hL) (fun x j h => placedWeight_far x h) (placedForm_near hL)
    (placedForm_far hL) boxes_cover (fun U v => (placedForm_share hL U v).le) b hb F XF hF
  have energy : ∀ U, ((sliceAction L T).scale b).S U = b * sliceEnergy U := fun U =>
    congrArg (b * ·) (congrFun sliceAction_S U)
  simp only [energy] at result
  exact result

end YMMassGap.WeakCoupling
