module

public import MassGap.WeakCoupling.SineWindow
public import MassGap.WeakCoupling.SoftBox

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly YMMassGap.ScaleAnomaly.CoarseFlux

namespace YMMassGap.WeakCoupling

section Rows

def faceLift (B : Fin 4 → ℤ) (p : Fin 4 × Fin 4) : Fin 4 → (Fin 4 → ℤ) × Fin 4 :=
  ![(B, p.1), (nudge p.1 1 B, p.2), (nudge p.2 1 B, p.1), (B, p.2)]

def faceRow (Y : Fin 4 → ℤ) (μ : Fin 4) (B : Fin 4 → ℤ) (p : Fin 4 × Fin 4) : ℤ :=
  ∑ j, spotGap Y μ (faceLift B p j).1 (faceLift B p j).2

def touchRow (Y : Fin 4 → ℤ) (μ : Fin 4) : ℤ :=
  ∑ p ∈ plaqPairs4,
    ((if p.1 = μ then faceRow Y μ Y p + faceRow Y μ (nudge p.2 (-1) Y) p else 0) +
      if p.2 = μ then faceRow Y μ (nudge p.1 (-1) Y) p + faceRow Y μ Y p else 0)

def starRow (Y : Fin 4 → ℤ) (μ : Fin 4) (X : Fin 4 → ℤ) : ℤ :=
  ∑ κ, (spotGap Y μ X κ + spotGap Y μ (nudge κ (-1) X) κ)

def meetRow (Y : Fin 4 → ℤ) (μ : Fin 4) : ℤ :=
  (if ∀ ν, Y ν % 2 = 0 then 0 else starRow Y μ Y) +
    if ∀ ν, nudge μ 1 Y ν % 2 = 0 then 0 else starRow Y μ (nudge μ 1 Y)

lemma rows_table : ∀ (a b c d : Fin 2) (μ : Fin 4),
    (touchRow ![(a.val : ℤ), b.val, c.val, d.val] μ ≤ 84 ∧
      meetRow ![(a.val : ℤ), b.val, c.val, d.val] μ ≤ 6) ∨
    (touchRow ![(a.val : ℤ), b.val, c.val, d.val] μ ≤ 48 ∧
      meetRow ![(a.val : ℤ), b.val, c.val, d.val] μ ≤ 32) := by
  decide +kernel

lemma nudge_double (μ : Fin 4) (d : ℤ) (X K : Fin 4 → ℤ) :
    nudge μ d (fun κ => X κ + 2 * K κ) = fun κ => nudge μ d X κ + 2 * K κ := by
  funext κ
  unfold nudge
  ring

lemma spotGap_double (X X' K : Fin 4 → ℤ) (μ μ' : Fin 4) :
    spotGap (fun κ => X κ + 2 * K κ) μ (fun κ => X' κ + 2 * K κ) μ' = spotGap X μ X' μ' := by
  unfold spotGap
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [linkSpot_double, linkSpot_double]
  ring

lemma faceRow_double (Y B K : Fin 4 → ℤ) (μ : Fin 4) (p : Fin 4 × Fin 4) :
    faceRow (fun κ => Y κ + 2 * K κ) μ (fun κ => B κ + 2 * K κ) p = faceRow Y μ B p := by
  unfold faceRow faceLift
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Matrix.cons_val, nudge_double, spotGap_double]

lemma touchRow_double (Y K : Fin 4 → ℤ) (μ : Fin 4) :
    touchRow (fun κ => Y κ + 2 * K κ) μ = touchRow Y μ := by
  unfold touchRow
  simp only [nudge_double, faceRow_double]

lemma starRow_double (Y X K : Fin 4 → ℤ) (μ : Fin 4) :
    starRow (fun κ => Y κ + 2 * K κ) μ (fun κ => X κ + 2 * K κ) = starRow Y μ X := by
  unfold starRow
  simp only [nudge_double, spotGap_double]

lemma meetRow_double (Y K : Fin 4 → ℤ) (μ : Fin 4) :
    meetRow (fun κ => Y κ + 2 * K κ) μ = meetRow Y μ := by
  unfold meetRow
  have even : ∀ X : Fin 4 → ℤ, (∀ ν, (X ν + 2 * K ν) % 2 = 0) ↔ ∀ ν, X ν % 2 = 0 := fun X =>
    forall_congr' fun ν => by omega
  simp only [nudge_double, starRow_double, even]

theorem rows_le (Y : Fin 4 → ℤ) (μ : Fin 4) :
    (touchRow Y μ ≤ 84 ∧ meetRow Y μ ≤ 6) ∨ (touchRow Y μ ≤ 48 ∧ meetRow Y μ ≤ 32) := by
  have bit : ∀ ν, ∃ t : Fin 2, (t.val : ℤ) = Y ν % 2 := fun ν =>
    ⟨⟨(Y ν % 2).toNat, by omega⟩, by dsimp only; omega⟩
  obtain ⟨a, ha⟩ := bit 0
  obtain ⟨b, hb⟩ := bit 1
  obtain ⟨c, hc⟩ := bit 2
  obtain ⟨d, hd⟩ := bit 3
  have e : Y = fun κ => (![(a.val : ℤ), b.val, c.val, d.val] : Fin 4 → ℤ) κ + 2 * (Y κ / 2) := by
    funext κ
    fin_cases κ
    · change Y 0 = (a.val : ℤ) + 2 * (Y 0 / 2); omega
    · change Y 1 = (b.val : ℤ) + 2 * (Y 1 / 2); omega
    · change Y 2 = (c.val : ℤ) + 2 * (Y 2 / 2); omega
    · change Y 3 = (d.val : ℤ) + 2 * (Y 3 / 2); omega
  rw [e, touchRow_double _ (fun κ => Y κ / 2), meetRow_double _ (fun κ => Y κ / 2)]
  exact rows_table a b c d μ

end Rows

variable {L T : ℕ} [NeZero L] [NeZero T]

def faceLink (x : Site4 L T) (p : Fin 4 × Fin 4) : Fin 4 → Link4 L T :=
  ![(x, p.1), (stepSite4 x p.1, p.2), (stepSite4 x p.2, p.1), (x, p.2)]

lemma links_le (x : Site4 L T) (p : Fin 4 × Fin 4) (e : Link4 L T) :
    (if e ∈ links x p then (1 : ℝ) else 0) ≤ ∑ j, if faceLink x p j = e then 1 else 0 := by
  have pos : ∀ j, (0 : ℝ) ≤ if faceLink x p j = e then 1 else 0 := fun j => by
    split_ifs <;> norm_num
  split_ifs with h
  · obtain ⟨j, hj⟩ : ∃ j, faceLink x p j = e := by
      simp only [links, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h
      exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩, ⟨3, h.symm⟩]
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => if faceLink x p j = e then (1 : ℝ) else 0)
      (fun j _ => pos j) (Finset.mem_univ j))
    simp only [hj, ite_true, le_refl]
  · exact Finset.sum_nonneg fun j _ => pos j

lemma sum_here (y : Site4 L T) (μ ν : Fin 4) (Q : Site4 L T → ℝ) :
    ∑ x, (if ((x, ν) : Link4 L T) = (y, μ) then 1 else 0) * Q x = if ν = μ then Q y else 0 := by
  rw [Finset.sum_eq_single y (fun x _ ne => by
    rw [ite_eq_right fun h => ne (Prod.ext_iff.mp h).1, zero_mul])
      fun n => absurd (Finset.mem_univ y) n]
  by_cases h : ν = μ
  · rw [h, ite_eq_left rfl, ite_eq_left rfl, one_mul]
  · rw [ite_eq_right fun k => h (Prod.ext_iff.mp k).2, ite_eq_right h, zero_mul]

lemma sum_there (y : Site4 L T) (μ ν κ : Fin 4) (Q : Site4 L T → ℝ) :
    ∑ x, (if ((stepSite4 x κ, ν) : Link4 L T) = (y, μ) then 1 else 0) * Q x =
      if ν = μ then Q (backSite4 y κ) else 0 := by
  have undo : ∀ x : Site4 L T, stepSite4 x κ = y → x = backSite4 y κ := fun x h => by
    rw [← h, backSite4_stepSite4]
  rw [Finset.sum_eq_single (backSite4 y κ) (fun x _ ne => by
    rw [ite_eq_right fun h => ne (undo x (Prod.ext_iff.mp h).1), zero_mul])
      fun n => absurd (Finset.mem_univ _) n, stepSite4_backSite4]
  by_cases h : ν = μ
  · rw [h, ite_eq_left rfl, ite_eq_left rfl, one_mul]
  · rw [ite_eq_right fun k => h (Prod.ext_iff.mp k).2, ite_eq_right h, zero_mul]

theorem touch_row_le (y : Site4 L T) (μ : Fin 4) {G : Link4 L T → ℝ} (G0 : ∀ e, 0 ≤ G e) :
    ∑ e, touch (y, μ) e * G e ≤ ∑ p ∈ plaqPairs4,
      ((if p.1 = μ then ∑ j, G (faceLink y p j) + ∑ j, G (faceLink (backSite4 y p.2) p j) else 0) +
        if p.2 = μ then ∑ j, G (faceLink (backSite4 y p.1) p j) + ∑ j, G (faceLink y p j) else 0) := by
  have pos : ∀ (x : Site4 L T) p e, (0 : ℝ) ≤ ∑ j, if faceLink x p j = e then 1 else 0 :=
    fun x p e => Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have face : ∀ (x : Site4 L T) p,
      ∑ e, (if e ∈ links x p ∧ (y, μ) ∈ links x p then (1 : ℝ) else 0) * G e ≤
      (∑ i, if faceLink x p i = (y, μ) then 1 else 0) * ∑ j, G (faceLink x p j) := by
    intro x p
    have pick : ∑ e, (∑ j, if faceLink x p j = e then (1 : ℝ) else 0) * G e =
        ∑ j, G (faceLink x p j) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    rw [← pick, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (G0 e)
    have a := links_le x p e
    have b := links_le x p (y, μ)
    by_cases h1 : e ∈ links x p
    · by_cases h2 : (y, μ) ∈ links x p
      · rw [ite_eq_left h1] at a
        rw [ite_eq_left h2] at b
        rw [ite_eq_left ⟨h1, h2⟩]
        nlinarith
      · rw [ite_eq_right fun k => h2 k.2]
        exact mul_nonneg (pos x p _) (pos x p _)
    · rw [ite_eq_right fun k => h1 k.1]
      exact mul_nonneg (pos x p _) (pos x p _)
  have swap : ∑ e, touch (y, μ) e * G e = ∑ x, ∑ p ∈ plaqPairs4,
      ∑ e, (if e ∈ links x p ∧ (y, μ) ∈ links x p then (1 : ℝ) else 0) * G e := by
    unfold touch
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [swap]
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun p _ => face x p).trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have open4 : ∀ x : Site4 L T, (∑ i, if faceLink x p i = (y, μ) then (1 : ℝ) else 0) =
      (if (x, p.1) = (y, μ) then 1 else 0) + (if (stepSite4 x p.1, p.2) = (y, μ) then 1 else 0) +
        (if (stepSite4 x p.2, p.1) = (y, μ) then 1 else 0) + if (x, p.2) = (y, μ) then 1 else 0 :=
    fun x => Fin.sum_univ_four _
  simp_rw [open4, add_mul, Finset.sum_add_distrib]
  rw [sum_here y μ p.1 fun x => ∑ j, G (faceLink x p j),
    sum_there y μ p.2 p.1 fun x => ∑ j, G (faceLink x p j),
    sum_there y μ p.1 p.2 fun x => ∑ j, G (faceLink x p j),
    sum_here y μ p.2 fun x => ∑ j, G (faceLink x p j)]
  split_ifs <;> ring

theorem meet_row_eq (C : Finset (Site4 L T)) (y : Site4 L T) (μ : Fin 4) (G : Link4 L T → ℝ) :
    ∑ e, meet C (y, μ) e * G e =
      (if y ∈ C then 0 else ∑ κ, (G (y, κ) + G (backSite4 y κ, κ))) +
        if stepSite4 y μ ∈ C then 0 else
          ∑ κ, (G (stepSite4 y μ, κ) + G (backSite4 (stepSite4 y μ) κ, κ)) := by
  have star : ∀ x : Site4 L T, ∑ e, atEnd x e * G e = ∑ κ, (G (x, κ) + G (backSite4 x κ, κ)) := by
    intro x
    unfold atEnd
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun κ _ => ?_
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    congr 1
    · simp
    · rw [Finset.sum_eq_single (backSite4 x κ) (fun z _ ne => by
        rw [ite_eq_right fun h => ne (by rw [← h, backSite4_stepSite4]), zero_mul])
          fun n => absurd (Finset.mem_univ _) n, ite_eq_left (stepSite4_backSite4 x κ), one_mul]
  have swap : ∑ e, meet C (y, μ) e * G e =
      ∑ x ∈ Cᶜ, atEnd x (y, μ) * ∑ κ, (G (x, κ) + G (backSite4 x κ, κ)) := by
    unfold meet
    simp_rw [Finset.sum_mul, ← star, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => by ring
  rw [swap]
  have only : ∀ (z : Site4 L T) (R : Site4 L T → ℝ),
      ∑ x ∈ Cᶜ, (if z = x then (1 : ℝ) else 0) * R x = if z ∈ C then 0 else R z := by
    intro z R
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_compl, ite_not]
  unfold atEnd
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib, only y fun x => ∑ κ, (G (x, κ) + G (backSite4 x κ, κ)),
    only (stepSite4 y μ) fun x => ∑ κ, (G (x, κ) + G (backSite4 x κ, κ))]

def softCost (β s : ℝ) (n : ℕ) : ℝ :=
  π ^ 2 / (4 * (2 * (n : ℝ)) ^ 2) * max (42 * β + 3 * s) (24 * β + 16 * s)

lemma softCost_scale {β : ℝ} (hβ : 0 ≤ β) (c : ℝ) (n : ℕ) :
    softCost β (c * β) n = β * softCost 1 c n := by
  unfold softCost
  have e1 : 42 * β + 3 * (c * β) = β * (42 * 1 + 3 * c) := by ring
  have e2 : 24 * β + 16 * (c * β) = β * (24 * 1 + 16 * c) := by ring
  rw [e1, e2, ← mul_max_of_nonneg _ _ hβ, mul_left_comm]

theorem sineWindow_row {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) {n : ℕ} (hn : 2 ≤ n) (hL : n ≤ L)
    (hT : n ≤ T) (e : Link4 (2 * L) (2 * T)) :
    ∑ e', (β * touch e e' + s * meet (corners L T) e e') *
      (1 - windowOverlap (sineWindow (L := L) (T := T) n) e e') ≤ softCost β s n := by
  obtain ⟨y, μ⟩ := e
  have one := sineWindow_one (L := L) (T := T) hn hL hT
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = π ^ 2 / (32 * (n : ℝ) ^ 2) := ⟨_, rfl⟩
  have k0 : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨G, hG⟩ : ∃ G : Link4 (2 * L) (2 * T) → ℝ,
    ∀ e', G e' = 1 - windowOverlap (sineWindow (L := L) (T := T) n) (y, μ) e' := ⟨_, fun _ => rfl⟩
  have G0 : ∀ e', 0 ≤ G e' := fun e' => by
    rw [hG]
    exact windowOverlap_le_one one _ _
  obtain ⟨Y, hY⟩ : ∃ Y, Y = siteSpot y := ⟨_, rfl⟩
  have lift : IsLift Y y := by rw [hY]; exact lift_self y
  have gap : ∀ {X : Fin 4 → ℤ} {x : Site4 (2 * L) (2 * T)}, IsLift X x →
      (∀ ν, |Y ν - X ν| ≤ 1) → ∀ κ, G (x, κ) ≤ k * spotGap Y μ X κ := fun h c κ => by
    rw [hG, hk]
    exact sineWindow_gap hn hL hT lift h c μ κ
  have face : ∀ {B : Fin 4 → ℤ} {x : Site4 (2 * L) (2 * T)} (p : Fin 4 × Fin 4), IsLift B x →
      (∀ ν, |Y ν - B ν| ≤ 1) → (∀ ν, |Y ν - nudge p.1 1 B ν| ≤ 1) →
      (∀ ν, |Y ν - nudge p.2 1 B ν| ≤ 1) →
      ∑ j, G (faceLink x p j) ≤ k * faceRow Y μ B p := fun p h c0 c1 c2 => by
    unfold faceRow
    push_cast
    rw [Fin.sum_univ_four, Fin.sum_univ_four, mul_add, mul_add, mul_add]
    exact add_le_add (add_le_add (add_le_add (gap h c0 p.1) (gap (lift_step h p.1) c1 p.2))
      (gap (lift_step h p.2) c2 p.1)) (gap h c0 p.2)
  have star : ∀ {X : Fin 4 → ℤ} {x : Site4 (2 * L) (2 * T)}, IsLift X x →
      (∀ ν, |Y ν - X ν| ≤ 1) → (∀ κ ν, |Y ν - nudge κ (-1) X ν| ≤ 1) →
      ∑ κ, (G (x, κ) + G (backSite4 x κ, κ)) ≤ k * starRow Y μ X := fun h c0 c1 => by
    unfold starRow
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun κ _ => ?_
    rw [mul_add]
    exact add_le_add (gap h c0 κ) (gap (lift_back h κ) (c1 κ) κ)
  have c0 : ∀ ν, |Y ν - Y ν| ≤ 1 := fun ν => by simp
  have c1 : ∀ κ ν, |Y ν - nudge κ 1 Y ν| ≤ 1 := fun κ ν => by
    unfold nudge
    rw [abs_le]
    split_ifs <;> constructor <;> omega
  have c2 : ∀ κ ν, |Y ν - nudge κ (-1) Y ν| ≤ 1 := fun κ ν => by
    unfold nudge
    rw [abs_le]
    split_ifs <;> constructor <;> omega
  have c3 : ∀ κ κ' ν, |Y ν - nudge κ 1 (nudge κ' (-1) Y) ν| ≤ 1 := fun κ κ' ν => by
    unfold nudge
    rw [abs_le]
    split_ifs <;> constructor <;> omega
  have c4 : ∀ κ κ' ν, |Y ν - nudge κ (-1) (nudge κ' 1 Y) ν| ≤ 1 := fun κ κ' ν => by
    unfold nudge
    rw [abs_le]
    split_ifs <;> constructor <;> omega
  have touched : ∑ e', touch (y, μ) e' * G e' ≤ k * touchRow Y μ := by
    refine (touch_row_le y μ G0).trans ?_
    unfold touchRow
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have f0 := face p lift c0 (c1 p.1) (c1 p.2)
    have f1 := face p (lift_back lift p.1) (c2 p.1) (c3 p.1 p.1) (c3 p.2 p.1)
    have f2 := face p (lift_back lift p.2) (c2 p.2) (c3 p.1 p.2) (c3 p.2 p.2)
    split_ifs <;> linarith
  have met : ∑ e', meet (corners L T) (y, μ) e' * G e' ≤ k * meetRow Y μ := by
    rw [meet_row_eq]
    unfold meetRow
    simp only [lift_even lift, lift_even (lift_step lift μ)]
    have s0 := star lift c0 c2
    have s1 := star (lift_step lift μ) (c1 μ) fun κ => c4 κ μ
    push_cast
    split_ifs <;> linarith
  have split : ∑ e', (β * touch (y, μ) e' + s * meet (corners L T) (y, μ) e') *
      (1 - windowOverlap (sineWindow (L := L) (T := T) n) (y, μ) e') =
      β * ∑ e', touch (y, μ) e' * G e' + s * ∑ e', meet (corners L T) (y, μ) e' * G e' := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e' _ => by rw [hG]; ring
  rw [split]
  have cost : softCost β s n = k * (2 * max (42 * β + 3 * s) (24 * β + 16 * s)) := by
    unfold softCost
    rw [hk]
    field_simp
    ring
  rw [cost]
  have a := mul_le_mul_of_nonneg_left touched hβ
  have b := mul_le_mul_of_nonneg_left met hs
  have key : β * touchRow Y μ + s * meetRow Y μ ≤ 2 * max (42 * β + 3 * s) (24 * β + 16 * s) := by
    have m1 := le_max_left (42 * β + 3 * s) (24 * β + 16 * s)
    have m2 := le_max_right (42 * β + 3 * s) (24 * β + 16 * s)
    rcases rows_le Y μ with ⟨t, m⟩ | ⟨t, m⟩
    · have t' : (touchRow Y μ : ℝ) ≤ 84 := by exact_mod_cast t
      have m' : (meetRow Y μ : ℝ) ≤ 6 := by exact_mod_cast m
      nlinarith
    · have t' : (touchRow Y μ : ℝ) ≤ 48 := by exact_mod_cast t
      have m' : (meetRow Y μ : ℝ) ≤ 32 := by exact_mod_cast m
      nlinarith
  have c := mul_le_mul_of_nonneg_left key k0
  linarith

lemma sineWindow_far (n : ℕ) (a : Site4 L T) (e : Link4 (2 * L) (2 * T)) {ν : Fin 4}
    (h : (n : ℤ) ≤ (siteSpot a ν - siteSpot e.1 ν / 2) % coarseSide L T ν) : sineWindow n a e = 0 := by
  unfold sineWindow
  refine Finset.prod_eq_zero (Finset.mem_univ ν) ?_
  have b := linkSpot_near (siteSpot e.1) e.2 ν
  have q : linkSpot (siteSpot e.1) e.2 ν / 4 = siteSpot e.1 ν / 2 := by
    unfold linkSpot
    split_ifs with h1 h2
    · subst h1; omega
    · subst h1; omega
    · omega
  unfold sineEdge sineProfile
  rw [q, ite_eq_right (not_lt.mpr h)]

theorem conditional_gap_of_sine_boxes {β lam s κ δ : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) (V : Config4 L T)
    {n : ℕ} (hn : 2 ≤ n) (hL : n ≤ L) (hT : n ≤ T) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hκ : 0 < 2 * (1 - δ) + κ) (free : Site4 L T → Finset (Link4 (2 * L) (2 * T)))
    (near : Site4 L T → Finset (Direction (2 * L) (2 * T)))
    (box : ∀ (a : Site4 L T) (U : Fine L T) (g : Direction (2 * L) (2 * T) → Fine L T → ℝ)
      (Dg : Direction (2 * L) (2 * T) → Direction (2 * L) (2 * T) → Fine L T → ℝ),
      (∀ i j, HasLinkLeftDeriv i.1 i.2 (g j) (Dg i j)) →
      (∀ j, sineWindow n a j.1 = 0 → ∀ W, g j W = 0) →
      (κ + softCost β s n) * ∫ W, (∑ j, g j (mix (free a) U W) ^ 2) *
          Real.exp (-(blockAction β lam V).S (mix (free a) U W)) ∂configHaar4 (2 * L) (2 * T) ≤
        ∫ W, (δ * ∑ j, ∑ i ∈ near a, Dg i j (mix (free a) U W) ^ 2 +
          gaugedStiffness (blockAction β lam V) (corners L T) s (mix (free a) U W)
            fun j => g j (mix (free a) U W)) *
              Real.exp (-(blockAction β lam V).S (mix (free a) U W)) ∂configHaar4 (2 * L) (2 * T)) :
    ConditionalGap β lam V (2 * (1 - δ) + κ) :=
  conditional_gap_of_soft_boxes hβ hs V (sineWindow n) (sineWindow_one hn hL hT) (sineWindow_paired n)
    (sineWindow_row hβ hs hn hL hT) h0 h1 hκ free near box

theorem coarse_gradient_of_sine_boxes {β lam s κ δ : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) (V : Config4 L T)
    {n : ℕ} (hn : 2 ≤ n) (hL : n ≤ L) (hT : n ≤ T) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hκ : 0 < 2 * (1 - δ) + κ) (free : Site4 L T → Finset (Link4 (2 * L) (2 * T)))
    (near : Site4 L T → Finset (Direction (2 * L) (2 * T)))
    (box : ∀ (a : Site4 L T) (U : Fine L T) (g : Direction (2 * L) (2 * T) → Fine L T → ℝ)
      (Dg : Direction (2 * L) (2 * T) → Direction (2 * L) (2 * T) → Fine L T → ℝ),
      (∀ i j, HasLinkLeftDeriv i.1 i.2 (g j) (Dg i j)) →
      (∀ j, sineWindow n a j.1 = 0 → ∀ W, g j W = 0) →
      (κ + softCost β s n) * ∫ W, (∑ j, g j (mix (free a) U W) ^ 2) *
          Real.exp (-(blockAction β lam V).S (mix (free a) U W)) ∂configHaar4 (2 * L) (2 * T) ≤
        ∫ W, (δ * ∑ j, ∑ i ∈ near a, Dg i j (mix (free a) U W) ^ 2 +
          gaugedStiffness (blockAction β lam V) (corners L T) s (mix (free a) U W)
            fun j => g j (mix (free a) U W)) *
              Real.exp (-(blockAction β lam V).S (mix (free a) U W)) ∂configHaar4 (2 * L) (2 * T))
    {F : Fine L T → ℝ} {XF : Link4 (2 * L) (2 * T) → Fin 3 → Fine L T → ℝ}
    (hF : ∀ e b, HasLinkLeftDeriv e b F (XF e b)) (inv : Invariant F) :
    ∑ e, ∑ a, deriv (fun t => condWilsonExpect4 β lam coarseStraightMap4
        (Function.update V e (V e * su2ExpAxis a t)) F) 0 ^ 2 ≤
      (1 + 72 * β / (2 * (1 - δ) + κ)) ^ 2 *
        condWilsonExpect4 β lam coarseStraightMap4 V fun U => ∑ e, ∑ b, XF e b U ^ 2 :=
  coarse_gradient_le hβ hκ
    (conditional_gap_of_sine_boxes hβ hs V hn hL hT h0 h1 hκ free near box) hF inv

end YMMassGap.WeakCoupling
