module

public import MassGap.WeakCoupling.CurvatureBlocks

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly YMMassGap.ScaleAnomaly.CoarseFlux

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T] {ι : Type*} [Fintype ι]

def windowOverlap (χ : ι → Link4 L T → ℝ) (e e' : Link4 L T) : ℝ := ∑ a, χ a e * χ a e'

def linkLength (v : Direction L T → ℝ) (e : Link4 L T) : ℝ := √(∑ c, v (e, c) ^ 2)

def atEnd (x : Site4 L T) (e : Link4 L T) : ℝ :=
  (if e.1 = x then 1 else 0) + if stepSite4 e.1 e.2 = x then 1 else 0

def meet (C : Finset (Site4 L T)) (e e' : Link4 L T) : ℝ := ∑ x ∈ Cᶜ, atEnd x e * atEnd x e'

def gaugedStiffness (A : SmoothAction L T) (C : Finset (Site4 L T)) (s : ℝ) (U : Config4 L T)
    (v : Direction L T → ℝ) : ℝ := A.stiffness U v + s * ∑ x ∈ Cᶜ, ∑ c, turn U v x c ^ 2

section Overlap

variable {χ : ι → Link4 L T → ℝ}

lemma windowOverlap_self (one : ∀ e, ∑ a, χ a e ^ 2 = 1) (e : Link4 L T) :
    windowOverlap χ e e = 1 := by
  unfold windowOverlap
  rw [← one e]
  exact Finset.sum_congr rfl fun a _ => (sq _).symm

lemma windowOverlap_comm (e e' : Link4 L T) : windowOverlap χ e e' = windowOverlap χ e' e :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma windowOverlap_gap (one : ∀ e, ∑ a, χ a e ^ 2 = 1) (e e' : Link4 L T) :
    1 - windowOverlap χ e e' = 1 / 2 * ∑ a, (χ a e - χ a e') ^ 2 := by
  have h : ∑ a, (χ a e - χ a e') ^ 2 =
      ∑ a, χ a e ^ 2 - 2 * ∑ a, χ a e * χ a e' + ∑ a, χ a e' ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h, one, one]
  unfold windowOverlap
  ring

lemma windowOverlap_le_one (one : ∀ e, ∑ a, χ a e ^ 2 = 1) (e e' : Link4 L T) :
    0 ≤ 1 - windowOverlap χ e e' := by
  rw [windowOverlap_gap one]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Overlap

lemma linkLength_nonneg (v : Direction L T → ℝ) (e : Link4 L T) : 0 ≤ linkLength v e :=
  Real.sqrt_nonneg _

lemma linkLength_sq (v : Direction L T → ℝ) (e : Link4 L T) :
    linkLength v e ^ 2 = ∑ c, v (e, c) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma atEnd_nonneg (x : Site4 L T) (e : Link4 L T) : 0 ≤ atEnd x e := by
  unfold atEnd
  split_ifs <;> norm_num

lemma meet_nonneg (C : Finset (Site4 L T)) (e e' : Link4 L T) : 0 ≤ meet C e e' :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (atEnd_nonneg _ _) (atEnd_nonneg _ _)

lemma meet_comm (C : Finset (Site4 L T)) (e e' : Link4 L T) : meet C e e' = meet C e' e :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma cut_square {I : Type*} [Fintype I] (χ : ι → I → ℝ) (M : I → I → ℝ) :
    ∑ a, ∑ i, ∑ j, χ a i * χ a j * M i j = ∑ i, ∑ j, (∑ a, χ a i * χ a j) * M i j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm

lemma stiffness_links (A : SmoothAction L T) (U : Config4 L T) (v : Direction L T → ℝ)
    (w : Link4 L T → ℝ) : A.stiffness U (fun j => w j.1 * v j) =
      ∑ e, ∑ e', w e * w e' * ∑ a, ∑ b, A.bend U (e, a) (e', b) * v (e, a) * v (e', b) := by
  unfold SmoothAction.stiffness
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  refine (Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

lemma stiffness_cut (A : SmoothAction L T) (χ : ι → Link4 L T → ℝ) (U : Config4 L T)
    (v : Direction L T → ℝ) : ∑ a, A.stiffness U (fun j => χ a j.1 * v j) - A.stiffness U v =
      ∑ e, ∑ e', (windowOverlap χ e e' - 1) *
        ∑ a, ∑ b, A.bend U (e, a) (e', b) * v (e, a) * v (e', b) := by
  have whole := stiffness_links A U v fun _ => 1
  simp only [one_mul] at whole
  rw [show A.stiffness U v = A.stiffness U fun j => v j from rfl, whole]
  simp_rw [stiffness_links A U v]
  rw [cut_square, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e' _ => ?_
  unfold windowOverlap
  ring

theorem plaquette_cut_le (hL : 2 ≤ L) (hT : 2 ≤ T) {χ : ι → Link4 L T → ℝ}
    (one : ∀ e, ∑ a, χ a e ^ 2 = 1) (U : Config4 L T) (v : Direction L T → ℝ) :
    ∑ x, ∑ p ∈ plaqPairs4, (∑ a, (plaquetteAction x p).stiffness U (fun j => χ a j.1 * v j) -
        (plaquetteAction x p).stiffness U v) ≤
      ∑ e, ∑ e', touch e e' * (1 - windowOverlap χ e e') * (linkLength v e * linkLength v e') := by
  have each : ∀ (x : Site4 L T), ∀ p ∈ plaqPairs4,
      ∑ a, (plaquetteAction x p).stiffness U (fun j => χ a j.1 * v j) -
        (plaquetteAction x p).stiffness U v ≤
      ∑ e, ∑ e', (if e' ∈ links x p ∧ e ∈ links x p then (1 : ℝ) else 0) *
        ((1 - windowOverlap χ e e') * (linkLength v e * linkLength v e')) := by
    intro x p hp
    rw [stiffness_cut]
    refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun e' _ => ?_
    have b := (abs_le.mp (plaquette_block_le hL hT x (pair_ne hp) e e' U
      (fun c => v (e, c)) fun c => v (e', c))).1
    have n := windowOverlap_le_one one e e'
    split_ifs at b ⊢ with h1 h2 h2
    · unfold linkLength
      nlinarith
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · nlinarith
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun p hp => each x p hp).trans_eq ?_
  unfold touch
  simp_rw [Finset.sum_mul, mul_assoc]
  symm
  calc _ = ∑ e, ∑ x, ∑ p ∈ plaqPairs4, ∑ e', (if e' ∈ links x p ∧ e ∈ links x p then (1 : ℝ) else 0) *
        ((1 - windowOverlap χ e e') * (linkLength v e * linkLength v e')) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

lemma pin_cut (V : Config4 L T) {χ : ι → Link4 (2 * L) (2 * T) → ℝ}
    (one : ∀ e, ∑ a, χ a e ^ 2 = 1)
    (paired : ∀ a (c : Link4 L T), χ a (liftCorner4 c.1, c.2) = χ a (far c)) (c : Link4 L T)
    (U : Fine L T) (v : Direction (2 * L) (2 * T) → ℝ) :
    ∑ a, (pinAction V c).stiffness U (fun j => χ a j.1 * v j) = (pinAction V c).stiffness U v := by
  rw [← sub_eq_zero, stiffness_cut]
  refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun e' _ => ?_
  have same : ∀ a, ∀ e : Link4 (2 * L) (2 * T), e = (liftCorner4 c.1, c.2) ∨ e = far c →
      χ a e = χ a (far c) := fun a e h => by
    rcases h with rfl | rfl
    · exact paired a c
    · rfl
  by_cases h : (e = (liftCorner4 c.1, c.2) ∨ e = far c) ∧ (e' = (liftCorner4 c.1, c.2) ∨ e' = far c)
  · have z : windowOverlap χ e e' = 1 := by
      rw [← one (far c)]
      unfold windowOverlap
      exact Finset.sum_congr rfl fun a _ => by rw [same a e h.1, same a e' h.2, sq]
    rw [z, sub_self, zero_mul]
  · have free : FreeOf e (pinAction V c).S ∨ FreeOf e' (pinAction V c).S := by
      rw [not_and_or, not_or, not_or] at h
      exact h.imp (fun k => pinAction_free V c k.1 k.2) fun k => pinAction_free V c k.1 k.2
    have z : ∀ a b, (pinAction V c).bend U (e, a) (e', b) = 0 := fun a b =>
      SmoothAction.free_bend (j := (e, a)) (k := (e', b)) free U
    simp [z]

def turnPart (U : Config4 L T) (v : Direction L T → ℝ) (x : Site4 L T) (e : Link4 L T)
    (c : Fin 3) : ℝ :=
  (if e.1 = x then su2Ad (U e) (fun b => v (e, b)) c else 0) -
    if stepSite4 e.1 e.2 = x then v (e, c) else 0

lemma turn_parts (U : Config4 L T) (v : Direction L T → ℝ) (x : Site4 L T) (c : Fin 3) :
    turn U v x c = ∑ e, turnPart U v x e c := by
  rw [← turn_eq_sum U v x c, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold turnPart
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  congr 1
  · split_ifs
    · rw [su2Ad_eq_sum]
    · simp
  · split_ifs
    · rw [Finset.sum_eq_single c (fun b _ ne => by rw [Pi.single_eq_of_ne ne, zero_mul])
        (fun n => absurd (Finset.mem_univ c) n), Pi.single_eq_same, one_mul]
    · simp

lemma turnPart_scale (U : Config4 L T) (v : Direction L T → ℝ) (w : Link4 L T → ℝ) (x : Site4 L T)
    (e : Link4 L T) (c : Fin 3) :
    turnPart U (fun j => w j.1 * v j) x e c = w e * turnPart U v x e c := by
  have r : su2Ad (U e) (fun b => w e * v (e, b)) c = w e * su2Ad (U e) (fun b => v (e, b)) c := by
    rw [su2Ad_eq_sum, su2Ad_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  unfold turnPart
  dsimp only
  rw [r]
  split_ifs <;> ring

lemma turnPart_length (U : Config4 L T) (v : Direction L T → ℝ) (x : Site4 L T) (e : Link4 L T) :
    √(∑ c, turnPart U v x e c ^ 2) ≤ atEnd x e * linkLength v e := by
  have r : ∑ c, su2Ad (U e) (fun b => v (e, b)) c ^ 2 = ∑ c, v (e, c) ^ 2 := by
    have h := su2Ad_normSq (U e) fun b => v (e, b)
    unfold r3NormSq at h
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    exact h
  have n := linkLength_nonneg v e
  have q := linkLength_sq v e
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (atEnd_nonneg x e) n, ?_⟩
  rw [mul_pow, q]
  unfold turnPart atEnd
  split_ifs
  · calc ∑ c, (su2Ad (U e) (fun b => v (e, b)) c - v (e, c)) ^ 2
        ≤ ∑ c, (2 * su2Ad (U e) (fun b => v (e, b)) c ^ 2 + 2 * v (e, c) ^ 2) :=
          Finset.sum_le_sum fun c _ => by
            nlinarith [sq_nonneg (su2Ad (U e) (fun b => v (e, b)) c + v (e, c))]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, r]; ring
  · simp only [sub_zero, add_zero, one_pow, one_mul]
    exact r.le
  · simp only [zero_sub, neg_sq, zero_add, one_pow, one_mul]
    exact le_rfl
  · simp

theorem turn_cut_le (C : Finset (Site4 L T)) {χ : ι → Link4 L T → ℝ}
    (one : ∀ e, ∑ a, χ a e ^ 2 = 1) (U : Config4 L T) (v : Direction L T → ℝ) :
    ∑ a, ∑ x ∈ Cᶜ, ∑ c, turn U (fun j => χ a j.1 * v j) x c ^ 2 - ∑ x ∈ Cᶜ, ∑ c, turn U v x c ^ 2 ≤
      ∑ e, ∑ e', meet C e e' * (1 - windowOverlap χ e e') * (linkLength v e * linkLength v e') := by
  have square : ∀ (w : Link4 L T → ℝ) (x : Site4 L T), ∑ c, turn U (fun j => w j.1 * v j) x c ^ 2 =
      ∑ e, ∑ e', w e * w e' * ∑ c, turnPart U v x e c * turnPart U v x e' c := by
    intro w x
    simp_rw [turn_parts, turnPart_scale, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have whole : ∀ x, ∑ c, turn U v x c ^ 2 =
      ∑ e, ∑ e', ∑ c, turnPart U v x e c * turnPart U v x e' c := fun x => by
    have h := square (fun _ => 1) x
    simpa only [one_mul] using h
  have site : ∀ x, ∑ a, ∑ c, turn U (fun j => χ a j.1 * v j) x c ^ 2 - ∑ c, turn U v x c ^ 2 ≤
      ∑ e, ∑ e', atEnd x e * atEnd x e' *
        ((1 - windowOverlap χ e e') * (linkLength v e * linkLength v e')) := by
    intro x
    rw [whole]
    simp_rw [square]
    rw [cut_square, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e' _ => ?_
    have n := windowOverlap_le_one one e e'
    have k : -(∑ c, turnPart U v x e c * turnPart U v x e' c) ≤
        atEnd x e * linkLength v e * (atEnd x e' * linkLength v e') := by
      have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun c => -turnPart U v x e c)
        fun c => turnPart U v x e' c
      simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at cs
      exact cs.trans (mul_le_mul (turnPart_length U v x e) (turnPart_length U v x e')
        (Real.sqrt_nonneg _) (mul_nonneg (atEnd_nonneg x e) (linkLength_nonneg v e)))
    have m := mul_le_mul_of_nonneg_left k n
    change windowOverlap χ e e' * _ - _ ≤ _
    linarith
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun x _ => site x).trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ => ?_
  unfold meet
  rw [← Finset.sum_mul, mul_assoc]

lemma schur_le {m : Link4 L T → Link4 L T → ℝ} (m0 : ∀ e e', 0 ≤ m e e')
    (symm : ∀ e e', m e e' = m e' e) {p : ℝ} (row : ∀ e, ∑ e', m e e' ≤ p)
    (v : Direction L T → ℝ) :
    ∑ e, ∑ e', m e e' * (linkLength v e * linkLength v e') ≤ p * ∑ j, v j ^ 2 := by
  have half : ∑ e, ∑ e', m e e' * (linkLength v e * linkLength v e') ≤
      ∑ e, ∑ e', (1 / 2 * (m e e' * linkLength v e ^ 2) + 1 / 2 * (m e e' * linkLength v e' ^ 2)) :=
    Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun e' _ => by
      nlinarith [mul_nonneg (m0 e e') (sq_nonneg (linkLength v e - linkLength v e'))]
  have flip : ∑ e, ∑ e', m e e' * linkLength v e' ^ 2 = ∑ e, ∑ e', m e e' * linkLength v e ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => by rw [symm]
  refine half.trans ?_
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have flat : ∑ j, v j ^ 2 = ∑ e, ∑ c, v (e, c) ^ 2 := Fintype.sum_prod_type _
  rw [flip, ← add_mul, add_halves, one_mul, flat, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← Finset.sum_mul, linkLength_sq]
  exact mul_le_mul_of_nonneg_right (row e) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem window_cut {β lam s p : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) (V : Config4 L T)
    {χ : ι → Link4 (2 * L) (2 * T) → ℝ} (one : ∀ e, ∑ a, χ a e ^ 2 = 1)
    (paired : ∀ a (c : Link4 L T), χ a (liftCorner4 c.1, c.2) = χ a (far c))
    (row : ∀ e, ∑ e', (β * touch e e' + s * meet (corners L T) e e') * (1 - windowOverlap χ e e') ≤ p)
    (U : Fine L T) (v : Direction (2 * L) (2 * T) → ℝ) :
    ∑ a, gaugedStiffness (blockAction β lam V) (corners L T) s U (fun j => χ a j.1 * v j) ≤
      gaugedStiffness (blockAction β lam V) (corners L T) s U v + p * ∑ j, v j ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_left (plaquette_cut_le (two_le L) (two_le T) one U v) hβ
  have h2 := mul_le_mul_of_nonneg_left (turn_cut_le (corners L T) one U v) hs
  have h3 := schur_le (m := fun e e' => (β * touch e e' + s * meet (corners L T) e e') *
    (1 - windowOverlap χ e e')) (fun e e' => mul_nonneg (add_nonneg (mul_nonneg hβ (touch_nonneg _ _))
      (mul_nonneg hs (meet_nonneg _ _ _))) (windowOverlap_le_one one e e')) (fun e e' => by
        rw [touch_comm, meet_comm, windowOverlap_comm]) row v
  have h4 : ∑ e, ∑ e', (β * touch e e' + s * meet (corners L T) e e') * (1 - windowOverlap χ e e') *
      (linkLength v e * linkLength v e') =
      β * ∑ e, ∑ e', touch e e' * (1 - windowOverlap χ e e') * (linkLength v e * linkLength v e') +
        s * ∑ e, ∑ e', meet (corners L T) e e' * (1 - windowOverlap χ e e') *
          (linkLength v e * linkLength v e') := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e' _ => by ring
  have pins : ∑ a, ∑ c, (pinAction V c).stiffness U (fun j => χ a j.1 * v j) =
      ∑ c, (pinAction V c).stiffness U v := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => pin_cut V one paired c U v
  have faces : ∑ x, ∑ q ∈ plaqPairs4, (∑ a, (plaquetteAction x q).stiffness U (fun j => χ a j.1 * v j) -
      (plaquetteAction x q).stiffness U v) =
      ∑ a, ∑ x, ∑ q ∈ plaqPairs4, (plaquetteAction x q).stiffness U (fun j => χ a j.1 * v j) -
        ∑ x, ∑ q ∈ plaqPairs4, (plaquetteAction x q).stiffness U v := by
    simp_rw [Finset.sum_sub_distrib]
    congr 1
    exact (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm
  rw [faces] at h1
  rw [h4] at h3
  unfold gaugedStiffness
  simp_rw [blockAction_stiffness, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [pins]
  linarith

end YMMassGap.WeakCoupling
