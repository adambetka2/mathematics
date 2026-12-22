module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

namespace Results.YMFrontierPush.SimplicialBrickwork

structure LowerTriShear where
  s : ℤ
  a10 : ℤ
  a20 : ℤ
  a21 : ℤ
  a30 : ℤ
  a31 : ℤ
  a32 : ℤ
deriving DecidableEq, Repr

abbrev Vec4 := Fin 4 → ℤ

abbrev Vec4T := ℤ × ℤ × ℤ × ℤ

abbrev Res (s : ℕ) := Fin s × Fin s × Fin s × Fin s

def tupleToVec (t : Vec4T) : Vec4
  | ⟨0, _⟩ => t.1
  | ⟨1, _⟩ => t.2.1
  | ⟨2, _⟩ => t.2.2.1
  | ⟨3, _⟩ => t.2.2.2

def vecToTuple (v : Vec4) : Vec4T :=
  (v 0, v 1, v 2, v 3)

def coordT (t : Vec4T) : Fin 4 → ℤ
  | ⟨0, _⟩ => t.1
  | ⟨1, _⟩ => t.2.1
  | ⟨2, _⟩ => t.2.2.1
  | ⟨3, _⟩ => t.2.2.2

def resToTuple {s : ℕ} (r : Res s) : Vec4T :=
  ((r.1.val : ℤ), (r.2.1.val : ℤ), (r.2.2.1.val : ℤ), (r.2.2.2.val : ℤ))

def resToVec {s : ℕ} (r : Res s) : Vec4 :=
  tupleToVec (resToTuple r)

lemma vecToTuple_tupleToVec (t : Vec4T) : vecToTuple (tupleToVec t) = t := rfl

lemma tupleToVec_vecToTuple (v : Vec4) : tupleToVec (vecToTuple v) = v := by
  funext i
  fin_cases i <;> rfl

lemma tupleToVec_injective : Function.Injective tupleToVec :=
  Function.LeftInverse.injective vecToTuple_tupleToVec

lemma coordT_eq_tupleToVec (t : Vec4T) (i : Fin 4) : coordT t i = tupleToVec t i := by
  fin_cases i <;> rfl

lemma coordT_vecToTuple (v : Vec4) (i : Fin 4) : coordT (vecToTuple v) i = v i := by
  fin_cases i <;> rfl

def LowerTriShear.applyT (M : LowerTriShear) (n : Vec4T) : Vec4T :=
  (M.s * n.1,
   M.a10 * n.1 + M.s * n.2.1,
   M.a20 * n.1 + M.a21 * n.2.1 + M.s * n.2.2.1,
   M.a30 * n.1 + M.a31 * n.2.1 + M.a32 * n.2.2.1 + M.s * n.2.2.2)

def LowerTriShear.apply (M : LowerTriShear) (n : Vec4) : Vec4 :=
  tupleToVec (M.applyT (vecToTuple n))

@[simp] lemma LowerTriShear.apply_0 (M : LowerTriShear) (n : Vec4) :
    M.apply n 0 = M.s * n 0 := rfl

@[simp] lemma LowerTriShear.apply_1 (M : LowerTriShear) (n : Vec4) :
    M.apply n 1 = M.a10 * n 0 + M.s * n 1 := rfl

@[simp] lemma LowerTriShear.apply_2 (M : LowerTriShear) (n : Vec4) :
    M.apply n 2 = M.a20 * n 0 + M.a21 * n 1 + M.s * n 2 := rfl

@[simp] lemma LowerTriShear.apply_3 (M : LowerTriShear) (n : Vec4) :
    M.apply n 3 = M.a30 * n 0 + M.a31 * n 1 + M.a32 * n 2 + M.s * n 3 := rfl

lemma LowerTriShear.apply_tupleToVec (M : LowerTriShear) (n : Vec4T) :
    M.apply (tupleToVec n) = tupleToVec (M.applyT n) := rfl

lemma LowerTriShear.apply_zero (M : LowerTriShear) : M.apply 0 = 0 := by
  funext i
  fin_cases i <;> simp [LowerTriShear.apply, LowerTriShear.applyT, tupleToVec, vecToTuple]

lemma LowerTriShear.apply_add (M : LowerTriShear) (n₁ n₂ : Vec4) :
    M.apply (n₁ + n₂) = M.apply n₁ + M.apply n₂ := by
  funext i
  fin_cases i <;>
    (simp only [Pi.add_apply, LowerTriShear.apply, LowerTriShear.applyT, tupleToVec, vecToTuple];
     ring)

lemma LowerTriShear.apply_sub (M : LowerTriShear) (n₁ n₂ : Vec4) :
    M.apply (n₁ - n₂) = M.apply n₁ - M.apply n₂ := by
  funext i
  fin_cases i <;>
    (simp only [Pi.sub_apply, LowerTriShear.apply, LowerTriShear.applyT, tupleToVec, vecToTuple];
     ring)

lemma LowerTriShear.apply_injective (M : LowerTriShear) (hs : M.s ≠ 0) :
    Function.Injective M.apply := by
  intro n₁ n₂ h
  have h0 : n₁ 0 = n₂ 0 := by
    have := congrFun h 0
    simp only [LowerTriShear.apply_0] at this
    exact mul_left_cancel₀ hs this
  have h1 : n₁ 1 = n₂ 1 := by
    have := congrFun h 1
    simp only [LowerTriShear.apply_1, h0, add_right_inj] at this
    exact mul_left_cancel₀ hs this
  have h2 : n₁ 2 = n₂ 2 := by
    have := congrFun h 2
    simp only [LowerTriShear.apply_2, h0, h1, add_right_inj] at this
    exact mul_left_cancel₀ hs this
  have h3 : n₁ 3 = n₂ 3 := by
    have := congrFun h 3
    simp only [LowerTriShear.apply_3, h0, h1, h2, add_right_inj] at this
    exact mul_left_cancel₀ hs this
  funext i
  fin_cases i <;> assumption

def unitVec (a : Fin 4) : Vec4 := fun i => if i = a then 1 else 0

def closedBrick (M : LowerTriShear) (n : Vec4) : Set Vec4 :=
  { x | ∀ i : Fin 4, 0 ≤ x i - M.apply n i ∧ x i - M.apply n i ≤ M.s }

def halfOpenTile (M : LowerTriShear) (n : Vec4) : Set Vec4 :=
  { x | ∀ i : Fin 4, 0 ≤ x i - M.apply n i ∧ x i - M.apply n i < M.s }

lemma halfOpenTile_subset_closedBrick (M : LowerTriShear) (n : Vec4) :
    halfOpenTile M n ⊆ closedBrick M n :=
  fun _ hx i => ⟨(hx i).1, le_of_lt (hx i).2⟩

def linkInBrick (M : LowerTriShear) (n x : Vec4) (a : Fin 4) : Prop :=
  x ∈ closedBrick M n ∧ (x + unitVec a) ∈ closedBrick M n

def plaqInBrick (M : LowerTriShear) (n x : Vec4) (a b : Fin 4) : Prop :=
  x ∈ closedBrick M n ∧
  (x + unitVec a) ∈ closedBrick M n ∧
  (x + unitVec b) ∈ closedBrick M n ∧
  (x + unitVec a + unitVec b) ∈ closedBrick M n

def isK4Corner (M : LowerTriShear) (n x : Vec4) : Prop :=
  ∀ i : Fin 4, x i - M.apply n i = 0 ∨ x i - M.apply n i = M.s

lemma isK4Corner_mem_closedBrick {M : LowerTriShear} (hs : 0 ≤ M.s) {n x : Vec4}
    (hk : isK4Corner M n x) : x ∈ closedBrick M n := by
  intro i
  rcases hk i with h0 | hs' <;> omega

def interLo (M : LowerTriShear) (n₁ n₂ : Vec4) (i : Fin 4) : ℤ :=
  max (M.apply n₁ i) (M.apply n₂ i)

def interHi (M : LowerTriShear) (n₁ n₂ : Vec4) (i : Fin 4) : ℤ :=
  min (M.apply n₁ i + M.s) (M.apply n₂ i + M.s)

lemma mem_closedBrick_inter_iff (M : LowerTriShear) (n₁ n₂ y : Vec4) :
    y ∈ closedBrick M n₁ ∩ closedBrick M n₂ ↔
      ∀ i : Fin 4, interLo M n₁ n₂ i ≤ y i ∧ y i ≤ interHi M n₁ n₂ i := by
  simp only [Set.mem_inter_iff, closedBrick, Set.mem_ofPred_eq, interLo, interHi,
    max_le_iff, le_min_iff]
  constructor
  · intro ⟨h1, h2⟩ i
    have a := h1 i
    have b := h2 i
    omega
  · intro h
    constructor <;> intro i <;> have := h i <;> omega

def contactDim (M : LowerTriShear) (n₁ n₂ : Vec4) : ℕ :=
  (Finset.univ.filter fun i : Fin 4 => interLo M n₁ n₂ i < interHi M n₁ n₂ i).card

def contactEqCount (M : LowerTriShear) (n₁ n₂ : Vec4) : ℕ :=
  (Finset.univ.filter fun i : Fin 4 => interLo M n₁ n₂ i = interHi M n₁ n₂ i).card

lemma contactDim_add_contactEqCount {M : LowerTriShear} {x n₁ n₂ : Vec4}
    (h1 : x ∈ closedBrick M n₁) (h2 : x ∈ closedBrick M n₂) :
    contactDim M n₁ n₂ + contactEqCount M n₁ n₂ = 4 := by
  have hle : ∀ i : Fin 4, interLo M n₁ n₂ i ≤ interHi M n₁ n₂ i := by
    intro i
    have hxy := (mem_closedBrick_inter_iff M n₁ n₂ x).mp ⟨h1, h2⟩ i
    omega
  unfold contactDim contactEqCount
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_four, Fin.sum_univ_four]
  have h0 := hle 0; have h1' := hle 1; have h2' := hle 2; have h3 := hle 3
  split_ifs <;> omega

private lemma not_interLo_lt_interHi_of_shift {s a b : ℤ} (hs : 0 < s) (c : ℤ)
    (hne : a ≠ b) : ¬ (max (c + s * a) (c + s * b) < min (c + s * a + s) (c + s * b + s)) := by
  rw [not_lt]
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 : a + 1 ≤ b := by omega
    exact le_trans (min_le_left _ _) (le_trans (by nlinarith) (le_max_right _ _))
  · have h1 : b + 1 ≤ a := by omega
    exact le_trans (min_le_right _ _) (le_trans (by nlinarith) (le_max_left _ _))

lemma contactDim_le_three_of_ne {M : LowerTriShear} (hs : 0 < M.s) {n₁ n₂ : Vec4}
    (hne : n₁ ≠ n₂) : contactDim M n₁ n₂ ≤ 3 := by
  have hnot_lt : ∃ i : Fin 4, ¬ (interLo M n₁ n₂ i < interHi M n₁ n₂ i) := by
    by_cases h0 : n₁ 0 = n₂ 0
    · by_cases h1 : n₁ 1 = n₂ 1
      · by_cases h2 : n₁ 2 = n₂ 2
        · have h3 : n₁ 3 ≠ n₂ 3 := fun h3 => hne (by funext i; fin_cases i <;> assumption)
          refine ⟨3, ?_⟩
          simpa only [interLo, interHi, LowerTriShear.apply_3, h0, h1, h2] using
            not_interLo_lt_interHi_of_shift hs (M.a30 * n₂ 0 + M.a31 * n₂ 1 + M.a32 * n₂ 2) h3
        · refine ⟨2, ?_⟩
          simpa only [interLo, interHi, LowerTriShear.apply_2, h0, h1] using
            not_interLo_lt_interHi_of_shift hs (M.a20 * n₂ 0 + M.a21 * n₂ 1) h2
      · refine ⟨1, ?_⟩
        simpa only [interLo, interHi, LowerTriShear.apply_1, h0] using
          not_interLo_lt_interHi_of_shift hs (M.a10 * n₂ 0) h1
    · refine ⟨0, ?_⟩
      simpa only [interLo, interHi, LowerTriShear.apply_0, zero_add] using
        not_interLo_lt_interHi_of_shift hs 0 h0
  rcases hnot_lt with ⟨i, hi⟩
  have hlt :
      (Finset.univ.filter fun j : Fin 4 => interLo M n₁ n₂ j < interHi M n₁ n₂ j) ⊂
      (Finset.univ : Finset (Fin 4)) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have : i ∈ Finset.univ.filter (fun j : Fin 4 => interLo M n₁ n₂ j < interHi M n₁ n₂ j) := by
      rw [heq]; exact Finset.mem_univ i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact hi this
  have hcard := Finset.card_lt_card hlt
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  exact Nat.lt_succ_iff.mp hcard

private lemma int_div_unique {s : ℤ} (hs : 0 < s) (t a b : ℤ)
    (ha0 : 0 ≤ t - s * a) (ha1 : t - s * a < s)
    (hb0 : 0 ≤ t - s * b) (hb1 : t - s * b < s) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : a + 1 ≤ b := by omega
    nlinarith
  · have : b + 1 ≤ a := by omega
    nlinarith

def tileIndexT (M : LowerTriShear) (x : Vec4T) : Vec4T :=
  let q0 := x.1 / M.s
  let q1 := (x.2.1 - M.a10 * q0) / M.s
  let q2 := (x.2.2.1 - M.a20 * q0 - M.a21 * q1) / M.s
  let q3 := (x.2.2.2 - M.a30 * q0 - M.a31 * q1 - M.a32 * q2) / M.s
  (q0, q1, q2, q3)

def tileIndex (M : LowerTriShear) (x : Vec4) : Vec4 :=
  tupleToVec (tileIndexT M (vecToTuple x))

def tileResidue (M : LowerTriShear) (x : Vec4) : Vec4 :=
  x - M.apply (tileIndex M x)

lemma tileResidue_add_apply_tileIndex (M : LowerTriShear) (x : Vec4) :
    tileResidue M x + M.apply (tileIndex M x) = x := by
  funext i
  simp [tileResidue]

lemma mem_halfOpenTile_tileIndex (M : LowerTriShear) (hs : 0 < M.s) (x : Vec4) :
    x ∈ halfOpenTile M (tileIndex M x) := by
  have hs0 : M.s ≠ 0 := by omega
  intro i
  fin_cases i
  · change 0 ≤ x 0 - M.s * (x 0 / M.s) ∧ x 0 - M.s * (x 0 / M.s) < M.s
    have hdiv := Int.mul_ediv_add_emod (x 0) M.s
    have h0 := Int.emod_nonneg (x 0) hs0
    have h1 := Int.emod_lt_of_pos (x 0) hs
    omega
  · set q0 := x 0 / M.s
    set t1 := x 1 - M.a10 * q0
    change 0 ≤ x 1 - (M.a10 * q0 + M.s * (t1 / M.s)) ∧
           x 1 - (M.a10 * q0 + M.s * (t1 / M.s)) < M.s
    have hdiv := Int.mul_ediv_add_emod t1 M.s
    have h0 := Int.emod_nonneg t1 hs0
    have h1 := Int.emod_lt_of_pos t1 hs
    omega
  · set q0 := x 0 / M.s
    set q1 := (x 1 - M.a10 * q0) / M.s
    set t2 := x 2 - M.a20 * q0 - M.a21 * q1
    change 0 ≤ x 2 - (M.a20 * q0 + M.a21 * q1 + M.s * (t2 / M.s)) ∧
           x 2 - (M.a20 * q0 + M.a21 * q1 + M.s * (t2 / M.s)) < M.s
    have hdiv := Int.mul_ediv_add_emod t2 M.s
    have h0 := Int.emod_nonneg t2 hs0
    have h1 := Int.emod_lt_of_pos t2 hs
    omega
  · set q0 := x 0 / M.s
    set q1 := (x 1 - M.a10 * q0) / M.s
    set q2 := (x 2 - M.a20 * q0 - M.a21 * q1) / M.s
    set t3 := x 3 - M.a30 * q0 - M.a31 * q1 - M.a32 * q2
    change 0 ≤ x 3 - (M.a30 * q0 + M.a31 * q1 + M.a32 * q2 + M.s * (t3 / M.s)) ∧
           x 3 - (M.a30 * q0 + M.a31 * q1 + M.a32 * q2 + M.s * (t3 / M.s)) < M.s
    have hdiv := Int.mul_ediv_add_emod t3 M.s
    have h0 := Int.emod_nonneg t3 hs0
    have h1 := Int.emod_lt_of_pos t3 hs
    omega

theorem lowerTri_exact_partition (M : LowerTriShear) (hs : 0 < M.s) (x : Vec4) :
    ∃! n : Vec4, x ∈ halfOpenTile M n := by
  refine ⟨tileIndex M x, mem_halfOpenTile_tileIndex M hs x, ?_⟩
  intro n hn
  have hm := mem_halfOpenTile_tileIndex M hs x
  set m := tileIndex M x
  have h0 : n 0 = m 0 := by
    have a := hn 0; have b := hm 0
    simp only [LowerTriShear.apply_0] at a b
    exact int_div_unique hs (x 0) (n 0) (m 0) a.1 a.2 b.1 b.2
  have h1 : n 1 = m 1 := by
    have a := hn 1; have b := hm 1
    simp only [LowerTriShear.apply_1, h0] at a b
    exact int_div_unique hs (x 1 - M.a10 * m 0) (n 1) (m 1)
      (by linarith) (by linarith) (by linarith) (by linarith)
  have h2 : n 2 = m 2 := by
    have a := hn 2; have b := hm 2
    simp only [LowerTriShear.apply_2, h0, h1] at a b
    exact int_div_unique hs (x 2 - M.a20 * m 0 - M.a21 * m 1) (n 2) (m 2)
      (by linarith) (by linarith) (by linarith) (by linarith)
  have h3 : n 3 = m 3 := by
    have a := hn 3; have b := hm 3
    simp only [LowerTriShear.apply_3, h0, h1, h2] at a b
    exact int_div_unique hs (x 3 - M.a30 * m 0 - M.a31 * m 1 - M.a32 * m 2) (n 3) (m 3)
      (by linarith) (by linarith) (by linarith) (by linarith)
  funext i
  fin_cases i <;> assumption

lemma tileResidue_mem_box (M : LowerTriShear) (hs : 0 < M.s) (x : Vec4) (i : Fin 4) :
    0 ≤ tileResidue M x i ∧ tileResidue M x i < M.s :=
  mem_halfOpenTile_tileIndex M hs x i

def tileResidueFin (M : LowerTriShear) (s : ℕ) (hMs : M.s = (s : ℤ)) (hs : 0 < s) (x : Vec4) :
    Res s :=
  (⟨(tileResidue M x 0).toNat, by have := tileResidue_mem_box M (by omega) x 0; omega⟩,
   ⟨(tileResidue M x 1).toNat, by have := tileResidue_mem_box M (by omega) x 1; omega⟩,
   ⟨(tileResidue M x 2).toNat, by have := tileResidue_mem_box M (by omega) x 2; omega⟩,
   ⟨(tileResidue M x 3).toNat, by have := tileResidue_mem_box M (by omega) x 3; omega⟩)

lemma resToVec_tileResidueFin (M : LowerTriShear) (s : ℕ) (hMs : M.s = (s : ℤ)) (hs : 0 < s)
    (x : Vec4) :
    resToVec (tileResidueFin M s hMs hs x) = tileResidue M x := by
  have hpos : 0 < M.s := by omega
  funext i
  fin_cases i
  · have := tileResidue_mem_box M hpos x 0
    change ((tileResidue M x 0).toNat : ℤ) = tileResidue M x 0; omega
  · have := tileResidue_mem_box M hpos x 1
    change ((tileResidue M x 1).toNat : ℤ) = tileResidue M x 1; omega
  · have := tileResidue_mem_box M hpos x 2
    change ((tileResidue M x 2).toNat : ℤ) = tileResidue M x 2; omega
  · have := tileResidue_mem_box M hpos x 3
    change ((tileResidue M x 3).toNat : ℤ) = tileResidue M x 3; omega

def coordCands (s t : ℤ) : List ℤ :=
  let q := t / s
  if t % s = 0 then [q - 1, q] else [q]

lemma coordCands_nodup (s t : ℤ) : (coordCands s t).Nodup := by
  unfold coordCands
  split_ifs
  · simp [List.nodup_cons]
  · exact List.nodup_singleton _

lemma mem_coordCands_iff {s t n : ℤ} (hs : 0 < s) :
    n ∈ coordCands s t ↔ 0 ≤ t - s * n ∧ t - s * n ≤ s := by
  have hdiv : s * (t / s) + t % s = t := Int.mul_ediv_add_emod t s
  have hmod0 : 0 ≤ t % s := Int.emod_nonneg t (by omega)
  have hmod1 : t % s < s := Int.emod_lt_of_pos t hs
  unfold coordCands
  split_ifs with h0
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl) <;> constructor <;> nlinarith
    · intro ⟨h1, h2⟩
      have hlo : t / s - 1 ≤ n := by
        by_contra hc
        have : n + 1 ≤ t / s - 1 := by omega
        nlinarith
      have hhi : n ≤ t / s := by
        by_contra hc
        have : t / s + 1 ≤ n := by omega
        nlinarith
      omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro rfl; constructor <;> nlinarith
    · intro ⟨h1, h2⟩
      have hpos : 0 < t % s := by omega
      have hlo : t / s ≤ n := by
        by_contra hc
        have : n + 1 ≤ t / s := by omega
        nlinarith
      have hhi : n ≤ t / s := by
        by_contra hc
        have : t / s + 1 ≤ n := by omega
        nlinarith
      omega

def candBricksT (M : LowerTriShear) (x : Vec4T) : List Vec4T :=
  (coordCands M.s x.1).flatMap fun n0 =>
  (coordCands M.s (x.2.1 - M.a10 * n0)).flatMap fun n1 =>
  (coordCands M.s (x.2.2.1 - M.a20 * n0 - M.a21 * n1)).flatMap fun n2 =>
  (coordCands M.s (x.2.2.2 - M.a30 * n0 - M.a31 * n1 - M.a32 * n2)).map fun n3 =>
    (n0, n1, n2, n3)

def candBricks (M : LowerTriShear) (x : Vec4) : List Vec4 :=
  (candBricksT M (vecToTuple x)).map tupleToVec

private lemma nodup_flatMap_of_disjoint {α β : Type*} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a₁ a₂, a₁ ≠ a₂ → ∀ b, b ∈ f a₁ → b ∉ f a₂) :
    (l.flatMap f).Nodup :=
  List.nodup_flatMap.mpr ⟨hf, hl.imp fun hne b hb1 hb2 => hdisj _ _ hne b hb1 hb2⟩

lemma candBricksT_nodup (M : LowerTriShear) (x : Vec4T) : (candBricksT M x).Nodup := by
  unfold candBricksT
  refine nodup_flatMap_of_disjoint (coordCands_nodup _ _) (fun n0 _ => ?_) ?_
  · refine nodup_flatMap_of_disjoint (coordCands_nodup _ _) (fun n1 _ => ?_) ?_
    · refine nodup_flatMap_of_disjoint (coordCands_nodup _ _) (fun n2 _ => ?_) ?_
      · exact (coordCands_nodup _ _).map (fun _ _ h => by simpa using h)
      · intro a₁ a₂ hne b hb1 hb2
        simp only [List.mem_map] at hb1 hb2
        rcases hb1 with ⟨_, _, rfl⟩
        rcases hb2 with ⟨_, _, h⟩
        have hproj : a₂ = a₁ := congrArg (fun p : Vec4T => p.2.2.1) h
        exact hne hproj.symm
    · intro a₁ a₂ hne b hb1 hb2
      simp only [List.mem_flatMap, List.mem_map] at hb1 hb2
      rcases hb1 with ⟨_, _, _, _, rfl⟩
      rcases hb2 with ⟨_, _, _, _, h⟩
      have hproj : a₂ = a₁ := congrArg (fun p : Vec4T => p.2.1) h
      exact hne hproj.symm
  · intro a₁ a₂ hne b hb1 hb2
    simp only [List.mem_flatMap, List.mem_map] at hb1 hb2
    rcases hb1 with ⟨_, _, _, _, _, _, rfl⟩
    rcases hb2 with ⟨_, _, _, _, _, _, h⟩
    have hproj : a₂ = a₁ := congrArg (fun p : Vec4T => p.1) h
    exact hne hproj.symm

lemma candBricks_nodup (M : LowerTriShear) (x : Vec4) : (candBricks M x).Nodup :=
  (candBricksT_nodup M (vecToTuple x)).map tupleToVec_injective

lemma mem_candBricksT_iff (M : LowerTriShear) (hs : 0 < M.s) (x n : Vec4T) :
    n ∈ candBricksT M x ↔ tupleToVec x ∈ closedBrick M (tupleToVec n) := by
  rcases x with ⟨x0, x1, x2, x3⟩
  rcases n with ⟨n0, n1, n2, n3⟩
  unfold candBricksT
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨m0, hm0, m1, hm1, m2, hm2, m3, hm3, rfl, rfl, rfl, rfl⟩
    rw [mem_coordCands_iff hs] at hm0 hm1 hm2 hm3
    intro i
    fin_cases i
    · change 0 ≤ x0 - M.s * m0 ∧ x0 - M.s * m0 ≤ M.s; exact hm0
    · change 0 ≤ x1 - (M.a10 * m0 + M.s * m1) ∧ x1 - (M.a10 * m0 + M.s * m1) ≤ M.s; omega
    · change 0 ≤ x2 - (M.a20 * m0 + M.a21 * m1 + M.s * m2) ∧
             x2 - (M.a20 * m0 + M.a21 * m1 + M.s * m2) ≤ M.s; omega
    · change 0 ≤ x3 - (M.a30 * m0 + M.a31 * m1 + M.a32 * m2 + M.s * m3) ∧
             x3 - (M.a30 * m0 + M.a31 * m1 + M.a32 * m2 + M.s * m3) ≤ M.s; omega
  · intro hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    simp only [tupleToVec, LowerTriShear.apply_0, LowerTriShear.apply_1,
      LowerTriShear.apply_2, LowerTriShear.apply_3] at h0 h1 h2 h3
    refine ⟨n0, (mem_coordCands_iff hs).mpr h0,
      n1, (mem_coordCands_iff hs).mpr (by omega),
      n2, (mem_coordCands_iff hs).mpr (by omega),
      n3, (mem_coordCands_iff hs).mpr (by omega), rfl, rfl, rfl, rfl⟩

lemma mem_candBricks_iff (M : LowerTriShear) (hs : 0 < M.s) (x n : Vec4) :
    n ∈ candBricks M x ↔ x ∈ closedBrick M n := by
  unfold candBricks
  simp only [List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have := (mem_candBricksT_iff M hs (vecToTuple x) t).mp ht
    rwa [tupleToVec_vecToTuple] at this
  · intro hx
    refine ⟨vecToTuple n, ?_, tupleToVec_vecToTuple n⟩
    rw [mem_candBricksT_iff M hs, tupleToVec_vecToTuple, tupleToVec_vecToTuple]
    exact hx

def linkPredT (M : LowerTriShear) (x : Vec4T) (a : Fin 4) (n : Vec4T) : Bool :=
  let o := M.applyT n
  decide (coordT x a - coordT o a < M.s)

def plaqPredT (M : LowerTriShear) (x : Vec4T) (a b : Fin 4) (n : Vec4T) : Bool :=
  let o := M.applyT n
  if a = b then
    decide (coordT x a - coordT o a + 2 ≤ M.s)
  else
    decide (coordT x a - coordT o a < M.s) && decide (coordT x b - coordT o b < M.s)

def k4PredT (M : LowerTriShear) (x n : Vec4T) : Bool :=
  let o := M.applyT n
  let isEnd (d : ℤ) : Bool := decide (d = 0) || decide (d = M.s)
  isEnd (x.1 - o.1) && isEnd (x.2.1 - o.2.1) &&
  isEnd (x.2.2.1 - o.2.2.1) && isEnd (x.2.2.2 - o.2.2.2)

def contactDimT (M : LowerTriShear) (n₁ n₂ : Vec4T) : ℕ :=
  let o1 := M.applyT n₁
  let o2 := M.applyT n₂
  let lt1 (a b : ℤ) : ℕ := if max a b < min (a + M.s) (b + M.s) then 1 else 0
  lt1 o1.1 o2.1 + lt1 o1.2.1 o2.2.1 + lt1 o1.2.2.1 o2.2.2.1 + lt1 o1.2.2.2 o2.2.2.2

lemma contactDimT_eq_contactDim (M : LowerTriShear) (n₁ n₂ : Vec4) :
    contactDimT M (vecToTuple n₁) (vecToTuple n₂) = contactDim M n₁ n₂ := by
  unfold contactDim contactDimT
  rw [Finset.card_filter, Fin.sum_univ_four]
  simp only [interLo, interHi, LowerTriShear.apply, LowerTriShear.applyT, tupleToVec, vecToTuple]
  rfl

lemma linkPredT_iff {M : LowerTriShear} {x n : Vec4} (hx : x ∈ closedBrick M n) (a : Fin 4) :
    linkPredT M (vecToTuple x) a (vecToTuple n) = true ↔ linkInBrick M n x a := by
  unfold linkPredT linkInBrick
  dsimp only
  simp only [decide_eq_true_eq]
  have hxa : coordT (vecToTuple x) a = x a := coordT_vecToTuple x a
  have hoa : coordT (M.applyT (vecToTuple n)) a = M.apply n a := by
    rw [coordT_eq_tupleToVec]; rfl
  rw [hxa, hoa]
  constructor
  · intro hlt
    refine ⟨hx, fun i => ?_⟩
    have hi := hx i
    by_cases hia : i = a
    · subst hia
      simp only [Pi.add_apply, unitVec, ↓reduceIte]
      omega
    · simp only [Pi.add_apply, unitVec, hia, ↓reduceIte, add_zero]
      exact hi
  · intro ⟨_, hstep⟩
    have ha := hstep a
    simp only [Pi.add_apply, unitVec, ↓reduceIte] at ha
    omega

lemma plaqPredT_iff {M : LowerTriShear} {x n : Vec4} (hx : x ∈ closedBrick M n) (a b : Fin 4) :
    plaqPredT M (vecToTuple x) a b (vecToTuple n) = true ↔ plaqInBrick M n x a b := by
  unfold plaqPredT plaqInBrick
  dsimp only
  have hxa : coordT (vecToTuple x) a = x a := coordT_vecToTuple x a
  have hxb : coordT (vecToTuple x) b = x b := coordT_vecToTuple x b
  have hoa : coordT (M.applyT (vecToTuple n)) a = M.apply n a := by
    rw [coordT_eq_tupleToVec]; rfl
  have hob : coordT (M.applyT (vecToTuple n)) b = M.apply n b := by
    rw [coordT_eq_tupleToVec]; rfl
  rw [hxa, hxb, hoa, hob]
  split_ifs with hab
  · subst hab
    simp only [decide_eq_true_eq]
    constructor
    · intro hle
      refine ⟨hx, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
      · have hi := hx i
        by_cases hia : i = a
        · subst hia; simp only [Pi.add_apply, unitVec, ↓reduceIte]; omega
        · simp only [Pi.add_apply, unitVec, hia, ↓reduceIte, add_zero]; exact hi
    · intro ⟨_, _, _, hab'⟩
      have ha := hab' a
      simp only [Pi.add_apply, unitVec, ↓reduceIte] at ha
      omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hlta, hltb⟩
      refine ⟨hx, fun i => ?_, fun i => ?_, fun i => ?_⟩
      · have hi := hx i
        by_cases hia : i = a
        · subst hia; simp only [Pi.add_apply, unitVec, ↓reduceIte]; omega
        · simp only [Pi.add_apply, unitVec, hia, ↓reduceIte, add_zero]; exact hi
      · have hi := hx i
        by_cases hib : i = b
        · subst hib; simp only [Pi.add_apply, unitVec, ↓reduceIte]; omega
        · simp only [Pi.add_apply, unitVec, hib, ↓reduceIte, add_zero]; exact hi
      · have hi := hx i
        by_cases hia : i = a
        · subst hia
          have : i ≠ b := hab
          simp only [Pi.add_apply, unitVec, ↓reduceIte, this, add_zero]; omega
        · by_cases hib : i = b
          · subst hib
            simp only [Pi.add_apply, unitVec, hia, ↓reduceIte, add_zero]; omega
          · simp only [Pi.add_apply, unitVec, hia, hib, ↓reduceIte, add_zero]; exact hi
    · intro ⟨_, hstepa, hstepb, _⟩
      have ha := hstepa a
      have hb := hstepb b
      simp only [Pi.add_apply, unitVec, ↓reduceIte] at ha hb
      omega

lemma k4PredT_iff (M : LowerTriShear) (x n : Vec4) :
    k4PredT M (vecToTuple x) (vecToTuple n) = true ↔ isK4Corner M n x := by
  unfold k4PredT isK4Corner
  dsimp only
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  simp only [LowerTriShear.applyT, vecToTuple]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro h
    exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩

def candLinkBricksT (M : LowerTriShear) (x : Vec4T) (a : Fin 4) : List Vec4T :=
  (candBricksT M x).filter (linkPredT M x a)

def candPlaqBricksT (M : LowerTriShear) (x : Vec4T) (a b : Fin 4) : List Vec4T :=
  (candBricksT M x).filter (plaqPredT M x a b)

def candK4BricksT (M : LowerTriShear) (x : Vec4T) : List Vec4T :=
  (candBricksT M x).filter (k4PredT M x)

def vertexBricks (M : LowerTriShear) (x : Vec4) : Finset Vec4 :=
  ⟨↑(candBricks M x), candBricks_nodup M x⟩

def linkBricks (M : LowerTriShear) (x : Vec4) (a : Fin 4) : Finset Vec4 :=
  ⟨↑((candLinkBricksT M (vecToTuple x) a).map tupleToVec),
    ((candBricksT_nodup M (vecToTuple x)).filter _).map tupleToVec_injective⟩

def plaqBricks (M : LowerTriShear) (x : Vec4) (a b : Fin 4) : Finset Vec4 :=
  ⟨↑((candPlaqBricksT M (vecToTuple x) a b).map tupleToVec),
    ((candBricksT_nodup M (vecToTuple x)).filter _).map tupleToVec_injective⟩

def k4CornerBricks (M : LowerTriShear) (x : Vec4) : Finset Vec4 :=
  ⟨↑((candK4BricksT M (vecToTuple x)).map tupleToVec),
    ((candBricksT_nodup M (vecToTuple x)).filter _).map tupleToVec_injective⟩

lemma mem_vertexBricks (M : LowerTriShear) (hs : 0 < M.s) (x n : Vec4) :
    n ∈ vertexBricks M x ↔ x ∈ closedBrick M n :=
  mem_candBricks_iff M hs x n

lemma closedBrick_set_eq_vertexBricks (M : LowerTriShear) (hs : 0 < M.s) (x : Vec4) :
    { n : Vec4 | x ∈ closedBrick M n } = ↑(vertexBricks M x) := by
  ext n
  exact (mem_vertexBricks M hs x n).symm

lemma mem_linkBricks (M : LowerTriShear) (hs : 0 < M.s) (x n : Vec4) (a : Fin 4) :
    n ∈ linkBricks M x a ↔ linkInBrick M n x a := by
  change n ∈ (candLinkBricksT M (vecToTuple x) a).map tupleToVec ↔ linkInBrick M n x a
  unfold candLinkBricksT
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨t, ⟨ht, hp⟩, rfl⟩
    have hx : x ∈ closedBrick M (tupleToVec t) := by
      have := (mem_candBricksT_iff M hs (vecToTuple x) t).mp ht
      rwa [tupleToVec_vecToTuple] at this
    exact (linkPredT_iff hx a).mp hp
  · intro hl
    refine ⟨vecToTuple n, ⟨?_, ?_⟩, tupleToVec_vecToTuple n⟩
    · rw [mem_candBricksT_iff M hs, tupleToVec_vecToTuple, tupleToVec_vecToTuple]
      exact hl.1
    · exact (linkPredT_iff hl.1 a).mpr hl

lemma mem_plaqBricks (M : LowerTriShear) (hs : 0 < M.s) (x n : Vec4) (a b : Fin 4) :
    n ∈ plaqBricks M x a b ↔ plaqInBrick M n x a b := by
  change n ∈ (candPlaqBricksT M (vecToTuple x) a b).map tupleToVec ↔ plaqInBrick M n x a b
  unfold candPlaqBricksT
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨t, ⟨ht, hp⟩, rfl⟩
    have hx : x ∈ closedBrick M (tupleToVec t) := by
      have := (mem_candBricksT_iff M hs (vecToTuple x) t).mp ht
      rwa [tupleToVec_vecToTuple] at this
    exact (plaqPredT_iff hx a b).mp hp
  · intro hp
    refine ⟨vecToTuple n, ⟨?_, ?_⟩, tupleToVec_vecToTuple n⟩
    · rw [mem_candBricksT_iff M hs, tupleToVec_vecToTuple, tupleToVec_vecToTuple]
      exact hp.1
    · exact (plaqPredT_iff hp.1 a b).mpr hp

lemma mem_k4CornerBricks (M : LowerTriShear) (hs : 0 < M.s) (x n : Vec4) :
    n ∈ k4CornerBricks M x ↔ isK4Corner M n x := by
  change n ∈ (candK4BricksT M (vecToTuple x)).map tupleToVec ↔ isK4Corner M n x
  unfold candK4BricksT
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨t, ⟨_, hp⟩, rfl⟩
    exact (k4PredT_iff M x (tupleToVec t)).mp hp
  · intro hk
    refine ⟨vecToTuple n, ⟨?_, ?_⟩, tupleToVec_vecToTuple n⟩
    · rw [mem_candBricksT_iff M hs, tupleToVec_vecToTuple, tupleToVec_vecToTuple]
      exact isK4Corner_mem_closedBrick (le_of_lt hs) hk
    · exact (k4PredT_iff M x n).mpr hk

def vertexMult (M : LowerTriShear) (x : Vec4) : ℕ :=
  (vertexBricks M x).card

def linkMult (M : LowerTriShear) (x : Vec4) (a : Fin 4) : ℕ :=
  (linkBricks M x a).card

def plaqMult (M : LowerTriShear) (x : Vec4) (a b : Fin 4) : ℕ :=
  (plaqBricks M x a b).card

def k4CornerMult (M : LowerTriShear) (x : Vec4) : ℕ :=
  (k4CornerBricks M x).card

def touchingPairs (M : LowerTriShear) (x : Vec4) : Finset (Finset Vec4) :=
  (vertexBricks M x).powersetCard 2

def touchingPairsCard (M : LowerTriShear) (x : Vec4) : ℕ :=
  (touchingPairs M x).card

lemma touchingPairsCard_eq_choose (M : LowerTriShear) (x : Vec4) :
    touchingPairsCard M x = (vertexMult M x).choose 2 :=
  Finset.card_powersetCard 2 (vertexBricks M x)

lemma vertexMult_eq_length (M : LowerTriShear) (x : Vec4) :
    vertexMult M x = (candBricksT M (vecToTuple x)).length := by
  change (candBricks M x).length = (candBricksT M (vecToTuple x)).length
  simp [candBricks]

lemma linkMult_eq_length (M : LowerTriShear) (x : Vec4) (a : Fin 4) :
    linkMult M x a = (candLinkBricksT M (vecToTuple x) a).length := by
  change ((candLinkBricksT M (vecToTuple x) a).map tupleToVec).length = _
  simp

lemma plaqMult_eq_length (M : LowerTriShear) (x : Vec4) (a b : Fin 4) :
    plaqMult M x a b = (candPlaqBricksT M (vecToTuple x) a b).length := by
  change ((candPlaqBricksT M (vecToTuple x) a b).map tupleToVec).length = _
  simp

lemma k4CornerMult_eq_length (M : LowerTriShear) (x : Vec4) :
    k4CornerMult M x = (candK4BricksT M (vecToTuple x)).length := by
  change ((candK4BricksT M (vecToTuple x)).map tupleToVec).length = _
  simp

def brickIncidenceMultiset (M : LowerTriShear) (x : Vec4) : Multiset Vec4 :=
  (vertexBricks M x).val.map (fun n => x - M.apply n)

def linkIncidenceMultiset (M : LowerTriShear) (x : Vec4) (a : Fin 4) : Multiset Vec4 :=
  (linkBricks M x a).val.map (fun n => x - M.apply n)

def plaqIncidenceMultiset (M : LowerTriShear) (x : Vec4) (a b : Fin 4) : Multiset Vec4 :=
  (plaqBricks M x a b).val.map (fun n => x - M.apply n)

lemma closedBrick_translate_iff (M : LowerTriShear) (x k n : Vec4) :
    x + M.apply k ∈ closedBrick M (n + k) ↔ x ∈ closedBrick M n := by
  simp only [closedBrick, Set.mem_ofPred_eq, M.apply_add, Pi.add_apply]
  refine forall_congr' fun i => ?_
  have : x i + M.apply k i - (M.apply n i + M.apply k i) = x i - M.apply n i := by ring
  rw [this]

lemma linkInBrick_translate_iff (M : LowerTriShear) (x k n : Vec4) (a : Fin 4) :
    linkInBrick M (n + k) (x + M.apply k) a ↔ linkInBrick M n x a := by
  unfold linkInBrick
  have hcomm : x + M.apply k + unitVec a = (x + unitVec a) + M.apply k := by
    funext i; simp only [Pi.add_apply]; ring
  rw [hcomm, closedBrick_translate_iff, closedBrick_translate_iff]

lemma plaqInBrick_translate_iff (M : LowerTriShear) (x k n : Vec4) (a b : Fin 4) :
    plaqInBrick M (n + k) (x + M.apply k) a b ↔ plaqInBrick M n x a b := by
  unfold plaqInBrick
  have hab : x + M.apply k + unitVec a + unitVec b = (x + unitVec a + unitVec b) + M.apply k := by
    funext i; simp only [Pi.add_apply]; ring
  have ha : x + M.apply k + unitVec a = (x + unitVec a) + M.apply k := by
    funext i; simp only [Pi.add_apply]; ring
  have hb : x + M.apply k + unitVec b = (x + unitVec b) + M.apply k := by
    funext i; simp only [Pi.add_apply]; ring
  rw [hab, ha, hb, closedBrick_translate_iff, closedBrick_translate_iff,
    closedBrick_translate_iff, closedBrick_translate_iff]

lemma isK4Corner_translate_iff (M : LowerTriShear) (x k n : Vec4) :
    isK4Corner M (n + k) (x + M.apply k) ↔ isK4Corner M n x := by
  unfold isK4Corner
  refine forall_congr' fun i => ?_
  simp only [M.apply_add, Pi.add_apply]
  have : x i + M.apply k i - (M.apply n i + M.apply k i) = x i - M.apply n i := by ring
  rw [this]

lemma contactDim_translate (M : LowerTriShear) (n₁ n₂ k : Vec4) :
    contactDim M (n₁ + k) (n₂ + k) = contactDim M n₁ n₂ := by
  unfold contactDim interLo interHi
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, M.apply_add, Pi.add_apply]
  omega

lemma vertexBricks_translate (M : LowerTriShear) (hs : 0 < M.s) (x k : Vec4) :
    vertexBricks M (x + M.apply k) = (vertexBricks M x).map (Equiv.addRight k).toEmbedding := by
  ext m
  simp only [mem_vertexBricks M hs, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_addRight]
  constructor
  · intro hm
    refine ⟨m - k, ?_, sub_add_cancel m k⟩
    have h := closedBrick_translate_iff M x k (m - k)
    rw [sub_add_cancel] at h
    exact h.mp hm
  · rintro ⟨n, hn, rfl⟩
    exact (closedBrick_translate_iff M x k n).mpr hn

lemma linkBricks_translate (M : LowerTriShear) (hs : 0 < M.s) (x k : Vec4) (a : Fin 4) :
    linkBricks M (x + M.apply k) a = (linkBricks M x a).map (Equiv.addRight k).toEmbedding := by
  ext m
  simp only [mem_linkBricks M hs, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_addRight]
  constructor
  · intro hm
    refine ⟨m - k, ?_, sub_add_cancel m k⟩
    have h := linkInBrick_translate_iff M x k (m - k) a
    rw [sub_add_cancel] at h
    exact h.mp hm
  · rintro ⟨n, hn, rfl⟩
    exact (linkInBrick_translate_iff M x k n a).mpr hn

lemma plaqBricks_translate (M : LowerTriShear) (hs : 0 < M.s) (x k : Vec4) (a b : Fin 4) :
    plaqBricks M (x + M.apply k) a b =
      (plaqBricks M x a b).map (Equiv.addRight k).toEmbedding := by
  ext m
  simp only [mem_plaqBricks M hs, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_addRight]
  constructor
  · intro hm
    refine ⟨m - k, ?_, sub_add_cancel m k⟩
    have h := plaqInBrick_translate_iff M x k (m - k) a b
    rw [sub_add_cancel] at h
    exact h.mp hm
  · rintro ⟨n, hn, rfl⟩
    exact (plaqInBrick_translate_iff M x k n a b).mpr hn

lemma k4CornerBricks_translate (M : LowerTriShear) (hs : 0 < M.s) (x k : Vec4) :
    k4CornerBricks M (x + M.apply k) =
      (k4CornerBricks M x).map (Equiv.addRight k).toEmbedding := by
  ext m
  simp only [mem_k4CornerBricks M hs, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_addRight]
  constructor
  · intro hm
    refine ⟨m - k, ?_, sub_add_cancel m k⟩
    have h := isK4Corner_translate_iff M x k (m - k)
    rw [sub_add_cancel] at h
    exact h.mp hm
  · rintro ⟨n, hn, rfl⟩
    exact (isK4Corner_translate_iff M x k n).mpr hn

theorem brickIncidenceMultiset_translate (M : LowerTriShear) (hs : 0 < M.s) (x k : Vec4) :
    brickIncidenceMultiset M (x + M.apply k) = brickIncidenceMultiset M x := by
  unfold brickIncidenceMultiset
  rw [vertexBricks_translate M hs x k, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun n _ => ?_
  funext i
  simp only [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.coe_addRight, M.apply_add,
    Pi.sub_apply, Pi.add_apply]
  ring

theorem linkIncidenceMultiset_translate (M : LowerTriShear) (hs : 0 < M.s) (x k : Vec4)
    (a : Fin 4) :
    linkIncidenceMultiset M (x + M.apply k) a = linkIncidenceMultiset M x a := by
  unfold linkIncidenceMultiset
  rw [linkBricks_translate M hs x k a, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun n _ => ?_
  funext i
  simp only [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.coe_addRight, M.apply_add,
    Pi.sub_apply, Pi.add_apply]
  ring

theorem plaqIncidenceMultiset_translate (M : LowerTriShear) (hs : 0 < M.s) (x k : Vec4)
    (a b : Fin 4) :
    plaqIncidenceMultiset M (x + M.apply k) a b = plaqIncidenceMultiset M x a b := by
  unfold plaqIncidenceMultiset
  rw [plaqBricks_translate M hs x k a b, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun n _ => ?_
  funext i
  simp only [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.coe_addRight, M.apply_add,
    Pi.sub_apply, Pi.add_apply]
  ring

theorem vertexMult_translate (M : LowerTriShear) (hs : 0 < M.s) (x k : Vec4) :
    vertexMult M (x + M.apply k) = vertexMult M x := by
  unfold vertexMult
  rw [vertexBricks_translate M hs x k, Finset.card_map]

theorem linkMult_translate (M : LowerTriShear) (hs : 0 < M.s) (x k : Vec4) (a : Fin 4) :
    linkMult M (x + M.apply k) a = linkMult M x a := by
  unfold linkMult
  rw [linkBricks_translate M hs x k a, Finset.card_map]

theorem plaqMult_translate (M : LowerTriShear) (hs : 0 < M.s) (x k : Vec4) (a b : Fin 4) :
    plaqMult M (x + M.apply k) a b = plaqMult M x a b := by
  unfold plaqMult
  rw [plaqBricks_translate M hs x k a b, Finset.card_map]

theorem k4CornerMult_translate (M : LowerTriShear) (hs : 0 < M.s) (x k : Vec4) :
    k4CornerMult M (x + M.apply k) = k4CornerMult M x := by
  unfold k4CornerMult
  rw [k4CornerBricks_translate M hs x k, Finset.card_map]

theorem touchingPairsCard_translate (M : LowerTriShear) (hs : 0 < M.s) (x k : Vec4) :
    touchingPairsCard M (x + M.apply k) = touchingPairsCard M x := by
  rw [touchingPairsCard_eq_choose, touchingPairsCard_eq_choose, vertexMult_translate M hs x k]

theorem brickIncidenceMultiset_eq_residue (M : LowerTriShear) (s : ℕ) (hMs : M.s = (s : ℤ))
    (hs : 0 < s) (x : Vec4) :
    brickIncidenceMultiset M x =
      brickIncidenceMultiset M (resToVec (tileResidueFin M s hMs hs x)) := by
  have hpos : 0 < M.s := by omega
  rw [resToVec_tileResidueFin, ← brickIncidenceMultiset_translate M hpos (tileResidue M x)
    (tileIndex M x), tileResidue_add_apply_tileIndex]

theorem linkIncidenceMultiset_eq_residue (M : LowerTriShear) (s : ℕ) (hMs : M.s = (s : ℤ))
    (hs : 0 < s) (x : Vec4) (a : Fin 4) :
    linkIncidenceMultiset M x a =
      linkIncidenceMultiset M (resToVec (tileResidueFin M s hMs hs x)) a := by
  have hpos : 0 < M.s := by omega
  rw [resToVec_tileResidueFin, ← linkIncidenceMultiset_translate M hpos (tileResidue M x)
    (tileIndex M x) a, tileResidue_add_apply_tileIndex]

theorem plaqIncidenceMultiset_eq_residue (M : LowerTriShear) (s : ℕ) (hMs : M.s = (s : ℤ))
    (hs : 0 < s) (x : Vec4) (a b : Fin 4) :
    plaqIncidenceMultiset M x a b =
      plaqIncidenceMultiset M (resToVec (tileResidueFin M s hMs hs x)) a b := by
  have hpos : 0 < M.s := by omega
  rw [resToVec_tileResidueFin, ← plaqIncidenceMultiset_translate M hpos (tileResidue M x)
    (tileIndex M x) a b, tileResidue_add_apply_tileIndex]

theorem vertexMult_eq_residue (M : LowerTriShear) (s : ℕ) (hMs : M.s = (s : ℤ)) (hs : 0 < s)
    (x : Vec4) :
    vertexMult M x = vertexMult M (resToVec (tileResidueFin M s hMs hs x)) := by
  have hpos : 0 < M.s := by omega
  rw [resToVec_tileResidueFin, ← vertexMult_translate M hpos (tileResidue M x) (tileIndex M x),
    tileResidue_add_apply_tileIndex]

theorem linkMult_eq_residue (M : LowerTriShear) (s : ℕ) (hMs : M.s = (s : ℤ)) (hs : 0 < s)
    (x : Vec4) (a : Fin 4) :
    linkMult M x a = linkMult M (resToVec (tileResidueFin M s hMs hs x)) a := by
  have hpos : 0 < M.s := by omega
  rw [resToVec_tileResidueFin, ← linkMult_translate M hpos (tileResidue M x) (tileIndex M x) a,
    tileResidue_add_apply_tileIndex]

theorem plaqMult_eq_residue (M : LowerTriShear) (s : ℕ) (hMs : M.s = (s : ℤ)) (hs : 0 < s)
    (x : Vec4) (a b : Fin 4) :
    plaqMult M x a b = plaqMult M (resToVec (tileResidueFin M s hMs hs x)) a b := by
  have hpos : 0 < M.s := by omega
  rw [resToVec_tileResidueFin, ← plaqMult_translate M hpos (tileResidue M x) (tileIndex M x) a b,
    tileResidue_add_apply_tileIndex]

theorem k4CornerMult_eq_residue (M : LowerTriShear) (s : ℕ) (hMs : M.s = (s : ℤ)) (hs : 0 < s)
    (x : Vec4) :
    k4CornerMult M x = k4CornerMult M (resToVec (tileResidueFin M s hMs hs x)) := by
  have hpos : 0 < M.s := by omega
  rw [resToVec_tileResidueFin, ← k4CornerMult_translate M hpos (tileResidue M x) (tileIndex M x),
    tileResidue_add_apply_tileIndex]

def allDistinctPairsP {α : Type*} [DecidableEq α] (l : List α) (p : α → α → Bool) : Bool :=
  l.all fun a => l.all fun b => decide (a = b) || p a b

lemma allDistinctPairsP_iff {α : Type*} [DecidableEq α] (l : List α) (p : α → α → Bool) :
    allDistinctPairsP l p = true ↔ ∀ a ∈ l, ∀ b ∈ l, a ≠ b → p a b = true := by
  unfold allDistinctPairsP
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h a ha b hb hne
    rcases h a ha b hb with rfl | hp
    · exact absurd rfl hne
    · exact hp
  · intro h a ha b hb
    by_cases heq : a = b
    · exact Or.inl heq
    · exact Or.inr (h a ha b hb heq)

lemma contactDim_lift_from_residues (M : LowerTriShear) (s : ℕ) (hMs : M.s = (s : ℤ)) (hs : 0 < s)
    (p : ℕ → Bool)
    (hres : ∀ r0 r1 r2 r3 : Fin s,
      allDistinctPairsP (candBricksT M (resToTuple (r0, r1, r2, r3)))
        (fun a b => p (contactDimT M a b)) = true)
    (x n₁ n₂ : Vec4) (hne : n₁ ≠ n₂)
    (h1 : x ∈ closedBrick M n₁) (h2 : x ∈ closedBrick M n₂) :
    p (contactDim M n₁ n₂) = true := by
  have hpos : 0 < M.s := by omega
  set k := tileIndex M x
  set r := tileResidueFin M s hMs hs x
  have hrx : resToVec r + M.apply k = x := by
    rw [resToVec_tileResidueFin, tileResidue_add_apply_tileIndex]
  set m₁ := n₁ - k
  set m₂ := n₂ - k
  have hmne : m₁ ≠ m₂ := fun h => hne (by simpa [m₁, m₂] using congrArg (· + k) h)
  have hm1 : resToVec r ∈ closedBrick M m₁ := by
    have := (closedBrick_translate_iff M (resToVec r) k m₁).mp
    rw [hrx, show m₁ + k = n₁ from sub_add_cancel n₁ k] at this
    exact this h1
  have hm2 : resToVec r ∈ closedBrick M m₂ := by
    have := (closedBrick_translate_iff M (resToVec r) k m₂).mp
    rw [hrx, show m₂ + k = n₂ from sub_add_cancel n₂ k] at this
    exact this h2
  have ht1 : vecToTuple m₁ ∈ candBricksT M (resToTuple r) := by
    rw [mem_candBricksT_iff M hpos, tupleToVec_vecToTuple]
    exact hm1
  have ht2 : vecToTuple m₂ ∈ candBricksT M (resToTuple r) := by
    rw [mem_candBricksT_iff M hpos, tupleToVec_vecToTuple]
    exact hm2
  have htne : vecToTuple m₁ ≠ vecToTuple m₂ := fun h =>
    hmne (by simpa [tupleToVec_vecToTuple] using congrArg tupleToVec h)
  have hcheck := (allDistinctPairsP_iff _ _).mp (hres r.1 r.2.1 r.2.2.1 r.2.2.2)
    (vecToTuple m₁) ht1 (vecToTuple m₂) ht2 htne
  rw [contactDimT_eq_contactDim] at hcheck
  have hdim : contactDim M m₁ m₂ = contactDim M n₁ n₂ := by
    rw [← contactDim_translate M m₁ m₂ k,
      show m₁ + k = n₁ from sub_add_cancel n₁ k,
      show m₂ + k = n₂ from sub_add_cancel n₂ k]
  rwa [hdim] at hcheck

def vertexHistCount (M : LowerTriShear) (s : ℕ) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun r : Res s => vertexMult M (resToVec r) = m).card

def linkHistCount (M : LowerTriShear) (s : ℕ) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Res s × Fin 4 => linkMult M (resToVec p.1) p.2 = m).card

def plaqHistCount (M : LowerTriShear) (s : ℕ) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Res s × Fin 4 × Fin 4 =>
    p.2.1 < p.2.2 ∧ plaqMult M (resToVec p.1) p.2.1 p.2.2 = m).card

private abbrev Hist6 := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def add6 (a b : Hist6) : Hist6 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1,
   a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2.1 + b.2.2.2.2.1, a.2.2.2.2.2 + b.2.2.2.2.2)

private def oneHot6 (v : ℕ) : Hist6 :=
  match v with
  | 1 => (1, 0, 0, 0, 0, 0)
  | 2 => (0, 1, 0, 0, 0, 0)
  | 3 => (0, 0, 1, 0, 0, 0)
  | 4 => (0, 0, 0, 1, 0, 0)
  | 5 => (0, 0, 0, 0, 1, 0)
  | 6 => (0, 0, 0, 0, 0, 1)
  | _ => (0, 0, 0, 0, 0, 0)

private lemma oneHot6_components (v : ℕ) :
    (oneHot6 v).1 = (if v = 1 then 1 else 0) ∧
    (oneHot6 v).2.1 = (if v = 2 then 1 else 0) ∧
    (oneHot6 v).2.2.1 = (if v = 3 then 1 else 0) ∧
    (oneHot6 v).2.2.2.1 = (if v = 4 then 1 else 0) ∧
    (oneHot6 v).2.2.2.2.1 = (if v = 5 then 1 else 0) ∧
    (oneHot6 v).2.2.2.2.2 = (if v = 6 then 1 else 0) := by
  rcases v with _ | _ | _ | _ | _ | _ | _ | n <;> simp [oneHot6]

private def sumFin6 {n : ℕ} (f : Fin n → Hist6) : Hist6 :=
  (List.finRange n).foldl (fun acc i => add6 acc (f i)) (0, 0, 0, 0, 0, 0)

private lemma foldl_add6_eq {α : Type*} (l : List α) (f : α → Hist6) (acc : Hist6) :
    l.foldl (fun a i => add6 a (f i)) acc =
      (acc.1 + (l.map fun i => (f i).1).sum,
       acc.2.1 + (l.map fun i => (f i).2.1).sum,
       acc.2.2.1 + (l.map fun i => (f i).2.2.1).sum,
       acc.2.2.2.1 + (l.map fun i => (f i).2.2.2.1).sum,
       acc.2.2.2.2.1 + (l.map fun i => (f i).2.2.2.2.1).sum,
       acc.2.2.2.2.2 + (l.map fun i => (f i).2.2.2.2.2).sum) := by
  induction l generalizing acc with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons, ih]
    simp only [add6, List.map_cons, List.sum_cons, Nat.add_assoc]

private lemma sumFin6_eq {n : ℕ} (f : Fin n → Hist6) :
    sumFin6 f =
      (∑ i : Fin n, (f i).1,
       ∑ i : Fin n, (f i).2.1,
       ∑ i : Fin n, (f i).2.2.1,
       ∑ i : Fin n, (f i).2.2.2.1,
       ∑ i : Fin n, (f i).2.2.2.2.1,
       ∑ i : Fin n, (f i).2.2.2.2.2) := by
  unfold sumFin6
  rw [foldl_add6_eq]
  simp only [Nat.zero_add, Fin.sum_univ_def]

private def sumRes6 (s : ℕ) (f : Res s → Hist6) : Hist6 :=
  sumFin6 fun r0 => sumFin6 fun r1 => sumFin6 fun r2 => sumFin6 fun r3 => f (r0, r1, r2, r3)

private lemma sumRes6_eq (s : ℕ) (f : Res s → Hist6) :
    sumRes6 s f =
      (∑ r : Res s, (f r).1,
       ∑ r : Res s, (f r).2.1,
       ∑ r : Res s, (f r).2.2.1,
       ∑ r : Res s, (f r).2.2.2.1,
       ∑ r : Res s, (f r).2.2.2.2.1,
       ∑ r : Res s, (f r).2.2.2.2.2) := by
  unfold sumRes6
  simp only [sumFin6_eq]
  simp_rw [Fintype.sum_prod_type]

private def vertexHistTuple (M : LowerTriShear) (s : ℕ) : Hist6 :=
  sumRes6 s fun r => oneHot6 (candBricksT M (resToTuple r)).length

private def linkCell6 (M : LowerTriShear) (s : ℕ) (r : Res s) : Hist6 :=
  let rt := resToTuple r
  let bs := candBricksT M rt
  add6 (add6 (oneHot6 (bs.filter (linkPredT M rt 0)).length)
             (oneHot6 (bs.filter (linkPredT M rt 1)).length))
       (add6 (oneHot6 (bs.filter (linkPredT M rt 2)).length)
             (oneHot6 (bs.filter (linkPredT M rt 3)).length))

private def linkHistTuple (M : LowerTriShear) (s : ℕ) : Hist6 :=
  sumRes6 s (linkCell6 M s)

private def plaqCell6 (M : LowerTriShear) (s : ℕ) (r : Res s) : Hist6 :=
  let rt := resToTuple r
  let bs := candBricksT M rt
  add6 (add6 (add6 (oneHot6 (bs.filter (plaqPredT M rt 0 1)).length)
                   (oneHot6 (bs.filter (plaqPredT M rt 0 2)).length))
             (add6 (oneHot6 (bs.filter (plaqPredT M rt 0 3)).length)
                   (oneHot6 (bs.filter (plaqPredT M rt 1 2)).length)))
       (add6 (oneHot6 (bs.filter (plaqPredT M rt 1 3)).length)
             (oneHot6 (bs.filter (plaqPredT M rt 2 3)).length))

private def plaqHistTuple (M : LowerTriShear) (s : ℕ) : Hist6 :=
  sumRes6 s (plaqCell6 M s)

private lemma vertexHistTuple_eq (M : LowerTriShear) (s : ℕ) :
    vertexHistTuple M s =
      (vertexHistCount M s 1, vertexHistCount M s 2, vertexHistCount M s 3,
       vertexHistCount M s 4, vertexHistCount M s 5, vertexHistCount M s 6) := by
  unfold vertexHistTuple vertexHistCount
  rw [sumRes6_eq]
  simp_rw [Finset.card_filter, vertexMult_eq_length, resToVec, vecToTuple_tupleToVec]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;>
    exact Finset.sum_congr rfl fun r _ => by
      have h := oneHot6_components (candBricksT M (resToTuple r)).length
      first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.1
            | exact h.2.2.2.2.1 | exact h.2.2.2.2.2

private lemma linkHistTuple_eq (M : LowerTriShear) (s : ℕ) :
    linkHistTuple M s =
      (linkHistCount M s 1, linkHistCount M s 2, linkHistCount M s 3,
       linkHistCount M s 4, linkHistCount M s 5, linkHistCount M s 6) := by
  unfold linkHistTuple linkHistCount
  rw [sumRes6_eq]
  simp_rw [Finset.card_filter]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;>
  · dsimp only
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp_rw [linkMult_eq_length, resToVec, vecToTuple_tupleToVec, Fin.sum_univ_four]
    unfold linkCell6 add6 candLinkBricksT
    dsimp only
    have h0 := oneHot6_components ((candBricksT M (resToTuple r)).filter (linkPredT M (resToTuple r) 0)).length
    have h1 := oneHot6_components ((candBricksT M (resToTuple r)).filter (linkPredT M (resToTuple r) 1)).length
    have h2 := oneHot6_components ((candBricksT M (resToTuple r)).filter (linkPredT M (resToTuple r) 2)).length
    have h3 := oneHot6_components ((candBricksT M (resToTuple r)).filter (linkPredT M (resToTuple r) 3)).length
    simp only [h0, h1, h2, h3, Nat.add_assoc]
    congr 4

private lemma plaqHistTuple_eq (M : LowerTriShear) (s : ℕ) :
    plaqHistTuple M s =
      (plaqHistCount M s 1, plaqHistCount M s 2, plaqHistCount M s 3,
       plaqHistCount M s 4, plaqHistCount M s 5, plaqHistCount M s 6) := by
  unfold plaqHistTuple plaqHistCount
  rw [sumRes6_eq]
  simp_rw [Finset.card_filter]
  have h00 : ¬ ((0 : Fin 4) < 0) := by decide
  have h01 : (0 : Fin 4) < 1 := by decide
  have h02 : (0 : Fin 4) < 2 := by decide
  have h03 : (0 : Fin 4) < 3 := by decide
  have h10 : ¬ ((1 : Fin 4) < 0) := by decide
  have h11 : ¬ ((1 : Fin 4) < 1) := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h13 : (1 : Fin 4) < 3 := by decide
  have h20 : ¬ ((2 : Fin 4) < 0) := by decide
  have h21 : ¬ ((2 : Fin 4) < 1) := by decide
  have h22 : ¬ ((2 : Fin 4) < 2) := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  have h30 : ¬ ((3 : Fin 4) < 0) := by decide
  have h31 : ¬ ((3 : Fin 4) < 1) := by decide
  have h32 : ¬ ((3 : Fin 4) < 2) := by decide
  have h33 : ¬ ((3 : Fin 4) < 3) := by decide
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;>
  · dsimp only
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type]
    simp_rw [plaqMult_eq_length, resToVec, vecToTuple_tupleToVec, Fin.sum_univ_four]
    simp only [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33,
      false_and, true_and, ↓reduceIte, add_zero, zero_add]
    unfold plaqCell6 add6 candPlaqBricksT
    dsimp only
    have h01' := oneHot6_components ((candBricksT M (resToTuple r)).filter (plaqPredT M (resToTuple r) 0 1)).length
    have h02' := oneHot6_components ((candBricksT M (resToTuple r)).filter (plaqPredT M (resToTuple r) 0 2)).length
    have h03' := oneHot6_components ((candBricksT M (resToTuple r)).filter (plaqPredT M (resToTuple r) 0 3)).length
    have h12' := oneHot6_components ((candBricksT M (resToTuple r)).filter (plaqPredT M (resToTuple r) 1 2)).length
    have h13' := oneHot6_components ((candBricksT M (resToTuple r)).filter (plaqPredT M (resToTuple r) 1 3)).length
    have h23' := oneHot6_components ((candBricksT M (resToTuple r)).filter (plaqPredT M (resToTuple r) 2 3)).length
    omega

def M4 : LowerTriShear :=
  { s := 4, a10 := 1, a20 := 1, a21 := 2, a30 := 1, a31 := 2, a32 := 3 }

def C4 : LowerTriShear :=
  { s := 4, a10 := 0, a20 := 0, a21 := 0, a30 := 0, a31 := 0, a32 := 0 }

private lemma simplicial4_res_vertex_le_5 :
    ∀ r0 r1 r2 r3 : Fin 4, (candBricksT M4 (resToTuple (r0, r1, r2, r3))).length ≤ 5 := by
  decide

private lemma simplicial4_res_link_le_4 :
    ∀ (r0 r1 r2 r3 : Fin 4) (a : Fin 4),
      (candLinkBricksT M4 (resToTuple (r0, r1, r2, r3)) a).length ≤ 4 := by
  decide

private lemma simplicial4_res_plaq_le_3 :
    ∀ (r0 r1 r2 r3 : Fin 4) (a b : Fin 4), a ≠ b →
      (candPlaqBricksT M4 (resToTuple (r0, r1, r2, r3)) a b).length ≤ 3 := by
  decide

private lemma simplicial4_res_k4_le_2 :
    ∀ r0 r1 r2 r3 : Fin 4, (candK4BricksT M4 (resToTuple (r0, r1, r2, r3))).length ≤ 2 := by
  decide

private lemma simplicial4_res_contactDim_eq_3 :
    ∀ r0 r1 r2 r3 : Fin 4,
      allDistinctPairsP (candBricksT M4 (resToTuple (r0, r1, r2, r3)))
        (fun a b => decide (contactDimT M4 a b = 3)) = true := by
  decide

theorem simplicial4_vertex_mult_le_5 (x : Vec4) : vertexMult M4 x ≤ 5 := by
  rw [vertexMult_eq_residue M4 4 rfl (by omega) x, vertexMult_eq_length]
  exact simplicial4_res_vertex_le_5 _ _ _ _

theorem cartesian4_origin_mult_eq_16 : vertexMult C4 0 = 16 := by
  rw [vertexMult_eq_length]
  decide

theorem cartesian4_origin_link_mult_eq_8 (a : Fin 4) : linkMult C4 0 a = 8 := by
  rw [linkMult_eq_length]
  revert a
  decide

theorem cartesian4_origin_plaq_mult_eq_4 (a b : Fin 4) (hab : a ≠ b) :
    plaqMult C4 0 a b = 4 := by
  rw [plaqMult_eq_length]
  revert a b hab
  decide

theorem cartesian4_origin_k4_corners_eq_16 : k4CornerMult C4 0 = 16 := by
  rw [k4CornerMult_eq_length]
  decide

theorem cartesian4_origin_touching_pairs_eq_120 : touchingPairsCard C4 0 = 120 := by
  rw [touchingPairsCard_eq_choose, cartesian4_origin_mult_eq_16]
  decide

theorem simplicial4_link_mult_le_4 (x : Vec4) (a : Fin 4) : linkMult M4 x a ≤ 4 := by
  rw [linkMult_eq_residue M4 4 rfl (by omega) x a, linkMult_eq_length]
  exact simplicial4_res_link_le_4 _ _ _ _ a

theorem simplicial4_plaq_mult_le_3 (x : Vec4) (a b : Fin 4) (hab : a ≠ b) :
    plaqMult M4 x a b ≤ 3 := by
  rw [plaqMult_eq_residue M4 4 rfl (by omega) x a b, plaqMult_eq_length]
  exact simplicial4_res_plaq_le_3 _ _ _ _ a b hab

theorem simplicial4_max_k4_corners_le_2 (x : Vec4) : k4CornerMult M4 x ≤ 2 := by
  rw [k4CornerMult_eq_residue M4 4 rfl (by omega) x, k4CornerMult_eq_length]
  exact simplicial4_res_k4_le_2 _ _ _ _

theorem simplicial4_pure_3d_wall_nerve :
    (∀ (x n₁ n₂ : Vec4), n₁ ≠ n₂ →
      x ∈ closedBrick M4 n₁ → x ∈ closedBrick M4 n₂ →
      contactDim M4 n₁ n₂ = 3 ∧ contactEqCount M4 n₁ n₂ = 1) ∧
    (∀ x : Vec4, touchingPairsCard M4 x ≤ 10) := by
  constructor
  · intro x n₁ n₂ hne h1 h2
    have hdim : contactDim M4 n₁ n₂ = 3 := by
      have h := contactDim_lift_from_residues M4 4 rfl (by omega)
        (fun d => decide (d = 3)) simplicial4_res_contactDim_eq_3 x n₁ n₂ hne h1 h2
      simpa using h
    have hsum := contactDim_add_contactEqCount h1 h2
    exact ⟨hdim, by omega⟩
  · intro x
    rw [touchingPairsCard_eq_choose]
    have hm : vertexMult M4 x ≤ 5 := simplicial4_vertex_mult_le_5 x
    exact Nat.choose_le_choose 2 hm

private lemma simplicial4_vertex_hist_eval :
    vertexHistTuple M4 4 = (81, 65, 50, 36, 24, 0) := by
  decide

private lemma simplicial4_link_hist_eval :
    linkHistTuple M4 4 = (432, 304, 192, 96, 0, 0) := by
  decide

private lemma simplicial4_plaq_hist_eval :
    plaqHistTuple M4 4 = (864, 480, 192, 0, 0, 0) := by
  decide

theorem simplicial4_residue_histograms :
    (vertexHistCount M4 4 1 = 81 ∧
     vertexHistCount M4 4 2 = 65 ∧
     vertexHistCount M4 4 3 = 50 ∧
     vertexHistCount M4 4 4 = 36 ∧
     vertexHistCount M4 4 5 = 24) ∧
    (linkHistCount M4 4 1 = 432 ∧
     linkHistCount M4 4 2 = 304 ∧
     linkHistCount M4 4 3 = 192 ∧
     linkHistCount M4 4 4 = 96) ∧
    (plaqHistCount M4 4 1 = 864 ∧
     plaqHistCount M4 4 2 = 480 ∧
     plaqHistCount M4 4 3 = 192) := by
  have hv := simplicial4_vertex_hist_eval
  have hl := simplicial4_link_hist_eval
  have hp := simplicial4_plaq_hist_eval
  rw [vertexHistTuple_eq] at hv
  rw [linkHistTuple_eq] at hl
  rw [plaqHistTuple_eq] at hp
  simp only [Prod.mk.injEq] at hv hl hp
  exact ⟨⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1⟩,
         ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1⟩,
         ⟨hp.1, hp.2.1, hp.2.2.1⟩⟩

def M3 : LowerTriShear :=
  { s := 3, a10 := 1, a20 := 1, a21 := 2, a30 := 1, a31 := 1, a32 := 2 }

def C3 : LowerTriShear :=
  { s := 3, a10 := 0, a20 := 0, a21 := 0, a30 := 0, a31 := 0, a32 := 0 }

private lemma staggered3_res_vertex_le_6 :
    ∀ r0 r1 r2 r3 : Fin 3, (candBricksT M3 (resToTuple (r0, r1, r2, r3))).length ≤ 6 := by
  decide

private lemma staggered3_res_link_le_5 :
    ∀ (r0 r1 r2 r3 : Fin 3) (a : Fin 4),
      (candLinkBricksT M3 (resToTuple (r0, r1, r2, r3)) a).length ≤ 5 := by
  decide

private lemma staggered3_res_k4_le_2 :
    ∀ r0 r1 r2 r3 : Fin 3, (candK4BricksT M3 (resToTuple (r0, r1, r2, r3))).length ≤ 2 := by
  decide

private lemma staggered3_res_contactDim_ge_2 :
    ∀ r0 r1 r2 r3 : Fin 3,
      allDistinctPairsP (candBricksT M3 (resToTuple (r0, r1, r2, r3)))
        (fun a b => decide (2 ≤ contactDimT M3 a b)) = true := by
  decide

theorem staggered3_vertex_mult_le_6 (x : Vec4) : vertexMult M3 x ≤ 6 := by
  rw [vertexMult_eq_residue M3 3 rfl (by omega) x, vertexMult_eq_length]
  exact staggered3_res_vertex_le_6 _ _ _ _

theorem staggered3_link_mult_le_5 (x : Vec4) (a : Fin 4) : linkMult M3 x a ≤ 5 := by
  rw [linkMult_eq_residue M3 3 rfl (by omega) x a, linkMult_eq_length]
  exact staggered3_res_link_le_5 _ _ _ _ a

theorem staggered3_max_k4_corners_le_2 (x : Vec4) : k4CornerMult M3 x ≤ 2 := by
  rw [k4CornerMult_eq_residue M3 3 rfl (by omega) x, k4CornerMult_eq_length]
  exact staggered3_res_k4_le_2 _ _ _ _

theorem staggered3_no_1d_or_0d_contacts (x n₁ n₂ : Vec4) (hne : n₁ ≠ n₂)
    (h1 : x ∈ closedBrick M3 n₁) (h2 : x ∈ closedBrick M3 n₂) :
    2 ≤ contactDim M3 n₁ n₂ ∧ contactDim M3 n₁ n₂ ≤ 3 := by
  have hge : 2 ≤ contactDim M3 n₁ n₂ := by
    have h := contactDim_lift_from_residues M3 3 rfl (by omega)
      (fun d => decide (2 ≤ d)) staggered3_res_contactDim_ge_2 x n₁ n₂ hne h1 h2
    simpa using h
  exact ⟨hge, contactDim_le_three_of_ne (by decide : (0 : ℤ) < M3.s) hne⟩

theorem cartesian3_origin_baselines :
    vertexMult C3 0 = 16 ∧
    (∀ a : Fin 4, linkMult C3 0 a = 8) ∧
    k4CornerMult C3 0 = 16 ∧
    touchingPairsCard C3 0 = 120 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [vertexMult_eq_length]; decide
  · intro a; rw [linkMult_eq_length]; revert a; decide
  · rw [k4CornerMult_eq_length]; decide
  · rw [touchingPairsCard_eq_choose, vertexMult_eq_length]; decide

private lemma staggered3_vertex_hist_eval :
    vertexHistTuple M3 3 = (16, 15, 14, 18, 12, 6) := by
  decide

private lemma staggered3_link_hist_eval :
    linkHistTuple M3 3 = (96, 85, 76, 61, 6, 0) := by
  decide

private lemma staggered3_plaq_hist_eval :
    plaqHistTuple M3 3 = (216, 164, 104, 2, 0, 0) := by
  decide

theorem staggered3_residue_histograms :
    (vertexHistCount M3 3 1 = 16 ∧
     vertexHistCount M3 3 2 = 15 ∧
     vertexHistCount M3 3 3 = 14 ∧
     vertexHistCount M3 3 4 = 18 ∧
     vertexHistCount M3 3 5 = 12 ∧
     vertexHistCount M3 3 6 = 6) ∧
    (linkHistCount M3 3 1 = 96 ∧
     linkHistCount M3 3 2 = 85 ∧
     linkHistCount M3 3 3 = 76 ∧
     linkHistCount M3 3 4 = 61 ∧
     linkHistCount M3 3 5 = 6) ∧
    (plaqHistCount M3 3 1 = 216 ∧
     plaqHistCount M3 3 2 = 164 ∧
     plaqHistCount M3 3 3 = 104 ∧
     plaqHistCount M3 3 4 = 2) := by
  have hv := staggered3_vertex_hist_eval
  have hl := staggered3_link_hist_eval
  have hp := staggered3_plaq_hist_eval
  rw [vertexHistTuple_eq] at hv
  rw [linkHistTuple_eq] at hl
  rw [plaqHistTuple_eq] at hp
  simp only [Prod.mk.injEq] at hv hl hp
  exact ⟨⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩,
         ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1⟩,
         ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩⟩

end Results.YMFrontierPush.SimplicialBrickwork
