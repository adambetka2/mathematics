module

public import Conway99.DiagramCoverage
public import Conway99.DiagramCosts

@[expose] public section
set_option autoImplicit false

namespace Conway99.Axis

open Finset

def charge (g : Matrix7) (b k d : Node) : ℕ :=
  if k = d then 3 else 3 + g b d + g k d - incoming g d

variable {g : Matrix7} {ds rs c : List ℕ}

lemma cost_eq (h : Legal g) (b k d : Node) :
    cost (rows g) b k d = charge g b k d := by
  simp only [cost, Bool.cond_eq_ite, Nat.beq_eq, rows_bit h, rows_size h, charge, Fin.val_inj]

def rate (g : Matrix7) (b d : Node) := scale (incoming g b) (incoming g d)

lemma rate_le (b d : Node) : rate g b d ≤ 5 := by
  simp only [rate, scale, Bool.cond_eq_ite]
  split_ifs <;> decide

lemma rate_sum (g : Matrix7) (b d : Node) : rate g b d + rate g d b = 8 := by
  simp only [rate, scale, Bool.cond_eq_ite, Nat.blt_eq]
  split_ifs <;> omega

lemma weighted_eq (h : Legal g) (b k d : Node) :
    weighted (rows g) b k d = rate g b d * charge g b k d := by
  simp only [weighted,rows_size h, cost_eq h,rate]

lemma present_eq (h : Legal g) (a b : Node) :
    present (rows g) a b = true ↔ g a b = 1 := by
  simp only [present,Nat.beq_eq,rows_bit h]

lemma verify_mem {L C : List (List ℕ)} (pr : verify ds L C = true) (hr : rs ∈ L) :
    ∃ c, certified ds rs c = true := by
  induction L generalizing C with
  | nil => simp at hr
  | cons u L ih =>
    cases C with
    | nil => simp [verify] at pr
    | cons t ts =>
      rw [verify, Bool.and_eq_true] at pr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨t,pr.1⟩
      · exact ih pr.2 hr

structure Valid (g : Matrix7) (c : List ℕ) : Prop where
  bound : 4 * order g + 3 * amount c 1 ≤ 50 + 3 * amount c 0 ∨
    order g = 17 ∧ 5 + amount c 1 ≤ amount c 0
  located : ∀ p ∈ c, ∃ a b : Node, g a b = 1 ∧ p = code a b (p % 16)
  turns : ∀ a b k d : Node, g k b = 1 → k ≠ a → g a d = 1 → d ≠ b →
    balance c a b k d ≤ rate g b d * charge g b k d + reverse c a b k d

lemma no_credit (c : List ℕ) (a b : Node) (t : ℕ) (ht : t < 16)
    (miss : 7 * a.val + b.val ∉ (c.map (· / 16)).eraseDups) :
    credit c a b t = 0 := by
  apply List.count_eq_zero.mpr
  intro hp
  apply miss
  rw [List.mem_eraseDups]
  exact List.mem_map.mpr ⟨code a b t,hp,by unfold code; omega⟩

lemma valid_of_certificate (h : Legal g)
    (pr : certified (degrees g) (rows g) c = true) :
    rows g = cyclic ∨ rows g = blockRows ∨ Valid g c := by
  simp only [certified, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
    Nat.ble_eq, Nat.beq_eq, degrees_sum, List.all_eq_true] at pr
  rcases pr with (p | p) | ⟨bound,s⟩
  · exact Or.inl p
  · exact Or.inr (Or.inl p)
  refine Or.inr (Or.inr ⟨bound, ?_, ?_⟩)
  · intro p hp
    have e := s (p / 16) (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩))
    rw [checks, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq] at e
    let a : Node := ⟨p/16/7,e.1.1⟩
    let b : Node := ⟨p/16%7,by omega⟩
    exact ⟨a,b,(present_eq h a b).mp e.1.2,by simp only [a,b,code]; omega⟩
  · intro a b k d kb ka ad db
    by_cases mem : 7 * a.val + b.val ∈ (c.map (· / 16)).eraseDups
    · have e := s _ mem
      rw [show (7 * a.val + b.val) / 7 = a.val by omega,
        show (7 * a.val + b.val) % 7 = b.val by omega, checks, Bool.and_eq_true] at e
      have l := List.all_eq_true.mp e.2 k.val (member_range.mpr k.isLt)
      simp only [(present_eq h k b).mpr kb, Bool.not_true, Bool.false_or,
        Bool.or_eq_true,Nat.beq_eq, Fin.val_inj, ka, false_or] at l
      have m := List.all_eq_true.mp l d.val (member_range.mpr d.isLt)
      simpa only [(present_eq h a d).mpr ad,Bool.not_true,Bool.false_or,
        Bool.or_eq_true, Nat.beq_eq, Fin.val_inj, db, false_or, Nat.ble_eq, weighted_eq h] using m
    · rw [balance, no_credit c a b 0 (by decide) mem, no_credit c a b (2+k.val) (by omega) mem,
        no_credit c a b (9+d.val) (by omega) mem]
      exact Nat.zero_le _

end Conway99.Axis
