module

public import Conway99.AxisDiagrams
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
set_option autoImplicit false

namespace Conway99.Axis

open Finset

abbrev Node := Fin 7

theorem bit_mod (m i : ℕ) : bit m i = m / 2 ^ i % 2 := by
  change (1 &&& m >>> i) = _
  rw [Nat.and_comm, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]

lemma bit_le (m i : ℕ) : bit m i ≤ 1 := by rw [bit_mod]; omega

lemma bit_test (m i : ℕ) : m.testBit i = true ↔ bit m i = 1 := by
  simp [bit_mod, Nat.testBit_eq_decide_div_mod_eq]

lemma bit_zero (m i : ℕ) : m.testBit i = false ↔ bit m i = 0 := by
  rw [← Bool.not_eq_true, bit_test]
  have := bit_le m i
  omega

lemma bit_iff (m n i j : ℕ) : bit m i = bit n j ↔ (bit m i = 1 ↔ bit n j = 1) := by
  have := bit_le m i
  have := bit_le n j
  omega

lemma entry_lt {l : List ℕ} {i : ℕ} (h : i < l.length) : entry l i = l[i] := by
  simp [entry, List.getElem?_eq_getElem h]

lemma entry_ge {l : List ℕ} {i : ℕ} (h : l.length ≤ i) : entry l i = 0 := by
  simp [entry, List.getElem?_eq_none h]

lemma entry_ofFn (f : Node → ℕ) (i : Node) : entry (List.ofFn f) i = f i := by
  rw [entry_lt (by rw [List.length_ofFn]; exact i.isLt),List.getElem_ofFn]

lemma column_bit (l : List ℕ) (i j : ℕ) : bit (column l i) j = bit (entry l j) i := by
  induction l generalizing j with
  | nil => simp [column, entry, bit_mod]
  | cons m l ih =>
    rw [column, Nat.add_comm, bit_iff, ← bit_test, show 2 = 2^1 from rfl,
      Nat.testBit_two_pow_mul_add _ (show bit m i < 2 ^ 1 by have := bit_le m i; omega)]
    cases j with
    | zero =>
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.testBit_zero, decide_eq_true_eq]
      rw [Nat.mod_eq_of_lt (by have := bit_le m i; omega)]
      rfl
    | succ j =>
      rw [ite_eq_right (by omega), Nat.add_one_sub_one, bit_test, ih]
      rfl

lemma column_bound (l : List ℕ) (i : ℕ) : column l i < 2 ^ l.length := by
  induction l with
  | nil => simp [column]
  | cons m l ih =>
    rw [column, List.length_cons, pow_succ]
    have := bit_le m i
    omega

lemma size_eq (m : ℕ) : size m = ∑ i : Node, bit m i := by
  simp [size, Node, Fin.sum_univ_succ, Nat.add_assoc]

def encode (f : Node → ℕ) := column (List.ofFn f) 0

lemma encode_lt (f : Node → ℕ) : encode f < 128 := by
  simpa [encode, Node] using column_bound (List.ofFn f) 0

lemma encode_bit (f : Node → ℕ) (h : ∀ i, f i ≤ 1) (i : Node) : bit (encode f) i = f i := by
  rw [encode, column_bit, entry_ofFn, bit_mod]
  simp [Nat.mod_eq_of_lt (show f i < 2 by have := h i; omega)]

lemma size_encode (f : Node → ℕ) (h : ∀ i, f i ≤ 1) :
    size (encode f) = ∑ i, f i := by
  simp_rw [size_eq, encode_bit f h]

abbrev Matrix7 := Node → Node → ℕ

def incoming (g : Matrix7) (i : Node) := ∑ j, g j i
def outgoing (g : Matrix7) (i : Node) := ∑ j, g i j
def order (g : Matrix7) := ∑ i, incoming g i
def degrees (g : Matrix7) := List.ofFn (incoming g)
def rows (g : Matrix7) := List.ofFn fun i => encode fun j => g j i

structure Legal (g : Matrix7) : Prop where
  orient : ∀ i j, g i j + g j i ≤ 1
  ins : ∀ i, incoming g i ≠ 1
  outs : ∀ i, outgoing g i ≠ 1

structure Sorted (g : Matrix7) : Prop where
  first : Antitone (incoming g)
  last : ∀ i j k, i < j → j < k → incoming g j = incoming g k →
    (∀ l, l < i → g j l = g k l) → g k i ≤ g j i

variable {g : Matrix7}

lemma Legal.diag (h : Legal g) (i : Node) : g i i = 0 := by
  have := h.orient i i
  omega

lemma Legal.one (h : Legal g) (i j : Node) : g i j ≤ 1 := by
  have := h.orient i j
  omega

lemma Legal.bound (h : Legal g) (i : Node) : incoming g i ≤ 6 := by
  have s (j : Node) : g j i ≤ if j = i then 0 else 1 := by
    split
    · subst j
      rw [h.diag]
    · exact h.one _ _
  have K := sum_le_sum (s := univ) (fun j _ => s j)
  change incoming g i ≤ _ at K
  refine K.trans ?_
  rw [sum_ite]
  simp [filter_ne', Node]

lemma row_length (g : Matrix7) : (rows g).length = 7 := List.length_ofFn

lemma rows_bit (h : Legal g) (i j : Node) : bit (entry (rows g) i) j = g j i := by
  rw [rows, entry_ofFn, encode_bit _ (fun k => h.one k i)]

lemma rows_size (h : Legal g) (i : Node) : size (entry (rows g) i) = incoming g i := by
  simp_rw [size_eq,rows_bit h]
  rfl

lemma columns_size (h : Legal g) (i : Node) : size (column (rows g) i) = outgoing g i := by
  simp_rw [size_eq,column_bit,rows_bit h]
  rfl

lemma degrees_sum (g : Matrix7) : (degrees g).sum = order g := by
  simp [degrees, order, Node, Fin.sum_univ_succ]

lemma degrees_member (l : List ℕ) (n : ℕ)
    (bounds : ∀ i, i < l.length → entry l i ≤ n ∧ entry l i ≤ 6 ∧ entry l i ≠ 1)
    (sort : ∀ i j, i ≤ j → j < l.length → entry l j ≤ entry l i) :
    l ∈ degreeLists l.length n := by
  induction l generalizing n with
  | nil => simp [degreeLists]
  | cons d l ih =>
    obtain ⟨le,k,b⟩ := bounds 0 (by simp)
    change d ≤ n at le
    change d ≤ 6 at k
    change d ≠ 1 at b
    rw [List.length_cons, degreeLists, List.mem_flatMap]
    refine ⟨d, by simp only [List.mem_cons, List.not_mem_nil]; omega, ?_⟩
    simp only [Bool.cond_eq_ite, Nat.ble_eq, le, ↓reduceIte]
    apply List.mem_map.mpr
    refine ⟨l,ih d (fun i hi => ?_) (fun i j e f => ?_),rfl⟩
    · have h : i+1 < (d::l).length := by simpa using hi
      exact ⟨sort 0 _ (Nat.zero_le _) h,(bounds _ h).2⟩
    · exact sort (i+1) (j+1) (by omega) (by simpa using f)

lemma degrees_case (h : Legal g) (s : Sorted g) (large : 15 ≤ order g) (cap : order g ≤ 21)
    (noTwo : order g = 21 ∨ ∀ i, incoming g i ≠ 2) : degrees g ∈ casesByDegree := by
  rw [casesByDegree, List.mem_filter, degrees_sum]
  have e : order g = 21 ∨ 2 ∉ degrees g := by
    refine noTwo.imp_right fun nt h2 => ?_
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h2
    exact nt i hi
  refine ⟨?_,by simpa [large,cap] using e⟩
  have K : (degrees g).length = 7 := List.length_ofFn
  rw [← K]
  apply degrees_member
  · intro j hj
    rw [K] at hj
    let i : Node := ⟨j,hj⟩
    rw [show entry (degrees g) j = incoming g i from entry_ofFn _ i]
    exact ⟨h.bound i,h.bound i,h.ins i⟩
  · intro j k jk hk
    rw [K] at hk
    let x : Node := ⟨j,by omega⟩
    let y : Node := ⟨k,hk⟩
    rw [show entry (degrees g) j = incoming g x from entry_ofFn _ x,
      show entry (degrees g) k = incoming g y from entry_ofFn _ y]
    exact s.first (show x ≤ y from jk)

lemma member_range {i : ℕ} : i ∈ range7 ↔ i < 7 := by
  simp only [range7, List.mem_cons, List.not_mem_nil, or_false]
  omega

lemma admissible_rows (h : Legal g) : admissible (rows g) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  let j : Node := ⟨i, member_range.mp hi⟩
  have K : size (column (rows g) i) = outgoing g j := columns_size h j
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq, K]
  exact h.outs j

set_option maxHeartbeats 2000000 in
lemma options_eq : ∀ i d : Node, options i d = choices i d := by decide +kernel

lemma row_choice (h : Legal g) (i : Node) :
    entry (rows g) i ∈ options i (entry (degrees g) i) := by
  have p : entry (degrees g) i < 7 := by
    rw [degrees, entry_ofFn]
    exact Nat.lt_succ_of_le (h.bound i)
  have e : options i (entry (degrees g) i) = choices i (entry (degrees g) i) := options_eq i ⟨_,p⟩
  rw [e, choices, List.mem_filter, List.mem_range, rows_size h, rows_bit h, degrees, entry_ofFn]
  refine ⟨?_, by simp [h.diag]⟩
  rw [rows, entry_ofFn]
  exact encode_lt _

lemma earlier (h : Legal g) {i j : Node} (e : j < i) (k : Node) :
    bit (column ((rows g).take i) k) j = g k j := by
  rw [column_bit, ← rows_bit h j k]
  congr 1
  unfold entry
  rw [List.getElem?_take_of_lt (show j.val < i.val from e)]

lemma oriented_rows (h : Legal g) (i : Node) :
    Nat.land (entry (rows g) i) (column ((rows g).take i) i) = 0 := by
  change (entry (rows g) i &&& column ((rows g).take i) i) = 0
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases r : j < i.val
  · let k : Node := ⟨j,by omega⟩
    have := h.orient i k
    have l : bit (entry (rows g) i) j = g k i := rows_bit h i k
    have t : bit (column ((rows g).take i) i) j = g i k := earlier h (i := i) (j := k) r i
    rw [Bool.and_eq_false_iff,bit_zero,bit_zero,l,t]
    omega
  · have l : ((rows g).take i.val).length ≤ j := by rw [List.length_take]; omega
    rw [(bit_zero (column ((rows g).take i) i) j).mpr (by rw [column_bit, entry_ge l, bit_mod]; simp), Bool.and_false]

lemma canonical_rows (h : Legal g) (s : Sorted g) (i : Node) :
    canonical (degrees g) ((rows g).take i) i (entry (rows g) i) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  let u : Node := ⟨j,by omega⟩
  let v : Node := ⟨j+1,by omega⟩
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
  intro H
  obtain ⟨⟨⟨ij,h₀⟩,eq⟩,prev⟩ := H
  have p : ∀ l, l < i → g u l = g v l := by
    intro l li
    rw [← earlier h li u, ← earlier h li v]
    exact congrArg (fun m => bit m l) prev
  rw [show entry (degrees g) j = incoming g u from entry_ofFn _ u,
    show entry (degrees g) (j+1) = incoming g v from entry_ofFn _ v] at eq
  have r := s.last i u v ij (show j < j+1 by omega) eq p
  have a : bit (entry (rows g) i) j = g u i := rows_bit h i u
  have b : bit (entry (rows g) i) (j+1) = g v i := rows_bit h i v
  omega

lemma listed_aux (h : Legal g) (s : Sorted g) (n i : ℕ) (e : i + n = 7) :
    rows g ∈ diagrams (degrees g) ((degrees g).drop i) ((rows g).take i) := by
  induction n generalizing i with
  | zero =>
    have K : (degrees g).length = i := by rw [degrees, List.length_ofFn]; omega
    rw [List.drop_eq_nil_of_le (le_of_eq K), List.take_of_length_le
      (by rw [row_length]; omega),diagrams,admissible_rows h]
    simp
  | succ n ih =>
    have hi : i < 7 := by omega
    have dk : i < (degrees g).length := by rw [degrees,List.length_ofFn]; exact hi
    have rk : i < (rows g).length := by rw [row_length]; exact hi
    let j : Node := ⟨i,hi⟩
    rw [List.drop_eq_getElem_cons dk,← entry_lt dk,diagrams,List.length_take,
      min_eq_left rk.le,List.mem_flatMap]
    refine ⟨entry (rows g) i, row_choice h j, ?_⟩
    have p : Nat.land (entry (rows g) i) (column ((rows g).take i) i) = 0 := oriented_rows h j
    have q : canonical (degrees g) ((rows g).take i) i (entry (rows g) i) = true :=
      canonical_rows h s j
    simp only [p, Nat.beq_refl, q, Bool.true_and, Bool.cond_true]
    rw [entry_lt rk, ← List.take_succ_eq_append_getElem rk]
    exact ih (i+1) (by omega)

theorem listed (h : Legal g) (s : Sorted g) : rows g ∈ labelled (degrees g) := by
  simpa [labelled] using listed_aux h s 7 0 rfl

end Conway99.Axis
