module

public import Conway99.NeighborhoodDeletion

@[expose] public section
set_option autoImplicit false

namespace Conway99.Independent

open Finset Rigidity

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V} {x y z a b c : V}

structure Table where
  line : ℕ
  face : ℕ
  rows : List (ℕ × ℕ × ℕ)

namespace Table

def row (L : Table) (n : ℕ) := L.rows[n]?.getD (0, 1, 0)
def floor (L : Table) (n : ℕ) := (L.row n).1
def mul (L : Table) (n : ℕ) := (L.row n).2.1
def rate (L : Table) (n : ℕ) := (L.row n).2.2

def test (L M : Table) (n d r : ℕ) : Bool :=
  let p := M.mul n
  let q := M.rate n
  decide (6*p*M.floor n + n*q*(3*L.line*(n*d+r) + L.face*r*(n+3)) <
    n*(p*(3*M.line*d+M.face*r) + q*(6*L.floor (n-d-1) + 6*L.line*d*d + 3*L.face*d*r)) + 6*p)

def check (L M : Table) (bound : ℕ) : Bool :=
  (M.floor 0 == 0) && (List.range bound).all fun k =>
    let n := k+1
    decide (0 < M.mul n) && (List.range (min n 15)).all fun d =>
      L.test M n d 0 && L.test M n d (2*(d/2))

def charge (L : Table) (d r : ℤ) := 3 * (L.line : ℤ) * d + (L.face : ℤ) * r

def debit (L : Table) (n d r : ℤ) := L.charge ((n-2*d)*d+r) ((n+3-3*d)*r)

def gain (L M : Table) (n d : ℕ) (r : ℤ) : ℤ :=
  (M.mul n : ℤ) * M.charge d r + (M.rate n : ℤ) * (6 * (L.floor (n-d-1) : ℤ) - L.debit n d r)

def total (L : Table) (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  L.charge (mass G S S) (triples G S)

variable {L M : Table} {n d r bound : ℕ}

lemma test_lt (t : L.test M n d r = true) :
    6 * (M.mul n : ℤ) * ((M.floor n : ℤ) - 1) < (n : ℤ) * L.gain M n d r := by
  simp only [test, decide_eq_true_eq] at t
  zify at t
  unfold gain debit charge
  linarith

lemma check_lt (t : L.check M bound = true) (hn : 0 < n) (hb : n ≤ bound)
    (hd : d < n) (hd' : d ≤ 14) (hr : r ≤ d) (he : Even r) :
    6 * (M.mul n : ℤ) * ((M.floor n : ℤ) - 1) < (n : ℤ) * L.gain M n d r := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at t
  obtain _ | n := n
  · omega
  obtain ⟨a,b⟩ := (t.2 n hb).2 d (by omega)
  have p := test_lt a
  have q := test_lt b
  let k := 2*(d/2)
  have l : (r : ℤ) ≤ k := by obtain ⟨s,e⟩ := he; dsimp [k]; omega
  let v := ((n+1 : ℕ) : ℤ) * ((M.mul (n+1) : ℤ)*M.face -
    (M.rate (n+1) : ℤ) * (3*(L.line : ℤ) + (L.face : ℤ) * (((n+1 : ℕ) : ℤ)+3-3*d)))
  have add (i : ℕ) :
      ((n+1 : ℕ) : ℤ) * L.gain M (n+1) d i =
      ((n+1 : ℕ) : ℤ) * L.gain M (n+1) d 0 + v * i := by
    unfold v gain debit charge
    ring
  rw [add]
  rcases le_total 0 v with h | h
  · exact lt_of_lt_of_le p (le_add_of_nonneg_right (mul_nonneg h (by positivity)))
  rw [add] at q
  exact lt_of_lt_of_le q (add_le_add_right (mul_le_mul_of_nonpos_left l h) _)

lemma total_dvd (L : Table) (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    6 ∣ L.total G S := by
  obtain ⟨e,he⟩ := mass_even G S
  obtain ⟨t,ht⟩ := triples_dvd (G := G) S
  unfold total charge
  exact ⟨L.line * e + L.face * t, by rw [he,ht]; ring⟩

omit [DecidableEq V] in
lemma sum_charge (L : Table) (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ x ∈ S, L.charge (hit G S x) (fan G S x) = L.total G S := by
  simp only [charge, total, mass, triples, sum_add_distrib, ← mul_sum]

lemma sum_debit (hc : ∀ ⦃u v⦄, G.Adj u v → (G.commonNeighbors u v).Subsingleton)
    (L : Table) (S : Finset V) :
    ∑ x ∈ S, L.debit S.card (hit G S x) (fan G S x) =
      ∑ x ∈ S, L.total G (remnant G S x) := by
  simp only [total, debit, charge, sum_add_distrib, ← mul_sum, mass_delete, triples_delete hc]

lemma check_point (t : L.check M bound = true) (hb : S.card ≤ bound)
    (hc : ∀ ⦃u v⦄, G.Adj u v → (G.commonNeighbors u v).Subsingleton)
    (hd : ∀ x, hit G S x ≤ 14) (hx : x ∈ S) :
    6 * (M.mul S.card : ℤ) * ((M.floor S.card : ℤ) - 1) <
      (S.card : ℤ) * ((M.mul S.card : ℤ) * M.charge (hit G S x) (fan G S x) +
        (M.rate S.card : ℤ) * (6 * (L.floor (remnant G S x).card : ℤ) -
          L.debit S.card (hit G S x) (fan G S x))) := by
  let d := (hit G S x).toNat
  let r := (fan G S x).toNat
  have ed : (d : ℤ) = hit G S x := Int.toNat_of_nonneg (hit_nonneg _ _)
  have er : (r : ℤ) = fan G S x := Int.toNat_of_nonneg (mass_nonneg _ _)
  have e : Even r := by
    have e : Even (fan G S x) := mass_even _ _
    rw [← er] at e
    simpa using e
  have cn := card_remnant (G := G) hx
  have t' := check_lt (d := d) t (card_pos.mpr ⟨x,hx⟩) hb
    (by omega) (by have := hd x; omega) (by have := fan_le hc S x; omega) e
  unfold gain at t'
  rw [show S.card - d - 1 = (remnant G S x).card by omega, ed, er] at t'
  exact t'

lemma lower_step (t : L.check M bound = true) (hb : S.card ≤ bound)
    (hc : ∀ ⦃u v⦄, G.Adj u v → (G.commonNeighbors u v).Subsingleton)
    (hd : ∀ x, hit G S x ≤ 14)
    (h : ∀ x ∈ S, 6 * (L.floor (remnant G S x).card : ℤ) ≤ L.total G (remnant G S x)) :
    6 * (M.floor S.card : ℤ) ≤ M.total G S := by
  have t' := t
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at t'
  rcases S.eq_empty_or_nonempty with he | ne
  · subst S
    simp [total, charge, triples, mass, t'.1]
  have np : 0 < (S.card : ℤ) := by exact_mod_cast card_pos.mpr ne
  have A := sum_lt_sum_of_nonempty ne fun _ hx => check_point t hb hc hd hx
  simp only [sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib, sum_sub_distrib,
    sum_charge, sum_debit hc] at A
  have B := lt_of_mul_lt_mul_left A np.le
  have C := sum_le_sum h
  rw [← mul_sum] at C
  have D := lt_of_lt_of_le B (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr C)))
  rw [mul_comm 6, mul_assoc] at D
  have F := lt_of_mul_lt_mul_left D (by positivity)
  have := total_dvd M G S
  omega

variable {k : ℕ}

lemma extend_one (hx : x ∈ S) (ht : T ⊆ remnant G S x) (hi : G.IsNIndepSet k T) :
    insert x T ⊆ S ∧ G.IsNIndepSet (k+1) (insert x T) := by
  have xn : x ∉ T := fun a => (mem_remnant.mp (ht a)).2.1 rfl
  refine ⟨insert_subset hx (Subset.trans ht remnant_subset), ?_, by rw [card_insert_of_notMem xn,
    hi.card_eq]⟩
  intro u hu v hv e
  replace hu := mem_insert.mp hu
  replace hv := mem_insert.mp hv
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · exact (e rfl).elim
  · exact (mem_remnant.mp (ht hv)).2.2
  · exact fun a => (mem_remnant.mp (ht hu)).2.2 a.symm
  · exact hi.isIndepSet hu hv e

def Valid (L : Table) (k bound : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (S : Finset V), S.card ≤ bound →
    (∀ ⦃u v⦄, G.Adj u v → (G.commonNeighbors u v).Subsingleton) →
    (∀ x, hit G S x ≤ 14) →
    G.IndepSetFreeOn S (k+1) → 6 * (L.floor S.card : ℤ) ≤ L.total G S

omit [DecidableEq V] in
lemma initial (h : L.floor 0 = 0) : L.Valid 0 bound G := by
  intro S _ _ _ hs
  rcases S.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · subst S
    simp [h, total, charge, triples, mass]
  have hi : G.IsNIndepSet 1 ({x} : Finset V) := by
    refine ⟨?_, card_singleton _⟩
    simp [SimpleGraph.isIndepSet_iff]
  exact (hs (show (↑({x} : Finset V) : Set V) ⊆ S by simpa) hi).elim

lemma step (v : L.Valid k bound G) (t : L.check M bound = true) :
    M.Valid (k+1) bound G := by
  intro S hb hc hd hs
  apply lower_step t hb hc hd
  intro x hx
  apply v _ ((card_le_card remnant_subset).trans hb) hc
    (fun y => (hit_mono remnant_subset _).trans (hd y))
  intro T ht hi
  obtain ⟨u,i⟩ := extend_one hx ht hi
  exact hs u i

end Table

end Conway99.Independent
