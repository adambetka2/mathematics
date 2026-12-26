module

public import Conway99.AdjacencyRigidity

@[expose] public section
set_option autoImplicit false

namespace Conway99.Rigidity

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

def excess (G : SimpleGraph V) [DecidableRel G.Adj] (S P : Finset V) (x : V) : ℤ :=
  if x ∈ S then 0 else hit G P x * (hit G P x - 1)

lemma excess_even (G : SimpleGraph V) [DecidableRel G.Adj] (S P : Finset V) :
    Even (∑ x, excess G S P x) := by
  apply Finset.even_sum
  intro x _
  unfold excess
  split
  · exact ⟨0, rfl⟩
  rw [Int.even_mul]
  simp only [Int.even_iff]
  omega

lemma sum_mark_hit (S P : Finset V) :
    ∑ x, mark S x * hit G P x = mass G S P := by
  simp [mark, ite_mul, mass]

omit [Fintype V] in
lemma inside_square {P N S : Finset V} {v : V}
    (hd : Disjoint P N) (hp : P ⊆ S) (hn : N ⊆ S) (hv : v ∈ S)
    (vp : v ∉ P) (vn : v ∉ N) (cv : hit G P v = 5)
    (eq : ∀ x ∈ S, hit G P x + mark P x = hit H N x + mark N x)
    (cap : ∀ x ∈ S, x ≠ v → hit G P x + mark P x ≤ 2) (x : V) :
    hit G P x * hit G P x + mark P x * hit G P x + mark N x ≤
      hit G P x + mark S x * hit G P x + mark N x * hit H N x +
        (if x = v then 15 else 0) + excess G S P x := by
  by_cases e : x = v
  · subst x
    norm_num [mark, hv, vp, vn, cv, excess]
  rw [ite_eq_right e]
  by_cases hx : x ∈ S
  · have c := cap x hx e
    have d := eq x hx
    have f := hit_nonneg (G := G) P x
    have g := hit_nonneg (G := H) N x
    by_cases px : x ∈ P
    · have nx := disjoint_left.mp hd px
      simp only [mark, excess, hx, px, nx, ↓reduceIte] at c d ⊢
      rcases le_or_gt (hit G P x) 0 with l | l <;> nlinarith
    by_cases nx : x ∈ N
    · simp only [mark, excess, hx, px, nx, ↓reduceIte] at c d ⊢
      nlinarith
    simp only [mark, excess, hx, px, nx, ↓reduceIte] at c d ⊢
    nlinarith
  · have px : x ∉ P := fun e => hx (hp e)
    have nx : x ∉ N := fun e => hx (hn e)
    simp only [mark, excess, hx, px, nx, ↓reduceIte]
    exact le_of_eq (by ring)

lemma row_triangles (h : G.IsSRGWith 99 14 1 2) {P N S : Finset V} {v : V}
    (cp : P.card = 5) (cn : N.card = 5)
    (hd : Disjoint P N) (hp : P ⊆ S) (hn : N ⊆ S) (hv : v ∈ S)
    (vp : v ∉ P) (vn : v ∉ N) (cv : hit G P v = 5)
    (eq : ∀ x ∈ S, hit G P x + mark P x = hit H N x + mark N x)
    (cap : ∀ x ∈ S, x ≠ v → hit G P x + mark P x ≤ 2) :
    30 ≤ mass G S P + mass H N N + ∑ x, excess G S P x := by
  have K := sum_le_sum (s := univ) fun x _ => inside_square hd hp hn hv vp vn cv eq cap x
  simp only [sum_add_distrib, moment h, inter_self, total h, sum_mark_hit, mark_sum, cp, cn,
    sum_ite_eq', mem_univ, ↓reduceIte] at K
  norm_num at K
  linarith

lemma cut_moments (h : G.IsSRGWith 99 14 1 2) {P N S U : Finset V} {v : V}
    (cp : P.card = 5) (cn : N.card = 5)
    (hd : Disjoint P N) (hu : U = P ∪ N) (hs : U ⊆ S) (hv : v ∈ S)
    (vn : v ∉ U) (cv : hit G U v = 5)
    (out : ∀ x ∉ S, hit G U x = 2 * hit G P x)
    (r l : ℤ) (hr : r = 3 ∨ r = 5) (hl : l = 4 ∨ l = 6) :
    280 + (r-2) * mass G S U + (l-r) * mass G P U + (5-r) * mass G N U +
      (25-5*r+(r* r-1)/4) + 4 * (∑ x, excess G S P x) ≤
    320 + ((r*r-1)/4) * S.card + (2*l-6-(r*r-1)/4) * 5 + (4-(r*r-1)/4) * 5 := by
  let c := (r*r-1)/4
  have K (x : V) : 2 * hit G U x + (r-2) * (mark S x * hit G U x) +
      (l-r) * (mark P x * hit G U x) + (5-r) * (mark N x * hit G U x) +
      (if x = v then 25-5*r+c else 0) + 4 * excess G S P x ≤
    hit G U x * hit G U x + mark U x * hit G U x +
      c * mark S x + (2*l-6-c) * mark P x + (4-c) * mark N x := by
    by_cases e : x = v
    · subst x
      have vv := vn
      rw [hu, mem_union, not_or] at vv
      simp only [mark, hv, vn, vv.1, vv.2, ↓reduceIte, cv, excess]
      exact le_of_eq (by ring)
    rw [ite_eq_right e]
    by_cases hx : x ∈ S
    · by_cases px : x ∈ P
      · have nx := disjoint_left.mp hd px
        have ux : x ∈ U := hu.symm ▸ mem_union_left _ px
        simp only [mark, excess, hx, px, nx, ux, ↓reduceIte]
        rcases hl with rfl | rfl
        · rcases le_or_gt (hit G U x) 1 with q | q <;> nlinarith
        · linarith [hit_bound (hit G U x)]
      by_cases nx : x ∈ N
      · have ux : x ∈ U := hu.symm ▸ mem_union_right _ nx
        simp only [mark, excess, hx, px, nx, ux, ↓reduceIte]
        nlinarith [sq_nonneg (hit G U x - 2)]
      have ux : x ∉ U := by simp [hu, px, nx]
      simp only [mark, excess, hx, px, nx, ux, ↓reduceIte]
      dsimp [c]
      rcases hr with rfl | rfl
      · norm_num
        rcases le_or_gt (hit G U x) 1 with q | q <;> nlinarith
      · norm_num
        linarith [hit_bound (hit G U x)]
    · have ux : x ∉ U := fun e => hx (hs e)
      have ex := ux
      rw [hu, mem_union, not_or] at ex
      simp only [mark, excess, hx, ex.1, ex.2, ux, ↓reduceIte, out x hx]
      exact le_of_eq (by ring)
  have hc : U.card = 10 := by rw [hu, card_union_of_disjoint hd, cp, cn]
  have L := sum_le_sum (s := univ) fun x _ => K x
  simp only [sum_add_distrib, ← mul_sum, total h, moment h, inter_self, sum_mark_hit, mark_sum, cp, cn,
    sum_ite_eq', mem_univ, ↓reduceIte, hc] at L
  norm_num [c] at L
  linarith

lemma equal_mass (h : G.IsSRGWith 99 14 1 2) (k : H.IsSRGWith 99 14 1 2)
    {P N S : Finset V} (hc : P.card = N.card) (he : ∀ x ∉ S, hit G P x = hit H N x) :
    mass G S P = mass H S N := by
  have K : ∑ x ∈ Sᶜ, hit G P x = ∑ x ∈ Sᶜ, hit H N x :=
    sum_congr rfl fun x hx => he _ (mem_compl.mp hx)
  have L := sum_add_sum_compl S (hit G P)
  have M := sum_add_sum_compl S (hit H N)
  rw [total h, hc, K] at L
  rw [total k] at M
  exact add_right_cancel (L.trans M.symm)

omit [Fintype V] in
lemma mass_union {P N : Finset V} (hd : Disjoint P N) (S : Finset V) :
    mass G S (P ∪ N) = mass G S P + mass G S N := by
  simp only [mass, hit, sum_union hd, sum_add_distrib]

lemma row_obstruction (h : G.IsSRGWith 99 14 1 2) (k : H.IsSRGWith 99 14 1 2)
    {P N S : Finset V} {v : V} (cp : P.card = 5) (cn : N.card = 5)
    (hd : Disjoint P N) (hp : P ⊆ S) (hn : N ⊆ S) (hv : v ∈ S)
    (vp : v ∉ P) (vn : v ∉ N) (cv : hit G P v = 5) (dv : hit H N v = 5)
    (eq : ∀ x ∈ S, hit G P x + mark P x = hit H N x + mark N x)
    (cap : ∀ x ∈ S, x ≠ v → hit G P x + mark P x ≤ 2)
    (hv' : hit G N v = 0) (o : ∀ x ∉ S, hit G P x = hit G N x)
    (o' : ∀ x ∉ S, hit G P x = hit H N x)
    (min : 25 ≤ mass G S P) (hs : S.card ≤ 25) : False := by
  have cap' : ∀ x ∈ S, x ≠ v → hit H N x + mark N x ≤ 2 := by
    intro x hx ex
    rw [← eq x hx]
    exact cap x hx ex
  have L := row_triangles h cp cn hd hp hn hv vp vn cv eq cap
  have M := row_triangles k cn cp hd.symm hn hp hv vn vp dv (fun x hx => (eq x hx).symm) cap'
  have ee : ∑ x, excess H S N x = ∑ x, excess G S P x := by
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ S
    · simp [excess, hx]
    · simp [excess, hx, o' x hx]
  rw [← equal_mass h k (cp.trans cn.symm) o', ee] at M
  have E : mass G N P = mass H N N + 5 := by
    have Q (x : V) (hx : x ∈ N) : hit G P x = hit H N x + 1 := by
      have ex := eq x (hn hx)
      simpa [mark, hx, disjoint_left.mp hd.symm hx] using ex
    rw [mass, sum_congr rfl Q, sum_add_distrib, sum_const, cn]
    norm_num [mass]
  have C : hit G (P ∪ N) v = 5 := by
    unfold hit at *
    rw [sum_union hd, cv, hv', add_zero]
  have A (x : V) (hx : x ∉ S) : hit G (P ∪ N) x = 2 * hit G P x := by
    have e := o x hx
    unfold hit at *
    rw [sum_union hd, ← e, two_mul]
  have B := cut_moments h cp cn hd rfl (union_subset hp hn) hv
    (by simp [vp, vn]) C A
  have F := equal_mass h h (cp.trans cn.symm) o
  simp only [mass_union hd, ← F, mass_symm (G := G) P N, E] at B
  have B₁ := B 5 4 (by decide) (by decide)
  have B₂ := B 5 6 (by decide) (by decide)
  have B₃ := B 3 6 (by decide) (by decide)
  norm_num at B₁ B₂ B₃
  have nn := mass_nonneg (G := G) N N
  obtain ⟨i, hi⟩ := mass_even G P
  obtain ⟨j, hj⟩ := mass_even H N
  obtain ⟨t, ht⟩ := excess_even G S P
  have b : 0 ≤ ∑ x, excess G S P x := by
    refine sum_nonneg fun x _ => ?_
    unfold excess
    split
    · exact le_rfl
    · rcases le_or_gt (hit G P x) 0 with q | q <;> nlinarith
  by_cases q : t ≥ 1
  · by_cases s : mass G S P ≥ 26
    · omega
    · omega
  · by_cases s : mass G S P ≥ 27 <;> omega

end Conway99.Rigidity
