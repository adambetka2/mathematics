import dp_undecidability.basic

namespace DPUndecidability

open Finset
open scoped Classical
noncomputable section

/-!
# Uniform DP-Coloring Estimates for `K₄`-Free Graphs

Provides three general theorems on any finite simple graph `G : FinGraph V`:
1. `uniform_nonflat_exclusion`: If `G` is `K₄`-free, `4 ≤ Fintype.card V`, and
   `(squares G).card ≤ 1`, then EVERY nonflat cover `σ` satisfies `chromCount G q < dpCount σ`
   for all `q > 3 * 2 ^ (edges G).card`.
2. `flat_rank4_estimate` (Eq. (3)): For any graph with `5 ≤ Fintype.card V`, a unique chordless
   4-cycle `zSquare`, and a flat cover whose `≤ 5`-vertex components all have loop image either
   trivial or conjugate to a fixed permutation `ρ_z` (`f = q - moved ρ_z`), gives
     `|dpCount σ - (B(q) + f * q^(n-4))| ≤ 2^|E| * (f + 1) * q^(n-5)`.
3. `flat_branch2_estimate`: If a cover makes every cycle of length `≤ 6` act trivially,
   then `N(A) = q^(n-r)` for all `r ≤ 5`, at rank `6` only chordless 7-cycles contribute
   `+moved(C) * q^(n-7)`, and every cover with `M > 0` (whose fundamental loops are bounded by
   `C * M`) satisfies `chromCount G q < dpCount σ` for all sufficiently large `q`.
-/

section K4FreeEstimates

variable {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V)

/-- `G` is `K₄`-free: no 4 pairwise distinct vertices are pairwise adjacent. -/
def IsK4Free : Prop :=
  ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ¬ (G.adj a b ∧ G.adj a c ∧ G.adj a d ∧ G.adj b c ∧ G.adj b d ∧ G.adj c d)

/-- A cover `σ` is flat if every triangle in `G` has identity holonomy. -/
def IsFlat {q : ℕ} (σ : Cover G q) : Prop :=
  ∀ u v w : V, ∀ (h1 : G.adj u v) (h2 : G.adj v w) (h3 : G.adj w u),
    σ.trans h3 * (σ.trans h2 * σ.trans h1) = 1

omit [Fintype V] [LinearOrder V] in
/-- The canonical cover is flat. -/
lemma isFlat_canonical (q : ℕ) : IsFlat G (canonicalCover G q) := by
  intro _ _ _ _ _ _
  simp [canonicalCover]

omit [Fintype V] [LinearOrder V] in
/-- Flatness is invariant under gauge transformation. -/
lemma isFlat_gaugeTransform {q : ℕ} {σ : Cover G q} (hflat : IsFlat G σ)
    (g : V → Equiv.Perm (Lab q)) : IsFlat G (gaugeTransform σ g) := by
  intro u v w h1 h2 h3
  have h := hflat u v w h1 h2 h3
  dsimp only [gaugeTransform]
  calc (g u).symm * (σ.trans h3 * g w) *
        ((g w).symm * (σ.trans h2 * g v) * ((g v).symm * (σ.trans h1 * g u)))
      = (g u).symm * (σ.trans h3 * ((g w * (g w).symm) *
          (σ.trans h2 * ((g v * (g v).symm) * (σ.trans h1 * g u))))) := by
        simp only [mul_assoc]
    _ = (g u).symm * ((σ.trans h3 * (σ.trans h2 * σ.trans h1)) * g u) := by
        simp only [← Equiv.Perm.inv_def, mul_inv_cancel, one_mul, mul_assoc]
    _ = 1 := by
        rw [h, one_mul, ← Equiv.Perm.inv_def, inv_mul_cancel]

/-- Directed ordered edge pair for two distinct vertices `u ≠ v`. -/
def ordEdge (u v : V) : V × V :=
  if u < v then (u, v) else (v, u)

omit [Fintype V] in
lemma ordEdge_symm (u v : V) : ordEdge u v = ordEdge v u := by
  unfold ordEdge
  rcases lt_trichotomy u v with h | rfl | h
  · simp [h, not_lt_of_gt h]
  · simp
  · simp [h, not_lt_of_gt h]

lemma ordEdge_mem_edges {u v : V} (h : G.adj u v) : ordEdge u v ∈ edges G := by
  unfold ordEdge
  by_cases hlt : u < v
  · simp only [hlt, ↓reduceIte]
    exact (mem_edges_iff G).mpr ⟨hlt, h⟩
  · have hne : v ≠ u := fun heq => G.loopless u (heq ▸ h)
    have hgt : v < u := lt_of_le_of_ne (le_of_not_gt hlt) hne
    simp only [hlt, ↓reduceIte]
    exact (mem_edges_iff G).mpr ⟨hgt, G.symm h⟩

/-- The finset of 3-edge triangles in `G`. -/
def triangles : Finset (Finset (V × V)) :=
  (edges G).powerset.filter (fun A => A.card = 3 ∧ rank A = 2)

/-- The finset of triangle-free 4-edge rank-3 subgraphs (4-cycles) in `G`. -/
def squares : Finset (Finset (V × V)) :=
  (edges G).powerset.filter (fun A => A.card = 4 ∧ rank A = 3 ∧ ∀ T ∈ triangles G, ¬ T ⊆ A)

/-- An edge subset `A` has a chord in `G` if some edge `e ∈ edges G \ A` connects two vertices
already in the same connected component of `A`. -/
def hasChord (A : Finset (V × V)) : Prop :=
  ∃ e ∈ edges G, e ∉ A ∧ reachA A e.1 e.2

/-- The finset of chordless 4-cycles in `G`. -/
def chordlessSquares : Finset (Finset (V × V)) :=
  (squares G).filter (fun A => ¬ hasChord G A)

/-- Monotonicity of `N`: adding edges can only reduce or preserve the match count. -/
lemma N_anti {q : ℕ} (σ : Cover G q) {A₁ A₂ : Finset (V × V)} (hsub : A₁ ⊆ A₂) :
    N G σ A₂ ≤ N G σ A₁ := by
  unfold N
  have hle := @Fintype.card_le_of_injective _ _ _ _
    (fun x : {x : V → Lab q // allMatch G σ A₂ x} =>
      (⟨x.val, fun e he h => x.property e (hsub he) h⟩ : {x : V → Lab q // allMatch G σ A₁ x}))
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  convert hle

/-- The triangle edge-set formed by three pairwise adjacent vertices `a < b < c`. -/
def triOf (a b c : V) : Finset (V × V) :=
  {(a, b), (b, c), (a, c)}

omit [Fintype V] in
lemma triOf_eq_iff {a b c a' b' c' : V} (hab : a < b) (hbc : b < c)
    (hab' : a' < b') (hbc' : b' < c') :
    triOf a b c = triOf a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro heq
    have hv : ({a, b, c} : Finset V) = {a', b', c'} := by
      have h1 : ∀ x, x ∈ ({a, b, c} : Finset V) ↔ ∃ e ∈ triOf a b c, e.1 = x ∨ e.2 = x := by
        intro x; simp [triOf]; tauto
      have h2 : ∀ x, x ∈ ({a', b', c'} : Finset V) ↔ ∃ e ∈ triOf a' b' c', e.1 = x ∨ e.2 = x := by
        intro x; simp [triOf]; tauto
      ext x; rw [h1, h2, heq]
    have hmin1 : ({a, b, c} : Finset V).min' (by simp) = a := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (by simp)
      · rw [Finset.le_min'_iff]; intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact le_rfl
        · exact hab.le
        · exact (lt_trans hab hbc).le
    have hmin2 : ({a', b', c'} : Finset V).min' (by simp) = a' := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (by simp)
      · rw [Finset.le_min'_iff]; intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact le_rfl
        · exact hab'.le
        · exact (lt_trans hab' hbc').le
    have ha : a = a' := by
      calc a = ({a, b, c} : Finset V).min' (by simp) := hmin1.symm
        _ = ({a', b', c'} : Finset V).min' (by simp) := by simp only [hv]
        _ = a' := hmin2
    subst ha
    have hv2 : ({b, c} : Finset V) = {b', c'} := by
      have h1 : ({a, b, c} : Finset V).erase a = {b, c} := by
        ext x; simp only [mem_erase, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl⟩
          · exact False.elim (hne rfl)
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨ne_of_gt hab, Or.inr (Or.inl rfl)⟩
          · exact ⟨ne_of_gt (lt_trans hab hbc), Or.inr (Or.inr rfl)⟩
      have h2 : ({a, b', c'} : Finset V).erase a = {b', c'} := by
        ext x; simp only [mem_erase, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl⟩
          · exact False.elim (hne rfl)
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨ne_of_gt hab', Or.inr (Or.inl rfl)⟩
          · exact ⟨ne_of_gt (lt_trans hab' hbc'), Or.inr (Or.inr rfl)⟩
      rw [← h1, ← h2, hv]
    have hmax1 : ({b, c} : Finset V).max' (by simp) = c := by
      apply le_antisymm
      · rw [Finset.max'_le_iff]; intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl; exact hbc.le; exact le_rfl
      · exact Finset.le_max' _ _ (by simp)
    have hmax2 : ({b', c'} : Finset V).max' (by simp) = c' := by
      apply le_antisymm
      · rw [Finset.max'_le_iff]; intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl; exact hbc'.le; exact le_rfl
      · exact Finset.le_max' _ _ (by simp)
    have hc : c = c' := by
      calc c = ({b, c} : Finset V).max' (by simp) := hmax1.symm
        _ = ({b', c'} : Finset V).max' (by simp) := by simp only [hv2]
        _ = c' := hmax2
    subst hc
    have hb : b = b' := by
      have h1 : b ∈ ({b', c} : Finset V) := hv2 ▸ by simp
      simp only [mem_insert, mem_singleton] at h1
      rcases h1 with rfl | rfl
      · rfl
      · exact False.elim (lt_irrefl _ hbc)
    exact ⟨rfl, hb, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

lemma triOf_mem_triangles {a b c : V} (hab : a < b) (hbc : b < c)
    (e1 : G.adj a b) (e2 : G.adj b c) (e3 : G.adj a c) :
    triOf a b c ∈ triangles G := by
  have hac : a < c := lt_trans hab hbc
  have hsub : triOf a b c ⊆ edges G := by
    intro e he
    simp only [triOf, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact (mem_edges_iff G).mpr ⟨hab, e1⟩
    · exact (mem_edges_iff G).mpr ⟨hbc, e2⟩
    · exact (mem_edges_iff G).mpr ⟨hac, e3⟩
  have hne1 : (a, b) ≠ (b, c) := fun h => ne_of_lt hab (Prod.mk.inj h).1
  have hne2 : (a, b) ≠ (a, c) := fun h => ne_of_lt hbc (Prod.mk.inj h).2
  have hne3 : (b, c) ≠ (a, c) := fun h => ne_of_lt hab (Prod.mk.inj h).1.symm
  have hcard : (triOf a b c).card = 3 := by
    unfold triOf
    rw [card_insert_of_notMem (by simp [hne1, hne2]),
        card_insert_of_notMem (by simp [hne3]), card_singleton]
  have hrank : rank (triOf a b c) = 2 := by
    have hcomp : ∀ v : V, compOf (triOf a b c) v =
        if v = a ∨ v = b ∨ v = c then {a, b, c} else {v} := by
      intro v
      have hab_r : reachA (triOf a b c) a b := .single (Or.inl (by simp [triOf]))
      have hbc_r : reachA (triOf a b c) b c := .single (Or.inl (by simp [triOf]))
      have hac_r : reachA (triOf a b c) a c := hab_r.trans hbc_r
      have hstep : ∀ x y, adjA (triOf a b c) x y →
          (x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c) := by
        intro x y hxy
        rcases hxy with h | h <;> simp only [triOf, mem_insert, mem_singleton, Prod.mk.injEq] at h
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      by_cases hv : v = a ∨ v = b ∨ v = c
      · simp only [hv, ↓reduceIte]
        ext w
        simp only [mem_compOf_iff, mem_insert, mem_singleton]
        constructor
        · intro hr
          unfold reachA at hr
          induction hr with
          | refl => exact hv
          | tail _ hs _ => exact (hstep _ _ hs).2
        · intro hw
          rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
          · exact .refl
          · exact hab_r
          · exact hac_r
          · exact reachA_symm hab_r
          · exact .refl
          · exact hbc_r
          · exact reachA_symm hac_r
          · exact reachA_symm hbc_r
          · exact .refl
      · simp only [hv, ↓reduceIte]
        ext w
        simp only [mem_compOf_iff, mem_singleton]
        constructor
        · intro hr
          unfold reachA at hr
          rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨_, hs, _⟩
          · rfl
          · exact False.elim (hv (hstep _ _ hs).1)
        · rintro rfl; exact .refl
    have hsum := rank_eq_sum (triOf a b c)
    have hC0 : ({a, b, c} : Finset V) ∈ comps (triOf a b c) := by
      refine mem_image.mpr ⟨a, mem_univ a, ?_⟩
      simp [hcomp]
    have hC0_card : ({a, b, c} : Finset V).card = 3 := by
      rw [card_insert_of_notMem (by simp [ne_of_lt hab, ne_of_lt hac]),
          card_insert_of_notMem (by simp [ne_of_lt hbc]), card_singleton]
    have hother : ∀ C ∈ comps (triOf a b c), C ≠ {a, b, c} → C.card - 1 = 0 := by
      intro C hC hne
      obtain ⟨v, _, rfl⟩ := mem_image.mp hC
      rw [hcomp] at hne ⊢
      by_cases hv : v = a ∨ v = b ∨ v = c
      · simp [hv] at hne
      · simp [hv]
    rw [hsum, ← Finset.add_sum_erase _ _ hC0, hC0_card]
    have hzero : ∑ C ∈ (comps (triOf a b c)).erase {a, b, c}, (C.card - 1) = 0 :=
      Finset.sum_eq_zero (fun C hC => hother C (mem_of_mem_erase hC) (ne_of_mem_erase hC))
    omega
  exact mem_filter.mpr ⟨mem_powerset.mpr hsub, hcard, hrank⟩

omit [Fintype V] in
/-- Helper: extract 3 strictly ordered elements from a finset of card 3. -/
lemma finset_card_three_ordered {C : Finset V} (hC : C.card = 3) :
    ∃ a b c : V, a < b ∧ b < c ∧ C = {a, b, c} := by
  have hne1 : C.Nonempty := Finset.card_pos.mp (by omega)
  let a := C.min' hne1
  have ha : a ∈ C := Finset.min'_mem C hne1
  let C1 := C.erase a
  have hC1 : C1.card = 2 := by rw [card_erase_of_mem ha, hC]
  have hne2 : C1.Nonempty := Finset.card_pos.mp (by omega)
  let b := C1.min' hne2
  have hb1 : b ∈ C1 := Finset.min'_mem C1 hne2
  have hbC : b ∈ C := mem_of_mem_erase hb1
  have hab : a < b := lt_of_le_of_ne (Finset.min'_le C b hbC) (ne_of_mem_erase hb1).symm
  let C2 := C1.erase b
  have hC2 : C2.card = 1 := by rw [card_erase_of_mem hb1, hC1]
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hC2
  have hc2 : c ∈ C2 := hc_eq ▸ mem_singleton_self c
  have hc1 : c ∈ C1 := mem_of_mem_erase hc2
  have hbc : b < c := lt_of_le_of_ne (Finset.min'_le C1 c hc1) (ne_of_mem_erase hc2).symm
  have hCeq : C = {a, b, c} := by
    have h1 : C = insert a C1 := (insert_erase ha).symm
    have h2 : C1 = insert b C2 := (insert_erase hb1).symm
    rw [h1, h2, hc_eq]
  exact ⟨a, b, c, hab, hbc, hCeq⟩

omit [Fintype V] in
/-- Helper: extract 4 strictly ordered elements from a finset of card 4. -/
lemma finset_card_four_ordered {C : Finset V} (hC : C.card = 4) :
    ∃ a b c d : V, a < b ∧ b < c ∧ c < d ∧ C = {a, b, c, d} := by
  have hne1 : C.Nonempty := Finset.card_pos.mp (by omega)
  let a := C.min' hne1
  have ha : a ∈ C := Finset.min'_mem C hne1
  let C1 := C.erase a
  have hC1 : C1.card = 3 := by rw [card_erase_of_mem ha, hC]
  obtain ⟨b, c, d, hbc, hcd, hC1eq⟩ := finset_card_three_ordered hC1
  have hb1 : b ∈ C1 := by rw [hC1eq]; simp
  have hab : a < b := lt_of_le_of_ne (Finset.min'_le C b (mem_of_mem_erase hb1))
    (ne_of_mem_erase hb1).symm
  have hCeq : C = {a, b, c, d} := by
    have h1 : C = insert a C1 := (insert_erase ha).symm
    rw [h1, hC1eq]
  exact ⟨a, b, c, d, hab, hbc, hcd, hCeq⟩

/-- For any edge subset `A ⊆ edges G` whose components all have size `≤ 3`,
`2 * A.card ≤ 3 * rank A`. -/
lemma two_mul_card_le_three_mul_rank {A : Finset (V × V)} (hA : A ⊆ edges G)
    (hsmall : ∀ C ∈ comps A, C.card ≤ 3) : 2 * A.card ≤ 3 * rank A := by
  rw [← sum_compEdges_card A, rank_eq_sum A, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro C hC
  have h2 := two_mul_compEdges_le G hA hC
  have hle := hsmall C hC
  have hge := comps_nonempty hC
  have : C.card = 1 ∨ C.card = 2 ∨ C.card = 3 := by omega
  rcases this with h | h | h <;> rw [h] at h2 ⊢ <;> omega

/-- Every isolated component `C` (`C.card = 1`) contributes factor `q` to `compN`. -/
lemma compN_card_one {q : ℕ} (σ : Cover G q) {A : Finset (V × V)} (hA : A ⊆ edges G)
    {C : Finset V} (hC : C ∈ comps A) (h1 : C.card = 1) :
    compN G σ A C = q := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
  have hempty : compEdges A C = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨he1, he2⟩ := compEdges_both_mem hC he
    rw [hv, mem_singleton] at he1 he2
    exact ne_of_lt (lt_of_mem_edges G (hA (mem_filter.mp he).1)) (he1.trans he2.symm)
  exact compN_eq_of_potential G σ hA hC (fun _ => 1)
    (fun e he => False.elim (by simp [hempty] at he))

/-- Every triangle `A ∈ triangles G` consists of `{(a,b), (b,c), (a,c)}` for unique `a < b < c`,
and its exact match count is `N G σ A = (q - moved γ) * q ^ (n - 3)`. -/
theorem triangle_structure {q : ℕ} (σ : Cover G q) {A : Finset (V × V)} (hA : A ∈ triangles G) :
    ∃ (a b c : V) (_ : a < b) (_ : b < c)
      (e1 : G.adj a b) (e2 : G.adj b c) (e3 : G.adj a c),
      A = triOf a b c ∧
      {a, b, c} ∈ comps A ∧
      (∀ C ∈ comps A, C ≠ {a, b, c} → C.card = 1) ∧
      N G σ A = (q - moved ((σ.trans e3).symm * (σ.trans e2 * σ.trans e1))) *
        q ^ (Fintype.card V - 3) := by
  obtain ⟨hA_pow, hA_card, hA_rank⟩ := mem_filter.mp hA
  have hA_sub : A ⊆ edges G := mem_powerset.mp hA_pow
  have hex3 : ∃ C₀ ∈ comps A, 3 ≤ C₀.card := by
    by_contra hall
    push Not at hall
    have hle : ∀ C ∈ comps A, (compEdges A C).card ≤ C.card - 1 := by
      intro C hC
      have h2 := two_mul_compEdges_le G hA_sub hC
      have hc := hall C hC
      have hc1 := comps_nonempty hC
      have : C.card = 1 ∨ C.card = 2 := by omega
      rcases this with h | h <;> rw [h] at h2 ⊢ <;> omega
    have hsum : ∑ C ∈ comps A, (compEdges A C).card ≤ ∑ C ∈ comps A, (C.card - 1) :=
      Finset.sum_le_sum hle
    rw [sum_compEdges_card, ← rank_eq_sum] at hsum
    omega
  obtain ⟨C₀, hC₀, hC₀_ge⟩ := hex3
  have hC₀_le : C₀.card - 1 ≤ rank A := by
    rw [rank_eq_sum]
    exact Finset.single_le_sum (f := fun C : Finset V => C.card - 1) (fun _ _ => Nat.zero_le _) hC₀
  have hC₀_card : C₀.card = 3 := by omega
  have hother : ∀ C ∈ comps A, C ≠ C₀ → C.card = 1 := by
    intro C hC hne
    have hsum : (C₀.card - 1) + ∑ X ∈ (comps A).erase C₀, (X.card - 1) = 2 := by
      rw [Finset.add_sum_erase (comps A) (fun X : Finset V => X.card - 1) hC₀, ← rank_eq_sum, hA_rank]
    have hle : C.card - 1 ≤ ∑ X ∈ (comps A).erase C₀, (X.card - 1) :=
      Finset.single_le_sum (f := fun X : Finset V => X.card - 1) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨hne, hC⟩)
    have h1 := comps_nonempty hC
    omega
  obtain ⟨a, b, c, hab, hbc, rfl⟩ := finset_card_three_ordered hC₀_card
  have hac : a < c := lt_trans hab hbc
  have hA_in_C0 : ∀ e ∈ A, e.1 ∈ ({a, b, c} : Finset V) ∧ e.2 ∈ ({a, b, c} : Finset V) := by
    intro e he
    have hC1 : compOf A e.1 ∈ comps A := mem_image_of_mem _ (mem_univ e.1)
    by_cases heq : compOf A e.1 = {a, b, c}
    · have hmem : e ∈ compEdges A {a, b, c} := mem_filter.mpr ⟨he, heq ▸ mem_compOf_self A e.1⟩
      exact compEdges_both_mem hC₀ hmem
    · exfalso
      have hcard1 := hother _ hC1 heq
      have h1 : e.1 ∈ compOf A e.1 := mem_compOf_self A e.1
      have h2 : e.2 ∈ compOf A e.1 := mem_compOf_iff.mpr (.single (Or.inl he))
      have hne : e.1 ≠ e.2 := ne_of_lt (lt_of_mem_edges G (hA_sub he))
      have hge2 : 2 ≤ (compOf A e.1).card := by
        have hsub2 : ({e.1, e.2} : Finset V) ⊆ compOf A e.1 := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        have hc2 : ({e.1, e.2} : Finset V).card = 2 := card_pair hne
        exact hc2 ▸ card_le_card hsub2
      omega
  have hA_sub_tri : A ⊆ triOf a b c := by
    intro e he
    obtain ⟨h1, h2⟩ := hA_in_C0 e he
    have hlt := lt_of_mem_edges G (hA_sub he)
    simp only [mem_insert, mem_singleton] at h1 h2
    simp only [triOf, mem_insert, mem_singleton]
    rcases e with ⟨u, v⟩
    dsimp only at h1 h2 hlt
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
    · exact False.elim (lt_irrefl _ hlt)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact False.elim (lt_asymm hab hlt)
    · exact False.elim (lt_irrefl _ hlt)
    · exact Or.inr (Or.inl rfl)
    · exact False.elim (lt_asymm hac hlt)
    · exact False.elim (lt_asymm hbc hlt)
    · exact False.elim (lt_irrefl _ hlt)
  have hne1 : (a, b) ≠ (b, c) := fun h => ne_of_lt hab (Prod.mk.inj h).1
  have hne2 : (a, b) ≠ (a, c) := fun h => ne_of_lt hbc (Prod.mk.inj h).2
  have hne3 : (b, c) ≠ (a, c) := fun h => ne_of_lt hab (Prod.mk.inj h).1.symm
  have htri_card : (triOf a b c).card = 3 := by
    unfold triOf
    rw [card_insert_of_notMem (by simp [hne1, hne2]),
        card_insert_of_notMem (by simp [hne3]), card_singleton]
  have hAeq : A = triOf a b c := Finset.eq_of_subset_of_card_le hA_sub_tri (by omega)
  have he1A : (a, b) ∈ A := by rw [hAeq]; simp [triOf]
  have he2A : (b, c) ∈ A := by rw [hAeq]; simp [triOf]
  have he3A : (a, c) ∈ A := by rw [hAeq]; simp [triOf]
  have e1 : G.adj a b := adj_of_mem_edges G (hA_sub he1A)
  have e2 : G.adj b c := adj_of_mem_edges G (hA_sub he2A)
  have e3 : G.adj a c := adj_of_mem_edges G (hA_sub he3A)
  let γ := (σ.trans e3).symm * (σ.trans e2 * σ.trans e1)
  let γ' := (σ.trans e2 * σ.trans e1).symm * σ.trans e3
  have hγ'_eq : γ' = γ.symm := by
    simp only [γ, γ', ← Equiv.Perm.inv_def, mul_inv_rev, inv_inv, mul_assoc]
  have hcomp_C0 : compN G σ A {a, b, c} = q - moved γ := by
    let φ : V → Equiv.Perm (Lab q) := fun v =>
      if v = b then σ.trans e1 else if v = c then σ.trans e2 * σ.trans e1 else 1
    have hφa : φ a = 1 := by simp [φ, ne_of_lt hab, ne_of_lt hac]
    have hφb : φ b = σ.trans e1 := by simp [φ]
    have hφc : φ c = σ.trans e2 * σ.trans e1 := by simp [φ, ne_of_gt hbc]
    have ha_mem : a ∈ ({a, b, c} : Finset V) := by simp
    have hb_mem : b ∈ ({a, b, c} : Finset V) := by simp
    have hc_mem : c ∈ ({a, b, c} : Finset V) := by simp
    have he1_in : (a, b) ∈ compEdges A {a, b, c} := mem_filter.mpr ⟨he1A, ha_mem⟩
    have he2_in : (b, c) ∈ compEdges A {a, b, c} := mem_filter.mpr ⟨he2A, hb_mem⟩
    have he3_in : (a, c) ∈ compEdges A {a, b, c} := mem_filter.mpr ⟨he3A, ha_mem⟩
    have hdet : ∀ x : {v : V // v ∈ ({a, b, c} : Finset V)} → Lab q,
        compMatch G σ A {a, b, c} x →
        ∀ v : {v : V // v ∈ ({a, b, c} : Finset V)}, x v = φ v.val (x ⟨a, ha_mem⟩) := by
      intro x hx ⟨v, hv⟩
      have hm1 := hx (a, b) he1_in e1 ha_mem hb_mem
      have hm2 := hx (b, c) he2_in e2 hb_mem hc_mem
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · simp [hφa]
      · simp [hφb, hm1]
      · simp [hφc, Equiv.Perm.mul_apply, hm1, hm2]
    have hloop : ∀ e ∈ compEdges A {a, b, c}, ∀ h : G.adj e.1 e.2,
        (φ e.2).symm * (σ.trans h * φ e.1) = 1 ∨
        (φ e.2).symm * (σ.trans h * φ e.1) = γ' := by
      intro e he h
      have he' : e ∈ triOf a b c := hAeq ▸ (mem_filter.mp he).1
      simp only [triOf, mem_insert, mem_singleton] at he'
      rcases he' with rfl | rfl | rfl
      · left; rw [hφa, hφb, mul_one, ← Equiv.Perm.inv_def, inv_mul_cancel]
      · left
        rw [hφb, hφc]
        simp only [← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_mul_cancel]
      · right
        rw [hφa, hφc, mul_one]
    have hex : ∃ e ∈ compEdges A {a, b, c}, ∃ h : G.adj e.1 e.2,
        (φ e.2).symm * (σ.trans h * φ e.1) = γ' :=
      ⟨(a, c), he3_in, e3, by rw [hφa, hφc, mul_one]⟩
    rw [compN_unicyclic G σ hA_sub hC₀ a ha_mem φ hφa hdet γ' hloop hex, hγ'_eq, moved_symm]
  refine ⟨a, b, c, hab, hbc, e1, e2, e3, hAeq, hC₀, hother, ?_⟩
  rw [N_eq_prod_compN, ← Finset.mul_prod_erase _ _ hC₀, hcomp_C0]
  have hprod_other : ∏ C ∈ (comps A).erase {a, b, c}, compN G σ A C =
      q ^ (Fintype.card V - 3) := by
    have hcongr : ∏ C ∈ (comps A).erase {a, b, c}, compN G σ A C =
        ∏ _C ∈ (comps A).erase {a, b, c}, q := by
      apply Finset.prod_congr rfl
      intro C hC
      exact compN_card_one G σ hA_sub (mem_of_mem_erase hC)
        (hother C (mem_of_mem_erase hC) (ne_of_mem_erase hC))
    rw [hcongr, Finset.prod_const, card_erase_of_mem hC₀]
    have hr := hA_rank
    unfold rank at hr
    have hle := comps_card_le A
    have hpos : 1 ≤ (comps A).card := Finset.card_pos.mpr ⟨_, hC₀⟩
    congr 1
    omega
  rw [hprod_other]

/-- Number of colors moved by the holonomy around a triangle `T ∈ triangles G` (0 if `T ∉ triangles G`). -/
def triMoved {q : ℕ} (σ : Cover G q) (T : Finset (V × V)) : ℕ :=
  if h : ∃ a b c : V, a < b ∧ b < c ∧
      ∃ (_ : G.adj a b) (_ : G.adj b c) (_ : G.adj a c), T = triOf a b c then
    let rest := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
    let e1 := Classical.choose rest.2.2
    let e2 := Classical.choose (Classical.choose_spec rest.2.2)
    let e3 := Classical.choose (Classical.choose_spec (Classical.choose_spec rest.2.2))
    moved ((σ.trans e3).symm * (σ.trans e2 * σ.trans e1))
  else 0

lemma triMoved_triOf {q : ℕ} (σ : Cover G q) {a b c : V} (hab : a < b) (hbc : b < c)
    (e1 : G.adj a b) (e2 : G.adj b c) (e3 : G.adj a c) :
    triMoved G σ (triOf a b c) = moved ((σ.trans e3).symm * (σ.trans e2 * σ.trans e1)) := by
  have hex : ∃ a' b' c' : V, a' < b' ∧ b' < c' ∧
      ∃ (_ : G.adj a' b') (_ : G.adj b' c') (_ : G.adj a' c'), triOf a b c = triOf a' b' c' :=
    ⟨a, b, c, hab, hbc, e1, e2, e3, rfl⟩
  unfold triMoved
  simp only [hex, ↓reduceDIte]
  generalize_proofs _ _ _ _ _ _ _
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
  have hab' := hspec.1
  have hbc' := hspec.2.1
  have heq := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hspec.2.2))
  rcases (triOf_eq_iff hab hbc hab' hbc').mp heq with ⟨ha', hb', hc'⟩
  have hcast : ∀ {a' b' c' : V} (_ : a = a') (_ : b = b') (_ : c = c')
      (f1 : G.adj a' b') (f2 : G.adj b' c') (f3 : G.adj a' c'),
      moved ((σ.trans f3).symm * (σ.trans f2 * σ.trans f1)) =
      moved ((σ.trans e3).symm * (σ.trans e2 * σ.trans e1)) := by
    rintro a' b' c' rfl rfl rfl _ _ _; rfl
  exact hcast ha' hb' hc' _ _ _

/-- Unordered triangle holonomy defect equals `triMoved` of the sorted triple. -/
lemma moved_tri_eq_triMoved {q : ℕ} (σ : Cover G q) {u v w : V}
    (h1 : G.adj u v) (h2 : G.adj v w) (h3 : G.adj w u) :
    ∃ T ∈ triangles G,
      moved (σ.trans h3 * (σ.trans h2 * σ.trans h1)) = triMoved G σ T ∧
      ∀ x y, (x, y) ∈ T → (x = u ∨ x = v ∨ x = w) ∧ (y = u ∨ y = v ∨ y = w) := by
  have huv : u ≠ v := fun h => G.loopless u (h ▸ h1)
  have hvw : v ≠ w := fun h => G.loopless v (h ▸ h2)
  have hwu : w ≠ u := fun h => G.loopless w (h ▸ h3)
  have hrot : ∀ {x y z : V} (a : G.adj x y) (b : G.adj y z) (c : G.adj z x),
      moved (σ.trans c * (σ.trans b * σ.trans a)) =
      moved (σ.trans a * (σ.trans c * σ.trans b)) := by
    intro x y z a b c
    have hconj : σ.trans a * (σ.trans c * σ.trans b) =
        σ.trans a * (σ.trans c * (σ.trans b * σ.trans a)) * (σ.trans a).symm := by
      simp only [← Equiv.Perm.inv_def, mul_assoc, mul_inv_cancel, mul_one]
    rw [hconj, moved_conj]
  have hrev : ∀ {x y z : V} (a : G.adj x y) (b : G.adj y z) (c : G.adj z x),
      moved (σ.trans c * (σ.trans b * σ.trans a)) =
      moved (σ.trans (G.symm a) * (σ.trans (G.symm b) * σ.trans (G.symm c))) := by
    intro x y z a b c
    have hi : (σ.trans c * (σ.trans b * σ.trans a)).symm =
        σ.trans (G.symm a) * (σ.trans (G.symm b) * σ.trans (G.symm c)) := by
      rw [σ.rev a, σ.rev b, σ.rev c]
      simp only [← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc]
    rw [← hi, moved_symm]
  have hord : ∀ {a b c : V} (hab : a < b) (hbc : b < c)
      (e1 : G.adj a b) (e2 : G.adj b c) (e3 : G.adj c a),
      moved (σ.trans e3 * (σ.trans e2 * σ.trans e1)) = triMoved G σ (triOf a b c) := by
    intro a b c hab hbc e1 e2 e3
    rw [triMoved_triOf G σ hab hbc e1 e2 (G.symm e3), ← σ.rev (G.symm e3)]
  have htri_mem : ∀ {a b c : V} (hab : a < b) (hbc : b < c)
      (e1 : G.adj a b) (e2 : G.adj b c) (e3 : G.adj a c),
      (a = u ∨ a = v ∨ a = w) → (b = u ∨ b = v ∨ b = w) → (c = u ∨ c = v ∨ c = w) →
      ∀ x y, (x, y) ∈ triOf a b c → (x = u ∨ x = v ∨ x = w) ∧ (y = u ∨ y = v ∨ y = w) := by
    intro a b c _ _ _ _ _ ha hb hc x y hxy
    simp only [triOf, mem_insert, mem_singleton, Prod.mk.injEq] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by assumption, by assumption⟩
  rcases lt_or_gt_of_ne huv with huv_lt | hvu_lt
  · rcases lt_or_gt_of_ne hvw with hvw_lt | hwv_lt
    · exact ⟨triOf u v w, triOf_mem_triangles G huv_lt hvw_lt h1 h2 (G.symm h3),
        hord huv_lt hvw_lt h1 h2 h3,
        htri_mem huv_lt hvw_lt h1 h2 (G.symm h3) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))⟩
    · rcases lt_or_gt_of_ne hwu with hwu_lt | huw_lt
      · refine ⟨triOf w u v, triOf_mem_triangles G hwu_lt huv_lt h3 h1 (G.symm h2), ?_,
          htri_mem hwu_lt huv_lt h3 h1 (G.symm h2) (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))⟩
        rw [hrot h1 h2 h3, hrot h2 h3 h1, hord hwu_lt huv_lt h3 h1 h2]
      · refine ⟨triOf u w v, triOf_mem_triangles G huw_lt hwv_lt (G.symm h3) (G.symm h2) h1, ?_,
          htri_mem huw_lt hwv_lt (G.symm h3) (G.symm h2) h1 (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))⟩
        rw [hrev h1 h2 h3, hord huw_lt hwv_lt (G.symm h3) (G.symm h2) (G.symm h1)]
  · rcases lt_or_gt_of_ne hvw with hvw_lt | hwv_lt
    · rcases lt_or_gt_of_ne hwu with hwu_lt | huw_lt
      · refine ⟨triOf v w u, triOf_mem_triangles G hvw_lt hwu_lt h2 h3 (G.symm h1), ?_,
          htri_mem hvw_lt hwu_lt h2 h3 (G.symm h1) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl)⟩
        rw [hrot h1 h2 h3, hord hvw_lt hwu_lt h2 h3 h1]
      · refine ⟨triOf v u w, triOf_mem_triangles G hvu_lt huw_lt (G.symm h1) (G.symm h3) h2, ?_,
          htri_mem hvu_lt huw_lt (G.symm h1) (G.symm h3) h2 (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))⟩
        rw [hrev h1 h2 h3, hrot (G.symm h3) (G.symm h2) (G.symm h1),
            hrot (G.symm h2) (G.symm h1) (G.symm h3),
            hord hvu_lt huw_lt (G.symm h1) (G.symm h3) (G.symm h2)]
    · refine ⟨triOf w v u, triOf_mem_triangles G hwv_lt hvu_lt (G.symm h2) (G.symm h1) h3, ?_,
        htri_mem hwv_lt hvu_lt (G.symm h2) (G.symm h1) h3 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl)⟩
      rw [hrev h1 h2 h3, hrot (G.symm h3) (G.symm h2) (G.symm h1),
          hord hwv_lt hvu_lt (G.symm h2) (G.symm h1) (G.symm h3)]

/-- Total triangle holonomy defect `D(σ) = ∑_{T ∈ triangles G} moved(T)`. -/
def triDefect {q : ℕ} (σ : Cover G q) : ℕ :=
  ∑ T ∈ triangles G, triMoved G σ T

lemma N_triangle {q : ℕ} (σ : Cover G q) {T : Finset (V × V)} (hT : T ∈ triangles G) :
    N G σ T = (q - triMoved G σ T) * q ^ (Fintype.card V - 3) := by
  obtain ⟨a, b, c, hab, hbc, e1, e2, e3, rfl, _, _, hN⟩ := triangle_structure G σ hT
  rw [triMoved_triOf G σ hab hbc e1 e2 e3]
  exact hN

lemma triMoved_le_q {q : ℕ} (σ : Cover G q) (T : Finset (V × V)) : triMoved G σ T ≤ q := by
  unfold triMoved
  by_cases h : ∃ a b c : V, a < b ∧ b < c ∧
      ∃ (_ : G.adj a b) (_ : G.adj b c) (_ : G.adj a c), T = triOf a b c
  · simp only [h, ↓reduceDIte]
    exact moved_le _
  · simp only [h, ↓reduceDIte]
    exact Nat.zero_le q

lemma triDefect_ge_two_of_not_isFlat {q : ℕ} {σ : Cover G q} (hnf : ¬ IsFlat G σ) :
    2 ≤ triDefect G σ := by
  unfold IsFlat at hnf
  push Not at hnf
  obtain ⟨u, v, w, h1, h2, h3, hne⟩ := hnf
  obtain ⟨T, hT, hm, _⟩ := moved_tri_eq_triMoved G σ h1 h2 h3
  have hge2 : 2 ≤ triMoved G σ T := by
    rw [← hm]
    exact moved_ge_two_of_ne_one hne
  have hle : triMoved G σ T ≤ triDefect G σ :=
    Finset.single_le_sum (f := triMoved G σ) (fun _ _ => Nat.zero_le _) hT
  omega

/-- Every rank-2 subset of `edges G` is either a forest (`A.card = 2`) or a triangle (`A ∈ triangles G`). -/
lemma rank2_classify {A : Finset (V × V)} (hA : A ⊆ edges G) (hr : rank A = 2) :
    A.card = 2 ∨ A ∈ triangles G := by
  have hge := rank_le_card A
  have hsmall : ∀ C ∈ comps A, C.card ≤ 3 := by
    intro C hC
    have hle : C.card - 1 ≤ rank A := by
      rw [rank_eq_sum]
      exact Finset.single_le_sum (f := fun X : Finset V => X.card - 1) (fun _ _ => Nat.zero_le _) hC
    omega
  have h2 := two_mul_card_le_three_mul_rank G hA hsmall
  have : A.card = 2 ∨ A.card = 3 := by omega
  rcases this with h2' | h3'
  · exact Or.inl h2'
  · exact Or.inr (mem_filter.mpr ⟨mem_powerset.mpr hA, h3', hr⟩)

/-- Every rank-3 subset with 4 edges containing a triangle `T` has exact match count
`(q - triMoved G σ T) * q ^ (n - 4)`. -/
lemma N_rank3_card4_tri {q : ℕ} (σ : Cover G q) {A T : Finset (V × V)}
    (hA : A ⊆ edges G) (hAcard : A.card = 4) (hArank : rank A = 3)
    (hT : T ∈ triangles G) (hTA : T ⊆ A) :
    N G σ A = (q - triMoved G σ T) * q ^ (Fintype.card V - 4) := by
  obtain ⟨a, b, c, hab, hbc, e1, e2, e3, rfl, hC0_T, hother_T, _⟩ := triangle_structure G σ hT
  have hTcard : (triOf a b c).card = 3 := (mem_filter.mp hT).2.1
  have hTrank : rank (triOf a b c) = 2 := (mem_filter.mp hT).2.2
  have hsdiff : (A \ triOf a b c).card = 1 := by
    rw [card_sdiff, inter_eq_left.mpr hTA, hAcard, hTcard]
  obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hsdiff
  have he_in_sdiff : e ∈ A \ triOf a b c := he_eq ▸ mem_singleton_self e
  obtain ⟨heA, henT⟩ := mem_sdiff.mp he_in_sdiff
  have hAeq : A = insert e (triOf a b c) := by
    ext x
    simp only [mem_insert]
    constructor
    · intro hx
      by_cases hxt : x ∈ triOf a b c
      · exact Or.inr hxt
      · left
        have : x ∈ A \ triOf a b c := mem_sdiff.mpr ⟨hx, hxt⟩
        rw [he_eq, mem_singleton] at this
        exact this
    · rintro (rfl | hx)
      · exact heA
      · exact hTA hx
  have hnot_reach : ¬ reachA (triOf a b c) e.1 e.2 := by
    intro hr
    have hc := (comps_insert (triOf a b c) e).1 hr
    rw [← hAeq] at hc
    unfold rank at hArank hTrank
    omega
  have he_adj : G.adj e.1 e.2 := adj_of_mem_edges G (hA heA)
  have he_ne : e.1 ≠ e.2 := ne_of_lt (lt_of_mem_edges G (hA heA))
  have hC0_reach : ∀ x y, x ∈ ({a, b, c} : Finset V) → y ∈ ({a, b, c} : Finset V) →
      reachA (triOf a b c) x y := by
    intro x y hx hy
    obtain ⟨u, _, hu⟩ := mem_image.mp hC0_T
    rw [← hu] at hx hy
    exact (reachA_symm (mem_compOf_iff.mp hx)).trans (mem_compOf_iff.mp hy)
  have hcomp_iso : ∀ x, x ∉ ({a, b, c} : Finset V) → compOf (triOf a b c) x = {x} := by
    intro x hx
    have hCx : compOf (triOf a b c) x ∈ comps (triOf a b c) := mem_image_of_mem _ (mem_univ x)
    have hne : compOf (triOf a b c) x ≠ {a, b, c} := fun h => hx (h ▸ mem_compOf_self _ x)
    have hc1 := hother_T _ hCx hne
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc1
    have hxy : x = y := mem_singleton.mp (hy ▸ mem_compOf_self _ x)
    exact hy.trans (by rw [hxy])
  have hTsub_edges : triOf a b c ⊆ edges G := hTA.trans hA
  let γ := (σ.trans e3).symm * (σ.trans e2 * σ.trans e1)
  let γ' := (σ.trans e2 * σ.trans e1).symm * σ.trans e3
  have hγ'_eq : γ' = γ.symm := by
    simp only [γ, γ', ← Equiv.Perm.inv_def, mul_inv_rev, inv_inv, mul_assoc]
  rw [triMoved_triOf G σ hab hbc e1 e2 e3]
  have hac : a < c := lt_trans hab hbc
  have hnot_both : ¬ (e.1 ∈ ({a, b, c} : Finset V) ∧ e.2 ∈ ({a, b, c} : Finset V)) := by
    rintro ⟨h1, h2⟩; exact hnot_reach (hC0_reach e.1 e.2 h1 h2)
  have hT_compN : ∀ (C : Finset V) (hC : C ∈ comps A),
      ({a, b, c} : Finset V) ⊆ C → compEdges A C = triOf a b c ∨ compEdges A C = insert e (triOf a b c) →
      compN G σ A C = q - moved γ := by
    intro C hC hsubC hce
    have ha_mem : a ∈ C := hsubC (by simp)
    have hb_mem : b ∈ C := hsubC (by simp)
    have hc_mem : c ∈ C := hsubC (by simp)
    let φ₀ : V → Equiv.Perm (Lab q) := fun v =>
      if v = b then σ.trans e1 else if v = c then σ.trans e2 * σ.trans e1 else 1
    have hφ₀a : φ₀ a = 1 := by simp [φ₀, ne_of_lt hab, ne_of_lt hac]
    have hφ₀b : φ₀ b = σ.trans e1 := by simp [φ₀]
    have hφ₀c : φ₀ c = σ.trans e2 * σ.trans e1 := by simp [φ₀, ne_of_gt hbc]
    rcases hce with hceT | hceA
    · have hCeq : C = {a, b, c} := by
        apply Finset.Subset.antisymm _ hsubC
        intro v hv
        by_contra hv_not
        obtain ⟨u, _, rfl⟩ := mem_image.mp hC
        have hr : reachA A a v := (reachA_symm (mem_compOf_iff.mp ha_mem)).trans (mem_compOf_iff.mp hv)
        have hstep_T : ∀ x y, reachA A a x → adjA A x y → (x ∈ ({a, b, c} : Finset V) → y ∈ ({a, b, c} : Finset V)) := by
          intro x y hax hxy hx
          have hxe : (x, y) ∈ compEdges A (compOf A u) ∨ (y, x) ∈ compEdges A (compOf A u) := by
            have hxC : x ∈ compOf A u := mem_compOf_iff.mpr ((mem_compOf_iff.mp ha_mem).trans hax)
            have hyC : y ∈ compOf A u := mem_compOf_iff.mpr ((mem_compOf_iff.mp ha_mem).trans (hax.tail hxy))
            rcases hxy with h1 | h2
            · exact Or.inl (mem_filter.mpr ⟨h1, hxC⟩)
            · exact Or.inr (mem_filter.mpr ⟨h2, hyC⟩)
          rw [hceT] at hxe
          rcases hxe with h1 | h2
          · simp only [triOf, mem_insert, mem_singleton, Prod.mk.injEq] at h1
            rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
          · simp only [triOf, mem_insert, mem_singleton, Prod.mk.injEq] at h2
            rcases h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
        have : v ∈ ({a, b, c} : Finset V) := by
          clear hv_not hv
          unfold reachA at hr
          induction hr with
          | refl => simp
          | tail hax hxy ih => exact hstep_T _ _ hax hxy ih
        exact hv_not this
      have he1_in : (a, b) ∈ compEdges A C := hceT ▸ by simp [triOf]
      have he2_in : (b, c) ∈ compEdges A C := hceT ▸ by simp [triOf]
      have he3_in : (a, c) ∈ compEdges A C := hceT ▸ by simp [triOf]
      have hdet : ∀ x : {v : V // v ∈ C} → Lab q, compMatch G σ A C x →
          ∀ v : {v : V // v ∈ C}, x v = φ₀ v.val (x ⟨a, ha_mem⟩) := by
        intro x hx ⟨v, hv⟩
        have hm1 := hx (a, b) he1_in e1 ha_mem hb_mem
        have hm2 := hx (b, c) he2_in e2 hb_mem hc_mem
        rw [hCeq] at hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · simp [hφ₀a]
        · simp [hφ₀b, hm1]
        · simp [hφ₀c, Equiv.Perm.mul_apply, hm1, hm2]
      have hloop : ∀ d ∈ compEdges A C, ∀ h : G.adj d.1 d.2,
          (φ₀ d.2).symm * (σ.trans h * φ₀ d.1) = 1 ∨ (φ₀ d.2).symm * (σ.trans h * φ₀ d.1) = γ' := by
        intro d hd h
        rw [hceT] at hd; simp only [triOf, mem_insert, mem_singleton] at hd
        rcases hd with rfl | rfl | rfl
        · left; rw [hφ₀a, hφ₀b, mul_one, ← Equiv.Perm.inv_def, inv_mul_cancel]
        · left; rw [hφ₀b, hφ₀c]; simp only [← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_mul_cancel]
        · right; rw [hφ₀a, hφ₀c, mul_one]
      have hex : ∃ d ∈ compEdges A C, ∃ h : G.adj d.1 d.2,
          (φ₀ d.2).symm * (σ.trans h * φ₀ d.1) = γ' :=
        ⟨(a, c), he3_in, e3, by rw [hφ₀a, hφ₀c, mul_one]⟩
      rw [compN_unicyclic G σ hA hC a ha_mem φ₀ hφ₀a hdet γ' hloop hex, hγ'_eq, moved_symm]
    · -- `e` connects one vertex in `{a,b,c}` to one vertex `d ∉ {a,b,c}`
      have he_in_C : e ∈ compEdges A C := hceA ▸ mem_insert_self e _
      obtain ⟨he1C, he2C⟩ := compEdges_both_mem hC he_in_C
      have he1_or_he2 : e.1 ∈ ({a, b, c} : Finset V) ∨ e.2 ∈ ({a, b, c} : Finset V) := by
        by_contra hneither
        push Not at hneither
        obtain ⟨h1n, h2n⟩ := hneither
        obtain ⟨u, _, rfl⟩ := mem_image.mp hC
        have hr : reachA (insert e (triOf a b c)) a e.1 :=
          hAeq ▸ (reachA_symm (mem_compOf_iff.mp ha_mem)).trans (mem_compOf_iff.mp he1C)
        rw [reachA_insert_iff] at hr
        have hno1 : ¬ reachA (triOf a b c) a e.1 := by
          intro h; have := compOf_eq_iff.mpr h
          have : a ∈ compOf (triOf a b c) e.1 := this ▸ mem_compOf_self _ a
          rw [hcomp_iso e.1 h1n, mem_singleton] at this
          exact h1n (this ▸ by simp)
        have hno2 : ¬ reachA (triOf a b c) a e.2 := by
          intro h; have := compOf_eq_iff.mpr h
          have : a ∈ compOf (triOf a b c) e.2 := this ▸ mem_compOf_self _ a
          rw [hcomp_iso e.2 h2n, mem_singleton] at this
          exact h2n (this ▸ by simp)
        rcases hr with h | ⟨h, _⟩ | ⟨h, _⟩
        · exact hno1 h
        · exact hno1 h
        · exact hno2 h
      have hC_sub_4 : ∀ v ∈ C, v ∈ ({a, b, c} : Finset V) ∨ v = e.1 ∨ v = e.2 := by
        intro v hv
        obtain ⟨u, _, rfl⟩ := mem_image.mp hC
        have hr : reachA (insert e (triOf a b c)) a v :=
          hAeq ▸ (reachA_symm (mem_compOf_iff.mp ha_mem)).trans (mem_compOf_iff.mp hv)
        rw [reachA_insert_iff] at hr
        have hTmem : ∀ w, reachA (triOf a b c) a w → w ∈ ({a, b, c} : Finset V) := by
          intro w hw
          have h1 : compOf (triOf a b c) a = {a, b, c} := by
            obtain ⟨u0, _, hu0⟩ := mem_image.mp hC0_T
            have ha0 : a ∈ compOf (triOf a b c) u0 := hu0.symm ▸ by simp
            exact (compOf_eq_iff.mpr (reachA_symm (mem_compOf_iff.mp ha0))).trans hu0
          exact h1 ▸ mem_compOf_iff.mpr hw
        rcases hr with h | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inl (hTmem v h)
        · by_cases he2T : e.2 ∈ ({a, b, c} : Finset V)
          · exact Or.inl (hTmem v ((hC0_reach a e.2 (by simp) he2T).trans h2))
          · right; right
            have : v ∈ compOf (triOf a b c) e.2 := mem_compOf_iff.mpr h2
            rw [hcomp_iso e.2 he2T, mem_singleton] at this; exact this
        · by_cases he1T : e.1 ∈ ({a, b, c} : Finset V)
          · exact Or.inl (hTmem v ((hC0_reach a e.1 (by simp) he1T).trans h2))
          · right; left
            have : v ∈ compOf (triOf a b c) e.1 := mem_compOf_iff.mpr h2
            rw [hcomp_iso e.1 he1T, mem_singleton] at this; exact this
      have he1_in : (a, b) ∈ compEdges A C := hceA ▸ mem_insert_of_mem (by simp [triOf])
      have he2_in : (b, c) ∈ compEdges A C := hceA ▸ mem_insert_of_mem (by simp [triOf])
      have he3_in : (a, c) ∈ compEdges A C := hceA ▸ mem_insert_of_mem (by simp [triOf])
      rcases he1_or_he2 with he1T | he2T
      · have he2nT : e.2 ∉ ({a, b, c} : Finset V) := fun h => hnot_both ⟨he1T, h⟩
        let φ : V → Equiv.Perm (Lab q) := fun v =>
          if v = e.2 then σ.trans he_adj * φ₀ e.1 else φ₀ v
        have hφ_on_T : ∀ v ∈ ({a, b, c} : Finset V), φ v = φ₀ v := by
          intro v hv; have hne : v ≠ e.2 := fun h => he2nT (h ▸ hv); simp [φ, hne]
        have hφa : φ a = 1 := by rw [hφ_on_T a (by simp), hφ₀a]
        have hφb : φ b = σ.trans e1 := by rw [hφ_on_T b (by simp), hφ₀b]
        have hφc : φ c = σ.trans e2 * σ.trans e1 := by rw [hφ_on_T c (by simp), hφ₀c]
        have hφe2 : φ e.2 = σ.trans he_adj * φ₀ e.1 := by simp [φ]
        have hdet : ∀ x : {v : V // v ∈ C} → Lab q, compMatch G σ A C x →
            ∀ v : {v : V // v ∈ C}, x v = φ v.val (x ⟨a, ha_mem⟩) := by
          intro x hx ⟨v, hv⟩
          have hm1 := hx (a, b) he1_in e1 ha_mem hb_mem
          have hm2 := hx (b, c) he2_in e2 hb_mem hc_mem
          have hme := hx e he_in_C he_adj he1C he2C
          have hTdet : ∀ w (hw : w ∈ ({a, b, c} : Finset V)),
              x ⟨w, hsubC hw⟩ = φ₀ w (x ⟨a, ha_mem⟩) := by
            intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · simp [hφ₀a]
            · simp [hφ₀b, hm1]
            · simp [hφ₀c, Equiv.Perm.mul_apply, hm1, hm2]
          rcases hC_sub_4 v hv with hvT | rfl | rfl
          · rw [hφ_on_T v hvT]; exact hTdet v hvT
          · rw [hφ_on_T e.1 he1T]; exact hTdet e.1 he1T
          · rw [hφe2, Equiv.Perm.mul_apply, ← hTdet e.1 he1T, hme]
        have hloop : ∀ d ∈ compEdges A C, ∀ h : G.adj d.1 d.2,
            (φ d.2).symm * (σ.trans h * φ d.1) = 1 ∨ (φ d.2).symm * (σ.trans h * φ d.1) = γ' := by
          intro d hd h
          rw [hceA] at hd; rcases mem_insert.mp hd with hde | hdT
          · left; cases hde; rw [hφe2, hφ_on_T e.1 he1T]
            simp only [← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_mul_cancel]
          · simp only [triOf, mem_insert, mem_singleton] at hdT
            rcases hdT with rfl | rfl | rfl
            · left; rw [hφa, hφb, mul_one, ← Equiv.Perm.inv_def, inv_mul_cancel]
            · left; rw [hφb, hφc]; simp only [← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_mul_cancel]
            · right; rw [hφa, hφc, mul_one]
        have hex : ∃ d ∈ compEdges A C, ∃ h : G.adj d.1 d.2,
            (φ d.2).symm * (σ.trans h * φ d.1) = γ' :=
          ⟨(a, c), he3_in, e3, by rw [hφa, hφc, mul_one]⟩
        rw [compN_unicyclic G σ hA hC a ha_mem φ hφa hdet γ' hloop hex, hγ'_eq, moved_symm]
      · have he1nT : e.1 ∉ ({a, b, c} : Finset V) := fun h => hnot_both ⟨h, he2T⟩
        let φ : V → Equiv.Perm (Lab q) := fun v =>
          if v = e.1 then (σ.trans he_adj).symm * φ₀ e.2 else φ₀ v
        have hφ_on_T : ∀ v ∈ ({a, b, c} : Finset V), φ v = φ₀ v := by
          intro v hv; have hne : v ≠ e.1 := fun h => he1nT (h ▸ hv); simp [φ, hne]
        have hφa : φ a = 1 := by rw [hφ_on_T a (by simp), hφ₀a]
        have hφb : φ b = σ.trans e1 := by rw [hφ_on_T b (by simp), hφ₀b]
        have hφc : φ c = σ.trans e2 * σ.trans e1 := by rw [hφ_on_T c (by simp), hφ₀c]
        have hφe1 : φ e.1 = (σ.trans he_adj).symm * φ₀ e.2 := by simp [φ]
        have hdet : ∀ x : {v : V // v ∈ C} → Lab q, compMatch G σ A C x →
            ∀ v : {v : V // v ∈ C}, x v = φ v.val (x ⟨a, ha_mem⟩) := by
          intro x hx ⟨v, hv⟩
          have hm1 := hx (a, b) he1_in e1 ha_mem hb_mem
          have hm2 := hx (b, c) he2_in e2 hb_mem hc_mem
          have hme := hx e he_in_C he_adj he1C he2C
          have hTdet : ∀ w (hw : w ∈ ({a, b, c} : Finset V)),
              x ⟨w, hsubC hw⟩ = φ₀ w (x ⟨a, ha_mem⟩) := by
            intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · simp [hφ₀a]
            · simp [hφ₀b, hm1]
            · simp [hφ₀c, Equiv.Perm.mul_apply, hm1, hm2]
          rcases hC_sub_4 v hv with hvT | rfl | rfl
          · rw [hφ_on_T v hvT]; exact hTdet v hvT
          · rw [hφe1, Equiv.Perm.mul_apply, ← hTdet e.2 he2T, ← hme, (σ.trans he_adj).symm_apply_apply]
          · rw [hφ_on_T e.2 he2T]; exact hTdet e.2 he2T
        have hloop : ∀ d ∈ compEdges A C, ∀ h : G.adj d.1 d.2,
            (φ d.2).symm * (σ.trans h * φ d.1) = 1 ∨ (φ d.2).symm * (σ.trans h * φ d.1) = γ' := by
          intro d hd h
          rw [hceA] at hd; rcases mem_insert.mp hd with hde | hdT
          · left; cases hde; rw [hφe1, hφ_on_T e.2 he2T]
            simp only [← Equiv.Perm.inv_def, mul_inv_cancel_left, inv_mul_cancel]
          · simp only [triOf, mem_insert, mem_singleton] at hdT
            rcases hdT with rfl | rfl | rfl
            · left; rw [hφa, hφb, mul_one, ← Equiv.Perm.inv_def, inv_mul_cancel]
            · left; rw [hφb, hφc]; simp only [← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_mul_cancel]
            · right; rw [hφa, hφc, mul_one]
        have hex : ∃ d ∈ compEdges A C, ∃ h : G.adj d.1 d.2,
            (φ d.2).symm * (σ.trans h * φ d.1) = γ' :=
          ⟨(a, c), he3_in, e3, by rw [hφa, hφc, mul_one]⟩
        rw [compN_unicyclic G σ hA hC a ha_mem φ hφa hdet γ' hloop hex, hγ'_eq, moved_symm]
  -- Now evaluate `N G σ A = ∏ C ∈ comps A, compN G σ A C`:
  let Ca := compOf A a
  have hCa : Ca ∈ comps A := mem_image_of_mem _ (mem_univ a)
  have hsubCa : ({a, b, c} : Finset V) ⊆ Ca := by
    intro v hv
    exact mem_compOf_iff.mpr (reachA_mono hTA (hC0_reach a v (by simp) hv))
  have hceCa : compEdges A Ca = triOf a b c ∨ compEdges A Ca = insert e (triOf a b c) := by
    by_cases heCa : e.1 ∈ Ca
    · right
      ext d; simp only [compEdges, mem_filter, hAeq, mem_insert]
      constructor
      · exact fun h => h.1
      · rintro (rfl | hdT)
        · exact ⟨Or.inl rfl, heCa⟩
        · refine ⟨Or.inr hdT, hsubCa ?_⟩
          simp only [triOf, mem_insert, mem_singleton] at hdT
          rcases hdT with rfl | rfl | rfl <;> simp
    · left
      ext d; simp only [compEdges, mem_filter, hAeq, mem_insert]
      constructor
      · rintro ⟨rfl | hdT, hd1⟩
        · exact False.elim (heCa hd1)
        · exact hdT
      · intro hdT
        refine ⟨Or.inr hdT, hsubCa ?_⟩
        simp only [triOf, mem_insert, mem_singleton] at hdT
        rcases hdT with rfl | rfl | rfl <;> simp
  have hcomp_Ca : compN G σ A Ca = q - moved γ := hT_compN Ca hCa hsubCa hceCa
  -- Every OTHER component `C ∈ (comps A).erase Ca` is a forest (`compEdges A C ⊆ {e}`), so `compN = q`!
  have hcomp_other : ∀ C ∈ (comps A).erase Ca, compN G σ A C = q := by
    intro C hC
    have hCm := mem_of_mem_erase hC
    have hCne := ne_of_mem_erase hC
    have hdisj := comps_disjoint hCm hCa hCne
    have hsub_e : compEdges A C ⊆ {e} := by
      intro d hd
      have hdA : d ∈ A := (mem_filter.mp hd).1
      rw [hAeq] at hdA
      rcases mem_insert.mp hdA with hde | hdT
      · rw [hde]; exact mem_singleton_self e
      · exfalso
        have hd1Ca : d.1 ∈ Ca := hsubCa (by
          simp only [triOf, mem_insert, mem_singleton] at hdT
          rcases hdT with rfl | rfl | rfl <;> simp)
        exact Finset.disjoint_left.mp hdisj (mem_filter.mp hd).2 hd1Ca
    have hle1 : (compEdges A C).card ≤ 1 := (card_le_card hsub_e).trans (by simp)
    have hge_c := comp_card_sub_one_le_edges G hA hCm
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (comps_nonempty hCm)
    obtain ⟨φ, _, _, Tspan, hTsub, hTcard, hTtriv⟩ := exists_tree_potential G σ hA hCm r hr
    have hce_eq : (compEdges A C).card = C.card - 1 := by
      by_cases h0 : (compEdges A C).card = 0
      · omega
      · have hc1 : (compEdges A C).card = 1 := by omega
        obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hc1
        have hd_in : d ∈ compEdges A C := hd_eq ▸ mem_singleton_self d
        obtain ⟨h1, h2⟩ := compEdges_both_mem hCm hd_in
        have hd_ne : d.1 ≠ d.2 := ne_of_lt (lt_of_mem_edges G (hA (mem_filter.mp hd_in).1))
        have hge2 : 2 ≤ C.card := by
          have hs : ({d.1, d.2} : Finset V) ⊆ C := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          exact (card_pair hd_ne) ▸ card_le_card hs
        omega
    have hTeq : Tspan = compEdges A C :=
      Finset.eq_of_subset_of_card_le hTsub (by omega)
    exact compN_eq_of_potential G σ hA hCm φ (fun d hd h => hTtriv d (hTeq ▸ hd) h)
  rw [N_eq_prod_compN, ← Finset.mul_prod_erase _ _ hCa, hcomp_Ca]
  have hprod : ∏ C ∈ (comps A).erase Ca, compN G σ A C = q ^ (Fintype.card V - 4) := by
    rw [Finset.prod_congr rfl hcomp_other, Finset.prod_const, card_erase_of_mem hCa]
    have hr := hArank
    unfold rank at hr
    have hle := comps_card_le A
    have hpos : 1 ≤ (comps A).card := Finset.card_pos.mpr ⟨_, hCa⟩
    congr 1
    omega
  rw [hprod]

/-- Diamond bound on a 4-vertex, 5-edge component `{u, w, x, y}` where `u-w`, `u-x`, `u-y`,
`w-x`, `w-y` are all in `A`: `q - compN G σ A C ≤ triDefect G σ`. -/
lemma diamond_compN_bound {q : ℕ} (σ : Cover G q) {A : Finset (V × V)} (hA : A ⊆ edges G)
    {C : Finset V} (hC : C ∈ comps A) (u w x y : V)
    (huw : u ≠ w) (hux : u ≠ x) (huy : u ≠ y) (hwx : w ≠ x) (hwy : w ≠ y) (hxy : x ≠ y)
    (hCeq : C = {u, w, x, y})
    (hAeq : compEdges A C = {ordEdge u w, ordEdge u x, ordEdge u y, ordEdge w x, ordEdge w y}) :
    q - compN G σ A C ≤ triDefect G σ := by
  have huC : u ∈ C := hCeq ▸ by simp
  have hwC : w ∈ C := hCeq ▸ by simp
  have hxC : x ∈ C := hCeq ▸ by simp
  have hyC : y ∈ C := hCeq ▸ by simp
  have hmemA : ∀ p q', ordEdge p q' ∈ compEdges A C → G.adj p q' := by
    intro p q' hm
    have hadj := adj_of_mem_edges G (hA (mem_filter.mp hm).1)
    unfold ordEdge at hadj
    split_ifs at hadj
    · exact hadj
    · exact G.symm hadj
  have e_uw : G.adj u w := hmemA u w (hAeq ▸ by simp)
  have e_ux : G.adj u x := hmemA u x (hAeq ▸ by simp)
  have e_uy : G.adj u y := hmemA u y (hAeq ▸ by simp)
  have e_wx : G.adj w x := hmemA w x (hAeq ▸ by simp)
  have e_wy : G.adj w y := hmemA w y (hAeq ▸ by simp)
  let φ : V → Equiv.Perm (Lab q) := fun v =>
    if v = w then σ.trans e_uw else if v = x then σ.trans e_ux else if v = y then σ.trans e_uy else 1
  have hφu : φ u = 1 := by simp [φ, huw, hux, huy]
  have hφw : φ w = σ.trans e_uw := by simp [φ]
  have hφx : φ x = σ.trans e_ux := by simp [φ, hwx.symm]
  have hφy : φ y = σ.trans e_uy := by simp [φ, hwy.symm, hxy.symm]
  have hmatch_dir : ∀ {p q' : V} (hp : p ∈ C) (hq' : q' ∈ C) (hadj : G.adj p q'),
      ordEdge p q' ∈ compEdges A C →
      ∀ col : {v : V // v ∈ C} → Lab q, compMatch G σ A C col →
      σ.trans hadj (col ⟨p, hp⟩) = col ⟨q', hq'⟩ := by
    intro p q' hp hq' hadj hm col hcol
    unfold ordEdge at hm
    by_cases hlt : p < q'
    · simp only [hlt, ↓reduceIte] at hm
      exact hcol (p, q') hm hadj hp hq'
    · simp only [hlt, ↓reduceIte] at hm
      have hrev := hcol (q', p) hm (G.symm hadj) hq' hp
      rw [σ.rev hadj] at hrev
      exact (Equiv.symm_apply_eq (σ.trans hadj)).mp hrev |>.symm
  have hdet : ∀ col : {v : V // v ∈ C} → Lab q, compMatch G σ A C col →
      ∀ v : {v : V // v ∈ C}, col v = φ v.val (col ⟨u, huC⟩) := by
    intro col hcol ⟨v, hv⟩
    rw [hCeq] at hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · simp [hφu]
    · rw [hφw]; exact (hmatch_dir huC hwC e_uw (hAeq ▸ by simp) col hcol).symm
    · rw [hφx]; exact (hmatch_dir huC hxC e_ux (hAeq ▸ by simp) col hcol).symm
    · rw [hφy]; exact (hmatch_dir huC hyC e_uy (hAeq ▸ by simp) col hcol).symm
  rw [compN_eq_fixSet_of_tree G σ hA hC u huC φ hφu hdet]
  let γ₁ := (σ.trans e_ux).symm * (σ.trans e_wx * σ.trans e_uw)
  let γ₂ := (σ.trans e_uy).symm * (σ.trans e_wy * σ.trans e_uw)
  have hconj_edge : ∀ {p q' : V} (hadj : G.adj p q') (hm : ordEdge p q' ∈ compEdges A C),
      ((φ (ordEdge p q').2).symm *
        (σ.trans (adj_of_mem_edges G (hA (mem_filter.mp hm).1)) * φ (ordEdge p q').1)) =
        (φ q').symm * (σ.trans hadj * φ p) ∨
      ((φ (ordEdge p q').2).symm *
        (σ.trans (adj_of_mem_edges G (hA (mem_filter.mp hm).1)) * φ (ordEdge p q').1)) =
        ((φ q').symm * (σ.trans hadj * φ p)).symm := by
    intro p q' hadj hm
    unfold ordEdge
    by_cases hlt : p < q'
    · left; simp only [hlt, ↓reduceIte]
    · right
      simp only [hlt, ↓reduceIte]
      have hrev := σ.rev hadj
      simp only [← Equiv.Perm.inv_def, mul_inv_rev, inv_inv, mul_assoc] at hrev ⊢
      rw [← hrev]
  -- Every element of the image `F` fixes every element in `fixSet {γ₁, γ₂}`!
  have hsub_fix : fixSet {γ₁, γ₂} ⊆ fixSet ((compEdges A C).attach.image fun e =>
      (φ e.val.2).symm * (σ.trans (adj_of_mem_edges G (hA (mem_filter.mp e.property).1)) * φ e.val.1)) := by
    intro c hc
    have hc1 : γ₁ c = c := (mem_filter.mp hc).2 γ₁ (by simp)
    have hc2 : γ₂ c = c := (mem_filter.mp hc).2 γ₂ (by simp)
    refine mem_filter.mpr ⟨mem_univ c, fun π hπ => ?_⟩
    obtain ⟨⟨d, hd⟩, _, rfl⟩ := mem_image.mp hπ
    have hd_mem := hd
    rw [hAeq] at hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · rcases hconj_edge e_uw hd_mem with h | h <;> rw [h]
      · rw [hφu, hφw, mul_one]; simp only [← Equiv.Perm.inv_def, inv_mul_cancel]; rfl
      · rw [hφu, hφw, mul_one]; simp only [← Equiv.Perm.inv_def, inv_mul_cancel, inv_one]; rfl
    · rcases hconj_edge e_ux hd_mem with h | h <;> rw [h]
      · rw [hφu, hφx, mul_one]; simp only [← Equiv.Perm.inv_def, inv_mul_cancel]; rfl
      · rw [hφu, hφx, mul_one]; simp only [← Equiv.Perm.inv_def, inv_mul_cancel, inv_one]; rfl
    · rcases hconj_edge e_uy hd_mem with h | h <;> rw [h]
      · rw [hφu, hφy, mul_one]; simp only [← Equiv.Perm.inv_def, inv_mul_cancel]; rfl
      · rw [hφu, hφy, mul_one]; simp only [← Equiv.Perm.inv_def, inv_mul_cancel, inv_one]; rfl
    · rcases hconj_edge e_wx hd_mem with h | h <;> rw [h, hφw, hφx]
      · exact hc1
      · exact (Equiv.symm_apply_eq γ₁).mpr hc1.symm
    · rcases hconj_edge e_wy hd_mem with h | h <;> rw [h, hφw, hφy]
      · exact hc2
      · exact (Equiv.symm_apply_eq γ₂).mpr hc2.symm
  have hsub_card := card_le_card hsub_fix
  have hfix_bd := card_sub_fixSet_le_sum_moved ({γ₁, γ₂} : Finset (Equiv.Perm (Lab q)))
  have hsum_pair : ∑ π ∈ ({γ₁, γ₂} : Finset (Equiv.Perm (Lab q))), moved π ≤ moved γ₁ + moved γ₂ := by
    by_cases heq : γ₁ = γ₂
    · rw [heq, Finset.pair_eq_singleton, Finset.sum_singleton]; omega
    · rw [Finset.sum_pair heq]
  -- Match `moved γ₁` and `moved γ₂` with TWO DISTINCT triangles `T₁, T₂ ∈ triangles G`!
  obtain ⟨T₁, hT₁, hm₁, hV₁⟩ := moved_tri_eq_triMoved G σ e_uw e_wx (G.symm e_ux)
  obtain ⟨T₂, hT₂, hm₂, hV₂⟩ := moved_tri_eq_triMoved G σ e_uw e_wy (G.symm e_uy)
  have hTne : T₁ ≠ T₂ := by
    intro heq
    obtain ⟨a1, b1, c1, hab1, hbc1, _, _, _, hT1eq, _, _, _⟩ := triangle_structure G σ hT₁
    -- `x` must appear in `T₁`? Wait: `T₁` has 3 distinct vertices all in `{u, w, x}`, so `{a1,b1,c1} = {u,w,x}`!
    have hab_T1 : (a1, b1) ∈ T₁ := by rw [hT1eq]; simp [triOf]
    have hbc_T1 : (b1, c1) ∈ T₁ := by rw [hT1eq]; simp [triOf]
    have ha1_1 := (hV₁ a1 b1 hab_T1).1
    have hb1_1 := (hV₁ a1 b1 hab_T1).2
    have hc1_1 := (hV₁ b1 c1 hbc_T1).2
    have ha1_2 := (hV₂ a1 b1 (heq ▸ hab_T1)).1
    have hb1_2 := (hV₂ a1 b1 (heq ▸ hab_T1)).2
    have hc1_2 := (hV₂ b1 c1 (heq ▸ hbc_T1)).2
    have hsub1 : ({a1, b1, c1} : Finset V) ⊆ {u, w, x} := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl <;> assumption
    have hsub2 : ({a1, b1, c1} : Finset V) ⊆ {u, w, y} := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl <;> assumption
    have hc3 : ({a1, b1, c1} : Finset V).card = 3 := by
      rw [card_insert_of_notMem (by simp [ne_of_lt hab1, ne_of_lt (lt_trans hab1 hbc1)]),
          card_insert_of_notMem (by simp [ne_of_lt hbc1]), card_singleton]
    have hsub_uw : ({a1, b1, c1} : Finset V) ⊆ {u, w} := by
      intro z hz
      have h1 := hsub1 hz
      have h2 := hsub2 hz
      simp only [mem_insert, mem_singleton] at h1 h2 ⊢
      rcases h1 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rcases h2 with h | h | h
        · exact False.elim (hux h.symm)
        · exact False.elim (hwx h.symm)
        · exact False.elim (hxy h)
    have hle2 : ({a1, b1, c1} : Finset V).card ≤ 2 :=
      (card_le_card hsub_uw).trans (by rw [card_pair huw])
    omega
  have hγ₁_eq : moved γ₁ = triMoved G σ T₁ := by
    have hrev1 : σ.trans (G.symm e_ux) = (σ.trans e_ux).symm := σ.rev e_ux
    simpa [γ₁, hrev1] using hm₁
  have hγ₂_eq : moved γ₂ = triMoved G σ T₂ := by
    have hrev2 : σ.trans (G.symm e_uy) = (σ.trans e_uy).symm := σ.rev e_uy
    simpa [γ₂, hrev2] using hm₂
  have hsum_le : triMoved G σ T₁ + triMoved G σ T₂ ≤ triDefect G σ := by
    have hpair_sub : ({T₁, T₂} : Finset (Finset (V × V))) ⊆ triangles G := by
      intro T hT; simp only [mem_insert, mem_singleton] at hT; rcases hT with rfl | rfl <;> assumption
    calc triMoved G σ T₁ + triMoved G σ T₂
        = ∑ T ∈ ({T₁, T₂} : Finset (Finset (V × V))), triMoved G σ T := (Finset.sum_pair hTne).symm
      _ ≤ ∑ T ∈ triangles G, triMoved G σ T :=
          Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (fun _ _ _ => Nat.zero_le _)
  omega

/-- Every `K₄`-free graph has no rank-3 subset with `≥ 6` edges, and every 5-edge rank-3 subset
satisfies `q ^ (n - 3) - N G σ A ≤ triDefect G σ * q ^ (n - 4)`. -/
lemma rank3_ge5_k4free {q : ℕ} (σ : Cover G q) (hk4 : IsK4Free G) {A : Finset (V × V)}
    (hA : A ⊆ edges G) (hArank : rank A = 3) (hAge : 5 ≤ A.card) :
    A.card = 5 ∧ q ^ (Fintype.card V - 3) - N G σ A ≤ triDefect G σ * q ^ (Fintype.card V - 4) := by
  -- Must have a component `C₀` of card 4 (else `2 * A.card ≤ 3 * 3 = 9`, impossible since `A.card ≥ 5`)
  have hex4 : ∃ C₀ ∈ comps A, 4 ≤ C₀.card := by
    by_contra hall
    push Not at hall
    have hle : ∀ C ∈ comps A, C.card ≤ 3 := fun C hC => Nat.lt_succ_iff.mp (hall C hC)
    have h2 := two_mul_card_le_three_mul_rank G hA hle
    omega
  obtain ⟨C₀, hC₀, hC₀_ge⟩ := hex4
  have hC₀_le : C₀.card - 1 ≤ rank A := by
    rw [rank_eq_sum]
    exact Finset.single_le_sum (f := fun X : Finset V => X.card - 1) (fun _ _ => Nat.zero_le _) hC₀
  have hC₀_card : C₀.card = 4 := by omega
  have hother : ∀ C ∈ comps A, C ≠ C₀ → C.card = 1 := by
    intro C hC hne
    have hsum : (C₀.card - 1) + ∑ X ∈ (comps A).erase C₀, (X.card - 1) = 3 := by
      rw [Finset.add_sum_erase (comps A) (fun X : Finset V => X.card - 1) hC₀, ← rank_eq_sum, hArank]
    have hle : C.card - 1 ≤ ∑ X ∈ (comps A).erase C₀, (X.card - 1) :=
      Finset.single_le_sum (f := fun X : Finset V => X.card - 1) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨hne, hC⟩)
    have h1 := comps_nonempty hC
    omega
  obtain ⟨v0, v1, v2, v3, h01, h12, h23, hC0eq⟩ := finset_card_four_ordered hC₀_card
  have h02 : v0 < v2 := lt_trans h01 h12
  have h03 : v0 < v3 := lt_trans h02 h23
  have h13 : v1 < v3 := lt_trans h12 h23
  let K : Finset (V × V) := {(v0, v1), (v0, v2), (v0, v3), (v1, v2), (v1, v3), (v2, v3)}
  have hKcard : K.card = 6 := by
    unfold K
    rw [card_insert_of_notMem (by simp [ne_of_lt h01, ne_of_lt h12, ne_of_lt h13]),
        card_insert_of_notMem (by simp [ne_of_lt h01, ne_of_lt h02, ne_of_lt h23]),
        card_insert_of_notMem (by simp [ne_of_lt h01, ne_of_lt h02]),
        card_insert_of_notMem (by simp [ne_of_lt h12, ne_of_lt h23]),
        card_insert_of_notMem (by simp [ne_of_lt h12]),
        card_singleton]
  have hce_eq_A : compEdges A C₀ = A := by
    apply Finset.Subset.antisymm (filter_subset _ _)
    intro e he
    refine mem_filter.mpr ⟨he, ?_⟩
    have hC1 : compOf A e.1 ∈ comps A := mem_image_of_mem _ (mem_univ e.1)
    by_cases heq : compOf A e.1 = C₀
    · exact heq ▸ mem_compOf_self A e.1
    · exfalso
      have hc1 := hother _ hC1 heq
      have h1 : e.1 ∈ compOf A e.1 := mem_compOf_self A e.1
      have h2 : e.2 ∈ compOf A e.1 := mem_compOf_iff.mpr (.single (Or.inl he))
      have hne : e.1 ≠ e.2 := ne_of_lt (lt_of_mem_edges G (hA he))
      have hge2 : 2 ≤ (compOf A e.1).card := by
        have hs : ({e.1, e.2} : Finset V) ⊆ compOf A e.1 := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
        exact (card_pair hne) ▸ card_le_card hs
      omega
  have hA_sub_K : A ⊆ K := by
    intro e he
    have hm : e ∈ compEdges A C₀ := hce_eq_A.symm ▸ he
    obtain ⟨h1, h2⟩ := compEdges_both_mem hC₀ hm
    rw [hC0eq] at h1 h2
    have hlt := lt_of_mem_edges G (hA he)
    simp only [mem_insert, mem_singleton] at h1 h2
    simp only [K, mem_insert, mem_singleton]
    rcases e with ⟨a, b⟩; dsimp only at h1 h2 hlt
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
    · exact False.elim (lt_irrefl _ hlt)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact False.elim (lt_asymm h01 hlt)
    · exact False.elim (lt_irrefl _ hlt)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact False.elim (lt_asymm h02 hlt)
    · exact False.elim (lt_asymm h12 hlt)
    · exact False.elim (lt_irrefl _ hlt)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact False.elim (lt_asymm h03 hlt)
    · exact False.elim (lt_asymm h13 hlt)
    · exact False.elim (lt_asymm h23 hlt)
    · exact False.elim (lt_irrefl _ hlt)
  have hAle6 : A.card ≤ 6 := hKcard ▸ card_le_card hA_sub_K
  have hAne6 : A.card ≠ 6 := by
    intro h6
    have hAK : A = K := Finset.eq_of_subset_of_card_le hA_sub_K (by omega)
    have hmem : ∀ p ∈ K, G.adj p.1 p.2 := fun p hp => adj_of_mem_edges G (hA (hAK ▸ hp))
    exact hk4 v0 v1 v2 v3 (ne_of_lt h01) (ne_of_lt h02) (ne_of_lt h03)
      (ne_of_lt h12) (ne_of_lt h13) (ne_of_lt h23)
      ⟨hmem (v0, v1) (by simp [K]), hmem (v0, v2) (by simp [K]), hmem (v0, v3) (by simp [K]),
       hmem (v1, v2) (by simp [K]), hmem (v1, v3) (by simp [K]), hmem (v2, v3) (by simp [K])⟩
  have hA5 : A.card = 5 := by omega
  refine ⟨hA5, ?_⟩
  have hsdiff : (K \ A).card = 1 := by
    rw [card_sdiff, inter_eq_left.mpr hA_sub_K, hKcard, hA5]
  obtain ⟨em, hem_eq⟩ := Finset.card_eq_one.mp hsdiff
  have hemK : em ∈ K := (mem_sdiff.mp (hem_eq ▸ mem_singleton_self em)).1
  have hA_erase : A = K.erase em := by
    ext p
    simp only [mem_erase]
    constructor
    · intro hp
      refine ⟨fun h => ?_, hA_sub_K hp⟩
      have : p ∈ K \ A := h ▸ (hem_eq ▸ mem_singleton_self em)
      exact (mem_sdiff.mp this).2 hp
    · rintro ⟨hne, hpK⟩
      by_contra hnp
      have : p ∈ K \ A := mem_sdiff.mpr ⟨hpK, hnp⟩
      rw [hem_eq, mem_singleton] at this
      exact hne this
  have hord01 : ordEdge v0 v1 = (v0, v1) := by simp [ordEdge, h01]
  have hord02 : ordEdge v0 v2 = (v0, v2) := by simp [ordEdge, h02]
  have hord03 : ordEdge v0 v3 = (v0, v3) := by simp [ordEdge, h03]
  have hord12 : ordEdge v1 v2 = (v1, v2) := by simp [ordEdge, h12]
  have hord13 : ordEdge v1 v3 = (v1, v3) := by simp [ordEdge, h13]
  have hord23 : ordEdge v2 v3 = (v2, v3) := by simp [ordEdge, h23]
  have hcomp_bound : q - compN G σ A C₀ ≤ triDefect G σ := by
    have h01' := ne_of_lt h01; have h02' := ne_of_lt h02; have h03' := ne_of_lt h03
    have h12' := ne_of_lt h12; have h13' := ne_of_lt h13; have h23' := ne_of_lt h23
    have hK_erase : ∀ (p0 p1 p2 p3 p4 p5 : V × V),
        K.erase p0 ⊆ {p1, p2, p3, p4, p5} →
        p1 ∈ K → p2 ∈ K → p3 ∈ K → p4 ∈ K → p5 ∈ K →
        p0 ≠ p1 → p0 ≠ p2 → p0 ≠ p3 → p0 ≠ p4 → p0 ≠ p5 →
        K.erase p0 = {p1, p2, p3, p4, p5} := by
      intro p0 p1 p2 p3 p4 p5 hsub m1 m2 m3 m4 m5 n1 n2 n3 n4 n5
      apply Finset.Subset.antisymm hsub
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact mem_erase.mpr ⟨n1.symm, m1⟩
      · exact mem_erase.mpr ⟨n2.symm, m2⟩
      · exact mem_erase.mpr ⟨n3.symm, m3⟩
      · exact mem_erase.mpr ⟨n4.symm, m4⟩
      · exact mem_erase.mpr ⟨n5.symm, m5⟩
    have hsub_K : ∀ (p0 p1 p2 p3 p4 p5 : V × V),
        ((v0, v1) = p0 ∨ (v0, v1) ∈ ({p1, p2, p3, p4, p5} : Finset (V × V))) →
        ((v0, v2) = p0 ∨ (v0, v2) ∈ ({p1, p2, p3, p4, p5} : Finset (V × V))) →
        ((v0, v3) = p0 ∨ (v0, v3) ∈ ({p1, p2, p3, p4, p5} : Finset (V × V))) →
        ((v1, v2) = p0 ∨ (v1, v2) ∈ ({p1, p2, p3, p4, p5} : Finset (V × V))) →
        ((v1, v3) = p0 ∨ (v1, v3) ∈ ({p1, p2, p3, p4, p5} : Finset (V × V))) →
        ((v2, v3) = p0 ∨ (v2, v3) ∈ ({p1, p2, p3, p4, p5} : Finset (V × V))) →
        K.erase p0 ⊆ {p1, p2, p3, p4, p5} := by
      intro p0 p1 p2 p3 p4 p5 c1 c2 c3 c4 c5 c6 p hp
      obtain ⟨hne, hpK⟩ := mem_erase.mp hp
      simp only [K, mem_insert, mem_singleton] at hpK
      rcases hpK with rfl | rfl | rfl | rfl | rfl | rfl
      · exact c1.resolve_left hne
      · exact c2.resolve_left hne
      · exact c3.resolve_left hne
      · exact c4.resolve_left hne
      · exact c5.resolve_left hne
      · exact c6.resolve_left hne
    have hneP : ∀ {a b c d : V}, (a ≠ c ∨ b ≠ d) → (a, b) ≠ (c, d) := by
      rintro a b c d (h | h) heq
      · exact h (Prod.mk.inj heq).1
      · exact h (Prod.mk.inj heq).2
    have h4set : ∀ (a b c d : V),
        a ∈ ({v0, v1, v2, v3} : Finset V) → b ∈ ({v0, v1, v2, v3} : Finset V) →
        c ∈ ({v0, v1, v2, v3} : Finset V) → d ∈ ({v0, v1, v2, v3} : Finset V) →
        v0 ∈ ({a, b, c, d} : Finset V) → v1 ∈ ({a, b, c, d} : Finset V) →
        v2 ∈ ({a, b, c, d} : Finset V) → v3 ∈ ({a, b, c, d} : Finset V) →
        C₀ = {a, b, c, d} := by
      intro a b c d ha hb hc hd h0 h1 h2 h3
      rw [hC0eq]; apply Finset.Subset.antisymm
      · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
      · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
    simp only [K, mem_insert, mem_singleton] at hemK
    rcases hemK with rfl | rfl | rfl | rfl | rfl | rfl
    · refine diamond_compN_bound G σ hA hC₀ v2 v3 v0 v1
        h23' h02'.symm h12'.symm h03'.symm h13'.symm h01'
        (h4set _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) ?_
      rw [hce_eq_A, hA_erase, ordEdge_symm v2 v0, ordEdge_symm v2 v1,
          ordEdge_symm v3 v0, ordEdge_symm v3 v1, hord23, hord02, hord12, hord03, hord13]
      exact hK_erase _ _ _ _ _ _
        (hsub_K _ _ _ _ _ _ (Or.inl rfl) (Or.inr (by simp)) (Or.inr (by simp)) (Or.inr (by simp)) (Or.inr (by simp)) (Or.inr (by simp)))
        (by simp [K]) (by simp [K]) (by simp [K]) (by simp [K]) (by simp [K])
        (hneP (Or.inl h02')) (hneP (Or.inr h12')) (hneP (Or.inl h01'))
        (hneP (Or.inr h13')) (hneP (Or.inl h01'))
    · refine diamond_compN_bound G σ hA hC₀ v1 v3 v0 v2
        h13' h01'.symm h12' h03'.symm h23'.symm h02'
        (h4set _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) ?_
      rw [hce_eq_A, hA_erase, ordEdge_symm v1 v0, ordEdge_symm v3 v0, ordEdge_symm v3 v2,
          hord13, hord01, hord12, hord03, hord23]
      exact hK_erase _ _ _ _ _ _
        (hsub_K _ _ _ _ _ _ (Or.inr (by simp)) (Or.inl rfl) (Or.inr (by simp)) (Or.inr (by simp)) (Or.inr (by simp)) (Or.inr (by simp)))
        (by simp [K]) (by simp [K]) (by simp [K]) (by simp [K]) (by simp [K])
        (hneP (Or.inl h01')) (hneP (Or.inr h12'.symm)) (hneP (Or.inl h01'))
        (hneP (Or.inr h23')) (hneP (Or.inl h02'))
    · refine diamond_compN_bound G σ hA hC₀ v1 v2 v0 v3
        h12' h01'.symm h13' h02'.symm h23' h03'
        (h4set _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) ?_
      rw [hce_eq_A, hA_erase, ordEdge_symm v1 v0, ordEdge_symm v2 v0,
          hord12, hord01, hord13, hord02, hord23]
      exact hK_erase _ _ _ _ _ _
        (hsub_K _ _ _ _ _ _ (Or.inr (by simp)) (Or.inr (by simp)) (Or.inl rfl) (Or.inr (by simp)) (Or.inr (by simp)) (Or.inr (by simp)))
        (by simp [K]) (by simp [K]) (by simp [K]) (by simp [K]) (by simp [K])
        (hneP (Or.inl h01')) (hneP (Or.inr h13'.symm)) (hneP (Or.inl h01'))
        (hneP (Or.inr h23'.symm)) (hneP (Or.inl h02'))
    · refine diamond_compN_bound G σ hA hC₀ v0 v3 v1 v2
        h03' h01' h02' h13'.symm h23'.symm h12'
        (h4set _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) ?_
      rw [hce_eq_A, hA_erase, ordEdge_symm v3 v1, ordEdge_symm v3 v2,
          hord03, hord01, hord02, hord13, hord23]
      exact hK_erase _ _ _ _ _ _
        (hsub_K _ _ _ _ _ _ (Or.inr (by simp)) (Or.inr (by simp)) (Or.inr (by simp)) (Or.inl rfl) (Or.inr (by simp)) (Or.inr (by simp)))
        (by simp [K]) (by simp [K]) (by simp [K]) (by simp [K]) (by simp [K])
        (hneP (Or.inl h01'.symm)) (hneP (Or.inl h01'.symm)) (hneP (Or.inl h01'.symm))
        (hneP (Or.inr h23')) (hneP (Or.inl h12'))
    · refine diamond_compN_bound G σ hA hC₀ v0 v2 v1 v3
        h02' h01' h03' h12'.symm h23' h13'
        (h4set _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) ?_
      rw [hce_eq_A, hA_erase, ordEdge_symm v2 v1,
          hord02, hord01, hord03, hord12, hord23]
      exact hK_erase _ _ _ _ _ _
        (hsub_K _ _ _ _ _ _ (Or.inr (by simp)) (Or.inr (by simp)) (Or.inr (by simp)) (Or.inr (by simp)) (Or.inl rfl) (Or.inr (by simp)))
        (by simp [K]) (by simp [K]) (by simp [K]) (by simp [K]) (by simp [K])
        (hneP (Or.inl h01'.symm)) (hneP (Or.inl h01'.symm)) (hneP (Or.inl h01'.symm))
        (hneP (Or.inr h23'.symm)) (hneP (Or.inl h12'))
    · refine diamond_compN_bound G σ hA hC₀ v0 v1 v2 v3
        h01' h02' h03' h12' h13' h23'
        (h4set _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) ?_
      rw [hce_eq_A, hA_erase, hord01, hord02, hord03, hord12, hord13]
      exact hK_erase _ _ _ _ _ _
        (hsub_K _ _ _ _ _ _ (Or.inr (by simp)) (Or.inr (by simp)) (Or.inr (by simp)) (Or.inr (by simp)) (Or.inr (by simp)) (Or.inl rfl))
        (by simp [K]) (by simp [K]) (by simp [K]) (by simp [K]) (by simp [K])
        (hneP (Or.inl h02'.symm)) (hneP (Or.inl h02'.symm)) (hneP (Or.inl h02'.symm))
        (hneP (Or.inl h12'.symm)) (hneP (Or.inl h12'.symm))
  have hprod_other : ∏ C ∈ (comps A).erase C₀, compN G σ A C = q ^ (Fintype.card V - 4) := by
    have hcongr : ∏ C ∈ (comps A).erase C₀, compN G σ A C = ∏ _C ∈ (comps A).erase C₀, q := by
      apply Finset.prod_congr rfl
      intro C hC
      exact compN_card_one G σ hA (mem_of_mem_erase hC)
        (hother C (mem_of_mem_erase hC) (ne_of_mem_erase hC))
    rw [hcongr, Finset.prod_const, card_erase_of_mem hC₀]
    have hr := hArank
    unfold rank at hr
    have hle := comps_card_le A
    have hpos : 1 ≤ (comps A).card := Finset.card_pos.mpr ⟨_, hC₀⟩
    congr 1
    omega
  rw [N_eq_prod_compN, ← Finset.mul_prod_erase _ _ hC₀, hprod_other]
  have hn4 : 4 ≤ Fintype.card V := by
    have := Finset.card_le_univ C₀
    omega
  have hpow : q ^ (Fintype.card V - 3) = q * q ^ (Fintype.card V - 4) := by
    conv_lhs => rw [show Fintype.card V - 3 = (Fintype.card V - 4) + 1 by omega, pow_succ']
  rw [hpow, ← Nat.sub_mul]
  exact Nat.mul_le_mul_right _ hcomp_bound

/-- Every `A ⊆ edges G` satisfies `N G σ A ≤ q ^ (Fintype.card V - rank A)`. -/
lemma N_le_pow_sub_rank {q : ℕ} (σ : Cover G q) {A : Finset (V × V)} (hA : A ⊆ edges G) :
    N G σ A ≤ q ^ (Fintype.card V - rank A) := by
  have hle : ∀ C ∈ comps A, compN G σ A C ≤ q := by
    intro C hC
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (comps_nonempty hC)
    obtain ⟨φ, hφr, hdet, _, _, _, _⟩ := exists_tree_potential G σ hA hC r hr
    rw [compN_eq_fixSet_of_tree G σ hA hC r hr φ hφr hdet]
    calc (fixSet _).card ≤ (Finset.univ : Finset (Lab q)).card := card_le_univ _
      _ = q := by simp [Lab]
  rw [N_eq_prod_compN]
  calc ∏ C ∈ comps A, compN G σ A C
      ≤ ∏ _C ∈ comps A, q := Finset.prod_le_prod (fun C hC => hle C hC)
    _ = q ^ (comps A).card := Finset.prod_const q
    _ = q ^ (Fintype.card V - rank A) := by
        have := comps_card_le A
        unfold rank
        congr 1
        omega

/-- **Theorem 1 (Uniform Nonflat Exclusion, Inequality (2)).**
On ANY `K₄`-free graph `G` with `n ≥ 4` vertices and at most one chordless 4-cycle
(`(chordlessSquares G).card ≤ 1`), EVERY nonflat full cover `σ` satisfies
  `chromCount G q < dpCount σ`
uniformly for all `q > 3 * 2 ^ (edges G).card`! -/
theorem uniform_nonflat_exclusion {q : ℕ} (hk4 : IsK4Free G)
    (hn4 : 4 ≤ Fintype.card V) (hsq : (chordlessSquares G).card ≤ 1)
    (σ : Cover G q) (hnf : ¬ IsFlat G σ)
    (hq : 3 * 2 ^ (edges G).card < q) :
    chromCount G q < dpCount σ := by
  have hD2 : 2 ≤ triDefect G σ := triDefect_ge_two_of_not_isFlat G hnf
  have hq1 : 1 ≤ q := by
    have : 1 ≤ 2 ^ (edges G).card := Nat.one_le_two_pow
    omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  -- Express `dpCount σ - chromCount G q` via inclusion–exclusion
  have hdiff : (dpCount σ : ℝ) - (chromCount G q : ℝ) =
      ∑ A ∈ (edges G).powerset,
        (-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A)) := by
    rw [dpCount_eq_sum_powerset G σ, chromCount, dpCount_eq_sum_powerset G (canonicalCover G q),
        ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro A hA
    have hAsub : A ⊆ edges G := mem_powerset.mp hA
    have hcan : N G (canonicalCover G q) A = q ^ (Fintype.card V - rank A) := by
      rw [N_eq_prod_compN]
      have hcongr : ∏ C ∈ comps A, compN G (canonicalCover G q) A C = ∏ _C ∈ comps A, q := by
        apply Finset.prod_congr rfl
        intro C hC
        exact compN_eq_of_potential G (canonicalCover G q) hAsub hC (fun _ => 1)
          (fun _ _ _ => by simp [canonicalCover]; rfl)
      rw [hcongr, Finset.prod_const]
      have := comps_card_le A
      unfold rank; congr 1; omega
    rw [hcan, Nat.cast_pow, ← mul_sub]
  -- Disjoint decomposition: `triangles G`, `chordlessSquares G`, and `Rest`
  let Tset := triangles G
  let Sset := chordlessSquares G
  have hT_sub : Tset ⊆ (edges G).powerset := filter_subset _ _
  have hS_sub : Sset ⊆ (edges G).powerset := (filter_subset _ _).trans (filter_subset _ _)
  have hTS_disj : Disjoint Tset Sset := by
    rw [Finset.disjoint_left]
    intro A hAT hAS
    have h1 := (mem_filter.mp hAT).2.1
    have h2 := (mem_filter.mp (mem_filter.mp hAS).1).2.1
    omega
  let Rest := (edges G).powerset \ (Tset ∪ Sset)
  have hTS_sub : Tset ∪ Sset ⊆ (edges G).powerset := Finset.union_subset hT_sub hS_sub
  have hsplit : (dpCount σ : ℝ) - (chromCount G q : ℝ) =
      (∑ A ∈ Tset, (-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A))) +
      (∑ A ∈ Sset, (-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A))) +
      (∑ A ∈ Rest, (-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A))) := by
    rw [hdiff, ← Finset.sum_sdiff hTS_sub, Finset.sum_union hTS_disj]
    ring
  -- 1. Triangles term = `+(triDefect G σ) * q ^ (n - 3)`
  have hT_sum : (∑ A ∈ Tset, (-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A))) =
      (triDefect G σ : ℝ) * (q : ℝ) ^ (Fintype.card V - 3) := by
    have hterm : ∀ A ∈ Tset,
        (-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A)) =
        (triMoved G σ A : ℝ) * (q : ℝ) ^ (Fintype.card V - 3) := by
      intro A hA
      have hcard := (mem_filter.mp hA).2.1
      have hrank := (mem_filter.mp hA).2.2
      have hN := N_triangle G σ hA
      have hle := triMoved_le_q G σ A
      have hpow : (q : ℝ) ^ (Fintype.card V - 2) = (q : ℝ) * (q : ℝ) ^ (Fintype.card V - 3) := by
        conv_lhs => rw [show Fintype.card V - 2 = (Fintype.card V - 3) + 1 by omega, pow_succ']
      rw [hcard, hrank, hN, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_pow, hpow]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, triDefect, Nat.cast_sum]
  -- 2. Squares term `≥ - q ^ (n - 3)`
  have hS_sum : -((q : ℝ) ^ (Fintype.card V - 3)) ≤
      ∑ A ∈ Sset, (-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A)) := by
    have hterm : ∀ A ∈ Sset,
        -((q : ℝ) ^ (Fintype.card V - 3)) ≤
        (-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A)) := by
      intro A hA
      have hAsq := (mem_filter.mp hA).1
      have hcard := (mem_filter.mp hAsq).2.1
      have hrank := (mem_filter.mp hAsq).2.2.1
      rw [hcard, hrank]
      have hnonneg : (0 : ℝ) ≤ (N G σ A : ℝ) := Nat.cast_nonneg _
      have heven : (-1 : ℝ) ^ 4 = 1 := by norm_num
      rw [heven, one_mul]
      linarith
    have hle1 : ∑ _A ∈ Sset, -((q : ℝ) ^ (Fintype.card V - 3)) ≤
        ∑ A ∈ Sset, (-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A)) :=
      Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hle1
    have hcard_le : (Sset.card : ℝ) ≤ 1 := by exact_mod_cast hsq
    have hpow_nn : (0 : ℝ) ≤ (q : ℝ) ^ (Fintype.card V - 3) := pow_nonneg hqpos.le _
    nlinarith
  -- 3. Rest term: each term bounded in abs value by `(D + 1) * q^(n-4)`
  have hRest_term : ∀ A ∈ Rest,
      |(-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A))| ≤
      ((triDefect G σ : ℝ) + 1) * (q : ℝ) ^ (Fintype.card V - 4) := by
    intro A hA
    obtain ⟨hApow, hnotTS⟩ := mem_sdiff.mp hA
    have hAsub : A ⊆ edges G := mem_powerset.mp hApow
    have hnotT : A ∉ Tset := fun h => hnotTS (mem_union_left Sset h)
    have hnotS : A ∉ Sset := fun h => hnotTS (mem_union_right Tset h)
    have habs_sign : |(-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A))| =
        |(N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A)| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [habs_sign]
    have hN_le := N_le_pow_sub_rank G σ hAsub
    have hDnn : (0 : ℝ) ≤ (triDefect G σ : ℝ) := Nat.cast_nonneg _
    have hq4nn : (0 : ℝ) ≤ (q : ℝ) ^ (Fintype.card V - 4) := pow_nonneg hqpos.le _
    by_cases hr4 : 4 ≤ rank A
    · have hsub_le : Fintype.card V - rank A ≤ Fintype.card V - 4 := by omega
      have hpow_le : (q : ℝ) ^ (Fintype.card V - rank A) ≤ (q : ℝ) ^ (Fintype.card V - 4) :=
        pow_le_pow_right₀ (by exact_mod_cast hq1) hsub_le
      have hN_le' : (N G σ A : ℝ) ≤ (q : ℝ) ^ (Fintype.card V - rank A) := by
        exact_mod_cast hN_le
      have hN_nn : (0 : ℝ) ≤ (N G σ A : ℝ) := Nat.cast_nonneg _
      have habs : |(N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A)| ≤
          (q : ℝ) ^ (Fintype.card V - rank A) := by
        rw [abs_of_nonpos (by linarith)]; linarith
      nlinarith
    · have hr_lt : rank A = 0 ∨ rank A = 1 ∨ rank A = 2 ∨ rank A = 3 := by omega
      rcases hr_lt with hr0 | hr1 | hr2 | hr3
      · -- `rank A = 0`: `A = ∅`, forest
        have hA0 : A.card = 0 := by
          by_contra hne
          obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
          have h1 : e.1 ∈ compOf A e.1 := mem_compOf_self A e.1
          have h2 : e.2 ∈ compOf A e.1 := mem_compOf_iff.mpr (.single (Or.inl he))
          have hne_v : e.1 ≠ e.2 := ne_of_lt (lt_of_mem_edges G (hAsub he))
          have hge2 : 2 ≤ (compOf A e.1).card := by
            have hs : ({e.1, e.2} : Finset V) ⊆ compOf A e.1 := by
              intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
            exact (card_pair hne_v) ▸ card_le_card hs
          have hle : (compOf A e.1).card - 1 ≤ rank A := by
            rw [rank_eq_sum]
            exact Finset.single_le_sum (f := fun X : Finset V => X.card - 1) (fun _ _ => Nat.zero_le _)
              (mem_image_of_mem _ (mem_univ e.1))
          omega
        have hN := N_forest G σ hAsub (by omega)
        have hcc : (comps A).card = Fintype.card V - rank A := by
          have := comps_card_le A; unfold rank at hr0 ⊢; omega
        rw [hN, hcc, Nat.cast_pow, sub_self, abs_zero]; positivity
      · -- `rank A = 1`: `A.card = 1`, forest
        have hsmall : ∀ C ∈ comps A, C.card ≤ 2 := by
          intro C hC
          have hle : C.card - 1 ≤ rank A := by
            rw [rank_eq_sum]
            exact Finset.single_le_sum (f := fun X : Finset V => X.card - 1) (fun _ _ => Nat.zero_le _) hC
          omega
        have hA1 : A.card = 1 := by
          have hge := rank_le_card A
          have hle_sum : A.card ≤ rank A := by
            rw [← sum_compEdges_card A, rank_eq_sum A]
            apply Finset.sum_le_sum
            intro C hC
            have h2 := two_mul_compEdges_le G hAsub hC
            have hs := hsmall C hC
            have h1 := comps_nonempty hC
            have : C.card = 1 ∨ C.card = 2 := by omega
            rcases this with h | h <;> rw [h] at h2 ⊢ <;> omega
          omega
        have hN := N_forest G σ hAsub (by omega)
        have hcc : (comps A).card = Fintype.card V - rank A := by
          have := comps_card_le A; unfold rank at hr1 ⊢; omega
        rw [hN, hcc, Nat.cast_pow, sub_self, abs_zero]; positivity
      · -- `rank A = 2`: `A ∉ Tset` ⇒ `A.card = 2`, forest
        rcases rank2_classify G hAsub hr2 with hA2 | hAT
        · have hN := N_forest G σ hAsub (by omega)
          have hcc : (comps A).card = Fintype.card V - rank A := by
            have := comps_card_le A; unfold rank at hr2 ⊢; omega
          rw [hN, hcc, Nat.cast_pow, sub_self, abs_zero]; positivity
        · exact False.elim (hnotT hAT)
      · -- `rank A = 3`: `A.card = 3` (forest), `4` (tri + edge), `5` (diamond), `≥ 6` impossible
        have hge3 := rank_le_card A
        by_cases hA3 : A.card = 3
        · have hN := N_forest G σ hAsub (by omega)
          have hcc : (comps A).card = Fintype.card V - rank A := by
            have := comps_card_le A; unfold rank at hr3 ⊢; omega
          rw [hN, hcc, Nat.cast_pow, sub_self, abs_zero]; positivity
        · by_cases hA4 : A.card = 4
          · by_cases hexT : ∃ T ∈ triangles G, T ⊆ A
            · obtain ⟨T, hT, hTA⟩ := hexT
              have hN := N_rank3_card4_tri G σ hAsub hA4 hr3 hT hTA
              have hTm_le_q := triMoved_le_q G σ T
              have hTm_le_D : triMoved G σ T ≤ triDefect G σ :=
                Finset.single_le_sum (f := triMoved G σ) (fun _ _ => Nat.zero_le _) hT
              have hpow : (q : ℝ) ^ (Fintype.card V - 3) = (q : ℝ) * (q : ℝ) ^ (Fintype.card V - 4) := by
                conv_lhs => rw [show Fintype.card V - 3 = (Fintype.card V - 4) + 1 by omega, pow_succ']
              rw [hr3, hN, Nat.cast_mul, Nat.cast_sub hTm_le_q, Nat.cast_pow, hpow]
              have hsimp : ((q : ℝ) - (triMoved G σ T : ℝ)) * (q : ℝ) ^ (Fintype.card V - 4) -
                  (q : ℝ) * (q : ℝ) ^ (Fintype.card V - 4) =
                  -((triMoved G σ T : ℝ) * (q : ℝ) ^ (Fintype.card V - 4)) := by ring
              rw [hsimp, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hq4nn)]
              have hTm_le_D' : (triMoved G σ T : ℝ) ≤ (triDefect G σ : ℝ) := by exact_mod_cast hTm_le_D
              nlinarith
            · -- `A ∈ squares G` and `A ∉ chordlessSquares G`, so `hasChord G A`!
              push Not at hexT
              have hAsq : A ∈ squares G := mem_filter.mpr ⟨hApow, hA4, hr3, hexT⟩
              have hch : hasChord G A := by
                by_contra hno
                exact hnotS (mem_filter.mpr ⟨hAsq, hno⟩)
              obtain ⟨ec, hecE, hecnA, hreach⟩ := hch
              have hsub' : insert ec A ⊆ edges G := insert_subset_iff.mpr ⟨hecE, hAsub⟩
              have hcard' : (insert ec A).card = 5 := by rw [card_insert_of_notMem hecnA, hA4]
              have hrk' : rank (insert ec A) = 3 := by
                unfold rank at hr3 ⊢
                rw [(comps_insert A ec).1 hreach]; exact hr3
              have ⟨_, hbd'⟩ := rank3_ge5_k4free G σ hk4 hsub' hrk' (by omega)
              have hmono : N G σ (insert ec A) ≤ N G σ A := N_anti G σ (subset_insert ec A)
              have hbd : q ^ (Fintype.card V - 3) - N G σ A ≤ triDefect G σ * q ^ (Fintype.card V - 4) := by
                omega
              rw [hr3] at hN_le ⊢
              have hN_le' : (N G σ A : ℝ) ≤ (q : ℝ) ^ (Fintype.card V - 3) := by exact_mod_cast hN_le
              have hbd_r : (q : ℝ) ^ (Fintype.card V - 3) - (N G σ A : ℝ) ≤
                  (triDefect G σ : ℝ) * (q : ℝ) ^ (Fintype.card V - 4) := by
                have := (Nat.cast_le (α := ℝ)).mpr hbd
                rw [Nat.cast_sub hN_le, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at this
                exact this
              rw [abs_of_nonpos (by linarith)]
              nlinarith
          · have hAge5 : 5 ≤ A.card := by omega
            have ⟨_, hbd⟩ := rank3_ge5_k4free G σ hk4 hAsub hr3 hAge5
            rw [hr3] at hN_le ⊢
            have hN_le' : (N G σ A : ℝ) ≤ (q : ℝ) ^ (Fintype.card V - 3) := by exact_mod_cast hN_le
            have hbd' : (q : ℝ) ^ (Fintype.card V - 3) - (N G σ A : ℝ) ≤
                (triDefect G σ : ℝ) * (q : ℝ) ^ (Fintype.card V - 4) := by
              have := (Nat.cast_le (α := ℝ)).mpr hbd
              rw [Nat.cast_sub hN_le, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at this
              exact this
            rw [abs_of_nonpos (by linarith)]
            nlinarith
  have hRest_sum :
      |∑ A ∈ Rest, (-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A))| ≤
      (2 ^ (edges G).card : ℝ) * ((triDefect G σ : ℝ) + 1) * (q : ℝ) ^ (Fintype.card V - 4) := by
    calc |∑ A ∈ Rest, (-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A))|
        ≤ ∑ A ∈ Rest, |(-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _A ∈ Rest, ((triDefect G σ : ℝ) + 1) * (q : ℝ) ^ (Fintype.card V - 4) :=
          Finset.sum_le_sum hRest_term
      _ = (Rest.card : ℝ) * (((triDefect G σ : ℝ) + 1) * (q : ℝ) ^ (Fintype.card V - 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ (edges G).card : ℝ) * (((triDefect G σ : ℝ) + 1) * (q : ℝ) ^ (Fintype.card V - 4)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcard_le : Rest.card ≤ 2 ^ (edges G).card := by
            calc Rest.card ≤ ((edges G).powerset).card := card_le_card sdiff_subset
              _ = 2 ^ (edges G).card := card_powerset _
          exact_mod_cast hcard_le
      _ = (2 ^ (edges G).card : ℝ) * ((triDefect G σ : ℝ) + 1) * (q : ℝ) ^ (Fintype.card V - 4) := by ring
  -- Combine: `(D - 1) * q^(n-3) - 2^|E| * (D + 1) * q^(n-4) > 0`
  have hRest_lower := (abs_le.mp hRest_sum).1
  have hpow : (q : ℝ) ^ (Fintype.card V - 3) = (q : ℝ) * (q : ℝ) ^ (Fintype.card V - 4) := by
    conv_lhs => rw [show Fintype.card V - 3 = (Fintype.card V - 4) + 1 by omega, pow_succ']
  have hq4pos : (0 : ℝ) < (q : ℝ) ^ (Fintype.card V - 4) := pow_pos hqpos _
  have hD2' : (2 : ℝ) ≤ (triDefect G σ : ℝ) := by exact_mod_cast hD2
  have hD_ratio : (triDefect G σ : ℝ) + 1 ≤ 3 * ((triDefect G σ : ℝ) - 1) := by linarith
  have hq_big : 3 * (2 ^ (edges G).card : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpos_diff : (0 : ℝ) < (dpCount σ : ℝ) - (chromCount G q : ℝ) := by
    rw [hsplit, hT_sum]
    have hstep1 : ((triDefect G σ : ℝ) - 1) * (q : ℝ) ^ (Fintype.card V - 3) -
        (2 ^ (edges G).card : ℝ) * ((triDefect G σ : ℝ) + 1) * (q : ℝ) ^ (Fintype.card V - 4) ≤
        (triDefect G σ : ℝ) * (q : ℝ) ^ (Fintype.card V - 3) +
        (∑ A ∈ Sset, (-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A))) +
        (∑ A ∈ Rest, (-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A))) := by
      linarith
    have hstep2 : (0 : ℝ) <
        ((triDefect G σ : ℝ) - 1) * (q : ℝ) ^ (Fintype.card V - 3) -
        (2 ^ (edges G).card : ℝ) * ((triDefect G σ : ℝ) + 1) * (q : ℝ) ^ (Fintype.card V - 4) := by
      rw [hpow]
      have hfactor : ((triDefect G σ : ℝ) - 1) * ((q : ℝ) * (q : ℝ) ^ (Fintype.card V - 4)) -
          (2 ^ (edges G).card : ℝ) * ((triDefect G σ : ℝ) + 1) * (q : ℝ) ^ (Fintype.card V - 4) =
          (((triDefect G σ : ℝ) - 1) * (q : ℝ) -
           (2 ^ (edges G).card : ℝ) * ((triDefect G σ : ℝ) + 1)) *
          (q : ℝ) ^ (Fintype.card V - 4) := by ring
      rw [hfactor]
      apply mul_pos _ hq4pos
      have h2pow_pos : (0 : ℝ) < (2 ^ (edges G).card : ℝ) := by positivity
      have h1 : (2 ^ (edges G).card : ℝ) * ((triDefect G σ : ℝ) + 1) ≤
          (2 ^ (edges G).card : ℝ) * (3 * ((triDefect G σ : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hD_ratio h2pow_pos.le
      have h2 : (2 ^ (edges G).card : ℝ) * (3 * ((triDefect G σ : ℝ) - 1)) <
          ((triDefect G σ : ℝ) - 1) * (q : ℝ) := by
        have : (0 : ℝ) < (triDefect G σ : ℝ) - 1 := by linarith
        nlinarith
      linarith
    linarith
  exact_mod_cast (sub_pos.mp hpos_diff)

/-! ## Section 2: General Flat Rank-≤4 Formula (Equation (3)) -/

/-- The fixed rank-≤4 base polynomial `B(q)` summing `(-1)^|A| * q^(n - rank A)` over all
edge subsets `A` satisfying a fixed graph-level triviality predicate `isTriv A` (with `rank A ≤ 4`). -/
def basePoly (isTriv : Finset (V × V) → Prop) : Polynomial ℝ :=
  ∑ A ∈ (edges G).powerset.filter (fun A => rank A ≤ 4 ∧ isTriv A),
    Polynomial.C ((-1 : ℝ) ^ A.card) * Polynomial.X ^ (Fintype.card V - rank A)

lemma basePoly_eval (isTriv : Finset (V × V) → Prop) (q : ℕ) :
    (basePoly G isTriv).eval (q : ℝ) =
      ∑ A ∈ (edges G).powerset.filter (fun A => rank A ≤ 4 ∧ isTriv A),
        (-1 : ℝ) ^ A.card * (q : ℝ) ^ (Fintype.card V - rank A) := by
  unfold basePoly
  change Polynomial.evalRingHom (q : ℝ) _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro A _
  simp [Polynomial.evalRingHom]

/-- **Theorem 2 (Flat Rank-≤4 Estimate, Equation (3)).**
Given a fixed graph-level predicate `isTriv` on edge subsets and a distinguished 4-edge rank-3
subset `zSq ⊆ edges G` (`¬ isTriv zSq`), suppose for a cover `σ` and parameter `f : ℕ`:
- Every `A ⊆ edges G` with `rank A ≤ 4` and `isTriv A` has `N G σ A = q ^ (n - rank A)`.
- Every `A ⊆ edges G` with `rank A ≤ 3` and `¬ isTriv A` equals `zSq`, and `N G σ zSq = f * q ^ (n - 4)`.
- Every `A ⊆ edges G` with `rank A = 4` and `¬ isTriv A` satisfies `N G σ A ≤ f * q ^ (n - 5)`.
Then (for `5 ≤ n` and `1 ≤ q`):
  `|(dpCount σ : ℝ) - ((basePoly G isTriv).eval q + f * q^(n-4))| ≤ 2^|E| * (f + 1) * q^(n-5)`. -/
theorem flat_rank4_estimate {q : ℕ} (hn5 : 5 ≤ Fintype.card V) (hq1 : 1 ≤ q)
    (isTriv : Finset (V × V) → Prop) (zSq : Finset (V × V))
    (hzSq_sub : zSq ⊆ edges G) (hzSq_card : zSq.card = 4) (_hzSq_rank : rank zSq = 3)
    (hzSq_not : ¬ isTriv zSq)
    (σ : Cover G q) (f : ℕ)
    (htriv : ∀ A ⊆ edges G, rank A ≤ 4 → isTriv A → N G σ A = q ^ (Fintype.card V - rank A))
    (hrk3 : ∀ A ⊆ edges G, rank A ≤ 3 → ¬ isTriv A → A = zSq)
    (hzSq_N : N G σ zSq = f * q ^ (Fintype.card V - 4))
    (hrk4 : ∀ A ⊆ edges G, rank A = 4 → ¬ isTriv A → N G σ A ≤ f * q ^ (Fintype.card V - 5)) :
    |(dpCount σ : ℝ) - ((basePoly G isTriv).eval (q : ℝ) + (f : ℝ) * (q : ℝ) ^ (Fintype.card V - 4))| ≤
      (2 ^ (edges G).card : ℝ) * ((f : ℝ) + 1) * (q : ℝ) ^ (Fintype.card V - 5) := by
  let Bset := (edges G).powerset.filter (fun A => rank A ≤ 4 ∧ isTriv A)
  have hB_sub : Bset ⊆ (edges G).powerset := filter_subset _ _
  have hz_in : zSq ∈ (edges G).powerset := mem_powerset.mpr hzSq_sub
  have hz_notB : zSq ∉ Bset := fun h => hzSq_not (mem_filter.mp h).2.2
  have hBz_sub : insert zSq Bset ⊆ (edges G).powerset := insert_subset_iff.mpr ⟨hz_in, hB_sub⟩
  let Rem := (edges G).powerset \ insert zSq Bset
  have hdp := dpCount_eq_sum_powerset G σ
  have hsplit : (dpCount σ : ℝ) =
      (∑ A ∈ Bset, (-1 : ℝ) ^ A.card * (N G σ A : ℝ)) +
      ((-1 : ℝ) ^ zSq.card * (N G σ zSq : ℝ)) +
      (∑ A ∈ Rem, (-1 : ℝ) ^ A.card * (N G σ A : ℝ)) := by
    rw [hdp, ← Finset.sum_sdiff hBz_sub, Finset.sum_insert hz_notB]
    ring
  have hB_eq : ∑ A ∈ Bset, (-1 : ℝ) ^ A.card * (N G σ A : ℝ) = (basePoly G isTriv).eval (q : ℝ) := by
    rw [basePoly_eval]
    apply Finset.sum_congr rfl
    intro A hA
    obtain ⟨hApow, hr4, htr⟩ := mem_filter.mp hA
    rw [htriv A (mem_powerset.mp hApow) hr4 htr, Nat.cast_pow]
  have hz_eq : (-1 : ℝ) ^ zSq.card * (N G σ zSq : ℝ) =
      (f : ℝ) * (q : ℝ) ^ (Fintype.card V - 4) := by
    rw [hzSq_card, hzSq_N, Nat.cast_mul, Nat.cast_pow]
    norm_num
  have hsub_eq : (dpCount σ : ℝ) -
      ((basePoly G isTriv).eval (q : ℝ) + (f : ℝ) * (q : ℝ) ^ (Fintype.card V - 4)) =
      ∑ A ∈ Rem, (-1 : ℝ) ^ A.card * (N G σ A : ℝ) := by
    rw [hsplit, hB_eq, hz_eq]; ring
  rw [hsub_eq]
  have hqpos : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hq5nn : (0 : ℝ) ≤ (q : ℝ) ^ (Fintype.card V - 5) := pow_nonneg hqpos _
  have hRem_term : ∀ A ∈ Rem,
      |(-1 : ℝ) ^ A.card * (N G σ A : ℝ)| ≤ ((f : ℝ) + 1) * (q : ℝ) ^ (Fintype.card V - 5) := by
    intro A hA
    obtain ⟨hApow, hnot⟩ := mem_sdiff.mp hA
    have hAsub : A ⊆ edges G := mem_powerset.mp hApow
    have hAne : A ≠ zSq := fun h => hnot (h ▸ mem_insert_self zSq Bset)
    have hAnotB : A ∉ Bset := fun h => hnot (mem_insert_of_mem h)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    by_cases hr5 : 5 ≤ rank A
    · have hN_le := N_le_pow_sub_rank G σ hAsub
      have hN_le' : (N G σ A : ℝ) ≤ (q : ℝ) ^ (Fintype.card V - rank A) := by exact_mod_cast hN_le
      have hpow_le : (q : ℝ) ^ (Fintype.card V - rank A) ≤ (q : ℝ) ^ (Fintype.card V - 5) :=
        pow_le_pow_right₀ (by exact_mod_cast hq1) (by omega)
      have hfnn : (0 : ℝ) ≤ (f : ℝ) := Nat.cast_nonneg f
      nlinarith
    · have hr4 : rank A ≤ 4 := by omega
      have hnotTriv : ¬ isTriv A := fun h => hAnotB (mem_filter.mpr ⟨hApow, hr4, h⟩)
      have hr_eq4 : rank A = 4 := by
        by_contra hne4
        exact hAne (hrk3 A hAsub (by omega) hnotTriv)
      have hN4 : (N G σ A : ℝ) ≤ (f : ℝ) * (q : ℝ) ^ (Fintype.card V - 5) := by
        exact_mod_cast hrk4 A hAsub hr_eq4 hnotTriv
      nlinarith
  calc |∑ A ∈ Rem, (-1 : ℝ) ^ A.card * (N G σ A : ℝ)|
      ≤ ∑ A ∈ Rem, |(-1 : ℝ) ^ A.card * (N G σ A : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _A ∈ Rem, ((f : ℝ) + 1) * (q : ℝ) ^ (Fintype.card V - 5) := Finset.sum_le_sum hRem_term
    _ = (Rem.card : ℝ) * (((f : ℝ) + 1) * (q : ℝ) ^ (Fintype.card V - 5)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 ^ (edges G).card : ℝ) * (((f : ℝ) + 1) * (q : ℝ) ^ (Fintype.card V - 5)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hle : Rem.card ≤ 2 ^ (edges G).card :=
          (card_le_card sdiff_subset).trans (by rw [card_powerset])
        exact_mod_cast hle
    _ = (2 ^ (edges G).card : ℝ) * ((f : ℝ) + 1) * (q : ℝ) ^ (Fintype.card V - 5) := by ring

/-! ## Section 3: General Branch-2 Estimate (All Cycles of Length ≤ 6 Trivial) -/

/-- **Theorem 3 (Branch-2 Rank-6 / 7-Cycle Exclusion).**
Suppose `n ≥ 8`, `C7set ⊆ (edges G).powerset` is a finset of 7-edge rank-6 subsets, and for a
cover `σ` we have a positive number `M : ℕ` (`1 ≤ M`) and graph-only constant `K : ℕ` such that:
- For all `A ⊆ edges G` with `rank A ≤ 5`, `N G σ A = q ^ (n - rank A)`.
- For all `A ⊆ edges G` with `rank A = 6` and `A ∉ C7set`, `N G σ A = q ^ (n - 6)`.
- Each `A ∈ C7set` has `A.card = 7`, `rank A = 6`, and `q ^ (n - 6) - N G σ A = m(A) * q ^ (n - 7)`
  with `∑ A ∈ C7set, m(A) = M` and `m(A) ≤ q`.
- For all `A ⊆ edges G` with `rank A ≥ 7`, `q ^ (n - rank A) - N G σ A ≤ K * M * q ^ (n - 8)`.
Then for all `q > 2 ^ (edges G).card * K`, `chromCount G q < dpCount σ`! -/
theorem flat_branch2_exclusion {q : ℕ} (hn8 : 8 ≤ Fintype.card V)
    (σ : Cover G q) (C7set : Finset (Finset (V × V))) (hC7_sub : C7set ⊆ (edges G).powerset)
    (m : Finset (V × V) → ℕ) (M K : ℕ) (hMpos : 1 ≤ M)
    (hMsum : ∑ A ∈ C7set, m A = M)
    (hC7_prop : ∀ A ∈ C7set, A.card = 7 ∧ rank A = 6 ∧ m A ≤ q ∧
      N G σ A = (q - m A) * q ^ (Fintype.card V - 7))
    (hrk5 : ∀ A ⊆ edges G, rank A ≤ 5 → N G σ A = q ^ (Fintype.card V - rank A))
    (hrk6_other : ∀ A ⊆ edges G, rank A = 6 → A ∉ C7set → N G σ A = q ^ (Fintype.card V - 6))
    (hrk7 : ∀ A ⊆ edges G, 7 ≤ rank A →
      q ^ (Fintype.card V - rank A) - N G σ A ≤ K * M * q ^ (Fintype.card V - 8))
    (hq : 2 ^ (edges G).card * K < q) :
    chromCount G q < dpCount σ := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hdiff : (dpCount σ : ℝ) - (chromCount G q : ℝ) =
      ∑ A ∈ (edges G).powerset,
        (-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A)) := by
    rw [dpCount_eq_sum_powerset G σ, chromCount, dpCount_eq_sum_powerset G (canonicalCover G q),
        ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro A hA
    have hAsub : A ⊆ edges G := mem_powerset.mp hA
    have hcan : N G (canonicalCover G q) A = q ^ (Fintype.card V - rank A) := by
      rw [N_eq_prod_compN]
      have hcongr : ∏ C ∈ comps A, compN G (canonicalCover G q) A C = ∏ _C ∈ comps A, q := by
        apply Finset.prod_congr rfl
        intro C hC
        exact compN_eq_of_potential G (canonicalCover G q) hAsub hC (fun _ => 1)
          (fun _ _ _ => by simp [canonicalCover]; rfl)
      rw [hcongr, Finset.prod_const]
      have := comps_card_le A; unfold rank; congr 1; omega
    rw [hcan, Nat.cast_pow, ← mul_sub]
  let Rest := (edges G).powerset \ C7set
  have hsplit : (dpCount σ : ℝ) - (chromCount G q : ℝ) =
      (∑ A ∈ C7set, (-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A))) +
      (∑ A ∈ Rest, (-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A))) := by
    rw [hdiff, ← Finset.sum_sdiff hC7_sub]
    ring
  -- 1. `C7set` sum = `+M * q ^ (n - 7)`
  have hC7_sum : (∑ A ∈ C7set, (-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A))) =
      (M : ℝ) * (q : ℝ) ^ (Fintype.card V - 7) := by
    have hterm : ∀ A ∈ C7set,
        (-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A)) =
        (m A : ℝ) * (q : ℝ) ^ (Fintype.card V - 7) := by
      intro A hA
      obtain ⟨hcard, hrk, hle, hN⟩ := hC7_prop A hA
      have hpow : (q : ℝ) ^ (Fintype.card V - 6) = (q : ℝ) * (q : ℝ) ^ (Fintype.card V - 7) := by
        conv_lhs => rw [show Fintype.card V - 6 = (Fintype.card V - 7) + 1 by omega, pow_succ']
      rw [hcard, hrk, hN, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_pow, hpow]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum, hMsum]
  -- 2. `Rest` sum bounded in abs value by `2^|E| * K * M * q^(n-8)`
  have hRest_term : ∀ A ∈ Rest,
      |(-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A))| ≤
      (K : ℝ) * (M : ℝ) * (q : ℝ) ^ (Fintype.card V - 8) := by
    intro A hA
    obtain ⟨hApow, hnotC7⟩ := mem_sdiff.mp hA
    have hAsub : A ⊆ edges G := mem_powerset.mp hApow
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    by_cases hr5 : rank A ≤ 5
    · rw [hrk5 A hAsub hr5, Nat.cast_pow, sub_self, abs_zero]; positivity
    · by_cases hr6 : rank A = 6
      · rw [hrk6_other A hAsub hr6 hnotC7, hr6, Nat.cast_pow, sub_self, abs_zero]; positivity
      · have hr7 : 7 ≤ rank A := by omega
        have hN_le := N_le_pow_sub_rank G σ hAsub
        have hN_le' : (N G σ A : ℝ) ≤ (q : ℝ) ^ (Fintype.card V - rank A) := by exact_mod_cast hN_le
        have hbd := hrk7 A hAsub hr7
        have hbd' : (q : ℝ) ^ (Fintype.card V - rank A) - (N G σ A : ℝ) ≤
            (K : ℝ) * (M : ℝ) * (q : ℝ) ^ (Fintype.card V - 8) := by
          have := (Nat.cast_le (α := ℝ)).mpr hbd
          rw [Nat.cast_sub hN_le, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at this
          exact this
        rw [abs_of_nonpos (by linarith)]
        linarith
  have hRest_sum :
      |∑ A ∈ Rest, (-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A))| ≤
      (2 ^ (edges G).card : ℝ) * (K : ℝ) * (M : ℝ) * (q : ℝ) ^ (Fintype.card V - 8) := by
    calc |∑ A ∈ Rest, (-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A))|
        ≤ ∑ A ∈ Rest, |(-1 : ℝ) ^ A.card * ((N G σ A : ℝ) - (q : ℝ) ^ (Fintype.card V - rank A))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _A ∈ Rest, (K : ℝ) * (M : ℝ) * (q : ℝ) ^ (Fintype.card V - 8) :=
          Finset.sum_le_sum hRest_term
      _ = (Rest.card : ℝ) * ((K : ℝ) * (M : ℝ) * (q : ℝ) ^ (Fintype.card V - 8)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ (edges G).card : ℝ) * ((K : ℝ) * (M : ℝ) * (q : ℝ) ^ (Fintype.card V - 8)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hle : Rest.card ≤ 2 ^ (edges G).card :=
            (card_le_card sdiff_subset).trans (by rw [card_powerset])
          exact_mod_cast hle
      _ = (2 ^ (edges G).card : ℝ) * (K : ℝ) * (M : ℝ) * (q : ℝ) ^ (Fintype.card V - 8) := by ring
  have hRest_lb := (abs_le.mp hRest_sum).1
  have hpow : (q : ℝ) ^ (Fintype.card V - 7) = (q : ℝ) * (q : ℝ) ^ (Fintype.card V - 8) := by
    conv_lhs => rw [show Fintype.card V - 7 = (Fintype.card V - 8) + 1 by omega, pow_succ']
  have hMpos' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hq8pos : (0 : ℝ) < (q : ℝ) ^ (Fintype.card V - 8) := pow_pos hqpos _
  have hq_big : (2 ^ (edges G).card : ℝ) * (K : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpos_diff : (0 : ℝ) < (dpCount σ : ℝ) - (chromCount G q : ℝ) := by
    rw [hsplit, hC7_sum, hpow]
    have hfactor : (M : ℝ) * ((q : ℝ) * (q : ℝ) ^ (Fintype.card V - 8)) -
        (2 ^ (edges G).card : ℝ) * (K : ℝ) * (M : ℝ) * (q : ℝ) ^ (Fintype.card V - 8) =
        ((q : ℝ) - (2 ^ (edges G).card : ℝ) * (K : ℝ)) * (M : ℝ) * (q : ℝ) ^ (Fintype.card V - 8) := by
      ring
    have hpos1 : (0 : ℝ) < ((q : ℝ) - (2 ^ (edges G).card : ℝ) * (K : ℝ)) * (M : ℝ) *
        (q : ℝ) ^ (Fintype.card V - 8) := by positivity
    linarith
  exact_mod_cast (sub_pos.mp hpos_diff)

end K4FreeEstimates

end
end DPUndecidability
