import reed_bound.brooks_and_small_deg
import Mathlib.Data.Sym.Sym2

/-!
# Reed's Conjecture for `α(G) ≤ 2`, Line Graphs, Chordal Graphs, and Structured Graph Classes

This module proves **Reed's Conjecture (`χ(G) ≤ reedBound G`)** unconditionally for:
1. **All graphs with independence number `α(G) ≤ 2`** (`reed_of_indep_le_two`, Rabern 2008 / King 2009),
   via a completely self-contained formalization of:
   - **Tutte's Perfect Matching Theorem** (`tutte_theorem`, Lovász 1975 proof),
   - **The Tutte–Berge Matching Formula** (`tutte_berge_formula`),
2. **All line graphs `L(H)`** (`reed_line_graph`), via a self-contained proof of
   **Vizing's Edge-Coloring Theorem** (`vizing_theorem`, Misra–Gries 1992),
3. **All chordal graphs** (`reed_of_chordal` and `chi_eq_cliqueNum_of_chordal`), via
   **Dirac's Simplicial Vertex Theorem** (`exists_simplicial_of_chordal`),
4. **All bipartite graphs** (`reed_of_bipartite`), **split graphs** (`reed_of_split`),
   **co-bipartite graphs** (`reed_of_coBipartite`), and **cographs / `P₄`-free graphs**
   (`reed_of_cograph`, via **Seinsche's Theorem** `seinsche_theorem`).
-/

namespace ReedBound

open Finset

/-! ## Section 1: Matchings, Tutte's Theorem, and the Tutte–Berge Formula -/

section TutteAndBerge

variable {V : Type*}

/-- A matching in `H` represented as an involution `m : V → V` whose non-fixed points are adjacent. -/
def IsMatching (H : SimpleGraph V) (m : V → V) : Prop :=
  (∀ v : V, m (m v) = v) ∧ (∀ v : V, m v ≠ v → H.Adj v (m v))

/-- A perfect matching in `H`: a fixed-point-free involution along edges of `H`. -/
def HasPerfectMatching (H : SimpleGraph V) : Prop :=
  ∃ m : V → V, (∀ v : V, m (m v) = v) ∧ (∀ v : V, H.Adj v (m v))

/-- Fintype instance on connected components of a finite simple graph. -/
noncomputable instance SimpleGraph.ConnectedComponent.fintype [Fintype V] (G : SimpleGraph V) :
    Fintype G.ConnectedComponent := by
  classical
  exact Quotient.fintype G.reachableSetoid

/-- Number of connected components of `H - U` of odd cardinality. -/
noncomputable def oddCompCount [Fintype V] [DecidableEq V] (H : SimpleGraph V) (U : Finset V) : ℕ := by
  classical
  let H' := H.induce (fun v => v ∉ U)
  exact (Finset.univ.filter (fun c : H'.ConnectedComponent =>
    Odd (Fintype.card {x : {v : V // v ∉ U} // c.supp x}))).card

/-- Adding a single edge `{a, b}` to `H`. -/
def addEdge (H : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj u v := H.Adj u v ∨ (u = a ∧ v = b ∧ a ≠ b) ∨ (u = b ∧ v = a ∧ a ≠ b)
  symm := by
    intro u v h
    rcases h with h | ⟨rfl, rfl, hne⟩ | ⟨rfl, rfl, hne⟩
    · exact Or.inl (H.symm h)
    · exact Or.inr (Or.inr ⟨rfl, rfl, hne⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl, hne⟩)
  loopless := by
    intro v h
    rcases h with h | ⟨h1, h2, hne⟩ | ⟨h1, h2, hne⟩
    · exact H.loopless v h
    · exact hne (h1.symm.trans h2)
    · exact hne (h2.symm.trans h1)

lemma le_addEdge (H : SimpleGraph V) (a b : V) : H ≤ addEdge H a b :=
  fun _ _ h => Or.inl h

lemma adj_of_addEdge_ne {H : SimpleGraph V} {a b u v : V}
    (h : (addEdge H a b).Adj u v) (h1 : u ≠ a ∨ v ≠ b) (h2 : u ≠ b ∨ v ≠ a) :
    H.Adj u v := by
  rcases h with h | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
  · exact h
  · rcases h1 with hne | hne <;> exact (hne rfl).elim
  · rcases h2 with hne | hne <;> exact (hne rfl).elim

/-- Parity identity: `|V| + |U| + oddCompCount H U` is even. -/
lemma even_card_add_oddCompCount [Fintype V] [DecidableEq V] (H : SimpleGraph V) (U : Finset V) :
    Even (Fintype.card V + U.card + oddCompCount H U) := by
  classical
  let H' := H.induce (fun v => v ∉ U)
  have hpart : Fintype.card {v : V // v ∉ U} =
      ∑ c : H'.ConnectedComponent, Fintype.card {x : {v : V // v ∉ U} // c.supp x} := by
    have h1 := Fintype.card_sigma (α := fun c : H'.ConnectedComponent => {x : {v : V // v ∉ U} // c.supp x})
    rw [← h1]
    exact Fintype.card_congr
      { toFun := fun x => ⟨H'.connectedComponentMk x, ⟨x, rfl⟩⟩
        invFun := fun p => p.2.1
        left_inv := fun _ => rfl
        right_inv := by rintro ⟨c, ⟨x, rfl⟩⟩; rfl }
  have hsum_mod : (∑ c : H'.ConnectedComponent,
      Fintype.card {x : {v : V // v ∉ U} // c.supp x}) % 2 = oddCompCount H U % 2 := by
    unfold oddCompCount
    simp only []
    have hmod_sum : ∀ (S : Finset H'.ConnectedComponent),
        (∑ c ∈ S, Fintype.card {x : {v : V // v ∉ U} // c.supp x}) % 2 =
        (S.filter (fun c => Odd (Fintype.card {x : {v : V // v ∉ U} // c.supp x}))).card % 2 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.filter_insert]
        by_cases hodd : Odd (Fintype.card {x : {v : V // v ∉ U} // a.supp x})
        · simp only [hodd, ↓reduceIte, Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_filter.mp hm).1)]
          rcases hodd with ⟨k, hk⟩
          omega
        · simp only [hodd, ↓reduceIte]
          have hev : Even (Fintype.card {x : {v : V // v ∉ U} // a.supp x}) :=
            Nat.not_odd_iff_even.mp hodd
          rcases hev with ⟨k, hk⟩
          omega
    exact hmod_sum Finset.univ
  have hcardU : Fintype.card {v : V // v ∉ U} + U.card = Fintype.card V := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hle : U.card ≤ Fintype.card V := Finset.card_le_univ U
    omega
  rw [Nat.even_iff]
  omega

/-- Deleting edges can only increase the number of odd components. -/
lemma oddCompCount_anti [Fintype V] [DecidableEq V] {H₁ H₂ : SimpleGraph V}
    (hle : H₁ ≤ H₂) (U : Finset V) :
    oddCompCount H₂ U ≤ oddCompCount H₁ U := by
  classical
  let G₁ := H₁.induce (fun v => v ∉ U)
  let G₂ := H₂.induce (fun v => v ∉ U)
  let f : SimpleGraph.Hom G₁ G₂ := ⟨id, fun _ _ h => hle h⟩
  let mapComp : G₁.ConnectedComponent → G₂.ConnectedComponent :=
    Quotient.lift (fun x => G₂.connectedComponentMk x) (fun _ _ h =>
      SimpleGraph.connectedComponentMk_eq_iff.mpr (h.map f))
  -- Every odd component `c₂` of `G₂` is partitioned by components `c₁` of `G₁` with `mapComp c₁ = c₂`,
  -- so at least one such `c₁` has odd cardinality!
  have hex_odd : ∀ c₂ : G₂.ConnectedComponent,
      Odd (Fintype.card {x : {v : V // v ∉ U} // c₂.supp x}) →
      ∃ c₁ : G₁.ConnectedComponent, mapComp c₁ = c₂ ∧
        Odd (Fintype.card {x : {v : V // v ∉ U} // c₁.supp x}) := by
    intro c₂ hodd
    let fib : Finset G₁.ConnectedComponent := Finset.univ.filter (fun c₁ => mapComp c₁ = c₂)
    have hsum : Fintype.card {x : {v : V // v ∉ U} // c₂.supp x} =
        ∑ c₁ ∈ fib, Fintype.card {x : {v : V // v ∉ U} // c₁.supp x} := by
      have h1 : Fintype.card (Σ c₁ : {c // c ∈ fib}, {x : {v : V // v ∉ U} // c₁.1.supp x}) =
          ∑ c₁ ∈ fib, Fintype.card {x : {v : V // v ∉ U} // c₁.supp x} := by
        rw [Fintype.card_sigma]
        exact Finset.sum_coe_sort fib (fun c => Fintype.card {x : {v : V // v ∉ U} // c.supp x})
      rw [← h1]
      exact Fintype.card_congr
        { toFun := fun x =>
            ⟨⟨G₁.connectedComponentMk x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩, ⟨x.1, rfl⟩⟩
          invFun := fun p => ⟨p.2.1, by
            have hmc : mapComp p.1.1 = c₂ := (Finset.mem_filter.mp p.1.2).2
            have hsup : G₁.connectedComponentMk p.2.1 = p.1.1 := p.2.2
            change G₂.connectedComponentMk p.2.1 = c₂
            have : mapComp (G₁.connectedComponentMk p.2.1) = G₂.connectedComponentMk p.2.1 := rfl
            rw [← this, hsup, hmc]⟩
          left_inv := fun _ => rfl
          right_inv := by
            rintro ⟨⟨c₁, hc₁⟩, ⟨x, hx⟩⟩
            dsimp only [SimpleGraph.ConnectedComponent.supp] at hx
            subst hx
            rfl }
    by_contra hall
    push Not at hall
    have hev : Even (∑ c₁ ∈ fib, Fintype.card {x : {v : V // v ∉ U} // c₁.supp x}) := by
      have h_all_even : ∀ c₁ ∈ fib, Even (Fintype.card {x : {v : V // v ∉ U} // c₁.supp x}) :=
        fun c₁ hc₁ => hall c₁ (Finset.mem_filter.mp hc₁).2
      have hsum_even : ∀ (S : Finset G₁.ConnectedComponent),
          (∀ c₁ ∈ S, Even (Fintype.card {x : {v : V // v ∉ U} // c₁.supp x})) →
          Even (∑ c₁ ∈ S, Fintype.card {x : {v : V // v ∉ U} // c₁.supp x}) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hs
          rw [Finset.sum_insert ha]
          exact (hs a (Finset.mem_insert_self a s)).add
            (ih (fun c hc => hs c (Finset.mem_insert_of_mem hc)))
      exact hsum_even fib h_all_even
    rw [← hsum] at hev
    exact (Nat.not_odd_iff_even.mpr hev) hodd
  unfold oddCompCount
  simp only []
  let O₂ := Finset.univ.filter (fun c : G₂.ConnectedComponent =>
    Odd (Fintype.card {x : {v : V // v ∉ U} // c.supp x}))
  let O₁ := Finset.univ.filter (fun c : G₁.ConnectedComponent =>
    Odd (Fintype.card {x : {v : V // v ∉ U} // c.supp x}))
  have hsub : O₂ ⊆ O₁.image mapComp := by
    intro c₂ hc₂
    rw [Finset.mem_filter] at hc₂
    obtain ⟨c₁, hmc, hodd₁⟩ := hex_odd c₂ hc₂.2
    exact Finset.mem_image.mpr ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_univ c₁, hodd₁⟩, hmc⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Pairing any even finite set into a fixed-point-free involution. -/
lemma exists_involution_of_even_finset [DecidableEq V] (S : Finset V) (heven : Even S.card) :
    ∃ f : V → V, (∀ v, f (f v) = v) ∧ (∀ v ∈ S, f v ∈ S ∧ f v ≠ v) ∧ (∀ v ∉ S, f v = v) := by
  classical
  let eS : {v : V // v ∈ S} ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  rcases heven with ⟨k, hk⟩
  let pairFin : Fin S.card → Fin S.card := fun i =>
    if h0 : i.1 % 2 = 0 then ⟨i.1 + 1, by have := i.2; omega⟩ else ⟨i.1 - 1, by have := i.2; omega⟩
  have hpair_inv : ∀ i : Fin S.card, pairFin (pairFin i) = i := by
    intro i
    have hi : i.1 < S.card := i.2
    dsimp only [pairFin]
    by_cases h : i.1 % 2 = 0
    · simp only [h, ↓reduceDIte]
      have h1 : ¬ (i.1 + 1) % 2 = 0 := by omega
      simp only [h1, ↓reduceDIte]
      exact Fin.ext (by omega)
    · simp only [h, ↓reduceDIte]
      have h1 : (i.1 - 1) % 2 = 0 := by omega
      simp only [h1, ↓reduceDIte]
      exact Fin.ext (by omega)
  have hpair_ne : ∀ i : Fin S.card, pairFin i ≠ i := by
    intro i heq
    have hi : i.1 < S.card := i.2
    have hval := congrArg Fin.val heq
    dsimp only [pairFin] at hval
    split_ifs at hval with h0
    · dsimp only at hval; omega
    · dsimp only at hval; omega
  let f : V → V := fun v => if hv : v ∈ S then (eS.symm (pairFin (eS ⟨v, hv⟩))).1 else v
  refine ⟨f, ?_, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ S
    · have hfv : f v ∈ S := by
        dsimp only [f]; simp only [hv, ↓reduceDIte]; exact (eS.symm _).2
      have h1 : f v = (eS.symm (pairFin (eS ⟨v, hv⟩))).1 := by simp [f, hv]
      have h2 : f (f v) = (eS.symm (pairFin (eS ⟨f v, hfv⟩))).1 := by simp [f, hfv]
      have hsub : (⟨f v, hfv⟩ : {x : V // x ∈ S}) = eS.symm (pairFin (eS ⟨v, hv⟩)) :=
        Subtype.ext h1
      rw [h2, hsub, Equiv.apply_symm_apply, hpair_inv, Equiv.symm_apply_apply]
    · dsimp only [f]; simp [hv]
  · intro v hv
    dsimp only [f]
    simp only [hv, ↓reduceDIte]
    refine ⟨(eS.symm _).2, ?_⟩
    intro heq
    have : eS.symm (pairFin (eS ⟨v, hv⟩)) = ⟨v, hv⟩ := Subtype.ext heq
    have : pairFin (eS ⟨v, hv⟩) = eS ⟨v, hv⟩ := by
      have := congrArg eS this
      simpa using this
    exact hpair_ne _ this
  · intro v hv
    dsimp only [f]
    simp [hv]

/-- If `|V|` is even, `U` consists of universal vertices, every component of `H - U` is a clique,
and `oddCompCount H U ≤ U.card`, then `H` has a perfect matching. -/
lemma hasPerfectMatching_of_clique_components [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {U : Finset V}
    (heven : Even (Fintype.card V))
    (huniv : ∀ u ∈ U, ∀ v : V, u ≠ v → H.Adj u v)
    (hodd_le : oddCompCount H U ≤ U.card)
    (hcliques : ∀ c : (H.induce (fun v => v ∉ U)).ConnectedComponent,
      H.IsClique {v : V | ∃ hv : v ∉ U, c.supp ⟨v, hv⟩}) :
    HasPerfectMatching H := by
  classical
  let H' := H.induce (fun v => v ∉ U)
  let OddC : Finset H'.ConnectedComponent := Finset.univ.filter (fun c =>
    Odd (Fintype.card {x : {v : V // v ∉ U} // c.supp x}))
  have hOddC_le : OddC.card ≤ U.card := hodd_le
  -- Pick an injection `φ : OddC → U` and a representative `rep c ∈ c` for each odd component `c`.
  let eOdd : {c // c ∈ OddC} ≃ Fin OddC.card := Fintype.equivFinOfCardEq (Fintype.card_coe OddC)
  let eU : {u // u ∈ U} ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let phi : {c // c ∈ OddC} → V := fun c => (eU.symm (Fin.castLE hOddC_le (eOdd c))).1
  have hphi_mem : ∀ c, phi c ∈ U := fun c => (eU.symm _).2
  have hphi_inj : Function.Injective phi := by
    intro c₁ c₂ h
    have h1 : eU.symm (Fin.castLE hOddC_le (eOdd c₁)) = eU.symm (Fin.castLE hOddC_le (eOdd c₂)) :=
      Subtype.ext h
    exact eOdd.injective (Fin.castLE_injective hOddC_le (eU.symm.injective h1))
  have hrep_ex : ∀ c : H'.ConnectedComponent, ∃ x : {v : V // v ∉ U}, c.supp x := by
    intro c
    obtain ⟨x, hx⟩ := Quotient.exists_rep c
    exact ⟨x, hx⟩
  choose rep hrep using hrep_ex
  let repV : {c // c ∈ OddC} → V := fun c => (rep c.1).1
  have hrepV_notU : ∀ c, repV c ∉ U := fun c => (rep c.1).2
  have hrepV_inj : Function.Injective repV := by
    intro c₁ c₂ h
    have hsub : rep c₁.1 = rep c₂.1 := Subtype.ext h
    have hc1 : H'.connectedComponentMk (rep c₁.1) = c₁.1 := hrep c₁.1
    have hc2 : H'.connectedComponentMk (rep c₂.1) = c₂.1 := hrep c₂.1
    exact Subtype.ext (by rw [← hc1, hsub, hc2])
  -- Match remaining vertices of `U \ image phi` (even size, clique!).
  let Uused : Finset V := Finset.univ.image phi
  let Urem : Finset V := U \ Uused
  have hUused_sub : Uused ⊆ U := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨c, _, rfl⟩
    exact hphi_mem c
  have hUrem_even : Even Urem.card := by
    have h1 : Urem.card = U.card - OddC.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUused_sub,
        Finset.card_image_of_injective _ hphi_inj, Finset.card_univ, Fintype.card_coe]
    have hpar := even_card_add_oddCompCount H U
    have hOdd_eq : OddC.card = oddCompCount H U := rfl
    rcases heven with ⟨a, ha⟩
    rcases hpar with ⟨b, hb⟩
    rw [Nat.even_iff]
    omega
  obtain ⟨fU, hfU_inv, hfU_mem, hfU_fix⟩ := exists_involution_of_even_finset Urem hUrem_even
  -- For each component `c` of `H'`, match remaining vertices `compRem c` (even size, clique!).
  let compRem : H'.ConnectedComponent → Finset V := fun c =>
    let S : Finset V := Finset.univ.filter (fun v => ∃ hv : v ∉ U, c.supp ⟨v, hv⟩)
    if c ∈ OddC then S.erase (rep c).1 else S
  have hcompRem_even : ∀ c, Even (compRem c).card := by
    intro c
    dsimp only [compRem]
    let S : Finset V := Finset.univ.filter (fun v => ∃ hv : v ∉ U, c.supp ⟨v, hv⟩)
    have hScard : S.card = Fintype.card {x : {v : V // v ∉ U} // c.supp x} := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun v => ⟨⟨v.1, (Finset.mem_filter.mp v.2).2.1⟩, (Finset.mem_filter.mp v.2).2.2⟩
          invFun := fun x => ⟨x.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.2, x.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    by_cases hc : c ∈ OddC
    · simp only [hc, ↓reduceIte]
      have hrm : (rep c).1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rep c).2, hrep c⟩
      rw [Finset.card_erase_of_mem hrm, hScard]
      have hodd : Odd (Fintype.card {x : {v : V // v ∉ U} // c.supp x}) := (Finset.mem_filter.mp hc).2
      rcases hodd with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    · simp only [hc, ↓reduceIte]
      rw [hScard]
      exact Nat.not_odd_iff_even.mp (fun hodd => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hodd⟩))
  choose fC hfC_inv hfC_mem hfC_fix using fun c =>
    exists_involution_of_even_finset (compRem c) (hcompRem_even c)
  -- Assemble the global involution `m : V → V`:
  -- 1. If `v = phi c`, `m v = repV c`.
  -- 2. If `v = repV c`, `m v = phi c`.
  -- 3. If `v ∈ Urem`, `m v = fU v`.
  -- 4. Otherwise `v ∉ U` and `v ∈ compRem (comp v)`, `m v = fC (comp v) v`.
  let m : V → V := fun v =>
    if h1 : ∃ c : {c // c ∈ OddC}, phi c = v then repV h1.choose
    else if h2 : ∃ c : {c // c ∈ OddC}, repV c = v then phi h2.choose
    else if hvU : v ∈ U then fU v
    else fC (H'.connectedComponentMk ⟨v, hvU⟩) v
  -- Helper lemmas for the four disjoint pieces:
  have hdisj_phi_rep : ∀ c₁ c₂, phi c₁ ≠ repV c₂ :=
    fun c₁ c₂ h => hrepV_notU c₂ (h ▸ hphi_mem c₁)
  have hcomp_rem_mem : ∀ (v : V) (hvU : v ∉ U),
      (¬ ∃ c : {c // c ∈ OddC}, repV c = v) →
      v ∈ compRem (H'.connectedComponentMk ⟨v, hvU⟩) := by
    intro v hvU hno
    let c := H'.connectedComponentMk ⟨v, hvU⟩
    change v ∈ compRem c
    dsimp only [compRem]
    have hvS : v ∈ Finset.univ.filter (fun w => ∃ hw : w ∉ U, c.supp ⟨w, hw⟩) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvU, rfl⟩
    by_cases hc : c ∈ OddC
    · simp only [hc, ↓reduceIte, Finset.mem_erase]
      exact ⟨fun heq => hno ⟨⟨c, hc⟩, heq.symm⟩, hvS⟩
    · simp only [hc, ↓reduceIte]; exact hvS
  have hfC_same_comp : ∀ (c : H'.ConnectedComponent) (v : V),
      v ∈ compRem c →
      ∃ (hvU : fC c v ∉ U), H'.connectedComponentMk ⟨fC c v, hvU⟩ = c ∧
        (¬ ∃ c' : {c // c ∈ OddC}, repV c' = fC c v) := by
    intro c v hv
    have hmem := (hfC_mem c v hv).1
    dsimp only [compRem] at hmem
    by_cases hc : c ∈ OddC
    · simp only [hc, ↓reduceIte, Finset.mem_erase, Finset.mem_filter] at hmem
      refine ⟨hmem.2.2.1, hmem.2.2.2, ?_⟩
      rintro ⟨c', hc'⟩
      have hcc' : c'.1 = c := by
        have h1 : H'.connectedComponentMk (rep c'.1) = c'.1 := hrep c'.1
        have h2 : H'.connectedComponentMk ⟨fC c v, hmem.2.2.1⟩ = c := hmem.2.2.2
        have heq : rep c'.1 = ⟨fC c v, hmem.2.2.1⟩ := Subtype.ext hc'
        rw [← h1, heq, h2]
      have hrep_eq : fC c v = (rep c).1 := by
        change repV c' = fC c v at hc'
        rw [← hc']
        dsimp only [repV]
        rw [hcc']
      exact hmem.1 hrep_eq
    · simp only [hc, ↓reduceIte, Finset.mem_filter] at hmem
      refine ⟨hmem.2.1, hmem.2.2, ?_⟩
      rintro ⟨c', hc'⟩
      have hcc' : c'.1 = c := by
        have h1 : H'.connectedComponentMk (rep c'.1) = c'.1 := hrep c'.1
        have h2 : H'.connectedComponentMk ⟨fC c v, hmem.2.1⟩ = c := hmem.2.2
        have heq : rep c'.1 = ⟨fC c v, hmem.2.1⟩ := Subtype.ext hc'
        rw [← h1, heq, h2]
      exact hc (hcc' ▸ c'.2)
  refine ⟨m, ?_, ?_⟩
  · intro v
    by_cases h1 : ∃ c : {c // c ∈ OddC}, phi c = v
    · have hm1 : m v = repV h1.choose := by simp only [m, h1, ↓reduceDIte]
      rw [hm1]
      have h1' : ¬ ∃ c : {c // c ∈ OddC}, phi c = repV h1.choose :=
        fun ⟨c, hc⟩ => hdisj_phi_rep c h1.choose hc
      have h2' : ∃ c : {c // c ∈ OddC}, repV c = repV h1.choose := ⟨h1.choose, rfl⟩
      simp only [m, h1', h2', ↓reduceDIte]
      have hch : h2'.choose = h1.choose := hrepV_inj h2'.choose_spec
      rw [hch]
      exact h1.choose_spec
    · by_cases h2 : ∃ c : {c // c ∈ OddC}, repV c = v
      · have hm2 : m v = phi h2.choose := by simp only [m, h1, h2, ↓reduceDIte]
        rw [hm2]
        have h1' : ∃ c : {c // c ∈ OddC}, phi c = phi h2.choose := ⟨h2.choose, rfl⟩
        simp only [m, h1', ↓reduceDIte]
        have hch : h1'.choose = h2.choose := hphi_inj h1'.choose_spec
        rw [hch]
        exact h2.choose_spec
      · by_cases hvU : v ∈ U
        · have hvUrem : v ∈ Urem := Finset.mem_sdiff.mpr ⟨hvU, fun hm => by
            rcases Finset.mem_image.mp hm with ⟨c, _, rfl⟩
            exact h1 ⟨c, rfl⟩⟩
          have hm3 : m v = fU v := by simp only [m, h1, h2, hvU, ↓reduceDIte]
          rw [hm3]
          have hfv_rem : fU v ∈ Urem := (hfU_mem v hvUrem).1
          have hfv_U : fU v ∈ U := (Finset.mem_sdiff.mp hfv_rem).1
          have h1' : ¬ ∃ c : {c // c ∈ OddC}, phi c = fU v := fun ⟨c, hc⟩ =>
            (Finset.mem_sdiff.mp hfv_rem).2 (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩)
          have h2' : ¬ ∃ c : {c // c ∈ OddC}, repV c = fU v := fun ⟨c, hc⟩ =>
            hrepV_notU c (hc.symm ▸ hfv_U)
          simp only [m, h1', h2', hfv_U, ↓reduceDIte]
          exact hfU_inv v
        · have hm4 : m v = fC (H'.connectedComponentMk ⟨v, hvU⟩) v := by
            simp only [m, h1, h2, hvU, ↓reduceDIte]
          rw [hm4]
          set c := H'.connectedComponentMk ⟨v, hvU⟩
          have hv_rem : v ∈ compRem c := hcomp_rem_mem v hvU h2
          obtain ⟨hfv_notU, hfv_comp, hfv_norep⟩ := hfC_same_comp c v hv_rem
          have h1' : ¬ ∃ c' : {c // c ∈ OddC}, phi c' = fC c v := fun ⟨c', hc'⟩ =>
            hfv_notU (hc' ▸ hphi_mem c')
          simp only [m, h1', hfv_norep, hfv_notU, ↓reduceDIte, hfv_comp]
          exact hfC_inv c v
  · intro v
    by_cases h1 : ∃ c : {c // c ∈ OddC}, phi c = v
    · simp only [m, h1, ↓reduceDIte]
      have hvU : v ∈ U := h1.choose_spec ▸ hphi_mem h1.choose
      have hne : v ≠ repV h1.choose := fun h => hdisj_phi_rep h1.choose h1.choose (h1.choose_spec.trans h)
      exact huniv v hvU (repV h1.choose) hne
    · by_cases h2 : ∃ c : {c // c ∈ OddC}, repV c = v
      · simp only [m, h1, h2, ↓reduceDIte]
        have hne : phi h2.choose ≠ v := fun h => hdisj_phi_rep h2.choose h2.choose (h.trans h2.choose_spec.symm)
        exact H.symm (huniv (phi h2.choose) (hphi_mem h2.choose) v hne)
      · by_cases hvU : v ∈ U
        · simp only [m, h1, h2, hvU, ↓reduceDIte]
          have hvUrem : v ∈ Urem := Finset.mem_sdiff.mpr ⟨hvU, fun hm => by
            rcases Finset.mem_image.mp hm with ⟨c, _, rfl⟩
            exact h1 ⟨c, rfl⟩⟩
          exact huniv v hvU (fU v) (hfU_mem v hvUrem).2.symm
        · simp only [m, h1, h2, hvU, ↓reduceDIte]
          let c := H'.connectedComponentMk ⟨v, hvU⟩
          have hv_rem : v ∈ compRem c := hcomp_rem_mem v hvU h2
          obtain ⟨hfv_notU, hfv_comp, _⟩ := hfC_same_comp c v hv_rem
          have hne : v ≠ fC c v := (hfC_mem c v hv_rem).2.symm
          exact hcliques c ⟨hvU, rfl⟩ ⟨hfv_notU, hfv_comp⟩ hne

/-- Core permutation-algebra lemma for Lovász's 1975 proof of Tutte's theorem:
two near-perfect matchings on `H + xb` and `H + ac` (where `x ~ a ~ b`, `¬ (x ~ b)`, `¬ (a ~ c)`)
combine into a perfect matching of `H`. -/
lemma hasPerfectMatching_of_near_matchings [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {x a b c : V}
    (hxa : H.Adj x a) (hab : H.Adj a b) (_hnxb : ¬ H.Adj x b) (_hnac : ¬ H.Adj a c)
    (_hx_ne_b : x ≠ b) (_ha_ne_c : a ≠ c)
    (hM1 : HasPerfectMatching (addEdge H x b))
    (hM2 : HasPerfectMatching (addEdge H a c)) :
    HasPerfectMatching H := by
  classical
  obtain ⟨m₁, hm₁_inv, hm₁_adj⟩ := hM1
  obtain ⟨m₂, hm₂_inv, hm₂_adj⟩ := hM2
  -- If `m₁` doesn't use `{x, b}`, `m₁` is already a perfect matching of `H`.
  by_cases h1_uses : m₁ x = b
  · -- If `m₂` doesn't use `{a, c}`, `m₂` is already a perfect matching of `H`.
    by_cases h2_uses : m₂ a = c
    · have hm₁_b : m₁ b = x := by rw [← h1_uses, hm₁_inv]
      have hm₂_c : m₂ c = a := by rw [← h2_uses, hm₂_inv]
      have hm₁_H : ∀ v : V, v ≠ x → v ≠ b → H.Adj v (m₁ v) := fun v hvx hvb =>
        adj_of_addEdge_ne (hm₁_adj v) (Or.inl hvx) (Or.inl hvb)
      have hm₂_H : ∀ v : V, v ≠ a → v ≠ c → H.Adj v (m₂ v) := fun v hva hvc =>
        adj_of_addEdge_ne (hm₂_adj v) (Or.inl hva) (Or.inl hvc)
      have hm₁_ne : ∀ v : V, m₁ v ≠ v := fun v h => by
        have hadj := hm₁_adj v; rw [h] at hadj; exact (addEdge H x b).loopless v hadj
      have hm₂_ne : ∀ v : V, m₂ v ≠ v := fun v h => by
        have hadj := hm₂_adj v; rw [h] at hadj; exact (addEdge H a c).loopless v hadj
      -- Consider the bijection `g = m₁ ∘ m₂`!
      let g : V → V := fun v => m₁ (m₂ v)
      have hg_inj : Function.Injective g := by
        intro u v h
        have h1 : m₂ u = m₂ v := by
          have := congrArg m₁ h
          simpa [g, hm₁_inv] using this
        have := congrArg m₂ h1
        simpa [hm₂_inv] using this
      -- Key identity: `g^[s] (m₂ (g^[s] u)) = m₂ u`.
      have hg_m2_cancel : ∀ (s : ℕ) (u : V), g^[s] (m₂ (g^[s] u)) = m₂ u := by
        intro s
        induction s with
        | zero => intro u; rfl
        | succ s ih =>
          intro u
          have hstep : g (m₂ (g (g^[s] u))) = m₂ (g^[s] u) := by
            dsimp only [g]
            rw [hm₂_inv, hm₁_inv]
          calc g^[s + 1] (m₂ (g^[s + 1] u))
              = g^[s] (g (m₂ (g (g^[s] u)))) := by
                  rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
            _ = g^[s] (m₂ (g^[s] u)) := by rw [hstep]
            _ = m₂ u := ih u
      -- Key disjointness: for ALL `t : ℕ` and `v : V`, `g^[t] v ≠ m₂ v`!
      have hg_ne_m2 : ∀ (t : ℕ) (v : V), g^[t] v ≠ m₂ v := by
        intro t
        induction t using Nat.strong_induction_on with
        | ind t ih =>
          intro v heq
          match t with
          | 0 => exact hm₂_ne v heq.symm
          | 1 => exact hm₁_ne (m₂ v) heq
          | t' + 2 =>
            -- `g^[t'+2] v = m₁ (m₂ (g^[t'] (g v)))`
            have h1 : m₁ (m₂ (g^[t'] (g v))) = m₂ v := by
              have hrewrite : g^[t' + 2] v = g (g^[t'] (g v)) := by
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
              simpa [g, hrewrite] using heq
            have h2 : m₂ (g^[t'] (g v)) = g v := by
              have := congrArg m₁ h1
              simpa [g, hm₁_inv] using this
            have h3 : g^[t'] (g v) = m₂ (g v) := by
              have := congrArg m₂ h2
              simpa [hm₂_inv] using this
            exact ih t' (by omega) (g v) h3
      have horbit_disj : ∀ (r s : ℕ), g^[r] a ≠ m₂ (g^[s] a) := by
        intro r s heq
        have h1 := congrArg (g^[s]) heq
        rw [hg_m2_cancel s a, ← Function.iterate_add_apply] at h1
        exact hg_ne_m2 (s + r) a h1
      -- Period of `a` under `g`:
      have hex_per : ∃ p : ℕ, 0 < p ∧ g^[p] a = a := by
        obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => g^[k] a)
        obtain ⟨i', j', hlt, heq'⟩ : ∃ i' j', i' < j' ∧ g^[i'] a = g^[j'] a := by
          rcases lt_or_gt_of_ne hij with h | h
          · exact ⟨i, j, h, heq⟩
          · exact ⟨j, i, h, heq.symm⟩
        refine ⟨j' - i', by omega, ?_⟩
        have hcomp : g^[i'] (g^[j' - i'] a) = g^[i'] a := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
          exact heq'.symm
        exact (hg_inj.iterate i') hcomp
      obtain ⟨p, hp_pos, hp_eq⟩ := hex_per
      -- Split on whether `m₂ (g^[k] a)` ever hits `{x, b}`!
      by_cases hhit : ∃ k : ℕ, m₂ (g^[k] a) = x ∨ m₂ (g^[k] a) = b
      · -- Case 2: take minimal `j` with `y := m₂ (g^[j] a) ∈ {x, b}`!
        let j : ℕ := Nat.find hhit
        have hj_spec : m₂ (g^[j] a) = x ∨ m₂ (g^[j] a) = b := Nat.find_spec hhit
        have hj_min : ∀ i < j, m₂ (g^[i] a) ≠ x ∧ m₂ (g^[i] a) ≠ b := by
          intro i hi
          have h := Nat.find_min hhit hi
          push Not at h
          exact h
        let y : V := m₂ (g^[j] a)
        have hay : H.Adj a y := by
          rcases hj_spec with hy | hy <;> rw [show y = m₂ (g^[j] a) from rfl, hy]
          · exact H.symm hxa
          · exact hab
        have hya_ne : y ≠ a := (H.ne_of_adj hay).symm
        -- All `g^[0] a, ..., g^[j] a` are pairwise distinct!
        have hgj_inj : ∀ i₁ ≤ j, ∀ i₂ ≤ j, g^[i₁] a = g^[i₂] a → i₁ = i₂ := by
          intro i₁ hi₁ i₂ hi₂ heq
          by_contra hne
          suffices ∀ u v : ℕ, u < v → v ≤ j → g^[u] a ≠ g^[v] a by
            rcases lt_or_gt_of_ne hne with h | h
            · exact this i₁ i₂ h hi₂ heq
            · exact this i₂ i₁ h hi₁ heq.symm
          intro u v huv hvj heq'
          have hshift : g^[j - (v - u)] a = g^[j] a := by
            have h1 : g^[v - u] (g^[j - (v - u)] a) = g^[j] a := by
              rw [← Function.iterate_add_apply, Nat.add_sub_of_le (by omega)]
            have h2 : g^[u] (g^[v - u] a) = g^[u] a := by
              rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt huv)]
              exact heq'.symm
            have h3 : g^[v - u] a = a := (hg_inj.iterate u) h2
            have h4 : g^[j - (v - u)] (g^[v - u] a) = g^[j] a := by
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
            rwa [h3] at h4
          have hlt : j - (v - u) < j := by omega
          have hcontra := hj_min (j - (v - u)) hlt
          rw [hshift] at hcontra
          rcases hj_spec with h | h
          · exact hcontra.1 h
          · exact hcontra.2 h
        let A : Set V := {v | ∃ i ≤ j, g^[i] a = v}
        let B : Set V := {v | ∃ i ≤ j, m₂ (g^[i] a) = v}
        let P : Set V := A ∪ B
        have hP_m2 : ∀ v, v ∈ P ↔ m₂ v ∈ P := by
          intro v
          constructor
          · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
            · exact Or.inr ⟨i, hi, rfl⟩
            · exact Or.inl ⟨i, hi, by rw [hm₂_inv]⟩
          · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
            · exact Or.inr ⟨i, hi, by rw [h, hm₂_inv]⟩
            · exact Or.inl ⟨i, hi, by
                have := congrArg m₂ h
                simpa [hm₂_inv] using this⟩
        -- `P \ {a, y}` is closed under `m₁` and avoids `{x, b}`!
        have hP_m1_closed : ∀ v ∈ P, v ≠ a → v ≠ y → m₁ v ∈ P ∧ m₁ v ≠ a ∧ m₁ v ≠ y ∧ v ≠ x ∧ v ≠ b := by
          intro v hv hva hvy
          rcases hv with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
          · -- `v = g^[i] a` with `1 ≤ i ≤ j` (since `v ≠ a = g^[0] a`)
            have hi_pos : 1 ≤ i := by
              by_contra h0
              have hi0 : i = 0 := by omega
              exact hva (by simp [hi0])
            have hm1_eq : m₁ (g^[i] a) = m₂ (g^[i - 1] a) := by
              have hi_eq : i = (i - 1) + 1 := by omega
              conv_lhs => rw [hi_eq]
              rw [Function.iterate_succ_apply']
              dsimp only [g]
              rw [hm₁_inv]
            have hmin := hj_min (i - 1) (by omega)
            refine ⟨Or.inr ⟨i - 1, by omega, hm1_eq.symm⟩, ?_, ?_, ?_, ?_⟩
            · rw [hm1_eq]; exact (horbit_disj 0 (i - 1)).symm
            · rw [hm1_eq]
              intro heq
              have hgi : g^[i - 1] a = g^[j] a := by
                have := congrArg m₂ heq
                simpa [y, hm₂_inv] using this
              have := hgj_inj (i - 1) (by omega) j le_rfl hgi
              omega
            · intro hvx
              have : m₁ (g^[i] a) = b := by rw [hvx]; exact h1_uses
              rw [hm1_eq] at this
              exact hmin.2 this
            · intro hvb
              have : m₁ (g^[i] a) = x := by rw [hvb]; exact hm₁_b
              rw [hm1_eq] at this
              exact hmin.1 this
          · -- `v = m₂ (g^[i] a)` with `i < j` (since `v ≠ y = m₂ (g^[j] a)`)
            have hi_lt : i < j := by
              by_contra hge
              have hij : i = j := by omega
              exact hvy (by simp [y, hij])
            have hm1_eq : m₁ (m₂ (g^[i] a)) = g^[i + 1] a := by
              rw [Function.iterate_succ_apply']
            have hmin := hj_min i hi_lt
            refine ⟨Or.inl ⟨i + 1, by omega, hm1_eq.symm⟩, ?_, ?_, hmin.1, hmin.2⟩
            · rw [hm1_eq]
              intro heq
              have := hgj_inj (i + 1) (by omega) 0 (Nat.zero_le j) heq
              omega
            · rw [hm1_eq]
              exact horbit_disj (i + 1) j
        let m : V → V := fun v =>
          if v = a then y else if v = y then a else if v ∈ P then m₁ v else m₂ v
        refine ⟨m, ?_, ?_⟩
        · intro v
          by_cases hva : v = a
          · subst hva; simp [m, hya_ne]
          · by_cases hvy : v = y
            · subst hvy; simp [m, hya_ne]
            · by_cases hvP : v ∈ P
              · have hinfo := hP_m1_closed v hvP hva hvy
                simp only [m, hva, hvy, hvP, hinfo.1, hinfo.2.1, hinfo.2.2.1, ↓reduceIte]
                exact hm₁_inv v
              · have hm2_notP : m₂ v ∉ P := fun h => hvP ((hP_m2 v).mpr h)
                have hm2_nea : m₂ v ≠ a := fun h => hm2_notP (h ▸ Or.inl ⟨0, Nat.zero_le j, rfl⟩)
                have hm2_ney : m₂ v ≠ y := fun h => hm2_notP (h ▸ Or.inr ⟨j, le_rfl, rfl⟩)
                simp only [m, hva, hvy, hvP, hm2_notP, hm2_nea, hm2_ney, ↓reduceIte]
                exact hm₂_inv v
        · intro v
          by_cases hva : v = a
          · subst hva; simp [m, hay]
          · by_cases hvy : v = y
            · subst hvy; simp [m, hya_ne, H.symm hay]
            · by_cases hvP : v ∈ P
              · have hinfo := hP_m1_closed v hvP hva hvy
                simp only [m, hva, hvy, hvP, ↓reduceIte]
                exact hm₁_H v hinfo.2.2.2.1 hinfo.2.2.2.2
              · simp only [m, hva, hvy, hvP, ↓reduceIte]
                have hvc : v ≠ c := fun h => hvP (h ▸ Or.inr ⟨0, Nat.zero_le j, h2_uses⟩)
                exact hm₂_H v hva hvc
      · -- Case 1: `m₂ (g^[k] a)` NEVER hits `{x, b}`! Flip along the entire orbit of `a`!
        push Not at hhit
        let C : Set V := {v | (∃ k : ℕ, g^[k] a = v) ∨ (∃ k : ℕ, m₂ (g^[k] a) = v)}
        have hC_m2 : ∀ v, v ∈ C ↔ m₂ v ∈ C := by
          intro v
          constructor
          · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
            · exact Or.inr ⟨k, rfl⟩
            · exact Or.inl ⟨k, by rw [hm₂_inv]⟩
          · rintro (⟨k, h⟩ | ⟨k, h⟩)
            · exact Or.inr ⟨k, by rw [h, hm₂_inv]⟩
            · exact Or.inl ⟨k, by have := congrArg m₂ h; simpa [hm₂_inv] using this⟩
        have hC_m1 : ∀ v, v ∈ C → m₁ v ∈ C := by
          intro v hv
          rcases hv with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · by_cases hk0 : k = 0
            · subst hk0
              have : g^[0] a = g^[p] a := hp_eq.symm
              rw [this]
              have hp1 : p = (p - 1) + 1 := by omega
              rw [hp1, Function.iterate_succ_apply']
              dsimp only [g]
              rw [hm₁_inv]
              exact Or.inr ⟨p - 1, rfl⟩
            · have hk1 : k = (k - 1) + 1 := by omega
              rw [hk1, Function.iterate_succ_apply']
              dsimp only [g]
              rw [hm₁_inv]
              exact Or.inr ⟨k - 1, rfl⟩
          · exact Or.inl ⟨k + 1, by rw [Function.iterate_succ_apply']⟩
        have hx_notC : x ∉ C := by
          rintro (⟨k, hk⟩ | ⟨k, hk⟩)
          · have h1 : m₁ (g^[k] a) = b := hk ▸ h1_uses
            by_cases hk0 : k = 0
            · subst hk0
              have : m₁ (g^[p] a) = b := hp_eq.symm ▸ h1
              have hp1 : p = (p - 1) + 1 := by omega
              rw [hp1, Function.iterate_succ_apply'] at this
              dsimp only [g] at this
              rw [hm₁_inv] at this
              exact (hhit (p - 1)).2 this
            · have hk1 : k = (k - 1) + 1 := by omega
              rw [hk1, Function.iterate_succ_apply'] at h1
              dsimp only [g] at h1
              rw [hm₁_inv] at h1
              exact (hhit (k - 1)).2 h1
          · exact (hhit k).1 hk
        have hb_notC : b ∉ C := by
          rintro (⟨k, hk⟩ | ⟨k, hk⟩)
          · have h1 : m₁ (g^[k] a) = x := hk ▸ hm₁_b
            by_cases hk0 : k = 0
            · subst hk0
              have : m₁ (g^[p] a) = x := hp_eq.symm ▸ h1
              have hp1 : p = (p - 1) + 1 := by omega
              rw [hp1, Function.iterate_succ_apply'] at this
              dsimp only [g] at this
              rw [hm₁_inv] at this
              exact (hhit (p - 1)).1 this
            · have hk1 : k = (k - 1) + 1 := by omega
              rw [hk1, Function.iterate_succ_apply'] at h1
              dsimp only [g] at h1
              rw [hm₁_inv] at h1
              exact (hhit (k - 1)).1 h1
          · exact (hhit k).2 hk
        let m : V → V := fun v => if v ∈ C then m₁ v else m₂ v
        refine ⟨m, ?_, ?_⟩
        · intro v
          by_cases hv : v ∈ C
          · have hm1v : m₁ v ∈ C := hC_m1 v hv
            simp only [m, hv, hm1v, ↓reduceIte]
            exact hm₁_inv v
          · have hm2v : m₂ v ∉ C := fun h => hv ((hC_m2 v).mpr h)
            simp only [m, hv, hm2v, ↓reduceIte]
            exact hm₂_inv v
        · intro v
          by_cases hv : v ∈ C
          · simp only [m, hv, ↓reduceIte]
            exact hm₁_H v (fun h => hx_notC (h ▸ hv)) (fun h => hb_notC (h ▸ hv))
          · simp only [m, hv, ↓reduceIte]
            have hva : v ≠ a := fun h => hv (h ▸ Or.inl ⟨0, rfl⟩)
            have hvc : v ≠ c := fun h => hv (h ▸ Or.inr ⟨0, h2_uses⟩)
            exact hm₂_H v hva hvc
    · refine ⟨m₂, hm₂_inv, fun v => ?_⟩
      apply adj_of_addEdge_ne (hm₂_adj v)
      · by_cases hva : v = a
        · exact Or.inr (hva ▸ h2_uses)
        · exact Or.inl hva
      · by_cases hvc : v = c
        · right; intro hm2a; exact h2_uses (by rw [← hm2a, hm₂_inv, hvc])
        · exact Or.inl hvc
  · refine ⟨m₁, hm₁_inv, fun v => ?_⟩
    apply adj_of_addEdge_ne (hm₁_adj v)
    · by_cases hvx : v = x
      · exact Or.inr (hvx ▸ h1_uses)
      · exact Or.inl hvx
    · by_cases hvb : v = b
      · right; intro hm1x; exact h1_uses (by rw [← hm1x, hm₁_inv, hvb])
      · exact Or.inl hvb

/-- **Tutte's Perfect Matching Theorem (1947; Lovász 1975)**:
A finite simple graph `H` has a perfect matching iff for every `U : Finset V`,
`oddCompCount H U ≤ U.card`. -/
theorem tutte_theorem [Fintype V] [DecidableEq V] (H : SimpleGraph V) :
    HasPerfectMatching H ↔ ∀ U : Finset V, oddCompCount H U ≤ U.card := by
  classical
  constructor
  · -- Necessity: in every odd component `c` of `H - U`, some vertex must match into `U`.
    rintro ⟨m, hm_inv, hm_adj⟩ U
    let H' := H.induce (fun v => v ∉ U)
    let OddC := Finset.univ.filter (fun c : H'.ConnectedComponent =>
      Odd (Fintype.card {x : {v : V // v ∉ U} // c.supp x}))
    have hex_U : ∀ c ∈ OddC, ∃ v : {x : V // x ∉ U}, c.supp v ∧ m v.1 ∈ U := by
      intro c hc
      by_contra hno
      push Not at hno
      -- `m` restricts to a fixed-point-free involution on `{x // c.supp x}`, so its size is even!
      let S : Finset V := Finset.univ.filter (fun v => ∃ hv : v ∉ U, c.supp ⟨v, hv⟩)
      have hmS : ∀ v ∈ S, m v ∈ S ∧ m v ≠ v := by
        intro v hv
        rw [Finset.mem_filter] at hv
        have hmv_notU : m v ∉ U := hno ⟨v, hv.2.1⟩ hv.2.2
        have hreach : H'.Reachable ⟨v, hv.2.1⟩ ⟨m v, hmv_notU⟩ :=
          SimpleGraph.reachable_of_adj (hm_adj v)
        have hcomp : c.supp ⟨m v, hmv_notU⟩ := by
          rw [← hv.2.2]
          exact SimpleGraph.connectedComponentMk_eq_iff.mpr hreach.symm
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmv_notU, hcomp⟩, (H.ne_of_adj (hm_adj v)).symm⟩
      -- Any finset with a fixed-point-free involution has even cardinality!
      have hSev : Even S.card := by
        let eV := Fintype.equivFin V
        let L := S.filter (fun v => (eV v).1 < (eV (m v)).1)
        let R := S.filter (fun v => (eV (m v)).1 < (eV v).1)
        have hdisj : Disjoint L R := by
          rw [Finset.disjoint_left]; intro v h1 h2
          rw [Finset.mem_filter] at h1 h2; omega
        have hunion : L ∪ R = S := by
          ext v
          simp only [L, R, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hv
            have hne : eV v ≠ eV (m v) := fun h => (hmS v hv).2 (eV.injective h).symm
            have hval : (eV v).1 ≠ (eV (m v)).1 := fun h => hne (Fin.ext h)
            rcases lt_or_gt_of_ne hval with h | h
            · exact Or.inl ⟨hv, h⟩
            · exact Or.inr ⟨hv, h⟩
        have hbij : L.card = R.card := by
          refine Finset.card_bij (fun v _ => m v) ?_ ?_ ?_
          · intro v hv
            rw [Finset.mem_filter] at hv ⊢
            exact ⟨(hmS v hv.1).1, by rw [hm_inv]; exact hv.2⟩
          · intro a _ b _ h
            have := congrArg m h; simpa [hm_inv] using this
          · intro v hv
            rw [Finset.mem_filter] at hv
            exact ⟨m v, Finset.mem_filter.mpr ⟨(hmS v hv.1).1, by rw [hm_inv]; exact hv.2⟩, hm_inv v⟩
        rw [← hunion, Finset.card_union_of_disjoint hdisj, hbij]
        exact ⟨R.card, rfl⟩
      have hScard : S.card = Fintype.card {x : {v : V // v ∉ U} // c.supp x} := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun v => ⟨⟨v.1, (Finset.mem_filter.mp v.2).2.1⟩, (Finset.mem_filter.mp v.2).2.2⟩
            invFun := fun x => ⟨x.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.2, x.2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hScard] at hSev
      exact (Nat.not_odd_iff_even.mpr hSev) (Finset.mem_filter.mp hc).2
    -- Inject `OddC` into `U` via `c ↦ m (v_c)`.
    let f : {c // c ∈ OddC} → V := fun c => m (hex_U c.1 c.2).choose.1
    have hf_mem : ∀ c, f c ∈ U := fun c => (hex_U c.1 c.2).choose_spec.2
    have hf_inj : Function.Injective f := by
      intro c₁ c₂ h
      have hv_eq : (hex_U c₁.1 c₁.2).choose.1 = (hex_U c₂.1 c₂.2).choose.1 := by
        have := congrArg m h; simpa [f, hm_inv] using this
      have hsub : (hex_U c₁.1 c₁.2).choose = (hex_U c₂.1 c₂.2).choose := Subtype.ext hv_eq
      have hs1 : H'.connectedComponentMk (hex_U c₁.1 c₁.2).choose = c₁.1 := (hex_U c₁.1 c₁.2).choose_spec.1
      have hs2 : H'.connectedComponentMk (hex_U c₂.1 c₂.2).choose = c₂.1 := (hex_U c₂.1 c₂.2).choose_spec.1
      exact Subtype.ext (by rw [← hs1, hsub, hs2])
    have hsub : Finset.univ.image f ⊆ U := by
      intro u hu; rcases Finset.mem_image.mp hu with ⟨c, _, rfl⟩; exact hf_mem c
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe] at hcard
    exact hcard
  · -- Sufficiency: contrapositive — if `¬ HasPerfectMatching H`, find `U` with `oddCompCount H U > U.card`!
    contrapose!
    intro hno
    by_cases hoddV : Odd (Fintype.card V)
    · refine ⟨∅, ?_⟩
      have hpar := even_card_add_oddCompCount H ∅
      rcases hoddV with ⟨a, ha⟩
      rcases hpar with ⟨b, hb⟩
      simp only [Finset.card_empty, add_zero] at hb ⊢
      omega
    · have hevenV : Even (Fintype.card V) := Nat.not_odd_iff_even.mp hoddV
      -- Find an edge-maximal supergraph `Hmax ≥ H` with `¬ HasPerfectMatching Hmax`!
      -- Count non-edges `missing G = #{(u, v) : V × V | u ≠ v ∧ ¬ G.Adj u v}`.
      let missing : SimpleGraph V → ℕ := fun G =>
        (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)).card
      have hex_max : ∀ k : ℕ, ∀ G : SimpleGraph V,
          missing G ≤ k → ¬ HasPerfectMatching G →
          ∃ Gmax : SimpleGraph V, G ≤ Gmax ∧ ¬ HasPerfectMatching Gmax ∧
            ∀ a b : V, a ≠ b → ¬ Gmax.Adj a b → HasPerfectMatching (addEdge Gmax a b) := by
        intro k
        induction k with
        | zero =>
          intro G hm hnoG
          refine ⟨G, fun _ _ h => h, hnoG, fun a b hab hna => ?_⟩
          have hpos : 0 < missing G :=
            Finset.card_pos.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hna⟩⟩
          omega
        | succ k ih =>
          intro G hm hnoG
          by_cases hmax : ∀ a b : V, a ≠ b → ¬ G.Adj a b → HasPerfectMatching (addEdge G a b)
          · exact ⟨G, fun _ _ h => h, hnoG, hmax⟩
          · push Not at hmax
            obtain ⟨a, b, hab, hna, hno'⟩ := hmax
            have hmiss_lt : missing (addEdge G a b) < missing G := by
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨?_, ?_⟩
              · intro p hp
                rw [Finset.mem_filter] at hp ⊢
                exact ⟨Finset.mem_univ _, hp.2.1, fun h => hp.2.2 (Or.inl h)⟩
              · intro heq
                have hmem : (a, b) ∈ Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hna⟩
                rw [← heq, Finset.mem_filter] at hmem
                exact hmem.2.2 (Or.inr (Or.inl ⟨rfl, rfl, hab⟩))
            obtain ⟨Gmax, hle', hno_max, hmax'⟩ := ih (addEdge G a b) (by omega) hno'
            exact ⟨Gmax, fun _ _ h => hle' (Or.inl h), hno_max, hmax'⟩
      obtain ⟨Hmax, hHle, hnoMax, hmax⟩ := hex_max (missing H) H le_rfl hno
      -- Let `U` be the universal vertices of `Hmax`.
      let U : Finset V := Finset.univ.filter (fun u => ∀ v : V, u ≠ v → Hmax.Adj u v)
      have hU_univ : ∀ u ∈ U, ∀ v : V, u ≠ v → Hmax.Adj u v :=
        fun u hu => (Finset.mem_filter.mp hu).2
      -- Prove every component of `Hmax - U` is a clique!
      have hcliques : ∀ c : (Hmax.induce (fun v => v ∉ U)).ConnectedComponent,
          Hmax.IsClique {v : V | ∃ hv : v ∉ U, c.supp ⟨v, hv⟩} := by
        intro c
        by_contra hnc
        -- Not a clique: inside `c.toSimpleGraph` (connected!), there exist `x, a, b` with `x ~ a ~ b`, `¬ (x ~ b)`.
        have hntop : c.toSimpleGraph ≠ ⊤ := by
          intro htop
          apply hnc
          intro u hu v hv hne
          rcases hu with ⟨huU, huc⟩
          rcases hv with ⟨hvU, hvc⟩
          have hne' : (⟨⟨u, huU⟩, huc⟩ : {x : {w : V // w ∉ U} // c.supp x}) ≠ ⟨⟨v, hvU⟩, hvc⟩ :=
            fun h => hne (congrArg (fun z => z.1.1) h)
          have hadj : c.toSimpleGraph.Adj ⟨⟨u, huU⟩, huc⟩ ⟨⟨v, hvU⟩, hvc⟩ := by
            rw [htop]; exact hne'
          exact hadj
        obtain ⟨a', x', b', hax', hab', hxb'_ne, hxb'_na⟩ :=
          exists_cherry_of_connected_ne_top c.connected hntop
        -- `a'.1.1 ∉ U`, so there exists `d ≠ a'.1.1` with `¬ Hmax.Adj a'.1.1 d`.
        have ha_notU : a'.1.1 ∉ U := a'.1.2
        have hex_d : ∃ d : V, a'.1.1 ≠ d ∧ ¬ Hmax.Adj a'.1.1 d := by
          by_contra hall
          push Not at hall
          exact ha_notU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
        obtain ⟨d, had_ne, had_na⟩ := hex_d
        have hxb_ne : x'.1.1 ≠ b'.1.1 := fun h => hxb'_ne (Subtype.ext (Subtype.ext h))
        have hM1 : HasPerfectMatching (addEdge Hmax x'.1.1 b'.1.1) := hmax _ _ hxb_ne hxb'_na
        have hM2 : HasPerfectMatching (addEdge Hmax a'.1.1 d) := hmax _ _ had_ne had_na
        exact hnoMax (hasPerfectMatching_of_near_matchings (Hmax.symm hax') hab' hxb'_na had_na
          hxb_ne had_ne hM1 hM2)
      -- Now `oddCompCount Hmax U > U.card` (otherwise `hasPerfectMatching_of_clique_components` contradicts `hnoMax`!).
      have hgt : U.card < oddCompCount Hmax U := by
        by_contra hle
        push Not at hle
        exact hnoMax (hasPerfectMatching_of_clique_components hevenV hU_univ hle hcliques)
      exact ⟨U, lt_of_lt_of_le hgt (oddCompCount_anti hHle U)⟩

/-- **The Tutte–Berge Matching Formula (1958)**:
For any finite simple graph `H`, there exist a matching `m` of `H` and a subset `U : Finset V`
such that the number of unmatched vertices `{v | m v = v}.card` is at most
`oddCompCount H U - U.card` (and equals `0` if `oddCompCount H U ≤ U.card` for all `U`). -/
theorem tutte_berge_formula [Fintype V] [DecidableEq V] (H : SimpleGraph V) :
    ∃ (m : V → V) (U : Finset V), IsMatching H m ∧
      (Finset.univ.filter (fun v : V => m v = v)).card + U.card ≤ oddCompCount H U ∨
      (IsMatching H m ∧ ∀ v : V, m v ≠ v) := by
  classical
  let defic : Finset V → ℕ := fun U => oddCompCount H U - U.card
  let d : ℕ := Finset.univ.sup defic
  by_cases hd0 : d = 0
  · -- Every `U` satisfies `oddCompCount H U ≤ U.card`, so `H` has a perfect matching!
    have hall : ∀ U : Finset V, oddCompCount H U ≤ U.card := by
      intro U
      have hle : defic U ≤ d := Finset.le_sup (f := defic) (Finset.mem_univ U)
      dsimp only [defic] at hle
      omega
    obtain ⟨m, hm_inv, hm_adj⟩ := (tutte_theorem H).mpr hall
    exact ⟨m, ∅, Or.inr ⟨⟨hm_inv, fun v _ => hm_adj v⟩, fun v h => by
      have hadj := hm_adj v; rw [h] at hadj; exact H.loopless v hadj⟩⟩
  · -- `d > 0`: attained at some `U₀` with `oddCompCount H U₀ = U₀.card + d`.
    obtain ⟨U₀, _, hU₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty defic
    have hU₀_eq : oddCompCount H U₀ = U₀.card + d := by
      have h1 : d = oddCompCount H U₀ - U₀.card := hU₀
      omega
    have h_all_le : ∀ U : Finset V, oddCompCount H U ≤ U.card + d := by
      intro U
      have hle : defic U ≤ d := Finset.le_sup (f := defic) (Finset.mem_univ U)
      dsimp only [defic] at hle
      omega
    -- Form the join `J = H ∨ K_d` on `V ⊕ Fin d`!
    let J : SimpleGraph (V ⊕ Fin d) :=
      { Adj := fun a b => match a, b with
          | Sum.inl u, Sum.inl v => H.Adj u v
          | Sum.inl _, Sum.inr _ => True
          | Sum.inr _, Sum.inl _ => True
          | Sum.inr i, Sum.inr j => i ≠ j
        symm := by
          rintro (u | i) (v | j) h
          · exact H.symm h
          · trivial
          · trivial
          · exact h.symm
        loopless := by
          rintro (u | i) h
          · exact H.loopless u h
          · exact h rfl }
    -- Verify Tutte's condition on `J` for EVERY `W : Finset (V ⊕ Fin d)`!
    have hJ_tutte : ∀ W : Finset (V ⊕ Fin d), oddCompCount J W ≤ W.card := by
      intro W
      by_cases hall_r : ∀ i : Fin d, Sum.inr i ∈ W
      · -- All `Fin d` vertices are in `W`: `J - W ≃g H - U` where `U = {v | inl v ∈ W}`!
        let U : Finset V := Finset.univ.filter (fun v => Sum.inl v ∈ W)
        have hWcard : W.card = U.card + d := by
          let Wl := W.filter (fun x => x.isLeft)
          let Wr := W.filter (fun x => x.isRight)
          have hdisj : Disjoint Wl Wr := by
            rw [Finset.disjoint_left]; intro x h1 h2
            rw [Finset.mem_filter] at h1 h2
            cases x <;> simp at h1 h2
          have hunion : Wl ∪ Wr = W := by
            ext x; simp only [Wl, Wr, Finset.mem_union, Finset.mem_filter]
            cases x <;> simp
          have hWl : Wl.card = U.card := by
            refine Finset.card_bij (fun x hx => match x with
              | Sum.inl v => v
              | Sum.inr _ => (by exfalso; exact Bool.false_ne_true (Finset.mem_filter.mp hx).2)) ?_ ?_ ?_
            · rintro (v | i) hv
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).1⟩
              · exfalso; exact Bool.false_ne_true (Finset.mem_filter.mp hv).2
            · rintro (u | i) hu (v | j) hv heq
              · exact congrArg Sum.inl heq
              · exfalso; exact Bool.false_ne_true (Finset.mem_filter.mp hv).2
              · exfalso; exact Bool.false_ne_true (Finset.mem_filter.mp hu).2
              · exfalso; exact Bool.false_ne_true (Finset.mem_filter.mp hu).2
            · intro v hv
              exact ⟨Sum.inl v, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, rfl⟩, rfl⟩
          have hWr : Wr.card = d := by
            have hWr_eq : Wr.card = (Finset.univ : Finset (Fin d)).card := by
              refine (Finset.card_bij (fun (i : Fin d) _ => Sum.inr i) ?_ ?_ ?_).symm
              · intro i _; exact Finset.mem_filter.mpr ⟨hall_r i, rfl⟩
              · intro i _ j _ h; exact Sum.inr.inj h
              · rintro (v | i) hv
                · exfalso; exact Bool.false_ne_true (Finset.mem_filter.mp hv).2
                · exact ⟨i, Finset.mem_univ i, rfl⟩
            rw [hWr_eq, Finset.card_univ, Fintype.card_fin]
          rw [← hunion, Finset.card_union_of_disjoint hdisj, hWl, hWr]
        -- Build isomorphism `J.induce (· ∉ W) ≃g H.induce (· ∉ U)`!
        let iso : SimpleGraph.Iso (J.induce (fun x => x ∉ W)) (H.induce (fun v => v ∉ U)) :=
          { toEquiv :=
              { toFun := fun x => match x with
                  | ⟨Sum.inl v, hv⟩ => ⟨v, fun h => hv (Finset.mem_filter.mp h).2⟩
                  | ⟨Sum.inr i, hi⟩ => (hi (hall_r i)).elim
                invFun := fun v => ⟨Sum.inl v.1, fun h => v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
                left_inv := fun x => match x with
                  | ⟨Sum.inl _, _⟩ => rfl
                  | ⟨Sum.inr i, h⟩ => (h (hall_r i)).elim
                right_inv := fun _ => rfl }
            map_rel_iff' := by
              rintro ⟨(u | i), hu⟩ ⟨(v | j), hv⟩
              · rfl
              · exact (hv (hall_r j)).elim
              · exact (hu (hall_r i)).elim
              · exact (hu (hall_r i)).elim }
        have hodd_eq : oddCompCount J W = oddCompCount H U := by
          unfold oddCompCount
          simp only []
          let fC : (J.induce (fun x => x ∉ W)).ConnectedComponent →
              (H.induce (fun v => v ∉ U)).ConnectedComponent :=
            Quotient.lift (fun x => (H.induce (fun v => v ∉ U)).connectedComponentMk (iso x))
              (fun _ _ h => SimpleGraph.connectedComponentMk_eq_iff.mpr (h.map iso.toHom))
          let gC : (H.induce (fun v => v ∉ U)).ConnectedComponent →
              (J.induce (fun x => x ∉ W)).ConnectedComponent :=
            Quotient.lift (fun x => (J.induce (fun v => v ∉ W)).connectedComponentMk (iso.symm x))
              (fun _ _ h => SimpleGraph.connectedComponentMk_eq_iff.mpr (h.map iso.symm.toHom))
          have hfg : ∀ c, gC (fC c) = c := by
            intro c; obtain ⟨x, rfl⟩ := Quotient.exists_rep c
            change (J.induce (fun v => v ∉ W)).connectedComponentMk (iso.toEquiv.symm (iso.toEquiv x)) =
              (J.induce (fun v => v ∉ W)).connectedComponentMk x
            exact congrArg _ (iso.toEquiv.symm_apply_apply x)
          have hgf : ∀ c, fC (gC c) = c := by
            intro c; obtain ⟨x, rfl⟩ := Quotient.exists_rep c
            change (H.induce (fun v => v ∉ U)).connectedComponentMk (iso.toEquiv (iso.toEquiv.symm x)) =
              (H.induce (fun v => v ∉ U)).connectedComponentMk x
            exact congrArg _ (iso.toEquiv.apply_symm_apply x)
          have hcard_eq : ∀ c, Fintype.card {x : {a // a ∉ W} // c.supp x} =
              Fintype.card {y : {v // v ∉ U} // (fC c).supp y} := by
            intro c
            exact Fintype.card_congr
              { toFun := fun x => ⟨iso x.1, by
                  have hx : (J.induce (fun a => a ∉ W)).connectedComponentMk x.1 = c := x.2
                  change (H.induce (fun v => v ∉ U)).connectedComponentMk (iso x.1) = fC c
                  have hdef : fC ((J.induce (fun a => a ∉ W)).connectedComponentMk x.1) =
                    (H.induce (fun v => v ∉ U)).connectedComponentMk (iso x.1) := rfl
                  rw [← hdef, hx]⟩
                invFun := fun y => ⟨iso.symm y.1, by
                  have hy : (H.induce (fun v => v ∉ U)).connectedComponentMk y.1 = fC c := y.2
                  change (J.induce (fun a => a ∉ W)).connectedComponentMk (iso.symm y.1) = c
                  have : gC ((H.induce (fun v => v ∉ U)).connectedComponentMk y.1) =
                    (J.induce (fun a => a ∉ W)).connectedComponentMk (iso.symm y.1) := rfl
                  rw [← this, hy, hfg]⟩
                left_inv := fun x => Subtype.ext (iso.toEquiv.symm_apply_apply x.1)
                right_inv := fun y => Subtype.ext (iso.toEquiv.apply_symm_apply y.1) }
          refine Finset.card_bij (fun c _ => fC c) ?_ ?_ ?_
          · intro c hc
            rw [Finset.mem_filter] at hc ⊢
            exact ⟨Finset.mem_univ _, hcard_eq c ▸ hc.2⟩
          · intro c₁ _ c₂ _ h
            have := congrArg gC h; simpa [hfg] using this
          · intro c₂ hc₂
            rw [Finset.mem_filter] at hc₂
            refine ⟨gC c₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hgf c₂⟩
            rw [hcard_eq (gC c₂), hgf c₂]
            exact hc₂.2
        rw [hodd_eq, hWcard]
        exact h_all_le U
      · -- Some `i₀ : Fin d` is NOT in `W`! Then `Sum.inr i₀` is adjacent to ALL other vertices of `J - W`!
        push Not at hall_r
        obtain ⟨i₀, hi₀W⟩ := hall_r
        let JW := J.induce (fun x => x ∉ W)
        have hJW_conn : JW.Connected := by
          have reach_i₀ : ∀ x : {a : V ⊕ Fin d // a ∉ W}, JW.Reachable x ⟨Sum.inr i₀, hi₀W⟩ := by
            intro x
            by_cases hx : x.1 = Sum.inr i₀
            · have : x = ⟨Sum.inr i₀, hi₀W⟩ := Subtype.ext hx
              rw [this]; exact SimpleGraph.Reachable.refl JW _
            · refine SimpleGraph.reachable_of_adj ?_
              rcases x with ⟨(u | i), hxu⟩
              · trivial
              · exact fun h => hx (congrArg Sum.inr h)
          exact ⟨⟨⟨Sum.inr i₀, hi₀W⟩⟩, fun a b => (reach_i₀ a).trans (reach_i₀ b).symm⟩
        -- Since `JW` is connected, it has ONLY ONE connected component!
        have huniq : ∀ c₁ c₂ : JW.ConnectedComponent, c₁ = c₂ := by
          intro c₁ c₂
          obtain ⟨x₁, rfl⟩ := Quotient.exists_rep c₁
          obtain ⟨x₂, rfl⟩ := Quotient.exists_rep c₂
          exact SimpleGraph.connectedComponentMk_eq_iff.mpr (hJW_conn.preconnected x₁ x₂)
        by_cases hWne : W.Nonempty
        · have h1 : oddCompCount J W ≤ 1 := by
            unfold oddCompCount
            simp only []
            have hle_univ := Finset.card_le_univ (Finset.univ.filter (fun c : JW.ConnectedComponent =>
              Odd (Fintype.card {x : {a : V ⊕ Fin d // a ∉ W} // c.supp x})))
            have hcard1 : Fintype.card JW.ConnectedComponent ≤ 1 :=
              Fintype.card_le_one_iff.mpr huniq
            exact hle_univ.trans hcard1
          have hW1 : 1 ≤ W.card := Finset.one_le_card.mpr hWne
          omega
        · have hW0 : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hWne
          subst hW0
          -- `|V ⊕ Fin d| = |V| + d` is EVEN (since `|V| + U₀.card + oddCompCount H U₀` is even and `oddCompCount H U₀ = U₀.card + d`)!
          have hev_sum : Even (Fintype.card (V ⊕ Fin d)) := by
            rw [Fintype.card_sum, Fintype.card_fin]
            have hpar := even_card_add_oddCompCount H U₀
            rcases hpar with ⟨k, hk⟩
            rw [Nat.even_iff]
            omega
          -- Therefore the single component of `JW` has EVEN size, so `oddCompCount J ∅ = 0`!
          have h0 : oddCompCount J ∅ = 0 := by
            unfold oddCompCount
            simp only []
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro c _
            have hall_c : ∀ x : {a : V ⊕ Fin d // a ∉ (∅ : Finset (V ⊕ Fin d))}, c.supp x := by
              intro x; exact huniq _ _
            have hcard_c : Fintype.card {x : {a : V ⊕ Fin d // a ∉ (∅ : Finset (V ⊕ Fin d))} // c.supp x} =
                Fintype.card (V ⊕ Fin d) := by
              exact Fintype.card_congr
                { toFun := fun x => x.1.1
                  invFun := fun a => ⟨⟨a, Finset.notMem_empty a⟩, hall_c _⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
            rw [hcard_c]
            exact Nat.not_odd_iff_even.mpr hev_sum
          omega
    -- By Tutte's Theorem, `J` has a perfect matching `mJ`!
    obtain ⟨mJ, hmJ_inv, hmJ_adj⟩ := (tutte_theorem J).mpr hJ_tutte
    -- Restrict `mJ` to `V`: vertices matched to `Fin d` become unmatched (at most `d` of them!).
    let m : V → V := fun v => match mJ (Sum.inl v) with
      | Sum.inl w => w
      | Sum.inr _ => v
    have hm_match : IsMatching H m := by
      constructor
      · intro v
        dsimp only [m]
        cases h : mJ (Sum.inl v) with
        | inl w =>
          have hw : mJ (Sum.inl w) = Sum.inl v := by rw [← h, hmJ_inv]
          simp [hw]
        | inr i => simp [h]
      · intro v hv
        dsimp only [m] at hv ⊢
        cases h : mJ (Sum.inl v) with
        | inl w =>
          have hadj := hmJ_adj (Sum.inl v)
          rw [h] at hadj
          exact hadj
        | inr i => simp [h] at hv
    -- Count fixed points of `m`: each fixed point `v` maps injectively to `i : Fin d` via `mJ (Sum.inl v) = Sum.inr i`!
    have hfix_le : (Finset.univ.filter (fun v : V => m v = v)).card ≤ d := by
      let fixed := Finset.univ.filter (fun v : V => m v = v)
      have h_is_inr : ∀ v ∈ fixed, ∃ i : Fin d, mJ (Sum.inl v) = Sum.inr i := by
        intro v hv
        have hmv : m v = v := (Finset.mem_filter.mp hv).2
        dsimp only [m] at hmv
        cases h : mJ (Sum.inl v) with
        | inl w =>
          rw [h] at hmv
          dsimp only at hmv
          have hadj : J.Adj (Sum.inl v) (mJ (Sum.inl v)) := hmJ_adj (Sum.inl v)
          rw [h] at hadj
          change H.Adj v w at hadj
          rw [hmv] at hadj
          exact (H.loopless v hadj).elim
        | inr i => exact ⟨i, rfl⟩
      have hle_univ : fixed.card ≤ (Finset.univ : Finset (Fin d)).card := by
        refine Finset.card_le_card_of_injOn (fun v => if hv : v ∈ fixed then (h_is_inr v hv).choose else ⟨0, by omega⟩)
          (fun _ _ => Finset.mem_univ _) ?_
        intro u hu v hv heq
        rw [Finset.mem_coe] at hu hv
        dsimp only at heq
        split_ifs at heq
        have h1 : mJ (Sum.inl u) = mJ (Sum.inl v) := by
          rw [(h_is_inr u hu).choose_spec, (h_is_inr v hv).choose_spec, heq]
        have h2 := congrArg mJ h1
        simp only [hmJ_inv] at h2
        exact Sum.inl.inj h2
      simpa using hle_univ
    refine ⟨m, U₀, Or.inl ⟨hm_match, ?_⟩⟩
    omega

end TutteAndBerge

/-! ## Section 2: Reed's Conjecture for ALL `α(G) ≤ 2` (Rabern 2008 / King 2009) -/

section AlphaTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A matching `m` in `Gᶜ` yields a proper coloring of `G` with `k` colors where
`2 * k = |V| + #{v | m v = v}`. -/
lemma two_mul_chi_le_of_compl_matching {G : SimpleGraph V}
    {m : V → V} (hm : IsMatching Gᶜ m) :
    2 * chi G ≤ Fintype.card V + (Finset.univ.filter (fun v : V => m v = v)).card := by
  classical
  let eV := Fintype.equivFin V
  let rep : V → V := fun v => if (eV v).1 ≤ (eV (m v)).1 then v else m v
  let R : Finset V := Finset.univ.image rep
  have hrep_m : ∀ v : V, rep (m v) = rep v := by
    intro v
    dsimp only [rep]
    rw [hm.1 v]
    by_cases h1 : (eV (m v)).1 ≤ (eV v).1
    · by_cases h2 : (eV v).1 ≤ (eV (m v)).1
      · have heq : m v = v := eV.injective (Fin.ext (le_antisymm h1 h2))
        simp [heq]
      · simp [h1, h2]
    · have h2 : (eV v).1 ≤ (eV (m v)).1 := by omega
      simp [h1, h2]
  have hrep_eq : ∀ u v : V, rep u = rep v → u = v ∨ u = m v := by
    intro u v h
    dsimp only [rep] at h
    split_ifs at h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr (by rw [← h, hm.1])
    · exact Or.inl (by have := congrArg m h; simpa [hm.1] using this)
  -- Color `G` by `v ↦ eR ⟨rep v, ...⟩` using `R.card` colors!
  let eR : {v : V // v ∈ R} ≃ Fin R.card := Fintype.equivFinOfCardEq (Fintype.card_coe R)
  have hcol : G.Colorable R.card := by
    refine ⟨⟨fun v => eR ⟨rep v, Finset.mem_image_of_mem rep (Finset.mem_univ v)⟩, ?_⟩⟩
    intro u v huv heq
    have hrep_uv : rep u = rep v := congrArg Subtype.val (eR.injective heq)
    rcases hrep_eq u v hrep_uv with rfl | rfl
    · exact G.loopless u huv
    · by_cases hmv : m v = v
      · rw [hmv] at huv; exact G.loopless v huv
      · exact (hm.2 v hmv).2 (G.symm huv)
  have hchi_le : chi G ≤ R.card := (chi_le_iff G R.card).mpr hcol
  -- Now prove `2 * R.card = Fintype.card V + |fixed|`!
  let F : Finset V := Finset.univ.filter (fun v : V => m v = v)
  have hF_sub : F ⊆ R := by
    intro v hv
    have hmv : m v = v := (Finset.mem_filter.mp hv).2
    have hrv : rep v = v := by simp [rep, hmv]
    exact hrv ▸ Finset.mem_image_of_mem rep (Finset.mem_univ v)
  have hR_mem : ∀ v : V, v ∈ R ↔ (eV v).1 ≤ (eV (m v)).1 := by
    intro v
    constructor
    · intro hv
      rcases Finset.mem_image.mp hv with ⟨w, _, hw⟩
      dsimp only [rep] at hw
      split_ifs at hw with h
      · subst hw; exact h
      · subst hw; rw [hm.1]; omega
    · intro h
      have hrv : rep v = v := by simp only [rep, h, ↓reduceIte]
      exact hrv ▸ Finset.mem_image_of_mem rep (Finset.mem_univ v)
  have hbij : (R \ F).card = (Finset.univ \ R).card := by
    refine Finset.card_bij (fun v _ => m v) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_sdiff, hR_mem, Finset.mem_filter] at hv
      rw [Finset.mem_sdiff, hR_mem]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hm.1]
      have hne : eV (m v) ≠ eV v := fun h => hv.2 ⟨Finset.mem_univ v, eV.injective h⟩
      have hval : (eV (m v)).1 ≠ (eV v).1 := fun h => hne (Fin.ext h)
      omega
    · intro a _ b _ h
      have := congrArg m h; simpa [hm.1] using this
    · intro v hv
      rw [Finset.mem_sdiff, hR_mem] at hv
      refine ⟨m v, ?_, hm.1 v⟩
      rw [Finset.mem_sdiff, hR_mem, Finset.mem_filter]
      refine ⟨by rw [hm.1]; omega, fun h => ?_⟩
      have hmv : m (m v) = m v := h.2
      rw [hm.1] at hmv
      exact hv.2 (by rw [← hmv])
  have h1 : (R \ F).card + F.card = R.card := Finset.card_sdiff_add_card_eq_card hF_sub
  have h2 : (Finset.univ \ R).card + R.card = Fintype.card V := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R), Finset.card_univ]
  change 2 * chi G ≤ Fintype.card V + F.card
  omega

/-- **Reed's Conjecture for ALL graphs with independence number `α(G) ≤ 2`**
(Rabern 2008 / King 2009):
every finite simple graph `G` with `indepNum G ≤ 2` satisfies `χ(G) ≤ reedBound G`. -/
theorem reed_of_indep_le_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hα : indepNum G ≤ 2) : chi G ≤ reedBound G := by
  classical
  by_cases hempty : IsEmpty V
  · have h0 : chi G = 0 := (chi_eq_zero_iff G).mpr hempty
    omega
  · rw [not_isEmpty_iff] at hempty
    -- Key property of `α(G) ≤ 2`: for every `v`, the non-neighborhood `Gᶜ.neighborFinset v` is a CLIQUE in `G`!
    have hnon_nbhd_clique : ∀ v : V, G.IsClique (Gᶜ.neighborFinset v : Set V) := by
      intro v a ha b hb hab
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj] at ha hb
      by_contra hna
      -- `{v, a, b}` would be an independent set of size `3`, contradicting `α(G) ≤ 2`!
      have hind : G.IsIndepSet (({v, a, b} : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact ha.2
        · exact hb.2
        · exact fun h => ha.2 (G.symm h)
        · exact (hxy rfl).elim
        · exact hna
        · exact fun h => hb.2 (G.symm h)
        · exact fun h => hna (G.symm h)
        · exact (hxy rfl).elim
      have hcard3 : ({v, a, b} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
        simp [ha.1, hb.1]
      have hle := card_le_indepNum hind
      omega
    obtain ⟨m, U, htb⟩ := tutte_berge_formula Gᶜ
    apply le_reedBound_of_two_mul_le
    rcases htb with ⟨hm, hdef⟩ | ⟨hm, hperf⟩
    · -- Tutte–Berge deficiency case: `|fixed| + |U| ≤ r = oddCompCount Gᶜ U`.
      have h2chi := two_mul_chi_le_of_compl_matching hm
      set r := oddCompCount Gᶜ U
      by_cases hr0 : r = 0
      · -- `|fixed| = 0`, `2 * chi G ≤ |V|`. Pick any `v`: `|V| = 1 + deg_G(v) + deg_{Gᶜ}(v) ≤ 1 + Δ + ω`.
        obtain ⟨v⟩ := hempty
        have hdeg_compl : Gᶜ.degree v ≤ cliqueNum G :=
          card_le_cliqueNum (hnon_nbhd_clique v)
        have hsum := G.degree_compl v
        have hdeg := degree_le_maxDeg G v
        omega
      · -- `r ≥ 1`: pick an odd component `c₁` of `Gᶜ - U`, and a vertex `v ∈ c₁`!
        let H := Gᶜ.induce (fun x => x ∉ U)
        let OddC := Finset.univ.filter (fun c : H.ConnectedComponent =>
          Odd (Fintype.card {x : {w : V // w ∉ U} // c.supp x}))
        have hOdd_eq : OddC.card = r := rfl
        have hOdd_ne : OddC.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨c₁, hc₁⟩ := hOdd_ne
        obtain ⟨v', hv'⟩ := Quotient.exists_rep c₁
        -- `A₁ = {w ∈ c₁ | Gᶜ.Adj v' w}` is a clique in `G` (subset of `Gᶜ.neighborFinset v'`).
        let A₁ : Finset V := (Gᶜ.neighborFinset v'.1).filter (fun w => ∃ hw : w ∉ U, c₁.supp ⟨w, hw⟩)
        have hA₁_clique : G.IsClique (A₁ : Set V) :=
          (hnon_nbhd_clique v'.1).subset (by
            intro w hw; exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).1)
        -- Every `Gᶜ`-neighbor of `v'.1` lies in `U ∪ A₁`!
        have hdeg_c_le : Gᶜ.degree v'.1 ≤ U.card + A₁.card := by
          have hsub : Gᶜ.neighborFinset v'.1 ⊆ U ∪ A₁ := by
            intro w hw
            rw [SimpleGraph.mem_neighborFinset] at hw
            by_cases hwU : w ∈ U
            · exact Finset.mem_union_left A₁ hwU
            · apply Finset.mem_union_right U
              refine Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset Gᶜ v'.1 w).mpr hw, hwU, ?_⟩
              rw [← hv']
              exact SimpleGraph.connectedComponentMk_eq_iff.mpr
                (SimpleGraph.reachable_of_adj (show H.Adj ⟨w, hwU⟩ v' from Gᶜ.symm hw))
          calc Gᶜ.degree v'.1 = (Gᶜ.neighborFinset v'.1).card := rfl
            _ ≤ (U ∪ A₁).card := Finset.card_le_card hsub
            _ ≤ U.card + A₁.card := Finset.card_union_le U A₁
        -- Pick one vertex `rep c` from each odd component `c ≠ c₁`:
        -- `A₁ ∪ {rep c | c ∈ OddC.erase c₁}` is a CLIQUE in `G` of size `A₁.card + (r - 1)`!
        have hrep_ex : ∀ c : H.ConnectedComponent, ∃ x : {w : V // w ∉ U}, c.supp x := by
          intro c; obtain ⟨x, hx⟩ := Quotient.exists_rep c; exact ⟨x, hx⟩
        choose rep hrep using hrep_ex
        let B : Finset V := (OddC.erase c₁).image (fun c => (rep c).1)
        have hrep_inj : Set.InjOn (fun c => (rep c).1) (OddC.erase c₁ : Set H.ConnectedComponent) := by
          intro a _ b _ heq
          have hsub : rep a = rep b := Subtype.ext heq
          rw [← hrep a, hsub, hrep b]
        have hB_card : B.card = r - 1 := by
          rw [Finset.card_image_of_injOn hrep_inj, Finset.card_erase_of_mem hc₁]
          rfl
        have hdisj_AB : Disjoint A₁ B := by
          rw [Finset.disjoint_left]
          intro w hwA hwB
          rcases Finset.mem_image.mp hwB with ⟨c, hc, rfl⟩
          have hwA' := (Finset.mem_filter.mp hwA).2
          have h1 : H.connectedComponentMk (rep c) = c₁ := hwA'.2
          have h2 : H.connectedComponentMk (rep c) = c := hrep c
          exact (Finset.mem_erase.mp hc).1 (h2.symm.trans h1)
        have hAB_clique : G.IsClique ((A₁ ∪ B : Finset V) : Set V) := by
          -- Helper: vertices in DIFFERENT components of `H = Gᶜ - U` are ADJACENT in `G`!
          have hadj_diff_comp : ∀ (x y : {w : V // w ∉ U}),
              H.connectedComponentMk x ≠ H.connectedComponentMk y → G.Adj x.1 y.1 := by
            intro x y hne
            have hxy_ne : x.1 ≠ y.1 := fun h => hne (congrArg H.connectedComponentMk (Subtype.ext h))
            by_contra hna
            exact hne (SimpleGraph.connectedComponentMk_eq_iff.mpr
              (SimpleGraph.reachable_of_adj (show H.Adj x y from ⟨hxy_ne, hna⟩)))
          intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_union] at ha hb
          rcases ha with haA | haB <;> rcases hb with hbA | hbB
          · exact hA₁_clique haA hbA hab
          · rcases Finset.mem_image.mp hbB with ⟨c, hc, rfl⟩
            obtain ⟨haU, hac₁⟩ := (Finset.mem_filter.mp haA).2
            exact hadj_diff_comp ⟨a, haU⟩ (rep c) (by rw [hac₁, hrep c]; exact (Finset.mem_erase.mp hc).1.symm)
          · rcases Finset.mem_image.mp haB with ⟨c, hc, rfl⟩
            obtain ⟨hbU, hbc₁⟩ := (Finset.mem_filter.mp hbA).2
            exact hadj_diff_comp (rep c) ⟨b, hbU⟩ (by rw [hrep c, hbc₁]; exact (Finset.mem_erase.mp hc).1)
          · rcases Finset.mem_image.mp haB with ⟨ca, hca, rfl⟩
            rcases Finset.mem_image.mp hbB with ⟨cb, hcb, rfl⟩
            have hne_c : ca ≠ cb := fun h => hab (by rw [h])
            exact hadj_diff_comp (rep ca) (rep cb) (by rw [hrep ca, hrep cb]; exact hne_c)
        have hcl_ge : A₁.card + (r - 1) ≤ cliqueNum G := by
          have h1 := card_le_cliqueNum hAB_clique
          rw [Finset.card_union_of_disjoint hdisj_AB, hB_card] at h1
          exact h1
        have hsum := G.degree_compl v'.1
        have hdeg := degree_le_maxDeg G v'.1
        omega
    · -- Perfect matching case (`|fixed| = 0`): `2 * chi G ≤ |V| ≤ 1 + Δ + ω`.
      have h2chi := two_mul_chi_le_of_compl_matching hm
      have hfix0 : (Finset.univ.filter (fun v : V => m v = v)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun v _ => hperf v
      obtain ⟨v⟩ := hempty
      have hdeg_compl : Gᶜ.degree v ≤ cliqueNum G := card_le_cliqueNum (hnon_nbhd_clique v)
      have hsum := G.degree_compl v
      have hdeg := degree_le_maxDeg G v
      omega

end AlphaTwo

/-! ## Section 3: Vizing's Edge-Coloring Theorem and Reed's Bound for Line Graphs -/

section VizingAndLineGraphs

variable {W : Type*}

/-- Predicate that an unordered pair `e : Sym2 W` is an edge of `H`. -/
def SimpleGraph.IsEdge (H : SimpleGraph W) (e : Sym2 W) : Prop :=
  Sym2.lift ⟨H.Adj, fun u v => propext (H.adj_comm u v)⟩ e

@[simp] lemma SimpleGraph.isEdge_mk (H : SimpleGraph W) (u v : W) :
    H.IsEdge s(u, v) ↔ H.Adj u v := Iff.rfl

instance SimpleGraph.decidableIsEdge (H : SimpleGraph W) [DecidableRel H.Adj] :
    DecidablePred H.IsEdge := fun e =>
  decidable_of_iff (Sym2.lift ⟨fun u v => decide (H.Adj u v),
    fun u v => by simp [H.adj_comm]⟩ e = true) (by
      induction e using Sym2.ind with
      | _ u v => simp [SimpleGraph.IsEdge])

/-- The line graph `L(H)` whose vertices are edges of `H`, adjacent iff distinct and sharing an endpoint. -/
def SimpleGraph.lineGraph (H : SimpleGraph W) : SimpleGraph {e : Sym2 W // H.IsEdge e} where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ ∃ v : W, v ∈ e₁.1 ∧ v ∈ e₂.1
  symm := by
    rintro e₁ e₂ ⟨hne, v, h1, h2⟩
    exact ⟨hne.symm, v, h2, h1⟩
  loopless := fun e h => h.1 rfl

instance SimpleGraph.lineGraphDecidableRel [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    DecidableRel H.lineGraph.Adj :=
  fun e₁ e₂ => inferInstanceAs (Decidable (e₁ ≠ e₂ ∧ ∃ v : W, v ∈ e₁.1 ∧ v ∈ e₂.1))

/-- Proper `k`-edge-coloring of a simple graph `H`. -/
structure EdgeColoring (H : SimpleGraph W) (k : ℕ) where
  col : W → W → Option (Fin k)
  symm : ∀ u v : W, col u v = col v u
  isSome_iff : ∀ u v : W, (col u v).isSome ↔ H.Adj u v
  proper : ∀ u v₁ v₂ : W, ∀ c : Fin k, col u v₁ = some c → col u v₂ = some c → v₁ = v₂

/-- Deleting one edge `{a, b}` from `H`. -/
def deleteEdge (H : SimpleGraph W) (a b : W) : SimpleGraph W where
  Adj u v := H.Adj u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))
  symm := by
    rintro u v ⟨h, hne⟩
    refine ⟨H.symm h, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hne (Or.inr ⟨rfl, rfl⟩)
    · exact hne (Or.inl ⟨rfl, rfl⟩)
  loopless := fun v h => H.loopless v h.1

/-- Color `c` is missing (unused) at vertex `u` under edge-coloring `ec`. -/
def EdgeColoring.Missing {H : SimpleGraph W} {k : ℕ} (ec : EdgeColoring H k) (u : W) (c : Fin k) : Prop :=
  ∀ w : W, ec.col u w ≠ some c

lemma EdgeColoring.exists_missing [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {k : ℕ}
    (ec : EdgeColoring H k) {u : W} (hdeg : H.degree u < k) :
    ∃ c : Fin k, ec.Missing u c := by
  classical
  let used : Finset (Fin k) :=
    (H.neighborFinset u).attach.image (fun w =>
      (ec.col u w.1).get ((ec.isSome_iff u w.1).mpr ((H.mem_neighborFinset u w.1).mp w.2)))
  have hlt : used.card < Fintype.card (Fin k) := by
    rw [Fintype.card_fin]
    calc used.card ≤ (H.neighborFinset u).attach.card := Finset.card_image_le
      _ = H.degree u := Finset.card_attach
      _ < k := hdeg
  have hex : ∃ c : Fin k, c ∉ used := by
    by_contra hall; push Not at hall
    have := Finset.card_le_card (show Finset.univ ⊆ used from fun x _ => hall x)
    rw [Finset.card_univ] at this; omega
  obtain ⟨c, hc⟩ := hex
  refine ⟨c, fun w hw => hc ?_⟩
  have hadj : H.Adj u w := (ec.isSome_iff u w).mp (by simp [hw])
  have hw_mem : w ∈ H.neighborFinset u := (H.mem_neighborFinset u w).mpr hadj
  rw [Finset.mem_image]
  refine ⟨⟨w, hw_mem⟩, Finset.mem_attach _ _, ?_⟩
  simp [hw]

/-- The `{α, β}`-bicolored subgraph of an edge-coloring `ec`. -/
def EdgeColoring.kempeGraph {H : SimpleGraph W} {k : ℕ}
    (ec : EdgeColoring H k) (α β : Fin k) : SimpleGraph W where
  Adj u v := ec.col u v = some α ∨ ec.col u v = some β
  symm := by intro u v h; rw [ec.symm]; exact h
  loopless := by
    intro u h
    have his : (ec.col u u).isSome := by rcases h with h | h <;> simp [h]
    exact H.loopless u ((ec.isSome_iff u u).mp his)

lemma EdgeColoring.kempeGraph_degree_le_two [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {k : ℕ} (ec : EdgeColoring H k) (α β : Fin k)
    [DecidableRel (ec.kempeGraph α β).Adj] (u : W) :
    (ec.kempeGraph α β).degree u ≤ 2 := by
  classical
  let A := Finset.univ.filter (fun w => ec.col u w = some α)
  let B := Finset.univ.filter (fun w => ec.col u w = some β)
  have hA : A.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
    ec.proper u a b α (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hB : B.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
    ec.proper u a b β (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hsub : (ec.kempeGraph α β).neighborFinset u ⊆ A ∪ B := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rw [Finset.mem_union]
    rcases hw with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)
  calc (ec.kempeGraph α β).degree u ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ ≤ 2 := by omega

lemma EdgeColoring.kempeGraph_degree_le_one_of_missing [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {k : ℕ} (ec : EdgeColoring H k) {α β : Fin k}
    [DecidableRel (ec.kempeGraph α β).Adj] {u : W}
    (hmiss : ec.Missing u α ∨ ec.Missing u β) :
    (ec.kempeGraph α β).degree u ≤ 1 := by
  unfold SimpleGraph.degree
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  rw [SimpleGraph.mem_neighborFinset] at ha hb
  rcases hmiss with hm | hm
  · have ha' : ec.col u a = some β := ha.resolve_left (hm a)
    have hb' : ec.col u b = some β := hb.resolve_left (hm b)
    exact ec.proper u a b β ha' hb'
  · have ha' : ec.col u a = some α := ha.resolve_right (hm a)
    have hb' : ec.col u b = some α := hb.resolve_right (hm b)
    exact ec.proper u a b α ha' hb'

/-- Flip colors `α ↔ β` on a connected component of `ec.kempeGraph α β`. -/
noncomputable def EdgeColoring.kempeSwap [DecidableEq W]
    {H : SimpleGraph W} {k : ℕ} (ec : EdgeColoring H k) (α β : Fin k) (v₀ : W) :
    EdgeColoring H k := by
  classical
  let K := ec.kempeGraph α β
  let inComp : W → Prop := fun u => K.Reachable v₀ u
  let swapC : Fin k → Fin k := fun c => if c = α then β else if c = β then α else c
  have hswap_inj : Function.Injective swapC := by
    intro a b h
    dsimp only [swapC] at h
    split_ifs at h <;> simp_all
  refine
    { col := fun u v =>
        if inComp u ∧ inComp v then (ec.col u v).map swapC else ec.col u v
      symm := fun u v => by
        by_cases hu : inComp u <;> by_cases hv : inComp v <;> simp [hu, hv, ec.symm]
      isSome_iff := fun u v => by
        by_cases h : inComp u ∧ inComp v
        · simp [h, ec.isSome_iff]
        · simp [h, ec.isSome_iff]
      proper := fun u v₁ v₂ c h1 h2 => ?_ }
  -- Helper: if `ec.col u v = some α` or `some β`, then `inComp u ↔ inComp v`!
  have hcomp_iff : ∀ u v : W, (ec.col u v = some α ∨ ec.col u v = some β) → (inComp u ↔ inComp v) :=
    fun u v hadj =>
      ⟨fun hu => hu.trans (SimpleGraph.reachable_of_adj (G := K) hadj),
       fun hv => hv.trans (SimpleGraph.reachable_of_adj (G := K) (K.symm hadj))⟩
  -- Compute actual original color from the swapped coloring:
  have horig : ∀ u v : W,
      (if inComp u ∧ inComp v then (ec.col u v).map swapC else ec.col u v) = some c →
      ec.col u v = some (if inComp u then swapC c else c) := by
    intro u v h
    have hswap_inv : ∀ x : Fin k, swapC (swapC x) = x := by
      intro x; dsimp only [swapC]; split_ifs <;> simp_all
    by_cases hu : inComp u
    · by_cases hv : inComp v
      · simp only [hu, hv, and_self, ↓reduceIte] at h ⊢
        cases hcol : ec.col u v with
        | none => simp [hcol] at h
        | some d =>
          simp only [hcol, Option.map_some, Option.some.injEq] at h
          rw [← h, hswap_inv]
      · simp only [hu, hv, and_false, ↓reduceIte] at h ⊢
        -- Since `inComp u` and `¬ inComp v`, `ec.col u v` CANNOT be `some α` or `some β`!
        have hna : c ≠ α := fun hc => hv ((hcomp_iff u v (Or.inl (hc ▸ h))).mp hu)
        have hnb : c ≠ β := fun hc => hv ((hcomp_iff u v (Or.inr (hc ▸ h))).mp hu)
        simpa [swapC, hna, hnb] using h
    · simp only [hu, false_and, ↓reduceIte] at h ⊢
      exact h
  exact ec.proper u v₁ v₂ _ (horig u v₁ h1) (horig u v₂ h2)

/-- Vizing fan (stored head = newest vertex `y_m`, tail ending at uncolored neighbor `y₀`). -/
def IsVizingFan {H : SimpleGraph W} {k : ℕ} (x y₀ : W)
    (ec : EdgeColoring (deleteEdge H x y₀) k) : List W → Prop
  | [] => False
  | [y] => y = y₀
  | a :: b :: rest =>
      H.Adj x a ∧ a ∉ (b :: rest) ∧
      (∃ c : Fin k, ec.col x a = some c ∧ ec.Missing b c) ∧
      IsVizingFan x y₀ ec (b :: rest)

/-- **Misra–Gries / Vizing Fan Extension Lemma**:
If `H' = H - {x, y₀}` has a `(Δ(H) + 1)`-edge-coloring, then `H` also has a `(Δ(H) + 1)`-edge-coloring! -/
lemma edgeColoring_insert_edge [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {k : ℕ}
    (hk : maxDeg H + 1 ≤ k) {x y₀ : W} (hxy₀ : H.Adj x y₀)
    (ec₀ : EdgeColoring (deleteEdge H x y₀) k) :
    Nonempty (EdgeColoring H k) := by
  classical
  have hshift : ∀ (F : List W) (ec : EdgeColoring (deleteEdge H x y₀) k)
      (a : W) (β : Fin k),
      IsVizingFan x y₀ ec (a :: F) → ec.Missing x β → ec.Missing a β →
      Nonempty (EdgeColoring H k) := by
    intro F
    induction F with
    | nil =>
      intro ec a β hfan hmx hma
      have hay : a = y₀ := hfan
      have hmy₀ : ec.Missing y₀ β := hay ▸ hma
      -- Directly color edge `(x, y₀)` with `β`!
      refine ⟨{
        col := fun u v =>
          if (u = x ∧ v = y₀) ∨ (u = y₀ ∧ v = x) then some β else ec.col u v
        symm := fun u v => by
          by_cases h : (u = x ∧ v = y₀) ∨ (u = y₀ ∧ v = x)
          · have h' : (v = x ∧ u = y₀) ∨ (v = y₀ ∧ u = x) := by tauto
            simp [h, h']
          · have h' : ¬ ((v = x ∧ u = y₀) ∨ (v = y₀ ∧ u = x)) := by tauto
            simp [h, h', ec.symm]
        isSome_iff := fun u v => by
          by_cases h : (u = x ∧ v = y₀) ∨ (u = y₀ ∧ v = x)
          · simp only [h, ↓reduceIte, Option.isSome_some, true_iff]
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hxy₀
            · exact H.symm hxy₀
          · simp only [h, ↓reduceIte, ec.isSome_iff]
            exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, h⟩⟩
        proper := fun u v₁ v₂ c h1 h2 => by
          by_cases hc1 : (u = x ∧ v₁ = y₀) ∨ (u = y₀ ∧ v₁ = x) <;>
          by_cases hc2 : (u = x ∧ v₂ = y₀) ∨ (u = y₀ ∧ v₂ = x)
          · rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc2 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
            · rfl
            · exact (H.ne_of_adj hxy₀ h3).elim
            · exact (H.ne_of_adj hxy₀ h3.symm).elim
            · rfl
          · simp only [hc1, hc2, ↓reduceIte, Option.some.injEq] at h1 h2
            subst h1
            rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hmx v₂ h2).elim
            · exact (hmy₀ v₂ h2).elim
          · simp only [hc1, hc2, ↓reduceIte, Option.some.injEq] at h1 h2
            subst h2
            rcases hc2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hmx v₁ h1).elim
            · exact (hmy₀ v₁ h1).elim
          · simp only [hc1, hc2, ↓reduceIte] at h1 h2
            exact ec.proper u v₁ v₂ c h1 h2 }⟩
    | cons b rest ih =>
      intro ec a β hfan hmx hma
      rcases hfan with ⟨hxa, ha_not, ⟨γ, hcol_xa, hmb_γ⟩, hfan_rest⟩
      have ha_ne_y₀ : a ≠ y₀ := by
        intro heq
        have h1 : (ec.col x a).isSome := by simp [hcol_xa]
        rw [ec.isSome_iff] at h1
        exact h1.2 (Or.inl ⟨rfl, heq⟩)
      have hne_ab : a ≠ b := fun h => ha_not (h ▸ List.mem_cons_self)
      let ec' : EdgeColoring (deleteEdge H x y₀) k :=
        { col := fun u v =>
            if (u = x ∧ v = a) ∨ (u = a ∧ v = x) then some β else ec.col u v
          symm := fun u v => by
            by_cases h : (u = x ∧ v = a) ∨ (u = a ∧ v = x)
            · have h' : (v = x ∧ u = a) ∨ (v = a ∧ u = x) := by tauto
              simp [h, h']
            · have h' : ¬ ((v = x ∧ u = a) ∨ (v = a ∧ u = x)) := by tauto
              simp [h, h', ec.symm]
          isSome_iff := fun u v => by
            by_cases h : (u = x ∧ v = a) ∨ (u = a ∧ v = x)
            · simp only [h, ↓reduceIte, Option.isSome_some, true_iff]
              rcases h with ⟨hux, hva⟩ | ⟨hua, hvx⟩
              · rw [hux, hva]
                exact ⟨hxa, fun h2 => by
                  rcases h2 with ⟨_, h⟩ | ⟨h, _⟩
                  · exact ha_ne_y₀ h
                  · exact H.ne_of_adj hxy₀ h⟩
              · rw [hua, hvx]
                exact ⟨H.symm hxa, fun h2 => by
                  rcases h2 with ⟨h, _⟩ | ⟨h, _⟩
                  · exact (H.ne_of_adj hxa).symm h
                  · exact ha_ne_y₀ h⟩
            · simp only [h, ↓reduceIte, ec.isSome_iff]
          proper := fun u v₁ v₂ c h1 h2 => by
            by_cases hc1 : (u = x ∧ v₁ = a) ∨ (u = a ∧ v₁ = x) <;>
            by_cases hc2 : (u = x ∧ v₂ = a) ∨ (u = a ∧ v₂ = x)
            · rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc2 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
              · rfl
              · exact (H.ne_of_adj hxa h3).elim
              · exact (H.ne_of_adj hxa h3.symm).elim
              · rfl
            · simp only [hc1, hc2, ↓reduceIte, Option.some.injEq] at h1 h2
              subst h1
              rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (hmx v₂ h2).elim
              · exact (hma v₂ h2).elim
            · simp only [hc1, hc2, ↓reduceIte, Option.some.injEq] at h1 h2
              subst h2
              rcases hc2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (hmx v₁ h1).elim
              · exact (hma v₁ h1).elim
            · simp only [hc1, hc2, ↓reduceIte] at h1 h2
              exact ec.proper u v₁ v₂ c h1 h2 }
      have hfan_ec' : ∀ L : List W, a ∉ L → IsVizingFan x y₀ ec L → IsVizingFan x y₀ ec' L := by
        intro L
        induction L with
        | nil => intro _ h; exact h
        | cons u L' ihL =>
          cases L' with
          | nil => intro _ h; exact h
          | cons v L'' =>
            intro haL hF
            rcases hF with ⟨hxu, hu_not, ⟨c, hcol_xu, hmv_c⟩, hrest⟩
            have hua : u ≠ a := fun h => haL (h ▸ List.mem_cons_self)
            have hva : v ≠ a := fun h => haL (List.mem_cons_of_mem u (h ▸ List.mem_cons_self))
            have hcol' : ec'.col x u = some c := by
              dsimp only [ec']
              split_ifs with h
              · exfalso; rcases h with ⟨_, h⟩ | ⟨h, _⟩
                · exact hua h
                · exact H.ne_of_adj hxa h
              · exact hcol_xu
            have hmv' : ec'.Missing v c := by
              intro w hw
              dsimp only [ec'] at hw
              split_ifs at hw with h
              · rcases h with ⟨_, _⟩ | ⟨hva', _⟩
                · exact hmx u (Option.some.inj hw ▸ hcol_xu)
                · exact hva hva'
              · exact hmv_c w hw
            exact ⟨hxu, hu_not, ⟨c, hcol', hmv'⟩,
              ihL (fun h => haL (List.mem_cons_of_mem u h)) hrest⟩
      have hmx_γ : ec'.Missing x γ := by
        intro w hw
        dsimp only [ec'] at hw
        split_ifs at hw with h
        · exact hmx a (Option.some.inj hw ▸ hcol_xa)
        · have hwa : w = a := ec.proper x w a γ hw hcol_xa
          exact h (Or.inl ⟨rfl, hwa⟩)
      have hmb_γ' : ec'.Missing b γ := by
        intro w hw
        dsimp only [ec'] at hw
        split_ifs at hw with h
        · rcases h with ⟨_, _⟩ | ⟨hba, _⟩
          · exact hmx a (Option.some.inj hw ▸ hcol_xa)
          · exact hne_ab hba.symm
        · exact hmb_γ w hw
      exact ih ec' b γ (hfan_ec' (b :: rest) ha_not hfan_rest) hmx_γ hmb_γ'
  -- Now construct a MAXIMAL fan `F` for `ec₀` by strong induction on `Fintype.card W - F.length`!
  have hmax_fan : ∀ (fuel : ℕ) (a : W) (F : List W),
      IsVizingFan x y₀ ec₀ (a :: F) → Fintype.card W - (a :: F).length ≤ fuel →
      Nonempty (EdgeColoring H k) := by
    intro fuel
    induction fuel with
    | zero =>
      -- `a :: F` already contains all vertices (impossible since `x ∉ a :: F`, handled uniformly below!).
      intro a F hfan hfuel
      have hnodup : ∀ L : List W, IsVizingFan x y₀ ec₀ L → L.Nodup := by
        intro L
        induction L with
        | nil => intro h; exact h.elim
        | cons u L' ih =>
          cases L' with
          | nil => intro _; exact List.nodup_singleton u
          | cons v L'' =>
            intro hF; exact List.nodup_cons.mpr ⟨hF.2.1, ih hF.2.2.2⟩
      have hx_not_F : ∀ L : List W, IsVizingFan x y₀ ec₀ L → x ∉ L := by
        intro L
        induction L with
        | nil => intro h; exact h.elim
        | cons u L' ih =>
          cases L' with
          | nil => intro h; rw [h]; simp [H.ne_of_adj hxy₀]
          | cons v L'' =>
            intro hF hx_mem
            rcases List.mem_cons.mp hx_mem with rfl | hx_mem
            · exact H.loopless x hF.1
            · exact ih hF.2.2.2 hx_mem
      have hlen_lt : (a :: F).length < Fintype.card W := by
        have hsub : (a :: F).toFinset ⊆ Finset.univ.erase x := by
          intro u hu
          rw [Finset.mem_erase]
          exact ⟨fun h => hx_not_F (a :: F) hfan (h ▸ List.mem_toFinset.mp hu), Finset.mem_univ u⟩
        have h1 := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup (hnodup (a :: F) hfan),
          Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at h1
        have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨x⟩
        omega
      omega
    | succ fuel ih =>
      intro a F hfan hfuel
      -- Every vertex has degree `< k` in `deleteEdge H x y₀`!
      have hdeg_lt : ∀ v : W, (deleteEdge H x y₀).degree v < k := by
        intro v
        have hle : (deleteEdge H x y₀).degree v ≤ H.degree v :=
          SimpleGraph.degree_le_of_le (G := deleteEdge H x y₀) (H := H) (fun _ _ h => h.1) v
        have hmax := degree_le_maxDeg H v
        omega
      obtain ⟨β, hm_a_β⟩ := ec₀.exists_missing (hdeg_lt a)
      -- Case 1: `β` is missing at `x`! Shift the fan immediately!
      by_cases hmx_β : ec₀.Missing x β
      · exact hshift F ec₀ a β hfan hmx_β hm_a_β
      · -- Case 2: some neighbor `y'` of `x` has `ec₀.col x y' = some β`.
        unfold EdgeColoring.Missing at hmx_β
        push Not at hmx_β
        obtain ⟨y', hy'_col⟩ := hmx_β
        have hxy' : H.Adj x y' := ((ec₀.isSome_iff x y').mp (by simp [hy'_col])).1
        by_cases hy'_in : y' ∈ (a :: F)
        · -- `y'` is ALREADY in `a :: F`! Find the prefix of `a :: F` ending at `y'`:
          -- Actually, `y' ≠ a` (since `β` is missing at `a`!), so `y' ∈ F`!
          have hy'_ne_a : y' ≠ a := fun h => hm_a_β x (by rw [ec₀.symm, ← h]; exact hy'_col)
          have hy'_F : y' ∈ F := (List.mem_cons.mp hy'_in).resolve_left hy'_ne_a
          -- Split `a :: F` right BEFORE `y'`: there exists `b` immediately after `y'` in the fan?
          -- Careful: our fan is stored as `[y_m, y_{m-1}, ..., y_j, y_{j-1}, ..., y_0]`!
          -- So `y' = y_j` appears in `a :: F`, and the element RIGHT AFTER `y'` in the list `a :: F` is `y_{j-1}`,
          -- which satisfies `ec₀.Missing y_{j-1} β` AND `IsVizingFan x y₀ ec₀ (y_{j-1} :: tail)`!!
          have hex_b : ∀ L : List W, IsVizingFan x y₀ ec₀ L → y' ∈ L →
              ∃ (b : W) (tail : List W),
                (y' :: b :: tail) <:+ L ∧
                IsVizingFan x y₀ ec₀ (b :: tail) ∧ ec₀.Missing b β ∧
                (∀ w ∈ (b :: tail), ec₀.col x w ≠ some β) ∧
                (∀ w ∈ (b :: tail), w ∈ L) := by
            have hy'_ne_y₀ : y' ≠ y₀ := by
              intro h; subst h
              have := (ec₀.isSome_iff x y').mp (by simp [hy'_col])
              exact this.2 (Or.inl ⟨rfl, rfl⟩)
            intro L hFL hy'L
            induction L with
            | nil => exact hFL.elim
            | cons u L' ihL =>
              cases L' with
              | nil =>
                have hu : u = y₀ := hFL
                rw [List.mem_singleton] at hy'L
                exact (hy'_ne_y₀ (hy'L.trans hu)).elim
              | cons v L'' =>
                rcases hFL with ⟨_, hu_not, ⟨c, hcol_xu, hmv_c⟩, hFrest⟩
                by_cases huy' : u = y'
                · subst huy'
                  have hcβ : c = β := Option.some.inj (hcol_xu.symm.trans hy'_col)
                  subst hcβ
                  refine ⟨v, L'', List.suffix_rfl, hFrest, hmv_c, ?_, fun w hw => List.mem_cons_of_mem u hw⟩
                  intro w hw hcol_w
                  have hwy : w = u := ec₀.proper x w u c hcol_w hy'_col
                  exact hu_not (hwy ▸ hw)
                · obtain ⟨b, tail, hsuf, h1, h2, h3, h4⟩ :=
                    ihL hFrest ((List.mem_cons.mp hy'L).resolve_left (Ne.symm huy'))
                  exact ⟨b, tail, hsuf.trans (List.suffix_cons u _), h1, h2, h3,
                    fun w hw => List.mem_cons_of_mem u (h4 w hw)⟩
          obtain ⟨b, tail, hsuf_F, hF_b, hmb_β, hnoβ_tail, htail_sub⟩ := hex_b F (by
            cases F with
            | nil => exact (List.not_mem_nil hy'_F).elim
            | cons v L'' => exact hfan.2.2.2) hy'_F
          have hsuf_aF : (y' :: b :: tail) <:+ (a :: F) := hsuf_F.trans (List.suffix_cons a F)
          have ha_not_F : a ∉ F := by
            cases F with
            | nil => exact List.not_mem_nil
            | cons v L'' => exact hfan.2.1
          have hab_ne : a ≠ b := fun h => ha_not_F (htail_sub b List.mem_cons_self |> (h ▸ ·))
          -- Pick a missing color `α` at `x`!
          obtain ⟨α, hmx_α⟩ := ec₀.exists_missing (hdeg_lt x)
          have hα_ne_β : α ≠ β := fun h => hmx_α y' (h ▸ hy'_col)
          -- Look at the `(α, β)`-Kempe graph `K = ec₀.kempeGraph α β`:
          -- `x`, `a`, and `b` are THREE DISTINCT vertices of degree `≤ 1` in `K`!
          let K := ec₀.kempeGraph α β
          have hx_ne_a : x ≠ a := by
            cases F with
            | nil =>
              have hay : a = y₀ := hfan
              rw [hay]; exact H.ne_of_adj hxy₀
            | cons _ _ => exact H.ne_of_adj hfan.1
          have hx_ne_b : x ≠ b := by
            have hbF : b ∈ F := htail_sub b List.mem_cons_self
            have hnb : ∀ L : List W, IsVizingFan x y₀ ec₀ L → x ∉ L := by
              intro L; induction L with
              | nil => intro h; exact h.elim
              | cons u L' ihL =>
                cases L' with
                | nil => intro h; rw [h]; simp [H.ne_of_adj hxy₀]
                | cons v L'' =>
                  intro hF hm; rcases List.mem_cons.mp hm with rfl | hm
                  · exact H.loopless x hF.1
                  · exact ihL hF.2.2.2 hm
            intro h; exact hnb (a :: F) hfan (List.mem_cons_of_mem a (h ▸ hbF))
          -- By `card_deg_le_one_le_two_of_connected_maxDeg_le_two`, the component of `x` in `K`
          -- CANNOT contain BOTH `a` and `b`!
          have hnot_both : ¬ K.Reachable x a ∨ ¬ K.Reachable x b := by
            by_contra hboth
            push Not at hboth
            obtain ⟨hxa_r, hxb_r⟩ := hboth
            let cx := K.connectedComponentMk x
            let Gc := cx.toSimpleGraph
            have hGc_Δ : maxDeg Gc ≤ 2 := by
              rw [maxDeg_le_iff]
              intro u
              exact (K.degree_induce_le cx.supp u).trans (ec₀.kempeGraph_degree_le_two α β u.1)
            have hle2 := card_deg_le_one_le_two_of_connected_maxDeg_le_two
              (Fintype.card {v : W // cx.supp v}) Gc rfl cx.connected hGc_Δ
            let ux : {v : W // cx.supp v} := ⟨x, rfl⟩
            let ua : {v : W // cx.supp v} := ⟨a, SimpleGraph.connectedComponentMk_eq_iff.mpr hxa_r.symm⟩
            let ub : {v : W // cx.supp v} := ⟨b, SimpleGraph.connectedComponentMk_eq_iff.mpr hxb_r.symm⟩
            have hsub : ({ux, ua, ub} : Finset {v : W // cx.supp v}) ⊆
                Finset.univ.filter (fun v => Gc.degree v ≤ 1) := by
              intro v hv
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ v, ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl
              · exact (K.degree_induce_le cx.supp ux).trans
                  (ec₀.kempeGraph_degree_le_one_of_missing (Or.inl hmx_α))
              · exact (K.degree_induce_le cx.supp ua).trans
                  (ec₀.kempeGraph_degree_le_one_of_missing (Or.inr hm_a_β))
              · exact (K.degree_induce_le cx.supp ub).trans
                  (ec₀.kempeGraph_degree_le_one_of_missing (Or.inr hmb_β))
            have hcard3 : ({ux, ua, ub} : Finset {v : W // cx.supp v}).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair (fun h => hab_ne (congrArg Subtype.val h))]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hx_ne_a (congrArg Subtype.val h), fun h => hx_ne_b (congrArg Subtype.val h)⟩
            have := Finset.card_le_card hsub
            omega
          -- Helper: flipping `K`-component of `z` (when `¬ K.Reachable z x`) preserves `Missing x α`,
          -- makes `Missing z α`, and preserves `IsVizingFan x y₀` on any fan `L` whose consecutive edges avoid `β` (or whose `β`-edge's `b`-endpoint is NOT in `comp(z)`)!
          have hswap_props : ∀ (z : W), ¬ K.Reachable x z → ec₀.Missing z β →
              let ec₁ := ec₀.kempeSwap α β z
              ec₁.Missing x α ∧ ec₁.Missing z α ∧
              (∀ w : W, ec₁.col x w = ec₀.col x w) ∧
              (∀ w : W, ∀ c : Fin k, c ≠ α → c ≠ β → (ec₀.Missing w c → ec₁.Missing w c)) ∧
              (∀ w : W, ¬ K.Reachable z w → ∀ c : Fin k, ec₀.Missing w c → ec₁.Missing w c) := by
            intro z hxz_nr hmz_β
            dsimp only
            let ec₁ := ec₀.kempeSwap α β z
            have hzx_nr : ¬ (ec₀.kempeGraph α β).Reachable z x := fun h => hxz_nr h.symm
            have hcol_x : ∀ w : W, ec₁.col x w = ec₀.col x w := by
              intro w
              dsimp only [ec₁, EdgeColoring.kempeSwap]
              simp only [hzx_nr, false_and, ↓reduceIte]
            refine ⟨?_, ?_, hcol_x, ?_, ?_⟩
            · intro w hw; rw [hcol_x w] at hw; exact hmx_α w hw
            · intro w hw
              dsimp only [ec₁, EdgeColoring.kempeSwap] at hw
              by_cases hwz : (ec₀.kempeGraph α β).Reachable z w
              · split_ifs at hw with hcond
                · cases h : ec₀.col z w with
                  | none => simp [h] at hw
                  | some d =>
                    simp only [h, Option.map_some, Option.some.injEq] at hw
                    split_ifs at hw with hdα hdβ
                    · exact hα_ne_β hw.symm
                    · exact hmz_β w (hdβ ▸ h)
                    · exact hdα hw
                · exact (hcond ⟨SimpleGraph.Reachable.refl _ z, hwz⟩).elim
              · split_ifs at hw with hcond
                · exact hwz hcond.2
                · exact hwz (SimpleGraph.reachable_of_adj (G := ec₀.kempeGraph α β) (Or.inl hw))
            · intro w c hcα hcβ hmw u hu
              dsimp only [ec₁, EdgeColoring.kempeSwap] at hu
              split_ifs at hu with hr
              · cases h : ec₀.col w u with
                | none => simp [h] at hu
                | some d =>
                  simp only [h, Option.map_some, Option.some.injEq] at hu
                  split_ifs at hu with hdα hdβ
                  · exact hcβ hu.symm
                  · exact hcα hu.symm
                  · exact hmw u (hu ▸ h)
              · exact hmw u hu
            · intro w hzw c hmw u hu
              dsimp only [ec₁, EdgeColoring.kempeSwap] at hu
              have hzw' : ¬ (ec₀.kempeGraph α β).Reachable z w := hzw
              simp only [hzw', false_and, ↓reduceIte] at hu
              exact hmw u hu
          -- Now handle the two cases of `hnot_both`:
          rcases hnot_both with hxa_nr | hxb_nr
          · -- Subcase A: `¬ K.Reachable x a`!
            -- Wait: could `K.Reachable a b`?
            -- Look at `hnot_both` MORE CAREFULLY:
            -- If `¬ K.Reachable x b`, flip at `b` and shift `b :: tail` (NONE of `b :: tail` has `ec₀.col x w = some β`!!)!
            -- If `K.Reachable x b` AND `¬ K.Reachable x a`, then `¬ K.Reachable a b` (otherwise `x ~ b ~ a`)!
            -- So flipping at `a` leaves `b` UNTOUCHED and shifts the FULL fan `a :: F`!!
            by_cases hxb_r : K.Reachable x b
            · -- `¬ K.Reachable x a` AND `¬ K.Reachable a b`! Flip at `a`!
              have hab_nr : ¬ K.Reachable a b := fun h => hxa_nr (hxb_r.trans h.symm)
              obtain ⟨hmx', hma', hcol_x', hmiss_ne, hmiss_nr⟩ := hswap_props a hxa_nr hm_a_β
              let ec₁ := ec₀.kempeSwap α β a
              have hnodup_aF : (a :: F).Nodup := by
                have hnd : ∀ L : List W, IsVizingFan x y₀ ec₀ L → L.Nodup := by
                  intro L; induction L with
                  | nil => intro h; exact h.elim
                  | cons u L' ihL =>
                    cases L' with
                    | nil => intro _; exact List.nodup_singleton u
                    | cons v L'' => intro hF; exact List.nodup_cons.mpr ⟨hF.2.1, ihL hF.2.2.2⟩
                exact hnd (a :: F) hfan
              have huniq_after : ∀ L : List W, IsVizingFan x y₀ ec₀ L →
                  (∀ u v L'', u :: v :: L'' <:+ L → ec₀.col x u = some β → v = b) →
                  IsVizingFan x y₀ ec₁ L := by
                intro L hFL hnext
                induction L with
                | nil => exact hFL
                | cons u L' ihL =>
                  cases L' with
                  | nil => exact hFL
                  | cons v L'' =>
                    rcases hFL with ⟨hxu, hu_not, ⟨c, hcol_xu, hmv_c⟩, hrest⟩
                    refine ⟨hxu, hu_not, ⟨c, (hcol_x' u).trans hcol_xu, ?_⟩,
                      ihL hrest (fun u' v' L''' hsuf => hnext u' v' L''' (hsuf.trans (List.suffix_cons u _)))⟩
                    have hcα : c ≠ α := fun h => hmx_α u (h ▸ hcol_xu)
                    by_cases hcβ : c = β
                    · have hvb : v = b := hnext u v L'' List.suffix_rfl (hcβ ▸ hcol_xu)
                      subst hvb
                      exact hmiss_nr v hab_nr c hmv_c
                    · exact hmiss_ne v c hcα hcβ hmv_c
              exact hshift F ec₁ a α (huniq_after (a :: F) hfan (fun u v L'' hsuf huβ => by
                have huy' : u = y' := ec₀.proper x u y' β huβ hy'_col
                subst huy'
                have hnd_eq : ∀ {M s₁ s₂ : List W}, M.Nodup → (u :: s₁) <:+ M → (u :: s₂) <:+ M → s₁ = s₂ := by
                  intro M s₁ s₂ hnd h1 h2
                  rcases h1 with ⟨p₁, hp₁⟩; rcases h2 with ⟨p₂, hp₂⟩
                  induction M generalizing p₁ p₂ with
                  | nil => cases p₁ <;> simp at hp₁
                  | cons m M' ihM =>
                    have hnd' := List.nodup_cons.mp hnd
                    cases p₁ with
                    | nil =>
                      simp only [List.nil_append, List.cons.injEq] at hp₁
                      rcases hp₁ with ⟨rfl, rfl⟩
                      cases p₂ with
                      | nil =>
                        simp only [List.nil_append, List.cons.injEq] at hp₂
                        exact hp₂.2.symm
                      | cons q₂ p₂' =>
                        simp only [List.cons_append, List.cons.injEq] at hp₂
                        have hu_mem : u ∈ s₁ := by
                          rw [← hp₂.2]; exact List.mem_append_right p₂' List.mem_cons_self
                        exact (hnd'.1 hu_mem).elim
                    | cons q₁ p₁' =>
                      simp only [List.cons_append, List.cons.injEq] at hp₁
                      cases p₂ with
                      | nil =>
                        simp only [List.nil_append, List.cons.injEq] at hp₂
                        have hmu : u = m := hp₂.1
                        have hu_mem : m ∈ M' := by
                          rw [← hp₁.2, ← hmu]; exact List.mem_append_right p₁' List.mem_cons_self
                        exact (hnd'.1 hu_mem).elim
                      | cons q₂ p₂' =>
                        simp only [List.cons_append, List.cons.injEq] at hp₂
                        exact ihM hnd'.2 p₁' hp₁.2 p₂' hp₂.2
                have heq_l := hnd_eq hnodup_aF hsuf hsuf_aF
                exact (List.cons.inj heq_l).1)) hmx' hma'
            · -- `¬ K.Reachable x b`! Flip at `b` and shift `b :: tail`!
              obtain ⟨hmx', hmb', hcol_x', hmiss_ne, _⟩ := hswap_props b hxb_r hmb_β
              let ec₁ := ec₀.kempeSwap α β b
              have hfan₁ : ∀ L : List W, IsVizingFan x y₀ ec₀ L → (∀ w ∈ L, ec₀.col x w ≠ some β) → IsVizingFan x y₀ ec₁ L := by
                intro L
                induction L with
                | nil => intro h _; exact h
                | cons u L' ihL =>
                  cases L' with
                  | nil => intro h _; exact h
                  | cons v L'' =>
                    intro hF hnoβ
                    rcases hF with ⟨hxu, hu_not, ⟨c, hcol_xu, hmv_c⟩, hrest⟩
                    have hcα : c ≠ α := fun h => hmx_α u (h ▸ hcol_xu)
                    have hcβ : c ≠ β := fun h => hnoβ u List.mem_cons_self (h ▸ hcol_xu)
                    exact ⟨hxu, hu_not, ⟨c, (hcol_x' u).trans hcol_xu, hmiss_ne v c hcα hcβ hmv_c⟩,
                      ihL hrest (fun w hw => hnoβ w (List.mem_cons_of_mem u hw))⟩
              exact hshift tail ec₁ b α (hfan₁ (b :: tail) hF_b hnoβ_tail) hmx' hmb'
          · -- Subcase B: `¬ K.Reachable x b`! Flip at `b` and shift `b :: tail`!
            obtain ⟨hmx', hmb', hcol_x', hmiss_ne, _⟩ := hswap_props b hxb_nr hmb_β
            let ec₁ := ec₀.kempeSwap α β b
            have hfan₁ : ∀ L : List W, IsVizingFan x y₀ ec₀ L → (∀ w ∈ L, ec₀.col x w ≠ some β) → IsVizingFan x y₀ ec₁ L := by
              intro L
              induction L with
              | nil => intro h _; exact h
              | cons u L' ihL =>
                cases L' with
                | nil => intro h _; exact h
                | cons v L'' =>
                  intro hF hnoβ
                  rcases hF with ⟨hxu, hu_not, ⟨c, hcol_xu, hmv_c⟩, hrest⟩
                  have hcα : c ≠ α := fun h => hmx_α u (h ▸ hcol_xu)
                  have hcβ : c ≠ β := fun h => hnoβ u List.mem_cons_self (h ▸ hcol_xu)
                  exact ⟨hxu, hu_not, ⟨c, (hcol_x' u).trans hcol_xu, hmiss_ne v c hcα hcβ hmv_c⟩,
                    ihL hrest (fun w hw => hnoβ w (List.mem_cons_of_mem u hw))⟩
            exact hshift tail ec₁ b α (hfan₁ (b :: tail) hF_b hnoβ_tail) hmx' hmb'
        · -- `y' ∉ a :: F`: extend the fan to `y' :: a :: F` and recurse on `fuel`!
          have hfan' : IsVizingFan x y₀ ec₀ (y' :: a :: F) := ⟨hxy', hy'_in, ⟨β, hy'_col, hm_a_β⟩, hfan⟩
          exact ih y' (a :: F) hfan' (by simp only [List.length_cons] at hfuel ⊢; omega)
  exact hmax_fan (Fintype.card W) y₀ [] rfl (by omega)

/-- **Vizing's Edge-Coloring Theorem (1964; Misra–Gries 1992)**:
Every finite simple graph `H` admits a proper `(Δ(H) + 1)`-edge-coloring,
equivalently `χ(L(H)) ≤ Δ(H) + 1`. -/
theorem vizing_theorem [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    chi H.lineGraph ≤ maxDeg H + 1 := by
  classical
  -- First prove existence of `EdgeColoring H (maxDeg H + 1)` by induction on the number of edges!
  let edgeCount : (G : SimpleGraph W) → [DecidableRel G.Adj] → ℕ := fun G _ =>
    (Finset.univ.filter (fun p : W × W => G.Adj p.1 p.2)).card
  have hex_ec : ∀ (m : ℕ) (G : SimpleGraph W) [DecidableRel G.Adj],
      edgeCount G ≤ m → maxDeg G ≤ maxDeg H → Nonempty (EdgeColoring G (maxDeg H + 1)) := by
    intro m
    induction m with
    | zero =>
      intro G _ hm _
      refine ⟨{
        col := fun _ _ => none
        symm := fun _ _ => rfl
        isSome_iff := fun u v => by
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
          intro huv
          have hpos : 0 < edgeCount G :=
            Finset.card_pos.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
          omega
        proper := fun _ _ _ _ h => by simp at h }⟩
    | succ m ih =>
      intro G _ hm hΔG
      by_cases hbot : ∃ u v : W, G.Adj u v
      · obtain ⟨x, y₀, hxy₀⟩ := hbot
        let G' := deleteEdge G x y₀
        let _ : DecidableRel G'.Adj := fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ _))
        have hlt : edgeCount G' < edgeCount G := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun p hp => ?_, fun heq => ?_⟩
          · rw [Finset.mem_filter] at hp ⊢
            exact ⟨Finset.mem_univ _, hp.2.1⟩
          · have hmem : (x, y₀) ∈ Finset.univ.filter (fun p : W × W => G.Adj p.1 p.2) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy₀⟩
            rw [← heq, Finset.mem_filter] at hmem
            exact hmem.2.2 (Or.inl ⟨rfl, rfl⟩)
        have hΔG' : maxDeg G' ≤ maxDeg H :=
          (maxDeg_mono (G := G') (H := G) (fun _ _ h => h.1)).trans hΔG
        obtain ⟨ec'⟩ := ih G' (by omega) hΔG'
        exact edgeColoring_insert_edge (by omega) hxy₀ ec'
      · push Not at hbot
        refine ⟨{
          col := fun _ _ => none
          symm := fun _ _ => rfl
          isSome_iff := fun u v => by simp [hbot u v]
          proper := fun _ _ _ _ h => by simp at h }⟩
  obtain ⟨ec⟩ := hex_ec (edgeCount H) H le_rfl le_rfl
  -- Convert `ec : EdgeColoring H (maxDeg H + 1)` into a vertex coloring of `H.lineGraph`!
  rw [chi_le_iff]
  let colEdge : Sym2 W → Option (Fin (maxDeg H + 1)) :=
    Sym2.lift ⟨ec.col, ec.symm⟩
  have hcol_some : ∀ e : {e : Sym2 W // H.IsEdge e}, (colEdge e.1).isSome := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact (ec.isSome_iff u v).mpr he
  refine ⟨⟨fun e => (colEdge e.1).get (hcol_some e), ?_⟩⟩
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ⟨hne, v, hv1, hv2⟩ hceq
  induction e₁ using Sym2.ind with
  | _ u₁ w₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ w₂ =>
      -- `v ∈ s(u₁, w₁)` and `v ∈ s(u₂, w₂)`!
      have h1 : ec.col u₁ w₁ = some ((colEdge s(u₁, w₁)).get (hcol_some ⟨s(u₁, w₁), he₁⟩)) :=
        (Option.some_get _).symm
      have h2 : ec.col u₂ w₂ = some ((colEdge s(u₂, w₂)).get (hcol_some ⟨s(u₂, w₂), he₂⟩)) :=
        (Option.some_get _).symm
      rw [hceq] at h1
      simp only [Sym2.mem_iff] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl
      · have := ec.proper v w₁ w₂ _ h1 h2; subst this; exact hne rfl
      · rw [ec.symm] at h2; have := ec.proper v w₁ u₂ _ h1 h2; subst this
        exact hne (Subtype.ext Sym2.eq_swap)
      · rw [ec.symm] at h1; have := ec.proper v u₁ w₂ _ h1 h2; subst this
        exact hne (Subtype.ext Sym2.eq_swap)
      · rw [ec.symm] at h1 h2; have := ec.proper v u₁ u₂ _ h1 h2; subst this; exact hne rfl

/-- **Reed's Conjecture for ALL Line Graphs (`L(H)`)**:
for every finite simple graph `H`, `χ(L(H)) ≤ reedBound (L(H))`. -/
theorem reed_line_graph [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    chi H.lineGraph ≤ reedBound H.lineGraph := by
  classical
  by_cases hΔ0 : maxDeg H = 0
  · -- `H = ⊥`, so `H.lineGraph` is empty (`χ = 0`).
    have hbot : H = ⊥ := (maxDeg_eq_zero_iff_eq_bot H).mp hΔ0
    have hempty : IsEmpty {e : Sym2 W // H.IsEdge e} := by
      refine ⟨fun ⟨e, he⟩ => ?_⟩
      induction e using Sym2.ind with
      | _ u v => rw [hbot] at he; exact he
    rw [(chi_eq_zero_iff H.lineGraph).mpr hempty]
    exact Nat.zero_le _
  · -- `maxDeg H ≥ 1`: every star centered at a max-degree vertex gives a clique of size `maxDeg H` in `L(H)`!
    have hne : Nonempty W := by
      by_contra h; rw [not_nonempty_iff] at h
      apply hΔ0; rw [← Nat.le_zero, maxDeg_le_iff]; intro v; exact (h.false v).elim
    obtain ⟨v₀, hv₀⟩ := exists_degree_eq_maxDeg H
    let starEdges : Finset {e : Sym2 W // H.IsEdge e} :=
      (H.neighborFinset v₀).attach.image (fun u =>
        ⟨s(v₀, u.1), (H.isEdge_mk v₀ u.1).mpr ((H.mem_neighborFinset v₀ u.1).mp u.2)⟩)
    have hstar_inj : Function.Injective (fun u : {w // w ∈ H.neighborFinset v₀} =>
        (⟨s(v₀, u.1), (H.isEdge_mk v₀ u.1).mpr ((H.mem_neighborFinset v₀ u.1).mp u.2)⟩ :
          {e : Sym2 W // H.IsEdge e})) := by
      intro a b h
      have hsym : s(v₀, a.1) = s(v₀, b.1) := congrArg Subtype.val h
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext h2
      · exfalso
        have hb_adj : H.Adj v₀ b.1 := (H.mem_neighborFinset v₀ b.1).mp b.2
        rw [← h1] at hb_adj
        exact H.loopless v₀ hb_adj
    have hstar_card : starEdges.card = maxDeg H := by
      rw [Finset.card_image_of_injective _ hstar_inj, Finset.card_attach, ← hv₀]
      rfl
    have hstar_clique : H.lineGraph.IsClique (starEdges : Set {e : Sym2 W // H.IsEdge e}) := by
      intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁) with ⟨u₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂) with ⟨u₂, _, rfl⟩
      exact ⟨hne, v₀, Sym2.mem_mk_left v₀ u₁.1, Sym2.mem_mk_left v₀ u₂.1⟩
    have hω : maxDeg H ≤ cliqueNum H.lineGraph := by
      rw [← hstar_card]
      exact card_le_cliqueNum hstar_clique
    by_cases hΔL : maxDeg H ≤ maxDeg H.lineGraph
    · -- `maxDeg L(H) ≥ Δ(H)` and `ω(L(H)) ≥ Δ(H)` ⇒ `reedBound L(H) ≥ Δ(H) + 1 ≥ χ(L(H))` by Vizing!
      have hv := vizing_theorem H
      have hrb : maxDeg H + 1 ≤ reedBound H.lineGraph := by
        unfold reedBound
        omega
      exact hv.trans hrb
    · -- `maxDeg L(H) < Δ(H) ≤ ω(L(H))` ⇒ immediate by `reed_of_clique_ge_maxDeg`!
      exact reed_of_clique_ge_maxDeg (by omega)

end VizingAndLineGraphs

/-! ## Section 4: Chordal (Dirac), Split, Bipartite, Co-bipartite, and Cographs (`P₄`-free) -/

section GraphClasses

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Chordal graphs and Dirac's Simplicial Vertex Theorem -/

/-- A chordless (induced) cycle of length `m` in `G`. -/
def IsInducedCycle (G : SimpleGraph V) {m : ℕ} (f : Fin m → V) : Prop :=
  Function.Injective f ∧
  ∀ i j : Fin m, G.Adj (f i) (f j) ↔ ((i.1 + 1) % m = j.1 ∨ (j.1 + 1) % m = i.1)

/-- A graph is **chordal** if it contains no induced cycle of length `≥ 4`. -/
def IsChordal (G : SimpleGraph V) : Prop :=
  ∀ (m : ℕ), 4 ≤ m → ¬ ∃ f : Fin m → V, IsInducedCycle G f

/-- A vertex `v` is **simplicial** in `G` if its neighborhood is a clique. -/
def IsSimplicial (G : SimpleGraph V) (v : V) : Prop :=
  G.IsClique {w : V | G.Adj v w}

omit [Fintype V] [DecidableEq V] in
lemma isChordal_induce {G : SimpleGraph V} (h : IsChordal G) (P : V → Prop) :
    IsChordal (G.induce P) := by
  intro m hm ⟨f, hf_inj, hf_adj⟩
  exact h m hm ⟨fun i => (f i).1, Subtype.val_injective.comp hf_inj, hf_adj⟩

/-- Shortest path in `G.induce P` has no chords: for any `0 ≤ i < j ≤ p.length`,
if `j - i ≥ 2` then vertex `i` and vertex `j` are NOT adjacent in `G`. -/
lemma walk_nth_nonadj_of_shortest {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v) :
    ∀ (i j : ℕ) (hi : i < p.support.length) (hj : j < p.support.length),
      i + 2 ≤ j → ¬ G.Adj (p.support[i]'hi) (p.support[j]'hj) := by
  -- Extract prefix up to `i` and suffix from `j` of a walk!
  have hlen_supp : ∀ {a b : V} (q : G.Walk a b), q.support.length = q.length + 1 := by
    intro a b q; induction q with
    | nil => rfl
    | cons _ _ ih => simp [SimpleGraph.Walk.support, SimpleGraph.Walk.length, ih]
  have hex_prefix : ∀ {a b : V} (q : G.Walk a b) (i : ℕ) (hi : i < q.support.length),
      ∃ r : G.Walk a (q.support[i]'hi), r.length = i := by
    intro a b q
    induction q with
    | nil =>
      intro i hi
      have hi0 : i = 0 := by simp [SimpleGraph.Walk.support] at hi; omega
      subst hi0
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons a' b' c' hadj rest ih =>
      intro i hi
      cases i with
      | zero => exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | succ i' =>
        have hi' : i' < rest.support.length := by simp [SimpleGraph.Walk.support] at hi; omega
        obtain ⟨r, hr⟩ := ih i' hi'
        exact ⟨SimpleGraph.Walk.cons hadj r, congrArg (· + 1) hr⟩
  have hex_suffix : ∀ {a b : V} (q : G.Walk a b) (j : ℕ) (hj : j < q.support.length),
      ∃ r : G.Walk (q.support[j]'hj) b, r.length + j = q.length := by
    intro a b q
    induction q with
    | nil =>
      intro j hj
      have hj0 : j = 0 := by simp [SimpleGraph.Walk.support] at hj; omega
      subst hj0
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons a' b' c' hadj rest ih =>
      intro j hj
      cases j with
      | zero => exact ⟨SimpleGraph.Walk.cons hadj rest, by simp [SimpleGraph.Walk.length]⟩
      | succ j' =>
        have hj' : j' < rest.support.length := by simp [SimpleGraph.Walk.support] at hj; omega
        obtain ⟨r, hr⟩ := ih j' hj'
        exact ⟨r, by change r.length + (j' + 1) = rest.length + 1; omega⟩
  intro i j hi hj hij hadj
  obtain ⟨r₁, hr₁⟩ := hex_prefix p i hi
  obtain ⟨r₂, hr₂⟩ := hex_suffix p j hj
  let short : G.Walk u v := r₁.append (SimpleGraph.Walk.cons hadj r₂)
  have hle := G.dist_le_length short
  have hlen : short.length = r₁.length + (r₂.length + 1) := by
    rw [SimpleGraph.Walk.length_append]; rfl
  omega

/-- Vertices of a shortest walk are pairwise distinct! -/
lemma walk_support_nodup_of_shortest {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v) : p.support.Nodup := by
  have hex_prefix : ∀ {a b : V} (q : G.Walk a b) (i : ℕ) (hi : i < q.support.length),
      ∃ r : G.Walk a (q.support[i]'hi), r.length = i := by
    intro a b q; induction q with
    | nil => intro i hi; have : i = 0 := by simp [SimpleGraph.Walk.support] at hi; omega
             subst this; exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | cons hadj rest ih =>
      intro i hi; cases i with
      | zero => exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | succ i' =>
        have hi' : i' < rest.support.length := by simp [SimpleGraph.Walk.support] at hi; omega
        obtain ⟨r, hr⟩ := ih i' hi'
        exact ⟨SimpleGraph.Walk.cons hadj r, congrArg (· + 1) hr⟩
  have hex_suffix : ∀ {a b : V} (q : G.Walk a b) (j : ℕ) (hj : j < q.support.length),
      ∃ r : G.Walk (q.support[j]'hj) b, r.length + j = q.length := by
    intro a b q; induction q with
    | nil => intro j hj; have : j = 0 := by simp [SimpleGraph.Walk.support] at hj; omega
             subst this; exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | cons hadj rest ih =>
      intro j hj; cases j with
      | zero => exact ⟨SimpleGraph.Walk.cons hadj rest, by simp [SimpleGraph.Walk.length]⟩
      | succ j' =>
        have hj' : j' < rest.support.length := by simp [SimpleGraph.Walk.support] at hj; omega
        obtain ⟨r, hr⟩ := ih j' hj'
        exact ⟨r, by change r.length + (j' + 1) = rest.length + 1; omega⟩
  rw [List.nodup_iff_injective_getElem]
  intro i j heq
  by_contra hne
  suffices ∀ a b : Fin p.support.length, a.1 < b.1 → p.support[a.1] ≠ p.support[b.1] by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact this i j h heq
    · exact this j i h heq.symm
  intro a b hab heq'
  obtain ⟨r₁, hr₁⟩ := hex_prefix p a.1 a.2
  obtain ⟨r₂, hr₂⟩ := hex_suffix p b.1 b.2
  let short : G.Walk u v := r₁.append (heq' ▸ r₂)
  have hle := G.dist_le_length short
  have hlen : short.length = r₁.length + r₂.length := by
    have hcast : ∀ {u' w' : V} (e : u' = w') (q : G.Walk w' v),
        (e ▸ q : G.Walk u' v).length = q.length := by rintro _ _ rfl _; rfl
    rw [SimpleGraph.Walk.length_append, hcast heq' r₂]
  omega

omit [Fintype V] [DecidableEq V] in
/-- Consecutive vertices of a walk's support are adjacent. -/
lemma walk_support_adj_succ {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (i : ℕ) (hi : i + 1 < p.support.length) :
    G.Adj (p.support[i]'(by omega)) (p.support[i + 1]'hi) := by
  induction p generalizing i with
  | nil => simp [SimpleGraph.Walk.support] at hi
  | @cons a b c hadj rest ih =>
    cases i with
    | zero =>
      have hhead : rest.support[0]'(by cases rest <;> simp [SimpleGraph.Walk.support]) = b := by
        cases rest <;> rfl
      simpa [SimpleGraph.Walk.support, hhead] using hadj
    | succ i' =>
      exact ih i' (by simp [SimpleGraph.Walk.support] at hi; omega)

/-- **Dirac's Theorem (1961)**:
Every finite chordal non-complete graph has TWO non-adjacent simplicial vertices! -/
theorem exists_two_nonadj_simplicial_of_chordal :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W),
      Fintype.card W = n → IsChordal G → G ≠ ⊤ →
      ∃ u v : W, u ≠ v ∧ ¬ G.Adj u v ∧ IsSimplicial G u ∧ IsSimplicial G v := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ G hcard hch hntop
    classical
    -- Pick two non-adjacent vertices `a ≠ b`.
    have hex_na : ∃ a b : W, a ≠ b ∧ ¬ G.Adj a b := by
      by_contra hall; push Not at hall
      apply hntop; ext u v; simp only [SimpleGraph.top_adj]
      exact ⟨fun h => G.ne_of_adj h, hall u v⟩
    obtain ⟨a, b, hab_ne, hab_na⟩ := hex_na
    -- A subset `S : Finset W` separates `a` and `b` if `a ∉ S`, `b ∉ S`, and `¬ (G - S).Reachable a b`.
    let Separates : Finset W → Prop := fun S =>
      ∃ (ha : a ∉ S) (hb : b ∉ S), ¬ (G.induce (fun v => v ∉ S)).Reachable ⟨a, ha⟩ ⟨b, hb⟩
    have hex_sep : ∃ S : Finset W, Separates S := by
      let S₀ : Finset W := (Finset.univ.erase a).erase b
      have ha₀ : a ∉ S₀ := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
      have hb₀ : b ∉ S₀ := fun h => (Finset.mem_erase.mp h).1 rfl
      refine ⟨S₀, ha₀, hb₀, fun hreach => ?_⟩
      obtain ⟨p⟩ := hreach
      cases p with
      | nil => exact hab_ne rfl
      | @cons _ w _ haw _ =>
        have hw_ab : w.1 = a ∨ w.1 = b := by
          have hw_not := w.2
          simp only [S₀, Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_not] at hw_not
          tauto
        have hawG : G.Adj a w.1 := haw
        rcases hw_ab with h | h
        · rw [h] at hawG; exact G.loopless a hawG
        · rw [h] at hawG; exact hab_na hawG
    -- Pick a minimal-cardinality `(a, b)`-separator `S`!
    let Pcard : ℕ → Prop := fun m => ∃ S : Finset W, Separates S ∧ S.card = m
    obtain ⟨S, ⟨haS, hbS, hsep⟩, hScard⟩ :=
      Nat.find_spec (⟨_, hex_sep.choose, hex_sep.choose_spec, rfl⟩ : ∃ m, Pcard m)
    have hS_min : ∀ S' : Finset W, Separates S' → S.card ≤ S'.card := by
      intro S' hS'
      rw [hScard]
      exact Nat.find_min' _ ⟨S', hS', rfl⟩
    let GS := G.induce (fun v => v ∉ S)
    let A : Finset W := Finset.univ.filter (fun v => ∃ hv : v ∉ S, GS.Reachable ⟨a, haS⟩ ⟨v, hv⟩)
    let B : Finset W := Finset.univ.filter (fun v => ∃ hv : v ∉ S, GS.Reachable ⟨b, hbS⟩ ⟨v, hv⟩)
    have haA : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ a, haS, SimpleGraph.Reachable.refl GS _⟩
    have hbB : b ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbS, SimpleGraph.Reachable.refl GS _⟩
    have hdisj_AB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro v hvA hvB
      obtain ⟨hv1, hr1⟩ := (Finset.mem_filter.mp hvA).2
      obtain ⟨hv2, hr2⟩ := (Finset.mem_filter.mp hvB).2
      exact hsep (hr1.trans hr2.symm)
    have hA_no_S : ∀ v ∈ A, v ∉ S := fun v hv => (Finset.mem_filter.mp hv).2.1
    have hB_no_S : ∀ v ∈ B, v ∉ S := fun v hv => (Finset.mem_filter.mp hv).2.1
    have hA_boundary : ∀ u ∈ A, ∀ v : W, G.Adj u v → v ∈ A ∨ v ∈ S := by
      intro u hu v huv
      by_cases hvS : v ∈ S
      · exact Or.inr hvS
      · left
        obtain ⟨huS, hru⟩ := (Finset.mem_filter.mp hu).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvS,
          hru.trans (SimpleGraph.reachable_of_adj (show GS.Adj ⟨u, huS⟩ ⟨v, hvS⟩ from huv))⟩
    have hB_boundary : ∀ u ∈ B, ∀ v : W, G.Adj u v → v ∈ B ∨ v ∈ S := by
      intro u hu v huv
      by_cases hvS : v ∈ S
      · exact Or.inr hvS
      · left
        obtain ⟨huS, hru⟩ := (Finset.mem_filter.mp hu).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvS,
          hru.trans (SimpleGraph.reachable_of_adj (show GS.Adj ⟨u, huS⟩ ⟨v, hvS⟩ from huv))⟩
    -- Claim 1: Every `x ∈ S` has a neighbor in `A` AND a neighbor in `B` (by minimality of `S`)!
    have hS_adj_AB : ∀ x ∈ S, (∃ u ∈ A, G.Adj x u) ∧ (∃ v ∈ B, G.Adj x v) := by
      intro x hxS
      have hnot_sep : ¬ Separates (S.erase x) := by
        intro hsep'
        have hle := hS_min (S.erase x) hsep'
        rw [Finset.card_erase_of_mem hxS] at hle
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hxS⟩
        omega
      have ha' : a ∉ S.erase x := fun h => haS (Finset.mem_of_mem_erase h)
      have hb' : b ∉ S.erase x := fun h => hbS (Finset.mem_of_mem_erase h)
      have hreach' : (G.induce (fun v => v ∉ S.erase x)).Reachable ⟨a, ha'⟩ ⟨b, hb'⟩ := by
        by_contra hnr; exact hnot_sep ⟨ha', hb', hnr⟩
      obtain ⟨p⟩ := hreach'
      -- `p` MUST visit `x` (otherwise `p` lifts to `GS`, contradicting `hsep`!).
      have hex_x : ∃ z ∈ p.support, z.1 = x := by
        by_contra hno; push Not at hno
        have hnoS : ∀ z ∈ p.support, z.1 ∉ S := fun z hz hmem =>
          z.2 (Finset.mem_erase.mpr ⟨hno z hz, hmem⟩)
        let fG := SimpleGraph.Hom.induce G (fun v => v ∉ S.erase x)
        have hsupp_S : ∀ w ∈ (p.map fG).support, w ∉ S := by
          suffices ∀ {s t : {v : W // v ∉ S.erase x}} (q : (G.induce (fun v => v ∉ S.erase x)).Walk s t),
              (∀ z ∈ q.support, z.1 ∉ S) → ∀ w ∈ (q.map fG).support, w ∉ S from this p hnoS
          intro s t q
          induction q with
          | @nil s' =>
            intro h w hw; simp [SimpleGraph.Walk.map, SimpleGraph.Walk.support] at hw
            exact hw ▸ h s' List.mem_cons_self
          | @cons s' _ _ _ rest ihq =>
            intro h w hw
            simp only [SimpleGraph.Walk.map, SimpleGraph.Walk.support, List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact h s' List.mem_cons_self
            · exact ihq (fun z hz => h z (List.mem_cons_of_mem s' hz)) w hw
        exact hsep ⟨(p.map fG).liftInduce hsupp_S⟩
      constructor
      · -- First time `p` hits `x`: vertex right before `x` is reachable from `a` in `GS`, hence in `A`!
        have hax_ne : a ≠ x := fun h => haS (h ▸ hxS)
        obtain ⟨u, w, q, hq, huw, hwx⟩ :=
          walk_prefix_before_enter p (Q := fun z => z.1 = x) hax_ne hex_x
        have huA : u.1 ∈ A := by
          have hqS : ∀ z ∈ q.support, z.1 ∉ S := fun z hz hmem =>
            z.2 (Finset.mem_erase.mpr ⟨hq z hz, hmem⟩)
          have hlift : ∀ {s t : {v : W // v ∉ S.erase x}} (r : (G.induce (fun v => v ∉ S.erase x)).Walk s t)
              (hr : ∀ z ∈ r.support, z.1 ∉ S),
              GS.Reachable ⟨s.1, hr s r.start_mem_support⟩ ⟨t.1, hr t r.end_mem_support⟩ := by
            intro s t r; induction r with
            | nil => intro _; exact SimpleGraph.Reachable.refl GS _
            | @cons s' t' _ hst rest ihr =>
              intro hr
              exact (SimpleGraph.reachable_of_adj (G := GS)
                (u := ⟨s'.1, hr s' List.mem_cons_self⟩)
                (v := ⟨t'.1, hr t' (List.mem_cons_of_mem s' rest.start_mem_support)⟩) hst).trans
                (ihr (fun z hz => hr z (List.mem_cons_of_mem s' hz)))
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, hqS u q.end_mem_support, hlift q hqS⟩
        have hxu : G.Adj x u.1 := G.symm (by have h1 : G.Adj u.1 w.1 := huw; rwa [hwx] at h1)
        exact ⟨u.1, huA, hxu⟩
      · -- Last time `p` hits `x`: vertex right after `x` reaches `b` in `GS`, hence in `B`!
        have hbx_ne : b ≠ x := fun h => hbS (h ▸ hxS)
        obtain ⟨w, u, q, hwx, hwu, hq⟩ :=
          walk_suffix_after_last p (Q := fun z => z.1 = x) hbx_ne hex_x
        have huB : u.1 ∈ B := by
          have hqS : ∀ z ∈ q.support, z.1 ∉ S := fun z hz hmem =>
            z.2 (Finset.mem_erase.mpr ⟨hq z hz, hmem⟩)
          have hlift : ∀ {s t : {v : W // v ∉ S.erase x}} (r : (G.induce (fun v => v ∉ S.erase x)).Walk s t)
              (hr : ∀ z ∈ r.support, z.1 ∉ S),
              GS.Reachable ⟨s.1, hr s r.start_mem_support⟩ ⟨t.1, hr t r.end_mem_support⟩ := by
            intro s t r; induction r with
            | nil => intro _; exact SimpleGraph.Reachable.refl GS _
            | @cons s' t' _ hst rest ihr =>
              intro hr
              exact (SimpleGraph.reachable_of_adj (G := GS)
                (u := ⟨s'.1, hr s' List.mem_cons_self⟩)
                (v := ⟨t'.1, hr t' (List.mem_cons_of_mem s' rest.start_mem_support)⟩) hst).trans
                (ihr (fun z hz => hr z (List.mem_cons_of_mem s' hz)))
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, hqS u q.start_mem_support, (hlift q hqS).symm⟩
        have hxu : G.Adj x u.1 := by have h1 : G.Adj w.1 u.1 := hwu; rwa [hwx] at h1
        exact ⟨u.1, huB, hxu⟩
    -- Claim 2: `S` IS A CLIQUE (otherwise shortest paths through `A` and `B` form an induced cycle of length `≥ 4`)!
    have hS_clique : G.IsClique (S : Set W) := by
      intro x hxS y hyS hxy_ne
      by_contra hxy_na
      rw [Finset.mem_coe] at hxS hyS
      obtain ⟨⟨uA, huA, hxuA⟩, ⟨uB, huB, hxuB⟩⟩ := hS_adj_AB x hxS
      obtain ⟨⟨vA, hvA, hyvA⟩, ⟨vB, hvB, hyvB⟩⟩ := hS_adj_AB y hyS
      -- Shortest walk `pA` from `x` to `y` in `G[A ∪ {x, y}]`!
      let PA : W → Prop := fun v => v ∈ A ∨ v = x ∨ v = y
      let GA := G.induce PA
      have hGA_reach : GA.Reachable ⟨x, Or.inr (Or.inl rfl)⟩ ⟨y, Or.inr (Or.inr rfl)⟩ := by
        obtain ⟨huAS, hruA⟩ := (Finset.mem_filter.mp huA).2
        obtain ⟨hvAS, hrvA⟩ := (Finset.mem_filter.mp hvA).2
        obtain ⟨q⟩ := hruA.symm.trans hrvA
        -- Lift `q` (in `GS`, stays in `A`) to `GA`!
        have hqA : ∀ {s t : {w : W // w ∉ S}} (r : GS.Walk s t) (hsA : s.1 ∈ A),
            GA.Reachable ⟨s.1, Or.inl hsA⟩ ⟨t.1, Or.inl (by
              suffices ∀ {s' t' : {w : W // w ∉ S}} (r' : GS.Walk s' t'), s'.1 ∈ A → t'.1 ∈ A from this r hsA
              intro s' t' r'; induction r' with
              | nil => exact id
              | @cons s'' t'' _ hst _ ihr =>
                intro hs''
                rcases hA_boundary s''.1 hs'' t''.1 hst with h | h
                · exact ihr h
                · exact (t''.2 h).elim)⟩ := by
          intro s t r; induction r with
          | nil => intro _; exact SimpleGraph.Reachable.refl GA _
          | @cons s' t' _ hst rest ihr =>
            intro hs'
            have ht' : t'.1 ∈ A := (hA_boundary s'.1 hs' t'.1 hst).resolve_right t'.2
            exact (SimpleGraph.reachable_of_adj (G := GA)
              (u := ⟨s'.1, Or.inl hs'⟩) (v := ⟨t'.1, Or.inl ht'⟩) hst).trans (ihr ht')
        exact (SimpleGraph.reachable_of_adj (G := GA)
          (u := ⟨x, Or.inr (Or.inl rfl)⟩) (v := ⟨uA, Or.inl huA⟩) hxuA).trans
          ((hqA q huA).trans (SimpleGraph.reachable_of_adj (G := GA)
            (u := ⟨vA, Or.inl hvA⟩) (v := ⟨y, Or.inr (Or.inr rfl)⟩) (G.symm hyvA)))
      -- Shortest walk `pB` from `y` to `x` in `G[B ∪ {x, y}]`!
      let PB : W → Prop := fun v => v ∈ B ∨ v = x ∨ v = y
      let GB := G.induce PB
      have hGB_reach : GB.Reachable ⟨y, Or.inr (Or.inr rfl)⟩ ⟨x, Or.inr (Or.inl rfl)⟩ := by
        obtain ⟨huBS, hruB⟩ := (Finset.mem_filter.mp huB).2
        obtain ⟨hvBS, hrvB⟩ := (Finset.mem_filter.mp hvB).2
        obtain ⟨q⟩ := hrvB.symm.trans hruB
        have hqB : ∀ {s t : {w : W // w ∉ S}} (r : GS.Walk s t) (hsB : s.1 ∈ B),
            GB.Reachable ⟨s.1, Or.inl hsB⟩ ⟨t.1, Or.inl (by
              suffices ∀ {s' t' : {w : W // w ∉ S}} (r' : GS.Walk s' t'), s'.1 ∈ B → t'.1 ∈ B from this r hsB
              intro s' t' r'; induction r' with
              | nil => exact id
              | @cons s'' t'' _ hst _ ihr =>
                intro hs''
                rcases hB_boundary s''.1 hs'' t''.1 hst with h | h
                · exact ihr h
                · exact (t''.2 h).elim)⟩ := by
          intro s t r; induction r with
          | nil => intro _; exact SimpleGraph.Reachable.refl GB _
          | @cons s' t' _ hst rest ihr =>
            intro hs'
            have ht' : t'.1 ∈ B := (hB_boundary s'.1 hs' t'.1 hst).resolve_right t'.2
            exact (SimpleGraph.reachable_of_adj (G := GB)
              (u := ⟨s'.1, Or.inl hs'⟩) (v := ⟨t'.1, Or.inl ht'⟩) hst).trans (ihr ht')
        exact (SimpleGraph.reachable_of_adj (G := GB)
          (u := ⟨y, Or.inr (Or.inr rfl)⟩) (v := ⟨vB, Or.inl hvB⟩) hyvB).trans
          ((hqB q hvB).trans (SimpleGraph.reachable_of_adj (G := GB)
            (u := ⟨uB, Or.inl huB⟩) (v := ⟨x, Or.inr (Or.inl rfl)⟩) (G.symm hxuB)))
      obtain ⟨pA, hpA⟩ := GA.exists_walk_length_eq_dist hGA_reach
      obtain ⟨pB, hpB⟩ := GB.exists_walk_length_eq_dist hGB_reach
      have hSA : pA.support.length = pA.length + 1 := by
        suffices ∀ {s t : {v : W // PA v}} (q : GA.Walk s t), q.support.length = q.length + 1 from this pA
        intro s t q; induction q with
        | nil => rfl
        | cons _ _ ihq => simp [SimpleGraph.Walk.support, SimpleGraph.Walk.length, ihq]
      have hSB : pB.support.length = pB.length + 1 := by
        suffices ∀ {s t : {v : W // PB v}} (q : GB.Walk s t), q.support.length = q.length + 1 from this pB
        intro s t q; induction q with
        | nil => rfl
        | cons _ _ ihq => simp [SimpleGraph.Walk.support, SimpleGraph.Walk.length, ihq]
      have hA_len : 2 ≤ pA.length := by
        cases pA with
        | nil => exact (hxy_ne rfl).elim
        | @cons _ w _ hxw q =>
          cases q with
          | nil => exact (hxy_na hxw).elim
          | cons _ _ => simp [SimpleGraph.Walk.length]
      have hB_len : 2 ≤ pB.length := by
        cases pB with
        | nil => exact (hxy_ne.symm rfl).elim
        | @cons _ w _ hyw q =>
          cases q with
          | nil => exact (hxy_na (G.symm hyw)).elim
          | cons _ _ => simp [SimpleGraph.Walk.length]
      let m := pA.length + pB.length
      have hm4 : 4 ≤ m := by omega
      have hpA_start : (pA.support[0]'(by omega)).1 = x := by cases pA <;> rfl
      have hpA_end : (pA.support[pA.length]'(by omega)).1 = y := by
        have hend : ∀ {s t : {v : W // PA v}} (q : GA.Walk s t) (hq : q.length < q.support.length),
            q.support[q.length]'hq = t := by
          intro s t q; induction q with
          | nil => intro _; rfl
          | cons _ _ ihq => intro hq; exact ihq (by simp [SimpleGraph.Walk.support, SimpleGraph.Walk.length] at hq ⊢; omega)
        exact congrArg Subtype.val (hend pA (by omega))
      have hpB_start : (pB.support[0]'(by omega)).1 = y := by cases pB <;> rfl
      have hpB_end : (pB.support[pB.length]'(by omega)).1 = x := by
        have hend : ∀ {s t : {v : W // PB v}} (q : GB.Walk s t) (hq : q.length < q.support.length),
            q.support[q.length]'hq = t := by
          intro s t q; induction q with
          | nil => intro _; rfl
          | cons _ _ ihq => intro hq; exact ihq (by simp [SimpleGraph.Walk.support, SimpleGraph.Walk.length] at hq ⊢; omega)
        exact congrArg Subtype.val (hend pB (by omega))
      have hpA_nodup := walk_support_nodup_of_shortest pA hpA
      have hpB_nodup := walk_support_nodup_of_shortest pB hpB
      -- Interior vertices of `pA` lie in `A`, and interior vertices of `pB` lie in `B`!
      have hpA_int : ∀ i : ℕ, 0 < i → (hi : i < pA.length) → (pA.support[i]'(by omega)).1 ∈ A := by
        intro i hi0 hi
        have hpa := (pA.support[i]'(by omega)).2
        rcases hpa with h | h | h
        · exact h
        · exfalso
          have hget := List.nodup_iff_injective_getElem.mp hpA_nodup
          have heq : pA.support[i]'(by omega) = pA.support[0]'(by omega) := Subtype.ext (h.trans hpA_start.symm)
          have := congrArg Fin.val (hget (a₁ := ⟨i, by omega⟩) (a₂ := ⟨0, by omega⟩) heq)
          dsimp only at this; omega
        · exfalso
          have hget := List.nodup_iff_injective_getElem.mp hpA_nodup
          have heq : pA.support[i]'(by omega) = pA.support[pA.length]'(by omega) :=
            Subtype.ext (h.trans hpA_end.symm)
          have := congrArg Fin.val (hget (a₁ := ⟨i, by omega⟩) (a₂ := ⟨pA.length, by omega⟩) heq)
          dsimp only at this; omega
      have hpB_int : ∀ i : ℕ, 0 < i → (hi : i < pB.length) → (pB.support[i]'(by omega)).1 ∈ B := by
        intro i hi0 hi
        have hpb := (pB.support[i]'(by omega)).2
        rcases hpb with h | h | h
        · exact h
        · exfalso
          have hget := List.nodup_iff_injective_getElem.mp hpB_nodup
          have heq : pB.support[i]'(by omega) = pB.support[pB.length]'(by omega) :=
            Subtype.ext (h.trans hpB_end.symm)
          have := congrArg Fin.val (hget (a₁ := ⟨i, by omega⟩) (a₂ := ⟨pB.length, by omega⟩) heq)
          dsimp only at this; omega
        · exfalso
          have hget := List.nodup_iff_injective_getElem.mp hpB_nodup
          have heq : pB.support[i]'(by omega) = pB.support[0]'(by omega) :=
            Subtype.ext (h.trans hpB_start.symm)
          have := congrArg Fin.val (hget (a₁ := ⟨i, by omega⟩) (a₂ := ⟨0, by omega⟩) heq)
          dsimp only at this; omega
      -- No edges in `G` between `A` and `B`!
      have hAB_no_edge : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
        intro u hu v hv huv
        rcases hA_boundary u hu v huv with h | h
        · exact Finset.disjoint_left.mp hdisj_AB h hv
        · exact hB_no_S v hv h
      let cyc : Fin m → W := fun i =>
        if hi : i.1 < pA.length then (pA.support[i.1]'(by omega)).1
        else (pB.support[i.1 - pA.length]'(by omega)).1
      -- Show `IsInducedCycle G cyc`, contradicting `hch`!
      apply hch m hm4
      refine ⟨cyc, ?_, ?_⟩
      · -- Injectivity of `cyc`:
        intro i j hij
        dsimp only [cyc] at hij
        by_cases hi : i.1 < pA.length <;> by_cases hj : j.1 < pA.length
        · simp only [hi, hj, ↓reduceDIte] at hij
          have hget := List.nodup_iff_injective_getElem.mp hpA_nodup
          have := congrArg Fin.val (hget (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) (Subtype.ext hij))
          exact Fin.ext this
        · simp only [hi, hj, ↓reduceDIte] at hij
          by_cases hi0 : i.1 = 0
          · have h1 : (pA.support[i.1]'(by omega)).1 = x := by simp [hi0, hpA_start]
            rw [h1] at hij
            by_cases hjeq : j.1 = pA.length
            · have h2 : (pB.support[j.1 - pA.length]'(by omega)).1 = y := by simp [hjeq, hpB_start]
              exact (hxy_ne (hij.trans h2)).elim
            · exact (hB_no_S _ (hpB_int (j.1 - pA.length) (by omega) (by omega)) (hij ▸ hxS)).elim
          · have hiA := hpA_int i.1 (by omega) hi
            by_cases hjeq : j.1 = pA.length
            · have h2 : (pB.support[j.1 - pA.length]'(by omega)).1 = y := by simp [hjeq, hpB_start]
              exact (hA_no_S _ hiA ((hij.trans h2).symm ▸ hyS)).elim
            · exact (Finset.disjoint_left.mp hdisj_AB hiA (hij ▸ hpB_int (j.1 - pA.length) (by omega) (by omega))).elim
        · simp only [hi, hj, ↓reduceDIte] at hij
          by_cases hj0 : j.1 = 0
          · have h2 : (pA.support[j.1]'(by omega)).1 = x := by simp [hj0, hpA_start]
            rw [h2] at hij
            by_cases hieq : i.1 = pA.length
            · have h1 : (pB.support[i.1 - pA.length]'(by omega)).1 = y := by simp [hieq, hpB_start]
              exact (hxy_ne (hij.symm.trans h1)).elim
            · exact (hB_no_S _ (hpB_int (i.1 - pA.length) (by omega) (by omega)) (hij.symm ▸ hxS)).elim
          · have hjA := hpA_int j.1 (by omega) hj
            by_cases hieq : i.1 = pA.length
            · have h1 : (pB.support[i.1 - pA.length]'(by omega)).1 = y := by simp [hieq, hpB_start]
              exact (hA_no_S _ hjA ((hij.symm.trans h1).symm ▸ hyS)).elim
            · exact (Finset.disjoint_left.mp hdisj_AB hjA (hij.symm ▸ hpB_int (i.1 - pA.length) (by omega) (by omega))).elim
        · simp only [hi, hj, ↓reduceDIte] at hij
          have hget := List.nodup_iff_injective_getElem.mp hpB_nodup
          have := congrArg Fin.val (hget (a₁ := ⟨i.1 - pA.length, by omega⟩) (a₂ := ⟨j.1 - pA.length, by omega⟩) (Subtype.ext hij))
          dsimp only at this
          exact Fin.ext (by omega)
      · -- Adjacency iff consecutive mod `m`!
        have hsucc_adj : ∀ k : Fin m, G.Adj (cyc k) (cyc ⟨(k.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
          intro k
          dsimp only [cyc]
          by_cases hk : k.1 + 1 < pA.length
          · have hk1 : k.1 < pA.length := by omega
            have hmod : (k.1 + 1) % m = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [hk1, hmod, hk, ↓reduceDIte]
            exact walk_support_adj_succ pA k.1 (by omega)
          · by_cases hkeq : k.1 + 1 = pA.length
            · have hk1 : k.1 < pA.length := by omega
              have hmod : (k.1 + 1) % m = pA.length := by rw [hkeq]; exact Nat.mod_eq_of_lt (by omega)
              simp only [hk1, hmod, lt_irrefl, ↓reduceDIte, Nat.sub_self, hpB_start]
              have h1 : G.Adj (pA.support[k.1]'(by omega)).1 (pA.support[k.1 + 1]'(by omega)).1 :=
                walk_support_adj_succ pA k.1 (by omega)
              have h2 : (pA.support[k.1 + 1]'(by omega)).1 = y := by simp [hkeq, hpA_end]
              exact h2 ▸ h1
            · by_cases hkend : k.1 + 1 = m
              · have hk1 : ¬ k.1 < pA.length := by omega
                have hmod : (k.1 + 1) % m = 0 := by rw [hkend, Nat.mod_self]
                have h0lt : 0 < pA.length := by omega
                simp only [hk1, hmod, h0lt, ↓reduceDIte, hpA_start]
                have h1 : G.Adj (pB.support[k.1 - pA.length]'(by omega)).1 (pB.support[k.1 - pA.length + 1]'(by omega)).1 :=
                  walk_support_adj_succ pB (k.1 - pA.length) (by omega)
                have h2 : (pB.support[k.1 - pA.length + 1]'(by omega)).1 = x := by
                  have : k.1 - pA.length + 1 = pB.length := by omega
                  simp [this, hpB_end]
                exact h2 ▸ h1
              · have hk1 : ¬ k.1 < pA.length := by omega
                have hmod : (k.1 + 1) % m = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
                have hk2 : ¬ k.1 + 1 < pA.length := by omega
                simp only [hk1, hmod, hk2, ↓reduceDIte]
                have h1 : G.Adj (pB.support[k.1 - pA.length]'(by omega)).1 (pB.support[k.1 - pA.length + 1]'(by omega)).1 :=
                  walk_support_adj_succ pB (k.1 - pA.length) (by omega)
                have hsub : k.1 - pA.length + 1 = k.1 + 1 - pA.length := by omega
                have h2 : (pB.support[k.1 - pA.length + 1]'(by omega)).1 =
                    (pB.support[k.1 + 1 - pA.length]'(by omega)).1 := by
                  simp only [hsub]
                exact h2 ▸ h1
        intro i j
        constructor
        · -- `G.Adj (cyc i) (cyc j) → consecutive mod m`:
          intro hadj
          by_contra hnot_consec
          push Not at hnot_consec
          have hne_ij : i.1 ≠ j.1 := fun h => G.loopless _ (Fin.ext h ▸ hadj)
          -- WLOG `i.1 < j.1` by symmetry:
          suffices ∀ a b : Fin m, a.1 < b.1 →
              (a.1 + 1) % m ≠ b.1 → (b.1 + 1) % m ≠ a.1 → ¬ G.Adj (cyc a) (cyc b) by
            rcases lt_or_gt_of_ne hne_ij with h | h
            · exact this i j h hnot_consec.1 hnot_consec.2 hadj
            · exact this j i h hnot_consec.2 hnot_consec.1 (G.symm hadj)
          intro a' b' hab_lt hnc1 hnc2 hadj'
          have hgap : a'.1 + 2 ≤ b'.1 := by
            by_contra hlt
            have : a'.1 + 1 = b'.1 := by omega
            have hmod : (a'.1 + 1) % m = b'.1 := by rw [this]; exact Nat.mod_eq_of_lt b'.2
            exact hnc1 hmod
          have hnot_wrap : ¬ (a'.1 = 0 ∧ b'.1 + 1 = m) := by
            rintro ⟨ha0, hbm⟩
            exact hnc2 (by rw [hbm, Nat.mod_self, ha0])
          dsimp only [cyc] at hadj'
          by_cases ha : a'.1 < pA.length <;> by_cases hb : b'.1 < pA.length
          · simp only [ha, hb, ↓reduceDIte] at hadj'
            exact walk_nth_nonadj_of_shortest pA hpA a'.1 b'.1 (by omega) (by omega) hgap hadj'
          · simp only [ha, hb, ↓reduceDIte] at hadj'
            by_cases ha0 : a'.1 = 0
            · have hx' : (pA.support[a'.1]'(by omega)).1 = x := by simp [ha0, hpA_start]
              rw [hx'] at hadj'
              by_cases hbeq : b'.1 = pA.length
              · have hy' : (pB.support[b'.1 - pA.length]'(by omega)).1 = y := by simp [hbeq, hpB_start]
                exact hxy_na (hy' ▸ hadj')
              · -- `b'.1 > pA.length` and `b'.1 + 1 < m`, so `0 < b'.1 - pA.length < pB.length - 1`:
                -- Chord from `pB.support[b'.1 - pA.length]` to `x = pB.support[pB.length]`!
                have hgapB : (b'.1 - pA.length) + 2 ≤ pB.length := by omega
                have hno := walk_nth_nonadj_of_shortest pB hpB (b'.1 - pA.length) pB.length
                  (by omega) (by omega) hgapB
                exact hno (by show G.Adj _ (pB.support[pB.length]'(by omega)).1; rw [hpB_end]; exact G.symm hadj')
            · -- `0 < a'.1 < pA.length`: `cyc a' ∈ A`!
              have haA' := hpA_int a'.1 (by omega) ha
              by_cases hbeq : b'.1 = pA.length
              · -- `cyc b' = y = pA.support[pA.length]`, and `a'.1 + 2 ≤ pA.length`!
                have hy' : (pB.support[b'.1 - pA.length]'(by omega)).1 = y := by simp [hbeq, hpB_start]
                rw [hy'] at hadj'
                have hno := walk_nth_nonadj_of_shortest pA hpA a'.1 pA.length (by omega) (by omega) (by omega)
                exact hno (by show G.Adj _ (pA.support[pA.length]'(by omega)).1; rw [hpA_end]; exact hadj')
              · -- `cyc b' ∈ B`, impossible since no edges between `A` and `B`!
                exact hAB_no_edge _ haA' _ (hpB_int (b'.1 - pA.length) (by omega) (by omega)) hadj'
          · omega
          · simp only [ha, hb, ↓reduceDIte] at hadj'
            exact walk_nth_nonadj_of_shortest pB hpB (a'.1 - pA.length) (b'.1 - pA.length)
              (by omega) (by omega) (by omega) hadj'
        · rintro (h | h)
          · have h1 := hsucc_adj i
            have hj_eq : j = ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
            exact hj_eq ▸ h1
          · have h1 := hsucc_adj j
            have hi_eq : i = ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
            exact G.symm (hi_eq ▸ h1)
    -- Claim 3: Apply IH to `G₁ = G[A ∪ S]` and `G₂ = G[B ∪ S]` to obtain simplicial vertices `u ∈ A`, `v ∈ B`!
    have get_simplicial : ∀ (C : Finset W) (c₀ : W) (d₀ : W),
        c₀ ∈ C → d₀ ∉ C → d₀ ∉ S → Disjoint C S →
        (∀ u ∈ C, ∀ v : W, G.Adj u v → v ∈ C ∨ v ∈ S) →
        ∃ u ∈ C, IsSimplicial G u := by
      intro C c₀ d₀ hc₀ hd₀C hd₀S hdisjCS hCbd
      let G₁ := G.induce (fun v => v ∈ C ∨ v ∈ S)
      have hG₁_card : Fintype.card {v : W // v ∈ C ∨ v ∈ S} < n := by
        rw [← hcard]
        have hlt : (C ∪ S).card < (Finset.univ : Finset W).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun heq => ?_⟩
          have hd_mem : d₀ ∈ C ∪ S := heq ▸ Finset.mem_univ d₀
          rcases Finset.mem_union.mp hd_mem with h | h
          · exact hd₀C h
          · exact hd₀S h
        have heq_c : Fintype.card {v : W // v ∈ C ∨ v ∈ S} = (C ∪ S).card := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr
            { toFun := fun x => ⟨x.1, Finset.mem_union.mpr x.2⟩
              invFun := fun x => ⟨x.1, Finset.mem_union.mp x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [heq_c]; simpa [Finset.card_univ] using hlt
      by_cases hG₁_top : G₁ = ⊤
      · -- Every vertex in `C` is simplicial in `G₁`, hence in `G`!
        refine ⟨c₀, hc₀, fun x hx y hy hne => ?_⟩
        have hxCS : x ∈ C ∨ x ∈ S := hCbd c₀ hc₀ x hx
        have hyCS : y ∈ C ∨ y ∈ S := hCbd c₀ hc₀ y hy
        have hne' : (⟨x, hxCS⟩ : {v : W // v ∈ C ∨ v ∈ S}) ≠ ⟨y, hyCS⟩ :=
          fun h => hne (congrArg Subtype.val h)
        have : G₁.Adj ⟨x, hxCS⟩ ⟨y, hyCS⟩ := by rw [hG₁_top]; exact hne'
        exact this
      · obtain ⟨u₁, u₂, hu12_ne, hu12_na, hsu₁, hsu₂⟩ :=
          ih _ hG₁_card G₁ rfl (isChordal_induce hch _) hG₁_top
        -- Since `S` is a clique and `¬ G.Adj u₁ u₂`, at least one of `u₁, u₂` lies in `C`!
        have hex_inC : ∃ u : {v : W // v ∈ C ∨ v ∈ S}, u.1 ∈ C ∧ IsSimplicial G₁ u := by
          rcases u₁.2 with h1 | h1
          · exact ⟨u₁, h1, hsu₁⟩
          · rcases u₂.2 with h2 | h2
            · exact ⟨u₂, h2, hsu₂⟩
            · exfalso
              exact hu12_na (hS_clique h1 h2 (fun h => hu12_ne (Subtype.ext h)))
        obtain ⟨u, huC, hsu⟩ := hex_inC
        refine ⟨u.1, huC, fun x hx y hy hne => ?_⟩
        have hxCS : x ∈ C ∨ x ∈ S := hCbd u.1 huC x hx
        have hyCS : y ∈ C ∨ y ∈ S := hCbd u.1 huC y hy
        exact hsu (show G₁.Adj u ⟨x, hxCS⟩ from hx) (show G₁.Adj u ⟨y, hyCS⟩ from hy)
          (fun h => hne (congrArg Subtype.val h))
    have hdisjAS : Disjoint A S := Finset.disjoint_left.mpr fun v hv => hA_no_S v hv
    have hdisjBS : Disjoint B S := Finset.disjoint_left.mpr fun v hv => hB_no_S v hv
    obtain ⟨u, huA, hsu⟩ :=
      get_simplicial A a b haA (Finset.disjoint_right.mp hdisj_AB hbB) hbS hdisjAS hA_boundary
    obtain ⟨v, hvB, hsv⟩ :=
      get_simplicial B b a hbB (Finset.disjoint_left.mp hdisj_AB haA) haS hdisjBS hB_boundary
    refine ⟨u, v, fun h => Finset.disjoint_left.mp hdisj_AB huA (h ▸ hvB), ?_, hsu, hsv⟩
    intro huv
    rcases hA_boundary u huA v huv with h | h
    · exact Finset.disjoint_left.mp hdisj_AB h hvB
    · exact hB_no_S v hvB h

/-- Every nonempty finite chordal graph has a simplicial vertex. -/
theorem exists_simplicial_of_chordal {G : SimpleGraph V} [Nonempty V] (hch : IsChordal G) :
    ∃ v : V, IsSimplicial G v := by
  by_cases htop : G = ⊤
  · obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨v, fun x _ y _ hne => by rw [htop]; exact hne⟩
  · obtain ⟨u, _, _, _, hsu, _⟩ := exists_two_nonadj_simplicial_of_chordal (Fintype.card V) G rfl hch htop
    exact ⟨u, hsu⟩

/-- Every finite chordal graph is perfect: `χ(G) = ω(G)`. -/
theorem chi_eq_cliqueNum_of_chordal :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
      Fintype.card W = n → IsChordal G → chi G = cliqueNum G := by
  intro n
  induction n with
  | zero =>
    intro W _ _ G _ hcard _
    have hempty : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    have h1 : chi G = 0 := (chi_eq_zero_iff G).mpr hempty
    have h2 : cliqueNum G = 0 := by
      rw [← Nat.le_zero, cliqueNum_le_iff]
      intro s _; rw [Finset.eq_empty_of_isEmpty s]; simp
    omega
  | succ m ih =>
    intro W _ _ G _ hcard hch
    have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    apply le_antisymm _ (cliqueNum_le_chi G)
    obtain ⟨v, hv⟩ := exists_simplicial_of_chordal hch
    let G' := G.induce (fun u => u ≠ v)
    have hcard' : Fintype.card {u : W // u ≠ v} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    have hchi' : chi G' = cliqueNum G' := ih G' hcard' (isChordal_induce hch _)
    have hω' : cliqueNum G' ≤ cliqueNum G := cliqueNum_induce_le G (fun u => u ≠ v)
    have hcol' : G'.Colorable (cliqueNum G) := (chi_le_iff G' (cliqueNum G)).mp (by omega)
    obtain ⟨c'⟩ := hcol'
    -- `insert v (G.neighborFinset v)` is a clique of size `G.degree v + 1 ≤ cliqueNum G`!
    have hcl_v : G.IsClique ((insert v (G.neighborFinset v) : Finset W) : Set W) := by
      intro x hx y hy hne_xy
      rw [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hne_xy rfl).elim
      · exact (G.mem_neighborFinset x y).mp hy
      · exact G.symm ((G.mem_neighborFinset y x).mp hx)
      · exact hv ((G.mem_neighborFinset v x).mp hx) ((G.mem_neighborFinset v y).mp hy) hne_xy
    have hdeg_lt : G.degree v < cliqueNum G := by
      have hle := card_le_cliqueNum hcl_v
      have hv_not : v ∉ G.neighborFinset v := fun h => G.loopless v ((G.mem_neighborFinset v v).mp h)
      rw [Finset.card_insert_of_notMem hv_not] at hle
      unfold SimpleGraph.degree
      omega
    -- Pick a color for `v` avoiding all colors on `G.neighborFinset v`!
    let used : Finset (Fin (cliqueNum G)) :=
      (G.neighborFinset v).attach.image (fun u =>
        c' ⟨u.1, (G.ne_of_adj ((G.mem_neighborFinset v u.1).mp u.2)).symm⟩)
    have hused_lt : used.card < Fintype.card (Fin (cliqueNum G)) := by
      rw [Fintype.card_fin]
      calc used.card ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
        _ = G.degree v := Finset.card_attach
        _ < cliqueNum G := hdeg_lt
    have hex : ∃ col : Fin (cliqueNum G), col ∉ used := by
      by_contra hall; push Not at hall
      have := Finset.card_le_card (show Finset.univ ⊆ used from fun x _ => hall x)
      rw [Finset.card_univ] at this; omega
    obtain ⟨col₀, hcol₀⟩ := hex
    rw [chi_le_iff]
    refine ⟨⟨fun u => if h : u = v then col₀ else c' ⟨u, h⟩, ?_⟩⟩
    intro x y hxy
    by_cases hx : x = v <;> by_cases hy : y = v
    · subst hx; subst hy; exact (G.loopless _ hxy).elim
    · simp only [hx, hy, ↓reduceDIte]
      intro heq
      apply hcol₀
      rw [Finset.mem_image]
      have hy_mem : y ∈ G.neighborFinset v := (G.mem_neighborFinset v y).mpr (hx ▸ hxy)
      exact ⟨⟨y, hy_mem⟩, Finset.mem_attach _ _, heq.symm⟩
    · simp only [hx, hy, ↓reduceDIte]
      intro heq
      apply hcol₀
      rw [Finset.mem_image]
      have hx_mem : x ∈ G.neighborFinset v := (G.mem_neighborFinset v x).mpr (G.symm (hy ▸ hxy))
      exact ⟨⟨x, hx_mem⟩, Finset.mem_attach _ _, heq⟩
    · simp only [hx, hy, ↓reduceDIte]
      exact c'.valid hxy

/-- **Reed's Conjecture for ALL Chordal Graphs**: `χ(G) = ω(G) ≤ reedBound G`. -/
theorem reed_of_chordal {G : SimpleGraph V} [DecidableRel G.Adj] (hch : IsChordal G) :
    chi G ≤ reedBound G := by
  rw [chi_eq_cliqueNum_of_chordal (Fintype.card V) G rfl hch]
  exact cliqueNum_le_reedBound G

/-! ### Bipartite, Split, and Co-bipartite graphs -/

/-- A graph is **bipartite** if it is `2`-colorable. -/
def IsBipartite (G : SimpleGraph V) : Prop :=
  G.Colorable 2

/-- **Reed's Conjecture for ALL Bipartite Graphs**. -/
theorem reed_of_bipartite {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : IsBipartite G) :
    chi G ≤ reedBound G := by
  by_cases hΔ : 1 ≤ maxDeg G
  · have h2 := two_le_cliqueNum_of_one_le_maxDeg hΔ
    have hchi2 : chi G ≤ 2 := (chi_le_iff G 2).mpr hbip
    unfold reedBound
    omega
  · have hΔ0 : maxDeg G = 0 := by omega
    have hrb : reedBound G = 1 := by
      have hle := cliqueNum_le_maxDeg_add_one G
      unfold reedBound; omega
    rw [hrb]
    exact (chi_le_maxDeg_add_one G).trans (by omega)

/-- A graph is **split** if its vertex set partitions into a clique `K` and an independent set `Kᶜ`. -/
def IsSplit (G : SimpleGraph V) : Prop :=
  ∃ K : Set V, G.IsClique K ∧ G.IsIndepSet Kᶜ

omit [Fintype V] [DecidableEq V] in
/-- Every split graph is chordal! -/
theorem isChordal_of_isSplit {G : SimpleGraph V} (hsp : IsSplit G) : IsChordal G := by
  rcases hsp with ⟨K, hK_cl, hK_ind⟩
  intro m hm ⟨f, hf_inj, hf_adj⟩
  -- At most 2 vertices of an induced `m`-cycle (`m ≥ 4`) can lie in the clique `K` (otherwise they form a triangle),
  -- AND no two consecutive vertices can lie in the independent set `Kᶜ`!
  -- Hence every vertex of `Kᶜ` on the cycle is followed by a vertex in `K`, so `|K ∩ cycle| ≥ ⌈m/2⌉`.
  -- Wait: if `f i ∈ Kᶜ`, then `f (i + 1) ∈ K` AND `f (i - 1) ∈ K` (since `Kᶜ` is independent!).
  -- For `m ≥ 4`, if `f 0 ∈ K`, `f 2` can't be in `K` (not adjacent to `f 0`!), so `f 2 ∈ Kᶜ`,
  -- which forces `f 1 ∈ K` AND `f 3 ∈ K`, so `f 0, f 1, f 3` are THREE vertices in `K`, hence `f 0 ~ f 3`!
  -- Wait: if `m = 4`, `f 0 ~ f 3` IS a cycle edge, then `f 1 ~ f 3` (both in `K`!) IS A CHORD!!
  have h1_lt : 1 < m := by omega
  have h2_lt : 2 < m := by omega
  have h3_lt : 3 < m := by omega
  let v0 : Fin m := ⟨0, by omega⟩
  let v1 : Fin m := ⟨1, h1_lt⟩
  let v2 : Fin m := ⟨2, h2_lt⟩
  let v3 : Fin m := ⟨3, h3_lt⟩
  have h01 : G.Adj (f v0) (f v1) := (hf_adj v0 v1).mpr (Or.inl (Nat.mod_eq_of_lt h1_lt))
  have h12 : G.Adj (f v1) (f v2) := (hf_adj v1 v2).mpr (Or.inl (Nat.mod_eq_of_lt h2_lt))
  have h23 : G.Adj (f v2) (f v3) := (hf_adj v2 v3).mpr (Or.inl (Nat.mod_eq_of_lt h3_lt))
  have h02 : ¬ G.Adj (f v0) (f v2) := by
    rw [hf_adj v0 v2]; push Not
    dsimp only [v0, v2]
    exact ⟨by rw [Nat.mod_eq_of_lt h1_lt]; omega, by rw [Nat.mod_eq_of_lt h3_lt]; omega⟩
  have h13 : ¬ G.Adj (f v1) (f v3) := by
    rw [hf_adj v1 v3]; push Not
    dsimp only [v1, v3]
    constructor
    · rw [Nat.mod_eq_of_lt h2_lt]; omega
    · by_cases hm4 : m = 4
      · rw [hm4]; decide
      · rw [Nat.mod_eq_of_lt (by omega : 4 < m)]; omega
  have hne02 : f v0 ≠ f v2 := fun h => by have := congrArg Fin.val (hf_inj h); dsimp [v0, v2] at this; omega
  have hne13 : f v1 ≠ f v3 := fun h => by have := congrArg Fin.val (hf_inj h); dsimp [v1, v3] at this; omega
  have hne01 : f v0 ≠ f v1 := fun h => by have := congrArg Fin.val (hf_inj h); dsimp [v0, v1] at this; omega
  have hne12 : f v1 ≠ f v2 := fun h => by have := congrArg Fin.val (hf_inj h); dsimp [v1, v2] at this; omega
  have hne23 : f v2 ≠ f v3 := fun h => by have := congrArg Fin.val (hf_inj h); dsimp [v2, v3] at this; omega
  by_cases h0K : f v0 ∈ K <;> by_cases h1K : f v1 ∈ K <;>
  by_cases h2K : f v2 ∈ K <;> by_cases h3K : f v3 ∈ K
  · exact h02 (hK_cl h0K h2K hne02)
  · exact h02 (hK_cl h0K h2K hne02)
  · exact h13 (hK_cl h1K h3K hne13)
  · exact hK_ind h2K h3K hne23 h23
  · exact h02 (hK_cl h0K h2K hne02)
  · exact h02 (hK_cl h0K h2K hne02)
  · exact hK_ind h1K h2K hne12 h12
  · exact hK_ind h1K h2K hne12 h12
  · exact h13 (hK_cl h1K h3K hne13)
  · let vm : Fin m := ⟨m - 1, by omega⟩
    have h0m : G.Adj (f v0) (f vm) := (hf_adj v0 vm).mpr (Or.inr (by
      dsimp only [v0, vm]
      have : (m - 1) + 1 = m := by omega
      rw [this, Nat.mod_self]))
    have hmK : f vm ∈ K := by
      by_contra hm_notK
      exact hK_ind h0K hm_notK (fun h => by have := congrArg Fin.val (hf_inj h); dsimp [v0, vm] at this; omega) h0m
    have h2m_ne : f v2 ≠ f vm := fun h => by have := congrArg Fin.val (hf_inj h); dsimp [v2, vm] at this; omega
    have h2m_adj : G.Adj (f v2) (f vm) := hK_cl h2K hmK h2m_ne
    rw [hf_adj v2 vm] at h2m_adj
    dsimp only [v2, vm] at h2m_adj
    rcases h2m_adj with h | h
    · rw [Nat.mod_eq_of_lt h3_lt] at h
      have hv3m : vm = v3 := Fin.ext (by dsimp [vm, v3]; omega)
      exact h3K (hv3m ▸ hmK)
    · have : (m - 1) + 1 = m := by omega
      rw [this, Nat.mod_self] at h
      omega
  · exact h13 (hK_cl h1K h3K hne13)
  · exact hK_ind h2K h3K hne23 h23
  · exact hK_ind h0K h1K hne01 h01
  · exact hK_ind h0K h1K hne01 h01
  · exact hK_ind h0K h1K hne01 h01
  · exact hK_ind h0K h1K hne01 h01

/-- **Reed's Conjecture for ALL Split Graphs** (also `χ(G) = ω(G)`). -/
theorem reed_of_split {G : SimpleGraph V} [DecidableRel G.Adj] (hsp : IsSplit G) :
    chi G ≤ reedBound G :=
  reed_of_chordal (isChordal_of_isSplit hsp)

/-- A graph is **co-bipartite** if its complement `Gᶜ` is bipartite. -/
def IsCoBipartite (G : SimpleGraph V) : Prop :=
  IsBipartite Gᶜ

/-- Every co-bipartite graph has independence number `α(G) ≤ 2`. -/
theorem indepNum_le_two_of_isCoBipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcb : IsCoBipartite G) : indepNum G ≤ 2 := by
  obtain ⟨c⟩ := hcb
  rw [indepNum_le_iff]
  intro s hs
  -- On an independent set `s` of `G` (= clique of `Gᶜ`), `c : V → Fin 2` is injective!
  have hinj : Set.InjOn c (s : Set V) := fun u hu v hv heq => by
    by_contra hne
    exact c.valid ⟨hne, hs hu hv hne⟩ heq
  have h1 : (s.image c).card = s.card := Finset.card_image_of_injOn hinj
  rw [← h1]
  exact (Finset.card_le_univ (s.image c)).trans (by simp)

/-- **Reed's Conjecture for ALL Co-bipartite Graphs**. -/
theorem reed_of_coBipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcb : IsCoBipartite G) : chi G ≤ reedBound G :=
  reed_of_indep_le_two (indepNum_le_two_of_isCoBipartite hcb)

/-! ### Cographs / `P₄`-free graphs and Seinsche's Theorem (1974) -/

/-- A graph is **`P₄`-free (a cograph)** if it contains no induced path on `4` vertices. -/
def IsP4Free (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V,
    G.Adj a b → G.Adj b c → G.Adj c d →
    a ≠ c → b ≠ d → a ≠ d →
    G.Adj a c ∨ G.Adj a d ∨ G.Adj b d

omit [Fintype V] [DecidableEq V] in
lemma isP4Free_induce {G : SimpleGraph V} (h : IsP4Free G) (P : V → Prop) :
    IsP4Free (G.induce P) :=
  fun a b c d hab hbc hcd hac hbd had =>
    h a.1 b.1 c.1 d.1 hab hbc hcd
      (fun heq => hac (Subtype.ext heq))
      (fun heq => hbd (Subtype.ext heq))
      (fun heq => had (Subtype.ext heq))

omit [Fintype V] [DecidableEq V] in
lemma isP4Free_compl {G : SimpleGraph V} (h : IsP4Free G) : IsP4Free Gᶜ := by
  intro a b c d hab hbc hcd hac hbd had
  by_contra hno
  push Not at hno
  -- `Gᶜ` has edges `a~b, b~c, c~d` and non-edges `a≁c, a≁d, b≁d`.
  -- So `G` has edges `c~a`, `a~d`, `d~b` (i.e. path `c - a - d - b`!) and non-edges `c≁d, c≁b, a≁b`!
  have hca : G.Adj c a := by
    by_contra hna; exact hno.1 ⟨hac, fun h' => hna (G.symm h')⟩
  have had_G : G.Adj a d := by
    by_contra hna; exact hno.2.1 ⟨had, hna⟩
  have hdb : G.Adj d b := by
    by_contra hna; exact hno.2.2 ⟨hbd, fun h' => hna (G.symm h')⟩
  rcases h c a d b hca had_G hdb hcd.1 hab.1 hbc.1.symm with h1 | h1 | h1
  · exact hcd.2 h1
  · exact hbc.2 (G.symm h1)
  · exact hab.2 h1

private lemma seinsche_step {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (hcard2 : 2 ≤ Fintype.card W) (hp4 : IsP4Free G) (hconn : G.Connected) (hconnC : Gᶜ.Connected)
    (v : W) (hdisc : ¬ (G.induce (fun u => u ≠ v)).Connected) : False := by
  classical
  have hex_nonadj : ∃ b₀ : W, b₀ ≠ v ∧ ¬ G.Adj v b₀ := by
    by_contra hall; push Not at hall
    have hne_v : ∃ w : W, w ≠ v := by
      by_contra hno; push Not at hno
      have : Fintype.card W ≤ 1 := Fintype.card_le_one_iff.mpr fun x y => (hno x).trans (hno y).symm
      omega
    obtain ⟨w, hwv⟩ := hne_v
    obtain ⟨p⟩ := hconnC.preconnected v w
    cases p with
    | nil => exact hwv rfl
    | @cons _ u _ hvu _ => exact hvu.2 (hall u hvu.1.symm)
  obtain ⟨b₀, hb₀v, hvb₀⟩ := hex_nonadj
  obtain ⟨C₁, hb₀C₁, hC₁⟩ := isCutComponent_of_component_delete v hdisc b₀ hb₀v
  obtain ⟨a₀, ha₀C₁, hva₀⟩ := hC₁.exists_adj_in hconn
  obtain ⟨p⟩ := hC₁.connected.preconnected ⟨a₀, ha₀C₁⟩ ⟨b₀, hb₀C₁⟩
  obtain ⟨a, b, q, hq, hab, hb_na⟩ :=
    walk_prefix_before_enter p (Q := fun z : {w : W // w ∈ C₁} => ¬ G.Adj v z.1)
      (not_not.mpr hva₀) ⟨⟨b₀, hb₀C₁⟩, p.end_mem_support, hvb₀⟩
  have hva : G.Adj v a.1 := not_not.mp (hq a q.end_mem_support)
  obtain ⟨c₀, hc₀v, hc₀C₁⟩ := hC₁.outside_nonempty
  obtain ⟨C₂, hc₀C₂, hC₂⟩ := isCutComponent_of_component_delete v hdisc c₀ hc₀v
  obtain ⟨c, hcC₂, hvc⟩ := hC₂.exists_adj_in hconn
  have hc_not_C₁ : c ∉ C₁ := by
    intro hcC₁
    obtain ⟨r⟩ := hC₂.connected.preconnected ⟨c₀, hc₀C₂⟩ ⟨c, hcC₂⟩
    obtain ⟨s, t, r', hr', hst, htC₁⟩ :=
      walk_prefix_before_enter r (Q := fun z : {w : W // w ∈ C₂} => z.1 ∈ C₁)
        hc₀C₁ ⟨⟨c, hcC₂⟩, r.end_mem_support, hcC₁⟩
    rcases hC₁.boundary t.1 htC₁ s.1 (G.symm hst) with h | h
    · exact hr' s r'.end_mem_support h
    · exact hC₂.not_mem (h ▸ s.2)
  have hca_na : ¬ G.Adj c a.1 := fun h => by
    rcases hC₁.boundary a.1 a.2 c (G.symm h) with h' | h'
    · exact hc_not_C₁ h'
    · exact hC₂.not_mem (h' ▸ hcC₂)
  have hcb_na : ¬ G.Adj c b.1 := fun h => by
    rcases hC₁.boundary b.1 b.2 c (G.symm h) with h' | h'
    · exact hc_not_C₁ h'
    · exact hC₂.not_mem (h' ▸ hcC₂)
  have hca_ne : c ≠ a.1 := fun h => hc_not_C₁ (h ▸ a.2)
  have hcb_ne : c ≠ b.1 := fun h => hc_not_C₁ (h ▸ b.2)
  have hvb_ne : v ≠ b.1 := fun h => hC₁.not_mem (h ▸ b.2)
  rcases hp4 c v a.1 b.1 (G.symm hvc) hva hab hca_ne hvb_ne hcb_ne with h | h | h
  · exact hca_na h
  · exact hcb_na h
  · exact hb_na h

/-- **Seinsche's Theorem (1974)**:
Every `P₄`-free finite graph on `≥ 2` vertices is either disconnected or has a disconnected complement! -/
theorem seinsche_theorem :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W),
      Fintype.card W = n → 2 ≤ n → IsP4Free G →
      ¬ G.Connected ∨ ¬ Gᶜ.Connected := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h2; omega
  | succ m ih =>
    intro W _ _ G hcard h2 hp4
    by_cases hm2 : m < 2
    · -- `|W| = 2`: two distinct vertices `u, v`; either `G.Adj u v` (so `Gᶜ` disconnected) or `¬ G.Adj u v` (`G` disconnected)!
      have hcard2 : Fintype.card W = 2 := by omega
      obtain ⟨u⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
      obtain ⟨v, hvu⟩ : ∃ v : W, v ≠ u := by
        by_contra hall; push Not at hall
        have : Fintype.card W ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (hall a).trans (hall b).symm
        omega
      have hall_uv : ∀ w : W, w = u ∨ w = v := by
        intro w
        by_contra hne; push Not at hne
        have hsub : ({u, v, w} : Finset W) ⊆ Finset.univ := Finset.subset_univ _
        have h3 : ({u, v, w} : Finset W).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hne.2)]
          simp [hvu.symm, Ne.symm hne.1]
        have := Finset.card_le_card hsub
        rw [Finset.card_univ] at this
        omega
      by_cases huv : G.Adj u v
      · right; intro hconnC
        obtain ⟨p⟩ := hconnC.preconnected u v
        cases p with
        | nil => exact hvu rfl
        | @cons _ w _ huw _ =>
          rcases hall_uv w with rfl | rfl
          · exact huw.1 rfl
          · exact huw.2 huv
      · left; intro hconn
        obtain ⟨p⟩ := hconn.preconnected u v
        cases p with
        | nil => exact hvu rfl
        | @cons _ w _ huw _ =>
          rcases hall_uv w with rfl | rfl
          · exact G.loopless _ huw
          · exact huv huw
    · -- `|W| ≥ 3`: delete any vertex `v`, apply IH to `G - {v}` (`|W| - 1 ≥ 2`)!
      by_contra hboth
      push Not at hboth
      obtain ⟨hconn, hconnC⟩ := hboth
      obtain ⟨v⟩ := hconn.nonempty
      let H := G.induce (fun u => u ≠ v)
      have hHcard : Fintype.card {u : W // u ≠ v} = m := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
      rcases ih H hHcard (by omega) (isP4Free_induce hp4 _) with hHdisc | hHCdisc
      · exact seinsche_step G (by rw [hcard]; omega) hp4 hconn hconnC v hHdisc
      · have hEq : Hᶜ = Gᶜ.induce (fun u => u ≠ v) := by
          ext a b
          simp only [H, SimpleGraph.compl_adj, SimpleGraph.induce_adj]
          exact ⟨fun ⟨hne, hna⟩ => ⟨fun h => hne (Subtype.ext h), hna⟩,
                 fun ⟨hne, hna⟩ => ⟨fun h => hne (congrArg Subtype.val h), hna⟩⟩
        rw [hEq] at hHCdisc
        have hGcc : Gᶜᶜ.Connected := by rwa [SimpleGraph.compl_compl]
        exact seinsche_step Gᶜ (by rw [hcard]; omega) (isP4Free_compl hp4) hconnC hGcc v hHCdisc

/-- Every `P₄`-free graph (cograph) is perfect: `χ(G) = ω(G)`. -/
theorem chi_eq_cliqueNum_of_p4Free :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
      Fintype.card W = n → IsP4Free G → chi G = cliqueNum G := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ G _ hcard hp4
    classical
    by_cases h0 : n = 0
    · have hempty : IsEmpty W := Fintype.card_eq_zero_iff.mp (hcard.trans h0)
      have h1 := (chi_eq_zero_iff G).mpr hempty
      have h2 : cliqueNum G = 0 := by
        rw [← Nat.le_zero, cliqueNum_le_iff]; intro s _
        rw [Finset.eq_empty_of_isEmpty s]; simp
      omega
    · by_cases h1 : n = 1
      · have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
        have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have hbot : G = ⊥ := by
          ext u v; simp only [SimpleGraph.bot_adj, iff_false]
          rw [Subsingleton.elim u v]; exact G.loopless v
        have hchi : chi G ≤ 1 := (chi_le_iff G 1).mpr ((SimpleGraph.colorable_one_iff G).mpr hbot)
        have hω : 1 ≤ cliqueNum G := one_le_cliqueNum G
        have hle := cliqueNum_le_chi G
        omega
      · -- `n ≥ 2`: apply Seinsche's Theorem!
        apply le_antisymm _ (cliqueNum_le_chi G)
        rcases seinsche_theorem n G hcard (by omega) hp4 with hdisc | hdiscC
        · -- Case 1: `G` is disconnected! Color each connected component `c` with `ω(c) ≤ ω(G)` colors!
          apply chi_le_of_forall_component
          intro c
          let _ := Classical.decPred c.supp
          have hcard_lt : Fintype.card {v : W // c.supp v} < n := by
            by_contra hge
            have hle : Fintype.card {v : W // c.supp v} ≤ Fintype.card W := Fintype.card_subtype_le c.supp
            have heq : Fintype.card {v : W // c.supp v} = Fintype.card W := by omega
            have hall : ∀ v : W, c.supp v := by
              have huniv : Finset.univ.filter c.supp = Finset.univ := by
                apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
                rw [Finset.card_univ, ← Fintype.card_subtype, heq]
              intro v
              exact (Finset.mem_filter.mp (huniv.symm ▸ Finset.mem_univ v)).2
            apply hdisc
            obtain ⟨u₀, hu₀⟩ := Quotient.exists_rep c
            refine ⟨⟨u₀⟩, fun a b => ?_⟩
            have ha := SimpleGraph.connectedComponentMk_eq_iff.mp ((hall a).trans hu₀.symm)
            have hb := SimpleGraph.connectedComponentMk_eq_iff.mp ((hall b).trans hu₀.symm)
            exact ha.trans hb.symm
          have hih := ih _ hcard_lt c.toSimpleGraph rfl (isP4Free_induce hp4 _)
          rw [hih]
          exact cliqueNum_induce_le G c.supp
        · -- Case 2: `Gᶜ` is disconnected! Partition `W` into a component `A` of `Gᶜ` and `B = W \ A`!
          -- ALL edges between `A` and `B` exist in `G`!
          have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
          obtain ⟨v₀⟩ := hne
          let c₀ := Gᶜ.connectedComponentMk v₀
          let A : W → Prop := c₀.supp
          let B : W → Prop := fun v => ¬ c₀.supp v
          have hA_ne : ∃ u : W, A u := ⟨v₀, rfl⟩
          have hB_ne : ∃ w : W, B w := by
            by_contra hall; push Not at hall
            apply hdiscC
            refine ⟨⟨v₀⟩, fun a b => ?_⟩
            have ha := SimpleGraph.connectedComponentMk_eq_iff.mp (not_not.mp (hall a))
            have hb := SimpleGraph.connectedComponentMk_eq_iff.mp (not_not.mp (hall b))
            exact ha.trans hb.symm
          obtain ⟨w₀, hw₀⟩ := hB_ne
          have hcardA : Fintype.card {v : W // A v} < n := by
            rw [← hcard, Fintype.card_subtype]
            have hlt : (Finset.univ.filter A).card < (Finset.univ : Finset W).card := by
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.subset_univ _, fun heq => ?_⟩
              exact hw₀ (Finset.mem_filter.mp (heq ▸ Finset.mem_univ w₀)).2
            simpa [Finset.card_univ] using hlt
          have hcardB : Fintype.card {v : W // B v} < n := by
            rw [← hcard, Fintype.card_subtype]
            have hlt : (Finset.univ.filter B).card < (Finset.univ : Finset W).card := by
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.subset_univ _, fun heq => ?_⟩
              have hBv₀ : B v₀ := (Finset.mem_filter.mp (heq ▸ Finset.mem_univ v₀)).2
              exact hBv₀ rfl
            simpa [Finset.card_univ] using hlt
          let GA := G.induce A
          let GB := G.induce B
          have hchiA := ih _ hcardA GA rfl (isP4Free_induce hp4 A)
          have hchiB := ih _ hcardB GB rfl (isP4Free_induce hp4 B)
          -- `ω(G) ≥ ω(GA) + ω(GB)` because every vertex of `A` is adjacent in `G` to every vertex of `B`!
          have hall_adj_AB : ∀ u v : W, A u → B v → G.Adj u v := by
            intro u v hu hv
            have hne_uv : u ≠ v := fun h => hv (h ▸ hu)
            by_contra hna
            have hreach : Gᶜ.Reachable u v := SimpleGraph.reachable_of_adj ⟨hne_uv, hna⟩
            have heq : Gᶜ.connectedComponentMk v = c₀ :=
              (SimpleGraph.connectedComponentMk_eq_iff.mpr hreach.symm).trans hu
            exact hv heq
          have hω_sum : cliqueNum GA + cliqueNum GB ≤ cliqueNum G := by
            obtain ⟨sA, hsA, hcard_sA⟩ := exists_clique_card_eq_cliqueNum GA
            obtain ⟨sB, hsB, hcard_sB⟩ := exists_clique_card_eq_cliqueNum GB
            let tA : Finset W := sA.image Subtype.val
            let tB : Finset W := sB.image Subtype.val
            have hdisj : Disjoint tA tB := by
              rw [Finset.disjoint_left]; intro x hxA hxB
              rcases Finset.mem_image.mp hxA with ⟨a, _, rfl⟩
              rcases Finset.mem_image.mp hxB with ⟨b, _, heq⟩
              exact b.2 (heq ▸ a.2)
            have hcl : G.IsClique ((tA ∪ tB : Finset W) : Set W) := by
              intro x hx y hy hne_xy
              rw [Finset.mem_coe, Finset.mem_union] at hx hy
              rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
              · rcases Finset.mem_image.mp hxA with ⟨a, ha, rfl⟩
                rcases Finset.mem_image.mp hyA with ⟨b, hb, rfl⟩
                exact hsA ha hb (fun h => hne_xy (congrArg Subtype.val h))
              · rcases Finset.mem_image.mp hxA with ⟨a, _, rfl⟩
                rcases Finset.mem_image.mp hyB with ⟨b, _, rfl⟩
                exact hall_adj_AB a.1 b.1 a.2 b.2
              · rcases Finset.mem_image.mp hxB with ⟨a, _, rfl⟩
                rcases Finset.mem_image.mp hyA with ⟨b, _, rfl⟩
                exact G.symm (hall_adj_AB b.1 a.1 b.2 a.2)
              · rcases Finset.mem_image.mp hxB with ⟨a, ha, rfl⟩
                rcases Finset.mem_image.mp hyB with ⟨b, hb, rfl⟩
                exact hsB ha hb (fun h => hne_xy (congrArg Subtype.val h))
            have hle := card_le_cliqueNum hcl
            rw [Finset.card_union_of_disjoint hdisj,
              Finset.card_image_of_injective _ Subtype.val_injective,
              Finset.card_image_of_injective _ Subtype.val_injective,
              hcard_sA, hcard_sB] at hle
            exact hle
          -- Combine colorings of `GA` (`ω(GA)` colors) and `GB` (`ω(GB)` colors) into `ω(GA) + ω(GB)` colors!
          obtain ⟨cA⟩ := (chi_le_iff GA (cliqueNum GA)).mp (le_of_eq hchiA)
          obtain ⟨cB⟩ := (chi_le_iff GB (cliqueNum GB)).mp (le_of_eq hchiB)
          have hcol : G.Colorable (cliqueNum GA + cliqueNum GB) := by
            refine ⟨⟨fun v => if hv : A v then
                ⟨(cA ⟨v, hv⟩).1, by omega⟩
              else
                ⟨cliqueNum GA + (cB ⟨v, hv⟩).1, by omega⟩, ?_⟩⟩
            intro u v huv
            by_cases hu : A u <;> by_cases hv : A v
            · simp only [hu, hv, ↓reduceDIte]
              intro heq
              have hval := congrArg Fin.val heq
              dsimp only at hval
              exact cA.valid (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv (Fin.ext hval)
            · simp only [hu, hv, ↓reduceDIte]
              intro heq
              have hval := congrArg Fin.val heq
              dsimp only at hval
              have := (cA ⟨u, hu⟩).2
              omega
            · simp only [hu, hv, ↓reduceDIte]
              intro heq
              have hval := congrArg Fin.val heq
              dsimp only at hval
              have := (cA ⟨v, hv⟩).2
              omega
            · simp only [hu, hv, ↓reduceDIte]
              intro heq
              have hval := congrArg Fin.val heq
              dsimp only at hval
              exact cB.valid (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv (Fin.ext (by omega))
          exact ((chi_le_iff G _).mpr hcol).trans hω_sum

/-- **Reed's Conjecture for ALL Cographs / `P₄`-free Graphs**: `χ(G) = ω(G) ≤ reedBound G`. -/
theorem reed_of_cograph {G : SimpleGraph V} [DecidableRel G.Adj] (hp4 : IsP4Free G) :
    chi G ≤ reedBound G := by
  rw [chi_eq_cliqueNum_of_p4Free (Fintype.card V) G rfl hp4]
  exact cliqueNum_le_reedBound G

end GraphClasses

end ReedBound
