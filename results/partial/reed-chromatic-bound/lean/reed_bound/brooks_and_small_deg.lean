import reed_bound.statement

/-!
# Brooks's Theorem (Lovász 1975) and Small-Degree / High-Clique Reed Bounds

This module proves **Brooks's Theorem** completely unconditionally via Lovász's 1975 proof
using:
1. Reverse-BFS distance ordering (`exists_reverse_bfs_order`),
2. Non-regular greedy coloring (`colorable_of_connected_exists_deg_lt`),
3. Minimal cut-component decomposition (`exists_minimal_cut_component`),
4. The **Lovász Cherry Lemma** (`exists_lovasz_cherry`),
5. Full `Δ = 2` structure and `2`-colorability for non-odd-cycles
   (`colorable_two_of_maxDeg_le_two_not_odd_cycle`),
6. Unconditional Reed's Conjecture for:
   - all graphs with `ω(G) ≥ Δ(G) - 1` (`reed_of_clique_ge_maxDeg_sub_one`),
   - all graphs with `Δ(G) ≥ 3` and `ω(G) ≥ Δ(G) - 2` (`reed_of_clique_ge_maxDeg_sub_two`),
   - **all graphs with `Δ(G) ≤ 4`** (`reed_of_maxDegree_le_four`),
   - all graphs with `Δ(G) = 5` and `ω(G) ≥ 3` (`reed_of_maxDegree_five_and_triangle`).
-/

namespace ReedBound

open Finset

/-! ## Section 1: Walk prefix/suffix lemmas -/

section WalkHelpers

variable {V : Type*}

/-- If a walk starts outside `Q` and eventually enters `Q`, it has a prefix staying outside `Q`
whose endpoint is adjacent to a vertex in `Q`. -/
lemma walk_prefix_before_enter {G : SimpleGraph V} {Q : V → Prop}
    {u v : V} (p : G.Walk u v) (hu : ¬ Q u) (hex : ∃ x ∈ p.support, Q x) :
    ∃ (a b : V) (q : G.Walk u a), (∀ z ∈ q.support, ¬ Q z) ∧ G.Adj a b ∧ Q b := by
  induction p with
  | nil =>
    rcases hex with ⟨x, hx, hqx⟩
    simp only [SimpleGraph.Walk.support, List.mem_singleton] at hx
    exact (hu (hx ▸ hqx)).elim
  | @cons u' v' w' hadj rest ih =>
    by_cases hv' : Q v'
    · refine ⟨u', v', SimpleGraph.Walk.nil, ?_, hadj, hv'⟩
      intro z hz
      simp only [SimpleGraph.Walk.support, List.mem_singleton] at hz
      exact hz ▸ hu
    · have hex' : ∃ x ∈ rest.support, Q x := by
        rcases hex with ⟨x, hx, hqx⟩
        simp only [SimpleGraph.Walk.support, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact (hu hqx).elim
        · exact ⟨x, hx, hqx⟩
      obtain ⟨a, b, q, hq, hab, hqb⟩ := ih hv' hex'
      refine ⟨a, b, SimpleGraph.Walk.cons hadj q, ?_, hab, hqb⟩
      intro z hz
      simp only [SimpleGraph.Walk.support, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hu
      · exact hq z hz

lemma mem_support_reverseAux {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (acc : G.Walk u w) (x : V) :
    x ∈ (p.reverseAux acc).support ↔ x ∈ p.support ∨ x ∈ acc.support := by
  induction p generalizing w with
  | nil =>
    simp only [SimpleGraph.Walk.reverseAux, SimpleGraph.Walk.support, List.mem_singleton]
    constructor
    · intro hx; exact Or.inr hx
    · rintro (rfl | hx)
      · exact acc.start_mem_support
      · exact hx
  | @cons u' v' w' hadj rest ih =>
    simp only [SimpleGraph.Walk.reverseAux, SimpleGraph.Walk.support, List.mem_cons]
    rw [ih]
    simp only [SimpleGraph.Walk.support, List.mem_cons]
    have hv' := rest.start_mem_support
    have hu' := acc.start_mem_support
    constructor
    · rintro (h | rfl | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inr hv')
      · exact Or.inr h
    · rintro ((rfl | h) | h)
      · exact Or.inr (Or.inr hu')
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

lemma mem_support_reverse {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (x : V) :
    x ∈ p.reverse.support ↔ x ∈ p.support := by
  unfold SimpleGraph.Walk.reverse
  rw [mem_support_reverseAux]
  simp only [SimpleGraph.Walk.support, List.mem_singleton]
  exact ⟨fun h => h.elim id (fun hx => hx ▸ p.start_mem_support), Or.inl⟩

/-- If a walk ends outside `Q` and visits `Q`, it has a suffix starting at a neighbor of `Q`
and staying outside `Q`. -/
lemma walk_suffix_after_last {G : SimpleGraph V} {Q : V → Prop}
    {u v : V} (p : G.Walk u v) (hv : ¬ Q v) (hex : ∃ x ∈ p.support, Q x) :
    ∃ (a b : V) (q : G.Walk b v), Q a ∧ G.Adj a b ∧ (∀ z ∈ q.support, ¬ Q z) := by
  have hex_rev : ∃ x ∈ p.reverse.support, Q x := by
    rcases hex with ⟨x, hx, hqx⟩
    exact ⟨x, (mem_support_reverse p x).mpr hx, hqx⟩
  obtain ⟨b, a, q, hq, hba, hqa⟩ := walk_prefix_before_enter p.reverse hv hex_rev
  refine ⟨a, b, q.reverse, hqa, G.symm hba, ?_⟩
  intro z hz
  exact hq z ((mem_support_reverse q z).mp hz)

/-- In a connected non-complete graph, there exist `x, y, z` with `x ~ y`, `x ~ z`, `y ≠ z`, `¬ (y ~ z)`. -/
lemma exists_cherry_of_connected_ne_top {G : SimpleGraph V}
    (hconn : G.Connected) (hntop : G ≠ ⊤) :
    ∃ x y z : V, G.Adj x y ∧ G.Adj x z ∧ y ≠ z ∧ ¬ G.Adj y z := by
  have hex_na : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b := by
    by_contra hall
    push Not at hall
    apply hntop
    ext u v
    simp only [SimpleGraph.top_adj]
    exact ⟨fun h => G.ne_of_adj h, fun hne => hall u v hne⟩
  obtain ⟨a, b, hab, hna⟩ := hex_na
  obtain ⟨p, hp⟩ := G.exists_walk_length_eq_dist (hconn.preconnected a b)
  cases p with
  | nil => exact (hab rfl).elim
  | @cons _ x _ hax q =>
    cases q with
    | nil => exact (hna hax).elim
    | @cons _ z _ hxz r =>
      refine ⟨x, a, z, G.symm hax, hxz, ?_, ?_⟩
      · intro haz_eq
        subst haz_eq
        have hle := G.dist_le_length r
        have hlen : (SimpleGraph.Walk.cons hax (SimpleGraph.Walk.cons hxz r)).length = r.length + 2 := rfl
        omega
      · intro haz
        have hle := G.dist_le_length (SimpleGraph.Walk.cons haz r)
        have hlen1 : (SimpleGraph.Walk.cons haz r).length = r.length + 1 := rfl
        have hlen2 : (SimpleGraph.Walk.cons hax (SimpleGraph.Walk.cons hxz r)).length = r.length + 2 := rfl
        omega

end WalkHelpers

/-! ## Section 2: Reverse-BFS distance ordering and greedy coloring -/

section ReverseBFS

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Reverse-BFS ordering of a connected finite graph rooted at `r`:
`r` is placed last, and every vertex `v ≠ r` has an adjacent vertex later in the ordering. -/
theorem exists_reverse_bfs_order {G : SimpleGraph V} (hconn : G.Connected) (r : V) :
    ∃ ord : Fin (Fintype.card V) ≃ V,
      (∀ i : Fin (Fintype.card V), ord i ≠ r →
        ∃ j : Fin (Fintype.card V), i.1 < j.1 ∧ G.Adj (ord i) (ord j)) ∧
      (∀ i : Fin (Fintype.card V), ord i = r → i.1 + 1 = Fintype.card V) := by
  classical
  let M : ℕ := Finset.univ.sup (fun v : V => G.dist r v)
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let n : ℕ := Fintype.card V
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr hconn.nonempty
  let score : V → ℕ := fun v => (M - G.dist r v) * n + (eV v).1
  have hdist_le : ∀ v : V, G.dist r v ≤ M :=
    fun v => Finset.le_sup (f := fun u => G.dist r u) (Finset.mem_univ v)
  have hscore_inj : Function.Injective score := by
    intro u v huv
    dsimp only [score] at huv
    have hu : (eV u).1 < n := (eV u).2
    have hv : (eV v).1 < n := (eV v).2
    have heq_rem : (eV u).1 = (eV v).1 := by
      have h1 : ((M - G.dist r u) * n + (eV u).1) % n = (eV u).1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu]
      have h2 : ((M - G.dist r v) * n + (eV v).1) % n = (eV v).1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv]
      rw [← h1, huv, h2]
    exact eV.injective (Fin.ext heq_rem)
  have hscore_lt_of_dist : ∀ u v : V, G.dist r v < G.dist r u → score u < score v := by
    intro u v hlt
    dsimp only [score]
    have h1 : M - G.dist r u < M - G.dist r v := by
      have := hdist_le u
      omega
    have hu : (eV u).1 < n := (eV u).2
    have hmul : (M - G.dist r u + 1) * n ≤ (M - G.dist r v) * n :=
      Nat.mul_le_mul_right n h1
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  let S : Finset ℕ := Finset.univ.image score
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injective _ hscore_inj, Finset.card_univ]
  let isoS : Fin n ≃o {x : ℕ // x ∈ S} := S.orderIsoOfFin hScard
  let scoreEquiv : V ≃ {x : ℕ // x ∈ S} :=
    Equiv.ofBijective (fun v => ⟨score v, Finset.mem_image_of_mem score (Finset.mem_univ v)⟩)
      ⟨fun u v h => hscore_inj (Subtype.mk.inj h),
       fun ⟨y, hy⟩ => by
         rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
         exact ⟨v, rfl⟩⟩
  let ord : Fin n ≃ V := isoS.toEquiv.trans scoreEquiv.symm
  have hord_score : ∀ i : Fin n, score (ord i) = (isoS i).1 := by
    intro i
    have h1 : scoreEquiv (ord i) = isoS i := scoreEquiv.apply_symm_apply (isoS i)
    exact congrArg Subtype.val h1
  have hord_lt_iff : ∀ i j : Fin n, i.1 < j.1 ↔ score (ord i) < score (ord j) := by
    intro i j
    rw [hord_score i, hord_score j]
    exact (isoS.lt_iff_lt (x := i) (y := j)).symm
  refine ⟨ord, ?_, ?_⟩
  · intro i hi
    obtain ⟨w, hadj, hdist⟩ := G.exists_adj_dist_lt (hconn.preconnected r (ord i)) hi
    refine ⟨ord.symm w, ?_, ?_⟩
    · rw [hord_lt_iff, ord.apply_symm_apply]
      exact hscore_lt_of_dist (ord i) w hdist
    · simpa using hadj
  · intro i hi
    by_contra hne
    have hlt_n : i.1 + 1 < n := by omega
    let j : Fin n := ⟨i.1 + 1, hlt_n⟩
    have hij : i.1 < j.1 := by dsimp [j]; omega
    have hsc : score (ord i) < score (ord j) := (hord_lt_iff i j).mp hij
    have hj_ne_r : ord j ≠ r := by
      intro hjeq
      have : i = j := ord.injective (hi.trans hjeq.symm)
      have : i.1 = j.1 := congrArg Fin.val this
      omega
    have hdist_pos : 0 < G.dist r (ord j) := by
      by_contra h0
      have h0' : G.dist r (ord j) = 0 := by omega
      exact hj_ne_r ((G.dist_eq_zero_iff (hconn.preconnected r (ord j))).mp h0').symm
    have hlt_r : score (ord j) < score r :=
      hscore_lt_of_dist (ord j) r (by rw [G.dist_self]; exact hdist_pos)
    rw [hi] at hsc
    omega

/-- Non-regular connected Brooks case: if `G` is connected, `∀ v, deg v ≤ k`, and some vertex `r`
has `deg r < k`, then `G` is `k`-colorable. -/
theorem colorable_of_connected_exists_deg_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {k : ℕ} (hle : ∀ v : V, G.degree v ≤ k)
    (r : V) (hr : G.degree r < k) : G.Colorable k := by
  obtain ⟨ord, hparent, _⟩ := exists_reverse_bfs_order hconn r
  refine colorable_of_order ord ?_
  intro i
  let prev := Finset.univ.filter (fun j : Fin (Fintype.card V) =>
    j.1 < i.1 ∧ G.Adj (ord j) (ord i))
  by_cases hir : ord i = r
  · have hsub : prev.image ord ⊆ G.neighborFinset r := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
      rw [G.mem_neighborFinset, ← hir]
      exact G.symm (Finset.mem_filter.mp hj).2.2
    have hcard : prev.card ≤ G.degree r := by
      unfold SimpleGraph.degree
      rw [← Finset.card_image_of_injective prev ord.injective]
      exact Finset.card_le_card hsub
    change prev.card < k
    omega
  · obtain ⟨j₀, hij₀, hadj₀⟩ := hparent i hir
    have hsub : prev.image ord ⊆ (G.neighborFinset (ord i)).erase (ord j₀) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_erase, G.mem_neighborFinset]
      refine ⟨?_, G.symm hj.2.2⟩
      intro heq
      have hjj : j = j₀ := ord.injective heq
      subst hjj
      omega
    have hj₀_mem : ord j₀ ∈ G.neighborFinset (ord i) :=
      (G.mem_neighborFinset _ _).mpr hadj₀
    have hcard : prev.card ≤ G.degree (ord i) - 1 := by
      unfold SimpleGraph.degree
      rw [← Finset.card_image_of_injective prev ord.injective]
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hj₀_mem] at h1
      exact h1
    have hdeg_pos : 1 ≤ G.degree (ord i) := by
      unfold SimpleGraph.degree
      exact Finset.card_pos.mpr ⟨ord j₀, hj₀_mem⟩
    have hdeg := hle (ord i)
    change prev.card < k
    omega

/-- Cherry coloring lemma: if `∀ v, deg v ≤ k`, `x ~ y`, `x ~ z`, `y ≠ z`, `¬ (y ~ z)`,
and `G - {y, z}` is connected, then `G` is `k`-colorable. -/
theorem colorable_of_cherry {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hle : ∀ v : V, G.degree v ≤ k)
    {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz_ne : y ≠ z) (hyz_na : ¬ G.Adj y z)
    (hconn : (G.induce (fun v => v ≠ y ∧ v ≠ z)).Connected) :
    G.Colorable k := by
  let P : V → Prop := fun v => v ≠ y ∧ v ≠ z
  let H := G.induce P
  have hxP : P x := ⟨G.ne_of_adj hxy, G.ne_of_adj hxz⟩
  let x' : {v : V // P v} := ⟨x, hxP⟩
  obtain ⟨ord, hparent, hlast⟩ := exists_reverse_bfs_order hconn x'
  let n := Fintype.card {v : V // P v}
  let c0 : Fin k := ⟨0, hk⟩
  -- Inductively color `ord 0, ..., ord (m - 1)` avoiding both `{y, z}` (colored `c0`) and earlier vertices.
  have hprefix : ∀ m : ℕ, m ≤ n →
      ∃ c : (j : Fin n) → j.1 < m → Fin k,
        (∀ (i j : Fin n) (hi : i.1 < m) (hj : j.1 < m),
          H.Adj (ord i) (ord j) → c i hi ≠ c j hj) ∧
        (∀ (i : Fin n) (hi : i.1 < m),
          (G.Adj (ord i).1 y ∨ G.Adj (ord i).1 z) → c i hi ≠ c0) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun _ hj => (Nat.not_lt_zero _ hj).elim,
             fun _ _ hi => (Nat.not_lt_zero _ hi).elim,
             fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ m ih =>
      intro hmn
      obtain ⟨c, hc_adj, hc_yz⟩ := ih (Nat.le_of_succ_le hmn)
      let i₀ : Fin n := ⟨m, hmn⟩
      let v₀ : V := (ord i₀).1
      let prevN : Finset (Fin n) :=
        Finset.univ.filter (fun j : Fin n => j.1 < m ∧ H.Adj (ord j) (ord i₀))
      let prevCols : Finset (Fin k) :=
        prevN.attach.image (fun j => c j.1 (Finset.mem_filter.mp j.2).2.1)
      let forb : Finset (Fin k) :=
        if G.Adj v₀ y ∨ G.Adj v₀ z then insert c0 prevCols else prevCols
      have hforb_lt : forb.card < k := by
        by_cases hix : ord i₀ = x'
        · -- `v₀ = x`: both `y` and `z` map to `c0`, so `forb` has size `≤ 1 + prevN.card ≤ deg x - 1 < k`.
          have hv₀x : v₀ = x := congrArg Subtype.val hix
          have hyz_adj : G.Adj v₀ y ∨ G.Adj v₀ z := Or.inl (hv₀x ▸ hxy)
          have hforb_eq : forb = insert c0 prevCols := by simp [forb, hyz_adj]
          have hsub : prevN.image (fun j => (ord j).1) ⊆
              ((G.neighborFinset x).erase y).erase z := by
            intro w hw
            rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
            rw [Finset.mem_filter] at hj
            rw [Finset.mem_erase, Finset.mem_erase, G.mem_neighborFinset]
            exact ⟨(ord j).2.2, (ord j).2.1, hv₀x ▸ G.symm hj.2.2⟩
          have hinj : Function.Injective (fun j : Fin n => (ord j).1) :=
            Subtype.val_injective.comp ord.injective
          have hy_mem : y ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).mpr hxy
          have hz_mem : z ∈ (G.neighborFinset x).erase y :=
            Finset.mem_erase.mpr ⟨hyz_ne.symm, (G.mem_neighborFinset _ _).mpr hxz⟩
          have hprev_le : prevN.card ≤ G.degree x - 2 := by
            unfold SimpleGraph.degree
            rw [← Finset.card_image_of_injective prevN hinj]
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hz_mem, Finset.card_erase_of_mem hy_mem] at h1
            exact h1
          have hdeg_ge : 2 ≤ G.degree x := by
            unfold SimpleGraph.degree
            have hpair : ({y, z} : Finset V) ⊆ G.neighborFinset x := by
              intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact hy_mem
              · exact (G.mem_neighborFinset _ _).mpr hxz
            have := Finset.card_le_card hpair
            rwa [Finset.card_pair hyz_ne] at this
          have hdeg_le := hle x
          have hpc : prevCols.card ≤ prevN.card :=
            (Finset.card_image_le).trans (le_of_eq Finset.card_attach)
          rw [hforb_eq]
          have hins := Finset.card_insert_le c0 prevCols
          omega
        · -- `ord i₀ ≠ x'`: has a later neighbor `ord j₀` in `H`.
          obtain ⟨j₀, hij₀, hadj₀⟩ := hparent i₀ hix
          have h_not_mem_prev : (ord j₀).1 ∉ prevN.image (fun j => (ord j).1) := by
            intro hm
            rcases Finset.mem_image.mp hm with ⟨j, hj, heq⟩
            have hjj : j = j₀ := ord.injective (Subtype.ext heq)
            rw [Finset.mem_filter] at hj
            have : j₀.1 < m := hjj ▸ hj.2.1
            have : m < j₀.1 := hij₀
            omega
          have hinj : Function.Injective (fun j : Fin n => (ord j).1) :=
            Subtype.val_injective.comp ord.injective
          have hpc : prevCols.card ≤ prevN.card :=
            (Finset.card_image_le).trans (le_of_eq Finset.card_attach)
          by_cases hyz_adj : G.Adj v₀ y ∨ G.Adj v₀ z
          · -- At least one of `y, z` is a neighbor of `v₀`, AND `(ord j₀).1` is a distinct neighbor outside `prevN`.
            have hforb_eq : forb = insert c0 prevCols := by simp [forb, hyz_adj]
            obtain ⟨u, hu_yz, hu_adj⟩ : ∃ u, (u = y ∨ u = z) ∧ G.Adj v₀ u := by
              rcases hyz_adj with h | h
              · exact ⟨y, Or.inl rfl, h⟩
              · exact ⟨z, Or.inr rfl, h⟩
            have hu_ne_j₀ : u ≠ (ord j₀).1 := by
              rintro rfl
              rcases hu_yz with h | h
              · exact (ord j₀).2.1 h
              · exact (ord j₀).2.2 h
            have hsub : prevN.image (fun j => (ord j).1) ⊆
                ((G.neighborFinset v₀).erase u).erase (ord j₀).1 := by
              intro w hw
              rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
              rw [Finset.mem_filter] at hj
              rw [Finset.mem_erase, Finset.mem_erase, G.mem_neighborFinset]
              refine ⟨?_, ?_, G.symm hj.2.2⟩
              · intro heq
                have hjj : j = j₀ := ord.injective (Subtype.ext heq)
                have : j₀.1 < m := hjj ▸ hj.2.1
                have : m < j₀.1 := hij₀
                omega
              · intro heq
                rcases hu_yz with rfl | rfl
                · exact (ord j).2.1 heq
                · exact (ord j).2.2 heq
            have hu_mem : u ∈ G.neighborFinset v₀ := (G.mem_neighborFinset _ _).mpr hu_adj
            have hj₀_mem : (ord j₀).1 ∈ (G.neighborFinset v₀).erase u :=
              Finset.mem_erase.mpr ⟨hu_ne_j₀.symm, (G.mem_neighborFinset _ _).mpr hadj₀⟩
            have hprev_le : prevN.card ≤ G.degree v₀ - 2 := by
              unfold SimpleGraph.degree
              rw [← Finset.card_image_of_injective prevN hinj]
              have h1 := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hj₀_mem, Finset.card_erase_of_mem hu_mem] at h1
              exact h1
            have hdeg_ge : 2 ≤ G.degree v₀ := by
              unfold SimpleGraph.degree
              have hpair : ({u, (ord j₀).1} : Finset V) ⊆ G.neighborFinset v₀ := by
                intro w hw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact hu_mem
                · exact (G.mem_neighborFinset _ _).mpr hadj₀
              have := Finset.card_le_card hpair
              rwa [Finset.card_pair hu_ne_j₀] at this
            have hdeg_le := hle v₀
            rw [hforb_eq]
            have hins := Finset.card_insert_le c0 prevCols
            omega
          · have hforb_eq : forb = prevCols := by simp [forb, hyz_adj]
            have hsub : prevN.image (fun j => (ord j).1) ⊆
                (G.neighborFinset v₀).erase (ord j₀).1 := by
              intro w hw
              rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
              rw [Finset.mem_filter] at hj
              rw [Finset.mem_erase, G.mem_neighborFinset]
              refine ⟨?_, G.symm hj.2.2⟩
              intro heq
              have hjj : j = j₀ := ord.injective (Subtype.ext heq)
              have : j₀.1 < m := hjj ▸ hj.2.1
              have : m < j₀.1 := hij₀
              omega
            have hj₀_mem : (ord j₀).1 ∈ G.neighborFinset v₀ :=
              (G.mem_neighborFinset _ _).mpr hadj₀
            have hprev_le : prevN.card ≤ G.degree v₀ - 1 := by
              unfold SimpleGraph.degree
              rw [← Finset.card_image_of_injective prevN hinj]
              have h1 := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hj₀_mem] at h1
              exact h1
            have hdeg_ge : 1 ≤ G.degree v₀ := by
              unfold SimpleGraph.degree
              exact Finset.card_pos.mpr ⟨(ord j₀).1, hj₀_mem⟩
            have hdeg_le := hle v₀
            rw [hforb_eq]
            omega
      have hex_col : ∃ col : Fin k, col ∉ forb := by
        by_contra hall
        push Not at hall
        have huniv : Finset.univ ⊆ forb := fun w _ => hall w
        have := Finset.card_le_card huniv
        rw [Finset.card_univ, Fintype.card_fin] at this
        omega
      obtain ⟨col₀, hcol₀⟩ := hex_col
      refine ⟨fun j hj => if hjm : j.1 < m then c j hjm else col₀, ?_, ?_⟩
      · intro a b ha hb hadj
        by_cases ham : a.1 < m <;> by_cases hbm : b.1 < m
        · simp only [ham, hbm, ↓reduceDIte]
          exact hc_adj a b ham hbm hadj
        · have hbeq : b = i₀ := Fin.ext (by dsimp [i₀]; omega)
          simp only [ham, hbm, ↓reduceDIte]
          intro heq
          apply hcol₀
          have hmem : c a ham ∈ prevCols := by
            rw [Finset.mem_image]
            have ha_mem : a ∈ prevN := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ham, hbeq ▸ hadj⟩
            exact ⟨⟨a, ha_mem⟩, Finset.mem_attach _ _, rfl⟩
          rw [← heq]
          dsimp only [forb]
          split_ifs
          · exact Finset.mem_insert_of_mem hmem
          · exact hmem
        · have haeq : a = i₀ := Fin.ext (by dsimp [i₀]; omega)
          simp only [ham, hbm, ↓reduceDIte]
          intro heq
          apply hcol₀
          have hmem : c b hbm ∈ prevCols := by
            rw [Finset.mem_image]
            have hb_mem : b ∈ prevN :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbm, H.symm (haeq ▸ hadj)⟩
            exact ⟨⟨b, hb_mem⟩, Finset.mem_attach _ _, rfl⟩
          rw [heq]
          dsimp only [forb]
          split_ifs
          · exact Finset.mem_insert_of_mem hmem
          · exact hmem
        · have haeq : a = b := Fin.ext (by omega)
          exact (H.loopless (ord a) (haeq ▸ hadj)).elim
      · intro a ha hadj_yz
        by_cases ham : a.1 < m
        · simp only [ham, ↓reduceDIte]
          exact hc_yz a ham hadj_yz
        · have haeq : a = i₀ := Fin.ext (by dsimp [i₀]; omega)
          simp only [ham, ↓reduceDIte]
          intro heq
          apply hcol₀
          rw [heq]
          have hyz' : G.Adj v₀ y ∨ G.Adj v₀ z := by simpa [v₀, haeq] using hadj_yz
          simp [forb, hyz']
  obtain ⟨c, hc_adj, hc_yz⟩ := hprefix n le_rfl
  refine ⟨⟨fun v => if hv : P v then c (ord.symm ⟨v, hv⟩) (ord.symm ⟨v, hv⟩).2 else c0, ?_⟩⟩
  intro u v huv
  by_cases hu : P u <;> by_cases hv : P v
  · simp only [hu, hv, ↓reduceDIte]
    have h1 : ord (ord.symm ⟨u, hu⟩) = ⟨u, hu⟩ := ord.apply_symm_apply _
    have h2 : ord (ord.symm ⟨v, hv⟩) = ⟨v, hv⟩ := ord.apply_symm_apply _
    exact hc_adj _ _ _ _ (by show H.Adj _ _; rw [h1, h2]; exact huv)
  · simp only [hu, hv, ↓reduceDIte]
    have hv_yz : v = y ∨ v = z := by
      dsimp only [P] at hv; push Not at hv
      by_cases hvy : v = y
      · exact Or.inl hvy
      · exact Or.inr (hv hvy)
    have h1 : (ord (ord.symm ⟨u, hu⟩)).1 = u := congrArg Subtype.val (ord.apply_symm_apply _)
    apply hc_yz _ _
    rw [h1]
    rcases hv_yz with rfl | rfl
    · exact Or.inl huv
    · exact Or.inr huv
  · simp only [hu, hv, ↓reduceDIte]
    have hu_yz : u = y ∨ u = z := by
      dsimp only [P] at hu; push Not at hu
      by_cases huy : u = y
      · exact Or.inl huy
      · exact Or.inr (hu huy)
    have h2 : (ord (ord.symm ⟨v, hv⟩)).1 = v := congrArg Subtype.val (ord.apply_symm_apply _)
    apply Ne.symm
    apply hc_yz _ _
    rw [h2]
    rcases hu_yz with rfl | rfl
    · exact Or.inl (G.symm huv)
    · exact Or.inr (G.symm huv)
  · have hu_yz : u = y ∨ u = z := by
      dsimp only [P] at hu; push Not at hu
      by_cases huy : u = y
      · exact Or.inl huy
      · exact Or.inr (hu huy)
    have hv_yz : v = y ∨ v = z := by
      dsimp only [P] at hv; push Not at hv
      by_cases hvy : v = y
      · exact Or.inl hvy
      · exact Or.inr (hv hvy)
    rcases hu_yz with rfl | rfl <;> rcases hv_yz with rfl | rfl
    · exact (G.loopless _ huv).elim
    · exact (hyz_na huv).elim
    · exact (hyz_na (G.symm huv)).elim
    · exact (G.loopless _ huv).elim

end ReverseBFS

/-! ## Section 3: Cut-components, 2-connectivity, and the Lovász Cherry Lemma -/

section ConnectivityAndCherry

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A graph is `2`-connected if it is connected and deleting any single vertex leaves it connected. -/
def IsTwoConnected (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ v : V, (G.induce (fun u => u ≠ v)).Connected

/-- A pair `(w, C)` is a cut-component of `G` if `w ∉ C`, `C` is nonempty, `V \ (C ∪ {w})` is
nonempty, `G[C]` is connected, and the only vertex outside `C` adjacent to `C` is `w`. -/
structure IsCutComponent (G : SimpleGraph V) (w : V) (C : Finset V) : Prop where
  not_mem : w ∉ C
  nonempty : C.Nonempty
  outside_nonempty : ∃ u : V, u ≠ w ∧ u ∉ C
  connected : (G.induce (fun v => v ∈ C)).Connected
  boundary : ∀ u ∈ C, ∀ v : V, G.Adj u v → v ∈ C ∨ v = w

/-- If `G` is connected and `G - {w}` is disconnected, then every connected component of `G - {w}`
gives a cut-component `(w, C)` of `G`. -/
lemma isCutComponent_of_component_delete {G : SimpleGraph V}
    (w : V) (hdisc : ¬ (G.induce (fun u => u ≠ w)).Connected)
    (u₀ : V) (hu₀ : u₀ ≠ w) :
    ∃ C : Finset V, u₀ ∈ C ∧ IsCutComponent G w C := by
  classical
  let Gw := G.induce (fun u => u ≠ w)
  let C : Finset V := Finset.univ.filter (fun v => ∃ hv : v ≠ w, Gw.Reachable ⟨u₀, hu₀⟩ ⟨v, hv⟩)
  have hu₀C : u₀ ∈ C := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ u₀, hu₀, SimpleGraph.Reachable.refl Gw ⟨u₀, hu₀⟩⟩
  have hwC : w ∉ C := by
    intro h
    rw [Finset.mem_filter] at h
    exact h.2.1 rfl
  have hout : ∃ v : V, v ≠ w ∧ v ∉ C := by
    by_contra hall
    push Not at hall
    apply hdisc
    refine ⟨⟨⟨u₀, hu₀⟩⟩, fun x y => ?_⟩
    have hx : x.1 ∈ C := hall x.1 x.2
    have hy : y.1 ∈ C := hall y.1 y.2
    rw [Finset.mem_filter] at hx hy
    exact hx.2.2.symm.trans hy.2.2
  have hconnC : (G.induce (fun v => v ∈ C)).Connected := by
    refine ⟨⟨⟨u₀, hu₀C⟩⟩, fun x y => ?_⟩
    have hx := (Finset.mem_filter.mp x.2).2
    have hy := (Finset.mem_filter.mp y.2).2
    obtain ⟨p⟩ := hx.2.symm.trans hy.2
    let f : SimpleGraph.Hom Gw G := SimpleGraph.Hom.induce G (fun u => u ≠ w)
    let pG : G.Walk x.1 y.1 := p.map f
    have hsupp : ∀ z ∈ pG.support, z ∈ C := by
      suffices ∀ {a b : {u : V // u ≠ w}} (q : Gw.Walk a b),
          Gw.Reachable ⟨u₀, hu₀⟩ a → ∀ z ∈ (q.map f).support, z ∈ C from
        this p hx.2
      intro a b q
      induction q with
      | @nil a =>
        intro ha z hz
        simp only [SimpleGraph.Walk.map, SimpleGraph.Walk.support, List.mem_singleton] at hz
        subst hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2, ha⟩
      | @cons a' b' c' hadj rest ih =>
        intro ha z hz
        simp only [SimpleGraph.Walk.map, SimpleGraph.Walk.support, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a'.2, ha⟩
        · exact ih (ha.trans (SimpleGraph.reachable_of_adj hadj)) z hz
    exact ⟨pG.liftInduce hsupp⟩
  have hbd : ∀ u ∈ C, ∀ v : V, G.Adj u v → v ∈ C ∨ v = w := by
    intro u hu v huv
    by_cases hvw : v = w
    · exact Or.inr hvw
    · left
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ v, hvw, hu.2.2.trans ?_⟩
      exact SimpleGraph.reachable_of_adj (show Gw.Adj ⟨u, hu.2.1⟩ ⟨v, hvw⟩ from huv)
  exact ⟨C, hu₀C, ⟨hwC, ⟨u₀, hu₀C⟩, hout, hconnC, hbd⟩⟩

omit [Fintype V] [DecidableEq V] in
/-- In a connected graph, for any cut-component `(w, C)`, `w` has a neighbor inside `C`. -/
lemma IsCutComponent.exists_adj_in {G : SimpleGraph V} (hconn : G.Connected)
    {w : V} {C : Finset V} (hcc : IsCutComponent G w C) :
    ∃ y ∈ C, G.Adj w y := by
  obtain ⟨u, hu⟩ := hcc.nonempty
  obtain ⟨p⟩ := hconn.preconnected w u
  obtain ⟨a, b, _, ha_out, hab, hb_in⟩ :=
    walk_prefix_before_enter p (Q := fun v => v ∈ C) hcc.not_mem ⟨u, p.end_mem_support, hu⟩
  have haw : a = w := by
    rcases hcc.boundary b hb_in a (G.symm hab) with h | h
    · exact (ha_out _ (SimpleGraph.Walk.end_mem_support _) h).elim
    · exact h
  exact ⟨b, hb_in, haw ▸ hab⟩

omit [Fintype V] in
/-- In a connected graph, for any cut-component `(w, C)`, `G[V \ C]` is connected. -/
lemma IsCutComponent.connected_compl {G : SimpleGraph V} (hconn : G.Connected)
    {w : V} {C : Finset V} (hcc : IsCutComponent G w C) :
    (G.induce (fun v => v ∉ C)).Connected := by
  have reach_w : ∀ x : {v : V // v ∉ C},
      (G.induce (fun v => v ∉ C)).Reachable x ⟨w, hcc.not_mem⟩ := by
    intro x
    obtain ⟨p⟩ := hconn.preconnected x.1 w
    by_cases hent : ∃ z ∈ p.support, z ∈ C
    · obtain ⟨a, b, q, hq, hab, hb⟩ := walk_prefix_before_enter p (Q := fun v => v ∈ C) x.2 hent
      have haw : a = w := by
        rcases hcc.boundary b hb a (G.symm hab) with h | h
        · exact (hq a q.end_mem_support h).elim
        · exact h
      subst haw
      exact ⟨q.liftInduce hq⟩
    · push Not at hent
      exact ⟨p.liftInduce hent⟩
  refine ⟨⟨⟨w, hcc.not_mem⟩⟩, fun x y => (reach_w x).trans (reach_w y).symm⟩

omit [DecidableEq V] in
/-- Given a connected graph and a non-empty collection of cut-components constrained by `C ⊆ U`,
there exists one of minimum cardinality. -/
lemma exists_minimal_cut_component_subset {G : SimpleGraph V} {U : Finset V}
    (hex : ∃ w : V, ∃ C : Finset V, C ⊆ U ∧ IsCutComponent G w C) :
    ∃ (w : V) (C : Finset V), C ⊆ U ∧ IsCutComponent G w C ∧
      ∀ (w' : V) (C' : Finset V), C' ⊆ U → IsCutComponent G w' C' → C.card ≤ C'.card := by
  classical
  let P : ℕ → Prop := fun m => ∃ (w : V) (C : Finset V), C ⊆ U ∧ IsCutComponent G w C ∧ C.card = m
  have hne : ∃ m, P m := by
    rcases hex with ⟨w, C, hsub, hcc⟩
    exact ⟨C.card, w, C, hsub, hcc, rfl⟩
  let m₀ := Nat.find hne
  obtain ⟨w, C, hsub, hcc, hcard⟩ := Nat.find_spec hne
  refine ⟨w, C, hsub, hcc, fun w' C' hsub' hcc' => ?_⟩
  rw [hcard]
  exact Nat.find_min' hne ⟨w', C', hsub', hcc', rfl⟩

/-- No vertex in a `U`-minimal cut-component `(w, C)` is a cut-vertex of `G`. -/
lemma IsCutComponent.connected_delete_of_minimal {G : SimpleGraph V} (hconn : G.Connected)
    {U : Finset V} {w : V} {C : Finset V} (hsub : C ⊆ U) (hcc : IsCutComponent G w C)
    (hmin : ∀ (w' : V) (C' : Finset V), C' ⊆ U → IsCutComponent G w' C' → C.card ≤ C'.card)
    {y : V} (hy : y ∈ C) :
    (G.induce (fun v => v ≠ y)).Connected := by
  by_contra hdisc
  -- `G[V \ C]` is connected and contained in `G - {y}`, so it lies inside one component of `G - {y}`.
  -- Since `G - {y}` is disconnected, there is a vertex `u₀` not reachable from `w` in `G - {y}`.
  have hw_ne_y : w ≠ y := fun h => hcc.not_mem (h ▸ hy)
  let Gy := G.induce (fun v => v ≠ y)
  have hreach_compl : ∀ v : V, (hv : v ∉ C) → Gy.Reachable ⟨w, hw_ne_y⟩ ⟨v, fun h => hv (h ▸ hy)⟩ := by
    intro v hv
    obtain ⟨p⟩ := (hcc.connected_compl hconn).preconnected ⟨w, hcc.not_mem⟩ ⟨v, hv⟩
    let f : SimpleGraph.Hom (G.induce (fun u => u ∉ C)) Gy :=
      ⟨fun x => ⟨x.1, fun h => x.2 (h ▸ hy)⟩, fun _ _ hadj => hadj⟩
    exact ⟨p.map f⟩
  have hex_unreach : ∃ u₀ : V, ∃ hu₀ : u₀ ≠ y, ¬ Gy.Reachable ⟨w, hw_ne_y⟩ ⟨u₀, hu₀⟩ := by
    by_contra hall
    push Not at hall
    apply hdisc
    refine ⟨⟨⟨w, hw_ne_y⟩⟩, fun a b => (hall a.1 a.2).symm.trans (hall b.1 b.2)⟩
  obtain ⟨u₀, hu₀, hunreach⟩ := hex_unreach
  obtain ⟨D, hu₀D, hD⟩ := isCutComponent_of_component_delete y hdisc u₀ hu₀
  -- Every vertex of `D` must lie in `C \ {y}`!
  have hDsub : D ⊆ C.erase y := by
    intro v hv
    rw [Finset.mem_erase]
    refine ⟨fun hvy => hD.not_mem (hvy ▸ hv), ?_⟩
    by_contra hvC
    -- Since `v ∉ C`, `w` reaches `v` in `Gy`, and `u₀` reaches `v` in `G[D] ⊆ Gy`, contradiction!
    have h1 : Gy.Reachable ⟨w, hw_ne_y⟩ ⟨v, fun h => hvC (h ▸ hy)⟩ := hreach_compl v hvC
    obtain ⟨pD⟩ := hD.connected.preconnected ⟨u₀, hu₀D⟩ ⟨v, hv⟩
    let fD : SimpleGraph.Hom (G.induce (fun u => u ∈ D)) Gy :=
      ⟨fun x => ⟨x.1, fun h => hD.not_mem (h ▸ x.2)⟩, fun _ _ hadj => hadj⟩
    have h2 : Gy.Reachable ⟨u₀, hu₀⟩ ⟨v, fun h => hvC (h ▸ hy)⟩ := ⟨pD.map fD⟩
    exact hunreach (h1.trans h2.symm)
  have hDsubU : D ⊆ U := (hDsub.trans (Finset.erase_subset y C)).trans hsub
  have hle := hmin y D hDsubU hD
  have hlt : D.card < C.card := by
    have := Finset.card_le_card hDsub
    rw [Finset.card_erase_of_mem hy] at this
    have hpos : 1 ≤ C.card := Finset.card_pos.mpr hcc.nonempty
    omega
  omega

/-- For a minimal cut-component `(w, C)` of a connected graph `G`, the leaf block `G[C ∪ {w}]`
is `2`-connected. -/
lemma IsCutComponent.twoConnected_insert_of_minimal {G : SimpleGraph V} (hconn : G.Connected)
    {w : V} {C : Finset V} (hcc : IsCutComponent G w C)
    (hmin : ∀ (w' : V) (C' : Finset V), IsCutComponent G w' C' → C.card ≤ C'.card) :
    IsTwoConnected (G.induce (fun v => v ∈ C ∨ v = w)) := by
  let B := G.induce (fun v => v ∈ C ∨ v = w)
  have hBconn : B.Connected := by
    obtain ⟨y, hyC, hwy⟩ := hcc.exists_adj_in hconn
    have reach_w : ∀ x : {v : V // v ∈ C ∨ v = w}, B.Reachable x ⟨w, Or.inr rfl⟩ := by
      intro x
      rcases x.2 with hxC | hxw
      · obtain ⟨p⟩ := hcc.connected.preconnected ⟨x.1, hxC⟩ ⟨y, hyC⟩
        let f : SimpleGraph.Hom (G.induce (fun u => u ∈ C)) B :=
          ⟨fun a => ⟨a.1, Or.inl a.2⟩, fun _ _ h => h⟩
        have hxy : B.Reachable x ⟨y, Or.inl hyC⟩ := ⟨p.map f⟩
        exact hxy.trans
          (SimpleGraph.reachable_of_adj (show B.Adj ⟨y, Or.inl hyC⟩ ⟨w, Or.inr rfl⟩ from G.symm hwy))
      · have : x = ⟨w, Or.inr rfl⟩ := Subtype.ext hxw
        rw [this]
        exact SimpleGraph.Reachable.refl B _
    exact ⟨⟨⟨w, Or.inr rfl⟩⟩, fun a b => (reach_w a).trans (reach_w b).symm⟩
  refine ⟨hBconn, fun v => ?_⟩
  rcases v.2 with hvC | hvw
  · -- Deleting `v ∈ C`: `G - {v}` is connected by minimality of `C`.
    have hGv : (G.induce (fun u => u ≠ v.1)).Connected :=
      hcc.connected_delete_of_minimal hconn (Finset.subset_univ C)
        (fun w' C' _ hcc' => hmin w' C' hcc') hvC
    have hw_ne : w ≠ v.1 := fun h => hcc.not_mem (h ▸ hvC)
    let w' : {x : {u : V // u ∈ C ∨ u = w} // x ≠ v} :=
      ⟨⟨w, Or.inr rfl⟩, fun h => hw_ne (congrArg Subtype.val h)⟩
    have reach_w' : ∀ x : {x : {u : V // u ∈ C ∨ u = w} // x ≠ v},
        (B.induce (fun u => u ≠ v)).Reachable x w' := by
      intro x
      rcases x.1.2 with hxC | hxw
      · have hx_ne : x.1.1 ≠ v.1 := fun h => x.2 (Subtype.ext h)
        obtain ⟨p⟩ := hGv.preconnected ⟨x.1.1, hx_ne⟩ ⟨w, hw_ne⟩
        obtain ⟨a', b', q', hq', hab', hb'_out⟩ :=
          walk_prefix_before_enter p (Q := fun z : {u : V // u ≠ v.1} => z.1 ∉ C)
            (not_not.mpr hxC) ⟨⟨w, hw_ne⟩, p.end_mem_support, hcc.not_mem⟩
        have hb'w : b'.1 = w := by
          have ha'C : a'.1 ∈ C := not_not.mp (hq' a' q'.end_mem_support)
          rcases hcc.boundary a'.1 ha'C b'.1 hab' with h | h
          · exact (hb'_out h).elim
          · exact h
        have hq'_C : ∀ z ∈ q'.support, z.1 ∈ C := fun z hz => not_not.mp (hq' z hz)
        let qB : (B.induce (fun u => u ≠ v)).Walk x
            ⟨⟨a'.1, Or.inl (hq'_C a' q'.end_mem_support)⟩, fun h => a'.2 (congrArg Subtype.val h)⟩ := by
          have lift_q : ∀ {s t : {u : V // u ≠ v.1}} (r : (G.induce (fun u => u ≠ v.1)).Walk s t)
              (hr : ∀ z ∈ r.support, z.1 ∈ C),
              (B.induce (fun u => u ≠ v)).Walk
                ⟨⟨s.1, Or.inl (hr s r.start_mem_support)⟩, fun h => s.2 (congrArg Subtype.val h)⟩
                ⟨⟨t.1, Or.inl (hr t r.end_mem_support)⟩, fun h => t.2 (congrArg Subtype.val h)⟩ := by
            intro s t r
            induction r with
            | nil => intro _; exact SimpleGraph.Walk.nil
            | @cons s' t' u' hst rest ih =>
              intro hr
              have hs' := hr s' List.mem_cons_self
              have ht' := hr t' (List.mem_cons_of_mem s' rest.start_mem_support)
              exact SimpleGraph.Walk.cons
                (v := ⟨⟨t'.1, Or.inl ht'⟩, fun h => t'.2 (congrArg Subtype.val h)⟩)
                (show (B.induce (fun u => u ≠ v)).Adj
                  ⟨⟨s'.1, Or.inl hs'⟩, fun h => s'.2 (congrArg Subtype.val h)⟩
                  ⟨⟨t'.1, Or.inl ht'⟩, fun h => t'.2 (congrArg Subtype.val h)⟩ from hst)
                (ih (fun z hz => hr z (List.mem_cons_of_mem s' hz)))
          exact lift_q q' hq'_C
        have hxq : (B.induce (fun u => u ≠ v)).Reachable x
            ⟨⟨a'.1, Or.inl (hq'_C a' q'.end_mem_support)⟩, fun h => a'.2 (congrArg Subtype.val h)⟩ :=
          ⟨qB⟩
        have habG : G.Adj a'.1 w := by
          have h1 : G.Adj a'.1 b'.1 := hab'
          rwa [hb'w] at h1
        exact hxq.trans
          (SimpleGraph.reachable_of_adj (show (B.induce (fun u => u ≠ v)).Adj _ w' from habG))
      · have hxw' : x = w' := Subtype.ext (Subtype.ext hxw)
        rw [hxw']
        exact SimpleGraph.Reachable.refl _ _
    exact ⟨⟨w'⟩, fun a b => (reach_w' a).trans (reach_w' b).symm⟩
  · -- Deleting `v = w`: `B - {w} ≅ G[C]`, which is connected!
    obtain ⟨u₀, hu₀⟩ := hcc.nonempty
    have hu₀_ne : u₀ ≠ w := fun h => hcc.not_mem (h ▸ hu₀)
    have hv_eq : v = ⟨w, Or.inr rfl⟩ := Subtype.ext hvw
    let f : SimpleGraph.Hom (G.induce (fun u => u ∈ C)) (B.induce (fun u => u ≠ v)) :=
      ⟨fun a => ⟨⟨a.1, Or.inl a.2⟩, fun h => hcc.not_mem ((congrArg Subtype.val h).trans hvw ▸ a.2)⟩,
       fun _ _ h => h⟩
    refine ⟨⟨f ⟨u₀, hu₀⟩⟩, fun a b => ?_⟩
    have haC : a.1.1 ∈ C := by
      rcases a.1.2 with h | h
      · exact h
      · exact (a.2 (Subtype.ext (h.trans hvw.symm))).elim
    have hbC : b.1.1 ∈ C := by
      rcases b.1.2 with h | h
      · exact h
      · exact (b.2 (Subtype.ext (h.trans hvw.symm))).elim
    obtain ⟨p⟩ := hcc.connected.preconnected ⟨a.1.1, haC⟩ ⟨b.1.1, hbC⟩
    have ha_eq : f ⟨a.1.1, haC⟩ = a := Subtype.ext (Subtype.ext rfl)
    have hb_eq : f ⟨b.1.1, hbC⟩ = b := Subtype.ext (Subtype.ext rfl)
    rw [← ha_eq, ← hb_eq]
    exact ⟨p.map f⟩

/-- **Lovász Cherry Lemma (1975)**:
Every `2`-connected `d`-regular non-complete finite simple graph with `d ≥ 3` contains a cherry
`(x, y, z)` (`x ~ y`, `x ~ z`, `y ≠ z`, `¬ (y ~ z)`) such that `G - {y, z}` is connected. -/
theorem exists_lovasz_cherry {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2conn : IsTwoConnected G) {d : ℕ} (hd : 3 ≤ d) (hreg : ∀ v : V, G.degree v = d)
    (hntop : G ≠ ⊤) :
    ∃ x y z : V, G.Adj x y ∧ G.Adj x z ∧ y ≠ z ∧ ¬ G.Adj y z ∧
      (G.induce (fun v => v ≠ y ∧ v ≠ z)).Connected := by
  by_cases h3conn : ∀ u v : V, (G.induce (fun w => w ≠ u ∧ w ≠ v)).Connected
  · -- Subcase 1: `G` is `3`-connected; any induced `P₃` works!
    obtain ⟨x, y, z, hxy, hxz, hyz_ne, hyz_na⟩ := exists_cherry_of_connected_ne_top h2conn.1 hntop
    exact ⟨x, y, z, hxy, hxz, hyz_ne, hyz_na, h3conn y z⟩
  · -- Subcase 2: `G` has a `2`-cut `{x, w}`.
    push Not at h3conn
    obtain ⟨x, w₀, hdisc_xw⟩ := h3conn
    have hxw_ne : x ≠ w₀ := by
      rintro rfl
      apply hdisc_xw
      have hconn_x := h2conn.2 x
      let f : SimpleGraph.Hom (G.induce (fun u => u ≠ x)) (G.induce (fun u => u ≠ x ∧ u ≠ x)) :=
        ⟨fun a => ⟨a.1, a.2, a.2⟩, fun _ _ h => h⟩
      refine ⟨⟨f hconn_x.nonempty.some⟩, fun a b => ?_⟩
      obtain ⟨p⟩ := hconn_x.preconnected ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩
      exact ⟨p.map f⟩
    -- Work inside `H = G - {x}`, which is connected (by 2-connectivity of `G`) and has cut-vertex `w₀`.
    let H := G.induce (fun v => v ≠ x)
    have hHconn : H.Connected := h2conn.2 x
    let w₀' : {v : V // v ≠ x} := ⟨w₀, hxw_ne.symm⟩
    have hHw₀_disc : ¬ (H.induce (fun u => u ≠ w₀')).Connected := by
      intro hconn_hw
      apply hdisc_xw
      let f : SimpleGraph.Hom (H.induce (fun u => u ≠ w₀')) (G.induce (fun u => u ≠ x ∧ u ≠ w₀)) :=
        ⟨fun a => ⟨a.1.1, a.1.2, fun h => a.2 (Subtype.ext h)⟩, fun _ _ h => h⟩
      refine ⟨⟨f hconn_hw.nonempty.some⟩, fun a b => ?_⟩
      let a' : {u : {v : V // v ≠ x} // u ≠ w₀'} := ⟨⟨a.1, a.2.1⟩, fun h => a.2.2 (congrArg Subtype.val h)⟩
      let b' : {u : {v : V // v ≠ x} // u ≠ w₀'} := ⟨⟨b.1, b.2.1⟩, fun h => b.2.2 (congrArg Subtype.val h)⟩
      obtain ⟨p⟩ := hconn_hw.preconnected a' b'
      exact ⟨p.map f⟩
    -- Pick a vertex `u₀' ≠ w₀'` in `H` (exists since `G` has `d ≥ 3` so `|V| ≥ 4`).
    have hex_u₀ : ∃ u₀' : {v : V // v ≠ x}, u₀' ≠ w₀' := by
      have hcard_x : (G.neighborFinset x).card = d := hreg x
      have hsub : ((G.neighborFinset x).erase w₀).Nonempty := by
        apply Finset.card_pos.mp
        by_cases hmem : w₀ ∈ G.neighborFinset x
        · rw [Finset.card_erase_of_mem hmem]; omega
        · rw [Finset.erase_eq_of_notMem hmem]; omega
      obtain ⟨u₀, hu₀⟩ := hsub
      rw [Finset.mem_erase, G.mem_neighborFinset] at hu₀
      exact ⟨⟨u₀, (G.ne_of_adj hu₀.2).symm⟩, fun h => hu₀.1 (congrArg Subtype.val h)⟩
    obtain ⟨u₀', hu₀'_ne⟩ := hex_u₀
    obtain ⟨C₀, _, hC₀⟩ := isCutComponent_of_component_delete w₀' hHw₀_disc u₀' hu₀'_ne
    -- Step 1: pick a globally minimal cut-component `(w₁, C₁)` of `H`.
    obtain ⟨w₁, C₁, _, hC₁, hmin₁⟩ :=
      exists_minimal_cut_component_subset (U := Finset.univ)
        ⟨w₀', C₀, Finset.subset_univ C₀, hC₀⟩
    -- Step 2: pick a cut-component `(w₂, C₂)` of `H` minimal among those contained in `U = V(H) \ (C₁ ∪ {w₁})`.
    let U : Finset {v : V // v ≠ x} := (Finset.univ \ C₁).erase w₁
    have hHw₁_disc : ¬ (H.induce (fun u => u ≠ w₁)).Connected := by
      intro hconn_w1
      obtain ⟨a, haC₁⟩ := hC₁.nonempty
      obtain ⟨b, hbw₁, hbC₁⟩ := hC₁.outside_nonempty
      have haw₁ : a ≠ w₁ := fun h => hC₁.not_mem (h ▸ haC₁)
      obtain ⟨p⟩ := hconn_w1.preconnected ⟨a, haw₁⟩ ⟨b, hbw₁⟩
      obtain ⟨s, t, q, hq, hst, ht_out⟩ :=
        walk_prefix_before_enter p (Q := fun z : {v : {u : V // u ≠ x} // v ≠ w₁} => z.1 ∉ C₁)
          (not_not.mpr haC₁) ⟨⟨b, hbw₁⟩, p.end_mem_support, hbC₁⟩
      have hsC₁ : s.1 ∈ C₁ := not_not.mp (hq s q.end_mem_support)
      rcases hC₁.boundary s.1 hsC₁ t.1 hst with h | h
      · exact ht_out h
      · exact t.2 h
    obtain ⟨b₀, hb₀_ne, hb₀_out⟩ := hC₁.outside_nonempty
    obtain ⟨C', hb₀C', hC'⟩ := isCutComponent_of_component_delete w₁ hHw₁_disc b₀ hb₀_ne
    have hC'_sub_U : C' ⊆ U := by
      intro z hz
      rw [Finset.mem_erase, Finset.mem_sdiff]
      refine ⟨fun hzw₁ => hC'.not_mem (hzw₁ ▸ hz), Finset.mem_univ z, ?_⟩
      intro hzC₁
      obtain ⟨p⟩ := hC'.connected.preconnected ⟨b₀, hb₀C'⟩ ⟨z, hz⟩
      obtain ⟨s, t, q, hq, hst, htC₁⟩ :=
        walk_prefix_before_enter p (Q := fun a : {v : {u : V // u ≠ x} // v ∈ C'} => a.1 ∈ C₁)
          hb₀_out ⟨⟨z, hz⟩, p.end_mem_support, hzC₁⟩
      rcases hC₁.boundary t.1 htC₁ s.1 (H.symm hst) with h | h
      · exact hq s q.end_mem_support h
      · exact hC'.not_mem (h ▸ s.2)
    obtain ⟨w₂, C₂, hC₂_sub_U, hC₂, hmin₂⟩ :=
      exists_minimal_cut_component_subset (U := U) ⟨w₁, C', hC'_sub_U, hC'⟩
    -- Key disjointness properties:
    have hdisj : Disjoint C₁ C₂ := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      have haU := hC₂_sub_U ha2
      rw [Finset.mem_erase, Finset.mem_sdiff] at haU
      exact haU.2.2 ha1
    have hw₁_not_C₂ : w₁ ∉ C₂ := fun h => (Finset.mem_erase.mp (hC₂_sub_U h)).1 rfl
    have hw₂_not_C₁ : w₂ ∉ C₁ := by
      intro hw₂C₁
      -- `H[V(H) \ C₁]` is connected and avoids `w₂`, containing both `w₁` and any `b ∈ C₂`.
      obtain ⟨b, hbC₂⟩ := hC₂.nonempty
      have hb_not_C₁ : b ∉ C₁ := Finset.disjoint_right.mp hdisj hbC₂
      obtain ⟨p⟩ := (hC₁.connected_compl hHconn).preconnected ⟨b, hb_not_C₁⟩ ⟨w₁, hC₁.not_mem⟩
      obtain ⟨s, t, q, hq, hst, ht_out⟩ :=
        walk_prefix_before_enter p (Q := fun a : {v : {u : V // u ≠ x} // v ∉ C₁} => a.1 ∉ C₂)
          (not_not.mpr hbC₂) ⟨⟨w₁, hC₁.not_mem⟩, p.end_mem_support, hw₁_not_C₂⟩
      have hsC₂ : s.1 ∈ C₂ := not_not.mp (hq s q.end_mem_support)
      rcases hC₂.boundary s.1 hsC₂ t.1 hst with h | h
      · exact ht_out h
      · exact t.2 (h ▸ hw₂C₁)
    -- Step 3: `x` has a neighbor `y' ∈ C₁` and a neighbor `z' ∈ C₂` (by `2`-connectivity of `G`).
    have exists_x_adj : ∀ (w_c : {v : V // v ≠ x}) (Cc : Finset {v : V // v ≠ x}),
        IsCutComponent H w_c Cc → ∃ u' ∈ Cc, G.Adj x u'.1 := by
      intro w_c Cc hCc
      by_contra hno
      push Not at hno
      obtain ⟨u', hu'⟩ := hCc.nonempty
      have hx_ne : x ≠ w_c.1 := w_c.2.symm
      have hu'_ne : u'.1 ≠ w_c.1 := fun h => by
        have : u' = w_c := Subtype.ext h
        exact hCc.not_mem (this ▸ hu')
      obtain ⟨p⟩ := (h2conn.2 w_c.1).preconnected ⟨u'.1, hu'_ne⟩ ⟨x, hx_ne⟩
      let Q : {v : V // v ≠ w_c.1} → Prop := fun a => ¬ ∃ h : a.1 ≠ x, (⟨a.1, h⟩ : {v : V // v ≠ x}) ∈ Cc
      have hstart : ¬ Q ⟨u'.1, hu'_ne⟩ := fun h => h ⟨u'.2, hu'⟩
      have hend : Q ⟨x, hx_ne⟩ := fun ⟨h, _⟩ => h rfl
      obtain ⟨a, b, q, hq, hab, hbQ⟩ := walk_prefix_before_enter p (Q := Q) hstart ⟨⟨x, hx_ne⟩, p.end_mem_support, hend⟩
      have haCc : ∃ h : a.1 ≠ x, (⟨a.1, h⟩ : {v : V // v ≠ x}) ∈ Cc := by
        have hna := hq a q.end_mem_support
        dsimp only [Q] at hna
        exact not_not.mp hna
      obtain ⟨hax, ha_mem⟩ := haCc
      by_cases hbx : b.1 = x
      · have habG : G.Adj a.1 b.1 := hab
        rw [hbx] at habG
        exact hno ⟨a.1, hax⟩ ha_mem (G.symm habG)
      · rcases hCc.boundary ⟨a.1, hax⟩ ha_mem ⟨b.1, hbx⟩ hab with h | h
        · exact hbQ ⟨hbx, h⟩
        · exact b.2 (congrArg Subtype.val h)
    obtain ⟨y', hy'C₁, hxy'⟩ := exists_x_adj w₁ C₁ hC₁
    obtain ⟨z', hz'C₂, hxz'⟩ := exists_x_adj w₂ C₂ hC₂
    have hy'z'_ne : y'.1 ≠ z'.1 := by
      intro heq
      have : y' = z' := Subtype.ext heq
      exact Finset.disjoint_left.mp hdisj hy'C₁ (this ▸ hz'C₂)
    have hy'z'_na : ¬ G.Adj y'.1 z'.1 := by
      intro hadj
      rcases hC₁.boundary y' hy'C₁ z' hadj with h | h
      · exact Finset.disjoint_left.mp hdisj h hz'C₂
      · exact hw₁_not_C₂ (h ▸ hz'C₂)
    -- Step 4: Neither `y'` nor `z'` is a cut-vertex of `H`.
    have hHy'_conn : (H.induce (fun v => v ≠ y')).Connected :=
      hC₁.connected_delete_of_minimal hHconn (Finset.subset_univ C₁)
        (fun w' C'' _ hcc' => hmin₁ w' C'' (Finset.subset_univ C'') hcc') hy'C₁
    have hHz'_conn : (H.induce (fun v => v ≠ z')).Connected :=
      hC₂.connected_delete_of_minimal hHconn hC₂_sub_U hmin₂ hz'C₂
    -- Step 5: Show `H - {y', z'}` is connected!
    let Hyz := H.induce (fun v => v ≠ y' ∧ v ≠ z')
    have hw₁_yz : w₁ ≠ y' ∧ w₁ ≠ z' :=
      ⟨fun h => hC₁.not_mem (h ▸ hy'C₁), fun h => hw₁_not_C₂ (h ▸ hz'C₂)⟩
    have hw₂_yz : w₂ ≠ y' ∧ w₂ ≠ z' :=
      ⟨fun h => hw₂_not_C₁ (h ▸ hy'C₁), fun h => hC₂.not_mem (h ▸ hz'C₂)⟩
    -- 5a: Every vertex in `R = V(H) \ (C₁ ∪ C₂)` reaches `w₁` in `Hyz` (avoiding `C₁ ∪ C₂`).
    have reach_R : ∀ (r : {v : V // v ≠ x}) (hr1 : r ∉ C₁) (hr2 : r ∉ C₂),
        Hyz.Reachable ⟨r, ⟨fun h => hr1 (h ▸ hy'C₁), fun h => hr2 (h ▸ hz'C₂)⟩⟩
          ⟨w₁, hw₁_yz⟩ := by
      intro r hr1 hr2
      obtain ⟨p⟩ := (hC₁.connected_compl hHconn).preconnected ⟨r, hr1⟩ ⟨w₁, hC₁.not_mem⟩
      -- Helper to lift a walk in `H[V \ C₁]` whose support avoids `C₂` into `Hyz`.
      have lift_R : ∀ {a b : {v : {u : V // u ≠ x} // v ∉ C₁}}
          (q : (H.induce (fun v => v ∉ C₁)).Walk a b) (hq : ∀ u ∈ q.support, u.1 ∉ C₂),
          Hyz.Reachable
            ⟨a.1, ⟨fun h => a.2 (h ▸ hy'C₁), fun h => hq a q.start_mem_support (h ▸ hz'C₂)⟩⟩
            ⟨b.1, ⟨fun h => b.2 (h ▸ hy'C₁), fun h => hq b q.end_mem_support (h ▸ hz'C₂)⟩⟩ := by
        intro a b q
        induction q with
        | nil => intro _; exact SimpleGraph.Reachable.refl Hyz _
        | @cons a' b' c' hab rest ih =>
          intro hq
          have ha2 : a'.1 ∉ C₂ := hq a' List.mem_cons_self
          have hb2 : b'.1 ∉ C₂ := hq b' (List.mem_cons_of_mem a' rest.start_mem_support)
          exact (SimpleGraph.reachable_of_adj (G := Hyz)
            (u := ⟨a'.1, ⟨fun h => a'.2 (h ▸ hy'C₁), fun h => ha2 (h ▸ hz'C₂)⟩⟩)
            (v := ⟨b'.1, ⟨fun h => b'.2 (h ▸ hy'C₁), fun h => hb2 (h ▸ hz'C₂)⟩⟩) hab).trans
            (ih (fun u hu => hq u (List.mem_cons_of_mem a' hu)))
      by_cases hent : ∃ u ∈ p.support, u.1 ∈ C₂
      · obtain ⟨a1, b1, q1, hq1, hab1, hb1⟩ :=
          walk_prefix_before_enter p (Q := fun u : {v : {u : V // u ≠ x} // v ∉ C₁} => u.1 ∈ C₂) hr2 hent
        have ha1_w2 : a1.1 = w₂ := by
          rcases hC₂.boundary b1.1 hb1 a1.1 (H.symm hab1) with h | h
          · exact (hq1 a1 q1.end_mem_support h).elim
          · exact h
        obtain ⟨a2, b2, q2, ha2, hab2, hq2⟩ :=
          walk_suffix_after_last p (Q := fun u : {v : {u : V // u ≠ x} // v ∉ C₁} => u.1 ∈ C₂) hw₁_not_C₂ hent
        have hb2_w2 : b2.1 = w₂ := by
          rcases hC₂.boundary a2.1 ha2 b2.1 hab2 with h | h
          · exact (hq2 b2 q2.start_mem_support h).elim
          · exact h
        let hr_yz : r ≠ y' ∧ r ≠ z' := ⟨fun h => hr1 (h ▸ hy'C₁), fun h => hr2 (h ▸ hz'C₂)⟩
        have hr_to_w2 : Hyz.Reachable ⟨r, hr_yz⟩ ⟨w₂, hw₂_yz⟩ := by
          have h := lift_R q1 hq1
          have heq : (⟨a1.1, ⟨fun h => a1.2 (h ▸ hy'C₁), fun h => hq1 a1 q1.end_mem_support (h ▸ hz'C₂)⟩⟩ :
              {v : {u : V // u ≠ x} // v ≠ y' ∧ v ≠ z'}) = ⟨w₂, hw₂_yz⟩ :=
            Subtype.ext ha1_w2
          exact heq ▸ h
        have hw2_to_w1 : Hyz.Reachable ⟨w₂, hw₂_yz⟩ ⟨w₁, hw₁_yz⟩ := by
          have h := lift_R q2 hq2
          have heq : (⟨b2.1, ⟨fun h => b2.2 (h ▸ hy'C₁), fun h => hq2 b2 q2.start_mem_support (h ▸ hz'C₂)⟩⟩ :
              {v : {u : V // u ≠ x} // v ≠ y' ∧ v ≠ z'}) = ⟨w₂, hw₂_yz⟩ :=
            Subtype.ext hb2_w2
          exact heq ▸ h
        exact hr_to_w2.trans hw2_to_w1
      · push Not at hent
        exact lift_R p hent
    -- 5b: Every `a ∈ C₁ \ {y'}` reaches `w₁` in `Hyz`.
    have reach_C₁ : ∀ a : {v : {u : V // u ≠ x} // v ≠ y' ∧ v ≠ z'}, a.1 ∈ C₁ →
        Hyz.Reachable a ⟨w₁, hw₁_yz⟩ := by
      intro a ha1
      obtain ⟨p⟩ := hHy'_conn.preconnected ⟨a.1, a.2.1⟩ ⟨w₁, hw₁_yz.1⟩
      obtain ⟨s, t, q, hq, hst, ht_out⟩ :=
        walk_prefix_before_enter p (Q := fun u : {v : {u : V // u ≠ x} // v ≠ y'} => u.1 ∉ C₁)
          (not_not.mpr ha1) ⟨⟨w₁, hw₁_yz.1⟩, p.end_mem_support, hC₁.not_mem⟩
      have hs1 : s.1 ∈ C₁ := not_not.mp (hq s q.end_mem_support)
      have htw1 : t.1 = w₁ := by
        rcases hC₁.boundary s.1 hs1 t.1 hst with h | h
        · exact (ht_out h).elim
        · exact h
      have lift_C1 : ∀ {u v : {w : {u : V // u ≠ x} // w ≠ y'}}
          (r : (H.induce (fun w => w ≠ y')).Walk u v) (hr : ∀ b ∈ r.support, b.1 ∈ C₁),
          Hyz.Reachable
            ⟨u.1, ⟨u.2, fun h => Finset.disjoint_left.mp hdisj (hr u r.start_mem_support) (h ▸ hz'C₂)⟩⟩
            ⟨v.1, ⟨v.2, fun h => Finset.disjoint_left.mp hdisj (hr v r.end_mem_support) (h ▸ hz'C₂)⟩⟩ := by
        intro u v r
        induction r with
        | nil => intro _; exact SimpleGraph.Reachable.refl Hyz _
        | @cons u' v' w' huv rest ih =>
          intro hr
          have hu1 := hr u' List.mem_cons_self
          have hv1 := hr v' (List.mem_cons_of_mem u' rest.start_mem_support)
          exact (SimpleGraph.reachable_of_adj (G := Hyz)
            (u := ⟨u'.1, ⟨u'.2, fun h => Finset.disjoint_left.mp hdisj hu1 (h ▸ hz'C₂)⟩⟩)
            (v := ⟨v'.1, ⟨v'.2, fun h => Finset.disjoint_left.mp hdisj hv1 (h ▸ hz'C₂)⟩⟩) huv).trans
            (ih (fun b hb => hr b (List.mem_cons_of_mem u' hb)))
      have ha_to_s := lift_C1 q (fun b hb => not_not.mp (hq b hb))
      exact ha_to_s.trans (SimpleGraph.reachable_of_adj (G := Hyz) (v := ⟨w₁, hw₁_yz⟩) (htw1 ▸ hst))
    -- 5c: Every `b ∈ C₂ \ {z'}` reaches `w₂` in `Hyz`, hence `w₁` in `Hyz`.
    have reach_C₂ : ∀ b : {v : {u : V // u ≠ x} // v ≠ y' ∧ v ≠ z'}, b.1 ∈ C₂ →
        Hyz.Reachable b ⟨w₁, hw₁_yz⟩ := by
      intro b hb2
      obtain ⟨p⟩ := hHz'_conn.preconnected ⟨b.1, b.2.2⟩ ⟨w₂, hw₂_yz.2⟩
      obtain ⟨s, t, q, hq, hst, ht_out⟩ :=
        walk_prefix_before_enter p (Q := fun u : {v : {u : V // u ≠ x} // v ≠ z'} => u.1 ∉ C₂)
          (not_not.mpr hb2) ⟨⟨w₂, hw₂_yz.2⟩, p.end_mem_support, hC₂.not_mem⟩
      have hs2 : s.1 ∈ C₂ := not_not.mp (hq s q.end_mem_support)
      have htw2 : t.1 = w₂ := by
        rcases hC₂.boundary s.1 hs2 t.1 hst with h | h
        · exact (ht_out h).elim
        · exact h
      have lift_C2 : ∀ {u v : {w : {u : V // u ≠ x} // w ≠ z'}}
          (r : (H.induce (fun w => w ≠ z')).Walk u v) (hr : ∀ a ∈ r.support, a.1 ∈ C₂),
          Hyz.Reachable
            ⟨u.1, ⟨fun h => Finset.disjoint_right.mp hdisj (hr u r.start_mem_support) (h ▸ hy'C₁), u.2⟩⟩
            ⟨v.1, ⟨fun h => Finset.disjoint_right.mp hdisj (hr v r.end_mem_support) (h ▸ hy'C₁), v.2⟩⟩ := by
        intro u v r
        induction r with
        | nil => intro _; exact SimpleGraph.Reachable.refl Hyz _
        | @cons u' v' w' huv rest ih =>
          intro hr
          have hu2 := hr u' List.mem_cons_self
          have hv2 := hr v' (List.mem_cons_of_mem u' rest.start_mem_support)
          exact (SimpleGraph.reachable_of_adj (G := Hyz)
            (u := ⟨u'.1, ⟨fun h => Finset.disjoint_right.mp hdisj hu2 (h ▸ hy'C₁), u'.2⟩⟩)
            (v := ⟨v'.1, ⟨fun h => Finset.disjoint_right.mp hdisj hv2 (h ▸ hy'C₁), v'.2⟩⟩) huv).trans
            (ih (fun a ha => hr a (List.mem_cons_of_mem u' ha)))
      have hb_to_s := lift_C2 q (fun a ha => not_not.mp (hq a ha))
      have hb_to_w2 : Hyz.Reachable b ⟨w₂, hw₂_yz⟩ :=
        hb_to_s.trans (SimpleGraph.reachable_of_adj (G := Hyz) (v := ⟨w₂, hw₂_yz⟩) (htw2 ▸ hst))
      exact hb_to_w2.trans (reach_R w₂ hw₂_not_C₁ hC₂.not_mem)
    have hHyz_conn : Hyz.Connected := by
      have all_w1 : ∀ a : {v : {u : V // u ≠ x} // v ≠ y' ∧ v ≠ z'}, Hyz.Reachable a ⟨w₁, hw₁_yz⟩ := by
        intro a
        by_cases ha1 : a.1 ∈ C₁
        · exact reach_C₁ a ha1
        · by_cases ha2 : a.1 ∈ C₂
          · exact reach_C₂ a ha2
          · exact reach_R a.1 ha1 ha2
      exact ⟨⟨⟨w₁, hw₁_yz⟩⟩, fun a b => (all_w1 a).trans (all_w1 b).symm⟩
    -- Step 6: `x` has degree `d ≥ 3`, so `x` has a third neighbor `u ∉ {y', z'}` in `H - {y', z'}`!
    have hex_third : ∃ u : V, G.Adj x u ∧ u ≠ y'.1 ∧ u ≠ z'.1 := by
      have hcard_x : (G.neighborFinset x).card = d := hreg x
      have hy_mem : y'.1 ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).mpr hxy'
      have hz_mem : z'.1 ∈ (G.neighborFinset x).erase y'.1 :=
        Finset.mem_erase.mpr ⟨hy'z'_ne.symm, (G.mem_neighborFinset _ _).mpr hxz'⟩
      have hpos : 0 < (((G.neighborFinset x).erase y'.1).erase z'.1).card := by
        rw [Finset.card_erase_of_mem hz_mem, Finset.card_erase_of_mem hy_mem]
        omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_erase, Finset.mem_erase, G.mem_neighborFinset] at hu
      exact ⟨u, hu.2.2, hu.2.1, hu.1⟩
    obtain ⟨u, hxu, huy, huz⟩ := hex_third
    have hux : u ≠ x := (G.ne_of_adj hxu).symm
    let Gyz := G.induce (fun v => v ≠ y'.1 ∧ v ≠ z'.1)
    let emb : SimpleGraph.Hom Hyz Gyz :=
      ⟨fun a => ⟨a.1.1, fun h => a.2.1 (Subtype.ext h), fun h => a.2.2 (Subtype.ext h)⟩,
       fun _ _ h => h⟩
    have hx_yz : x ≠ y'.1 ∧ x ≠ z'.1 := ⟨y'.2.symm, z'.2.symm⟩
    let u_Hyz : {v : {u : V // u ≠ x} // v ≠ y' ∧ v ≠ z'} :=
      ⟨⟨u, hux⟩, fun h => huy (congrArg Subtype.val h), fun h => huz (congrArg Subtype.val h)⟩
    have hGyz_conn : Gyz.Connected := by
      have reach_x : ∀ a : {v : V // v ≠ y'.1 ∧ v ≠ z'.1}, Gyz.Reachable a ⟨x, hx_yz⟩ := by
        intro a
        by_cases hax : a.1 = x
        · have : a = ⟨x, hx_yz⟩ := Subtype.ext hax
          rw [this]
          exact SimpleGraph.Reachable.refl Gyz _
        · let a' : {v : {u : V // u ≠ x} // v ≠ y' ∧ v ≠ z'} :=
            ⟨⟨a.1, hax⟩, fun h => a.2.1 (congrArg Subtype.val h), fun h => a.2.2 (congrArg Subtype.val h)⟩
          have ha_to_u : Gyz.Reachable a (emb u_Hyz) :=
            (hHyz_conn.preconnected a' u_Hyz).map emb
          exact ha_to_u.trans (SimpleGraph.reachable_of_adj (G := Gyz) (G.symm hxu))
      exact ⟨⟨⟨x, hx_yz⟩⟩, fun a b => (reach_x a).trans (reach_x b).symm⟩
    exact ⟨x, y'.1, z'.1, hxy', hxz', hy'z'_ne, hy'z'_na, hGyz_conn⟩

end ConnectivityAndCherry

/-! ## Section 4: Brooks's Theorem, `Δ ≤ 2` structure, and Reed corollaries -/

section BrooksAndReed

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Brooks's Theorem (1941; Lovász 1975)**:
Every connected finite simple graph `G` with `Δ(G) ≥ 3` that is not a complete graph (`G ≠ ⊤`)
satisfies `χ(G) ≤ Δ(G)`. -/
theorem brooks_theorem {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : 3 ≤ maxDeg G) (hntop : G ≠ ⊤) :
    chi G ≤ maxDeg G := by
  rw [chi_le_iff]
  -- Case 1: `G` is not `Δ`-regular.
  by_cases hreg : ∀ v : V, G.degree v = maxDeg G
  · -- Case 2: `G` is `Δ`-regular and has a cut-vertex `x`.
    by_cases h2conn : IsTwoConnected G
    · -- Case 3: `G` is `Δ`-regular, `2`-connected, and not complete ⇒ Lovász Cherry Lemma!
      obtain ⟨x, y, z, hxy, hxz, hyz_ne, hyz_na, hconn_yz⟩ :=
        exists_lovasz_cherry h2conn hΔ hreg hntop
      exact colorable_of_cherry (by omega) (degree_le_maxDeg G) hxy hxz hyz_ne hyz_na hconn_yz
    · -- `G` has a cut-vertex `x`: split `G - {x}` into components `C`; color each `C ∪ {x}` with `x` mapped to `0`.
      have hex_cut : ∃ x : V, ¬ (G.induce (fun v => v ≠ x)).Connected := by
        by_contra hall
        push Not at hall
        exact h2conn ⟨hconn, hall⟩
      obtain ⟨x, hx_disc⟩ := hex_cut
      let Gx := G.induce (fun v => v ≠ x)
      have hcomp_col : ∀ c : Gx.ConnectedComponent,
          ∃ col : {v : V // v = x ∨ ∃ hv : v ≠ x, c.supp ⟨v, hv⟩} → Fin (maxDeg G),
            col ⟨x, Or.inl rfl⟩ = ⟨0, by omega⟩ ∧
            ∀ a b, G.Adj a.1 b.1 → col a ≠ col b := by
        intro c
        let _ := Classical.decPred (fun v : V => v = x ∨ ∃ hv : v ≠ x, c.supp ⟨v, hv⟩)
        let P : V → Prop := fun v => v = x ∨ ∃ hv : v ≠ x, c.supp ⟨v, hv⟩
        let Gc := G.induce P
        obtain ⟨u₀, hu₀⟩ := Quotient.exists_rep c
        -- `c` gives a cut-component `(x, C)` of `G`.
        obtain ⟨C, hu₀C, hC⟩ := isCutComponent_of_component_delete x hx_disc u₀.1 u₀.2
        have hmem_iff : ∀ v : V, v ∈ C ↔ ∃ hv : v ≠ x, c.supp ⟨v, hv⟩ := by
          intro v
          constructor
          · intro hvC
            have hvx : v ≠ x := fun h => hC.not_mem (h ▸ hvC)
            refine ⟨hvx, ?_⟩
            obtain ⟨p⟩ := hC.connected.preconnected ⟨u₀.1, hu₀C⟩ ⟨v, hvC⟩
            let f : SimpleGraph.Hom (G.induce (fun z => z ∈ C)) Gx :=
              ⟨fun a => ⟨a.1, fun h => hC.not_mem (h ▸ a.2)⟩, fun _ _ h => h⟩
            have hreach : Gx.Reachable u₀ ⟨v, hvx⟩ := ⟨p.map f⟩
            rw [← hu₀]
            exact SimpleGraph.connectedComponentMk_eq_iff.mpr hreach.symm
          · rintro ⟨hvx, hsupp⟩
            rw [← hu₀] at hsupp
            have hreach : Gx.Reachable u₀ ⟨v, hvx⟩ :=
              (SimpleGraph.connectedComponentMk_eq_iff.mp hsupp).symm
            obtain ⟨p⟩ := hreach
            suffices ∀ {a b : {w : V // w ≠ x}} (q : Gx.Walk a b), a.1 ∈ C → b.1 ∈ C from
              this p hu₀C
            intro a b q
            induction q with
            | nil => exact id
            | @cons a' b' c' hab _ ih =>
              intro ha'
              rcases hC.boundary a'.1 ha' b'.1 hab with h | h
              · exact ih h
              · exact (b'.2 h).elim
        -- Show `Gc` is connected and `deg_{Gc}(x) < maxDeg G`.
        have hGc_conn : Gc.Connected := by
          obtain ⟨y, hyC, hxy⟩ := hC.exists_adj_in hconn
          have hyP : P y := Or.inr ((hmem_iff y).mp hyC)
          have reach_x : ∀ a : {v : V // P v}, Gc.Reachable a ⟨x, Or.inl rfl⟩ := by
            intro a
            rcases a.2 with hax | haC
            · have : a = ⟨x, Or.inl rfl⟩ := Subtype.ext hax
              rw [this]; exact SimpleGraph.Reachable.refl Gc _
            · have haC' : a.1 ∈ C := (hmem_iff a.1).mpr haC
              obtain ⟨p⟩ := hC.connected.preconnected ⟨a.1, haC'⟩ ⟨y, hyC⟩
              let f : SimpleGraph.Hom (G.induce (fun z => z ∈ C)) Gc :=
                ⟨fun z => ⟨z.1, Or.inr ((hmem_iff z.1).mp z.2)⟩, fun _ _ h => h⟩
              have hxy' : Gc.Reachable a ⟨y, hyP⟩ := ⟨p.map f⟩
              exact hxy'.trans
                (SimpleGraph.reachable_of_adj (show Gc.Adj ⟨y, hyP⟩ ⟨x, Or.inl rfl⟩ from G.symm hxy))
          exact ⟨⟨⟨x, Or.inl rfl⟩⟩, fun a b => (reach_x a).trans (reach_x b).symm⟩
        -- Since `G - {x}` has a vertex outside `C`, pick another cut-component `(x, C')` disjoint from `C`.
        obtain ⟨v₀, hv₀x, hv₀C⟩ := hC.outside_nonempty
        obtain ⟨C', hv₀C', hC'⟩ := isCutComponent_of_component_delete x hx_disc v₀ hv₀x
        obtain ⟨z, hzC', hxz⟩ := hC'.exists_adj_in hconn
        have hz_not_C : z ∉ C := by
          intro hzC
          obtain ⟨p⟩ := hC'.connected.preconnected ⟨v₀, hv₀C'⟩ ⟨z, hzC'⟩
          obtain ⟨a, b, q, hq, hab, hbC⟩ :=
            walk_prefix_before_enter p (Q := fun u : {w : V // w ∈ C'} => u.1 ∈ C)
              hv₀C ⟨⟨z, hzC'⟩, p.end_mem_support, hzC⟩
          rcases hC.boundary b.1 hbC a.1 (G.symm hab) with h | h
          · exact hq a q.end_mem_support h
          · exact hC'.not_mem (h ▸ a.2)
        have hdeg_x_lt : Gc.degree ⟨x, Or.inl rfl⟩ < maxDeg G := by
          have hsub : (Gc.neighborFinset ⟨x, Or.inl rfl⟩).image Subtype.val ⊆
              (G.neighborFinset x).erase z := by
            intro w hw
            rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
            rw [SimpleGraph.mem_neighborFinset] at ha
            rw [Finset.mem_erase, G.mem_neighborFinset]
            refine ⟨?_, ha⟩
            intro haz
            rcases a.2 with h | h
            · have hax : G.Adj x a.1 := ha
              rw [h] at hax
              exact G.loopless x hax
            · exact hz_not_C ((hmem_iff z).mpr (by rwa [← haz]))
          have hz_mem : z ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).mpr hxz
          unfold SimpleGraph.degree
          rw [← Finset.card_image_of_injective _ Subtype.val_injective]
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hz_mem] at h1
          have hdeg_x : (G.neighborFinset x).card = maxDeg G := hreg x
          omega
        have hGc_col : Gc.Colorable (maxDeg G) :=
          colorable_of_connected_exists_deg_lt hGc_conn
            (fun a => (G.degree_induce_le P a).trans (degree_le_maxDeg G a.1))
            ⟨x, Or.inl rfl⟩ hdeg_x_lt
        obtain ⟨col⟩ := hGc_col
        -- Swap `col ⟨x, _⟩` with `0` so every component assigns color `0` to `x`.
        let sw : Equiv.Perm (Fin (maxDeg G)) := Equiv.swap (col ⟨x, Or.inl rfl⟩) ⟨0, by omega⟩
        refine ⟨fun a => sw (col a), ?_, ?_⟩
        · simp [sw]
        · intro a b hab heq
          exact col.valid hab (sw.injective heq)
      choose col_c hcol_zero hcol_valid using hcomp_col
      refine ⟨⟨fun v => if hv : v = x then ⟨0, by omega⟩ else
        col_c (Gx.connectedComponentMk ⟨v, hv⟩) ⟨v, Or.inr ⟨hv, rfl⟩⟩, ?_⟩⟩
      intro u v huv
      by_cases hux : u = x <;> by_cases hvx : v = x
      · subst hux; subst hvx; exact (G.loopless _ huv).elim
      · simp only [hux, hvx, ↓reduceDIte]
        rw [← hcol_zero (Gx.connectedComponentMk ⟨v, hvx⟩)]
        exact hcol_valid _ ⟨x, Or.inl rfl⟩ ⟨v, Or.inr ⟨hvx, rfl⟩⟩ (hux ▸ huv)
      · simp only [hux, hvx, ↓reduceDIte]
        rw [← hcol_zero (Gx.connectedComponentMk ⟨u, hux⟩)]
        exact hcol_valid _ ⟨u, Or.inr ⟨hux, rfl⟩⟩ ⟨x, Or.inl rfl⟩ (hvx ▸ huv)
      · simp only [hux, hvx, ↓reduceDIte]
        have hcomp : Gx.connectedComponentMk ⟨u, hux⟩ = Gx.connectedComponentMk ⟨v, hvx⟩ :=
          SimpleGraph.connectedComponentMk_eq_iff.mpr
            (SimpleGraph.reachable_of_adj (show Gx.Adj ⟨u, hux⟩ ⟨v, hvx⟩ from huv))
        have hEq : ∀ (c₁ c₂ : Gx.ConnectedComponent) (hc : c₁ = c₂)
            (hu : c₁.supp ⟨u, hux⟩),
            col_c c₁ ⟨u, Or.inr ⟨hux, hu⟩⟩ = col_c c₂ ⟨u, Or.inr ⟨hux, hc ▸ hu⟩⟩ := by
          rintro c₁ _ rfl _; rfl
        rw [hEq (Gx.connectedComponentMk ⟨u, hux⟩) (Gx.connectedComponentMk ⟨v, hvx⟩) hcomp rfl]
        exact hcol_valid (Gx.connectedComponentMk ⟨v, hvx⟩)
          ⟨u, Or.inr ⟨hux, hcomp⟩⟩ ⟨v, Or.inr ⟨hvx, rfl⟩⟩ huv
  · push Not at hreg
    obtain ⟨r, hr⟩ := hreg
    have hr_lt : G.degree r < maxDeg G := lt_of_le_of_ne (degree_le_maxDeg G r) hr
    exact colorable_of_connected_exists_deg_lt hconn (degree_le_maxDeg G) r hr_lt

/-- General (possibly disconnected) Brooks's Theorem:
for EVERY finite simple graph `G` with `Δ(G) ≥ 3` and `ω(G) ≤ Δ(G)`, `χ(G) ≤ Δ(G)`. -/
theorem brooks_theorem_general {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : 3 ≤ maxDeg G) (hω : cliqueNum G ≤ maxDeg G) :
    chi G ≤ maxDeg G := by
  apply chi_le_of_forall_component
  intro c
  let _ := Classical.decPred c.supp
  let H := c.toSimpleGraph
  have hmax_le : maxDeg H ≤ maxDeg G := maxDeg_induce_le G c.supp
  by_cases hlt : maxDeg H < maxDeg G
  · exact (chi_le_maxDeg_add_one H).trans (by omega)
  · have heq : maxDeg H = maxDeg G := by omega
    have hHntop : H ≠ ⊤ := by
      intro htop
      have h1 := (eq_top_iff_cliqueNum_eq_maxDeg_add_one c.connected).mp htop
      have h2 := cliqueNum_induce_le G c.supp
      dsimp only [H, SimpleGraph.ConnectedComponent.toSimpleGraph] at h1 heq
      omega
    exact (brooks_theorem c.connected (heq ▸ hΔ) hHntop).trans (le_of_eq heq)

/-! ### Structure and `2`-colorability of connected graphs with `Δ(G) ≤ 2` -/

/-- Any connected graph with `maxDeg G ≤ 2` has at most `2` vertices of degree `≤ 1`.
(Also used in Vizing's theorem for alternating Kempe components.) -/
theorem card_deg_le_one_le_two_of_connected_maxDeg_le_two :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj],
      Fintype.card W = n → G.Connected → maxDeg G ≤ 2 →
      (Finset.univ.filter (fun v : W => G.degree v ≤ 1)).card ≤ 2 := by
  intro n
  induction n with
  | zero =>
    intro W _ _ G _ hcard hconn _
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr hconn.nonempty
    omega
  | succ m ih =>
    intro W _ _ G _ hcard hconn hΔ
    by_cases hsmall : Fintype.card W ≤ 2
    · exact (Finset.card_le_univ _).trans (by simpa using hsmall)
    · -- `|W| ≥ 3`. If no vertex has degree `≤ 1`, the count is `0 ≤ 2`.
      by_cases hex : (Finset.univ.filter (fun v : W => G.degree v ≤ 1)).Nonempty
      · obtain ⟨u, hu⟩ := hex
        rw [Finset.mem_filter] at hu
        -- Since `G` is connected and `|W| ≥ 3`, `u` has at least one neighbor, so `deg u = 1`.
        have hpos_u : 1 ≤ G.degree u := by
          obtain ⟨v, hv⟩ : ∃ v : W, v ≠ u := by
            by_contra hall; push Not at hall
            have : Fintype.card W ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => (hall a).trans (hall b).symm)
            omega
          obtain ⟨p⟩ := hconn.preconnected u v
          cases p with
          | nil => exact (hv rfl).elim
          | @cons _ w _ huw _ =>
            unfold SimpleGraph.degree
            exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr huw⟩
        have hdeg_u : G.degree u = 1 := by omega
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdeg_u
        have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (hw_eq ▸ Finset.mem_singleton_self w)
        have huniq_u : ∀ x : W, G.Adj u x → x = w := by
          intro x hux
          have := (G.mem_neighborFinset u x).mpr hux
          rw [hw_eq, Finset.mem_singleton] at this
          exact this
        -- `G' = G - {u}` is connected, has `m` vertices, and `maxDeg G' ≤ 2`.
        let G' := G.induce (fun x => x ≠ u)
        have hG'_card : Fintype.card {x : W // x ≠ u} = m := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
          omega
        have hG'_conn : G'.Connected := by
          have hw_ne : w ≠ u := (G.ne_of_adj huw).symm
          have reach_w : ∀ x : {v : W // v ≠ u}, G'.Reachable x ⟨w, hw_ne⟩ := by
            intro x
            obtain ⟨p⟩ := hconn.preconnected x.1 w
            by_cases hent : ∃ z ∈ p.support, z = u
            · obtain ⟨a, b, q, hq, hab, rfl⟩ :=
                walk_prefix_before_enter p (Q := fun z => z = u) x.2 hent
              have haw : a = w := huniq_u a (G.symm hab)
              subst haw
              exact ⟨q.liftInduce hq⟩
            · push Not at hent
              exact ⟨p.liftInduce hent⟩
          exact ⟨⟨⟨w, hw_ne⟩⟩, fun a b => (reach_w a).trans (reach_w b).symm⟩
        have hG'_Δ : maxDeg G' ≤ 2 := (maxDeg_induce_le G (fun x => x ≠ u)).trans hΔ
        have hih := ih G' hG'_card hG'_conn hG'_Δ
        -- Check `deg_G(w)`: since `|W| ≥ 3` and `G` is connected, `w` has another neighbor besides `u`, so `deg_G(w) = 2`!
        have hdeg_w_ge : 2 ≤ G.degree w := by
          obtain ⟨v, hvu, hvw⟩ : ∃ v : W, v ≠ u ∧ v ≠ w := by
            have hlt : ({u, w} : Finset W).card < (Finset.univ : Finset W).card := by
              rw [Finset.card_pair (G.ne_of_adj huw), Finset.card_univ]; omega
            obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
            exact ⟨v, hv.1, hv.2⟩
          obtain ⟨p⟩ := hG'_conn.preconnected ⟨w, (G.ne_of_adj huw).symm⟩ ⟨v, hvu⟩
          cases p with
          | nil => exact (hvw rfl).elim
          | @cons _ z _ hwz _ =>
            have hsub : ({u, z.1} : Finset W) ⊆ G.neighborFinset w := by
              intro a ha
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rw [G.mem_neighborFinset]
              rcases ha with rfl | rfl
              · exact G.symm huw
              · exact hwz
            have huz_ne : u ≠ z.1 := z.2.symm
            unfold SimpleGraph.degree
            have := Finset.card_le_card hsub
            rwa [Finset.card_pair huz_ne] at this
        have hdeg_w : G.degree w = 2 := by
          have := (maxDeg_le_iff G 2).mp hΔ w
          omega
        -- Inject `{v | G.degree v ≤ 1}` into `{x : {v // v ≠ u} | G'.degree x ≤ 1}` by sending `u ↦ w` and `v ↦ v`!
        have hdeg_w' : G'.degree ⟨w, (G.ne_of_adj huw).symm⟩ ≤ 1 := by
          have hsub : (G'.neighborFinset ⟨w, (G.ne_of_adj huw).symm⟩).image Subtype.val ⊆
              (G.neighborFinset w).erase u := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
            rw [Finset.mem_erase, G.mem_neighborFinset]
            exact ⟨a.2, (SimpleGraph.mem_neighborFinset G' _ _).mp ha⟩
          have hu_mem : u ∈ G.neighborFinset w := (G.mem_neighborFinset _ _).mpr (G.symm huw)
          unfold SimpleGraph.degree
          rw [← Finset.card_image_of_injective _ Subtype.val_injective]
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hu_mem] at h1
          have hdw : (G.neighborFinset w).card = 2 := hdeg_w
          omega
        have hcard_le : (Finset.univ.filter (fun v : W => G.degree v ≤ 1)).card ≤
            (Finset.univ.filter (fun x : {v : W // v ≠ u} => G'.degree x ≤ 1)).card := by
          refine Finset.card_le_card_of_injOn
            (fun v => if h : v = u then ⟨w, (G.ne_of_adj huw).symm⟩ else ⟨v, h⟩) ?_ ?_
          · intro v hv
            rw [Finset.mem_coe, Finset.mem_filter] at hv ⊢
            by_cases hvu : v = u
            · simp only [hvu, ↓reduceDIte]
              exact ⟨Finset.mem_univ _, hdeg_w'⟩
            · simp only [hvu, ↓reduceDIte]
              exact ⟨Finset.mem_univ _, (G.degree_induce_le (fun x => x ≠ u) ⟨v, hvu⟩).trans hv.2⟩
          · intro a ha b hb hab
            rw [Finset.mem_coe, Finset.mem_filter] at ha hb
            by_cases hau : a = u <;> by_cases hbu : b = u
            · exact hau.trans hbu.symm
            · simp only [hau, hbu, ↓reduceDIte] at hab
              have hbw : b = w := (congrArg Subtype.val hab).symm
              rw [hbw] at hb
              omega
            · simp only [hau, hbu, ↓reduceDIte] at hab
              have haw : a = w := congrArg Subtype.val hab
              rw [haw] at ha
              omega
            · simp only [hau, hbu, ↓reduceDIte] at hab
              exact congrArg Subtype.val hab
        exact hcard_le.trans hih
      · rw [Finset.not_nonempty_iff_eq_empty.mp hex]
        simp

/-- Every connected graph with `Δ(G) ≤ 2` that is not an odd cycle (i.e., either not `2`-regular
or of even order) is `2`-colorable. -/
theorem colorable_two_of_maxDeg_le_two_not_odd_cycle {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : maxDeg G ≤ 2)
    (hnot_odd : (∃ r : V, G.degree r < 2) ∨ Even (Fintype.card V)) :
    chi G ≤ 2 := by
  rw [chi_le_iff]
  rcases hnot_odd with ⟨r, hr⟩ | heven
  · exact colorable_of_connected_exists_deg_lt hconn
      (fun v => (degree_le_maxDeg G v).trans hΔ) r hr
  · by_cases hreg : ∀ v : V, G.degree v = 2
    · -- Connected `2`-regular graph on an even number `n` of vertices: trace the unique cycle!
      obtain ⟨v₀⟩ := hconn.nonempty
      have hdeg_v₀ : (G.neighborFinset v₀).card = 2 := hreg v₀
      obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v₀).card)
      have hv₀v₁ : G.Adj v₀ v₁ := (G.mem_neighborFinset v₀ v₁).mp hv₁
      -- For every vertex `b` and neighbor `a`, there is a unique other neighbor `next a b`.
      have hex_other : ∀ (a b : V), G.Adj a b → ∃ c : V, G.Adj b c ∧ c ≠ a := by
        intro a b hab
        have ha_mem : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr (G.symm hab)
        have hpos : 0 < ((G.neighborFinset b).erase a).card := by
          rw [Finset.card_erase_of_mem ha_mem]
          have : (G.neighborFinset b).card = 2 := hreg b
          omega
        obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_erase, G.mem_neighborFinset] at hc
        exact ⟨c, hc.2, hc.1⟩
      have hother_unique : ∀ (a b c₁ c₂ : V),
          G.Adj a b → G.Adj b c₁ → c₁ ≠ a → G.Adj b c₂ → c₂ ≠ a → c₁ = c₂ := by
        intro a b c₁ c₂ hab hbc₁ hc₁a hbc₂ hc₂a
        by_contra hne
        have hsub : ({a, c₁, c₂} : Finset V) ⊆ G.neighborFinset b := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [G.mem_neighborFinset]
          rcases hx with rfl | rfl | rfl
          · exact G.symm hab
          · exact hbc₁
          · exact hbc₂
        have hcard3 : ({a, c₁, c₂} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
          simp [hc₁a.symm, hc₂a.symm]
        have hle := Finset.card_le_card hsub
        have hdegb : (G.neighborFinset b).card = 2 := hreg b
        omega
      -- Define the deterministic cycle step `(a, b) ↦ (b, next a b)`.
      let step : {p : V × V // G.Adj p.1 p.2} → {p : V × V // G.Adj p.1 p.2} :=
        fun p => ⟨(p.1.2, (hex_other p.1.1 p.1.2 p.2).choose), (hex_other p.1.1 p.1.2 p.2).choose_spec.1⟩
      have hstep_ne : ∀ p : {p : V × V // G.Adj p.1 p.2}, (step p).1.2 ≠ p.1.1 :=
        fun p => (hex_other p.1.1 p.1.2 p.2).choose_spec.2
      have hstep_inj : Function.Injective step := by
        intro p q hpq
        have h1 : p.1.2 = q.1.2 := congrArg (fun x => x.1.1) hpq
        have h2 : (step p).1.2 = (step q).1.2 := congrArg (fun x => x.1.2) hpq
        apply Subtype.ext
        apply Prod.ext _ h1
        have hp_adj : G.Adj p.1.2 p.1.1 := G.symm p.2
        have hq_adj : G.Adj p.1.2 q.1.1 := h1 ▸ G.symm q.2
        have hne_p : p.1.1 ≠ (step p).1.2 := (hstep_ne p).symm
        have hne_q : q.1.1 ≠ (step p).1.2 := h2 ▸ (hstep_ne q).symm
        exact hother_unique (step p).1.2 p.1.2 p.1.1 q.1.1
          (G.symm (step p).2) hp_adj hne_p hq_adj hne_q
      let start : {p : V × V // G.Adj p.1 p.2} := ⟨(v₀, v₁), hv₀v₁⟩
      let seq : ℕ → V := fun k => (step^[k] start).1.1
      have hseq_adj : ∀ k : ℕ, G.Adj (seq k) (seq (k + 1)) := by
        intro k
        have h1 : seq (k + 1) = (step^[k] start).1.2 := by
          dsimp only [seq]
          rw [Function.iterate_succ_apply']
        rw [h1]
        exact (step^[k] start).2
      have hseq_adj_prev : ∀ k : ℕ, G.Adj (seq (k + 1)) (seq (k + 2)) ∧ seq (k + 2) ≠ seq k := by
        intro k
        refine ⟨hseq_adj (k + 1), ?_⟩
        have h2 : seq (k + 2) = (step (step^[k] start)).1.2 := by
          dsimp only [seq]
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        rw [h2]
        exact hstep_ne (step^[k] start)
      -- By finiteness, `step` is periodic on `start`, so `∃ T > 0, seq T = seq 0`.
      let T : ℕ := by
        classical
        have hexT : ∃ t : ℕ, 0 < t ∧ seq t = v₀ := by
          obtain ⟨i, j, hij_ne, heq⟩ :=
            Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => step^[k] start)
          obtain ⟨a, b, hab, heq'⟩ : ∃ a b : ℕ, a < b ∧ step^[a] start = step^[b] start := by
            rcases lt_or_gt_of_ne hij_ne with h | h
            · exact ⟨i, j, h, heq⟩
            · exact ⟨j, i, h, heq.symm⟩
          have h0 : step^[0] start = step^[b - a] start := by
            have hcomp : step^[a] (step^[0] start) = step^[a] (step^[b - a] start) := by
              simp only [Function.iterate_zero, id_eq]
              rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hab)]
              exact heq'
            exact (hstep_inj.iterate a) hcomp
          refine ⟨b - a, by omega, ?_⟩
          have := congrArg (fun x => x.1.1) h0.symm
          simpa [seq, start] using this
        exact Nat.find hexT
      have hT_pos : 0 < T := by
        classical
        exact (Nat.find_spec (p := fun t => 0 < t ∧ seq t = v₀) _).1
      have hT_eq : seq T = v₀ := by
        classical
        exact (Nat.find_spec (p := fun t => 0 < t ∧ seq t = v₀) _).2
      have hT_min : ∀ k : ℕ, 0 < k → k < T → seq k ≠ v₀ := by
        classical
        intro k hk hlt
        have h := Nat.find_min (p := fun t => 0 < t ∧ seq t = v₀) _ hlt
        exact fun heq => h ⟨hk, heq⟩
      have hT_ge3 : 3 ≤ T := by
        have h1 : seq 1 ≠ v₀ := (G.ne_of_adj hv₀v₁).symm
        have h2 : seq 2 ≠ v₀ := (hseq_adj_prev 0).2
        by_contra hlt
        have : T = 1 ∨ T = 2 := by omega
        rcases this with h | h <;> rw [h] at hT_eq
        · exact h1 hT_eq
        · exact h2 hT_eq
      -- `S = {seq 0, ..., seq (T - 1)}` is closed under adjacency in `G`, hence `S = univ`!
      let S : Finset V := (Finset.range T).image seq
      have hS_inj : Set.InjOn seq (Finset.range T : Set ℕ) := by
        intro i hi j hj heq
        rw [Finset.mem_coe, Finset.mem_range] at hi hj
        by_contra hne
        -- WLOG `i < j < T`. Take minimal `j - i`? Even simpler: walk backwards from `i` and `j`!
        -- Actually if `seq i = seq j` with `0 < i < j < T`:
        -- `seq 0, ..., seq (T - 1)` can't repeat: if `i = 0`, contradicts `hT_min j`.
        -- If minimal `j` with `∃ i < j, seq i = seq j`, then `seq i` has `3` distinct neighbors
        -- (`seq (i - 1)`, `seq (i + 1)`, `seq (j - 1)` — or `seq (j - 1) ∈ {seq (i - 1), seq (i + 1)}`,
        -- which either yields an earlier repeat or `seq (j - 2) = seq i`!).
        suffices ∀ (j : ℕ), j < T → ∀ (i : ℕ), i < j → seq i ≠ seq j by
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · exact this j hj i hlt heq
          · exact hne rfl
          · exact this i hi j hgt heq.symm
        intro j
        induction j with
        | zero => intro _ i hi; omega
        | succ j ih =>
          intro hjT i hij heq
          by_cases hi0 : i = 0
          · subst hi0
            exact hT_min (j + 1) (by omega) hjT heq.symm
          · -- `0 < i < j + 1 < T`. Look at neighbors of `seq i = seq (j + 1)`:
            -- `seq (i - 1)` and `seq (i + 1)` are the two distinct neighbors of `seq i`.
            have hi_adj1 : G.Adj (seq (i - 1)) (seq i) := by
              have : i - 1 + 1 = i := by omega
              rw [← this]; exact hseq_adj (i - 1)
            have hi_adj2 : G.Adj (seq i) (seq (i + 1)) := hseq_adj i
            have hi_ne : seq (i + 1) ≠ seq (i - 1) := by
              have h := (hseq_adj_prev (i - 1)).2
              have h1 : i - 1 + 2 = i + 1 := by omega
              rw [h1] at h; exact h
            have hj_adj : G.Adj (seq j) (seq (j + 1)) := hseq_adj j
            -- Since `deg(seq i) = 2`, `seq j ∈ {seq (i - 1), seq (i + 1)}`!
            have hj_mem : seq j = seq (i - 1) ∨ seq j = seq (i + 1) := by
              by_contra hneither
              push Not at hneither
              have h3 := hother_unique (seq (i - 1)) (seq i) (seq (i + 1)) (seq j)
                hi_adj1 hi_adj2 hi_ne (heq ▸ G.symm hj_adj) hneither.1
              exact hneither.2 h3.symm
            rcases hj_mem with h1 | h2
            · -- `seq j = seq (i - 1)`, with `i - 1 < j`: contradicts IH!
              exact ih (by omega) (i - 1) (by omega) h1.symm
            · -- `seq j = seq (i + 1)`:
              by_cases hji : j = i
              · rw [hji] at h2
                exact (G.ne_of_adj (hseq_adj i)) h2
              · by_cases hjeq : j = i + 1
                · have : j + 1 = i + 2 := by omega
                  rw [this] at heq
                  exact (hseq_adj_prev i).2 heq.symm
                · exact ih (by omega) (i + 1) (by omega) h2.symm
      -- Show `S` is closed under `G.Adj`, hence `S = Finset.univ`!
      have hS_closed : ∀ u ∈ S, ∀ w : V, G.Adj u w → w ∈ S := by
        intro u hu w huw
        rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
        rw [Finset.mem_range] at hk
        by_cases hk0 : k = 0
        · subst hk0
          -- Neighbors of `seq 0 = v₀` are `seq 1` and `seq (T - 1)`!
          have h1 : G.Adj (seq 0) (seq 1) := hseq_adj 0
          have h2 : G.Adj (seq (T - 1)) (seq 0) := by
            have : T - 1 + 1 = T := by omega
            have h := hseq_adj (T - 1)
            rwa [this, hT_eq] at h
          have hne12 : seq 1 ≠ seq (T - 1) := by
            intro h
            have := hS_inj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h
            omega
          by_cases hw : w = seq (T - 1)
          · rw [hw]; exact Finset.mem_image_of_mem seq (Finset.mem_range.mpr (by omega))
          · have hweq : w = seq 1 :=
              hother_unique (seq (T - 1)) (seq 0) w (seq 1) h2 huw hw h1 hne12
            rw [hweq]; exact Finset.mem_image_of_mem seq (Finset.mem_range.mpr (by omega))
        · -- `0 < k < T`: neighbors of `seq k` are `seq (k - 1)` and `seq (k + 1)`!
          have h1 : G.Adj (seq (k - 1)) (seq k) := by
            have : k - 1 + 1 = k := by omega
            rw [← this]; exact hseq_adj (k - 1)
          have h2 : G.Adj (seq k) (seq (k + 1)) := hseq_adj k
          have hne : seq (k + 1) ≠ seq (k - 1) := by
            have h := (hseq_adj_prev (k - 1)).2
            have h' : k - 1 + 2 = k + 1 := by omega
            rw [h'] at h; exact h
          by_cases hw : w = seq (k - 1)
          · rw [hw]; exact Finset.mem_image_of_mem seq (Finset.mem_range.mpr (by omega))
          · have hweq : w = seq (k + 1) :=
              hother_unique (seq (k - 1)) (seq k) w (seq (k + 1)) h1 huw hw h2 hne
            rw [hweq]
            by_cases hkT : k + 1 = T
            · rw [hkT, hT_eq]
              have hv₀0 : seq 0 = v₀ := rfl
              rw [← hv₀0]
              exact Finset.mem_image_of_mem seq (Finset.mem_range.mpr hT_pos)
            · exact Finset.mem_image_of_mem seq (Finset.mem_range.mpr (by omega))
      have hS_univ : S = Finset.univ := by
        ext v
        simp only [Finset.mem_univ, iff_true]
        obtain ⟨p⟩ := hconn.preconnected v₀ v
        have hv₀S : v₀ ∈ S := by
          have hv₀0 : seq 0 = v₀ := rfl
          rw [← hv₀0]
          exact Finset.mem_image_of_mem seq (Finset.mem_range.mpr hT_pos)
        suffices ∀ {a b : V} (q : G.Walk a b), a ∈ S → b ∈ S from this p hv₀S
        intro a b q
        induction q with
        | nil => exact id
        | cons hadj _ ih => exact fun ha => ih (hS_closed _ ha _ hadj)
      have hT_eq_card : T = Fintype.card V := by
        have hcardS : S.card = T := by
          rw [Finset.card_image_of_injOn hS_inj, Finset.card_range]
        rw [← hcardS, hS_univ, Finset.card_univ]
      have hT_even : Even T := hT_eq_card ▸ heven
      -- Every vertex has a unique index `idx v < T` with `seq (idx v) = v`; color by `idx v % 2`!
      have hex_idx : ∀ v : V, ∃ k < T, seq k = v := by
        intro v
        have hvS : v ∈ S := hS_univ.symm ▸ Finset.mem_univ v
        rcases Finset.mem_image.mp hvS with ⟨k, hk, hkv⟩
        exact ⟨k, Finset.mem_range.mp hk, hkv⟩
      choose idx hidx_lt hidx_eq using hex_idx
      refine ⟨⟨fun v => ⟨idx v % 2, Nat.mod_lt _ (by omega)⟩, ?_⟩⟩
      intro u v huv heq
      have hmod : idx u % 2 = idx v % 2 := congrArg Fin.val heq
      -- Check the two neighbors of `seq (idx u)`!
      set k := idx u
      set l := idx v
      have hkT : k < T := hidx_lt u
      have hlT : l < T := hidx_lt v
      have hadj_kl : G.Adj (seq k) (seq l) := by rwa [hidx_eq u, hidx_eq v]
      rcases hT_even with ⟨m, hm⟩
      by_cases hk0 : k = 0
      · rw [hk0] at hadj_kl hmod
        have h1 : G.Adj (seq 0) (seq 1) := hseq_adj 0
        have h2 : G.Adj (seq (T - 1)) (seq 0) := by
          have : T - 1 + 1 = T := by omega
          have h := hseq_adj (T - 1); rwa [this, hT_eq] at h
        have hne12 : seq 1 ≠ seq (T - 1) := by
          intro h
          have := hS_inj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h
          omega
        by_cases hl : seq l = seq (T - 1)
        · have hl_eq : l = T - 1 :=
            hS_inj (Finset.mem_coe.mpr (Finset.mem_range.mpr hlT))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) hl
          omega
        · have hl_eq1 : seq l = seq 1 :=
            hother_unique (seq (T - 1)) (seq 0) (seq l) (seq 1) h2 hadj_kl hl h1 hne12
          have hl_eq : l = 1 :=
            hS_inj (Finset.mem_coe.mpr (Finset.mem_range.mpr hlT))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) hl_eq1
          omega
      · have h1 : G.Adj (seq (k - 1)) (seq k) := by
          have : k - 1 + 1 = k := by omega
          rw [← this]; exact hseq_adj (k - 1)
        have h2 : G.Adj (seq k) (seq (k + 1)) := hseq_adj k
        have hne : seq (k + 1) ≠ seq (k - 1) := by
          have h := (hseq_adj_prev (k - 1)).2
          have h' : k - 1 + 2 = k + 1 := by omega
          rw [h'] at h; exact h
        by_cases hl : seq l = seq (k - 1)
        · have hl_eq : l = k - 1 :=
            hS_inj (Finset.mem_coe.mpr (Finset.mem_range.mpr hlT))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) hl
          omega
        · have hl_eq1 : seq l = seq (k + 1) :=
            hother_unique (seq (k - 1)) (seq k) (seq l) (seq (k + 1)) h1 hadj_kl hl h2 hne
          by_cases hkT1 : k + 1 = T
          · rw [hkT1, hT_eq] at hl_eq1
            have hl_eq : l = 0 :=
              hS_inj (Finset.mem_coe.mpr (Finset.mem_range.mpr hlT))
                (Finset.mem_coe.mpr (Finset.mem_range.mpr hT_pos)) hl_eq1
            omega
          · have hl_eq : l = k + 1 :=
              hS_inj (Finset.mem_coe.mpr (Finset.mem_range.mpr hlT))
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) hl_eq1
            omega
    · push Not at hreg
      obtain ⟨r, hr⟩ := hreg
      have hr_lt : G.degree r < 2 := lt_of_le_of_ne ((degree_le_maxDeg G r).trans hΔ) hr
      exact colorable_of_connected_exists_deg_lt hconn
        (fun v => (degree_le_maxDeg G v).trans hΔ) r hr_lt

/-! ### Immediate Unconditional Reed Corollaries -/

/-- Every finite simple graph with `Δ(G) ≥ 3` and `ω(G) ≥ Δ(G) - 2` satisfies Reed's Conjecture. -/
theorem reed_of_clique_ge_maxDeg_sub_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : 3 ≤ maxDeg G) (hω : maxDeg G - 2 ≤ cliqueNum G) :
    chi G ≤ reedBound G := by
  by_cases hge : maxDeg G ≤ cliqueNum G
  · exact reed_of_clique_ge_maxDeg hge
  · have hbr := brooks_theorem_general hΔ (by omega)
    have hrb : maxDeg G ≤ reedBound G := by
      unfold reedBound
      omega
    exact hbr.trans hrb

/-- Every finite simple graph with `ω(G) ≥ Δ(G) - 1` satisfies Reed's Conjecture. -/
theorem reed_of_clique_ge_maxDeg_sub_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hω : maxDeg G - 1 ≤ cliqueNum G) :
    chi G ≤ reedBound G := by
  by_cases hΔ : 3 ≤ maxDeg G
  · exact reed_of_clique_ge_maxDeg_sub_two hΔ (by omega)
  · by_cases hΔ1 : 1 ≤ maxDeg G
    · have h2 := two_le_cliqueNum_of_one_le_maxDeg hΔ1
      exact reed_of_clique_ge_maxDeg (by omega)
    · have hΔ0 : maxDeg G = 0 := by omega
      have hrb : reedBound G = 1 := by
        have hle := cliqueNum_le_maxDeg_add_one G
        unfold reedBound
        omega
      rw [hrb]
      exact (chi_le_maxDeg_add_one G).trans (by omega)

/-- **Reed's Conjecture for ALL graphs with `Δ(G) ≤ 4`**:
every finite simple graph `G` with `maxDeg G ≤ 4` satisfies `χ(G) ≤ reedBound G`. -/
theorem reed_of_maxDegree_le_four {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : maxDeg G ≤ 4) : chi G ≤ reedBound G := by
  by_cases hΔ3 : 3 ≤ maxDeg G
  · have h2 := two_le_cliqueNum_of_one_le_maxDeg (G := G) (by omega)
    exact reed_of_clique_ge_maxDeg_sub_two hΔ3 (by omega)
  · by_cases hΔ1 : 1 ≤ maxDeg G
    · have h2 := two_le_cliqueNum_of_one_le_maxDeg hΔ1
      exact reed_of_clique_ge_maxDeg (by omega)
    · have hΔ0 : maxDeg G = 0 := by omega
      have hrb : reedBound G = 1 := by
        have hle := cliqueNum_le_maxDeg_add_one G
        unfold reedBound
        omega
      rw [hrb]
      exact (chi_le_maxDeg_add_one G).trans (by omega)

/-- Every finite simple graph with `Δ(G) = 5` and `ω(G) ≥ 3` satisfies Reed's Conjecture. -/
theorem reed_of_maxDegree_five_and_triangle {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : maxDeg G = 5) (hω : 3 ≤ cliqueNum G) :
    chi G ≤ reedBound G :=
  reed_of_clique_ge_maxDeg_sub_two (by omega) (by omega)

end BrooksAndReed

end ReedBound
