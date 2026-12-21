import spectral_graphs.defs

open Finset Matrix SimpleGraph

namespace SpectralGraphs

section BollobasErdosHelpers

/-- Pure algebraic lower bound for the vertex-deletion difference in the `k ≥ 2` case. -/
private lemma bollobas_erdos_term_bound {k d n : ℕ}
    (hk : 2 ≤ k) (hkd : k ≤ d) (hdn : d + 1 ≤ n) :
    (Real.sqrt ((n : ℝ) - 1) - Real.sqrt ((n : ℝ) - 2)) *
      ((Real.sqrt k + Real.sqrt ((k : ℝ) - 1)) / (2 * k)) ≤
    (Real.sqrt ((k : ℝ) * d))⁻¹ +
      (((d : ℝ) - 1) / Real.sqrt k +
        ((k : ℝ) - 1) / 2 * ((Real.sqrt ((k : ℝ) - 1))⁻¹ - (Real.sqrt k)⁻¹)) *
      ((Real.sqrt d)⁻¹ - (Real.sqrt ((d : ℝ) - 1))⁻¹) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
    linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
    linarith
  set a := Real.sqrt (k : ℝ)
  set b := Real.sqrt ((k : ℝ) - 1)
  set c := Real.sqrt (d : ℝ)
  set e := Real.sqrt ((d : ℝ) - 1)
  have ha : 0 < a := Real.sqrt_pos.mpr hk_pos
  have hb : 0 < b := Real.sqrt_pos.mpr hk1_pos
  have hc : 0 < c := Real.sqrt_pos.mpr hd_pos
  have he : 0 < e := Real.sqrt_pos.mpr hd1_pos
  have ha2 : a ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
  have hb2 : b ^ 2 = (k : ℝ) - 1 := Real.sq_sqrt hk1_pos.le
  have hc2 : c ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
  have he2 : e ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt hd1_pos.le
  have hab : b < a := Real.sqrt_lt_sqrt hk1_pos.le (by linarith)
  have hce : e < c := Real.sqrt_lt_sqrt hd1_pos.le (by linarith)
  have hca : a ≤ c := Real.sqrt_le_sqrt (by exact_mod_cast hkd)
  have heb : b ≤ e := Real.sqrt_le_sqrt (by
    have : (k : ℝ) ≤ d := by exact_mod_cast hkd
    linarith)
  -- Rewrite the RHS into factored form `(c - e) * (1 / a - b * (a - b) / (2 * a * c * e))`.
  have hrhs : (Real.sqrt ((k : ℝ) * d))⁻¹ +
      (((d : ℝ) - 1) / a + ((k : ℝ) - 1) / 2 * (b⁻¹ - a⁻¹)) * (c⁻¹ - e⁻¹) =
      (c - e) * (1 / a - b * (a - b) / (2 * a * c * e)) := by
    rw [Real.sqrt_mul hk_pos.le]
    change (a * c)⁻¹ + (((d : ℝ) - 1) / a + ((k : ℝ) - 1) / 2 * (b⁻¹ - a⁻¹)) * (c⁻¹ - e⁻¹) = _
    have h1 : (d : ℝ) - 1 = e ^ 2 := he2.symm
    have h2 : (k : ℝ) - 1 = b ^ 2 := hb2.symm
    have h3 : c ^ 2 - e ^ 2 = 1 := by linarith
    rw [h1, h2]
    field_simp
    linear_combination -2 * e * h3
  rw [hrhs]
  -- Lower bound the second factor using `a * b ≤ c * e`.
  have hfac2 : (a + b) / (2 * k) ≤ 1 / a - b * (a - b) / (2 * a * c * e) := by
    have hprod : a * b ≤ c * e := mul_le_mul hca heb hb.le hc.le
    have hdiv : b * (a - b) / (2 * a * c * e) ≤ (a - b) / (2 * a ^ 2) := by
      have hnum_nonneg : 0 ≤ a - b := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos_fac : 0 ≤ 2 * a * (a - b) := by positivity
      nlinarith
    have heq : 1 / a - (a - b) / (2 * a ^ 2) = (a + b) / (2 * k) := by
      rw [← ha2]
      field_simp
      ring
    linarith
  -- Lower bound the first factor `c - e ≥ √(n - 1) - √(n - 2)`.
  have hfac1 : Real.sqrt ((n : ℝ) - 1) - Real.sqrt ((n : ℝ) - 2) ≤ c - e := by
    have hdn' : (d : ℝ) ≤ (n : ℝ) - 1 := by
      have : (d : ℝ) + 1 ≤ n := by exact_mod_cast hdn
      linarith
    have h1 : c ≤ Real.sqrt ((n : ℝ) - 1) := Real.sqrt_le_sqrt hdn'
    have h2 : e ≤ Real.sqrt ((n : ℝ) - 2) := Real.sqrt_le_sqrt (by linarith)
    have hce_id : (c - e) * (c + e) = 1 := by nlinarith [hc2, he2]
    have hnn_id : (Real.sqrt ((n : ℝ) - 1) - Real.sqrt ((n : ℝ) - 2)) *
        (Real.sqrt ((n : ℝ) - 1) + Real.sqrt ((n : ℝ) - 2)) = 1 := by
      have s1 : Real.sqrt ((n : ℝ) - 1) ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt hn1_pos.le
      have s2 : Real.sqrt ((n : ℝ) - 2) ^ 2 = (n : ℝ) - 2 := Real.sq_sqrt hn2_pos.le
      nlinarith
    have hsum_pos : 0 < c + e := by positivity
    have hsum_n_pos : 0 < Real.sqrt ((n : ℝ) - 1) + Real.sqrt ((n : ℝ) - 2) := by positivity
    have hsum_le : c + e ≤ Real.sqrt ((n : ℝ) - 1) + Real.sqrt ((n : ℝ) - 2) := by linarith
    have hinv : (Real.sqrt ((n : ℝ) - 1) + Real.sqrt ((n : ℝ) - 2))⁻¹ ≤ (c + e)⁻¹ :=
      inv_anti₀ hsum_pos hsum_le
    have hl : Real.sqrt ((n : ℝ) - 1) - Real.sqrt ((n : ℝ) - 2) =
        (Real.sqrt ((n : ℝ) - 1) + Real.sqrt ((n : ℝ) - 2))⁻¹ := by
      field_simp; linarith
    have hr : c - e = (c + e)⁻¹ := by
      field_simp; linarith
    rw [hl, hr]
    exact hinv
  have hfac1_nonneg : 0 ≤ Real.sqrt ((n : ℝ) - 1) - Real.sqrt ((n : ℝ) - 2) := by
    have : Real.sqrt ((n : ℝ) - 2) ≤ Real.sqrt ((n : ℝ) - 1) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hfac2_nonneg : 0 ≤ (a + b) / (2 * k) := by positivity
  exact mul_le_mul hfac1 hfac2 hfac2_nonneg (by linarith)

/-- Degree-1 vertex deletion algebraic bound. -/
private lemma bollobas_erdos_deg1_bound {d n : ℕ} (hd : 2 ≤ d) (hdn : d + 1 ≤ n) :
    Real.sqrt ((n : ℝ) - 1) - Real.sqrt ((n : ℝ) - 2) ≤
      (Real.sqrt (d : ℝ))⁻¹ + ((d : ℝ) - 1) * ((Real.sqrt (d : ℝ))⁻¹ - (Real.sqrt ((d : ℝ) - 1))⁻¹) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
    linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
    linarith
  set c := Real.sqrt (d : ℝ)
  set e := Real.sqrt ((d : ℝ) - 1)
  have hc : 0 < c := Real.sqrt_pos.mpr hd_pos
  have he : 0 < e := Real.sqrt_pos.mpr hd1_pos
  have hc2 : c ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
  have he2 : e ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt hd1_pos.le
  have hrhs : c⁻¹ + ((d : ℝ) - 1) * (c⁻¹ - e⁻¹) = c - e := by
    rw [← he2]
    have h1 : c ^ 2 - e ^ 2 = 1 := by linarith
    field_simp
    nlinarith
  rw [hrhs]
  have hdn' : (d : ℝ) ≤ (n : ℝ) - 1 := by
    have : (d : ℝ) + 1 ≤ n := by exact_mod_cast hdn
    linarith
  have h1 : c ≤ Real.sqrt ((n : ℝ) - 1) := Real.sqrt_le_sqrt hdn'
  have h2 : e ≤ Real.sqrt ((n : ℝ) - 2) := Real.sqrt_le_sqrt (by linarith)
  have hce_id : (c - e) * (c + e) = 1 := by nlinarith [hc2, he2]
  have hnn_id : (Real.sqrt ((n : ℝ) - 1) - Real.sqrt ((n : ℝ) - 2)) *
      (Real.sqrt ((n : ℝ) - 1) + Real.sqrt ((n : ℝ) - 2)) = 1 := by
    have s1 : Real.sqrt ((n : ℝ) - 1) ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt hn1_pos.le
    have s2 : Real.sqrt ((n : ℝ) - 2) ^ 2 = (n : ℝ) - 2 := Real.sq_sqrt hn2_pos.le
    nlinarith
  have hsum_pos : 0 < c + e := by positivity
  have hsum_n_pos : 0 < Real.sqrt ((n : ℝ) - 1) + Real.sqrt ((n : ℝ) - 2) := by positivity
  have hinv : (Real.sqrt ((n : ℝ) - 1) + Real.sqrt ((n : ℝ) - 2))⁻¹ ≤ (c + e)⁻¹ :=
    inv_anti₀ hsum_pos (by linarith)
  have hl : Real.sqrt ((n : ℝ) - 1) - Real.sqrt ((n : ℝ) - 2) =
      (Real.sqrt ((n : ℝ) - 1) + Real.sqrt ((n : ℝ) - 2))⁻¹ := by
    field_simp; linarith
  have hr : c - e = (c + e)⁻¹ := by
    field_simp; linarith
  rw [hl, hr]
  exact hinv

/-- Degree in an induced subgraph obtained by deleting a single vertex `x`. -/
private lemma degree_induce_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (v : {u : V // u ≠ x}) :
    (G.induce {u : V | u ≠ x}).degree v =
      if G.Adj v.1 x then G.degree v.1 - 1 else G.degree v.1 := by
  let G' := G.induce {u : V | u ≠ x}
  have hmap : (G'.neighborFinset v).map ⟨Subtype.val, Subtype.val_injective⟩ =
      (G.neighborFinset v.1).erase x := by
    ext u
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk,
      Finset.mem_erase, G', SimpleGraph.induce_adj, Subtype.exists]
    constructor
    · rintro ⟨a, ha, hadj, rfl⟩
      exact ⟨ha, hadj⟩
    · rintro ⟨hux, hadj⟩
      exact ⟨u, hux, hadj, rfl⟩
  have hcard : G'.degree v = ((G.neighborFinset v.1).erase x).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩,
      hmap]
  rw [hcard]
  split_ifs with hadj
  · rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v.1 x).mpr hadj),
      SimpleGraph.card_neighborFinset_eq_degree]
  · rw [Finset.erase_eq_of_notMem (by simpa [SimpleGraph.mem_neighborFinset] using hadj),
      SimpleGraph.card_neighborFinset_eq_degree]

/-- Degree in an induced subgraph obtained by deleting an isolated edge `{x, y}`. -/
private lemma degree_induce_ne_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    (hx : ∀ u, G.Adj x u → u = y) (hy : ∀ u, G.Adj y u → u = x)
    (v : {u : V // u ≠ x ∧ u ≠ y}) :
    (G.induce {u : V | u ≠ x ∧ u ≠ y}).degree v = G.degree v.1 := by
  let G' := G.induce {u : V | u ≠ x ∧ u ≠ y}
  have hmap : (G'.neighborFinset v).map ⟨Subtype.val, Subtype.val_injective⟩ =
      G.neighborFinset v.1 := by
    ext u
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk,
      G', SimpleGraph.induce_adj, Subtype.exists]
    constructor
    · rintro ⟨a, _, hadj, rfl⟩; exact hadj
    · intro hadj
      have hux : u ≠ x := by
        intro h; subst h; exact v.2.2 (hx v.1 hadj.symm)
      have huy : u ≠ y := by
        intro h; subst h; exact v.2.1 (hy v.1 hadj.symm)
      exact ⟨u, ⟨hux, huy⟩, hadj, rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap]

/-- Rewriting the sum over `{u : V | u ≠ x}` as a sum over `univ.erase x`. -/
private lemma sum_subtype_ne_eq_sum_erase {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) (f : V → ℝ) :
    ∑ u : ({u : V | u ≠ x} : Set V), f u.1 = ∑ u ∈ Finset.univ.erase x, f u := by
  refine Finset.sum_bij (fun (u : ({u : V | u ≠ x} : Set V)) _ => u.1)
    (fun u _ => Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun u hu => ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- **Bollobás–Erdős Theorem (1998)**: Every finite simple graph on `n ≥ 2` vertices with no
    isolated vertices satisfies `R(G) ≥ √(n - 1)`. -/
theorem randicIndex_ge_sqrt_order_sub_one_of_no_isolated :
    ∀ n : ℕ, 2 ≤ n →
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → (∀ v : V, 0 < G.degree v) →
      Real.sqrt ((n : ℝ) - 1) ≤ randicIndex G := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn2 V _ _ G _ hcard hdeg
    -- Base case `n = 2`.
    by_cases hn_eq : n = 2
    · subst hn_eq
      have hne_univ : (Finset.univ : Finset V).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_univ, hcard]; omega)
      obtain ⟨x, _⟩ := hne_univ
      have hx_deg : G.degree x = 1 := by
        have hlt := G.degree_lt_card_verts x
        have hpos := hdeg x
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (hdeg x)
      have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
      have hne : x ≠ y := hxy.ne
      have huniv : (Finset.univ : Finset V) = {x, y} := by
        symm
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_pair hne, Finset.card_univ, hcard]
      have hy_deg : G.degree y = 1 := by
        have hlt := G.degree_lt_card_verts y
        have hpos := hdeg y
        omega
      unfold randicIndex
      rw [huniv]
      simp [Finset.sum_pair hne, hxy, hxy.symm, hx_deg, hy_deg]
      norm_num
    -- Inductive step `n ≥ 3`.
    have hn3 : 3 ≤ n := by omega
    have hne_univ : (Finset.univ : Finset V).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ, hcard]; omega)
    obtain ⟨x, _, hxmin⟩ := Finset.exists_min_image Finset.univ (fun v => G.degree v) hne_univ
    set k := G.degree x
    have hk_pos : 0 < k := hdeg x
    have hk_min : ∀ v : V, k ≤ G.degree v := fun v => hxmin v (Finset.mem_univ v)
    -- Case 1: `k = 1`.
    by_cases hk1 : k = 1
    · obtain ⟨y, hy_mem⟩ := Finset.card_pos.mp hk_pos
      have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy_mem
      have hne_xy : x ≠ y := hxy.ne
      have hx_only : ∀ u : V, G.Adj x u → u = y := by
        intro u hxu
        have hu_mem : u ∈ G.neighborFinset x := (G.mem_neighborFinset x u).mpr hxu
        have hsing : G.neighborFinset x = {y} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨hy_mem, fun z hz => ?_⟩
          by_contra hzy
          have h2 : 2 ≤ (G.neighborFinset x).card := by
            calc 2 = ({y, z} : Finset V).card := (Finset.card_pair (Ne.symm hzy)).symm
              _ ≤ (G.neighborFinset x).card :=
                Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hy_mem, Finset.singleton_subset_iff.mpr hz⟩)
          rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
          omega
        rw [hsing, Finset.mem_singleton] at hu_mem
        exact hu_mem
      -- Subcase 1a: `d_y = 1` (isolated `K_2` component `{x, y}`).
      by_cases hdy1 : G.degree y = 1
      · have hy_only : ∀ u : V, G.Adj y u → u = x := by
          intro u hyu
          have hu_mem : u ∈ G.neighborFinset y := (G.mem_neighborFinset y u).mpr hyu
          have hx_mem : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).mpr hxy.symm
          have hsing : G.neighborFinset y = {x} := by
            apply Finset.eq_singleton_iff_unique_mem.mpr
            refine ⟨hx_mem, fun z hz => ?_⟩
            by_contra hzx
            have h2 : 2 ≤ (G.neighborFinset y).card := by
              calc 2 = ({x, z} : Finset V).card := (Finset.card_pair (Ne.symm hzx)).symm
                _ ≤ (G.neighborFinset y).card :=
                  Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hx_mem, Finset.singleton_subset_iff.mpr hz⟩)
            rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
            omega
          rw [hsing, Finset.mem_singleton] at hu_mem
          exact hu_mem
        let V' := ({u : V | u ≠ x ∧ u ≠ y} : Set V)
        let G' := G.induce {u : V | u ≠ x ∧ u ≠ y}
        have hcardV' : Fintype.card V' = n - 2 := by
          have h1 : Fintype.card V' = (Finset.univ.filter fun u : V => u ≠ x ∧ u ≠ y).card :=
            Fintype.card_subtype _
          have h2 : (Finset.univ.filter fun u : V => u ≠ x ∧ u ≠ y) =
              Finset.univ \ ({x, y} : Finset V) := by
            ext u; simp [not_or]
          rw [h1, h2, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Finset.card_pair hne_xy, hcard]
        have hdegV' : ∀ v : V', 0 < G'.degree v := by
          intro v
          rw [degree_induce_ne_pair G hx_only hy_only v]
          exact hdeg v.1
        have hn4 : 4 ≤ n := by
          by_contra hlt
          have hn_eq3 : n = 3 := by omega
          have hcard1 : Fintype.card {u : V | u ≠ x ∧ u ≠ y} = 1 := by
            change Fintype.card V' = 1; omega
          obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V')
          have hlt1 : G'.degree v < Fintype.card {u : V | u ≠ x ∧ u ≠ y} := G'.degree_lt_card_verts v
          have hpos1 := hdegV' v
          omega
        have hih := ih (n - 2) (by omega) (by omega) G' hcardV' hdegV'
        -- Show `randicIndex G = randicIndex G' + 1`.
        have hRsplit : randicIndex G = randicIndex G' + 1 := by
          have h2R : 2 * randicIndex G = 2 * randicIndex G' + 2 := by
            unfold randicIndex
            have hhalf : ∀ s : ℝ, 2 * ((1 / 2 : ℝ) * s) = s := fun s => by ring
            rw [hhalf, hhalf]
            let S : Finset V := Finset.univ \ ({x, y} : Finset V)
            have hpart : ∀ f : V → ℝ, ∑ u : V, f u = f x + f y + ∑ u ∈ S, f u := by
              intro f
              have hun : ({x, y} : Finset V) ∪ S = Finset.univ := by
                ext u; simp only [S, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
                  true_and, Finset.mem_insert, Finset.mem_singleton]; tauto
              have hdisj : Disjoint ({x, y} : Finset V) S := Finset.disjoint_sdiff
              rw [← hun, Finset.sum_union hdisj, Finset.sum_pair hne_xy]
            rw [hpart]
            have hfx : (∑ j : V, if G.Adj x j then (Real.sqrt ((G.degree x : ℝ) * G.degree j))⁻¹ else 0) = 1 := by
              rw [hpart]
              have hrest : ∑ j ∈ S, (if G.Adj x j then (Real.sqrt ((G.degree x : ℝ) * G.degree j))⁻¹ else 0) = 0 := by
                refine Finset.sum_eq_zero fun j hj => ?_
                have hnot : ¬G.Adj x j := by
                  intro h
                  have := hx_only j h
                  simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hj
                  exact hj.2 (Or.inr this)
                simp [hnot]
              rw [hrest, add_zero]
              simp [hxy, k, hk1, hdy1]
            have hfy : (∑ j : V, if G.Adj y j then (Real.sqrt ((G.degree y : ℝ) * G.degree j))⁻¹ else 0) = 1 := by
              rw [hpart]
              have hrest : ∑ j ∈ S, (if G.Adj y j then (Real.sqrt ((G.degree y : ℝ) * G.degree j))⁻¹ else 0) = 0 := by
                refine Finset.sum_eq_zero fun j hj => ?_
                have hnot : ¬G.Adj y j := by
                  intro h
                  have := hy_only j h
                  simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hj
                  exact hj.2 (Or.inl this)
                simp [hnot]
              rw [hrest, add_zero]
              simp [hxy.symm, k, hk1, hdy1]
            rw [hfx, hfy]
            have hS : (∑ i ∈ S, ∑ j : V,
                  if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) =
                ∑ i : V', ∑ j : V',
                  if G'.Adj i j then (Real.sqrt ((G'.degree i : ℝ) * G'.degree j))⁻¹ else 0 := by
              have hinner : ∀ i ∈ S,
                  (∑ j : V, if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) =
                  ∑ j ∈ S, if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0 := by
                intro i hi
                rw [hpart]
                simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                have hix : ¬G.Adj i x := fun h => hi.2.2 (hx_only i h.symm)
                have hiy : ¬G.Adj i y := fun h => hi.2.1 (hy_only i h.symm)
                simp [hix, hiy]
              rw [Finset.sum_congr rfl hinner]
              symm
              refine Finset.sum_bij (fun (i : V') _ => i.1)
                (fun i _ => by simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and,
                  Finset.mem_insert, Finset.mem_singleton, not_or]; exact i.2)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun i hi => by
                  simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and,
                    Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                  exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
                (fun i _ => ?_)
              refine Finset.sum_bij (fun (j : V') _ => j.1)
                (fun j _ => by simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and,
                  Finset.mem_insert, Finset.mem_singleton, not_or]; exact j.2)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun j hj => by
                  simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and,
                    Finset.mem_insert, Finset.mem_singleton, not_or] at hj
                  exact ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
                (fun j _ => ?_)
              simp [G', degree_induce_ne_pair G hx_only hy_only]
            rw [hS]
            linarith
          linarith
        rw [hRsplit]
        have hn_cast : ((n - 2 : ℕ) : ℝ) - 1 = (n : ℝ) - 3 := by
          have : (2 : ℕ) ≤ n := by omega
          rw [Nat.cast_sub this]; push_cast; ring
        rw [hn_cast] at hih
        have hstep : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt ((n : ℝ) - 3) + 1 := by
          have hn3_ge1 : (1 : ℝ) ≤ (n : ℝ) - 3 := by
            have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
            linarith
          have hsq3 : Real.sqrt ((n : ℝ) - 3) ^ 2 = (n : ℝ) - 3 := Real.sq_sqrt (by linarith)
          have hs3_ge1 : 1 ≤ Real.sqrt ((n : ℝ) - 3) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn3_ge1
          exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
        linarith
      -- Subcase 1b: `k = 1` and `d_y ≥ 2`. Delete `x`.
      · have hdy2 : 2 ≤ G.degree y := by have := hdeg y; omega
        let V' := ({u : V | u ≠ x} : Set V)
        let G' := G.induce {u : V | u ≠ x}
        have hcardV' : Fintype.card V' = n - 1 := by
          rw [Fintype.card_subtype]
          have hf : (Finset.univ.filter fun u : V => u ∈ V') = Finset.univ.erase x := by
            ext u; simp [V']
          rw [hf, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard]
        have hdegV' : ∀ v : V', 0 < G'.degree v := by
          intro v
          rw [degree_induce_ne G x v]
          split_ifs with hadj
          · have hvy : v.1 = y := hx_only v.1 hadj.symm
            rw [hvy]; omega
          · exact hdeg v.1
        have hih := ih (n - 1) (by omega) (by omega) G' hcardV' hdegV'
        have hn_cast : ((n - 1 : ℕ) : ℝ) - 1 = (n : ℝ) - 2 := by
          have : (1 : ℕ) ≤ n := by omega
          rw [Nat.cast_sub this]; push_cast; ring
        rw [hn_cast] at hih
        -- Bound `2 * (randicIndex G - randicIndex G')`.
        let E : Finset V := Finset.univ.erase x
        let d' : V → ℕ := fun u => if G.Adj u x then G.degree u - 1 else G.degree u
        have hR' : 2 * randicIndex G' =
            ∑ i ∈ E, ∑ j ∈ E,
              if G.Adj i j then (Real.sqrt ((d' i : ℝ) * d' j))⁻¹ else 0 := by
          unfold randicIndex
          have hhalf : ∀ s : ℝ, 2 * ((1 / 2 : ℝ) * s) = s := fun s => by ring
          rw [hhalf]
          have hstep : ∀ i j : V',
              (if G'.Adj i j then (Real.sqrt ((G'.degree i : ℝ) * G'.degree j))⁻¹ else 0) =
              (if G.Adj i.1 j.1 then (Real.sqrt ((d' i.1 : ℝ) * d' j.1))⁻¹ else 0) := by
            intro i j
            simp only [G', SimpleGraph.induce_adj, degree_induce_ne G x, d']
          have h1 : (∑ i : V', ∑ j : V',
              if G'.Adj i j then (Real.sqrt ((G'.degree i : ℝ) * G'.degree j))⁻¹ else 0) =
              ∑ i : V', ∑ j : V',
                if G.Adj i.1 j.1 then (Real.sqrt ((d' i.1 : ℝ) * d' j.1))⁻¹ else 0 :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hstep i j
          rw [h1, sum_subtype_ne_eq_sum_erase x (fun i => ∑ j : V', if G.Adj i j.1 then (Real.sqrt ((d' i : ℝ) * d' j.1))⁻¹ else 0)]
          exact Finset.sum_congr rfl fun i _ =>
            sum_subtype_ne_eq_sum_erase x (fun j => if G.Adj i j then (Real.sqrt ((d' i : ℝ) * d' j))⁻¹ else 0)
        have hR : 2 * randicIndex G =
            2 * (Real.sqrt (G.degree y : ℝ))⁻¹ +
            ∑ i ∈ E, ∑ j ∈ E,
              if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0 := by
          unfold randicIndex
          have hhalf : ∀ s : ℝ, 2 * ((1 / 2 : ℝ) * s) = s := fun s => by ring
          rw [hhalf]
          have hsplit : ∀ f : V → ℝ, ∑ u : V, f u = f x + ∑ u ∈ E, f u :=
            fun f => (Finset.add_sum_erase _ f (Finset.mem_univ x)).symm
          rw [hsplit]
          have hrowx : (∑ j : V, if G.Adj x j then
              (Real.sqrt ((G.degree x : ℝ) * G.degree j))⁻¹ else 0) =
              (Real.sqrt (G.degree y : ℝ))⁻¹ := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
            have hrest : ∑ j ∈ Finset.univ.erase y,
                (if G.Adj x j then (Real.sqrt ((G.degree x : ℝ) * G.degree j))⁻¹ else 0) = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              have hnot : ¬G.Adj x j := fun h => (Finset.mem_erase.mp hj).1 (hx_only j h)
              simp [hnot]
            rw [hrest, add_zero]
            simp [hxy, k, hk1]
          rw [hrowx]
          have hinner : ∀ i ∈ E,
              (∑ j : V, if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) =
              (if G.Adj i x then (Real.sqrt ((G.degree i : ℝ) * G.degree x))⁻¹ else 0) +
              ∑ j ∈ E, if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0 :=
            fun i _ => hsplit _
          rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
          have hcolx : (∑ i ∈ E, if G.Adj i x then
              (Real.sqrt ((G.degree i : ℝ) * G.degree x))⁻¹ else 0) =
              (Real.sqrt (G.degree y : ℝ))⁻¹ := by
            have hyE : y ∈ E := Finset.mem_erase.mpr ⟨hne_xy.symm, Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase _ _ hyE]
            have hrest : ∑ i ∈ E.erase y,
                (if G.Adj i x then (Real.sqrt ((G.degree i : ℝ) * G.degree x))⁻¹ else 0) = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              have hnot : ¬G.Adj i x := fun h => (Finset.mem_erase.mp hi).1 (hx_only i h.symm)
              simp [hnot]
            rw [hrest, add_zero]
            simp [hxy.symm, k, hk1]
          rw [hcolx]
          ring
        have hdiff : 2 * (randicIndex G - randicIndex G') =
            2 * (Real.sqrt (G.degree y : ℝ))⁻¹ +
            ∑ i ∈ E, ∑ j ∈ E,
              if G.Adj i j then
                (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ -
                (Real.sqrt ((d' i : ℝ) * d' j))⁻¹
              else 0 := by
          have hsub : 2 * (randicIndex G - randicIndex G') = 2 * randicIndex G - 2 * randicIndex G' := by ring
          rw [hsub, hR, hR']
          have h1 : ∀ a b c : ℝ, a + b - c = a + (b - c) := fun _ _ _ => by ring
          rw [h1]
          congr 1
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
        -- Compare each term in the double sum over `E × E`.
        have hterm_ge : ∀ i ∈ E, ∀ j ∈ E,
            (if G.Adj i j then
              ((if i = y then (Real.sqrt (G.degree y : ℝ))⁻¹ - (Real.sqrt ((G.degree y : ℝ) - 1))⁻¹ else 0) +
               (if j = y then (Real.sqrt (G.degree y : ℝ))⁻¹ - (Real.sqrt ((G.degree y : ℝ) - 1))⁻¹ else 0))
            else 0) ≤
            (if G.Adj i j then
              (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ -
              (Real.sqrt ((d' i : ℝ) * d' j))⁻¹
            else 0) := by
          intro i _ j _
          by_cases hij : G.Adj i j
          · simp only [hij, ↓reduceIte]
            have hneg : (Real.sqrt (G.degree y : ℝ))⁻¹ - (Real.sqrt ((G.degree y : ℝ) - 1))⁻¹ ≤ 0 := by
              have hdy_pos : (0 : ℝ) < (G.degree y : ℝ) - 1 := by
                have : (2 : ℝ) ≤ G.degree y := by exact_mod_cast hdy2
                linarith
              have hle : Real.sqrt ((G.degree y : ℝ) - 1) ≤ Real.sqrt (G.degree y : ℝ) :=
                Real.sqrt_le_sqrt (by linarith)
              have hinv := inv_anti₀ (Real.sqrt_pos.mpr hdy_pos) hle
              linarith
            by_cases hiy : i = y
            · subst hiy
              have hjy : j ≠ i := hij.ne.symm
              have hdj : d' j = G.degree j := by
                simp only [d']
                split_ifs with hjx
                · exact absurd (hx_only j hjx.symm) hjy
                · rfl
              have hdi : (d' i : ℝ) = (G.degree i : ℝ) - 1 := by
                simp only [d', hxy.symm, ↓reduceIte]
                have : 1 ≤ G.degree i := by omega
                rw [Nat.cast_sub this]; push_cast; rfl
              simp only [↓reduceIte, hjy, add_zero]
              rw [hdj, hdi]
              have hdj1 : (1 : ℝ) ≤ G.degree j := by exact_mod_cast hdeg j
              have hdj_pos : (0 : ℝ) < G.degree j := by linarith
              have hdi_pos : (0 : ℝ) < (G.degree i : ℝ) - 1 := by
                have : (2 : ℝ) ≤ G.degree i := by exact_mod_cast hdy2
                linarith
              rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ G.degree i),
                Real.sqrt_mul hdi_pos.le, mul_inv, mul_inv, ← sub_mul]
              have hsqrtj : (Real.sqrt (G.degree j : ℝ))⁻¹ ≤ 1 := by
                have h1 : 1 ≤ Real.sqrt (G.degree j : ℝ) := by
                  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
                    _ ≤ Real.sqrt (G.degree j : ℝ) := Real.sqrt_le_sqrt hdj1
                exact inv_le_one_of_one_le₀ h1
              nlinarith
            · by_cases hjy : j = y
              · subst hjy
                have hdi : d' i = G.degree i := by
                  simp only [d']
                  split_ifs with hix
                  · exact absurd (hx_only i hix.symm) hiy
                  · rfl
                have hdj : (d' j : ℝ) = (G.degree j : ℝ) - 1 := by
                  simp only [d', hxy.symm, ↓reduceIte]
                  have : 1 ≤ G.degree j := by omega
                  rw [Nat.cast_sub this]; push_cast; rfl
                simp only [hiy, ↓reduceIte, zero_add]
                rw [hdi, hdj]
                have hdi1 : (1 : ℝ) ≤ G.degree i := by exact_mod_cast hdeg i
                have hdi_pos : (0 : ℝ) < G.degree i := by linarith
                have hdj_pos : (0 : ℝ) < (G.degree j : ℝ) - 1 := by
                  have : (2 : ℝ) ≤ G.degree j := by exact_mod_cast hdy2
                  linarith
                rw [Real.sqrt_mul hdi_pos.le, Real.sqrt_mul hdi_pos.le,
                  mul_inv, mul_inv, ← mul_sub]
                have hsqrti : (Real.sqrt (G.degree i : ℝ))⁻¹ ≤ 1 := by
                  have h1 : 1 ≤ Real.sqrt (G.degree i : ℝ) := by
                    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
                      _ ≤ Real.sqrt (G.degree i : ℝ) := Real.sqrt_le_sqrt hdi1
                  exact inv_le_one_of_one_le₀ h1
                nlinarith
              · have hdi : d' i = G.degree i := by
                  simp only [d']; split_ifs with hix
                  · exact absurd (hx_only i hix.symm) hiy
                  · rfl
                have hdj : d' j = G.degree j := by
                  simp only [d']; split_ifs with hjx
                  · exact absurd (hx_only j hjx.symm) hjy
                  · rfl
                simp [hiy, hjy, hdi, hdj]
          · simp [hij]
        have hsum_low :
            2 * (((G.degree y : ℝ) - 1) *
              ((Real.sqrt (G.degree y : ℝ))⁻¹ - (Real.sqrt ((G.degree y : ℝ) - 1))⁻¹)) ≤
            ∑ i ∈ E, ∑ j ∈ E,
              if G.Adj i j then
                (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ -
                (Real.sqrt ((d' i : ℝ) * d' j))⁻¹
              else 0 := by
          have h1 := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm_ge i hi j hj
          refine le_trans ?_ h1
          set δ : ℝ := (Real.sqrt (G.degree y : ℝ))⁻¹ - (Real.sqrt ((G.degree y : ℝ) - 1))⁻¹
          have hsplit2 :
              ∑ i ∈ E, ∑ j ∈ E, (if G.Adj i j then (if i = y then δ else 0) + (if j = y then δ else 0) else 0) =
              (∑ i ∈ E, ∑ j ∈ E, if G.Adj i j then (if i = y then δ else 0) else 0) +
              (∑ i ∈ E, ∑ j ∈ E, if G.Adj i j then (if j = y then δ else 0) else 0) := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
          rw [hsplit2]
          have hyE : y ∈ E := Finset.mem_erase.mpr ⟨hne_xy.symm, Finset.mem_univ _⟩
          have hcard_ny : (E.filter fun j => G.Adj y j).card = G.degree y - 1 := by
            have heq : E.filter (fun j => G.Adj y j) = (G.neighborFinset y).erase x := by
              ext j; simp only [E, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
                and_true, SimpleGraph.mem_neighborFinset]
            rw [heq, Finset.card_erase_of_mem ((G.mem_neighborFinset y x).mpr hxy.symm),
              SimpleGraph.card_neighborFinset_eq_degree]
          have hpart1 : (∑ i ∈ E, ∑ j ∈ E, if G.Adj i j then (if i = y then δ else 0) else 0) =
              ((G.degree y : ℝ) - 1) * δ := by
            rw [← Finset.add_sum_erase _ _ hyE]
            have hzero : ∑ i ∈ E.erase y, ∑ j ∈ E,
                (if G.Adj i j then (if i = y then δ else 0) else 0) = 0 := by
              refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
              simp [(Finset.mem_erase.mp hi).1]
            rw [hzero, add_zero]
            simp only [↓reduceIte]
            rw [← Finset.sum_filter, Finset.sum_const, hcard_ny, nsmul_eq_mul]
            have : 1 ≤ G.degree y := by omega
            rw [Nat.cast_sub this]; push_cast; rfl
          have hpart2 : (∑ i ∈ E, ∑ j ∈ E, if G.Adj i j then (if j = y then δ else 0) else 0) =
              ((G.degree y : ℝ) - 1) * δ := by
            rw [Finset.sum_comm]
            have hsymm : ∀ j ∈ E, ∀ i ∈ E,
                (if G.Adj i j then (if j = y then δ else 0) else 0) =
                (if G.Adj j i then (if j = y then δ else 0) else 0) :=
              fun j _ i _ => by simp only [SimpleGraph.adj_comm]
            rw [Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => hsymm j hj i hi]
            exact hpart1
          rw [hpart1, hpart2]
          ring_nf
          exact le_refl _
        have hdy_lt : G.degree y + 1 ≤ n := by
          have := G.degree_lt_card_verts y; omega
        have halg := bollobas_erdos_deg1_bound hdy2 hdy_lt
        linarith
    -- Case 2: `k ≥ 2`. Delete minimum-degree vertex `x`.
    · have hk2 : 2 ≤ k := by omega
      let V' := ({u : V | u ≠ x} : Set V)
      let G' := G.induce {u : V | u ≠ x}
      have hcardV' : Fintype.card V' = n - 1 := by
        rw [Fintype.card_subtype]
        have hf : (Finset.univ.filter fun u : V => u ∈ V') = Finset.univ.erase x := by
          ext u; simp [V']
        rw [hf, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard]
      have hdegV' : ∀ v : V', 0 < G'.degree v := by
        intro v
        rw [degree_induce_ne G x v]
        have hv := hk_min v.1
        split_ifs <;> omega
      have hih := ih (n - 1) (by omega) (by omega) G' hcardV' hdegV'
      have hn_cast : ((n - 1 : ℕ) : ℝ) - 1 = (n : ℝ) - 2 := by
        have : (1 : ℕ) ≤ n := by omega
        rw [Nat.cast_sub this]; push_cast; ring
      rw [hn_cast] at hih
      let E : Finset V := Finset.univ.erase x
      let N : Finset V := G.neighborFinset x
      have hNsub : N ⊆ E := by
        intro y hy
        exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset x y).mp hy).ne.symm, Finset.mem_univ _⟩
      let d' : V → ℕ := fun u => if G.Adj u x then G.degree u - 1 else G.degree u
      have hR' : 2 * randicIndex G' =
          ∑ i ∈ E, ∑ j ∈ E,
            if G.Adj i j then (Real.sqrt ((d' i : ℝ) * d' j))⁻¹ else 0 := by
        unfold randicIndex
        have hhalf : ∀ s : ℝ, 2 * ((1 / 2 : ℝ) * s) = s := fun s => by ring
        rw [hhalf]
        have hstep : ∀ i j : V',
            (if G'.Adj i j then (Real.sqrt ((G'.degree i : ℝ) * G'.degree j))⁻¹ else 0) =
            (if G.Adj i.1 j.1 then (Real.sqrt ((d' i.1 : ℝ) * d' j.1))⁻¹ else 0) := by
          intro i j
          simp only [G', SimpleGraph.induce_adj, degree_induce_ne G x, d']
        have h1 : (∑ i : V', ∑ j : V',
            if G'.Adj i j then (Real.sqrt ((G'.degree i : ℝ) * G'.degree j))⁻¹ else 0) =
            ∑ i : V', ∑ j : V',
              if G.Adj i.1 j.1 then (Real.sqrt ((d' i.1 : ℝ) * d' j.1))⁻¹ else 0 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hstep i j
        rw [h1, sum_subtype_ne_eq_sum_erase x (fun i => ∑ j : V', if G.Adj i j.1 then (Real.sqrt ((d' i : ℝ) * d' j.1))⁻¹ else 0)]
        exact Finset.sum_congr rfl fun i _ =>
          sum_subtype_ne_eq_sum_erase x (fun j => if G.Adj i j then (Real.sqrt ((d' i : ℝ) * d' j))⁻¹ else 0)
      have hR : 2 * randicIndex G =
          2 * (∑ y ∈ N, (Real.sqrt ((k : ℝ) * G.degree y))⁻¹) +
          ∑ i ∈ E, ∑ j ∈ E,
            if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0 := by
        unfold randicIndex
        have hhalf : ∀ s : ℝ, 2 * ((1 / 2 : ℝ) * s) = s := fun s => by ring
        rw [hhalf]
        have hsplit : ∀ f : V → ℝ, ∑ u : V, f u = f x + ∑ u ∈ E, f u :=
          fun f => (Finset.add_sum_erase _ f (Finset.mem_univ x)).symm
        rw [hsplit]
        have hrowx : (∑ j : V, if G.Adj x j then
            (Real.sqrt ((G.degree x : ℝ) * G.degree j))⁻¹ else 0) =
            ∑ y ∈ N, (Real.sqrt ((k : ℝ) * G.degree y))⁻¹ := by
          rw [← Finset.sum_filter]
          congr 1
          ext y; simp [N, SimpleGraph.mem_neighborFinset]
        rw [hrowx]
        have hinner : ∀ i ∈ E,
            (∑ j : V, if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) =
            (if G.Adj i x then (Real.sqrt ((G.degree i : ℝ) * G.degree x))⁻¹ else 0) +
            ∑ j ∈ E, if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0 :=
          fun i _ => hsplit _
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
        have hcolx : (∑ i ∈ E, if G.Adj i x then
            (Real.sqrt ((G.degree i : ℝ) * G.degree x))⁻¹ else 0) =
            ∑ y ∈ N, (Real.sqrt ((k : ℝ) * G.degree y))⁻¹ := by
          rw [← Finset.sum_filter]
          have hfilt : E.filter (fun i => G.Adj i x) = N := by
            ext i
            simp only [E, N, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
              SimpleGraph.mem_neighborFinset]
            constructor
            · rintro ⟨_, h⟩; exact h.symm
            · intro h; exact ⟨h.ne.symm, h.symm⟩
          rw [hfilt]
          refine Finset.sum_congr rfl fun y _ => by rw [mul_comm]
        rw [hcolx]
        ring
      have hdiff : 2 * (randicIndex G - randicIndex G') =
          2 * (∑ y ∈ N, (Real.sqrt ((k : ℝ) * G.degree y))⁻¹) +
          ∑ i ∈ E, ∑ j ∈ E,
            if G.Adj i j then
              (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ -
              (Real.sqrt ((d' i : ℝ) * d' j))⁻¹
            else 0 := by
        have hsub : 2 * (randicIndex G - randicIndex G') = 2 * randicIndex G - 2 * randicIndex G' := by ring
        rw [hsub, hR, hR']
        have h1 : ∀ a b c : ℝ, a + b - c = a + (b - c) := fun _ _ _ => by ring
        rw [h1]
        congr 1
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      -- Per-edge lower bound on `E × E`.
      let δ : V → ℝ := fun y =>
        (Real.sqrt (G.degree y : ℝ))⁻¹ - (Real.sqrt ((G.degree y : ℝ) - 1))⁻¹
      let c_out : ℝ := (Real.sqrt (k : ℝ))⁻¹
      let c_in : ℝ := ((Real.sqrt (k : ℝ))⁻¹ + (Real.sqrt ((k : ℝ) - 1))⁻¹) / 2
      have hδ_nonpos : ∀ y : V, δ y ≤ 0 := by
        intro y
        have hdy : (2 : ℝ) ≤ G.degree y := by exact_mod_cast (le_trans hk2 (hk_min y))
        have h1 : Real.sqrt ((G.degree y : ℝ) - 1) ≤ Real.sqrt (G.degree y : ℝ) :=
          Real.sqrt_le_sqrt (by linarith)
        have hinv := inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) h1
        linarith
      have hterm_ge : ∀ i ∈ E, ∀ j ∈ E,
          (if G.Adj i j then
            (if i ∈ N then (if j ∈ N then c_in else c_out) * δ i else 0) +
            (if j ∈ N then (if i ∈ N then c_in else c_out) * δ j else 0)
          else 0) ≤
          (if G.Adj i j then
            (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ -
            (Real.sqrt ((d' i : ℝ) * d' j))⁻¹
          else 0) := by
        intro i _ j _
        by_cases hij : G.Adj i j
        · simp only [hij, ↓reduceIte]
          have hk_pos' : (0 : ℝ) < k := by exact_mod_cast hk_pos
          have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
            have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
            linarith
          have hdi_ge : (k : ℝ) ≤ G.degree i := by exact_mod_cast hk_min i
          have hdj_ge : (k : ℝ) ≤ G.degree j := by exact_mod_cast hk_min j
          have hdi_pos : (0 : ℝ) < G.degree i := by linarith
          have hdj_pos : (0 : ℝ) < G.degree j := by linarith
          have hdi1_pos : (0 : ℝ) < (G.degree i : ℝ) - 1 := by linarith
          have hdj1_pos : (0 : ℝ) < (G.degree j : ℝ) - 1 := by linarith
          have hinv_i : (Real.sqrt (G.degree i : ℝ))⁻¹ ≤ (Real.sqrt (k : ℝ))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr hk_pos') (Real.sqrt_le_sqrt hdi_ge)
          have hinv_j : (Real.sqrt (G.degree j : ℝ))⁻¹ ≤ (Real.sqrt (k : ℝ))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr hk_pos') (Real.sqrt_le_sqrt hdj_ge)
          have hinv_i1 : (Real.sqrt ((G.degree i : ℝ) - 1))⁻¹ ≤ (Real.sqrt ((k : ℝ) - 1))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr hk1_pos) (Real.sqrt_le_sqrt (by linarith))
          have hinv_j1 : (Real.sqrt ((G.degree j : ℝ) - 1))⁻¹ ≤ (Real.sqrt ((k : ℝ) - 1))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr hk1_pos) (Real.sqrt_le_sqrt (by linarith))
          by_cases hiN : i ∈ N
          · have hix : G.Adj i x := ((G.mem_neighborFinset x i).mp hiN).symm
            have hdi' : (d' i : ℝ) = (G.degree i : ℝ) - 1 := by
              simp only [d', hix, ↓reduceIte]
              have : 1 ≤ G.degree i := by have := hk_min i; omega
              rw [Nat.cast_sub this]; push_cast; rfl
            by_cases hjN : j ∈ N
            · have hjx : G.Adj j x := ((G.mem_neighborFinset x j).mp hjN).symm
              have hdj' : (d' j : ℝ) = (G.degree j : ℝ) - 1 := by
                simp only [d', hjx, ↓reduceIte]
                have : 1 ≤ G.degree j := by have := hk_min j; omega
                rw [Nat.cast_sub this]; push_cast; rfl
              simp only [hiN, hjN, ↓reduceIte]
              rw [hdi', hdj', Real.sqrt_mul hdi_pos.le, Real.sqrt_mul hdi1_pos.le,
                mul_inv, mul_inv]
              have hid : (Real.sqrt (G.degree i : ℝ))⁻¹ * (Real.sqrt (G.degree j : ℝ))⁻¹ -
                  (Real.sqrt ((G.degree i : ℝ) - 1))⁻¹ * (Real.sqrt ((G.degree j : ℝ) - 1))⁻¹ =
                  (((Real.sqrt (G.degree j : ℝ))⁻¹ + (Real.sqrt ((G.degree j : ℝ) - 1))⁻¹) / 2) * δ i +
                  (((Real.sqrt (G.degree i : ℝ))⁻¹ + (Real.sqrt ((G.degree i : ℝ) - 1))⁻¹) / 2) * δ j := by
                simp only [δ]; ring
              rw [hid]
              have hle1 : ((Real.sqrt (G.degree j : ℝ))⁻¹ + (Real.sqrt ((G.degree j : ℝ) - 1))⁻¹) / 2 ≤ c_in := by
                simp only [c_in]; linarith
              have hle2 : ((Real.sqrt (G.degree i : ℝ))⁻¹ + (Real.sqrt ((G.degree i : ℝ) - 1))⁻¹) / 2 ≤ c_in := by
                simp only [c_in]; linarith
              nlinarith [hδ_nonpos i, hδ_nonpos j]
            · have hjx : ¬G.Adj j x := fun h => hjN ((G.mem_neighborFinset x j).mpr h.symm)
              have hdj' : d' j = G.degree j := by simp [d', hjx]
              simp only [hiN, hjN, ↓reduceIte, add_zero]
              rw [hdi', hdj', Real.sqrt_mul hdi_pos.le, Real.sqrt_mul hdi1_pos.le,
                mul_inv, mul_inv, ← sub_mul]
              change c_out * δ i ≤ δ i * (Real.sqrt (G.degree j : ℝ))⁻¹
              nlinarith [hδ_nonpos i]
          · have hix : ¬G.Adj i x := fun h => hiN ((G.mem_neighborFinset x i).mpr h.symm)
            have hdi' : d' i = G.degree i := by simp [d', hix]
            by_cases hjN : j ∈ N
            · have hjx : G.Adj j x := ((G.mem_neighborFinset x j).mp hjN).symm
              have hdj' : (d' j : ℝ) = (G.degree j : ℝ) - 1 := by
                simp only [d', hjx, ↓reduceIte]
                have : 1 ≤ G.degree j := by have := hk_min j; omega
                rw [Nat.cast_sub this]; push_cast; rfl
              simp only [hiN, hjN, ↓reduceIte, zero_add]
              rw [hdi', hdj', Real.sqrt_mul hdi_pos.le, Real.sqrt_mul hdi_pos.le,
                mul_inv, mul_inv, ← mul_sub]
              change c_out * δ j ≤ (Real.sqrt (G.degree i : ℝ))⁻¹ * δ j
              nlinarith [hδ_nonpos j]
            · have hjx : ¬G.Adj j x := fun h => hjN ((G.mem_neighborFinset x j).mpr h.symm)
              have hdj' : d' j = G.degree j := by simp [d', hjx]
              simp [hiN, hjN, hdi', hdj']
        · simp [hij]
      -- Sum the lower bound over `E × E` and regroup by `y ∈ N`.
      have hdouble_low :
          2 * ∑ y ∈ N,
              (((G.degree y : ℝ) - 1) / Real.sqrt (k : ℝ) +
                ((k : ℝ) - 1) / 2 * ((Real.sqrt ((k : ℝ) - 1))⁻¹ - (Real.sqrt (k : ℝ))⁻¹)) * δ y ≤
          ∑ i ∈ E, ∑ j ∈ E,
            if G.Adj i j then
              (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ -
              (Real.sqrt ((d' i : ℝ) * d' j))⁻¹
            else 0 := by
        have h1 := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm_ge i hi j hj
        refine le_trans ?_ h1
        have hsplit2 :
            ∑ i ∈ E, ∑ j ∈ E,
              (if G.Adj i j then
                (if i ∈ N then (if j ∈ N then c_in else c_out) * δ i else 0) +
                (if j ∈ N then (if i ∈ N then c_in else c_out) * δ j else 0)
              else 0) =
            2 * ∑ i ∈ E, ∑ j ∈ E,
              if G.Adj i j then (if i ∈ N then (if j ∈ N then c_in else c_out) * δ i else 0) else 0 := by
          have hadd :
              ∑ i ∈ E, ∑ j ∈ E,
                (if G.Adj i j then
                  (if i ∈ N then (if j ∈ N then c_in else c_out) * δ i else 0) +
                  (if j ∈ N then (if i ∈ N then c_in else c_out) * δ j else 0)
                else 0) =
              (∑ i ∈ E, ∑ j ∈ E,
                if G.Adj i j then (if i ∈ N then (if j ∈ N then c_in else c_out) * δ i else 0) else 0) +
              (∑ i ∈ E, ∑ j ∈ E,
                if G.Adj i j then (if j ∈ N then (if i ∈ N then c_in else c_out) * δ j else 0) else 0) := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
          rw [hadd]
          have hswap :
              (∑ i ∈ E, ∑ j ∈ E,
                if G.Adj i j then (if j ∈ N then (if i ∈ N then c_in else c_out) * δ j else 0) else 0) =
              (∑ i ∈ E, ∑ j ∈ E,
                if G.Adj i j then (if i ∈ N then (if j ∈ N then c_in else c_out) * δ i else 0) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            simp only [SimpleGraph.adj_comm]
          rw [hswap]; ring
        rw [hsplit2]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hrestrict :
            (∑ i ∈ E, ∑ j ∈ E,
              if G.Adj i j then (if i ∈ N then (if j ∈ N then c_in else c_out) * δ i else 0) else 0) =
            ∑ y ∈ N, (∑ j ∈ E, if G.Adj y j then (if j ∈ N then c_in else c_out) else 0) * δ y := by
          rw [← Finset.sum_subset hNsub]
          · refine Finset.sum_congr rfl fun y hy => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [hy]
          · intro y _ hyN
            refine Finset.sum_eq_zero fun j _ => by simp [hyN]
        rw [hrestrict]
        refine Finset.sum_le_sum fun y hy => ?_
        -- Compute the coefficient `∑ j ∈ E, if G.Adj y j then (if j ∈ N then c_in else c_out) else 0`.
        let m_y := (E.filter fun j => G.Adj y j ∧ j ∈ N).card
        let q_y := (E.filter fun j => G.Adj y j ∧ j ∉ N).card
        have htot : m_y + q_y = G.degree y - 1 := by
          have hdisj : Disjoint (E.filter fun j => G.Adj y j ∧ j ∈ N)
              (E.filter fun j => G.Adj y j ∧ j ∉ N) := by
            rw [Finset.disjoint_left]
            intro j hj1 hj2
            simp only [Finset.mem_filter] at hj1 hj2
            exact hj2.2.2 hj1.2.2
          have hun : (E.filter fun j => G.Adj y j ∧ j ∈ N) ∪
              (E.filter fun j => G.Adj y j ∧ j ∉ N) = (G.neighborFinset y).erase x := by
            ext j
            simp only [Finset.mem_union, Finset.mem_filter, E, Finset.mem_erase, Finset.mem_univ,
              and_true, SimpleGraph.mem_neighborFinset]
            tauto
          rw [← Finset.card_union_of_disjoint hdisj, hun,
            Finset.card_erase_of_mem ((G.mem_neighborFinset y x).mpr ((G.mem_neighborFinset x y).mp hy).symm),
            SimpleGraph.card_neighborFinset_eq_degree]
        have hmy_le : m_y ≤ k - 1 := by
          have hsub : (E.filter fun j => G.Adj y j ∧ j ∈ N) ⊆ N.erase y := by
            intro j hj
            simp only [Finset.mem_filter] at hj
            exact Finset.mem_erase.mpr ⟨hj.2.1.ne.symm, hj.2.2⟩
          calc m_y ≤ (N.erase y).card := Finset.card_le_card hsub
            _ = k - 1 := by
                rw [Finset.card_erase_of_mem hy, SimpleGraph.card_neighborFinset_eq_degree]
        have hcoeff_eq : (∑ j ∈ E, if G.Adj y j then (if j ∈ N then c_in else c_out) else 0) =
            (m_y : ℝ) * c_in + (q_y : ℝ) * c_out := by
          have hsplit3 : ∀ j ∈ E,
              (if G.Adj y j then (if j ∈ N then c_in else c_out) else 0) =
              (if G.Adj y j ∧ j ∈ N then c_in else 0) + (if G.Adj y j ∧ j ∉ N then c_out else 0) := by
            intro j _
            by_cases h1 : G.Adj y j <;> by_cases h2 : j ∈ N <;> simp [h1, h2]
          rw [Finset.sum_congr rfl hsplit3, Finset.sum_add_distrib, ← Finset.sum_filter,
            ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        rw [hcoeff_eq]
        have hcoeff_le : (m_y : ℝ) * c_in + (q_y : ℝ) * c_out ≤
            ((G.degree y : ℝ) - 1) / Real.sqrt (k : ℝ) +
              ((k : ℝ) - 1) / 2 * ((Real.sqrt ((k : ℝ) - 1))⁻¹ - (Real.sqrt (k : ℝ))⁻¹) := by
          have hmq_cast : (m_y : ℝ) + (q_y : ℝ) = (G.degree y : ℝ) - 1 := by
            have h1 : 1 ≤ G.degree y := by have := hk_min y; omega
            have h2 : (m_y : ℝ) + (q_y : ℝ) = ((G.degree y - 1 : ℕ) : ℝ) := by exact_mod_cast htot
            rw [h2, Nat.cast_sub h1]; push_cast; rfl
          have hmy_cast : (m_y : ℝ) ≤ (k : ℝ) - 1 := by
            have h1 : 1 ≤ k := by omega
            have h2 : (m_y : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hmy_le
            rwa [Nat.cast_sub h1, Nat.cast_one] at h2
          have hcin_ge : c_out ≤ c_in := by
            simp only [c_in, c_out]
            have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
              have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
              linarith
            have hinv : (Real.sqrt (k : ℝ))⁻¹ ≤ (Real.sqrt ((k : ℝ) - 1))⁻¹ :=
              inv_anti₀ (Real.sqrt_pos.mpr hk1_pos) (Real.sqrt_le_sqrt (by linarith))
            linarith
          have hid : (m_y : ℝ) * c_in + (q_y : ℝ) * c_out =
              ((m_y : ℝ) + (q_y : ℝ)) * c_out + (m_y : ℝ) * (c_in - c_out) := by ring
          rw [hid, hmq_cast]
          have hr : ((G.degree y : ℝ) - 1) / Real.sqrt (k : ℝ) +
              ((k : ℝ) - 1) / 2 * ((Real.sqrt ((k : ℝ) - 1))⁻¹ - (Real.sqrt (k : ℝ))⁻¹) =
              ((G.degree y : ℝ) - 1) * c_out + ((k : ℝ) - 1) * (c_in - c_out) := by
            simp only [c_in, c_out, div_eq_mul_inv]; ring
          rw [hr]
          nlinarith
        exact mul_le_mul_of_nonpos_right hcoeff_le (hδ_nonpos y)
      -- Combine with `bollobas_erdos_term_bound` summed over `y ∈ N`.
      have hsum_terms :
          (Real.sqrt ((n : ℝ) - 1) - Real.sqrt ((n : ℝ) - 2)) ≤
          ∑ y ∈ N, ((Real.sqrt ((k : ℝ) * G.degree y))⁻¹ +
            (((G.degree y : ℝ) - 1) / Real.sqrt (k : ℝ) +
              ((k : ℝ) - 1) / 2 * ((Real.sqrt ((k : ℝ) - 1))⁻¹ - (Real.sqrt (k : ℝ))⁻¹)) * δ y) := by
        have hstep1 :
            ∑ _y ∈ N, (Real.sqrt ((n : ℝ) - 1) - Real.sqrt ((n : ℝ) - 2)) *
              ((Real.sqrt k + Real.sqrt ((k : ℝ) - 1)) / (2 * k)) ≤
            ∑ y ∈ N, ((Real.sqrt ((k : ℝ) * G.degree y))⁻¹ +
              (((G.degree y : ℝ) - 1) / Real.sqrt (k : ℝ) +
                ((k : ℝ) - 1) / 2 * ((Real.sqrt ((k : ℝ) - 1))⁻¹ - (Real.sqrt (k : ℝ))⁻¹)) * δ y) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hdy_lt : G.degree y + 1 ≤ n := by have := G.degree_lt_card_verts y; omega
          exact bollobas_erdos_term_bound hk2 (hk_min y) hdy_lt
        rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul] at hstep1
        have hk_pos' : (0 : ℝ) < k := by exact_mod_cast hk_pos
        have hsimp : (k : ℝ) * ((Real.sqrt ((n : ℝ) - 1) - Real.sqrt ((n : ℝ) - 2)) *
            ((Real.sqrt k + Real.sqrt ((k : ℝ) - 1)) / (2 * k))) =
            (Real.sqrt ((n : ℝ) - 1) - Real.sqrt ((n : ℝ) - 2)) *
              ((Real.sqrt k + Real.sqrt ((k : ℝ) - 1)) / 2) := by
          field_simp
        rw [hsimp] at hstep1
        have hge1 : 1 ≤ (Real.sqrt k + Real.sqrt ((k : ℝ) - 1)) / 2 := by
          have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
          have h1 : 1 ≤ Real.sqrt ((k : ℝ) - 1) := by
            calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
              _ ≤ Real.sqrt ((k : ℝ) - 1) := Real.sqrt_le_sqrt (by linarith)
          have h2 : 1 ≤ Real.sqrt (k : ℝ) := by
            calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
              _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by linarith)
          linarith
        have hdiff_nn : 0 ≤ Real.sqrt ((n : ℝ) - 1) - Real.sqrt ((n : ℝ) - 2) := by
          have : Real.sqrt ((n : ℝ) - 2) ≤ Real.sqrt ((n : ℝ) - 1) := Real.sqrt_le_sqrt (by linarith)
          linarith
        calc Real.sqrt ((n : ℝ) - 1) - Real.sqrt ((n : ℝ) - 2)
            = (Real.sqrt ((n : ℝ) - 1) - Real.sqrt ((n : ℝ) - 2)) * 1 := (mul_one _).symm
          _ ≤ (Real.sqrt ((n : ℝ) - 1) - Real.sqrt ((n : ℝ) - 2)) *
                ((Real.sqrt k + Real.sqrt ((k : ℝ) - 1)) / 2) :=
              mul_le_mul_of_nonneg_left hge1 hdiff_nn
          _ ≤ _ := hstep1
      rw [Finset.sum_add_distrib] at hsum_terms
      linarith

/-- **Bollobás–Erdős lower bound** for any connected graph of order `n ≥ 2`: `√(n - 1) ≤ R(G)`. -/
theorem randicIndex_ge_sqrt_order_sub_one
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    Real.sqrt ((Fintype.card V : ℝ) - 1) ≤ randicIndex G :=
  randicIndex_ge_sqrt_order_sub_one_of_no_isolated (Fintype.card V) hn G rfl
    (degree_pos_of_connected G hconn hn)

/-- Corollary: `1 ≤ R(G)` for any connected graph of order `n ≥ 2`. -/
theorem one_le_randicIndex
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    1 ≤ randicIndex G := by
  have h := randicIndex_ge_sqrt_order_sub_one G hconn hn
  have h1 : (1 : ℝ) ≤ Real.sqrt ((Fintype.card V : ℝ) - 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((Fintype.card V : ℝ) - 1) := by
        apply Real.sqrt_le_sqrt
        have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
        linarith
  exact le_trans h1 h

end BollobasErdosHelpers

section SmallGraphsAndLargeSpectralRadius

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Any connected graph of order 3 either has `adjRank G = 2` (with `R = √2`, `ρ ≥ √2`)
    or is `K_3` (with `adjRank G = 3`, `R = 3/2`, `ρ ≥ 2`). -/
theorem connected_card_three_cases (hconn : G.Connected) (hcard : Fintype.card V = 3) :
    (adjRank G = 2 ∧ randicIndex G = Real.sqrt 2 ∧ Real.sqrt 2 ≤ spectralRadius G) ∨
    (adjRank G = 3 ∧ randicIndex G = 3 / 2 ∧ 2 ≤ spectralRadius G) := by
  by_cases hcomp : ∀ u v : V, u ≠ v → G.Adj u v
  · -- Complete graph `K_3`.
    right
    have hdeg2 : ∀ v : V, G.degree v = 2 := by
      intro v
      have hnb : G.neighborFinset v = Finset.univ.erase v := by
        ext u
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => h.ne.symm, fun h => hcomp v u (Ne.symm h)⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
    have hR : randicIndex G = 3 / 2 := by
      unfold randicIndex
      have hsum : ∑ i : V, ∑ j : V,
          (if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) = 3 := by
        have hinner : ∀ i : V, ∑ j : V,
            (if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) = 1 := by
          intro i
          have hterm : ∀ j : V,
              (if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) =
              if G.Adj i j then (1 / 2 : ℝ) else 0 := by
            intro j
            split_ifs with h
            · simp only [hdeg2, Nat.cast_ofNat]
              rw [show (2 : ℝ) * 2 = 2 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
              norm_num
            · rfl
          simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hfilt : (Finset.univ.filter fun j => G.Adj i j) = G.neighborFinset i := by
            ext j; simp [SimpleGraph.mem_neighborFinset]
          rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, hdeg2 i]
          norm_num
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        norm_num
      rw [hsum]; norm_num
    have hρ : 2 ≤ spectralRadius G := by
      let ones : V → ℝ := fun _ => 1
      have h11 : ones ⬝ᵥ ones = 3 := by
        simp [dotProduct, ones, hcard]
      have h1A1 : ones ⬝ᵥ (G.adjMatrix ℝ *ᵥ ones) = 6 := by
        simp only [dotProduct, mulVec, ones, one_mul, mul_one, SimpleGraph.adjMatrix_apply]
        have hinner : ∀ i : V, (∑ j : V, if G.Adj i j then (1 : ℝ) else 0) = 2 := by
          intro i
          rw [← G.degree_eq_sum_if_adj i, hdeg2 i]; norm_num
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        norm_num
      have hray := rayleigh_le_spectralRadius G (by omega) ones
      rw [h11, h1A1] at hray
      linarith
    have hrk : adjRank G = 3 := by
      let e : Fin 3 ≃ V := Fintype.equivOfCardEq (by simp [hcard])
      let M : Matrix (Fin 3) (Fin 3) ℝ := (G.adjMatrix ℝ).submatrix e e
      have hM : M = !![0, 1, 1; 1, 0, 1; 1, 1, 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [M, SimpleGraph.adjMatrix_apply, hcomp, e.injective.ne]
      have hdet : M.det ≠ 0 := by
        rw [hM, Matrix.det_fin_three]; norm_num
      have hMr : M.rank = 3 := by simpa using Matrix.rank_of_det_ne_zero hdet
      have hle : (G.adjMatrix ℝ).rank ≤ 3 := by
        have := Matrix.rank_le_card_width (G.adjMatrix ℝ); omega
      have hge : 3 ≤ (G.adjMatrix ℝ).rank := by
        rw [← hMr]; exact Matrix.rank_submatrix_le (G.adjMatrix ℝ) e e
      unfold adjRank; omega
    exact ⟨hrk, hR, hρ⟩
  · -- Not complete on 3 vertices: must be `P_3`.
    left
    push Not at hcomp
    obtain ⟨u, w, huw_ne, huw_nadj⟩ := hcomp
    have hwu_nadj : ¬G.Adj w u := fun h => huw_nadj h.symm
    have hthird : ∃ c : V, c ≠ u ∧ c ≠ w := by
      have hcard_sdiff : (Finset.univ \ ({u, w} : Finset V)).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
          Finset.card_pair huw_ne]
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ ({u, w} : Finset V)).card)
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      exact ⟨c, hc.2.1, hc.2.2⟩
    obtain ⟨c, hcu, hcw⟩ := hthird
    have huniv : (Finset.univ : Finset V) = {u, w, c} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      have h3 : ({u, w, c} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hcw)]
        simp [huw_ne, Ne.symm hcu]
      rw [h3, Finset.card_univ, hcard]
    have huc : G.Adj u c := by
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (degree_pos_of_connected G hconn (by omega) u)
      have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hz
      have hz_mem : z ∈ ({u, w, c} : Finset V) := by rw [← huniv]; exact Finset.mem_univ z
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
      rcases hz_mem with rfl | rfl | rfl
      · exact absurd huz G.irrefl
      · exact absurd huz huw_nadj
      · exact huz
    have hwc : G.Adj w c := by
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (degree_pos_of_connected G hconn (by omega) w)
      have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp hz
      have hz_mem : z ∈ ({u, w, c} : Finset V) := by rw [← huniv]; exact Finset.mem_univ z
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
      rcases hz_mem with rfl | rfl | rfl
      · exact absurd hwz.symm huw_nadj
      · exact absurd hwz G.irrefl
      · exact hwz
    have hdu : G.degree u = 1 := by
      have hnb : G.neighborFinset u = {c} := by
        ext z
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro huz
          have hz_mem : z ∈ ({u, w, c} : Finset V) := by rw [← huniv]; exact Finset.mem_univ z
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
          rcases hz_mem with rfl | rfl | rfl
          · exact absurd huz G.irrefl
          · exact absurd huz huw_nadj
          · rfl
        · rintro rfl; exact huc
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
    have hdw : G.degree w = 1 := by
      have hnb : G.neighborFinset w = {c} := by
        ext z
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro hwz
          have hz_mem : z ∈ ({u, w, c} : Finset V) := by rw [← huniv]; exact Finset.mem_univ z
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
          rcases hz_mem with rfl | rfl | rfl
          · exact absurd hwz.symm huw_nadj
          · exact absurd hwz G.irrefl
          · rfl
        · rintro rfl; exact hwc
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
    have hdc : G.degree c = 2 := by
      have hnb : G.neighborFinset c = {u, w} := by
        ext z
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hcz
          have hz_mem : z ∈ ({u, w, c} : Finset V) := by rw [← huniv]; exact Finset.mem_univ z
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
          rcases hz_mem with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hcz G.irrefl
        · rintro (rfl | rfl)
          · exact huc.symm
          · exact hwc.symm
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair huw_ne]
    -- Rank is 2 since rows `u` and `w` are identical (`det = 0`), and `r ≥ 2`.
    have hrk : adjRank G = 2 := by
      have hge := adjRank_ge_two G hconn (by omega)
      have hle : adjRank G ≤ 2 := by
        have hdet : (G.adjMatrix ℝ).det = 0 := by
          apply Matrix.det_zero_of_row_eq huw_ne
          ext j
          have hj_mem : j ∈ ({u, w, c} : Finset V) := by rw [← huniv]; exact Finset.mem_univ j
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
          rcases hj_mem with rfl | rfl | rfl
          · simp [SimpleGraph.adjMatrix_apply, hwu_nadj]
          · simp [SimpleGraph.adjMatrix_apply, huw_nadj]
          · simp [SimpleGraph.adjMatrix_apply, huc, hwc]
        have hker : 0 < Module.finrank ℝ (G.adjMatrix ℝ).mulVecLin.ker := by
          obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
          have hmem : v ∈ (G.adjMatrix ℝ).mulVecLin.ker := by simpa using hv0
          exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hmem⟩, by simpa using hvne⟩
        have hrk_eq := (G.adjMatrix ℝ).mulVecLin.finrank_range_add_finrank_ker
        rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi, hcard] at hrk_eq
        unfold adjRank; omega
      omega
    -- Randić index is `√2`.
    have hR : randicIndex G = Real.sqrt 2 := by
      unfold randicIndex
      have hsum3 : ∀ f : V → ℝ, ∑ z : V, f z = f u + f w + f c := by
        intro f
        rw [show (Finset.univ : Finset V) = {u, w, c} from huniv]
        rw [Finset.sum_insert (by simp [huw_ne, Ne.symm hcu]),
          Finset.sum_pair (Ne.symm hcw)]
        ring
      simp_rw [hsum3]
      simp only [SimpleGraph.irrefl, ↓reduceIte, huw_nadj, hwu_nadj, huc, huc.symm, hwc,
        hwc.symm, hdu, hdw, hdc, Nat.cast_one, Nat.cast_ofNat, one_mul, mul_one]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hpos2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      field_simp
      nlinarith
    -- Spectral radius `≥ √2` using test vector `(1, 1, √2)`.
    have hρ : Real.sqrt 2 ≤ spectralRadius G := by
      let v : V → ℝ := fun z => if z = c then Real.sqrt 2 else 1
      have hsum3 : ∀ f : V → ℝ, ∑ z : V, f z = f u + f w + f c := by
        intro f
        rw [show (Finset.univ : Finset V) = {u, w, c} from huniv]
        rw [Finset.sum_insert (by simp [huw_ne, Ne.symm hcu]),
          Finset.sum_pair (Ne.symm hcw)]
        ring
      have hvv : v ⬝ᵥ v = 4 := by
        simp only [dotProduct, hsum3, v, Ne.symm hcu, Ne.symm hcw, ↓reduceIte]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        linarith
      have hvAv : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = 4 * Real.sqrt 2 := by
        simp only [dotProduct, mulVec, hsum3, v, Ne.symm hcu, Ne.symm hcw, ↓reduceIte,
          SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, huw_nadj, hwu_nadj,
          huc, huc.symm, hwc, hwc.symm]
        ring
      have hray := rayleigh_le_spectralRadius G (by omega) v
      rw [hvv, hvAv] at hray
      linarith
    exact ⟨hrk, hR, hρ⟩

/-- Every connected graph of order `n ≥ 4` contains either a claw `K_{1,3}` or a 4-vertex path `P_4`,
    hence satisfies `144 / 89 ≤ ρ(G)`. -/
theorem spectralRadius_ge_144_div_89 (hconn : G.Connected) (hn : 4 ≤ Fintype.card V) :
    (144 / 89 : ℝ) ≤ spectralRadius G := by
  -- Helper: Rayleigh lower bound from a nonnegative test vector `v` supported on a 4-vertex set.
  by_cases hdeg3 : ∃ c : V, 3 ≤ G.degree c
  · -- Claw `K_{1,3}` with test vector `v(c) = 7/4`, `v(u_i) = 1`.
    obtain ⟨c, hc3⟩ := hdeg3
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (by
      rwa [SimpleGraph.card_neighborFinset_eq_degree] : 3 ≤ (G.neighborFinset c).card)
    have hc_notS : c ∉ S := fun hcS => G.irrefl ((G.mem_neighborFinset c c).mp (hSsub hcS))
    let v : V → ℝ := fun z => if z = c then 7 / 4 else if z ∈ S then 1 else 0
    have hv_nn : ∀ z, 0 ≤ v z := fun z => by simp only [v]; split_ifs <;> norm_num
    have hvv : v ⬝ᵥ v = 97 / 16 := by
      simp only [dotProduct]
      have h1 : ∀ z : V, v z * v z =
          (if z = c then (49 / 16 : ℝ) else 0) + (if z ∈ S then 1 else 0) := by
        intro z
        by_cases hzc : z = c
        · subst hzc; simp [v, hc_notS]; norm_num
        · by_cases hzS : z ∈ S <;> simp [v, hzc, hzS]
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hScard]
      norm_num
    have hvAv : (21 / 2 : ℝ) ≤ v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) := by
      simp only [dotProduct, mulVec]
      have hterm : ∀ i j : V, 0 ≤ v i * (G.adjMatrix ℝ i j * v j) :=
        fun i j => mul_nonneg (hv_nn i) (mul_nonneg (adjMatrix_nonneg G i j) (hv_nn j))
      have hsum_eq : ∑ i : V, v i * ∑ j : V, G.adjMatrix ℝ i j * v j =
          ∑ i : V, ∑ j : V, v i * (G.adjMatrix ℝ i j * v j) :=
        Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [hsum_eq]
      let T : Finset V := insert c S
      have hstep1 : ∑ i ∈ T, ∑ j : V, v i * (G.adjMatrix ℝ i j * v j) ≤
          ∑ i : V, ∑ j : V, v i * (G.adjMatrix ℝ i j * v j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
          Finset.sum_nonneg fun j _ => hterm i j
      rw [Finset.sum_insert hc_notS] at hstep1
      have hc_row : (21 / 4 : ℝ) ≤ ∑ j : V, v c * (G.adjMatrix ℝ c j * v j) := by
        calc (21 / 4 : ℝ) = ∑ j ∈ S, (7 / 4 : ℝ) := by
                rw [Finset.sum_const, hScard, nsmul_eq_mul]; norm_num
          _ = ∑ j ∈ S, v c * (G.adjMatrix ℝ c j * v j) := by
                refine Finset.sum_congr rfl fun j hj => ?_
                have hcj : G.Adj c j := (G.mem_neighborFinset c j).mp (hSsub hj)
                simp [v, hcj.ne.symm, hj, SimpleGraph.adjMatrix_apply, hcj]
          _ ≤ ∑ j : V, v c * (G.adjMatrix ℝ c j * v j) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hterm c j
      have hS_rows : (21 / 4 : ℝ) ≤ ∑ i ∈ S, ∑ j : V, v i * (G.adjMatrix ℝ i j * v j) := by
        calc (21 / 4 : ℝ) = ∑ i ∈ S, (7 / 4 : ℝ) := by
                rw [Finset.sum_const, hScard, nsmul_eq_mul]; norm_num
          _ = ∑ i ∈ S, v i * (G.adjMatrix ℝ i c * v c) := by
                refine Finset.sum_congr rfl fun i hi => ?_
                have hci : G.Adj c i := (G.mem_neighborFinset c i).mp (hSsub hi)
                simp [v, hci.ne.symm, hi, SimpleGraph.adjMatrix_apply, hci.symm]
          _ ≤ ∑ i ∈ S, ∑ j : V, v i * (G.adjMatrix ℝ i j * v j) :=
                Finset.sum_le_sum fun i _ =>
                  Finset.single_le_sum (fun j _ => hterm i j) (Finset.mem_univ c)
      linarith
    have hray := rayleigh_le_spectralRadius G (by omega) v
    rw [hvv] at hray
    linarith
  · -- Maximum degree ≤ 2: construct 4 distinct vertices `v0 ~ v1 ~ v2 ~ v3`.
    push Not at hdeg3
    have hdeg_le2 : ∀ z : V, G.degree z ≤ 2 := fun z => by have := hdeg3 z; omega
    -- Pick a starting vertex `v0` of minimum degree (either 1 or 2).
    have hne_univ : (Finset.univ : Finset V).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
    obtain ⟨v0, _, hv0_min⟩ := Finset.exists_min_image Finset.univ (fun v => G.degree v) hne_univ
    have hv0_pos := degree_pos_of_connected G hconn (by omega) v0
    obtain ⟨v1, hv1_mem⟩ := Finset.card_pos.mp hv0_pos
    have h01 : G.Adj v0 v1 := (G.mem_neighborFinset v0 v1).mp hv1_mem
    have hne01 : v0 ≠ v1 := h01.ne
    -- `v1` must have a neighbor `v2 ≠ v0`, otherwise `{v0, v1}` is disconnected from `V \ {v0, v1}`.
    have hex2 : ∃ v2 : V, G.Adj v1 v2 ∧ v2 ≠ v0 := by
      by_contra hno
      push Not at hno
      have hcard_sdiff : 0 < (Finset.univ \ ({v0, v1} : Finset V)).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hne01]
        omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_sdiff
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      have hd1 : G.degree v1 = 1 := by
        have hnb : G.neighborFinset v1 = {v0} := by
          ext u
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          exact ⟨fun h => hno u h, fun h => h ▸ h01.symm⟩
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
      have hd0 : G.degree v0 = 1 := by
        have := hv0_min v1 (Finset.mem_univ v1); omega
      have hnb0 : ∀ u, G.Adj v0 u → u = v1 := by
        intro u hu
        have hsing : G.neighborFinset v0 = {v1} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨hv1_mem, fun w hw => ?_⟩
          by_contra hne
          have h2 : 2 ≤ (G.neighborFinset v0).card := by
            calc 2 = ({v1, w} : Finset V).card := (Finset.card_pair (Ne.symm hne)).symm
              _ ≤ (G.neighborFinset v0).card :=
                Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hv1_mem, Finset.singleton_subset_iff.mpr hw⟩)
          rw [SimpleGraph.card_neighborFinset_eq_degree] at h2; omega
        have : u ∈ ({v1} : Finset V) := hsing ▸ (G.mem_neighborFinset v0 u).mpr hu
        exact Finset.mem_singleton.mp this
      -- Walk from `v0` to `z` cannot leave `{v0, v1}`.
      obtain ⟨p⟩ := hconn v0 z
      have hstay : ∀ {a b : V} (w : G.Walk a b), a ∈ ({v0, v1} : Finset V) → b ∈ ({v0, v1} : Finset V) := by
        intro a b w ha
        induction w with
        | nil => exact ha
        | @cons a' b' c' hadj _ ihw =>
          apply ihw
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
          rcases ha with rfl | rfl
          · exact Or.inr (hnb0 b' hadj)
          · exact Or.inl (hno b' hadj)
      have hz_in := hstay p (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
      rcases hz_in with rfl | rfl
      · exact hz.2.1 rfl
      · exact hz.2.2 rfl
    obtain ⟨v2, h12, hne20⟩ := hex2
    have hne12 : v1 ≠ v2 := h12.ne
    -- `v2` must have a neighbor `v3 ∉ {v0, v1}` (since `n ≥ 4` and max degree ≤ 2).
    have hex3 : ∃ v3 : V, G.Adj v2 v3 ∧ v3 ≠ v0 ∧ v3 ≠ v1 := by
      by_contra hno
      push Not at hno
      -- Every neighbor of `v2` is in `{v0, v1}`. Also `v1` has degree ≤ 2 so its neighbors are `{v0, v2}`.
      have hnb1 : ∀ u, G.Adj v1 u → u = v0 ∨ u = v2 := by
        intro u hu
        by_contra hnot; push Not at hnot
        have h3 : 3 ≤ (G.neighborFinset v1).card := by
          have hsub : ({v0, v2, u} : Finset V) ⊆ G.neighborFinset v1 := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rw [SimpleGraph.mem_neighborFinset]
            rcases ht with rfl | rfl | rfl
            · exact h01.symm
            · exact h12
            · exact hu
          have hcard3 : ({v0, v2, u} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hnot.2)]
            simp [Ne.symm hne20, Ne.symm hnot.1]
          exact hcard3 ▸ Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h3
        have := hdeg_le2 v1; omega
      -- Now check `v0`'s neighbors: if `v0` has a neighbor `w ∉ {v1, v2}`, then `w ~ v0 ~ v1 ~ v2` is a `P_4`!
      -- Wait: `hex3` asks for `v3` adjacent to `v2`, so let's handle `v0` directly outside `hex3`?
      -- Actually, if `G.Adj v2 v0`, then `v0` has neighbors `v1` and `v2`, so `deg(v0) = 2` and `{v0, v1, v2}` is closed!
      -- Wait: if `¬G.Adj v2 v0`, then `deg(v2) = 1`, so by minimality `deg(v0) = 1`, so `v0`'s ONLY neighbor is `v1`,
      -- and AGAIN `{v0, v1, v2}` is closed!
      have hnb0 : ∀ u, G.Adj v0 u → u = v1 ∨ u = v2 := by
        intro u hu
        by_cases h20 : G.Adj v2 v0
        · by_contra hnot; push Not at hnot
          have h3 : 3 ≤ (G.neighborFinset v0).card := by
            have hsub : ({v1, v2, u} : Finset V) ⊆ G.neighborFinset v0 := by
              intro t ht
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rw [SimpleGraph.mem_neighborFinset]
              rcases ht with rfl | rfl | rfl
              · exact h01
              · exact h20.symm
              · exact hu
            have hcard3 : ({v1, v2, u} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hnot.2)]
              simp [hne12, Ne.symm hnot.1]
            exact hcard3 ▸ Finset.card_le_card hsub
          rw [SimpleGraph.card_neighborFinset_eq_degree] at h3
          have := hdeg_le2 v0; omega
        · -- `v2`'s only neighbor is `v1`, so `deg(v2) = 1`, hence `deg(v0) = 1` by minimality!
          have hd2 : G.degree v2 = 1 := by
            have hnb2 : G.neighborFinset v2 = {v1} := by
              ext t
              simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
              constructor
              · intro ht
                by_cases ht0 : t = v0
                · subst ht0; exact absurd ht h20
                · exact hno t ht ht0
              · rintro rfl; exact h12.symm
            rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb2, Finset.card_singleton]
          have hd0 : G.degree v0 = 1 := by
            have := hv0_min v2 (Finset.mem_univ v2); omega
          have hsing : G.neighborFinset v0 = {v1} := by
            apply Finset.eq_singleton_iff_unique_mem.mpr
            refine ⟨hv1_mem, fun w hw => ?_⟩
            by_contra hne
            have h2 : 2 ≤ (G.neighborFinset v0).card := by
              calc 2 = ({v1, w} : Finset V).card := (Finset.card_pair (Ne.symm hne)).symm
                _ ≤ (G.neighborFinset v0).card :=
                  Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hv1_mem, Finset.singleton_subset_iff.mpr hw⟩)
            rw [SimpleGraph.card_neighborFinset_eq_degree] at h2; omega
          have hu1 : u = v1 := Finset.mem_singleton.mp (hsing ▸ (G.mem_neighborFinset v0 u).mpr hu)
          exact Or.inl hu1
      -- So `{v0, v1, v2}` is closed under adjacency, contradicting `n ≥ 4` and connectivity!
      let S3 : Finset V := {v0, v1, v2}
      have hcard_sdiff : 0 < (Finset.univ \ S3).card := by
        have hS3_le : S3.card ≤ 3 := by
          calc S3.card ≤ ({v1, v2} : Finset V).card + 1 := Finset.card_insert_le _ _
            _ ≤ 2 + 1 := by have := Finset.card_le_two (a := v1) (b := v2); omega
            _ = 3 := rfl
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_sdiff
      obtain ⟨p⟩ := hconn v0 z
      have hstay : ∀ {a b : V} (w : G.Walk a b), a ∈ S3 → b ∈ S3 := by
        intro a b w ha
        induction w with
        | nil => exact ha
        | @cons a' b' c' hadj _ ihw =>
          apply ihw
          simp only [S3, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
          rcases ha with rfl | rfl | rfl
          · rcases hnb0 b' hadj with rfl | rfl <;> simp
          · rcases hnb1 b' hadj with rfl | rfl <;> simp
          · by_cases hb0 : b' = v0
            · exact Or.inl hb0
            · exact Or.inr (Or.inl (hno b' hadj hb0))
      have hz_in := hstay p (by simp [S3])
      exact (Finset.mem_sdiff.mp hz).2 hz_in
    obtain ⟨v3, h23, hne30, hne31⟩ := hex3
    have hne23 : v2 ≠ v3 := h23.ne
    -- Test vector on `P_4`: `v0 ↦ 1, v1 ↦ 8/5, v2 ↦ 8/5, v3 ↦ 1`.
    let v : V → ℝ := fun z =>
      if z = v0 then 1 else if z = v1 then 8 / 5 else if z = v2 then 8 / 5 else if z = v3 then 1 else 0
    have hv_nn : ∀ z, 0 ≤ v z := fun z => by simp only [v]; split_ifs <;> norm_num
    have hv0_val : v v0 = 1 := by simp [v]
    have hv1_val : v v1 = 8 / 5 := by simp [v, Ne.symm hne01]
    have hv2_val : v v2 = 8 / 5 := by simp [v, hne20, Ne.symm hne12]
    have hv3_val : v v3 = 1 := by simp [v, hne30, hne31, Ne.symm hne23]
    let S4 : Finset V := {v0, v1, v2, v3}
    have hvv : v ⬝ᵥ v = 178 / 25 := by
      simp only [dotProduct]
      have hsupp : ∑ z : V, v z * v z = ∑ z ∈ S4, v z * v z := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
        simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        simp [v, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
      rw [hsupp]
      simp only [S4]
      rw [Finset.sum_insert (by simp [hne01, Ne.symm hne20, Ne.symm hne30]),
        Finset.sum_insert (by simp [hne12, Ne.symm hne31]),
        Finset.sum_pair hne23, hv0_val, hv1_val, hv2_val, hv3_val]
      norm_num
    have hvAv : (288 / 25 : ℝ) ≤ v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) := by
      simp only [dotProduct, mulVec]
      have hterm : ∀ i j : V, 0 ≤ v i * (G.adjMatrix ℝ i j * v j) :=
        fun i j => mul_nonneg (hv_nn i) (mul_nonneg (adjMatrix_nonneg G i j) (hv_nn j))
      have hsum_eq : ∑ i : V, v i * ∑ j : V, G.adjMatrix ℝ i j * v j =
          ∑ i : V, ∑ j : V, v i * (G.adjMatrix ℝ i j * v j) :=
        Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [hsum_eq]
      have hstep1 : ∑ i ∈ S4, ∑ j : V, v i * (G.adjMatrix ℝ i j * v j) ≤
          ∑ i : V, ∑ j : V, v i * (G.adjMatrix ℝ i j * v j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
          Finset.sum_nonneg fun j _ => hterm i j
      simp only [S4] at hstep1
      rw [Finset.sum_insert (by simp [hne01, Ne.symm hne20, Ne.symm hne30]),
        Finset.sum_insert (by simp [hne12, Ne.symm hne31]),
        Finset.sum_pair hne23] at hstep1
      have hr0 : (8 / 5 : ℝ) ≤ ∑ j : V, v v0 * (G.adjMatrix ℝ v0 j * v j) := by
        calc (8 / 5 : ℝ) = v v0 * (G.adjMatrix ℝ v0 v1 * v v1) := by
                simp [hv0_val, hv1_val, SimpleGraph.adjMatrix_apply, h01]
          _ ≤ _ := Finset.single_le_sum (fun j _ => hterm v0 j) (Finset.mem_univ v1)
      have hr1 : (104 / 25 : ℝ) ≤ ∑ j : V, v v1 * (G.adjMatrix ℝ v1 j * v j) := by
        calc (104 / 25 : ℝ)
            = v v1 * (G.adjMatrix ℝ v1 v0 * v v0) + v v1 * (G.adjMatrix ℝ v1 v2 * v v2) := by
                simp [hv0_val, hv1_val, hv2_val, SimpleGraph.adjMatrix_apply, h01.symm, h12]; norm_num
          _ = ∑ j ∈ ({v0, v2} : Finset V), v v1 * (G.adjMatrix ℝ v1 j * v j) :=
                (Finset.sum_pair (f := fun j => v v1 * (G.adjMatrix ℝ v1 j * v j))
                  (Ne.symm hne20)).symm
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hterm v1 j
      have hr2 : (104 / 25 : ℝ) ≤ ∑ j : V, v v2 * (G.adjMatrix ℝ v2 j * v j) := by
        calc (104 / 25 : ℝ)
            = v v2 * (G.adjMatrix ℝ v2 v1 * v v1) + v v2 * (G.adjMatrix ℝ v2 v3 * v v3) := by
                simp [hv1_val, hv2_val, hv3_val, SimpleGraph.adjMatrix_apply, h12.symm, h23]; norm_num
          _ = ∑ j ∈ ({v1, v3} : Finset V), v v2 * (G.adjMatrix ℝ v2 j * v j) :=
                (Finset.sum_pair (f := fun j => v v2 * (G.adjMatrix ℝ v2 j * v j))
                  (Ne.symm hne31)).symm
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hterm v2 j
      have hr3 : (8 / 5 : ℝ) ≤ ∑ j : V, v v3 * (G.adjMatrix ℝ v3 j * v j) := by
        calc (8 / 5 : ℝ) = v v3 * (G.adjMatrix ℝ v3 v2 * v v2) := by
                simp [hv2_val, hv3_val, SimpleGraph.adjMatrix_apply, h23.symm]
          _ ≤ _ := Finset.single_le_sum (fun j _ => hterm v3 j) (Finset.mem_univ v2)
      linarith
    have hray := rayleigh_le_spectralRadius G (by omega) v
    rw [hvv] at hray
    linarith

/-- Corollary for `n ≥ 4`: `19 / 15 ≤ √ρ`. -/
theorem nineteen_div_fifteen_le_sqrt_spectralRadius (hconn : G.Connected) (hn : 4 ≤ Fintype.card V) :
    (19 / 15 : ℝ) ≤ Real.sqrt (spectralRadius G) := by
  have hρ := spectralRadius_ge_144_div_89 G hconn hn
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Corollary for `n ≥ 4`: `√3 ≤ R(G)`. -/
theorem sqrt_three_le_randicIndex (hconn : G.Connected) (hn : 4 ≤ Fintype.card V) :
    Real.sqrt 3 ≤ randicIndex G := by
  have h := randicIndex_ge_sqrt_order_sub_one G hconn (by omega)
  refine le_trans ?_ h
  apply Real.sqrt_le_sqrt
  have : (4 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  linarith

end SmallGraphsAndLargeSpectralRadius

end SpectralGraphs
