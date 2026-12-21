import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import spectral_graphs.controls_spectral
import spectral_graphs.cycle_bound

open Finset Matrix SimpleGraph Real

namespace SpectralGraphs

section LaplacianStructure

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- If `G` is connected on `n ≥ 2` vertices and `adjRank G = 2`, then `G` is complete bipartite:
    there exists a partition `P ∪ Q = univ` into nonempty disjoint parts with `G.Adj x y ↔ (x ∈ P ∧ y ∈ Q) ∨ (x ∈ Q ∧ y ∈ P)`. -/
theorem complete_bipartite_of_adjRank_two
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) (hr2 : adjRank G = 2) :
    ∃ (P Q : Finset V), Disjoint P Q ∧ P ∪ Q = Finset.univ ∧ P.Nonempty ∧ Q.Nonempty ∧
      ∀ x y : V, G.Adj x y ↔ (x ∈ P ∧ y ∈ Q) ∨ (x ∈ Q ∧ y ∈ P) := by
  obtain ⟨u, v, huv⟩ := exists_adj_of_connected G hconn hn
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  have hrow_indep : LinearIndependent ℝ ![Matrix.row A u, Matrix.row A v] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hu_eq : (∑ i : Fin 2, c i • Matrix.row A (![u, v] i)) u = 0 := by
      have := congrFun hc u
      simpa [Fin.sum_univ_two] using this
    have hv_eq : (∑ i : Fin 2, c i • Matrix.row A (![u, v] i)) v = 0 := by
      have := congrFun hc v
      simpa [Fin.sum_univ_two] using this
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.row_apply, A,
      SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte, huv, huv.symm] at hu_eq hv_eq
    intro i; fin_cases i <;> simp <;> linarith
  -- The span of `row A u` and `row A v` has dimension 2, equal to the full row space `range Aᵀ.mulVecLin`.
  let Rspace := LinearMap.range Aᵀ.mulVecLin
  have hR_dim : Module.finrank ℝ Rspace = 2 := by
    rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
    exact hr2
  have hmem_R : ∀ w : V, Matrix.row A w ∈ Rspace := by
    intro w
    refine ⟨Pi.single w 1, ?_⟩
    ext j
    simp
  let S2 : Submodule ℝ (V → ℝ) := Submodule.span ℝ (Set.range ![Matrix.row A u, Matrix.row A v])
  have hS2_le : S2 ≤ Rspace := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hmem_R u
    · exact hmem_R v
  have hS2_dim : Module.finrank ℝ S2 = 2 := by
    rw [finrank_span_eq_card hrow_indep, Fintype.card_fin]
  have hS2_eq : S2 = Rspace :=
    Submodule.eq_of_le_of_finrank_eq hS2_le (by omega)
  -- Therefore every row `A_w` is `α A_u + β A_v` with `α = A_{w,v}`, `β = A_{w,u}`.
  have hrow_eq : ∀ w : V, Matrix.row A w = Matrix.row A u ∨ Matrix.row A w = Matrix.row A v := by
    intro w
    have hw_mem : Matrix.row A w ∈ S2 := hS2_eq ▸ hmem_R w
    rw [Submodule.mem_span_range_iff_exists_fun] at hw_mem
    obtain ⟨c, hc⟩ := hw_mem
    have hcoeff_v : c 0 = A w v := by
      have hv := congrFun hc v
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.row_apply] at hv
      have h1 : A u v = 1 := by simp [A, SimpleGraph.adjMatrix_apply, huv]
      have h2 : A v v = 0 := by simp [A, SimpleGraph.adjMatrix_apply]
      rw [h1, h2] at hv; linarith
    have hcoeff_u : c 1 = A w u := by
      have hu := congrFun hc u
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.row_apply] at hu
      have h1 : A u u = 0 := by simp [A, SimpleGraph.adjMatrix_apply]
      have h2 : A v u = 1 := by simp [A, SimpleGraph.adjMatrix_apply, huv.symm]
      rw [h1, h2] at hu; linarith
    have hrow_lin : ∀ j : V, A w j = A w v * A u j + A w u * A v j := by
      intro j
      have hj := congrFun hc j
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.row_apply] at hj
      rw [hcoeff_v, hcoeff_u] at hj
      linarith
    by_cases hwv : G.Adj w v
    · by_cases hwu : G.Adj w u
      · -- Both `w ~ v` and `w ~ u` gives `A w w = 1 * 1 + 1 * 1 = 2`, contradicting `A w w = 0`!
        exfalso
        have hww := hrow_lin w
        simp only [A, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte,
          hwv, hwv.symm, hwu, hwu.symm] at hww
        norm_num at hww
      · left
        ext j
        have hj := hrow_lin j
        simp only [Matrix.row_apply]
        have h1 : A w v = 1 := by simp [A, SimpleGraph.adjMatrix_apply, hwv]
        have h2 : A w u = 0 := by simp [A, SimpleGraph.adjMatrix_apply, hwu]
        rw [h1, h2] at hj; linarith
    · by_cases hwu : G.Adj w u
      · right
        ext j
        have hj := hrow_lin j
        simp only [Matrix.row_apply]
        have h1 : A w v = 0 := by simp [A, SimpleGraph.adjMatrix_apply, hwv]
        have h2 : A w u = 1 := by simp [A, SimpleGraph.adjMatrix_apply, hwu]
        rw [h1, h2] at hj; linarith
      · -- Neither `w ~ v` nor `w ~ u` gives `A w j = 0` for all `j`, contradicting `degree w > 0`!
        exfalso
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (degree_pos_of_connected G hconn hn w)
        have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp hz
        have h1 := hrow_lin z
        simp only [A, SimpleGraph.adjMatrix_apply, hwv, hwu, hwz, ↓reduceIte] at h1
        norm_num at h1
  let P : Finset V := Finset.univ.filter fun w => G.Adj w v
  let Q : Finset V := Finset.univ.filter fun w => G.Adj w u
  have hP_iff : ∀ w : V, w ∈ P ↔ Matrix.row A w = Matrix.row A u := by
    intro w
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hwv
      rcases hrow_eq w with h | h
      · exact h
      · exfalso
        have hv := congrFun h v
        simp only [Matrix.row_apply, A, SimpleGraph.adjMatrix_apply, hwv, SimpleGraph.irrefl,
          ↓reduceIte] at hv
        norm_num at hv
    · intro h
      have hv := congrFun h v
      by_contra hnadj
      simp only [Matrix.row_apply, A, SimpleGraph.adjMatrix_apply, hnadj, huv, ↓reduceIte] at hv
      norm_num at hv
  have hQ_iff : ∀ w : V, w ∈ Q ↔ Matrix.row A w = Matrix.row A v := by
    intro w
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hwu
      rcases hrow_eq w with h | h
      · exfalso
        have hu := congrFun h u
        simp only [Matrix.row_apply, A, SimpleGraph.adjMatrix_apply, hwu, SimpleGraph.irrefl,
          ↓reduceIte] at hu
        norm_num at hu
      · exact h
    · intro h
      have hu := congrFun h u
      by_contra hnadj
      simp only [Matrix.row_apply, A, SimpleGraph.adjMatrix_apply, hnadj, huv.symm, ↓reduceIte] at hu
      norm_num at hu
  have huv_rows : Matrix.row A u ≠ Matrix.row A v := by
    intro h
    have hv := congrFun h v
    simp only [Matrix.row_apply, A, SimpleGraph.adjMatrix_apply, huv, SimpleGraph.irrefl,
      ↓reduceIte] at hv
    norm_num at hv
  refine ⟨P, Q, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro w hwP hwQ
    exact huv_rows ((hP_iff w).mp hwP ▸ (hQ_iff w).mp hwQ)
  · ext w
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, hP_iff, hQ_iff]
    exact hrow_eq w
  · exact ⟨u, (hP_iff u).mpr rfl⟩
  · exact ⟨v, (hQ_iff v).mpr rfl⟩
  · intro x y
    have hxy_iff : G.Adj x y ↔ A x y = 1 := by
      by_cases h : G.Adj x y <;> simp [A, SimpleGraph.adjMatrix_apply, h]
    rw [hxy_iff]
    rcases hrow_eq x with hx | hx <;> rcases hrow_eq y with hy | hy
    · have hxP : x ∈ P := (hP_iff x).mpr hx
      have hyP : y ∈ P := (hP_iff y).mpr hy
      have hxQ : x ∉ Q := fun h => huv_rows (hx.symm.trans ((hQ_iff x).mp h))
      have hyQ : y ∉ Q := fun h => huv_rows (hy.symm.trans ((hQ_iff y).mp h))
      have hAxy : A x y = 0 := by
        have h1 : A x y = A u y := congrFun hx y
        have h2 : A u y = A y u := by simp [A, SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
        have h3 : A y u = A u u := congrFun hy u
        have h4 : A u u = 0 := by simp [A, SimpleGraph.adjMatrix_apply]
        linarith
      simp [hxP, hyP, hxQ, hyQ, hAxy]
    · have hxP : x ∈ P := (hP_iff x).mpr hx
      have hyQ : y ∈ Q := (hQ_iff y).mpr hy
      have hAxy : A x y = 1 := by
        have h1 : A x y = A u y := congrFun hx y
        have h2 : A u y = A y u := by simp [A, SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
        have h3 : A y u = A v u := congrFun hy u
        have h4 : A v u = 1 := by simp [A, SimpleGraph.adjMatrix_apply, huv.symm]
        linarith
      simp [hxP, hyQ, hAxy]
    · have hxQ : x ∈ Q := (hQ_iff x).mpr hx
      have hyP : y ∈ P := (hP_iff y).mpr hy
      have hAxy : A x y = 1 := by
        have h1 : A x y = A v y := congrFun hx y
        have h2 : A v y = A y v := by simp [A, SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
        have h3 : A y v = A u v := congrFun hy v
        have h4 : A u v = 1 := by simp [A, SimpleGraph.adjMatrix_apply, huv]
        linarith
      simp [hxQ, hyP, hAxy]
    · have hxQ : x ∈ Q := (hQ_iff x).mpr hx
      have hyQ : y ∈ Q := (hQ_iff y).mpr hy
      have hxP : x ∉ P := fun h => huv_rows (((hP_iff x).mp h).symm.trans hx)
      have hyP : y ∉ P := fun h => huv_rows (((hP_iff y).mp h).symm.trans hy)
      have hAxy : A x y = 0 := by
        have h1 : A x y = A v y := congrFun hx y
        have h2 : A v y = A y v := by simp [A, SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
        have h3 : A y v = A v v := congrFun hy v
        have h4 : A v v = 0 := by simp [A, SimpleGraph.adjMatrix_apply]
        linarith
      simp [hxQ, hyQ, hxP, hyP, hAxy]

/-- Every connected graph of order `n ≥ 2` satisfies `n ≤ r * Δ`. -/
theorem order_le_adjRank_mul_maxDeg (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    Fintype.card V ≤ adjRank G * maxDeg G := by
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  have hAt_rank : Aᵀ.rank = adjRank G := Matrix.rank_transpose A
  obtain ⟨g, _, hg_span⟩ := exists_col_basis_of_rank Aᵀ
  let I : Finset V := Finset.univ.image g
  have hI_card : I.card ≤ adjRank G := by
    calc I.card ≤ (Finset.univ : Finset (Fin Aᵀ.rank)).card := Finset.card_image_le
      _ = Aᵀ.rank := Fintype.card_fin _
      _ = adjRank G := hAt_rank
  -- Every vertex `j : V` has a neighbor in `I` (otherwise column `j` of `A` would be zero!).
  have hcov : (Finset.univ : Finset V) ⊆ I.biUnion (fun i => G.neighborFinset i) := by
    intro j _
    rw [Finset.mem_biUnion]
    by_contra hno
    push Not at hno
    have hzero_on_I : ∀ k : Fin Aᵀ.rank, Matrix.col Aᵀ (g k) j = 0 := by
      intro k
      have hkI : g k ∈ I := Finset.mem_image_of_mem g (Finset.mem_univ k)
      have hnadj : ¬G.Adj j (g k) := by
        intro h
        exact hno (g k) hkI ((G.mem_neighborFinset (g k) j).mpr h.symm)
      simp [Matrix.col_apply, A, SimpleGraph.adjMatrix_apply, hnadj]
    -- Since the rows `{A_{g k}}` span all rows of `A`, EVERY row of `A` vanishes at `j`!
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (degree_pos_of_connected G hconn hn j)
    have hjw : G.Adj j w := (G.mem_neighborFinset j w).mp hw
    have hmem : Matrix.col Aᵀ w ∈ LinearMap.range Aᵀ.mulVecLin := by
      refine ⟨Pi.single w 1, ?_⟩
      ext t; simp
    rw [← hg_span, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hval := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hzero_on_I, mul_zero,
      Finset.sum_const_zero] at hval
    have h1 : Matrix.col Aᵀ w j = 1 := by
      simp [Matrix.col_apply, A, SimpleGraph.adjMatrix_apply, hjw]
    linarith
  calc Fintype.card V
      = (Finset.univ : Finset V).card := (Finset.card_univ).symm
    _ ≤ (I.biUnion (fun i => G.neighborFinset i)).card := Finset.card_le_card hcov
    _ ≤ ∑ i ∈ I, (G.neighborFinset i).card := Finset.card_biUnion_le
    _ = ∑ i ∈ I, G.degree i := Finset.sum_congr rfl fun i _ => SimpleGraph.card_neighborFinset_eq_degree G i
    _ ≤ ∑ _i ∈ I, maxDeg G :=
        Finset.sum_le_sum fun i _ => Finset.le_sup (f := fun v => G.degree v) (Finset.mem_univ i)
    _ = I.card * maxDeg G := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ adjRank G * maxDeg G := Nat.mul_le_mul_right _ hI_card

/-- For any connected graph on `n ≥ 2` vertices, `Δ + 1 ≤ μ` (star test vector on the Laplacian). -/
theorem maxDeg_add_one_le_lapMaxEig (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (maxDeg G : ℝ) + 1 ≤ lapMaxEig G := by
  have hne : (Finset.univ : Finset V).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨c, _, hc_max⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun v => G.degree v)
  have hΔ_eq : maxDeg G = G.degree c := hc_max
  have hΔ_pos : 0 < maxDeg G := by rw [hΔ_eq]; exact degree_pos_of_connected G hconn hn c
  let N : Finset V := G.neighborFinset c
  have hN_card : N.card = maxDeg G := by rw [SimpleGraph.card_neighborFinset_eq_degree, hΔ_eq]
  have hc_notN : c ∉ N := by simp [N, SimpleGraph.mem_neighborFinset]
  let x : V → ℝ := fun v => if v = c then (maxDeg G : ℝ) else if v ∈ N then -1 else 0
  have hxx : x ⬝ᵥ x = (maxDeg G : ℝ) * ((maxDeg G : ℝ) + 1) := by
    simp only [dotProduct]
    have h1 : ∀ v : V, x v * x v =
        (if v = c then (maxDeg G : ℝ) ^ 2 else 0) + (if v ∈ N then 1 else 0) := by
      intro v
      by_cases hvc : v = c
      · subst hvc; simp [x, hc_notN]; ring
      · by_cases hvN : v ∈ N <;> simp [x, hvc, hvN]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hN_card]
    ring
  have hxLx : (maxDeg G : ℝ) * ((maxDeg G : ℝ) + 1) ^ 2 ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
    have hquad := G.lapMatrix_toLinearMap₂' ℝ x
    rw [Matrix.toLinearMap₂'_apply'] at hquad
    rw [hquad]
    have hterm_nn : ∀ i j : V, 0 ≤ if G.Adj i j then (x i - x j) ^ 2 else 0 := by
      intro i j; split_ifs <;> positivity
    -- Bound from below by keeping `i = c, j ∈ N` and `i ∈ N, j = c`.
    let S : Finset V := insert c N
    have hsub : ∑ i ∈ S, ∑ j : V, (if G.Adj i j then (x i - x j) ^ 2 else 0) ≤
        ∑ i : V, ∑ j : V, (if G.Adj i j then (x i - x j) ^ 2 else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        Finset.sum_nonneg fun j _ => hterm_nn i j
    rw [Finset.sum_insert hc_notN] at hsub
    have hrow_c : (maxDeg G : ℝ) * ((maxDeg G : ℝ) + 1) ^ 2 ≤
        ∑ j : V, if G.Adj c j then (x c - x j) ^ 2 else 0 := by
      calc (maxDeg G : ℝ) * ((maxDeg G : ℝ) + 1) ^ 2
          = ∑ _j ∈ N, ((maxDeg G : ℝ) + 1) ^ 2 := by rw [Finset.sum_const, hN_card, nsmul_eq_mul]
        _ = ∑ j ∈ N, if G.Adj c j then (x c - x j) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hcj : G.Adj c j := (G.mem_neighborFinset c j).mp hj
            simp only [hcj, ↓reduceIte, x, hcj.ne.symm, hj]
            ring
        _ ≤ ∑ j : V, if G.Adj c j then (x c - x j) ^ 2 else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hterm_nn c j
    have hrows_N : (maxDeg G : ℝ) * ((maxDeg G : ℝ) + 1) ^ 2 ≤
        ∑ i ∈ N, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0 := by
      calc (maxDeg G : ℝ) * ((maxDeg G : ℝ) + 1) ^ 2
          = ∑ _i ∈ N, ((maxDeg G : ℝ) + 1) ^ 2 := by rw [Finset.sum_const, hN_card, nsmul_eq_mul]
        _ = ∑ i ∈ N, if G.Adj i c then (x i - x c) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hic : G.Adj i c := ((G.mem_neighborFinset c i).mp hi).symm
            simp only [hic, ↓reduceIte, x, hic.ne, hi]
            ring
        _ ≤ ∑ i ∈ N, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0 :=
            Finset.sum_le_sum fun i _ =>
              Finset.single_le_sum (fun j _ => hterm_nn i j) (Finset.mem_univ c)
    linarith
  have hray := rayleigh_le_lapMaxEig G (by omega) x
  rw [hxx] at hray
  have hpos : (0 : ℝ) < (maxDeg G : ℝ) * ((maxDeg G : ℝ) + 1) := by
    have : (0 : ℝ) < maxDeg G := by exact_mod_cast hΔ_pos
    positivity
  nlinarith

/-- If `adjRank G ≤ 3` and `G` is connected on `n ≥ 2` vertices, then non-adjacency is transitive
    (complete multipartite), and hence `n ≤ μ`. -/
theorem order_le_lapMaxEig_of_adjRank_le_three
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) (hr3 : adjRank G ≤ 3) :
    (Fintype.card V : ℝ) ≤ lapMaxEig G := by
  -- Step 1: Non-adjacency is transitive (`¬G.Adj a b → ¬G.Adj b c → ¬G.Adj a c`).
  have htrans : ∀ a b c : V, ¬G.Adj a b → ¬G.Adj b c → ¬G.Adj a c := by
    intro a b c hab hbc hac
    -- Consider any walk from `b` to `a`, and find the first vertex adjacent to `a` or `c`.
    obtain ⟨p⟩ := hconn b a
    let P : ℕ → Prop := fun k => k ≤ p.length ∧ (G.Adj (p.getVert k) a ∨ G.Adj (p.getVert k) c)
    have hexP : ∃ k, P k := ⟨p.length, le_refl _, Or.inr (by rw [p.getVert_length]; exact hac)⟩
    classical
    let j : ℕ := Nat.find hexP
    have hj_spec : P j := Nat.find_spec hexP
    have hj_min : ∀ k < j, ¬P k := fun k hk => Nat.find_min hexP hk
    have hj_pos : 0 < j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      rw [hj0] at hj_spec
      simp only [P, SimpleGraph.Walk.getVert_zero] at hj_spec
      rcases hj_spec.2 with h1 | h2
      · exact hab h1.symm
      · exact hbc h2
    let u : V := p.getVert (j - 1)
    let v : V := p.getVert j
    have huv : G.Adj u v := by
      have hj1 : j - 1 < p.length := by have := hj_spec.1; omega
      have hsucc : j - 1 + 1 = j := by omega
      simpa only [u, v, hsucc] using p.adj_getVert_succ hj1
    have hu_nadj_a : ¬G.Adj u a := by
      intro h; exact hj_min (j - 1) (by omega) ⟨by have := hj_spec.1; omega, Or.inl h⟩
    have hu_nadj_c : ¬G.Adj u c := by
      intro h; exact hj_min (j - 1) (by omega) ⟨by have := hj_spec.1; omega, Or.inr h⟩
    -- Notice `v ≠ a` and `v ≠ c` (otherwise `u ~ v` would be adjacent to `a` or `c`!).
    have hva : v ≠ a := fun h => hu_nadj_a (h ▸ huv)
    have hvc : v ≠ c := fun h => hu_nadj_c (h ▸ huv)
    -- Build the 4×4 submatrix on `(u, v, a, c)` (or `(u, v, c, a)` if `v ~ c ∧ ¬v ~ a`).
    have hdet4_contrad : ∀ x0 x1 x2 x3 : V,
        G.Adj x0 x1 → ¬G.Adj x0 x2 → ¬G.Adj x0 x3 → G.Adj x2 x3 → G.Adj x1 x2 → False := by
      intro x0 x1 x2 x3 h01 hn02 hn03 h23 h12
      let f : Fin 4 → V := fun i =>
        match i.val with
        | 0 => x0
        | 1 => x1
        | 2 => x2
        | _ => x3
      let M : Matrix (Fin 4) (Fin 4) ℝ := (G.adjMatrix ℝ).submatrix f f
      have hf0 : f 0 = x0 := rfl
      have hf1 : f 1 = x1 := rfl
      have hf2 : f 2 = x2 := rfl
      have hf3 : f 3 = x3 := rfl
      have hdet : M.det ≠ 0 := by
        -- Compute `M.det` explicitly via `Matrix.det_succ_row_zero` or `det_fin_three`.
        -- Row 0 has a SINGLE nonzero entry `M 0 1 = 1`!
        have hM00 : M 0 0 = 0 := by simp [M, hf0, SimpleGraph.adjMatrix_apply]
        have hM01 : M 0 1 = 1 := by simp [M, hf0, hf1, SimpleGraph.adjMatrix_apply, h01]
        have hM02 : M 0 2 = 0 := by simp [M, hf0, hf2, SimpleGraph.adjMatrix_apply, hn02]
        have hM03 : M 0 3 = 0 := by simp [M, hf0, hf3, SimpleGraph.adjMatrix_apply, hn03]
        have hM10 : M 1 0 = 1 := by simp [M, hf1, hf0, SimpleGraph.adjMatrix_apply, h01.symm]
        have hM20 : M 2 0 = 0 := by
          have : ¬G.Adj x2 x0 := fun h => hn02 h.symm
          simp [M, hf2, hf0, SimpleGraph.adjMatrix_apply, this]
        have hM30 : M 3 0 = 0 := by
          have : ¬G.Adj x3 x0 := fun h => hn03 h.symm
          simp [M, hf3, hf0, SimpleGraph.adjMatrix_apply, this]
        have hM22 : M 2 2 = 0 := by simp [M, hf2, SimpleGraph.adjMatrix_apply]
        have hM23 : M 2 3 = 1 := by simp [M, hf2, hf3, SimpleGraph.adjMatrix_apply, h23]
        have hM32 : M 3 2 = 1 := by simp [M, hf3, hf2, SimpleGraph.adjMatrix_apply, h23.symm]
        have hM33 : M 3 3 = 0 := by simp [M, hf3, SimpleGraph.adjMatrix_apply]
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
        simp only [hM00, hM01, hM02, hM03, zero_mul, mul_zero, add_zero, zero_add,
          Fin.val_one, pow_one, neg_one_mul]
        rw [Matrix.det_fin_three]
        have hs0 : (1 : Fin 4).succAbove 0 = 0 := by decide
        have hs1 : (1 : Fin 4).succAbove 1 = 2 := by decide
        have hs2 : (1 : Fin 4).succAbove 2 = 3 := by decide
        have h2s : (2 : Fin 3).succ = 3 := by decide
        simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h2s,
          hs0, hs1, hs2, hM10, hM20, hM30, hM22, hM23, hM32, hM33]
        norm_num
      have hMr : M.rank = 4 := by rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
      have hle : 4 ≤ adjRank G := by
        rw [← hMr]; exact Matrix.rank_submatrix_le (G.adjMatrix ℝ) f f
      omega
    rcases hj_spec.2 with hva_adj | hvc_adj
    · exact hdet4_contrad u v a c huv hu_nadj_a hu_nadj_c hac hva_adj
    · exact hdet4_contrad u v c a huv hu_nadj_c hu_nadj_a hac.symm hvc_adj
  -- Step 2: Take the non-adjacency class `C` of one endpoint `u` of an edge `u ~ v`.
  -- Every vertex in `C` is adjacent to every vertex in `V \ C`.
  obtain ⟨u, v, huv⟩ := exists_adj_of_connected G hconn hn
  let C : Finset V := Finset.univ.filter fun w => ¬G.Adj u w
  let D : Finset V := Finset.univ.filter fun w => G.Adj u w
  have hdisj : Disjoint C D := by
    rw [Finset.disjoint_left]
    intro w hwC hwD
    exact (Finset.mem_filter.mp hwC).2 (Finset.mem_filter.mp hwD).2
  have hunion : C ∪ D = Finset.univ := by
    ext w
    simp only [C, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hcard_sum : C.card + D.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hC_pos : 0 < C.card := Finset.card_pos.mpr ⟨u, by simp [C]⟩
  have hD_pos : 0 < D.card := Finset.card_pos.mpr ⟨v, by simp [D, huv]⟩
  have hCD_adj : ∀ x ∈ C, ∀ y ∈ D, G.Adj x y := by
    intro x hx y hy
    have hux : ¬G.Adj u x := (Finset.mem_filter.mp hx).2
    have huy : G.Adj u y := (Finset.mem_filter.mp hy).2
    by_contra hnxy
    exact htrans u x y hux hnxy huy
  -- Test vector `x`: `D.card` on `C`, `-C.card` on `D`.
  let x : V → ℝ := fun w => if w ∈ C then (D.card : ℝ) else -(C.card : ℝ)
  have hxx : x ⬝ᵥ x = (C.card : ℝ) * (D.card : ℝ) * (Fintype.card V : ℝ) := by
    simp only [dotProduct]
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ w ∈ C, x w * x w = (C.card : ℝ) * (D.card : ℝ) ^ 2 := by
      have hconst : ∀ w ∈ C, x w * x w = (D.card : ℝ) ^ 2 := fun w hw => by simp [x, hw, sq]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ w ∈ D, x w * x w = (D.card : ℝ) * (C.card : ℝ) ^ 2 := by
      have hconst : ∀ w ∈ D, x w * x w = (C.card : ℝ) ^ 2 := fun w hw => by
        have hwC : w ∉ C := Finset.disjoint_right.mp hdisj hw
        simp [x, hwC, sq]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2]
    have hn_eq : (Fintype.card V : ℝ) = (C.card : ℝ) + (D.card : ℝ) := by exact_mod_cast hcard_sum.symm
    rw [hn_eq]; ring
  have hxLx : (C.card : ℝ) * (D.card : ℝ) * (Fintype.card V : ℝ) ^ 2 ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
    have hquad := G.lapMatrix_toLinearMap₂' ℝ x
    rw [Matrix.toLinearMap₂'_apply'] at hquad
    rw [hquad]
    have hterm_nn : ∀ i j : V, 0 ≤ if G.Adj i j then (x i - x j) ^ 2 else 0 := by
      intro i j; split_ifs <;> positivity
    have houter : (∑ i : V, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0) =
        (∑ i ∈ C, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0) +
        (∑ i ∈ D, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0) := by
      conv_lhs => arg 1; rw [← hunion]
      exact Finset.sum_union hdisj
    rw [houter]
    have hCD : (C.card : ℝ) * (D.card : ℝ) * (Fintype.card V : ℝ) ^ 2 ≤
        ∑ i ∈ C, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0 := by
      calc (C.card : ℝ) * (D.card : ℝ) * (Fintype.card V : ℝ) ^ 2
          = ∑ _i ∈ C, ∑ _j ∈ D, (Fintype.card V : ℝ) ^ 2 := by
              simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ = ∑ i ∈ C, ∑ j ∈ D, if G.Adj i j then (x i - x j) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
            have hij := hCD_adj i hi j hj
            have hjC : j ∉ C := Finset.disjoint_right.mp hdisj hj
            have hn_eq : (Fintype.card V : ℝ) = (C.card : ℝ) + (D.card : ℝ) := by
              exact_mod_cast hcard_sum.symm
            simp only [hij, ↓reduceIte, x, hi, hjC, hn_eq]
            ring
        _ ≤ ∑ i ∈ C, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0 :=
            Finset.sum_le_sum fun i _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hterm_nn i j
    have hDC : (C.card : ℝ) * (D.card : ℝ) * (Fintype.card V : ℝ) ^ 2 ≤
        ∑ i ∈ D, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0 := by
      calc (C.card : ℝ) * (D.card : ℝ) * (Fintype.card V : ℝ) ^ 2
          = ∑ _i ∈ D, ∑ _j ∈ C, (Fintype.card V : ℝ) ^ 2 := by
              simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ = ∑ i ∈ D, ∑ j ∈ C, if G.Adj i j then (x i - x j) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
            have hij := (hCD_adj j hj i hi).symm
            have hiC : i ∉ C := Finset.disjoint_right.mp hdisj hi
            have hn_eq : (Fintype.card V : ℝ) = (C.card : ℝ) + (D.card : ℝ) := by
              exact_mod_cast hcard_sum.symm
            simp only [hij, ↓reduceIte, x, hiC, hj, hn_eq]
            ring
        _ ≤ ∑ i ∈ D, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0 :=
            Finset.sum_le_sum fun i _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hterm_nn i j
    linarith
  have hray := rayleigh_le_lapMaxEig G (by omega) x
  rw [hxx] at hray
  have hpos : (0 : ℝ) < (C.card : ℝ) * (D.card : ℝ) * (Fintype.card V : ℝ) := by
    have h1 : (0 : ℝ) < C.card := by exact_mod_cast hC_pos
    have h2 : (0 : ℝ) < D.card := by exact_mod_cast hD_pos
    have h3 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
    positivity
  nlinarith

end LaplacianStructure

section ControlsRows11To18

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Shared master lemma for Controls Rows 11 & 12: `T / 2 ≤ ρ ^ r`. -/
theorem half_lapTrace_le_spectralRadius_rpow_adjRank
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    lapTrace G / 2 ≤ (spectralRadius G) ^ (adjRank G : ℝ) := by
  have hT_le := lapTrace_le_rank_mul_sq_spectralRadius G
  have hρ1 := one_le_spectralRadius G hconn hn
  have hρ_pos : 0 < spectralRadius G := by linarith
  have hr2 := adjRank_ge_two G hconn hn
  rw [Real.rpow_natCast]
  -- Show `(r / 2) ≤ ρ ^ (r - 2)`, then multiply by `ρ^2`.
  have hfac : (adjRank G : ℝ) / 2 ≤ (spectralRadius G) ^ (adjRank G - 2) := by
    by_cases hr_eq2 : adjRank G = 2
    · rw [hr_eq2]; norm_num
    · by_cases hr_eq3 : adjRank G = 3
      · have hρ2 : 2 ≤ spectralRadius G :=
          two_le_spectralRadius_of_odd_adjRank G hconn (by rw [hr_eq3]; exact ⟨1, rfl⟩)
        rw [hr_eq3]; push_cast; norm_num; linarith
      · have hr4 : 4 ≤ adjRank G := by omega
        have hn4 : 4 ≤ Fintype.card V := by
          have : adjRank G ≤ Fintype.card V := Matrix.rank_le_card_width (G.adjMatrix ℝ)
          omega
        have hρ_ge := spectralRadius_ge_144_div_89 G hconn hn4
        have hρsq2 : (2 : ℝ) ≤ (spectralRadius G) ^ 2 := by nlinarith
        have hnat : (adjRank G : ℝ) ^ 2 ≤ (2 : ℝ) ^ (adjRank G) := by
          exact_mod_cast nat_sq_le_two_pow hr4
        have h2pow : (2 : ℝ) ^ (adjRank G) = 4 * (2 : ℝ) ^ (adjRank G - 2) := by
          have : adjRank G = 2 + (adjRank G - 2) := by omega
          conv_lhs => rw [this, pow_add]
          norm_num
        have hsq_le : ((adjRank G : ℝ) / 2) ^ 2 ≤ ((spectralRadius G) ^ (adjRank G - 2)) ^ 2 := by
          rw [← pow_mul, mul_comm (adjRank G - 2) 2, pow_mul]
          have h1 : ((adjRank G : ℝ) / 2) ^ 2 ≤ (2 : ℝ) ^ (adjRank G - 2) := by linarith
          exact le_trans h1 (pow_le_pow_left₀ (by norm_num) hρsq2 _)
        have h1 := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (pow_nonneg hρ_pos.le _)] at h1
  have hpow_split : (spectralRadius G) ^ (adjRank G - 2) * (spectralRadius G) ^ 2 =
      (spectralRadius G) ^ (adjRank G) := by
    rw [← pow_add, Nat.sub_add_cancel hr2]
  calc lapTrace G / 2
      ≤ ((adjRank G : ℝ) / 2) * (spectralRadius G) ^ 2 := by linarith
    _ ≤ (spectralRadius G) ^ (adjRank G - 2) * (spectralRadius G) ^ 2 :=
        mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
    _ = (spectralRadius G) ^ (adjRank G) := hpow_split

/-- **Control Row 11 (`18224`)**: `n - 1 ≤ ρ ^ r`. -/
theorem corpus_18224 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) - 1 ≤ (spectralRadius G) ^ (adjRank G : ℝ) := by
  have hconn_T := lapTrace_ge_two_mul_order_sub_one G hconn
  linarith [half_lapTrace_le_spectralRadius_rpow_adjRank G hconn hn]

/-- **Control Row 12 (`127429`)**: `ν ≤ ρ ^ r`. -/
theorem corpus_127429 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    lapSecondEig G ≤ (spectralRadius G) ^ (adjRank G : ℝ) := by
  have h2ν := two_mul_lapSecondEig_le_lapTrace G hn
  linarith [half_lapTrace_le_spectralRadius_rpow_adjRank G hconn hn]

/-- Scalar helper: for all `z ≥ 0`, `z ^ 2 / 2 ≤ 3 ^ (z - 1)`. -/
private lemma sq_div_two_le_three_rpow_sub_one {z : ℝ} (hz : 0 ≤ z) :
    z ^ 2 / 2 ≤ (3 : ℝ) ^ (z - 1) := by
  have hlog3 : (1.0986 : ℝ) < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
  have he1 : (2.7182 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_eq : (3 : ℝ) ^ (z - 1) = (Real.exp (Real.log 3 * z / 2)) ^ 2 / 3 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), ← Real.exp_natCast_mul]
    have h1 : Real.log 3 * (z - 1) = (2 : ℕ) * (Real.log 3 * z / 2) - Real.log 3 := by
      push_cast; ring
    rw [h1, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  rw [hexp_eq]
  have hexp_half := Real.exp_one_mul_le_exp (x := Real.log 3 * z / 2)
  have hsq : (Real.exp 1 * (Real.log 3 * z / 2)) ^ 2 ≤ (Real.exp (Real.log 3 * z / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hexp_half 2
  have hprod : (2.98 : ℝ) < Real.exp 1 * Real.log 3 := by nlinarith
  have hprod2 : (8.8 : ℝ) < (Real.exp 1 * Real.log 3) ^ 2 := by nlinarith
  have hid : (Real.exp 1 * (Real.log 3 * z / 2)) ^ 2 =
      ((Real.exp 1 * Real.log 3) ^ 2 / 4) * z ^ 2 := by ring
  rw [hid] at hsq
  have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
  nlinarith

/-- Scalar helper: for all `z ≥ 0`, `z ^ 2 / 2 ≤ 2 ^ z`. -/
private lemma sq_div_two_le_two_rpow {z : ℝ} (hz : 0 ≤ z) :
    z ^ 2 / 2 ≤ (2 : ℝ) ^ z := by
  have hlog2 : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have he1 : (2.7182 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_eq : (2 : ℝ) ^ z = (Real.exp (Real.log 2 * z / 2)) ^ 2 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_natCast_mul]
    congr 1; push_cast; ring
  rw [hexp_eq]
  have hexp_half := Real.exp_one_mul_le_exp (x := Real.log 2 * z / 2)
  have hsq : (Real.exp 1 * (Real.log 2 * z / 2)) ^ 2 ≤ (Real.exp (Real.log 2 * z / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hexp_half 2
  have hprod : (1.883 : ℝ) < Real.exp 1 * Real.log 2 := by nlinarith
  have hprod2 : (3.54 : ℝ) < (Real.exp 1 * Real.log 2) ^ 2 := by nlinarith
  have hid : (Real.exp 1 * (Real.log 2 * z / 2)) ^ 2 =
      ((Real.exp 1 * Real.log 2) ^ 2 / 4) * z ^ 2 := by ring
  rw [hid] at hsq
  have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
  nlinarith

/-- **Control Row 13 (`127243`)**: `ν ≤ r ^ ρ`. -/
theorem corpus_127243 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    lapSecondEig G ≤ (adjRank G : ℝ) ^ spectralRadius G := by
  have hρ1 := one_le_spectralRadius G hconn hn
  have hρ_pos : 0 < spectralRadius G := by linarith
  have hr2 := adjRank_ge_two G hconn hn
  by_cases hr3 : 3 ≤ adjRank G
  · have hr3' : (3 : ℝ) ≤ adjRank G := by exact_mod_cast hr3
    have hr_pos : (0 : ℝ) < adjRank G := by linarith
    have h2ν := two_mul_lapSecondEig_le_lapTrace G hn
    have hT_le := lapTrace_le_rank_mul_sq_spectralRadius G
    have h3pow := sq_div_two_le_three_rpow_sub_one hρ_pos.le
    calc lapSecondEig G
        ≤ lapTrace G / 2 := by linarith
      _ ≤ (adjRank G : ℝ) * ((spectralRadius G) ^ 2 / 2) := by linarith
      _ ≤ (adjRank G : ℝ) * (3 : ℝ) ^ (spectralRadius G - 1) :=
          mul_le_mul_of_nonneg_left h3pow hr_pos.le
      _ ≤ (adjRank G : ℝ) * (adjRank G : ℝ) ^ (spectralRadius G - 1) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by norm_num) hr3' (by linarith)) hr_pos.le
      _ = (adjRank G : ℝ) ^ (1 : ℝ) * (adjRank G : ℝ) ^ (spectralRadius G - 1) := by
          rw [Real.rpow_one]
      _ = (adjRank G : ℝ) ^ (1 + (spectralRadius G - 1)) := (Real.rpow_add hr_pos _ _).symm
      _ = (adjRank G : ℝ) ^ spectralRadius G := by ring_nf
  · -- `r = 2`: complete bipartite `K_{p, q}`.
    have hr_eq2 : adjRank G = 2 := by omega
    obtain ⟨P0, Q0, hdisj0, hunion0, hP0_ne, hQ0_ne, hadj0⟩ :=
      complete_bipartite_of_adjRank_two G hconn hn hr_eq2
    -- WLOG `P.card ≤ Q.card`.
    suffices hkpq : ∀ P Q : Finset V, Disjoint P Q → P ∪ Q = Finset.univ →
        P.Nonempty → Q.Nonempty → P.card ≤ Q.card →
        (∀ x y : V, G.Adj x y ↔ (x ∈ P ∧ y ∈ Q) ∨ (x ∈ Q ∧ y ∈ P)) →
        lapSecondEig G ≤ (2 : ℝ) ^ spectralRadius G by
      rw [hr_eq2]; push_cast
      by_cases hle : P0.card ≤ Q0.card
      · exact hkpq P0 Q0 hdisj0 hunion0 hP0_ne hQ0_ne hle hadj0
      · exact hkpq Q0 P0 hdisj0.symm (by rw [Finset.union_comm, hunion0]) hQ0_ne hP0_ne
          (by omega) (fun x y => by rw [hadj0 x y]; tauto)
    intro P Q hdisj hunion hP_ne hQ_ne hPQ_le hadj
    set p : ℕ := P.card
    set q : ℕ := Q.card
    have hp_pos : 0 < p := Finset.card_pos.mpr hP_ne
    have hq_pos : 0 < q := Finset.card_pos.mpr hQ_ne
    -- Define the Fiedler-complement eigenvector `w`: `q` on `P`, `-p` on `Q`.
    let w : V → ℝ := fun i => if i ∈ P then (q : ℝ) else -(p : ℝ)
    -- Compute `y ⬝ᵥ (L *ᵥ y)` for any `y` with `y ⬝ᵥ w = 0`.
    have hquad_kpq : ∀ y : V → ℝ,
        y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) =
          (q : ℝ) * (∑ i ∈ P, y i ^ 2) + (p : ℝ) * (∑ j ∈ Q, y j ^ 2) -
          2 * (∑ i ∈ P, y i) * (∑ j ∈ Q, y j) := by
      intro y
      have hq0 := G.lapMatrix_toLinearMap₂' ℝ y
      rw [Matrix.toLinearMap₂'_apply'] at hq0
      rw [hq0]
      have hsplit :
          ∑ i : V, ∑ j : V, (if G.Adj i j then (y i - y j) ^ 2 else 0) =
            (∑ i ∈ P, ∑ j ∈ Q, (y i - y j) ^ 2) + (∑ i ∈ Q, ∑ j ∈ P, (y i - y j) ^ 2) := by
        rw [← hunion, Finset.sum_union hdisj]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.sum_union hdisj]
          have hPP : ∑ j ∈ P, (if G.Adj i j then (y i - y j) ^ 2 else 0) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hnot : ¬G.Adj i j := by
              rw [hadj]; rintro (⟨_, hjQ⟩ | ⟨hiQ, _⟩)
              · exact Finset.disjoint_left.mp hdisj hj hjQ
              · exact Finset.disjoint_left.mp hdisj hi hiQ
            simp [hnot]
          have hPQ : ∑ j ∈ Q, (if G.Adj i j then (y i - y j) ^ 2 else 0) =
              ∑ j ∈ Q, (y i - y j) ^ 2 :=
            Finset.sum_congr rfl fun j hj => by simp [(hadj i j).mpr (Or.inl ⟨hi, hj⟩)]
          rw [hPP, zero_add, hPQ]
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.sum_union hdisj]
          have hQQ : ∑ j ∈ Q, (if G.Adj i j then (y i - y j) ^ 2 else 0) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hnot : ¬G.Adj i j := by
              rw [hadj]; rintro (⟨hiP, _⟩ | ⟨_, hjP⟩)
              · exact Finset.disjoint_right.mp hdisj hi hiP
              · exact Finset.disjoint_right.mp hdisj hj hjP
            simp [hnot]
          have hQP : ∑ j ∈ P, (if G.Adj i j then (y i - y j) ^ 2 else 0) =
              ∑ j ∈ P, (y i - y j) ^ 2 :=
            Finset.sum_congr rfl fun j hj => by simp [(hadj i j).mpr (Or.inr ⟨hi, hj⟩)]
          rw [hQQ, add_zero, hQP]
      have hsymm_sum : (∑ i ∈ Q, ∑ j ∈ P, (y i - y j) ^ 2) =
          ∑ i ∈ P, ∑ j ∈ Q, (y i - y j) ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit, hsymm_sum]
      have hexpand : ∑ i ∈ P, ∑ j ∈ Q, (y i - y j) ^ 2 =
          (q : ℝ) * (∑ i ∈ P, y i ^ 2) + (p : ℝ) * (∑ j ∈ Q, y j ^ 2) -
          2 * (∑ i ∈ P, y i) * (∑ j ∈ Q, y j) := by
        have h1 : ∀ i ∈ P, ∑ j ∈ Q, (y i - y j) ^ 2 =
            (q : ℝ) * y i ^ 2 - 2 * y i * (∑ j ∈ Q, y j) + ∑ j ∈ Q, y j ^ 2 := by
          intro i _
          have hsub : ∀ j ∈ Q, (y i - y j) ^ 2 = y i ^ 2 - (2 * y i) * y j + y j ^ 2 :=
            fun j _ => by ring
          rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
        have : ∑ i ∈ P, 2 * y i = 2 * ∑ i ∈ P, y i := (Finset.mul_sum P y 2).symm
        rw [this]; ring
      linarith
    have hyw_eq : ∀ y : V → ℝ, y ⬝ᵥ w = (q : ℝ) * (∑ i ∈ P, y i) - (p : ℝ) * (∑ j ∈ Q, y j) := by
      intro y
      simp only [dotProduct]
      rw [← hunion, Finset.sum_union hdisj]
      have h1 : ∑ i ∈ P, y i * w i = (q : ℝ) * ∑ i ∈ P, y i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => by simp [w, hi]; ring
      have h2 : ∑ j ∈ Q, y j * w j = -((p : ℝ) * ∑ j ∈ Q, y j) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => by
          have hjP : j ∉ P := Finset.disjoint_right.mp hdisj hj
          simp [w, hjP]; ring
      linarith
    have hyy_eq : ∀ y : V → ℝ, y ⬝ᵥ y = (∑ i ∈ P, y i ^ 2) + (∑ j ∈ Q, y j ^ 2) := by
      intro y
      simp only [dotProduct]
      rw [← hunion, Finset.sum_union hdisj]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    by_cases hp1 : p = 1
    · -- Star `K_{1, q}`: `ν ≤ 1 ≤ 2 ^ ρ`.
      have hν1 : lapSecondEig G ≤ 1 := by
        rw [lapSecondEig_eq_eigenvalues₀ G (by omega)]
        refine hermitian_eigenvalues₀_one_le_of_orthog (G.isHermitian_lapMatrix ℝ) (by omega) w ?_
        intro y hyw
        obtain ⟨u0, hPu0⟩ := Finset.card_eq_one.mp hp1
        rw [hyw_eq, hPu0, Finset.sum_singleton, hp1] at hyw
        rw [hquad_kpq, hyy_eq, hPu0, Finset.sum_singleton, Finset.sum_singleton, hp1]
        push_cast at hyw ⊢
        have hSQ : ∑ j ∈ Q, y j = (q : ℝ) * y u0 := by linarith
        rw [hSQ]
        have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
        nlinarith [sq_nonneg (y u0)]
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ spectralRadius G := Real.one_le_rpow (by norm_num) hρ_pos.le
      linarith
    · -- `2 ≤ p ≤ q`: `ν ≤ q ≤ p * q / 2 ≤ ρ^2 / 2 ≤ 2 ^ ρ`.
      have hp2 : 2 ≤ p := by omega
      have hνq : lapSecondEig G ≤ (q : ℝ) := by
        rw [lapSecondEig_eq_eigenvalues₀ G (by omega)]
        refine hermitian_eigenvalues₀_one_le_of_orthog (G.isHermitian_lapMatrix ℝ) (by omega) w ?_
        intro y hyw
        rw [hyw_eq] at hyw
        rw [hquad_kpq, hyy_eq]
        have hp_pos' : (0 : ℝ) < p := by exact_mod_cast hp_pos
        have hq_pos' : (0 : ℝ) < q := by exact_mod_cast hq_pos
        have hprod_nn : 0 ≤ (∑ i ∈ P, y i) * (∑ j ∈ Q, y j) := by
          have h1 : (p : ℝ) * (∑ j ∈ Q, y j) = (q : ℝ) * (∑ i ∈ P, y i) := by linarith
          have h2 : (p : ℝ) * ((∑ i ∈ P, y i) * (∑ j ∈ Q, y j)) =
              (q : ℝ) * (∑ i ∈ P, y i) ^ 2 := by linear_combination (∑ i ∈ P, y i) * h1
          nlinarith [sq_nonneg (∑ i ∈ P, y i)]
        have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hPQ_le
        have hsumQ_nn : 0 ≤ ∑ j ∈ Q, y j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
      -- Lower bound `ρ^2 ≥ p * q` using test vector `√q` on `P`, `√p` on `Q`.
      have hpq_le_ρ2 : (p : ℝ) * (q : ℝ) ≤ (spectralRadius G) ^ 2 := by
        let v : V → ℝ := fun i => if i ∈ P then Real.sqrt (q : ℝ) else Real.sqrt (p : ℝ)
        have hvv : v ⬝ᵥ v = 2 * (p : ℝ) * (q : ℝ) := by
          simp only [dotProduct]
          rw [← hunion, Finset.sum_union hdisj]
          have h1 : ∑ i ∈ P, v i * v i = (p : ℝ) * (q : ℝ) := by
            have hc : ∀ i ∈ P, v i * v i = (q : ℝ) := fun i hi => by
              simp [v, hi, Real.mul_self_sqrt (Nat.cast_nonneg q)]
            rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
          have h2 : ∑ j ∈ Q, v j * v j = (q : ℝ) * (p : ℝ) := by
            have hc : ∀ j ∈ Q, v j * v j = (p : ℝ) := fun j hj => by
              have hjP : j ∉ P := Finset.disjoint_right.mp hdisj hj
              simp [v, hjP, Real.mul_self_sqrt (Nat.cast_nonneg p)]
            rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
          linarith
        have hvAv : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = 2 * (p : ℝ) * (q : ℝ) * Real.sqrt ((p : ℝ) * (q : ℝ)) := by
          simp only [dotProduct, mulVec, SimpleGraph.adjMatrix_apply]
          have houter : (∑ i : V, v i * ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * v j) =
              (∑ i ∈ P, v i * ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * v j) +
              (∑ i ∈ Q, v i * ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * v j) := by
            conv_lhs => arg 1; rw [← hunion]
            exact Finset.sum_union hdisj
          rw [houter]
          have h1 : ∑ i ∈ P, v i * ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * v j =
              (p : ℝ) * (q : ℝ) * Real.sqrt ((p : ℝ) * (q : ℝ)) := by
            have hinner : ∀ i ∈ P,
                v i * ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * v j =
                (q : ℝ) * Real.sqrt ((p : ℝ) * (q : ℝ)) := by
              intro i hi
              rw [← hunion, Finset.sum_union hdisj]
              have hPP : ∑ j ∈ P, (if G.Adj i j then (1 : ℝ) else 0) * v j = 0 := by
                refine Finset.sum_eq_zero fun j hj => ?_
                have hnot : ¬G.Adj i j := by
                  rw [hadj]; rintro (⟨_, hjQ⟩ | ⟨hiQ, _⟩)
                  · exact Finset.disjoint_left.mp hdisj hj hjQ
                  · exact Finset.disjoint_left.mp hdisj hi hiQ
                simp [hnot]
              have hPQ : ∑ j ∈ Q, (if G.Adj i j then (1 : ℝ) else 0) * v j =
                  (q : ℝ) * Real.sqrt (p : ℝ) := by
                have hc : ∀ j ∈ Q, (if G.Adj i j then (1 : ℝ) else 0) * v j = Real.sqrt (p : ℝ) := by
                  intro j hj
                  have hjP : j ∉ P := Finset.disjoint_right.mp hdisj hj
                  simp [(hadj i j).mpr (Or.inl ⟨hi, hj⟩), v, hjP]
                rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
              rw [hPP, zero_add, hPQ]
              simp only [v, hi, ↓reduceIte]
              rw [Real.sqrt_mul (Nat.cast_nonneg p)]
              ring
            rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]; ring
          have h2 : ∑ i ∈ Q, v i * ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * v j =
              (p : ℝ) * (q : ℝ) * Real.sqrt ((p : ℝ) * (q : ℝ)) := by
            have hinner : ∀ i ∈ Q,
                v i * ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * v j =
                (p : ℝ) * Real.sqrt ((p : ℝ) * (q : ℝ)) := by
              intro i hi
              have hiP : i ∉ P := Finset.disjoint_right.mp hdisj hi
              rw [← hunion, Finset.sum_union hdisj]
              have hQQ : ∑ j ∈ Q, (if G.Adj i j then (1 : ℝ) else 0) * v j = 0 := by
                refine Finset.sum_eq_zero fun j hj => ?_
                have hnot : ¬G.Adj i j := by
                  rw [hadj]; rintro (⟨hiP', _⟩ | ⟨_, hjP⟩)
                  · exact hiP hiP'
                  · exact Finset.disjoint_right.mp hdisj hj hjP
                simp [hnot]
              have hQP : ∑ j ∈ P, (if G.Adj i j then (1 : ℝ) else 0) * v j =
                  (p : ℝ) * Real.sqrt (q : ℝ) := by
                have hc : ∀ j ∈ P, (if G.Adj i j then (1 : ℝ) else 0) * v j = Real.sqrt (q : ℝ) := by
                  intro j hj
                  simp [(hadj i j).mpr (Or.inr ⟨hi, hj⟩), v, hj]
                rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
              rw [hQQ, add_zero, hQP]
              simp only [v, hiP, ↓reduceIte]
              rw [Real.sqrt_mul (Nat.cast_nonneg p)]
              ring
            rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]; ring
          linarith
        have hray := rayleigh_le_spectralRadius G (by omega) v
        rw [hvv, hvAv] at hray
        have h2pq_pos : (0 : ℝ) < 2 * (p : ℝ) * (q : ℝ) := by
          have : (0 : ℝ) < p := by exact_mod_cast hp_pos
          have : (0 : ℝ) < q := by exact_mod_cast hq_pos
          positivity
        have hsqrt_le : Real.sqrt ((p : ℝ) * (q : ℝ)) ≤ spectralRadius G := by nlinarith
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      have hq_le : (q : ℝ) ≤ (spectralRadius G) ^ 2 / 2 := by nlinarith
      exact le_trans (le_trans hνq hq_le) (sq_div_two_le_two_rpow hρ_pos.le)

/-- **Control Row 14 (`634812`)**: `n - 1 ≤ (r + 1) ^ ρ`. -/
theorem corpus_634812 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) - 1 ≤ ((adjRank G : ℝ) + 1) ^ spectralRadius G := by
  have hρ1 := one_le_spectralRadius G hconn hn
  have hρ_pos : 0 < spectralRadius G := by linarith
  have hr2 : (2 : ℝ) ≤ adjRank G := by exact_mod_cast adjRank_ge_two G hconn hn
  have hr1_ge3 : (3 : ℝ) ≤ (adjRank G : ℝ) + 1 := by linarith
  have hr1_pos : (0 : ℝ) < (adjRank G : ℝ) + 1 := by linarith
  have hconn_T := lapTrace_ge_two_mul_order_sub_one G hconn
  have hT_le := lapTrace_le_rank_mul_sq_spectralRadius G
  have h3pow := sq_div_two_le_three_rpow_sub_one hρ_pos.le
  calc (Fintype.card V : ℝ) - 1
      ≤ lapTrace G / 2 := by linarith
    _ ≤ (adjRank G : ℝ) * ((spectralRadius G) ^ 2 / 2) := by linarith
    _ ≤ ((adjRank G : ℝ) + 1) * ((spectralRadius G) ^ 2 / 2) := by nlinarith [sq_nonneg (spectralRadius G)]
    _ ≤ ((adjRank G : ℝ) + 1) * (3 : ℝ) ^ (spectralRadius G - 1) :=
        mul_le_mul_of_nonneg_left h3pow hr1_pos.le
    _ ≤ ((adjRank G : ℝ) + 1) * ((adjRank G : ℝ) + 1) ^ (spectralRadius G - 1) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by norm_num) hr1_ge3 (by linarith)) hr1_pos.le
    _ = ((adjRank G : ℝ) + 1) ^ (1 : ℝ) * ((adjRank G : ℝ) + 1) ^ (spectralRadius G - 1) := by
        rw [Real.rpow_one]
    _ = ((adjRank G : ℝ) + 1) ^ (1 + (spectralRadius G - 1)) := (Real.rpow_add hr1_pos _ _).symm
    _ = ((adjRank G : ℝ) + 1) ^ spectralRadius G := by ring_nf

/-- **Control Row 15 (`636141`)**: `n - 1 ≤ μ ^ √r`. -/
theorem corpus_636141 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) - 1 ≤ (lapMaxEig G) ^ Real.sqrt (adjRank G : ℝ) := by
  have hr2 := adjRank_ge_two G hconn hn
  by_cases hr3 : adjRank G ≤ 3
  · have hμn := order_le_lapMaxEig_of_adjRank_le_three G hconn hn hr3
    have hμ1 : 1 ≤ lapMaxEig G := by
      have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
      linarith
    have hsr1 : 1 ≤ Real.sqrt (adjRank G : ℝ) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (adjRank G : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ adjRank G))
    calc (Fintype.card V : ℝ) - 1
        ≤ lapMaxEig G := by linarith
      _ = (lapMaxEig G) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (lapMaxEig G) ^ Real.sqrt (adjRank G : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hμ1 hsr1
  · have hr4 : 4 ≤ adjRank G := by omega
    have hn4 : 4 ≤ Fintype.card V := by
      have : adjRank G ≤ Fintype.card V := Matrix.rank_le_card_width (G.adjMatrix ℝ)
      omega
    -- `Δ ≥ 2` since `G` is connected on `n ≥ 4` vertices.
    have hΔ2 : 2 ≤ maxDeg G := by
      have h1 := order_le_adjRank_mul_maxDeg G hconn hn
      by_contra hlt
      have hΔ1 : maxDeg G ≤ 1 := by omega
      have hdeg_le1 : ∀ v : V, G.degree v ≤ 1 := fun v =>
        le_trans (Finset.le_sup (f := fun u => G.degree u) (Finset.mem_univ v)) hΔ1
      have hT := lapTrace_ge_two_mul_order_sub_one G hconn
      have hT_sum : lapTrace G ≤ (Fintype.card V : ℝ) := by
        rw [lapTrace_eq_sum_degrees]
        calc ∑ i : V, (G.degree i : ℝ) ≤ ∑ _i : V, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => by exact_mod_cast hdeg_le1 i
          _ = Fintype.card V := by simp
      have hn4' : (4 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn4
      linarith
    have hnrΔ : (Fintype.card V : ℝ) ≤ (adjRank G : ℝ) * (maxDeg G : ℝ) := by
      exact_mod_cast order_le_adjRank_mul_maxDeg G hconn hn
    have hμΔ := maxDeg_add_one_le_lapMaxEig G hconn hn
    set z := Real.sqrt (adjRank G : ℝ)
    have hz2 : 2 ≤ z := by
      calc (2 : ℝ) = Real.sqrt 4 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ z := Real.sqrt_le_sqrt (by exact_mod_cast hr4)
    have hz_sq : z ^ 2 = (adjRank G : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hΔ2' : (2 : ℝ) ≤ maxDeg G := by exact_mod_cast hΔ2
    have hΔ_pos : (0 : ℝ) < maxDeg G := by linarith
    -- Show `z^2 * Δ ≤ (Δ + 1)^z` via `(Δ + 1)^z / Δ = (Δ + 1)^(z - 2) * ((Δ + 1)^2 / Δ) ≥ 3^(z - 2) * (9 / 2) = (1/2) * 3^z ≥ z^2`.
    have h3z : z ^ 2 ≤ (1 / 2 : ℝ) * (3 : ℝ) ^ z := by
      have hlog3 : (1.0986 : ℝ) < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
      have he1 : (2.7182 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hexp_eq : (3 : ℝ) ^ z = (Real.exp (Real.log 3 * z / 2)) ^ 2 := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), ← Real.exp_natCast_mul]
        congr 1; push_cast; ring
      rw [hexp_eq]
      have hexp_half := Real.exp_one_mul_le_exp (x := Real.log 3 * z / 2)
      have hsq := pow_le_pow_left₀ (by positivity) hexp_half 2
      have hprod : (2.98 : ℝ) < Real.exp 1 * Real.log 3 := by nlinarith
      have hprod2 : (8.8 : ℝ) < (Real.exp 1 * Real.log 3) ^ 2 := by nlinarith
      have hid : (Real.exp 1 * (Real.log 3 * z / 2)) ^ 2 =
          ((Real.exp 1 * Real.log 3) ^ 2 / 4) * z ^ 2 := by ring
      rw [hid] at hsq
      have hz2_nn : 0 ≤ z ^ 2 := sq_nonneg z
      nlinarith
    have hΔ_quad : (9 / 2 : ℝ) * (maxDeg G : ℝ) ≤ ((maxDeg G : ℝ) + 1) ^ 2 := by nlinarith
    have hstep : z ^ 2 * (maxDeg G : ℝ) ≤ ((maxDeg G : ℝ) + 1) ^ z := by
      have h3pow : (3 : ℝ) ^ (z - 2) * (9 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℝ) ^ z := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), show (3 : ℝ) ^ (2 : ℝ) = 9 by norm_num]
        ring
      have hmono : (3 : ℝ) ^ (z - 2) ≤ ((maxDeg G : ℝ) + 1) ^ (z - 2) :=
        Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)
      have hsplit : ((maxDeg G : ℝ) + 1) ^ (z - 2) * ((maxDeg G : ℝ) + 1) ^ 2 =
          ((maxDeg G : ℝ) + 1) ^ z := by
        rw [← Real.rpow_natCast ((maxDeg G : ℝ) + 1) 2, ← Real.rpow_add (by linarith)]
        push_cast; ring_nf
      calc z ^ 2 * (maxDeg G : ℝ)
          ≤ ((1 / 2 : ℝ) * (3 : ℝ) ^ z) * (maxDeg G : ℝ) :=
              mul_le_mul_of_nonneg_right h3z hΔ_pos.le
        _ = (3 : ℝ) ^ (z - 2) * ((9 / 2 : ℝ) * (maxDeg G : ℝ)) := by
              rw [← h3pow]; ring
        _ ≤ ((maxDeg G : ℝ) + 1) ^ (z - 2) * ((maxDeg G : ℝ) + 1) ^ 2 :=
              mul_le_mul hmono hΔ_quad (by positivity) (by positivity)
        _ = ((maxDeg G : ℝ) + 1) ^ z := hsplit
    calc (Fintype.card V : ℝ) - 1
        ≤ (Fintype.card V : ℝ) := by linarith
      _ ≤ z ^ 2 * (maxDeg G : ℝ) := by rw [hz_sq]; exact hnrΔ
      _ ≤ ((maxDeg G : ℝ) + 1) ^ z := hstep
      _ ≤ (lapMaxEig G) ^ z := Real.rpow_le_rpow (by linarith) hμΔ (by linarith)

/-- **Control Row 16 (`638684`)**: `n - 1 ≤ μ ^ (r / 2)`. -/
theorem corpus_638684 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) - 1 ≤ (lapMaxEig G) ^ ((adjRank G : ℝ) / 2) := by
  have hr2 := adjRank_ge_two G hconn hn
  by_cases hr3 : adjRank G ≤ 3
  · have hμn := order_le_lapMaxEig_of_adjRank_le_three G hconn hn hr3
    have hμ1 : 1 ≤ lapMaxEig G := by
      have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
      linarith
    have hexp : (1 : ℝ) ≤ (adjRank G : ℝ) / 2 := by
      have : (2 : ℝ) ≤ adjRank G := by exact_mod_cast hr2
      linarith
    calc (Fintype.card V : ℝ) - 1
        ≤ lapMaxEig G := by linarith
      _ = (lapMaxEig G) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (lapMaxEig G) ^ ((adjRank G : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hμ1 hexp
  · have hr4 : 4 ≤ adjRank G := by omega
    have hr4' : (4 : ℝ) ≤ adjRank G := by exact_mod_cast hr4
    have hμ1 : 1 ≤ lapMaxEig G := by
      have h := maxDeg_add_one_le_lapMaxEig G hconn hn
      have : (0 : ℝ) ≤ maxDeg G := Nat.cast_nonneg _
      linarith
    have hexp : Real.sqrt (adjRank G : ℝ) ≤ (adjRank G : ℝ) / 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    exact le_trans (corpus_636141 G hconn hn) (Real.rpow_le_rpow_of_exponent_le hμ1 hexp)

/-- Natural-number helper for Row 17: `(n - 1) ^ 2 ≤ 2 ^ n` for all `n ≥ 2`. -/
private lemma nat_pred_sq_le_two_pow {n : ℕ} (hn : 2 ≤ n) : (n - 1) ^ 2 ≤ 2 ^ n := by
  by_cases hn4 : 4 ≤ n
  · clear hn
    induction n, hn4 using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h1 : k ^ 2 ≤ 2 * (k - 1) ^ 2 := by
        have hk1 : 1 ≤ k := by omega
        have : k = (k - 1) + 1 := by omega
        have hk3 : 3 ≤ k - 1 := by omega
        nlinarith
      calc (k + 1 - 1) ^ 2 = k ^ 2 := by simp
        _ ≤ 2 * (k - 1) ^ 2 := h1
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by ring
  · have : n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl <;> norm_num

/-- Natural-number helper for Row 17: `d ≤ 2 ^ (d - 1)` for all `d ≥ 1`. -/
private lemma nat_le_two_pow_pred {d : ℕ} (hd : 1 ≤ d) : d ≤ 2 ^ (d - 1) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hsub, pow_succ']
    omega

/-- **Control Row 17 (`633353`)**: `n - 1 ≤ r ^ (μ / 2)`. -/
theorem corpus_633353 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) - 1 ≤ (adjRank G : ℝ) ^ (lapMaxEig G / 2) := by
  have hr2 := adjRank_ge_two G hconn hn
  have hr2' : (2 : ℝ) ≤ adjRank G := by exact_mod_cast hr2
  by_cases hr3 : adjRank G ≤ 3
  · have hμn := order_le_lapMaxEig_of_adjRank_le_three G hconn hn hr3
    have hsq : ((Fintype.card V : ℝ) - 1) ^ 2 ≤ (2 : ℝ) ^ (Fintype.card V) := by
      have h1 : ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (Fintype.card V) := by
        exact_mod_cast nat_pred_sq_le_two_pow hn
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one] at h1
      exact h1
    have hle2 : (Fintype.card V : ℝ) - 1 ≤ (2 : ℝ) ^ ((Fintype.card V : ℝ) / 2) := by
      have h1 := Real.sqrt_le_sqrt hsq
      have hn1_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
        have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
        linarith
      rw [Real.sqrt_sq hn1_nn, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
      simpa [div_eq_mul_inv] using h1
    calc (Fintype.card V : ℝ) - 1
        ≤ (2 : ℝ) ^ ((Fintype.card V : ℝ) / 2) := hle2
      _ ≤ (2 : ℝ) ^ (lapMaxEig G / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ (adjRank G : ℝ) ^ (lapMaxEig G / 2) :=
          Real.rpow_le_rpow (by norm_num) hr2' (by linarith [lapMaxEig_nonneg G])
  · have hr4 : 4 ≤ adjRank G := by omega
    have hr4' : (4 : ℝ) ≤ adjRank G := by exact_mod_cast hr4
    have hr_pos : (0 : ℝ) < adjRank G := by linarith
    have hnrΔ : (Fintype.card V : ℝ) ≤ (adjRank G : ℝ) * (maxDeg G : ℝ) := by
      exact_mod_cast order_le_adjRank_mul_maxDeg G hconn hn
    have hμΔ := maxDeg_add_one_le_lapMaxEig G hconn hn
    have hΔ1 : 1 ≤ maxDeg G := by
      obtain ⟨v⟩ := hconn.nonempty
      exact le_trans (degree_pos_of_connected G hconn hn v)
        (Finset.le_sup (f := fun u => G.degree u) (Finset.mem_univ v))
    have hΔ_pow : (maxDeg G : ℝ) ≤ (2 : ℝ) ^ (maxDeg G - 1) := by
      exact_mod_cast nat_le_two_pow_pred hΔ1
    have h2_to_r : (2 : ℝ) ^ (maxDeg G - 1) ≤ (adjRank G : ℝ) ^ (((maxDeg G : ℝ) - 1) / 2) := by
      have hcast : ((maxDeg G - 1 : ℕ) : ℝ) = (maxDeg G : ℝ) - 1 := by
        rw [Nat.cast_sub hΔ1, Nat.cast_one]
      have h4eq : (2 : ℝ) ^ (maxDeg G - 1) = (4 : ℝ) ^ (((maxDeg G : ℝ) - 1) / 2) := by
        rw [← Real.rpow_natCast (2 : ℝ) (maxDeg G - 1), hcast,
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      rw [h4eq]
      have hΔ1_nn : (0 : ℝ) ≤ ((maxDeg G : ℝ) - 1) / 2 := by
        have : (1 : ℝ) ≤ maxDeg G := by exact_mod_cast hΔ1
        linarith
      exact Real.rpow_le_rpow (by norm_num) hr4' hΔ1_nn
    calc (Fintype.card V : ℝ) - 1
        ≤ (Fintype.card V : ℝ) := by linarith
      _ ≤ (adjRank G : ℝ) * (maxDeg G : ℝ) := hnrΔ
      _ ≤ (adjRank G : ℝ) * (adjRank G : ℝ) ^ (((maxDeg G : ℝ) - 1) / 2) :=
          mul_le_mul_of_nonneg_left (le_trans hΔ_pow h2_to_r) hr_pos.le
      _ = (adjRank G : ℝ) ^ (1 : ℝ) * (adjRank G : ℝ) ^ (((maxDeg G : ℝ) - 1) / 2) := by
          rw [Real.rpow_one]
      _ = (adjRank G : ℝ) ^ (1 + ((maxDeg G : ℝ) - 1) / 2) := (Real.rpow_add hr_pos _ _).symm
      _ = (adjRank G : ℝ) ^ (((maxDeg G : ℝ) + 1) / 2) := by ring_nf
      _ ≤ (adjRank G : ℝ) ^ (lapMaxEig G / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-- Natural-number helper for Row 18: `r * 2 ^ r ≤ 3 ^ r` for all `r ≥ 4`. -/
private lemma nat_mul_two_pow_le_three_pow {r : ℕ} (hr : 4 ≤ r) : r * 2 ^ r ≤ 3 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) * 2 ≤ 3 * k := by omega
    calc (k + 1) * 2 ^ (k + 1) = ((k + 1) * 2) * 2 ^ k := by ring
      _ ≤ (3 * k) * 2 ^ k := Nat.mul_le_mul_right _ h1
      _ = 3 * (k * 2 ^ k) := by ring
      _ ≤ 3 * 3 ^ k := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (k + 1) := by ring

/-- **Control Row 18 (`504714`)**: `R ≤ (μ / 2) ^ r`. -/
theorem corpus_504714 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    randicIndex G ≤ (lapMaxEig G / 2) ^ (adjRank G : ℝ) := by
  have hdeg := degree_pos_of_connected G hconn hn
  have h2Rn := two_mul_randicIndex_le_order G hdeg
  have hr2 := adjRank_ge_two G hconn hn
  by_cases hr3 : adjRank G ≤ 3
  · have hμn := order_le_lapMaxEig_of_adjRank_le_three G hconn hn hr3
    have hμhalf : 1 ≤ lapMaxEig G / 2 := by
      have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
      linarith
    have hr1 : (1 : ℝ) ≤ adjRank G := by exact_mod_cast (by omega : 1 ≤ adjRank G)
    calc randicIndex G
        ≤ (Fintype.card V : ℝ) / 2 := by linarith
      _ ≤ lapMaxEig G / 2 := by linarith
      _ = (lapMaxEig G / 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (lapMaxEig G / 2) ^ (adjRank G : ℝ) := Real.rpow_le_rpow_of_exponent_le hμhalf hr1
  · have hr4 : 4 ≤ adjRank G := by omega
    have hn4 : 4 ≤ Fintype.card V := by
      have : adjRank G ≤ Fintype.card V := Matrix.rank_le_card_width (G.adjMatrix ℝ)
      omega
    have hΔ2 : 2 ≤ maxDeg G := by
      by_contra hlt
      have hΔ1 : maxDeg G ≤ 1 := by omega
      have hdeg_le1 : ∀ v : V, G.degree v ≤ 1 := fun v =>
        le_trans (Finset.le_sup (f := fun u => G.degree u) (Finset.mem_univ v)) hΔ1
      have hT := lapTrace_ge_two_mul_order_sub_one G hconn
      have hT_sum : lapTrace G ≤ (Fintype.card V : ℝ) := by
        rw [lapTrace_eq_sum_degrees]
        calc ∑ i : V, (G.degree i : ℝ) ≤ ∑ _i : V, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => by exact_mod_cast hdeg_le1 i
          _ = Fintype.card V := by simp
      have hn4' : (4 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn4
      linarith
    have hΔ2' : (2 : ℝ) ≤ maxDeg G := by exact_mod_cast hΔ2
    have hnrΔ : (Fintype.card V : ℝ) ≤ (adjRank G : ℝ) * (maxDeg G : ℝ) := by
      exact_mod_cast order_le_adjRank_mul_maxDeg G hconn hn
    have hμΔ := maxDeg_add_one_le_lapMaxEig G hconn hn
    rw [Real.rpow_natCast]
    have hbase_le : ((maxDeg G : ℝ) + 1) / 2 ≤ lapMaxEig G / 2 := by linarith
    have hbase_32 : (3 / 2 : ℝ) ≤ ((maxDeg G : ℝ) + 1) / 2 := by linarith
    have hquad : (9 / 8 : ℝ) * (maxDeg G : ℝ) ≤ (((maxDeg G : ℝ) + 1) / 2) ^ 2 := by nlinarith
    have h32_pow : (adjRank G : ℝ) ≤ (3 / 2 : ℝ) ^ (adjRank G) := by
      have hnat : (adjRank G : ℝ) * (2 : ℝ) ^ (adjRank G) ≤ (3 : ℝ) ^ (adjRank G) := by
        exact_mod_cast nat_mul_two_pow_le_three_pow hr4
      rw [div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (adjRank G))]
      exact hnat
    have hsplit : (((maxDeg G : ℝ) + 1) / 2) ^ 2 * (((maxDeg G : ℝ) + 1) / 2) ^ (adjRank G - 2) =
        (((maxDeg G : ℝ) + 1) / 2) ^ (adjRank G) := by
      rw [← pow_add, Nat.add_sub_of_le hr2]
    have h32_split : (9 / 4 : ℝ) * (3 / 2 : ℝ) ^ (adjRank G - 2) = (3 / 2 : ℝ) ^ (adjRank G) := by
      have : (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 := by norm_num
      rw [this, ← pow_add, Nat.add_sub_of_le hr2]
    calc randicIndex G
        ≤ (Fintype.card V : ℝ) / 2 := by linarith
      _ ≤ (adjRank G : ℝ) * (maxDeg G : ℝ) / 2 := by linarith
      _ ≤ (3 / 2 : ℝ) ^ (adjRank G) * ((maxDeg G : ℝ) / 2) := by
          have : (adjRank G : ℝ) * (maxDeg G : ℝ) / 2 = (adjRank G : ℝ) * ((maxDeg G : ℝ) / 2) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right h32_pow (by positivity)
      _ = ((9 / 8 : ℝ) * (maxDeg G : ℝ)) * (3 / 2 : ℝ) ^ (adjRank G - 2) := by
          rw [← h32_split]; ring
      _ ≤ (((maxDeg G : ℝ) + 1) / 2) ^ 2 * (((maxDeg G : ℝ) + 1) / 2) ^ (adjRank G - 2) :=
          mul_le_mul hquad (pow_le_pow_left₀ (by norm_num) hbase_32 _) (by positivity) (by positivity)
      _ = (((maxDeg G : ℝ) + 1) / 2) ^ (adjRank G) := hsplit
      _ ≤ (lapMaxEig G / 2) ^ (adjRank G) :=
          pow_le_pow_left₀ (by linarith) hbase_le (adjRank G)

end ControlsRows11To18

end SpectralGraphs
