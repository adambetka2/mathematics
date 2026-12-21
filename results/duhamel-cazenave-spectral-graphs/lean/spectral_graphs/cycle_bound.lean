import spectral_graphs.defs

open Finset Matrix SimpleGraph

namespace SpectralGraphs

section MatchingFromRank

/-- Any matrix `B : Matrix m n ℝ` of rank `r` has `r` columns indexed by `g : Fin r → n`
    whose span equals the column space of `B` (and which are linearly independent). -/
theorem exists_col_basis_of_rank {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (B : Matrix m n ℝ) :
    ∃ g : Fin B.rank → n,
      LinearIndependent ℝ (fun k : Fin B.rank => Matrix.col B (g k)) ∧
      Submodule.span ℝ (Set.range (fun k : Fin B.rank => Matrix.col B (g k))) =
        LinearMap.range B.mulVecLin := by
  have hspan_all :
      Submodule.span ℝ (Set.range (fun j : n => Matrix.col B j)) = LinearMap.range B.mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      simp
    · rintro _ ⟨x, rfl⟩
      have hmul : B *ᵥ x = ∑ j : n, x j • Matrix.col B j := by
        ext i
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [Matrix.mulVecLin_apply, hmul]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨I, hI_sub, hI_span, hI_indep⟩ :=
    exists_linearIndependent ℝ (Set.range (fun j : n => Matrix.col B j))
  have hI_range : Submodule.span ℝ (Set.range (Subtype.val : I → m → ℝ)) =
      LinearMap.range B.mulVecLin := by
    rw [Subtype.range_coe, hI_span, hspan_all]
  let b : Module.Basis I ℝ (LinearMap.range B.mulVecLin) :=
    (Module.Basis.span hI_indep).map (LinearEquiv.ofEq _ _ hI_range)
  have hI_fin : I.Finite := (Set.finite_range _).subset hI_sub
  let _ : Fintype I := hI_fin.fintype
  have hcard : Fintype.card I = B.rank := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Matrix.finrank_range_mulVecLin] at h1
    exact h1.symm
  let e : Fin B.rank ≃ I := Fintype.equivOfCardEq (by simp [hcard])
  have hpick : ∀ k : Fin B.rank, ∃ j : n, Matrix.col B j = (e k).1 := fun k => hI_sub (e k).2
  choose g hg using hpick
  refine ⟨g, ?_, ?_⟩
  · have heq : (fun k : Fin B.rank => Matrix.col B (g k)) = (fun x : I => x.1) ∘ e :=
      funext fun k => hg k
    rw [heq]
    exact hI_indep.comp e e.injective
  · have hrange : Set.range (fun k : Fin B.rank => Matrix.col B (g k)) = I := by
      ext v
      constructor
      · rintro ⟨k, rfl⟩; dsimp only; rw [hg k]; exact (e k).2
      · intro hv
        refine ⟨e.symm ⟨v, hv⟩, ?_⟩
        dsimp only
        rw [hg, Equiv.apply_symm_apply]
    rw [hrange, ← Subtype.range_coe (s := I), hI_range]

/-- Any matrix `A : Matrix V V ℝ` of rank `r` has an invertible `r × r` submatrix
    `A.submatrix f g` with injective `f, g : Fin r → V`. -/
theorem exists_det_ne_zero_submatrix_of_rank {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) :
    ∃ (f g : Fin A.rank → V),
      Function.Injective f ∧ Function.Injective g ∧ (A.submatrix f g).det ≠ 0 := by
  obtain ⟨g, hg_indep, _⟩ := exists_col_basis_of_rank A
  let B : Matrix V (Fin A.rank) ℝ := A.submatrix id g
  have hB_rank : B.rank = A.rank := by
    have hcols : ∀ k : Fin A.rank, Matrix.col B k = Matrix.col A (g k) := fun k => rfl
    have hinj : Function.Injective B.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
      have hlin : ∑ k : Fin A.rank, x k • Matrix.col A (g k) = 0 := by
        ext i
        have hi := congrFun hx i
        simpa [Matrix.mulVec, dotProduct, B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          mul_comm] using hi
      have hx0 := Fintype.linearIndependent_iff.mp hg_indep x hlin
      ext k; exact hx0 k
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_pi, Fintype.card_fin]
  have hBt_rank : Bᵀ.rank = A.rank := by
    rw [Matrix.rank_transpose, hB_rank]
  obtain ⟨f0, hf0_indep, _⟩ := exists_col_basis_of_rank Bᵀ
  let e : Fin A.rank ≃ Fin Bᵀ.rank := finCongr hBt_rank.symm
  let f : Fin A.rank → V := f0 ∘ e
  have hf_indep : LinearIndependent ℝ (fun k : Fin A.rank => Matrix.col Bᵀ (f k)) :=
    hf0_indep.comp e e.injective
  let M : Matrix (Fin A.rank) (Fin A.rank) ℝ := A.submatrix f g
  have hMdet : M.det ≠ 0 := by
    intro hdet0
    have hMt0 : Mᵀ.det = 0 := by rw [Matrix.det_transpose, hdet0]
    obtain ⟨x, hxne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMt0
    have hlin : ∑ k : Fin A.rank, x k • Matrix.col Bᵀ (f k) = 0 := by
      ext i
      have hi := congrFun hx0 i
      simpa [M, B, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using hi
    have hx_zero := Fintype.linearIndependent_iff.mp hf_indep x hlin
    exact hxne (funext hx_zero)
  have hfinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    apply hMdet
    exact Matrix.det_zero_of_row_eq hne (by ext j; simp [M, hab])
  have hginj : Function.Injective g := by
    intro a b hab
    by_contra hne
    apply hMdet
    exact Matrix.det_zero_of_column_eq hne (fun i => by simp [M, hab])
  exact ⟨f, g, hfinj, hginj, hMdet⟩

/-- From rank `r = adjRank G`, extract `r` directed edges `(u k, v k)` with both
    `u` and `v` injective (a bipartite matching of size `r`). -/
theorem exists_directed_matching_of_adjRank
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (u v : Fin (adjRank G) → V),
      Function.Injective u ∧ Function.Injective v ∧ ∀ k : Fin (adjRank G), G.Adj (u k) (v k) := by
  obtain ⟨f, g, hfinj, hginj, hdet⟩ := exists_det_ne_zero_submatrix_of_rank (G.adjMatrix ℝ)
  let M : Matrix (Fin (adjRank G)) (Fin (adjRank G)) ℝ := (G.adjMatrix ℝ).submatrix f g
  have hMdet : M.det ≠ 0 := hdet
  rw [Matrix.det_apply] at hMdet
  have hex : ∃ σ : Equiv.Perm (Fin (adjRank G)),
      (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin (adjRank G), M (σ k) k ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hMdet
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    exact hall σ
  obtain ⟨σ, hσ⟩ := hex
  have hprod : ∏ k : Fin (adjRank G), M (σ k) k ≠ 0 :=
    right_ne_zero_of_mul hσ
  refine ⟨f ∘ σ, g, hfinj.comp σ.injective, hginj, fun k => ?_⟩
  have hk : M (σ k) k ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hprod k (Finset.mem_univ k)
  by_contra hnadj
  have hnadj' : ¬G.Adj (f (σ k)) (g k) := hnadj
  apply hk
  change G.adjMatrix ℝ (f (σ k)) (g k) = 0
  simp [SimpleGraph.adjMatrix_apply, hnadj']

end MatchingFromRank

section CoreCycleBound

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Exact per-channel square completion (matching `trace.lean`). -/
theorem channel_identity (s w : ℝ) (hs : 0 < s) (hw : 0 < w) :
    1 / w + w / (s * (1 + s)) ^ 2 - 2 / (s * (1 + s)) + (s ^ 2 + 2 * s) * w / (s * (1 + s)) ^ 2 =
      2 / (1 + s) + ((w - s) / s) ^ 2 / w := by
  have hp : 0 < 1 + s := by positivity
  field_simp
  ring

/-- Budget implication (matching `trace.lean`). -/
theorem budget_implication (s R T W k U E : ℝ) (hs : 0 < s) (he : 0 ≤ E)
    (hu : U ≤ T) (hw : W ≤ s ^ 2 * T)
    (h : 2 * k / (1 + s) + E - (s ^ 2 + 2 * s) * U / (s * (1 + s)) ^ 2 ≤
      2 * R + W / (s * (1 + s)) ^ 2 - 2 * T / (s * (1 + s))) :
    k ≤ R * (1 + s) := by
  have hp : 0 < 1 + s := by positivity
  have hc : 0 < s * (1 + s) := by positivity
  have bound : 2 * k / (1 + s) ≤ 2 * R := by
    calc 2 * k / (1 + s)
        ≤ 2 * R + W / (s * (1 + s)) ^ 2 - 2 * T / (s * (1 + s)) +
            (s ^ 2 + 2 * s) * T / (s * (1 + s)) ^ 2 := by
          have h' := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hu (show 0 ≤ s ^ 2 + 2 * s by positivity))
            (sq_nonneg (s * (1 + s)))
          linarith
      _ ≤ 2 * R + (s ^ 2 * T) / (s * (1 + s)) ^ 2 - 2 * T / (s * (1 + s)) +
            (s ^ 2 + 2 * s) * T / (s * (1 + s)) ^ 2 := by
          have h' := div_le_div_of_nonneg_right hw (sq_nonneg (s * (1 + s)))
          linarith
      _ = 2 * R := by field_simp; ring
  linarith [(div_le_iff₀ hp).mp bound]

/-- Directed degree-geometric-mean sum `W = ∑_{i ~ j} √(d_i d_j)`. -/
noncomputable def directedGeomDegSum : ℝ :=
  ∑ i : V, ∑ j : V, if G.Adj i j then Real.sqrt ((G.degree i : ℝ) * G.degree j) else 0

/-- Rayleigh quotient bound `W / T ≤ ρ`, via the vector `x_i = √d_i`. -/
theorem directedGeomDegSum_le_spectralRadius_mul_lapTrace
    (hcard : 0 < Fintype.card V) :
    directedGeomDegSum G ≤ spectralRadius G * lapTrace G := by
  let x : V → ℝ := fun i => Real.sqrt (G.degree i : ℝ)
  have hxx : x ⬝ᵥ x = lapTrace G := by
    rw [lapTrace_eq_sum_degrees]
    simp only [dotProduct, x]
    refine Finset.sum_congr rfl fun i _ => Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hxAx : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = directedGeomDegSum G := by
    simp only [dotProduct, mulVec, directedGeomDegSum, x, SimpleGraph.adjMatrix_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rw [one_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
    · ring
  have hray := rayleigh_le_spectralRadius G hcard x
  rwa [hxx, hxAx] at hray

/-- Stronger scalar rank bound: `r ≤ R * (1 + √(W / T))` for any connected graph of order `n ≥ 2`. -/
theorem adjRank_le_randicIndex_mul_one_add_sqrt_rayleigh
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (adjRank G : ℝ) ≤ randicIndex G * (1 + Real.sqrt (directedGeomDegSum G / lapTrace G)) := by
  have hdeg : ∀ v : V, 0 < G.degree v := degree_pos_of_connected G hconn hn
  set T := lapTrace G
  set W := directedGeomDegSum G
  set R := randicIndex G
  have hT_pos : 0 < T := lapTrace_pos G hconn hn
  have hW_pos : 0 < W := by
    obtain ⟨u, v, huv⟩ := exists_adj_of_connected G hconn hn
    have hterm_nn : ∀ i j : V,
        0 ≤ if G.Adj i j then Real.sqrt ((G.degree i : ℝ) * G.degree j) else 0 := by
      intro i j; split_ifs <;> positivity
    have hpos_uv : 0 < Real.sqrt ((G.degree u : ℝ) * G.degree v) := by
      apply Real.sqrt_pos.mpr
      have h1 : (0 : ℝ) < G.degree u := by exact_mod_cast hdeg u
      have h2 : (0 : ℝ) < G.degree v := by exact_mod_cast hdeg v
      positivity
    calc (0 : ℝ) < Real.sqrt ((G.degree u : ℝ) * G.degree v) := hpos_uv
      _ = (if G.Adj u v then Real.sqrt ((G.degree u : ℝ) * G.degree v) else 0) := by simp [huv]
      _ ≤ ∑ j : V, if G.Adj u j then Real.sqrt ((G.degree u : ℝ) * G.degree j) else 0 :=
            Finset.single_le_sum (fun j _ => hterm_nn u j) (Finset.mem_univ v)
      _ ≤ W := Finset.single_le_sum
            (fun i _ => Finset.sum_nonneg fun j _ => hterm_nn i j) (Finset.mem_univ u)
  set s := Real.sqrt (W / T)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hW_pos hT_pos)
  have hs_sq : s ^ 2 * T = W := by
    rw [Real.sq_sqrt (div_nonneg hW_pos.le hT_pos.le), div_mul_cancel₀ _ hT_pos.ne']
  set c := s * (1 + s)
  have hc_pos : 0 < c := by positivity
  -- Mismatch function `F(w) = (1/√w - √w/c)^2 = 1/w + w/c^2 - 2/c ≥ 0`.
  let w : V → V → ℝ := fun i j => Real.sqrt ((G.degree i : ℝ) * G.degree j)
  let F : V → V → ℝ := fun i j => 1 / w i j + w i j / c ^ 2 - 2 / c
  have hw_pos : ∀ i j : V, 0 < w i j := fun i j => by
    apply Real.sqrt_pos.mpr
    have h1 : (0 : ℝ) < G.degree i := by exact_mod_cast hdeg i
    have h2 : (0 : ℝ) < G.degree j := by exact_mod_cast hdeg j
    positivity
  have hF_nonneg : ∀ i j : V, 0 ≤ F i j := by
    intro i j
    have hw := hw_pos i j
    have hid : F i j = (1 / Real.sqrt (w i j) - Real.sqrt (w i j) / c) ^ 2 := by
      have hsq : Real.sqrt (w i j) ^ 2 = w i j := Real.sq_sqrt hw.le
      have hsp : 0 < Real.sqrt (w i j) := Real.sqrt_pos.mpr hw
      simp only [F]
      field_simp
      rw [hsq]
      ring
    rw [hid]
    exact sq_nonneg _
  -- Global budget identity over all directed edges.
  have hglobal :
      ∑ i : V, ∑ j : V, (if G.Adj i j then F i j else 0) =
        2 * R + W / c ^ 2 - 2 * T / c := by
    have hsplit : ∀ i j : V,
        (if G.Adj i j then F i j else 0) =
          (if G.Adj i j then (w i j)⁻¹ else 0) +
          (if G.Adj i j then w i j else 0) / c ^ 2 -
          (2 / c) * (if G.Adj i j then 1 else 0) := by
      intro i j
      simp only [F]
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
      ← Finset.mul_sum]
    have hR2 : ∑ i : V, ∑ j : V, (if G.Adj i j then (w i j)⁻¹ else 0) = 2 * R := by
      simp only [R, randicIndex, w]; ring
    have hT2 : ∑ i : V, ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) = T := by
      rw [show T = lapTrace G from rfl, lapTrace_eq_sum_degrees]
      refine Finset.sum_congr rfl fun i _ => (G.degree_eq_sum_if_adj i).symm
    rw [hR2, hT2]
    change 2 * R + W / c ^ 2 - 2 / c * T = 2 * R + W / c ^ 2 - 2 * T / c
    ring
  -- Extract the bipartite matching of size `r = adjRank G`.
  obtain ⟨u, v, hu_inj, hv_inj, huv_adj⟩ := exists_directed_matching_of_adjRank G
  let M_edges : Finset (V × V) := Finset.univ.image (fun k : Fin (adjRank G) => (u k, v k))
  have hinj_pair : Function.Injective (fun k : Fin (adjRank G) => (u k, v k)) := by
    intro a b h
    exact hu_inj (congrArg Prod.fst h)
  -- Sum of `F` over the matched edges is at most the global sum.
  have hF_match_le :
      ∑ k : Fin (adjRank G), F (u k) (v k) ≤ 2 * R + W / c ^ 2 - 2 * T / c := by
    rw [← hglobal]
    have hprod_sum :
        ∑ i : V, ∑ j : V, (if G.Adj i j then F i j else 0) =
          ∑ p : V × V, if G.Adj p.1 p.2 then F p.1 p.2 else 0 :=
      (Fintype.sum_prod_type (fun p : V × V => if G.Adj p.1 p.2 then F p.1 p.2 else 0)).symm
    rw [hprod_sum]
    calc ∑ k : Fin (adjRank G), F (u k) (v k)
        = ∑ k : Fin (adjRank G), if G.Adj (u k) (v k) then F (u k) (v k) else 0 := by
            refine Finset.sum_congr rfl fun k _ => by simp [huv_adj k]
      _ = ∑ p ∈ M_edges, if G.Adj p.1 p.2 then F p.1 p.2 else 0 := by
            symm
            exact Finset.sum_image (fun a _ b _ h => hinj_pair h)
      _ ≤ ∑ p : V × V, if G.Adj p.1 p.2 then F p.1 p.2 else 0 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => ?_
            split_ifs
            · exact hF_nonneg p.1 p.2
            · exact le_refl 0
  -- Bound `U := ∑ k, w (u k) (v k) ≤ T` by endpoint AM-GM and injectivity of `u` and `v`.
  let U : ℝ := ∑ k : Fin (adjRank G), w (u k) (v k)
  have hU_le : U ≤ T := by
    have hamgm : ∀ k : Fin (adjRank G),
        w (u k) (v k) ≤ ((G.degree (u k) : ℝ) + (G.degree (v k) : ℝ)) / 2 := by
      intro k
      have hdu : (0 : ℝ) ≤ G.degree (u k) := Nat.cast_nonneg _
      have hdv : (0 : ℝ) ≤ G.degree (v k) := Nat.cast_nonneg _
      have hsq : 0 ≤ (Real.sqrt (G.degree (u k) : ℝ) - Real.sqrt (G.degree (v k) : ℝ)) ^ 2 :=
        sq_nonneg _
      have h1 : Real.sqrt (G.degree (u k) : ℝ) ^ 2 = G.degree (u k) := Real.sq_sqrt hdu
      have h2 : Real.sqrt (G.degree (v k) : ℝ) ^ 2 = G.degree (v k) := Real.sq_sqrt hdv
      have h3 : Real.sqrt (G.degree (u k) : ℝ) * Real.sqrt (G.degree (v k) : ℝ) = w (u k) (v k) :=
        (Real.sqrt_mul hdu _).symm
      nlinarith
    have hsu : ∑ k : Fin (adjRank G), (G.degree (u k) : ℝ) ≤ T := by
      rw [show T = lapTrace G from rfl, lapTrace_eq_sum_degrees]
      calc ∑ k : Fin (adjRank G), (G.degree (u k) : ℝ)
          = ∑ x ∈ Finset.univ.image u, (G.degree x : ℝ) :=
              (Finset.sum_image (f := fun x : V => (G.degree x : ℝ))
                (fun a _ b _ h => hu_inj h)).symm
        _ ≤ ∑ x : V, (G.degree x : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
                Nat.cast_nonneg _
    have hsv : ∑ k : Fin (adjRank G), (G.degree (v k) : ℝ) ≤ T := by
      rw [show T = lapTrace G from rfl, lapTrace_eq_sum_degrees]
      calc ∑ k : Fin (adjRank G), (G.degree (v k) : ℝ)
          = ∑ x ∈ Finset.univ.image v, (G.degree x : ℝ) :=
              (Finset.sum_image (f := fun x : V => (G.degree x : ℝ))
                (fun a _ b _ h => hv_inj h)).symm
        _ ≤ ∑ x : V, (G.degree x : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
                Nat.cast_nonneg _
    calc U ≤ ∑ k : Fin (adjRank G), ((G.degree (u k) : ℝ) + (G.degree (v k) : ℝ)) / 2 :=
            Finset.sum_le_sum fun k _ => hamgm k
      _ = ((∑ k : Fin (adjRank G), (G.degree (u k) : ℝ)) +
           (∑ k : Fin (adjRank G), (G.degree (v k) : ℝ))) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ (T + T) / 2 := by linarith
      _ = T := by ring
  -- Apply per-channel square completion and sum over `k : Fin (adjRank G)`.
  let E : ℝ := ∑ k : Fin (adjRank G), ((w (u k) (v k) - s) / s) ^ 2 / w (u k) (v k)
  have hE_nn : 0 ≤ E :=
    Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hw_pos (u k) (v k)).le
  have hchan_sum :
      2 * (adjRank G : ℝ) / (1 + s) + E - (s ^ 2 + 2 * s) * U / c ^ 2 =
        ∑ k : Fin (adjRank G), F (u k) (v k) := by
    have hsum_id :
        ∑ k : Fin (adjRank G), (F (u k) (v k) + (s ^ 2 + 2 * s) * w (u k) (v k) / c ^ 2) =
        ∑ k : Fin (adjRank G), (2 / (1 + s) + ((w (u k) (v k) - s) / s) ^ 2 / w (u k) (v k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simpa only [F, c] using channel_identity s (w (u k) (v k)) hs_pos (hw_pos (u k) (v k))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum] at hsum_id
    have hmul2 : (adjRank G : ℝ) * (2 / (1 + s)) = 2 * (adjRank G : ℝ) / (1 + s) := by ring
    linarith
  exact budget_implication s R T W (adjRank G : ℝ) U E hs_pos hE_nn hU_le hs_sq.symm.le
    (hchan_sum.symm ▸ hF_match_le)

/-- **Corpus ID `200454` (Core Cycle/Rank Theorem)**:
    For every finite simple connected graph of order `n ≥ 2`, `r ≤ R * (1 + √ρ)`. -/
theorem corpus_200454 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (adjRank G : ℝ) ≤ randicIndex G * (1 + Real.sqrt (spectralRadius G)) := by
  have h1 := adjRank_le_randicIndex_mul_one_add_sqrt_rayleigh G hconn hn
  have hT_pos : 0 < lapTrace G := lapTrace_pos G hconn hn
  have hq_le : directedGeomDegSum G / lapTrace G ≤ spectralRadius G :=
    (div_le_iff₀ hT_pos).mpr (directedGeomDegSum_le_spectralRadius_mul_lapTrace G (by omega))
  have hsqrt_le : Real.sqrt (directedGeomDegSum G / lapTrace G) ≤ Real.sqrt (spectralRadius G) :=
    Real.sqrt_le_sqrt hq_le
  have hR_nn : 0 ≤ randicIndex G := by
    unfold randicIndex
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    split_ifs <;> positivity
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hR_nn)

end CoreCycleBound

end SpectralGraphs
