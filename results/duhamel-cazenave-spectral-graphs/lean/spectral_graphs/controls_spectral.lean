import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import spectral_graphs.bollobas_erdos

open Finset Matrix SimpleGraph Polynomial Real

namespace SpectralGraphs

section PerronAndTreeSpectra

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every nonzero eigenvector of `A` for the spectral radius `ρ` of a connected graph
    has all coordinates nonzero. -/
theorem eigenvector_spectralRadius_all_ne_zero
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {v : V → ℝ} (hv_ne : v ≠ 0) (hv_eig : G.adjMatrix ℝ *ᵥ v = spectralRadius G • v) :
    ∀ i : V, v i ≠ 0 := by
  let A := G.adjMatrix ℝ
  let hA := G.isHermitian_adjMatrix ℝ
  let ρ := spectralRadius G
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num) (one_le_spectralRadius G hconn hn)
  have hcard : 0 < Fintype.card V := by omega
  let w : V → ℝ := fun i => |v i|
  have hw_nn : ∀ i, 0 ≤ w i := fun i => abs_nonneg _
  have hww : w ⬝ᵥ w = v ⬝ᵥ v := by
    simp only [dotProduct, w]
    refine Finset.sum_congr rfl fun i _ => by rw [← sq, ← sq, sq_abs]
  -- Show `w ⬝ᵥ (A *ᵥ w) = ρ * (w ⬝ᵥ w)`.
  have hvAv : v ⬝ᵥ (A *ᵥ v) = ρ * (v ⬝ᵥ v) := by
    rw [hv_eig, dotProduct_smul, smul_eq_mul]
  have hvv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hwAw_eq : w ⬝ᵥ (A *ᵥ w) = ρ * (w ⬝ᵥ w) := by
    have h1 : ρ * (v ⬝ᵥ v) ≤ |v ⬝ᵥ (A *ᵥ v)| := by
      rw [hvAv]; exact le_abs_self _
    have h2 : |v ⬝ᵥ (A *ᵥ v)| ≤ w ⬝ᵥ (A *ᵥ w) := abs_dotProduct_adjMatrix_le G v
    have h3 : w ⬝ᵥ (A *ᵥ w) ≤ ρ * (w ⬝ᵥ w) := rayleigh_le_spectralRadius G hcard w
    rw [hww] at h3 ⊢
    linarith
  -- Deduce `A *ᵥ w = ρ • w` by expanding in the eigenbasis.
  have hw_eig : A *ᵥ w = ρ • w := by
    have hdiff_zero : ∑ k : V, (ρ - hA.eigenvalues k) * (⇑(hA.eigenvectorBasis k) ⬝ᵥ w) ^ 2 = 0 := by
      have h1 := hermitian_dotProduct_self_eq_sum_sq hA w
      have h2 := hermitian_dotProduct_mulVec_eq_sum_eigenvalues hA w
      have h3 : ρ * (w ⬝ᵥ w) - w ⬝ᵥ (A *ᵥ w) = 0 := by linarith
      rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib] at h3
      convert h3 using 1
      refine Finset.sum_congr rfl fun k _ => by ring
    have hterm_zero : ∀ k : V, (ρ - hA.eigenvalues k) * (⇑(hA.eigenvectorBasis k) ⬝ᵥ w) ^ 2 = 0 := by
      intro k
      have hnn : ∀ j ∈ (Finset.univ : Finset V),
          0 ≤ (ρ - hA.eigenvalues j) * (⇑(hA.eigenvectorBasis j) ⬝ᵥ w) ^ 2 := by
        intro j _
        have hle : hA.eigenvalues j ≤ ρ := by
          rw [show ρ = spectralRadius G from rfl, spectralRadius_eq_eigenvalues₀ G hcard]
          exact hermitian_eigenvalues_le_zero hA hcard j
        exact mul_nonneg (by linarith) (sq_nonneg _)
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff_zero k (Finset.mem_univ k)
    have hproj_zero : ∀ k : V, ⇑(hA.eigenvectorBasis k) ⬝ᵥ (A *ᵥ w - ρ • w) = 0 := by
      intro k
      have hsymm : Aᵀ = A := by
        have := hA.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
      have hdotA : ⇑(hA.eigenvectorBasis k) ⬝ᵥ (A *ᵥ w) =
          hA.eigenvalues k * (⇑(hA.eigenvectorBasis k) ⬝ᵥ w) := by
        calc ⇑(hA.eigenvectorBasis k) ⬝ᵥ (A *ᵥ w)
            = (⇑(hA.eigenvectorBasis k) ᵥ* A) ⬝ᵥ w := by rw [Matrix.dotProduct_mulVec]
          _ = (Aᵀ *ᵥ ⇑(hA.eigenvectorBasis k)) ⬝ᵥ w := by rw [← Matrix.mulVec_transpose]
          _ = (A *ᵥ ⇑(hA.eigenvectorBasis k)) ⬝ᵥ w := by rw [hsymm]
          _ = (hA.eigenvalues k • ⇑(hA.eigenvectorBasis k)) ⬝ᵥ w := by
                rw [hA.mulVec_eigenvectorBasis k]
          _ = hA.eigenvalues k * (⇑(hA.eigenvectorBasis k) ⬝ᵥ w) := by
                rw [smul_dotProduct, smul_eq_mul]
      rw [dotProduct_sub, hdotA, dotProduct_smul, smul_eq_mul]
      have hk := hterm_zero k
      rcases mul_eq_zero.mp hk with h1 | h2
      · have : hA.eigenvalues k = ρ := by linarith
        rw [this]; ring
      · have : ⇑(hA.eigenvectorBasis k) ⬝ᵥ w = 0 := sq_eq_zero_iff.mp h2
        rw [this]; ring
    have hnorm0 : (A *ᵥ w - ρ • w) ⬝ᵥ (A *ᵥ w - ρ • w) = 0 := by
      rw [hermitian_dotProduct_self_eq_sum_sq hA]
      exact Finset.sum_eq_zero fun k _ => by rw [hproj_zero k]; norm_num
    ext i
    have hsq0 : (A *ᵥ w - ρ • w) i * (A *ᵥ w - ρ • w) i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg _).mp hnorm0 i (Finset.mem_univ i)
    have hi0 : (A *ᵥ w - ρ • w) i = 0 := mul_self_eq_zero.mp hsq0
    simpa [Pi.sub_apply, sub_eq_zero] using hi0
  -- Propagate `w i = 0` across edges using connectivity.
  have hstep : ∀ u j : V, G.Adj u j → w u = 0 → w j = 0 := by
    intro u j huj hwu
    have hrow : (A *ᵥ w) u = 0 := by
      rw [hw_eig]; simp [hwu]
    have hle : w j ≤ (A *ᵥ w) u := by
      simp only [mulVec, dotProduct]
      calc w j = A u j * w j := by simp [A, SimpleGraph.adjMatrix_apply, huj]
        _ ≤ ∑ t : V, A u t * w t :=
            Finset.single_le_sum (fun t _ => mul_nonneg (adjMatrix_nonneg G u t) (hw_nn t))
              (Finset.mem_univ j)
    linarith [hw_nn j]
  intro i hvi
  have hwi : w i = 0 := by simp [w, hvi]
  have hall : ∀ z : V, w z = 0 := by
    intro z
    obtain ⟨p⟩ := hconn i z
    have hprop : ∀ {a b : V} (q : G.Walk a b), w a = 0 → w b = 0 := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hadj _ ihq => intro ha; exact ihq (hstep _ _ hadj ha)
    exact hprop p hwi
  apply hv_ne
  ext z
  exact abs_eq_zero.mp (hall z)

/-- **Perron simplicity**: For any connected graph on `n ≥ 2` vertices, the largest
    adjacency eigenvalue `ρ` is strictly greater than the second largest eigenvalue. -/
theorem perron_simple (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1, by omega⟩ < spectralRadius G := by
  let hA := G.isHermitian_adjMatrix ℝ
  have hle : hA.eigenvalues₀ ⟨1, by omega⟩ ≤ spectralRadius G := by
    rw [spectralRadius_eq_eigenvalues₀ G (by omega)]
    exact hA.eigenvalues₀_antitone (by simp [Fin.le_iff_val_le_val])
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
    let i0 : V := e ⟨0, by omega⟩
    let i1 : V := e ⟨1, by omega⟩
    have hne : i0 ≠ i1 := by
      intro h; have := e.injective h; simp [Fin.ext_iff] at this
    have hlam0 : hA.eigenvalues i0 = spectralRadius G := by
      simp [Matrix.IsHermitian.eigenvalues, i0, e, spectralRadius_eq_eigenvalues₀ G (by omega)]
    have hlam1 : hA.eigenvalues i1 = spectralRadius G := by
      simp [Matrix.IsHermitian.eigenvalues, i1, e, heq]
    let u0 : V → ℝ := ⇑(hA.eigenvectorBasis i0)
    let u1 : V → ℝ := ⇑(hA.eigenvectorBasis i1)
    have hu00 : u0 ⬝ᵥ u0 = 1 := by
      have h := hA.eigenvectorBasis.orthonormal.1 i0
      have h2 : inner ℝ (hA.eigenvectorBasis i0) (hA.eigenvectorBasis i0) = 1 := by
        rw [real_inner_self_eq_norm_sq, h]; norm_num
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h2
      exact h2
    have hu11 : u1 ⬝ᵥ u1 = 1 := by
      have h := hA.eigenvectorBasis.orthonormal.1 i1
      have h2 : inner ℝ (hA.eigenvectorBasis i1) (hA.eigenvectorBasis i1) = 1 := by
        rw [real_inner_self_eq_norm_sq, h]; norm_num
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h2
      exact h2
    have hu01 : u0 ⬝ᵥ u1 = 0 := by
      have h : inner ℝ (hA.eigenvectorBasis i0) (hA.eigenvectorBasis i1) = 0 :=
        hA.eigenvectorBasis.orthonormal.2 hne
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
      exact h
    have hu10 : u1 ⬝ᵥ u0 = 0 := by rw [dotProduct_comm]; exact hu01
    have hu0_ne : u0 ≠ 0 := by
      intro h; rw [h, dotProduct_zero] at hu00; norm_num at hu00
    have hu0_eig : G.adjMatrix ℝ *ᵥ u0 = spectralRadius G • u0 := by
      rw [← hlam0]; exact hA.mulVec_eigenvectorBasis i0
    have hu1_eig : G.adjMatrix ℝ *ᵥ u1 = spectralRadius G • u1 := by
      rw [← hlam1]; exact hA.mulVec_eigenvectorBasis i1
    obtain ⟨x⟩ := hconn.nonempty
    have hu0x : u0 x ≠ 0 := eigenvector_spectralRadius_all_ne_zero G hconn hn hu0_ne hu0_eig x
    let z : V → ℝ := u1 x • u0 - u0 x • u1
    have hzx : z x = 0 := by simp [z]; ring
    have hzz : z ⬝ᵥ z = (u1 x) ^ 2 + (u0 x) ^ 2 := by
      simp only [z, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hu00, hu11, hu01, hu10]
      ring
    have hz_ne : z ≠ 0 := by
      intro hz0
      rw [hz0, dotProduct_zero] at hzz
      have : 0 < (u1 x) ^ 2 + (u0 x) ^ 2 := by positivity
      linarith
    have hz_eig : G.adjMatrix ℝ *ᵥ z = spectralRadius G • z := by
      simp only [z, mulVec_sub, mulVec_smul, hu0_eig, hu1_eig]
      ext k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    exact eigenvector_spectralRadius_all_ne_zero G hconn hn hz_ne hz_eig x hzx

/-- If `ρ < 2`, then `G` is acyclic (no cycle subgraph, since any cycle has Rayleigh quotient `≥ 2`). -/
theorem isAcyclic_of_spectralRadius_lt_two (hρ : spectralRadius G < 2) : G.IsAcyclic := by
  intro v c hc
  have hlen3 : 3 ≤ c.length := hc.isCircuit.three_le_length
  let L := c.length
  let f : Fin L → V := fun i => c.getVert i.val
  -- `c.support.dropLast` has length `L` and is `Nodup`, so `f` is injective.
  have hdrop_nodup : c.support.dropLast.Nodup :=
    c.tail_support_perm_dropLast_support.nodup_iff.mp hc.support_nodup
  have hdrop_len : c.support.dropLast.length = L := by
    rw [List.length_dropLast, SimpleGraph.Walk.length_support]; omega
  have hf_eq : ∀ i : Fin L, f i = c.support.dropLast[i.val]'(by omega) := by
    intro i
    simp only [f, SimpleGraph.Walk.getVert_eq_support_getElem c i.isLt.le,
      List.getElem_dropLast]
  have hf_inj : Function.Injective f := by
    intro a b hab
    rw [hf_eq a, hf_eq b] at hab
    have := (List.Nodup.getElem_inj_iff hdrop_nodup).mp hab
    exact Fin.ext this
  -- Every vertex `f i` is adjacent to `f ((i + 1) % L)` and `f ((i + L - 1) % L)`.
  have hadj_next : ∀ i : Fin L, G.Adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases hlast : i.val + 1 < L
    · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hlast
      simp only [f, hmod]
      exact c.adj_getVert_succ i.isLt
    · have hi : i.val + 1 = L := by omega
      have hmod : (i.val + 1) % L = 0 := by rw [hi, Nat.mod_self]
      have hget : c.getVert (i.val + 1) = c.getVert 0 := by
        rw [hi, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
      simp only [f, hmod, ← hget]
      exact c.adj_getVert_succ i.isLt
  let S : Finset V := Finset.univ.image f
  have hScard : S.card = L := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  let x : V → ℝ := fun u => if u ∈ S then 1 else 0
  have hxx : x ⬝ᵥ x = (L : ℝ) := by
    simp only [dotProduct, x]
    have h1 : ∀ u : V, (if u ∈ S then (1 : ℝ) else 0) * (if u ∈ S then 1 else 0) =
        if u ∈ S then 1 else 0 := by
      intro u; split_ifs <;> norm_num
    simp_rw [h1, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hScard]
  have hxAx : 2 * (L : ℝ) ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
    simp only [dotProduct, mulVec]
    have hnn : ∀ u : V, 0 ≤ x u * ∑ w : V, G.adjMatrix ℝ u w * x w := by
      intro u
      have hx0 : ∀ t, 0 ≤ x t := fun t => by simp only [x]; split_ifs <;> norm_num
      exact mul_nonneg (hx0 u) (Finset.sum_nonneg fun w _ =>
        mul_nonneg (adjMatrix_nonneg G u w) (hx0 w))
    calc 2 * (L : ℝ)
        = ∑ _i : Fin L, (2 : ℝ) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i : Fin L, x (f i) * ∑ w : V, G.adjMatrix ℝ (f i) w * x w := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hfiS : f i ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ i)
          simp only [x, hfiS, ↓reduceIte, one_mul]
          let j1 : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
          let j2 : Fin L := ⟨(i.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
          have hj12 : j1 ≠ j2 := by
            intro h
            have hv : (i.val + 1) % L = (i.val + L - 1) % L := congrArg Fin.val h
            have h1 : (i.val + 1) % L = (i.val + L - 1) % L := hv
            have hi_lt := i.isLt
            -- Since `L ≥ 3`, `(i + 1) % L ≠ (i + L - 1) % L`.
            by_cases h0 : i.val = 0
            · rw [h0] at h1
              simp only [zero_add] at h1
              rw [Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt (by omega : L - 1 < L)] at h1
              omega
            · by_cases hlast : i.val + 1 = L
              · rw [hlast, Nat.mod_self] at h1
                have heq : i.val + L - 1 = L + (L - 2) := by omega
                rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : L - 2 < L)] at h1
                omega
              · have h1' : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt (by omega)
                have h2' : (i.val + L - 1) % L = i.val - 1 := by
                  have : i.val + L - 1 = L + (i.val - 1) := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                omega
          have hfj_ne : f j1 ≠ f j2 := fun h => hj12 (hf_inj h)
          have hadj1 : G.Adj (f i) (f j1) := hadj_next i
          have hadj2 : G.Adj (f i) (f j2) := by
            have hnext_j2 := hadj_next j2
            have hj2_succ : (j2.val + 1) % L = i.val := by
              have hi_lt := i.isLt
              show ((i.val + L - 1) % L + 1) % L = i.val
              rw [Nat.mod_add_mod]
              have : i.val + L - 1 + 1 = i.val + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
            have hfin : (⟨(j2.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i :=
              Fin.ext hj2_succ
            rw [hfin] at hnext_j2
            exact hnext_j2.symm
          have hfj1S : f j1 ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ j1)
          have hfj2S : f j2 ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ j2)
          have hpair_le :
              ∑ w ∈ ({f j1, f j2} : Finset V), G.adjMatrix ℝ (f i) w * (if w ∈ S then 1 else 0) ≤
              ∑ w : V, G.adjMatrix ℝ (f i) w * (if w ∈ S then 1 else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun w _ _ =>
              mul_nonneg (adjMatrix_nonneg G (f i) w) (by split_ifs <;> norm_num)
          rw [Finset.sum_pair hfj_ne] at hpair_le
          have hm1 : G.adjMatrix ℝ (f i) (f j1) = 1 := by simp [SimpleGraph.adjMatrix_apply, hadj1]
          have hm2 : G.adjMatrix ℝ (f i) (f j2) = 1 := by simp [SimpleGraph.adjMatrix_apply, hadj2]
          rw [hm1, hm2] at hpair_le
          simp only [hfj1S, hfj2S, ↓reduceIte, mul_one] at hpair_le
          linarith
      _ = ∑ u ∈ S, x u * ∑ w : V, G.adjMatrix ℝ u w * x w :=
          (Finset.sum_image (f := fun u => x u * ∑ w : V, G.adjMatrix ℝ u w * x w)
            (fun a _ b _ h => hf_inj h)).symm
      _ ≤ ∑ u : V, x u * ∑ w : V, G.adjMatrix ℝ u w * x w :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => hnn u
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hray := rayleigh_le_spectralRadius G hcard x
  rw [hxx] at hray
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  nlinarith

omit [Fintype V] [DecidableRel G.Adj] in
/-- Any tree has a `±1` bipartition coloring flipping across every edge. -/
theorem exists_bipartition_sign_of_isTree (htree : G.IsTree) :
    ∃ col : V → ℝ, (∀ v : V, col v = 1 ∨ col v = -1) ∧
      (∀ u v : V, G.Adj u v → col u * col v = -1) := by
  obtain ⟨v0⟩ := htree.connected.nonempty
  choose p hp hp_uniq using htree.existsUnique_path v0
  refine ⟨fun v => (-1 : ℝ) ^ (p v).length, fun v => neg_one_pow_eq_or ℝ (p v).length, ?_⟩
  intro u v huv
  by_cases hv : v ∈ (p u).support
  · have hconcat : p u = (p v).concat huv.symm :=
      htree.isAcyclic.path_concat (hp v) (hp u) huv.symm hv
    have hlen : (p u).length = (p v).length + 1 := by
      rw [hconcat, SimpleGraph.Walk.length_concat]
    dsimp only
    rw [hlen, ← pow_add]
    have h2 : (p v).length + 1 + (p v).length = 2 * (p v).length + 1 := by omega
    rw [h2, pow_succ, pow_mul]; norm_num
  · have hconcat : p v = (p u).concat huv :=
      (hp_uniq v ((p u).concat huv) ((hp u).concat hv huv)).symm
    have hlen : (p v).length = (p u).length + 1 := by
      rw [hconcat, SimpleGraph.Walk.length_concat]
    dsimp only
    rw [hlen, ← pow_add]
    have h2 : (p u).length + ((p u).length + 1) = 2 * (p u).length + 1 := by omega
    rw [h2, pow_succ, pow_mul]; norm_num

/-- In a tree (or any bipartite graph), the multiset of adjacency eigenvalues is symmetric
    under negation: `M.map (-·) = M`. -/
theorem eigenvalues_neg_symm_of_isTree (htree : G.IsTree) :
    Multiset.map (fun k : V => -(G.isHermitian_adjMatrix ℝ).eigenvalues k) Finset.univ.val =
      Multiset.map (G.isHermitian_adjMatrix ℝ).eigenvalues Finset.univ.val := by
  obtain ⟨col, hcol_pm, hcol_adj⟩ := exists_bipartition_sign_of_isTree G htree
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  let hA := G.isHermitian_adjMatrix ℝ
  let J : Matrix V V ℝ := Matrix.diagonal col
  have hJ2 : J * J = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [J, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rcases hcol_pm i with h | h <;> rw [h] <;> norm_num
    · simp [J, hij]
  have hJAJ : J * A * J = -A := by
    ext i j
    simp only [J, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply, A,
      SimpleGraph.adjMatrix_apply]
    by_cases hij : G.Adj i j
    · simp only [hij, ↓reduceIte, mul_one]
      exact hcol_adj i j hij
    · simp [hij]
  have hchar : (-A).charpoly = A.charpoly := by
    calc (-A).charpoly = (J * A * J).charpoly := by rw [hJAJ]
      _ = (A * J * J).charpoly := by rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm]
      _ = (A * (J * J)).charpoly := by rw [Matrix.mul_assoc]
      _ = A.charpoly := by rw [hJ2, Matrix.mul_one]
  -- Compute `(-A).charpoly = ∏ k, (X - C (-λ_k))`.
  let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  have hUtU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  have hspec : A = U * diagonal hA.eigenvalues * Uᵀ := by
    have hs := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hs
  have hneg_char : (-A).charpoly = ∏ k : V, (Polynomial.X - Polynomial.C (-hA.eigenvalues k)) := by
    have hneg_spec : -A = U * diagonal (fun k => -hA.eigenvalues k) * Uᵀ := by
      rw [hspec]
      have hdiag : -diagonal hA.eigenvalues = diagonal (fun k => -hA.eigenvalues k) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [← hdiag, Matrix.mul_neg, Matrix.neg_mul]
    rw [hneg_spec, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  have hroots_neg : (-A).charpoly.roots =
      Multiset.map (fun k : V => -hA.eigenvalues k) Finset.univ.val := by
    rw [hneg_char, Polynomial.roots_prod]
    · simp
    · exact Finset.prod_ne_zero_iff.mpr fun k _ => Polynomial.X_sub_C_ne_zero _
  have hroots_pos : A.charpoly.roots = Multiset.map hA.eigenvalues Finset.univ.val := by
    simpa using hA.roots_charpoly_eq_eigenvalues
  rw [← hroots_neg, ← hroots_pos, hchar]

/-- For any tree, the real adjacency rank `r` is even. -/
theorem even_adjRank_of_isTree (htree : G.IsTree) : Even (adjRank G) := by
  let hA := G.isHermitian_adjMatrix ℝ
  let M : Multiset ℝ := Multiset.map hA.eigenvalues Finset.univ.val
  have hsymm : M.map Neg.neg = M := by
    simpa [M, Multiset.map_map, Function.comp_def] using eigenvalues_neg_symm_of_isTree G htree
  have hcard_pos_neg : (M.filter (0 < ·)).card = (M.filter (· < 0)).card := by
    have h1 : (M.map Neg.neg).filter (0 < ·) = (M.filter (· < 0)).map Neg.neg := by
      rw [Multiset.filter_map]
      congr 1; ext x; simp
    conv_lhs => rw [← hsymm]
    rw [h1, Multiset.card_map]
  have hcard_nz : (M.filter (· ≠ 0)).card = adjRank G := by
    unfold adjRank
    rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    simp only [M, Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val]
    rfl
  have hpart : (M.filter (· ≠ 0)).card = (M.filter (0 < ·)).card + (M.filter (· < 0)).card := by
    have hdisj : Disjoint (M.filter (0 < ·)) (M.filter (· < 0)) := by
      rw [Multiset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Multiset.mem_filter.mp hx1).2
      have h2 := (Multiset.mem_filter.mp hx2).2
      linarith
    have hun : M.filter (0 < ·) + M.filter (· < 0) = M.filter (· ≠ 0) := by
      ext x
      rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
      · simp
      · simp [hgt, hgt.ne', not_lt.mpr hgt.le]
    rw [← hun, Multiset.card_add]
  refine ⟨(M.filter (0 < ·)).card, ?_⟩
  omega

/-- Contrapositive: if `adjRank G` is odd (in particular `r = 3`), then `2 ≤ ρ`. -/
theorem two_le_spectralRadius_of_odd_adjRank (hconn : G.Connected) (hodd : Odd (adjRank G)) :
    2 ≤ spectralRadius G := by
  by_contra hlt
  push Not at hlt
  have htree : G.IsTree := ⟨hconn, isAcyclic_of_spectralRadius_lt_two G hlt⟩
  have heven := even_adjRank_of_isTree G htree
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- The characteristic polynomial of `G.adjMatrix ℝ` has integer coefficients. -/
theorem charpoly_adjMatrix_eq_map_int :
    (G.adjMatrix ℝ).charpoly = ((G.adjMatrix ℤ).charpoly).map (Int.castRingHom ℝ) := by
  have hmap : (G.adjMatrix ℤ).map (Int.castRingHom ℝ) = G.adjMatrix ℝ := by
    ext i j
    by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]
  rw [← hmap, Matrix.charpoly_map]

/-- For a tree of adjacency rank `r = 4`, `n / 2 ≤ ρ^2` (hence `R ≤ ρ^2`). -/
theorem half_order_le_sq_spectralRadius_of_tree_rank_four
    (htree : G.IsTree) (hr : adjRank G = 4) :
    (Fintype.card V : ℝ) / 2 ≤ (spectralRadius G) ^ 2 := by
  let n := Fintype.card V
  have hn4 : 4 ≤ n := by
    have : adjRank G ≤ Fintype.card V := Matrix.rank_le_card_width (G.adjMatrix ℝ)
    omega
  let hA := G.isHermitian_adjMatrix ℝ
  let M : Multiset ℝ := Multiset.map hA.eigenvalues Finset.univ.val
  have hM0 : M = Multiset.map hA.eigenvalues₀ Finset.univ.val := by
    have h1 := hA.roots_charpoly_eq_eigenvalues
    have h2 := hA.roots_charpoly_eq_eigenvalues₀
    rw [h1] at h2
    simpa [M] using h2
  have hsymm : M.map Neg.neg = M := by
    simpa [M, Multiset.map_map, Function.comp_def] using eigenvalues_neg_symm_of_isTree G htree
  have hcard_pos : (M.filter (0 < ·)).card = 2 := by
    have hcard_pos_neg : (M.filter (0 < ·)).card = (M.filter (· < 0)).card := by
      have h1 : (M.map Neg.neg).filter (0 < ·) = (M.filter (· < 0)).map Neg.neg := by
        rw [Multiset.filter_map]; congr 1; ext x; simp
      conv_lhs => rw [← hsymm]
      rw [h1, Multiset.card_map]
    have hcard_nz : (M.filter (· ≠ 0)).card = 4 := by
      rw [← hr]; unfold adjRank
      rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
      simp only [M, Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val]
      rfl
    have hun : M.filter (0 < ·) + M.filter (· < 0) = M.filter (· ≠ 0) := by
      ext x
      rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
      · simp
      · simp [hgt, hgt.ne', not_lt.mpr hgt.le]
    have := congrArg Multiset.card hun
    rw [Multiset.card_add] at this
    omega
  -- Identify the sorted eigenvalues `hA.eigenvalues₀`: indices `0, 1` are positive,
  -- `2 .. n - 3` are 0, and `n - 2, n - 1` are negative (`-λ₁, -λ₀`).
  let l0 : ℝ := hA.eigenvalues₀ ⟨0, by omega⟩
  let l1 : ℝ := hA.eigenvalues₀ ⟨1, by omega⟩
  have hl0_eq : l0 = spectralRadius G := (spectralRadius_eq_eigenvalues₀ G (by omega)).symm
  have hl1_lt_l0 : l1 < l0 := by
    rw [hl0_eq]; exact perron_simple G htree.connected (by omega)
  have hanti := hA.eigenvalues₀_antitone
  have hpos_card_fin : (Finset.univ.filter fun i : Fin n => 0 < hA.eigenvalues₀ i).card = 2 := by
    have h1 : (M.filter (0 < ·)).card = (Finset.univ.filter fun i : Fin n => 0 < hA.eigenvalues₀ i).card := by
      rw [hM0, Multiset.filter_map, Multiset.card_map]; rfl
    omega
  -- Every index with `0 < eigenvalues₀ i` must be `< 2`, and both `0, 1` are positive.
  have hpos_set : (Finset.univ.filter fun i : Fin n => 0 < hA.eigenvalues₀ i) =
      {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    have hle2 : ∀ i : Fin n, 0 < hA.eigenvalues₀ i → i.val < 2 := by
      intro i hi
      by_contra hge
      have hge2 : 2 ≤ i.val := by omega
      have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩, i} : Finset (Fin n)) ⊆
          Finset.univ.filter fun j : Fin n => 0 < hA.eigenvalues₀ j := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with rfl | rfl | rfl
        · exact lt_of_lt_of_le hi (hanti (by simp [Fin.le_iff_val_le_val]))
        · exact lt_of_lt_of_le hi (hanti (by simp [Fin.le_iff_val_le_val]; omega))
        · exact hi
      have h3 : ({⟨0, by omega⟩, ⟨1, by omega⟩, i} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · intro h; simp [Fin.ext_iff] at h; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
      have := Finset.card_le_card hsub
      omega
    have hsub : (Finset.univ.filter fun i : Fin n => 0 < hA.eigenvalues₀ i) ⊆
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      intro i hi
      have hlt2 := hle2 i (Finset.mem_filter.mp hi).2
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    exact Finset.eq_of_subset_of_card_le hsub (by
      rw [hpos_card_fin, Finset.card_pair (by simp [Fin.ext_iff])])
  have hl1_pos : 0 < l1 := by
    have hmem : (⟨1, by omega⟩ : Fin n) ∈ Finset.univ.filter fun i : Fin n => 0 < hA.eigenvalues₀ i := by
      rw [hpos_set]; simp
    exact (Finset.mem_filter.mp hmem).2
  have hl0_pos : 0 < l0 := lt_trans hl1_pos hl1_lt_l0
  -- Identify `M.filter (0 < ·) = l0 ::ₘ {l1}` and hence `M = l0 ::ₘ l1 ::ₘ (-l0) ::ₘ {-l1} + replicate (n - 4) 0`.
  have hMpos : M.filter (0 < ·) = l0 ::ₘ {l1} := by
    rw [hM0, Multiset.filter_map]
    change Multiset.map hA.eigenvalues₀ (Finset.univ.filter fun i : Fin n => 0 < hA.eigenvalues₀ i).val = _
    rw [hpos_set]
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hval : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)).val =
        (⟨0, by omega⟩ : Fin n) ::ₘ {⟨1, by omega⟩} := by
      rw [Finset.insert_val_of_notMem (by simp [hne]), Finset.singleton_val]
    rw [hval, Multiset.map_cons, Multiset.map_singleton]
  have hMneg : M.filter (· < 0) = (-l0) ::ₘ {-l1} := by
    have h1 : (M.map Neg.neg).filter (0 < ·) = (M.filter (· < 0)).map Neg.neg := by
      rw [Multiset.filter_map]; congr 1; ext x; simp
    rw [hsymm, hMpos] at h1
    have h2 := congrArg (Multiset.map Neg.neg) h1.symm
    simp only [Multiset.map_map, Function.comp_def, neg_neg, Multiset.map_id',
      Multiset.map_cons, Multiset.map_singleton] at h2
    exact h2
  have hMzero : M.filter (· = 0) = Multiset.replicate (n - 4) 0 := by
    have hcard_z : (M.filter (· = 0)).card = n - 4 := by
      have htot : (M.filter (· = 0)).card + (M.filter (· ≠ 0)).card = M.card := by
        have := Multiset.filter_add_not (· = 0) M
        have h1 := congrArg Multiset.card this
        rw [Multiset.card_add] at h1
        simpa [ne_eq] using h1
      have hMcard : M.card = n := by simp [M, n]
      have hnz : (M.filter (· ≠ 0)).card = 4 := by
        rw [← hr]; unfold adjRank
        rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
        simp only [M, Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val]
        rfl
      omega
    rw [← hcard_z]
    exact Multiset.eq_replicate.mpr ⟨rfl, fun x hx => (Multiset.mem_filter.mp hx).2⟩
  have hM_decomp : M = (l0 ::ₘ l1 ::ₘ (-l0) ::ₘ {-l1}) + Multiset.replicate (n - 4) 0 := by
    have hsplit : M = M.filter (0 < ·) + M.filter (· < 0) + M.filter (· = 0) := by
      ext x
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_filter, Multiset.count_filter,
        Multiset.count_filter]
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
      · simp
      · simp [hgt, hgt.ne', not_lt.mpr hgt.le]
    rw [hsplit, hMpos, hMneg, hMzero]
    congr 1
  -- Set `u = l0^2`, `v = l1^2`. Show `u + v = n - 1` and `u * v ∈ ℤ`.
  set u := l0 ^ 2
  set v := l1 ^ 2
  have huv_lt : v < u := by nlinarith
  have hsum_uv : u + v = (n : ℝ) - 1 := by
    have hsq : ∑ k : V, (hA.eigenvalues k) ^ 2 = lapTrace G := sum_sq_adj_eigenvalues G
    have htree_trace : lapTrace G = 2 * ((n : ℝ) - 1) := by
      rw [lapTrace_eq_twice_edges]
      have hed := htree.card_edgeFinset
      have hreal : (G.edgeFinset.card : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hed
      linarith
    have hsq_M : ∑ k : V, (hA.eigenvalues k) ^ 2 = (M.map (fun x => x ^ 2)).sum := by
      rw [Finset.sum_eq_multiset_sum]
      simp [M, Multiset.map_map]
    rw [hM_decomp] at hsq_M
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, Multiset.map_replicate, zero_pow (by norm_num : 2 ≠ 0),
      Multiset.sum_replicate, smul_zero, add_zero, neg_sq] at hsq_M
    linarith
  -- Compute `(A.charpoly).coeff (n - 4) = u * v`.
  have hchar_M : (G.adjMatrix ℝ).charpoly =
      Polynomial.X ^ (n - 4) * ((Polynomial.X ^ 2 - Polynomial.C u) * (Polynomial.X ^ 2 - Polynomial.C v)) := by
    have h1 : (G.adjMatrix ℝ).charpoly = (M.map (fun x => Polynomial.X - Polynomial.C x)).prod := by
      rw [hA.charpoly_eq, Finset.prod_eq_multiset_prod]
      simp [M, Multiset.map_map]
    rw [h1, hM_decomp, Multiset.map_add, Multiset.prod_add]
    simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
      Multiset.map_replicate, map_zero, sub_zero, Multiset.prod_replicate]
    rw [mul_comm]
    congr 1
    have hcu : Polynomial.C u = Polynomial.C l0 * Polynomial.C l0 := by simp [u, sq]
    have hcv : Polynomial.C v = Polynomial.C l1 * Polynomial.C l1 := by simp [v, sq]
    rw [hcu, hcv, map_neg, map_neg]
    ring
  have huv_int : ∃ m : ℤ, u * v = (m : ℝ) := by
    refine ⟨((G.adjMatrix ℤ).charpoly).coeff (n - 4), ?_⟩
    have hcoeff1 : ((G.adjMatrix ℝ).charpoly).coeff (n - 4) =
        (((G.adjMatrix ℤ).charpoly).coeff (n - 4) : ℝ) := by
      rw [charpoly_adjMatrix_eq_map_int, Polynomial.coeff_map]
      simp
    rw [← hcoeff1, hchar_M, Polynomial.coeff_X_pow_mul']
    simp only [le_refl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    ring
  obtain ⟨m, hm⟩ := huv_int
  -- `(u - v)^2 = (n - 1)^2 - 4 m` is a positive integer, so `≥ 1`, giving `u - v ≥ 1`.
  have hdiff_int : (u - v) ^ 2 = ((((n : ℤ) - 1) ^ 2 - 4 * m : ℤ) : ℝ) := by
    push_cast
    nlinarith [hsum_uv, hm]
  have hdiff_pos : 0 < (u - v) ^ 2 := by nlinarith
  have hint_pos : (0 : ℤ) < ((n : ℤ) - 1) ^ 2 - 4 * m := by
    have : (0 : ℝ) < ((((n : ℤ) - 1) ^ 2 - 4 * m : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  have hint_ge1 : (1 : ℤ) ≤ ((n : ℤ) - 1) ^ 2 - 4 * m := by omega
  have hdiff_sq_ge1 : (1 : ℝ) ≤ (u - v) ^ 2 := by
    rw [hdiff_int]; exact_mod_cast hint_ge1
  have hdiff_ge1 : 1 ≤ u - v := by nlinarith
  rw [← hl0_eq]
  change (n : ℝ) / 2 ≤ u
  linarith

/-- For a tree on `n ≥ 6` vertices, `3 ≤ ρ^2` (via `ρ^2 ≥ (∑ d_i^2) / n ≥ 4 - 6/n ≥ 3`). -/
theorem three_le_sq_spectralRadius_of_tree_ge_six
    (htree : G.IsTree) (hn : 6 ≤ Fintype.card V) :
    3 ≤ (spectralRadius G) ^ 2 := by
  let ones : V → ℝ := fun _ => 1
  have h11 : ones ⬝ᵥ ones = (Fintype.card V : ℝ) := by simp [dotProduct, ones]
  have hA1 : ∀ i : V, (G.adjMatrix ℝ *ᵥ ones) i = (G.degree i : ℝ) := by
    intro i
    simp only [mulVec, dotProduct, ones, mul_one, SimpleGraph.adjMatrix_apply]
    exact (G.degree_eq_sum_if_adj i).symm
  have hsq_ray := sq_rayleigh_le_spectralRadius G ones
  rw [h11] at hsq_ray
  have hsum_d2 : (G.adjMatrix ℝ *ᵥ ones) ⬝ᵥ (G.adjMatrix ℝ *ᵥ ones) =
      ∑ i : V, (G.degree i : ℝ) ^ 2 := by
    simp only [dotProduct, hA1]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum_d2] at hsq_ray
  -- For every integer `d ≥ 1`, `d^2 ≥ 3 d - 2`.
  have hdeg_pos : ∀ i : V, 1 ≤ G.degree i := fun i =>
    degree_pos_of_connected G htree.connected (by omega) i
  have hpt : ∀ i : V, 3 * (G.degree i : ℝ) - 2 ≤ (G.degree i : ℝ) ^ 2 := by
    intro i
    have hd := hdeg_pos i
    have hnat : 3 * G.degree i ≤ G.degree i ^ 2 + 2 := by
      cases h : G.degree i with
      | zero => omega
      | succ d =>
        cases d with
        | zero => norm_num
        | succ d' => nlinarith
    have hreal : (3 * G.degree i : ℝ) ≤ (G.degree i : ℝ) ^ 2 + 2 := by exact_mod_cast hnat
    linarith
  have htree_sum : ∑ i : V, (G.degree i : ℝ) = 2 * ((Fintype.card V : ℝ) - 1) := by
    rw [← lapTrace_eq_sum_degrees, lapTrace_eq_twice_edges]
    have hed := htree.card_edgeFinset
    have hreal : (G.edgeFinset.card : ℝ) + 1 = (Fintype.card V : ℝ) := by exact_mod_cast hed
    linarith
  have hlow : 4 * (Fintype.card V : ℝ) - 6 ≤ ∑ i : V, (G.degree i : ℝ) ^ 2 := by
    calc 4 * (Fintype.card V : ℝ) - 6
        = 3 * (2 * ((Fintype.card V : ℝ) - 1)) - 2 * (Fintype.card V : ℝ) := by ring
      _ = ∑ i : V, (3 * (G.degree i : ℝ) - 2) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htree_sum, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ ∑ i : V, (G.degree i : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => hpt i
  have hn' : (6 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  nlinarith

end PerronAndTreeSpectra

section ControlScalarHelpers

/-- For all `r : ℕ` with `4 ≤ r`, `r ^ 2 ≤ 2 ^ r`. -/
lemma nat_sq_le_two_pow {r : ℕ} (hr : 4 ≤ r) : r ^ 2 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := h1
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

/-- For all `k : ℕ` with `3 ≤ k`, `k ^ 2 ≤ 3 ^ (k - 1)`. -/
lemma nat_sq_le_three_pow_pred {k : ℕ} (hk : 3 ≤ k) : k ^ 2 ≤ 3 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : (m + 1) ^ 2 ≤ 3 * m ^ 2 := by nlinarith
    have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
    calc (m + 1) ^ 2 ≤ 3 * m ^ 2 := h1
      _ ≤ 3 * 3 ^ (m - 1) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (m + 1 - 1) := by rw [hsub, pow_succ']

/-- For all `u > 0`, `log u ≤ u / exp 1`. -/
lemma log_le_div_exp_one {u : ℝ} (hu : 0 < u) : Real.log u ≤ u / Real.exp 1 := by
  rw [le_div_iff₀ (Real.exp_pos 1), mul_comm]
  calc Real.exp 1 * Real.log u ≤ Real.exp (Real.log u) := Real.exp_one_mul_le_exp
    _ = u := Real.exp_log hu

/-- For all `u ≥ 1`, `log u ≤ (log 2) * u ^ (log 2)`. -/
lemma log_le_log2_mul_rpow_log2 {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ≤ Real.log 2 * u ^ Real.log 2 := by
  have hu_pos : 0 < u := by linarith
  have ha_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha_gt : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have he_gt : (2.7182 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h1 := log_le_div_exp_one (u := u ^ Real.log 2) (Real.rpow_pos_of_pos hu_pos _)
  rw [Real.log_rpow hu_pos] at h1
  have hea2 : (1 : ℝ) ≤ Real.exp 1 * (Real.log 2) ^ 2 := by nlinarith
  have hdiv : u ^ Real.log 2 / Real.exp 1 ≤ (Real.log 2) ^ 2 * u ^ Real.log 2 := by
    rw [div_le_iff₀ (Real.exp_pos 1)]
    have hup : 0 ≤ u ^ Real.log 2 := Real.rpow_nonneg hu_pos.le _
    nlinarith
  have h2 : Real.log 2 * Real.log u ≤ (Real.log 2) ^ 2 * u ^ Real.log 2 := le_trans h1 hdiv
  nlinarith

/-- For all `u ≥ 1`, `log u ≤ (log 2) * √(2 * u)`. -/
lemma log_le_log2_mul_sqrt_two_mul {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ≤ Real.log 2 * Real.sqrt (2 * u) := by
  have hu_pos : 0 < u := by linarith
  have ha_gt : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have he_gt : (2.7182 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hs2_gt : (1.414 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h1 := log_le_div_exp_one (u := Real.sqrt u) (Real.sqrt_pos.mpr hu_pos)
  rw [Real.log_sqrt hu_pos.le] at h1
  have hsq : Real.sqrt (2 * u) = Real.sqrt 2 * Real.sqrt u := Real.sqrt_mul (by norm_num) u
  rw [hsq]
  have hconst : 2 / Real.exp 1 ≤ Real.log 2 * Real.sqrt 2 := by
    rw [div_le_iff₀ (Real.exp_pos 1)]
    have h1' : (1.883 : ℝ) < Real.exp 1 * Real.log 2 := by nlinarith
    nlinarith
  have hsu : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have h2 : Real.log u ≤ (2 / Real.exp 1) * Real.sqrt u := by
    have : Real.log u / 2 ≤ Real.sqrt u / Real.exp 1 := h1
    linarith [show Real.sqrt u / Real.exp 1 * 2 = (2 / Real.exp 1) * Real.sqrt u by ring]
  nlinarith

/-- For `r ≥ 10`, `log r ≤ (log 3 / 2) * r ^ (log 2)`. -/
lemma log_le_half_log3_mul_rpow_log2 {r : ℝ} (hr : 10 ≤ r) :
    Real.log r ≤ (Real.log 3 / 2) * r ^ Real.log 2 := by
  have hr_pos : 0 < r := by linarith
  have ha_gt : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have ha_lt : Real.log 2 < 0.6932 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have h3_gt : (1.0986 : ℝ) < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
  have h5_gt : (1.6094 : ℝ) < Real.log 5 := lt_trans (by norm_num) Real.log_five_gt_d9
  have h5_lt : Real.log 5 < 1.6095 := lt_trans Real.log_five_lt_d9 (by norm_num)
  have he_gt : (2.7182 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h10_gt : (2.3025 : ℝ) < Real.log 10 := by rw [Real.log_ten_eq]; linarith
  have h10_lt : Real.log 10 < 2.3027 := by rw [Real.log_ten_eq]; linarith
  set t := (r / 10) ^ Real.log 2
  have ht1 : 1 ≤ t := Real.one_le_rpow (by linarith) (by linarith)
  have ht_pos : 0 < t := by linarith
  -- `log r = log 10 + (1 / log 2) * log t ≤ log 10 + (1 / log 2) * (t - 1)`.
  have hlogr : Real.log r ≤ Real.log 10 + (t - 1) / Real.log 2 := by
    have h1 : Real.log r = Real.log 10 + Real.log (r / 10) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1; ring
    have h2 : Real.log t = Real.log 2 * Real.log (r / 10) := Real.log_rpow (by positivity) _
    have h3 := Real.log_le_sub_one_of_pos ht_pos
    have h4 : Real.log (r / 10) ≤ (t - 1) / Real.log 2 := by
      rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  -- Lower bound `10 ^ (log 2) = exp (log 2 * log 10) ≥ exp 1 * (1 + 0.595) > 4.335`.
  have h10a : (4.335 : ℝ) ≤ (10 : ℝ) ^ Real.log 2 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10)]
    have hexp_arg : (1.595 : ℝ) ≤ Real.log 10 * Real.log 2 := by nlinarith
    have h1 : Real.exp 1.595 ≤ Real.exp (Real.log 10 * Real.log 2) := Real.exp_le_exp.mpr hexp_arg
    have h2 : Real.exp 1.595 = Real.exp 1 * Real.exp 0.595 := by
      rw [← Real.exp_add]; norm_num
    have h3 : (1.595 : ℝ) ≤ Real.exp 0.595 := by linarith [Real.add_one_le_exp (0.595 : ℝ)]
    nlinarith
  have hra : r ^ Real.log 2 = (10 : ℝ) ^ Real.log 2 * t := by
    simp only [t]
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 10) (by positivity)]
    congr 1; ring
  rw [hra]
  have hcoeff : (2.38 : ℝ) ≤ (Real.log 3 / 2) * (10 : ℝ) ^ Real.log 2 := by nlinarith
  have hinv_a : (t - 1) / Real.log 2 ≤ 1.45 * (t - 1) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith

/-- For `r ≥ 10`, `log r ≤ (log 3 / 2) * √(2 * r)`. -/
lemma log_le_half_log3_mul_sqrt_two {r : ℝ} (hr : 10 ≤ r) :
    Real.log r ≤ (Real.log 3 / 2) * Real.sqrt (2 * r) := by
  have hr_pos : 0 < r := by linarith
  have ha_lt : Real.log 2 < 0.6932 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have h3_gt : (1.0986 : ℝ) < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
  have h5_lt : Real.log 5 < 1.6095 := lt_trans Real.log_five_lt_d9 (by norm_num)
  have h10_lt : Real.log 10 < 2.3027 := by rw [Real.log_ten_eq]; linarith
  have hs5_gt : (2.236 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  set t := Real.sqrt (r / 10)
  have ht1 : 1 ≤ t := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (r / 10) := Real.sqrt_le_sqrt (by linarith)
  have ht_pos : 0 < t := by linarith
  have hlogr : Real.log r ≤ Real.log 10 + 2 * (t - 1) := by
    have h1 : Real.log r = Real.log 10 + Real.log (r / 10) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1; ring
    have h2 : Real.log t = Real.log (r / 10) / 2 := Real.log_sqrt (by positivity)
    have h3 := Real.log_le_sub_one_of_pos ht_pos
    linarith
  have hsqrt : Real.sqrt (2 * r) = 2 * Real.sqrt 5 * t := by
    simp only [t]
    have h20 : (2 * r : ℝ) = 20 * (r / 10) := by ring
    rw [h20, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 20)]
    have hs20 : Real.sqrt 20 = 2 * Real.sqrt 5 := by
      rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hs20]
  rw [hsqrt]
  have hcoeff : (2.45 : ℝ) ≤ Real.log 3 * Real.sqrt 5 := by nlinarith
  nlinarith

/-- Shared scalar lemma for Controls Rows 7 & 9: for `a ≥ 2`, `b ≥ 2`, `√(a * b) / 2 ≤ a ^ (√b / 2)`. -/
lemma sqrt_mul_div_two_le_rpow_half_sqrt {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Real.sqrt (a * b) / 2 ≤ a ^ (Real.sqrt b / 2) := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt : Real.sqrt 2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsb_ge : Real.sqrt 2 ≤ Real.sqrt b := Real.sqrt_le_sqrt hb
  have hsb_gt1 : 1 ≤ Real.sqrt b := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt b := Real.sqrt_le_sqrt (by linarith)
  have hlog2 : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have he1 : (2.7182 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  -- `a ^ (√b / 2) = √a * a ^ ((√b - 1) / 2) ≥ √a * 2 ^ ((√b - 1) / 2) = (√a / √2) * exp ((log 2 / 2) * √b)`.
  have hpow : Real.sqrt a * (2 : ℝ) ^ ((Real.sqrt b - 1) / 2) ≤ a ^ (Real.sqrt b / 2) := by
    have hsplit : a ^ (Real.sqrt b / 2) = Real.sqrt a * a ^ ((Real.sqrt b - 1) / 2) := by
      rw [Real.sqrt_eq_rpow a, ← Real.rpow_add ha_pos]
      congr 1; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num) ha (by linarith)) (Real.sqrt_nonneg a)
  have hexp_eq : (2 : ℝ) ^ ((Real.sqrt b - 1) / 2) =
      Real.exp (Real.log 2 * Real.sqrt b / 2) / Real.sqrt 2 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.sqrt_eq_rpow 2,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_sub]
    congr 1; ring
  have hexp_low := Real.exp_one_mul_le_exp (x := Real.log 2 * Real.sqrt b / 2)
  have hconst : Real.sqrt b / 2 ≤ Real.exp 1 * (Real.log 2 * Real.sqrt b / 2) / Real.sqrt 2 := by
    rw [le_div_iff₀ hs2_pos]
    have h1 : (1.883 : ℝ) < Real.exp 1 * Real.log 2 := by nlinarith
    have hsb_nn : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
    nlinarith
  have hstep : Real.sqrt b / 2 ≤ (2 : ℝ) ^ ((Real.sqrt b - 1) / 2) := by
    rw [hexp_eq]
    exact le_trans hconst (div_le_div_of_nonneg_right hexp_low hs2_pos.le)
  calc Real.sqrt (a * b) / 2
      = Real.sqrt a * (Real.sqrt b / 2) := by rw [Real.sqrt_mul ha_pos.le]; ring
    _ ≤ Real.sqrt a * (2 : ℝ) ^ ((Real.sqrt b - 1) / 2) :=
        mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg a)
    _ ≤ a ^ (Real.sqrt b / 2) := hpow

end ControlScalarHelpers

section ControlsRows1To10

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Control Row 1 (`79107`)**: `R ≤ ρ ^ (r / 2)`. -/
theorem corpus_79107 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    randicIndex G ≤ (spectralRadius G) ^ ((adjRank G : ℝ) / 2) := by
  have hdeg := degree_pos_of_connected G hconn hn
  have hρ1 := one_le_spectralRadius G hconn hn
  have hρ_pos : 0 < spectralRadius G := by linarith
  have hr2 := adjRank_ge_two G hconn hn
  have h2R_le := two_mul_randicIndex_le_rank_mul_spectralRadius G hdeg
  by_cases hρ2 : 2 ≤ spectralRadius G
  · -- Regime `ρ ≥ 2`.
    by_cases hr_eq2 : adjRank G = 2
    · rw [hr_eq2] at h2R_le ⊢
      push_cast at h2R_le ⊢
      norm_num
      linarith
    · by_cases hr_eq3 : adjRank G = 3
      · have hRρ := randicIndex_le_spectralRadius_of_rank_three G hdeg hr_eq3
        rw [hr_eq3]
        push_cast
        calc randicIndex G ≤ spectralRadius G := hRρ
          _ = (spectralRadius G) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (spectralRadius G) ^ ((3 : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_le hρ1 (by norm_num)
      · have hr4 : 4 ≤ adjRank G := by omega
        -- `r^2 ≤ 2^r ≤ ρ^r`, hence `r / 2 ≤ ρ ^ (r / 2 - 1)`, so `R ≤ (r/2) * ρ ≤ ρ^(r/2)`.
        have hsq : (adjRank G : ℝ) ^ 2 ≤ (2 : ℝ) ^ (adjRank G) := by
          exact_mod_cast nat_sq_le_two_pow hr4
        have hhalf : (adjRank G : ℝ) ≤ (2 : ℝ) ^ ((adjRank G : ℝ) / 2) := by
          have h1 := Real.sqrt_le_sqrt hsq
          rw [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
          simpa [div_eq_mul_inv] using h1
        have hstep : (adjRank G : ℝ) / 2 ≤ (spectralRadius G) ^ ((adjRank G : ℝ) / 2 - 1) := by
          have hr_half : 0 ≤ (adjRank G : ℝ) / 2 - 1 := by
            have : (4 : ℝ) ≤ adjRank G := by exact_mod_cast hr4
            linarith
          have h2div : (2 : ℝ) ^ ((adjRank G : ℝ) / 2) / 2 = (2 : ℝ) ^ ((adjRank G : ℝ) / 2 - 1) := by
            rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
          calc (adjRank G : ℝ) / 2
              ≤ (2 : ℝ) ^ ((adjRank G : ℝ) / 2) / 2 := by linarith
            _ = (2 : ℝ) ^ ((adjRank G : ℝ) / 2 - 1) := h2div
            _ ≤ (spectralRadius G) ^ ((adjRank G : ℝ) / 2 - 1) :=
                Real.rpow_le_rpow (by norm_num) hρ2 hr_half
        calc randicIndex G
            ≤ ((adjRank G : ℝ) / 2) * spectralRadius G := by linarith
          _ ≤ (spectralRadius G) ^ ((adjRank G : ℝ) / 2 - 1) * spectralRadius G :=
              mul_le_mul_of_nonneg_right hstep hρ_pos.le
          _ = (spectralRadius G) ^ ((adjRank G : ℝ) / 2 - 1) * (spectralRadius G) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
          _ = (spectralRadius G) ^ (((adjRank G : ℝ) / 2 - 1) + 1) := (Real.rpow_add hρ_pos _ _).symm
          _ = (spectralRadius G) ^ ((adjRank G : ℝ) / 2) := by ring_nf
  · -- Regime `ρ < 2`: `G` is a tree, `r` is even.
    push Not at hρ2
    have htree : G.IsTree := ⟨hconn, isAcyclic_of_spectralRadius_lt_two G hρ2⟩
    obtain ⟨k, hk⟩ := even_adjRank_of_isTree G htree
    have hk_ge1 : 1 ≤ k := by omega
    by_cases hk1 : k = 1
    · have hr_eq2 : adjRank G = 2 := by omega
      rw [hr_eq2] at h2R_le ⊢
      push_cast at h2R_le ⊢
      norm_num; linarith
    · by_cases hk2 : k = 2
      · have hr_eq4 : adjRank G = 4 := by omega
        have hhalf := half_order_le_sq_spectralRadius_of_tree_rank_four G htree hr_eq4
        have h2Rn := two_mul_randicIndex_le_order G hdeg
        rw [hr_eq4]
        push_cast
        have h2 : (4 : ℝ) / 2 = 2 := by norm_num
        rw [h2, show (spectralRadius G) ^ (2 : ℝ) = (spectralRadius G) ^ (2 : ℕ) by
          exact_mod_cast Real.rpow_natCast _ 2]
        linarith
      · -- `k ≥ 3`, so `r = 2k ≥ 6`, `n ≥ 6`, `ρ^2 ≥ 3`.
        have hk3 : 3 ≤ k := by omega
        have hn6 : 6 ≤ Fintype.card V := by
          have : adjRank G ≤ Fintype.card V := Matrix.rank_le_card_width (G.adjMatrix ℝ)
          omega
        have hρsq3 := three_le_sq_spectralRadius_of_tree_ge_six G htree hn6
        have hk_pow : (k : ℝ) ^ 2 ≤ ((spectralRadius G) ^ 2) ^ (k - 1) := by
          have h1 : (k : ℝ) ^ 2 ≤ (3 : ℝ) ^ (k - 1) := by exact_mod_cast nat_sq_le_three_pow_pred hk3
          exact le_trans h1 (pow_le_pow_left₀ (by norm_num) hρsq3 (k - 1))
        have hk_le : (k : ℝ) ≤ (spectralRadius G) ^ (k - 1) := by
          have h1 := Real.sqrt_le_sqrt hk_pow
          rw [Real.sqrt_sq (Nat.cast_nonneg _), ← pow_mul, mul_comm 2 (k - 1), pow_mul,
            Real.sqrt_sq (pow_nonneg hρ_pos.le _)] at h1
          exact h1
        have hr_half : (adjRank G : ℝ) / 2 = (k : ℝ) := by
          have : (adjRank G : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (by omega : adjRank G = 2 * k)
          linarith
        rw [hr_half, Real.rpow_natCast]
        have hk_succ : (spectralRadius G) ^ (k - 1) * spectralRadius G = (spectralRadius G) ^ k := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
        calc randicIndex G
            ≤ (k : ℝ) * spectralRadius G := by
              have h2k : (adjRank G : ℝ) = 2 * (k : ℝ) := by
                exact_mod_cast (by omega : adjRank G = 2 * k)
              rw [h2k] at h2R_le
              linarith
          _ ≤ (spectralRadius G) ^ (k - 1) * spectralRadius G :=
              mul_le_mul_of_nonneg_right hk_le hρ_pos.le
          _ = (spectralRadius G) ^ k := hk_succ

/-- Shared helper for Controls Rows 2–4 when `ρ ≥ 2`: if `1 ≤ p` and `log r ≤ log 2 * p`,
    then `R ≤ ρ ^ p`. -/
private lemma control_row234_of_two_le_rho
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) (hρ2 : 2 ≤ spectralRadius G)
    {p : ℝ} (hp1 : 1 ≤ p) (hlog : Real.log (adjRank G : ℝ) ≤ Real.log 2 * p) :
    randicIndex G ≤ (spectralRadius G) ^ p := by
  have hdeg := degree_pos_of_connected G hconn hn
  have hr2 := adjRank_ge_two G hconn hn
  have hr_pos : (0 : ℝ) < adjRank G := by exact_mod_cast (by omega : 0 < adjRank G)
  have h2R := two_mul_randicIndex_le_rank_mul_spectralRadius G hdeg
  have hr_le : (adjRank G : ℝ) ≤ (2 : ℝ) ^ p := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc (adjRank G : ℝ) = Real.exp (Real.log (adjRank G : ℝ)) := (Real.exp_log hr_pos).symm
      _ ≤ Real.exp (Real.log 2 * p) := Real.exp_le_exp.mpr hlog
  have h2p1 : (adjRank G : ℝ) / 2 ≤ (2 : ℝ) ^ (p - 1) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    linarith
  have hρ_pos : 0 < spectralRadius G := by linarith
  calc randicIndex G
      ≤ ((adjRank G : ℝ) / 2) * spectralRadius G := by linarith
    _ ≤ (2 : ℝ) ^ (p - 1) * spectralRadius G := mul_le_mul_of_nonneg_right h2p1 hρ_pos.le
    _ ≤ (spectralRadius G) ^ (p - 1) * spectralRadius G :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by norm_num) hρ2 (by linarith)) hρ_pos.le
    _ = (spectralRadius G) ^ (p - 1) * (spectralRadius G) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = (spectralRadius G) ^ ((p - 1) + 1) := (Real.rpow_add hρ_pos _ _).symm
    _ = (spectralRadius G) ^ p := by ring_nf

/-- Shared helper for Controls Rows 2–4 when `ρ < 2` and `r ≥ 10`: if `log r ≤ (log 3 / 2) * p`,
    then `R ≤ ρ ^ p`. -/
private lemma control_row234_of_tree_ge_ten
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hρ_lt2 : spectralRadius G < 2) (hr10 : 10 ≤ adjRank G)
    {p : ℝ} (hp_nn : 0 ≤ p) (hlog : Real.log (adjRank G : ℝ) ≤ (Real.log 3 / 2) * p) :
    randicIndex G ≤ (spectralRadius G) ^ p := by
  have hdeg := degree_pos_of_connected G hconn hn
  have h2R := two_mul_randicIndex_le_rank_mul_spectralRadius G hdeg
  have hR_le_r : randicIndex G ≤ (adjRank G : ℝ) := by
    have hr_nn : (0 : ℝ) ≤ adjRank G := Nat.cast_nonneg _
    nlinarith
  have htree : G.IsTree := ⟨hconn, isAcyclic_of_spectralRadius_lt_two G hρ_lt2⟩
  have hn6 : 6 ≤ Fintype.card V := by
    have : adjRank G ≤ Fintype.card V := Matrix.rank_le_card_width (G.adjMatrix ℝ)
    omega
  have hρsq3 := three_le_sq_spectralRadius_of_tree_ge_six G htree hn6
  have hρ_pos : 0 < spectralRadius G := lt_of_lt_of_le (by norm_num) (one_le_spectralRadius G hconn hn)
  have hlogρ : Real.log 3 / 2 ≤ Real.log (spectralRadius G) := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hρsq3
    rw [Real.log_pow] at h1
    push_cast at h1; linarith
  have hr_pos : (0 : ℝ) < adjRank G := by exact_mod_cast (by omega : 0 < adjRank G)
  calc randicIndex G ≤ (adjRank G : ℝ) := hR_le_r
    _ = Real.exp (Real.log (adjRank G : ℝ)) := (Real.exp_log hr_pos).symm
    _ ≤ Real.exp (Real.log (spectralRadius G) * p) :=
        Real.exp_le_exp.mpr (by nlinarith)
    _ = (spectralRadius G) ^ p := (Real.rpow_def_of_pos hρ_pos p).symm

/-- **Control Row 2 (`465723`)**: `R ≤ ρ ^ (2 * log r)`. -/
theorem corpus_465723 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    randicIndex G ≤ (spectralRadius G) ^ (2 * Real.log (adjRank G : ℝ)) := by
  have hr2 := adjRank_ge_two G hconn hn
  have hr2' : (2 : ℝ) ≤ adjRank G := by exact_mod_cast hr2
  have hlogr_ge : Real.log 2 ≤ Real.log (adjRank G : ℝ) := Real.log_le_log (by norm_num) hr2'
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  by_cases hρ2 : 2 ≤ spectralRadius G
  · exact control_row234_of_two_le_rho G hconn hn hρ2 (by linarith) (by nlinarith)
  · push Not at hρ2
    by_cases hr10 : 10 ≤ adjRank G
    · have hlog3_gt : (1.098 : ℝ) < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
      exact control_row234_of_tree_ge_ten G hconn hn hρ2 hr10 (by linarith) (by nlinarith)
    · -- Tree with even `r ∈ {2, 4, 6, 8}`: check `r / 2 ≤ 2 * log r`, then use Row 1.
      have htree : G.IsTree := ⟨hconn, isAcyclic_of_spectralRadius_lt_two G hρ2⟩
      obtain ⟨k, hk⟩ := even_adjRank_of_isTree G htree
      have hρ1 := one_le_spectralRadius G hconn hn
      have hexp : (adjRank G : ℝ) / 2 ≤ 2 * Real.log (adjRank G : ℝ) := by
        have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hk_cases with rfl | rfl | rfl | rfl
        · have hr_eq : adjRank G = 2 := by omega
          rw [hr_eq]; push_cast; linarith
        · have hr_eq : adjRank G = 4 := by omega
          rw [hr_eq]; push_cast; rw [Real.log_four_eq]; linarith
        · have hr_eq : adjRank G = 6 := by omega
          rw [hr_eq]; push_cast
          have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
            rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
          rw [h6]; linarith [Real.log_three_gt_d9]
        · have hr_eq : adjRank G = 8 := by omega
          rw [hr_eq]; push_cast
          have h8 : Real.log 8 = 3 * Real.log 2 := by
            rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
          rw [h8]; linarith
      exact le_trans (corpus_79107 G hconn hn) (Real.rpow_le_rpow_of_exponent_le hρ1 hexp)

/-- **Control Row 3 (`465030`)**: `R ≤ ρ ^ (r ^ (log 2))`. -/
theorem corpus_465030 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    randicIndex G ≤ (spectralRadius G) ^ ((adjRank G : ℝ) ^ Real.log 2) := by
  have hr2 := adjRank_ge_two G hconn hn
  have hr2' : (2 : ℝ) ≤ adjRank G := by exact_mod_cast hr2
  have ha_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha_gt : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h3_gt : (1.0986 : ℝ) < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
  have h3_lt : Real.log 3 < 1.0987 := lt_trans Real.log_three_lt_d9 (by norm_num)
  have ha_lt : Real.log 2 < 0.6932 := lt_trans Real.log_two_lt_d9 (by norm_num)
  by_cases hρ2 : 2 ≤ spectralRadius G
  · exact control_row234_of_two_le_rho G hconn hn hρ2
      (Real.one_le_rpow (by linarith) ha_pos.le)
      (log_le_log2_mul_rpow_log2 (by linarith))
  · push Not at hρ2
    by_cases hr10 : 10 ≤ adjRank G
    · have hr10' : (10 : ℝ) ≤ adjRank G := by exact_mod_cast hr10
      exact control_row234_of_tree_ge_ten G hconn hn hρ2 hr10 (by positivity)
        (log_le_half_log3_mul_rpow_log2 hr10')
    · have htree : G.IsTree := ⟨hconn, isAcyclic_of_spectralRadius_lt_two G hρ2⟩
      obtain ⟨k, hk⟩ := even_adjRank_of_isTree G htree
      have hρ1 := one_le_spectralRadius G hconn hn
      have hexp : (adjRank G : ℝ) / 2 ≤ (adjRank G : ℝ) ^ Real.log 2 := by
        have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hk_cases with rfl | rfl | rfl | rfl
        · have hr_eq : adjRank G = 2 := by omega
          rw [hr_eq]; push_cast; norm_num
          exact Real.one_le_rpow (by norm_num) ha_pos.le
        · have hr_eq : adjRank G = 4 := by omega
          rw [hr_eq]; push_cast; norm_num
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.log_four_eq]
          calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
            _ ≤ Real.exp (2 * Real.log 2 * Real.log 2) := Real.exp_le_exp.mpr (by nlinarith)
        · have hr_eq : adjRank G = 6 := by omega
          rw [hr_eq]; push_cast; norm_num
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 6)]
          have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
            rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
          rw [h6]
          calc (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
            _ ≤ Real.exp ((Real.log 2 + Real.log 3) * Real.log 2) :=
                Real.exp_le_exp.mpr (by nlinarith)
        · have hr_eq : adjRank G = 8 := by omega
          rw [hr_eq]; push_cast; norm_num
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 8)]
          have h8 : Real.log 8 = 3 * Real.log 2 := by
            rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
          rw [h8]
          calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
            _ = Real.exp (2 * Real.log 2) := by rw [Real.log_four_eq]
            _ ≤ Real.exp (3 * Real.log 2 * Real.log 2) := Real.exp_le_exp.mpr (by nlinarith)
      exact le_trans (corpus_79107 G hconn hn) (Real.rpow_le_rpow_of_exponent_le hρ1 hexp)

/-- **Control Row 4 (`465563`)**: `R ≤ ρ ^ √(2 * r)`. -/
theorem corpus_465563 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    randicIndex G ≤ (spectralRadius G) ^ Real.sqrt (2 * (adjRank G : ℝ)) := by
  have hr2 := adjRank_ge_two G hconn hn
  have hr2' : (2 : ℝ) ≤ adjRank G := by exact_mod_cast hr2
  by_cases hρ2 : 2 ≤ spectralRadius G
  · have hp1 : 1 ≤ Real.sqrt (2 * (adjRank G : ℝ)) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (2 * (adjRank G : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    exact control_row234_of_two_le_rho G hconn hn hρ2 hp1
      (log_le_log2_mul_sqrt_two_mul (by linarith))
  · push Not at hρ2
    by_cases hr10 : 10 ≤ adjRank G
    · have hr10' : (10 : ℝ) ≤ adjRank G := by exact_mod_cast hr10
      exact control_row234_of_tree_ge_ten G hconn hn hρ2 hr10 (Real.sqrt_nonneg _)
        (log_le_half_log3_mul_sqrt_two hr10')
    · have hρ1 := one_le_spectralRadius G hconn hn
      have hr8 : (adjRank G : ℝ) ≤ 8 := by
        have htree : G.IsTree := ⟨hconn, isAcyclic_of_spectralRadius_lt_two G hρ2⟩
        obtain ⟨k, hk⟩ := even_adjRank_of_isTree G htree
        have : adjRank G ≤ 8 := by omega
        exact_mod_cast this
      have hexp : (adjRank G : ℝ) / 2 ≤ Real.sqrt (2 * (adjRank G : ℝ)) :=
        Real.le_sqrt_of_sq_le (by nlinarith)
      exact le_trans (corpus_79107 G hconn hn) (Real.rpow_le_rpow_of_exponent_le hρ1 hexp)

/-- **Control Row 5 (`438821`)**: `R ≤ r ^ (ρ ^ (log 2))`. -/
theorem corpus_438821 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    randicIndex G ≤ (adjRank G : ℝ) ^ ((spectralRadius G) ^ Real.log 2) := by
  have hdeg := degree_pos_of_connected G hconn hn
  have hr2 := adjRank_ge_two G hconn hn
  have hr2' : (2 : ℝ) ≤ adjRank G := by exact_mod_cast hr2
  have hρ1 := one_le_spectralRadius G hconn hn
  have h2R := two_mul_randicIndex_le_rank_mul_spectralRadius G hdeg
  have ha_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp1 : 1 ≤ (spectralRadius G) ^ Real.log 2 := Real.one_le_rpow hρ1 ha_pos.le
  have hρ_le : spectralRadius G ≤ (2 : ℝ) ^ ((spectralRadius G) ^ Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc spectralRadius G = Real.exp (Real.log (spectralRadius G)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (Real.log 2 * (spectralRadius G) ^ Real.log 2) :=
          Real.exp_le_exp.mpr (log_le_log2_mul_rpow_log2 hρ1)
  have hr_pos : (0 : ℝ) < adjRank G := by linarith
  calc randicIndex G
      ≤ (adjRank G : ℝ) * (spectralRadius G / 2) := by linarith
    _ ≤ (adjRank G : ℝ) * ((2 : ℝ) ^ ((spectralRadius G) ^ Real.log 2 - 1)) := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        exact mul_le_mul_of_nonneg_left (by linarith) hr_pos.le
    _ ≤ (adjRank G : ℝ) * ((adjRank G : ℝ) ^ ((spectralRadius G) ^ Real.log 2 - 1)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by norm_num) hr2' (by linarith)) hr_pos.le
    _ = (adjRank G : ℝ) ^ (1 : ℝ) * (adjRank G : ℝ) ^ ((spectralRadius G) ^ Real.log 2 - 1) := by
        rw [Real.rpow_one]
    _ = (adjRank G : ℝ) ^ (1 + ((spectralRadius G) ^ Real.log 2 - 1)) :=
        (Real.rpow_add hr_pos _ _).symm
    _ = (adjRank G : ℝ) ^ ((spectralRadius G) ^ Real.log 2) := by ring_nf

/-- **Control Row 6 (`442149`)**: `R ≤ r ^ ((log 2) * ρ)`. -/
theorem corpus_442149 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    randicIndex G ≤ (adjRank G : ℝ) ^ (Real.log 2 * spectralRadius G) := by
  have hdeg := degree_pos_of_connected G hconn hn
  have hr2 := adjRank_ge_two G hconn hn
  have hr2' : (2 : ℝ) ≤ adjRank G := by exact_mod_cast hr2
  have hr_pos : (0 : ℝ) < adjRank G := by linarith
  have hρ1 := one_le_spectralRadius G hconn hn
  have ha_gt : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have he_gt : (2.7182 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  by_cases hρ_big : 1 ≤ Real.log 2 * spectralRadius G
  · have h2R := two_mul_randicIndex_le_rank_mul_spectralRadius G hdeg
    have hρ_le : spectralRadius G ≤ (2 : ℝ) ^ (Real.log 2 * spectralRadius G) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hexp := Real.exp_one_mul_le_exp (x := Real.log 2 * (Real.log 2 * spectralRadius G))
      have hea2 : (1 : ℝ) ≤ Real.exp 1 * (Real.log 2) ^ 2 := by nlinarith
      have h1 : spectralRadius G ≤ Real.exp 1 * (Real.log 2 * (Real.log 2 * spectralRadius G)) := by
        have : Real.exp 1 * (Real.log 2 * (Real.log 2 * spectralRadius G)) =
            (Real.exp 1 * (Real.log 2) ^ 2) * spectralRadius G := by ring
        rw [this]; nlinarith
      exact le_trans h1 hexp
    calc randicIndex G
        ≤ (adjRank G : ℝ) * (spectralRadius G / 2) := by linarith
      _ ≤ (adjRank G : ℝ) * ((2 : ℝ) ^ (Real.log 2 * spectralRadius G - 1)) := by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
          exact mul_le_mul_of_nonneg_left (by linarith) hr_pos.le
      _ ≤ (adjRank G : ℝ) * ((adjRank G : ℝ) ^ (Real.log 2 * spectralRadius G - 1)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by norm_num) hr2' (by linarith)) hr_pos.le
      _ = (adjRank G : ℝ) ^ (1 : ℝ) * (adjRank G : ℝ) ^ (Real.log 2 * spectralRadius G - 1) := by
          rw [Real.rpow_one]
      _ = (adjRank G : ℝ) ^ (1 + (Real.log 2 * spectralRadius G - 1)) :=
          (Real.rpow_add hr_pos _ _).symm
      _ = (adjRank G : ℝ) ^ (Real.log 2 * spectralRadius G) := by ring_nf
  · -- `log 2 * ρ < 1` forces `n ∈ {2, 3}` (since `n ≥ 4 → ρ ≥ 144/89 → log 2 * ρ > 1.12`).
    push Not at hρ_big
    have hn_le3 : Fintype.card V ≤ 3 := by
      by_contra h4
      have hρ4 := spectralRadius_ge_144_div_89 G hconn (by omega)
      nlinarith
    by_cases hn2 : Fintype.card V = 2
    · have h2Rn := two_mul_randicIndex_le_order G hdeg
      rw [hn2] at h2Rn
      have hR1 : randicIndex G ≤ 1 := by push_cast at h2Rn; linarith
      exact le_trans hR1 (Real.one_le_rpow (by linarith) (by nlinarith))
    · have hcard3 : Fintype.card V = 3 := by omega
      rcases connected_card_three_cases G hconn hcard3 with ⟨hr_eq, hR_eq, hρ_ge⟩ | ⟨_, _, hρ_ge⟩
      · rw [hr_eq, hR_eq]
        push_cast
        have hs2_gt : (1.414 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        have hexp_half : (1 / 2 : ℝ) ≤ Real.log 2 * spectralRadius G := by nlinarith
        calc Real.sqrt 2 = (2 : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow 2
          _ ≤ (2 : ℝ) ^ (Real.log 2 * spectralRadius G) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_half
      · exfalso; nlinarith

/-- **Control Row 7 (`468264`)**: `R ≤ r ^ (√T / 2)`. -/
theorem corpus_468264 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    randicIndex G ≤ (adjRank G : ℝ) ^ (Real.sqrt (lapTrace G) / 2) := by
  have hdeg := degree_pos_of_connected G hconn hn
  have hr2' : (2 : ℝ) ≤ adjRank G := by exact_mod_cast adjRank_ge_two G hconn hn
  have hT2 := lapTrace_ge_two G hconn hn
  have h2R := two_mul_randicIndex_le_sqrt_rank_mul_trace G hdeg
  exact le_trans (by linarith) (sqrt_mul_div_two_le_rpow_half_sqrt hr2' hT2)

/-- **Control Row 8 (`443648`)**: `R ≤ r ^ (T ^ (1 / 4))`. -/
theorem corpus_443648 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    randicIndex G ≤ (adjRank G : ℝ) ^ ((lapTrace G) ^ (1 / 4 : ℝ)) := by
  have hdeg := degree_pos_of_connected G hconn hn
  have hr2' : (2 : ℝ) ≤ adjRank G := by exact_mod_cast adjRank_ge_two G hconn hn
  have hr_pos : (0 : ℝ) < adjRank G := by linarith
  have hT2 := lapTrace_ge_two G hconn hn
  have hT_pos : 0 < lapTrace G := by linarith
  have h2R := two_mul_randicIndex_le_sqrt_rank_mul_trace G hdeg
  set t := (lapTrace G) ^ (1 / 4 : ℝ)
  have ht1 : 1 ≤ t := Real.one_le_rpow (by linarith) (by norm_num)
  have ht_sq : t ^ 2 = Real.sqrt (lapTrace G) := by
    simp only [t, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
    norm_num
  have hlog2 : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have he1 : (2.7182 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt : Real.sqrt 2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  -- `r ^ t = √r * r ^ (t - 1/2) ≥ √r * 2 ^ (t - 1/2) = (√r / √2) * (exp ((log 2 / 2) * t))^2`.
  have hpow : Real.sqrt (adjRank G : ℝ) * (2 : ℝ) ^ (t - 1 / 2) ≤ (adjRank G : ℝ) ^ t := by
    have hsplit : (adjRank G : ℝ) ^ t = Real.sqrt (adjRank G : ℝ) * (adjRank G : ℝ) ^ (t - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hr_pos]
      congr 1; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num) hr2' (by linarith)) (Real.sqrt_nonneg _)
  have hexp_eq : (2 : ℝ) ^ (t - 1 / 2) = (Real.exp (Real.log 2 * t / 2)) ^ 2 / Real.sqrt 2 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_natCast_mul, ← Real.exp_sub]
    congr 1; push_cast; ring
  have hexp_half := Real.exp_one_mul_le_exp (x := Real.log 2 * t / 2)
  have hsq_exp : (Real.exp 1 * (Real.log 2 * t / 2)) ^ 2 ≤ (Real.exp (Real.log 2 * t / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hexp_half 2
  have hconst : t ^ 2 / 2 ≤ (Real.exp 1 * (Real.log 2 * t / 2)) ^ 2 / Real.sqrt 2 := by
    rw [le_div_iff₀ hs2_pos]
    have h1 : (1.883 : ℝ) < Real.exp 1 * Real.log 2 := by nlinarith
    have h2 : (3.54 : ℝ) < (Real.exp 1 * Real.log 2) ^ 2 := by nlinarith
    have hid : (Real.exp 1 * (Real.log 2 * t / 2)) ^ 2 =
        ((Real.exp 1 * Real.log 2) ^ 2 / 4) * t ^ 2 := by ring
    rw [hid]
    have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith
  have hstep : Real.sqrt (lapTrace G) / 2 ≤ (2 : ℝ) ^ (t - 1 / 2) := by
    rw [← ht_sq, hexp_eq]
    exact le_trans hconst (div_le_div_of_nonneg_right hsq_exp hs2_pos.le)
  calc randicIndex G
      ≤ Real.sqrt ((adjRank G : ℝ) * lapTrace G) / 2 := by linarith
    _ = Real.sqrt (adjRank G : ℝ) * (Real.sqrt (lapTrace G) / 2) := by
        rw [Real.sqrt_mul hr_pos.le]; ring
    _ ≤ Real.sqrt (adjRank G : ℝ) * (2 : ℝ) ^ (t - 1 / 2) :=
        mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg _)
    _ ≤ (adjRank G : ℝ) ^ t := hpow

/-- **Control Row 9 (`495459`)**: `R ≤ T ^ (√r / 2)`. -/
theorem corpus_495459 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    randicIndex G ≤ (lapTrace G) ^ (Real.sqrt (adjRank G : ℝ) / 2) := by
  have hdeg := degree_pos_of_connected G hconn hn
  have hr2' : (2 : ℝ) ≤ adjRank G := by exact_mod_cast adjRank_ge_two G hconn hn
  have hT2 := lapTrace_ge_two G hconn hn
  have h2R := two_mul_randicIndex_le_sqrt_rank_mul_trace G hdeg
  rw [mul_comm (adjRank G : ℝ) (lapTrace G)] at h2R
  exact le_trans (by linarith) (sqrt_mul_div_two_le_rpow_half_sqrt hT2 hr2')

/-- **Control Row 10 (`508536`)**: `R ≤ T ^ (r / 4)`. -/
theorem corpus_508536 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    randicIndex G ≤ (lapTrace G) ^ ((adjRank G : ℝ) / 4) := by
  have hdeg := degree_pos_of_connected G hconn hn
  have hT2 := lapTrace_ge_two G hconn hn
  have hT_pos : 0 < lapTrace G := by linarith
  by_cases hr4 : 4 ≤ adjRank G
  · have hr4' : (4 : ℝ) ≤ adjRank G := by exact_mod_cast hr4
    have hexp : Real.sqrt (adjRank G : ℝ) / 2 ≤ (adjRank G : ℝ) / 4 := by
      have : Real.sqrt (adjRank G : ℝ) ≤ (adjRank G : ℝ) / 2 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by linarith, by nlinarith⟩
      linarith
    exact le_trans (corpus_495459 G hconn hn)
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp)
  · have hr2 := adjRank_ge_two G hconn hn
    have h2R := two_mul_randicIndex_le_sqrt_rank_mul_trace G hdeg
    have hr_le3 : (adjRank G : ℝ) ≤ 3 := by
      have : adjRank G ≤ 3 := by omega
      exact_mod_cast this
    have hR_le_sqrtT : randicIndex G ≤ Real.sqrt (lapTrace G) := by
      have h1 : Real.sqrt ((adjRank G : ℝ) * lapTrace G) ≤ Real.sqrt (4 * lapTrace G) :=
        Real.sqrt_le_sqrt (by nlinarith)
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
      linarith
    have hexp_half : (1 / 2 : ℝ) ≤ (adjRank G : ℝ) / 4 := by
      have : (2 : ℝ) ≤ adjRank G := by exact_mod_cast hr2
      linarith
    calc randicIndex G ≤ Real.sqrt (lapTrace G) := hR_le_sqrtT
      _ = (lapTrace G) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ ≤ (lapTrace G) ^ ((adjRank G : ℝ) / 4) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_half

end ControlsRows1To10

end SpectralGraphs
