module

public import gromov.local_decomp.spacetime_germ.cert_data

@[expose] public section

/-!
Lifting the verified mod-19 rank and nonvanishing certificates (`CertData`, `CertDataI8`, `CertDataBase`)
from `ZMod 19` through `Z6 = ℤ[1/6]` to `ℝ`, proving that the 14-jet of the explicit 7-step null-cone
immersion `mapStep7` at `0` lies in the open good jet domain `U_good 3 ![3, 0, 0, 0] I8 J8 I J`.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Gromov.Targets Gromov.Nash

namespace Gromov.LocalDecomp.SpacetimeGerm

private local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

/-! ### 1. Generic Submatrix Extraction Over Any Field -/

private lemma exists_cols_rank_eq {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n K) {k : ℕ} (hk : k ≤ M.rank) :
    ∃ J : Fin k → n, (M.submatrix id J).rank = k := by
  classical
  let colVec : n → (m → K) := fun j i => M i j
  have hrange : LinearMap.range M.mulVecLin = Submodule.span K (Set.range colVec) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hdecomp : M.mulVecLin v = ∑ j : n, v j • colVec j := by
        ext i
        simp [Matrix.mulVec, dotProduct, colVec, mul_comm]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, colVec, Pi.single_apply]
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range colVec)
  have : Fintype s := Set.fintypeSubset (Set.range colVec) hs_sub
  have hcard_s : Fintype.card s = M.rank := by
    rw [← finrank_span_eq_card hs_li, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
      hs_span, ← hrange, Matrix.finrank_range_mulVecLin]
  let emb : Fin k ↪ s :=
    (Fin.castLEOrderEmb (hcard_s ▸ hk)).toEmbedding.trans (Fintype.equivFin s).symm.toEmbedding
  have hmem (a : Fin k) : ∃ j : n, colVec j = (emb a).val := hs_sub (emb a).property
  let J : Fin k → n := fun a => Classical.choose (hmem a)
  have hJ (a : Fin k) : colVec (J a) = (emb a).val := Classical.choose_spec (hmem a)
  refine ⟨J, le_antisymm ?_ ?_⟩
  · simpa [Fintype.card_fin] using Matrix.rank_le_card_width (M.submatrix id J)
  · have hli_J : LinearIndependent K (fun a : Fin k => (M.submatrix id J).mulVecLin (Pi.single a 1)) := by
      have heq : (fun a : Fin k => (M.submatrix id J).mulVecLin (Pi.single a 1)) =
          fun a => (emb a).val := by
        funext a; rw [← hJ a]; ext i
        simp [Matrix.mulVec, dotProduct, colVec, Pi.single_apply]
      rw [heq]
      exact hs_li.comp emb emb.injective
    let f : Fin k → LinearMap.range (M.submatrix id J).mulVecLin :=
      fun a => ⟨(M.submatrix id J).mulVecLin (Pi.single a 1), ⟨Pi.single a 1, rfl⟩⟩
    have hf_li : LinearIndependent K f := by
      rw [Fintype.linearIndependent_iff] at hli_J ⊢
      intro c hc
      apply hli_J c
      have := congrArg Subtype.val hc
      simpa [f] using this
    rw [← Matrix.finrank_range_mulVecLin]
    simpa [Fintype.card_fin] using hf_li.fintype_card_le_finrank

/-- Any matrix over a field of rank `≥ k` has an invertible `k × k` submatrix. -/
theorem exists_submatrix_det_ne_zero_of_rank_ge {K : Type*} [Field K]
    {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n K) {k : ℕ} (hk : k ≤ M.rank) :
    ∃ (I : Fin k → m) (J : Fin k → n), (M.submatrix I J).det ≠ 0 := by
  classical
  obtain ⟨J, hJ⟩ := exists_cols_rank_eq M hk
  have hT : k ≤ (M.submatrix id J)ᵀ.rank := by rw [Matrix.rank_transpose, hJ]
  obtain ⟨I, hI⟩ := exists_cols_rank_eq (M.submatrix id J)ᵀ hT
  have hsub_eq : ((M.submatrix id J)ᵀ).submatrix id I = (M.submatrix I J)ᵀ := by
    ext a b; rfl
  rw [hsub_eq, Matrix.rank_transpose] at hI
  refine ⟨I, J, ?_⟩
  intro hdet
  obtain ⟨v, hv_ne, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hker0 : LinearMap.ker (M.submatrix I J).mulVecLin = ⊥ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (M.submatrix I J).mulVecLin
    rw [Matrix.finrank_range_mulVecLin, hI, Module.finrank_fintype_fun_eq_card K, Fintype.card_fin] at hrn
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hmem : v ∈ LinearMap.ker (M.submatrix I J).mulVecLin := hAv
  rw [hker0, Submodule.mem_bot] at hmem
  exact hv_ne hmem

/-! ### 2. Lifting Nonvanishing from `ZMod 19` via `Z6` to `ℝ` -/

private lemma lift_ne_zero_Z6 {x : Z6} (h : phi19 x ≠ 0) : phiReal x ≠ 0 := by
  have hx : x ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  intro hr
  exact hx (phiReal_injective (by rw [hr, map_zero]))

private lemma lift_det_ne_zero_Z6 {k : ℕ} {A : Matrix (Fin k) (Fin k) Z6}
    (h : (A.map phi19).det ≠ 0) : (A.map phiReal).det ≠ 0 := by
  have h19 : phi19 A.det ≠ 0 := by
    rwa [RingHom.map_det]
  have hR := lift_ne_zero_Z6 h19
  rwa [RingHom.map_det] at hR

/-! ### 3. Exact `Z6` Specialization of `B0` and Main `U_good` Existence Theorem -/

private def B0_Z6 (s : Fin 10) (c : Fin 3) : Z6 :=
  b_alg inv2_Z6 inv6_Z6 A0inv_Z6 s c 0

private lemma phi19_B0_Z6 (s : Fin 10) (c : Fin 3) : phi19 (B0_Z6 s c) = B0_19 s c := by
  unfold B0_Z6 B0_19 A0inv_19
  rw [map_b_alg phi19 inv2_Z6 inv6_Z6 A0inv_Z6 s c 0, phi19_inv2, phi19_inv6]

private lemma phiReal_B0_Z6 (s : Fin 10) (c : Fin 3) :
    phiReal (B0_Z6 s c) = B0_jet (jet 14 mapStep7 0) s c := by
  unfold B0_Z6 B0_jet
  have h := B_der_mapStep7_zero_eq s c (α := 0) (by rw [miDeg_zero]; omega)
  have hfact : miFact (0 : Fin 4 → ℕ) = 1 := by simp [miFact]
  rw [hfact] at h
  simpa using h.symm

/-- **Main Lower-Bound & Open-Jet-Domain Theorem**:
there exist explicit index tuples `(I8, J8)` (`119 × 119` minor of `I8_mat`) and `(I, J)`
(`5364 × 5364` minor of `M_jet`) such that `jet 14 mapStep7 0 ∈ U_good 3 ![3, 0, 0, 0] I8 J8 I J`. -/
theorem exists_U_good_mapStep7_zero :
    ∃ (I8 : Fin 119 → HomMI 8) (J8 : Fin 119 → Fin 4 × HomMI 5)
      (I : Fin 5364 → RowIdx) (J : Fin 5364 → ColIdx),
      jet 14 mapStep7 0 ∈ U_good 3 ![3, 0, 0, 0] I8 J8 I J := by
  -- 1. Extract invertible 119×119 minor of `I8_mat B0_19` and lift to ℝ
  obtain ⟨I8, J8, hI8_19⟩ := exists_submatrix_det_ne_zero_of_rank_ge (I8_mat B0_19) rank_I8_mod19
  have hI8_map19 : ((I8_mat B0_Z6).submatrix I8 J8).map phi19 = (I8_mat B0_19).submatrix I8 J8 := by
    ext a b
    have h := congrFun (congrFun (map_I8_mat phi19 B0_Z6) (I8 a)) (J8 b)
    simpa [Matrix.map_apply, Matrix.submatrix_apply, phi19_B0_Z6] using h
  have hI8_mapR : ((I8_mat B0_Z6).submatrix I8 J8).map phiReal =
      (I8_mat (B0_jet (jet 14 mapStep7 0))).submatrix I8 J8 := by
    ext a b
    have h := congrFun (congrFun (map_I8_mat phiReal B0_Z6) (I8 a)) (J8 b)
    simpa [Matrix.map_apply, Matrix.submatrix_apply, phiReal_B0_Z6] using h
  have hI8_R : ((I8_mat (B0_jet (jet 14 mapStep7 0))).submatrix I8 J8).det ≠ 0 := by
    rw [← hI8_mapR]
    exact lift_det_ne_zero_Z6 (by rwa [hI8_map19])
  -- 2. Extract invertible 5364×5364 minor of `M_19` and lift to ℝ
  obtain ⟨I, J, hM_19⟩ := exists_submatrix_det_ne_zero_of_rank_ge M_19 rank_M_19
  have hM_map19 : ((M_alg inv2_Z6 inv6_Z6 A0inv_Z6).submatrix I J).map phi19 = M_19.submatrix I J := by
    ext a b
    have h := congrFun (congrFun map_M_alg_phi19 (I a)) (J b)
    simpa [Matrix.map_apply, Matrix.submatrix_apply] using h
  have hM_mapR : ((M_alg inv2_Z6 inv6_Z6 A0inv_Z6).submatrix I J).map phiReal =
      (M_jet (jet 14 mapStep7 0)).submatrix I J := by
    ext a b
    have h := congrFun (congrFun M_jet_mapStep7_zero_eq (I a)) (J b)
    simpa [Matrix.map_apply, Matrix.submatrix_apply] using h.symm
  have hM_R : ((M_jet (jet 14 mapStep7 0)).submatrix I J).det ≠ 0 := by
    rw [← hM_mapR]
    exact lift_det_ne_zero_Z6 (by rwa [hM_map19])
  -- 3. Lift `(w_19 3).coeff (miToFinsupp ![3, 0, 0, 0]) ≠ 0` to ℝ
  have hw_19_eq : phi19 ((w_vec (P_poly B0_Z6) 3).coeff (miToFinsupp ![3, 0, 0, 0])) =
      (w_19 3).coeff (miToFinsupp ![3, 0, 0, 0]) := by
    rw [← MvPolynomial.coeff_map, map_w_vec]
    simp only [phi19_B0_Z6, w_19, P_19]
  have hw_R_eq : phiReal ((w_vec (P_poly B0_Z6) 3).coeff (miToFinsupp ![3, 0, 0, 0])) =
      (w_vec (P_poly (B0_jet (jet 14 mapStep7 0))) 3).coeff (miToFinsupp ![3, 0, 0, 0]) := by
    rw [← MvPolynomial.coeff_map, map_w_vec]
    simp only [phiReal_B0_Z6]
  have hw_R : (w_vec (P_poly (B0_jet (jet 14 mapStep7 0))) 3).coeff (miToFinsupp ![3, 0, 0, 0]) ≠ 0 := by
    rw [← hw_R_eq]
    exact lift_ne_zero_Z6 (by rw [hw_19_eq]; exact w3_coeff_3000_mod19)
  -- 4. Package into `U_good`
  exact ⟨I8, J8, I, J, ⟨⟨jet14_mapStep7_zero_mem_U0_14, hw_R, hI8_R⟩, hM_R⟩⟩

end Gromov.LocalDecomp.SpacetimeGerm
end
