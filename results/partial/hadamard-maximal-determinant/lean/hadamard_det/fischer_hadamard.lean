module
public import hadamard_det.statement
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section
noncomputable section

/-!
# Fischer's Block Inequality, Hadamard's Determinant Bound & Congruence Obstructions

Reusable matrix-inequality toolkit for positive-semidefinite and `±1` matrices:
1. `isHermitian_trace_mul_self_eq_sum_sq`: `Tr(M²) = ∑ i, λ_i²`.
2. `posSemidef_det_le_of_sub`: Loewner monotonicity `0 ≤ S ≤ D → det S ≤ det D`.
3. `fischer_fromBlocks` & `fischer_partition`: Fischer's block-determinant inequality
   `det M ≤ det M_{S,S} · det M_{Sᶜ,Sᶜ}` for every `PosSemidef` matrix `M`.
4. `posSemidef_det_le_prod_diag`: Hadamard's inequality `det M ≤ ∏ i, M i i`.
5. `hadamard_det_sq_le_prod_row_sq` & `hadamard_sign_bound`: `(det A)² ≤ n^n` for all
   `±1` matrices, with exact equality characterization `hadamard_sign_eq_iff`.
6. `two_pow_sub_one_dvd_det`: `2^{n-1} ∣ det A` for all integer `±1` matrices (`n ≥ 1`).
7. `hadamard_order_dvd_four`: Every Hadamard matrix of order `n ≥ 3` satisfies `4 ∣ n`.
-/

namespace HadamardDet
open scoped Matrix
open Matrix

/-! ### 1. Spectral Identities and Loewner Monotonicity of Determinant -/

private lemma real_unitary_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℝ) : (U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)ᵀ = 1 := by
  have h := (Unitary.mem_iff.mp U.property).2
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma real_transpose_mul_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℝ) : (U : Matrix ι ι ℝ)ᵀ * (U : Matrix ι ι ℝ) = 1 := by
  have h := (Unitary.mem_iff.mp U.property).1
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma real_spectral_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix ι ι ℝ) *
      Matrix.diagonal hM.eigenvalues * (hM.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  have hs := hM.spectral_theorem
  simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hs

/-- For any real symmetric (Hermitian) matrix `M`, `Tr(M * M) = ∑ i, (λ_i)^2`. -/
theorem isHermitian_trace_mul_self_eq_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    (M * M).trace = ∑ i : ι, (hM.eigenvalues i) ^ 2 := by
  set U : Matrix ι ι ℝ := ↑hM.eigenvectorUnitary
  set D : Matrix ι ι ℝ := Matrix.diagonal hM.eigenvalues
  have hU1 : Uᵀ * U = 1 := real_transpose_mul_unitary hM.eigenvectorUnitary
  have hspec : M = U * D * Uᵀ := real_spectral_eq hM
  have hMM : M * M = U * (D * D) * Uᵀ := by
    calc M * M = (U * D * Uᵀ) * (U * D * Uᵀ) := by rw [hspec]
      _ = U * D * (Uᵀ * U) * D * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᵀ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hMM, Matrix.trace_mul_cycle, hU1, Matrix.one_mul]
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sq]

/-- Positive-definite perturbation `M + ε • 1` of any `PosSemidef` matrix `M`. -/
lemma posDef_add_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (M + ε • (1 : Matrix ι ι ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hM.isHermitian.add (by simp [Matrix.IsHermitian]), fun v hv => ?_⟩
  have h1 : 0 ≤ dotProduct (star v) (M *ᵥ v) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 v
  have h2 : 0 < dotProduct v v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    star_trivial, smul_eq_mul]
  have h1' : 0 ≤ dotProduct v (M *ᵥ v) := by simpa [star_trivial] using h1
  nlinarith

/-- Loewner monotonicity for positive-definite `D`: if `0 ≤ S ≤ D`, then `det S ≤ det D`. -/
theorem posSemidef_det_le_of_sub_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S D : Matrix ι ι ℝ} (hS : S.PosSemidef) (hDS : (D - S).PosSemidef) (hD : D.PosDef) :
    S.det ≤ D.det := by
  set U : Matrix ι ι ℝ := ↑hD.isHermitian.eigenvectorUnitary
  set ev : ι → ℝ := hD.isHermitian.eigenvalues
  have hev_pos : ∀ i, 0 < ev i := hD.eigenvalues_pos
  have hU1 : Uᵀ * U = 1 := real_transpose_mul_unitary hD.isHermitian.eigenvectorUnitary
  have hU2 : U * Uᵀ = 1 := real_unitary_mul_transpose hD.isHermitian.eigenvectorUnitary
  have hD_spec : D = U * diagonal ev * Uᵀ := real_spectral_eq hD.isHermitian
  set Dr : Matrix ι ι ℝ := diagonal (fun i => Real.sqrt (ev i))
  set Di : Matrix ι ι ℝ := diagonal (fun i => (Real.sqrt (ev i))⁻¹)
  set R : Matrix ι ι ℝ := U * Dr * Uᵀ
  set Rinv : Matrix ι ι ℝ := U * Di * Uᵀ
  have hR_symm : Rᵀ = R := by
    simp only [R, Dr, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hRinv_symm : Rinvᵀ = Rinv := by
    simp only [Rinv, Di, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hDrDr : Dr * Dr = diagonal ev := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact Real.mul_self_sqrt (hev_pos i).le
  have hDrDi : Dr * Di = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i => Real.sqrt (ev i) * (Real.sqrt (ev i))⁻¹) = fun _ => (1 : ℝ) := by
      ext i; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hev_pos i)).ne'
    rw [h1, Matrix.diagonal_one]
  have hRR : R * R = D := by
    calc R * R = U * Dr * (Uᵀ * U) * Dr * Uᵀ := by simp only [R, Matrix.mul_assoc]
      _ = U * (Dr * Dr) * Uᵀ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal ev * Uᵀ := by rw [hDrDr]
      _ = D := hD_spec.symm
  have hR_Rinv : R * Rinv = 1 := by
    calc R * Rinv = U * Dr * (Uᵀ * U) * Di * Uᵀ := by simp only [R, Rinv, Matrix.mul_assoc]
      _ = U * (Dr * Di) * Uᵀ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by rw [hDrDi]
      _ = 1 := by rw [Matrix.mul_one, hU2]
  have hRinv_R : Rinv * R = 1 := by
    have h := congrArg Matrix.transpose hR_Rinv
    rw [Matrix.transpose_mul, Matrix.transpose_one, hR_symm, hRinv_symm] at h
    exact h
  set K : Matrix ι ι ℝ := Rinv * S * Rinv
  have hK_psd : K.PosSemidef := by
    have h := hS.conjTranspose_mul_mul_same Rinv
    simpa only [K, Matrix.conjTranspose_eq_transpose_of_trivial, hRinv_symm] using h
  have h1K_eq : (1 : Matrix ι ι ℝ) - K = Rinv * (D - S) * Rinv := by
    have hRDR : Rinv * D * Rinv = 1 := by
      calc Rinv * D * Rinv = Rinv * (R * R) * Rinv := by rw [hRR]
        _ = (Rinv * R) * (R * Rinv) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hRinv_R, hR_Rinv, Matrix.mul_one]
    simp only [K, Matrix.mul_sub, Matrix.sub_mul, hRDR]
  have h1K_psd : ((1 : Matrix ι ι ℝ) - K).PosSemidef := by
    rw [h1K_eq]
    have h := hDS.conjTranspose_mul_mul_same Rinv
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hRinv_symm] using h
  have hK_det_le : K.det ≤ 1 := by
    have hdetK : K.det = ∏ i : ι, hK_psd.isHermitian.eigenvalues i := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hK_psd.isHermitian.det_eq_prod_eigenvalues
    rw [hdetK]
    have hev_le : ∀ i : ι, hK_psd.isHermitian.eigenvalues i ≤ 1 := fun i => by
      let v : ι → ℝ := (hK_psd.isHermitian.eigenvectorBasis i : EuclideanSpace ℝ ι)
      have hKv : K *ᵥ v = hK_psd.isHermitian.eigenvalues i • v := by
        simpa [v] using hK_psd.isHermitian.mulVec_eigenvectorBasis i
      have hv_norm : dotProduct v v = 1 := by
        have h1 : ‖hK_psd.isHermitian.eigenvectorBasis i‖ = 1 :=
          hK_psd.isHermitian.eigenvectorBasis.orthonormal.1 i
        have h2 := congrArg (fun t : ℝ => t ^ 2) h1
        rw [EuclideanSpace.norm_sq_eq] at h2
        simpa [v, dotProduct, sq] using h2
      have hnn : 0 ≤ dotProduct (star v) (((1 : Matrix ι ι ℝ) - K) *ᵥ v) :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp h1K_psd).2 v
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hKv, dotProduct_sub, dotProduct_smul,
        star_trivial, hv_norm, smul_eq_mul, mul_one] at hnn
      linarith
    have hprod_le : ∀ s : Finset ι, ∏ i ∈ s, hK_psd.isHermitian.eigenvalues i ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hs_nn : 0 ≤ ∏ i ∈ s, hK_psd.isHermitian.eigenvalues i :=
          Finset.prod_nonneg fun i _ => hK_psd.eigenvalues_nonneg i
        have ha_nn : 0 ≤ hK_psd.isHermitian.eigenvalues a := hK_psd.eigenvalues_nonneg a
        nlinarith [hev_le a]
    exact hprod_le Finset.univ
  have hS_eq : S = R * K * R := by
    calc S = 1 * S * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (R * Rinv) * S * (Rinv * R) := by rw [hR_Rinv, hRinv_R]
      _ = R * K * R := by simp only [K, Matrix.mul_assoc]
  have hS_det : S.det = D.det * K.det := by
    calc S.det = (R * K * R).det := by rw [hS_eq]
      _ = R.det * K.det * R.det := by rw [Matrix.det_mul, Matrix.det_mul]
      _ = (R.det * R.det) * K.det := by ring
      _ = (R * R).det * K.det := by rw [Matrix.det_mul R R]
      _ = D.det * K.det := by rw [hRR]
  rw [hS_det]
  have hD_pos : 0 < D.det := hD.det_pos
  nlinarith

/-- General Loewner monotonicity for `PosSemidef` matrices: `0 ≤ S ≤ D → det S ≤ det D`. -/
theorem posSemidef_det_le_of_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S D : Matrix ι ι ℝ} (hS : S.PosSemidef) (hDS : (D - S).PosSemidef) :
    S.det ≤ D.det := by
  have hlim : Filter.Tendsto (fun ε : ℝ => (D + ε • (1 : Matrix ι ι ℝ)).det)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds D.det) := by
    have hcont : Continuous (fun ε : ℝ => (D + ε • (1 : Matrix ι ι ℝ)).det) :=
      continuous_id.matrix_det.comp (continuous_const.add (continuous_id.smul continuous_const))
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hD_psd : D.PosSemidef := by
    have h := hS.add hDS
    rwa [add_sub_cancel] at h
  have hDε : (D + ε • (1 : Matrix ι ι ℝ)).PosDef := posDef_add_smul_one hD_psd hε
  have hsub : (D + ε • (1 : Matrix ι ι ℝ) - S).PosSemidef := by
    have heq : D + ε • (1 : Matrix ι ι ℝ) - S = (D - S) + ε • (1 : Matrix ι ι ℝ) := by abel
    rw [heq]
    exact (posDef_add_smul_one hDS hε).posSemidef
  exact posSemidef_det_le_of_sub_posDef hS hsub hDε

/-! ### 2. Fischer's Block Inequality and Hadamard's Determinant Inequality -/

/-- **Fischer's Block-Determinant Inequality** for a `PosSemidef` `2 × 2` block matrix. -/
theorem fischer_fromBlocks {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    {A : Matrix m m ℝ} {B : Matrix m k ℝ} {D : Matrix k k ℝ}
    (hM : (Matrix.fromBlocks A B Bᵀ D).PosSemidef) :
    (Matrix.fromBlocks A B Bᵀ D).det ≤ A.det * D.det := by
  have hpos_case : ∀ {A' : Matrix m m ℝ} {B' : Matrix m k ℝ} {D' : Matrix k k ℝ},
      (Matrix.fromBlocks A' B' B'ᵀ D').PosDef →
      (Matrix.fromBlocks A' B' B'ᵀ D').det ≤ A'.det * D'.det := by
    intro A' B' D' hpd
    have hA' : A'.PosDef := by
      have h := hpd.submatrix Sum.inl_injective
      have hsub : (Matrix.fromBlocks A' B' B'ᵀ D').submatrix Sum.inl Sum.inl = A' := by
        ext i j; rfl
      rwa [hsub] at h
    let : Invertible A' := hA'.isUnit.invertible
    rw [Matrix.det_fromBlocks₁₁ A' B' B'ᵀ D']
    have hschur : (D' - B'ᵀ * A'⁻¹ * B').PosSemidef := by
      have hiff := Matrix.PosDef.fromBlocks₁₁ B' D' hA'
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hiff.mp hpd.posSemidef
    have hinv_eq : ⅟A' = A'⁻¹ := Matrix.invOf_eq_nonsing_inv A'
    rw [hinv_eq]
    have hsub : (D' - (D' - B'ᵀ * A'⁻¹ * B')).PosSemidef := by
      have heq : D' - (D' - B'ᵀ * A'⁻¹ * B') = B'ᵀ * A'⁻¹ * B' := by abel
      rw [heq]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hA'.inv.posSemidef.conjTranspose_mul_mul_same B'
    have hdet_le : (D' - B'ᵀ * A'⁻¹ * B').det ≤ D'.det :=
      posSemidef_det_le_of_sub hschur hsub
    exact mul_le_mul_of_nonneg_left hdet_le hA'.det_pos.le
  have hblk_eq : ∀ ε : ℝ, Matrix.fromBlocks (A + ε • 1) B Bᵀ (D + ε • 1) =
      Matrix.fromBlocks A B Bᵀ D + ε • (1 : Matrix (m ⊕ k) (m ⊕ k) ℝ) := fun ε => by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
  have hlim_l : Filter.Tendsto (fun ε : ℝ =>
      (Matrix.fromBlocks (A + ε • 1) B Bᵀ (D + ε • 1)).det)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Matrix.fromBlocks A B Bᵀ D).det) := by
    have hcont : Continuous (fun ε : ℝ =>
        (Matrix.fromBlocks (A + ε • 1) B Bᵀ (D + ε • 1)).det) := by
      simp_rw [hblk_eq]
      exact continuous_id.matrix_det.comp (continuous_const.add (continuous_id.smul continuous_const))
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim_r : Filter.Tendsto (fun ε : ℝ => (A + ε • 1).det * (D + ε • 1).det)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (A.det * D.det)) := by
    have hcontA : Continuous (fun ε : ℝ => (A + ε • 1).det) :=
      continuous_id.matrix_det.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hcontD : Continuous (fun ε : ℝ => (D + ε • 1).det) :=
      continuous_id.matrix_det.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hcont : Continuous (fun ε : ℝ => (A + ε • 1).det * (D + ε • 1).det) := hcontA.mul hcontD
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hlim_l hlim_r ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hpd_eps : (Matrix.fromBlocks (A + ε • 1) B Bᵀ (D + ε • 1)).PosDef := by
    rw [hblk_eq ε]
    exact posDef_add_smul_one hM hε
  exact hpos_case hpd_eps

/-- **Fischer's Partition Inequality** for any index bipartition `p : ι → Prop`. -/
theorem fischer_partition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (p : ι → Prop) [DecidablePred p] :
    M.det ≤
      (M.submatrix (fun i : {x : ι // p x} => i.1) (fun i : {x : ι // p x} => i.1)).det *
      (M.submatrix (fun i : {x : ι // ¬ p x} => i.1) (fun i : {x : ι // ¬ p x} => i.1)).det := by
  let e : ι ≃ {x : ι // p x} ⊕ {x : ι // ¬ p x} := (Equiv.sumCompl p).symm
  let A : Matrix {x : ι // p x} {x : ι // p x} ℝ :=
    M.submatrix (fun i => i.1) (fun i => i.1)
  let B : Matrix {x : ι // p x} {x : ι // ¬ p x} ℝ :=
    M.submatrix (fun i => i.1) (fun j => j.1)
  let D : Matrix {x : ι // ¬ p x} {x : ι // ¬ p x} ℝ :=
    M.submatrix (fun i => i.1) (fun i => i.1)
  have hre : Matrix.reindex e e M = Matrix.fromBlocks A B Bᵀ D := by
    ext r c
    rcases r with i | i <;> rcases c with j | j <;>
      simp [e, A, B, D, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
    have hij := congrFun (congrFun hM.isHermitian.eq j.1) i.1
    simpa only [Matrix.conjTranspose_apply, star_trivial] using hij
  have hre_psd : (Matrix.fromBlocks A B Bᵀ D).PosSemidef := by
    rw [← hre]
    exact hM.submatrix e.symm
  have hdet_eq : M.det = (Matrix.fromBlocks A B Bᵀ D).det := by
    rw [← hre, Matrix.det_reindex_self]
  rw [hdet_eq]
  exact fischer_fromBlocks hre_psd

/-- **Hadamard's Inequality for Positive-Semidefinite Matrices**:
Every real `PosSemidef` matrix `M` satisfies `det M ≤ ∏ i, M i i`. -/
theorem posSemidef_det_le_prod_diag : ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ},
    M.PosSemidef → M.det ≤ ∏ i : Fin n, M i i
  | 0, _, _ => by simp
  | n + 1, M, hM => by
    let p : Fin (n + 1) → Prop := fun i => i = 0
    have hf := fischer_partition hM p
    let e0 : Fin 1 ≃ {x : Fin (n + 1) // p x} :=
      { toFun := fun _ => ⟨0, rfl⟩
        invFun := fun _ => 0
        left_inv := fun i => Fin.ext (by omega)
        right_inv := fun ⟨x, hx⟩ => Subtype.ext hx.symm }
    let eS : Fin n ≃ {x : Fin (n + 1) // ¬ p x} :=
      { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
        invFun := fun x => x.1.pred x.2
        left_inv := fun i => Fin.pred_succ i
        right_inv := fun ⟨x, hx⟩ => Subtype.ext (Fin.succ_pred x hx) }
    let M0 : Matrix (Fin 1) (Fin 1) ℝ := M.submatrix (fun _ => 0) (fun _ => 0)
    let Mtail : Matrix (Fin n) (Fin n) ℝ := M.submatrix Fin.succ Fin.succ
    have hdet0 : (M.submatrix (fun i : {x : Fin (n + 1) // p x} => i.1)
        (fun i : {x : Fin (n + 1) // p x} => i.1)).det = M 0 0 := by
      have hre : (M.submatrix (fun i : {x : Fin (n + 1) // p x} => i.1)
          (fun i : {x : Fin (n + 1) // p x} => i.1)).det = M0.det := by
        rw [← Matrix.det_reindex_self e0.symm]
        congr 1
      rw [hre, Matrix.det_fin_one]; rfl
    have hdetS : (M.submatrix (fun i : {x : Fin (n + 1) // ¬ p x} => i.1)
        (fun i : {x : Fin (n + 1) // ¬ p x} => i.1)).det = Mtail.det := by
      rw [← Matrix.det_reindex_self eS.symm]
      congr 1
    have hstep : M.det ≤ M 0 0 * Mtail.det := by
      refine hf.trans_eq ?_
      convert congrArg₂ (· * ·) hdet0 hdetS
    have hMtail : Mtail.PosSemidef := hM.submatrix Fin.succ
    have hih := posSemidef_det_le_prod_diag hMtail
    have h0nn : 0 ≤ M 0 0 := by
      have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (Pi.single 0 1)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this
    rw [Fin.prod_univ_succ]
    calc M.det ≤ M 0 0 * Mtail.det := hstep
      _ ≤ M 0 0 * ∏ i : Fin n, Mtail i i := mul_le_mul_of_nonneg_left hih h0nn
      _ = M 0 0 * ∏ i : Fin n, M i.succ i.succ := rfl

/-- **Hadamard's General Determinant Inequality**:
For EVERY real `n × n` matrix `A`, `(det A)² ≤ ∏ i, ∑ j, (A i j)²`. -/
theorem hadamard_det_sq_le_prod_row_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (A.det) ^ 2 ≤ ∏ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
  have hpsd : (A * Aᵀ).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self Aᵀ
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using h
  have hdet : (A * Aᵀ).det = (A.det) ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  rw [← hdet]
  refine (posSemidef_det_le_prod_diag hpsd).trans_eq ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- **Hadamard's Bound for `±1` Matrices** (ProofAtlas `#372`):
Every `±1` matrix `A` of order `n` satisfies `(det A)² ≤ n^n`. -/
theorem hadamard_sign_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSignMatrix A) :
    (A.det) ^ 2 ≤ (n : ℝ) ^ n := by
  refine (hadamard_det_sq_le_prod_row_sq A).trans_eq ?_
  have hrow : ∀ i : Fin n, (∑ j : Fin n, (A i j) ^ 2) = (n : ℝ) := fun i => by
    have h1 : ∀ j : Fin n, (A i j) ^ 2 = 1 := fun j => hA.sq_eq_one i j
    simp [h1]
  simp [hrow]

/-- **Exact Equality Characterization**: For `n ≥ 1` and a `±1` matrix `A`,
`(det A)² = n^n` if and only if `A` is a Hadamard matrix (`A * Aᵀ = n • 1`). -/
theorem hadamard_sign_eq_iff {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSignMatrix A) :
    (A.det) ^ 2 = (n : ℝ) ^ n ↔ IsHadamard A := by
  constructor
  · intro heq
    refine ⟨hA, ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    set G : Matrix (Fin n) (Fin n) ℝ := A * Aᵀ
    have hG_psd : G.PosSemidef := by
      have h := Matrix.posSemidef_conjTranspose_mul_self Aᵀ
      simpa only [G, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using h
    set ev : Fin n → ℝ := hG_psd.isHermitian.eigenvalues
    have hev_nn : ∀ i, 0 ≤ ev i := hG_psd.eigenvalues_nonneg
    have hprod : ∏ i : Fin n, ev i = (n : ℝ) ^ n := by
      have hd : G.det = ∏ i : Fin n, ev i := by
        simpa only [ev, RCLike.ofReal_real_eq_id, id_eq] using
          hG_psd.isHermitian.det_eq_prod_eigenvalues
      rw [← hd]
      simpa only [G, Matrix.det_mul, Matrix.det_transpose, ← sq] using heq
    have hev_pos : ∀ i, 0 < ev i := by
      intro i
      by_contra hle
      have h0 : ev i = 0 := le_antisymm (not_lt.mp hle) (hev_nn i)
      have hp0 : ∏ j : Fin n, ev j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
      rw [hprod] at hp0
      exact (pow_pos hn_pos n).ne' hp0
    have hsum : ∑ i : Fin n, ev i = (n : ℝ) * n := by
      have ht : G.trace = ∑ i : Fin n, ev i := by
        simpa only [ev, RCLike.ofReal_real_eq_id, id_eq] using
          hG_psd.isHermitian.trace_eq_sum_eigenvalues
      rw [← ht]
      simp [G, Matrix.trace, Matrix.diag, hA.gram_diag]
    have hterm_nn : ∀ i : Fin n, 0 ≤ ev i / n - 1 - Real.log (ev i / n) := fun i => by
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hev_pos i) hn_pos)
      linarith
    have hsum_zero : ∑ i : Fin n, (ev i / n - 1 - Real.log (ev i / n)) = 0 := by
      have hsum_log : ∑ i : Fin n, Real.log (ev i / n) = 0 := by
        rw [← Real.log_prod fun i _ => (div_pos (hev_pos i) hn_pos).ne']
        have hpr : ∏ i : Fin n, (ev i / n) = 1 := by
          rw [Finset.prod_div_distrib, hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            div_self (pow_pos hn_pos n).ne']
        rw [hpr, Real.log_one]
      have hsum_div : ∑ i : Fin n, (ev i / (n : ℝ)) = n := by
        rw [← Finset.sum_div, hsum, mul_div_cancel_right₀ _ hn_pos.ne']
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsum_div, hsum_log, sub_self]
    have hev_eq : ∀ i : Fin n, ev i = n := by
      intro i
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm_nn j).mp hsum_zero i
        (Finset.mem_univ i)
      have hlog_eq : Real.log (ev i / n) = ev i / n - 1 := by linarith
      have hratio : ev i / n = 1 := by
        by_contra hne
        have hlt := Real.log_lt_sub_one_of_pos (div_pos (hev_pos i) hn_pos) hne
        linarith
      exact (div_eq_one_iff_eq hn_pos.ne').mp hratio
    set U : Matrix (Fin n) (Fin n) ℝ := ↑hG_psd.isHermitian.eigenvectorUnitary
    have hU2 : U * Uᵀ = 1 := real_unitary_mul_transpose hG_psd.isHermitian.eigenvectorUnitary
    have hspec : G = U * Matrix.diagonal ev * Uᵀ := real_spectral_eq hG_psd.isHermitian
    have hdiag : Matrix.diagonal ev = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; simp [Matrix.diagonal, Matrix.one_apply, hev_eq]
    calc G = U * Matrix.diagonal ev * Uᵀ := hspec
      _ = U * ((n : ℝ) • 1) * Uᵀ := by rw [hdiag]
      _ = (n : ℝ) • (U * Uᵀ) := by simp
      _ = (n : ℝ) • 1 := by rw [hU2]
  · intro hH
    have hdet : (A * Aᵀ).det = ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).det :=
      congrArg Matrix.det hH.2
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_smul, Matrix.det_one,
      Fintype.card_fin, mul_one] at hdet
    exact hdet

/-! ### 3. Integer Divisibility `2^{n-1} ∣ det A` and Hadamard Order Obstruction `4 ∣ n` -/

/-- For every `n ≥ 1` and integer `±1` matrix `A`, `2^{n-1} ∣ det A`.
Proof: subtract row `0` from rows `1, ..., n-1`; every entry in those `n-1` rows becomes even. -/
theorem two_pow_sub_one_dvd_det {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsIntSignMatrix A) :
    (2 : ℤ) ^ (n - 1) ∣ A.det := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
      Matrix.of fun i j => if i = 0 then A 0 j else A i j - A 0 j
    let C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
      Matrix.of fun i j => if i = 0 then A 0 j else (A i j - A 0 j) / 2
    have hB_det : B.det = A.det := by
      let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
        Matrix.of fun i j => if i = j then 1 else if j = 0 then -1 else 0
      have hLA : L * A = B := by
        ext i j
        simp only [Matrix.mul_apply, L, B, Matrix.of_apply]
        by_cases hi : i = 0
        · subst hi
          rw [Finset.sum_eq_single 0]
          · simp
          · intro k _ hk; simp [hk, hk.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ 0⟩)]
          have hrest : ∑ k ∈ (Finset.univ.erase i).erase 0,
              (if i = k then (1 : ℤ) else if k = 0 then -1 else 0) * A k j = 0 :=
            Finset.sum_eq_zero fun k hk => by
              have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
              have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              simp [hki.symm, hk0]
          rw [hrest, add_zero]
          simp [hi, sub_eq_add_neg]
      have hL_tri : L.IsLowerTriangular := by
        intro i j hij
        have hne : i ≠ j := ne_of_lt hij
        have hj0 : j ≠ 0 := by
          intro h0; subst h0; exact Nat.not_lt_zero i.1 hij
        simp [L, hne, hj0]
      have hL_det : L.det = 1 := by
        rw [Matrix.det_of_isLowerTriangular L hL_tri]
        simp [L]
      rw [← hLA, Matrix.det_mul, hL_det, one_mul]
    have hBC : B = Matrix.diagonal (fun i : Fin (m + 1) => if i = 0 then (1 : ℤ) else 2) * C := by
      ext i j
      simp only [Matrix.diagonal_mul, B, C, Matrix.of_apply]
      by_cases hi : i = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        rcases hA i j with h1 | h1 <;> rcases hA 0 j with h2 | h2 <;> simp [h1, h2]
    rw [← hB_det, hBC, Matrix.det_mul, Matrix.det_diagonal]
    have hprod : ∏ i : Fin (m + 1), (if i = 0 then (1 : ℤ) else 2) = (2 : ℤ) ^ m := by
      rw [Fin.prod_univ_succ]
      simp [Fin.succ_ne_zero]
    rw [hprod]
    exact dvd_mul_right _ _

/-- **Hadamard's Order Obstruction**: Every Hadamard matrix of order `n ≥ 3` has `4 ∣ n`. -/
theorem hadamard_order_dvd_four {n : ℕ} (hn : 3 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hH : IsHadamard A) : 4 ∣ n := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
  have h02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i0, i2] at this
  have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i1, i2] at this
  have horth : ∀ a b : Fin n, a ≠ b → ∑ j : Fin n, A a j * A b j = 0 := fun a b hab => by
    have h := congrFun (congrFun hH.2 a) b
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hab] using h
  have hsum4 : ∑ j : Fin n,
      (1 + A i0 j * A i1 j) * (1 + A i0 j * A i2 j) = (n : ℝ) := by
    have hexp : ∀ j : Fin n,
        (1 + A i0 j * A i1 j) * (1 + A i0 j * A i2 j) =
          1 + A i0 j * A i1 j + A i0 j * A i2 j + A i1 j * A i2 j := fun j => by
      have hsq : A i0 j * A i0 j = 1 := hH.1.mul_self_eq_one i0 j
      calc (1 + A i0 j * A i1 j) * (1 + A i0 j * A i2 j)
          = 1 + A i0 j * A i1 j + A i0 j * A i2 j + (A i0 j * A i0 j) * (A i1 j * A i2 j) := by ring
        _ = 1 + A i0 j * A i1 j + A i0 j * A i2 j + A i1 j * A i2 j := by rw [hsq, one_mul]
    simp_rw [hexp, Finset.sum_add_distrib]
    rw [horth i0 i1 h01, horth i0 i2 h02, horth i1 i2 h12]
    simp
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun j => A i0 j = A i1 j ∧ A i0 j = A i2 j
  have hval : ∀ j : Fin n,
      (1 + A i0 j * A i1 j) * (1 + A i0 j * A i2 j) = if j ∈ S then (4 : ℝ) else 0 := fun j => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hH.1 i0 j with h0 | h0 <;> rcases hH.1 i1 j with h1 | h1 <;>
      rcases hH.1 i2 j with h2 | h2 <;> norm_num [h0, h1, h2]
  simp_rw [hval, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at hsum4
  have hnat : S.card * 4 = n := by exact_mod_cast hsum4
  exact ⟨S.card, by omega⟩

end HadamardDet
