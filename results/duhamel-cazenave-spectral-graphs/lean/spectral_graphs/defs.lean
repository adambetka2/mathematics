import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

open Finset Matrix SimpleGraph

namespace SpectralGraphs

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The real adjacency rank `r = rank(A)`. -/
noncomputable def adjRank : ℕ :=
  (G.adjMatrix ℝ).rank

/-- The largest eigenvalue (spectral radius) `ρ` of the real adjacency matrix `A`. -/
noncomputable def spectralRadius : ℝ :=
  if h : 0 < Fintype.card V then
    (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, h⟩
  else 0

/-- The Randić index `R = (1/2) ∑_{i ~ j} 1 / √(d_i d_j)` (sum over unordered edges). -/
noncomputable def randicIndex : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
    if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * (G.degree j : ℝ)))⁻¹ else 0

/-- The trace of the ordinary Laplacian `T = tr(L) = ∑_i d_i = 2m`. -/
noncomputable def lapTrace : ℝ :=
  (G.lapMatrix ℝ).trace

/-- The largest eigenvalue `μ` of the ordinary Laplacian `L = D - A`. -/
noncomputable def lapMaxEig : ℝ :=
  if h : 0 < Fintype.card V then
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, h⟩
  else 0

/-- The second largest eigenvalue `ν` of the ordinary Laplacian `L = D - A`. -/
noncomputable def lapSecondEig : ℝ :=
  if h : 1 < Fintype.card V then
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨1, h⟩
  else 0

/-- The maximum degree `Δ` of `G`. -/
def maxDeg : ℕ :=
  Finset.univ.sup (fun v => G.degree v)

end Definitions

section HermitianRayleigh

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Expanding the quadratic form of a real Hermitian matrix in its orthonormal eigenbasis. -/
theorem hermitian_dotProduct_mulVec_eq_sum_eigenvalues
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (v : V → ℝ) :
    v ⬝ᵥ (A *ᵥ v) =
      ∑ k : V, hA.eigenvalues k * ((⇑(hA.eigenvectorBasis k) ⬝ᵥ v) ^ 2) := by
  let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  have hspec : A = U * diagonal hA.eigenvalues * Uᵀ := by
    have hs := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hs
  have hmul : v ⬝ᵥ (A *ᵥ v) = (Uᵀ *ᵥ v) ⬝ᵥ (diagonal hA.eigenvalues *ᵥ (Uᵀ *ᵥ v)) := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hmul]
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hUt : (Uᵀ *ᵥ v) k = ∑ x : V, ⇑(hA.eigenvectorBasis k) x * v x := by
    simp only [mulVec, dotProduct, transpose_apply, U, Matrix.IsHermitian.eigenvectorUnitary_apply]
  rw [hUt]
  ring

/-- Parseval identity for the eigenvector basis of a real Hermitian matrix. -/
theorem hermitian_dotProduct_self_eq_sum_sq
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (v : V → ℝ) :
    v ⬝ᵥ v = ∑ k : V, (⇑(hA.eigenvectorBasis k) ⬝ᵥ v) ^ 2 := by
  let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  have hUUt : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  have h1 : v ⬝ᵥ v = (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) := by
    calc v ⬝ᵥ v = v ⬝ᵥ ((1 : Matrix V V ℝ) *ᵥ v) := by simp
      _ = v ⬝ᵥ ((U * Uᵀ) *ᵥ v) := by rw [hUUt]
      _ = v ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ v)) := by rw [← Matrix.mulVec_mulVec]
      _ = (v ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ v) := by rw [Matrix.dotProduct_mulVec]
      _ = (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) := by rw [← Matrix.mulVec_transpose]
  rw [h1]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hUt : (Uᵀ *ᵥ v) k = ∑ x : V, ⇑(hA.eigenvectorBasis k) x * v x := by
    simp only [mulVec, dotProduct, transpose_apply, U, Matrix.IsHermitian.eigenvectorUnitary_apply]
  rw [hUt]
  ring

/-- Expanding `v ⬝ᵥ (A^2 *ᵥ v)` in the orthonormal eigenbasis. -/
theorem hermitian_dotProduct_sq_mulVec_eq_sum_eigenvalues
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (v : V → ℝ) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ v) =
      ∑ k : V, (hA.eigenvalues k) ^ 2 * ((⇑(hA.eigenvectorBasis k) ⬝ᵥ v) ^ 2) := by
  rw [hermitian_dotProduct_self_eq_sum_sq hA (A *ᵥ v)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsymm : Aᵀ = A := by
    have := hA.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hdot : ⇑(hA.eigenvectorBasis k) ⬝ᵥ (A *ᵥ v) =
      hA.eigenvalues k * (⇑(hA.eigenvectorBasis k) ⬝ᵥ v) := by
    calc ⇑(hA.eigenvectorBasis k) ⬝ᵥ (A *ᵥ v)
        = (⇑(hA.eigenvectorBasis k) ᵥ* A) ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec]
      _ = (Aᵀ *ᵥ ⇑(hA.eigenvectorBasis k)) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
      _ = (A *ᵥ ⇑(hA.eigenvectorBasis k)) ⬝ᵥ v := by rw [hsymm]
      _ = (hA.eigenvalues k • ⇑(hA.eigenvectorBasis k)) ⬝ᵥ v := by
            rw [hA.mulVec_eigenvectorBasis]
      _ = hA.eigenvalues k * (⇑(hA.eigenvectorBasis k) ⬝ᵥ v) := by
            rw [smul_dotProduct, smul_eq_mul]
  rw [hdot]
  ring

/-- Every eigenvalue of a real Hermitian matrix is at most `eigenvalues₀ 0`. -/
theorem hermitian_eigenvalues_le_zero
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (hcard : 0 < Fintype.card V) (k : V) :
    hA.eigenvalues k ≤ hA.eigenvalues₀ ⟨0, hcard⟩ := by
  unfold Matrix.IsHermitian.eigenvalues
  exact hA.eigenvalues₀_antitone (Nat.zero_le _)

/-- Rayleigh quotient upper bound for any real Hermitian matrix. -/
theorem hermitian_rayleigh_le
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (hcard : 0 < Fintype.card V) (v : V → ℝ) :
    v ⬝ᵥ (A *ᵥ v) ≤ hA.eigenvalues₀ ⟨0, hcard⟩ * (v ⬝ᵥ v) := by
  rw [hermitian_dotProduct_mulVec_eq_sum_eigenvalues hA v,
    hermitian_dotProduct_self_eq_sum_sq hA v, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  exact mul_le_mul_of_nonneg_right (hermitian_eigenvalues_le_zero hA hcard k) (sq_nonneg _)

/-- Rayleigh quotient upper bound for `A^2`. -/
theorem hermitian_sq_rayleigh_le
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {M : ℝ}
    (hM : ∀ k : V, |hA.eigenvalues k| ≤ M) (v : V → ℝ) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ M ^ 2 * (v ⬝ᵥ v) := by
  rw [hermitian_dotProduct_sq_mulVec_eq_sum_eigenvalues hA v,
    hermitian_dotProduct_self_eq_sum_sq hA v, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hsq : (hA.eigenvalues k) ^ 2 ≤ M ^ 2 := by
    have h1 := hM k
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) h1
    nlinarith [sq_abs (hA.eigenvalues k), abs_nonneg (hA.eigenvalues k)]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Sum of `eigenvalues` equals sum of `eigenvalues₀`. -/
theorem hermitian_sum_eigenvalues_eq_sum_eigenvalues₀
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ∑ k : V, f (hA.eigenvalues k) = ∑ i : Fin (Fintype.card V), f (hA.eigenvalues₀ i) := by
  unfold Matrix.IsHermitian.eigenvalues
  exact Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm (fun i => f (hA.eigenvalues₀ i))

/-- Courant–Fischer upper bound for the second largest eigenvalue `eigenvalues₀ 1`. -/
theorem hermitian_eigenvalues₀_one_le_of_orthog
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (hcard : 1 < Fintype.card V)
    (w : V → ℝ) {C : ℝ}
    (hC : ∀ y : V → ℝ, y ⬝ᵥ w = 0 → y ⬝ᵥ (A *ᵥ y) ≤ C * (y ⬝ᵥ y)) :
    hA.eigenvalues₀ ⟨1, hcard⟩ ≤ C := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let i0 : V := e ⟨0, by omega⟩
  let i1 : V := e ⟨1, hcard⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := e.injective h
    simp [Fin.ext_iff] at this
  have hlam0 : hA.eigenvalues i0 = hA.eigenvalues₀ ⟨0, by omega⟩ := by
    simp [Matrix.IsHermitian.eigenvalues, i0, e]
  have hlam1 : hA.eigenvalues i1 = hA.eigenvalues₀ ⟨1, hcard⟩ := by
    simp [Matrix.IsHermitian.eigenvalues, i1, e]
  have hge : hA.eigenvalues i1 ≤ hA.eigenvalues i0 := by
    rw [hlam0, hlam1]
    exact hA.eigenvalues₀_antitone (by simp [Fin.le_iff_val_le_val])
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
  have hAu0 : A *ᵥ u0 = hA.eigenvalues i0 • u0 := hA.mulVec_eigenvectorBasis i0
  have hAu1 : A *ᵥ u1 = hA.eigenvalues i1 • u1 := hA.mulVec_eigenvectorBasis i1
  by_cases h0 : u0 ⬝ᵥ w = 0 ∧ u1 ⬝ᵥ w = 0
  · have h1 := hC u1 h0.2
    rw [hAu1, dotProduct_smul, smul_eq_mul, hu11, mul_one, mul_one] at h1
    rwa [← hlam1]
  · let a : ℝ := u1 ⬝ᵥ w
    let b : ℝ := -(u0 ⬝ᵥ w)
    let y : V → ℝ := a • u0 + b • u1
    have hyw : y ⬝ᵥ w = 0 := by
      simp only [y, add_dotProduct, smul_dotProduct, smul_eq_mul, a, b]
      ring
    have hyy : y ⬝ᵥ y = a ^ 2 + b ^ 2 := by
      simp only [y, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hu00, hu11, hu01, hu10]
      ring
    have hyy_pos : 0 < y ⬝ᵥ y := by
      rw [hyy]
      push Not at h0
      by_cases ha : a = 0
      · have hb : b ≠ 0 := by
          intro hb
          have h1 : u0 ⬝ᵥ w = 0 := by linarith [show b = -(u0 ⬝ᵥ w) from rfl]
          exact h0 h1 ha
        positivity
      · positivity
    have hyAy : y ⬝ᵥ (A *ᵥ y) = hA.eigenvalues i0 * a ^ 2 + hA.eigenvalues i1 * b ^ 2 := by
      have hAy : A *ᵥ y = (a * hA.eigenvalues i0) • u0 + (b * hA.eigenvalues i1) • u1 := by
        simp only [y, mulVec_add, mulVec_smul, hAu0, hAu1, smul_smul]
      rw [hAy]
      simp only [y, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hu00, hu11, hu01, hu10]
      ring
    have hlow : hA.eigenvalues i1 * (y ⬝ᵥ y) ≤ y ⬝ᵥ (A *ᵥ y) := by
      rw [hyy, hyAy]
      nlinarith [sq_nonneg a]
    have hup := hC y hyw
    rw [← hlam1]
    nlinarith

end HermitianRayleigh

section BasicGraphSpectral

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem spectralRadius_eq_eigenvalues₀ (hcard : 0 < Fintype.card V) :
    spectralRadius G = (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, hcard⟩ := by
  simp [spectralRadius, hcard]

theorem lapMaxEig_eq_eigenvalues₀ (hcard : 0 < Fintype.card V) :
    lapMaxEig G = (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, hcard⟩ := by
  simp [lapMaxEig, hcard]

theorem lapSecondEig_eq_eigenvalues₀ (hcard : 1 < Fintype.card V) :
    lapSecondEig G = (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨1, hcard⟩ := by
  simp [lapSecondEig, hcard]

theorem rayleigh_le_spectralRadius (hcard : 0 < Fintype.card V) (v : V → ℝ) :
    v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) ≤ spectralRadius G * (v ⬝ᵥ v) := by
  rw [spectralRadius_eq_eigenvalues₀ G hcard]
  exact hermitian_rayleigh_le (G.isHermitian_adjMatrix ℝ) hcard v

theorem rayleigh_le_lapMaxEig (hcard : 0 < Fintype.card V) (v : V → ℝ) :
    v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) ≤ lapMaxEig G * (v ⬝ᵥ v) := by
  rw [lapMaxEig_eq_eigenvalues₀ G hcard]
  exact hermitian_rayleigh_le (G.isHermitian_lapMatrix ℝ) hcard v

omit [Fintype V] [DecidableEq V] in
theorem adjMatrix_nonneg (i j : V) : 0 ≤ G.adjMatrix ℝ i j := by
  by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]

omit [DecidableEq V] in
theorem abs_dotProduct_adjMatrix_le (v : V → ℝ) :
    |v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)| ≤ (fun i => |v i|) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (fun i => |v i|)) := by
  simp only [dotProduct, mulVec]
  calc |∑ i : V, v i * ∑ j : V, G.adjMatrix ℝ i j * v j|
      ≤ ∑ i : V, |v i * ∑ j : V, G.adjMatrix ℝ i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : V, |v i| * |∑ j : V, G.adjMatrix ℝ i j * v j| := by simp_rw [abs_mul]
    _ ≤ ∑ i : V, |v i| * ∑ j : V, |G.adjMatrix ℝ i j * v j| := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ = ∑ i : V, |v i| * ∑ j : V, G.adjMatrix ℝ i j * |v j| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (adjMatrix_nonneg G i j)]

/-- Every adjacency eigenvalue satisfies `|λ_k| ≤ ρ`. -/
theorem abs_eigenvalues_le_spectralRadius (k : V) :
    |(G.isHermitian_adjMatrix ℝ).eigenvalues k| ≤ spectralRadius G := by
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨k⟩
  let hA := G.isHermitian_adjMatrix ℝ
  let v : V → ℝ := ⇑(hA.eigenvectorBasis k)
  have hvv : v ⬝ᵥ v = 1 := by
    have h := hA.eigenvectorBasis.orthonormal.1 k
    have h2 : inner ℝ (hA.eigenvectorBasis k) (hA.eigenvectorBasis k) = 1 := by
      rw [real_inner_self_eq_norm_sq, h]; norm_num
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h2
    exact h2
  have hvabs : (fun i => |v i|) ⬝ᵥ (fun i => |v i|) = 1 := by
    rw [← hvv]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sq, ← sq, sq_abs]
  have heig : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = hA.eigenvalues k := by
    rw [hA.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul, hvv, mul_one]
  calc |hA.eigenvalues k|
      = |v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)| := by rw [heig]
    _ ≤ (fun i => |v i|) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (fun i => |v i|)) := abs_dotProduct_adjMatrix_le G v
    _ ≤ spectralRadius G * ((fun i => |v i|) ⬝ᵥ (fun i => |v i|)) :=
          rayleigh_le_spectralRadius G hcard _
    _ = spectralRadius G := by rw [hvabs, mul_one]

/-- The spectral radius `ρ` equals `max_k |λ_k(A)|`. -/
theorem spectralRadius_eq_sup_abs_eigenvalues [Nonempty V] :
    spectralRadius G =
      Finset.univ.sup' Finset.univ_nonempty (fun k : V => |(G.isHermitian_adjMatrix ℝ).eigenvalues k|) := by
  have hcard : 0 < Fintype.card V := Fintype.card_pos
  apply le_antisymm
  · let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
    let k0 : V := e ⟨0, hcard⟩
    have h0 : spectralRadius G = (G.isHermitian_adjMatrix ℝ).eigenvalues k0 := by
      simp [spectralRadius, hcard, Matrix.IsHermitian.eigenvalues, k0, e]
    rw [h0]
    exact le_trans (le_abs_self _) (Finset.le_sup' (f := fun k : V => |(G.isHermitian_adjMatrix ℝ).eigenvalues k|) (Finset.mem_univ k0))
  · exact Finset.sup'_le _ _ fun k _ => abs_eigenvalues_le_spectralRadius G k

theorem spectralRadius_nonneg : 0 ≤ spectralRadius G := by
  by_cases h : 0 < Fintype.card V
  · have : Nonempty V := Fintype.card_pos_iff.mp h
    obtain ⟨k⟩ := this
    exact le_trans (abs_nonneg _) (abs_eigenvalues_le_spectralRadius G k)
  · simp [spectralRadius, h]

theorem sq_rayleigh_le_spectralRadius (v : V → ℝ) :
    (G.adjMatrix ℝ *ᵥ v) ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) ≤ (spectralRadius G) ^ 2 * (v ⬝ᵥ v) :=
  hermitian_sq_rayleigh_le (G.isHermitian_adjMatrix ℝ) (abs_eigenvalues_le_spectralRadius G) v

/-- In a connected graph of order `n ≥ 2`, every vertex has degree at least 1. -/
theorem degree_pos_of_connected (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) (v : V) :
    0 < G.degree v := by
  have hex : ∃ w : V, w ≠ v := by
    by_contra hall
    push Not at hall
    have hcard : Fintype.card V ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      intro a b
      rw [hall a, hall b]
    omega
  obtain ⟨w, hne⟩ := hex
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj _ =>
    exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset v _).mpr hadj⟩

/-- In a connected graph of order `n ≥ 2`, there exists an edge. -/
theorem exists_adj_of_connected (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ∃ u v : V, G.Adj u v := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u⟩ := this
  have hpos := degree_pos_of_connected G hconn hn u
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  exact ⟨u, v, (G.mem_neighborFinset u v).mp hv⟩

theorem one_le_spectralRadius (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    1 ≤ spectralRadius G := by
  obtain ⟨u, w, hadj⟩ := exists_adj_of_connected G hconn hn
  have hne : u ≠ w := hadj.ne
  let v : V → ℝ := fun i => if i = u ∨ i = w then 1 else 0
  have hvv : v ⬝ᵥ v = 2 := by
    simp only [dotProduct, v]
    have h1 : ∀ i : V, (if i = u ∨ i = w then (1 : ℝ) else 0) * (if i = u ∨ i = w then 1 else 0) =
        if i ∈ ({u, w} : Finset V) then 1 else 0 := by
      intro i
      by_cases hi : i = u ∨ i = w <;> simp [hi]
    simp_rw [h1, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_pair hne]
    norm_num
  have hvAv : 2 ≤ v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) := by
    simp only [dotProduct, mulVec]
    have hterm : ∀ i j : V, 0 ≤ v i * (G.adjMatrix ℝ i j * v j) := by
      intro i j
      have hv0 : ∀ x, 0 ≤ v x := fun x => by simp only [v]; split_ifs <;> norm_num
      exact mul_nonneg (hv0 i) (mul_nonneg (adjMatrix_nonneg G i j) (hv0 j))
    have hsum_eq : ∑ i : V, v i * ∑ j : V, G.adjMatrix ℝ i j * v j =
        ∑ i : V, ∑ j : V, v i * (G.adjMatrix ℝ i j * v j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hsum_eq]
    have hpair : ({u, w} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hstep1 : ∑ i ∈ ({u, w} : Finset V), ∑ j : V, v i * (G.adjMatrix ℝ i j * v j) ≤
        ∑ i : V, ∑ j : V, v i * (G.adjMatrix ℝ i j * v j) :=
      Finset.sum_le_sum_of_subset_of_nonneg hpair fun i _ _ =>
        Finset.sum_nonneg fun j _ => hterm i j
    rw [Finset.sum_pair hne] at hstep1
    have hu_ge : 1 ≤ ∑ j : V, v u * (G.adjMatrix ℝ u j * v j) := by
      calc (1 : ℝ) = v u * (G.adjMatrix ℝ u w * v w) := by
              simp [v, SimpleGraph.adjMatrix_apply, hadj]
        _ ≤ ∑ j : V, v u * (G.adjMatrix ℝ u j * v j) :=
              Finset.single_le_sum (fun j _ => hterm u j) (Finset.mem_univ w)
    have hw_ge : 1 ≤ ∑ j : V, v w * (G.adjMatrix ℝ w j * v j) := by
      calc (1 : ℝ) = v w * (G.adjMatrix ℝ w u * v u) := by
              simp [v, SimpleGraph.adjMatrix_apply, hadj.symm]
        _ ≤ ∑ j : V, v w * (G.adjMatrix ℝ w j * v j) :=
              Finset.single_le_sum (fun j _ => hterm w j) (Finset.mem_univ u)
    linarith
  have hray := rayleigh_le_spectralRadius G (by omega) v
  rw [hvv] at hray
  linarith

theorem lapTrace_eq_sum_degrees :
    lapTrace G = ∑ i : V, (G.degree i : ℝ) := by
  simp only [lapTrace, Matrix.trace, Matrix.diag, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply,
    SimpleGraph.irrefl, ↓reduceIte, sub_zero]

theorem lapTrace_eq_twice_edges :
    lapTrace G = 2 * (G.edgeFinset.card : ℝ) := by
  rw [lapTrace_eq_sum_degrees]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

theorem lapTrace_ge_two_mul_order_sub_one (hconn : G.Connected) :
    2 * ((Fintype.card V : ℝ) - 1) ≤ lapTrace G := by
  rw [lapTrace_eq_twice_edges]
  have h := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at h
  have hreal : (Fintype.card V : ℝ) ≤ (G.edgeFinset.card : ℝ) + 1 := by exact_mod_cast h
  linarith

theorem lapTrace_pos (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    0 < lapTrace G := by
  have h := lapTrace_ge_two_mul_order_sub_one G hconn
  have hn' : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  linarith

theorem lapTrace_ge_two (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    2 ≤ lapTrace G := by
  have h := lapTrace_ge_two_mul_order_sub_one G hconn
  have hn' : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  linarith

/-- For a connected graph, the Laplacian rank equals `n - 1`. -/
theorem lapMatrix_rank_eq (hconn : G.Connected) :
    (G.lapMatrix ℝ).rank = Fintype.card V - 1 := by
  have hker := G.card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix
  have hcc : Fintype.card G.ConnectedComponent = 1 := by
    rw [Fintype.card_eq_one_iff]
    obtain ⟨v0⟩ := hconn.nonempty
    refine ⟨G.connectedComponentMk v0, fun c => ?_⟩
    refine Quot.inductionOn c fun w => ?_
    exact SimpleGraph.ConnectedComponent.eq.mpr (hconn w v0)
  have hrk := (G.lapMatrix ℝ).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin] at hrk
  rw [Module.finrank_pi] at hrk
  omega

theorem lapEigenvalues_nonneg (k : V) :
    0 ≤ (G.isHermitian_lapMatrix ℝ).eigenvalues k :=
  (G.posSemidef_lapMatrix ℝ).eigenvalues_nonneg k

theorem lapEigenvalues₀_nonneg (i : Fin (Fintype.card V)) :
    0 ≤ (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  have h : (G.isHermitian_lapMatrix ℝ).eigenvalues (e i) =
      (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [← h]
  exact lapEigenvalues_nonneg G (e i)

theorem lapMaxEig_nonneg : 0 ≤ lapMaxEig G := by
  unfold lapMaxEig
  split_ifs with h
  · exact lapEigenvalues₀_nonneg G ⟨0, h⟩
  · exact le_refl 0

theorem lapSecondEig_nonneg : 0 ≤ lapSecondEig G := by
  unfold lapSecondEig
  split_ifs with h
  · exact lapEigenvalues₀_nonneg G ⟨1, h⟩
  · exact le_refl 0

theorem lapSecondEig_le_lapMaxEig (hn : 2 ≤ Fintype.card V) :
    lapSecondEig G ≤ lapMaxEig G := by
  rw [lapSecondEig_eq_eigenvalues₀ G (by omega), lapMaxEig_eq_eigenvalues₀ G (by omega)]
  exact (G.isHermitian_lapMatrix ℝ).eigenvalues₀_antitone (by simp [Fin.le_iff_val_le_val])

theorem lapMaxEig_add_lapSecondEig_le_lapTrace (hn : 2 ≤ Fintype.card V) :
    lapMaxEig G + lapSecondEig G ≤ lapTrace G := by
  rw [lapMaxEig_eq_eigenvalues₀ G (by omega), lapSecondEig_eq_eigenvalues₀ G (by omega)]
  have htr : lapTrace G = ∑ i : Fin (Fintype.card V), (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i := by
    rw [lapTrace, (G.isHermitian_lapMatrix ℝ).trace_eq_sum_eigenvalues]
    exact hermitian_sum_eigenvalues_eq_sum_eigenvalues₀ (G.isHermitian_lapMatrix ℝ) id
  rw [htr]
  let i0 : Fin (Fintype.card V) := ⟨0, by omega⟩
  let i1 : Fin (Fintype.card V) := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  calc (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i0 + (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i1
      = ∑ i ∈ ({i0, i1} : Finset (Fin (Fintype.card V))),
          (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i := (Finset.sum_pair hne).symm
    _ ≤ ∑ i : Fin (Fintype.card V), (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => lapEigenvalues₀_nonneg G i)

theorem two_mul_lapSecondEig_le_lapTrace (hn : 2 ≤ Fintype.card V) :
    2 * lapSecondEig G ≤ lapTrace G := by
  linarith [lapSecondEig_le_lapMaxEig G hn, lapMaxEig_add_lapSecondEig_le_lapTrace G hn]

/-- A connected graph of order `n ≥ 2` has real adjacency rank `r ≥ 2`. -/
theorem adjRank_ge_two (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    2 ≤ adjRank G := by
  obtain ⟨u, v, hadj⟩ := exists_adj_of_connected G hconn hn
  let f : Fin 2 → V := fun i => if i.val = 0 then u else v
  let M : Matrix (Fin 2) (Fin 2) ℝ := (G.adjMatrix ℝ).submatrix f f
  have hM00 : M 0 0 = 0 := by simp [M, f, SimpleGraph.adjMatrix_apply]
  have hM01 : M 0 1 = 1 := by simp [M, f, SimpleGraph.adjMatrix_apply, hadj]
  have hM10 : M 1 0 = 1 := by simp [M, f, SimpleGraph.adjMatrix_apply, hadj.symm]
  have hM11 : M 1 1 = 0 := by simp [M, f, SimpleGraph.adjMatrix_apply]
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_fin_two, hM00, hM01, hM10, hM11]
    norm_num
  have hMrank : M.rank = 2 := by
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  calc 2 = M.rank := hMrank.symm
    _ ≤ (G.adjMatrix ℝ).rank := Matrix.rank_submatrix_le (G.adjMatrix ℝ) f f

omit [DecidableEq V] in
/-- Every graph with no isolated vertices satisfies `2R ≤ n`. -/
theorem two_mul_randicIndex_le_order (hdeg : ∀ v : V, 0 < G.degree v) :
    2 * randicIndex G ≤ Fintype.card V := by
  unfold randicIndex
  have hhalf : 2 * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
      if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * (G.degree j : ℝ)))⁻¹ else 0) =
      ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * (G.degree j : ℝ)))⁻¹ else 0 := by
    ring
  rw [hhalf]
  have hamgm : ∀ i j : V,
      (if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * (G.degree j : ℝ)))⁻¹ else 0) ≤
      if G.Adj i j then ((G.degree i : ℝ)⁻¹ + (G.degree j : ℝ)⁻¹) / 2 else 0 := by
    intro i j
    split_ifs with hij
    · have hdi : (0 : ℝ) < G.degree i := by exact_mod_cast hdeg i
      have hdj : (0 : ℝ) < G.degree j := by exact_mod_cast hdeg j
      have hsq : 0 ≤ (Real.sqrt (G.degree i : ℝ)⁻¹ - Real.sqrt (G.degree j : ℝ)⁻¹) ^ 2 :=
        sq_nonneg _
      have h1 : Real.sqrt (G.degree i : ℝ)⁻¹ ^ 2 = (G.degree i : ℝ)⁻¹ :=
        Real.sq_sqrt (inv_nonneg.mpr hdi.le)
      have h2 : Real.sqrt (G.degree j : ℝ)⁻¹ ^ 2 = (G.degree j : ℝ)⁻¹ :=
        Real.sq_sqrt (inv_nonneg.mpr hdj.le)
      have hprod : Real.sqrt (G.degree i : ℝ)⁻¹ * Real.sqrt (G.degree j : ℝ)⁻¹ =
          (Real.sqrt ((G.degree i : ℝ) * (G.degree j : ℝ)))⁻¹ := by
        rw [← Real.sqrt_mul (inv_nonneg.mpr hdi.le), ← mul_inv, Real.sqrt_inv]
      nlinarith
    · exact le_refl 0
  calc ∑ i : V, ∑ j : V,
          (if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * (G.degree j : ℝ)))⁻¹ else 0)
      ≤ ∑ i : V, ∑ j : V,
          (if G.Adj i j then ((G.degree i : ℝ)⁻¹ + (G.degree j : ℝ)⁻¹) / 2 else 0) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hamgm i j
    _ = (∑ i : V, ∑ j : V, if G.Adj i j then (G.degree i : ℝ)⁻¹ / 2 else 0) +
        (∑ i : V, ∑ j : V, if G.Adj i j then (G.degree j : ℝ)⁻¹ / 2 else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
    _ = (∑ i : V, (G.degree i : ℝ) * ((G.degree i : ℝ)⁻¹ / 2)) +
        (∑ j : V, (G.degree j : ℝ) * ((G.degree j : ℝ)⁻¹ / 2)) := by
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have : (Finset.univ.filter fun j => G.Adj i j) = G.neighborFinset i := by
            ext j; simp [SimpleGraph.mem_neighborFinset]
          rw [this, SimpleGraph.card_neighborFinset_eq_degree]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have : (Finset.univ.filter fun i => G.Adj i j) = G.neighborFinset j := by
            ext i; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
          rw [this, SimpleGraph.card_neighborFinset_eq_degree]
    _ = Fintype.card V := by
        have hterm : ∀ i : V, (G.degree i : ℝ) * ((G.degree i : ℝ)⁻¹ / 2) = 1 / 2 := by
          intro i
          have hdi : (G.degree i : ℝ) ≠ 0 := by exact_mod_cast (hdeg i).ne'
          field_simp
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

omit [DecidableEq V] in
/-- Normalized adjacency quadratic form is bounded by `u ⬝ᵥ u`. -/
theorem abs_normAdj_quad_le (hdeg : ∀ v : V, 0 < G.degree v) (u : V → ℝ) :
    |u ⬝ᵥ ((Matrix.of fun i j =>
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * (G.degree j : ℝ)))⁻¹ else 0) *ᵥ u)| ≤
      u ⬝ᵥ u := by
  let B : Matrix V V ℝ := Matrix.of fun i j =>
    if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * (G.degree j : ℝ)))⁻¹ else 0
  have hBnonneg : ∀ i j, 0 ≤ B i j := by
    intro i j; simp only [B, Matrix.of_apply]; split_ifs <;> positivity
  have hstep1 : |u ⬝ᵥ (B *ᵥ u)| ≤ ∑ i : V, ∑ j : V, B i j * (|u i| * |u j|) := by
    simp only [dotProduct, mulVec]
    calc |∑ i : V, u i * ∑ j : V, B i j * u j|
        ≤ ∑ i : V, |u i * ∑ j : V, B i j * u j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : V, |u i| * |∑ j : V, B i j * u j| := by simp_rw [abs_mul]
      _ ≤ ∑ i : V, |u i| * ∑ j : V, |B i j * u j| := by
            refine Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ = ∑ i : V, ∑ j : V, B i j * (|u i| * |u j|) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (hBnonneg i j)]
            ring
  have hstep2 : ∀ i j : V, B i j * (|u i| * |u j|) ≤
      if G.Adj i j then (u i ^ 2 / (G.degree i : ℝ) + u j ^ 2 / (G.degree j : ℝ)) / 2 else 0 := by
    intro i j
    simp only [B, Matrix.of_apply]
    split_ifs with hij
    · have hdi : (0 : ℝ) < G.degree i := by exact_mod_cast hdeg i
      have hdj : (0 : ℝ) < G.degree j := by exact_mod_cast hdeg j
      have hsq : 0 ≤ (|u i| / Real.sqrt (G.degree i : ℝ) - |u j| / Real.sqrt (G.degree j : ℝ)) ^ 2 :=
        sq_nonneg _
      have h1 : (|u i| / Real.sqrt (G.degree i : ℝ)) ^ 2 = u i ^ 2 / (G.degree i : ℝ) := by
        rw [div_pow, sq_abs, Real.sq_sqrt hdi.le]
      have h2 : (|u j| / Real.sqrt (G.degree j : ℝ)) ^ 2 = u j ^ 2 / (G.degree j : ℝ) := by
        rw [div_pow, sq_abs, Real.sq_sqrt hdj.le]
      have h3 : (|u i| / Real.sqrt (G.degree i : ℝ)) * (|u j| / Real.sqrt (G.degree j : ℝ)) =
          (Real.sqrt ((G.degree i : ℝ) * (G.degree j : ℝ)))⁻¹ * (|u i| * |u j|) := by
        rw [Real.sqrt_mul hdi.le]
        ring
      nlinarith
    · simp
  calc |u ⬝ᵥ (B *ᵥ u)|
      ≤ ∑ i : V, ∑ j : V, B i j * (|u i| * |u j|) := hstep1
    _ ≤ ∑ i : V, ∑ j : V,
          (if G.Adj i j then (u i ^ 2 / (G.degree i : ℝ) + u j ^ 2 / (G.degree j : ℝ)) / 2 else 0) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hstep2 i j
    _ = (∑ i : V, ∑ j : V, if G.Adj i j then u i ^ 2 / (G.degree i : ℝ) / 2 else 0) +
        (∑ i : V, ∑ j : V, if G.Adj i j then u j ^ 2 / (G.degree j : ℝ) / 2 else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
    _ = (∑ i : V, (G.degree i : ℝ) * (u i ^ 2 / (G.degree i : ℝ) / 2)) +
        (∑ j : V, (G.degree j : ℝ) * (u j ^ 2 / (G.degree j : ℝ) / 2)) := by
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have : (Finset.univ.filter fun j => G.Adj i j) = G.neighborFinset i := by
            ext j; simp [SimpleGraph.mem_neighborFinset]
          rw [this, SimpleGraph.card_neighborFinset_eq_degree]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have : (Finset.univ.filter fun i => G.Adj i j) = G.neighborFinset j := by
            ext i; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
          rw [this, SimpleGraph.card_neighborFinset_eq_degree]
    _ = u ⬝ᵥ u := by
        have hterm : ∀ i : V, (G.degree i : ℝ) * (u i ^ 2 / (G.degree i : ℝ) / 2) = u i * u i / 2 := by
          intro i
          have hdi : (G.degree i : ℝ) ≠ 0 := by exact_mod_cast (hdeg i).ne'
          field_simp
        simp_rw [hterm, ← Finset.sum_add_distrib]
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun i _ => by ring

/-- Master trace lower bound: `2R ≤ ∑_k |λ_k(A)|`. -/
theorem two_mul_randicIndex_le_sum_abs_eigenvalues (hdeg : ∀ v : V, 0 < G.degree v) :
    2 * randicIndex G ≤ ∑ k : V, |(G.isHermitian_adjMatrix ℝ).eigenvalues k| := by
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  let hA := G.isHermitian_adjMatrix ℝ
  let B : Matrix V V ℝ := Matrix.of fun i j =>
    if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * (G.degree j : ℝ)))⁻¹ else 0
  have htrAB : (A * B).trace = 2 * randicIndex G := by
    unfold randicIndex
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, A, B, Matrix.of_apply,
      SimpleGraph.adjMatrix_apply]
    have h1 : ∀ i j : V,
        (if G.Adj i j then (1 : ℝ) else 0) *
          (if G.Adj j i then (Real.sqrt ((G.degree j : ℝ) * (G.degree i : ℝ)))⁻¹ else 0) =
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * (G.degree j : ℝ)))⁻¹ else 0 := by
      intro i j
      by_cases hij : G.Adj i j
      · simp [hij, hij.symm, mul_comm]
      · simp [hij]
    simp_rw [h1]
    ring
  let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  have hspec : A = U * diagonal hA.eigenvalues * Uᵀ := by
    have hs := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hs
  have htr_diag : (A * B).trace =
      ∑ k : V, hA.eigenvalues k * (⇑(hA.eigenvectorBasis k) ⬝ᵥ (B *ᵥ ⇑(hA.eigenvectorBasis k))) := by
    calc (A * B).trace
        = ((U * diagonal hA.eigenvalues * Uᵀ) * B).trace := by rw [hspec]
      _ = (U * (diagonal hA.eigenvalues * (Uᵀ * B))).trace := by simp only [Matrix.mul_assoc]
      _ = ((diagonal hA.eigenvalues * (Uᵀ * B)) * U).trace := Matrix.trace_mul_comm _ _
      _ = (diagonal hA.eigenvalues * (Uᵀ * B * U)).trace := by simp only [Matrix.mul_assoc]
      _ = ∑ k : V, hA.eigenvalues k * (Uᵀ * B * U) k k := by
            simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
      _ = ∑ k : V, hA.eigenvalues k *
            (⇑(hA.eigenvectorBasis k) ⬝ᵥ (B *ᵥ ⇑(hA.eigenvectorBasis k))) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            congr 1
            simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec, U,
              Matrix.IsHermitian.eigenvectorUnitary_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← htrAB, htr_diag]
  calc ∑ k : V, hA.eigenvalues k * (⇑(hA.eigenvectorBasis k) ⬝ᵥ (B *ᵥ ⇑(hA.eigenvectorBasis k)))
      ≤ ∑ k : V, |hA.eigenvalues k * (⇑(hA.eigenvectorBasis k) ⬝ᵥ (B *ᵥ ⇑(hA.eigenvectorBasis k)))| :=
        Finset.sum_le_sum fun k _ => le_abs_self _
    _ = ∑ k : V, |hA.eigenvalues k| * |⇑(hA.eigenvectorBasis k) ⬝ᵥ (B *ᵥ ⇑(hA.eigenvectorBasis k))| := by
        simp_rw [abs_mul]
    _ ≤ ∑ k : V, |hA.eigenvalues k| * 1 := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hu1 : ⇑(hA.eigenvectorBasis k) ⬝ᵥ ⇑(hA.eigenvectorBasis k) = 1 := by
          have h := hA.eigenvectorBasis.orthonormal.1 k
          have h2 : inner ℝ (hA.eigenvectorBasis k) (hA.eigenvectorBasis k) = 1 := by
            rw [real_inner_self_eq_norm_sq, h]; norm_num
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h2
          exact h2
        rw [← hu1]
        exact abs_normAdj_quad_le G hdeg ⇑(hA.eigenvectorBasis k)
    _ = ∑ k : V, |hA.eigenvalues k| := by simp

/-- Sum of squares of adjacency eigenvalues equals `T = tr(L)`. -/
theorem sum_sq_adj_eigenvalues :
    ∑ k : V, ((G.isHermitian_adjMatrix ℝ).eigenvalues k) ^ 2 = lapTrace G := by
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  let hA := G.isHermitian_adjMatrix ℝ
  let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  have hUtU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  have hspec : A = U * diagonal hA.eigenvalues * Uᵀ := by
    have hs := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hs
  have htr1 : (A * A).trace = ∑ k : V, (hA.eigenvalues k) ^ 2 := by
    calc (A * A).trace
        = ((U * diagonal hA.eigenvalues * Uᵀ) * (U * diagonal hA.eigenvalues * Uᵀ)).trace := by
            rw [hspec]
      _ = (U * (diagonal hA.eigenvalues * (Uᵀ * U) * diagonal hA.eigenvalues * Uᵀ)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (U * (diagonal hA.eigenvalues * diagonal hA.eigenvalues * Uᵀ)).trace := by
            rw [hUtU, Matrix.mul_one]
      _ = ((diagonal hA.eigenvalues * diagonal hA.eigenvalues * Uᵀ) * U).trace :=
            Matrix.trace_mul_comm _ _
      _ = (diagonal hA.eigenvalues * diagonal hA.eigenvalues * (Uᵀ * U)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (diagonal hA.eigenvalues * diagonal hA.eigenvalues).trace := by
            rw [hUtU, Matrix.mul_one]
      _ = ∑ k : V, (hA.eigenvalues k) ^ 2 := by
            simp [Matrix.trace, Matrix.diag, sq]
  rw [← htr1, lapTrace_eq_sum_degrees]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, A, SimpleGraph.adjMatrix_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ j : V, (if G.Adj i j then (1 : ℝ) else 0) * (if G.Adj j i then 1 else 0) =
      if G.Adj i j then 1 else 0 := by
    intro j
    by_cases hij : G.Adj i j
    · simp [hij, hij.symm]
    · simp [hij]
  simp_rw [h1]
  exact (G.degree_eq_sum_if_adj i).symm

/-- `∑_k |λ_k(A)| ≤ √(r T)`. -/
theorem sum_abs_adj_eigenvalues_le_sqrt_rank_mul_trace :
    ∑ k : V, |(G.isHermitian_adjMatrix ℝ).eigenvalues k| ≤
      Real.sqrt ((adjRank G : ℝ) * lapTrace G) := by
  let hA := G.isHermitian_adjMatrix ℝ
  let S : Finset V := Finset.univ.filter fun k => hA.eigenvalues k ≠ 0
  have hcardS : S.card = adjRank G := by
    unfold adjRank
    rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hsum1 : ∑ k : V, |hA.eigenvalues k| = ∑ k ∈ S, |hA.eigenvalues k| := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
    simp [hk]
  have hsum2 : ∑ k ∈ S, (hA.eigenvalues k) ^ 2 = lapTrace G := by
    rw [← sum_sq_adj_eigenvalues G]
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
    simp [hk]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun k => |hA.eigenvalues k|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  rw [hcardS, hsum2] at hcs
  rw [hsum1]
  exact Real.le_sqrt_of_sq_le hcs

/-- `T ≤ r ρ^2`. -/
theorem lapTrace_le_rank_mul_sq_spectralRadius :
    lapTrace G ≤ (adjRank G : ℝ) * (spectralRadius G) ^ 2 := by
  let hA := G.isHermitian_adjMatrix ℝ
  let S : Finset V := Finset.univ.filter fun k => hA.eigenvalues k ≠ 0
  have hcardS : S.card = adjRank G := by
    unfold adjRank
    rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hsum2 : lapTrace G = ∑ k ∈ S, (hA.eigenvalues k) ^ 2 := by
    rw [← sum_sq_adj_eigenvalues G]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
    simp [hk]
  rw [hsum2]
  calc ∑ k ∈ S, (hA.eigenvalues k) ^ 2
      ≤ ∑ _k ∈ S, (spectralRadius G) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h := abs_eigenvalues_le_spectralRadius G k
        have hρ := spectralRadius_nonneg G
        nlinarith [sq_abs (hA.eigenvalues k), abs_nonneg (hA.eigenvalues k)]
    _ = (adjRank G : ℝ) * (spectralRadius G) ^ 2 := by
        rw [Finset.sum_const, hcardS, nsmul_eq_mul]

/-- `2R ≤ √(r T)`. -/
theorem two_mul_randicIndex_le_sqrt_rank_mul_trace (hdeg : ∀ v : V, 0 < G.degree v) :
    2 * randicIndex G ≤ Real.sqrt ((adjRank G : ℝ) * lapTrace G) :=
  le_trans (two_mul_randicIndex_le_sum_abs_eigenvalues G hdeg)
    (sum_abs_adj_eigenvalues_le_sqrt_rank_mul_trace G)

/-- `2R ≤ r ρ`. -/
theorem two_mul_randicIndex_le_rank_mul_spectralRadius (hdeg : ∀ v : V, 0 < G.degree v) :
    2 * randicIndex G ≤ (adjRank G : ℝ) * spectralRadius G := by
  calc 2 * randicIndex G
      ≤ Real.sqrt ((adjRank G : ℝ) * lapTrace G) :=
        two_mul_randicIndex_le_sqrt_rank_mul_trace G hdeg
    _ ≤ Real.sqrt ((adjRank G : ℝ) * ((adjRank G : ℝ) * (spectralRadius G) ^ 2)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (lapTrace_le_rank_mul_sq_spectralRadius G)
          (Nat.cast_nonneg _))
    _ = Real.sqrt (((adjRank G : ℝ) * spectralRadius G) ^ 2) := by congr 1; ring
    _ = (adjRank G : ℝ) * spectralRadius G :=
        Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (spectralRadius_nonneg G))

/-- Trace of the adjacency matrix is zero: `∑_k λ_k(A) = 0`. -/
theorem sum_adj_eigenvalues_eq_zero :
    ∑ k : V, (G.isHermitian_adjMatrix ℝ).eigenvalues k = 0 := by
  have htr := (G.isHermitian_adjMatrix ℝ).trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  rw [← htr]
  simp [Matrix.trace, Matrix.diag, SimpleGraph.adjMatrix_apply]

/-- When `r = 3`, `∑ |λ_k| ≤ 2ρ`, hence `R ≤ ρ`. -/
theorem randicIndex_le_spectralRadius_of_rank_three
    (hdeg : ∀ v : V, 0 < G.degree v) (hr : adjRank G = 3) :
    randicIndex G ≤ spectralRadius G := by
  let hA := G.isHermitian_adjMatrix ℝ
  let S : Finset V := Finset.univ.filter fun k => hA.eigenvalues k ≠ 0
  let Sp : Finset V := S.filter fun k => 0 < hA.eigenvalues k
  let Sn : Finset V := S.filter fun k => hA.eigenvalues k < 0
  have hdisj : Disjoint Sp Sn := by
    rw [Finset.disjoint_left]
    intro k hkp hkn
    simp only [Sp, Sn, Finset.mem_filter] at hkp hkn
    linarith
  have hunion : Sp ∪ Sn = S := by
    ext k
    simp only [Sp, Sn, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_or_gt_of_ne h with hlt | hgt
      · exact Or.inr ⟨h, hlt⟩
      · exact Or.inl ⟨h, hgt⟩
  have hcard : Sp.card + Sn.card = 3 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have : S.card = adjRank G := by
      unfold adjRank; rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    omega
  have hzero : ∑ k ∈ S, hA.eigenvalues k = 0 := by
    rw [← sum_adj_eigenvalues_eq_zero G]
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
    exact hk
  have hsplit : ∑ k ∈ Sp, hA.eigenvalues k + ∑ k ∈ Sn, hA.eigenvalues k = 0 := by
    rw [← Finset.sum_union hdisj, hunion, hzero]
  have habs : ∑ k : V, |hA.eigenvalues k| =
      ∑ k ∈ Sp, hA.eigenvalues k - ∑ k ∈ Sn, hA.eigenvalues k := by
    have h1 : ∑ k : V, |hA.eigenvalues k| = ∑ k ∈ S, |hA.eigenvalues k| := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
      simp [hk]
    rw [h1, ← hunion, Finset.sum_union hdisj]
    have hp : ∑ k ∈ Sp, |hA.eigenvalues k| = ∑ k ∈ Sp, hA.eigenvalues k :=
      Finset.sum_congr rfl fun k hk => abs_of_pos (Finset.mem_filter.mp hk).2
    have hn : ∑ k ∈ Sn, |hA.eigenvalues k| = -∑ k ∈ Sn, hA.eigenvalues k := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k hk => abs_of_neg (Finset.mem_filter.mp hk).2
    rw [hp, hn]
    ring
  have hsum_le : ∑ k : V, |hA.eigenvalues k| ≤ 2 * spectralRadius G := by
    by_cases hp1 : Sp.card ≤ 1
    · have hbound : ∑ k ∈ Sp, hA.eigenvalues k ≤ spectralRadius G := by
        calc ∑ k ∈ Sp, hA.eigenvalues k
            ≤ ∑ _k ∈ Sp, spectralRadius G :=
              Finset.sum_le_sum fun k _ => le_trans (le_abs_self _) (abs_eigenvalues_le_spectralRadius G k)
          _ = (Sp.card : ℝ) * spectralRadius G := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * spectralRadius G := by
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp1) (spectralRadius_nonneg G)
          _ = spectralRadius G := one_mul _
      linarith
    · have hn1 : Sn.card ≤ 1 := by omega
      have hbound : -∑ k ∈ Sn, hA.eigenvalues k ≤ spectralRadius G := by
        rw [← Finset.sum_neg_distrib]
        calc ∑ k ∈ Sn, -hA.eigenvalues k
            ≤ ∑ _k ∈ Sn, spectralRadius G :=
              Finset.sum_le_sum fun k _ =>
                le_trans (neg_le_abs _) (abs_eigenvalues_le_spectralRadius G k)
          _ = (Sn.card : ℝ) * spectralRadius G := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * spectralRadius G := by
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn1) (spectralRadius_nonneg G)
          _ = spectralRadius G := one_mul _
      linarith
  linarith [two_mul_randicIndex_le_sum_abs_eigenvalues G hdeg]

end BasicGraphSpectral

end SpectralGraphs
