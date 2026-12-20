module

public import ym_mass_gap.defs
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Complex.Basic

/-!
# General `su(N)` (`N ≥ 2`) Metric Lie Algebras, Exact Casimirs, Simplicity, and `U(1)` Contrast

Constructs the entire non-Abelian special unitary family `su(N)` (`N ≥ 2`) directly from
`N × N` skew-Hermitian traceless complex matrices with trace-orthonormal inner product
`⟨X, Y⟩ = -2 Re Tr(X Y)`, together with explicit specializations `su2Alg`, `su3Alg`, `su4Alg`
and the Abelian contrast `u1Alg` (`d = 1`, `C_A = 0`).

## Main Proved Theorems
1. **Orthonormal Basis & Exact Completeness (`uNBasis_orthonormal`, `suN_completeness`)**:
   Constructs an explicit `N²`-element orthonormal basis of `u(N)` whose `(0, 0)` element is
   `(-i / √(2N)) I_N` and whose remaining `N² - 1` elements span `su(N)`, proving the exact
   completeness tensor identity:
   `∑_a (T_a)_{ij} (T_a)_{kl} = -(1/2) (δ_{il} δ_{jk} - (1/N) δ_{ij} δ_{kl})`.
2. **Fundamental Casimir & Adjoint Sandwich (`suN_fundCasimir`, `suN_adjoint_sandwich`)**:
   - `∑_a T_a² = -((N² - 1) / (2N)) • I_N`,
   - `∑_a T_a Y T_a = (1 / (2N)) • Y` for every traceless `Y`.
3. **Metric Lie Algebra & Adjoint Casimir (`suN`, `suN_hasAdjointCasimir`)**:
   - `suN N hN : MetricLieAlg (N ^ 2 - 1)` for every `N ≥ 2`,
   - `HasAdjointCasimir (suN N hN) (N : ℝ)` (`C_A(SU(N)) = N`),
   - Explicit corollaries: `su2Alg` (`d = 3, C_A = 2`), `su3Alg` (`d = 8, C_A = 3`),
     `su4Alg` (`d = 15, C_A = 4`), and Abelian `u1Alg` (`d = 1, C_A = 0`).
4. **Non-Abelianness & Simplicity (`suN_nonabelian`, `suN_simple`)**:
   Proves that every `su(N)` (`N ≥ 2`) is non-Abelian and simple via the explicit root-block
   projection `Y := ad(D)² (ad(D)² X + X)`.
5. **4D One-Loop Asymptotic Freedom & Complex Strip Width Contrast**:
   `beta04D N = 11 * N / (48 * π²) > 0` and `stripWidth4D N = 11 * N / (48 * π) > 0` for all
   `N ≥ 2`, contrasting with `beta04D 0 = 0` and `stripWidth4D 0 = 0` for `U(1)`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators Matrix ComplexConjugate
open Gromov.Physics Gromov.Physics.YangMills

namespace YMMassGap.QuantumRigidity

/-! ### 1. Matrix Inner Product & Orthonormal Basis of `u(N)` and `su(N)` -/

/-- Real Euclidean inner product on `N × N` complex matrices matching `⟨X, Y⟩ = -2 Re Tr(X Y)`
on skew-Hermitian matrices (`X* = -X`). -/
def matInner {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  -2 * (Matrix.trace (X * Y)).re

/-- Matrix commutator `[X, Y] = X Y - Y X`. -/
def matComm {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  X * Y - Y * X

/-- Real orthogonal matrix entries for the diagonal `u(N)` Cartan basis:
row `0` is `1/√N`, and row `m ≥ 1` has `1/√(m(m+1))` on `r < m`, `-m/√(m(m+1))` at `r = m`,
and `0` on `r > m`. -/
def cartanDiag (N : ℕ) (m r : Fin N) : ℝ :=
  if m.1 = 0 then
    1 / Real.sqrt (N : ℝ)
  else if r.1 < m.1 then
    1 / Real.sqrt ((m.1 : ℝ) * ((m.1 : ℝ) + 1))
  else if r.1 = m.1 then
    -(m.1 : ℝ) / Real.sqrt ((m.1 : ℝ) * ((m.1 : ℝ) + 1))
  else
    0

/-- Explicit `N²`-element orthonormal basis of `u(N)` indexed by `Fin N × Fin N`:
- `j < k`: `(-i / 2) (E_{jk} + E_{kj})` (symmetric imaginary),
- `j > k`: `(1 / 2) (E_{kj} - E_{jk})` (antisymmetric real),
- `j = k`: `(-i / √2) diag(cartanDiag N j)` (with `j = 0` giving `(-i/√(2N)) I_N`). -/
def uNBasis (N : ℕ) (p : Fin N × Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  if p.1.1 < p.2.1 then
    Matrix.of fun r s =>
      if (r = p.1 ∧ s = p.2) ∨ (r = p.2 ∧ s = p.1) then (-Complex.I / 2) else 0
  else if p.2.1 < p.1.1 then
    Matrix.of fun r s =>
      if r = p.2 ∧ s = p.1 then (1 / 2 : ℂ)
      else if r = p.1 ∧ s = p.2 then (-1 / 2 : ℂ)
      else 0
  else
    Matrix.diagonal fun r =>
      ((-Complex.I / (Real.sqrt 2 : ℂ)) * (cartanDiag N p.1 r : ℂ))

lemma cartanDiag_sum_sq {N : ℕ} (hN : 0 < N) (m : Fin N) :
    ∑ r : Fin N, (cartanDiag N m r) ^ 2 = 1 := by
  by_cases hm0 : m.1 = 0
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    simp only [cartanDiag, hm0, ↓reduceIte, div_pow, one_pow, Real.sq_sqrt hNpos.le,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · have hmpos : (0 : ℝ) < (m.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hden : (0 : ℝ) < (m.1 : ℝ) * ((m.1 : ℝ) + 1) := by positivity
    let sLt : Finset (Fin N) := Finset.univ.filter (fun r : Fin N => r.1 < m.1)
    let sEq : Finset (Fin N) := {m}
    have hcard : sLt.card = m.1 := by
      have hbij : sLt.card = (Finset.range m.1).card := by
        refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
        · intro r hr
          simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact Finset.mem_range.mpr hr
        · intro r₁ _ r₂ _ h
          exact Fin.ext h
        · intro k hk
          have hkm : k < m.1 := Finset.mem_range.mp hk
          refine ⟨⟨k, hkm.trans m.2⟩, ?_, rfl⟩
          simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hkm
      simpa using hbij
    have hdisj : Disjoint sLt sEq := by
      rw [Finset.disjoint_singleton_right]
      simp [sLt]
    have hsub : ∀ r : Fin N, r ∉ sLt ∪ sEq → (cartanDiag N m r) ^ 2 = 0 := by
      intro r hr
      simp only [Finset.mem_union, sLt, sEq, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, not_or] at hr
      have hne : r.1 ≠ m.1 := fun h => hr.2 (Fin.ext h)
      simp [cartanDiag, hm0, hr.1, hne]
    rw [← Finset.sum_subset (Finset.subset_univ (sLt ∪ sEq)) (fun r _ hr => hsub r hr),
      Finset.sum_union hdisj, Finset.sum_singleton]
    have hlt_sum : ∑ r ∈ sLt, (cartanDiag N m r) ^ 2 =
        (m.1 : ℝ) / ((m.1 : ℝ) * ((m.1 : ℝ) + 1)) := by
      have hterm : ∀ r ∈ sLt, (cartanDiag N m r) ^ 2 = 1 / ((m.1 : ℝ) * ((m.1 : ℝ) + 1)) := by
        intro r hr
        simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp only [cartanDiag, hm0, hr, ↓reduceIte]
        rw [div_pow, one_pow, Real.sq_sqrt hden.le]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
      ring
    have heq_term : (cartanDiag N m m) ^ 2 =
        (m.1 : ℝ) ^ 2 / ((m.1 : ℝ) * ((m.1 : ℝ) + 1)) := by
      have hnotlt : ¬ m.1 < m.1 := lt_irrefl _
      simp only [cartanDiag, hm0, hnotlt, ↓reduceIte]
      rw [div_pow, neg_sq, Real.sq_sqrt hden.le]
    rw [hlt_sum, heq_term]
    field_simp
    ring

lemma cartanDiag_sum_zero {N : ℕ} (m : Fin N) (hm0 : m.1 ≠ 0) :
    ∑ r : Fin N, cartanDiag N m r = 0 := by
  let sLt : Finset (Fin N) := Finset.univ.filter (fun r : Fin N => r.1 < m.1)
  let sEq : Finset (Fin N) := {m}
  have hcard : sLt.card = m.1 := by
    have hbij : sLt.card = (Finset.range m.1).card := by
      refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
      · intro r hr
        simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact Finset.mem_range.mpr hr
      · intro r₁ _ r₂ _ h
        exact Fin.ext h
      · intro k hk
        have hkm : k < m.1 := Finset.mem_range.mp hk
        refine ⟨⟨k, hkm.trans m.2⟩, ?_, rfl⟩
        simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hkm
    simpa using hbij
  have hdisj : Disjoint sLt sEq := by
    rw [Finset.disjoint_singleton_right]; simp [sLt]
  have hsub : ∀ r : Fin N, r ∉ sLt ∪ sEq → cartanDiag N m r = 0 := by
    intro r hr
    simp only [Finset.mem_union, sLt, sEq, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, not_or] at hr
    have hne : r.1 ≠ m.1 := fun h => hr.2 (Fin.ext h)
    simp [cartanDiag, hm0, hr.1, hne]
  rw [← Finset.sum_subset (Finset.subset_univ (sLt ∪ sEq)) (fun r _ hr => hsub r hr),
    Finset.sum_union hdisj, Finset.sum_singleton]
  have hlt : ∑ r ∈ sLt, cartanDiag N m r =
      (m.1 : ℝ) / Real.sqrt ((m.1 : ℝ) * ((m.1 : ℝ) + 1)) := by
    have hterm : ∀ r ∈ sLt, cartanDiag N m r =
        1 / Real.sqrt ((m.1 : ℝ) * ((m.1 : ℝ) + 1)) := by
      intro r hr
      simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [cartanDiag, hm0, hr, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
    ring
  rw [hlt]
  have hnotlt : ¬ m.1 < m.1 := lt_irrefl _
  simp only [cartanDiag, hm0, hnotlt, ↓reduceIte]
  ring

lemma cartanDiag_orth {N : ℕ} (m₁ m₂ : Fin N) (hne : m₁ ≠ m₂) :
    ∑ r : Fin N, cartanDiag N m₁ r * cartanDiag N m₂ r = 0 := by
  wlog hlt : m₁.1 < m₂.1 generalizing m₁ m₂
  · have hgt : m₂.1 < m₁.1 := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne (Fin.ext h).symm)
    simpa only [mul_comm] using this m₂ m₁ hne.symm hgt
  have hm₂0 : m₂.1 ≠ 0 := by omega
  by_cases hm₁0 : m₁.1 = 0
  · have hconst : ∀ r : Fin N, cartanDiag N m₁ r = 1 / Real.sqrt (N : ℝ) := by
      intro r; simp [cartanDiag, hm₁0]
    simp_rw [hconst, ← Finset.mul_sum, cartanDiag_sum_zero m₂ hm₂0, mul_zero]
  · have hterm : ∀ r : Fin N, cartanDiag N m₁ r * cartanDiag N m₂ r =
        cartanDiag N m₁ r * (1 / Real.sqrt ((m₂.1 : ℝ) * ((m₂.1 : ℝ) + 1))) := by
      intro r
      by_cases hr : r.1 ≤ m₁.1
      · have hr₂ : r.1 < m₂.1 := lt_of_le_of_lt hr hlt
        simp only [cartanDiag, hm₂0, hr₂, ↓reduceIte]
      · have h1 : ¬ r.1 < m₁.1 := by omega
        have h2 : r.1 ≠ m₁.1 := by omega
        simp [cartanDiag, hm₁0, h1, h2]
    simp_rw [hterm, ← Finset.sum_mul, cartanDiag_sum_zero m₁ hm₁0, zero_mul]

/-- The Cartan diagonal matrix `Q_{mr} = cartanDiag N m r` is orthogonal, so its columns
are orthonormal as well: `∑_m cartanDiag N m i * cartanDiag N m k = δ_{ik}`. -/
lemma cartanDiag_completeness {N : ℕ} (hN : 0 < N) (i k : Fin N) :
    ∑ m : Fin N, cartanDiag N m i * cartanDiag N m k = if i = k then 1 else 0 := by
  let Q : Matrix (Fin N) (Fin N) ℝ := Matrix.of (cartanDiag N)
  have hQQt : Q * Qᵀ = 1 := by
    ext m₁ m₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, Q]
    by_cases h : m₁ = m₂
    · subst h
      have hsq := cartanDiag_sum_sq hN m₁
      simpa only [sq, ↓reduceIte] using hsq
    · simpa [h] using cartanDiag_orth m₁ m₂ h
  have hQtQ : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQQt
  have h := congrFun (congrFun hQtQ i) k
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, Q] using h

lemma uNBasis_skewHerm {N : ℕ} (p : Fin N × Fin N) :
    (uNBasis N p)ᴴ = -uNBasis N p := by
  rcases p with ⟨p1, p2⟩
  ext r s
  unfold uNBasis
  split_ifs with h1 h2
  · simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply]
    by_cases ha : (s = p1 ∧ r = p2) ∨ (s = p2 ∧ r = p1)
    · have hb : (r = p1 ∧ s = p2) ∨ (r = p2 ∧ s = p1) := by tauto
      simp only [ha, hb, ↓reduceIte, Complex.star_def, map_div₀, map_neg, Complex.conj_I,
        map_ofNat]
      ring
    · have hb : ¬ ((r = p1 ∧ s = p2) ∨ (r = p2 ∧ s = p1)) := by tauto
      simp [ha, hb]
  · simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply]
    have hne : p1 ≠ p2 := fun h => by rw [h] at h2; exact lt_irrefl _ h2
    by_cases ha : s = p2 ∧ r = p1
    · rcases ha with ⟨hs, hr⟩; rw [hs, hr]
      simp [hne, Ne.symm hne]; ring
    · by_cases ha2 : s = p1 ∧ r = p2
      · rcases ha2 with ⟨hs, hr⟩; rw [hs, hr]
        simp [hne, Ne.symm hne]; ring
      · have hb1 : ¬ (r = p2 ∧ s = p1) := fun ⟨x, y⟩ => ha2 ⟨y, x⟩
        have hb2 : ¬ (r = p1 ∧ s = p2) := fun ⟨x, y⟩ => ha ⟨y, x⟩
        simp [ha, ha2, hb1, hb2]
  · simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.diagonal_apply]
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte, Complex.star_def, map_mul, map_div₀, map_neg, Complex.conj_I,
        Complex.conj_ofReal]
      ring
    · simp [hrs, Ne.symm hrs]

lemma uNBasis_trace_zero {N : ℕ} (hN : 0 < N) (p : Fin N × Fin N)
    (hp : p ≠ (⟨0, hN⟩, ⟨0, hN⟩)) :
    Matrix.trace (uNBasis N p) = 0 := by
  rcases p with ⟨p1, p2⟩
  unfold uNBasis Matrix.trace Matrix.diag
  split_ifs with h1 h2
  · refine Finset.sum_eq_zero fun r _ => ?_
    have hne : p1 ≠ p2 := fun h => by rw [h] at h1; exact lt_irrefl _ h1
    have : ¬ ((r = p1 ∧ r = p2) ∨ (r = p2 ∧ r = p1)) := by
      rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
      · exact hne (h1'.symm.trans h2')
      · exact hne (h2'.symm.trans h1')
    simp [this]
  · refine Finset.sum_eq_zero fun r _ => ?_
    have hne : p1 ≠ p2 := fun h => by rw [h] at h2; exact lt_irrefl _ h2
    have h1' : ¬ (r = p2 ∧ r = p1) := fun ⟨a, b⟩ => hne (b.symm.trans a)
    have h2' : ¬ (r = p1 ∧ r = p2) := fun ⟨a, b⟩ => hne (a.symm.trans b)
    simp [h1', h2']
  · dsimp only at h1 h2
    have hpeq : p1 = p2 := Fin.ext (by omega)
    have hp1_ne : p1.1 ≠ 0 := by
      intro hz
      have h10 : p1 = ⟨0, hN⟩ := Fin.ext hz
      have h20 : p2 = ⟨0, hN⟩ := hpeq.symm.trans h10
      exact hp (Prod.ext h10 h20)
    simp only [Matrix.diagonal_apply_eq, ← Finset.mul_sum, ← Complex.ofReal_sum,
      cartanDiag_sum_zero p1 hp1_ne, Complex.ofReal_zero, mul_zero]

/-- Exact completeness tensor identity for all `N²` basis elements of `u(N)`:
`∑_p (B_p)_{ij} (B_p)_{kl} = -(1/2) δ_{il} δ_{jk}`. -/
lemma uNBasis_completeness {N : ℕ} (hN : 0 < N) (i j k l : Fin N) :
    ∑ p : Fin N × Fin N, uNBasis N p i j * uNBasis N p k l =
      if i = l ∧ j = k then (-1 / 2 : ℂ) else 0 := by
  by_cases hij : i = j
  · subst hij
    have hdiag_only : ∀ p : Fin N × Fin N, p.1 ≠ p.2 → uNBasis N p i i = 0 := by
      rintro ⟨p1, p2⟩ hp
      unfold uNBasis
      split_ifs with h1 h2
      · have : ¬ ((i = p1 ∧ i = p2) ∨ (i = p2 ∧ i = p1)) := by
          rintro (⟨a, b⟩ | ⟨a, b⟩)
          · exact hp (a.symm.trans b)
          · exact hp (b.symm.trans a)
        simp [this]
      · have h1' : ¬ (i = p2 ∧ i = p1) := fun ⟨a, b⟩ => hp (b.symm.trans a)
        have h2' : ¬ (i = p1 ∧ i = p2) := fun ⟨a, b⟩ => hp (a.symm.trans b)
        simp [h1', h2']
      · exact False.elim (hp (Fin.ext (by omega)))
    have hsum : ∑ p : Fin N × Fin N, uNBasis N p i i * uNBasis N p k l =
        ∑ m : Fin N, uNBasis N (m, m) i i * uNBasis N (m, m) k l := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ => ?_
      refine Finset.sum_eq_single m ?_ (by simp)
      intro b _ hbm
      rw [hdiag_only (m, b) hbm.symm, zero_mul]
    rw [hsum]
    by_cases hkl : k = l
    · subst hkl
      have hterm : ∀ m : Fin N,
          uNBasis N (m, m) i i * uNBasis N (m, m) k k =
            ((-1 / 2 : ℂ) * ((cartanDiag N m i * cartanDiag N m k : ℝ) : ℂ)) := by
        intro m
        have hlt : ¬ (m.1 < m.1) := lt_irrefl _
        simp only [uNBasis, hlt, ↓reduceIte, Matrix.diagonal_apply_eq]
        have hsq : (Real.sqrt 2 : ℂ) ^ 2 = (2 : ℂ) := by
          rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_cast
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
        push_cast
        field_simp [hne2]
        rw [hI, hsq]; ring
      simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum, cartanDiag_completeness hN i k]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    · have hzero : ∀ m : Fin N, uNBasis N (m, m) k l = 0 := by
        intro m
        simp [uNBasis, Matrix.diagonal_apply_ne _ hkl]
      simp_rw [hzero, mul_zero, Finset.sum_const_zero]
      have hnot : ¬ (i = l ∧ i = k) := fun ⟨a, b⟩ => hkl (b.symm.trans a)
      simp [hnot]
  · have hoff_only : ∀ p : Fin N × Fin N, p ≠ (i, j) → p ≠ (j, i) → uNBasis N p i j = 0 := by
      rintro ⟨p1, p2⟩ hp1 hp2
      unfold uNBasis
      split_ifs with h1 h2
      · have : ¬ ((i = p1 ∧ j = p2) ∨ (i = p2 ∧ j = p1)) := by
          rintro (⟨a, b⟩ | ⟨a, b⟩)
          · exact hp1 (Prod.ext a.symm b.symm)
          · exact hp2 (Prod.ext b.symm a.symm)
        simp [this]
      · have ha : ¬ (i = p2 ∧ j = p1) := fun ⟨a, b⟩ => hp2 (Prod.ext b.symm a.symm)
        have hb : ¬ (i = p1 ∧ j = p2) := fun ⟨a, b⟩ => hp1 (Prod.ext a.symm b.symm)
        simp [ha, hb]
      · exact Matrix.diagonal_apply_ne _ hij
    let S : Finset (Fin N × Fin N) := {(i, j), (j, i)}
    have hsum : ∑ p : Fin N × Fin N, uNBasis N p i j * uNBasis N p k l =
        uNBasis N (i, j) i j * uNBasis N (i, j) k l +
        uNBasis N (j, i) i j * uNBasis N (j, i) k l := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · have hne_pair : (i, j) ≠ (j, i) := fun h => hij (congrArg Prod.fst h)
        rw [Finset.sum_pair hne_pair]
      · intro p _ hp
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        rw [hoff_only p hp.1 hp.2, zero_mul]
    rw [hsum]
    have hlt_or : i.1 < j.1 ∨ j.1 < i.1 :=
      lt_or_gt_of_ne (fun h => hij (Fin.ext h))
    rcases hlt_or with hlt | hgt
    · have hnot : ¬ (j.1 < i.1) := by omega
      have h1 : uNBasis N (i, j) i j = -Complex.I / 2 := by simp [uNBasis, hlt]
      have h2 : uNBasis N (j, i) i j = 1 / 2 := by simp [uNBasis, hnot, hlt]
      rw [h1, h2]
      by_cases hkl1 : k = j ∧ l = i
      · rcases hkl1 with ⟨hk, hl⟩; rw [hk, hl]
        have h3 : uNBasis N (i, j) j i = -Complex.I / 2 := by simp [uNBasis, hlt]
        have h4 : uNBasis N (j, i) j i = -1 / 2 := by
          simp [uNBasis, hnot, hlt, hij, Ne.symm hij]
        rw [h3, h4]
        simp only [and_self, ↓reduceIte]
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (1 / 4 : ℂ) * hI
      · by_cases hkl2 : k = i ∧ l = j
        · rcases hkl2 with ⟨hk, hl⟩; rw [hk, hl]
          have h3 : uNBasis N (i, j) i j = -Complex.I / 2 := by simp [uNBasis, hlt]
          have h4 : uNBasis N (j, i) i j = 1 / 2 := by simp [uNBasis, hnot, hlt]
          rw [h3, h4]
          have hnot' : ¬ (i = j ∧ j = i) := fun h => hij h.1
          simp only [hnot', ↓reduceIte]
          have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
          linear_combination (1 / 4 : ℂ) * hI
        · have h3 : uNBasis N (i, j) k l = 0 := by simp [uNBasis, hlt, hkl1, hkl2]
          have h4 : uNBasis N (j, i) k l = 0 := by simp [uNBasis, hnot, hlt, hkl1, hkl2]
          have hnot' : ¬ (i = l ∧ j = k) := fun ⟨a, b⟩ => hkl1 ⟨b.symm, a.symm⟩
          simp [h3, h4, hnot']
    · have hnot : ¬ (i.1 < j.1) := by omega
      have h1 : uNBasis N (i, j) i j = -1 / 2 := by
        simp [uNBasis, hnot, hgt, hij, Ne.symm hij]
      have h2 : uNBasis N (j, i) i j = -Complex.I / 2 := by simp [uNBasis, hgt]
      rw [h1, h2]
      by_cases hkl1 : k = j ∧ l = i
      · rcases hkl1 with ⟨hk, hl⟩; rw [hk, hl]
        have h3 : uNBasis N (i, j) j i = 1 / 2 := by simp [uNBasis, hnot, hgt]
        have h4 : uNBasis N (j, i) j i = -Complex.I / 2 := by simp [uNBasis, hgt]
        rw [h3, h4]
        simp only [and_self, ↓reduceIte]
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (1 / 4 : ℂ) * hI
      · by_cases hkl2 : k = i ∧ l = j
        · rcases hkl2 with ⟨hk, hl⟩; rw [hk, hl]
          have h3 : uNBasis N (i, j) i j = -1 / 2 := by
            simp [uNBasis, hnot, hgt, hij, Ne.symm hij]
          have h4 : uNBasis N (j, i) i j = -Complex.I / 2 := by simp [uNBasis, hgt]
          rw [h3, h4]
          have hnot' : ¬ (i = j ∧ j = i) := fun h => hij h.1
          simp only [hnot', ↓reduceIte]
          have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
          linear_combination (1 / 4 : ℂ) * hI
        · have h3 : uNBasis N (i, j) k l = 0 := by simp [uNBasis, hnot, hgt, hkl1, hkl2]
          have h4 : uNBasis N (j, i) k l = 0 := by simp [uNBasis, hgt, hkl1, hkl2]
          have hnot' : ¬ (i = l ∧ j = k) := fun ⟨a, b⟩ => hkl1 ⟨b.symm, a.symm⟩
          simp [h3, h4, hnot']

/-- The `(0, 0)` element of `uNBasis` is `(-i / √(2N)) • I_N`. -/
lemma uNBasis_zero {N : ℕ} (hN : 0 < N) :
    uNBasis N (⟨0, hN⟩, ⟨0, hN⟩) =
      (-Complex.I / (Real.sqrt (2 * (N : ℝ)) : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext r s
  have hlt : ¬ (0 < 0) := lt_irrefl _
  simp only [uNBasis, hlt, ↓reduceIte, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, cartanDiag]
  by_cases hrs : r = s
  · subst hrs
    simp only [↓reduceIte, mul_one, Complex.ofReal_div, Complex.ofReal_one]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_mul]
    ring
  · simp [hrs]

/-- Exact completeness tensor identity for `su(N)` (`p ≠ (0, 0)`):
`∑_{p ≠ (0,0)} (B_p)_{ij} (B_p)_{kl} = -(1/2) (δ_{il} δ_{jk} - (1/N) δ_{ij} δ_{kl})`. -/
theorem suN_completeness_prod {N : ℕ} (hN : 0 < N) (i j k l : Fin N) :
    ∑ p ∈ Finset.univ.erase ((⟨0, hN⟩, ⟨0, hN⟩) : Fin N × Fin N),
        uNBasis N p i j * uNBasis N p k l =
      (-1 / 2 : ℂ) * ((if i = l ∧ j = k then (1 : ℂ) else 0) -
        (1 / (N : ℂ)) * (if i = j ∧ k = l then (1 : ℂ) else 0)) := by
  have hmem : ((⟨0, hN⟩, ⟨0, hN⟩) : Fin N × Fin N) ∈ Finset.univ := Finset.mem_univ _
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun p : Fin N × Fin N => uNBasis N p i j * uNBasis N p k l) hmem
  have htot := uNBasis_completeness hN i j k l
  rw [← hsplit] at htot
  have h0 : uNBasis N (⟨0, hN⟩, ⟨0, hN⟩) i j * uNBasis N (⟨0, hN⟩, ⟨0, hN⟩) k l =
      (-1 / (2 * (N : ℂ))) * (if i = j ∧ k = l then (1 : ℂ) else 0) := by
    rw [uNBasis_zero hN]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h1 : i = j
    · by_cases h2 : k = l
      · simp only [h1, h2, ↓reduceIte, mul_one, and_self]
        have h2N : (0 : ℝ) < 2 * (N : ℝ) := by positivity
        have hsq : (Real.sqrt (2 * (N : ℝ)) : ℂ) ^ 2 = 2 * (N : ℂ) := by
          rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt h2N.le]; push_cast; rfl
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        have hne_s : (Real.sqrt (2 * (N : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr h2N).ne'
        have hne_N : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        field_simp [hne_s, hne_N]
        rw [hI, hsq]; ring
      · simp [h1, h2]
    · simp [h1]
  rw [h0] at htot
  split_ifs at htot ⊢ <;> linear_combination htot

/-- Exact orthonormality of `uNBasis N` under `matInner X Y = -2 Re Tr(X Y)`, proved in 15 lines
from `uNBasis_completeness` via unitarity `U * Uᴴ = 1 → Uᴴ * U = 1`! -/
theorem uNBasis_orthonormal {N : ℕ} (hN : 0 < N) (p q : Fin N × Fin N) :
    matInner (uNBasis N p) (uNBasis N q) = if p = q then 1 else 0 := by
  let U : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
    Matrix.of fun ij r => (Real.sqrt 2 : ℂ) * uNBasis N r ij.1 ij.2
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_cast
  have hstar_basis : ∀ (r : Fin N × Fin N) (a b : Fin N),
      star (uNBasis N r a b) = -uNBasis N r b a := by
    intro r a b
    have h := congrFun (congrFun (uNBasis_skewHerm r) b) a
    simpa only [Matrix.conjTranspose_apply, Matrix.neg_apply] using h
  have hUUh : U * Uᴴ = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, U]
    have hterm : ∀ r : Fin N × Fin N,
        ((Real.sqrt 2 : ℂ) * uNBasis N r a.1 a.2) *
          star ((Real.sqrt 2 : ℂ) * uNBasis N r b.1 b.2) =
        (-2 : ℂ) * (uNBasis N r a.1 a.2 * uNBasis N r b.2 b.1) := by
      intro r
      rw [star_mul', hstar_basis, Complex.star_def, Complex.conj_ofReal]
      linear_combination -(uNBasis N r a.1 a.2 * uNBasis N r b.2 b.1) * hsq2
    simp_rw [hterm, ← Finset.mul_sum, uNBasis_completeness hN a.1 a.2 b.2 b.1]
    have hiff : (a.1 = b.1 ∧ a.2 = b.2) ↔ a = b := by
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; simp
    simp only [hiff]
    split_ifs <;> ring
  have hUhU : Uᴴ * U = 1 := mul_eq_one_comm.mp hUUh
  have hpq := congrFun (congrFun hUhU p) q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, U] at hpq
  have htr : -2 * Matrix.trace (uNBasis N p * uNBasis N q) = if p = q then (1 : ℂ) else 0 := by
    rw [← hpq, Fintype.sum_prod_type]
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul', hstar_basis, Complex.star_def, Complex.conj_ofReal]
    linear_combination (uNBasis N p j i * uNBasis N q i j) * hsq2
  have hre := congrArg Complex.re htr
  unfold matInner
  split_ifs at hre ⊢
  · simpa using hre
  · simpa using hre

/-! ### 2. Indexing `su(N)` by `Fin (N^2 - 1)` and Fundamental/Adjoint Casimirs -/

/-- Canonical equivalence `Fin (N² - 1) ≃ { p : Fin N × Fin N // p ≠ (0, 0) }`. -/
def suNIdxEquiv (N : ℕ) (hN : 2 ≤ N) :
    Fin (N ^ 2 - 1) ≃ { p : Fin N × Fin N // p ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) } := by
  have hcard : Fintype.card { p : Fin N × Fin N // p ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) } =
      N ^ 2 - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_unique]
    ring_nf
  exact (Fintype.equivFinOfCardEq hcard).symm

/-- The `a`-th trace-orthonormal generator `T_a ∈ su(N)` (`a : Fin (N² - 1)`). -/
def suNGen (N : ℕ) (hN : 2 ≤ N) (a : Fin (N ^ 2 - 1)) : Matrix (Fin N) (Fin N) ℂ :=
  uNBasis N (suNIdxEquiv N hN a).1

lemma suNGen_skewHerm {N : ℕ} (hN : 2 ≤ N) (a : Fin (N ^ 2 - 1)) :
    (suNGen N hN a)ᴴ = -suNGen N hN a :=
  uNBasis_skewHerm _

lemma suNGen_trace_zero {N : ℕ} (hN : 2 ≤ N) (a : Fin (N ^ 2 - 1)) :
    Matrix.trace (suNGen N hN a) = 0 :=
  uNBasis_trace_zero (by omega) _ (suNIdxEquiv N hN a).2

theorem suNGen_orthonormal {N : ℕ} (hN : 2 ≤ N) (a b : Fin (N ^ 2 - 1)) :
    matInner (suNGen N hN a) (suNGen N hN b) = if a = b then 1 else 0 := by
  unfold suNGen
  rw [uNBasis_orthonormal (by omega)]
  have hiff : (suNIdxEquiv N hN a).1 = (suNIdxEquiv N hN b).1 ↔ a = b := by
    constructor
    · intro h; exact (suNIdxEquiv N hN).injective (Subtype.ext h)
    · intro h; rw [h]
  simp [hiff]

/-- Exact completeness identity indexed by `Fin (N² - 1)`. -/
theorem suN_completeness {N : ℕ} (hN : 2 ≤ N) (i j k l : Fin N) :
    ∑ a : Fin (N ^ 2 - 1), suNGen N hN a i j * suNGen N hN a k l =
      (-1 / 2 : ℂ) * ((if i = l ∧ j = k then (1 : ℂ) else 0) -
        (1 / (N : ℂ)) * (if i = j ∧ k = l then (1 : ℂ) else 0)) := by
  have hsum : ∑ a : Fin (N ^ 2 - 1), suNGen N hN a i j * suNGen N hN a k l =
      ∑ p ∈ Finset.univ.erase ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin N × Fin N),
        uNBasis N p i j * uNBasis N p k l := by
    refine Finset.sum_bij (fun a _ => (suNIdxEquiv N hN a).1) ?_ ?_ ?_ ?_
    · intro a _
      exact Finset.mem_erase.mpr ⟨(suNIdxEquiv N hN a).2, Finset.mem_univ _⟩
    · intro a₁ _ a₂ _ h
      exact (suNIdxEquiv N hN).injective (Subtype.ext h)
    · intro p hp
      have hpne : p ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) := (Finset.mem_erase.mp hp).1
      exact ⟨(suNIdxEquiv N hN).symm ⟨p, hpne⟩, Finset.mem_univ _, by simp⟩
    · intro a _; rfl
  rw [hsum]
  exact suN_completeness_prod (by omega) i j k l

/-- **Fundamental quadratic Casimir of `su(N)`**:
`∑_a T_a² = -((N² - 1) / (2N)) • I_N`. -/
theorem suN_fundCasimir {N : ℕ} (hN : 2 ≤ N) :
    ∑ a : Fin (N ^ 2 - 1), suNGen N hN a * suNGen N hN a =
      (-(((N : ℂ) ^ 2 - 1) / (2 * (N : ℂ)))) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i l
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [suN_completeness hN]
  have h1 : ∑ j : Fin N, (if i = l ∧ True then (1 : ℂ) else 0) =
      if i = l then (N : ℂ) else 0 := by
    by_cases hil : i = l
    · subst hil; simp
    · simp only [hil, false_and, ↓reduceIte, Finset.sum_const_zero]
  have h2 : ∑ j : Fin N, (if i = j ∧ j = l then (1 : ℂ) else 0) =
      if i = l then (1 : ℂ) else 0 := by
    by_cases hil : i = l
    · subst hil
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj.symm]
      · simp
    · simp only [hil, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : ¬ (i = j ∧ j = l) := fun ⟨a, b⟩ => hil (a.trans b)
      simp [this]
  have hsplit : ∀ j : Fin N,
      (-1 / 2 : ℂ) * ((if i = l ∧ True then (1 : ℂ) else 0) -
        1 / (N : ℂ) * (if i = j ∧ j = l then (1 : ℂ) else 0)) =
      (-1 / 2 : ℂ) * (if i = l ∧ True then (1 : ℂ) else 0) -
      (-1 / 2 : ℂ) * (1 / (N : ℂ)) * (if i = j ∧ j = l then (1 : ℂ) else 0) := by
    intro j; ring
  rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  rw [h1, h2]
  have hneN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hil : i = l
  · simp only [hil, ↓reduceIte, mul_one]
    field_simp [hneN]
    ring
  · simp only [hil, ↓reduceIte, mul_zero, sub_zero]

/-- **Adjoint sandwich identity in `su(N)`**: for every traceless `Y`,
`∑_a T_a Y T_a = (1 / (2N)) • Y`. -/
theorem suN_adjoint_sandwich {N : ℕ} (hN : 2 ≤ N)
    (Y : Matrix (Fin N) (Fin N) ℂ) (hY : Matrix.trace Y = 0) :
    ∑ a : Fin (N ^ 2 - 1), suNGen N hN a * Y * suNGen N hN a =
      (1 / (2 * (N : ℂ))) • Y := by
  ext i l
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have hswap :
      ∑ a : Fin (N ^ 2 - 1), ∑ k : Fin N, (∑ j : Fin N, suNGen N hN a i j * Y j k) * suNGen N hN a k l =
      ∑ j : Fin N, ∑ k : Fin N, Y j k * (∑ a : Fin (N ^ 2 - 1), suNGen N hN a i j * suNGen N hN a k l) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hswap]
  simp_rw [suN_completeness hN]
  have hsplit : ∀ j k : Fin N,
      Y j k * ((-1 / 2 : ℂ) * ((if i = l ∧ j = k then (1 : ℂ) else 0) -
        1 / (N : ℂ) * (if i = j ∧ k = l then (1 : ℂ) else 0))) =
      (-1 / 2 : ℂ) * (if i = l ∧ j = k then Y j k else 0) +
      (1 / (2 * (N : ℂ))) * (if i = j ∧ k = l then Y j k else 0) := by
    intro j k
    split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have htr0 : ∑ j : Fin N, ∑ k : Fin N, (if i = l ∧ j = k then Y j k else 0) = 0 := by
    by_cases hil : i = l
    · simp only [hil, true_and]
      have : ∀ j : Fin N, ∑ k : Fin N, (if j = k then Y j k else 0) = Y j j := by
        intro j
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk.symm]
        · simp
      simp_rw [this]
      simpa [Matrix.trace, Matrix.diag] using hY
    · simp [hil]
  have hpick : ∑ j : Fin N, ∑ k : Fin N, (if i = j ∧ k = l then Y j k else 0) = Y i l := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single l]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    · intro j _ hj
      exact Finset.sum_eq_zero fun k _ => by simp [hj.symm]
    · simp
  rw [htr0, hpick, mul_zero, zero_add]

/-! ### 3. Coordinate Embedding `Vec (N² - 1) ↔ su(N)` and `MetricLieAlg` Structure -/

/-- Lift coordinate vector `v : Vec (N² - 1)` to a traceless skew-Hermitian `N × N` matrix. -/
def suNToMat {N : ℕ} (hN : 2 ≤ N) (v : Vec (N ^ 2 - 1)) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ a : Fin (N ^ 2 - 1), (v a : ℂ) • suNGen N hN a

/-- Project a matrix `X` to `Vec (N² - 1)` via `a ↦ matInner (T_a) X`. -/
def suNFromMat {N : ℕ} (hN : 2 ≤ N) (X : Matrix (Fin N) (Fin N) ℂ) : Vec (N ^ 2 - 1) :=
  fun a => matInner (suNGen N hN a) X

lemma suNToMat_skewHerm {N : ℕ} (hN : 2 ≤ N) (v : Vec (N ^ 2 - 1)) :
    (suNToMat hN v)ᴴ = -suNToMat hN v := by
  unfold suNToMat
  rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    suNGen_skewHerm, smul_neg]

lemma suNToMat_trace_zero {N : ℕ} (hN : 2 ≤ N) (v : Vec (N ^ 2 - 1)) :
    Matrix.trace (suNToMat hN v) = 0 := by
  unfold suNToMat
  rw [Matrix.trace_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Matrix.trace_smul, suNGen_trace_zero, smul_zero]

lemma matInner_add_right {N : ℕ} (X Y Z : Matrix (Fin N) (Fin N) ℂ) :
    matInner X (Y + Z) = matInner X Y + matInner X Z := by
  unfold matInner; rw [mul_add, Matrix.trace_add, Complex.add_re]; ring

lemma matInner_add_left {N : ℕ} (X Y Z : Matrix (Fin N) (Fin N) ℂ) :
    matInner (X + Y) Z = matInner X Z + matInner Y Z := by
  unfold matInner; rw [add_mul, Matrix.trace_add, Complex.add_re]; ring

lemma matInner_smul_right {N : ℕ} (c : ℝ) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    matInner X ((c : ℂ) • Y) = c * matInner X Y := by
  unfold matInner; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]; ring

lemma matInner_smul_left {N : ℕ} (c : ℝ) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    matInner ((c : ℂ) • X) Y = c * matInner X Y := by
  unfold matInner; rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]; ring

lemma matInner_sum_right {N : ℕ} {ι : Type*} (s : Finset ι)
    (X : Matrix (Fin N) (Fin N) ℂ) (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    matInner X (∑ i ∈ s, f i) = ∑ i ∈ s, matInner X (f i) := by
  unfold matInner; rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]

lemma matInner_sum_left {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin N) (Fin N) ℂ) (Y : Matrix (Fin N) (Fin N) ℂ) :
    matInner (∑ i ∈ s, f i) Y = ∑ i ∈ s, matInner (f i) Y := by
  unfold matInner; rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]

lemma matInner_comm {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    matInner X Y = matInner Y X := by
  unfold matInner; rw [Matrix.trace_mul_comm]

lemma suNFromMat_suNToMat {N : ℕ} (hN : 2 ≤ N) (v : Vec (N ^ 2 - 1)) :
    suNFromMat hN (suNToMat hN v) = v := by
  funext a
  unfold suNFromMat suNToMat
  rw [matInner_sum_right]
  simp_rw [matInner_smul_right, suNGen_orthonormal]
  simp

/-- Any skew-Hermitian traceless matrix `X` is reconstructed identically by its `su(N)` coordinates. -/
theorem suNToMat_suNFromMat {N : ℕ} (hN : 2 ≤ N) (X : Matrix (Fin N) (Fin N) ℂ)
    (hskew : Xᴴ = -X) (htr : Matrix.trace X = 0) :
    suNToMat hN (suNFromMat hN X) = X := by
  ext i j
  unfold suNToMat suNFromMat
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hreal : ∀ a : Fin (N ^ 2 - 1),
      (matInner (suNGen N hN a) X : ℂ) = -2 * Matrix.trace (suNGen N hN a * X) := by
    intro a
    unfold matInner
    have hconj : star (Matrix.trace (suNGen N hN a * X)) = Matrix.trace (suNGen N hN a * X) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hskew, suNGen_skewHerm,
        neg_mul_neg, Matrix.trace_mul_comm]
    have him : (Matrix.trace (suNGen N hN a * X)).im = 0 := by
      have h' := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at h'
      linarith
    apply Complex.ext
    · simp
    · simp [him]
  simp_rw [hreal]
  have hexp : ∑ a : Fin (N ^ 2 - 1), (-2 * Matrix.trace (suNGen N hN a * X)) * suNGen N hN a i j =
      -2 * ∑ k : Fin N, ∑ l : Fin N, X l k *
        (∑ a : Fin (N ^ 2 - 1), suNGen N hN a i j * suNGen N hN a k l) := by
    simp_rw [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hexp]
  simp_rw [suN_completeness hN]
  have hsplit : ∀ k l : Fin N,
      X l k * ((-1 / 2 : ℂ) * ((if i = l ∧ j = k then (1 : ℂ) else 0) -
        1 / (N : ℂ) * (if i = j ∧ k = l then (1 : ℂ) else 0))) =
      (-1 / 2 : ℂ) * (if i = l ∧ j = k then X l k else 0) +
      (1 / (2 * (N : ℂ))) * (if i = j ∧ k = l then X l k else 0) := by
    intro k l; split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ k : Fin N, ∑ l : Fin N, (if i = l ∧ j = k then X l k else 0) = X i j := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hl; simp [hl.symm]
      · simp
    · intro k _ hk; exact Finset.sum_eq_zero fun l _ => by simp [hk.symm]
    · simp
  have h2 : ∑ k : Fin N, ∑ l : Fin N, (if i = j ∧ k = l then X l k else 0) = 0 := by
    by_cases hij : i = j
    · simp only [hij, true_and]
      have : ∀ k : Fin N, ∑ l : Fin N, (if k = l then X l k else 0) = X k k := by
        intro k
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hl; simp [hl.symm]
        · simp
      simp_rw [this]
      simpa [Matrix.trace, Matrix.diag] using htr
    · simp [hij]
  rw [h1, h2, mul_zero, add_zero]
  ring

lemma matComm_skewHerm {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : Xᴴ = -X) (hY : Yᴴ = -Y) : (matComm X Y)ᴴ = -matComm X Y := by
  unfold matComm
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX, hY]
  simp

lemma matComm_trace_zero {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace (matComm X Y) = 0 := by
  unfold matComm
  rw [Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]

lemma matInner_suNToMat {N : ℕ} (hN : 2 ≤ N) (u v : Vec (N ^ 2 - 1)) :
    matInner (suNToMat hN u) (suNToMat hN v) = euclInner u v := by
  unfold suNToMat euclInner
  rw [matInner_sum_left]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [matInner_smul_left, matInner_sum_right]
  simp_rw [matInner_smul_right, suNGen_orthonormal]
  simp

lemma suNToMat_add {N : ℕ} (hN : 2 ≤ N) (u v : Vec (N ^ 2 - 1)) :
    suNToMat hN (u + v) = suNToMat hN u + suNToMat hN v := by
  unfold suNToMat
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [add_smul]

lemma suNToMat_smul {N : ℕ} (hN : 2 ≤ N) (c : ℝ) (u : Vec (N ^ 2 - 1)) :
    suNToMat hN (c • u) = (c : ℂ) • suNToMat hN u := by
  unfold suNToMat
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, smul_smul]

lemma suNToMat_eVec {N : ℕ} (hN : 2 ≤ N) (a : Fin (N ^ 2 - 1)) :
    suNToMat hN (eVec a) = suNGen N hN a := by
  unfold suNToMat eVec
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · simp

/-- **The general `su(N)` (`N ≥ 2`) metric Lie algebra** on `Vec (N² - 1)` in trace normalization
`Tr(T_a T_b) = -(1/2) δ_{ab}`. Specializes to `su(2)` (`d = 3`), `su(3)` (`d = 8`), `su(4)` (`d = 15`),
and every `N ≥ 2`. -/
def suN (N : ℕ) (hN : 2 ≤ N) : MetricLieAlg (N ^ 2 - 1) where
  bracket u v := suNFromMat hN (matComm (suNToMat hN u) (suNToMat hN v))
  bracket_add_left u v w := by
    funext a
    simp only [suNFromMat, matComm, suNToMat_add, add_mul, mul_add, Pi.add_apply]
    have : (suNToMat hN u * suNToMat hN w + suNToMat hN v * suNToMat hN w) -
        (suNToMat hN w * suNToMat hN u + suNToMat hN w * suNToMat hN v) =
        (suNToMat hN u * suNToMat hN w - suNToMat hN w * suNToMat hN u) +
        (suNToMat hN v * suNToMat hN w - suNToMat hN w * suNToMat hN v) := by abel
    rw [this, matInner_add_right]
  bracket_smul_left c u v := by
    funext a
    simp only [suNFromMat, matComm, suNToMat_smul, Matrix.smul_mul, Matrix.mul_smul,
      ← smul_sub, Pi.smul_apply, smul_eq_mul]
    exact matInner_smul_right c _ _
  bracket_antisymm u v := by
    funext a
    simp only [suNFromMat, matComm, Pi.neg_apply]
    unfold matInner
    have hsub : suNToMat hN u * suNToMat hN v - suNToMat hN v * suNToMat hN u =
        -(suNToMat hN v * suNToMat hN u - suNToMat hN u * suNToMat hN v) := by abel
    rw [hsub, mul_neg, Matrix.trace_neg, Complex.neg_re]
    ring
  bracket_jacobi u v w := by
    have hback : ∀ x y : Vec (N ^ 2 - 1),
        suNToMat hN (suNFromMat hN (matComm (suNToMat hN x) (suNToMat hN y))) =
          matComm (suNToMat hN x) (suNToMat hN y) := fun x y =>
      suNToMat_suNFromMat hN _ (matComm_skewHerm (suNToMat_skewHerm hN x) (suNToMat_skewHerm hN y))
        (matComm_trace_zero _ _)
    funext a
    simp only [Pi.add_apply, Pi.zero_apply, suNFromMat, hback]
    rw [← matInner_add_right, ← matInner_add_right]
    have hjac : matComm (suNToMat hN u) (matComm (suNToMat hN v) (suNToMat hN w)) +
        matComm (suNToMat hN v) (matComm (suNToMat hN w) (suNToMat hN u)) +
        matComm (suNToMat hN w) (matComm (suNToMat hN u) (suNToMat hN v)) = 0 := by
      unfold matComm; noncomm_ring
    rw [hjac]
    simp [matInner]
  ad_invariant u v w := by
    have hback : ∀ x y : Vec (N ^ 2 - 1),
        suNToMat hN (suNFromMat hN (matComm (suNToMat hN x) (suNToMat hN y))) =
          matComm (suNToMat hN x) (suNToMat hN y) := fun x y =>
      suNToMat_suNFromMat hN _ (matComm_skewHerm (suNToMat_skewHerm hN x) (suNToMat_skewHerm hN y))
        (matComm_trace_zero _ _)
    rw [← matInner_suNToMat hN, ← matInner_suNToMat hN, hback, hback]
    unfold matInner matComm
    set X := suNToMat hN u
    set Y := suNToMat hN v
    set Z := suNToMat hN w
    have h1 : Matrix.trace ((X * Y - Y * X) * Z) + Matrix.trace (Y * (X * Z - Z * X)) = 0 := by
      rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc]
      have hc1 : Matrix.trace (X * (Y * Z)) = Matrix.trace (Y * (Z * X)) := by
        calc Matrix.trace (X * (Y * Z)) = Matrix.trace ((Y * Z) * X) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace (Y * (Z * X)) := by rw [Matrix.mul_assoc]
      rw [hc1]
      ring
    have hre := congrArg Complex.re h1
    simp only [Complex.add_re, Complex.zero_re] at hre
    linarith

lemma suNToMat_bracket {N : ℕ} (hN : 2 ≤ N) (u v : Vec (N ^ 2 - 1)) :
    suNToMat hN ((suN N hN).bracket u v) = matComm (suNToMat hN u) (suNToMat hN v) :=
  suNToMat_suNFromMat hN _ (matComm_skewHerm (suNToMat_skewHerm hN u) (suNToMat_skewHerm hN v))
    (matComm_trace_zero _ _)

/-- **Universal Adjoint Casimir Theorem for `su(N)` (`N ≥ 2`)**:
`HasAdjointCasimir (suN N hN) (N : ℝ)`, i.e. `∑_a (ad_{e_a})ᵀ (ad_{e_a}) = N • I`. -/
theorem suN_hasAdjointCasimir (N : ℕ) (hN : 2 ≤ N) :
    HasAdjointCasimir (suN N hN) (N : ℝ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hlhs :
      ∑ a : Fin (N ^ 2 - 1), ∑ c : Fin (N ^ 2 - 1),
        (suN N hN).adMat (eVec a) c i * (suN N hN).adMat (eVec a) c j =
      ∑ a : Fin (N ^ 2 - 1),
        matInner (matComm (suNGen N hN a) (suNGen N hN i))
                 (matComm (suNGen N hN a) (suNGen N hN j)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have heq : ∑ c : Fin (N ^ 2 - 1),
        (suN N hN).adMat (eVec a) c i * (suN N hN).adMat (eVec a) c j =
        euclInner ((suN N hN).bracket (eVec a) (eVec i)) ((suN N hN).bracket (eVec a) (eVec j)) := rfl
    rw [heq, ← matInner_suNToMat hN, suNToMat_bracket, suNToMat_bracket,
      suNToMat_eVec, suNToMat_eVec, suNToMat_eVec]
  rw [hlhs]
  have htr_comm : ∀ a : Fin (N ^ 2 - 1),
      Matrix.trace (matComm (suNGen N hN a) (suNGen N hN i) *
                    matComm (suNGen N hN a) (suNGen N hN j)) =
      Matrix.trace ((suNGen N hN a * suNGen N hN i * suNGen N hN a) * suNGen N hN j) +
      Matrix.trace ((suNGen N hN a * suNGen N hN j * suNGen N hN a) * suNGen N hN i) -
      Matrix.trace ((suNGen N hN a * suNGen N hN a) * (suNGen N hN i * suNGen N hN j)) -
      Matrix.trace ((suNGen N hN a * suNGen N hN a) * (suNGen N hN j * suNGen N hN i)) := by
    intro a
    set A := suNGen N hN a; set I := suNGen N hN i; set J := suNGen N hN j
    unfold matComm
    have hexp : (A * I - I * A) * (A * J - J * A) =
        A * I * A * J - A * I * J * A - I * A * A * J + I * A * J * A := by noncomm_ring
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
    have h1 : Matrix.trace (A * I * J * A) = Matrix.trace ((A * A) * (I * J)) := by
      rw [Matrix.trace_mul_comm (A * I * J) A]; simp only [Matrix.mul_assoc]
    have h2 : Matrix.trace (I * A * A * J) = Matrix.trace ((A * A) * (J * I)) := by
      rw [show I * A * A * J = I * (A * A * J) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have h3 : Matrix.trace (I * A * J * A) = Matrix.trace ((A * J * A) * I) := by
      rw [show I * A * J * A = I * (A * J * A) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
    rw [h1, h2, h3]
    ring
  unfold matInner
  simp_rw [htr_comm, ← Finset.mul_sum, ← Complex.re_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp_rw [← Matrix.trace_sum, ← Finset.sum_mul]
  rw [suN_adjoint_sandwich hN _ (suNGen_trace_zero hN i),
      suN_adjoint_sandwich hN _ (suNGen_trace_zero hN j),
      suN_fundCasimir hN]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_mul_comm (suNGen N hN j) (suNGen N hN i)]
  have hcomb :
      (1 / (2 * (N : ℂ))) * Matrix.trace (suNGen N hN i * suNGen N hN j) +
      (1 / (2 * (N : ℂ))) * Matrix.trace (suNGen N hN i * suNGen N hN j) -
      (-(((N : ℂ) ^ 2 - 1) / (2 * (N : ℂ)))) * Matrix.trace (suNGen N hN i * suNGen N hN j) -
      (-(((N : ℂ) ^ 2 - 1) / (2 * (N : ℂ)))) * Matrix.trace (suNGen N hN i * suNGen N hN j) =
      (N : ℂ) * Matrix.trace (suNGen N hN i * suNGen N hN j) := by
    have hneN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hneN]
    ring
  rw [hcomb, Complex.mul_re, Complex.natCast_re, Complex.natCast_im]
  have horth := suNGen_orthonormal hN i j
  unfold matInner at horth
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one, zero_mul, sub_zero] at horth ⊢
    nlinarith
  · simp only [hij, ↓reduceIte, mul_zero, zero_mul, sub_zero] at horth ⊢
    nlinarith

/-! ### 4. Non-Abelianness & Simplicity of `su(N)` for ALL `N ≥ 2` -/

/-- Elementary diagonal Cartan element `D_{ab} = i (E_{aa} - E_{bb}) ∈ su(N)`. -/
def diagDiff (N : ℕ) (a b : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun r => if r = a then Complex.I else if r = b then -Complex.I else 0

/-- Elementary symmetric imaginary root vector `E^+_{ab} = (-i/2)(E_{ab} + E_{ba}) ∈ su(N)` (`a ≠ b`). -/
def rootSym (N : ℕ) (a b : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun r s => if (r = a ∧ s = b) ∨ (r = b ∧ s = a) then (-Complex.I / 2) else 0

/-- Elementary antisymmetric real root vector `E^-_{ab} = (1/2)(E_{ab} - E_{ba}) ∈ su(N)` (`a ≠ b`). -/
def rootAnti (N : ℕ) (a b : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun r s => if r = a ∧ s = b then (1 / 2 : ℂ) else if r = b ∧ s = a then (-1 / 2 : ℂ) else 0

lemma diagDiff_skewHerm {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    (diagDiff N a b)ᴴ = -diagDiff N a b := by
  ext r s
  unfold diagDiff
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.diagonal_apply]
  by_cases hrs : r = s
  · subst hrs
    by_cases hra : r = a
    · subst hra; simp
    · by_cases hrb : r = b
      · subst hrb; simp [hra]
      · simp [hra, hrb]
  · simp [hrs, Ne.symm hrs]

lemma diagDiff_trace_zero {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    Matrix.trace (diagDiff N a b) = 0 := by
  unfold diagDiff Matrix.trace Matrix.diag
  simp only [Matrix.diagonal_apply_eq]
  have hsub : ∀ r : Fin N, r ∉ ({a, b} : Finset (Fin N)) →
      (if r = a then Complex.I else if r = b then -Complex.I else 0) = 0 := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp [hr.1, hr.2]
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin N))) (fun r _ hr => hsub r hr),
    Finset.sum_pair hab]
  simp [Ne.symm hab]

lemma rootSym_skewHerm {N : ℕ} (a b : Fin N) : (rootSym N a b)ᴴ = -rootSym N a b := by
  ext r s
  simp only [rootSym, Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply]
  by_cases ha : (s = a ∧ r = b) ∨ (s = b ∧ r = a)
  · have hb : (r = a ∧ s = b) ∨ (r = b ∧ s = a) := by tauto
    simp only [ha, hb, ↓reduceIte, Complex.star_def, map_div₀, map_neg, Complex.conj_I, map_ofNat]
    ring
  · have hb : ¬ ((r = a ∧ s = b) ∨ (r = b ∧ s = a)) := by tauto
    simp [ha, hb]

lemma rootSym_trace_zero {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    Matrix.trace (rootSym N a b) = 0 := by
  unfold rootSym Matrix.trace Matrix.diag
  refine Finset.sum_eq_zero fun r _ => ?_
  have : ¬ (r = a ∧ r = b ∨ r = b ∧ r = a) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exact hab (h1.symm.trans h2); exact hab (h2.symm.trans h1)
  simp [this]

lemma rootAnti_skewHerm {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    (rootAnti N a b)ᴴ = -rootAnti N a b := by
  ext r s
  simp only [rootAnti, Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply]
  by_cases ha : s = a ∧ r = b
  · rcases ha with ⟨hs, hr⟩; rw [hs, hr]
    simp [hab, Ne.symm hab]; ring
  · by_cases ha2 : s = b ∧ r = a
    · rcases ha2 with ⟨hs, hr⟩; rw [hs, hr]
      simp [hab, Ne.symm hab]; ring
    · have hb1 : ¬ (r = a ∧ s = b) := fun ⟨x, y⟩ => ha2 ⟨y, x⟩
      have hb2 : ¬ (r = b ∧ s = a) := fun ⟨x, y⟩ => ha ⟨y, x⟩
      simp [ha, ha2, hb1, hb2]

lemma rootAnti_trace_zero {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    Matrix.trace (rootAnti N a b) = 0 := by
  unfold rootAnti Matrix.trace Matrix.diag
  refine Finset.sum_eq_zero fun r _ => ?_
  have h1 : ¬ (r = a ∧ r = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
  have h2 : ¬ (r = b ∧ r = a) := fun ⟨h1, h2⟩ => hab (h2.symm.trans h1)
  simp [h1, h2]

lemma matComm_diagDiff_apply {N : ℕ} (a b : Fin N) (X : Matrix (Fin N) (Fin N) ℂ) (r s : Fin N) :
    matComm (diagDiff N a b) X r s =
      ((if r = a then Complex.I else if r = b then -Complex.I else 0) -
       (if s = a then Complex.I else if s = b then -Complex.I else 0)) * X r s := by
  unfold matComm diagDiff
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

lemma matComm_diagDiff_rootSym {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    matComm (diagDiff N a b) (rootSym N a b) = (2 : ℂ) • rootAnti N a b := by
  ext r s
  rw [matComm_diagDiff_apply]
  simp only [rootSym, rootAnti, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h1 : r = a ∧ s = b
  · rcases h1 with ⟨rfl, rfl⟩
    simp only [↓reduceIte, Ne.symm hab, true_and, true_or]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -hI
  · by_cases h2 : r = b ∧ s = a
    · rcases h2 with ⟨rfl, rfl⟩
      simp only [↓reduceIte, Ne.symm hab, hab, false_and, true_and, or_true]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination hI
    · simp [h1, h2]

lemma matComm_diagDiff_rootAnti {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    matComm (diagDiff N a b) (rootAnti N a b) = (-2 : ℂ) • rootSym N a b := by
  ext r s
  rw [matComm_diagDiff_apply]
  simp only [rootSym, rootAnti, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h1 : r = a ∧ s = b
  · rcases h1 with ⟨rfl, rfl⟩
    simp only [↓reduceIte, Ne.symm hab, true_and, true_or]; ring
  · by_cases h2 : r = b ∧ s = a
    · rcases h2 with ⟨rfl, rfl⟩
      simp only [↓reduceIte, Ne.symm hab, hab, false_and, true_and, or_true]; ring
    · simp [h1, h2]

lemma matComm_rootSym_rootAnti {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    matComm (rootSym N a b) (rootAnti N a b) = (1 / 2 : ℂ) • diagDiff N a b := by
  ext r s
  unfold matComm rootSym rootAnti diagDiff
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  have h1 : ∀ k : Fin N,
      (if r = a ∧ k = b ∨ r = b ∧ k = a then -Complex.I / 2 else 0) *
      (if k = a ∧ s = b then (1 / 2 : ℂ) else if k = b ∧ s = a then -1 / 2 else 0) =
      (if r = a ∧ k = b ∧ s = a then (-Complex.I / 2) * (-1 / 2) else 0) +
      (if r = b ∧ k = a ∧ s = b then (-Complex.I / 2) * (1 / 2) else 0) := by
    intro k
    by_cases hk1 : k = b
    · subst hk1
      by_cases hra : r = a <;> by_cases hsa : s = a <;> simp [hab, Ne.symm hab, hra, hsa]
    · by_cases hk2 : k = a
      · subst hk2
        by_cases hrb : r = b <;> by_cases hsb : s = b <;> simp [hab, Ne.symm hab, hrb, hsb]
      · simp [hk1, hk2]
  have h2 : ∀ k : Fin N,
      (if r = a ∧ k = b then (1 / 2 : ℂ) else if r = b ∧ k = a then -1 / 2 else 0) *
      (if k = a ∧ s = b ∨ k = b ∧ s = a then -Complex.I / 2 else 0) =
      (if r = a ∧ k = b ∧ s = a then (1 / 2) * (-Complex.I / 2) else 0) +
      (if r = b ∧ k = a ∧ s = b then (-1 / 2) * (-Complex.I / 2) else 0) := by
    intro k
    by_cases hk1 : k = b
    · subst hk1
      by_cases hra : r = a <;> by_cases hsa : s = a <;> simp [hab, Ne.symm hab, hra, hsa]
    · by_cases hk2 : k = a
      · subst hk2
        by_cases hrb : r = b <;> by_cases hsb : s = b <;> simp [hab, Ne.symm hab, hrb, hsb]
      · simp [hk1, hk2]
  simp_rw [h1, h2, Finset.sum_add_distrib]
  have hs1 : ∑ k : Fin N, (if r = a ∧ k = b ∧ s = a then (-Complex.I / 2) * (-1 / 2 : ℂ) else 0) =
      if r = a ∧ s = a then (-Complex.I / 2) * (-1 / 2) else 0 := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  have hs2 : ∑ k : Fin N, (if r = b ∧ k = a ∧ s = b then (-Complex.I / 2) * (1 / 2 : ℂ) else 0) =
      if r = b ∧ s = b then (-Complex.I / 2) * (1 / 2) else 0 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  have hs3 : ∑ k : Fin N, (if r = a ∧ k = b ∧ s = a then (1 / 2) * (-Complex.I / 2 : ℂ) else 0) =
      if r = a ∧ s = a then (1 / 2) * (-Complex.I / 2) else 0 := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  have hs4 : ∑ k : Fin N, (if r = b ∧ k = a ∧ s = b then (-1 / 2) * (-Complex.I / 2 : ℂ) else 0) =
      if r = b ∧ s = b then (-1 / 2) * (-Complex.I / 2) else 0 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  rw [hs1, hs2, hs3, hs4]
  by_cases hrs : r = s
  · subst hrs
    by_cases hra : r = a
    · subst hra; simp [hab]; ring
    · by_cases hrb : r = b
      · subst hrb; simp [hra]; ring
      · simp [hra, hrb]
  · have hna : ¬ (r = a ∧ s = a) := fun ⟨h1', h2'⟩ => hrs (h1'.trans h2'.symm)
    have hnb : ¬ (r = b ∧ s = b) := fun ⟨h1', h2'⟩ => hrs (h1'.trans h2'.symm)
    simp [hrs, hna, hnb]

/-- **Non-Abelianness of `su(N)` for every `N ≥ 2`**. -/
theorem suN_nonabelian (N : ℕ) (hN : 2 ≤ N) :
    ∃ u v : Vec (N ^ 2 - 1), (suN N hN).bracket u v ≠ 0 := by
  let a : Fin N := ⟨0, by omega⟩
  let b : Fin N := ⟨1, by omega⟩
  have hab : a ≠ b := by intro h; have hv := congrArg Fin.val h; dsimp [a, b] at hv; omega
  refine ⟨suNFromMat hN (rootSym N a b), suNFromMat hN (rootAnti N a b), ?_⟩
  intro hzero
  have hmat := congrArg (suNToMat hN) hzero
  rw [suNToMat_bracket,
      suNToMat_suNFromMat hN _ (rootSym_skewHerm a b) (rootSym_trace_zero a b hab),
      suNToMat_suNFromMat hN _ (rootAnti_skewHerm a b hab) (rootAnti_trace_zero a b hab),
      matComm_rootSym_rootAnti a b hab] at hmat
  have h00 := congrFun (congrFun hmat a) a
  simp only [Matrix.smul_apply, diagDiff, Matrix.diagonal_apply_eq, ↓reduceIte, smul_eq_mul,
    suNToMat, Pi.zero_apply, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero,
    Matrix.zero_apply] at h00
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have h2 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  exact mul_ne_zero h2 hI h00

/-- **Root-block projection identity**: for `D = diagDiff N a b` (`a ≠ b`),
`Y := ad(D)² (ad(D)² X + X)` kills every entry EXCEPT `(a, b)` and `(b, a)`, where it multiplies
by `+12`! -/
lemma root_block_projection {N : ℕ} (a b : Fin N) (hab : a ≠ b)
    (X : Matrix (Fin N) (Fin N) ℂ) :
    let D := diagDiff N a b
    let ad2 := fun M => matComm D (matComm D M)
    ad2 (ad2 X + X) =
      Matrix.of fun r s =>
        if (r = a ∧ s = b) ∨ (r = b ∧ s = a) then (12 : ℂ) * X r s else 0 := by
  intro D ad2
  ext r s
  have had2 : ∀ M : Matrix (Fin N) (Fin N) ℂ,
      ad2 M r s =
        ((if r = a then Complex.I else if r = b then -Complex.I else 0) -
         (if s = a then Complex.I else if s = b then -Complex.I else 0)) ^ 2 * M r s := by
    intro M
    dsimp only [ad2, D]
    rw [matComm_diagDiff_apply, matComm_diagDiff_apply]
    ring
  rw [had2, Matrix.add_apply, had2]
  simp only [Matrix.of_apply]
  have h2I : (Complex.I - -Complex.I) ^ 2 = -4 := by
    calc (Complex.I - -Complex.I) ^ 2 = 4 * Complex.I ^ 2 := by ring
      _ = -4 := by rw [Complex.I_sq]; ring
  have hm2I : (-Complex.I - Complex.I) ^ 2 = -4 := by
    calc (-Complex.I - Complex.I) ^ 2 = 4 * Complex.I ^ 2 := by ring
      _ = -4 := by rw [Complex.I_sq]; ring
  have hI1 : (Complex.I - 0) ^ 2 = -1 := by rw [sub_zero, Complex.I_sq]
  have hI2 : (-Complex.I - 0) ^ 2 = -1 := by rw [sub_zero, neg_sq, Complex.I_sq]
  have hI3 : (0 - Complex.I) ^ 2 = -1 := by rw [zero_sub, neg_sq, Complex.I_sq]
  have hI4 : (0 - -Complex.I) ^ 2 = -1 := by rw [sub_neg_eq_add, zero_add, Complex.I_sq]
  by_cases hra : r = a
  · subst hra
    by_cases hsb : s = b
    · subst hsb; simp only [Ne.symm hab, ↓reduceIte, and_self, true_or, h2I]; ring
    · by_cases hsa : s = r
      · subst hsa; simp [hab]
      · simp only [hsb, hsa, and_false, or_self, ↓reduceIte, hI1]; ring
  · by_cases hrb : r = b
    · subst hrb
      by_cases hsa : s = a
      · subst hsa; simp only [Ne.symm hab, ↓reduceIte, and_self, or_true, hm2I]; ring
      · by_cases hsb : s = r
        · subst hsb; simp [hra]
        · simp only [hra, hsb, hsa, and_false, or_self, ↓reduceIte, hI2]; ring
    · by_cases hsa : s = a
      · subst hsa; simp only [hra, hrb, ↓reduceIte, false_and, or_self, hI3]; ring
      · by_cases hsb : s = b
        · subst hsb; simp only [hra, hrb, hsa, ↓reduceIte, false_and, or_self, hI4]; ring
        · simp [hra, hrb, hsa, hsb]

/-- **Simplicity of `su(N)` for ALL `N ≥ 2`** (covering `su(2)`, `su(3)`, `su(4)`, and every
`N ≥ 2` simultaneously via the root-block projection `ad(D)² (ad(D)² X + X)`). -/
theorem suN_simple (N : ℕ) (hN : 2 ≤ N) (I : Submodule ℝ (Vec (N ^ 2 - 1)))
    (hI : ∀ v w, w ∈ I → (suN N hN).bracket v w ∈ I) :
    I = ⊥ ∨ I = ⊤ := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    let inI (X : Matrix (Fin N) (Fin N) ℂ) : Prop :=
      Xᴴ = -X ∧ Matrix.trace X = 0 ∧ suNFromMat hN X ∈ I
    have inI_comm : ∀ {X Y : Matrix (Fin N) (Fin N) ℂ},
        Xᴴ = -X → Matrix.trace X = 0 → inI Y → inI (matComm X Y) := by
      intro X Y hXs hXt ⟨hYs, hYt, hYm⟩
      refine ⟨matComm_skewHerm hXs hYs, matComm_trace_zero X Y, ?_⟩
      have hbr : (suN N hN).bracket (suNFromMat hN X) (suNFromMat hN Y) ∈ I :=
        hI _ _ hYm
      have heq : (suN N hN).bracket (suNFromMat hN X) (suNFromMat hN Y) =
          suNFromMat hN (matComm X Y) := by
        change suNFromMat hN (matComm (suNToMat hN (suNFromMat hN X)) (suNToMat hN (suNFromMat hN Y))) = _
        rw [suNToMat_suNFromMat hN X hXs hXt, suNToMat_suNFromMat hN Y hYs hYt]
      rwa [heq] at hbr
    have inI_add : ∀ {X Y : Matrix (Fin N) (Fin N) ℂ}, inI X → inI Y → inI (X + Y) := by
      intro X Y ⟨hXs, hXt, hXm⟩ ⟨hYs, hYt, hYm⟩
      refine ⟨by rw [Matrix.conjTranspose_add, hXs, hYs, neg_add],
        by rw [Matrix.trace_add, hXt, hYt, add_zero], ?_⟩
      have : suNFromMat hN (X + Y) = suNFromMat hN X + suNFromMat hN Y := by
        funext a; exact matInner_add_right _ X Y
      rw [this]; exact I.add_mem hXm hYm
    have inI_smul : ∀ (c : ℝ) {X : Matrix (Fin N) (Fin N) ℂ}, inI X → inI ((c : ℂ) • X) := by
      intro c X ⟨hXs, hXt, hXm⟩
      refine ⟨by rw [Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, hXs, smul_neg],
        by rw [Matrix.trace_smul, hXt, smul_zero], ?_⟩
      have : suNFromMat hN ((c : ℂ) • X) = c • suNFromMat hN X := by
        funext a; exact matInner_smul_right c _ X
      rw [this]; exact I.smul_mem c hXm
    -- Step 1: Exhibit some pair `a ≠ b` with `diagDiff N a b ∈ inI`.
    have hex_diag : ∃ a b : Fin N, a ≠ b ∧ inI (diagDiff N a b) := by
      have hne_bot : ∃ w ∈ I, w ≠ 0 := by
        by_contra h
        push Not at h
        apply hbot
        ext w
        simp only [Submodule.mem_bot]
        exact ⟨fun hw => h w hw, fun hw => by rw [hw]; exact I.zero_mem⟩
      obtain ⟨w, hwI, hw0⟩ := hne_bot
      let X := suNToMat hN w
      have hXin : inI X := ⟨suNToMat_skewHerm hN w, suNToMat_trace_zero hN w,
        by rw [suNFromMat_suNToMat]; exact hwI⟩
      have hXne : X ≠ 0 := by
        intro h0
        apply hw0
        have h1 := congrArg (suNFromMat hN) h0
        rw [suNFromMat_suNToMat] at h1
        have h2 : suNFromMat hN (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
          funext a; simp [suNFromMat, matInner]
        exact h1.trans h2
      have hfrom_block : ∀ (a b : Fin N) (hab : a ≠ b) (M : Matrix (Fin N) (Fin N) ℂ),
          inI M → M a b ≠ 0 →
          (∀ r s, ¬ ((r = a ∧ s = b) ∨ (r = b ∧ s = a)) → M r s = 0) →
          inI (diagDiff N a b) := by
        intro a b hab M hMin hMab hMsupp
        set re0 : ℝ := (M a b).re
        set im0 : ℝ := (M a b).im
        have hMba : M b a = -star (M a b) := by
          have := congrFun (congrFun hMin.1 a) b
          simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at this
          have h2 := congrArg star this
          simpa using h2
        have hM_decomp : M = ((2 * re0 : ℝ) : ℂ) • rootAnti N a b +
            ((-2 * im0 : ℝ) : ℂ) • rootSym N a b := by
          ext r s
          simp only [Matrix.add_apply, Matrix.smul_apply, rootAnti, rootSym, Matrix.of_apply,
            smul_eq_mul]
          by_cases h1 : r = a ∧ s = b
          · rcases h1 with ⟨hr, hs⟩; rw [hr, hs]
            simp only [and_self, true_or, ↓reduceIte]
            apply Complex.ext <;> simp [re0, im0] <;> ring
          · by_cases h2 : r = b ∧ s = a
            · rcases h2 with ⟨hr, hs⟩; rw [hr, hs]
              simp only [hab, Ne.symm hab, and_self, or_true, ↓reduceIte]
              rw [hMba]
              apply Complex.ext <;> simp [re0, im0] <;> ring
            · rw [hMsupp r s (by tauto)]
              simp [h1, h2]
        let M' := matComm (diagDiff N a b) M
        have hM'in : inI M' := inI_comm (diagDiff_skewHerm a b hab) (diagDiff_trace_zero a b hab) hMin
        have hM'_decomp : M' = ((-4 * im0 : ℝ) : ℂ) • rootAnti N a b +
            ((-4 * re0 : ℝ) : ℂ) • rootSym N a b := by
          dsimp only [M']
          rw [hM_decomp]
          have hlin : ∀ (c₁ c₂ : ℂ) (A B : Matrix (Fin N) (Fin N) ℂ),
              matComm (diagDiff N a b) (c₁ • A + c₂ • B) =
                c₁ • matComm (diagDiff N a b) A + c₂ • matComm (diagDiff N a b) B := by
            intro c₁ c₂ A B; unfold matComm
            simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
            abel
          rw [hlin, matComm_diagDiff_rootAnti a b hab, matComm_diagDiff_rootSym a b hab]
          simp only [smul_smul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
          ext r s; simp; ring
        have hnorm_pos : 0 < re0 ^ 2 + im0 ^ 2 := by
          have hne : re0 ≠ 0 ∨ im0 ≠ 0 := by
            by_contra h; push Not at h
            exact hMab (Complex.ext h.1 h.2)
          rcases hne with h | h
          · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
          · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
        set d0 : ℝ := 2 * (re0 ^ 2 + im0 ^ 2)
        have hd0 : d0 ≠ 0 := by positivity
        have hAnti_eq : rootAnti N a b =
            ((re0 / d0 : ℝ) : ℂ) • M + ((-im0 / (2 * d0) : ℝ) : ℂ) • M' := by
          rw [hM_decomp, hM'_decomp]
          ext r s
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          have hdC : (d0 : ℂ) ≠ 0 := by exact_mod_cast hd0
          have hdDef : (d0 : ℂ) = 2 * ((re0 : ℂ) ^ 2 + (im0 : ℂ) ^ 2) := by
            dsimp only [d0]; push_cast; ring
          push_cast
          field_simp [hdC]
          rw [hdDef]; ring
        have hSym_eq : rootSym N a b =
            ((-im0 / d0 : ℝ) : ℂ) • M + ((-re0 / (2 * d0) : ℝ) : ℂ) • M' := by
          rw [hM_decomp, hM'_decomp]
          ext r s
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          have hdC : (d0 : ℂ) ≠ 0 := by exact_mod_cast hd0
          have hdDef : (d0 : ℂ) = 2 * ((re0 : ℂ) ^ 2 + (im0 : ℂ) ^ 2) := by
            dsimp only [d0]; push_cast; ring
          push_cast
          field_simp [hdC]
          rw [hdDef]; ring
        have hAnti_in : inI (rootAnti N a b) := by
          rw [hAnti_eq]; exact inI_add (inI_smul _ hMin) (inI_smul _ hM'in)
        have hSym_in : inI (rootSym N a b) := by
          rw [hSym_eq]; exact inI_add (inI_smul _ hMin) (inI_smul _ hM'in)
        have hbr : inI (matComm (rootSym N a b) (rootAnti N a b)) :=
          inI_comm (rootSym_skewHerm a b) (rootSym_trace_zero a b hab) hAnti_in
        rw [matComm_rootSym_rootAnti a b hab] at hbr
        have h2d : diagDiff N a b = ((2 : ℝ) : ℂ) • ((1 / 2 : ℂ) • diagDiff N a b) := by
          rw [smul_smul]; norm_num
        rw [h2d]
        exact inI_smul 2 hbr
      by_cases hoff : ∃ a b : Fin N, a ≠ b ∧ X a b ≠ 0
      · obtain ⟨a, b, hab, hXab⟩ := hoff
        refine ⟨a, b, hab, ?_⟩
        let D := diagDiff N a b
        let ad2 := fun M => matComm D (matComm D M)
        let Y := ad2 (ad2 X + X)
        have hDsk : Dᴴ = -D := diagDiff_skewHerm a b hab
        have hDtr : Matrix.trace D = 0 := diagDiff_trace_zero a b hab
        have hYin : inI Y :=
          inI_comm hDsk hDtr (inI_comm hDsk hDtr
            (inI_add (inI_comm hDsk hDtr (inI_comm hDsk hDtr hXin)) hXin))
        have hYeq : Y = Matrix.of fun r s =>
            if (r = a ∧ s = b) ∨ (r = b ∧ s = a) then (12 : ℂ) * X r s else 0 :=
          root_block_projection a b hab X
        refine hfrom_block a b hab Y hYin ?_ ?_
        · rw [hYeq]; simp only [Matrix.of_apply, and_self, true_or, ↓reduceIte]
          exact mul_ne_zero (by norm_num) hXab
        · intro r s hrs; rw [hYeq]; simp [hrs]
      · push Not at hoff
        have hdiag_ne : ∃ a b : Fin N, a ≠ b ∧ X a a ≠ X b b := by
          by_contra hall
          push Not at hall
          let i0 : Fin N := ⟨0, by omega⟩
          have hconst : ∀ r : Fin N, X r r = X i0 i0 := by
            intro r
            by_cases hr : r = i0
            · rw [hr]
            · exact hall r i0 hr
          have htr : Matrix.trace X = (N : ℂ) * X i0 i0 := by
            unfold Matrix.trace Matrix.diag
            simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hXin.2.1] at htr
          have hX0 : X i0 i0 = 0 :=
            (mul_eq_zero.mp htr.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))
          apply hXne
          ext r s
          by_cases hrs : r = s
          · subst hrs; rw [hconst r, hX0]; rfl
          · exact hoff r s hrs
        obtain ⟨a, b, hab, hXab⟩ := hdiag_ne
        refine ⟨a, b, hab, ?_⟩
        let M := matComm (rootSym N a b) X
        have hMin : inI M := inI_comm (rootSym_skewHerm a b) (rootSym_trace_zero a b hab) hXin
        have hM_apply : ∀ r s : Fin N, M r s = rootSym N a b r s * (X s s - X r r) := by
          intro r s
          unfold M matComm
          simp only [Matrix.sub_apply, Matrix.mul_apply]
          have hs1 : ∑ k : Fin N, rootSym N a b r k * X k s = rootSym N a b r s * X s s := by
            rw [Finset.sum_eq_single s]
            · intro k _ hk; rw [hoff k s hk, mul_zero]
            · simp
          have hs2 : ∑ k : Fin N, X r k * rootSym N a b k s = X r r * rootSym N a b r s := by
            rw [Finset.sum_eq_single r]
            · intro k _ hk; rw [hoff r k hk.symm, zero_mul]
            · simp
          rw [hs1, hs2]; ring
        refine hfrom_block a b hab M hMin ?_ ?_
        · rw [hM_apply]
          simp only [rootSym, Matrix.of_apply, and_self, true_or, ↓reduceIte]
          exact mul_ne_zero (by simp [Complex.I_ne_zero]) (sub_ne_zero.mpr hXab.symm)
        · intro r s hrs
          rw [hM_apply]
          simp [rootSym, hrs]
    -- Step 2: Spread from `diagDiff a₀ b₀ ∈ inI` to EVERY `diagDiff r s`, `rootSym r s`, `rootAnti r s`!
    obtain ⟨a₀, b₀, hab₀, hD₀⟩ := hex_diag
    have hpair_of_diag : ∀ {a b : Fin N} (hab : a ≠ b), inI (diagDiff N a b) →
        inI (rootSym N a b) ∧ inI (rootAnti N a b) := by
      intro a b hab hD
      have h1 : inI (matComm (rootSym N a b) (diagDiff N a b)) :=
        inI_comm (rootSym_skewHerm a b) (rootSym_trace_zero a b hab) hD
      have h2 : inI (matComm (rootAnti N a b) (diagDiff N a b)) :=
        inI_comm (rootAnti_skewHerm a b hab) (rootAnti_trace_zero a b hab) hD
      have hanti : matComm (rootSym N a b) (diagDiff N a b) = (-2 : ℂ) • rootAnti N a b := by
        have h := matComm_diagDiff_rootSym a b hab
        unfold matComm at h ⊢
        calc rootSym N a b * diagDiff N a b - diagDiff N a b * rootSym N a b
            = -(diagDiff N a b * rootSym N a b - rootSym N a b * diagDiff N a b) := by abel
          _ = -((2 : ℂ) • rootAnti N a b) := by rw [h]
          _ = (-2 : ℂ) • rootAnti N a b := by rw [neg_smul]
      have hsym : matComm (rootAnti N a b) (diagDiff N a b) = (2 : ℂ) • rootSym N a b := by
        have h := matComm_diagDiff_rootAnti a b hab
        unfold matComm at h ⊢
        calc rootAnti N a b * diagDiff N a b - diagDiff N a b * rootAnti N a b
            = -(diagDiff N a b * rootAnti N a b - rootAnti N a b * diagDiff N a b) := by abel
          _ = -((-2 : ℂ) • rootSym N a b) := by rw [h]
          _ = (2 : ℂ) • rootSym N a b := by rw [neg_smul, neg_neg]
      rw [hanti] at h1; rw [hsym] at h2
      constructor
      · have : rootSym N a b = ((1 / 2 : ℝ) : ℂ) • ((2 : ℂ) • rootSym N a b) := by
          rw [smul_smul]; norm_num
        rw [this]; exact inI_smul (1 / 2) h2
      · have : rootAnti N a b = ((-1 / 2 : ℝ) : ℂ) • ((-2 : ℂ) • rootAnti N a b) := by
          rw [smul_smul]; norm_num
        rw [this]; exact inI_smul (-1 / 2) h1
    have hdiag_a0 : ∀ c : Fin N, a₀ ≠ c → inI (diagDiff N a₀ c) := by
      intro c hac
      by_cases hcb : c = b₀
      · subst hcb; exact hD₀
      · have h1 : matComm (diagDiff N a₀ b₀) (rootSym N a₀ c) = (1 : ℂ) • rootAnti N a₀ c := by
          ext r s
          rw [matComm_diagDiff_apply]
          simp only [rootSym, rootAnti, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, one_mul]
          by_cases h1' : r = a₀ ∧ s = c
          · rcases h1' with ⟨hr, hs⟩; rw [hr, hs]
            simp only [Ne.symm hac, hcb, and_self, true_or, ↓reduceIte]
            have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
            linear_combination -(1 / 2 : ℂ) * hI
          · by_cases h2' : r = c ∧ s = a₀
            · rcases h2' with ⟨hr, hs⟩; rw [hr, hs]
              simp only [hac, Ne.symm hac, hcb, and_self, or_true, ↓reduceIte]
              have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
              linear_combination (1 / 2 : ℂ) * hI
            · simp [h1', h2']
        have hanti_in : inI (rootAnti N a₀ c) := by
          have hc := inI_comm (rootSym_skewHerm a₀ c) (rootSym_trace_zero a₀ c hac) hD₀
          have heq : matComm (rootSym N a₀ c) (diagDiff N a₀ b₀) = (-1 : ℂ) • rootAnti N a₀ c := by
            unfold matComm at h1 ⊢
            calc rootSym N a₀ c * diagDiff N a₀ b₀ - diagDiff N a₀ b₀ * rootSym N a₀ c
                = -(diagDiff N a₀ b₀ * rootSym N a₀ c - rootSym N a₀ c * diagDiff N a₀ b₀) := by abel
              _ = -((1 : ℂ) • rootAnti N a₀ c) := by rw [h1]
              _ = (-1 : ℂ) • rootAnti N a₀ c := by rw [neg_smul]
          rw [heq] at hc
          have : rootAnti N a₀ c = ((-1 : ℝ) : ℂ) • ((-1 : ℂ) • rootAnti N a₀ c) := by
            rw [smul_smul]; norm_num
          rw [this]; exact inI_smul (-1) hc
        have hbr := inI_comm (rootSym_skewHerm a₀ c) (rootSym_trace_zero a₀ c hac) hanti_in
        rw [matComm_rootSym_rootAnti a₀ c hac] at hbr
        have : diagDiff N a₀ c = ((2 : ℝ) : ℂ) • ((1 / 2 : ℂ) • diagDiff N a₀ c) := by
          rw [smul_smul]; norm_num
        rw [this]; exact inI_smul 2 hbr
    have hall_diag : ∀ a b : Fin N, a ≠ b → inI (diagDiff N a b) := by
      intro a b hab
      by_cases ha : a = a₀
      · subst ha; exact hdiag_a0 b hab
      · by_cases hb : b = a₀
        · rw [hb]
          have hneg : diagDiff N a a₀ = ((-1 : ℝ) : ℂ) • diagDiff N a₀ a := by
            ext r s; unfold diagDiff
            simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
            by_cases hrs : r = s
            · subst hrs
              by_cases hra : r = a
              · subst hra; simp [ha]
              · by_cases hr0 : r = a₀
                · subst hr0; simp [hra]
                · simp [hra, hr0]
            · simp [hrs]
          rw [hneg]; exact inI_smul (-1) (hdiag_a0 a (Ne.symm ha))
        · have hsub : diagDiff N a b =
              diagDiff N a₀ b + ((-1 : ℝ) : ℂ) • diagDiff N a₀ a := by
            ext r s; unfold diagDiff
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
            by_cases hrs : r = s
            · subst hrs
              by_cases hr0 : r = a₀
              · subst hr0; simp [Ne.symm ha, Ne.symm hb]
              · by_cases hra : r = a
                · subst hra; simp [hr0, hab]
                · by_cases hrb : r = b
                  · subst hrb; simp [hr0, hra]
                  · simp [hr0, hra, hrb]
            · simp [hrs]
          rw [hsub]
          exact inI_add (hdiag_a0 b (Ne.symm hb)) (inI_smul (-1) (hdiag_a0 a (Ne.symm ha)))
    -- Step 3: Every basis generator `suNGen N hN a` lies in `inI`, hence `eVec a ∈ I`, hence `I = ⊤`!
    have hgen_in : ∀ a : Fin (N ^ 2 - 1), eVec a ∈ I := by
      intro a
      let p := (suNIdxEquiv N hN a).1
      have hpne : p ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) := (suNIdxEquiv N hN a).2
      have hgen_inI : inI (suNGen N hN a) := by
        unfold suNGen uNBasis
        change inI (if p.1.1 < p.2.1 then _ else if p.2.1 < p.1.1 then _ else _)
        by_cases h1 : p.1.1 < p.2.1
        · have hne : p.1 ≠ p.2 := fun h => by rw [h] at h1; exact lt_irrefl _ h1
          simp only [h1, ↓reduceIte]
          exact (hpair_of_diag hne (hall_diag p.1 p.2 hne)).1
        · by_cases h2 : p.2.1 < p.1.1
          · have hne : p.2 ≠ p.1 := fun h => by rw [h] at h2; exact lt_irrefl _ h2
            simp only [h1, h2, ↓reduceIte]
            exact (hpair_of_diag hne (hall_diag p.2 p.1 hne)).2
          · simp only [h1, h2, ↓reduceIte]
            have hpeq : p.1 = p.2 := Fin.ext (by omega)
            have hm0 : p.1.1 ≠ 0 := by
              intro hz
              apply hpne
              have h10 : p.1 = ⟨0, by omega⟩ := Fin.ext hz
              exact Prod.ext h10 (hpeq.symm.trans h10)
            set c : ℝ := -1 / (Real.sqrt 2 * Real.sqrt ((p.1.1 : ℝ) * ((p.1.1 : ℝ) + 1)))
            let sLt : Finset (Fin N) := Finset.univ.filter (fun r : Fin N => r.1 < p.1.1)
            have hdecomp : Matrix.diagonal (fun r : Fin N =>
                (-Complex.I / (Real.sqrt 2 : ℂ)) * (cartanDiag N p.1 r : ℂ)) =
                ∑ r ∈ sLt, ((c : ℝ) : ℂ) • diagDiff N r p.1 := by
              have hcard : sLt.card = p.1.1 := by
                have hbij : sLt.card = (Finset.range p.1.1).card := by
                  refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
                  · intro r hr
                    simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and] at hr
                    exact Finset.mem_range.mpr hr
                  · intro r₁ _ r₂ _ h; exact Fin.ext h
                  · intro k hk
                    have hkm : k < p.1.1 := Finset.mem_range.mp hk
                    refine ⟨⟨k, hkm.trans p.1.2⟩, ?_, rfl⟩
                    simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and]
                    exact hkm
                simpa using hbij
              ext i j
              simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, diagDiff,
                smul_eq_mul]
              by_cases hij : i = j
              · subst hij
                simp only [↓reduceIte]
                by_cases hilt : i.1 < p.1.1
                · have himem : i ∈ sLt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt⟩
                  have hine : i ≠ p.1 := fun h => by rw [h] at hilt; exact lt_irrefl _ hilt
                  rw [Finset.sum_eq_single i]
                  · simp only [↓reduceIte, cartanDiag, hm0, hilt, c]
                    push_cast; ring
                  · intro r _ hri
                    simp only [hri.symm, hine, ↓reduceIte, mul_zero]
                  · intro hnot; exact absurd himem hnot
                · by_cases hieq : i = p.1
                  · rw [hieq]
                    have hterm : ∀ r ∈ sLt,
                        ((c : ℝ) : ℂ) * (if p.1 = r then Complex.I else if p.1 = p.1 then -Complex.I else 0) =
                        ((c : ℝ) : ℂ) * (-Complex.I) := by
                      intro r hr
                      simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and] at hr
                      have hir : p.1 ≠ r := fun h => by rw [h] at hr; exact lt_irrefl _ hr
                      simp [hir]
                    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
                    have hnotlt : ¬ p.1.1 < p.1.1 := lt_irrefl _
                    simp only [cartanDiag, hm0, hnotlt, ↓reduceIte, c]
                    push_cast; ring
                  · have hne1 : i.1 ≠ p.1.1 := fun h => hieq (Fin.ext h)
                    have hterm : ∀ r ∈ sLt,
                        ((c : ℝ) : ℂ) * (if i = r then Complex.I else if i = p.1 then -Complex.I else 0) = 0 := by
                      intro r hr
                      simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and] at hr
                      have hir : i ≠ r := fun h => by rw [← h] at hr; exact hilt hr
                      simp [hir, hieq]
                    rw [Finset.sum_congr rfl hterm, Finset.sum_const_zero]
                    simp only [cartanDiag, hm0, hilt, hne1, ↓reduceIte, Complex.ofReal_zero, mul_zero]
              · simp only [hij, ↓reduceIte]
                exact (Finset.sum_eq_zero fun r _ => by simp).symm
            rw [hdecomp]
            have hsum_inI : ∀ s : Finset (Fin N), (∀ r ∈ s, r ≠ p.1) →
                inI (∑ r ∈ s, ((c : ℝ) : ℂ) • diagDiff N r p.1) := by
              intro s hs
              induction s using Finset.induction_on with
              | empty =>
                simp only [Finset.sum_empty]
                refine ⟨by simp, by simp, ?_⟩
                have : suNFromMat hN (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
                  funext b; simp [suNFromMat, matInner]
                rw [this]; exact I.zero_mem
              | insert r s' hr ih =>
                rw [Finset.sum_insert hr]
                refine inI_add (inI_smul c (hall_diag r p.1 (hs r (Finset.mem_insert_self r s')))) ?_
                exact ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
            refine hsum_inI sLt fun r hr => ?_
            simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and] at hr
            intro h; rw [h] at hr; exact lt_irrefl _ hr
      have heq : suNFromMat hN (suNGen N hN a) = eVec a := by
        rw [← suNToMat_eVec hN a, suNFromMat_suNToMat]
      rw [← heq]
      exact hgen_inI.2.2
    rw [Submodule.eq_top_iff']
    intro x
    have hx : x = ∑ a : Fin (N ^ 2 - 1), x a • eVec a := by
      funext b; simp [eVec, Pi.single_apply]
    rw [hx]
    exact I.sum_mem fun a _ => I.smul_mem (x a) (hgen_in a)

/-! ### 5. Explicit Instantiations: `SU(2)`, `SU(3)`, `SU(4)` ("4SU"), and Abelian `U(1)` -/

/-- `su(2)` (`d = 3`, `C_A = 2`) instantiated from the universal `suN` construction. -/
abbrev su2Alg : MetricLieAlg 3 := suN 2 (by omega)

/-- `su(3)` (`d = 8`, `C_A = 3`) instantiated from the universal `suN` construction. -/
abbrev su3Alg : MetricLieAlg 8 := suN 3 (by omega)

/-- `su(4)` (`d = 15`, `C_A = 4`) instantiated from the universal `suN` construction. -/
abbrev su4Alg : MetricLieAlg 15 := suN 4 (by omega)

theorem su2Alg_casimir : HasAdjointCasimir su2Alg 2 := by
  simpa using suN_hasAdjointCasimir 2 (by omega)

theorem su3Alg_casimir : HasAdjointCasimir su3Alg 3 := by
  simpa using suN_hasAdjointCasimir 3 (by omega)

theorem su4Alg_casimir : HasAdjointCasimir su4Alg 4 := by
  simpa using suN_hasAdjointCasimir 4 (by omega)

theorem su4Alg_simple :
    ∀ I : Submodule ℝ (Vec 15),
      (∀ v w, w ∈ I → su4Alg.bracket v w ∈ I) → I = ⊥ ∨ I = ⊤ :=
  suN_simple 4 (by omega)

/-- Abelian `u(1)` metric Lie algebra (`d = 1`, zero bracket, `C_A = 0`). -/
def u1Alg : MetricLieAlg 1 where
  bracket _ _ := 0
  bracket_add_left _ _ _ := by simp
  bracket_smul_left _ _ _ := by simp
  bracket_antisymm _ _ := by simp
  bracket_jacobi _ _ _ := by simp
  ad_invariant _ _ _ := by simp [euclInner]

theorem u1Alg_abelian (X Y : Vec 1) : u1Alg.bracket X Y = 0 := rfl

theorem u1Alg_hasAdjointCasimir : HasAdjointCasimir u1Alg 0 := by
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, Matrix.transpose_apply, MetricLieAlg.adMat, u1Alg]

/-! ### 6. 4D One-Loop Asymptotic Freedom & Complex Strip Width Contrast (`SU(N)` vs `U(1)`) -/

/-- Exact 4D one-loop Yang–Mills beta-function coefficient `b₀(cA) = 11 cA / (48 π²)`. -/
def beta04D (cA : ℝ) : ℝ := 11 * cA / (48 * Real.pi ^ 2)

/-- Complex coupling strip half-width `w(cA) = π b₀(cA) = 11 cA / (48 π)` from the
asymptotically free thermal rigidity benchmark. -/
def stripWidth4D (cA : ℝ) : ℝ := Real.pi * beta04D cA

theorem stripWidth4D_eq (cA : ℝ) : stripWidth4D cA = 11 * cA / (48 * Real.pi) := by
  unfold stripWidth4D beta04D
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

theorem beta04D_pos_iff (cA : ℝ) : 0 < beta04D cA ↔ 0 < cA := by
  unfold beta04D
  have hden : 0 < 48 * Real.pi ^ 2 := by positivity
  rw [div_pos_iff_of_pos_right hden]
  constructor <;> intro h <;> linarith

theorem beta04D_suN_pos (N : ℕ) (hN : 2 ≤ N) : 0 < beta04D (N : ℝ) :=
  (beta04D_pos_iff _).mpr (by exact_mod_cast (by omega : 0 < N))

theorem beta04D_u1_zero : beta04D 0 = 0 := by
  simp [beta04D]

theorem stripWidth4D_su4 : stripWidth4D 4 = 11 / (12 * Real.pi) := by
  rw [stripWidth4D_eq]; ring

theorem stripWidth4D_u1_zero : stripWidth4D 0 = 0 := by
  simp [stripWidth4D, beta04D]

end YMMassGap.QuantumRigidity
