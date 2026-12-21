module
public import hadamard_det.eigenvalue_max
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Data.Nat.Factorial.Basic
@[expose] public section
noncomputable section

/-!
# Infinite Hadamard Matrix Families & Exact Certified Maximal Determinants

Constructive counterparts to the universal upper bounds in `fischer_hadamard.lean` and
`eigenvalue_max.lean` for **ProofAtlas `#372` (Hadamard Maximal Determinant Problem)** and
**ProofAtlas `#234` (Hadamard Matrix Existence Conjecture)**:

1. **Sylvester Hadamard Family (`sylvester`, `sylvester_isHadamard`, `sylvester_det_sq`)**:
   Explicit inductive construction of Hadamard matrices of order `2^k` for ALL `k : ℕ`,
   attaining exact Hadamard equality `(det A)² = (2^k)^{2^k}`.
2. **Paley Type I Hadamard Family (`paleyMatrix`, `paley_isHadamard`, `paley_det_sq`,
   `infinitely_many_paley_hadamard`)**:
   Explicit quadratic-residue construction for EVERY prime `p ≡ 3 (mod 4)`, giving infinitely
   many non-power-of-two orders `p + 1` (`4, 8, 12, 20, 24, 32, 44, 48, 60, ...`) attaining
   exact Hadamard equality `(det A)² = (p + 1)^{p + 1}`.
3. **General Equicorrelation Determinant Formula (`det_diag_add_const`)**:
   For every `n ≥ 1` and `c, a : ℝ`, `det(c • I_n + a • J_n) = c^{n-1} * (c + n * a)`.
4. **Exact Certified Maximal Determinants (`exact_D1` through `exact_D6`)**:
   - `D(1) = 1`, `D(2) = 2`, `D(3) = 4` (Barba + `4 ∣ det`), `D(4) = 16` (Sylvester),
   - `D(5) = 48` (attaining Barba's exact bound `√(9 · 4⁴) = 48` via `J_5 - 2 I_5`),
   - `D(6) = 160` (attaining Ehlich–Wojtas's exact bound `10 · 4² = 160` via the `6 × 6`
     block matrix `[[J_3 - 2 I_3, J_3], [J_3, 2 I_3 - J_3]]`).
-/

namespace HadamardDet
open scoped Matrix
open Matrix

/-! ### 1. Sylvester Hadamard Matrices (Order `2^k`, all `k : ℕ`) -/

def finPowSuccEquiv (k : ℕ) : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
  finSumFinEquiv.trans (finCongr (by ring))

/-- Explicit Sylvester Hadamard matrix of order `2^k`. -/
def sylvester : (k : ℕ) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ
  | 0 => !![1]
  | k + 1 =>
    let H := sylvester k
    Matrix.reindex (finPowSuccEquiv k) (finPowSuccEquiv k) (Matrix.fromBlocks H H H (-H))

/-- Every Sylvester matrix `sylvester k` is a Hadamard matrix of order `2^k`. -/
theorem sylvester_isHadamard : ∀ k : ℕ, IsHadamard (sylvester k)
  | 0 => by
    constructor
    · intro i j
      fin_cases i; fin_cases j; left; rfl
    · ext i j
      fin_cases i; fin_cases j
      simp [sylvester, Matrix.mul_apply]
  | k + 1 => by
    have ih := sylvester_isHadamard k
    set H := sylvester k
    set e := finPowSuccEquiv k
    constructor
    · intro i j
      simp only [sylvester, Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases e.symm i with i1 | i2 <;> rcases e.symm j with j1 | j2 <;>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply]
      · exact ih.1 i1 j1
      · exact ih.1 i1 j2
      · exact ih.1 i2 j1
      · rcases ih.1 i2 j2 with h | h
        · right; exact congrArg Neg.neg h
        · left; change -(H i2 j2) = 1; rw [h]; ring
    · have hblk : Matrix.fromBlocks H H H (-H) * (Matrix.fromBlocks H H H (-H))ᵀ =
          ((2 ^ (k + 1) : ℕ) : ℝ) •
            (1 : Matrix (Fin (2 ^ k) ⊕ Fin (2 ^ k)) (Fin (2 ^ k) ⊕ Fin (2 ^ k)) ℝ) := by
        rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
        simp only [Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
          add_neg_cancel, ih.2]
        have h2 : ((2 ^ k : ℕ) : ℝ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) +
            ((2 ^ k : ℕ) : ℝ) • 1 =
            ((2 ^ (k + 1) : ℕ) : ℝ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) := by
          rw [← add_smul]
          congr 1
          push_cast; ring
        rw [h2]
        ext r c
        rcases r with r | r <;> rcases c with c | c <;> simp [Matrix.one_apply]
      have hre_mul : sylvester (k + 1) * (sylvester (k + 1))ᵀ =
          Matrix.reindex e e (Matrix.fromBlocks H H H (-H) * (Matrix.fromBlocks H H H (-H))ᵀ) := by
        simp only [sylvester, Matrix.reindex_apply, Matrix.transpose_submatrix,
          Matrix.submatrix_mul_equiv]
        rfl
      rw [hre_mul, hblk]
      ext i j
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, e.symm.injective.eq_iff]

/-- Every Sylvester matrix attains exact Hadamard determinant equality `(det H)² = (2^k)^{2^k}`. -/
theorem sylvester_det_sq (k : ℕ) :
    ((sylvester k).det) ^ 2 = ((2 ^ k : ℕ) : ℝ) ^ (2 ^ k) :=
  (hadamard_sign_eq_iff (Nat.one_le_pow k 2 (by norm_num)) (sylvester_isHadamard k).1).mpr
    (sylvester_isHadamard k)

/-! ### 2. Paley Type I Hadamard Matrices (Order `p + 1`, all primes `p ≡ 3 (mod 4)`) -/

/-- The quadratic character `χ : ZMod p → ℝ` (`0` at `0`, `±1` on units). -/
def paleyChi (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p) : ℝ :=
  ((quadraticChar (ZMod p) x : ℤ) : ℝ)

private lemma paleyChi_zero (p : ℕ) [Fact (Nat.Prime p)] : paleyChi p 0 = 0 := by
  simp [paleyChi]

private lemma paleyChi_one (p : ℕ) [Fact (Nat.Prime p)] : paleyChi p 1 = 1 := by
  simp [paleyChi]

private lemma paleyChi_mul (p : ℕ) [Fact (Nat.Prime p)] (a b : ZMod p) :
    paleyChi p (a * b) = paleyChi p a * paleyChi p b := by
  simp only [paleyChi, map_mul, Int.cast_mul]

private lemma paleyChi_sign (p : ℕ) [Fact (Nat.Prime p)] {x : ZMod p} (hx : x ≠ 0) :
    paleyChi p x = 1 ∨ paleyChi p x = -1 := by
  simp only [paleyChi, quadraticChar_apply, quadraticCharFun, hx, ↓reduceIte]
  split_ifs <;> simp

private lemma paleyChi_sq_of_ne_zero (p : ℕ) [Fact (Nat.Prime p)] {x : ZMod p} (hx : x ≠ 0) :
    paleyChi p x * paleyChi p x = 1 := by
  rcases paleyChi_sign p hx with h | h <;> simp [h]

private lemma paleyChi_neg_one (p : ℕ) [Fact (Nat.Prime p)] (hmod : p % 4 = 3) :
    paleyChi p (-1) = -1 := by
  have hp2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; omega
  have hq := quadraticChar_neg_one (F := ZMod p) hp2
  rw [ZMod.card p] at hq
  have hchi : ZMod.χ₄ (p : ZMod 4) = -1 := by
    have h4 : (p : ZMod 4) = (3 : ZMod 4) := by
      have : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := by
        rw [← ZMod.natCast_mod p 4]
      rw [this, hmod]; rfl
    rw [h4]; decide
  rw [hchi] at hq
  simp [paleyChi, hq]

private lemma paleyChi_neg (p : ℕ) [Fact (Nat.Prime p)] (hmod : p % 4 = 3) (x : ZMod p) :
    paleyChi p (-x) = -paleyChi p x := by
  rw [show -x = (-1 : ZMod p) * x by ring, paleyChi_mul, paleyChi_neg_one p hmod]
  ring

private lemma paleyChi_sum_zero (p : ℕ) [Fact (Nat.Prime p)] (hmod : p % 4 = 3) :
    ∑ x : ZMod p, paleyChi p x = 0 := by
  have hp2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hsum_z : ∑ x : ZMod p, quadraticChar (ZMod p) x = 0 :=
    MulChar.sum_eq_zero_of_ne_one (quadraticChar_ne_one hp2)
  have : ∑ x : ZMod p, paleyChi p x = ((∑ x : ZMod p, quadraticChar (ZMod p) x : ℤ) : ℝ) := by
    simp [paleyChi]
  rw [this, hsum_z, Int.cast_zero]

/-- Classical character-shift orthogonality identity: for every prime `p ≡ 3 (mod 4)` and
every `d ≠ 0` in `ZMod p`, `∑ x, χ(x) * χ(x + d) = -1`. -/
private lemma paleyChi_shift_sum (p : ℕ) [Fact (Nat.Prime p)] (hmod : p % 4 = 3)
    {d : ZMod p} (hd : d ≠ 0) :
    ∑ x : ZMod p, paleyChi p x * paleyChi p (x + d) = -1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), paleyChi_zero, zero_mul, zero_add]
  have hrew : ∀ x ∈ Finset.univ.erase (0 : ZMod p),
      paleyChi p x * paleyChi p (x + d) = paleyChi p (1 + d * x⁻¹) := fun x hx => by
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hfac : x + d = x * (1 + d * x⁻¹) := by
      rw [mul_add, mul_one, mul_comm d x⁻¹, mul_inv_cancel_left₀ hx0]
    rw [hfac, paleyChi_mul, ← mul_assoc, paleyChi_sq_of_ne_zero p hx0, one_mul]
  rw [Finset.sum_congr rfl hrew]
  have hbij : ∑ x ∈ Finset.univ.erase (0 : ZMod p), paleyChi p (1 + d * x⁻¹) =
      ∑ y ∈ Finset.univ.erase (1 : ZMod p), paleyChi p y := by
    refine Finset.sum_bij (fun x _ => 1 + d * x⁻¹) ?_ ?_ ?_ ?_
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h1
      have h0 : d * x⁻¹ = 0 := by
        have := congrArg (fun z : ZMod p => z - 1) h1
        simpa using this
      exact (mul_ne_zero hd (inv_ne_zero hx0)) h0
    · intro x1 _ x2 _ heq
      have h1 : d * x1⁻¹ = d * x2⁻¹ := add_left_cancel heq
      have h2 : x1⁻¹ = x2⁻¹ := mul_left_cancel₀ hd h1
      exact inv_injective h2
    · intro y hy
      have hy1 : y ≠ 1 := (Finset.mem_erase.mp hy).1
      have hy_sub : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
      let x : ZMod p := d * (y - 1)⁻¹
      have hx0 : x ≠ 0 := mul_ne_zero hd (inv_ne_zero hy_sub)
      refine ⟨x, Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩, ?_⟩
      simp only [x, mul_inv, inv_inv]
      rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul, add_sub_cancel]
    · intro _ _; rfl
  rw [hbij]
  have htot := paleyChi_sum_zero p hmod
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p)), paleyChi_one] at htot
  linarith

/-- Raw Paley Type I matrix on `Option (ZMod p)` for a prime `p ≡ 3 (mod 4)`. -/
def paleyRaw (p : ℕ) [Fact (Nat.Prime p)] : Matrix (Option (ZMod p)) (Option (ZMod p)) ℝ :=
  Matrix.of fun r c =>
    match r, c with
    | none, none => 1
    | none, some _ => 1
    | some _, none => -1
    | some a, some b => if a = b then 1 else paleyChi p (a - b)

def paleyEquiv (p : ℕ) [Fact (Nat.Prime p)] : Option (ZMod p) ≃ Fin (p + 1) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_option, ZMod.card])

/-- Explicit `(p + 1) × (p + 1)` **Paley Type I Hadamard matrix** for every prime `p ≡ 3 (mod 4)`. -/
def paleyMatrix (p : ℕ) [Fact (Nat.Prime p)] : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.reindex (paleyEquiv p) (paleyEquiv p) (paleyRaw p)

/-- **Paley Type I Theorem**: For EVERY prime `p ≡ 3 (mod 4)`, `paleyMatrix p` is a Hadamard
matrix of order `p + 1`. -/
theorem paley_isHadamard (p : ℕ) [Fact (Nat.Prime p)] (hmod : p % 4 = 3) :
    IsHadamard (paleyMatrix p) := by
  have hraw_sign : ∀ r c : Option (ZMod p), paleyRaw p r c = 1 ∨ paleyRaw p r c = -1 := by
    intro r c
    cases r with
    | none => cases c <;> left <;> rfl
    | some a =>
      cases c with
      | none => right; rfl
      | some b =>
        simp only [paleyRaw, Matrix.of_apply]
        by_cases hab : a = b
        · left; simp [hab]
        · simp only [hab, ↓reduceIte]
          exact paleyChi_sign p (sub_ne_zero.mpr hab)
  have hraw_orth : paleyRaw p * (paleyRaw p)ᵀ =
      ((p + 1 : ℕ) : ℝ) • (1 : Matrix (Option (ZMod p)) (Option (ZMod p)) ℝ) := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fintype.sum_option]
    cases r with
    | none =>
      cases s with
      | none =>
        simp [paleyRaw, ZMod.card]
        ring
      | some a =>
        simp only [paleyRaw, Matrix.of_apply, reduceCtorEq, ↓reduceIte, mul_zero, one_mul,
          mul_neg, mul_one]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        simp only [↓reduceIte]
        have hrest : ∑ b ∈ Finset.univ.erase a, (if a = b then (1 : ℝ) else paleyChi p (a - b)) =
            ∑ b ∈ Finset.univ.erase a, paleyChi p (a - b) :=
          Finset.sum_congr rfl fun b hb => by simp [(Finset.mem_erase.mp hb).1.symm]
        rw [hrest]
        have hsum0 : ∑ b : ZMod p, paleyChi p (a - b) = 0 := by
          have hbij : ∑ b : ZMod p, paleyChi p (a - b) = ∑ u : ZMod p, paleyChi p u :=
            Equiv.sum_comp (Equiv.subLeft a) (paleyChi p)
          rw [hbij, paleyChi_sum_zero p hmod]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), sub_self, paleyChi_zero, zero_add] at hsum0
        linarith
    | some a =>
      cases s with
      | none =>
        simp only [paleyRaw, Matrix.of_apply, reduceCtorEq, ↓reduceIte, mul_zero, mul_one]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        simp only [↓reduceIte]
        have hrest : ∑ b ∈ Finset.univ.erase a, (if a = b then (1 : ℝ) else paleyChi p (a - b)) =
            ∑ b ∈ Finset.univ.erase a, paleyChi p (a - b) :=
          Finset.sum_congr rfl fun b hb => by simp [(Finset.mem_erase.mp hb).1.symm]
        rw [hrest]
        have hsum0 : ∑ b : ZMod p, paleyChi p (a - b) = 0 := by
          have hbij : ∑ b : ZMod p, paleyChi p (a - b) = ∑ u : ZMod p, paleyChi p u :=
            Equiv.sum_comp (Equiv.subLeft a) (paleyChi p)
          rw [hbij, paleyChi_sum_zero p hmod]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), sub_self, paleyChi_zero, zero_add] at hsum0
        linarith
      | some c =>
        by_cases hac : a = c
        · subst hac
          simp only [paleyRaw, Matrix.of_apply, ↓reduceIte, mul_neg, mul_one, neg_neg]
          have hsq1 : ∀ b : ZMod p,
              (if a = b then (1 : ℝ) else paleyChi p (a - b)) *
              (if a = b then (1 : ℝ) else paleyChi p (a - b)) = 1 := fun b => by
            by_cases hab : a = b
            · simp [hab]
            · simp only [hab, ↓reduceIte]; exact paleyChi_sq_of_ne_zero p (sub_ne_zero.mpr hab)
          simp only [hsq1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
          push_cast; ring
        · simp only [paleyRaw, Matrix.of_apply, Option.some.injEq, hac, ↓reduceIte, mul_zero,
            mul_neg, mul_one, neg_neg]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hac, Finset.mem_univ c⟩)]
          simp only [↓reduceIte, hac, Ne.symm hac, one_mul, mul_one]
          have hanti : paleyChi p (c - a) + paleyChi p (a - c) = 0 := by
            rw [show a - c = -(c - a) by ring, paleyChi_neg p hmod]; ring
          have hrest : ∑ b ∈ (Finset.univ.erase a).erase c,
              (if a = b then (1 : ℝ) else paleyChi p (a - b)) *
              (if c = b then (1 : ℝ) else paleyChi p (c - b)) =
              ∑ b : ZMod p, paleyChi p (a - b) * paleyChi p (c - b) := by
            have hcongr : ∑ b ∈ (Finset.univ.erase a).erase c,
                (if a = b then (1 : ℝ) else paleyChi p (a - b)) *
                (if c = b then (1 : ℝ) else paleyChi p (c - b)) =
                ∑ b ∈ (Finset.univ.erase a).erase c, paleyChi p (a - b) * paleyChi p (c - b) :=
              Finset.sum_congr rfl fun b hb => by
                have hbc : b ≠ c := (Finset.mem_erase.mp hb).1
                have hba : b ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
                simp [hba.symm, hbc.symm]
            rw [hcongr]
            symm
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hac, Finset.mem_univ c⟩)]
            simp [paleyChi_zero]
          rw [hrest]
          have hshift : ∑ b : ZMod p, paleyChi p (a - b) * paleyChi p (c - b) = -1 := by
            have hbij : ∑ b : ZMod p, paleyChi p (a - b) * paleyChi p (c - b) =
                ∑ u : ZMod p, paleyChi p u * paleyChi p (u + (c - a)) := by
              have h := Equiv.sum_comp (Equiv.subLeft a) (fun u => paleyChi p u * paleyChi p (u + (c - a)))
              refine (Finset.sum_congr rfl fun b _ => ?_).trans h
              simp only [Equiv.subLeft_apply]
              congr 2; ring
            rw [hbij]
            exact paleyChi_shift_sum p hmod (sub_ne_zero.mpr (Ne.symm hac))
          linarith
  constructor
  · intro i j
    exact hraw_sign _ _
  · have hre_mul : paleyMatrix p * (paleyMatrix p)ᵀ =
        Matrix.reindex (paleyEquiv p) (paleyEquiv p) (paleyRaw p * (paleyRaw p)ᵀ) := by
      simp only [paleyMatrix, Matrix.reindex_apply, Matrix.transpose_submatrix,
        Matrix.submatrix_mul_equiv]
    rw [hre_mul, hraw_orth]
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
      (paleyEquiv p).symm.injective.eq_iff]

/-- Every Paley Type I matrix attains exact Hadamard determinant equality `(det H)² = (p+1)^{p+1}`. -/
theorem paley_det_sq (p : ℕ) [Fact (Nat.Prime p)] (hmod : p % 4 = 3) :
    ((paleyMatrix p).det) ^ 2 = ((p + 1 : ℕ) : ℝ) ^ (p + 1) :=
  (hadamard_sign_eq_iff (by omega) (paley_isHadamard p hmod).1).mpr (paley_isHadamard p hmod)

/-- Euclid's theorem for primes `≡ 3 (mod 4)`: infinitely many Paley Hadamard orders exist! -/
theorem infinitely_many_paley_hadamard (N : ℕ) :
    ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ p % 4 = 3 ∧
      ∃ A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ, IsHadamard A := by
  -- Every odd number `m ≡ 3 (mod 4)` has a prime factor `p ≡ 3 (mod 4)`
  have hexists_pf3 : ∀ m : ℕ, m % 4 = 3 → ∃ p : ℕ, Nat.Prime p ∧ p ∣ m ∧ p % 4 = 3 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm3
      have hm2 : 2 ≤ m := by omega
      let q := Nat.minFac m
      have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      have hq_odd : q % 2 = 1 := by
        by_contra hev
        have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
        have h2m : 2 ∣ m := dvd_trans h2q hq_dvd
        omega
      by_cases hq3 : q % 4 = 3
      · exact ⟨q, hq_prime, hq_dvd, hq3⟩
      · have hq1 : q % 4 = 1 := by omega
        obtain ⟨r, hr⟩ := hq_dvd
        have hr_lt : r < m := by
          have hq_ge : 2 ≤ q := hq_prime.two_le
          nlinarith
        have hr3 : r % 4 = 3 := by
          have := congrArg (· % 4) hr
          rw [Nat.mul_mod, hq1, one_mul, Nat.mod_mod] at this
          omega
        obtain ⟨p, hp_prime, hp_dvd, hp3⟩ := ih r hr_lt hr3
        exact ⟨p, hp_prime, dvd_trans hp_dvd ⟨q, by linarith⟩, hp3⟩
  let K : ℕ := max N 3
  let M : ℕ := 4 * Nat.factorial K - 1
  have hfac_pos : 1 ≤ Nat.factorial K := Nat.factorial_pos K
  have hM3 : M % 4 = 3 := by omega
  obtain ⟨p, hp_prime, hp_dvd, hp3⟩ := hexists_pf3 M hM3
  have hp_gt : K < p := by
    by_contra hle
    push Not at hle
    have hp_dvd_fac : p ∣ Nat.factorial K := Nat.dvd_factorial hp_prime.pos hle
    have hp_dvd_4fac : p ∣ 4 * Nat.factorial K := dvd_mul_of_dvd_right hp_dvd_fac 4
    have hp_dvd_1 : p ∣ 1 := by
      have hsub : 4 * Nat.factorial K - M = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hp_dvd_4fac hp_dvd
    exact hp_prime.not_dvd_one hp_dvd_1
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  exact ⟨p, by omega, hp_prime, hp3, paleyMatrix p, paley_isHadamard p hp3⟩

/-! ### 3. Equicorrelation Determinant Formula & Exact Certified `D(1)..D(6)` -/

/-- Exact determinant formula for equicorrelation matrices `c • I_n + a • J_n`:
`det(c • I_n + a • J_n) = c^{n - 1} * (c + n * a)` for every `n ≥ 1`. -/
theorem det_diag_add_const {n : ℕ} (hn : 1 ≤ n) (c a : ℝ) :
    (Matrix.of fun i j : Fin n => (if i = j then c else 0) + a).det =
      c ^ (n - 1) * (c + (n : ℝ) * a) := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j => (if i = j then c else 0) + a
    -- Subtract row 0 from rows `1..m` via lower-unitriangular `L`, then add cols `1..m` to col 0 via upper-unitriangular `U`!
    let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j => if i = j then 1 else if j = 0 then -1 else 0
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j => if i = j then 1 else if j = 0 then 1 else 0
    have hL_det : L.det = 1 := by
      have htri : L.IsLowerTriangular := fun i j hij => by
        have hne : i ≠ j := ne_of_lt hij
        have hj0 : j ≠ 0 := by intro h0; subst h0; exact Nat.not_lt_zero i.1 hij
        simp [L, hne, hj0]
      rw [Matrix.det_of_isLowerTriangular L htri]; simp [L]
    have hU_det : U.det = 1 := by
      have htri : U.IsLowerTriangular := fun i j hij => by
        have hne : i ≠ j := ne_of_lt hij
        have hj0 : j ≠ 0 := by intro h0; subst h0; exact Nat.not_lt_zero i.1 hij
        simp [U, hne, hj0]
      rw [Matrix.det_of_isLowerTriangular U htri]; simp [U]
    -- `L * M * U` is upper triangular with diagonal `(c + (m + 1) * a, c, ..., c)`!
    let T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := L * M * U
    have hLM : ∀ i j : Fin (m + 1), (L * M) i j =
        if i = 0 then (if j = 0 then c + a else a)
        else (if i = j then c else if j = 0 then -c else 0) := by
      intro i j
      simp only [Matrix.mul_apply, L, M, Matrix.of_apply]
      by_cases hi : i = 0
      · subst hi
        rw [Finset.sum_eq_single 0]
        · by_cases hj : j = 0 <;> simp [hj, eq_comm]
        · intro k _ hk; simp [hk, hk.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ 0⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase 0,
            (if i = k then (1 : ℝ) else if k = 0 then -1 else 0) *
              ((if k = j then c else 0) + a) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [hki.symm, hk0]
        rw [hrest, add_zero]
        by_cases hij : i = j
        · subst hij; simp [hi, Ne.symm hi]
        · by_cases hj0 : j = 0 <;> simp [hi, hij, hj0, eq_comm]
    have hT_entry : ∀ i j : Fin (m + 1), T i j =
        if i = 0 then (if j = 0 then c + ((m + 1 : ℕ) : ℝ) * a else a)
        else (if i = j then c else 0) := by
      intro i j
      simp only [T, Matrix.mul_apply, hLM, U, Matrix.of_apply]
      by_cases hj : j = 0
      · subst hj
        by_cases hi : i = 0
        · subst hi
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
          simp only [↓reduceIte, mul_one]
          have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin (m + 1)),
              (if k = 0 then c + a else a) * (if k = 0 then (1 : ℝ) else 1) = (m : ℝ) * a := by
            have heq : ∀ k ∈ Finset.univ.erase (0 : Fin (m + 1)),
                (if k = 0 then c + a else a) * (if k = 0 then (1 : ℝ) else 1) = a := fun k hk => by
              simp [(Finset.mem_erase.mp hk).1]
            rw [Finset.sum_congr rfl heq, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
              Nat.add_sub_cancel, nsmul_eq_mul]
          rw [hrest]; push_cast; ring
        · simp only [hi, ↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ 0⟩)]
          have hrest : ∑ k ∈ (Finset.univ.erase i).erase 0,
              (if i = k then c else if k = 0 then -c else 0) *
                (if k = 0 then (1 : ℝ) else 1) = 0 :=
            Finset.sum_eq_zero fun k hk => by
              have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
              have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              simp [hki.symm, hk0]
          rw [hrest, add_zero]
          simp [hi]
      · rw [Finset.sum_eq_single j]
        · by_cases hi : i = 0 <;> by_cases hij : i = j <;> simp [hi, hj, hij]
        · intro k _ hkj; simp [hkj, hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
    have hT_tri : T.IsUpperTriangular := by
      intro i j hij
      have hne : i ≠ j := ne_of_gt hij
      have hi0 : i ≠ 0 := by intro h0; subst h0; exact Nat.not_lt_zero j.1 hij
      rw [hT_entry]; simp [hi0, hne]
    have hT_det : T.det = c ^ m * (c + ((m + 1 : ℕ) : ℝ) * a) := by
      rw [Matrix.det_of_isUpperTriangular hT_tri, Fin.prod_univ_succ]
      have h0 : T 0 0 = c + ((m + 1 : ℕ) : ℝ) * a := by rw [hT_entry]; simp
      have hrest : ∏ i : Fin m, T i.succ i.succ = c ^ m := by
        have heq : ∀ i : Fin m, T i.succ i.succ = c := fun i => by
          rw [hT_entry]; simp [Fin.succ_ne_zero]
        simp [heq]
      rw [h0, hrest]; ring
    have hM_det : M.det = T.det := by
      simp only [T, Matrix.det_mul, hL_det, hU_det, one_mul, mul_one]
    exact hM_det.trans hT_det

/-- Exact maximal determinant `D(1) = 1`. -/
theorem exact_D1 :
    (∀ A : Matrix (Fin 1) (Fin 1) ℝ, IsSignMatrix A → |A.det| ≤ 1) ∧
    ∃ A : Matrix (Fin 1) (Fin 1) ℝ, IsSignMatrix A ∧ |A.det| = 1 := by
  refine ⟨fun A hA => ?_, sylvester 0, (sylvester_isHadamard 0).1, ?_⟩
  · have h := hadamard_sign_bound hA
    simp only [Nat.cast_one, pow_one] at h
    nlinarith [sq_abs A.det, abs_nonneg A.det]
  · have h := sylvester_det_sq 0
    simp only [pow_zero, Nat.cast_one, pow_one] at h
    nlinarith [sq_abs (sylvester 0).det, abs_nonneg (sylvester 0).det]

/-- Exact maximal determinant `D(2) = 2`. -/
theorem exact_D2 :
    (∀ A : Matrix (Fin 2) (Fin 2) ℝ, IsSignMatrix A → |A.det| ≤ 2) ∧
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, IsSignMatrix A ∧ |A.det| = 2 := by
  refine ⟨fun A hA => ?_, sylvester 1, (sylvester_isHadamard 1).1, ?_⟩
  · have h := hadamard_sign_bound hA
    norm_num at h
    nlinarith [sq_abs A.det, abs_nonneg A.det]
  · have h := sylvester_det_sq 1
    norm_num at h
    nlinarith [sq_abs (sylvester 1).det, abs_nonneg (sylvester 1).det]

/-- Exact maximal determinant `D(3) = 4` (Barba upper bound `det² ≤ 20` + `4 ∣ det`). -/
theorem exact_D3 :
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, IsSignMatrix A → |A.det| ≤ 4) ∧
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, IsSignMatrix A ∧ |A.det| = 4 := by
  constructor
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := hA.exists_int
    have hbarba := barba_odd_bound (n := 3) (by decide) hA
    have hdvd : (4 : ℤ) ∣ B.det := by
      simpa using two_pow_sub_one_dvd_det (by omega) hB
    have hdet_cast : (B.map (Int.cast : ℤ → ℝ)).det = (B.det : ℝ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) B).symm
    rw [hdet_cast] at hbarba ⊢
    have hsq_le : (B.det : ℝ) ^ 2 ≤ 20 := by norm_num at hbarba; exact hbarba
    have hsq_z : B.det ^ 2 ≤ 20 := by exact_mod_cast hsq_le
    obtain ⟨k, hk⟩ := hdvd
    have hk_le : |k| ≤ 1 := by
      have : 16 * k ^ 2 ≤ 20 := by rw [hk] at hsq_z; linarith
      have : k ^ 2 ≤ 1 := by omega
      nlinarith [sq_abs k]
    have habs_z : |B.det| ≤ 4 := by
      rw [hk, abs_mul, show |(4 : ℤ)| = 4 by decide]
      linarith
    exact_mod_cast habs_z
  · let A3 : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j => (if i = j then (-2 : ℝ) else 0) + 1
    refine ⟨A3, fun i j => by dsimp only [A3, Matrix.of_apply]; split_ifs <;> norm_num, ?_⟩
    have hd := det_diag_add_const (n := 3) (by omega) (-2) 1
    norm_num at hd
    rw [show A3.det = 4 from hd]
    norm_num

/-- Exact maximal determinant `D(4) = 16` (attained by `sylvester 2` and `paleyMatrix 3`). -/
theorem exact_D4 :
    (∀ A : Matrix (Fin 4) (Fin 4) ℝ, IsSignMatrix A → |A.det| ≤ 16) ∧
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, IsSignMatrix A ∧ |A.det| = 16 := by
  refine ⟨fun A hA => ?_, sylvester 2, (sylvester_isHadamard 2).1, ?_⟩
  · have h := hadamard_sign_bound hA
    norm_num at h
    nlinarith [sq_abs A.det, abs_nonneg A.det]
  · have h := sylvester_det_sq 2
    norm_num at h
    nlinarith [sq_abs (sylvester 2).det, abs_nonneg (sylvester 2).det]

/-- Exact maximal determinant `D(5) = 48` (attaining Barba's sharp bound via `J_5 - 2 I_5`). -/
theorem exact_D5 :
    (∀ A : Matrix (Fin 5) (Fin 5) ℝ, IsSignMatrix A → |A.det| ≤ 48) ∧
    ∃ A : Matrix (Fin 5) (Fin 5) ℝ, IsSignMatrix A ∧ |A.det| = 48 := by
  constructor
  · intro A hA
    have hbarba := barba_odd_bound (n := 5) (by decide) hA
    norm_num at hbarba
    nlinarith [sq_abs A.det, abs_nonneg A.det]
  · let A5 : Matrix (Fin 5) (Fin 5) ℝ :=
      Matrix.of fun i j => (if i = j then (-2 : ℝ) else 0) + 1
    refine ⟨A5, fun i j => by dsimp only [A5, Matrix.of_apply]; split_ifs <;> norm_num, ?_⟩
    have hd := det_diag_add_const (n := 5) (by omega) (-2) 1
    norm_num at hd
    rw [show A5.det = 48 from hd]
    norm_num

/-- Exact maximal determinant `D(6) = 160` (attaining Ehlich–Wojtas's sharp bound `10 · 4² = 160`
via the `6 × 6` block matrix `[[J_3 - 2 I_3, J_3], [J_3, 2 I_3 - J_3]]`). -/
theorem exact_D6 :
    (∀ A : Matrix (Fin 6) (Fin 6) ℝ, IsSignMatrix A → |A.det| ≤ 160) ∧
    ∃ A : Matrix (Fin 6) (Fin 6) ℝ, IsSignMatrix A ∧ |A.det| = 160 := by
  constructor
  · intro A hA
    have hew := ehlich_wojtas_mod4_bound (n := 6) (by decide) hA
    norm_num at hew
    nlinarith [sq_abs A.det, abs_nonneg A.det]
  · let A3 : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j => (if i = j then (-2 : ℝ) else 0) + 1
    let J3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ => 1
    let e6 : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    let M6 : Matrix (Fin 6) (Fin 6) ℝ :=
      Matrix.reindex e6 e6 (Matrix.fromBlocks A3 J3 J3 (-A3))
    refine ⟨M6, ?_, ?_⟩
    · intro i j
      simp only [M6, Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases e6.symm i with i1 | i2 <;> rcases e6.symm j with j1 | j2 <;>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
          A3, J3, Matrix.of_apply]
      · split_ifs <;> norm_num
      · trivial
      · trivial
      · split_ifs <;> norm_num
    · have hA3_symm : A3ᵀ = A3 := by ext i j; simp [A3, eq_comm]
      have hJ3_symm : J3ᵀ = J3 := by ext i j; rfl
      have hA3J3 : A3 * J3 = J3 := by
        ext i j
        simp only [Matrix.mul_apply, A3, J3, Matrix.of_apply, Fin.sum_univ_three]
        fin_cases i <;> norm_num
      have hJ3A3 : J3 * A3 = J3 := by
        ext i j
        simp only [Matrix.mul_apply, A3, J3, Matrix.of_apply, Fin.sum_univ_three]
        fin_cases j <;> norm_num
      let G3 : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of fun i j => (if i = j then (4 : ℝ) else 0) + 2
      have hAA_JJ : A3 * A3 + J3 * J3 = G3 := by
        ext i j
        simp only [Matrix.add_apply, Matrix.mul_apply, A3, J3, G3, Matrix.of_apply,
          Fin.sum_univ_three]
        fin_cases i <;> fin_cases j <;> norm_num
      have hgram_blk : Matrix.fromBlocks A3 J3 J3 (-A3) * (Matrix.fromBlocks A3 J3 J3 (-A3))ᵀ =
          Matrix.fromBlocks G3 0 0 G3 := by
        rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
        simp only [Matrix.transpose_neg, hA3_symm, hJ3_symm, Matrix.mul_neg, Matrix.neg_mul,
          neg_neg, hA3J3, hJ3A3, add_neg_cancel, hAA_JJ, add_comm (J3 * J3)]
      have hdet_sq : (M6.det) ^ 2 = (G3.det) ^ 2 := by
        have h1 : (M6 * M6ᵀ).det = (M6.det) ^ 2 := by
          rw [Matrix.det_mul, Matrix.det_transpose, sq]
        have hre_mul : M6 * M6ᵀ =
            Matrix.reindex e6 e6 (Matrix.fromBlocks A3 J3 J3 (-A3) *
              (Matrix.fromBlocks A3 J3 J3 (-A3))ᵀ) := by
          simp only [M6, Matrix.reindex_apply, Matrix.transpose_submatrix,
            Matrix.submatrix_mul_equiv]
        rw [← h1, hre_mul, hgram_blk, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, sq]
      have hG3_det : G3.det = 160 := by
        have hd := det_diag_add_const (n := 3) (by omega) 4 2
        norm_num at hd
        exact hd
      rw [hG3_det] at hdet_sq
      nlinarith [sq_abs M6.det, abs_nonneg M6.det]

end HadamardDet
