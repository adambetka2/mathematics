import hadamard_det
open HadamardDet Matrix
open scoped Matrix

-- 1. Hadamard bound & exact equality characterization
example {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSignMatrix A) :
    (A.det) ^ 2 ≤ (n : ℝ) ^ n :=
  hadamard_sign_bound hA

example {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSignMatrix A) :
    (A.det) ^ 2 = (n : ℝ) ^ n ↔ IsHadamard A :=
  hadamard_sign_eq_iff hn hA

-- 2. Divisibility & Hadamard order obstruction
example {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsIntSignMatrix A) :
    (2 : ℤ) ^ (n - 1) ∣ A.det :=
  two_pow_sub_one_dvd_det hn hA

example {n : ℕ} (hn : 3 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hH : IsHadamard A) :
    4 ∣ n :=
  hadamard_order_dvd_four hn hH

-- 3. Barba's sharp odd-order bound (1933)
example {n : ℕ} (hodd : Odd n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSignMatrix A) :
    (A.det) ^ 2 ≤ (2 * (n : ℝ) - 1) * ((n : ℝ) - 1) ^ (n - 1) :=
  barba_odd_bound hodd hA

-- 4. Ehlich-Wojtas sharp n ≡ 2 (mod 4) bound (1964)
example {n : ℕ} (hmod : n % 4 = 2) {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSignMatrix A) :
    (A.det) ^ 2 ≤ (2 * (n : ℝ) - 2) ^ 2 * ((n : ℝ) - 2) ^ (n - 2) :=
  ehlich_wojtas_mod4_bound hmod hA

-- 5. Infinite Hadamard families: Sylvester (2^k) & Paley Type I (p + 1, p ≡ 3 mod 4)
example (k : ℕ) : IsHadamard (sylvester k) ∧ ((sylvester k).det) ^ 2 = ((2 ^ k : ℕ) : ℝ) ^ (2 ^ k) :=
  ⟨sylvester_isHadamard k, sylvester_det_sq k⟩

example (p : ℕ) [Fact (Nat.Prime p)] (hmod : p % 4 = 3) :
    IsHadamard (paleyMatrix p) ∧ ((paleyMatrix p).det) ^ 2 = ((p + 1 : ℕ) : ℝ) ^ (p + 1) :=
  ⟨paley_isHadamard p hmod, paley_det_sq p hmod⟩

-- 6. Exact certified maximal determinants D(1)..D(6)
example : (∀ A : Matrix (Fin 5) (Fin 5) ℝ, IsSignMatrix A → |A.det| ≤ 48) ∧
    ∃ A : Matrix (Fin 5) (Fin 5) ℝ, IsSignMatrix A ∧ |A.det| = 48 := exact_D5

example : (∀ A : Matrix (Fin 6) (Fin 6) ℝ, IsSignMatrix A → |A.det| ≤ 160) ∧
    ∃ A : Matrix (Fin 6) (Fin 6) ℝ, IsSignMatrix A ∧ |A.det| = 160 := exact_D6

-- Complete axiom audit
#print axioms HadamardDet.isHermitian_trace_mul_self_eq_sum_sq
#print axioms HadamardDet.posSemidef_det_le_of_sub_posDef
#print axioms HadamardDet.posSemidef_det_le_of_sub
#print axioms HadamardDet.fischer_fromBlocks
#print axioms HadamardDet.fischer_partition
#print axioms HadamardDet.posSemidef_det_le_prod_diag
#print axioms HadamardDet.hadamard_det_sq_le_prod_row_sq
#print axioms HadamardDet.hadamard_sign_bound
#print axioms HadamardDet.hadamard_sign_eq_iff
#print axioms HadamardDet.two_pow_sub_one_dvd_det
#print axioms HadamardDet.hadamard_order_dvd_four
#print axioms HadamardDet.prod_le_of_sum_and_sum_sq
#print axioms HadamardDet.posSemidef_det_le_of_trace_sq
#print axioms HadamardDet.barba_odd_bound
#print axioms HadamardDet.ehlich_wojtas_mod4_bound
#print axioms HadamardDet.sylvester_isHadamard
#print axioms HadamardDet.sylvester_det_sq
#print axioms HadamardDet.paley_isHadamard
#print axioms HadamardDet.paley_det_sq
#print axioms HadamardDet.infinitely_many_paley_hadamard
#print axioms HadamardDet.det_diag_add_const
#print axioms HadamardDet.exact_D1
#print axioms HadamardDet.exact_D2
#print axioms HadamardDet.exact_D3
#print axioms HadamardDet.exact_D4
#print axioms HadamardDet.exact_D5
#print axioms HadamardDet.exact_D6
