module

public import gromov.curved_nonlinear.moving_m2_r3

@[expose] public section

/-! # Complete Stationary-Ratio Exclusion (M2) at `10 → 56` (`loss = 4`)

Proves `no_stationary_ten_fifty_six`: at any stationary root `atAxis = 0` under `loss = 4`
(`10 ≤ n, 0 < q`, `[IsAlgClosed K]`), `Five.joint` yields 3-parameter simultaneous `(B, T)`
steering `CanMove3 B0 T0`, which eliminates all six `GL₃`-orbits of `B0 : Block K`:
1. `axial B0 = 0` (symmetric `B0`): skew `B`-variations kill `(x, y, z)` directly.
2. `det3 B0 ≠ 0 ∧ axial B0 ≠ 0`: square-root-only `GL₃` classification reduces `B0` to
   `B1b`, `B2b`, or `s • Blam λ` (`λ² + 1 ≠ 0`); `fixedB_pole_limit` + `MovingM2Cert`
   (`hidden_B1b_zero`, `hidden_B2b_zero`, `hidden_BlamA_zero`, `hidden_BlamB_zero`,
   `QA_or_QB_ne_zero`) closes all three without case splits on `(x, y, z)`.
3. `cof3 B0 = 0 ∧ axial B0 ≠ 0` (rank 1): `conjB G B0 = E01`; differentiating `cof3 B0 = 0`
   kills `(x, y, z)` directly.
4. `det3 B0 = 0 ∧ cof3 B0 ≠ 0 ∧ cof3 B0 = matT3 (cof3 B0)`: rational block form
   `[[a, b, 0], [c, d, 0], [0, 0, 0]]`; differentiating `det3 = 0` and symmetry of `cof3`
   kills `(x, y, z)` directly.
5. `det3 B0 = 0 ∧ cof3 B0 ≠ 0 ∧ cof3 B0 ≠ matT3 (cof3 B0) ∧ trBtAdj B0 ≠ 0`: purely rational
   `conjB G B0 = γ' • Brk2`; differentiating `det3 = 0` kills `x = 0`, then `fixedB_pole_limit`
   + `hidden_Brk2_zero` kills `(y, z)`.
6. `det3 B0 = 0 ∧ cof3 B0 ≠ 0 ∧ cof3 B0 ≠ matT3 (cof3 B0) ∧ trBtAdj B0 = 0`: purely rational
   `conjB G B0 = B4c`; `stationary_witness_R3` + `B4c_covariant_zero` gives `conjT G T0 1 0 = 0`,
   differentiating `det3 = 0` and `trBtAdj = 0` kills `x = y = 0` (hence `δ B0 = 0, δ G = 0`),
   and differentiating `conjT G T0 1 0 = 0` kills `z = 0`. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.MovingM2

open Gromov.Curved.Conormal
open Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets MvPolynomial
open Many Mixed Coupled Polynomial IsLocalRing
open Gromov.CurvedNonlinear.TenFiftySix (PolyZ pEval Five)
open Gromov.CurvedNonlinear.MovingM1 (hamilton_with_pulse)
open Gromov.CurvedNonlinear.MovingM2Cert
open Gromov.CurvedNonlinear.MovingM2R3

/-! ### 1. `RootClosed` Closure, `GL₃` Inverse Conjugation, and Derivative Formulas -/

section Helpers

variable {K : Type} [Field K] [CharZero K]

/-- Closure predicate for elements algebraic over `B0` via rational operations and square roots. -/
def AlgOver (B0 : Block K) (a : K) : Prop :=
  ∀ δ : Derivation ℚ K K, (∀ i j, δ (B0 i j) = 0) → δ a = 0

lemma algOver_entry (B0 : Block K) (i j : H) : AlgOver B0 (B0 i j) := fun _ hB => hB i j
lemma algOver_zero (B0 : Block K) : AlgOver B0 0 := fun δ _ => map_zero δ
lemma algOver_one (B0 : Block K) : AlgOver B0 1 := fun δ _ => Derivation.map_one_eq_zero δ
lemma algOver_int (B0 : Block K) (n : ℤ) : AlgOver B0 (n : K) := fun δ _ => by simp
lemma algOver_nat (B0 : Block K) (n : ℕ) : AlgOver B0 (n : K) := fun δ _ => by simp
lemma algOver_add {B0 : Block K} {a b : K} (ha : AlgOver B0 a) (hb : AlgOver B0 b) :
    AlgOver B0 (a + b) := fun δ hB => by rw [map_add, ha δ hB, hb δ hB, add_zero]
lemma algOver_neg {B0 : Block K} {a : K} (ha : AlgOver B0 a) :
    AlgOver B0 (-a) := fun δ hB => by rw [map_neg, ha δ hB, neg_zero]
lemma algOver_sub {B0 : Block K} {a b : K} (ha : AlgOver B0 a) (hb : AlgOver B0 b) :
    AlgOver B0 (a - b) := fun δ hB => by rw [map_sub, ha δ hB, hb δ hB, sub_zero]
lemma algOver_mul {B0 : Block K} {a b : K} (ha : AlgOver B0 a) (hb : AlgOver B0 b) :
    AlgOver B0 (a * b) := fun δ hB => by
  rw [Derivation.leibniz, ha δ hB, hb δ hB, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero]
lemma algOver_inv {B0 : Block K} {a : K} (ha : AlgOver B0 a) :
    AlgOver B0 a⁻¹ := fun δ hB => deriv_inv_eq_zero (ha δ hB)
lemma algOver_div {B0 : Block K} {a b : K} (ha : AlgOver B0 a) (hb : AlgOver B0 b) :
    AlgOver B0 (a / b) := by rw [div_eq_mul_inv]; exact algOver_mul ha (algOver_inv hb)
lemma algOver_sq {B0 : Block K} {s a : K} (hs : s ^ 2 = a) (ha : AlgOver B0 a) :
    AlgOver B0 s := fun δ hB => deriv_eq_zero_of_sq hs (ha δ hB)
lemma algOver_sum {ι : Type} {B0 : Block K} (s : Finset ι) {f : ι → K}
    (hf : ∀ i ∈ s, AlgOver B0 (f i)) : AlgOver B0 (∑ i ∈ s, f i) := fun δ hB => by
  rw [map_sum]; exact Finset.sum_eq_zero fun i hi => hf i hi δ hB
lemma algOver_matMul3 {B0 A C : Block K} (hA : ∀ i j, AlgOver B0 (A i j))
    (hC : ∀ i j, AlgOver B0 (C i j)) (i j : H) : AlgOver B0 (matMul3 A C i j) :=
  algOver_sum Finset.univ fun k _ => algOver_mul (hA i k) (hC k j)
lemma algOver_conjB {B0 G B : Block K} (hG : ∀ i j, AlgOver B0 (G i j))
    (hB : ∀ i j, AlgOver B0 (B i j)) (i j : H) : AlgOver B0 (conjB G B i j) :=
  algOver_matMul3 (algOver_matMul3 hG hB) (fun a b => hG b a) i j

private lemma nxt_0 : nxt 0 = 1 := rfl
private lemma nxt_1 : nxt 1 = 2 := rfl
private lemma nxt_2 : nxt 2 = 0 := rfl
private lemma prv_0 : prv 0 = 2 := rfl
private lemma prv_1 : prv 1 = 0 := rfl
private lemma prv_2 : prv 2 = 1 := rfl

lemma algOver_unit (B0 : Block K) (k m : H) : AlgOver B0 (Mixed.unit k m) := by
  by_cases h : m = k
  · simp [Mixed.unit, h, algOver_one]
  · simp [Mixed.unit, h, algOver_zero]

omit [CharZero K] in
lemma residue_int (V : ValuationSubring K) (n : ℤ) (hn : (n : K) ∈ V) :
    residue V ⟨(n : K), hn⟩ = (n : ResidueField V) := by
  have h : (⟨(n : K), hn⟩ : V) = (n : V) := Subtype.ext (by simp)
  rw [h, map_intCast]

/-- Explicit `3×3` matrix constructor reducing by `rfl` on every concrete `(i, j) : H × H`. -/
def ofMat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : K) : Block K
  | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
  | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
  | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22

lemma algOver_ofMat3 {B0 : Block K} {a00 a01 a02 a10 a11 a12 a20 a21 a22 : K}
    (h00 : AlgOver B0 a00) (h01 : AlgOver B0 a01) (h02 : AlgOver B0 a02)
    (h10 : AlgOver B0 a10) (h11 : AlgOver B0 a11) (h12 : AlgOver B0 a12)
    (h20 : AlgOver B0 a20) (h21 : AlgOver B0 a21) (h22 : AlgOver B0 a22)
    (i j : H) : AlgOver B0 (ofMat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 i j) := by
  fin_cases i <;> fin_cases j <;> assumption

omit [CharZero K] in
private lemma castBlock_B1bZ : castBlock (K := K) B1bZ = ofMat3 1 1 0 (-1) 0 0 0 0 1 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [castBlock, B1bZ, ofMat3]
omit [CharZero K] in
private lemma castBlock_B2bZ : castBlock (K := K) B2bZ = ofMat3 1 1 0 (-1) 0 1 0 1 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [castBlock, B2bZ, ofMat3]
omit [CharZero K] in
private lemma castBlock_Brk2Z : castBlock (K := K) Brk2Z = ofMat3 0 0 1 0 1 0 0 0 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [castBlock, Brk2Z, ofMat3]
omit [CharZero K] in
private lemma castBlock_E02Z : castBlock (K := K) E02Z = ofMat3 0 0 1 0 0 0 0 0 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [castBlock, E02Z, ofMat3]
omit [CharZero K] in
private lemma castBlock_E12Z : castBlock (K := K) E12Z = ofMat3 0 0 0 0 0 1 0 0 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [castBlock, E12Z, ofMat3]
omit [CharZero K] in
private lemma castBlock_E20Z : castBlock (K := K) E20Z = ofMat3 0 0 0 0 0 0 1 0 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [castBlock, E20Z, ofMat3]
omit [CharZero K] in
private lemma castBlock_E10Z : castBlock (K := K) E10Z = ofMat3 0 0 0 1 0 0 0 0 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [castBlock, E10Z, ofMat3]
omit [CharZero K] in
private lemma castBlock_H01Z : castBlock (K := K) H01Z = ofMat3 1 0 0 0 (-1) 0 0 0 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [castBlock, H01Z, ofMat3]
omit [CharZero K] in
private lemma castBlock_H12Z : castBlock (K := K) H12Z = ofMat3 0 0 0 0 1 0 0 0 (-1) := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [castBlock, H12Z, ofMat3]
omit [CharZero K] in
private lemma Blam_eq (lam : K) : Blam lam = ofMat3 lam 1 0 (-1) lam 0 0 0 1 := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl
omit [CharZero K] in
private lemma B4c_eq : (B4c : Block K) = ofMat3 0 1 0 0 0 1 0 0 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

lemma deriv_pEval {δ : Derivation ℚ K K} {x : K} (hx : δ x = 0) (p : PolyZ) :
    δ (pEval x p) = 0 := by
  induction p with
  | nil => simp [pEval]
  | cons a t ih =>
    simp only [pEval, map_add, Derivation.leibniz, hx, ih, smul_eq_mul, mul_zero, add_zero]
    simp

lemma map_pEval {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : R) (p : PolyZ) :
    φ (pEval x p) = pEval (φ x) p := by
  induction p with
  | nil => simp [pEval]
  | cons a t ih => simp only [pEval, map_add, map_mul, map_intCast, ih]

/-- Inverse `3×3` matrix for `G` with `det3 G ≠ 0`. -/
def inv3 (G : Block K) : Block K := fun i j => (det3 G)⁻¹ * adj3 G i j

/-- Inverse of `cof3 G` when `det3 G ≠ 0`. -/
def invCof3 (G : Block K) : Block K := fun i j => (det3 G)⁻¹ * matT3 G i j

def unconjB (G M : Block K) : Block K := conjB (inv3 G) M

def unconjT (G C : Block K) : Block K := matMul3 (matMul3 (invCof3 G) C) (matT3 (inv3 G))

lemma matMul3_inv3_right {G : Block K} (hG : det3 G ≠ 0) (i j : H) :
    matMul3 G (inv3 G) i j = if i = j then 1 else 0 := by
  have h := mul_adj3 G i j
  have h1 : matMul3 G (inv3 G) i j = (det3 G)⁻¹ * matMul3 G (adj3 G) i j := by
    simp only [matMul3, inv3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1, h]
  split_ifs
  · exact inv_mul_cancel₀ hG
  · simp

lemma matMul3_inv3_left {G : Block K} (hG : det3 G ≠ 0) (i j : H) :
    matMul3 (inv3 G) G i j = if i = j then 1 else 0 := by
  have h := adj3_mul G i j
  have h1 : matMul3 (inv3 G) G i j = (det3 G)⁻¹ * matMul3 (adj3 G) G i j := by
    simp only [matMul3, inv3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1, h]
  split_ifs
  · exact inv_mul_cancel₀ hG
  · simp

lemma matMul3_cof3_invCof3 {G : Block K} (hG : det3 G ≠ 0) (i j : H) :
    matMul3 (cof3 G) (invCof3 G) i j = if i = j then 1 else 0 := by
  have h1 : matMul3 (cof3 G) (invCof3 G) i j = (det3 G)⁻¹ * matMul3 (cof3 G) (matT3 G) i j := by
    simp only [matMul3, invCof3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1, cof3_mul_matT3]
  split_ifs
  · exact inv_mul_cancel₀ hG
  · simp

omit [CharZero K] in
lemma matMul3_id_left (M : Block K) : matMul3 matId3 M = M := by
  funext i j; simp [matMul3, matId3]

omit [CharZero K] in
lemma matMul3_id_right (M : Block K) : matMul3 M matId3 = M := by
  funext i j; simp [matMul3, matId3]

omit [CharZero K] in
lemma matT3_matMul3 (A B : Block K) : matT3 (matMul3 A B) = matMul3 (matT3 B) (matT3 A) := by
  funext i j; simp only [matT3, matMul3]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma conjB_unconjB {G : Block K} (hG : det3 G ≠ 0) (M : Block K) :
    conjB G (unconjB G M) = M := by
  have hGI : matMul3 G (inv3 G) = matId3 := funext fun i => funext fun j => matMul3_inv3_right hG i j
  have hIT : matMul3 (matT3 (inv3 G)) (matT3 G) = matId3 := by
    rw [← matT3_matMul3, hGI]; funext i j; simp [matT3, matId3, eq_comm]
  unfold unconjB; unfold conjB
  rw [← matMul3_assoc G (matMul3 (inv3 G) M) (matT3 (inv3 G)),
    ← matMul3_assoc G (inv3 G) M, hGI, matMul3_id_left,
    matMul3_assoc M (matT3 (inv3 G)) (matT3 G), hIT, matMul3_id_right]

lemma unconjB_conjB {G : Block K} (hG : det3 G ≠ 0) (M : Block K) :
    unconjB G (conjB G M) = M := by
  have hIG : matMul3 (inv3 G) G = matId3 := funext fun i => funext fun j => matMul3_inv3_left hG i j
  have hGT : matMul3 (matT3 G) (matT3 (inv3 G)) = matId3 := by
    rw [← matT3_matMul3, hIG]; funext i j; simp [matT3, matId3, eq_comm]
  unfold unconjB; unfold conjB
  rw [← matMul3_assoc (inv3 G) (matMul3 G M) (matT3 G),
    ← matMul3_assoc (inv3 G) G M, hIG, matMul3_id_left,
    matMul3_assoc M (matT3 G) (matT3 (inv3 G)), hGT, matMul3_id_right]

lemma conjT_unconjT {G : Block K} (hG : det3 G ≠ 0) (C : Block K) :
    conjT G (unconjT G C) = C := by
  have hCI : matMul3 (cof3 G) (invCof3 G) = matId3 :=
    funext fun i => funext fun j => matMul3_cof3_invCof3 hG i j
  have hGI : matMul3 G (inv3 G) = matId3 := funext fun i => funext fun j => matMul3_inv3_right hG i j
  have hIT : matMul3 (matT3 (inv3 G)) (matT3 G) = matId3 := by
    rw [← matT3_matMul3, hGI]; funext i j; simp [matT3, matId3, eq_comm]
  unfold conjT unconjT
  rw [← matMul3_assoc (cof3 G) (matMul3 (invCof3 G) C) (matT3 (inv3 G)),
    ← matMul3_assoc (cof3 G) (invCof3 G) C, hCI, matMul3_id_left,
    matMul3_assoc C (matT3 (inv3 G)) (matT3 G), hIT, matMul3_id_right]

omit [CharZero K] in
lemma traceless_unconjT {G : Block K} (hG : det3 G ≠ 0) {C : Block K} (hC : traceless C) :
    traceless (unconjT G C) := by
  have hprod (a b : H) : matMul3 (matT3 (inv3 G)) (invCof3 G) a b =
      if a = b then (det3 G)⁻¹ else 0 := by
    have h1 : matMul3 (matT3 (inv3 G)) (invCof3 G) a b =
        (det3 G)⁻¹ * (det3 G)⁻¹ * matMul3 (cof3 G) (matT3 G) a b := by
      simp only [matMul3, matT3, inv3, invCof3, adj3, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1, cof3_mul_matT3]
    split_ifs
    · field_simp [hG]
    · simp
  have htr : ∑ i : H, unconjT G C i i = (det3 G)⁻¹ * ∑ b : H, C b b := by
    have hexp : ∑ i : H, unconjT G C i i =
        ∑ a : H, ∑ b : H, matMul3 (matT3 (inv3 G)) (invCof3 G) a b * C b a := by
      simp only [unconjT, matMul3, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun i _ => by ring
    rw [hexp]
    simp_rw [hprod]
    simp [Finset.mul_sum]
  have htr0 : ∑ i : H, unconjT G C i i = 0 := by
    rw [htr]
    have hC' : ∑ b : H, C b b = 0 := by simpa [traceless, Fin.sum_univ_three] using hC
    rw [hC', mul_zero]
  simpa [traceless, Fin.sum_univ_three] using htr0

omit [CharZero K] in
lemma conjB_mul (G1 G2 B : Block K) : conjB (matMul3 G1 G2) B = conjB G1 (conjB G2 B) := by
  unfold conjB
  rw [matT3_matMul3, matMul3_assoc G1 G2 B,
    ← matMul3_assoc (matMul3 G1 (matMul3 G2 B)) (matT3 G2) (matT3 G1),
    ← matMul3_assoc G1 (matMul3 G2 B) (matT3 G2)]

omit [CharZero K] in
lemma det3_mul (A B : Block K) : det3 (matMul3 A B) = det3 A * det3 B := by
  simp only [det3, matMul3, Fin.sum_univ_three]; ring

omit [CharZero K] in
lemma det3_conjB (G B : Block K) : det3 (conjB G B) = (det3 G) ^ 2 * det3 B := by
  unfold conjB
  rw [det3_mul, det3_mul]
  have hT : det3 (matT3 G) = det3 G := by simp only [det3, matT3]; ring
  rw [hT]; ring

omit [CharZero K] in
lemma cof3_conjB (G B : Block K) : cof3 (conjB G B) = conjB (cof3 G) (cof3 B) := by
  funext i j
  have h := adj3_conjB G B j i
  simp only [adj3, matT3, conjB, matMul3, Fin.sum_univ_three] at h ⊢
  linear_combination h

omit [CharZero K] in
lemma conjB_add (G B1 B2 : Block K) : conjB G (B1 + B2) = conjB G B1 + conjB G B2 := by
  funext i j; simp only [conjB, matMul3, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

omit [CharZero K] in
lemma conjB_smul (G : Block K) (c : K) (B : Block K) : conjB G (c • B) = c • conjB G B := by
  funext i j
  simp only [conjB, matMul3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

omit [CharZero K] in
lemma conjT_add (G T1 T2 : Block K) : conjT G (T1 + T2) = conjT G T1 + conjT G T2 := by
  funext i j; simp only [conjT, matMul3, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

omit [CharZero K] in
lemma conjT_smul (G : Block K) (c : K) (T : Block K) : conjT G (c • T) = c • conjT G T := by
  funext i j
  simp only [conjT, matMul3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma deriv_conjT_const (δ : Derivation ℚ K K) {G T : Block K}
    (hG : ∀ i j, δ (G i j) = 0) (i j : H) :
    δ (conjT G T i j) = conjT G (fun a b => δ (T a b)) i j := by
  have hcof (a b : H) : δ (cof3 G a b) = 0 := by
    simp only [cof3, map_sub, Derivation.leibniz, hG, smul_eq_mul, mul_zero, add_zero, sub_self]
  simp only [conjT, matMul3, matT3, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz, hcof, hG, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  ring

/-- Directional derivatives of `det3`, `cof3`, and `trBtAdj`. -/
def ddet3 (B M : Block K) : K := ∑ i : H, ∑ j : H, cof3 B i j * M i j

def dcof3 (B M : Block K) : Block K := fun i j =>
  B (nxt i) (nxt j) * M (prv i) (prv j) + M (nxt i) (nxt j) * B (prv i) (prv j) -
  B (nxt i) (prv j) * M (prv i) (nxt j) - M (nxt i) (prv j) * B (prv i) (nxt j)

def dtrBtAdj (B M : Block K) : K :=
  ∑ i : H, ∑ j : H, (M i j * cof3 B j i + B i j * dcof3 B M j i)

lemma deriv_det3 (δ : Derivation ℚ K K) (B : Block K) :
    δ (det3 B) = ddet3 B (fun i j => δ (B i j)) := by
  simp only [det3, ddet3, cof3, Fin.sum_univ_three,
    nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2, map_add, map_sub,
    Derivation.leibniz, smul_eq_mul]
  ring

lemma deriv_cof3 (δ : Derivation ℚ K K) (B : Block K) (i j : H) :
    δ (cof3 B i j) = dcof3 B (fun a b => δ (B a b)) i j := by
  simp only [cof3, dcof3, map_sub, Derivation.leibniz, smul_eq_mul]; ring

lemma deriv_trBtAdj (δ : Derivation ℚ K K) (B : Block K) :
    δ (trBtAdj B) = dtrBtAdj B (fun i j => δ (B i j)) := by
  simp only [trBtAdj, dtrBtAdj, adj3, matT3, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, deriv_cof3, smul_eq_mul, smul_eq_mul]; ring

omit [CharZero K] in
lemma ddet3_conjB (G B M : Block K) : ddet3 (conjB G B) (conjB G M) = (det3 G) ^ 2 * ddet3 B M := by
  have h1 : ddet3 (conjB G B) (conjB G M) =
      ∑ i : H, ∑ j : H, conjB (cof3 G) (cof3 B) i j * conjB G M i j := by
    simp only [ddet3, cof3_conjB]
  rw [h1]
  have hC (i j : H) : conjB (cof3 G) (cof3 B) i j =
      ∑ a : H, cof3 G i a * ∑ b : H, cof3 G j b * cof3 B a b := by
    simp only [conjB, matMul3, matT3, Fin.sum_univ_three]; ring
  have hM (i j : H) : conjB G M i j = ∑ p : H, G i p * ∑ q : H, G j q * M p q := by
    simp only [conjB, matMul3, matT3, Fin.sum_univ_three]; ring
  have hinner (i : H) : ∑ j : H, conjB (cof3 G) (cof3 B) i j * conjB G M i j =
      det3 G * ∑ q : H, (∑ a : H, cof3 G i a * cof3 B a q) * (∑ p : H, G i p * M p q) := by
    have hr (j : H) : conjB (cof3 G) (cof3 B) i j * conjB G M i j =
        (∑ b : H, cof3 G j b * ∑ a : H, cof3 G i a * cof3 B a b) *
          (∑ q : H, G j q * ∑ p : H, G i p * M p q) := by
      rw [hC, hM]
      congr 1
      · simp only [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
      · simp only [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
    simp_rw [hr]
    exact sum_pair_cof3_G G (fun b => ∑ a : H, cof3 G i a * cof3 B a b)
      (fun q => ∑ p : H, G i p * M p q)
  simp_rw [hinner, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have houter (q : H) : ∑ i : H, (∑ a : H, cof3 G i a * cof3 B a q) * (∑ p : H, G i p * M p q) =
      det3 G * ∑ a : H, cof3 B a q * M a q :=
    sum_pair_cof3_G G (fun a => cof3 B a q) (fun p => M p q)
  simp_rw [houter, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold ddet3; ring

lemma dcof3_conjB (G B M : Block K) : dcof3 (conjB G B) (conjB G M) = conjB (cof3 G) (dcof3 B M) := by
  have hquad (X Y : Block K) (t : K) (i j : H) :
      cof3 (X + t • Y) i j = cof3 X i j + t * dcof3 X Y i j + t ^ 2 * cof3 Y i j := by
    simp only [cof3, dcof3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hlin (X Y : Block K) (i j : H) :
      (2 : K) * dcof3 X Y i j = cof3 (X + Y) i j - cof3 (X - Y) i j := by
    have h1 := hquad X Y 1 i j
    have h2 := hquad X Y (-1) i j
    simp only [one_smul, neg_one_smul, one_mul, one_pow, neg_sq, neg_mul] at h1 h2
    have hsub : X + -Y = X - Y := (sub_eq_add_neg X Y).symm
    rw [hsub] at h2
    linear_combination h2 - h1
  funext i j
  have h2 : (2 : K) * dcof3 (conjB G B) (conjB G M) i j = (2 : K) * conjB (cof3 G) (dcof3 B M) i j := by
    rw [hlin]
    have hp : conjB G B + conjB G M = conjB G (B + M) := (conjB_add G B M).symm
    have hm : conjB G B - conjB G M = conjB G (B - M) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul K M, ← neg_one_smul K (conjB G M),
        ← conjB_smul, ← conjB_add]
    rw [hp, hm, cof3_conjB, cof3_conjB]
    have hdiff : conjB (cof3 G) (cof3 (B + M)) i j - conjB (cof3 G) (cof3 (B - M)) i j =
        conjB (cof3 G) (fun a b => cof3 (B + M) a b - cof3 (B - M) a b) i j := by
      simp only [conjB, matMul3, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hdiff]
    have heq : (fun a b => cof3 (B + M) a b - cof3 (B - M) a b) = (2 : K) • dcof3 B M := by
      funext a b; exact (hlin B M a b).symm
    rw [heq, conjB_smul]; rfl
  exact (mul_left_cancel₀ two_ne_zero h2)

lemma dtrBtAdj_conjB (G B M : Block K) :
    dtrBtAdj (conjB G B) (conjB G M) = (det3 G) ^ 2 * dtrBtAdj B M := by
  have hcube (X Y : Block K) (t : K) :
      trBtAdj (X + t • Y) = trBtAdj X + t * dtrBtAdj X Y +
        t ^ 2 * ∑ i : H, ∑ j : H, (Y i j * dcof3 X Y j i + X i j * cof3 Y j i) +
        t ^ 3 * trBtAdj Y := by
    have hc (a b : H) : cof3 (X + t • Y) a b = cof3 X a b + t * dcof3 X Y a b + t ^ 2 * cof3 Y a b := by
      simp only [cof3, dcof3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [trBtAdj, dtrBtAdj, adj3, matT3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have heval (X Y : Block K) :
      (12 : K) * dtrBtAdj X Y =
        8 * (trBtAdj (X + (1 : K) • Y) - trBtAdj (X + (-1 : K) • Y)) -
        (trBtAdj (X + (2 : K) • Y) - trBtAdj (X + (-2 : K) • Y)) := by
    rw [hcube X Y 1, hcube X Y (-1), hcube X Y 2, hcube X Y (-2)]; ring
  have h12 : (12 : K) * dtrBtAdj (conjB G B) (conjB G M) =
      (12 : K) * ((det3 G) ^ 2 * dtrBtAdj B M) := by
    rw [heval (conjB G B) (conjB G M),
      show (12 : K) * ((det3 G) ^ 2 * dtrBtAdj B M) = (det3 G) ^ 2 * (12 * dtrBtAdj B M) by ring,
      heval B M]
    have hpt (t : K) : trBtAdj (conjB G B + t • conjB G M) = (det3 G) ^ 2 * trBtAdj (B + t • M) := by
      rw [← conjB_smul, ← conjB_add, trBtAdj_conjB]
    rw [hpt 1, hpt (-1), hpt 2, hpt (-2)]
    ring
  exact mul_left_cancel₀ (by norm_num) h12

/-- Three-parameter simultaneous `(B, T)` steering property at a stationary point (`loss = 4`). -/
def CanMove3 (B0 T0 : Block K) : Prop :=
  ∀ (B1 B2 B3 T1 T2 T3 : Block K), traceless T1 → traceless T2 → traceless T3 →
    ∃ (δ : Derivation ℚ K K) (x y z : K), (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      (∀ i j, δ (B0 i j) = (x • B1 + y • B2 + z • B3) i j) ∧
      (∀ i j, δ (T0 i j) = (x • T1 + y • T2 + z • T3) i j)

theorem canMove3_of_board {n q d : ℕ} {ν : Type} [Fintype ν] {p : Pol n q →+* K} {ξ : Fin n → K}
    {A : Adapter p ν} (B : Quadratic.Board A ξ d) (k : Bool) (r : K) {b c : Sym n K} {t : SymSlot n}
    (hn : 10 ≤ n) (hq : 0 < q) (h : Room A.mat ξ b c t 4) (hf : Slice.Freedom p ξ)
    (hz : ∀ i, quadLine (info B k) r i = 0) :
    CanMove3 (blockB B k r) (blockT B k r) := by
  intro B1 B2 B3 T1 T2 T3 h1 h2 h3
  obtain ⟨δ, x, y, z, hnz, hr, hv, ht⟩ := (Five.lift B k r hn hq h hf).joint hz B1 B2 B3 T1 T2 T3 h1 h2 h3
  have hc := cross_change anti hv hr (by intro i; simp [adjust])
  refine ⟨δ, x, y, z, hnz, fun i j => ?_, ht⟩
  simpa only [blockB, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, adjust, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] using hc i j

omit [CharZero K] in
/-- `Hidden` scales homogeneously when multiplying both `B` and `T` by a scalar `s`. -/
lemma Hidden_scale_BT {B T : Block K} {v : State K} (s : K) (hh : Hidden B T v) :
    Hidden (s • B) (s • T) v := by
  have hsc := Coupled.scale (B := B) (T := T) (v := v) s 1 hh
  simpa only [one_smul] using hsc

end Helpers

/-! ### 2. Purely Algebraic `GL₃` Normal-Form Classification Over `[IsAlgClosed K]` -/

section Classification

variable {K : Type} [Field K] [CharZero K]

/-- Cross product of two 3-vectors `u × v`. -/
def cross3 (u v : H → K) : H → K := fun i => u (nxt i) * v (prv i) - u (prv i) * v (nxt i)

/-- Matrix with explicit rows `r0, r1, r2`. -/
def ofRows (r0 r1 r2 : H → K) : Block K
  | 0, j => r0 j
  | 1, j => r1 j
  | 2, j => r2 j

omit [CharZero K] in
lemma det3_ofRows (r0 r1 r2 : H → K) :
    det3 (ofRows r0 r1 r2) = ∑ i : H, cross3 r0 r1 i * r2 i := by
  simp only [det3, ofRows, cross3, Fin.sum_univ_three,
    nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2]; ring

lemma algOver_ofRows {B0 : Block K} {r0 r1 r2 : H → K}
    (h0 : ∀ j, AlgOver B0 (r0 j)) (h1 : ∀ j, AlgOver B0 (r1 j)) (h2 : ∀ j, AlgOver B0 (r2 j))
    (i j : H) : AlgOver B0 (ofRows r0 r1 r2 i j) := by
  fin_cases i <;> simp [ofRows, h0, h1, h2]

/-- Standard `E01` matrix for rank-1 classification (Subcase 3). -/
def E01K : Block K := fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- Subcase 3 (`cof3 B0 = 0 ∧ axial B0 ≠ 0`): purely rational `G ∈ GL₃(K)` with `conjB G B0 = E01K`. -/
lemma classify_rank1 {B0 : Block K} (hcof : cof3 B0 = 0) (hax : ∃ i, axial B0 i ≠ 0) :
    ∃ G : Block K, det3 G ≠ 0 ∧ conjB G B0 = E01K := by
  have hBne : ∃ a0 b0 : H, B0 a0 b0 ≠ 0 := by
    obtain ⟨i, hi⟩ := hax
    by_contra! hz
    exact hi (by simp [axial, hz])
  obtain ⟨a0, b0, hab⟩ := hBne
  let u : H → K := fun i => B0 i b0
  let v : H → K := fun j => (B0 a0 b0)⁻¹ * B0 a0 j
  have hfin3 (a b : H) (h : a ≠ b) :
      ∃ r : H, (a = nxt r ∧ b = prv r) ∨ (a = prv r ∧ b = nxt r) := by
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl h | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
  have hrank1 (i j : H) : B0 i j = u i * v j := by
    have hmin : B0 a0 b0 * B0 i j = B0 i b0 * B0 a0 j := by
      by_cases hia : a0 = i
      · subst hia; ring
      · by_cases hjb : b0 = j
        · subst hjb; ring
        · obtain ⟨r, hr⟩ := hfin3 a0 i hia
          obtain ⟨c, hc⟩ := hfin3 b0 j hjb
          have hm : cof3 B0 r c = 0 := congrFun (congrFun hcof r) c
          simp only [cof3] at hm
          rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · linear_combination hm
          · linear_combination -hm
          · linear_combination -hm
          · linear_combination hm
    dsimp only [u, v]
    have h1 := congrArg ((B0 a0 b0)⁻¹ * ·) hmin
    field_simp [hab] at h1 ⊢
    linear_combination h1
  have hcne : ∃ k0 : H, cross3 u v k0 ≠ 0 := by
    obtain ⟨i, hi⟩ := hax
    refine ⟨i, fun hc0 => hi ?_⟩
    simp only [axial, hrank1]
    simp only [cross3] at hc0
    linear_combination -hc0
  obtain ⟨k0, hk0⟩ := hcne
  let M : Block K := matT3 (ofRows u v (Mixed.unit k0))
  have hM : det3 M ≠ 0 := by
    have hT : det3 M = det3 (ofRows u v (Mixed.unit k0)) := by simp only [M, det3, matT3]; ring
    rw [hT, det3_ofRows]
    have hsum : ∑ i : H, cross3 u v i * Mixed.unit k0 i = cross3 u v k0 := by
      fin_cases k0 <;> simp [Fin.sum_univ_three, Mixed.unit]
    rw [hsum]; exact hk0
  let G : Block K := inv3 M
  have hG : det3 G ≠ 0 := by
    have hmul := det3_mul G M
    have hI : matMul3 G M = matId3 := funext fun i => funext fun j => matMul3_inv3_left hM i j
    rw [hI, show det3 (matId3 (K := K)) = 1 by simp [det3, matId3]] at hmul
    intro h0; rw [h0, zero_mul] at hmul; exact one_ne_zero hmul
  refine ⟨G, hG, ?_⟩
  have hGu (i : H) : ∑ a : H, G i a * u a = if i = 0 then 1 else 0 := by
    have h := matMul3_inv3_left hM i 0
    simpa only [G, matMul3, M, matT3, ofRows] using h
  have hGv (i : H) : ∑ b : H, G i b * v b = if i = 1 then 1 else 0 := by
    have h := matMul3_inv3_left hM i 1
    simpa only [G, matMul3, M, matT3, ofRows] using h
  funext i j
  have hB (i j : H) : conjB G B0 i j = (∑ a : H, G i a * u a) * (∑ b : H, G j b * v b) := by
    simp only [conjB, matMul3, matT3, hrank1, Fin.sum_univ_three]; ring
  rw [hB, hGu, hGv]
  fin_cases i <;> fin_cases j <;> simp [E01K]

/-- Subcase 4a (`det3 B0 = 0 ∧ cof3 B0 ≠ 0 ∧ cof3 B0 = matT3 (cof3 B0)`):
rational `G ∈ GL₃(K)` putting `conjB G B0` in upper-left `2×2` block form with nonzero `2×2` det. -/
lemma classify_4a {B0 : Block K} (hdet : det3 B0 = 0) (hcof : cof3 B0 ≠ 0)
    (hsym : cof3 B0 = matT3 (cof3 B0)) :
    ∃ G : Block K, det3 G ≠ 0 ∧
      (∀ i : H, conjB G B0 i 2 = 0) ∧ (∀ j : H, conjB G B0 2 j = 0) ∧
      cof3 (conjB G B0) 2 2 ≠ 0 := by
  have hne : ∃ a0 b0 : H, cof3 B0 a0 b0 ≠ 0 := by
    by_contra! h; apply hcof; funext a b; exact h a b
  obtain ⟨a0, b0, hab⟩ := hne
  let w2 : H → K := fun i => cof3 B0 a0 i
  have hw2_ne : w2 b0 ≠ 0 := hab
  have hBw2 (i : H) : ∑ j : H, B0 i j * w2 j = 0 := by
    have h := mul_adj3 B0 i a0
    rw [hdet, ite_self] at h
    simpa only [matMul3, adj3, matT3, w2] using h
  have hw2B (j : H) : ∑ i : H, w2 i * B0 i j = 0 := by
    have h := adj3_mul B0 a0 j
    rw [hdet, ite_self] at h
    have hsym' (i : H) : cof3 B0 a0 i = cof3 B0 i a0 := congrFun (congrFun hsym a0) i
    simpa only [matMul3, adj3, matT3, w2, hsym'] using h
  let G : Block K := ofRows (Mixed.unit (nxt b0)) (Mixed.unit (prv b0)) w2
  have hG : det3 G ≠ 0 := by
    rw [det3_ofRows]
    have hsum : ∑ i : H, cross3 (Mixed.unit (nxt b0)) (Mixed.unit (prv b0)) i * w2 i = w2 b0 := by
      fin_cases b0 <;>
        simp [Fin.sum_univ_three, cross3, Mixed.unit, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2]
    rw [hsum]; exact hw2_ne
  have hcol2 (i : H) : conjB G B0 i 2 = 0 := by
    have hrew : conjB G B0 i 2 = ∑ l : H, G i l * ∑ k : H, B0 l k * w2 k := by
      simp only [conjB, matMul3, matT3, G, ofRows, Fin.sum_univ_three]; ring
    rw [hrew]; exact Finset.sum_eq_zero fun l _ => by rw [hBw2 l, mul_zero]
  have hrow2 (j : H) : conjB G B0 2 j = 0 := by
    simp only [conjB, matMul3, matT3, G, ofRows]
    exact Finset.sum_eq_zero fun k _ => by rw [hw2B k, zero_mul]
  refine ⟨G, hG, hcol2, hrow2, ?_⟩
  have hfin (x : H) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
  have hzero_other : ∀ r c : H, (r ≠ 2 ∨ c ≠ 2) → cof3 (conjB G B0) r c = 0 := by
    intro r c hrc
    rcases hfin r with rfl | rfl | rfl <;> rcases hfin c with rfl | rfl | rfl
    all_goals first
      | (exfalso; exact hrc.elim (fun h => h rfl) (fun h => h rfl))
      | (simp only [cof3, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2, hcol2, hrow2]; ring)
  intro h22
  have hcz : cof3 (conjB G B0) = 0 := by
    funext r c
    by_cases hr : r = 2
    · by_cases hc : c = 2
      · subst hr hc; exact h22
      · exact hzero_other r c (Or.inr hc)
    · exact hzero_other r c (Or.inl hr)
  rw [cof3_conjB] at hcz
  have hdet_cof : det3 (cof3 G) ≠ 0 := by
    have h : det3 (cof3 G) = (det3 G) ^ 2 := by
      simp only [det3, cof3, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2]; ring
    rw [h]; exact pow_ne_zero 2 hG
  have h0' := congrArg (unconjB (cof3 G)) hcz
  rw [unconjB_conjB hdet_cof] at h0'
  apply hcof; rw [h0']; funext r c; simp [unconjB, conjB, matMul3]

/-- Purely rational upper-triangular reduction for Subcases 4b and 4c:
`det3 B0 = 0 ∧ cof3 B0 ≠ 0 ∧ cof3 B0 ≠ matT3 (cof3 B0)`. -/
lemma classify_4bc_pre {B0 : Block K} (hdet : det3 B0 = 0) (hcof : cof3 B0 ≠ 0)
    (hnsym : cof3 B0 ≠ matT3 (cof3 B0)) :
    ∃ G0 : Block K, det3 G0 ≠ 0 ∧ (∀ i j, AlgOver B0 (G0 i j)) ∧
      (∀ i : H, conjB G0 B0 i 0 = 0) ∧ (∀ j : H, conjB G0 B0 2 j = 0) ∧
      conjB G0 B0 0 1 * conjB G0 B0 1 2 - conjB G0 B0 0 2 * conjB G0 B0 1 1 ≠ 0 := by
  have hne : ∃ a0 b0 : H, cof3 B0 a0 b0 ≠ 0 := by
    by_contra! h; apply hcof; funext a b; exact h a b
  obtain ⟨a0, b0, hab⟩ := hne
  let u : H → K := fun j => cof3 B0 a0 j
  let w : H → K := fun i => cof3 B0 i b0
  have hu_alg (j : H) : AlgOver B0 (u j) :=
    algOver_sub (algOver_mul (algOver_entry B0 _ _) (algOver_entry B0 _ _))
      (algOver_mul (algOver_entry B0 _ _) (algOver_entry B0 _ _))
  have hw_alg (i : H) : AlgOver B0 (w i) :=
    algOver_sub (algOver_mul (algOver_entry B0 _ _) (algOver_entry B0 _ _))
      (algOver_mul (algOver_entry B0 _ _) (algOver_entry B0 _ _))
  have hBu (i : H) : ∑ j : H, B0 i j * u j = 0 := by
    have h := mul_adj3 B0 i a0; rw [hdet, ite_self] at h
    simpa only [matMul3, adj3, matT3, u] using h
  have hwB (j : H) : ∑ i : H, w i * B0 i j = 0 := by
    have h := adj3_mul B0 b0 j; rw [hdet, ite_self] at h
    simpa only [matMul3, adj3, matT3, w] using h
  have hfin3 (a b : H) (hab : a ≠ b) :
      ∃ r : H, (a = nxt r ∧ b = prv r) ∨ (a = prv r ∧ b = nxt r) := by
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
  have hrank1 (i j : H) : cof3 B0 a0 b0 * cof3 B0 i j = w i * u j := by
    have hfin (x : H) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
    have hcc (r c : H) : cof3 (cof3 B0) r c = det3 B0 * B0 r c := by
      rcases hfin r with rfl | rfl | rfl <;> rcases hfin c with rfl | rfl | rfl <;>
        simp only [cof3, det3, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2] <;> ring
    have h0 (r c : H) : cof3 (cof3 B0) r c = 0 := by rw [hcc, hdet, zero_mul]
    dsimp only [u, w]
    by_cases hia : a0 = i
    · subst hia; ring
    · by_cases hjb : b0 = j
      · subst hjb; ring
      · obtain ⟨r, hr⟩ := hfin3 a0 i hia
        obtain ⟨c, hc⟩ := hfin3 b0 j hjb
        have hm : cof3 B0 (nxt r) (nxt c) * cof3 B0 (prv r) (prv c) -
            cof3 B0 (nxt r) (prv c) * cof3 B0 (prv r) (nxt c) = 0 := h0 r c
        rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · linear_combination hm
        · linear_combination -hm
        · linear_combination -hm
        · linear_combination hm
  have hcne : ∃ k0 : H, cross3 u w k0 ≠ 0 := by
    by_contra! hc0
    apply hnsym
    funext i j
    have huw : u i * w j = u j * w i := by
      by_cases hij : i = j
      · subst hij; ring
      · obtain ⟨r, hr⟩ := hfin3 i j hij
        have hm := hc0 r
        simp only [cross3] at hm
        rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · linear_combination hm
        · linear_combination -hm
    have h1 : cof3 B0 a0 b0 * cof3 B0 i j = cof3 B0 a0 b0 * cof3 B0 j i := by
      rw [hrank1 i j, hrank1 j i]; linear_combination -huw
    exact mul_left_cancel₀ hab h1
  obtain ⟨k0, hk0⟩ := hcne
  let G0 : Block K := ofRows u (Mixed.unit k0) w
  have hG0 : det3 G0 ≠ 0 := by
    have hdet' : det3 G0 = -cross3 u w k0 := by
      fin_cases k0 <;> simp [G0, det3, ofRows, cross3, Mixed.unit, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2] <;> ring
    rw [hdet']; exact neg_ne_zero.mpr hk0
  have hG0_alg (i j : H) : AlgOver B0 (G0 i j) :=
    algOver_ofRows hu_alg (algOver_unit B0 k0) hw_alg i j
  have hcol0 (i : H) : conjB G0 B0 i 0 = 0 := by
    have hrew : conjB G0 B0 i 0 = ∑ l : H, G0 i l * ∑ k : H, B0 l k * u k := by
      simp only [conjB, matMul3, matT3, G0, ofRows, Fin.sum_univ_three]; ring
    rw [hrew]; exact Finset.sum_eq_zero fun l _ => by rw [hBu l, mul_zero]
  have hrow2 (j : H) : conjB G0 B0 2 j = 0 := by
    simp only [conjB, matMul3, matT3, G0, ofRows]
    exact Finset.sum_eq_zero fun k _ => by rw [hwB k, zero_mul]
  refine ⟨G0, hG0, hG0_alg, hcol0, hrow2, ?_⟩
  intro hΔ
  have hcz : cof3 (conjB G0 B0) = 0 := by
    funext r c
    fin_cases r <;> fin_cases c <;>
      simp [cof3, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2, hcol0, hrow2]
    exact hΔ
  rw [cof3_conjB] at hcz
  have hdet_cof : det3 (cof3 G0) ≠ 0 := by
    have h : det3 (cof3 G0) = (det3 G0) ^ 2 := by
      simp only [det3, cof3, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2]; ring
    rw [h]; exact pow_ne_zero 2 hG0
  have h0' := congrArg (unconjB (cof3 G0)) hcz
  rw [unconjB_conjB hdet_cof] at h0'
  apply hcof; rw [h0']; funext r c; simp [unconjB, conjB, matMul3]

/-- Subcase 4b (`trBtAdj B0 ≠ 0`): purely rational `G ∈ GL₃(K)` and `γ' ≠ 0` with
`conjB G B0 = γ' • castBlock Brk2Z`. -/
lemma classify_4b {B0 : Block K} (hdet : det3 B0 = 0) (hcof : cof3 B0 ≠ 0)
    (hnsym : cof3 B0 ≠ matT3 (cof3 B0)) (htr : trBtAdj B0 ≠ 0) :
    ∃ (G : Block K) (γ' : K), det3 G ≠ 0 ∧ γ' ≠ 0 ∧
      (∀ i j, AlgOver B0 (G i j)) ∧ AlgOver B0 γ' ∧
      conjB G B0 = γ' • castBlock Brk2Z := by
  obtain ⟨G0, hG0, hG0_alg, hcol0, hrow2, hΔ⟩ := classify_4bc_pre hdet hcof hnsym
  let B1 := conjB G0 B0
  have hB1_alg (i j : H) : AlgOver B0 (B1 i j) := algOver_conjB hG0_alg (algOver_entry B0) i j
  let α := B1 0 1; let β := B1 0 2; let γ := B1 1 1; let δ' := B1 1 2
  have htr1 : trBtAdj B1 = β * (α * δ' - β * γ) := by
    simp only [trBtAdj, adj3, matT3, cof3, Fin.sum_univ_three,
      nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2,
      show ∀ i, B1 i 0 = 0 from hcol0, show ∀ j, B1 2 j = 0 from hrow2, α, β, γ, δ']
    ring
  have hβ : β ≠ 0 := by
    intro h0
    have htr0 : trBtAdj B1 = 0 := by rw [htr1, h0, zero_mul]
    rw [show trBtAdj B1 = (det3 G0) ^ 2 * trBtAdj B0 from trBtAdj_conjB G0 B0] at htr0
    exact htr ((mul_eq_zero.mp htr0).resolve_left (pow_ne_zero 2 hG0))
  let γ' : K := γ - α * δ' / β
  have hγ' : γ' ≠ 0 := by
    intro h0
    apply hΔ
    have h0' : γ - α * δ' / β = 0 := h0
    have h1 := congrArg (· * β) h0'
    field_simp [hβ] at h1
    linear_combination -h1
  let R : Block K := ofMat3 (γ' / β) 0 0 (-(δ' / β)) 1 (-(α / β)) 0 0 1
  let G : Block K := matMul3 R G0
  have hdetR : det3 R = γ' / β := by
    simp only [det3, R, ofMat3]; ring
  have hG : det3 G ≠ 0 := by
    rw [det3_mul, hdetR]
    exact mul_ne_zero (div_ne_zero hγ' hβ) hG0
  have hγ'_alg : AlgOver B0 γ' :=
    algOver_sub (hB1_alg 1 1) (algOver_div (algOver_mul (hB1_alg 0 1) (hB1_alg 1 2)) (hB1_alg 0 2))
  have hR_alg : ∀ i j : H, AlgOver B0 (R i j) :=
    algOver_ofMat3 (algOver_div hγ'_alg (hB1_alg 0 2)) (algOver_zero B0) (algOver_zero B0)
      (algOver_neg (algOver_div (hB1_alg 1 2) (hB1_alg 0 2))) (algOver_one B0)
      (algOver_neg (algOver_div (hB1_alg 0 1) (hB1_alg 0 2)))
      (algOver_zero B0) (algOver_zero B0) (algOver_one B0)
  refine ⟨G, γ', hG, hγ', algOver_matMul3 hR_alg hG0_alg, hγ'_alg, ?_⟩
  rw [show conjB G B0 = conjB R B1 from conjB_mul R G0 B0, castBlock_Brk2Z]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp only [conjB, matMul3, matT3, Fin.sum_univ_three, R, ofMat3, Pi.smul_apply, smul_eq_mul,
      show ∀ r, B1 r 0 = 0 from hcol0, show ∀ c, B1 2 c = 0 from hrow2,
      α, β, γ, δ', γ'] <;>
    field_simp [show B1 0 2 ≠ 0 from hβ] <;> ring

/-- Subcase 4c (`trBtAdj B0 = 0`): purely rational `G ∈ GL₃(K)` with `conjB G B0 = B4c`. -/
lemma classify_4c {B0 : Block K} (hdet : det3 B0 = 0) (hcof : cof3 B0 ≠ 0)
    (hnsym : cof3 B0 ≠ matT3 (cof3 B0)) (htr : trBtAdj B0 = 0) :
    ∃ G : Block K, det3 G ≠ 0 ∧ (∀ i j, AlgOver B0 (G i j)) ∧ conjB G B0 = B4c := by
  obtain ⟨G0, hG0, hG0_alg, hcol0, hrow2, hΔ⟩ := classify_4bc_pre hdet hcof hnsym
  let B1 := conjB G0 B0
  have hB1_alg (i j : H) : AlgOver B0 (B1 i j) := algOver_conjB hG0_alg (algOver_entry B0) i j
  let α := B1 0 1; let β := B1 0 2; let γ := B1 1 1; let δ' := B1 1 2
  have htr1 : trBtAdj B1 = β * (α * δ' - β * γ) := by
    simp only [trBtAdj, adj3, matT3, cof3, Fin.sum_univ_three,
      nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2,
      show ∀ i, B1 i 0 = 0 from hcol0, show ∀ j, B1 2 j = 0 from hrow2, α, β, γ, δ']
    ring
  have hβ : β = 0 := by
    have htr0 : trBtAdj B1 = 0 := by rw [trBtAdj_conjB, htr, mul_zero]
    rw [htr1] at htr0
    exact (mul_eq_zero.mp htr0).resolve_right hΔ
  have hαδ : α * δ' ≠ 0 := by
    intro h0; apply hΔ; linear_combination h0 - hβ * γ
  have hα : α ≠ 0 := left_ne_zero_of_mul hαδ
  have hδ' : δ' ≠ 0 := right_ne_zero_of_mul hαδ
  let R : Block K := ofMat3 α⁻¹ 0 0 (-(γ / α)) 1 0 0 0 δ'⁻¹
  let G : Block K := matMul3 R G0
  have hdetR : det3 R = α⁻¹ * δ'⁻¹ := by
    simp only [det3, R, ofMat3]; ring
  have hG : det3 G ≠ 0 := by
    rw [det3_mul, hdetR]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hα) (inv_ne_zero hδ')) hG0
  have hR_alg : ∀ i j : H, AlgOver B0 (R i j) :=
    algOver_ofMat3 (algOver_inv (hB1_alg 0 1)) (algOver_zero B0) (algOver_zero B0)
      (algOver_neg (algOver_div (hB1_alg 1 1) (hB1_alg 0 1))) (algOver_one B0) (algOver_zero B0)
      (algOver_zero B0) (algOver_zero B0) (algOver_inv (hB1_alg 1 2))
  refine ⟨G, hG, algOver_matMul3 hR_alg hG0_alg, ?_⟩
  rw [show conjB G B0 = conjB R B1 from conjB_mul R G0 B0, B4c_eq]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp only [conjB, matMul3, matT3, Fin.sum_univ_three, R, ofMat3,
      show ∀ r, B1 r 0 = 0 from hcol0, show ∀ c, B1 2 c = 0 from hrow2,
      show B1 0 2 = 0 from hβ, α, γ, δ'] <;>
    field_simp [show B1 0 1 ≠ 0 from hα, show B1 1 2 ≠ 0 from hδ'] <;> ring

/-- Classification of `det3 B0 ≠ 0 ∧ axial B0 ≠ 0` over `[IsAlgClosed K]` using ONLY rational
operations and square roots (zero cubic roots). -/
inductive InvertibleForm (B0 : Block K) : Prop where
  | b1b (G : Block K) : det3 G ≠ 0 → (∀ i j, AlgOver B0 (G i j)) →
      conjB G B0 = castBlock B1bZ → InvertibleForm B0
  | b2b (G : Block K) : det3 G ≠ 0 → (∀ i j, AlgOver B0 (G i j)) →
      conjB G B0 = castBlock B2bZ → InvertibleForm B0
  | blam (G : Block K) (s lam : K) : det3 G ≠ 0 → s ≠ 0 → lam ^ 2 + 1 ≠ 0 →
      (∀ i j, AlgOver B0 (G i j)) → AlgOver B0 s → AlgOver B0 lam →
      conjB G B0 = s • Blam lam → InvertibleForm B0

omit [CharZero K] in
lemma exists_sqrt [IsAlgClosed K] (a : K) : ∃ s : K, s ^ 2 = a :=
  IsAlgClosed.exists_pow_nat_eq a two_pos

private def diag3 (d0 d1 d2 : K) : H → K
  | 0 => d0
  | 1 => d1
  | 2 => d2

omit [CharZero K] in
private lemma conjB_diag (d0 d1 d2 : K) (M : Block K) (i j : H) :
    conjB (ofMat3 d0 0 0 0 d1 0 0 0 d2) M i j =
      diag3 d0 d1 d2 i * M i j * diag3 d0 d1 d2 j := by
  have hfin (x : H) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
  rcases hfin i with rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl <;>
    simp only [conjB, matMul3, matT3, Fin.sum_univ_three, ofMat3, diag3] <;> ring

private lemma classify_2x2_sym [IsAlgClosed K] {B0 : Block K} {m00 m01 m11 : K}
    (hm00_alg : AlgOver B0 m00) (hm01_alg : AlgOver B0 m01) (hm11_alg : AlgOver B0 m11)
    (hΔ : m00 * m11 - m01 ^ 2 ≠ 0) :
    ∃ (r00 r01 r10 r11 : K),
      AlgOver B0 r00 ∧ AlgOver B0 r01 ∧ AlgOver B0 r10 ∧ AlgOver B0 r11 ∧
      r00 * r11 - r01 * r10 ≠ 0 ∧
      r00 * r00 * m00 + 2 * r00 * r01 * m01 + r01 * r01 * m11 = 1 ∧
      r00 * r10 * m00 + (r00 * r11 + r01 * r10) * m01 + r01 * r11 * m11 = 0 ∧
      r10 * r10 * m00 + 2 * r10 * r11 * m01 + r11 * r11 * m11 = 1 := by
  let Δ := m00 * m11 - m01 ^ 2
  have hΔ_alg : AlgOver B0 Δ :=
    algOver_sub (algOver_mul hm00_alg hm11_alg) (by simpa only [sq] using algOver_mul hm01_alg hm01_alg)
  by_cases hm00 : m00 ≠ 0
  · obtain ⟨s1, hs1⟩ := exists_sqrt m00
    obtain ⟨s2, hs2⟩ := exists_sqrt Δ
    have hs1_ne : s1 ≠ 0 := fun h0 => hm00 (by rw [← hs1, h0]; ring)
    have hs2_ne : s2 ≠ 0 := fun h0 => hΔ (by change Δ = 0; rw [← hs2, h0]; ring)
    have hs1_alg : AlgOver B0 s1 := algOver_sq hs1 hm00_alg
    have hs2_alg : AlgOver B0 s2 := algOver_sq hs2 hΔ_alg
    refine ⟨s1⁻¹, 0, -(m01 * s1⁻¹ * s2⁻¹), s1 * s2⁻¹,
      algOver_inv hs1_alg, algOver_zero B0,
      algOver_neg (algOver_mul (algOver_mul hm01_alg (algOver_inv hs1_alg)) (algOver_inv hs2_alg)),
      algOver_mul hs1_alg (algOver_inv hs2_alg), ?_, ?_, ?_, ?_⟩
    · have : s1⁻¹ * (s1 * s2⁻¹) - 0 * -(m01 * s1⁻¹ * s2⁻¹) = s2⁻¹ := by field_simp [hs1_ne, hs2_ne]; ring
      rw [this]; exact inv_ne_zero hs2_ne
    · field_simp [hs1_ne]; rw [hs1]; ring
    · field_simp [hs1_ne, hs2_ne]; linear_combination m01 * hs1
    · field_simp [hs1_ne, hs2_ne]
      have h1 : m00 = s1 ^ 2 := hs1.symm
      have h3 : m00 * m11 - m01 ^ 2 = s2 ^ 2 := hs2.symm
      rw [h1] at h3 ⊢
      linear_combination s1 ^ 2 * h3
  · push Not at hm00
    by_cases hm11 : m11 ≠ 0
    · obtain ⟨s1, hs1⟩ := exists_sqrt m11
      obtain ⟨s2, hs2⟩ := exists_sqrt Δ
      have hs1_ne : s1 ≠ 0 := fun h0 => hm11 (by rw [← hs1, h0]; ring)
      have hs2_ne : s2 ≠ 0 := fun h0 => hΔ (by change Δ = 0; rw [← hs2, h0]; ring)
      have hs1_alg : AlgOver B0 s1 := algOver_sq hs1 hm11_alg
      have hs2_alg : AlgOver B0 s2 := algOver_sq hs2 hΔ_alg
      refine ⟨0, s1⁻¹, s1 * s2⁻¹, -(m01 * s1⁻¹ * s2⁻¹),
        algOver_zero B0, algOver_inv hs1_alg,
        algOver_mul hs1_alg (algOver_inv hs2_alg),
        algOver_neg (algOver_mul (algOver_mul hm01_alg (algOver_inv hs1_alg)) (algOver_inv hs2_alg)),
        ?_, ?_, ?_, ?_⟩
      · have : 0 * -(m01 * s1⁻¹ * s2⁻¹) - s1⁻¹ * (s1 * s2⁻¹) = -s2⁻¹ := by field_simp [hs1_ne, hs2_ne]; ring
        rw [this]; exact neg_ne_zero.mpr (inv_ne_zero hs2_ne)
      · field_simp [hs1_ne]; rw [hs1]; ring
      · field_simp [hs1_ne, hs2_ne]; rw [hm00]; linear_combination m01 * hs1
      · field_simp [hs1_ne, hs2_ne]
        have h2 : -m01 ^ 2 = s2 ^ 2 := by simpa [Δ, hm00] using hs2.symm
        rw [hm00, hs1]; linear_combination m11 * h2
    · push Not at hm11
      have hm01 : m01 ≠ 0 := fun h0 => hΔ (by simp [hm00, hm11, h0])
      obtain ⟨s, hs⟩ := exists_sqrt (2 * m01)
      obtain ⟨iu, hiu⟩ := exists_sqrt (-1 : K)
      have hs_ne : s ≠ 0 := fun h0 => mul_ne_zero two_ne_zero hm01 (by rw [← hs, h0]; ring)
      have hiu_ne : iu ≠ 0 := fun h0 => by rw [h0, zero_pow two_ne_zero] at hiu; norm_num at hiu
      have hs_alg : AlgOver B0 s := algOver_sq hs (algOver_mul (algOver_nat B0 2) hm01_alg)
      have hiu_alg : AlgOver B0 iu := algOver_sq hiu (algOver_neg (algOver_one B0))
      refine ⟨s⁻¹, s⁻¹, iu * s⁻¹, -(iu * s⁻¹),
        algOver_inv hs_alg, algOver_inv hs_alg,
        algOver_mul hiu_alg (algOver_inv hs_alg),
        algOver_neg (algOver_mul hiu_alg (algOver_inv hs_alg)), ?_, ?_, ?_, ?_⟩
      · have : s⁻¹ * -(iu * s⁻¹) - s⁻¹ * (iu * s⁻¹) = -(2 * iu * s⁻¹ * s⁻¹) := by ring
        rw [this]
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hiu_ne)
          (inv_ne_zero hs_ne)) (inv_ne_zero hs_ne))
      · rw [hm00, hm11]; field_simp [hs_ne]; rw [hs]; ring
      · rw [hm00, hm11]; ring
      · rw [hm00, hm11]; field_simp [hs_ne]; linear_combination -m01 * 2 * hiu - hs

private lemma classify_invertible_2x2 [IsAlgClosed K] {B0 G1 : Block K}
    (hG1 : det3 G1 ≠ 0) (hG1_alg : ∀ i j, AlgOver B0 (G1 i j)) (hdet : det3 B0 ≠ 0)
    (h01_sub : conjB G1 B0 0 1 - conjB G1 B0 1 0 = 2)
    (h02 : conjB G1 B0 0 2 = 0) (h12 : conjB G1 B0 1 2 = 0)
    (h20 : conjB G1 B0 2 0 = 0) (h21 : conjB G1 B0 2 1 = 0)
    (h22 : conjB G1 B0 2 2 = 1) :
    InvertibleForm B0 := by
  let B2 := conjB G1 B0
  have hB2_alg (i j : H) : AlgOver B0 (B2 i j) := algOver_conjB hG1_alg (algOver_entry B0) i j
  let m00 := B2 0 0
  let m01 := (B2 0 1 + B2 1 0) / 2
  let m11 := B2 1 1
  have hm00_alg : AlgOver B0 m00 := hB2_alg 0 0
  have hm01_alg : AlgOver B0 m01 :=
    algOver_div (algOver_add (hB2_alg 0 1) (hB2_alg 1 0)) (algOver_nat B0 2)
  have hm11_alg : AlgOver B0 m11 := hB2_alg 1 1
  have hB2_01 : B2 0 1 = m01 + 1 := by dsimp [m01]; linear_combination h01_sub / 2
  have hB2_10 : B2 1 0 = m01 - 1 := by dsimp [m01]; linear_combination -h01_sub / 2
  have hdetB2 : det3 B2 = m00 * m11 - m01 ^ 2 + 1 := by
    simp only [det3, hB2_01, hB2_10, show B2 0 2 = 0 from h02, show B2 1 2 = 0 from h12,
      show B2 2 0 = 0 from h20, show B2 2 1 = 0 from h21, show B2 2 2 = 1 from h22, m00, m11]; ring
  have hdetB2_ne : m00 * m11 - m01 ^ 2 + 1 ≠ 0 := by
    rw [← hdetB2, show det3 B2 = (det3 G1) ^ 2 * det3 B0 from det3_conjB G1 B0]
    exact mul_ne_zero (pow_ne_zero 2 hG1) hdet
  let Δ := m00 * m11 - m01 ^ 2
  by_cases hΔ : Δ = 0
  · by_cases hm00 : m00 = 0
    · have hm01 : m01 = 0 := by
        have : m01 ^ 2 = 0 := by linear_combination -hΔ + hm00 * m11
        exact sq_eq_zero_iff.mp this
      by_cases hm11 : m11 = 0
      · refine InvertibleForm.blam G1 1 0 hG1 one_ne_zero (by norm_num) hG1_alg
          (algOver_one B0) (algOver_zero B0) ?_
        rw [one_smul, Blam_eq]
        change B2 = _
        funext i j
        fin_cases i <;> fin_cases j <;>
          simp [ofMat3, hB2_01, hB2_10, show B2 0 2 = 0 from h02, show B2 1 2 = 0 from h12,
            show B2 2 0 = 0 from h20, show B2 2 1 = 0 from h21, show B2 2 2 = 1 from h22,
            show B2 0 0 = 0 from hm00, show B2 1 1 = 0 from hm11, hm01]
      · obtain ⟨s, hs⟩ := exists_sqrt m11
        have hs_ne : s ≠ 0 := fun h0 => hm11 (by rw [← hs, h0]; ring)
        have hs_alg : AlgOver B0 s := algOver_sq hs hm11_alg
        let R : Block K := ofMat3 0 s⁻¹ 0 (-s) 0 0 0 0 1
        have hR_alg : ∀ i j : H, AlgOver B0 (R i j) :=
          algOver_ofMat3 (algOver_zero B0) (algOver_inv hs_alg) (algOver_zero B0)
            (algOver_neg hs_alg) (algOver_zero B0) (algOver_zero B0)
            (algOver_zero B0) (algOver_zero B0) (algOver_one B0)
        have hR : det3 R ≠ 0 := by
          have : det3 R = 1 := by simp only [det3, R, ofMat3]; field_simp [hs_ne]; ring
          rw [this]; exact one_ne_zero
        refine InvertibleForm.b1b (matMul3 R G1) (by rw [det3_mul]; exact mul_ne_zero hR hG1)
          (algOver_matMul3 hR_alg hG1_alg) ?_
        rw [show conjB (matMul3 R G1) B0 = conjB R B2 from conjB_mul R G1 B0, castBlock_B1bZ]
        funext i j
        fin_cases i <;> fin_cases j <;>
          simp only [conjB, matMul3, matT3, Fin.sum_univ_three, R, ofMat3,
            hB2_01, hB2_10, show B2 0 2 = 0 from h02, show B2 1 2 = 0 from h12,
            show B2 2 0 = 0 from h20, show B2 2 1 = 0 from h21, show B2 2 2 = 1 from h22,
            show B2 0 0 = 0 from hm00, show B2 1 1 = m11 from rfl, hm01] <;>
          (field_simp [hs_ne]; (try rw [hs]); ring)
    · obtain ⟨s, hs⟩ := exists_sqrt m00
      have hs_ne : s ≠ 0 := fun h0 => hm00 (by rw [← hs, h0]; ring)
      have hs_alg : AlgOver B0 s := algOver_sq hs hm00_alg
      let R : Block K := ofMat3 s⁻¹ 0 0 (-(m01 * s⁻¹)) s 0 0 0 1
      have hR_alg : ∀ i j : H, AlgOver B0 (R i j) :=
        algOver_ofMat3 (algOver_inv hs_alg) (algOver_zero B0) (algOver_zero B0)
          (algOver_neg (algOver_mul hm01_alg (algOver_inv hs_alg))) hs_alg (algOver_zero B0)
          (algOver_zero B0) (algOver_zero B0) (algOver_one B0)
      have hR : det3 R ≠ 0 := by
        have : det3 R = 1 := by simp only [det3, R, ofMat3]; field_simp [hs_ne]; ring
        rw [this]; exact one_ne_zero
      refine InvertibleForm.b1b (matMul3 R G1) (by rw [det3_mul]; exact mul_ne_zero hR hG1)
        (algOver_matMul3 hR_alg hG1_alg) ?_
      have hΔ' : s ^ 2 * m11 - m01 ^ 2 = 0 := by rwa [hs]
      rw [show conjB (matMul3 R G1) B0 = conjB R B2 from conjB_mul R G1 B0, castBlock_B1bZ]
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp only [conjB, matMul3, matT3, Fin.sum_univ_three, R, ofMat3,
          hB2_01, hB2_10, show B2 0 2 = 0 from h02, show B2 1 2 = 0 from h12,
          show B2 2 0 = 0 from h20, show B2 2 1 = 0 from h21, show B2 2 2 = 1 from h22,
          show B2 0 0 = s ^ 2 from hs.symm, show B2 1 1 = m11 from rfl] <;>
        (field_simp [hs_ne]; first | linear_combination | linear_combination hΔ' | linear_combination s * hΔ')
  · obtain ⟨r00, r01, r10, r11, hr00, hr01, hr10, hr11, hdetR2, he00, he01, he11⟩ :=
      classify_2x2_sym hm00_alg hm01_alg hm11_alg hΔ
    let dR := r00 * r11 - r01 * r10
    have hdR_alg : AlgOver B0 dR :=
      algOver_sub (algOver_mul hr00 hr11) (algOver_mul hr01 hr10)
    obtain ⟨sd, hsd⟩ := exists_sqrt dR
    have hsd_ne : sd ≠ 0 := fun h0 => hdetR2 (by change dR = 0; rw [← hsd, h0]; ring)
    have hsd_alg : AlgOver B0 sd := algOver_sq hsd hdR_alg
    let R : Block K := ofMat3 r00 r01 0 r10 r11 0 0 0 sd
    have hR_alg : ∀ i j : H, AlgOver B0 (R i j) :=
      algOver_ofMat3 hr00 hr01 (algOver_zero B0) hr10 hr11 (algOver_zero B0)
        (algOver_zero B0) (algOver_zero B0) hsd_alg
    have hR : det3 R ≠ 0 := by
      have : det3 R = dR * sd := by simp only [det3, R, ofMat3, dR]; ring
      rw [this]; exact mul_ne_zero hdetR2 hsd_ne
    let G := matMul3 R G1
    have hG : det3 G ≠ 0 := by rw [det3_mul]; exact mul_ne_zero hR hG1
    have hconj_eq : conjB R B2 = dR • Blam dR⁻¹ := by
      rw [Blam_eq]
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp only [conjB, matMul3, matT3, Fin.sum_univ_three, R, ofMat3, Pi.smul_apply, smul_eq_mul,
          hB2_01, hB2_10, show B2 0 2 = 0 from h02, show B2 1 2 = 0 from h12,
          show B2 2 0 = 0 from h20, show B2 2 1 = 0 from h21, show B2 2 2 = 1 from h22,
          show B2 0 0 = m00 from rfl, show B2 1 1 = m11 from rfl, dR]
      · rw [mul_inv_cancel₀ hdetR2]; linear_combination he00
      · linear_combination he01
      · ring
      · linear_combination he01
      · rw [mul_inv_cancel₀ hdetR2]; linear_combination he11
      · ring
      · ring
      · ring
      · linear_combination hsd
    have hlam_ne : (dR⁻¹) ^ 2 + 1 ≠ 0 := by
      have hd_lhs : det3 (conjB R B2) = (det3 R) ^ 2 * det3 B2 := det3_conjB R B2
      have hd_rhs : det3 (dR • Blam dR⁻¹) = dR ^ 3 * ((dR⁻¹) ^ 2 + 1) := by
        rw [Blam_eq]; simp only [det3, Pi.smul_apply, smul_eq_mul, ofMat3]; ring
      rw [hconj_eq, hd_rhs] at hd_lhs
      intro hz
      rw [hz, mul_zero] at hd_lhs
      have hne : (det3 R) ^ 2 * det3 B2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hR) (by rw [hdetB2]; exact hdetB2_ne)
      exact hne hd_lhs.symm
    refine InvertibleForm.blam G dR dR⁻¹ hG hdetR2 hlam_ne (algOver_matMul3 hR_alg hG1_alg)
      hdR_alg (algOver_inv hdR_alg) ?_
    exact (conjB_mul R G1 B0).trans hconj_eq

lemma classify_invertible [IsAlgClosed K] {B0 : Block K}
    (hdet : det3 B0 ≠ 0) (hax : ∃ i, axial B0 i ≠ 0) :
    InvertibleForm B0 := by
  let S : Block K := fun i j => (B0 i j + B0 j i) / 2
  let A : Block K := fun i j => (B0 i j - B0 j i) / 2
  let u : H → K := axial B0
  have hS_alg (i j : H) : AlgOver B0 (S i j) :=
    algOver_div (algOver_add (algOver_entry B0 i j) (algOver_entry B0 j i)) (algOver_nat B0 2)
  have hu_alg (i : H) : AlgOver B0 (u i) :=
    algOver_sub (algOver_entry B0 _ _) (algOver_entry B0 _ _)
  have hAu (i : H) : ∑ j : H, A i j * u j = 0 := by
    fin_cases i <;> simp [A, u, axial, Fin.sum_univ_three, nxt, prv] <;> ring
  have hBA (i j : H) : B0 i j = S i j + A i j := by simp only [S, A]; ring
  have hS_sym (i j : H) : S i j = S j i := by simp only [S]; ring
  have hA_skew (i j : H) : A i j = -A j i := by simp only [A]; ring
  let Su : H → K := fun i => ∑ j : H, S i j * u j
  have hSu_alg (i : H) : AlgOver B0 (Su i) :=
    algOver_sum Finset.univ fun j _ => algOver_mul (hS_alg i j) (hu_alg j)
  have hBu_eq (i : H) : ∑ j : H, B0 i j * u j = Su i := by
    simp only [hBA, add_mul, Finset.sum_add_distrib, hAu, add_zero, Su]
  have huB_eq (j : H) : ∑ i : H, u i * B0 i j = Su j := by
    have h1 : ∑ i : H, u i * A i j = 0 := by
      have : ∑ i : H, u i * A i j = -(∑ i : H, A j i * u i) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [hA_skew j i]; ring
      rw [this, hAu j, neg_zero]
    simp only [hBA, mul_add, Finset.sum_add_distrib, h1, add_zero, Su]
    exact Finset.sum_congr rfl fun i _ => by rw [hS_sym i j, mul_comm]
  have hSu_ne : ∃ k0 : H, Su k0 ≠ 0 := by
    by_contra! h0
    -- Then `B0 * u = 0`, contradicting `det3 B0 ≠ 0` and `u ≠ 0`!
    obtain ⟨i0, hi0⟩ := hax
    have h1 : ∑ k : H, adj3 B0 i0 k * ∑ j : H, B0 k j * u j = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hBu_eq k, h0 k, mul_zero]
    have h2 : ∑ k : H, adj3 B0 i0 k * ∑ j : H, B0 k j * u j = det3 B0 * u i0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      have h3 (j : H) : ∑ k : H, adj3 B0 i0 k * (B0 k j * u j) =
          matMul3 (adj3 B0) B0 i0 j * u j := by
        simp only [matMul3, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
      simp_rw [h3, adj3_mul]
      simp
    rw [h2] at h1
    exact mul_ne_zero hdet hi0 h1
  let q : K := ∑ i : H, u i * Su i
  have hq_alg : AlgOver B0 q :=
    algOver_sum Finset.univ fun i _ => algOver_mul (hu_alg i) (hSu_alg i)
  by_cases hq : q = 0
  · -- Branch `q = 0`: reduce to `B2b`!
    obtain ⟨k0, hk0⟩ := hSu_ne
    let w0 : H → K := fun i => if i = k0 then (Su k0)⁻¹ else 0
    have hw0_alg (i : H) : AlgOver B0 (w0 i) := by
      dsimp only [w0]; split_ifs; exact algOver_inv (hSu_alg k0); exact algOver_zero B0
    have hSu_w0 : ∑ i : H, Su i * w0 i = 1 := by
      simp [w0, mul_inv_cancel₀ hk0]
    let c0 : K := (∑ i : H, ∑ j : H, w0 i * S i j * w0 j) / 2
    have hc0_alg : AlgOver B0 c0 :=
      algOver_div (algOver_sum Finset.univ fun i _ => algOver_sum Finset.univ fun j _ =>
        algOver_mul (algOver_mul (hw0_alg i) (hS_alg i j)) (hw0_alg j)) (algOver_nat B0 2)
    let w : H → K := fun i => w0 i - c0 * u i
    have hw_alg (i : H) : AlgOver B0 (w i) :=
      algOver_sub (hw0_alg i) (algOver_mul hc0_alg (hu_alg i))
    let Sw : H → K := fun i => ∑ j : H, S i j * w j
    have hSw_alg (i : H) : AlgOver B0 (Sw i) :=
      algOver_sum Finset.univ fun j _ => algOver_mul (hS_alg i j) (hw_alg j)
    have huSw : ∑ i : H, u i * Sw i = 1 := by
      have h1 : ∑ i : H, u i * Sw i = ∑ j : H, Su j * w j := by
        simp only [Sw, Su, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hS_sym i j]; ring
      rw [h1]
      have h2 : ∑ j : H, Su j * (w0 j - c0 * u j) = (∑ j : H, Su j * w0 j) - c0 * q := by
        simp only [mul_sub, Finset.sum_sub_distrib, q, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ => by ring
      change ∑ j : H, Su j * (w0 j - c0 * u j) = 1
      rw [h2, hSu_w0, hq, mul_zero, sub_zero]
    have hwSw : ∑ i : H, w i * Sw i = 0 := by
      have h1 : ∑ i : H, w i * Sw i = (∑ i : H, ∑ j : H, w0 i * S i j * w0 j) -
          2 * c0 * (∑ j : H, Su j * w0 j) + c0 ^ 2 * q := by
        simp only [w, Sw, Su, q, Fin.sum_univ_three, hS_sym 1 0, hS_sym 2 0, hS_sym 2 1]
        ring
      rw [h1, hSu_w0, hq]; simp only [c0]; ring
    let v : H → K := cross3 Su Sw
    have hv_alg (i : H) : AlgOver B0 (v i) :=
      algOver_sub (algOver_mul (hSu_alg _) (hSw_alg _)) (algOver_mul (hSu_alg _) (hSw_alg _))
    have hvSu : ∑ i : H, v i * Su i = 0 := by
      simp only [v, cross3, Fin.sum_univ_three, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2]; ring
    have hvSw : ∑ i : H, v i * Sw i = 0 := by
      simp only [v, cross3, Fin.sum_univ_three, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2]; ring
    let G0 : Block K := ofRows v w u
    have hG0_alg (i j : H) : AlgOver B0 (G0 i j) := algOver_ofRows hv_alg hw_alg hu_alg i j
    have hG0 : det3 G0 ≠ 0 := by
      have hdet1 : det3 G0 = (∑ i : H, Su i * w i) * (∑ i : H, Sw i * u i) -
          (∑ i : H, Su i * u i) * (∑ i : H, Sw i * w i) := by
        simp only [G0, det3, ofRows, v, cross3, Fin.sum_univ_three,
          nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2]
        ring
      have hSuw : ∑ i : H, Su i * w i = 1 := by
        have : ∑ i : H, Su i * w i = ∑ i : H, u i * Sw i := by
          simp only [Su, Sw, Fin.sum_univ_three, hS_sym 1 0, hS_sym 2 0, hS_sym 2 1]; ring
        rw [this, huSw]
      have hSwu : ∑ i : H, Sw i * u i = 1 := by
        simpa only [mul_comm] using huSw
      have hSuu : ∑ i : H, Su i * u i = 0 := by simpa only [mul_comm] using hq
      rw [hdet1, hSuw, hSwu, hSuu]; norm_num
    let B1 := conjB G0 B0
    have hB1_alg (i j : H) : AlgOver B0 (B1 i j) := algOver_conjB hG0_alg (algOver_entry B0) i j
    have hB1_entry (r1 r2 : H → K) :
        (∑ k : H, (∑ l : H, r1 l * B0 l k) * r2 k) =
        (∑ l : H, r1 l * ∑ k : H, S l k * r2 k) + ∑ l : H, ∑ k : H, r1 l * A l k * r2 k := by
      simp only [hBA, Fin.sum_univ_three]; ring
    have hB1_02 : B1 0 2 = 0 := by
      have h1 : B1 0 2 = ∑ l : H, v l * ∑ k : H, B0 l k * u k := by
        simp only [B1, conjB, matMul3, matT3, G0, ofRows, Fin.sum_univ_three]; ring
      rw [h1]; simp_rw [hBu_eq]; exact hvSu
    have hB1_20 : B1 2 0 = 0 := by
      have h1 : B1 2 0 = ∑ k : H, (∑ l : H, u l * B0 l k) * v k := rfl
      rw [h1]; simp_rw [huB_eq]; simpa only [mul_comm] using hvSu
    have hB1_12 : B1 1 2 = 1 := by
      have h1 : B1 1 2 = ∑ l : H, w l * ∑ k : H, B0 l k * u k := by
        simp only [B1, conjB, matMul3, matT3, G0, ofRows, Fin.sum_univ_three]; ring
      rw [h1]; simp_rw [hBu_eq]
      have : ∑ l : H, w l * Su l = ∑ i : H, u i * Sw i := by
        simp only [Su, Sw, Fin.sum_univ_three, hS_sym 1 0, hS_sym 2 0, hS_sym 2 1]; ring
      rw [this, huSw]
    have hB1_21 : B1 2 1 = 1 := by
      have h1 : B1 2 1 = ∑ k : H, (∑ l : H, u l * B0 l k) * w k := rfl
      rw [h1]; simp_rw [huB_eq]
      have : ∑ k : H, Su k * w k = ∑ i : H, u i * Sw i := by
        simp only [Su, Sw, Fin.sum_univ_three, hS_sym 1 0, hS_sym 2 0, hS_sym 2 1]; ring
      rw [this, huSw]
    have hB1_22 : B1 2 2 = 0 := by
      have h1 : B1 2 2 = ∑ k : H, (∑ l : H, u l * B0 l k) * u k := rfl
      rw [h1]; simp_rw [huB_eq]; simpa only [mul_comm] using hq
    have hB1_11 : B1 1 1 = 0 := by
      change ∑ k : H, (∑ l : H, w l * B0 l k) * w k = 0
      rw [hB1_entry]
      have hskew : ∑ l : H, ∑ k : H, w l * A l k * w k = 0 := by
        simp only [Fin.sum_univ_three, A]; ring
      rw [hskew, add_zero]; exact hwSw
    have hB1_01_10 : B1 0 1 + B1 1 0 = 0 := by
      have h01 : B1 0 1 = (∑ l : H, v l * Sw l) + ∑ l : H, ∑ k : H, v l * A l k * w k := hB1_entry v w
      have h10 : B1 1 0 = (∑ l : H, w l * ∑ k : H, S l k * v k) + ∑ l : H, ∑ k : H, w l * A l k * v k := hB1_entry w v
      have hvS : ∑ l : H, w l * ∑ k : H, S l k * v k = 0 := by
        have : ∑ l : H, w l * ∑ k : H, S l k * v k = ∑ k : H, v k * Sw k := by
          simp only [Sw, Fin.sum_univ_three, hS_sym 1 0, hS_sym 2 0, hS_sym 2 1]; ring
        rw [this, hvSw]
      rw [h01, h10, hvSw, hvS, zero_add, zero_add]
      simp only [Fin.sum_univ_three, A]; ring
    let c := B1 0 0; let a := B1 0 1
    have hB1_10 : B1 1 0 = -a := eq_neg_of_add_eq_zero_right hB1_01_10
    have hc_ne : c ≠ 0 := by
      have hd1 : det3 B1 = -c := by
        simp only [det3, hB1_02, hB1_20, hB1_12, hB1_21, hB1_22, hB1_11, hB1_10, c, a]; ring
      intro hc0
      have hd0 : det3 B1 = 0 := by rw [hd1, hc0, neg_zero]
      rw [det3_conjB] at hd0
      exact mul_ne_zero (pow_ne_zero 2 hG0) hdet hd0
    have ha_ne : a ≠ 0 := by
      intro ha0
      have hax1 (i : H) : axial B1 i = 0 := by
        fin_cases i <;>
          simp [axial, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2,
            hB1_02, hB1_20, hB1_12, hB1_21, hB1_10, a, ha0]
      obtain ⟨i0, hi0⟩ := hax
      have h0 : ∑ i : H, G0 i i0 * axial B1 i = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hax1 i, mul_zero]
      have hsum : ∑ i : H, G0 i i0 * axial B1 i = det3 G0 * axial B0 i0 := by
        simp_rw [B1, axial_conjB, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hr (r : H) : ∑ i : H, G0 i i0 * (cof3 G0 i r * axial B0 r) =
            matMul3 (matT3 G0) (cof3 G0) i0 r * axial B0 r := by
          simp only [matMul3, matT3, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        simp_rw [hr, matT3_mul_cof3]
        simp
      rw [hsum] at h0
      exact mul_ne_zero hG0 hi0 h0
    obtain ⟨s, hs⟩ := exists_sqrt c
    have hs_ne : s ≠ 0 := fun h0 => hc_ne (by rw [← hs, h0]; ring)
    have hs_alg : AlgOver B0 s := algOver_sq hs (hB1_alg 0 0)
    let D : Block K := ofMat3 s⁻¹ 0 0 0 (s * a⁻¹) 0 0 0 (a * s⁻¹)
    have hD_alg : ∀ i j : H, AlgOver B0 (D i j) :=
      algOver_ofMat3 (algOver_inv hs_alg) (algOver_zero B0) (algOver_zero B0)
        (algOver_zero B0) (algOver_mul hs_alg (algOver_inv (hB1_alg 0 1))) (algOver_zero B0)
        (algOver_zero B0) (algOver_zero B0) (algOver_mul (hB1_alg 0 1) (algOver_inv hs_alg))
    have hD : det3 D ≠ 0 := by
      have hd : det3 D = s⁻¹ := by simp only [det3, D, ofMat3]; field_simp [hs_ne, ha_ne]; ring
      rw [hd]; exact inv_ne_zero hs_ne
    refine InvertibleForm.b2b (matMul3 D G0) (by rw [det3_mul]; exact mul_ne_zero hD hG0)
      (algOver_matMul3 hD_alg hG0_alg) ?_
    rw [show conjB (matMul3 D G0) B0 = conjB D B1 from conjB_mul D G0 B0, castBlock_B2bZ]
    have hfin (x : H) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
    funext i j
    rcases hfin i with rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl <;>
      simp only [D, conjB_diag, diag3, ofMat3,
        show B1 0 2 = 0 from hB1_02, show B1 2 0 = 0 from hB1_20,
        show B1 1 2 = 1 from hB1_12, show B1 2 1 = 1 from hB1_21,
        show B1 2 2 = 0 from hB1_22, show B1 1 1 = 0 from hB1_11,
        show B1 1 0 = -a from hB1_10, show B1 0 0 = c from rfl, show B1 0 1 = a from rfl] <;>
      field_simp [hs_ne, ha_ne] <;> rw [hs] <;> ring
  · -- Branch `q ≠ 0`: orthogonal basis `[e0, e1, u]` gives block `[[M + a J, 0], [0, q]]`!
    obtain ⟨k0, hk0⟩ := hSu_ne
    let e0 : H → K := fun i => Su (nxt k0) * Mixed.unit k0 i - Su k0 * Mixed.unit (nxt k0) i
    let e1 : H → K := fun i => Su (prv k0) * Mixed.unit k0 i - Su k0 * Mixed.unit (prv k0) i
    have he0_alg (i : H) : AlgOver B0 (e0 i) :=
      algOver_sub (algOver_mul (hSu_alg _) (algOver_unit B0 k0 i))
        (algOver_mul (hSu_alg _) (algOver_unit B0 (nxt k0) i))
    have he1_alg (i : H) : AlgOver B0 (e1 i) :=
      algOver_sub (algOver_mul (hSu_alg _) (algOver_unit B0 k0 i))
        (algOver_mul (hSu_alg _) (algOver_unit B0 (prv k0) i))
    have he0Su : ∑ i : H, e0 i * Su i = 0 := by
      fin_cases k0 <;>
        simp [e0, Fin.sum_univ_three, Mixed.unit, nxt_0, nxt_1, nxt_2] <;> ring
    have he1Su : ∑ i : H, e1 i * Su i = 0 := by
      fin_cases k0 <;>
        simp [e1, Fin.sum_univ_three, Mixed.unit, prv_0, prv_1, prv_2] <;> ring
    let G0 : Block K := ofRows e0 e1 u
    have hG0_alg (i j : H) : AlgOver B0 (G0 i j) := algOver_ofRows he0_alg he1_alg hu_alg i j
    have hG0 : det3 G0 ≠ 0 := by
      have hd0 : det3 G0 = Su k0 * q := by
        fin_cases k0 <;>
          simp [G0, det3, ofRows, e0, e1, q, Fin.sum_univ_three, Mixed.unit,
            nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2] <;> ring
      rw [hd0]; exact mul_ne_zero hk0 hq
    let B1 := conjB G0 B0
    have hB1_alg (i j : H) : AlgOver B0 (B1 i j) := algOver_conjB hG0_alg (algOver_entry B0) i j
    have hB1_02 : B1 0 2 = 0 := by
      have h1 : B1 0 2 = ∑ l : H, e0 l * ∑ k : H, B0 l k * u k := by
        simp only [B1, conjB, matMul3, matT3, G0, ofRows, Fin.sum_univ_three]; ring
      rw [h1]; simp_rw [hBu_eq]; exact he0Su
    have hB1_12 : B1 1 2 = 0 := by
      have h1 : B1 1 2 = ∑ l : H, e1 l * ∑ k : H, B0 l k * u k := by
        simp only [B1, conjB, matMul3, matT3, G0, ofRows, Fin.sum_univ_three]; ring
      rw [h1]; simp_rw [hBu_eq]; exact he1Su
    have hB1_20 : B1 2 0 = 0 := by
      have h1 : B1 2 0 = ∑ k : H, (∑ l : H, u l * B0 l k) * e0 k := rfl
      rw [h1]; simp_rw [huB_eq]; simpa only [mul_comm] using he0Su
    have hB1_21 : B1 2 1 = 0 := by
      have h1 : B1 2 1 = ∑ k : H, (∑ l : H, u l * B0 l k) * e1 k := rfl
      rw [h1]; simp_rw [huB_eq]; simpa only [mul_comm] using he1Su
    have hB1_22 : B1 2 2 = q := by
      have h1 : B1 2 2 = ∑ k : H, (∑ l : H, u l * B0 l k) * u k := rfl
      rw [h1]; simp_rw [huB_eq]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    let a : K := (B1 0 1 - B1 1 0) / 2
    have ha_alg : AlgOver B0 a :=
      algOver_div (algOver_sub (hB1_alg 0 1) (hB1_alg 1 0)) (algOver_nat B0 2)
    have ha_ne : a ≠ 0 := by
      intro ha0
      have hax1 (i : H) : axial B1 i = 0 := by
        fin_cases i <;>
          simp [axial, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2, hB1_02, hB1_12, hB1_20, hB1_21]
        have : B1 0 1 - B1 1 0 = 0 := by
          have := congrArg (· * (2 : K)) ha0; simp only [a] at this; field_simp at this; simpa using this
        linear_combination -this
      obtain ⟨i0, hi0⟩ := hax
      have h0 : ∑ i : H, G0 i i0 * axial B1 i = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hax1 i, mul_zero]
      have hsum : ∑ i : H, G0 i i0 * axial B1 i = det3 G0 * axial B0 i0 := by
        simp_rw [B1, axial_conjB, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hr (r : H) : ∑ i : H, G0 i i0 * (cof3 G0 i r * axial B0 r) =
            matMul3 (matT3 G0) (cof3 G0) i0 r * axial B0 r := by
          simp only [matMul3, matT3, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        simp_rw [hr, matT3_mul_cof3]; simp
      rw [hsum] at h0
      exact mul_ne_zero hG0 hi0 h0
    -- Scale row 1 by `a⁻¹` and row 2 by `sq⁻¹` (`sq² = q`) to get `B2 = [[M + J, 0], [0, 1]]`!
    obtain ⟨sq, hsq⟩ := exists_sqrt q
    have hsq_ne : sq ≠ 0 := fun h0 => hq (by rw [← hsq, h0]; ring)
    have hsq_alg : AlgOver B0 sq := algOver_sq hsq hq_alg
    let D1 : Block K := ofMat3 1 0 0 0 a⁻¹ 0 0 0 sq⁻¹
    have hD1_alg : ∀ i j : H, AlgOver B0 (D1 i j) :=
      algOver_ofMat3 (algOver_one B0) (algOver_zero B0) (algOver_zero B0)
        (algOver_zero B0) (algOver_inv ha_alg) (algOver_zero B0)
        (algOver_zero B0) (algOver_zero B0) (algOver_inv hsq_alg)
    have hD1 : det3 D1 ≠ 0 := by
      have : det3 D1 = a⁻¹ * sq⁻¹ := by simp only [det3, D1, ofMat3]; ring
      rw [this]; exact mul_ne_zero (inv_ne_zero ha_ne) (inv_ne_zero hsq_ne)
    let G1 := matMul3 D1 G0
    have hG1 : det3 G1 ≠ 0 := by rw [det3_mul]; exact mul_ne_zero hD1 hG0
    have hG1_alg (i j : H) : AlgOver B0 (G1 i j) := algOver_matMul3 hD1_alg hG0_alg i j
    have hB2_eq : conjB G1 B0 = conjB D1 B1 := conjB_mul D1 G0 B0
    refine classify_invertible_2x2 hG1 hG1_alg hdet ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hB2_eq]; simp only [D1, conjB_diag, diag3]
      have ha2 : B1 0 1 - B1 1 0 = 2 * a := by simp only [a]; ring
      field_simp [ha_ne]; linear_combination ha2
    · rw [hB2_eq]; simp only [D1, conjB_diag, diag3, hB1_02]; ring
    · rw [hB2_eq]; simp only [D1, conjB_diag, diag3, hB1_12]; ring
    · rw [hB2_eq]; simp only [D1, conjB_diag, diag3, hB1_20]; ring
    · rw [hB2_eq]; simp only [D1, conjB_diag, diag3, hB1_21]; ring
    · rw [hB2_eq]; simp only [D1, conjB_diag, diag3, hB1_22]
      field_simp [hsq_ne]; rw [hsq]

end Classification

/-! ### 3. Closing All Six Subcases and `no_stationary_ten_fifty_six` -/

section Traceless

variable {K : Type} [Field K]

lemma traceless_E02 : traceless (castBlock (K := K) E02Z) := by simp [traceless, castBlock, E02Z]
lemma traceless_E12 : traceless (castBlock (K := K) E12Z) := by simp [traceless, castBlock, E12Z]
lemma traceless_E20 : traceless (castBlock (K := K) E20Z) := by simp [traceless, castBlock, E20Z]
lemma traceless_E10 : traceless (castBlock (K := K) E10Z) := by simp [traceless, castBlock, E10Z]
lemma traceless_H01 : traceless (castBlock (K := K) H01Z) := by simp [traceless, castBlock, H01Z]
lemma traceless_H12 : traceless (castBlock (K := K) H12Z) := by simp [traceless, castBlock, H12Z]
lemma traceless_zero : traceless (0 : Block K) := by simp [traceless]

end Traceless

section SixSubcases

variable {K : Type} [Field K] [CharZero K]

/-- Subcase 1 (`axial B0 = 0`): ruled out directly by 3 skew `B`-variations. -/
theorem exclude_subcase1 {B0 T0 : Block K} (hM : CanMove3 B0 T0)
    (hax : ∀ i : H, axial B0 i = 0) : False := by
  let S0 : Block K := ofMat3 0 0 0 0 0 1 0 (-1) 0
  let S1 : Block K := ofMat3 0 0 (-1) 0 0 0 1 0 0
  let S2 : Block K := ofMat3 0 1 0 (-1) 0 0 0 0 0
  obtain ⟨δ, x, y, z, hnz, hB, _⟩ := hM S0 S1 S2 0 0 0 traceless_zero traceless_zero traceless_zero
  have hd (i : H) : δ (axial B0 i) = axial (x • S0 + y • S1 + z • S2) i := by
    simp only [axial, map_sub, hB, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h0 := hd 0; rw [hax 0, map_zero] at h0
  have h1 := hd 1; rw [hax 1, map_zero] at h1
  have h2 := hd 2; rw [hax 2, map_zero] at h2
  simp only [axial, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, S0, S1, S2, ofMat3] at h0 h1 h2
  have hx : x = 0 := by
    have : (2 : K) * x = 0 := by linear_combination h0
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hy : y = 0 := by
    have : (2 : K) * y = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hz : z = 0 := by
    have : (2 : K) * z = 0 := by linear_combination h2
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  exact hnz.elim (fun h => h hx) (fun h => h.elim (fun h => h hy) (fun h => h hz))

/-- Subcase 3 (`cof3 B0 = 0 ∧ axial B0 ≠ 0`): ruled out directly via `dcof3`. -/
theorem exclude_subcase3 {B0 T0 : Block K} (hM : CanMove3 B0 T0)
    (hcof : cof3 B0 = 0) (hax : ∃ i, axial B0 i ≠ 0) : False := by
  obtain ⟨G, hG, hBG⟩ := classify_rank1 hcof hax
  let B1 := unconjB G (castBlock E10Z)
  let B2 := unconjB G (castBlock E12Z)
  let B3 := unconjB G (castBlock E20Z)
  obtain ⟨δ, x, y, z, hnz, hB, _⟩ := hM B1 B2 B3 0 0 0 traceless_zero traceless_zero traceless_zero
  have hdcof0 : dcof3 B0 (fun i j => δ (B0 i j)) = 0 := by
    funext i j
    have h := congrArg δ (congrFun (congrFun hcof i) j)
    rw [deriv_cof3, Pi.zero_apply, Pi.zero_apply, map_zero] at h
    exact h
  have hM_eq : conjB G (fun i j => δ (B0 i j)) =
      x • castBlock (K := K) E10Z + y • castBlock (K := K) E12Z + z • castBlock (K := K) E20Z := by
    have hf : (fun i j => δ (B0 i j)) = x • B1 + y • B2 + z • B3 :=
      funext fun i => funext fun j => hB i j
    rw [hf, conjB_add, conjB_add, conjB_smul, conjB_smul, conjB_smul,
      conjB_unconjB hG, conjB_unconjB hG, conjB_unconjB hG]
  have hd_conj : dcof3 E01K (x • castBlock (K := K) E10Z + y • castBlock (K := K) E12Z +
      z • castBlock (K := K) E20Z) = 0 := by
    rw [← hBG, ← hM_eq, dcof3_conjB, hdcof0]
    funext i j; simp [conjB, matMul3]
  have hE01 : (E01K : Block K) = ofMat3 0 1 0 0 0 0 0 0 0 := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [E01K, ofMat3]
  have hx : x = 0 := by
    have h := congrFun (congrFun hd_conj 2) 2
    simp only [dcof3, hE01, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      castBlock_E10Z, castBlock_E12Z, castBlock_E20Z, ofMat3,
      nxt_2, prv_2, Pi.zero_apply] at h
    linear_combination -h
  have hy : y = 0 := by
    have h := congrFun (congrFun hd_conj 2) 0
    simp only [dcof3, hE01, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      castBlock_E10Z, castBlock_E12Z, castBlock_E20Z, ofMat3,
      nxt_0, nxt_2, prv_0, prv_2, Pi.zero_apply] at h
    linear_combination h
  have hz : z = 0 := by
    have h := congrFun (congrFun hd_conj 1) 2
    simp only [dcof3, hE01, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      castBlock_E10Z, castBlock_E12Z, castBlock_E20Z, ofMat3,
      nxt_1, nxt_2, prv_1, prv_2, Pi.zero_apply] at h
    linear_combination h
  exact hnz.elim (fun h => h hx) (fun h => h.elim (fun h => h hy) (fun h => h hz))

/-- Subcase 4a (`det3 B0 = 0 ∧ cof3 B0 ≠ 0 ∧ cof3 B0 = matT3 (cof3 B0)`): ruled out via `ddet3` and `dcof3`. -/
theorem exclude_subcase4a {B0 T0 : Block K} (hM : CanMove3 B0 T0)
    (hdet : det3 B0 = 0) (hcof : cof3 B0 ≠ 0) (hsym : cof3 B0 = matT3 (cof3 B0)) : False := by
  obtain ⟨G, hG, hcol2, hrow2, hΔ⟩ := classify_4a hdet hcof hsym
  let E22K : Block K := ofMat3 0 0 0 0 0 0 0 0 1
  let B1 := unconjB G E22K
  let B2 := unconjB G (castBlock E02Z)
  let B3 := unconjB G (castBlock E12Z)
  obtain ⟨δ, x, y, z, hnz, hB, _⟩ := hM B1 B2 B3 0 0 0 traceless_zero traceless_zero traceless_zero
  let Bt := conjB G B0
  let Mt := x • E22K + y • castBlock (K := K) E02Z + z • castBlock (K := K) E12Z
  have hM_eq : conjB G (fun i j => δ (B0 i j)) = Mt := by
    have hf : (fun i j => δ (B0 i j)) = x • B1 + y • B2 + z • B3 :=
      funext fun i => funext fun j => hB i j
    rw [hf, conjB_add, conjB_add, conjB_smul, conjB_smul, conjB_smul,
      conjB_unconjB hG, conjB_unconjB hG, conjB_unconjB hG]
  have hddet0 : ddet3 Bt Mt = 0 := by
    have h0 := congrArg δ hdet
    rw [deriv_det3, map_zero] at h0
    rw [← hM_eq, ddet3_conjB, h0, mul_zero]
  have hx : x = 0 := by
    have h : ddet3 Bt Mt = cof3 Bt 2 2 * x := by
      simp only [ddet3, Mt, E22K, castBlock_E02Z, castBlock_E12Z, ofMat3,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, cof3,
        nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2, Fin.sum_univ_three,
        show ∀ i, Bt i 2 = 0 from hcol2, show ∀ j, Bt 2 j = 0 from hrow2]
      ring
    rw [h] at hddet0
    exact (mul_eq_zero.mp hddet0).resolve_left hΔ
  have hdcof_sym : dcof3 Bt Mt = matT3 (dcof3 Bt Mt) := by
    have h0 : dcof3 B0 (fun i j => δ (B0 i j)) = matT3 (dcof3 B0 (fun i j => δ (B0 i j))) := by
      funext i j
      have h := congrArg δ (congrFun (congrFun hsym i) j)
      simpa only [matT3, deriv_cof3] using h
    rw [← hM_eq, dcof3_conjB]
    have hT (A X : Block K) : matT3 (conjB A X) = conjB A (matT3 X) := by
      unfold conjB
      rw [matT3_matMul3, matT3_matMul3, show matT3 (matT3 A) = A from rfl, matMul3_assoc]
    rw [hT, ← h0]
  have h20 : dcof3 Bt Mt 2 0 = dcof3 Bt Mt 0 2 := congrFun (congrFun hdcof_sym 2) 0
  have h21 : dcof3 Bt Mt 2 1 = dcof3 Bt Mt 1 2 := congrFun (congrFun hdcof_sym 2) 1
  simp only [dcof3, Mt, hx, zero_smul, zero_add, castBlock_E02Z, castBlock_E12Z, ofMat3,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2,
    show ∀ i, Bt i 2 = 0 from hcol2, show ∀ j, Bt 2 j = 0 from hrow2] at h20 h21
  have hΔ_eq : cof3 Bt 2 2 = Bt 0 0 * Bt 1 1 - Bt 0 1 * Bt 1 0 := by
    simp only [cof3, nxt_2, prv_2]
  have hy : y = 0 := by
    have h : cof3 Bt 2 2 * y = 0 := by rw [hΔ_eq]; linear_combination -Bt 0 0 * h20 - Bt 0 1 * h21
    exact (mul_eq_zero.mp h).resolve_left hΔ
  have hz : z = 0 := by
    have h : cof3 Bt 2 2 * z = 0 := by rw [hΔ_eq]; linear_combination -Bt 1 0 * h20 - Bt 1 1 * h21
    exact (mul_eq_zero.mp h).resolve_left hΔ
  exact hnz.elim (fun h => h hx) (fun h => h.elim (fun h => h hy) (fun h => h hz))

/-- Subcase 4b (`det3 B0 = 0 ∧ cof3 B0 ≠ 0 ∧ cof3 B0 ≠ matT3 (cof3 B0) ∧ trBtAdj B0 ≠ 0`):
differentiating `det3 = 0` kills `x = 0`, then `fixedB_pole_limit` + `hidden_Brk2_zero` closes it. -/
theorem exclude_subcase4b {B0 T0 : Block K} {v : State K} (hM : CanMove3 B0 T0)
    (hdet : det3 B0 = 0) (hcof : cof3 B0 ≠ 0) (hnsym : cof3 B0 ≠ matT3 (cof3 B0))
    (htr : trBtAdj B0 ≠ 0) (hv : v ≠ 0) (hh : Hidden B0 T0 v) : False := by
  obtain ⟨G, γ', hG, hγ', hG_alg, hγ'_alg, hBG⟩ := classify_4b hdet hcof hnsym htr
  let B1 := unconjB G (castBlock E20Z)
  let T2 := unconjT G (castBlock E10Z)
  let T3 := unconjT G (castBlock H12Z)
  obtain ⟨δ, x, y, z, hnz, hB, hT⟩ := hM B1 0 0 0 T2 T3 traceless_zero
    (traceless_unconjT hG traceless_E10) (traceless_unconjT hG traceless_H12)
  -- Differentiate `det3 B0 = 0` to kill `x = 0`.
  have hx : x = 0 := by
    have h0 := congrArg δ hdet
    rw [deriv_det3, map_zero] at h0
    have hM_eq : conjB G (fun i j => δ (B0 i j)) = x • castBlock (K := K) E20Z := by
      have hf : (fun i j => δ (B0 i j)) = x • B1 := by
        funext i j; simp [hB i j]
      rw [hf, conjB_smul, conjB_unconjB hG]
    have hdd : ddet3 (γ' • castBlock (K := K) Brk2Z) (x • castBlock (K := K) E20Z) = 0 := by
      rw [← hBG, ← hM_eq, ddet3_conjB, h0, mul_zero]
    have hval : ddet3 (γ' • castBlock (K := K) Brk2Z) (x • castBlock (K := K) E20Z) = -(γ' ^ 2 * x) := by
      simp only [ddet3, cof3, Pi.smul_apply, smul_eq_mul, castBlock_Brk2Z, castBlock_E20Z, ofMat3,
        nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2, Fin.sum_univ_three]
      ring
    rw [hval] at hdd
    exact (mul_eq_zero.mp (neg_eq_zero.mp hdd)).resolve_left (pow_ne_zero 2 hγ')
  have hB0_const (i j : H) : δ (B0 i j) = 0 := by simp [hB i j, hx]
  have hG_const (i j : H) : δ (G i j) = 0 := hG_alg i j δ hB0_const
  have hγ'_const : δ γ' = 0 := hγ'_alg δ hB0_const
  have hyz : y ≠ 0 ∨ z ≠ 0 := by simpa [hx] using hnz
  -- Conjugate & scale to `Hidden (castBlock Brk2Z) Ttilde vtilde`.
  let Ttilde : Block K := γ'⁻¹ • conjT G T0
  let vtilde : State K := conjState G v
  have hh_tilde : Hidden (castBlock Brk2Z) Ttilde vtilde := by
    have h1 : Hidden (γ' • castBlock Brk2Z) (conjT G T0) vtilde := by
      rw [← hBG]; exact Hidden_conj G B0 T0 hh
    have h2 := Hidden_scale_BT γ'⁻¹ h1
    have hB_eq : γ'⁻¹ • (γ' • castBlock (K := K) Brk2Z) = castBlock Brk2Z := by
      funext i j; simp [inv_mul_cancel_left₀ hγ']
    rwa [hB_eq] at h2
  have hTtilde (i j : H) : δ (Ttilde i j) =
      ∑ m : Fin 2, (![γ'⁻¹ * y, γ'⁻¹ * z] m) * castBlock (CsRk2 m) i j := by
    have hd_conj : δ (conjT G T0 i j) =
        (y • castBlock (K := K) E10Z + z • castBlock (K := K) H12Z) i j := by
      rw [deriv_conjT_const δ hG_const]
      have hf : (fun a b => δ (T0 a b)) = y • T2 + z • T3 := by
        funext a b; simp [hT a b]
      rw [hf, conjT_add, conjT_smul, conjT_smul, conjT_unconjT hG, conjT_unconjT hG]
    simp [Ttilde, Derivation.leibniz, deriv_inv_eq_zero hγ'_const,
      hd_conj, Fin.sum_univ_two, CsRk2]
    ring
  have hent (m : Fin 2) :
      δ (Ttilde ((![((1 : H), (0 : H)), ((1 : H), (1 : H))] m).1)
                ((![((1 : H), (0 : H)), ((1 : H), (1 : H))] m).2)) =
      ![γ'⁻¹ * y, γ'⁻¹ * z] m := by
    fin_cases m <;> simp [hTtilde, Fin.sum_univ_two, CsRk2, castBlock, E10Z, H12Z]
  have hc_ne : ∃ m : Fin 2, ![γ'⁻¹ * y, γ'⁻¹ * z] m ≠ 0 := by
    rcases hyz with hy | hz
    · exact ⟨0, mul_ne_zero (inv_ne_zero hγ') hy⟩
    · exact ⟨1, mul_ne_zero (inv_ne_zero hγ') hz⟩
  obtain ⟨V, hV, _, cbar, wbar, hcbar, hwbar, _, hh_bar⟩ :=
    fixedB_pole_limit (Cs := CsRk2) (entries := ![(1, 0), (1, 1)]) (extras := ![])
      (fun i j => by simp [castBlock]) hTtilde hent hc_ne (fun r => Fin.elim0 r)
      (conjState_ne_zero hG hv) hh_tilde
  have hB_bar : (fun i j => residue V ⟨castBlock (K := K) Brk2Z i j,
      hV (castBlock (K := K) Brk2Z i j) (by simp [castBlock])⟩) = castBlock Brk2Z := by
    funext i j; exact residue_int V (Brk2Z i j) _
  have hT_bar : (fun i j => ∑ m : Fin 2, cbar m * castBlock (CsRk2 m) i j) =
      (fun i j => cbar 0 * castBlock E10Z i j + cbar 1 * castBlock H12Z i j) := by
    funext i j; simp [Fin.sum_univ_two, CsRk2]
  have hh_bar' : Hidden (castBlock Brk2Z)
      (fun i j => cbar 0 * castBlock E10Z i j + cbar 1 * castBlock H12Z i j) wbar := by
    rwa [hB_bar, hT_bar] at hh_bar
  have hc01 : cbar 0 ≠ 0 ∨ cbar 1 ≠ 0 := by
    obtain ⟨m, hm⟩ := hcbar; fin_cases m; exact Or.inl hm; exact Or.inr hm
  exact hwbar (hidden_Brk2_zero hc01 hh_bar')

/-- Helper for Subcase 2 (`B1b`, `B2b`, `BlamA`, `BlamB`) via `fixedB_pole_limit`. -/
lemma exclude_fixed_three {B0 T0 Bstd : Block K} {Cs : Fin 3 → Block ℤ} {v : State K}
    {e : ℕ} (G : Block K) (s : K) (entries : Fin 3 → H × H) (extras : Fin e → K)
    (hM : CanMove3 B0 T0) (hG : det3 G ≠ 0) (hs : s ≠ 0)
    (hG_alg : ∀ i j, AlgOver B0 (G i j)) (hs_alg : AlgOver B0 s)
    (hBG : conjB G B0 = s • Bstd) (hBstd_alg : ∀ i j, AlgOver B0 (Bstd i j))
    (htr : ∀ m : Fin 3, traceless (castBlock (K := K) (Cs m)))
    (hent_mat : ∀ m k : Fin 3,
      castBlock (K := K) (Cs k) (entries m).1 (entries m).2 = if k = m then 1 else 0)
    (hex : ∀ r, AlgOver B0 (extras r) ∧ extras r ≠ 0)
    (hv : v ≠ 0) (hh : Hidden B0 T0 v) :
    ∃ (V : ValuationSubring K) (hV : ∀ a, AlgOver B0 a → a ∈ V)
      (_ : CharZero (ResidueField V)) (cbar : Fin 3 → ResidueField V) (wbar : State (ResidueField V)),
      (cbar 0 ≠ 0 ∨ cbar 1 ≠ 0 ∨ cbar 2 ≠ 0) ∧ wbar ≠ 0 ∧
      (∀ r, residue V ⟨extras r, hV _ (hex r).1⟩ ≠ 0) ∧
      Hidden (fun i j => residue V ⟨Bstd i j, hV _ (hBstd_alg i j)⟩)
        (fun i j => cbar 0 * castBlock (Cs 0) i j + cbar 1 * castBlock (Cs 1) i j +
          cbar 2 * castBlock (Cs 2) i j) wbar := by
  let T1 := unconjT G (castBlock (Cs 0))
  let T2 := unconjT G (castBlock (Cs 1))
  let T3 := unconjT G (castBlock (Cs 2))
  obtain ⟨δ, x, y, z, hnz, hB, hT⟩ := hM 0 0 0 T1 T2 T3
    (traceless_unconjT hG (htr 0)) (traceless_unconjT hG (htr 1)) (traceless_unconjT hG (htr 2))
  have hB0_const (i j : H) : δ (B0 i j) = 0 := by simp [hB i j]
  have hG_const (i j : H) : δ (G i j) = 0 := hG_alg i j δ hB0_const
  have hs_const : δ s = 0 := hs_alg δ hB0_const
  let Ttilde : Block K := s⁻¹ • conjT G T0
  let vtilde : State K := conjState G v
  have hh_tilde : Hidden Bstd Ttilde vtilde := by
    have h1 : Hidden (s • Bstd) (conjT G T0) vtilde := by
      rw [← hBG]; exact Hidden_conj G B0 T0 hh
    have h2 := Hidden_scale_BT s⁻¹ h1
    have hB_eq : s⁻¹ • (s • Bstd) = Bstd := by
      funext i j; simp [inv_mul_cancel_left₀ hs]
    rwa [hB_eq] at h2
  let cvec : Fin 3 → K := ![s⁻¹ * x, s⁻¹ * y, s⁻¹ * z]
  have hTtilde (i j : H) : δ (Ttilde i j) = ∑ m : Fin 3, cvec m * castBlock (Cs m) i j := by
    have hd_conj : δ (conjT G T0 i j) =
        (x • castBlock (K := K) (Cs 0) + y • castBlock (K := K) (Cs 1) +
          z • castBlock (K := K) (Cs 2)) i j := by
      rw [deriv_conjT_const δ hG_const]
      have hf : (fun a b => δ (T0 a b)) = x • T1 + y • T2 + z • T3 :=
        funext fun a => funext fun b => hT a b
      rw [hf, conjT_add, conjT_add, conjT_smul, conjT_smul, conjT_smul,
        conjT_unconjT hG, conjT_unconjT hG, conjT_unconjT hG]
    simp [Ttilde, Derivation.leibniz, deriv_inv_eq_zero hs_const,
      hd_conj, Fin.sum_univ_three, cvec]
    ring
  have hent (m : Fin 3) : δ (Ttilde (entries m).1 (entries m).2) = cvec m := by
    rw [hTtilde]
    simp_rw [hent_mat m]
    simp
  have hc_ne : ∃ m : Fin 3, cvec m ≠ 0 := by
    rcases hnz with hx | hy | hz
    · exact ⟨0, mul_ne_zero (inv_ne_zero hs) hx⟩
    · exact ⟨1, mul_ne_zero (inv_ne_zero hs) hy⟩
    · exact ⟨2, mul_ne_zero (inv_ne_zero hs) hz⟩
  obtain ⟨V, hV, hcz, cbar, wbar, hcbar, hwbar, hex_bar, hh_bar⟩ :=
    fixedB_pole_limit (Cs := Cs) (entries := entries) (extras := extras)
      (fun i j => hBstd_alg i j δ hB0_const) hTtilde hent hc_ne
      (fun r => ⟨(hex r).1 δ hB0_const, (hex r).2⟩) (conjState_ne_zero hG hv) hh_tilde
  refine ⟨V, fun a ha => hV a (ha δ hB0_const), hcz, cbar, wbar, ?_, hwbar, hex_bar, ?_⟩
  · obtain ⟨m, hm⟩ := hcbar; fin_cases m
    · exact Or.inl hm
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr hm)
  · have hT_bar : (fun i j => ∑ m : Fin 3, cbar m * castBlock (Cs m) i j) =
        (fun i j => cbar 0 * castBlock (Cs 0) i j + cbar 1 * castBlock (Cs 1) i j +
          cbar 2 * castBlock (Cs 2) i j) := by
      funext i j; simp [Fin.sum_univ_three]
    rwa [hT_bar] at hh_bar

/-- Subcase 2 (`det3 B0 ≠ 0 ∧ axial B0 ≠ 0`): closed completely via `classify_invertible` + `MovingM2Cert`. -/
theorem exclude_subcase2 [IsAlgClosed K] {B0 T0 : Block K} {v : State K} (hM : CanMove3 B0 T0)
    (hdet : det3 B0 ≠ 0) (hax : ∃ i, axial B0 i ≠ 0) (hv : v ≠ 0) (hh : Hidden B0 T0 v) : False := by
  have htr12 : ∀ m : Fin 3, traceless (castBlock (K := K) (Cs12H01 m)) := by
    intro m; fin_cases m; exact traceless_E02; exact traceless_E12; exact traceless_H01
  have hent12 : ∀ m k : Fin 3,
      castBlock (K := K) (Cs12H01 k) ((![((0 : H), (2 : H)), (1, 2), (0, 0)] m).1)
        ((![((0 : H), (2 : H)), (1, 2), (0, 0)] m).2) = if k = m then 1 else 0 := by
    intro m k; fin_cases m <;> fin_cases k <;> simp [Cs12H01, castBlock, E02Z, E12Z, H01Z]
  rcases classify_invertible hdet hax with ⟨G, hG, hG_alg, hBG⟩ | ⟨G, hG, hG_alg, hBG⟩ |
      ⟨G, s, lam, hG, hs, hlam, hG_alg, hs_alg, hlam_alg, hBG⟩
  · obtain ⟨V, hV, _, cbar, wbar, hcbar, hwbar, _, hh_bar⟩ :=
      exclude_fixed_three (Bstd := castBlock B1bZ) G 1 ![(0, 2), (1, 2), (0, 0)] ![]
        hM hG one_ne_zero hG_alg (algOver_one B0) (by rw [one_smul]; exact hBG)
        (fun i j => algOver_int B0 (B1bZ i j)) htr12 hent12 (fun r => Fin.elim0 r) hv hh
    have hB_bar : (fun i j => residue V ⟨castBlock (K := K) B1bZ i j,
        hV _ (algOver_int B0 (B1bZ i j))⟩) = castBlock B1bZ := by
      funext i j; exact residue_int V (B1bZ i j) _
    have hh_bar' : Hidden (castBlock B1bZ)
        (fun i j => cbar 0 * castBlock E02Z i j + cbar 1 * castBlock E12Z i j +
          cbar 2 * castBlock H01Z i j) wbar := by
      rwa [hB_bar] at hh_bar
    exact hwbar (hidden_B1b_zero hcbar hh_bar')
  · obtain ⟨V, hV, _, cbar, wbar, hcbar, hwbar, _, hh_bar⟩ :=
      exclude_fixed_three (Bstd := castBlock B2bZ) G 1 ![(0, 2), (1, 2), (0, 0)] ![]
        hM hG one_ne_zero hG_alg (algOver_one B0) (by rw [one_smul]; exact hBG)
        (fun i j => algOver_int B0 (B2bZ i j)) htr12 hent12 (fun r => Fin.elim0 r) hv hh
    have hB_bar : (fun i j => residue V ⟨castBlock (K := K) B2bZ i j,
        hV _ (algOver_int B0 (B2bZ i j))⟩) = castBlock B2bZ := by
      funext i j; exact residue_int V (B2bZ i j) _
    have hh_bar' : Hidden (castBlock B2bZ)
        (fun i j => cbar 0 * castBlock E02Z i j + cbar 1 * castBlock E12Z i j +
          cbar 2 * castBlock H01Z i j) wbar := by
      rwa [hB_bar] at hh_bar
    exact hwbar (hidden_B2b_zero hcbar hh_bar')
  · have hBlam_alg (i j : H) : AlgOver B0 (Blam lam i j) := by
      rw [Blam_eq]
      exact algOver_ofMat3 hlam_alg (algOver_one B0) (algOver_zero B0)
        (algOver_neg (algOver_one B0)) hlam_alg (algOver_zero B0)
        (algOver_zero B0) (algOver_zero B0) (algOver_one B0) i j
    have hlam_sq_alg : AlgOver B0 (lam ^ 2) := by
      rw [sq]; exact algOver_mul hlam_alg hlam_alg
    have hlam2_alg : AlgOver B0 (lam ^ 2 + 1) :=
      algOver_add hlam_sq_alg (algOver_one B0)
    rcases QA_or_QB_ne_zero lam with hQA | hQB
    · have htrA : ∀ m : Fin 3, traceless (castBlock (K := K) (CsLamA m)) := by
        intro m; fin_cases m; exact traceless_E02; exact traceless_E20; exact traceless_H01
      have hentA : ∀ m k : Fin 3,
          castBlock (K := K) (CsLamA k) ((![((0 : H), (2 : H)), (2, 0), (0, 0)] m).1)
            ((![((0 : H), (2 : H)), (2, 0), (0, 0)] m).2) = if k = m then 1 else 0 := by
        intro m k; fin_cases m <;> fin_cases k <;> simp [CsLamA, castBlock, E02Z, E20Z, H01Z]
      have hQA_alg : AlgOver B0 (pEval lam QAPoly) := fun δ hB => deriv_pEval (hlam_alg δ hB) QAPoly
      have hexA : ∀ r : Fin 2, AlgOver B0 (![lam ^ 2 + 1, pEval lam QAPoly] r) ∧
          ![lam ^ 2 + 1, pEval lam QAPoly] r ≠ 0 := by
        intro r; fin_cases r; exact ⟨hlam2_alg, hlam⟩; exact ⟨hQA_alg, hQA⟩
      obtain ⟨V, hV, _, cbar, wbar, hcbar, hwbar, hex_bar, hh_bar⟩ :=
        exclude_fixed_three G s ![(0, 2), (2, 0), (0, 0)] ![lam ^ 2 + 1, pEval lam QAPoly]
          hM hG hs hG_alg hs_alg hBG hBlam_alg htrA hentA hexA hv hh
      let lbar : ResidueField V := residue V ⟨lam, hV lam hlam_alg⟩
      have hlbar2 : lbar ^ 2 + 1 ≠ 0 := by
        have h := hex_bar 0
        have heq : residue V ⟨lam ^ 2 + 1, hV _ (hexA 0).1⟩ = lbar ^ 2 + 1 := by
          have : (⟨lam ^ 2 + 1, hV _ (hexA 0).1⟩ : V) = ⟨lam, hV lam hlam_alg⟩ ^ 2 + 1 :=
            Subtype.ext (by simp)
          rw [this, map_add, map_pow, map_one]
        rwa [← heq]
      have hQA_bar : pEval lbar QAPoly ≠ 0 := by
        have h := hex_bar 1
        have hval : (⟨pEval lam QAPoly, hV _ (hexA 1).1⟩ : V) = pEval ⟨lam, hV lam hlam_alg⟩ QAPoly := by
          apply Subtype.ext
          exact (map_pEval V.subtype ⟨lam, hV lam hlam_alg⟩ QAPoly).symm
        have heq : residue V ⟨pEval lam QAPoly, hV _ (hexA 1).1⟩ = pEval lbar QAPoly := by
          rw [hval, map_pEval]
        rwa [← heq]
      have hB_bar : (fun i j => residue V ⟨Blam lam i j, hV _ (hBlam_alg i j)⟩) = Blam lbar := by
        funext i j; fin_cases i <;> fin_cases j <;> rfl
      have hh_bar' : Hidden (Blam lbar)
          (fun i j => cbar 0 * castBlock E02Z i j + cbar 1 * castBlock E20Z i j +
            cbar 2 * castBlock H01Z i j) wbar := by
        rwa [hB_bar] at hh_bar
      exact hwbar (hidden_BlamA_zero hlbar2 hQA_bar hcbar hh_bar')
    · have htrB : ∀ m : Fin 3, traceless (castBlock (K := K) (CsLamB m)) := by
        intro m; fin_cases m; exact traceless_E02; exact traceless_E20; exact traceless_H12
      have hentB : ∀ m k : Fin 3,
          castBlock (K := K) (CsLamB k) ((![((0 : H), (2 : H)), (2, 0), (1, 1)] m).1)
            ((![((0 : H), (2 : H)), (2, 0), (1, 1)] m).2) = if k = m then 1 else 0 := by
        intro m k; fin_cases m <;> fin_cases k <;> simp [CsLamB, castBlock, E02Z, E20Z, H12Z]
      have hQB_alg : AlgOver B0 (pEval lam QBPoly) := fun δ hB => deriv_pEval (hlam_alg δ hB) QBPoly
      have hexB : ∀ r : Fin 2, AlgOver B0 (![lam ^ 2 + 1, pEval lam QBPoly] r) ∧
          ![lam ^ 2 + 1, pEval lam QBPoly] r ≠ 0 := by
        intro r; fin_cases r; exact ⟨hlam2_alg, hlam⟩; exact ⟨hQB_alg, hQB⟩
      obtain ⟨V, hV, _, cbar, wbar, hcbar, hwbar, hex_bar, hh_bar⟩ :=
        exclude_fixed_three G s ![(0, 2), (2, 0), (1, 1)] ![lam ^ 2 + 1, pEval lam QBPoly]
          hM hG hs hG_alg hs_alg hBG hBlam_alg htrB hentB hexB hv hh
      let lbar : ResidueField V := residue V ⟨lam, hV lam hlam_alg⟩
      have hlbar2 : lbar ^ 2 + 1 ≠ 0 := by
        have h := hex_bar 0
        have heq : residue V ⟨lam ^ 2 + 1, hV _ (hexB 0).1⟩ = lbar ^ 2 + 1 := by
          have : (⟨lam ^ 2 + 1, hV _ (hexB 0).1⟩ : V) = ⟨lam, hV lam hlam_alg⟩ ^ 2 + 1 :=
            Subtype.ext (by simp)
          rw [this, map_add, map_pow, map_one]
        rwa [← heq]
      have hQB_bar : pEval lbar QBPoly ≠ 0 := by
        have h := hex_bar 1
        have hval : (⟨pEval lam QBPoly, hV _ (hexB 1).1⟩ : V) = pEval ⟨lam, hV lam hlam_alg⟩ QBPoly := by
          apply Subtype.ext
          exact (map_pEval V.subtype ⟨lam, hV lam hlam_alg⟩ QBPoly).symm
        have heq : residue V ⟨pEval lam QBPoly, hV _ (hexB 1).1⟩ = pEval lbar QBPoly := by
          rw [hval, map_pEval]
        rwa [← heq]
      have hB_bar : (fun i j => residue V ⟨Blam lam i j, hV _ (hBlam_alg i j)⟩) = Blam lbar := by
        funext i j; fin_cases i <;> fin_cases j <;> rfl
      have hh_bar' : Hidden (Blam lbar)
          (fun i j => cbar 0 * castBlock E02Z i j + cbar 1 * castBlock E20Z i j +
            cbar 2 * castBlock H12Z i j) wbar := by
        rwa [hB_bar] at hh_bar
      exact hwbar (hidden_BlamB_zero hlbar2 hQB_bar hcbar hh_bar')

/-- Subcase 4c (`det3 B0 = 0 ∧ cof3 B0 ≠ 0 ∧ cof3 B0 ≠ matT3 (cof3 B0) ∧ trBtAdj B0 = 0`):
differentiating `det3 = 0` and `trBtAdj = 0` kills `x = y = 0`, hence `δ B0 = 0, δ G = 0`,
and differentiating `conjT G T0 1 0 = 0` (from `B4c_covariant_zero`) kills `z = 0`. -/
theorem exclude_subcase4c {B0 T0 : Block K} (hM : CanMove3 B0 T0)
    (hdet : det3 B0 = 0) (hcof : cof3 B0 ≠ 0) (hnsym : cof3 B0 ≠ matT3 (cof3 B0))
    (htr : trBtAdj B0 = 0)
    (hR3 : test B0 (axial B0) = 0 → ∃ z : State K, z ≠ 0 ∧ Hidden B0 T0 z ∧ R3Symm B0 T0 z) :
    False := by
  obtain ⟨G, hG, hG_alg, hBG⟩ := classify_4c hdet hcof hnsym htr
  have hax0 : test B0 (axial B0) = 0 := by
    have h := test_axial_conjB G B0
    rw [hBG, test_axial_B4c] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 2 hG)
  obtain ⟨w0, hw0_ne, hw0_hid, hw0_r3⟩ := hR3 hax0
  have hT10 : conjT G T0 1 0 = 0 := (B4c_covariant_zero hG hBG hw0_ne hw0_hid hw0_r3).1
  let B1 := unconjB G (castBlock E20Z)
  let B2 := unconjB G (castBlock E02Z)
  let T3 := unconjT G (castBlock E10Z)
  obtain ⟨δ, x, y, z, hnz, hB, hT⟩ := hM B1 B2 0 0 0 T3
    traceless_zero traceless_zero (traceless_unconjT hG traceless_E10)
  have hM_eq : conjB G (fun i j => δ (B0 i j)) =
      x • castBlock (K := K) E20Z + y • castBlock (K := K) E02Z := by
    have hf : (fun i j => δ (B0 i j)) = x • B1 + y • B2 := by
      funext i j; simp [hB i j]
    rw [hf, conjB_add, conjB_smul, conjB_smul, conjB_unconjB hG, conjB_unconjB hG]
  have hx : x = 0 := by
    have h0 := congrArg δ hdet
    rw [deriv_det3, map_zero] at h0
    have hdd : ddet3 B4c (x • castBlock (K := K) E20Z + y • castBlock (K := K) E02Z) = 0 := by
      rw [← hBG, ← hM_eq, ddet3_conjB, h0, mul_zero]
    have hval : ddet3 B4c (x • castBlock (K := K) E20Z + y • castBlock (K := K) E02Z) = x := by
      simp only [ddet3, cof3, B4c_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        castBlock_E20Z, castBlock_E02Z, ofMat3, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2,
        Fin.sum_univ_three]
      ring
    rwa [hval] at hdd
  have hy : y = 0 := by
    have h0 := congrArg δ htr
    rw [deriv_trBtAdj, map_zero] at h0
    have hdt : dtrBtAdj B4c (y • castBlock (K := K) E02Z) = 0 := by
      have hM_y : conjB G (fun i j => δ (B0 i j)) = y • castBlock (K := K) E02Z := by
        simpa [hx] using hM_eq
      rw [← hBG, ← hM_y, dtrBtAdj_conjB, h0, mul_zero]
    have hval : dtrBtAdj B4c (y • castBlock (K := K) E02Z) = y := by
      simp only [dtrBtAdj, cof3, dcof3, B4c_eq, Pi.smul_apply, smul_eq_mul,
        castBlock_E02Z, ofMat3, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2, Fin.sum_univ_three]
      ring
    rwa [hval] at hdt
  have hB0_const (i j : H) : δ (B0 i j) = 0 := by simp [hB i j, hx, hy]
  have hG_const (i j : H) : δ (G i j) = 0 := hG_alg i j δ hB0_const
  have hz : z = 0 := by
    have h0 := congrArg δ hT10
    rw [deriv_conjT_const δ hG_const, map_zero] at h0
    have hf : (fun a b => δ (T0 a b)) = z • T3 := by
      funext a b; simp [hT a b]
    rw [hf, conjT_smul, conjT_unconjT hG] at h0
    simpa [castBlock_E10Z, ofMat3] using h0
  exact hnz.elim (fun h => h hx) (fun h => h.elim (fun h => h hy) (fun h => h hz))

/-- **Complete Stationary-Ratio Exclusion (M2) at `10 → 56` (`loss = 4`)**:
No stationary projective ratio `atAxis = 0` can occur at a Poisson-closed moving prime with
`loss = 4`, `10 ≤ n`, `0 < q`, `[IsAlgClosed K]`. -/
theorem no_stationary_ten_fifty_six {n q d : ℕ} {ν : Type} [Fintype ν] [IsAlgClosed K]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Quadratic.Board A ξ d)
    (k : Bool) (r : K) {b c : Sym n K} {t : SymSlot n}
    (hn : 10 ≤ n) (hq : 0 < q) (h : Room A.mat ξ b c t 4) (hf : Slice.Freedom p ξ)
    {E : Type} [Field E] [CharZero E] {w : Quadratic.RingS n q →+* E} {u : E}
    (hj : Quadratic.Closed (horizontal q) (RingHom.ker w))
    (hd : Mixed.Direction (eval₂Hom p ξ) w (column B k) (column B (!k)) u r)
    (hz : ∀ i, atAxis (eval₂Hom p ξ) r (axis (poisson (horizontal q))
      (column B k) (column B (!k))) i = 0) : False := by
  have he (m : Bool) : ∀ i, eval₂Hom p ξ (column B m i) = 0 := fun i => B.zero_out i m
  obtain ⟨D, hEv, hD⟩ := hamilton_with_pulse hd hj (he k) (he (!k))
  obtain ⟨v0, hv0_ne, hv0_hid⟩ := stationary_witness hd hEv hz
  have hz_quad : ∀ i, quadLine (info B k) r i = 0 := by
    simpa only [info, read_axis anti] using hz
  have hM : CanMove3 (blockB B k r) (blockT B k r) := canMove3_of_board B k r hn hq h hf hz_quad
  let B0 := blockB B k r
  let T0 := blockT B k r
  by_cases hax : ∀ i : H, axial B0 i = 0
  · exact exclude_subcase1 hM hax
  · push Not at hax
    by_cases hdet : det3 B0 ≠ 0
    · exact exclude_subcase2 hM hdet hax hv0_ne hv0_hid
    · push Not at hdet
      by_cases hcof : cof3 B0 = 0
      · exact exclude_subcase3 hM hcof hax
      · by_cases hsym : cof3 B0 = matT3 (cof3 B0)
        · exact exclude_subcase4a hM hdet hcof hsym
        · by_cases htr : trBtAdj B0 ≠ 0
          · exact exclude_subcase4b hM hdet hcof hsym htr hv0_ne hv0_hid
          · push Not at htr
            exact exclude_subcase4c hM hdet hcof hsym htr fun hax0 =>
              stationary_witness_R3 anti hd hEv hD (he (!k)) hz hax0

end SixSubcases

end Gromov.CurvedNonlinear.MovingM2
end
