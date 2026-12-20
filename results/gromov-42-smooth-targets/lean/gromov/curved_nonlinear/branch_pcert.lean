module

public import gromov.curved_nonlinear.symbol_pair_equiv
public import gromov.curved.torsion.net

@[expose] public section

/-! # Exact Branch P Net & Nullstellensatz Certificates for `10 → 56`

Defines the 4-parameter skew-symmetric `6 × 6` net `netP x y u w` (unimodularly sheared from a
`Pf = ±w³` upper-triangular block family) and proves via exact, zero-`native_decide` sparse
polynomial certificates (using `(4+2)` block Laplace expansion over shared `4 × 4` minors) that:
1. `Degenerate (netP x y u w) → w = 0`;
2. `(x ≠ 0 ∨ y ≠ 0 ∨ u ≠ 0) → ¬DimKerGe4 (netP x y u 0)`.
-/

set_option autoImplicit false

namespace Gromov.CurvedNonlinear.BranchPCert

open Gromov.Curved.Conormal Quadratic SymbolPair Torsion Matrix
open Gromov.CurvedNonlinear.SymbolPairClass

/-! ### 1. Exact Trial 10 `netP` Family and Unimodular Singularity Proof -/

def M0Z (i j : Quadratic.I) : Int :=
  match i.val, j.val with
  | 0, 2 => 4 | 0, 4 => -2 | 0, 5 => -1 | 1, 2 => 2 | 1, 4 => -1 | 2, 0 => -4 | 2, 1 => -2 | 2, 4 => -1 | 2, 5 => -3 | 4, 0 => 2 | 4, 1 => 1 | 4, 2 => 1 | 4, 5 => 1 | 5, 0 => 1 | 5, 2 => 3 | 5, 4 => -1 | _, _ => 0
def M1Z (i j : Quadratic.I) : Int :=
  match i.val, j.val with
  | 0, 2 => 2 | 0, 4 => -1 | 0, 5 => -1 | 1, 2 => 2 | 1, 4 => -1 | 1, 5 => -1 | 2, 0 => -2 | 2, 1 => -2 | 2, 5 => -2 | 4, 0 => 1 | 4, 1 => 1 | 4, 5 => 1 | 5, 0 => 1 | 5, 1 => 1 | 5, 2 => 2 | 5, 4 => -1 | _, _ => 0
def M2Z (i j : Quadratic.I) : Int :=
  match i.val, j.val with
  | 0, 1 => -1 | 0, 2 => -1 | 0, 3 => -1 | 0, 4 => 1 | 0, 5 => -1 | 1, 0 => 1 | 1, 2 => 1 | 1, 3 => -1 | 2, 0 => 1 | 2, 1 => -1 | 2, 4 => 1 | 2, 5 => -1 | 3, 0 => 1 | 3, 1 => 1 | 3, 5 => 1 | 4, 0 => -1 | 4, 2 => -1 | 5, 0 => 1 | 5, 2 => 1 | 5, 3 => -1 | _, _ => 0
def M3Z (i j : Quadratic.I) : Int :=
  match i.val, j.val with
  | 0, 2 => 1 | 0, 3 => -1 | 0, 4 => -1 | 1, 2 => 1 | 1, 4 => -1 | 2, 0 => -1 | 2, 1 => -1 | 2, 3 => -1 | 2, 5 => -3 | 3, 0 => 1 | 3, 2 => 1 | 4, 0 => 1 | 4, 1 => 1 | 4, 5 => 2 | 5, 2 => 3 | 5, 4 => -2 | _, _ => 0
def PZ (i j : Quadratic.I) : Int :=
  match i.val, j.val with
  | 0, 5 => 1 | 1, 3 => 1 | 2, 2 => -1 | 2, 4 => 1 | 3, 2 => 2 | 3, 4 => -1 | 4, 0 => 1 | 4, 2 => 1 | 5, 0 => 1 | 5, 1 => 1 | 5, 5 => 1 | _, _ => 0
def PinvZ (i j : Quadratic.I) : Int :=
  match i.val, j.val with
  | 0, 2 => -1 | 0, 3 => -1 | 0, 4 => 1 | 1, 0 => -1 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => -1 | 1, 5 => 1 | 2, 2 => 1 | 2, 3 => 1 | 3, 1 => 1 | 4, 2 => 2 | 4, 3 => 1 | 5, 0 => 1 | _, _ => 0
def R0Z (i j : Quadratic.I) : Int :=
  match i.val, j.val with
  | 0, 4 => 1 | 3, 4 => -1 | 3, 5 => -1 | 4, 0 => -1 | 4, 3 => 1 | 5, 3 => 1 | _, _ => 0
def R1Z (i j : Quadratic.I) : Int :=
  match i.val, j.val with
  | 0, 5 => 1 | 3, 5 => -1 | 5, 0 => -1 | 5, 3 => 1 | _, _ => 0
def R2Z (i j : Quadratic.I) : Int :=
  match i.val, j.val with
  | 1, 5 => 1 | 3, 4 => 1 | 4, 3 => -1 | 4, 5 => -1 | 5, 1 => -1 | 5, 4 => 1 | _, _ => 0
def R3Z (i j : Quadratic.I) : Int :=
  match i.val, j.val with
  | 0, 3 => 1 | 1, 4 => 1 | 2, 5 => 1 | 3, 0 => -1 | 4, 1 => -1 | 5, 2 => -1 | _, _ => 0

/-- The 4-parameter Branch P `6 × 6` skew-symmetric net `netP x y u w`. -/
def netP {K : Type} [Field K] (x y u w : K) : Form K :=
  fun i j =>
    (M0Z i j : K) * x + (M1Z i j : K) * y +
    (M2Z i j : K) * u + (M3Z i j : K) * w

lemma M0Z_skew : ∀ i j : Quadratic.I, M0Z j i = -M0Z i j := by decide
lemma M1Z_skew : ∀ i j : Quadratic.I, M1Z j i = -M1Z i j := by decide
lemma M2Z_skew : ∀ i j : Quadratic.I, M2Z j i = -M2Z i j := by decide
lemma M3Z_skew : ∀ i j : Quadratic.I, M3Z j i = -M3Z i j := by decide

lemma netP_skew {K : Type} [Field K] (x y u w : K) : skew (netP x y u w) := by
  intro i j
  rw [netP, netP, M0Z_skew i j, M1Z_skew i j, M2Z_skew i j, M3Z_skew i j]
  simp only [Int.cast_neg]
  ring

lemma netP_scale {K : Type} [Field K] (s x y u w : K) :
    s • netP x y u w = netP (s * x) (s * y) (s * u) (s * w) := by
  funext i j
  simp only [netP, Pi.smul_apply, smul_eq_mul]
  ring

lemma netP_add {K : Type} [Field K] (x y u w : K) :
    x • netP 1 0 0 0 + y • netP 0 1 0 0 + u • netP 0 0 1 0 + w • netP 0 0 0 1 =
      netP x y u w := by
  funext i j
  simp only [netP, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Raw upper-triangular block form `rawP x y u w` before unimodular congruence by `P`. -/
def rawP {K : Type} [Field K] (x y u w : K) : Form K :=
  fun i j =>
    (R0Z i j : K) * x + (R1Z i j : K) * y +
    (R2Z i j : K) * u + (R3Z i j : K) * w

def matP (K : Type) [Field K] : Matrix Quadratic.I Quadratic.I K :=
  fun i j => (PZ i j : K)

def matPinv (K : Type) [Field K] : Matrix Quadratic.I Quadratic.I K :=
  fun i j => (PinvZ i j : K)

lemma sum_fin_eq_list_map {α : Type*} [AddCommMonoid α] {n : ℕ} (f : Fin n → α) :
    ∑ i : Fin n, f i = ((List.finRange n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    exact congrArg (f 0 + ·) (ih (f ∘ Fin.succ))

lemma cast_foldl_add {K : Type} [Field K] {α : Type} (f : α → Int) (l : List α) (acc : Int) :
    ((l.foldl (fun s x => s + f x) acc : Int) : K) =
      (acc : K) + (l.map fun x => (f x : K)).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, Int.cast_add, add_assoc]

def mulInt (A B : Quadratic.I → Quadratic.I → Int) (i j : Quadratic.I) : Int :=
  (List.finRange 6).foldl (fun acc k => acc + A i k * B k j) 0

lemma mulInt_P_Pinv : ∀ i j : Quadratic.I, mulInt PZ PinvZ i j = if i = j then 1 else 0 := by decide
lemma mulInt_Pinv_P : ∀ i j : Quadratic.I, mulInt PinvZ PZ i j = if i = j then 1 else 0 := by decide

lemma cast_mulInt {K : Type} [Field K] (A B : Quadratic.I → Quadratic.I → Int) (i j : Quadratic.I) :
    (mulInt A B i j : K) = ∑ k : Quadratic.I, (A i k : K) * (B k j : K) := by
  rw [mulInt, cast_foldl_add, Int.cast_zero, zero_add, sum_fin_eq_list_map]
  simp [Int.cast_mul]

lemma matP_mul_inv (K : Type) [Field K] :
    matP K * matPinv K = (1 : Matrix Quadratic.I Quadratic.I K) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  change ∑ k : Quadratic.I, (PZ i k : K) * (PinvZ k j : K) = _
  rw [← cast_mulInt, mulInt_P_Pinv]
  split_ifs <;> simp

lemma matP_inv_mul (K : Type) [Field K] :
    matPinv K * matP K = (1 : Matrix Quadratic.I Quadratic.I K) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  change ∑ k : Quadratic.I, (PinvZ i k : K) * (PZ k j : K) = _
  rw [← cast_mulInt, mulInt_Pinv_P]
  split_ifs <;> simp

def congInt (R : Quadratic.I → Quadratic.I → Int) (i j : Quadratic.I) : Int :=
  (List.finRange 6).foldl (fun acc b =>
    acc + ((List.finRange 6).foldl (fun acc' a =>
      acc' + PZ a i * R a b) 0) * PZ b j) 0

lemma congInt_M0 : ∀ i j : Quadratic.I, M0Z i j = congInt R0Z i j := by decide
lemma congInt_M1 : ∀ i j : Quadratic.I, M1Z i j = congInt R1Z i j := by decide
lemma congInt_M2 : ∀ i j : Quadratic.I, M2Z i j = congInt R2Z i j := by decide
lemma congInt_M3 : ∀ i j : Quadratic.I, M3Z i j = congInt R3Z i j := by decide

lemma cast_congInt {K : Type} [Field K] (R : Quadratic.I → Quadratic.I → Int) (i j : Quadratic.I) :
    (congInt R i j : K) =
      ∑ b : Quadratic.I, (∑ a : Quadratic.I, (PZ a i : K) * (R a b : K)) * (PZ b j : K) := by
  rw [congInt, cast_foldl_add, Int.cast_zero, zero_add, sum_fin_eq_list_map]
  congr 1
  apply List.map_congr_left
  intro b _
  rw [Int.cast_mul, cast_foldl_add, Int.cast_zero, zero_add, sum_fin_eq_list_map]
  simp [Int.cast_mul]

lemma netP_eq_cong {K : Type} [Field K] (x y u w : K) :
    Matrix.of (netP x y u w) = (matP K)ᵀ * Matrix.of (rawP x y u w) * matP K := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, netP, rawP, matP,
    congInt_M0, congInt_M1, congInt_M2, congInt_M3, cast_congInt]
  simp only [Finset.sum_mul, mul_add, add_mul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- Every singular point of `netP x y u w` has `w = 0` (holds over ANY field `K`). -/
theorem netP_degenerate_w_zero {K : Type} [Field K] {x y u w : K}
    (h : Degenerate (netP x y u w)) : w = 0 := by
  obtain ⟨v, hv, hmul⟩ := h
  by_contra hw
  let v' : Quadratic.I → K := matP K *ᵥ v
  have hv' : v' ≠ 0 := by
    intro h0
    apply hv
    have := congrArg (matPinv K *ᵥ ·) h0
    rw [mulVec_mulVec, matP_inv_mul, one_mulVec, mulVec_zero] at this
    exact this
  have hmul' : Matrix.of (rawP x y u w) *ᵥ v' = 0 := by
    have h1 : Matrix.of (netP x y u w) *ᵥ v = 0 := funext fun i => by
      simpa [mulVec, dotProduct] using hmul i
    rw [netP_eq_cong] at h1
    have h2 := congrArg ((matPinv K)ᵀ *ᵥ ·) h1
    have hT : (matPinv K)ᵀ * (matP K)ᵀ = (1 : Matrix Quadratic.I Quadratic.I K) := by
      rw [← Matrix.transpose_mul, matP_mul_inv, Matrix.transpose_one]
    simp only [mulVec_zero, Matrix.mul_assoc, mulVec_mulVec] at h2
    rw [← Matrix.mul_assoc, hT, Matrix.one_mul] at h2
    simpa [v', mulVec_mulVec] using h2
  have r0 := congrFun hmul' 0; have r1 := congrFun hmul' 1; have r2 := congrFun hmul' 2
  have r3 := congrFun hmul' 3; have r4 := congrFun hmul' 4; have r5 := congrFun hmul' 5
  simp [rawP, R0Z, R1Z, R2Z, R3Z, mulVec, dotProduct, Fin.sum_univ_six] at r0 r1 r2 r3 r4 r5
  have h5 : v' 5 = 0 := r2.resolve_left hw
  have h4 : v' 4 = 0 := (mul_eq_zero.mp (by rw [h5] at r1; linear_combination r1 : w * v' 4 = 0)).resolve_left hw
  have h3 : v' 3 = 0 := (mul_eq_zero.mp (by rw [h4, h5] at r0; linear_combination r0 : w * v' 3 = 0)).resolve_left hw
  have h0 : v' 0 = 0 := (mul_eq_zero.mp (by rw [h4, h5] at r3; linear_combination -r3 : w * v' 0 = 0)).resolve_left hw
  have h1 : v' 1 = 0 := (mul_eq_zero.mp (by rw [h0, h3, h5] at r4; linear_combination -r4 : w * v' 1 = 0)).resolve_left hw
  have h2 : v' 2 = 0 := (mul_eq_zero.mp (by rw [h0, h1, h3, h4] at r5; linear_combination -r5 : w * v' 2 = 0)).resolve_left hw
  apply hv'
  funext i
  fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]

/-! ### 2. Computable Sparse Bivariate Integer Polynomials (`Poly2`) and Block Laplace Determinants -/

/-- Canonical sorted sparse bivariate polynomial over `ℤ`: list of `(dx, dy, c)` sorted by `(dx, dy)`. -/
abbrev Poly2 := List (Nat × Nat × Int)

def eval2 {K : Type} [Field K] (x y : K) : Poly2 → K
  | [] => 0
  | (dx, dy, c) :: rest => (c : K) * x ^ dx * y ^ dy + eval2 x y rest

def pNeg (p : Poly2) : Poly2 := p.map fun t => (t.1, t.2.1, -t.2.2)

/-- Structural inner merge helper for `pAdd` (no well-founded recursion, reduces fast in kernel). -/
def pAddGo (dx1 dy1 : Nat) (c1 : Int) (p' : Poly2) (addP' : Poly2 → Poly2) : Poly2 → Poly2
  | [] => (dx1, dy1, c1) :: p'
  | (dx2, dy2, c2) :: q' =>
    if dx1.blt dx2 || (dx1.beq dx2 && dy1.blt dy2) then
      (dx1, dy1, c1) :: addP' ((dx2, dy2, c2) :: q')
    else if dx2.blt dx1 || (dx2.beq dx1 && dy2.blt dy1) then
      (dx2, dy2, c2) :: pAddGo dx1 dy1 c1 p' addP' q'
    else
      let c := c1 + c2
      if c == 0 then addP' q' else (dx1, dy1, c) :: addP' q'

def pAdd : Poly2 → Poly2 → Poly2
  | [], q => q
  | (dx1, dy1, c1) :: p', q => pAddGo dx1 dy1 c1 p' (pAdd p') q

def pSub (p q : Poly2) : Poly2 := pAdd p (pNeg q)

def pMulTerm (dx dy : Nat) (c : Int) (q : Poly2) : Poly2 :=
  if c == 0 then []
  else q.map fun t => (dx + t.1, dy + t.2.1, c * t.2.2)

def pMul : Poly2 → Poly2 → Poly2
  | [], _ => []
  | (dx, dy, c) :: p', q => pAdd (pMulTerm dx dy c q) (pMul p' q)

lemma eval2_pNeg {K : Type} [Field K] (x y : K) (p : Poly2) :
    eval2 x y (pNeg p) = -eval2 x y p := by
  induction p with
  | nil => simp [pNeg, eval2]
  | cons t rest ih =>
    rcases t with ⟨dx, dy, c⟩
    change eval2 x y ((dx, dy, -c) :: pNeg rest) = -(eval2 x y ((dx, dy, c) :: rest))
    simp only [eval2, ih, Int.cast_neg]
    ring

lemma eval2_pAddGo {K : Type} [Field K] (x y : K) (dx1 dy1 : Nat) (c1 : Int) (p' : Poly2)
    (addP' : Poly2 → Poly2) (hadd : ∀ r, eval2 x y (addP' r) = eval2 x y p' + eval2 x y r)
    (q : Poly2) :
    eval2 x y (pAddGo dx1 dy1 c1 p' addP' q) =
      (c1 : K) * x ^ dx1 * y ^ dy1 + eval2 x y p' + eval2 x y q := by
  induction q with
  | nil => simp [pAddGo, eval2]
  | cons t2 q' ihq =>
    rcases t2 with ⟨dx2, dy2, c2⟩
    unfold pAddGo
    split_ifs with h1 h2
    · simp only [eval2, hadd]; ring
    · simp only [eval2, ihq]; ring
    · dsimp only
      have h1' : ¬(dx1 < dx2 ∨ (dx1 = dx2 ∧ dy1 < dy2)) := by
        simpa [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] using h1
      have h2' : ¬(dx2 < dx1 ∨ (dx2 = dx1 ∧ dy2 < dy1)) := by
        simpa [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] using h2
      have hdx : dx1 = dx2 := by omega
      have hdy : dy1 = dy2 := by omega
      split_ifs with h3
      · have hc : c1 + c2 = 0 := beq_iff_eq.mp h3
        have hcK : (c1 : K) + (c2 : K) = 0 := by rw [← Int.cast_add, hc, Int.cast_zero]
        simp only [eval2, hadd, hdx, hdy]
        linear_combination -hcK * x ^ dx2 * y ^ dy2
      · simp only [eval2, hadd, hdx, hdy, Int.cast_add]
        ring

lemma eval2_pAdd {K : Type} [Field K] (x y : K) (p q : Poly2) :
    eval2 x y (pAdd p q) = eval2 x y p + eval2 x y q := by
  induction p generalizing q with
  | nil => simp [pAdd, eval2]
  | cons t1 p' ihp =>
    rcases t1 with ⟨dx1, dy1, c1⟩
    rw [pAdd, eval2_pAddGo x y dx1 dy1 c1 p' (pAdd p') ihp q]
    simp only [eval2]

lemma eval2_pSub {K : Type} [Field K] (x y : K) (p q : Poly2) :
    eval2 x y (pSub p q) = eval2 x y p - eval2 x y q := by
  rw [pSub, eval2_pAdd, eval2_pNeg, sub_eq_add_neg]

lemma eval2_pMulTerm {K : Type} [Field K] (x y : K) (dx dy : Nat) (c : Int) (q : Poly2) :
    eval2 x y (pMulTerm dx dy c q) = (c : K) * x ^ dx * y ^ dy * eval2 x y q := by
  unfold pMulTerm
  split_ifs with hc
  · have h0 : c = 0 := beq_iff_eq.mp hc
    simp [eval2, h0]
  · induction q with
    | nil => simp [eval2]
    | cons t rest ih =>
      rcases t with ⟨dx', dy', c'⟩
      simp only [List.map_cons, eval2, ih, Int.cast_mul, pow_add]
      ring

lemma eval2_pMul {K : Type} [Field K] (x y : K) (p q : Poly2) :
    eval2 x y (pMul p q) = eval2 x y p * eval2 x y q := by
  induction p with
  | nil => simp [pMul, eval2]
  | cons t rest ih =>
    rcases t with ⟨dx, dy, c⟩
    simp only [pMul, eval2_pAdd, eval2_pMulTerm, ih, eval2]
    ring

/-- `2 × 2` determinant over `Poly2`. -/
def det2P (a b c d : Poly2) : Poly2 := pSub (pMul a d) (pMul b c)

lemma eval2_det2P {K : Type} [Field K] (x y : K) (a b c d : Poly2) :
    eval2 x y (det2P a b c d) = eval2 x y a * eval2 x y d - eval2 x y b * eval2 x y c := by
  simp [det2P, eval2_pSub, eval2_pMul]

/-- `(2 + 2)` block Laplace expansion for a `4 × 4` determinant over `Poly2` (6 terms). -/
def det4Laplace (M : Fin 4 → Fin 4 → Poly2) : Poly2 :=
  let t0 := pMul (det2P (M 0 0) (M 0 1) (M 1 0) (M 1 1)) (det2P (M 2 2) (M 2 3) (M 3 2) (M 3 3))
  let t1 := pMul (det2P (M 0 0) (M 0 2) (M 1 0) (M 1 2)) (det2P (M 2 1) (M 2 3) (M 3 1) (M 3 3))
  let t2 := pMul (det2P (M 0 0) (M 0 3) (M 1 0) (M 1 3)) (det2P (M 2 1) (M 2 2) (M 3 1) (M 3 2))
  let t3 := pMul (det2P (M 0 1) (M 0 2) (M 1 1) (M 1 2)) (det2P (M 2 0) (M 2 3) (M 3 0) (M 3 3))
  let t4 := pMul (det2P (M 0 1) (M 0 3) (M 1 1) (M 1 3)) (det2P (M 2 0) (M 2 2) (M 3 0) (M 3 2))
  let t5 := pMul (det2P (M 0 2) (M 0 3) (M 1 2) (M 1 3)) (det2P (M 2 0) (M 2 1) (M 3 0) (M 3 1))
  pAdd (pSub (pAdd (pAdd (pSub t0 t1) t2) t3) t4) t5

lemma eval2_det4Laplace {K : Type} [Field K] (x y : K) (M : Fin 4 → Fin 4 → Poly2) :
    eval2 x y (det4Laplace M) = (Matrix.of fun i j => eval2 x y (M i j)).det := by
  simp only [det4Laplace, eval2_pAdd, eval2_pSub, eval2_pMul, eval2_det2P]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
    Fin.succAbove, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.castSucc]
  norm_num
  ring

/-- The 15 ascending pairs `(p, q)` with `0 ≤ p < q < 6`. -/
def pair15 (k : Fin 15) : Fin 6 × Fin 6 :=
  match k.val with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (0, 5)
  | 5 => (1, 2) | 6 => (1, 3) | 7 => (1, 4) | 8 => (1, 5)
  | 9 => (2, 3) | 10 => (2, 4) | 11 => (2, 5)
  | 12 => (3, 4) | 13 => (3, 5) | _ => (4, 5)

/-- The 4 complementary columns of `pair15 k` in ascending order. -/
def comp4Col (k : Fin 15) (j : Fin 4) : Fin 6 :=
  let (c0, c1, c2, c3) : Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
    match k.val with
    | 0 => (2, 3, 4, 5) | 1 => (1, 3, 4, 5) | 2 => (1, 2, 4, 5) | 3 => (1, 2, 3, 5) | 4 => (1, 2, 3, 4)
    | 5 => (0, 3, 4, 5) | 6 => (0, 2, 4, 5) | 7 => (0, 2, 3, 5) | 8 => (0, 2, 3, 4)
    | 9 => (0, 1, 4, 5) | 10 => (0, 1, 3, 5) | 11 => (0, 1, 3, 4)
    | 12 => (0, 1, 2, 5) | 13 => (0, 1, 2, 4) | _ => (0, 1, 2, 3)
  match j.val with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3

/-- `sgn15Neg k` is true iff `(-1)^(p + q + 1) = -1` for `(p, q) = pair15 k`. -/
def sgn15Neg (k : Fin 15) : Bool :=
  let pq := pair15 k
  (pq.1.val + pq.2.val + 1) % 2 == 1

/-- `(4 + 2)` block Laplace expansion of a `6 × 6` determinant given the 15 top `4 × 4` minors `f4`
and bottom two rows `r4, r5`. -/
def det6Laplace (f4 : Fin 15 → Poly2) (r4 r5 : Fin 6 → Poly2) : Poly2 :=
  (List.finRange 15).foldl (fun acc k =>
    let f := f4 k
    if f.isEmpty then acc
    else
      let pq := pair15 k
      let d2 := det2P (r4 pq.1) (r4 pq.2) (r5 pq.1) (r5 pq.2)
      if d2.isEmpty then acc
      else
        let prod := pMul f d2
        if sgn15Neg k then pSub acc prod else pAdd acc prod) []

lemma eval2_det6Laplace_fold {K : Type} [Field K] (x y : K)
    (f4 : Fin 15 → Poly2) (r4 r5 : Fin 6 → Poly2)
    (l : List (Fin 15)) (acc : Poly2) :
    eval2 x y (l.foldl (fun a k =>
      let f := f4 k
      if f.isEmpty then a
      else
        let pq := pair15 k
        let d2 := det2P (r4 pq.1) (r4 pq.2) (r5 pq.1) (r5 pq.2)
        if d2.isEmpty then a
        else
          let prod := pMul f d2
          if sgn15Neg k then pSub a prod else pAdd a prod) acc) =
      eval2 x y acc + (l.map fun k =>
        let pq := pair15 k
        (if sgn15Neg k then (-1 : K) else 1) *
          eval2 x y (f4 k) *
          (eval2 x y (r4 pq.1) * eval2 x y (r5 pq.2) -
            eval2 x y (r4 pq.2) * eval2 x y (r5 pq.1))).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    cases h1 : (f4 k).isEmpty
    · cases h2 : (det2P (r4 (pair15 k).1) (r4 (pair15 k).2) (r5 (pair15 k).1) (r5 (pair15 k).2)).isEmpty
      · cases h3 : sgn15Neg k
        · simp only [Bool.false_eq_true, ↓reduceIte, ih, eval2_pAdd, eval2_pMul, eval2_det2P]
          ring
        · simp only [Bool.false_eq_true, ↓reduceIte, ih, eval2_pSub, eval2_pMul, eval2_det2P]
          ring
      · have hd : det2P (r4 (pair15 k).1) (r4 (pair15 k).2) (r5 (pair15 k).1) (r5 (pair15 k).2) = [] :=
          List.isEmpty_iff.mp h2
        have hd0 : eval2 x y (r4 (pair15 k).1) * eval2 x y (r5 (pair15 k).2) -
            eval2 x y (r4 (pair15 k).2) * eval2 x y (r5 (pair15 k).1) = 0 := by
          rw [← eval2_det2P, hd]; rfl
        simp only [Bool.false_eq_true, ↓reduceIte, ih, hd0]
        ring
    · have hf : f4 k = [] := List.isEmpty_iff.mp h1
      simp only [↓reduceIte, ih, hf, eval2]
      ring

/-- Even cyclic permutation `(0 4 2)(1 5 3)` moving rows `(4, 5)` to `(0, 1)`. -/
def rotRow6 : Equiv.Perm (Fin 6) where
  toFun := fun i => match i.val with | 0 => 4 | 1 => 5 | 2 => 0 | 3 => 1 | 4 => 2 | _ => 3
  invFun := fun i => match i.val with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 0 | _ => 1
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma rotRow6_sign : Equiv.Perm.sign rotRow6 = 1 := by decide

/-- Top-4 `4 × 4` submatrix of a `6 × 6` matrix `M` on complementary columns `comp4Col k`. -/
def topSub4 {α : Type*} (M : Matrix (Fin 6) (Fin 6) α) (k : Fin 15) : Matrix (Fin 4) (Fin 4) α :=
  fun i j => M ⟨i.val, by omega⟩ (comp4Col k j)

lemma rotRow6_sub4 {K : Type} [CommRing K] (M : Matrix (Fin 6) (Fin 6) K)
    (p : Fin 6) (q' : Fin 5) (k : Fin 15)
    (hcol : ∀ j : Fin 4, p.succAbove (q'.succAbove j) = comp4Col k j) :
    ((M.submatrix rotRow6 id).submatrix Fin.succ p.succAbove).submatrix Fin.succ q'.succAbove =
      topSub4 M k := by
  ext i j
  simp only [Matrix.submatrix_apply, topSub4, id_eq, hcol]
  have hrow : rotRow6 i.succ.succ = ⟨i.val, by omega⟩ := by fin_cases i <;> rfl
  rw [hrow]

/-- Exact algebraic `(4 + 2)` block Laplace expansion for any `6 × 6` matrix over a commutative ring. -/
lemma det_six_laplace {K : Type} [CommRing K] (M : Matrix (Fin 6) (Fin 6) K) :
    M.det = ∑ k : Fin 15,
      (if sgn15Neg k then (-1 : K) else 1) * (topSub4 M k).det *
        (M 4 (pair15 k).1 * M 5 (pair15 k).2 - M 4 (pair15 k).2 * M 5 (pair15 k).1) := by
  have hperm : (M.submatrix rotRow6 id).det = M.det := by
    rw [Matrix.det_permute, rotRow6_sign, Units.val_one, Int.cast_one, one_mul]
  rw [← hperm]
  rw [Matrix.det_succ_row_zero (n := 5), Fin.sum_univ_six]
  simp_rw [Matrix.det_succ_row_zero (n := 4), Fin.sum_univ_five]
  have hr : ∀ (p : Fin 6) (q' : Fin 5) (k : Fin 15),
      (∀ j : Fin 4, p.succAbove (q'.succAbove j) = comp4Col k j) →
      (((M.submatrix rotRow6 id).submatrix Fin.succ p.succAbove).submatrix Fin.succ q'.succAbove).det =
        (topSub4 M k).det := fun p q' k h => by rw [rotRow6_sub4 M p q' k h]
  rw [hr 0 0 0 (by decide), hr 0 1 1 (by decide), hr 0 2 2 (by decide), hr 0 3 3 (by decide), hr 0 4 4 (by decide),
      hr 1 0 0 (by decide), hr 1 1 5 (by decide), hr 1 2 6 (by decide), hr 1 3 7 (by decide), hr 1 4 8 (by decide),
      hr 2 0 1 (by decide), hr 2 1 5 (by decide), hr 2 2 9 (by decide), hr 2 3 10 (by decide), hr 2 4 11 (by decide),
      hr 3 0 2 (by decide), hr 3 1 6 (by decide), hr 3 2 9 (by decide), hr 3 3 12 (by decide), hr 3 4 13 (by decide),
      hr 4 0 3 (by decide), hr 4 1 7 (by decide), hr 4 2 10 (by decide), hr 4 3 12 (by decide), hr 4 4 14 (by decide),
      hr 5 0 4 (by decide), hr 5 1 8 (by decide), hr 5 2 11 (by decide), hr 5 3 13 (by decide), hr 5 4 14 (by decide)]
  rw [sum_fin_eq_list_map]
  have h15 : List.finRange 15 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by decide
  rw [h15]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Matrix.submatrix_apply, id_eq, rotRow6, Equiv.coe_fn_mk,
    pair15, sgn15Neg, Fin.succAbove, Fin.lt_def, Fin.castSucc, Fin.succ,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
  norm_num
  ring

lemma eval2_det6Laplace {K : Type} [Field K] (x y : K)
    (M : Fin 6 → Fin 6 → Poly2) (f4 : Fin 15 → Poly2)
    (hf4 : ∀ k : Fin 15, f4 k = det4Laplace (fun i j => M ⟨i.val, by omega⟩ (comp4Col k j))) :
    eval2 x y (det6Laplace f4 (M 4) (M 5)) =
      (Matrix.of fun i j => eval2 x y (M i j)).det := by
  rw [det6Laplace, eval2_det6Laplace_fold, eval2, zero_add, ← sum_fin_eq_list_map, det_six_laplace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hf4 k, eval2_det4Laplace]
  rfl

/-! ### 3. Exact `13 × 9` Observation Matrix over `Poly2` and Soundness for `DimKerGe4` -/

/-- `DimKerGe4 Ω`: the hidden subspace `{z | Hidden Ω z}` has dimension at least 4. -/
def DimKerGe4 {K : Type} [Field K] (Ω : Form K) : Prop :=
  ∃ z : Fin 4 → Value K, (∀ k, Hidden Ω (z k)) ∧
    ∀ c : Fin 4 → K, (∑ k, c k • z k) = 0 → c = 0

/-- Enumeration of the 12 coordinates `Coord = Fin 6 × Bool` by `Fin 12`. -/
def coord12 (u : Fin 12) : Coord :=
  (⟨u.val / 2, by omega⟩, u.val % 2 == 1)

/-- The 9 free coordinates after eliminating `(1, true), (3, true), (5, true)` via `observe z i = 0`. -/
def free9Coord (c : Fin 9) : Coord :=
  match c.val with
  | 0 => (0, false) | 1 => (0, true) | 2 => (1, false)
  | 3 => (2, false) | 4 => (2, true) | 5 => (3, false)
  | 6 => (4, false) | 7 => (4, true) | _ => (5, false)

def free9 {K : Type} (z : Value K) (c : Fin 9) : K := z (free9Coord c)

/-- Single `SymbolPair.action` matrix entry `(u, v)` over `Poly2`. -/
def actEntryPoly2 (Om : Quadratic.I → Quadratic.I → Poly2) (cut : Cut) (u v : Fin 12) : Poly2 :=
  let (i, b) := coord12 u
  let (j, b') := coord12 v
  let l1 := (left cut).1; let l2 := (left cut).2
  let r1 := (right cut).1; let r2 := (right cut).2
  let t1 := if b == b' && j == l2 then Om l1 i else []
  let t2 := if b == b' && j == l1 then Om l2 i else []
  let t3 := if b == b' && j == r2 then pNeg (Om r1 i) else []
  let t4 := if b == b' && j == r1 then pNeg (Om r2 i) else []
  let tw :=
    if i == j then
      if b then
        if !b' then pNeg (Om l1 r2)
        else pNeg (pSub (Om l1 l2) (Om r2 r1))
      else
        if b' then pNeg (Om l2 r1) else []
    else []
  pAdd t1 (pAdd t2 (pAdd t3 (pAdd t4 tw)))

def vmPoly2 (r : Fin 12 → Poly2) (Om : Quadratic.I → Quadratic.I → Poly2) (cut : Cut) :
    Fin 12 → Poly2 :=
  fun v => (List.finRange 12).foldl (fun acc u =>
    let ru := r u
    if ru.isEmpty then acc
    else
      let m := actEntryPoly2 Om cut u v
      if m.isEmpty then acc else pAdd acc (pMul ru m)) []

def to9Poly2 (r : Fin 12 → Poly2) (c : Fin 9) : Poly2 :=
  match c.val with
  | 0 => pSub (r 0) (r 3)
  | 1 => r 1
  | 2 => r 2
  | 3 => pSub (r 4) (r 7)
  | 4 => r 5
  | 5 => r 6
  | 6 => pSub (r 8) (r 11)
  | 7 => r 9
  | _ => r 10

def obs0Row : Fin 12 → Poly2 :=
  fun u => if u.val == 0 ∨ u.val == 3 then [(0, 0, 1)] else []

def row12Poly2 (Om : Quadratic.I → Quadratic.I → Poly2) (r : Fin 13) : Fin 12 → Poly2 :=
  let r0 := vmPoly2 obs0Row Om 2
  match r.val with
  | 0 => r0
  | 1 => vmPoly2 r0 Om 0 | 2 => vmPoly2 r0 Om 1 | 3 => vmPoly2 r0 Om 2
  | 4 => vmPoly2 (vmPoly2 r0 Om 0) Om 0 | 5 => vmPoly2 (vmPoly2 r0 Om 0) Om 1
  | 6 => vmPoly2 (vmPoly2 r0 Om 0) Om 2
  | 7 => vmPoly2 (vmPoly2 r0 Om 1) Om 0 | 8 => vmPoly2 (vmPoly2 r0 Om 1) Om 1
  | 9 => vmPoly2 (vmPoly2 r0 Om 1) Om 2
  | 10 => vmPoly2 (vmPoly2 r0 Om 2) Om 0 | 11 => vmPoly2 (vmPoly2 r0 Om 2) Om 1
  | _ => vmPoly2 (vmPoly2 r0 Om 2) Om 2

def rows9Poly2 (Om : Quadratic.I → Quadratic.I → Poly2) (r : Fin 13) (c : Fin 9) : Poly2 :=
  to9Poly2 (row12Poly2 Om r) c

lemma sum_univ_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, add_assoc]
  rfl

lemma sum_univ_twelve {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) :
    ∑ i : Fin 12, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, sum_univ_nine]
  simp only [add_assoc]
  rfl

lemma eval2_actEntry {K : Type} [Field K] (Om : Quadratic.I → Quadratic.I → Poly2)
    (x y : K) (cut : Cut) (z : Value K) (u : Fin 12) :
    action (fun i j => eval2 x y (Om i j)) cut z (coord12 u) =
      ∑ v : Fin 12, eval2 x y (actEntryPoly2 Om cut u v) * z (coord12 v) := by
  fin_cases cut <;> fin_cases u <;>
    simp [action, term, twist, left, right, actEntryPoly2, coord12, sum_univ_twelve,
      eval2_pAdd, eval2_pSub, eval2_pNeg, eval2] <;>
    ring

lemma eval2_vmPoly2_fold {K : Type} [Field K] (x y : K) (r : Fin 12 → Poly2)
    (Om : Quadratic.I → Quadratic.I → Poly2) (cut : Cut) (v : Fin 12)
    (l : List (Fin 12)) (acc : Poly2) :
    eval2 x y (l.foldl (fun a u =>
      let ru := r u
      if ru.isEmpty then a
      else let m := actEntryPoly2 Om cut u v
        if m.isEmpty then a else pAdd a (pMul ru m)) acc) =
      eval2 x y acc + (l.map fun u => eval2 x y (r u) * eval2 x y (actEntryPoly2 Om cut u v)).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons u us ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    split_ifs with h1 h2
    · have hr : r u = [] := List.isEmpty_iff.mp h1
      rw [ih, hr, eval2, zero_mul, zero_add]
    · have hm : actEntryPoly2 Om cut u v = [] := List.isEmpty_iff.mp h2
      rw [ih, hm, eval2, mul_zero, zero_add]
    · rw [ih, eval2_pAdd, eval2_pMul]; ring

lemma eval2_vmPoly2 {K : Type} [Field K] (x y : K) (r : Fin 12 → Poly2)
    (Om : Quadratic.I → Quadratic.I → Poly2) (cut : Cut) (z : Value K) :
    ∑ v : Fin 12, eval2 x y (vmPoly2 r Om cut v) * z (coord12 v) =
      ∑ u : Fin 12, eval2 x y (r u) *
        action (fun i j => eval2 x y (Om i j)) cut z (coord12 u) := by
  have hv (v : Fin 12) : eval2 x y (vmPoly2 r Om cut v) =
      ∑ u : Fin 12, eval2 x y (r u) * eval2 x y (actEntryPoly2 Om cut u v) := by
    rw [vmPoly2, eval2_vmPoly2_fold, eval2, zero_add, sum_fin_eq_list_map]
  simp_rw [hv, Finset.sum_mul, eval2_actEntry, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

lemma eval2_obs0Row {K : Type} [Field K] (x y : K) (z : Value K) :
    ∑ u : Fin 12, eval2 x y (obs0Row u) * z (coord12 u) = observe z 0 := by
  simp [obs0Row, observe, coord12, fstCol, sndCol, sum_univ_twelve, eval2]

lemma eval2_to9 {K : Type} [Field K] (x y : K) (r : Fin 12 → Poly2) {z : Value K}
    (h0 : observe z 0 = 0) (h1 : observe z 1 = 0) (h2 : observe z 2 = 0) :
    ∑ c : Fin 9, eval2 x y (to9Poly2 r c) * free9 z c =
      ∑ u : Fin 12, eval2 x y (r u) * z (coord12 u) := by
  simp only [observe, fstCol, sndCol, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  have hz1 : z (1, true) = -z (0, false) := by linear_combination h0
  have hz3 : z (3, true) = -z (2, false) := by linear_combination h1
  have hz5 : z (5, true) = -z (4, false) := by linear_combination h2
  simp [sum_univ_nine, sum_univ_twelve, to9Poly2, free9, free9Coord, coord12,
    eval2_pSub, hz1, hz3, hz5]
  ring

lemma eval2_rows9_eq_zero {K : Type} [Field K] (Om : Quadratic.I → Quadratic.I → Poly2)
    (x y : K) {z : Value K} (hz : Hidden (fun i j => eval2 x y (Om i j)) z) (r : Fin 13) :
    ∑ c : Fin 9, eval2 x y (rows9Poly2 Om r c) * free9 z c = 0 := by
  have hz0 : observe z 0 = 0 := by simpa [iter] using hz [] 0
  have hz1 : observe z 1 = 0 := by simpa [iter] using hz [] 1
  have hz2 : observe z 2 = 0 := by simpa [iter] using hz [] 2
  simp only [rows9Poly2]
  rw [eval2_to9 x y _ hz0 hz1 hz2]
  fin_cases r <;>
    simp [row12Poly2, eval2_vmPoly2, eval2_obs0Row]
  all_goals
    first
    | exact hz [2] 0
    | exact hz [2, 0] 0
    | exact hz [2, 1] 0
    | exact hz [2, 2] 0
    | exact hz [2, 0, 0] 0
    | exact hz [2, 0, 1] 0
    | exact hz [2, 0, 2] 0
    | exact hz [2, 1, 0] 0
    | exact hz [2, 1, 1] 0
    | exact hz [2, 1, 2] 0
    | exact hz [2, 2, 0] 0
    | exact hz [2, 2, 1] 0
    | exact hz [2, 2, 2] 0

/-- If `DimKerGe4 Ω` holds for `Ω = eval2Om Om x y`, then EVERY `6 × 6` minor of `rows9Poly2 Om`
(with injective column selector `C : Fin 6 → Fin 9`) has vanishing determinant at `(x, y)`. -/
lemma minor_det_eq_zero_of_dimKerGe4 {K : Type} [Field K] (Om : Quadratic.I → Quadratic.I → Poly2)
    (x y : K) (h4 : DimKerGe4 (fun i j => eval2 x y (Om i j)))
    (R : Fin 6 → Fin 13) (C : Fin 6 → Fin 9) (hC : Function.Injective C) :
    (Matrix.of fun i j => eval2 x y (rows9Poly2 Om (R i) (C j))).det = 0 := by
  classical
  obtain ⟨z, hz, hlin⟩ := h4
  let S : Finset (Fin 9) := Finset.univ.image C
  have hScard : S.card = 6 := by
    rw [Finset.card_image_of_injective _ hC, Finset.card_univ, Fintype.card_fin]
  let T : Finset (Fin 9) := Finset.univ \ S
  have hTcard : T.card = 3 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
  let φ : (Fin 4 → K) →ₗ[K] (↥T → K) :=
    { toFun := fun c j => free9 (∑ k : Fin 4, c k • z k) j.val
      map_add' := fun a b => by
        funext j; simp [free9, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        funext j; simp [free9, Finset.mul_sum, mul_assoc] }
  have hnotinj : ¬Function.Injective φ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe, hTcard] at hle
    omega
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  obtain ⟨c, hc0, hcne⟩ := hnotinj
  let u : Value K := ∑ k : Fin 4, c k • z k
  have hu_hid : Hidden (fun i j => eval2 x y (Om i j)) u := by
    intro w i
    have hlin_iter : ∀ (l : Finset (Fin 4)),
        observe (iter (fun a b => eval2 x y (Om a b)) (∑ k ∈ l, c k • z k) w) i = 0 := by
      intro l
      induction l using Finset.induction_on with
      | empty => simp [iter_zero, observe]
      | insert k s hks ih =>
        rw [Finset.sum_insert hks, iter_add, iter_smul, observe_add, observe_smul,
          hz k w i, ih, mul_zero, add_zero]
    exact hlin_iter Finset.univ
  have hu_ne : u ≠ 0 := fun h0 => hcne (hlin c h0)
  have hu_T : ∀ j : Fin 9, j ∉ S → free9 u j = 0 := fun j hj => by
    have := congrFun hc0 ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
    exact this
  let w : Fin 6 → K := fun j => free9 u (C j)
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hu_ne
    have hfree0 (j : Fin 9) : free9 u j = 0 := by
      by_cases hj : j ∈ S
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
        exact congrFun hw0 k
      · exact hu_T j hj
    exact value_eq_zero_of_free9 hu_hid (hfree0 0) (hfree0 1) (hfree0 2) (hfree0 3)
      (hfree0 4) (hfree0 5) (hfree0 6) (hfree0 7) (hfree0 8)
  have hw_mul : (Matrix.of fun i j => eval2 x y (rows9Poly2 Om (R i) (C j))) *ᵥ w = 0 := by
    funext i
    simp only [mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, w]
    have hfull := eval2_rows9_eq_zero Om x y hu_hid (R i)
    rw [← hfull]
    have hsplit : ∑ l : Fin 9, eval2 x y (rows9Poly2 Om (R i) l) * free9 u l =
        ∑ l ∈ S, eval2 x y (rows9Poly2 Om (R i) l) * free9 u l := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro l _ hl
      rw [hu_T l hl, mul_zero]
    rw [hsplit, Finset.sum_image (fun a _ b _ h => hC h)]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hw_mul⟩

def mkR6 (r4 r5 : Fin 13) : Fin 6 → Fin 13 :=
  fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => r4 | _ => r5

/-- Soundness bridge from `DimKerGe4` to the `(4+2)` block Laplace minor using precomputed `4×4` table `f4`. -/
lemma minor_laplace_eq_zero {K : Type} [Field K]
    (Om : Quadratic.I → Quadratic.I → Poly2) (G : Fin 13 → Fin 9 → Poly2)
    (hG : ∀ r c, rows9Poly2 Om r c = G r c)
    (x y : K) (h4 : DimKerGe4 (fun i j => eval2 x y (Om i j)))
    (C : Fin 6 → Fin 9) (hC : Function.Injective C)
    (f4 : Fin 15 → Poly2)
    (hf4 : ∀ k : Fin 15,
      det4Laplace (fun i j => G ⟨i.val, by omega⟩ (C (comp4Col k j))) = f4 k)
    (r4 r5 : Fin 13) :
    eval2 x y (det6Laplace f4 (fun j => G r4 (C j)) (fun j => G r5 (C j))) = 0 := by
  let M : Fin 6 → Fin 6 → Poly2 := fun i j => G (mkR6 r4 r5 i) (C j)
  have hM4 : M 4 = fun j => G r4 (C j) := rfl
  have hM5 : M 5 = fun j => G r5 (C j) := rfl
  have htop : ∀ k : Fin 15,
      f4 k = det4Laplace (fun i j => M ⟨i.val, by omega⟩ (comp4Col k j)) := by
    intro k
    rw [← hf4 k]
    congr 1; funext i j
    fin_cases i <;> rfl
  rw [← hM4, ← hM5, eval2_det6Laplace x y M f4 htop]
  have hdet := minor_det_eq_zero_of_dimKerGe4 Om x y h4 (mkR6 r4 r5) C hC
  simpa [M, hG] using hdet

/-! ### 4. Precomputed Exact `rows9` Tables, Shared `4 × 4` Minors, and `decide +kernel` Certificates -/

def OmM0 : Quadratic.I → Quadratic.I → Poly2 := fun i j =>
  let v := M0Z i j; if v == 0 then [] else [(0, 0, v)]

def OmU0 : Quadratic.I → Quadratic.I → Poly2 := fun i j =>
  let a := M0Z i j; let b := M1Z i j
  pAdd (if b == 0 then [] else [(0, 0, b)]) (if a == 0 then [] else [(1, 0, a)])

def OmU1 : Quadratic.I → Quadratic.I → Poly2 := fun i j =>
  let a := M0Z i j; let b := M1Z i j; let c := M2Z i j
  pAdd (if c == 0 then [] else [(0, 0, c)])
    (pAdd (if b == 0 then [] else [(0, 1, b)]) (if a == 0 then [] else [(1, 0, a)]))

lemma eval2_int_ite {K : Type} [Field K] (x y : K) (dx dy : Nat) (v : Int) :
    eval2 x y (if v == 0 then [] else [(dx, dy, v)]) = (v : K) * x ^ dx * y ^ dy := by
  split_ifs with hv
  · have h0 : v = 0 := beq_iff_eq.mp hv; simp [eval2, h0]
  · simp [eval2]

lemma eval2_OmM0 {K : Type} [Field K] :
    (fun i j => eval2 (0 : K) 0 (OmM0 i j)) = netP 1 0 0 0 := by
  funext i j
  simp only [OmM0, eval2_int_ite, netP, pow_zero, mul_one, mul_zero, add_zero]

lemma eval2_OmU0 {K : Type} [Field K] (x : K) :
    (fun i j => eval2 x 0 (OmU0 i j)) = netP x 1 0 0 := by
  funext i j
  simp only [OmU0, eval2_pAdd, eval2_int_ite, netP, pow_zero, pow_one, mul_one, mul_zero, add_zero]
  ring

lemma eval2_OmU1 {K : Type} [Field K] (x y : K) :
    (fun i j => eval2 x y (OmU1 i j)) = netP x y 1 0 := by
  funext i j
  simp only [OmU1, eval2_pAdd, eval2_int_ite, netP, pow_zero, pow_one, mul_one, mul_zero, add_zero]
  ring

lemma rows9_of_staged (Om : Quadratic.I → Quadratic.I → Poly2)
    (r0 r1 r2 r3 : Fin 12 → Poly2) (G : Fin 13 → Fin 9 → Poly2)
    (h0 : ∀ u, vmPoly2 obs0Row Om 2 u = r0 u)
    (h1 : ∀ u, vmPoly2 r0 Om 0 u = r1 u)
    (h2 : ∀ u, vmPoly2 r0 Om 1 u = r2 u)
    (h3 : ∀ u, vmPoly2 r0 Om 2 u = r3 u)
    (g0 : ∀ c, to9Poly2 r0 c = G 0 c)
    (g1 : ∀ c, to9Poly2 r1 c = G 1 c)
    (g2 : ∀ c, to9Poly2 r2 c = G 2 c)
    (g3 : ∀ c, to9Poly2 r3 c = G 3 c)
    (g4 : ∀ c, to9Poly2 (vmPoly2 r1 Om 0) c = G 4 c)
    (g5 : ∀ c, to9Poly2 (vmPoly2 r1 Om 1) c = G 5 c)
    (g6 : ∀ c, to9Poly2 (vmPoly2 r1 Om 2) c = G 6 c)
    (g7 : ∀ c, to9Poly2 (vmPoly2 r2 Om 0) c = G 7 c)
    (g8 : ∀ c, to9Poly2 (vmPoly2 r2 Om 1) c = G 8 c)
    (g9 : ∀ c, to9Poly2 (vmPoly2 r2 Om 2) c = G 9 c)
    (g10 : ∀ c, to9Poly2 (vmPoly2 r3 Om 0) c = G 10 c)
    (g11 : ∀ c, to9Poly2 (vmPoly2 r3 Om 1) c = G 11 c)
    (g12 : ∀ c, to9Poly2 (vmPoly2 r3 Om 2) c = G 12 c) :
    ∀ r c, rows9Poly2 Om r c = G r c := by
  have hr0 : vmPoly2 obs0Row Om 2 = r0 := funext h0
  have hr1 : vmPoly2 r0 Om 0 = r1 := funext h1
  have hr2 : vmPoly2 r0 Om 1 = r2 := funext h2
  have hr3 : vmPoly2 r0 Om 2 = r3 := funext h3
  intro r c
  fin_cases r <;> simp only [rows9Poly2, row12Poly2, hr0, hr1, hr2, hr3]
  · exact g0 c
  · exact g1 c
  · exact g2 c
  · exact g3 c
  · exact g4 c
  · exact g5 c
  · exact g6 c
  · exact g7 c
  · exact g8 c
  · exact g9 c
  · exact g10 c
  · exact g11 c
  · exact g12 c

def rowsM0Lit (r : Fin 13) (c : Fin 9) : Poly2 :=
  match r.val, c.val with
  | 0, 0 => [(0, 0, -3)] | 0, 2 => [(0, 0, 1)] | 0, 3 => [(0, 0, 2)] | 0, 5 => [(0, 0, -2)] | 0, 6 => [(0, 0, 2)] | 0, 8 => [(0, 0, -4)]
  | 1, 0 => [(0, 0, 6)] | 1, 2 => [(0, 0, -22)] | 1, 3 => [(0, 0, -6)] | 1, 5 => [(0, 0, 12)] | 1, 6 => [(0, 0, -4)] | 1, 8 => [(0, 0, 8)]
  | 2, 0 => [(0, 0, -2)] | 2, 2 => [(0, 0, 8)] | 2, 3 => [(0, 0, 2)] | 2, 5 => [(0, 0, -2)] | 2, 8 => [(0, 0, 4)]
  | 3, 0 => [(0, 0, -9)] | 3, 2 => [(0, 0, 3)] | 3, 3 => [(0, 0, 7)] | 3, 5 => [(0, 0, 1)] | 3, 6 => [(0, 0, 6)] | 3, 8 => [(0, 0, 8)]
  | 4, 0 => [(0, 0, -12)] | 4, 2 => [(0, 0, 4)] | 4, 3 => [(0, 0, 16)] | 4, 5 => [(0, 0, -32)] | 4, 6 => [(0, 0, 8)] | 4, 8 => [(0, 0, -16)]
  | 5, 0 => [(0, 0, 4)] | 5, 2 => [(0, 0, 4)] | 5, 3 => [(0, 0, -8)] | 5, 5 => [(0, 0, 8)] | 5, 8 => [(0, 0, -8)]
  | 6, 0 => [(0, 0, 18)] | 6, 2 => [(0, 0, -6)] | 6, 3 => [(0, 0, -20)] | 6, 5 => [(0, 0, 20)] | 6, 6 => [(0, 0, -12)] | 6, 8 => [(0, 0, 24)]
  | 7, 0 => [(0, 0, 6)] | 7, 2 => [(0, 0, 18)] | 7, 3 => [(0, 0, -8)] | 7, 5 => [(0, 0, 8)] | 7, 6 => [(0, 0, -4)] | 7, 8 => [(0, 0, 8)]
  | 8, 0 => [(0, 0, -2)] | 8, 2 => [(0, 0, -8)] | 8, 3 => [(0, 0, 4)] | 8, 5 => [(0, 0, -4)] | 8, 8 => [(0, 0, -4)]
  | 9, 0 => [(0, 0, -15)] | 9, 2 => [(0, 0, 5)] | 9, 3 => [(0, 0, 14)] | 9, 5 => [(0, 0, -20)] | 9, 6 => [(0, 0, 10)] | 9, 8 => [(0, 0, -40)]
  | 10, 0 => [(0, 0, 18)] | 10, 2 => [(0, 0, -6)] | 10, 3 => [(0, 0, -20)] | 10, 5 => [(0, 0, 20)] | 10, 6 => [(0, 0, -12)] | 10, 8 => [(0, 0, 24)]
  | 11, 0 => [(0, 0, -6)] | 11, 2 => [(0, 0, 4)] | 11, 3 => [(0, 0, 8)] | 11, 5 => [(0, 0, -8)] | 11, 8 => [(0, 0, -8)]
  | 12, 0 => [(0, 0, -27)] | 12, 2 => [(0, 0, 9)] | 12, 3 => [(0, 0, 24)] | 12, 5 => [(0, 0, -18)] | 12, 6 => [(0, 0, 18)] | 12, 8 => [(0, 0, -36)]
  | _, _ => []

def r0_M0 (u : Fin 12) : Poly2 :=
  match u.val with
  | 0 => []
  | 1 => []
  | 2 => [(0, 0, 1)]
  | 3 => [(0, 0, 3)]
  | 4 => [(0, 0, 1)]
  | 5 => []
  | 6 => [(0, 0, -2)]
  | 7 => [(0, 0, -1)]
  | 8 => []
  | 9 => []
  | 10 => [(0, 0, -4)]
  | _ => [(0, 0, -2)]
def r1_M0 (u : Fin 12) : Poly2 :=
  match u.val with
  | 0 => []
  | 1 => []
  | 2 => [(0, 0, -22)]
  | 3 => [(0, 0, -6)]
  | 4 => [(0, 0, -2)]
  | 5 => []
  | 6 => [(0, 0, 12)]
  | 7 => [(0, 0, 4)]
  | 8 => []
  | 9 => []
  | 10 => [(0, 0, 8)]
  | _ => [(0, 0, 4)]
def r2_M0 (u : Fin 12) : Poly2 :=
  match u.val with
  | 0 => [(0, 0, 3)]
  | 1 => []
  | 2 => [(0, 0, 8)]
  | 3 => [(0, 0, 5)]
  | 4 => []
  | 5 => []
  | 6 => [(0, 0, -2)]
  | 7 => [(0, 0, -2)]
  | 8 => [(0, 0, -2)]
  | 9 => []
  | 10 => [(0, 0, 4)]
  | _ => [(0, 0, -2)]
def r3_M0 (u : Fin 12) : Poly2 :=
  match u.val with
  | 0 => []
  | 1 => []
  | 2 => [(0, 0, 3)]
  | 3 => [(0, 0, 9)]
  | 4 => [(0, 0, 3)]
  | 5 => []
  | 6 => [(0, 0, 1)]
  | 7 => [(0, 0, -4)]
  | 8 => []
  | 9 => []
  | 10 => [(0, 0, 8)]
  | _ => [(0, 0, -6)]
lemma rows9_OmM0_eq : ∀ r c, rows9Poly2 OmM0 r c = rowsM0Lit r c :=
  rows9_of_staged OmM0 r0_M0 r1_M0 r2_M0 r3_M0 rowsM0Lit
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

def rowsU0Lit (r : Fin 13) (c : Fin 9) : Poly2 :=
  match r.val, c.val with
  | 0, 0 => [(0, 0, -2), (1, 0, -3)] | 0, 2 => [(1, 0, 1)] | 0, 3 => [(0, 0, 2), (1, 0, 2)] | 0, 4 => [(0, 0, 1)] | 0, 5 => [(0, 0, -1), (1, 0, -2)] | 0, 6 => [(0, 0, 2), (1, 0, 2)] | 0, 8 => [(0, 0, -2), (1, 0, -4)]
  | 1, 0 => [(0, 0, 4), (1, 0, 10), (2, 0, 6)] | 1, 2 => [(0, 0, -8), (1, 0, -26), (2, 0, -22)] | 1, 3 => [(0, 0, -12), (1, 0, -24), (2, 0, -6)] | 1, 4 => [(0, 0, -6), (1, 0, -6)] | 1, 5 => [(0, 0, 6), (1, 0, 18), (2, 0, 12)] | 1, 6 => [(0, 0, -4), (1, 0, -8), (2, 0, -4)] | 1, 8 => [(0, 0, 4), (1, 0, 12), (2, 0, 8)]
  | 2, 0 => [(0, 0, -2), (1, 0, -1), (2, 0, -2)] | 2, 1 => [(0, 0, 4), (1, 0, 6)] | 2, 2 => [(0, 0, 4), (1, 0, 11), (2, 0, 8)] | 2, 3 => [(0, 0, 2), (1, 0, 4), (2, 0, 2)] | 2, 4 => [(0, 0, 1), (1, 0, 1)] | 2, 5 => [(0, 0, -1), (1, 0, -3), (2, 0, -2)] | 2, 6 => [(0, 0, -6), (1, 0, -12)] | 2, 7 => [(0, 0, -4), (1, 0, -4)] | 2, 8 => [(0, 0, 2), (1, 0, 6), (2, 0, 4)]
  | 3, 0 => [(0, 0, -4), (1, 0, -12), (2, 0, -9)] | 3, 2 => [(1, 0, 2), (2, 0, 3)] | 3, 3 => [(0, 0, 4), (1, 0, 14), (2, 0, 7)] | 3, 4 => [(0, 0, 6), (1, 0, 9)] | 3, 5 => [(0, 0, 2), (1, 0, 3), (2, 0, 1)] | 3, 6 => [(0, 0, 4), (1, 0, 10), (2, 0, 6)] | 3, 8 => [(0, 0, 4), (1, 0, 10), (2, 0, 8)]
  | 4, 0 => [(0, 0, -8), (1, 0, -28), (2, 0, -32), (3, 0, -12)] | 4, 2 => [(1, 0, 4), (2, 0, 8), (3, 0, 4)] | 4, 3 => [(0, 0, 56), (1, 0, 168), (2, 0, 128), (3, 0, 16)] | 4, 4 => [(0, 0, 28), (1, 0, 56), (2, 0, 28)] | 4, 5 => [(0, 0, -28), (1, 0, -112), (2, 0, -128), (3, 0, -32)] | 4, 6 => [(0, 0, 8), (1, 0, 24), (2, 0, 24), (3, 0, 8)] | 4, 8 => [(0, 0, -8), (1, 0, -32), (2, 0, -40), (3, 0, -16)]
  | 5, 0 => [(0, 0, -20), (1, 0, -74), (2, 0, -62), (3, 0, 4)] | 5, 1 => [(0, 0, -16), (1, 0, -40), (2, 0, -24)] | 5, 2 => [(1, 0, 6), (2, 0, 14), (3, 0, 4)] | 5, 3 => [(0, 0, -12), (1, 0, -36), (2, 0, -32), (3, 0, -8)] | 5, 4 => [(0, 0, -6), (1, 0, -12), (2, 0, -10)] | 5, 5 => [(0, 0, 6), (1, 0, 24), (2, 0, 28), (3, 0, 8)] | 5, 6 => [(0, 0, 28), (1, 0, 84), (2, 0, 56)] | 5, 7 => [(0, 0, 16), (1, 0, 32), (2, 0, 16)] | 5, 8 => [(0, 0, -12), (1, 0, -48), (2, 0, -52), (3, 0, -8)]
  | 6, 0 => [(0, 0, 8), (1, 0, 32), (2, 0, 42), (3, 0, 18)] | 6, 2 => [(1, 0, -4), (2, 0, -10), (3, 0, -6)] | 6, 3 => [(0, 0, -32), (1, 0, -124), (2, 0, -122), (3, 0, -20)] | 6, 4 => [(0, 0, -28), (1, 0, -70), (2, 0, -42)] | 6, 5 => [(0, 0, 4), (1, 0, 30), (2, 0, 52), (3, 0, 20)] | 6, 6 => [(0, 0, -8), (1, 0, -28), (2, 0, -32), (3, 0, -12)] | 6, 8 => [(0, 0, 8), (1, 0, 36), (2, 0, 52), (3, 0, 24)]
  | 7, 0 => [(0, 0, -20), (1, 0, -66), (2, 0, -52), (3, 0, 6)] | 7, 1 => [(0, 0, -8), (1, 0, -20), (2, 0, -12)] | 7, 2 => [(0, 0, 8), (1, 0, 34), (2, 0, 48), (3, 0, 18)] | 7, 3 => [(0, 0, -12), (1, 0, -36), (2, 0, -32), (3, 0, -8)] | 7, 4 => [(0, 0, -6), (1, 0, -12), (2, 0, -10)] | 7, 5 => [(0, 0, 6), (1, 0, 24), (2, 0, 28), (3, 0, 8)] | 7, 6 => [(0, 0, 12), (1, 0, 36), (2, 0, 20), (3, 0, -4)] | 7, 7 => [(0, 0, 8), (1, 0, 16), (2, 0, 8)] | 7, 8 => [(0, 0, -4), (1, 0, -16), (2, 0, -12), (3, 0, 8)]
  | 8, 0 => [(0, 0, 22), (1, 0, 73), (2, 0, 56), (3, 0, -2)] | 8, 1 => [(0, 0, 20), (1, 0, 44), (2, 0, 27)] | 8, 2 => [(0, 0, -4), (1, 0, -19), (2, 0, -27), (3, 0, -8)] | 8, 3 => [(0, 0, 2), (1, 0, 6), (2, 0, 8), (3, 0, 4)] | 8, 4 => [(0, 0, 1), (1, 0, 2), (2, 0, 2)] | 8, 5 => [(0, 0, -1), (1, 0, -4), (2, 0, -6), (3, 0, -4)] | 8, 6 => [(0, 0, -14), (1, 0, -42), (2, 0, -28)] | 8, 7 => [(0, 0, -8), (1, 0, -16), (2, 0, -14)] | 8, 8 => [(0, 0, 6), (1, 0, 24), (2, 0, 22), (3, 0, -4)]
  | 9, 0 => [(0, 0, -8), (1, 0, -22), (2, 0, -25), (3, 0, -15)] | 9, 1 => [(0, 0, 8), (1, 0, 24), (2, 0, 18)] | 9, 2 => [(1, 0, 4), (2, 0, 7), (3, 0, 5)] | 9, 3 => [(0, 0, 24), (1, 0, 78), (2, 0, 71), (3, 0, 14)] | 9, 4 => [(0, 0, 16), (1, 0, 35), (2, 0, 21)] | 9, 5 => [(0, 0, -8), (1, 0, -35), (2, 0, -48), (3, 0, -20)] | 9, 6 => [(0, 0, 16), (1, 0, 42), (2, 0, 40), (3, 0, 10)] | 9, 7 => [(0, 0, -8), (1, 0, -20), (2, 0, -12)] | 9, 8 => [(0, 0, -16), (1, 0, -62), (2, 0, -82), (3, 0, -40)]
  | 10, 0 => [(0, 0, 8), (1, 0, 32), (2, 0, 42), (3, 0, 18)] | 10, 2 => [(1, 0, -4), (2, 0, -10), (3, 0, -6)] | 10, 3 => [(0, 0, -32), (1, 0, -124), (2, 0, -122), (3, 0, -20)] | 10, 4 => [(0, 0, -28), (1, 0, -70), (2, 0, -42)] | 10, 5 => [(0, 0, 4), (1, 0, 30), (2, 0, 52), (3, 0, 20)] | 10, 6 => [(0, 0, -8), (1, 0, -28), (2, 0, -32), (3, 0, -12)] | 10, 8 => [(0, 0, 8), (1, 0, 36), (2, 0, 52), (3, 0, 24)]
  | 11, 0 => [(0, 0, -4), (2, 0, 5), (3, 0, -6)] | 11, 1 => [(0, 0, 16), (1, 0, 48), (2, 0, 36)] | 11, 2 => [(1, 0, 2), (2, 0, 3), (3, 0, 4)] | 11, 3 => [(0, 0, 12), (1, 0, 42), (2, 0, 41), (3, 0, 8)] | 11, 4 => [(0, 0, 10), (1, 0, 23), (2, 0, 15)] | 11, 5 => [(0, 0, -2), (1, 0, -11), (2, 0, -18), (3, 0, -8)] | 11, 6 => [(0, 0, -4), (1, 0, -26), (2, 0, -24)] | 11, 7 => [(0, 0, -16), (1, 0, -40), (2, 0, -24)] | 11, 8 => [(0, 0, -4), (1, 0, -10), (2, 0, -10), (3, 0, -8)]
  | 12, 0 => [(0, 0, -8), (1, 0, -36), (2, 0, -54), (3, 0, -27)] | 12, 2 => [(1, 0, 4), (2, 0, 12), (3, 0, 9)] | 12, 3 => [(0, 0, 8), (1, 0, 56), (2, 0, 82), (3, 0, 24)] | 12, 4 => [(0, 0, 28), (1, 0, 84), (2, 0, 63)] | 12, 5 => [(0, 0, -4), (1, 0, -20), (2, 0, -37), (3, 0, -18)] | 12, 6 => [(0, 0, 8), (1, 0, 32), (2, 0, 42), (3, 0, 18)] | 12, 8 => [(0, 0, -8), (1, 0, -40), (2, 0, -66), (3, 0, -36)]
  | _, _ => []

def r0_U0 (u : Fin 12) : Poly2 :=
  match u.val with
  | 0 => []
  | 1 => []
  | 2 => [(1, 0, 1)]
  | 3 => [(0, 0, 2), (1, 0, 3)]
  | 4 => [(0, 0, 1), (1, 0, 1)]
  | 5 => [(0, 0, 1)]
  | 6 => [(0, 0, -1), (1, 0, -2)]
  | 7 => [(0, 0, -1), (1, 0, -1)]
  | 8 => []
  | 9 => []
  | 10 => [(0, 0, -2), (1, 0, -4)]
  | _ => [(0, 0, -2), (1, 0, -2)]
def r1_U0 (u : Fin 12) : Poly2 :=
  match u.val with
  | 0 => []
  | 1 => []
  | 2 => [(0, 0, -8), (1, 0, -26), (2, 0, -22)]
  | 3 => [(0, 0, -4), (1, 0, -10), (2, 0, -6)]
  | 4 => [(0, 0, -6), (1, 0, -12), (2, 0, -2)]
  | 5 => [(0, 0, -6), (1, 0, -6)]
  | 6 => [(0, 0, 6), (1, 0, 18), (2, 0, 12)]
  | 7 => [(0, 0, 6), (1, 0, 12), (2, 0, 4)]
  | 8 => []
  | 9 => []
  | 10 => [(0, 0, 4), (1, 0, 12), (2, 0, 8)]
  | _ => [(0, 0, 4), (1, 0, 8), (2, 0, 4)]
def r2_U0 (u : Fin 12) : Poly2 :=
  match u.val with
  | 0 => [(0, 0, 2), (1, 0, 6), (2, 0, 3)]
  | 1 => [(0, 0, 4), (1, 0, 6)]
  | 2 => [(0, 0, 4), (1, 0, 11), (2, 0, 8)]
  | 3 => [(0, 0, 4), (1, 0, 7), (2, 0, 5)]
  | 4 => [(0, 0, 1), (1, 0, 2)]
  | 5 => [(0, 0, 1), (1, 0, 1)]
  | 6 => [(0, 0, -1), (1, 0, -3), (2, 0, -2)]
  | 7 => [(0, 0, -1), (1, 0, -2), (2, 0, -2)]
  | 8 => [(0, 0, -4), (1, 0, -8), (2, 0, -2)]
  | 9 => [(0, 0, -4), (1, 0, -4)]
  | 10 => [(0, 0, 2), (1, 0, 6), (2, 0, 4)]
  | _ => [(0, 0, 2), (1, 0, 4), (2, 0, -2)]
def r3_U0 (u : Fin 12) : Poly2 :=
  match u.val with
  | 0 => []
  | 1 => []
  | 2 => [(1, 0, 2), (2, 0, 3)]
  | 3 => [(0, 0, 4), (1, 0, 12), (2, 0, 9)]
  | 4 => [(0, 0, 2), (1, 0, 7), (2, 0, 3)]
  | 5 => [(0, 0, 6), (1, 0, 9)]
  | 6 => [(0, 0, 2), (1, 0, 3), (2, 0, 1)]
  | 7 => [(0, 0, -2), (1, 0, -7), (2, 0, -4)]
  | 8 => []
  | 9 => []
  | 10 => [(0, 0, 4), (1, 0, 10), (2, 0, 8)]
  | _ => [(0, 0, -4), (1, 0, -10), (2, 0, -6)]
lemma rows9_OmU0_eq : ∀ r c, rows9Poly2 OmU0 r c = rowsU0Lit r c :=
  rows9_of_staged OmU0 r0_U0 r1_U0 r2_U0 r3_U0 rowsU0Lit
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

def rowsU1Lit (r : Fin 13) (c : Fin 9) : Poly2 :=
  match r.val, c.val with
  | 0, 0 => [(0, 0, -1), (0, 1, -2), (1, 0, -3)] | 0, 1 => [(0, 0, 1)] | 0, 2 => [(0, 0, -1), (1, 0, 1)] | 0, 3 => [(0, 0, 1), (0, 1, 2), (1, 0, 2)] | 0, 4 => [(0, 1, 1)] | 0, 5 => [(0, 0, 1), (0, 1, -1), (1, 0, -2)] | 0, 6 => [(0, 1, 2), (1, 0, 2)] | 0, 7 => [(0, 0, -1)] | 0, 8 => [(0, 0, 1), (0, 1, -2), (1, 0, -4)]
  | 1, 0 => [(0, 1, -4), (0, 2, 4), (1, 0, -7), (1, 1, 10), (2, 0, 6)] | 1, 1 => [(0, 0, 1), (0, 1, -2), (1, 0, -1)] | 1, 2 => [(0, 0, 2), (0, 1, -2), (0, 2, -8), (1, 0, -4), (1, 1, -26), (2, 0, -22)] | 1, 3 => [(0, 0, 2), (0, 1, -6), (0, 2, -12), (1, 0, -11), (1, 1, -24), (2, 0, -6)] | 1, 4 => [(0, 0, -2), (0, 1, -5), (0, 2, -6), (1, 0, -3), (1, 1, -6)] | 1, 5 => [(0, 0, -3), (0, 1, 3), (0, 2, 6), (1, 0, 8), (1, 1, 18), (2, 0, 12)] | 1, 6 => [(0, 1, -2), (0, 2, -4), (1, 0, -2), (1, 1, -8), (2, 0, -4)] | 1, 7 => [(0, 0, 1), (0, 1, 2), (1, 0, 2)] | 1, 8 => [(0, 0, -1), (0, 2, 4), (1, 0, 2), (1, 1, 12), (2, 0, 8)]
  | 2, 0 => [(0, 0, -3), (0, 2, -2), (1, 0, 6), (1, 1, -1), (2, 0, -2)] | 2, 1 => [(0, 0, 2), (0, 1, 7), (0, 2, 4), (1, 0, 5), (1, 1, 6)] | 2, 2 => [(0, 2, 4), (1, 0, -1), (1, 1, 11), (2, 0, 8)] | 2, 3 => [(0, 1, 1), (0, 2, 2), (1, 0, 1), (1, 1, 4), (2, 0, 2)] | 2, 4 => [(0, 2, 1), (1, 1, 1)] | 2, 5 => [(0, 1, 1), (0, 2, -1), (1, 0, 1), (1, 1, -3), (2, 0, -2)] | 2, 6 => [(0, 0, 3), (0, 1, -2), (0, 2, -6), (1, 0, -7), (1, 1, -12)] | 2, 7 => [(0, 0, -2), (0, 1, -5), (0, 2, -4), (1, 0, -4), (1, 1, -4)] | 2, 8 => [(0, 0, -2), (0, 1, 5), (0, 2, 2), (1, 0, 9), (1, 1, 6), (2, 0, 4)]
  | 3, 0 => [(0, 0, -1), (0, 1, -4), (0, 2, -4), (1, 0, -6), (1, 1, -12), (2, 0, -9)] | 3, 1 => [(0, 0, 1), (0, 1, 2), (1, 0, 3)] | 3, 2 => [(0, 0, -1), (0, 1, -2), (1, 0, -2), (1, 1, 2), (2, 0, 3)] | 3, 3 => [(0, 0, -2), (0, 1, 5), (0, 2, 4), (1, 0, 12), (1, 1, 14), (2, 0, 7)] | 3, 4 => [(0, 0, 2), (0, 1, 7), (0, 2, 6), (1, 0, 4), (1, 1, 9)] | 3, 5 => [(0, 0, 1), (0, 1, 2), (0, 2, 2), (1, 0, 1), (1, 1, 3), (2, 0, 1)] | 3, 6 => [(0, 0, 1), (0, 1, 10), (0, 2, 4), (1, 0, 14), (1, 1, 10), (2, 0, 6)] | 3, 7 => [(0, 0, -3), (0, 1, -2), (1, 0, -4)] | 3, 8 => [(0, 1, 4), (0, 2, 4), (1, 0, 4), (1, 1, 10), (2, 0, 8)]
  | 4, 0 => [(0, 0, 7), (0, 1, -16), (0, 2, -12), (0, 3, -8), (1, 0, -25), (1, 1, -44), (1, 2, -28), (2, 0, -46), (2, 1, -32), (3, 0, -12)] | 4, 1 => [(0, 1, 4), (0, 2, 4), (1, 0, 10), (1, 1, 4)] | 4, 2 => [(0, 0, 2), (0, 1, 2), (0, 2, -20), (1, 0, 1), (1, 1, -60), (1, 2, 4), (2, 0, -46), (2, 1, 8), (3, 0, 4)] | 4, 3 => [(0, 0, -14), (0, 1, 10), (0, 2, 52), (0, 3, 56), (1, 0, 44), (1, 1, 156), (1, 2, 168), (2, 0, 88), (2, 1, 128), (3, 0, 16)] | 4, 4 => [(0, 0, -1), (0, 1, 21), (0, 2, 44), (0, 3, 28), (1, 0, 24), (1, 1, 72), (1, 2, 56), (2, 0, 20), (2, 1, 28)] | 4, 5 => [(0, 0, -1), (0, 1, 13), (0, 2, -4), (0, 3, -28), (1, 0, 20), (1, 1, -36), (1, 2, -112), (2, 0, -46), (2, 1, -128), (3, 0, -32)] | 4, 6 => [(0, 1, -2), (0, 2, 8), (0, 3, 8), (1, 0, -2), (1, 1, 20), (1, 2, 24), (2, 0, 12), (2, 1, 24), (3, 0, 8)] | 4, 7 => [(0, 0, 1), (0, 1, -4), (0, 2, -4), (1, 0, -6), (1, 1, -8), (2, 0, -4)] | 4, 8 => [(0, 0, -1), (0, 1, 6), (0, 2, -4), (0, 3, -8), (1, 0, 10), (1, 1, -20), (1, 2, -32), (2, 0, -20), (2, 1, -40), (3, 0, -16)]
  | 5, 0 => [(0, 0, 3), (0, 1, 5), (0, 2, -18), (0, 3, -20), (1, 0, -14), (1, 1, -65), (1, 2, -74), (2, 0, -38), (2, 1, -62), (3, 0, 4)] | 5, 1 => [(0, 0, 2), (0, 1, -14), (0, 2, -26), (0, 3, -16), (1, 0, -14), (1, 1, -45), (1, 2, -40), (2, 0, -18), (2, 1, -24)] | 5, 2 => [(0, 1, -8), (0, 2, 4), (1, 0, -14), (1, 1, 20), (1, 2, 6), (2, 0, 26), (2, 1, 14), (3, 0, 4)] | 5, 3 => [(0, 0, 4), (0, 1, 1), (0, 2, -8), (0, 3, -12), (1, 0, -2), (1, 1, -27), (1, 2, -36), (2, 0, -20), (2, 1, -32), (3, 0, -8)] | 5, 4 => [(0, 0, -2), (0, 1, -9), (0, 2, -13), (0, 3, -6), (1, 0, -7), (1, 1, -16), (1, 2, -12), (2, 0, -6), (2, 1, -10)] | 5, 5 => [(0, 0, 2), (0, 1, -5), (0, 2, -3), (0, 3, 6), (1, 0, -9), (1, 1, -1), (1, 2, 24), (2, 0, 6), (2, 1, 28), (3, 0, 8)] | 5, 6 => [(0, 0, -9), (0, 1, 8), (0, 2, 26), (0, 3, 28), (1, 0, 31), (1, 1, 82), (1, 2, 84), (2, 0, 42), (2, 1, 56)] | 5, 7 => [(0, 1, 19), (0, 2, 30), (0, 3, 16), (1, 0, 18), (1, 1, 48), (1, 2, 32), (2, 0, 16), (2, 1, 16)] | 5, 8 => [(0, 0, 2), (0, 1, 1), (0, 2, -4), (0, 3, -12), (1, 0, -1), (1, 1, -20), (1, 2, -48), (2, 0, -22), (2, 1, -52), (3, 0, -8)]
  | 6, 0 => [(0, 0, -4), (0, 1, 2), (0, 2, 12), (0, 3, 8), (1, 0, 3), (1, 1, 34), (1, 2, 32), (2, 0, 27), (2, 1, 42), (3, 0, 18)] | 6, 1 => [(0, 0, 2), (0, 1, -4), (0, 2, -4), (1, 0, -5), (1, 1, -8), (2, 0, -3)] | 6, 2 => [(0, 0, -1), (0, 2, 4), (1, 0, 1), (1, 1, 10), (1, 2, -4), (2, 0, 6), (2, 1, -10), (3, 0, -6)] | 6, 3 => [(0, 0, 12), (0, 1, 5), (0, 2, -30), (0, 3, -32), (1, 0, -21), (1, 1, -114), (1, 2, -124), (2, 0, -76), (2, 1, -122), (3, 0, -20)] | 6, 4 => [(0, 0, -1), (0, 1, -25), (0, 2, -48), (0, 3, -28), (1, 0, -30), (1, 1, -85), (1, 2, -70), (2, 0, -27), (2, 1, -42)] | 6, 5 => [(0, 0, 3), (0, 1, -12), (0, 2, -6), (0, 3, 4), (1, 0, -23), (1, 1, 1), (1, 2, 30), (2, 0, 21), (2, 1, 52), (3, 0, 20)] | 6, 6 => [(0, 0, -3), (0, 1, 8), (0, 2, -8), (0, 3, -8), (1, 0, 12), (1, 1, -14), (1, 2, -28), (2, 1, -32), (3, 0, -12)] | 6, 7 => [(0, 0, -1), (0, 1, 4), (0, 2, 4), (1, 0, 4), (1, 1, 12), (2, 0, 8)] | 6, 8 => [(0, 1, -8), (0, 2, 12), (0, 3, 8), (1, 0, -12), (1, 1, 46), (1, 2, 36), (2, 0, 42), (2, 1, 52), (3, 0, 24)]
  | 7, 0 => [(0, 0, -1), (0, 1, 13), (0, 2, -12), (0, 3, -20), (1, 0, 12), (1, 1, -29), (1, 2, -66), (2, 0, -13), (2, 1, -52), (3, 0, 6)] | 7, 1 => [(0, 0, 3), (0, 2, -6), (0, 3, -8), (1, 0, -6), (1, 1, -13), (1, 2, -20), (2, 0, -10), (2, 1, -12)] | 7, 2 => [(0, 2, 22), (0, 3, 8), (1, 0, -7), (1, 1, 64), (1, 2, 34), (2, 0, 57), (2, 1, 48), (3, 0, 18)] | 7, 3 => [(0, 0, 3), (0, 1, -2), (0, 2, -4), (0, 3, -12), (1, 0, -7), (1, 1, -25), (1, 2, -36), (2, 0, -25), (2, 1, -32), (3, 0, -8)] | 7, 4 => [(0, 0, -2), (0, 1, -12), (0, 2, -15), (0, 3, -6), (1, 0, -8), (1, 1, -21), (1, 2, -12), (2, 0, -6), (2, 1, -10)] | 7, 5 => [(0, 0, 3), (0, 1, -11), (0, 2, -9), (0, 3, 6), (1, 0, -18), (1, 1, -16), (1, 2, 24), (2, 0, -3), (2, 1, 28), (3, 0, 8)] | 7, 6 => [(0, 0, -4), (0, 2, 2), (0, 3, 12), (1, 0, 9), (1, 1, 22), (1, 2, 36), (2, 0, 18), (2, 1, 20), (3, 0, -4)] | 7, 7 => [(0, 0, -1), (0, 1, 9), (0, 2, 14), (0, 3, 8), (1, 0, 12), (1, 1, 26), (1, 2, 16), (2, 0, 10), (2, 1, 8)] | 7, 8 => [(0, 0, -2), (0, 1, 1), (0, 2, 8), (0, 3, -4), (1, 0, 7), (1, 1, 18), (1, 2, -16), (2, 0, 2), (2, 1, -12), (3, 0, 8)]
  | 8, 0 => [(0, 0, -7), (0, 1, -18), (0, 2, 5), (0, 3, 22), (1, 0, -3), (1, 1, 39), (1, 2, 73), (2, 0, 33), (2, 1, 56), (3, 0, -2)] | 8, 1 => [(0, 0, 4), (0, 1, 27), (0, 2, 36), (0, 3, 20), (1, 0, 19), (1, 1, 54), (1, 2, 44), (2, 0, 21), (2, 1, 27)] | 8, 2 => [(0, 0, -3), (0, 1, 4), (0, 2, -6), (0, 3, -4), (1, 0, 14), (1, 1, -17), (1, 2, -19), (2, 0, -22), (2, 1, -27), (3, 0, -8)] | 8, 3 => [(0, 1, 2), (0, 2, 5), (0, 3, 2), (1, 0, 1), (1, 1, 8), (1, 2, 6), (2, 0, 4), (2, 1, 8), (3, 0, 4)] | 8, 4 => [(0, 2, 2), (0, 3, 1), (1, 1, 1), (1, 2, 2), (2, 1, 2)] | 8, 5 => [(0, 1, 2), (0, 2, -1), (0, 3, -1), (1, 0, 1), (1, 1, -3), (1, 2, -4), (2, 1, -6), (3, 0, -4)] | 8, 6 => [(0, 0, 7), (0, 1, 5), (0, 2, 8), (0, 3, -14), (1, 0, -3), (1, 1, -14), (1, 2, -42), (2, 0, -25), (2, 1, -28)] | 8, 7 => [(0, 0, -4), (0, 1, -23), (0, 2, -23), (0, 3, -8), (1, 0, -16), (1, 1, -33), (1, 2, -16), (2, 0, -14), (2, 1, -14)] | 8, 8 => [(0, 0, 5), (0, 1, -8), (0, 2, -17), (0, 3, 6), (1, 0, -20), (1, 1, -35), (1, 2, 24), (2, 0, -5), (2, 1, 22), (3, 0, -4)]
  | 9, 0 => [(0, 0, -4), (0, 1, -16), (0, 2, -22), (0, 3, -8), (1, 0, -11), (1, 1, -38), (1, 2, -22), (2, 0, -17), (2, 1, -25), (3, 0, -15)] | 9, 1 => [(0, 0, 1), (0, 1, 16), (0, 2, 20), (0, 3, 8), (1, 0, 20), (1, 1, 43), (1, 2, 24), (2, 0, 18), (2, 1, 18)] | 9, 2 => [(0, 0, -2), (0, 1, -5), (0, 2, -4), (1, 0, -1), (1, 1, -2), (1, 2, 4), (2, 0, -2), (2, 1, 7), (3, 0, 5)] | 9, 3 => [(0, 0, -3), (0, 1, -3), (0, 2, 21), (0, 3, 24), (1, 0, 5), (1, 1, 62), (1, 2, 78), (2, 0, 41), (2, 1, 71), (3, 0, 14)] | 9, 4 => [(0, 0, 2), (0, 1, 14), (0, 2, 25), (0, 3, 16), (1, 0, 10), (1, 1, 36), (1, 2, 35), (2, 0, 11), (2, 1, 21)] | 9, 5 => [(0, 0, -1), (0, 1, 9), (0, 2, -6), (0, 3, -8), (1, 0, 14), (1, 1, -23), (1, 2, -35), (2, 0, -22), (2, 1, -48), (3, 0, -20)] | 9, 6 => [(0, 0, 9), (0, 1, 1), (0, 2, 22), (0, 3, 16), (1, 0, -12), (1, 1, 24), (1, 2, 42), (2, 0, 4), (2, 1, 40), (3, 0, 10)] | 9, 7 => [(0, 0, -3), (0, 1, -23), (0, 2, -28), (0, 3, -8), (1, 0, -25), (1, 1, -52), (1, 2, -20), (2, 0, -17), (2, 1, -12)] | 9, 8 => [(0, 0, 4), (0, 1, 4), (0, 2, -30), (0, 3, -16), (1, 0, 1), (1, 1, -90), (1, 2, -62), (2, 0, -63), (2, 1, -82), (3, 0, -40)]
  | 10, 0 => [(0, 0, -4), (0, 1, 2), (0, 2, 12), (0, 3, 8), (1, 0, 3), (1, 1, 34), (1, 2, 32), (2, 0, 27), (2, 1, 42), (3, 0, 18)] | 10, 1 => [(0, 0, 2), (0, 1, -4), (0, 2, -4), (1, 0, -5), (1, 1, -8), (2, 0, -3)] | 10, 2 => [(0, 0, -1), (0, 2, 4), (1, 0, 1), (1, 1, 10), (1, 2, -4), (2, 0, 6), (2, 1, -10), (3, 0, -6)] | 10, 3 => [(0, 0, 12), (0, 1, 5), (0, 2, -30), (0, 3, -32), (1, 0, -21), (1, 1, -114), (1, 2, -124), (2, 0, -76), (2, 1, -122), (3, 0, -20)] | 10, 4 => [(0, 0, -1), (0, 1, -25), (0, 2, -48), (0, 3, -28), (1, 0, -30), (1, 1, -85), (1, 2, -70), (2, 0, -27), (2, 1, -42)] | 10, 5 => [(0, 0, 3), (0, 1, -12), (0, 2, -6), (0, 3, 4), (1, 0, -23), (1, 1, 1), (1, 2, 30), (2, 0, 21), (2, 1, 52), (3, 0, 20)] | 10, 6 => [(0, 0, -3), (0, 1, 8), (0, 2, -8), (0, 3, -8), (1, 0, 12), (1, 1, -14), (1, 2, -28), (2, 1, -32), (3, 0, -12)] | 10, 7 => [(0, 0, -1), (0, 1, 4), (0, 2, 4), (1, 0, 4), (1, 1, 12), (2, 0, 8)] | 10, 8 => [(0, 1, -8), (0, 2, 12), (0, 3, 8), (1, 0, -12), (1, 1, 46), (1, 2, 36), (2, 0, 42), (2, 1, 52), (3, 0, 24)]
  | 11, 0 => [(0, 0, -6), (0, 1, -16), (0, 2, -18), (0, 3, -4), (1, 0, -6), (1, 1, -11), (2, 0, 10), (2, 1, 5), (3, 0, -6)] | 11, 1 => [(0, 0, 2), (0, 1, 24), (0, 2, 34), (0, 3, 16), (1, 0, 27), (1, 1, 72), (1, 2, 48), (2, 0, 29), (2, 1, 36)] | 11, 2 => [(0, 0, -1), (0, 1, 1), (1, 0, 4), (1, 1, 2), (1, 2, 2), (2, 0, -3), (2, 1, 3), (3, 0, 4)] | 11, 3 => [(0, 0, -4), (0, 1, -6), (0, 2, 9), (0, 3, 12), (1, 0, 1), (1, 1, 31), (1, 2, 42), (2, 0, 22), (2, 1, 41), (3, 0, 8)] | 11, 4 => [(0, 0, 2), (0, 1, 11), (0, 2, 17), (0, 3, 10), (1, 0, 8), (1, 1, 24), (1, 2, 23), (2, 0, 8), (2, 1, 15)] | 11, 5 => [(0, 0, -2), (0, 1, 4), (0, 3, -2), (1, 0, 9), (1, 1, -2), (1, 2, -11), (2, 0, -6), (2, 1, -18), (3, 0, -8)] | 11, 6 => [(0, 0, 12), (0, 1, 3), (0, 2, 2), (0, 3, -4), (1, 0, -12), (1, 1, -30), (1, 2, -26), (2, 0, -29), (2, 1, -24)] | 11, 7 => [(0, 0, -4), (0, 1, -27), (0, 2, -38), (0, 3, -16), (1, 0, -29), (1, 1, -70), (1, 2, -40), (2, 0, -24), (2, 1, -24)] | 11, 8 => [(0, 0, 1), (0, 1, 2), (0, 2, -12), (0, 3, -4), (1, 0, 2), (1, 1, -28), (1, 2, -10), (2, 0, -13), (2, 1, -10), (3, 0, -8)]
  | 12, 0 => [(0, 1, -4), (0, 2, -12), (0, 3, -8), (1, 0, -7), (1, 1, -38), (1, 2, -36), (2, 0, -30), (2, 1, -54), (3, 0, -27)] | 12, 1 => [(0, 1, 4), (0, 2, 4), (1, 0, 7), (1, 1, 12), (2, 0, 9)] | 12, 2 => [(0, 1, -4), (0, 2, -4), (1, 0, -7), (1, 1, -8), (1, 2, 4), (2, 0, -2), (2, 1, 12), (3, 0, 9)] | 12, 3 => [(0, 0, -10), (0, 1, -21), (0, 2, -8), (0, 3, 8), (1, 0, -2), (1, 1, 36), (1, 2, 56), (2, 0, 49), (2, 1, 82), (3, 0, 24)] | 12, 4 => [(0, 0, 3), (0, 1, 33), (0, 2, 52), (0, 3, 28), (1, 0, 39), (1, 1, 108), (1, 2, 84), (2, 0, 38), (2, 1, 63)] | 12, 5 => [(0, 0, -3), (0, 1, 7), (0, 2, 2), (0, 3, -4), (1, 0, 18), (1, 1, 4), (1, 2, -20), (2, 0, -9), (2, 1, -37), (3, 0, -18)] | 12, 6 => [(0, 0, 7), (0, 1, 2), (0, 2, 8), (0, 3, 8), (1, 0, 3), (1, 1, 22), (1, 2, 32), (2, 0, 8), (2, 1, 42), (3, 0, 18)] | 12, 7 => [(0, 0, -3), (0, 1, -4), (0, 2, -4), (1, 0, -9), (1, 1, -16), (2, 0, -15)] | 12, 8 => [(0, 0, 1), (0, 1, 12), (0, 2, -4), (0, 3, -8), (1, 0, 18), (1, 1, -26), (1, 2, -40), (2, 0, -31), (2, 1, -66), (3, 0, -36)]
  | _, _ => []

def r0_U1 (u : Fin 12) : Poly2 :=
  match u.val with
  | 0 => []
  | 1 => [(0, 0, 1)]
  | 2 => [(0, 0, -1), (1, 0, 1)]
  | 3 => [(0, 0, 1), (0, 1, 2), (1, 0, 3)]
  | 4 => [(0, 0, 1), (0, 1, 1), (1, 0, 1)]
  | 5 => [(0, 1, 1)]
  | 6 => [(0, 0, 1), (0, 1, -1), (1, 0, -2)]
  | 7 => [(0, 1, -1), (1, 0, -1)]
  | 8 => [(0, 0, -1)]
  | 9 => [(0, 0, -1)]
  | 10 => [(0, 0, 1), (0, 1, -2), (1, 0, -4)]
  | _ => [(0, 0, -1), (0, 1, -2), (1, 0, -2)]
def r1_U1 (u : Fin 12) : Poly2 :=
  match u.val with
  | 0 => [(0, 0, 1), (0, 1, -4), (1, 0, -7)]
  | 1 => [(0, 0, 1), (0, 1, -2), (1, 0, -1)]
  | 2 => [(0, 0, 2), (0, 1, -2), (0, 2, -8), (1, 0, -4), (1, 1, -26), (2, 0, -22)]
  | 3 => [(0, 0, 1), (0, 2, -4), (1, 1, -10), (2, 0, -6)]
  | 4 => [(0, 1, -3), (0, 2, -6), (1, 0, -6), (1, 1, -12), (2, 0, -2)]
  | 5 => [(0, 0, -2), (0, 1, -5), (0, 2, -6), (1, 0, -3), (1, 1, -6)]
  | 6 => [(0, 0, -3), (0, 1, 3), (0, 2, 6), (1, 0, 8), (1, 1, 18), (2, 0, 12)]
  | 7 => [(0, 0, -2), (0, 1, 3), (0, 2, 6), (1, 0, 5), (1, 1, 12), (2, 0, 4)]
  | 8 => [(0, 0, -1), (0, 1, 2), (1, 0, 4)]
  | 9 => [(0, 0, 1), (0, 1, 2), (1, 0, 2)]
  | 10 => [(0, 0, -1), (0, 2, 4), (1, 0, 2), (1, 1, 12), (2, 0, 8)]
  | _ => [(0, 0, -1), (0, 1, 4), (0, 2, 4), (1, 0, 6), (1, 1, 8), (2, 0, 4)]
def r2_U1 (u : Fin 12) : Poly2 :=
  match u.val with
  | 0 => [(0, 0, -1), (0, 1, 5), (0, 2, 2), (1, 0, 9), (1, 1, 6), (2, 0, 3)]
  | 1 => [(0, 0, 2), (0, 1, 7), (0, 2, 4), (1, 0, 5), (1, 1, 6)]
  | 2 => [(0, 2, 4), (1, 0, -1), (1, 1, 11), (2, 0, 8)]
  | 3 => [(0, 0, 2), (0, 1, 5), (0, 2, 4), (1, 0, 3), (1, 1, 7), (2, 0, 5)]
  | 4 => [(0, 1, -1), (0, 2, 1), (1, 1, 2)]
  | 5 => [(0, 2, 1), (1, 1, 1)]
  | 6 => [(0, 1, 1), (0, 2, -1), (1, 0, 1), (1, 1, -3), (2, 0, -2)]
  | 7 => [(0, 1, -2), (0, 2, -1), (1, 0, -1), (1, 1, -2), (2, 0, -2)]
  | 8 => [(0, 0, 1), (0, 1, -5), (0, 2, -4), (1, 0, -8), (1, 1, -8), (2, 0, -2)]
  | 9 => [(0, 0, -2), (0, 1, -5), (0, 2, -4), (1, 0, -4), (1, 1, -4)]
  | 10 => [(0, 0, -2), (0, 1, 5), (0, 2, 2), (1, 0, 9), (1, 1, 6), (2, 0, 4)]
  | _ => [(0, 0, -2), (0, 1, -3), (0, 2, 2), (1, 0, -1), (1, 1, 4), (2, 0, -2)]
def r3_U1 (u : Fin 12) : Poly2 :=
  match u.val with
  | 0 => [(0, 0, -1), (1, 0, 1)]
  | 1 => [(0, 0, 1), (0, 1, 2), (1, 0, 3)]
  | 2 => [(0, 0, -1), (0, 1, -2), (1, 0, -2), (1, 1, 2), (2, 0, 3)]
  | 3 => [(0, 1, 4), (0, 2, 4), (1, 0, 7), (1, 1, 12), (2, 0, 9)]
  | 4 => [(0, 1, 3), (0, 2, 2), (1, 0, 7), (1, 1, 7), (2, 0, 3)]
  | 5 => [(0, 0, 2), (0, 1, 7), (0, 2, 6), (1, 0, 4), (1, 1, 9)]
  | 6 => [(0, 0, 1), (0, 1, 2), (0, 2, 2), (1, 0, 1), (1, 1, 3), (2, 0, 1)]
  | 7 => [(0, 0, 2), (0, 1, -2), (0, 2, -2), (1, 0, -5), (1, 1, -7), (2, 0, -4)]
  | 8 => [(0, 0, 1), (0, 1, 2), (1, 0, 2)]
  | 9 => [(0, 0, -3), (0, 1, -2), (1, 0, -4)]
  | 10 => [(0, 1, 4), (0, 2, 4), (1, 0, 4), (1, 1, 10), (2, 0, 8)]
  | _ => [(0, 1, -8), (0, 2, -4), (1, 0, -12), (1, 1, -10), (2, 0, -6)]
lemma rows9_OmU1_eq : ∀ r c, rows9Poly2 OmU1 r c = rowsU1Lit r c :=
  rows9_of_staged OmU1 r0_U1 r1_U1 r2_U1 r3_U1 rowsU1Lit
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

-- Case 1: u = 0, y = 0, x = 1 (`m0`, det = 76800)
def C_m0 : Fin 6 → Fin 9 := fun i : Fin 6 => match i.val with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 5 | 4 => 6 | _ => 8
lemma C_m0_inj : Function.Injective C_m0 := by decide
def F4_m0 (k : Fin 15) : Poly2 :=
  match k.val with
  | 0 => [(0, 0, -304)]
  | 1 => [(0, 0, 160)]
  | 2 => [(0, 0, -800)]
  | 3 => [(0, 0, -88)]
  | 4 => [(0, 0, 288)]
  | 5 => [(0, 0, 640)]
  | 6 => [(0, 0, -160)]
  | 7 => [(0, 0, -200)]
  | 8 => [(0, 0, 88)]
  | 9 => [(0, 0, -1600)]
  | 10 => [(0, 0, -80)]
  | 11 => [(0, 0, 560)]
  | 12 => [(0, 0, -480)]
  | 13 => [(0, 0, 80)]
  | _ => [(0, 0, -164)]
lemma F4_m0_eq : ∀ k : Fin 15,
    det4Laplace (fun i j => rowsM0Lit ⟨i.val, by omega⟩ (C_m0 (comp4Col k j))) =
      F4_m0 k := by decide +kernel
lemma cert_m0 :
    det6Laplace F4_m0 (fun j => rowsM0Lit 4 (C_m0 j)) (fun j => rowsM0Lit 5 (C_m0 j)) =
      [(0, 0, 76800)] := by decide +kernel

-- Case 2: u = 0, y = 1 (`u0_cert`, 2 coprime 6x6 minors)
def C_u0_1 : Fin 6 → Fin 9 := fun i : Fin 6 => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 6 | _ => 8
def C_u0_2 : Fin 6 → Fin 9 := fun i : Fin 6 => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 5 | 4 => 6 | _ => 8
lemma C_u0_1_inj : Function.Injective C_u0_1 := by decide
lemma C_u0_2_inj : Function.Injective C_u0_2 := by decide
def F4_u0_1 (k : Fin 15) : Poly2 :=
  match k.val with
  | 0 => [(0, 0, -256), (1, 0, -1792), (2, 0, -4256), (3, 0, -3264), (4, 0, 1520), (5, 0, 2656), (6, 0, 304)]
  | 1 => [(0, 0, -512), (1, 0, -4096), (2, 0, -13120), (3, 0, -20800), (4, 0, -15584), (5, 0, -3072), (6, 0, 1440)]
  | 2 => [(0, 0, -512), (1, 0, -4608), (2, 0, -17728), (3, 0, -37376), (4, 0, -45728), (5, 0, -31264), (6, 0, -10080), (7, 0, -800)]
  | 3 => [(2, 0, -448), (3, 0, -2624), (4, 0, -5880), (5, 0, -5968), (6, 0, -2312)]
  | 4 => [(0, 0, 256), (1, 0, 1664), (2, 0, 4576), (3, 0, 7024), (4, 0, 6344), (5, 0, 2944), (6, 0, 312)]
  | 5 => [(0, 0, 256), (1, 0, 1664), (2, 0, 4352), (3, 0, 5696), (4, 0, 3712), (5, 0, 960)]
  | 6 => [(0, 0, 512), (1, 0, 3840), (2, 0, 11648), (3, 0, 17984), (4, 0, 14400), (5, 0, 5216), (6, 0, 480)]
  | 7 => [(0, 0, 256), (1, 0, 1664), (2, 0, 3936), (3, 0, 3856), (4, 0, 896), (5, 0, -528)]
  | 8 => [(0, 0, -256), (1, 0, -1408), (2, 0, -2976), (3, 0, -2896), (4, 0, -1168), (5, 0, -96)]
  | 9 => [(0, 0, 512), (1, 0, 4352), (2, 0, 15616), (3, 0, 30208), (4, 0, 33152), (5, 0, 19520), (6, 0, 4800)]
  | 10 => [(0, 0, 512), (1, 0, 3840), (2, 0, 11776), (3, 0, 18432), (4, 0, 14720), (5, 0, 4800)]
  | 11 => [(0, 0, -256), (1, 0, -1792), (2, 0, -5056), (3, 0, -7168), (4, 0, -5088), (5, 0, -1440)]
  | 12 => [(0, 0, 512), (1, 0, 4352), (2, 0, 15680), (3, 0, 30560), (4, 0, 33888), (5, 0, 20208), (6, 0, 5040)]
  | 13 => [(1, 0, -256), (2, 0, -1472), (3, 0, -3296), (4, 0, -3488), (5, 0, -1648), (6, 0, -240)]
  | _ => [(0, 0, 256), (1, 0, 1536), (2, 0, 3872), (3, 0, 5216), (4, 0, 3848), (5, 0, 1272)]
def F4_u0_2 (k : Fin 15) : Poly2 :=
  match k.val with
  | 0 => [(0, 0, -256), (1, 0, -2304), (2, 0, -8608), (3, 0, -17152), (4, 0, -19456), (5, 0, -12352), (6, 0, -3864), (7, 0, -304)]
  | 1 => [(0, 0, -256), (1, 0, -2176), (2, 0, -7680), (3, 0, -14400), (4, 0, -15104), (5, 0, -8384), (6, 0, -1920)]
  | 2 => [(0, 0, 512), (1, 0, 3840), (2, 0, 11648), (3, 0, 17984), (4, 0, 14400), (5, 0, 5216), (6, 0, 480)]
  | 3 => [(0, 0, 256), (1, 0, 2176), (2, 0, 7648), (3, 0, 14224), (4, 0, 14800), (5, 0, 8248), (6, 0, 1968)]
  | 4 => [(0, 0, -256), (1, 0, -1920), (2, 0, -5792), (3, 0, -8848), (4, 0, -7008), (5, 0, -2552), (6, 0, -264)]
  | 5 => [(0, 0, 512), (1, 0, 4608), (2, 0, 17472), (3, 0, 35840), (4, 0, 42208), (5, 0, 27552), (6, 0, 8448), (7, 0, 640)]
  | 6 => [(0, 0, -1024), (1, 0, -8192), (2, 0, -27008), (3, 0, -46464), (4, 0, -43104), (5, 0, -19616), (6, 0, -3152), (7, 0, -160)]
  | 7 => [(0, 0, -256), (1, 0, -2176), (2, 0, -7776), (3, 0, -15024), (4, 0, -16680), (5, 0, -10248), (6, 0, -2900), (7, 0, -200)]
  | 8 => [(0, 0, 512), (1, 0, 4096), (2, 0, 13440), (3, 0, 22912), (4, 0, 21032), (5, 0, 9552), (6, 0, 1628), (7, 0, 88)]
  | 9 => []
  | 10 => [(0, 0, 256), (1, 0, 2304), (2, 0, 8640), (3, 0, 17280), (4, 0, 19424), (5, 0, 11616), (6, 0, 2880)]
  | 11 => []
  | 12 => [(0, 0, -512), (1, 0, -4096), (2, 0, -13312), (3, 0, -22144), (4, 0, -19232), (5, 0, -7584), (6, 0, -720)]
  | 13 => []
  | _ => [(0, 0, -256), (1, 0, -2048), (2, 0, -6624), (3, 0, -10912), (4, 0, -9368), (5, 0, -3696), (6, 0, -396)]
lemma F4_u0_1_eq : ∀ k : Fin 15,
    det4Laplace (fun i j => rowsU0Lit ⟨i.val, by omega⟩ (C_u0_1 (comp4Col k j))) =
      F4_u0_1 k := by decide +kernel
lemma F4_u0_2_eq : ∀ k : Fin 15,
    det4Laplace (fun i j => rowsU0Lit ⟨i.val, by omega⟩ (C_u0_2 (comp4Col k j))) =
      F4_u0_2 k := by decide +kernel
def D_u0_1 : Poly2 := [(2, 0, -98304), (3, 0, -1130496), (4, 0, -5713920), (5, 0, -16586752), (6, 0, -30273536), (7, 0, -35652608), (8, 0, -26611712), (9, 0, -11720704), (10, 0, -2531328), (11, 0, -138240)]
def D_u0_2 : Poly2 := [(0, 0, 73728), (1, 0, 1032192), (2, 0, 6607872), (3, 0, 25574400), (4, 0, 66535424), (5, 0, 122068992), (6, 0, 160601024), (7, 0, 150428480), (8, 0, 97008224), (9, 0, 40034144), (10, 0, 9054432), (11, 0, 758528), (12, 0, 20352)]
def S_u0 : Poly2 := [(0, 0, 172574386602234553303606041029856), (1, 0, 2082653928263956635984731742110448), (2, 0, 11445940328391650364613929405020856), (3, 0, 37773921824287157544838521564538764), (4, 0, 82876742563545490939649100901531264), (5, 0, 125927355170723682281246981386211300), (6, 0, 133196874326697851778902665417889348), (7, 0, 95457927560976945271911012884673347), (8, 0, 43189705863711579592322186538891941), (9, 0, 10535567559303023693717656114313717), (10, 0, 909403168162981165806719887312312), (11, 0, 24745980968933215609062804158484)]
def T_u0 : Poly2 := [(0, 0, -23424798059142465024000), (1, 0, 327947172827994510336000), (2, 0, 230099179644499844196861671111808), (3, 0, 2201623962629752308601572789375744), (4, 0, 9124421087837452558377040993070976), (5, 0, 21221674083947539449177038986542848), (6, 0, 29943360457687362786631592339093984), (7, 0, 25745968530437573188509684240538112), (8, 0, 12693582004177579142323222635921152), (9, 0, 2990282060848666250020434468640896), (10, 0, 168085908468225615457785084850080)]
lemma det_u0_1_eq :
    det6Laplace F4_u0_1
      (fun j => rowsU0Lit 4 (C_u0_1 j))
      (fun j => rowsU0Lit 5 (C_u0_1 j)) = D_u0_1 := by decide +kernel
lemma det_u0_2_eq :
    det6Laplace F4_u0_2
      (fun j => rowsU0Lit 7 (C_u0_2 j))
      (fun j => rowsU0Lit 8 (C_u0_2 j)) = D_u0_2 := by decide +kernel
lemma cert_u0 :
    pAdd (pMul S_u0 D_u0_1) (pMul T_u0 D_u0_2) = [(0, 0, -1727063511304455661289472000)] := by decide +kernel

-- Case 3: u = 1 (`u1_cert`, 3 shared 4x4 tables + 19 6x6 minors + degree-14 Nullstellensatz)
def C_u1_A : Fin 6 → Fin 9 := fun i : Fin 6 => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 6 | _ => 7
def C_u1_B : Fin 6 → Fin 9 := fun i : Fin 6 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 6 | _ => 7
def C_u1_C : Fin 6 → Fin 9 := fun i : Fin 6 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5 | 4 => 7 | _ => 8
lemma C_u1_A_inj : Function.Injective C_u1_A := by decide
lemma C_u1_B_inj : Function.Injective C_u1_B := by decide
lemma C_u1_C_inj : Function.Injective C_u1_C := by decide

def F4_u1_A (k : Fin 15) : Poly2 :=
  match k.val with
  | 0 => [(0, 0, 8), (0, 1, -16), (0, 2, -232), (0, 3, -800), (0, 4, -1440), (0, 5, -1536), (0, 6, -928), (0, 7, -256), (1, 0, -57), (1, 1, -589), (1, 2, -2352), (1, 3, -5092), (1, 4, -6320), (1, 5, -4288), (1, 6, -1280), (2, 0, -276), (2, 1, -2070), (2, 2, -6334), (2, 3, -9728), (2, 4, -7600), (2, 5, -2464), (3, 0, -621), (3, 1, -3237), (3, 2, -6584), (3, 3, -6128), (3, 4, -2176), (4, 0, -423), (4, 1, -1590), (4, 2, -1968), (4, 3, -800), (5, 0, -52), (5, 1, -116), (5, 2, -64)]
  | 1 => [(1, 0, -4), (1, 1, 20), (1, 2, 76), (1, 3, 84), (1, 4, 32), (2, 0, 38), (2, 1, 148), (2, 2, 198), (2, 3, 88), (3, 0, 47), (3, 1, 111), (3, 2, 64), (4, 0, 2), (4, 1, 2)]
  | 2 => [(0, 0, 8), (0, 1, -32), (0, 2, -184), (0, 3, -368), (0, 4, -336), (0, 5, -128), (1, 0, -59), (1, 1, -481), (1, 2, -1158), (1, 3, -1264), (1, 4, -616), (1, 5, -64), (2, 0, -287), (2, 1, -1097), (2, 2, -1614), (2, 3, -1080), (2, 4, -256), (3, 0, -270), (3, 1, -790), (3, 2, -860), (3, 3, -360), (4, 0, -129), (4, 1, -314), (4, 2, -184), (5, 0, -16), (5, 1, -16)]
  | 3 => [(1, 1, -4), (1, 2, 20), (1, 3, 76), (1, 4, 84), (1, 5, 32), (2, 0, -3), (2, 1, 34), (2, 2, 157), (2, 3, 216), (2, 4, 96), (3, 0, 9), (3, 1, 83), (3, 2, 158), (3, 3, 84), (4, 0, 5), (4, 1, 13), (4, 2, 8)]
  | 4 => [(0, 0, 8), (0, 1, -8), (0, 2, -264), (0, 3, -984), (0, 4, -1808), (0, 5, -1872), (0, 6, -1056), (0, 7, -256), (1, 0, -53), (1, 1, -660), (1, 2, -2941), (1, 3, -6526), (1, 4, -7936), (1, 5, -5136), (1, 6, -1408), (2, 0, -306), (2, 1, -2607), (2, 2, -8185), (2, 3, -12460), (2, 4, -9520), (2, 5, -2976), (3, 0, -738), (3, 1, -4094), (3, 2, -8536), (3, 3, -8040), (3, 4, -2896), (4, 0, -537), (4, 1, -2123), (4, 2, -2756), (4, 3, -1168), (5, 0, -66), (5, 1, -162), (5, 2, -96)]
  | 5 => [(0, 0, -8), (0, 1, 32), (0, 2, 184), (0, 3, 368), (0, 4, 336), (0, 5, 128), (1, 0, 59), (1, 1, 481), (1, 2, 1158), (1, 3, 1264), (1, 4, 616), (1, 5, 64), (2, 0, 295), (2, 1, 1049), (2, 2, 1510), (2, 3, 1016), (2, 4, 256), (3, 0, 194), (3, 1, 570), (3, 2, 684), (3, 3, 360), (4, 0, 35), (4, 1, 186), (4, 2, 184), (5, 0, 12), (5, 1, 16)]
  | 6 => [(0, 0, 8), (0, 1, -96), (0, 2, 80), (0, 3, 1120), (0, 4, 2120), (0, 5, 1664), (0, 6, 512), (1, 0, -148), (1, 1, 428), (1, 2, 4316), (1, 3, 9372), (1, 4, 8464), (1, 5, 2944), (2, 0, 458), (2, 1, 5320), (2, 2, 14722), (2, 3, 16216), (2, 4, 6592), (3, 0, 2080), (3, 1, 9318), (3, 2, 13880), (3, 3, 6928), (4, 0, 1739), (4, 1, 4646), (4, 2, 3136), (5, 0, 254), (5, 1, 340), (6, 0, 8)]
  | 7 => [(0, 0, -8), (0, 1, 8), (0, 2, 264), (0, 3, 984), (0, 4, 1808), (0, 5, 1872), (0, 6, 1056), (0, 7, 256), (1, 0, 53), (1, 1, 660), (1, 2, 2941), (1, 3, 6526), (1, 4, 7936), (1, 5, 5136), (1, 6, 1408), (2, 0, 306), (2, 1, 2615), (2, 2, 8137), (2, 3, 12356), (2, 4, 9456), (2, 5, 2976), (3, 0, 744), (3, 1, 4020), (3, 2, 8296), (3, 3, 7848), (3, 4, 2896), (4, 0, 519), (4, 1, 1975), (4, 2, 2588), (4, 3, 1168), (5, 0, 56), (5, 1, 146), (5, 2, 96)]
  | 8 => [(0, 1, 8), (0, 2, -96), (0, 3, 80), (0, 4, 1120), (0, 5, 2120), (0, 6, 1664), (0, 7, 512), (1, 0, 6), (1, 1, -182), (1, 2, 318), (1, 3, 4346), (1, 4, 9712), (1, 5, 8832), (1, 6, 3072), (2, 0, -72), (2, 1, 314), (2, 2, 5814), (2, 3, 16504), (2, 4, 18128), (2, 5, 7296), (3, 0, 53), (3, 1, 2995), (3, 2, 12220), (3, 3, 17296), (3, 4, 8320), (4, 0, 375), (4, 1, 3412), (4, 2, 7080), (4, 3, 4296), (5, 0, 201), (5, 1, 770), (5, 2, 672), (6, 0, 20), (6, 1, 32)]
  | 9 => [(0, 0, 8), (0, 1, -48), (0, 2, -104), (0, 3, -64), (1, 0, -65), (1, 1, -305), (1, 2, -376), (1, 3, -128), (2, 0, -222), (2, 1, -604), (2, 2, -410), (2, 3, -16), (3, 0, -260), (3, 1, -356), (3, 2, -48), (4, 0, -25), (4, 1, -42), (5, 0, -4)]
  | 10 => [(1, 0, 4), (1, 1, -20), (1, 2, -76), (1, 3, -84), (1, 4, -32), (2, 0, -39), (2, 1, -158), (2, 2, -215), (2, 3, -96), (3, 0, -57), (3, 1, -133), (3, 2, -76), (4, 0, -1), (4, 1, -1)]
  | 11 => [(0, 0, 8), (0, 1, -24), (0, 2, -232), (0, 3, -472), (0, 4, -400), (0, 5, -128), (1, 0, -55), (1, 1, -566), (1, 2, -1539), (1, 3, -1724), (1, 4, -776), (1, 5, -64), (2, 0, -329), (2, 1, -1437), (2, 2, -2368), (2, 3, -1564), (2, 4, -288), (3, 0, -277), (3, 1, -1049), (3, 2, -1224), (3, 3, -456), (4, 0, -64), (4, 1, -282), (4, 2, -268), (5, 0, -16), (5, 1, -24)]
  | 12 => [(0, 0, -8), (0, 1, 24), (0, 2, 232), (0, 3, 472), (0, 4, 400), (0, 5, 128), (1, 0, 55), (1, 1, 566), (1, 2, 1539), (1, 3, 1724), (1, 4, 776), (1, 5, 64), (2, 0, 321), (2, 1, 1485), (2, 2, 2472), (2, 3, 1628), (2, 4, 288), (3, 0, 355), (3, 1, 1287), (3, 2, 1416), (3, 3, 456), (4, 0, 178), (4, 1, 434), (4, 2, 268), (5, 0, 18), (5, 1, 24)]
  | 13 => [(0, 0, -8), (0, 1, 96), (0, 2, -80), (0, 3, -1120), (0, 4, -2120), (0, 5, -1664), (0, 6, -512), (1, 0, 150), (1, 1, -422), (1, 2, -4434), (1, 3, -9718), (1, 4, -8816), (1, 5, -3072), (2, 0, -456), (2, 1, -5638), (2, 2, -15858), (2, 3, -17600), (2, 4, -7168), (3, 0, -2295), (3, 1, -10461), (3, 2, -15696), (3, 3, -7824), (4, 0, -2055), (4, 1, -5438), (4, 2, -3624), (5, 0, -261), (5, 1, -346), (6, 0, -4)]
  | _ => [(0, 0, 8), (0, 2, -288), (0, 3, -1216), (0, 4, -2280), (0, 5, -2272), (0, 6, -1184), (0, 7, -256), (1, 0, -49), (1, 1, -723), (1, 2, -3635), (1, 3, -8417), (1, 4, -10096), (1, 5, -6176), (1, 6, -1536), (2, 0, -334), (2, 1, -3228), (2, 2, -10590), (2, 3, -16280), (2, 4, -12120), (2, 5, -3552), (3, 0, -879), (3, 1, -5141), (3, 2, -11150), (3, 3, -10656), (3, 4, -3808), (4, 0, -666), (4, 1, -2694), (4, 2, -3684), (4, 3, -1704), (5, 0, -73), (5, 1, -205), (5, 2, -144)]
def F4_u1_B (k : Fin 15) : Poly2 :=
  match k.val with
  | 0 => [(0, 0, -14), (0, 1, 56), (0, 2, 292), (0, 3, 408), (0, 4, -80), (0, 5, -768), (0, 6, -768), (0, 7, -256), (1, 0, 112), (1, 1, 643), (1, 2, 754), (1, 3, -1524), (1, 4, -4840), (1, 5, -4736), (1, 6, -1664), (2, 0, 288), (2, 1, -43), (2, 2, -4352), (2, 3, -11320), (2, 4, -11520), (2, 5, -4352), (3, 0, -398), (3, 1, -4293), (3, 2, -12068), (3, 3, -13672), (3, 4, -5696), (4, 0, -1359), (4, 1, -5532), (4, 2, -7768), (4, 3, -3712), (5, 0, -688), (5, 1, -1624), (5, 2, -960)]
  | 1 => [(1, 0, -4), (1, 1, 20), (1, 2, 76), (1, 3, 84), (1, 4, 32), (2, 0, 38), (2, 1, 148), (2, 2, 198), (2, 3, 88), (3, 0, 47), (3, 1, 111), (3, 2, 64), (4, 0, 2), (4, 1, 2)]
  | 2 => [(0, 0, -14), (0, 1, 84), (0, 2, 152), (0, 3, -64), (0, 4, -256), (0, 5, -128), (1, 0, 128), (1, 1, 299), (1, 2, -364), (1, 3, -1208), (1, 4, -768), (1, 5, -64), (2, 0, 123), (2, 1, -668), (2, 2, -2158), (2, 3, -1824), (2, 4, -352), (3, 0, -407), (3, 1, -1680), (3, 2, -2088), (3, 3, -736), (4, 0, -451), (4, 1, -1118), (4, 2, -688), (5, 0, -216), (5, 1, -240)]
  | 3 => [(1, 0, -2), (1, 1, 2), (1, 2, 48), (1, 3, 108), (1, 4, 96), (1, 5, 32), (2, 0, 6), (2, 1, 115), (2, 2, 333), (2, 3, 368), (2, 4, 144), (3, 0, 74), (3, 1, 330), (3, 2, 480), (3, 3, 224), (4, 0, 87), (4, 1, 207), (4, 2, 120)]
  | 4 => [(0, 0, -14), (0, 1, 42), (0, 2, 376), (0, 3, 560), (0, 4, -144), (0, 5, -1024), (0, 6, -896), (0, 7, -256), (1, 0, 108), (1, 1, 795), (1, 2, 1125), (1, 3, -1900), (1, 4, -6232), (1, 5, -5696), (1, 6, -1792), (2, 0, 334), (2, 1, 192), (2, 2, -5224), (2, 3, -14356), (2, 4, -14304), (2, 5, -5056), (3, 0, -401), (3, 1, -5115), (3, 2, -15208), (3, 3, -17544), (3, 4, -7168), (4, 0, -1552), (4, 1, -6926), (4, 2, -10324), (4, 3, -5088), (5, 0, -864), (5, 1, -2256), (5, 2, -1440)]
  | 5 => [(0, 0, -8), (0, 1, 32), (0, 2, 184), (0, 3, 368), (0, 4, 336), (0, 5, 128), (1, 0, 59), (1, 1, 481), (1, 2, 1158), (1, 3, 1264), (1, 4, 616), (1, 5, 64), (2, 0, 295), (2, 1, 1049), (2, 2, 1510), (2, 3, 1016), (2, 4, 256), (3, 0, 194), (3, 1, 570), (3, 2, 684), (3, 3, 360), (4, 0, 35), (4, 1, 186), (4, 2, 184), (5, 0, 12), (5, 1, 16)]
  | 6 => [(0, 0, 11), (0, 1, -26), (0, 2, -400), (0, 3, -208), (0, 4, 928), (0, 5, 1344), (0, 6, 512), (1, 0, -38), (1, 1, -1151), (1, 2, -208), (1, 3, 5864), (1, 4, 8816), (1, 5, 3712), (2, 0, -839), (2, 1, 788), (2, 2, 13570), (2, 3, 22560), (2, 4, 10880), (3, 0, 960), (3, 1, 13648), (3, 2, 27688), (3, 3, 16144), (4, 0, 5045), (4, 1, 15698), (4, 2, 12176), (5, 0, 2952), (5, 1, 3816), (6, 0, 80)]
  | 7 => [(0, 0, 10), (0, 1, -56), (0, 2, -196), (0, 3, -88), (0, 4, 576), (0, 5, 1152), (0, 6, 896), (0, 7, 256), (1, 0, -112), (1, 1, -419), (1, 2, 334), (1, 3, 3684), (1, 4, 6992), (1, 5, 5760), (1, 6, 1792), (2, 0, -135), (2, 1, 1356), (2, 2, 7909), (2, 3, 15968), (2, 4, 14528), (2, 5, 5056), (3, 0, 942), (3, 1, 6785), (3, 2, 16700), (3, 3, 17792), (3, 4, 7168), (4, 0, 1903), (4, 1, 7443), (4, 2, 10376), (4, 3, 5088), (5, 0, 866), (5, 1, 2228), (5, 2, 1440)]
  | 8 => [(0, 0, 6), (0, 1, -5), (0, 2, -134), (0, 3, -632), (0, 4, -432), (0, 5, 832), (0, 6, 1344), (0, 7, 512), (1, 0, -23), (1, 1, -288), (1, 2, -1863), (1, 3, -1012), (1, 4, 5752), (1, 5, 9184), (1, 6, 3840), (2, 0, -164), (2, 1, -1625), (2, 2, -64), (2, 3, 14732), (2, 4, 24960), (2, 5, 11840), (3, 0, -297), (3, 1, 1103), (3, 2, 17144), (3, 3, 33464), (3, 4, 18848), (4, 0, 510), (4, 1, 8414), (4, 2, 21948), (4, 3, 15744), (5, 0, 936), (5, 1, 5760), (5, 2, 5936), (6, 0, 320), (6, 1, 480)]
  | 9 => [(0, 0, 8), (0, 1, -48), (0, 2, -104), (0, 3, -64), (1, 0, -65), (1, 1, -305), (1, 2, -376), (1, 3, -128), (2, 0, -222), (2, 1, -604), (2, 2, -410), (2, 3, -16), (3, 0, -260), (3, 1, -356), (3, 2, -48), (4, 0, -25), (4, 1, -42), (5, 0, -4)]
  | 10 => [(1, 0, 4), (1, 1, -20), (1, 2, -76), (1, 3, -84), (1, 4, -32), (2, 0, -39), (2, 1, -158), (2, 2, -215), (2, 3, -96), (3, 0, -57), (3, 1, -133), (3, 2, -76), (4, 0, -1), (4, 1, -1)]
  | 11 => [(0, 0, 8), (0, 1, -24), (0, 2, -232), (0, 3, -472), (0, 4, -400), (0, 5, -128), (1, 0, -55), (1, 1, -566), (1, 2, -1539), (1, 3, -1724), (1, 4, -776), (1, 5, -64), (2, 0, -329), (2, 1, -1437), (2, 2, -2368), (2, 3, -1564), (2, 4, -288), (3, 0, -277), (3, 1, -1049), (3, 2, -1224), (3, 3, -456), (4, 0, -64), (4, 1, -282), (4, 2, -268), (5, 0, -16), (5, 1, -24)]
  | 12 => [(0, 0, 10), (0, 1, -76), (0, 2, -64), (0, 3, 192), (0, 4, 320), (0, 5, 128), (1, 0, -125), (1, 1, -92), (1, 2, 964), (1, 3, 1792), (1, 4, 928), (1, 5, 64), (2, 0, 17), (2, 1, 1593), (2, 2, 3714), (2, 3, 2608), (2, 4, 384), (3, 0, 893), (3, 1, 3294), (3, 2, 3432), (3, 3, 880), (4, 0, 990), (4, 1, 1962), (4, 2, 912), (5, 0, 282), (5, 1, 360)]
  | 13 => [(0, 0, -5), (0, 1, -2), (0, 2, 336), (0, 3, 160), (0, 4, -928), (0, 5, -1344), (0, 6, -512), (1, 0, 5), (1, 1, 1003), (1, 2, 102), (1, 3, -5984), (1, 4, -9088), (1, 5, -3840), (2, 0, 739), (2, 1, -814), (2, 2, -14064), (2, 3, -23920), (2, 4, -11648), (3, 0, -918), (3, 1, -14370), (3, 2, -30144), (3, 3, -17856), (4, 0, -5394), (4, 1, -17520), (4, 2, -13824), (5, 0, -3384), (5, 1, -4320)]
  | _ => [(0, 0, -10), (0, 1, 46), (0, 2, 272), (0, 3, 152), (0, 4, -768), (0, 5, -1472), (0, 6, -1024), (0, 7, -256), (1, 0, 110), (1, 1, 566), (1, 2, -218), (1, 3, -4768), (1, 4, -9064), (1, 5, -6912), (1, 6, -1920), (2, 0, 178), (2, 1, -1368), (2, 2, -10070), (2, 3, -21028), (2, 4, -18336), (2, 5, -5824), (3, 0, -1016), (3, 1, -8526), (3, 2, -22272), (3, 3, -23608), (3, 4, -8928), (4, 0, -2268), (4, 1, -9936), (4, 2, -14388), (4, 3, -6912), (5, 0, -1128), (5, 1, -3132), (5, 2, -2160)]
def F4_u1_C (k : Fin 15) : Poly2 :=
  match k.val with
  | 0 => [(0, 0, -2), (0, 1, 4), (0, 2, -16), (0, 3, -56), (0, 4, 8), (0, 5, 96), (0, 6, 64), (1, 0, 13), (1, 1, -54), (1, 2, -118), (1, 3, 172), (1, 4, 544), (1, 5, 352), (2, 0, -58), (2, 1, -21), (2, 2, 418), (2, 3, 1056), (2, 4, 736), (2, 5, 64), (3, 0, 70), (3, 1, 319), (3, 2, 832), (3, 3, 800), (3, 4, 384), (4, 0, 35), (4, 1, 170), (4, 2, 640), (4, 3, 864), (5, 0, -32), (5, 1, 504), (5, 2, 864), (6, 0, 208), (6, 1, 320)]
  | 1 => [(0, 0, 20), (0, 1, -56), (0, 2, -64), (0, 3, 176), (0, 4, 304), (0, 5, 128), (1, 0, -122), (1, 1, -122), (1, 2, 836), (1, 3, 1740), (1, 4, 1000), (1, 5, 96), (2, 0, -19), (2, 1, 1362), (2, 2, 3654), (2, 3, 2936), (2, 4, 576), (3, 0, 763), (3, 1, 3275), (3, 2, 3972), (3, 3, 1288), (4, 0, 1025), (4, 1, 2342), (4, 2, 1272), (5, 0, 388), (5, 1, 464)]
  | 2 => [(0, 0, -12), (0, 1, 48), (0, 2, 56), (0, 3, -288), (0, 4, -512), (0, 5, -256), (1, 0, 75), (1, 1, 135), (1, 2, -1176), (1, 3, -2768), (1, 4, -1920), (1, 5, -192), (2, 0, 105), (2, 1, -1704), (2, 2, -5702), (2, 3, -5520), (2, 4, -1152), (3, 0, -888), (3, 1, -5268), (3, 2, -7552), (3, 3, -2688), (4, 0, -1857), (4, 1, -4758), (4, 2, -2880), (5, 0, -996), (5, 1, -1200)]
  | 3 => [(0, 0, -2), (0, 1, 4), (0, 2, 48), (0, 3, 56), (0, 4, -56), (0, 5, -128), (0, 6, -64), (1, 0, 12), (1, 1, 103), (1, 2, 68), (1, 3, -398), (1, 4, -736), (1, 5, -384), (2, 0, 50), (2, 1, -73), (2, 2, -799), (2, 3, -1512), (2, 4, -912), (2, 5, -64), (3, 0, -109), (3, 1, -571), (3, 2, -1336), (3, 3, -1184), (3, 4, -416), (4, 0, -63), (4, 1, -437), (4, 2, -1096), (4, 3, -1024), (5, 0, -35), (5, 1, -838), (5, 2, -1136), (6, 0, -348), (6, 1, -480)]
  | 4 => [(0, 0, -4), (0, 1, -20), (0, 2, -16), (0, 3, 136), (0, 4, 240), (0, 5, 128), (1, 0, 2), (1, 1, -23), (1, 2, 463), (1, 3, 1148), (1, 4, 880), (1, 5, 96), (2, 0, -42), (2, 1, 513), (2, 2, 2087), (2, 3, 2308), (2, 4, 528), (3, 0, 187), (3, 1, 1737), (3, 2, 2888), (3, 3, 1136), (4, 0, 595), (4, 1, 1703), (4, 2, 1132), (5, 0, 366), (5, 1, 444)]
  | 5 => [(0, 0, -24), (0, 1, 92), (0, 2, 12), (0, 3, -464), (0, 4, -328), (0, 5, 576), (0, 6, 768), (0, 7, 256), (1, 0, 191), (1, 1, -144), (1, 2, -2050), (1, 3, -1024), (1, 4, 4488), (1, 5, 6016), (1, 6, 2176), (2, 0, -299), (2, 1, -2871), (2, 2, -280), (2, 3, 13504), (2, 4, 19104), (2, 5, 7680), (3, 0, -1247), (3, 1, 1682), (3, 2, 19684), (3, 3, 31112), (3, 4, 14400), (4, 0, 1384), (4, 1, 13796), (4, 2, 26760), (4, 3, 15104), (5, 0, 3608), (5, 1, 10944), (5, 2, 8384), (6, 0, 1440), (6, 1, 1920)]
  | 6 => [(0, 0, 13), (0, 1, -62), (0, 2, -24), (0, 3, 544), (0, 4, 544), (0, 5, -704), (0, 6, -1280), (0, 7, -512), (1, 0, -98), (1, 1, -19), (1, 2, 2304), (1, 3, 2144), (1, 4, -5552), (1, 5, -9920), (1, 6, -4352), (2, 0, -2), (2, 1, 3340), (2, 2, 2734), (2, 3, -17104), (2, 4, -31776), (2, 5, -15616), (3, 0, 1699), (3, 1, 816), (3, 2, -26096), (3, 3, -53360), (3, 4, -30208), (4, 0, -449), (4, 1, -19818), (4, 2, -48736), (4, 3, -33152), (5, 0, -6008), (5, 1, -22200), (5, 2, -19520), (6, 0, -3600), (6, 1, -4800)]
  | 7 => [(0, 0, 3), (0, 1, -14), (0, 2, -38), (0, 3, 4), (0, 4, 64), (0, 5, 48), (1, 0, -31), (1, 1, -32), (1, 2, 150), (1, 3, 330), (1, 4, 136), (1, 5, -64), (2, 0, 42), (2, 1, 249), (2, 2, 393), (2, 3, -80), (2, 4, -256), (3, 0, 82), (3, 2, -380), (3, 3, -264), (3, 4, -64), (4, 0, -174), (4, 1, -61), (4, 2, 16), (4, 3, -336), (5, 0, 255), (5, 1, -14), (5, 2, -624), (6, 0, -184), (6, 1, -456), (7, 0, -80)]
  | 8 => [(0, 0, 6), (0, 1, 9), (0, 2, -2), (0, 3, -200), (0, 4, -240), (0, 5, 256), (0, 6, 576), (0, 7, 256), (1, 0, -29), (1, 1, 27), (1, 2, -687), (1, 3, -928), (1, 4, 1928), (1, 5, 4192), (1, 6, 2048), (2, 0, 119), (2, 1, -855), (2, 2, -1385), (2, 3, 5604), (2, 4, 12608), (2, 5, 6912), (3, 0, -465), (3, 1, -944), (3, 2, 8092), (3, 3, 19944), (3, 4, 12576), (4, 0, -225), (4, 1, 5919), (4, 2, 17316), (4, 3, 12992), (5, 0, 1804), (5, 1, 7656), (5, 2, 7216), (6, 0, 1264), (6, 1, 1680)]
  | 9 => [(0, 0, 14), (0, 1, -116), (0, 2, 40), (0, 3, 480), (0, 4, 512), (0, 5, 128), (1, 0, -182), (1, 1, 239), (1, 2, 2076), (1, 3, 2776), (1, 4, 1024), (1, 5, 64), (2, 0, 273), (2, 1, 3016), (2, 2, 5490), (2, 3, 2976), (2, 4, 352), (3, 0, 1493), (3, 1, 4536), (3, 2, 3864), (3, 3, 736), (4, 0, 1213), (4, 1, 2034), (4, 2, 688), (5, 0, 180), (5, 1, 240)]
  | 10 => [(0, 0, -6), (0, 1, 72), (0, 2, -128), (0, 3, -456), (0, 4, 40), (0, 5, 960), (0, 6, 896), (0, 7, 256), (1, 0, 119), (1, 1, -509), (1, 2, -1866), (1, 3, 1062), (1, 4, 7336), (1, 5, 7360), (1, 6, 2304), (2, 0, -490), (2, 1, -2438), (2, 2, 4243), (2, 3, 21888), (2, 4, 24544), (2, 5, 8640), (3, 0, -1007), (3, 1, 6192), (3, 2, 31804), (3, 3, 42056), (3, 4, 17280), (4, 0, 3160), (4, 1, 22301), (4, 2, 38168), (4, 3, 19424), (5, 0, 5889), (5, 1, 16506), (5, 2, 11616), (6, 0, 2260), (6, 1, 2880)]
  | 11 => [(0, 0, -12), (0, 1, 110), (0, 2, 28), (0, 3, -344), (0, 4, -432), (0, 5, -128), (1, 0, 172), (1, 1, -38), (1, 2, -1505), (1, 3, -2272), (1, 4, -952), (1, 5, -64), (2, 0, -143), (2, 1, -2178), (2, 2, -4335), (2, 3, -2612), (2, 4, -352), (3, 0, -1053), (3, 1, -3452), (3, 2, -3228), (3, 3, -728), (4, 0, -901), (4, 1, -1647), (4, 2, -668), (5, 0, -176), (5, 1, -228)]
  | 12 => [(0, 0, 5), (0, 1, -58), (0, 2, 80), (0, 3, 528), (0, 4, 32), (0, 5, -1344), (0, 6, -1536), (0, 7, -512), (1, 0, -90), (1, 1, 303), (1, 2, 2198), (1, 3, -640), (1, 4, -10096), (1, 5, -12480), (1, 6, -4608), (2, 0, 266), (2, 1, 3101), (2, 2, -3162), (2, 3, -30144), (2, 4, -41856), (2, 5, -17536), (3, 0, 1521), (3, 1, -4956), (3, 2, -44904), (3, 3, -73536), (3, 4, -36096), (4, 0, -2668), (4, 1, -33402), (4, 2, -70224), (4, 3, -42368), (5, 0, -9930), (5, 1, -33408), (5, 2, -26880), (6, 0, -5640), (6, 1, -7200)]
  | 13 => [(0, 0, 10), (0, 1, -76), (0, 2, -64), (0, 3, 192), (0, 4, 320), (0, 5, 128), (1, 0, -125), (1, 1, -92), (1, 2, 964), (1, 3, 1792), (1, 4, 928), (1, 5, 64), (2, 0, 17), (2, 1, 1593), (2, 2, 3714), (2, 3, 2608), (2, 4, 384), (3, 0, 893), (3, 1, 3294), (3, 2, 3432), (3, 3, 880), (4, 0, 990), (4, 1, 1962), (4, 2, 912), (5, 0, 282), (5, 1, 360)]
  | _ => [(0, 1, -5), (0, 2, 18), (0, 3, 184), (0, 4, 32), (0, 5, -544), (0, 6, -704), (0, 7, -256), (1, 1, 15), (1, 2, 667), (1, 3, -70), (1, 4, -3800), (1, 5, -5376), (1, 6, -2176), (2, 0, -35), (2, 1, 875), (2, 2, -480), (2, 3, -10500), (2, 4, -16912), (2, 5, -7808), (3, 0, 455), (3, 1, -647), (3, 2, -14532), (3, 3, -27896), (3, 4, -15136), (4, 0, -287), (4, 1, -10212), (4, 2, -25164), (4, 3, -16720), (5, 0, -2982), (5, 1, -11514), (5, 2, -9984), (6, 0, -1974), (6, 1, -2520)]

lemma F4_u1_A_eq : ∀ k : Fin 15,
    det4Laplace (fun i j => rowsU1Lit ⟨i.val, by omega⟩ (C_u1_A (comp4Col k j))) =
      F4_u1_A k := by decide +kernel
lemma F4_u1_B_eq : ∀ k : Fin 15,
    det4Laplace (fun i j => rowsU1Lit ⟨i.val, by omega⟩ (C_u1_B (comp4Col k j))) =
      F4_u1_B k := by decide +kernel
lemma F4_u1_C_eq : ∀ k : Fin 15,
    det4Laplace (fun i j => rowsU1Lit ⟨i.val, by omega⟩ (C_u1_C (comp4Col k j))) =
      F4_u1_C k := by decide +kernel

def D_u1_0 : Poly2 := [(0, 1, 768), (0, 2, -6336), (0, 3, -11520), (0, 4, 67296), (0, 5, 275904), (0, 6, 448608), (0, 7, 390912), (0, 8, 182784), (0, 9, 36864), (1, 0, 920), (1, 1, -17624), (1, 2, -32068), (1, 3, 354676), (1, 4, 1672104), (1, 5, 3264576), (1, 6, 3479232), (1, 7, 2086720), (1, 8, 638720), (1, 9, 67584), (2, 0, -12108), (2, 1, -24408), (2, 2, 705788), (2, 3, 4039712), (2, 4, 9693832), (2, 5, 12623920), (2, 6, 9321024), (2, 7, 3644544), (2, 8, 566016), (2, 9, -2048), (3, 0, -3200), (3, 1, 634348), (3, 2, 4833268), (3, 3, 14861184), (3, 4, 24032736), (3, 5, 21687296), (3, 6, 10349888), (3, 7, 2006528), (3, 8, -16384), (4, 0, 219604), (4, 1, 2829268), (4, 2, 12187408), (4, 3, 25524560), (4, 4, 28621408), (4, 5, 16582656), (4, 6, 3857024), (4, 7, -55552), (5, 0, 632280), (5, 1, 4907528), (5, 2, 14658240), (5, 3, 21376784), (5, 4, 15327584), (5, 5, 4254592), (5, 6, -102144), (6, 0, 702448), (6, 1, 3937416), (6, 2, 8286344), (6, 3, 7712336), (6, 4, 2582528), (6, 5, -107904), (7, 0, 316024), (7, 1, 1295352), (7, 2, 1734000), (7, 3, 710432), (7, 4, -63232), (8, 0, 33184), (8, 1, 78096), (8, 2, 31840), (8, 3, -17536), (9, 0, 128), (9, 1, -864), (9, 2, -1280)]
def P_u1_0 : Poly2 := [(0, 0, -6314916413574536587333732469148656986960021343551357633938472658345874511375527120983176040159951617048904107707166996115030541919702027789378816863589102721831256934839099484665257879798997119210836393439387606531133040805656906475385000848488084084), (0, 1, 54069633931698998004473741960455560736984819732485484484758519859571523547683345211118593622755796539868158715854398153493986441298705478177672970595417506713927101307066155689687650021919531819772767228258841960470117426724438173688804109273616179448), (0, 2, 93646756235492382952690601777993127625040609276917043770037258607509923256919427131538550920841225810230424832292576237221569694399910358694809814319169013494259829793236092301881708743603466854595651555264157379639357171622483930672544829846734106384), (0, 3, 55425680911895477303220188462365302237013728776282928268503852408585987003291616340128063893538179822684873969825466196479309882876101043907430939605067376753708246783411665125618972293700217273749242908862505330508347971145291278684831262936500229232), (1, 0, 68359968834881301627862019723540710514048035215366744987268839429241616540980777211822268682270816106149402534811087603769767812918919966025370800350279354578246691129845154601007676755679281359963055580529517427918967576955708019517416899299903591828), (1, 1, 208238979997345387983349484245502090501377886950059414464279711028364360759918142538469841829645913587022302136344113384797116118123459805102396462112999544132514889749656672633899297043882340182663400214166408178306401723792069659244189998189308955793), (1, 2, 183313943991107135915450093290080882396811745159058306078524507416115281434668309504118095590908489599746736518329051150029473937809757561098232171827630475170155930574265940482192259292642765061917558347729744246953691520289665568378359903642303171572), (2, 0, 77472865644246706124784001431153184854012176143111628662294570684666971342048300353589716432333197220970610310065651519301639115570620213578250926258160782553969298063942752204114546522014622060230409609321912702721551124768383602581755685366997318187), (2, 1, 164238079139538822100906131272390921397538878171409272876250902620045589451407227398396761562834890486556811115156640628045425165483700318777863948122884168191651405434067142193609735908429815491264444147163880036058003462194625492058888990097184698380), (3, 0, 30089923039225880967973806258118043410470508591424269216990894368909129130605160340334134135098189970441889518738868222424160341156642066684698854013778271230840029732297961043101320253125167459733849479478588855706596066739878050618415539344188089312)]
lemma det_u1_0_eq :
    det6Laplace F4_u1_A
      (fun j => rowsU1Lit 4 (C_u1_A j))
      (fun j => rowsU1Lit 6 (C_u1_A j)) = D_u1_0 := by decide +kernel
def D_u1_1 : Poly2 := [(0, 1, 624), (0, 2, -3228), (0, 3, -7320), (0, 4, 5760), (0, 5, 27648), (0, 6, 26880), (0, 7, 9216), (1, 0, 800), (1, 1, -7956), (1, 2, -27260), (1, 3, 19128), (1, 4, 170480), (1, 5, 269472), (1, 6, 215104), (1, 7, 108672), (1, 8, 39936), (1, 9, 6144), (2, 0, -5468), (2, 1, -34872), (2, 2, 26060), (2, 3, 448816), (2, 4, 1097344), (2, 5, 1372160), (2, 6, 1027456), (2, 7, 445184), (2, 8, 70912), (2, 9, -5120), (3, 0, -14200), (3, 1, 20232), (3, 2, 627760), (3, 3, 2351256), (3, 4, 4160752), (3, 5, 4043552), (3, 6, 2048640), (3, 7, 345216), (3, 8, -48640), (4, 0, 7436), (4, 1, 466732), (4, 2, 2801528), (4, 3, 6905648), (4, 4, 8523856), (4, 5, 5087840), (4, 6, 923136), (4, 7, -199936), (5, 0, 146256), (5, 1, 1753184), (5, 2, 6385616), (5, 3, 10257824), (5, 4, 7367904), (5, 5, 1455360), (5, 6, -460416), (6, 0, 448084), (6, 1, 3034144), (6, 2, 6864904), (6, 3, 6174544), (6, 4, 1316320), (6, 5, -641280), (7, 0, 554968), (7, 1, 2228336), (7, 2, 2708416), (7, 3, 561248), (7, 4, -541120), (8, 0, 222368), (8, 1, 435928), (8, 2, -6128), (8, 3, -258304), (9, 0, -17440), (9, 1, -66304), (9, 2, -56384), (10, 0, -1280), (10, 1, -1920)]
def P_u1_1 : Poly2 := [(0, 0, 7105086509748559428162732150597309866978753420702176492814907039273510153187811724761851315074325364389363740788142446029203317986545747652846516923745703347739602460963359203316412657469212177412334247965042023277052076562006761979534931355283670615), (0, 1, 9965598982778366655475908684802451368418268602891574982705925091862683432765940185014819227951851615402553897986813205700956398039343993843290313325842563002109463603483238236598305551603700272569149154519853152534724875824089375478956678227804267481), (0, 2, 22817993912672671893597932244409405504181706193725600196171428141388069255871809242122545934154300582856649522824469743708048664945663195153273455741217459597556822317489009162594815336784003567957187672415149465477044369211741738602306373756960881515), (0, 3, 8389611045704761629230981306518350662087671373353399579729414221880286763863560752075179871426361290794864425078052169227173268082251187311951894529829046676347989472010879363183526018928967225674684996263155000569036693698124300739171679783824912108), (1, 0, -8090118798664292843043826281215366528414664100243884546452151981107366753129814645492248256073613384447822779572612689500185157989673627821210577437018923627811991653829265868891813321505820360088578040708599593180320311983338328892601068325211082671), (1, 1, -23258916912078409603566444185403172821548054534652474443698005009183882931930988495127761015839207983315384595623991203040813812289268794973171117187066487006903388402358888109948759829503529218894235636965348987611222417708908293933013271479600482155), (1, 2, -20345223758730952303552252128373741945112423314257770219378382754998323067800780762960412998212229982913471540290043668496325769150610640460049714510614986319650813076266799692146808465771265115293979850947924642431613963179274792110373076187349579626), (2, 0, -27818283958583274941582482253316036100226767870878682923132362971090109455187286590677013420671808287340916892438096085770779348705600382292804143624624635332282368237936330540676989402089120160036275141883827548549724437694177215845328108758396554156), (2, 1, -28370210540907944992042737200569207600926835810735780351806034749586404695517686234311239314963192284583709637135263864746407744909520499112755244768706978058430667282746823520599609954277124057421684411349138576333176526990967724269664668446136418127), (3, 0, -2406717737226066583035631708185699108240100246477440543198756085884436183282761503435387739389738602697718039603803520749371297861538015827171739305033186546786418999567299745886599564439810328729043389831473676202567149510275959187570623412959458560)]
lemma det_u1_1_eq :
    det6Laplace F4_u1_B
      (fun j => rowsU1Lit 4 (C_u1_B j))
      (fun j => rowsU1Lit 6 (C_u1_B j)) = D_u1_1 := by decide +kernel
def D_u1_2 : Poly2 := [(0, 2, -1536), (0, 3, 8064), (0, 4, 57984), (0, 5, -40128), (0, 6, -909504), (0, 7, -2821824), (0, 8, -4577088), (0, 9, -4505472), (0, 10, -2734080), (0, 11, -952320), (0, 12, -147456), (1, 1, -2800), (1, 2, 32544), (1, 3, 215000), (1, 4, -434288), (1, 5, -5946744), (1, 6, -19689792), (1, 7, -34910208), (1, 8, -37589376), (1, 9, -24862720), (1, 10, -9398272), (1, 11, -1572864), (2, 0, -1092), (2, 1, 37872), (2, 2, 268304), (2, 3, -1332856), (2, 4, -15501956), (2, 5, -56631760), (2, 6, -112011680), (2, 7, -133880768), (2, 8, -97603072), (2, 9, -40388096), (2, 10, -7354368), (3, 0, 12068), (3, 1, 130608), (3, 2, -1716584), (3, 3, -20459016), (3, 4, -86182308), (3, 5, -195286624), (3, 6, -263961616), (3, 7, -215040000), (3, 8, -98429696), (3, 9, -19652608), (4, 0, 22700), (4, 1, -963644), (4, 2, -14241044), (4, 3, -73886340), (4, 4, -199186312), (4, 5, -312145808), (4, 6, -289215488), (4, 7, -148326528), (4, 8, -32766464), (5, 0, -187004), (5, 1, -4871828), (5, 2, -34965224), (5, 3, -118964936), (5, 4, -223987944), (5, 5, -241666144), (5, 6, -141128512), (5, 7, -34858240), (6, 0, -633016), (6, 1, -8229016), (6, 2, -39284376), (6, 3, -93929944), (6, 4, -121996736), (6, 5, -82816704), (6, 6, -23149312), (7, 0, -722612), (7, 1, -6233060), (7, 2, -20896416), (7, 3, -34352112), (7, 4, -27840432), (7, 5, -8927552), (8, 0, -328784), (8, 1, -2006384), (8, 2, -4562608), (8, 3, -4583408), (8, 4, -1716544), (9, 0, -43584), (9, 1, -188344), (9, 2, -269272), (9, 3, -127488), (10, 0, -1344), (10, 1, -3520), (10, 2, -2304)]
def P_u1_2 : Poly2 := [(0, 0, -389374770981723035752942068852297054179954838790345084268096290823117241038811469069890363416951346265038875332305070825000040206195122412952459354884335027646457766349823812555382335082485961645197013770398777913865260017898642102670058211626861088), (0, 1, 4085479509329356144478739069152019777074036177249501780526999591524874863224834712742139314424209504021982409113807927665243604452987380518566294933057609722394303221790891645456231377281529357001891674060973445326438322725974407751377360498243740938), (0, 2, -4123594175464046805996867966909470810083758252070422569517718821346693350845378912872885473679536674749380713064790513643319285785708385410170887067177752690522128951795544064100305144683032983079614042027051447565568190112564299785867851868008938272), (1, 0, 20335995861402608125138222473483181037094373659044199459305087422218567968123349673909895294845103952077071513080033076544663102873120068235182160502826035878412272143406379760437879586291198124161579839657876504723244413281080219439492561543114250944), (1, 1, 4068943334489714493853050646392813635045039323173870361718298579488974945786728426782209884582673795285787635041497417888678983767383415273332564023122779398632947033898282619570056756143390821973045682133121491078455594102333508897685394559216897240), (2, 0, 11701365399326763168760263061502880311707697544251137854950608622847959662575784671665904104992219927310311046703095194817410794782297319653428755814370830983883329997598966108496257018130709876954758219621636933459202483927200467560424344659856430368)]
lemma det_u1_2_eq :
    det6Laplace F4_u1_A
      (fun j => rowsU1Lit 8 (C_u1_A j))
      (fun j => rowsU1Lit 12 (C_u1_A j)) = D_u1_2 := by decide +kernel
def D_u1_3 : Poly2 := [(0, 1, 768), (0, 2, -4800), (0, 3, -22656), (0, 4, 31584), (0, 5, 387456), (0, 6, 1135008), (0, 7, 1839936), (0, 8, 1861824), (0, 9, 1184256), (0, 10, 439296), (0, 11, 73728), (1, 0, 728), (1, 1, -13800), (1, 2, -70436), (1, 3, 247452), (1, 4, 2424072), (1, 5, 7563992), (1, 6, 13178864), (1, 7, 14246336), (1, 8, 9595136), (1, 9, 3717248), (1, 10, 624128), (1, 11, -12288), (2, 0, -8248), (2, 1, -69272), (2, 2, 608500), (2, 3, 5876284), (2, 4, 20392824), (2, 5, 39182720), (2, 6, 46038128), (2, 7, 33206432), (2, 8, 13509888), (2, 9, 2245632), (2, 10, -110592), (3, 0, -26156), (3, 1, 615820), (3, 2, 6919508), (3, 3, 28284220), (3, 4, 62039256), (3, 5, 81045616), (3, 6, 63493184), (3, 7, 27273472), (3, 8, 4382208), (3, 9, -432640), (4, 0, 236800), (4, 1, 3949800), (4, 2, 20971624), (4, 3, 55451384), (4, 4, 83275080), (4, 5, 72256080), (4, 6, 32929600), (4, 7, 4827776), (4, 8, -954368), (5, 0, 850308), (5, 1, 7617012), (5, 2, 27016400), (5, 3, 49336808), (5, 4, 48833568), (5, 5, 23656832), (5, 6, 2641920), (5, 7, -1287552), (6, 0, 976928), (6, 1, 6182712), (6, 2, 15344968), (6, 3, 18193080), (6, 4, 9233152), (6, 5, 110688), (6, 6, -1075328), (7, 0, 424208), (7, 1, 1936920), (7, 2, 2999360), (7, 3, 1383568), (7, 4, -637344), (7, 5, -533632), (8, 0, 43464), (8, 1, 79624), (8, 2, -99248), (8, 3, -276032), (8, 4, -140160), (9, 0, -2880), (9, 1, -18048), (9, 2, -30016), (9, 3, -14848), (10, 0, -384), (10, 1, -896), (10, 2, -512)]
def P_u1_3 : Poly2 := [(0, 0, 12213540566948939213686302055051228960145579997559026908241866185531888076956258057649769751968977674106987963070112159971540276093148326400648924526006998637922709527820243418289560409265393466626359935211984527948051202682072708537950618195402027210), (0, 1, -8082724388078079347820053146965569471233685089226450733994953817569074621658251456866513684358160450957320126686283216488865432657068931812118692791050738662109656158438761529757028323273975467643614771167932719619697885315611575768888664584183655127), (0, 2, -27475857071473590448818961550285850438709574639137126880669316374621886009789284336334156909495741837148629673032065303563793789794766007245209231510111933454649570080315147152088543462417705756210658800245109052527170766381175075098732653087600492398), (1, 0, 5019372532908335489113920302567351465617414948861273168438108829822627023638737084278887235329211562661237674189942773258637295831873659111601464358966820456544747898011511518459723480839824773042865959238742089243047480604316193062923447257534084688), (1, 1, -77761730557467391489614648656427394991568689521095878258773481548122888823935300937720648124707096062652011262499103643310935420467144945739738687042650062070419877563520965013823003348879482979452664665557212400641008399394112478961938775931882426537), (2, 0, -52178450963867719331544953633942745237612814655215228858367365187042712978339188839146165425355344957423287290573093765839239418669177943224047191412637145595894175309096247270871999189563633074313908231462992157763262042618992149171381314447877368483)]
lemma det_u1_3_eq :
    det6Laplace F4_u1_A
      (fun j => rowsU1Lit 4 (C_u1_A j))
      (fun j => rowsU1Lit 5 (C_u1_A j)) = D_u1_3 := by decide +kernel
def D_u1_4 : Poly2 := [(0, 1, -624), (0, 2, 9660), (0, 3, -8784), (0, 4, -153000), (0, 5, -217872), (0, 6, 316416), (0, 7, 1311360), (0, 8, 1764096), (0, 9, 1245696), (0, 10, 466944), (0, 11, 73728), (1, 0, -800), (1, 1, 31060), (1, 2, -84844), (1, 3, -826512), (1, 4, -902744), (1, 5, 3552256), (1, 6, 12244576), (1, 7, 16999168), (1, 8, 12705536), (1, 9, 5038080), (1, 10, 816128), (1, 11, -12288), (2, 0, 23466), (2, 1, -195150), (2, 2, -1566032), (2, 3, -776160), (2, 4, 14557624), (2, 5, 47127632), (2, 6, 69282048), (2, 7, 55663104), (2, 8, 23626496), (2, 9, 3967488), (2, 10, -129024), (3, 0, -127474), (3, 1, -1193326), (3, 2, 1252092), (3, 3, 29160176), (3, 4, 96652048), (3, 5, 155066400), (3, 6, 136482496), (3, 7, 62872576), (3, 8, 11053056), (3, 9, -596992), (4, 0, -287292), (4, 1, 2344556), (4, 2, 30592264), (4, 3, 113236816), (4, 4, 206292976), (4, 5, 203907872), (4, 6, 103684736), (4, 7, 19252480), (4, 8, -1588736), (5, 0, 998696), (5, 1, 15944224), (5, 2, 74671416), (5, 3, 164027680), (5, 4, 188630272), (5, 5, 108223040), (5, 6, 21345024), (5, 7, -2659840), (6, 0, 3176164), (6, 1, 24902400), (6, 2, 73609496), (6, 3, 104199776), (6, 4, 69535968), (6, 5, 14485248), (6, 6, -2873088), (7, 0, 3016044), (7, 1, 15861768), (7, 2, 30775296), (7, 3, 24994208), (7, 4, 5203712), (7, 5, -1965824), (8, 0, 1015720), (8, 1, 3619592), (8, 2, 3818192), (8, 3, 467008), (8, 4, -792832), (9, 0, 39264), (9, 1, 2752), (9, 2, -182848), (9, 3, -156416), (10, 0, -3840), (10, 1, -10880), (10, 2, -7680)]
def P_u1_4 : Poly2 := [(0, 0, -3037922154157770893039657593420557626779196409359831060958427641033957363774487668474178350150985945756635329678903365239091232645697619483531193622723429033427535386920249624937502795134402411709678602636122820355387458557305501062992996909419002241), (0, 1, 35199357414082449835228881973192388904486669271350159123374186631637934727403140243940792608834214917227235733563038110842237497632023018532135248543347862324153791886648661182370371552955518780507984199661926620056905056865694420689399550858553002176), (0, 2, 26585154486366060632797862926176881897814930571886441890641398003423359051459318486751163735783213794371472360394383391852799395468965619225340946866929617368774308293196263367272060517125043050008564816039341787521417203206461693007230275390834151566), (1, 0, 27449135946385717910876429121029930906833156786497563715565605631350123379232105467175600716979446945261792999725903314657905874265874589960632106514358381656888755704257406044200580566976458504340140009246920187792631946278965225669646976910855510900), (1, 1, 40397926205615045948883809726563676060392994518704993496431849526502156156190187474826465423313449328199506175842424162581105981152888670591481956312051790977756656468978851795916050098798009879940560214427076727568343329923591438208544609242358081540), (2, 0, 23019659117399430679328116127372045660375773819420309877632884677916207948917389760102547672900730234488322479027790275220651516335139781472234570742629598515748315050619166482192225032021044696397914166459033007010775100790438053206451605606202350244)]
lemma det_u1_4_eq :
    det6Laplace F4_u1_B
      (fun j => rowsU1Lit 4 (C_u1_B j))
      (fun j => rowsU1Lit 5 (C_u1_B j)) = D_u1_4 := by decide +kernel
def D_u1_5 : Poly2 := [(0, 2, 1536), (0, 3, -9600), (0, 4, -45312), (0, 5, 63168), (0, 6, 774912), (0, 7, 2270016), (0, 8, 3679872), (0, 9, 3723648), (0, 10, 2368512), (0, 11, 878592), (0, 12, 147456), (1, 0, -64), (1, 1, 2672), (1, 2, -28464), (1, 3, -171304), (1, 4, 423576), (1, 5, 4908976), (1, 6, 15731248), (1, 7, 27748128), (1, 8, 30281216), (1, 9, 20624128), (1, 10, 8147968), (1, 11, 1449984), (2, 0, 1508), (2, 1, -23600), (2, 2, -246916), (2, 3, 998464), (2, 4, 12470800), (2, 5, 45182688), (2, 6, 88520512), (2, 7, 105684928), (2, 8, 77852416), (2, 9, 32981504), (2, 10, 6248448), (3, 0, -5708), (3, 1, -171096), (3, 2, 1063508), (3, 3, 16163232), (3, 4, 69060080), (3, 5, 154332992), (3, 6, 205315712), (3, 7, 165664640), (3, 8, 75885568), (3, 9, 15373312), (4, 0, -47548), (4, 1, 509084), (4, 2, 11123560), (4, 3, 59716424), (4, 4, 158144720), (4, 5, 240436256), (4, 6, 216146816), (4, 7, 108215936), (4, 8, 23564800), (5, 0, 76676), (5, 1, 3748428), (5, 2, 28453432), (5, 3, 94969016), (5, 4, 171339696), (5, 5, 175836448), (5, 6, 97656448), (5, 7, 23013120), (6, 0, 459764), (6, 1, 6628920), (6, 2, 31258904), (6, 3, 71121168), (6, 4, 86442304), (6, 5, 54416704), (6, 6, 14021120), (7, 0, 554976), (7, 1, 4800504), (7, 2, 15377208), (7, 3, 23474016), (7, 4, 17317184), (7, 5, 4974080), (8, 0, 238080), (8, 1, 1378680), (8, 2, 2908432), (8, 3, 2658944), (8, 4, 890112), (9, 0, 29120), (9, 1, 114976), (9, 2, 148320), (9, 3, 62464), (10, 0, 768), (10, 1, 1792), (10, 2, 1024)]
def P_u1_5 : Poly2 := [(0, 0, -9739895075319456900431398101711270536712127871753310856804349151218939049803904406602930258106048562084554161266760523683968278031027185493883326959676376421376289956151347677337443961123048729811512489047925559609984702767116578171002002352380731148), (0, 1, -40505060862885647838471524464279163947771177331996243156618585776708600753371561545115699712862258378100006835609836102525225495254194984475161291988871614928950521939211784773498341639724791219160463591120485379352216913141588099606477623503621299698), (0, 2, -39283957838697845775434995243813174730043899045423955221195047045983884925523970913798330825392438186560874319047425348831997107483380753547572939948896116385102089480920318518522609563624373441774517624013822087816279246131710782708502198932254798176), (1, 0, -75021050360121435643364127591012893336997162914812177092446779144974236241548172794887746997734208966859078551775864054686165115353140728838352894489135077572794684228468161918781315992102448203476889506017978983746535070650533970837065338974585490512), (1, 1, -135096317923836300112641339008774323063172575955980524322603023980377525576433246027431494245390102225589146497615805534713731585942650774205454279220330252319911069660363495262543286477260603883053246293530392702276140630124536457127758799631684542836), (2, 0, -117977254698901908416018742051864115785183265254343129663860186581671436678290671861602984150913200995949909842982835953686747457306343012385030539764099846932361067916197163158687019273948394355637181090439039232495516773723855013221954701374792006201)]
lemma det_u1_5_eq :
    det6Laplace F4_u1_A
      (fun j => rowsU1Lit 4 (C_u1_A j))
      (fun j => rowsU1Lit 8 (C_u1_A j)) = D_u1_5 := by decide +kernel
def D_u1_6 : Poly2 := [(0, 1, -768), (0, 2, 5568), (0, 3, 16320), (0, 4, -43104), (0, 5, -320160), (0, 6, -859104), (0, 7, -1391328), (0, 8, -1470912), (0, 9, -1001472), (0, 10, -402432), (0, 11, -73728), (1, 0, -792), (1, 1, 15680), (1, 2, 52940), (1, 3, -298016), (1, 4, -2133364), (1, 5, -6010192), (1, 6, -10073040), (1, 7, -10934304), (1, 8, -7635392), (1, 9, -3137408), (1, 10, -568832), (1, 11, 12288), (2, 0, 9552), (2, 1, 54684), (2, 2, -701352), (2, 3, -5452624), (2, 4, -16962908), (2, 5, -30366752), (2, 6, -34334368), (2, 7, -24561568), (2, 8, -10159424), (2, 9, -1724160), (2, 10, 116736), (3, 0, 23184), (3, 1, -700276), (3, 2, -6740732), (3, 3, -24645016), (3, 4, -49007240), (3, 5, -58807048), (3, 6, -42905424), (3, 7, -17218624), (3, 8, -2288128), (3, 9, 481792), (4, 0, -269170), (4, 1, -4047652), (4, 2, -19217130), (4, 3, -44968032), (4, 4, -58927968), (4, 5, -43445824), (4, 6, -15350208), (4, 7, -204416), (4, 8, 1121536), (5, 0, -928014), (5, 1, -7393822), (5, 2, -22669172), (5, 3, -34079244), (5, 4, -24865144), (5, 5, -5203168), (5, 6, 3386880), (5, 7, 1597568), (6, 0, -1013460), (6, 1, -5379284), (6, 2, -10206932), (6, 3, -6815792), (6, 4, 2095120), (6, 5, 4502304), (6, 6, 1409088), (7, 0, -361568), (7, 1, -1102220), (7, 2, -202684), (7, 3, 2331744), (7, 4, 2552368), (7, 5, 737536), (8, 0, 15464), (8, 1, 227676), (8, 2, 637224), (8, 3, 633856), (8, 4, 203072), (9, 0, 10928), (9, 1, 43552), (9, 2, 55072), (9, 3, 22016), (10, 0, 576), (10, 1, 1344), (10, 2, 768)]
def P_u1_6 : Poly2 := [(0, 0, -2931281461935881811677509839202317071458705443406852238132763693531142189405419346532278789420758644602767229526275776490307641002831974574361555590787339501779501126397733865406846684355625416938362229241009459421554001524062901782655482994064573908), (0, 1, 3559403766074733325861646112836146130412530857354701260490647140672121485060442103657436528821132301710969642858771878828448753649231224664563704807031596026218124290944420048408236236692397308793646193491986071291776823540589626851761431088756990216), (0, 2, -2799344115727439834475301930207648460247214928394489570494807250349016914855518809450209401590229603365463899424378498631569388910123977450988272114970862892645949451281520881204303545238423341080548537936068949962124540917293459400745045106881865066), (1, 0, 35693722613698938123363930377533843128801109479532006485853545929421245562099505839658067613332263322870246436004136577045095185506964979815389399543517646200884957434403539667981706762481805830264111643248117402429751422027399090575394055550328545814), (1, 1, 10150960641803787027016354952952769162476872310426359700524440362312727736184059176971554255588833134158915700994287258454069559682404063529535363124878643325011509240452623158586407478949042485978410527002497215354014828491404233698069255303225096226), (2, 0, 21517953022258741398841656844004634524131519422538924394273597768696150371338746963566431513470226540809879799091897782013751805309551358681694724115968415712533206391209193112353018409967316446403206426015785713324339261071017564735602610979357085042)]
lemma det_u1_6_eq :
    det6Laplace F4_u1_A
      (fun j => rowsU1Lit 4 (C_u1_A j))
      (fun j => rowsU1Lit 9 (C_u1_A j)) = D_u1_6 := by decide +kernel
def D_u1_7 : Poly2 := [(0, 1, 1104), (0, 2, -10116), (0, 3, -12876), (0, 4, 112704), (0, 5, 289680), (0, 6, 35520), (0, 7, -760320), (0, 8, -1313280), (0, 9, -1049088), (0, 10, -430080), (0, 11, -73728), (1, 0, 1228), (1, 1, -33040), (1, 2, 4824), (1, 3, 667232), (1, 4, 1437248), (1, 5, -908240), (1, 6, -7518880), (1, 7, -12467072), (1, 8, -10280960), (1, 9, -4388352), (1, 10, -760832), (1, 11, 12288), (2, 0, -24836), (2, 1, 95832), (2, 2, 1359440), (2, 3, 2359744), (2, 4, -6307232), (2, 5, -30029792), (2, 6, -49964384), (2, 7, -43210176), (2, 8, -19356160), (2, 9, -3379200), (2, 10, 135168), (3, 0, 86380), (3, 1, 1110602), (3, 2, 1053116), (3, 3, -15587080), (3, 4, -63024520), (3, 5, -109578832), (3, 6, -101167552), (3, 7, -47947392), (3, 8, -8319232), (3, 9, 655360), (4, 0, 292262), (4, 1, -704328), (4, 2, -18277228), (4, 3, -74735840), (4, 4, -142042016), (4, 5, -143068352), (4, 6, -72290432), (4, 7, -12036864), (4, 8, 1828864), (5, 0, -541778), (5, 1, -10164488), (5, 2, -49364900), (5, 3, -109051608), (5, 4, -123335472), (5, 5, -66743680), (5, 6, -9582464), (5, 7, 3214080), (6, 0, -2099572), (6, 1, -16289080), (6, 2, -46487720), (6, 3, -61570096), (6, 4, -35312832), (6, 5, -2458048), (6, 6, 3648768), (7, 0, -1913996), (7, 1, -9158436), (7, 2, -15185016), (7, 3, -8305728), (7, 4, 2233344), (7, 5, 2626688), (8, 0, -451000), (8, 1, -981120), (8, 2, 382800), (8, 3, 2024800), (8, 4, 1114880), (9, 0, 93536), (9, 1, 389056), (9, 2, 525184), (9, 3, 230784), (10, 0, 8960), (10, 1, 20480), (10, 2, 11520)]
def P_u1_7 : Poly2 := [(0, 0, 6219058950873825494467659384435077730633013575102160638854953071369943950266816278297715810604838103234468174012711201531633756073001890976811671871840037227095856968245480011875978229331395978381575614594947632624569504590408775169622092389032649472), (0, 1, 21515059984574262605275757952360701732430848993171889019738508720805366889749948891529975593743265890241260468898074168603280933700429113403590187982106496523501152804560663051388091954476926177373777919755216855687823519173886590172587972795182770503), (0, 2, 19942945478929489750877593310783618320510791759161857445210181519959863162649735676680940910212821249869875231265115521913409064241979942611393230594997374504080136504232928267049791849781505661640313746613441525275277384034936191599437224513942769462), (1, 0, 11019708848967834266193739492910343490267643686530128372219130639082478713429812441159914864248853931767634796174687275267699770273754376766112476724290478107404295481921377522531650709596697133212274065749389989300642816069133339843708549932303871200), (1, 1, 19093398154436211396478996105603101729139301204825626744336930697336438795822648088881064871536172268707049477098725211343924419047439831371716069803177250829137163259155007941956888887051537813987526301213789266182749590687909509626904288358774477839), (2, 0, -7946550432178178035339712517106194601140179174902762182193222082005941248293182270972696598124181254509400631920001710861692164839761241983697423756346167856517605878650301152320901601835222787400028369428990235430001793153483780654148164737714221995)]
lemma det_u1_7_eq :
    det6Laplace F4_u1_B
      (fun j => rowsU1Lit 4 (C_u1_B j))
      (fun j => rowsU1Lit 9 (C_u1_B j)) = D_u1_7 := by decide +kernel
def D_u1_8 : Poly2 := [(0, 1, 768), (0, 2, -4032), (0, 3, -28992), (0, 4, 20064), (0, 5, 454752), (0, 6, 1410912), (0, 7, 2288544), (0, 8, 2252736), (0, 9, 1367040), (0, 10, 476160), (0, 11, 73728), (1, 0, 824), (1, 1, -13680), (1, 2, -89580), (1, 3, 225128), (1, 4, 2814668), (1, 5, 9276336), (1, 6, 16435920), (1, 7, 17662208), (1, 8, 11614848), (1, 9, 4323968), (1, 10, 685568), (1, 11, -12288), (2, 0, -9968), (2, 1, -79972), (2, 2, 628348), (2, 3, 6715592), (2, 4, 24560640), (2, 5, 48754008), (2, 6, 58219408), (2, 7, 42038720), (2, 8, 16887104), (2, 9, 2744576), (2, 10, -116736), (3, 0, -19432), (3, 1, 663188), (3, 2, 7691632), (3, 3, 33201452), (3, 4, 76500984), (3, 5, 103951104), (3, 6, 83807584), (3, 7, 36731712), (3, 8, 6099456), (3, 9, -481792), (4, 0, 244180), (4, 1, 4190884), (4, 2, 23755092), (4, 3, 67209684), (4, 4, 107586272), (4, 5, 99065936), (4, 6, 48000448), (4, 7, 8029056), (4, 8, -1121536), (5, 0, 843120), (5, 1, 8233576), (5, 2, 31878768), (5, 3, 63659856), (5, 4, 69213936), (5, 5, 37641040), (5, 6, 6044416), (5, 7, -1597568), (6, 0, 995524), (6, 1, 7022708), (6, 2, 19569928), (6, 3, 26514360), (6, 4, 16395040), (6, 5, 2053504), (6, 6, -1409088), (7, 0, 461664), (7, 1, 2419240), (7, 2, 4504064), (7, 3, 3069848), (7, 4, -192272), (7, 5, -737536), (8, 0, 56784), (8, 1, 153112), (8, 2, -8784), (8, 3, -301776), (8, 4, -203072), (9, 0, -2488), (9, 1, -19672), (9, 2, -38336), (9, 3, -22016), (10, 0, -480), (10, 1, -1216), (10, 2, -768)]
def P_u1_8 : Poly2 := [(0, 0, -15685936640973780054631966179078341375764483049314261461350417750476747059080855219211827742397316365802119356996860922386830653796238075202514616497348864983456581360073272616686525824681083518721121683693998474637255856826934428696078850236497365537), (0, 1, -13026998230047965088695045754241788589713106612331468008003613419213932715721618540810408032148069176831259239444549659067961022382352570119215786178265672245502850082279447249083202674477925535186632658654671679911847646986259698771287270002594605584), (0, 2, 12653919416060103848221495625982233566481371915033204468997771250989961366781925779412893904267860714961431094661958263168029810477386238057753708756488620469141820407713498892473386424947221558421881312639716814986041903719873429676843173107559358068), (1, 0, -28216750329856640133250636401404125828026303102002932651460567721236424462175198796873993069257065036555220924544078917217400614276790190348015127296368614455267460104873098989129819014405423069113498253940210428782345520034232258812260277040707541867), (1, 1, 9325444462336048735081381202433032469096878729507871349417119953414570436715438077973340299365915865690661672840592824042940974260357905693078074923744372760764457881760063406305666488024788623933135347952450193107948033227013224778764853810458139794), (2, 0, -9941356884561561266322815650306671703965094089936628014906327556797341096193005473796680756803868013472886539992288342852732622995185185929042310465551658176494224293294142701879583714391979626263870021239746984633237518790278703265760568698459461278)]
lemma det_u1_8_eq :
    det6Laplace F4_u1_A
      (fun j => rowsU1Lit 5 (C_u1_A j))
      (fun j => rowsU1Lit 6 (C_u1_A j)) = D_u1_8 := by decide +kernel
def D_u1_9 : Poly2 := [(0, 1, -624), (0, 2, 10284), (0, 3, -12012), (0, 4, -160320), (0, 5, -212112), (0, 6, 344064), (0, 7, 1338240), (0, 8, 1773312), (0, 9, 1245696), (0, 10, 466944), (0, 11, 73728), (1, 0, -800), (1, 1, 31924), (1, 2, -90992), (1, 3, -862268), (1, 4, -921552), (1, 5, 3712992), (1, 6, 12656352), (1, 7, 17498752), (1, 8, 13063424), (1, 9, 5185536), (1, 10, 840704), (1, 11, -12288), (2, 0, 23862), (2, 1, -197350), (2, 2, -1647456), (2, 3, -915196), (2, 4, 15110488), (2, 5, 49472880), (2, 6, 73064864), (2, 7, 58902272), (2, 8, 25086976), (2, 9, 4222976), (2, 10, -135168), (3, 0, -128116), (3, 1, -1280496), (3, 2, 1057636), (3, 3, 30465824), (3, 4, 103213080), (3, 5, 167559216), (3, 6, 148743744), (3, 7, 69006208), (3, 8, 12196608), (3, 9, -655360), (4, 0, -317842), (4, 1, 2292190), (4, 2, 32368168), (4, 3, 123061376), (4, 4, 228295712), (4, 5, 228941024), (4, 6, 117847360), (4, 7, 22111232), (4, 8, -1828864), (5, 0, 1025124), (5, 1, 17108152), (5, 2, 82476692), (5, 3, 185635624), (5, 4, 218126880), (5, 5, 127605568), (5, 6, 25646208), (5, 7, -3214080), (6, 0, 3442232), (6, 1, 27831712), (6, 2, 84912720), (6, 3, 123938160), (6, 4, 85198400), (6, 5, 18346432), (6, 6, -3648768), (7, 0, 3370556), (7, 1, 18517000), (7, 2, 37526656), (7, 3, 31874672), (7, 4, 7055360), (7, 5, -2626688), (8, 0, 1178652), (8, 1, 4492184), (8, 2, 5086240), (8, 3, 752992), (8, 4, -1114880), (9, 0, 53760), (9, 1, 15480), (9, 2, -248320), (9, 3, -230784), (10, 0, -5120), (10, 1, -15360), (10, 2, -11520)]
def P_u1_9 : Poly2 := [(0, 0, -5428100770025757862723671163910424004402285988256670266447183893570279483257474372548020936900321944383943870001923510570612175559962831705243696137882668492240339825537218449176254983102178347278296735368662336261616273778308103211384661656193028955), (0, 1, -47833431974831280941032614816507984211594700097482753431317244178609313676305106638518396158402722616966323558267495632708530321478342103650807726487716841070569755935955470992682852228236377730459706475416703671596826210176047649605395018466634052098), (0, 2, -29232866035913639411028310847051034251266752704329282618254783686515981780315250983076247417950593498341696879784319198454865098204635472194098457482611936116067144650895113030522965456296411044337274701930641178628270079012526076287236487221896958760), (1, 0, -25375387184975923782977106517585711147897335033683155714551800967865651181485422722241324009433026146824368909871197217873526310704843430283264455808543306308733665290071492525585321369796109060696784469343925794188758866325022354494425809281168868460), (1, 1, -45300506590036957880622069042974542916183626688214995697755051855195309429702149457939884294433806082001798155485284208301487725873909930278992533892491826057677201055813470409161137996191223689415159814204770767456094761689362595685551230193343678786), (2, 0, -17023708867304399166306612542607246583486374128372868711496147723972544439329546406976892115348230513281511419644062340585668883378405847288191361504852463540925491285753781946667359216045067838167290836939128830069886043611024214417471664647726675402)]
lemma det_u1_9_eq :
    det6Laplace F4_u1_B
      (fun j => rowsU1Lit 5 (C_u1_B j))
      (fun j => rowsU1Lit 6 (C_u1_B j)) = D_u1_9 := by decide +kernel
def D_u1_10 : Poly2 := [(0, 2, -1536), (0, 3, 8832), (0, 4, 51648), (0, 5, -51648), (0, 6, -842208), (0, 7, -2545920), (0, 8, -4128480), (0, 9, -4114560), (0, 10, -2551296), (0, 11, -915456), (0, 12, -147456), (1, 0, 32), (1, 1, -2704), (1, 2, 30312), (1, 3, 192016), (1, 4, -428164), (1, 5, -5404596), (1, 6, -17631480), (1, 7, -31199200), (1, 8, -33816704), (1, 9, -22685056), (1, 10, -8760832), (1, 11, -1511424), (2, 0, -1284), (2, 1, 30208), (2, 2, 254852), (2, 3, -1155016), (2, 4, -13860272), (2, 5, -50464536), (2, 6, -99455024), (2, 7, -118931072), (2, 8, -87224064), (2, 9, -36538880), (2, 10, -6789120), (3, 0, 8636), (3, 1, 149108), (3, 2, -1361424), (3, 3, -18050660), (3, 4, -76645292), (3, 5, -172776216), (3, 6, -232137184), (3, 7, -188567104), (3, 8, -86490368), (3, 9, -17417728), (4, 0, 34924), (4, 1, -708808), (4, 2, -12430172), (4, 3, -65738224), (4, 4, -176061792), (4, 5, -272434016), (4, 6, -249308128), (4, 7, -126681216), (4, 8, -27856896), (5, 0, -123428), (5, 1, -4197652), (5, 2, -31119784), (5, 3, -105170632), (5, 4, -194317784), (5, 5, -205075168), (5, 6, -117217792), (5, 7, -28401792), (6, 0, -527252), (6, 1, -7273744), (6, 2, -34613752), (6, 3, -80881872), (6, 4, -101880528), (6, 5, -66882048), (6, 6, -18066944), (7, 0, -622924), (7, 1, -5393592), (7, 2, -17686984), (7, 3, -28067128), (7, 4, -21806144), (7, 5, -6680640), (8, 0, -274368), (8, 1, -1628536), (8, 2, -3575760), (8, 3, -3451792), (8, 4, -1238400), (9, 0, -34368), (9, 1, -142872), (9, 2, -196400), (9, 3, -89344), (10, 0, -960), (10, 1, -2432), (10, 2, -1536)]
def P_u1_10 : Poly2 := [(0, 0, -5592050263226080627123730367587854782281390903877504617777341785132297894548104731795501444576602511871548563992402572996379593321334831981874941623304980087980191758454037422543155088310592772787414710371506243776819095322590655495774261274704145380), (0, 1, -46648130149694548584881590477303874374378497376599181498413204469710644922843837465795386912875582210387212863097419411680815593403775579561171148462544039434101518240924877238362675515371300656053376923789470816574859978720540639324629633750043997212), (0, 2, -40140015199486109614053813271053889800692227492694194076079080491104545860740350145011899123046154849906062660291027405859047863389559978638294214525627117147525150957364511033197480974384339383336856149545734752031048669980929579430855318136056839120), (1, 0, -95556472828663113635212623086676008363118065255629953820040152376173432974543182510562499577434505491864212264003017295469443013774396446741697037996698644646060910516569278338642878873662185055401073980819347322333474487318659868824543253574974948584), (1, 1, -135130987761552843148477437886872929263371448758456675597052260949858454991325445795760961539228983463023081041058066493284468295966899705097050176889048554250948229788663010395498240713174020939681003446832558121027530965625016090864492121171956986888), (2, 0, -110043919032414520306924121708027054933164004762535306773138310518992473911904892758146694936156340497234971591340963551510076490054140098521543910336429941527486855789173600815511533170575952921136753350988654043588925299740934150621038645633373611902)]
lemma det_u1_10_eq :
    det6Laplace F4_u1_A
      (fun j => rowsU1Lit 6 (C_u1_A j))
      (fun j => rowsU1Lit 8 (C_u1_A j)) = D_u1_10 := by decide +kernel
def D_u1_11 : Poly2 := [(0, 1, -768), (0, 2, 4800), (0, 3, 22656), (0, 4, -31584), (0, 5, -387456), (0, 6, -1135008), (0, 7, -1839936), (0, 8, -1861824), (0, 9, -1184256), (0, 10, -439296), (0, 11, -73728), (1, 0, -856), (1, 1, 15336), (1, 2, 71300), (1, 3, -273724), (1, 4, -2509160), (1, 5, -7686968), (1, 6, -13283184), (1, 7, -14313600), (1, 8, -9639104), (1, 9, -3741056), (1, 10, -630272), (1, 11, 12288), (2, 0, 10920), (2, 1, 63896), (2, 2, -713384), (2, 3, -6224964), (2, 4, -20927676), (2, 5, -39598304), (2, 6, -46174544), (2, 7, -33190624), (2, 8, -13471616), (2, 9, -2214912), (2, 10, 122880), (3, 0, 15716), (3, 1, -737452), (3, 2, -7394040), (3, 3, -29087828), (3, 4, -62463564), (3, 5, -80454776), (3, 6, -62280320), (3, 7, -26283168), (3, 8, -3929216), (3, 9, 534016), (4, 0, -271530), (4, 1, -4188800), (4, 2, -21445338), (4, 3, -55210076), (4, 4, -80877168), (4, 5, -68085216), (4, 6, -29291264), (4, 7, -3118848), (4, 8, 1310208), (5, 0, -887596), (5, 1, -7699598), (5, 2, -26350210), (5, 3, -46021696), (5, 4, -42510992), (5, 5, -17427184), (5, 6, 548864), (5, 7, 1969664), (6, 0, -972330), (6, 1, -5798946), (6, 2, -13207540), (6, 3, -13281408), (6, 4, -3552168), (6, 5, 3175072), (6, 6, 1835776), (7, 0, -352880), (7, 1, -1316980), (7, 2, -1101912), (7, 3, 1313528), (7, 4, 2465424), (7, 5, 1015392), (8, 0, 16964), (8, 1, 223084), (8, 2, 668020), (8, 3, 754872), (8, 4, 293984), (9, 0, 12072), (9, 1, 51268), (9, 2, 71360), (9, 3, 32640), (10, 0, 720), (10, 1, 1824), (10, 2, 1152)]
def P_u1_11 : Poly2 := [(0, 0, 3976767810241096964638353077762579185957499768056697402254947661398419753953170867088805275677660951893759780802470678850154153704451258108576777432654981106616973694543200680837374109710867439438808292335117487583673573531434127255907558740832152164), (0, 1, -7171608600737204565482718335560198727327608757766732579251204667124377662584642632674973760096139153279634708154959840366764918623921768673709972439696828783356410179597652662070135903418330878854901002284223269458651616415950254185397442122767454890), (0, 2, -644935788039874721639187804623337881611332712041096579091485733647924648252220656045454744941527587990978120211327426619072526157552225803325399723730952513284634828267430071709139277559036701287634962711484255764879399972488471180143161338307865184), (1, 0, -40253794913020923075002397204111096209273326171357277376461741845180751397840996473578188680455685097416480293474407122268947352364519339578667513153669614364820189046892588186869354033089701965253522971786622031655651913072898653276798640183087156990), (1, 1, -27460871055406646387567420849923253333850130604826364120233078576572445162428326746495065783280405772258122838514683387713130062392503262532345685357998032840824268246520449156224823832208991023281702842033455198357060849569309093258927199198413555192), (2, 0, -35908033093838648790555716106016318468968353658967233039424027120024083979853098033159666200638111064745854037146640156682460538271989695274606851487156890595742657275868828525243129737797754708871124490143226338350714527064087823497714707471891122056)]
lemma det_u1_11_eq :
    det6Laplace F4_u1_A
      (fun j => rowsU1Lit 9 (C_u1_A j))
      (fun j => rowsU1Lit 10 (C_u1_A j)) = D_u1_11 := by decide +kernel
def D_u1_12 : Poly2 := [(0, 1, 1104), (0, 2, -10740), (0, 3, -9648), (0, 4, 120024), (0, 5, 283920), (0, 6, 7872), (0, 7, -787200), (0, 8, -1322496), (0, 9, -1049088), (0, 10, -430080), (0, 11, -73728), (1, 0, 1284), (1, 1, -33976), (1, 2, 9068), (1, 3, 697140), (1, 4, 1457792), (1, 5, -1028576), (1, 6, -7843648), (1, 7, -12878912), (1, 8, -10594304), (1, 9, -4526592), (1, 10, -785408), (1, 11, 12288), (2, 0, -25424), (2, 1, 93112), (2, 2, 1421332), (2, 3, 2520400), (2, 4, -6596416), (2, 5, -31737232), (2, 6, -52988864), (2, 7, -45966976), (2, 8, -20666240), (2, 9, -3618816), (2, 10, 141312), (3, 0, 83732), (3, 1, 1177974), (3, 2, 1317244), (3, 3, -16205556), (3, 4, -67657744), (3, 5, -119337632), (3, 6, -111296064), (3, 7, -53210304), (3, 8, -9314816), (3, 9, 716800), (4, 0, 317346), (4, 1, -567062), (4, 2, -19168244), (4, 3, -81505288), (4, 4, -158734824), (4, 5, -163023184), (4, 6, -83859712), (4, 7, -14305792), (4, 8, 2095104), (5, 0, -532808), (5, 1, -10768596), (5, 2, -54513592), (5, 3, -124714840), (5, 4, -145744816), (5, 5, -81650016), (5, 6, -12588480), (5, 7, 3862272), (6, 0, -2226918), (6, 1, -18032620), (6, 2, -54029836), (6, 3, -75491864), (6, 4, -46377648), (6, 5, -4640000), (6, 6, 4607616), (7, 0, -2063040), (7, 1, -10625204), (7, 2, -19325040), (7, 3, -12490464), (7, 4, 1654720), (7, 5, 3492224), (8, 0, -488388), (8, 1, -1337804), (8, 2, -103544), (8, 3, 2255776), (8, 4, 1562688), (9, 0, 98400), (9, 1, 448568), (9, 2, 678864), (9, 3, 340416), (10, 0, 10880), (10, 1, 27360), (10, 2, 17280)]
def P_u1_12 : Poly2 := [(0, 0, -8813778724133088918730812728635289492555616903372400288680095697618523919260662478060214924388246074107241462278190814740751552904640777107989465394918803894713778904462827048269112041378615838361666115277682595838342400242670844736035265260674393007), (0, 1, -11898122446820587105798996836800762598418303701939876487171585805261767311483898035297339860218843951175531142285003297325752885787607634769895475295652862903939972156724933144689131399974901390850829372852787430186668287965422351261121925045175582337), (0, 2, -17328234506964264543323566752103312933943619799071989806775368518389334558751071283266048424132361585446433444094787414878680126138311535999227250514102906387844727012315560869928403744102112909991667848211387166220894352105434057468258468458772259440), (1, 0, -1651067070822875916711347497646362898749134005251777128251516753074533887026138824374796692015341050534546168377362746321831161098768666750976096294678356689049774306991799452982251460795055722307815204893823145214880521576007476613025217285596515331), (1, 1, 2737886555179831353814372430973624185768719249849061527859231266598264727422842650015854911204364914834824467967843658537528085584576852580979957063972305242013826859938146443139826007970680435168826766855768043857486123048234223574466637443017147678), (2, 0, 12319113791971010262246387749667090389961642839589652466608980240453377521967894742906975773853224915565673645038436270256109154872354740883709164554199318988387422431171146625900042113750026660674977021491726143459909845852766104762260134344761796112)]
lemma det_u1_12_eq :
    det6Laplace F4_u1_B
      (fun j => rowsU1Lit 9 (C_u1_B j))
      (fun j => rowsU1Lit 10 (C_u1_B j)) = D_u1_12 := by decide +kernel
def D_u1_13 : Poly2 := [(0, 1, 480), (0, 2, -5208), (0, 3, 14280), (0, 4, 14544), (0, 5, -299568), (0, 6, -810144), (0, 7, -432768), (0, 8, 1200768), (0, 9, 2470656), (0, 10, 2064384), (0, 11, 860160), (0, 12, 147456), (1, 0, 428), (1, 1, -13668), (1, 2, 60652), (1, 3, 17264), (1, 4, -1707800), (1, 5, -4639440), (1, 6, -1397280), (1, 7, 12141440), (1, 8, 23941184), (1, 9, 20992896), (1, 10, 9316864), (1, 11, 1708032), (2, 0, -8116), (2, 1, 80152), (2, 2, -44036), (2, 3, -3699388), (2, 4, -10407744), (2, 5, 1320008), (2, 6, 50334368), (2, 7, 99574176), (2, 8, 93027456), (2, 9, 44412416), (2, 10, 8773632), (3, 0, 31754), (3, 1, -55324), (3, 2, -3785228), (3, 3, -11567016), (3, 4, 11379776), (3, 5, 111897552), (3, 6, 231448512), (3, 7, 234499712), (3, 8, 121854208), (3, 9, 26169856), (4, 0, -956), (4, 1, -1849874), (4, 2, -6738700), (4, 3, 19024364), (4, 4, 145034720), (4, 5, 327603920), (4, 6, 367883200), (4, 7, 211093248), (4, 8, 49798144), (5, 0, -367614), (5, 1, -2108164), (5, 2, 13970296), (5, 3, 110738848), (5, 4, 288059120), (5, 5, 368820288), (5, 6, 237997056), (5, 7, 62429056), (6, 0, -358292), (6, 1, 4528592), (6, 2, 47591828), (6, 3, 153550728), (6, 4, 233095680), (6, 5, 173242400), (6, 6, 51261824), (7, 0, 503664), (7, 1, 10250636), (7, 2, 46124320), (7, 3, 87914496), (7, 4, 77707200), (7, 5, 26372032), (8, 0, 860832), (8, 1, 6717096), (8, 2, 17592616), (8, 3, 19290064), (8, 4, 7642624), (9, 0, 335232), (9, 1, 1446240), (9, 2, 2056384), (9, 3, 965824), (10, 0, 12288), (10, 1, 32128), (10, 2, 21120)]
def P_u1_13 : Poly2 := [(0, 0, -6059789525378085826278838736938342264959586469097226839885191714050790032211126966532998202412367685635102344072901325663475490982516222906077299535123532205661605364314739815334628530762015405942946555591936505964180067415416585458936157246440561751), (0, 1, 5677410258230309398053965492086704480182127947649602335004375495736402036480728351367392236160811399650358206817565144325355595380856032569462907499632512699989684221714699573266993134129512965685607641741494757204869461710521114557620773588322593354), (0, 2, 3830903195975703143633877208531298487650721927811821734390966958197214134356971578292874489968272997226857301171971910033344342574831315655048256756782002836668766013593562865002550334170666061585437575305563888697018036301120627002455225040328026368), (1, 0, 23197804390225507535127472367380053694102601874661494835769786309824450413945800029548063787430049437500118733328082528373051197456400707067212283219304827285447490255568240444293799223892414969145519214492627654305172148231388512608401627107790321437), (1, 1, 23265401336257980317003169290970808439529707444128971986789614187309397342647842335075995325757822383748735678114482464396744040578429873402149193862278043731083260631959938043914631423988657145250532423800511329759373747282303077974596121826656001196), (2, 0, 19757525197730134197430660560208946058064099624738222685117495397631496841069503219339563171103491768569168063138039024162070564019230976665967751018496305694339816285761116393973568101675822400632695905360499529850676417008517304729593752721586780373)]
lemma det_u1_13_eq :
    det6Laplace F4_u1_B
      (fun j => rowsU1Lit 4 (C_u1_B j))
      (fun j => rowsU1Lit 8 (C_u1_B j)) = D_u1_13 := by decide +kernel
def D_u1_14 : Poly2 := [(0, 1, -480), (0, 2, 5208), (0, 3, -14904), (0, 4, -11316), (0, 5, 306888), (0, 6, 804384), (0, 7, 405120), (0, 8, -1227648), (0, 9, -2479872), (0, 10, -2064384), (0, 11, -860160), (0, 12, -147456), (1, 0, -484), (1, 1, 13868), (1, 2, -59776), (1, 3, -13240), (1, 4, 1744772), (1, 5, 4719232), (1, 6, 1375776), (1, 7, -12465152), (1, 8, -24518336), (1, 9, -21504000), (1, 10, -9553408), (1, 11, -1751040), (2, 0, 8600), (2, 1, -77136), (2, 2, 35984), (2, 3, 3793304), (2, 4, 10868604), (2, 5, -1096224), (2, 6, -52209824), (2, 7, -104051872), (2, 8, -97592320), (2, 9, -46711040), (2, 10, -9231360), (3, 0, -30678), (3, 1, 41084), (3, 2, 3908144), (3, 3, 12416736), (3, 4, -10999152), (3, 5, -117630680), (3, 6, -246698320), (3, 7, -251835840), (3, 8, -131482880), (3, 9, -28292608), (4, 0, -4822), (4, 1, 1920726), (4, 2, 7417232), (4, 3, -19082296), (4, 4, -154692840), (4, 5, -355832672), (4, 6, -404104096), (4, 7, -233680768), (4, 8, -55387392), (5, 0, 381754), (5, 1, 2343022), (5, 2, -14406956), (5, 3, -119764052), (5, 4, -318237688), (5, 5, -413782352), (5, 6, -270218752), (5, 7, -71531776), (6, 0, 389350), (6, 1, -4783140), (6, 2, -52073188), (6, 3, -172029648), (6, 4, -266479472), (6, 5, -201592512), (6, 6, -60594304), (7, 0, -549720), (7, 1, -11324216), (7, 2, -52221700), (7, 3, -102110456), (7, 4, -92561728), (7, 5, -32197440), (8, 0, -970144), (8, 1, -7692484), (8, 2, -20736480), (8, 3, -23500672), (8, 4, -9636160), (9, 0, -394560), (9, 1, -1752640), (9, 2, -2572352), (9, 3, -1248864), (10, 0, -14080), (10, 1, -38112), (10, 2, -25920)]
def P_u1_14 : Poly2 := [(0, 0, -13451169063199833120821316624989187741877809512147974296738992925472034950754450529082737219512529534377723715959071321751717240099022312135681085074320913649449850669520201275844808270197875275605733165067512827490477821644925925570351585858003363846), (0, 1, 14896255258118331357373000257616158687189991121861064662184316695627252164324046913727199123251495861593551039735594744479322574421737897573254620908483667008474134563646866637714877303793566533249922724991475338427515451430296169074020542529164938282), (0, 2, 10499230433348926314294649634628035975500871753565658932929564985748026626169397230019610587166252929141772688065494805106284804709972055054387489455192445016535179667097426972399301212122888120638973703267257315980908544912060918851017998371972785392), (1, 0, 25725834835104627952906920999278102219549002909863567417881822612714870413732048649587121222688884930828140282144877257461443631013475465715024924275334420293542775940516834767543278958385701501939569008918176194129721567183846989543826413704181711857), (1, 1, 31701939069538312055185003009087312776783196669159274523122203068701540296125676179096120296818130024861962941039632430490298289642960346217954778042216304344565107562641619250900606768950203457195466110879723371073780180115740159367496489229202306630), (2, 0, 11327689844451691780910771517822299418759161002878891109546416886248292057789845270198913039719972690480458063674303031338019394995396514279718110751850499351502616256088999913884384037649435184768706758281203169611340069259857127018478859613123828362)]
lemma det_u1_14_eq :
    det6Laplace F4_u1_B
      (fun j => rowsU1Lit 6 (C_u1_B j))
      (fun j => rowsU1Lit 8 (C_u1_B j)) = D_u1_14 := by decide +kernel
def D_u1_15 : Poly2 := [(0, 1, -480), (0, 2, 5208), (0, 3, -15048), (0, 4, -10896), (0, 5, 308112), (0, 6, 803472), (0, 7, 400416), (0, 8, -1232256), (0, 9, -2481408), (0, 10, -2064384), (0, 11, -860160), (0, 12, -147456), (1, 0, -540), (1, 1, 14308), (1, 2, -60440), (1, 3, -15756), (1, 4, 1779308), (1, 5, 4845592), (1, 6, 1486824), (1, 7, -12627536), (1, 8, -24988224), (1, 9, -21971328), (1, 10, -9777664), (1, 11, -1794048), (2, 0, 9356), (2, 1, -78624), (2, 2, 25724), (2, 3, 3942060), (2, 4, 11511916), (2, 5, -540976), (2, 6, -53671912), (2, 7, -108171184), (2, 8, -101959744), (2, 9, -48957440), (2, 10, -9695232), (3, 0, -31878), (3, 1, 28000), (3, 2, 4148758), (3, 3, 13626820), (3, 4, -10201868), (3, 5, -123184384), (3, 6, -261979632), (3, 7, -269261728), (3, 8, -141210752), (3, 9, -30476800), (4, 0, -12092), (4, 1, 2082474), (4, 2, 8471794), (4, 3, -18937112), (4, 4, -165492180), (4, 5, -386540016), (4, 6, -442584384), (4, 7, -257356864), (4, 8, -61234688), (5, 0, 420252), (5, 1, 2784792), (5, 2, -14888344), (5, 3, -131152672), (5, 4, -354106472), (5, 5, -464686368), (5, 6, -305422592), (5, 7, -81226496), (6, 0, 475102), (6, 1, -5078670), (6, 2, -58423136), (6, 3, -196312792), (6, 4, -307195984), (6, 5, -234068400), (6, 6, -70727168), (7, 0, -584588), (7, 1, -13003512), (7, 2, -61173836), (7, 3, -120979616), (7, 4, -110522352), (7, 5, -38658016), (8, 0, -1140848), (8, 1, -9258924), (8, 2, -25289132), (8, 3, -28889064), (8, 4, -11901408), (9, 0, -491488), (9, 1, -2206952), (9, 2, -3253384), (9, 3, -1579248), (10, 0, -17024), (10, 1, -45408), (10, 2, -30240)]
def P_u1_15 : Poly2 := [(0, 0, 4482684276087137608394444554520900596829901936623410741594150710458634042211575439478474834195750679684790416156268070211301263604933289328015016405335701698285046163565686060138721654348251678439635690545795907761823514556097654404624735835866951098), (0, 1, -2482852005197739063100120545812240544354482079132743022412712673451133079786396795855871692911624122929869746803268533148194052490959359825133801830240835774974281338461395172915893662098364727556488366632402551920877399052384103399965901177801054432), (0, 2, -1688675701120912526045086431946551607118063126413175774136845761083458205750667507640282325864726593820346332585130324402570420443253128898447071054501688726921223225264127528621574322509223134411583560402729315503552894649157195340341802259833779808), (1, 0, -7601854739590984529785111110380423484225098975167087132202104294955788960371079900232107155670982409846904296046307437662175440433703255356139760303262561758076538206101149270561866139201336123840221390544465352766068701940394949695015516860017635048), (1, 1, -2280522747029050534545540929866003975118107522653863294131571150975724784097837743724348444733755911730286220870520861093272922040039233257454522613266145328266916953090457921749867246927738253726651964676304000507894943537746216383309860904156763556), (2, 0, 3913954919303085679275167335476626576149797534939521948007656068570613607671406980690988997686126209987067650177716874131917444769177494257982410613041162348383621416792110754018886331694440741169164915848907754593096774589000873071487612264766609596)]
lemma det_u1_15_eq :
    det6Laplace F4_u1_B
      (fun j => rowsU1Lit 8 (C_u1_B j))
      (fun j => rowsU1Lit 12 (C_u1_B j)) = D_u1_15 := by decide +kernel
def D_u1_16 : Poly2 := [(0, 0, -154), (0, 1, 1984), (0, 2, -7804), (0, 3, -1120), (0, 4, 41200), (0, 5, 11200), (0, 6, -102720), (0, 7, -82048), (0, 8, 67072), (0, 9, 107520), (0, 10, 36864), (1, 0, 3050), (1, 1, -26748), (1, 2, 19424), (1, 3, 227032), (1, 4, -21344), (1, 5, -854208), (1, 6, -662784), (1, 7, 729984), (1, 8, 1285120), (1, 9, 664576), (1, 10, 180224), (1, 11, 49152), (2, 0, -21778), (2, 1, 62596), (2, 2, 445988), (2, 3, -327296), (2, 4, -2909664), (2, 5, -2264736), (2, 6, 3520576), (2, 7, 7093120), (2, 8, 5176832), (2, 9, 2324480), (2, 10, 663552), (3, 0, 45358), (3, 1, 371780), (3, 2, -822856), (3, 3, -5197560), (3, 4, -4176736), (3, 5, 9944384), (3, 6, 23637504), (3, 7, 22986368), (3, 8, 13353472), (3, 9, 4026368), (4, 0, 111088), (4, 1, -833076), (4, 2, -5108128), (4, 3, -4349728), (4, 4, 18116784), (4, 5, 52014752), (4, 6, 64606592), (4, 7, 44851200), (4, 8, 14432256), (5, 0, -307432), (5, 1, -2589448), (5, 2, -2378584), (5, 3, 21833696), (5, 4, 77650880), (5, 5, 120266816), (5, 6, 97091712), (5, 7, 33753088), (6, 0, -519836), (6, 1, -482584), (6, 2, 16952712), (6, 3, 77888976), (6, 4, 150000416), (6, 5, 140596096), (6, 6, 53626880), (7, 0, 40744), (7, 1, 7710784), (7, 2, 50142672), (7, 3, 123194656), (7, 4, 136520448), (7, 5, 58323968), (8, 0, 1563640), (8, 1, 18612872), (8, 2, 63094000), (8, 3, 86326976), (8, 4, 42552832), (9, 0, 2996744), (9, 1, 17794944), (9, 2, 33024288), (9, 3, 19689984), (10, 0, 1991744), (10, 1, 6484352), (10, 2, 5104640), (11, 0, 415360), (11, 1, 537600)]
def P_u1_16 : Poly2 := [(0, 0, -251000783958545220487573326955663152927274657631773822074413935985329299590472428071058988537120698475554782702750832544193670458257667373180231361500651493861469085448846435847957229073627534937664365468451418421950169380974218750183615932447251376), (0, 1, -1028836388508939943669141302035175439131323933284623857518572591226409781176068607398775756670991714062672821126261649374245372449862207587748530644974245312552157489347439251153116905633899255714851233705871804711189422751626352747143089520275350196), (0, 2, -1028297881718467552907381916341539373557950186107508566063216623612566713469459695864895101219199949754339875448358374203172118971973538393214001570361730487227938661861125420516441418858376447952164687475569472534617476129396184179670197899404732468), (1, 0, -1193739368083841102977728210468843136611656785569656320564955592800149141771722368843500925790302771724837863918722000459319083044336351479586625404465636607748411626933797241006348791214616118232256912965486643483839895069085274446959703576665817432), (1, 1, -1387256858930538091958616676969683133694382605670931146897635010900348938961600095047043522610694042069952843766256986054326696220614598093274309730749578057215259726210936011158546130691526442217354639741431293382002279438823115394704311241609013610), (2, 0, 87028632462192586261556325162072155253325053555657448213883590605642558413349857936726074504718226258265696967816109455669229967314544322321835215940932192093616044180781821168220787821260998494219872578727396326967829959969800309907687721629337564)]
lemma det_u1_16_eq :
    det6Laplace F4_u1_C
      (fun j => rowsU1Lit 4 (C_u1_C j))
      (fun j => rowsU1Lit 6 (C_u1_C j)) = D_u1_16 := by decide +kernel
def D_u1_17 : Poly2 := [(0, 0, -116), (0, 1, 1254), (0, 2, 572), (0, 3, -24476), (0, 4, -7544), (0, 5, 155408), (0, 6, 204000), (0, 7, -233152), (0, 8, -784000), (0, 9, -777728), (0, 10, -353280), (0, 11, -61440), (1, 0, 2324), (1, 1, -5542), (1, 2, -99244), (1, 3, 73056), (1, 4, 1096760), (1, 5, 1088880), (1, 6, -2984000), (1, 7, -8119808), (1, 8, -7958272), (1, 9, -3523584), (1, 10, -487424), (1, 11, 49152), (2, 0, -9570), (2, 1, -122080), (2, 2, 385248), (2, 3, 2892516), (2, 4, 1562136), (2, 5, -14610768), (2, 6, -35445792), (2, 7, -34423232), (2, 8, -14288768), (2, 9, -841216), (2, 10, 638976), (3, 0, -44456), (3, 1, 566482), (3, 2, 3521772), (3, 3, -1270824), (3, 4, -36761320), (3, 5, -84328560), (3, 6, -80637440), (3, 7, -28233216), (3, 8, 4496640), (3, 9, 3656704), (4, 0, 270814), (4, 1, 1883718), (4, 2, -5598496), (4, 3, -51837752), (4, 4, -117303296), (4, 5, -107166720), (4, 6, -19613184), (4, 7, 27346432), (4, 8, 12058112), (5, 0, 290696), (5, 1, -5368164), (5, 2, -40649396), (5, 3, -93804424), (5, 4, -72529168), (5, 5, 28467648), (5, 6, 67928064), (5, 7, 25115392), (6, 0, -1710168), (6, 1, -15859676), (6, 2, -37804944), (6, 3, -7686704), (6, 4, 77783872), (6, 5, 96423296), (6, 6, 33922432), (7, 0, -2118808), (7, 1, -4000080), (7, 2, 21498040), (7, 3, 75670208), (7, 4, 81949184), (7, 5, 29099904), (8, 0, 1057084), (8, 1, 12151920), (8, 2, 35603552), (8, 3, 39397856), (8, 4, 14506304), (9, 0, 1716320), (9, 1, 6918008), (9, 2, 8539968), (9, 3, 3089088), (10, 0, 185656), (10, 1, 60464), (10, 2, -253440), (11, 0, -102560), (11, 1, -134400)]
def P_u1_17 : Poly2 := [(0, 0, 441156624128164403075708980703839380546772101255988544233925857514174789971391537064860665754376817667335612837105935263010681286044584787456341331077916534768319145131144534036497688523223733830621109671051809566560560926916160722196355422506618940), (0, 1, -280122873340445370485465307131225613807268182547951519091646030721439788691289749033530885082502631386643467809888964073032179694702025398503693775844247989083544378312608219432804373459968234785152845110724895606405362586653635778360634178670267444), (0, 2, -670046457972328013597914943690606539219139950078710181769967048848910052250620292277481399305513463793480992787080848686800611470688155258343608335824950780509633262673987343114732208627100018867635554296798006312373915850924408307784708496183143800), (1, 0, -656330885086513619419578621211181263896682390806346000318320051124988257068331630372081838735073833236132290099451805172536925441695144472943908953704966988190964829143565579910067312619748802631906889173041114682583710142904701932808641532264195618), (1, 1, -521539891233168039081920002115244093145849698122294473692358153882004733218760642619932783800690339623739279562585353485477013081504823233947966837345770610399937607590201525608805361974093299698454810856406665344067985630733352990862527641730122954), (2, 0, 382496211809142724803877182193798608273873074886593229186945163649490750557438881795981265724440599357315902722747345261953652695851577515389794282407060004757127305288374423899834573634184141530151538741073494967907993404311714942310331220988199664)]
lemma det_u1_17_eq :
    det6Laplace F4_u1_C
      (fun j => rowsU1Lit 5 (C_u1_C j))
      (fun j => rowsU1Lit 6 (C_u1_C j)) = D_u1_17 := by decide +kernel
def D_u1_18 : Poly2 := [(0, 0, 144), (0, 1, -2040), (0, 2, 3396), (0, 3, 23760), (0, 4, -6424), (0, 5, -142592), (0, 6, -176864), (0, 7, 142528), (0, 8, 564864), (0, 9, 604672), (0, 10, 304128), (0, 11, 61440), (1, 0, -3420), (1, 1, 18402), (1, 2, 88572), (1, 3, -151236), (1, 4, -1013168), (1, 5, -929344), (1, 6, 2188576), (1, 7, 6141696), (1, 8, 6265344), (1, 9, 2948608), (1, 10, 419840), (1, 11, -73728), (2, 0, 20076), (2, 1, 92552), (2, 2, -551268), (2, 3, -2654340), (2, 4, -1155776), (2, 5, 11736752), (2, 6, 27830912), (2, 7, 27196096), (2, 8, 11232128), (2, 9, 36352), (2, 10, -946176), (3, 0, 20616), (3, 1, -716168), (3, 2, -3137168), (3, 3, 1860056), (3, 4, 31232496), (3, 5, 68124496), (3, 6, 62949984), (3, 7, 18337920), (3, 8, -8884992), (3, 9, -5407744), (4, 0, -313920), (4, 1, -1544076), (4, 2, 6099364), (4, 3, 45775392), (4, 4, 96675336), (4, 5, 79580240), (4, 6, -2419840), (4, 7, -41743232), (4, 8, -18054144), (5, 0, -167108), (5, 1, 5573390), (5, 2, 36937020), (5, 3, 77957168), (5, 4, 43383328), (5, 5, -64219104), (5, 6, -99271616), (5, 7, -38780928), (6, 0, 1721988), (6, 1, 14751952), (6, 2, 30785516), (6, 3, -14248704), (6, 4, -120578672), (6, 5, -143426432), (6, 6, -55581952), (7, 0, 2026972), (7, 1, 2410220), (7, 2, -33634568), (7, 3, -112370176), (7, 4, -130620224), (7, 5, -53244608), (8, 0, -1193976), (8, 1, -16809264), (8, 2, -56608384), (8, 3, -73216224), (8, 4, -33115584), (9, 0, -2639540), (9, 1, -13930008), (9, 2, -23213168), (9, 3, -12478176), (10, 0, -1176328), (10, 1, -3436448), (10, 2, -2478080), (11, 0, -151120), (11, 1, -192000)]
def P_u1_18 : Poly2 := [(0, 0, 87137724619250980937392745637813861197895522704087394093729264782717984134669218761814634759483055737933858519741602760662616265947724796950840330863444965880350469330299820135004793491312748619414223685383454146305758520402529820288857737553749044), (0, 1, 22327590619148537912731666434727452790009352793648181720030033627264855433265500395439438524855263219060043906062250289003266492624019799988398080931998536144833337297469275763399709601564554314747675907823226556762117331408880224891499888546296122), (1, 0, -91481090284691340540373406719075188077224976357546027448162847996171322744655380384506269454670841159191903694341615461967199560590018851469828200938337900786421642319739269549622881354752450999387132037748678396201354458865348930898341124352352064)]
lemma det_u1_18_eq :
    det6Laplace F4_u1_C
      (fun j => rowsU1Lit 9 (C_u1_C j))
      (fun j => rowsU1Lit 10 (C_u1_C j)) = D_u1_18 := by decide +kernel
def certU1Sum : Poly2 := pAdd (pMul P_u1_0 D_u1_0) (pAdd (pMul P_u1_1 D_u1_1) (pAdd (pMul P_u1_2 D_u1_2) (pAdd (pMul P_u1_3 D_u1_3) (pAdd (pMul P_u1_4 D_u1_4) (pAdd (pMul P_u1_5 D_u1_5) (pAdd (pMul P_u1_6 D_u1_6) (pAdd (pMul P_u1_7 D_u1_7) (pAdd (pMul P_u1_8 D_u1_8) (pAdd (pMul P_u1_9 D_u1_9) (pAdd (pMul P_u1_10 D_u1_10) (pAdd (pMul P_u1_11 D_u1_11) (pAdd (pMul P_u1_12 D_u1_12) (pAdd (pMul P_u1_13 D_u1_13) (pAdd (pMul P_u1_14 D_u1_14) (pAdd (pMul P_u1_15 D_u1_15) (pAdd (pMul P_u1_16 D_u1_16) (pAdd (pMul P_u1_17 D_u1_17) (pMul P_u1_18 D_u1_18))))))))))))))))))
lemma cert_u1 : certU1Sum = [(0, 0, 27784675921034453288605961371953419871688798987082217821360798807826215643703125120554412574436742086981073962130518832002963686981310885741042910398087108311685907472759271792371671393723057243911770994725924327330244085719337875095138793848777200)] := by decide +kernel

/-! ### 5. Main Branch P Theorem: Zero Solutions on `w = 0` with `DimKerGe4` -/

lemma branchP_m0 {K : Type} [Field K] [CharZero K] :
    ¬DimKerGe4 (netP (1 : K) 0 0 0) := by
  intro h4
  rw [← eval2_OmM0] at h4
  have hm := minor_laplace_eq_zero OmM0 rowsM0Lit rows9_OmM0_eq (0 : K) 0 h4
    C_m0 C_m0_inj F4_m0 F4_m0_eq 4 5
  rw [cert_m0] at hm
  simp only [eval2, pow_zero, mul_one, add_zero] at hm
  exact (Int.cast_ne_zero (α := K).mpr (by decide : (76800 : Int) ≠ 0)) hm

lemma branchP_u0 {K : Type} [Field K] [CharZero K] (x : K) :
    ¬DimKerGe4 (netP x 1 0 0) := by
  intro h4
  rw [← eval2_OmU0] at h4
  have h1 := minor_laplace_eq_zero OmU0 rowsU0Lit rows9_OmU0_eq x 0 h4
    C_u0_1 C_u0_1_inj F4_u0_1 F4_u0_1_eq 4 5
  have h2 := minor_laplace_eq_zero OmU0 rowsU0Lit rows9_OmU0_eq x 0 h4
    C_u0_2 C_u0_2_inj F4_u0_2 F4_u0_2_eq 7 8
  rw [det_u0_1_eq] at h1; rw [det_u0_2_eq] at h2
  have hc := congrArg (eval2 x (0 : K)) cert_u0
  rw [eval2_pAdd, eval2_pMul, eval2_pMul, h1, h2, mul_zero, mul_zero, add_zero] at hc
  simp only [eval2, pow_zero, mul_one, add_zero] at hc
  exact (Int.cast_ne_zero (α := K).mpr (by decide : (-1727063511304455661289472000 : Int) ≠ 0)) hc.symm

lemma branchP_u1 {K : Type} [Field K] [CharZero K] (x y : K) :
    ¬DimKerGe4 (netP x y 1 0) := by
  intro h4
  rw [← eval2_OmU1] at h4
  have h_0 := minor_laplace_eq_zero OmU1 rowsU1Lit rows9_OmU1_eq x y h4 C_u1_A C_u1_A_inj F4_u1_A F4_u1_A_eq 4 6
  rw [det_u1_0_eq] at h_0
  have h_1 := minor_laplace_eq_zero OmU1 rowsU1Lit rows9_OmU1_eq x y h4 C_u1_B C_u1_B_inj F4_u1_B F4_u1_B_eq 4 6
  rw [det_u1_1_eq] at h_1
  have h_2 := minor_laplace_eq_zero OmU1 rowsU1Lit rows9_OmU1_eq x y h4 C_u1_A C_u1_A_inj F4_u1_A F4_u1_A_eq 8 12
  rw [det_u1_2_eq] at h_2
  have h_3 := minor_laplace_eq_zero OmU1 rowsU1Lit rows9_OmU1_eq x y h4 C_u1_A C_u1_A_inj F4_u1_A F4_u1_A_eq 4 5
  rw [det_u1_3_eq] at h_3
  have h_4 := minor_laplace_eq_zero OmU1 rowsU1Lit rows9_OmU1_eq x y h4 C_u1_B C_u1_B_inj F4_u1_B F4_u1_B_eq 4 5
  rw [det_u1_4_eq] at h_4
  have h_5 := minor_laplace_eq_zero OmU1 rowsU1Lit rows9_OmU1_eq x y h4 C_u1_A C_u1_A_inj F4_u1_A F4_u1_A_eq 4 8
  rw [det_u1_5_eq] at h_5
  have h_6 := minor_laplace_eq_zero OmU1 rowsU1Lit rows9_OmU1_eq x y h4 C_u1_A C_u1_A_inj F4_u1_A F4_u1_A_eq 4 9
  rw [det_u1_6_eq] at h_6
  have h_7 := minor_laplace_eq_zero OmU1 rowsU1Lit rows9_OmU1_eq x y h4 C_u1_B C_u1_B_inj F4_u1_B F4_u1_B_eq 4 9
  rw [det_u1_7_eq] at h_7
  have h_8 := minor_laplace_eq_zero OmU1 rowsU1Lit rows9_OmU1_eq x y h4 C_u1_A C_u1_A_inj F4_u1_A F4_u1_A_eq 5 6
  rw [det_u1_8_eq] at h_8
  have h_9 := minor_laplace_eq_zero OmU1 rowsU1Lit rows9_OmU1_eq x y h4 C_u1_B C_u1_B_inj F4_u1_B F4_u1_B_eq 5 6
  rw [det_u1_9_eq] at h_9
  have h_10 := minor_laplace_eq_zero OmU1 rowsU1Lit rows9_OmU1_eq x y h4 C_u1_A C_u1_A_inj F4_u1_A F4_u1_A_eq 6 8
  rw [det_u1_10_eq] at h_10
  have h_11 := minor_laplace_eq_zero OmU1 rowsU1Lit rows9_OmU1_eq x y h4 C_u1_A C_u1_A_inj F4_u1_A F4_u1_A_eq 9 10
  rw [det_u1_11_eq] at h_11
  have h_12 := minor_laplace_eq_zero OmU1 rowsU1Lit rows9_OmU1_eq x y h4 C_u1_B C_u1_B_inj F4_u1_B F4_u1_B_eq 9 10
  rw [det_u1_12_eq] at h_12
  have h_13 := minor_laplace_eq_zero OmU1 rowsU1Lit rows9_OmU1_eq x y h4 C_u1_B C_u1_B_inj F4_u1_B F4_u1_B_eq 4 8
  rw [det_u1_13_eq] at h_13
  have h_14 := minor_laplace_eq_zero OmU1 rowsU1Lit rows9_OmU1_eq x y h4 C_u1_B C_u1_B_inj F4_u1_B F4_u1_B_eq 6 8
  rw [det_u1_14_eq] at h_14
  have h_15 := minor_laplace_eq_zero OmU1 rowsU1Lit rows9_OmU1_eq x y h4 C_u1_B C_u1_B_inj F4_u1_B F4_u1_B_eq 8 12
  rw [det_u1_15_eq] at h_15
  have h_16 := minor_laplace_eq_zero OmU1 rowsU1Lit rows9_OmU1_eq x y h4 C_u1_C C_u1_C_inj F4_u1_C F4_u1_C_eq 4 6
  rw [det_u1_16_eq] at h_16
  have h_17 := minor_laplace_eq_zero OmU1 rowsU1Lit rows9_OmU1_eq x y h4 C_u1_C C_u1_C_inj F4_u1_C F4_u1_C_eq 5 6
  rw [det_u1_17_eq] at h_17
  have h_18 := minor_laplace_eq_zero OmU1 rowsU1Lit rows9_OmU1_eq x y h4 C_u1_C C_u1_C_inj F4_u1_C F4_u1_C_eq 9 10
  rw [det_u1_18_eq] at h_18
  have hc := congrArg (eval2 x y) cert_u1
  simp only [certU1Sum, eval2_pAdd, eval2_pMul, h_0, h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17, h_18, mul_zero, add_zero] at hc
  simp only [eval2, pow_zero, mul_one, add_zero] at hc
  exact (Int.cast_ne_zero (α := K).mpr (by decide : (27784675921034453288605961371953419871688798987082217821360798807826215643703125120554412574436742086981073962130518832002963686981310885741042910398087108311685907472759271792371671393723057243911770994725924327330244085719337875095138793848777200 : Int) ≠ 0)) hc.symm

lemma dimKerGe4_scale {K : Type} [Field K] {Ω : Form K} {s : K} (_hs : s ≠ 0)
    (h : DimKerGe4 Ω) : DimKerGe4 (s • Ω) := by
  obtain ⟨z, hz, hlin⟩ := h
  refine ⟨z, fun k => ?_, hlin⟩
  simpa using (hz k).scale s 1

/-- Over any field `K` of characteristic zero, `netP x y u 0` NEVER has `dim ker(Hidden) ≥ 4`
at any nonzero point `(x, y, u) ≠ (0, 0, 0)`. -/
theorem branchP_no_dimKerGe4 {K : Type} [Field K] [CharZero K] {x y u : K}
    (hnz : x ≠ 0 ∨ y ≠ 0 ∨ u ≠ 0) : ¬DimKerGe4 (netP x y u 0) := by
  intro h4
  by_cases hu : u ≠ 0
  · have h' := dimKerGe4_scale (inv_ne_zero hu) h4
    rw [netP_scale, inv_mul_cancel₀ hu, mul_zero] at h'
    exact branchP_u1 (u⁻¹ * x) (u⁻¹ * y) h'
  · push Not at hu; subst hu
    by_cases hy : y ≠ 0
    · have h' := dimKerGe4_scale (inv_ne_zero hy) h4
      rw [netP_scale, inv_mul_cancel₀ hy, mul_zero] at h'
      exact branchP_u0 (y⁻¹ * x) h'
    · push Not at hy; subst hy
      have hx : x ≠ 0 := hnz.resolve_right (by simp)
      have h' := dimKerGe4_scale (inv_ne_zero hx) h4
      rw [netP_scale, inv_mul_cancel₀ hx, mul_zero] at h'
      exact branchP_m0 h'

end Gromov.CurvedNonlinear.BranchPCert
end
