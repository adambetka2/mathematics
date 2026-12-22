module

public import Gromov.Physics.YangMills.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix RealInnerProductSpace
open Gromov.Physics Gromov.Physics.YangMills

namespace YMMassGap

def HasAdjointCasimir {d : ℕ} (L : MetricLieAlg d) (cA : ℝ) : Prop :=
  (∑ a : Fin d, (L.adMat (eVec a))ᵀ * L.adMat (eVec a)) = cA • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem su2_hasAdjointCasimir : HasAdjointCasimir su2 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [MetricLieAlg.adMat, su2, su2Bracket, eVec, Fin.sum_univ_three, Matrix.mul_apply,
      Matrix.transpose_apply] <;> norm_num

def su3TripleCoeff (a b c : Nat) : Int × Int :=
  if Nat.beq a 0 && Nat.beq b 1 && Nat.beq c 2 then (2, 0)
  else if Nat.beq a 0 && Nat.beq b 3 && Nat.beq c 6 then (1, 0)
  else if Nat.beq a 0 && Nat.beq b 4 && Nat.beq c 5 then (-1, 0)
  else if Nat.beq a 1 && Nat.beq b 3 && Nat.beq c 5 then (1, 0)
  else if Nat.beq a 1 && Nat.beq b 4 && Nat.beq c 6 then (1, 0)
  else if Nat.beq a 2 && Nat.beq b 3 && Nat.beq c 4 then (1, 0)
  else if Nat.beq a 2 && Nat.beq b 5 && Nat.beq c 6 then (-1, 0)
  else if Nat.beq a 3 && Nat.beq b 4 && Nat.beq c 7 then (0, 1)
  else if Nat.beq a 5 && Nat.beq b 6 && Nat.beq c 7 then (0, 1)
  else (0, 0)

def su3CoeffInt (a b c : Nat) : Int × Int :=
  if Nat.blt a b && Nat.blt b c then su3TripleCoeff a b c
  else if Nat.blt b c && Nat.blt c a then su3TripleCoeff b c a
  else if Nat.blt c a && Nat.blt a b then su3TripleCoeff c a b
  else if Nat.blt b a && Nat.blt a c then let z := su3TripleCoeff b a c; (-z.1, -z.2)
  else if Nat.blt a c && Nat.blt c b then let z := su3TripleCoeff a c b; (-z.1, -z.2)
  else if Nat.blt c b && Nat.blt b a then let z := su3TripleCoeff c b a; (-z.1, -z.2)
  else (0, 0)

def z3Mul (x y : Int × Int) : Int × Int :=
  if x.1 == 0 && x.2 == 0 then (0, 0)
  else if y.1 == 0 && y.2 == 0 then (0, 0)
  else (x.1 * y.1 + 3 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def z3Add (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)

private def allNat : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allNat n p

private lemma allNat_true {n : Nat} {p : Nat → Bool} (h : allNat n p = true) :
    ∀ k, k < n → p k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    simp only [allNat, Bool.and_eq_true] at h
    intro k hk
    by_cases hkm : k = m
    · subst hkm; exact h.1
    · exact ih h.2 k (by omega)

private def sum8Z3 (g : Nat → Int × Int) : Int × Int :=
  z3Add (z3Add (z3Add (g 0) (g 1)) (z3Add (g 2) (g 3)))
        (z3Add (z3Add (g 4) (g 5)) (z3Add (g 6) (g 7)))

private def checkSu3Antisymm : Bool :=
  allNat 8 fun a => allNat 8 fun b => allNat 8 fun c =>
    let x := su3CoeffInt a b c
    let y := su3CoeffInt b a c
    (x.1 + y.1 == 0) && (x.2 + y.2 == 0)

private def checkSu3Cyclic : Bool :=
  allNat 8 fun a => allNat 8 fun b => allNat 8 fun c =>
    let x := su3CoeffInt a b c
    let y := su3CoeffInt a c b
    (x.1 + y.1 == 0) && (x.2 + y.2 == 0)

private def checkSu3JacobiOrd : Bool :=
  allNat 8 fun c => allNat c fun b => allNat b fun a => allNat 8 fun e =>
    let s := sum8Z3 fun d =>
      z3Add (z3Mul (su3CoeffInt b c d) (su3CoeffInt a d e))
        (z3Add (z3Mul (su3CoeffInt c a d) (su3CoeffInt b d e))
               (z3Mul (su3CoeffInt a b d) (su3CoeffInt c d e)))
    (s.1 == 0) && (s.2 == 0)

private def checkSu3Casimir : Bool :=
  allNat 8 fun b => allNat 8 fun c =>
    let s := sum8Z3 fun a => sum8Z3 fun d =>
      z3Mul (su3CoeffInt a b d) (su3CoeffInt a c d)
    let tgt : Int := if Nat.beq b c then 12 else 0
    (s.1 == tgt) && (s.2 == 0)

private lemma checkSu3Antisymm_eq : checkSu3Antisymm = true := rfl
private lemma checkSu3Cyclic_eq : checkSu3Cyclic = true := rfl
private lemma checkSu3JacobiOrd_eq : checkSu3JacobiOrd = true := rfl
private lemma checkSu3Casimir_eq : checkSu3Casimir = true := rfl

def evalZ3Half (z : Int × Int) : ℝ :=
  ((z.1 : ℝ) + (z.2 : ℝ) * Real.sqrt 3) / 2

def evalZ3 (z : Int × Int) : ℝ :=
  (z.1 : ℝ) + (z.2 : ℝ) * Real.sqrt 3

private lemma evalZ3Half_eq (z : Int × Int) : evalZ3Half z = (1 / 2 : ℝ) * evalZ3 z := by
  simp only [evalZ3Half, evalZ3]; ring

private lemma evalZ3_add (x y : Int × Int) : evalZ3 (z3Add x y) = evalZ3 x + evalZ3 y := by
  simp only [evalZ3, z3Add, Int.cast_add]; ring

private lemma evalZ3_mul (x y : Int × Int) : evalZ3 (z3Mul x y) = evalZ3 x * evalZ3 y := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  unfold z3Mul
  split_ifs with hx hy
  · simp only [Bool.and_eq_true, beq_iff_eq] at hx
    simp only [evalZ3, hx.1, hx.2, Int.cast_zero, zero_mul, add_zero]
  · simp only [Bool.and_eq_true, beq_iff_eq] at hy
    simp only [evalZ3, hy.1, hy.2, Int.cast_zero, zero_mul, add_zero, mul_zero]
  · simp only [evalZ3, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination -(x.2 : ℝ) * (y.2 : ℝ) * hsq

private lemma evalZ3_sum8 (g : Nat → Int × Int) :
    evalZ3 (sum8Z3 g) = ∑ i : Fin 8, evalZ3 (g i.val) := by
  simp only [sum8Z3, evalZ3_add, Fin.sum_univ_eight]
  change _ = evalZ3 (g 0) + evalZ3 (g 1) + evalZ3 (g 2) + evalZ3 (g 3) +
    evalZ3 (g 4) + evalZ3 (g 5) + evalZ3 (g 6) + evalZ3 (g 7)
  ring

def su3F (a b c : Fin 8) : ℝ := evalZ3Half (su3CoeffInt a.val b.val c.val)

private lemma su3F_antisymm (a b c : Fin 8) : su3F a b c = -su3F b a c := by
  have h := allNat_true (allNat_true (allNat_true checkSu3Antisymm_eq a.val a.isLt) b.val b.isLt) c.val c.isLt
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have h1 : ((su3CoeffInt a.val b.val c.val).1 : ℝ) + ((su3CoeffInt b.val a.val c.val).1 : ℝ) = 0 := by
    exact_mod_cast h.1
  have h2 : ((su3CoeffInt a.val b.val c.val).2 : ℝ) + ((su3CoeffInt b.val a.val c.val).2 : ℝ) = 0 := by
    exact_mod_cast h.2
  simp only [su3F, evalZ3Half]
  linear_combination (1 / 2 : ℝ) * h1 + (Real.sqrt 3 / 2) * h2

private lemma su3F_self (a c : Fin 8) : su3F a a c = 0 := by
  have h := su3F_antisymm a a c; linarith

private lemma su3F_swap23 (a b c : Fin 8) : su3F a b c = -su3F a c b := by
  have h := allNat_true (allNat_true (allNat_true checkSu3Cyclic_eq a.val a.isLt) b.val b.isLt) c.val c.isLt
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have h1 : ((su3CoeffInt a.val b.val c.val).1 : ℝ) + ((su3CoeffInt a.val c.val b.val).1 : ℝ) = 0 := by
    exact_mod_cast h.1
  have h2 : ((su3CoeffInt a.val b.val c.val).2 : ℝ) + ((su3CoeffInt a.val c.val b.val).2 : ℝ) = 0 := by
    exact_mod_cast h.2
  simp only [su3F, evalZ3Half]
  linear_combination (1 / 2 : ℝ) * h1 + (Real.sqrt 3 / 2) * h2

private lemma su3F_jacobi_ord {a b c : Fin 8} (hab : a.val < b.val) (hbc : b.val < c.val)
    (e : Fin 8) :
    ∑ d : Fin 8, (su3F b c d * su3F a d e + su3F c a d * su3F b d e + su3F a b d * su3F c d e) = 0 := by
  have h := allNat_true (allNat_true (allNat_true (allNat_true checkSu3JacobiOrd_eq c.val c.isLt)
    b.val hbc) a.val hab) e.val e.isLt
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hev : evalZ3 (sum8Z3 fun d =>
      z3Add (z3Mul (su3CoeffInt b.val c.val d) (su3CoeffInt a.val d e.val))
        (z3Add (z3Mul (su3CoeffInt c.val a.val d) (su3CoeffInt b.val d e.val))
               (z3Mul (su3CoeffInt a.val b.val d) (su3CoeffInt c.val d e.val)))) = 0 := by
    simp only [evalZ3, h.1, h.2, Int.cast_zero, zero_mul, add_zero]
  rw [evalZ3_sum8] at hev
  have hterm : ∀ d : Fin 8,
      su3F b c d * su3F a d e + su3F c a d * su3F b d e + su3F a b d * su3F c d e =
      (1 / 4 : ℝ) * evalZ3 (z3Add (z3Mul (su3CoeffInt b.val c.val d.val) (su3CoeffInt a.val d.val e.val))
        (z3Add (z3Mul (su3CoeffInt c.val a.val d.val) (su3CoeffInt b.val d.val e.val))
               (z3Mul (su3CoeffInt a.val b.val d.val) (su3CoeffInt c.val d.val e.val)))) := fun d => by
    rw [evalZ3_add, evalZ3_add, evalZ3_mul, evalZ3_mul, evalZ3_mul]
    simp only [su3F, evalZ3Half_eq]
    ring
  simp_rw [hterm, ← Finset.mul_sum, hev, mul_zero]

private lemma su3F_jacobi (a b c e : Fin 8) :
    ∑ d : Fin 8, (su3F b c d * su3F a d e + su3F c a d * su3F b d e + su3F a b d * su3F c d e) = 0 := by
  let J (x y z : Fin 8) : ℝ :=
    ∑ d : Fin 8, (su3F y z d * su3F x d e + su3F z x d * su3F y d e + su3F x y d * su3F z d e)
  change J a b c = 0
  have hcyc : ∀ x y z, J x y z = J y z x := fun x y z =>
    Finset.sum_congr rfl fun d _ => by ring
  have hswap12 : ∀ x y z, J x y z = -J y x z := fun x y z => by
    simp only [J, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [su3F_antisymm y x d, su3F_antisymm x z d, su3F_antisymm z y d]; ring
  have hdiag : ∀ x z, J x x z = 0 := fun x z => by
    have h := hswap12 x x z; linarith
  by_cases hab : a = b
  · subst hab; exact hdiag a c
  · by_cases hbc : b = c
    · subst hbc; rw [hcyc]; exact hdiag b a
    · by_cases hac : a = c
      · subst hac; rw [hcyc, hcyc]; exact hdiag a b
      · have hvab : a.val ≠ b.val := fun h => hab (Fin.ext h)
        have hvbc : b.val ≠ c.val := fun h => hbc (Fin.ext h)
        have hvac : a.val ≠ c.val := fun h => hac (Fin.ext h)
        rcases lt_or_gt_of_ne hvab with h1 | h1
        · rcases lt_or_gt_of_ne hvbc with h2 | h2
          · exact su3F_jacobi_ord h1 h2 e
          · rcases lt_or_gt_of_ne hvac with h3 | h3
            · rw [hcyc, hcyc, hswap12, neg_eq_zero]; exact su3F_jacobi_ord h3 h2 e
            · rw [hcyc, hcyc]; exact su3F_jacobi_ord h3 h1 e
        · rcases lt_or_gt_of_ne hvac with h3 | h3
          · rw [hswap12, neg_eq_zero]; exact su3F_jacobi_ord h1 h3 e
          · rcases lt_or_gt_of_ne hvbc with h2 | h2
            · rw [hcyc]; exact su3F_jacobi_ord h2 h3 e
            · rw [hcyc, hswap12, neg_eq_zero]; exact su3F_jacobi_ord h2 h1 e

def su3Bracket (X Y : Vec 8) : Vec 8 :=
  fun c => ∑ a : Fin 8, ∑ b : Fin 8, su3F a b c * X a * Y b

def su3 : MetricLieAlg 8 where
  bracket := su3Bracket
  bracket_add_left X Y Z := by
    funext c
    simp only [su3Bracket, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  bracket_smul_left r X Y := by
    funext c
    simp only [su3Bracket, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  bracket_antisymm X Y := by
    funext c
    simp only [su3Bracket, Pi.neg_apply, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [su3F_antisymm b a c]; ring
  bracket_jacobi X Y Z := by
    funext e
    simp only [Pi.add_apply, Pi.zero_apply, su3Bracket]
    have hstep : ∀ (U V W : Vec 8),
        (∑ a : Fin 8, ∑ d : Fin 8, su3F a d e * U a * (∑ b : Fin 8, ∑ c : Fin 8, su3F b c d * V b * W c)) =
        ∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, (∑ d : Fin 8, su3F b c d * su3F a d e) * U a * V b * W c := by
      intro U V W
      simp_rw [Finset.mul_sum]
      conv_lhs =>
        arg 2; ext a
        rw [Finset.sum_comm]
        arg 2; ext b
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hstep X Y Z, hstep Y Z X, hstep Z X Y]
    have h2 : (∑ b : Fin 8, ∑ c : Fin 8, ∑ a : Fin 8,
        (∑ d : Fin 8, su3F c a d * su3F b d e) * Y b * Z c * X a) =
        ∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8,
          (∑ d : Fin 8, su3F c a d * su3F b d e) * X a * Y b * Z c := by
      conv_lhs => rw [Finset.sum_comm]
      conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    have h3 : (∑ c : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8,
        (∑ d : Fin 8, su3F a b d * su3F c d e) * Z c * X a * Y b) =
        ∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8,
          (∑ d : Fin 8, su3F a b d * su3F c d e) * X a * Y b * Z c := by
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    rw [h2, h3]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => ?_
    have hj := su3F_jacobi a b c e
    simp only [Finset.sum_add_distrib] at hj
    linear_combination (X a * Y b * Z c) * hj
  ad_invariant X Y Z := by
    simp only [euclInner, su3Bracket, Finset.sum_mul, Finset.mul_sum]
    have h1 : (∑ c : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8, su3F a b c * X a * Y b * Z c) =
        ∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, su3F a b c * X a * Y b * Z c := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
    have h2 : (∑ b : Fin 8, ∑ a : Fin 8, ∑ c : Fin 8, Y b * (su3F a c b * X a * Z c)) =
        ∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, su3F a c b * X a * Y b * Z c := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => by ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [su3F_swap23 a c b]; ring

theorem su3_hasAdjointCasimir : HasAdjointCasimir su3 3 := by
  unfold HasAdjointCasimir
  ext b c
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, MetricLieAlg.adMat, su3, su3Bracket]
  have hentry : ∀ (a x d : Fin 8),
      (∑ i : Fin 8, ∑ j : Fin 8, su3F i j d * eVec a i * eVec x j) = su3F a x d := fun a x d => by
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
      · simp [eVec]
      · intro j _ hj; simp [eVec, hj]
    · intro i _ hi; refine Finset.sum_eq_zero fun j _ => by simp [eVec, hi]
  simp_rw [hentry]
  have h := allNat_true (allNat_true checkSu3Casimir_eq b.val b.isLt) c.val c.isLt
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hev : evalZ3 (sum8Z3 fun a => sum8Z3 fun d =>
      z3Mul (su3CoeffInt a b.val d) (su3CoeffInt a c.val d)) =
      if b.val = c.val then 12 else 0 := by
    simp only [evalZ3, h.1, h.2, Int.cast_zero, zero_mul, add_zero]
    by_cases hbc : b.val = c.val
    · simp [hbc]
    · have hbeq : Nat.beq b.val c.val = false := by
        cases hq : Nat.beq b.val c.val
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hq) hbc
      simp [hbc, hbeq]
  rw [evalZ3_sum8] at hev
  simp_rw [evalZ3_sum8] at hev
  have hterm : ∀ (a d : Fin 8),
      su3F a b d * su3F a c d =
      (1 / 4 : ℝ) * evalZ3 (z3Mul (su3CoeffInt a.val b.val d.val) (su3CoeffInt a.val c.val d.val)) :=
    fun a d => by rw [evalZ3_mul]; simp only [su3F, evalZ3Half_eq]; ring
  simp_rw [hterm, ← Finset.mul_sum, hev]
  by_cases hbc : b = c
  · subst hbc; simp; norm_num
  · have hne : b.val ≠ c.val := fun e => hbc (Fin.ext e)
    simp [hbc, hne]

def eps4 (i j k l : Fin 4) : ℝ :=
  if i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l then 0
  else
    let inv :=
      (if j.val < i.val then 1 else 0) + (if k.val < i.val then 1 else 0) +
      (if l.val < i.val then 1 else 0) + (if k.val < j.val then 1 else 0) +
      (if l.val < j.val then 1 else 0) + (if l.val < k.val then 1 else 0)
    if inv % 2 = 0 then 1 else -1

def hodgeDual2 {d : ℕ} (F : Fin 4 → Fin 4 → Vec d) (i j : Fin 4) : Vec d :=
  (1 / 2 : ℝ) • ∑ k : Fin 4, ∑ l : Fin 4, eps4 i j k l • F k l

def ymCurvSelfDual {d : ℕ} (F : Fin 4 → Fin 4 → Vec d) (i j : Fin 4) : Vec d :=
  (1 / 2 : ℝ) • (F i j + hodgeDual2 F i j)

def ymCurvAntiSelfDual {d : ℕ} (F : Fin 4 → Fin 4 → Vec d) (i j : Fin 4) : Vec d :=
  (1 / 2 : ℝ) • (F i j - hodgeDual2 F i j)

def ymActionDensity {d : ℕ} (L : MetricLieAlg d) (A : YMField 4 d) (x : Vec 4) : ℝ :=
  (1 / 4 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4,
    euclInner (ymCurvature L A x i j) (ymCurvature L A x i j)

def ymTopoDensity {d : ℕ} (L : MetricLieAlg d) (A : YMField 4 d) (x : Vec 4) : ℝ :=
  (1 / 4 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4,
    euclInner (ymCurvature L A x i j) (hodgeDual2 (ymCurvature L A x) i j)

def thooftEta (a : Fin 3) (μ ν : Fin 4) : ℝ :=
  if μ.val < 3 then
    if ν.val < 3 then
      if (a.val = 0 ∧ μ.val = 1 ∧ ν.val = 2) ∨ (a.val = 1 ∧ μ.val = 2 ∧ ν.val = 0) ∨
         (a.val = 2 ∧ μ.val = 0 ∧ ν.val = 1) then 1
      else if (a.val = 0 ∧ μ.val = 2 ∧ ν.val = 1) ∨ (a.val = 1 ∧ μ.val = 0 ∧ ν.val = 2) ∨
              (a.val = 2 ∧ μ.val = 1 ∧ ν.val = 0) then -1
      else 0
    else if a.val = μ.val then 1 else 0
  else if ν.val < 3 then
    if a.val = ν.val then -1 else 0
  else 0

def bpstConnection (ρ : ℝ) : YMField 4 3 :=
  fun x μ a =>
    (2 * ∑ ν : Fin 4, thooftEta a μ ν * x ν) / (euclInner x x + ρ ^ 2)

abbrev SU2 : Type := { q : Fin 4 → ℝ // q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 }

namespace SU2

def qmul (p q : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3
  | 1 => p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2
  | 2 => p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1
  | 3 => p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0

def qconj (q : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => q 0
  | 1 => -q 1
  | 2 => -q 2
  | 3 => -q 3

def qone : Fin 4 → ℝ
  | 0 => 1
  | _ => 0

instance : Group SU2 where
  one := ⟨qone, by simp [qone]⟩
  mul p q := ⟨qmul p.1 q.1, by
    have hp := p.2; have hq := q.2
    simp only [qmul]
    nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1), sq_nonneg (p.1 2), sq_nonneg (p.1 3)]⟩
  inv p := ⟨qconj p.1, by
    have hp := p.2; simp only [qconj]; linarith⟩
  mul_assoc a b c := by
    apply Subtype.ext; funext i
    change qmul (qmul a.1 b.1) c.1 i = qmul a.1 (qmul b.1 c.1) i
    fin_cases i <;> simp [qmul] <;> ring
  one_mul a := by
    apply Subtype.ext; funext i
    change qmul qone a.1 i = a.1 i
    fin_cases i <;> simp [qmul, qone]
  mul_one a := by
    apply Subtype.ext; funext i
    change qmul a.1 qone i = a.1 i
    fin_cases i <;> simp [qmul, qone]
  inv_mul_cancel a := by
    apply Subtype.ext; funext i; have ha := a.2
    change qmul (qconj a.1) a.1 i = qone i
    fin_cases i <;> simp [qmul, qconj, qone] <;> linarith

def normTrace (g : SU2) : ℝ := g.1 0

def trace (g : SU2) : ℝ := 2 * g.1 0

def inner (g h : SU2) : ℝ :=
  g.1 0 * h.1 0 + g.1 1 * h.1 1 + g.1 2 * h.1 2 + g.1 3 * h.1 3

lemma normTrace_mul_inv (g h : SU2) : normTrace (g * h⁻¹) = inner g h := by
  change (qmul g.1 (qconj h.1)) 0 = _
  simp [qmul, qconj, inner]

lemma normTrace_one : normTrace 1 = 1 := rfl

lemma normTrace_inv (g : SU2) : normTrace g⁻¹ = normTrace g := rfl

lemma normTrace_mul_comm (g h : SU2) : normTrace (g * h) = normTrace (h * g) := by
  change (qmul g.1 h.1) 0 = (qmul h.1 g.1) 0
  simp [qmul]; ring

lemma normTrace_conj (h g : SU2) : normTrace (h * g * h⁻¹) = normTrace g := by
  rw [normTrace_mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]

lemma abs_normTrace_le_one (g : SU2) : |normTrace g| ≤ 1 := by
  have hsq : (normTrace g) ^ 2 ≤ 1 := by
    have hg := g.2
    have h1 := sq_nonneg (g.1 1)
    have h2 := sq_nonneg (g.1 2)
    have h3 := sq_nonneg (g.1 3)
    dsimp only [normTrace]; linarith
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end SU2

def chebyshevU : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | m + 2, x => 2 * x * chebyshevU (m + 1) x - chebyshevU m x

def su2Char (m : ℕ) (g : SU2) : ℝ := chebyshevU m (SU2.normTrace g)

def su2Casimir (m : ℕ) : ℝ := ((m : ℝ) * ((m : ℝ) + 2)) / 4

def su2WeylIntegral (f : ℝ → ℝ) : ℝ :=
  (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 2 * f (Real.cos θ)

structure DiscreteOSSystem where
  Obs : Type
  [addCommGroup : AddCommGroup Obs]
  [moduleReal : Module ℝ Obs]
  vac : Obs
  osForm : Obs → Obs → ℝ
  osForm_add_left : ∀ F G H, osForm (F + G) H = osForm F H + osForm G H
  osForm_smul_left : ∀ (c : ℝ) F G, osForm (c • F) G = c * osForm F G
  osForm_symm : ∀ F G, osForm F G = osForm G F
  osForm_nonneg : ∀ F, 0 ≤ osForm F F
  osForm_vac : osForm vac vac = 1
  shift : Obs →ₗ[ℝ] Obs
  shift_vac : shift vac = vac
  shift_symm : ∀ F G, osForm (shift F) G = osForm F (shift G)
  shift_nonneg : ∀ F, 0 ≤ osForm F (shift F)
  shift_le : ∀ F, osForm F (shift F) ≤ osForm F F

attribute [instance] DiscreteOSSystem.addCommGroup DiscreteOSSystem.moduleReal

def OSConnectedTwoPoint (S : DiscreteOSSystem) (F G : S.Obs) (k : ℕ) : ℝ :=
  S.osForm F (S.shift^[k] G) - S.osForm F S.vac * S.osForm S.vac G

def osCenter (S : DiscreteOSSystem) (F : S.Obs) : S.Obs :=
  F - S.osForm F S.vac • S.vac

def OSHasExpDecay (S : DiscreteOSSystem) (Δ : ℝ) : Prop :=
  0 < Δ ∧ ∀ (F G : S.Obs) (k : ℕ),
    |OSConnectedTwoPoint S F G k| ≤
      Real.sqrt (S.osForm (osCenter S F) (osCenter S F)) *
      Real.sqrt (S.osForm (osCenter S G) (osCenter S G)) *
      Real.exp (-Δ * (k : ℝ))

structure ContinuousOSSystem where
  Obs : Type
  [addCommGroup : AddCommGroup Obs]
  [moduleReal : Module ℝ Obs]
  vac : Obs
  osForm : Obs → Obs → ℝ
  osForm_add_left : ∀ F G H, osForm (F + G) H = osForm F H + osForm G H
  osForm_smul_left : ∀ (c : ℝ) F G, osForm (c • F) G = c * osForm F G
  osForm_symm : ∀ F G, osForm F G = osForm G F
  osForm_nonneg : ∀ F, 0 ≤ osForm F F
  osForm_vac : osForm vac vac = 1
  shift : ℝ → (Obs →ₗ[ℝ] Obs)
  shift_zero : shift 0 = LinearMap.id
  shift_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → ∀ F, shift (s + t) F = shift s (shift t F)
  shift_vac : ∀ {t : ℝ}, 0 ≤ t → shift t vac = vac
  shift_symm : ∀ {t : ℝ}, 0 ≤ t → ∀ F G, osForm (shift t F) G = osForm F (shift t G)
  shift_nonneg : ∀ {t : ℝ}, 0 ≤ t → ∀ F, 0 ≤ osForm F (shift t F)
  shift_le : ∀ {t : ℝ}, 0 ≤ t → ∀ F, osForm F (shift t F) ≤ osForm F F

attribute [instance] ContinuousOSSystem.addCommGroup ContinuousOSSystem.moduleReal

def OSContConnected (S : ContinuousOSSystem) (F G : S.Obs) (t : ℝ) : ℝ :=
  S.osForm F (S.shift t G) - S.osForm F S.vac * S.osForm S.vac G

def osContCenter (S : ContinuousOSSystem) (F : S.Obs) : S.Obs :=
  F - S.osForm F S.vac • S.vac

def OSContHasExpDecay (S : ContinuousOSSystem) (Δ : ℝ) : Prop :=
  0 < Δ ∧ ∀ (F G : S.Obs) {t : ℝ}, 0 ≤ t →
    |OSContConnected S F G t| ≤
      Real.sqrt (S.osForm (osContCenter S F) (osContCenter S F)) *
      Real.sqrt (S.osForm (osContCenter S G) (osContCenter S G)) *
      Real.exp (-Δ * t)

def HasTransferGap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H) (Ω : H) (Δ : ℝ) : Prop :=
  0 < Δ ∧
  ‖Ω‖ = 1 ∧
  T Ω = Ω ∧
  (∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y)) ∧
  (∀ x : H, 0 ≤ inner ℝ x (T x)) ∧
  (∀ x : H, inner ℝ x (T x) ≤ ‖x‖ ^ 2) ∧
  ∀ ψ : H, inner ℝ ψ Ω = 0 → inner ℝ ψ (T ψ) ≤ Real.exp (-Δ) * ‖ψ‖ ^ 2

def HasContinuousGap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : ℝ → (H →L[ℝ] H)) (Ω : H) (Δ : ℝ) : Prop :=
  0 < Δ ∧
  ‖Ω‖ = 1 ∧
  T 0 = ContinuousLinearMap.id ℝ H ∧
  (∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t)) ∧
  (∀ {t : ℝ}, 0 ≤ t → T t Ω = Ω) ∧
  (∀ {t : ℝ}, 0 ≤ t → ∀ x y : H, inner ℝ (T t x) y = inner ℝ x (T t y)) ∧
  (∀ {t : ℝ}, 0 ≤ t → ∀ x : H, 0 ≤ inner ℝ x (T t x)) ∧
  (∀ {t : ℝ}, 0 ≤ t → ∀ x : H, inner ℝ x (T t x) ≤ ‖x‖ ^ 2) ∧
  ∀ {t : ℝ}, 0 ≤ t → ∀ ψ : H, inner ℝ ψ Ω = 0 → inner ℝ ψ (T t ψ) ≤ Real.exp (-Δ * t) * ‖ψ‖ ^ 2

end YMMassGap
end
