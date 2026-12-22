module

public import MassGap.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators ENNReal Topology
open Filter MeasureTheory Set Gromov.Physics Gromov.Physics.YangMills

namespace YMMassGap

section FiniteCombinatorics

private def all3 (p : Nat → Bool) : Bool := p 0 && p 1 && p 2

private lemma all3_true {p : Nat → Bool} (h : all3 p = true) (a : Fin 3) : p a.val = true := by
  simp only [all3, Bool.and_eq_true] at h
  fin_cases a
  · exact h.1.1
  · exact h.1.2
  · exact h.2

private def all4 (p : Nat → Bool) : Bool := p 0 && p 1 && p 2 && p 3

private lemma all4_true {p : Nat → Bool} (h : all4 p = true) (i : Fin 4) : p i.val = true := by
  simp only [all4, Bool.and_eq_true] at h
  fin_cases i
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private def sum3Int (g : Nat → Int) : Int := g 0 + g 1 + g 2
private def sum4Int (g : Nat → Int) : Int := g 0 + g 1 + g 2 + g 3

private def eps4Int (i j k l : Nat) : Int :=
  if Nat.beq i j || Nat.beq i k || Nat.beq i l || Nat.beq j k || Nat.beq j l || Nat.beq k l then 0
  else
    let inv : Nat :=
      (if Nat.blt j i then 1 else 0) + (if Nat.blt k i then 1 else 0) +
      (if Nat.blt l i then 1 else 0) + (if Nat.blt k j then 1 else 0) +
      (if Nat.blt l j then 1 else 0) + (if Nat.blt l k then 1 else 0)
    if Nat.beq (inv % 2) 0 then 1 else -1

private def thooftEtaInt (a μ ν : Nat) : Int :=
  if Nat.blt μ 3 then
    if Nat.blt ν 3 then
      if (Nat.beq a 0 && Nat.beq μ 1 && Nat.beq ν 2) ||
         (Nat.beq a 1 && Nat.beq μ 2 && Nat.beq ν 0) ||
         (Nat.beq a 2 && Nat.beq μ 0 && Nat.beq ν 1) then 1
      else if (Nat.beq a 0 && Nat.beq μ 2 && Nat.beq ν 1) ||
              (Nat.beq a 1 && Nat.beq μ 0 && Nat.beq ν 2) ||
              (Nat.beq a 2 && Nat.beq μ 1 && Nat.beq ν 0) then -1
      else 0
    else if Nat.beq a μ then 1 else 0
  else if Nat.blt ν 3 then
    if Nat.beq a ν then -1 else 0
  else 0

private def su2CrossInt (u v : Nat → Int) (a : Nat) : Int :=
  if Nat.beq a 0 then u 1 * v 2 - u 2 * v 1
  else if Nat.beq a 1 then u 2 * v 0 - u 0 * v 2
  else u 0 * v 1 - u 1 * v 0

private def checkEps4Contract : Bool :=
  all4 fun i => all4 fun j => all4 fun a => all4 fun b =>
    let s := sum4Int fun k => sum4Int fun l => eps4Int i j k l * eps4Int k l a b
    let tgt : Int :=
      if Nat.beq i j then 0
      else if Nat.beq i a && Nat.beq j b then 2
      else if Nat.beq i b && Nat.beq j a then -2
      else 0
    s == tgt

private def checkEps4Symm : Bool :=
  all4 fun i => all4 fun j => all4 fun k => all4 fun l =>
    eps4Int i j k l == eps4Int k l i j

private def checkThooftAntisymm : Bool :=
  all3 fun a => all4 fun μ => all4 fun ν =>
    thooftEtaInt a ν μ == -thooftEtaInt a μ ν

private def checkThooftSelfDual : Bool :=
  all3 fun a => all4 fun μ => all4 fun ν =>
    let s := sum4Int fun k => sum4Int fun l => eps4Int μ ν k l * thooftEtaInt a k l
    s == 2 * thooftEtaInt a μ ν

private def checkThooftContractA : Bool :=
  all4 fun μ => all4 fun ν =>
    let s := sum3Int fun a => thooftEtaInt a μ ν * thooftEtaInt a μ ν
    let tgt : Int := if Nat.beq μ ν then 0 else 1
    s == tgt

private def checkThooftBracket : Bool :=
  all3 fun a => all4 fun μ => all4 fun ν => all4 fun α => all4 fun β =>
    let lhs := su2CrossInt (fun b => thooftEtaInt b μ α) (fun c => thooftEtaInt c ν β) a
    let rhs :=
      (if Nat.beq μ ν then thooftEtaInt a α β else 0) -
      (if Nat.beq μ β then thooftEtaInt a α ν else 0) -
      (if Nat.beq α ν then thooftEtaInt a μ β else 0) +
      (if Nat.beq α β then thooftEtaInt a μ ν else 0)
    lhs == rhs

private def checkThooftYMContract : Bool :=
  all3 fun a => all4 fun α => all4 fun ν =>
    let s := sum4Int fun μ =>
      su2CrossInt (fun b => thooftEtaInt b μ α) (fun c => thooftEtaInt c μ ν) a
    s == 2 * thooftEtaInt a α ν

private lemma checkEps4Contract_eq : checkEps4Contract = true := rfl
private lemma checkEps4Symm_eq : checkEps4Symm = true := rfl
private lemma checkThooftAntisymm_eq : checkThooftAntisymm = true := rfl
private lemma checkThooftSelfDual_eq : checkThooftSelfDual = true := rfl
private lemma checkThooftContractA_eq : checkThooftContractA = true := rfl
private lemma checkThooftBracket_eq : checkThooftBracket = true := rfl
private lemma checkThooftYMContract_eq : checkThooftYMContract = true := rfl

private lemma eps4_eq_int (i j k l : Fin 4) :
    eps4 i j k l = (eps4Int i.val j.val k.val l.val : ℝ) := by
  unfold eps4 eps4Int
  have hbeq (x y : Fin 4) : (Nat.beq x.val y.val = true) ↔ x = y := by simp [Fin.ext_iff]
  have hblt (x y : Fin 4) : (Nat.blt x.val y.val = true) ↔ x.val < y.val := by simp [Nat.blt_eq]
  by_cases hdup : i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l
  · have hbt : (Nat.beq i.val j.val || Nat.beq i.val k.val || Nat.beq i.val l.val ||
        Nat.beq j.val k.val || Nat.beq j.val l.val || Nat.beq k.val l.val) = true := by
      simp only [Bool.or_eq_true, hbeq]; tauto
    simp [hdup, hbt]
  · have hbf : (Nat.beq i.val j.val || Nat.beq i.val k.val || Nat.beq i.val l.val ||
        Nat.beq j.val k.val || Nat.beq j.val l.val || Nat.beq k.val l.val) = false := by
      rw [Bool.eq_false_iff]; intro h; apply hdup
      simp only [Bool.or_eq_true, hbeq] at h; tauto
    simp only [hdup, hbf, ↓reduceIte, Bool.false_eq_true]
    have hinv :
        ((if Nat.blt j.val i.val then 1 else 0) + (if Nat.blt k.val i.val then 1 else 0) +
         (if Nat.blt l.val i.val then 1 else 0) + (if Nat.blt k.val j.val then 1 else 0) +
         (if Nat.blt l.val j.val then 1 else 0) + (if Nat.blt l.val k.val then 1 else 0)) =
        ((if j.val < i.val then 1 else 0) + (if k.val < i.val then 1 else 0) +
         (if l.val < i.val then 1 else 0) + (if k.val < j.val then 1 else 0) +
         (if l.val < j.val then 1 else 0) + (if l.val < k.val then 1 else 0)) := by
      simp [hblt]
    rw [hinv]
    set inv := ((if j.val < i.val then 1 else 0) + (if k.val < i.val then 1 else 0) +
        (if l.val < i.val then 1 else 0) + (if k.val < j.val then 1 else 0) +
        (if l.val < j.val then 1 else 0) + (if l.val < k.val then 1 else 0))
    by_cases h1 : inv % 2 = 0
    · simp [h1]
    · have h2 : Nat.beq (inv % 2) 0 = false := by
        rw [Bool.eq_false_iff]; exact mt Nat.eq_of_beq_eq_true h1
      simp [h1, h2]

private lemma thooftEta_eq_int (a : Fin 3) (μ ν : Fin 4) :
    thooftEta a μ ν = (thooftEtaInt a.val μ.val ν.val : ℝ) := by
  fin_cases a <;> fin_cases μ <;> fin_cases ν <;> simp [thooftEta, thooftEtaInt]

private lemma eps4_contract (i j a b : Fin 4) :
    (∑ k : Fin 4, ∑ l : Fin 4, eps4 i j k l * eps4 k l a b) =
      if i = j then 0
      else if i = a ∧ j = b then 2
      else if i = b ∧ j = a then -2
      else 0 := by
  have h := all4_true (all4_true (all4_true (all4_true checkEps4Contract_eq i) j) a) b
  simp only [beq_iff_eq] at h
  have hreal : ((sum4Int fun k => sum4Int fun l =>
      eps4Int i.val j.val k l * eps4Int k l a.val b.val : Int) : ℝ) =
      (if i = j then (0 : ℝ) else if i = a ∧ j = b then 2 else if i = b ∧ j = a then -2 else 0) := by
    rw [h]
    have hbeq (x y : Fin 4) : (Nat.beq x.val y.val = true) ↔ x = y := by simp [Fin.ext_iff]
    by_cases hij : i = j
    · simp [hij]
    · have hijf : Nat.beq i.val j.val = false := by
        rw [Bool.eq_false_iff]; exact mt (hbeq i j).mp hij
      simp only [hij, hijf, ↓reduceIte, Bool.false_eq_true]
      by_cases hab1 : i = a ∧ j = b
      · simp [hab1]
      · have hf1 : (Nat.beq i.val a.val && Nat.beq j.val b.val) = false := by
          rw [Bool.eq_false_iff]; intro hm; apply hab1
          simpa only [Bool.and_eq_true, hbeq] using hm
        simp only [hab1, hf1, ↓reduceIte, Bool.false_eq_true]
        by_cases hab2 : i = b ∧ j = a
        · simp [hab2]
        · have hf2 : (Nat.beq i.val b.val && Nat.beq j.val a.val) = false := by
            rw [Bool.eq_false_iff]; intro hm; apply hab2
            simpa only [Bool.and_eq_true, hbeq] using hm
          simp [hab2, hf2]
  rw [← hreal]
  simp_rw [eps4_eq_int]
  simp only [Fin.sum_univ_four, sum4Int, Int.cast_add, Int.cast_mul]
  rfl

private lemma eps4_symm_pairs (i j k l : Fin 4) : eps4 i j k l = eps4 k l i j := by
  have h := all4_true (all4_true (all4_true (all4_true checkEps4Symm_eq i) j) k) l
  simp only [beq_iff_eq] at h
  rw [eps4_eq_int, eps4_eq_int, h]

end FiniteCombinatorics

section HodgeAndBogomolnyi

variable {d : ℕ}

theorem hodgeDual2_involution (F : Fin 4 → Fin 4 → Vec d)
    (hskew : ∀ i j, F j i = -F i j) :
    hodgeDual2 (hodgeDual2 F) = F := by
  funext i j c
  simp only [hodgeDual2, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have h1 : (1 / 2 : ℝ) * ∑ k : Fin 4, ∑ l : Fin 4,
      eps4 i j k l * ((1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, eps4 k l a b * F a b c) =
      (1 / 4 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4,
        (∑ k : Fin 4, ∑ l : Fin 4, eps4 i j k l * eps4 k l a b) * F a b c := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    have hswap : ∀ (g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ k : Fin 4, ∑ l : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, g k l a b) =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, g k l a b := fun g => by
      calc (∑ k, ∑ l, ∑ a, ∑ b, g k l a b)
          = ∑ k, ∑ a, ∑ l, ∑ b, g k l a b := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a, ∑ k, ∑ l, ∑ b, g k l a b := Finset.sum_comm
        _ = ∑ a, ∑ k, ∑ b, ∑ l, g k l a b :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ k, ∑ l, g k l a b := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [h1]
  simp_rw [eps4_contract]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero]
    have hzero : F i i = -F i i := hskew i i
    have hc := congrFun hzero c
    simp only [Pi.neg_apply] at hc
    linarith
  · simp only [hij, ↓reduceIte]
    have hinner : (∑ a : Fin 4, ∑ b : Fin 4,
        (if i = a ∧ j = b then (2 : ℝ) else if i = b ∧ j = a then -2 else 0) * F a b c) =
        2 * F i j c + (-2) * F j i c := by
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four] at hij ⊢ <;> ring
    rw [hinner]
    have hsk := congrFun (hskew i j) c
    simp only [Pi.neg_apply] at hsk
    linarith

theorem hodgeDual2_inner_symm (F G : Fin 4 → Fin 4 → Vec d) :
    (∑ i : Fin 4, ∑ j : Fin 4, euclInner (F i j) (hodgeDual2 G i j)) =
      ∑ i : Fin 4, ∑ j : Fin 4, euclInner (hodgeDual2 F i j) (G i j) := by
  simp only [hodgeDual2, euclInner, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  have hL : (∑ i : Fin 4, ∑ j : Fin 4, ∑ a : Fin d, ∑ k : Fin 4, ∑ l : Fin 4,
        F i j a * ((1 / 2 : ℝ) * (eps4 i j k l * G k l a))) =
      ∑ a : Fin d, ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        (1 / 2 : ℝ) * eps4 i j k l * F i j a * G k l a := by
    calc _ = ∑ i, ∑ a, ∑ j, ∑ k, ∑ l, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ j, ∑ k, ∑ l, _ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
  have hR : (∑ k : Fin 4, ∑ l : Fin 4, ∑ a : Fin d, ∑ i : Fin 4, ∑ j : Fin 4,
        (1 / 2 : ℝ) * (eps4 k l i j * F i j a) * G k l a) =
      ∑ a : Fin d, ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        (1 / 2 : ℝ) * eps4 i j k l * F i j a * G k l a := by
    calc _ = ∑ k, ∑ a, ∑ l, ∑ i, ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ k, ∑ l, ∑ i, ∑ j, _ := Finset.sum_comm
      _ = ∑ a, ∑ k, ∑ i, ∑ l, ∑ j, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ k, ∑ l, ∑ j, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ k, ∑ j, ∑ l, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ j, ∑ k, ∑ l, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by rw [eps4_symm_pairs]; ring
  rw [hL, hR]

lemma hodgeDual2_norm_sq (F : Fin 4 → Fin 4 → Vec d) (hskew : ∀ i j, F j i = -F i j) :
    (∑ i : Fin 4, ∑ j : Fin 4, euclInner (hodgeDual2 F i j) (hodgeDual2 F i j)) =
      ∑ i : Fin 4, ∑ j : Fin 4, euclInner (F i j) (F i j) := by
  rw [← hodgeDual2_inner_symm F (hodgeDual2 F), hodgeDual2_involution F hskew]

theorem ymCurvSelfDual_add_antiSelfDual (F : Fin 4 → Fin 4 → Vec d) (i j : Fin 4) :
    ymCurvSelfDual F i j + ymCurvAntiSelfDual F i j = F i j := by
  funext a
  simp only [ymCurvSelfDual, ymCurvAntiSelfDual, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

theorem ymCurvSelfDual_ortho_antiSelfDual (F : Fin 4 → Fin 4 → Vec d)
    (hskew : ∀ i j, F j i = -F i j) :
    (∑ i : Fin 4, ∑ j : Fin 4, euclInner (ymCurvSelfDual F i j) (ymCurvAntiSelfDual F i j)) = 0 := by
  have hpt : ∀ i j,
      euclInner (ymCurvSelfDual F i j) (ymCurvAntiSelfDual F i j) =
        (1 / 4 : ℝ) * (euclInner (F i j) (F i j) - euclInner (hodgeDual2 F i j) (hodgeDual2 F i j)) := by
    intro i j
    simp only [ymCurvSelfDual, ymCurvAntiSelfDual, euclInner, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, hodgeDual2_norm_sq F hskew, sub_self,
    mul_zero]

private lemma ymCurvature_skew (L : MetricLieAlg d) (A : YMField 4 d) (x : Vec 4) :
    ∀ i j : Fin 4, ymCurvature L A x j i = -ymCurvature L A x i j := fun i j => by
  dsimp only [ymCurvature]
  rw [L.bracket_antisymm (A x j) (A x i)]
  abel

private lemma ymCurvSelfDual_norm_sq (F : Fin 4 → Fin 4 → Vec d) (hskew : ∀ i j, F j i = -F i j) :
    (∑ i : Fin 4, ∑ j : Fin 4, euclInner (ymCurvSelfDual F i j) (ymCurvSelfDual F i j)) =
      (1 / 2 : ℝ) * (∑ i : Fin 4, ∑ j : Fin 4, euclInner (F i j) (F i j)) +
      (1 / 2 : ℝ) * (∑ i : Fin 4, ∑ j : Fin 4, euclInner (F i j) (hodgeDual2 F i j)) := by
  have hpt : ∀ i j,
      euclInner (ymCurvSelfDual F i j) (ymCurvSelfDual F i j) =
        (1 / 4 : ℝ) * euclInner (F i j) (F i j) +
        (1 / 4 : ℝ) * euclInner (hodgeDual2 F i j) (hodgeDual2 F i j) +
        (1 / 2 : ℝ) * euclInner (F i j) (hodgeDual2 F i j) := fun i j => by
    simp only [ymCurvSelfDual, euclInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hodgeDual2_norm_sq F hskew]
  ring

private lemma ymCurvAntiSelfDual_norm_sq (F : Fin 4 → Fin 4 → Vec d)
    (hskew : ∀ i j, F j i = -F i j) :
    (∑ i : Fin 4, ∑ j : Fin 4, euclInner (ymCurvAntiSelfDual F i j) (ymCurvAntiSelfDual F i j)) =
      (1 / 2 : ℝ) * (∑ i : Fin 4, ∑ j : Fin 4, euclInner (F i j) (F i j)) -
      (1 / 2 : ℝ) * (∑ i : Fin 4, ∑ j : Fin 4, euclInner (F i j) (hodgeDual2 F i j)) := by
  have hpt : ∀ i j,
      euclInner (ymCurvAntiSelfDual F i j) (ymCurvAntiSelfDual F i j) =
        (1 / 4 : ℝ) * euclInner (F i j) (F i j) +
        (1 / 4 : ℝ) * euclInner (hodgeDual2 F i j) (hodgeDual2 F i j) -
        (1 / 2 : ℝ) * euclInner (F i j) (hodgeDual2 F i j) := fun i j => by
    simp only [ymCurvAntiSelfDual, euclInner, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hodgeDual2_norm_sq F hskew]
  ring

theorem ymActionDensity_eq_sd_add_asd (L : MetricLieAlg d) (A : YMField 4 d) (x : Vec 4) :
    ymActionDensity L A x =
      (1 / 4 : ℝ) * (∑ i : Fin 4, ∑ j : Fin 4,
        euclInner (ymCurvSelfDual (ymCurvature L A x) i j)
          (ymCurvSelfDual (ymCurvature L A x) i j)) +
      (1 / 4 : ℝ) * (∑ i : Fin 4, ∑ j : Fin 4,
        euclInner (ymCurvAntiSelfDual (ymCurvature L A x) i j)
          (ymCurvAntiSelfDual (ymCurvature L A x) i j)) := by
  rw [ymCurvSelfDual_norm_sq _ (ymCurvature_skew L A x),
    ymCurvAntiSelfDual_norm_sq _ (ymCurvature_skew L A x)]
  unfold ymActionDensity
  ring

theorem ymTopoDensity_eq_sd_sub_asd (L : MetricLieAlg d) (A : YMField 4 d) (x : Vec 4) :
    ymTopoDensity L A x =
      (1 / 4 : ℝ) * (∑ i : Fin 4, ∑ j : Fin 4,
        euclInner (ymCurvSelfDual (ymCurvature L A x) i j)
          (ymCurvSelfDual (ymCurvature L A x) i j)) -
      (1 / 4 : ℝ) * (∑ i : Fin 4, ∑ j : Fin 4,
        euclInner (ymCurvAntiSelfDual (ymCurvature L A x) i j)
          (ymCurvAntiSelfDual (ymCurvature L A x) i j)) := by
  rw [ymCurvSelfDual_norm_sq _ (ymCurvature_skew L A x),
    ymCurvAntiSelfDual_norm_sq _ (ymCurvature_skew L A x)]
  unfold ymTopoDensity
  ring

theorem bogomolnyi_pointwise (L : MetricLieAlg d) (A : YMField 4 d) (x : Vec 4) :
    |ymTopoDensity L A x| ≤ ymActionDensity L A x := by
  have hsd : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4,
      euclInner (ymCurvSelfDual (ymCurvature L A x) i j)
        (ymCurvSelfDual (ymCurvature L A x) i j) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => euclInner_self_nonneg _
  have hasd : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4,
      euclInner (ymCurvAntiSelfDual (ymCurvature L A x) i j)
        (ymCurvAntiSelfDual (ymCurvature L A x) i j) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => euclInner_self_nonneg _
  rw [abs_le, ymActionDensity_eq_sd_add_asd, ymTopoDensity_eq_sd_sub_asd]
  constructor <;> linarith

theorem bogomolnyi_eq_selfDual_iff (L : MetricLieAlg d) (A : YMField 4 d) (x : Vec 4) :
    ymActionDensity L A x = ymTopoDensity L A x ↔
      hodgeDual2 (ymCurvature L A x) = ymCurvature L A x := by
  rw [ymActionDensity_eq_sd_add_asd, ymTopoDensity_eq_sd_sub_asd]
  set F := ymCurvature L A x
  have heq : (∑ i : Fin 4, ∑ j : Fin 4,
      euclInner (ymCurvAntiSelfDual F i j) (ymCurvAntiSelfDual F i j) = 0) ↔
      hodgeDual2 F = F := by
    constructor
    · intro h0
      funext i j a
      have hi : ∑ j : Fin 4, euclInner (ymCurvAntiSelfDual F i j) (ymCurvAntiSelfDual F i j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => euclInner_self_nonneg _).mp h0 i (Finset.mem_univ i)
      have hij : euclInner (ymCurvAntiSelfDual F i j) (ymCurvAntiSelfDual F i j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => euclInner_self_nonneg _).mp hi j
          (Finset.mem_univ j)
      have hvec : ymCurvAntiSelfDual F i j = 0 := euclInner_self_eq_zero.mp hij
      have hcomp := congrFun hvec a
      simp only [ymCurvAntiSelfDual, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at hcomp
      linarith
    · intro hsd
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have h0 : ymCurvAntiSelfDual F i j = 0 := by
        simp [ymCurvAntiSelfDual, hsd]
      rw [h0, euclInner_self_eq_zero.mpr rfl]
  constructor
  · intro h
    exact heq.mp (by linarith)
  · intro hsd
    have h0 := heq.mpr hsd
    linarith

theorem bogomolnyi_eq_antiSelfDual_iff (L : MetricLieAlg d) (A : YMField 4 d) (x : Vec 4) :
    ymActionDensity L A x = -ymTopoDensity L A x ↔
      hodgeDual2 (ymCurvature L A x) = -ymCurvature L A x := by
  rw [ymActionDensity_eq_sd_add_asd, ymTopoDensity_eq_sd_sub_asd]
  set F := ymCurvature L A x
  have heq : (∑ i : Fin 4, ∑ j : Fin 4,
      euclInner (ymCurvSelfDual F i j) (ymCurvSelfDual F i j) = 0) ↔
      hodgeDual2 F = -F := by
    constructor
    · intro h0
      funext i j a
      have hi : ∑ j : Fin 4, euclInner (ymCurvSelfDual F i j) (ymCurvSelfDual F i j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => euclInner_self_nonneg _).mp h0 i (Finset.mem_univ i)
      have hij : euclInner (ymCurvSelfDual F i j) (ymCurvSelfDual F i j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => euclInner_self_nonneg _).mp hi j
          (Finset.mem_univ j)
      have hvec : ymCurvSelfDual F i j = 0 := euclInner_self_eq_zero.mp hij
      have hcomp := congrFun hvec a
      simp only [ymCurvSelfDual, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at hcomp
      simp only [Pi.neg_apply]
      linarith
    · intro hasd
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have h0 : ymCurvSelfDual F i j = 0 := by
        simp [ymCurvSelfDual, hasd]
      rw [h0, euclInner_self_eq_zero.mpr rfl]
  constructor
  · intro h
    exact heq.mp (by linarith)
  · intro hasd
    have h0 := heq.mpr hasd
    linarith

lemma ymActionDensity_nonneg (L : MetricLieAlg d) (A : YMField 4 d) (x : Vec 4) :
    0 ≤ ymActionDensity L A x := by
  unfold ymActionDensity
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => euclInner_self_nonneg _)

theorem bogomolnyi_integrated (L : MetricLieAlg d) (A : YMField 4 d)
    (hInt : Integrable (ymActionDensity L A) volume) :
    |∫ x : Vec 4, ymTopoDensity L A x| ≤ ∫ x : Vec 4, ymActionDensity L A x := by
  by_cases hT : Integrable (ymTopoDensity L A) volume
  · calc |∫ x : Vec 4, ymTopoDensity L A x|
        = ‖∫ x : Vec 4, ymTopoDensity L A x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x : Vec 4, ‖ymTopoDensity L A x‖ := norm_integral_le_integral_norm _
      _ = ∫ x : Vec 4, |ymTopoDensity L A x| := by
            simp only [Real.norm_eq_abs]
      _ ≤ ∫ x : Vec 4, ymActionDensity L A x :=
            integral_mono hT.abs hInt (bogomolnyi_pointwise L A)
  · rw [integral_undef hT, abs_zero]
    exact integral_nonneg (ymActionDensity_nonneg L A)

end HodgeAndBogomolnyi

section BPSTInstanton

theorem thooftEta_antisymm (a : Fin 3) (μ ν : Fin 4) :
    thooftEta a ν μ = -thooftEta a μ ν := by
  have h := all4_true (all4_true (all3_true checkThooftAntisymm_eq a) μ) ν
  simp only [beq_iff_eq] at h
  rw [thooftEta_eq_int, thooftEta_eq_int, h, Int.cast_neg]

theorem thooftEta_self_dual :
    hodgeDual2 (fun μ ν a => thooftEta a μ ν) = fun μ ν a => thooftEta a μ ν := by
  funext μ ν a
  simp only [hodgeDual2, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have h := all4_true (all4_true (all3_true checkThooftSelfDual_eq a) μ) ν
  simp only [beq_iff_eq] at h
  have hreal : ((sum4Int fun k => sum4Int fun l =>
      eps4Int μ.val ν.val k l * thooftEtaInt a.val k l : Int) : ℝ) =
      2 * (thooftEtaInt a.val μ.val ν.val : ℝ) := by
    rw [h]; push_cast; rfl
  have hsum : (∑ k : Fin 4, ∑ l : Fin 4, eps4 μ ν k l * thooftEta a k l) =
      2 * thooftEta a μ ν := by
    simp_rw [eps4_eq_int, thooftEta_eq_int]
    rw [← hreal]
    simp only [Fin.sum_univ_four, sum4Int, Int.cast_add, Int.cast_mul]
    rfl
  rw [hsum]
  ring

theorem thooftEta_contract_a (μ ν : Fin 4) :
    (∑ a : Fin 3, thooftEta a μ ν * thooftEta a μ ν) = if μ = ν then 0 else 1 := by
  have h := all4_true (all4_true checkThooftContractA_eq μ) ν
  simp only [beq_iff_eq] at h
  have hreal : ((sum3Int fun a => thooftEtaInt a μ.val ν.val * thooftEtaInt a μ.val ν.val : Int) : ℝ) =
      if μ = ν then (0 : ℝ) else 1 := by
    rw [h]
    have hbeq : (Nat.beq μ.val ν.val = true) ↔ μ = ν := by simp [Fin.ext_iff]
    by_cases hμν : μ = ν
    · simp [hμν]
    · have hf : Nat.beq μ.val ν.val = false := by
        rw [Bool.eq_false_iff]; exact mt hbeq.mp hμν
      simp [hμν, hf]
  rw [← hreal]
  simp_rw [thooftEta_eq_int]
  simp only [Fin.sum_univ_three, sum3Int, Int.cast_add, Int.cast_mul]
  rfl

theorem thooftEta_sum_sq :
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ a : Fin 3, (thooftEta a μ ν) ^ 2) = 12 := by
  have hsq : ∀ μ ν : Fin 4,
      (∑ a : Fin 3, (thooftEta a μ ν) ^ 2) = if μ = ν then 0 else 1 := fun μ ν => by
    simp_rw [sq]
    exact thooftEta_contract_a μ ν
  simp_rw [hsq]
  simp [Fin.sum_univ_four]
  norm_num

private lemma su2_bracket_eq_crossInt (u v : Nat → Int) (a : Fin 3) :
    su2.bracket (fun b : Fin 3 => (u b.val : ℝ)) (fun c : Fin 3 => (v c.val : ℝ)) a =
      (su2CrossInt u v a.val : ℝ) := by
  fin_cases a <;> simp [su2, su2Bracket, su2CrossInt]

lemma thooftEta_bracket_identity (a : Fin 3) (μ ν α β : Fin 4) :
    su2.bracket (fun b => thooftEta b μ α) (fun c => thooftEta c ν β) a =
      (if μ = ν then thooftEta a α β else 0) -
      (if μ = β then thooftEta a α ν else 0) -
      (if α = ν then thooftEta a μ β else 0) +
      (if α = β then thooftEta a μ ν else 0) := by
  have h := all4_true (all4_true (all4_true (all4_true (all3_true checkThooftBracket_eq a) μ) ν) α) β
  simp only [beq_iff_eq] at h
  have hfun1 : (fun b : Fin 3 => thooftEta b μ α) = fun b : Fin 3 => (thooftEtaInt b.val μ.val α.val : ℝ) := by
    funext b; exact thooftEta_eq_int b μ α
  have hfun2 : (fun c : Fin 3 => thooftEta c ν β) = fun c : Fin 3 => (thooftEtaInt c.val ν.val β.val : ℝ) := by
    funext c; exact thooftEta_eq_int c ν β
  rw [hfun1, hfun2,
    su2_bracket_eq_crossInt (fun b => thooftEtaInt b μ.val α.val) (fun c => thooftEtaInt c ν.val β.val) a, h]
  have hite : ∀ (x y p q : Fin 4),
      ((if Nat.beq x.val y.val then thooftEtaInt a.val p.val q.val else 0 : Int) : ℝ) =
      if x = y then thooftEta a p q else 0 := by
    intro x y p q
    have hbeq : (Nat.beq x.val y.val = true) ↔ x = y := by simp [Fin.ext_iff]
    by_cases hxy : x = y
    · simp [hxy, thooftEta_eq_int]
    · have hf : Nat.beq x.val y.val = false := by
        rw [Bool.eq_false_iff]; exact mt hbeq.mp hxy
      simp [hxy, hf]
  simp only [Int.cast_add, Int.cast_sub, hite]

lemma thooftEta_ym_contract (a : Fin 3) (α ν : Fin 4) :
    (∑ μ : Fin 4, su2.bracket (fun b => thooftEta b μ α) (fun c => thooftEta c μ ν) a) =
      2 * thooftEta a α ν := by
  have h := all4_true (all4_true (all3_true checkThooftYMContract_eq a) α) ν
  simp only [beq_iff_eq] at h
  have hterm : ∀ μ : Fin 4,
      su2.bracket (fun b => thooftEta b μ α) (fun c => thooftEta c μ ν) a =
      (su2CrossInt (fun b => thooftEtaInt b μ.val α.val)
        (fun c => thooftEtaInt c μ.val ν.val) a.val : ℝ) := fun μ => by
    have h1 : (fun b : Fin 3 => thooftEta b μ α) = fun b : Fin 3 => (thooftEtaInt b.val μ.val α.val : ℝ) :=
      funext fun b => thooftEta_eq_int b μ α
    have h2 : (fun c : Fin 3 => thooftEta c μ ν) = fun c : Fin 3 => (thooftEtaInt c.val μ.val ν.val : ℝ) :=
      funext fun c => thooftEta_eq_int c μ ν
    rw [h1, h2,
      su2_bracket_eq_crossInt (fun b => thooftEtaInt b μ.val α.val) (fun c => thooftEtaInt c μ.val ν.val) a]
  simp_rw [hterm]
  have hreal : ((sum4Int fun μ =>
      su2CrossInt (fun b => thooftEtaInt b μ α.val) (fun c => thooftEtaInt c μ ν.val) a.val : Int) : ℝ) =
      2 * (thooftEtaInt a.val α.val ν.val : ℝ) := by
    rw [h]; push_cast; rfl
  rw [thooftEta_eq_int, ← hreal]
  simp only [Fin.sum_univ_four, sum4Int, Int.cast_add]
  rfl

private lemma bpstDenom_pos {ρ : ℝ} (hρ : 0 < ρ) (x : Vec 4) :
    0 < euclInner x x + ρ ^ 2 :=
  add_pos_of_nonneg_of_pos (euclInner_self_nonneg x) (sq_pos_of_pos hρ)

private lemma coord_contDiff (i : Fin 4) : ContDiff ℝ ∞ (fun x : Vec 4 => x i) :=
  contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i

private lemma bpstDenom_contDiff (ρ : ℝ) :
    ContDiff ℝ ∞ (fun x : Vec 4 => euclInner x x + ρ ^ 2) := by
  have hinner : ContDiff ℝ ∞ (fun x : Vec 4 => euclInner x x) := by
    unfold euclInner
    exact ContDiff.sum fun i _ => (coord_contDiff i).mul (coord_contDiff i)
  exact hinner.add contDiff_const

private lemma pderiv_bpstDenom (ρ : ℝ) (μ : Fin 4) (x : Vec 4) :
    pderiv μ (fun y : Vec 4 => euclInner y y + ρ ^ 2) x = 2 * x μ := by
  have hd_inner : DifferentiableAt ℝ (fun y : Vec 4 => euclInner y y) x := by
    have hcd : ContDiff ℝ ∞ (fun y : Vec 4 => euclInner y y) :=
      ContDiff.sum fun i _ => (coord_contDiff i).mul (coord_contDiff i)
    exact hcd.contDiffAt.differentiableAt (by simp)
  rw [pderiv_add μ hd_inner (differentiableAt_const _), pderiv_const, add_zero]
  unfold euclInner
  rw [pderiv_sum Finset.univ μ (fun i _ =>
    ((coord_contDiff i).mul (coord_contDiff i)).contDiffAt.differentiableAt (by simp))]
  have hterm : ∀ i : Fin 4,
      pderiv μ (fun y : Vec 4 => y i * y i) x = if μ = i then 2 * x i else 0 := fun i => by
    have hi : DifferentiableAt ℝ (fun y : Vec 4 => y i) x :=
      (coord_contDiff i).contDiffAt.differentiableAt (by simp)
    rw [pderiv_mul μ hi hi, pderiv_coord μ i x]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_eq_single_of_mem μ (Finset.mem_univ _)]
  · simp
  · intro i _ hi; simp [Ne.symm hi]

private lemma pderiv_div {n : ℕ} {f g : Vec n → ℝ} {x : Vec n} (i : Fin n)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) :
    pderiv i (fun y => f y / g y) x =
      (pderiv i f x * g x - f x * pderiv i g x) / (g x) ^ 2 := by
  have h1 := hasDerivAt_pderiv_line i hf
  have h2 := hasDerivAt_pderiv_line i hg
  have h3 := h1.fun_div h2 (by simpa using hg0)
  have hdiv : DifferentiableAt ℝ (fun y => f y / g y) x := by
    have hmul : DifferentiableAt ℝ (fun y => f y * (g y)⁻¹) x := hf.mul (hg.inv hg0)
    simpa only [div_eq_mul_inv] using hmul
  have h4 := hasDerivAt_pderiv_line i hdiv
  have heq := h4.unique h3
  simpa using heq

private lemma pderiv_bpstNum (ν : Fin 4) (a : Fin 3) (μ : Fin 4) (x : Vec 4) :
    pderiv μ (fun y : Vec 4 => 2 * ∑ l : Fin 4, thooftEta a ν l * y l) x =
      2 * thooftEta a ν μ := by
  have hterm_diff : ∀ l : Fin 4, DifferentiableAt ℝ (fun y : Vec 4 => thooftEta a ν l * y l) x :=
    fun l => (contDiff_const.mul (coord_contDiff l)).contDiffAt.differentiableAt (by simp)
  have hsum_diff : DifferentiableAt ℝ (fun y : Vec 4 => ∑ l : Fin 4, thooftEta a ν l * y l) x :=
    DifferentiableAt.fun_sum fun l _ => hterm_diff l
  rw [pderiv_const_mul μ 2 hsum_diff]
  congr 1
  rw [pderiv_sum Finset.univ μ (fun l _ => hterm_diff l)]
  have hterm : ∀ l : Fin 4,
      pderiv μ (fun y : Vec 4 => thooftEta a ν l * y l) x = if μ = l then thooftEta a ν l else 0 := by
    intro l
    rw [pderiv_const_mul μ (thooftEta a ν l)
      ((coord_contDiff l).contDiffAt.differentiableAt (by simp)), pderiv_coord μ l x]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_eq_single_of_mem μ (Finset.mem_univ _)]
  · simp
  · intro l _ hl; simp [Ne.symm hl]

theorem bpstConnection_contDiff {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiff ℝ ∞ (bpstConnection ρ) := by
  rw [contDiff_pi]
  intro μ
  rw [contDiff_pi]
  intro a
  have hnum : ContDiff ℝ ∞ (fun x : Vec 4 => 2 * ∑ ν : Fin 4, thooftEta a μ ν * x ν) :=
    contDiff_const.mul (ContDiff.sum fun ν _ => contDiff_const.mul (coord_contDiff ν))
  exact hnum.div (bpstDenom_contDiff ρ) (fun x => (bpstDenom_pos hρ x).ne')

theorem bpst_curvature {ρ : ℝ} (hρ : 0 < ρ) (x : Vec 4) (μ ν : Fin 4) (a : Fin 3) :
    ymCurvature su2 (bpstConnection ρ) x μ ν a =
      -4 * ρ ^ 2 * thooftEta a μ ν / (euclInner x x + ρ ^ 2) ^ 2 := by
  set D := euclInner x x + ρ ^ 2 with hDdef
  have hDpos : 0 < D := bpstDenom_pos hρ x
  have hDne : D ≠ 0 := hDpos.ne'
  have hA_diff : ∀ α : Fin 4, DifferentiableAt ℝ (fun y : Vec 4 => bpstConnection ρ y α) x :=
    fun α => (contDiff_pi.mp (bpstConnection_contDiff hρ) α).contDiffAt.differentiableAt (by simp)
  have hpA : ∀ (α β : Fin 4),
      pderiv α (fun y => bpstConnection ρ y β) x a =
        (2 * thooftEta a β α * D -
          (2 * ∑ l : Fin 4, thooftEta a β l * x l) * (2 * x α)) / D ^ 2 := by
    intro α β
    rw [← pderiv_pi_apply α a (hA_diff β)]
    have hnum_d : DifferentiableAt ℝ (fun y : Vec 4 => 2 * ∑ l : Fin 4, thooftEta a β l * y l) x :=
      (contDiff_const.mul (ContDiff.sum fun l _ =>
        contDiff_const.mul (coord_contDiff l))).contDiffAt.differentiableAt (by simp)
    have hden_d : DifferentiableAt ℝ (fun y : Vec 4 => euclInner y y + ρ ^ 2) x :=
      (bpstDenom_contDiff ρ).contDiffAt.differentiableAt (by simp)
    change pderiv α (fun y => (2 * ∑ l : Fin 4, thooftEta a β l * y l) / (euclInner y y + ρ ^ 2)) x = _
    rw [pderiv_div α hnum_d hden_d hDne, pderiv_bpstNum, pderiv_bpstDenom]
  have hbr : su2.bracket (bpstConnection ρ x μ) (bpstConnection ρ x ν) a =
      (4 / D ^ 2) *
        (x μ * (∑ α : Fin 4, thooftEta a ν α * x α) -
         x ν * (∑ β : Fin 4, thooftEta a μ β * x β) +
         euclInner x x * thooftEta a μ ν) := by
    have hA_eq : ∀ γ : Fin 4, bpstConnection ρ x γ =
        (2 / D) • ∑ α : Fin 4, x α • (fun b : Fin 3 => thooftEta b γ α) := by
      intro γ; funext b
      simp only [bpstConnection, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      rw [← hDdef, div_eq_mul_inv, mul_comm _ D⁻¹, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => by ring
    rw [hA_eq μ, hA_eq ν, su2.bracket_smul_left, su2.bracket_smul_right,
      su2.bracket_sum_left]
    simp_rw [su2.bracket_sum_right, su2.bracket_smul_left, su2.bracket_smul_right]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hcross : (∑ α : Fin 4, ∑ β : Fin 4,
        x α * (x β * su2.bracket (fun b => thooftEta b μ α) (fun c => thooftEta c ν β) a)) =
        x μ * (∑ α : Fin 4, thooftEta a ν α * x α) -
        x ν * (∑ β : Fin 4, thooftEta a μ β * x β) +
        euclInner x x * thooftEta a μ ν := by
      simp_rw [thooftEta_bracket_identity]
      have hsplit : ∀ α β : Fin 4,
          x α * (x β * ((if μ = ν then thooftEta a α β else 0) -
            (if μ = β then thooftEta a α ν else 0) -
            (if α = ν then thooftEta a μ β else 0) +
            (if α = β then thooftEta a μ ν else 0))) =
          (if μ = ν then thooftEta a α β * x α * x β else 0) -
          (if μ = β then x α * x β * thooftEta a α ν else 0) -
          (if α = ν then x α * x β * thooftEta a μ β else 0) +
          (if α = β then x α * x β * thooftEta a μ ν else 0) := fun α β => by
        split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hterm1 : (∑ α : Fin 4, ∑ β : Fin 4,
          if μ = ν then thooftEta a α β * x α * x β else 0) = 0 := by
        by_cases hμν : μ = ν
        · simp only [hμν, ↓reduceIte]
          have hneg : (∑ α : Fin 4, ∑ β : Fin 4, thooftEta a α β * x α * x β) =
              -(∑ α : Fin 4, ∑ β : Fin 4, thooftEta a α β * x α * x β) := by
            conv_lhs => rw [Finset.sum_comm]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [thooftEta_antisymm a α β]; ring
          linarith
        · simp [hμν]
      have hterm2 : (∑ α : Fin 4, ∑ β : Fin 4,
          if μ = β then x α * x β * thooftEta a α ν else 0) =
          -(x μ * ∑ α : Fin 4, thooftEta a ν α * x α) := by
        have hinner : ∀ α : Fin 4,
            (∑ β : Fin 4, if μ = β then x α * x β * thooftEta a α ν else 0) =
            -(x μ * (thooftEta a ν α * x α)) := fun α => by
          rw [Finset.sum_eq_single_of_mem μ (Finset.mem_univ _)]
          · simp only [↓reduceIte, thooftEta_antisymm a ν α]; ring
          · intro β _ hβ; simp [Ne.symm hβ]
        simp_rw [hinner, Finset.sum_neg_distrib, ← Finset.mul_sum]
      have hterm3 : (∑ α : Fin 4, ∑ β : Fin 4,
          if α = ν then x α * x β * thooftEta a μ β else 0) =
          x ν * ∑ β : Fin 4, thooftEta a μ β * x β := by
        rw [Finset.sum_eq_single_of_mem ν (Finset.mem_univ _)]
        · simp only [↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => by ring
        · intro α _ hα
          refine Finset.sum_eq_zero fun β _ => by simp [hα]
      have hterm4 : (∑ α : Fin 4, ∑ β : Fin 4,
          if α = β then x α * x β * thooftEta a μ ν else 0) =
          euclInner x x * thooftEta a μ ν := by
        have hinner : ∀ α : Fin 4,
            (∑ β : Fin 4, if α = β then x α * x β * thooftEta a μ ν else 0) =
            x α * x α * thooftEta a μ ν := fun α => by
          rw [Finset.sum_eq_single_of_mem α (Finset.mem_univ _)]
          · simp
          · intro β _ hβ; simp [Ne.symm hβ]
        simp_rw [hinner, euclInner, Finset.sum_mul]
      rw [hterm1, hterm2, hterm3, hterm4]
      ring
    rw [hcross]
    field_simp [hDne]
    ring
  dsimp only [ymCurvature]
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [hpA μ ν, hpA ν μ, hbr, thooftEta_antisymm a μ ν]
  field_simp [hDne]
  rw [hDdef]
  ring

theorem bpst_self_dual {ρ : ℝ} (hρ : 0 < ρ) (x : Vec 4) :
    hodgeDual2 (ymCurvature su2 (bpstConnection ρ) x) =
      ymCurvature su2 (bpstConnection ρ) x := by
  funext μ ν a
  have hF : ymCurvature su2 (bpstConnection ρ) x =
      fun i j b => (-4 * ρ ^ 2 / (euclInner x x + ρ ^ 2) ^ 2) * thooftEta b i j := by
    funext i j b
    rw [bpst_curvature hρ x i j b]
    ring
  rw [hF]
  have hsd := congrFun (congrFun (congrFun thooftEta_self_dual μ) ν) a
  simp only [hodgeDual2, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hsd ⊢
  set c := -4 * ρ ^ 2 / (euclInner x x + ρ ^ 2) ^ 2
  have hpull : (1 / 2 : ℝ) * ∑ k : Fin 4, ∑ l : Fin 4, eps4 μ ν k l * (c * thooftEta a k l) =
      c * ((1 / 2 : ℝ) * ∑ k : Fin 4, ∑ l : Fin 4, eps4 μ ν k l * thooftEta a k l) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hpull, hsd]

theorem bpst_yang_mills_eq {ρ : ℝ} (hρ : 0 < ρ) (x : Vec 4) (ν : Fin 4) :
    (∑ μ : Fin 4,
      (pderiv μ (fun y => ymCurvature su2 (bpstConnection ρ) y μ ν) x +
        su2.bracket (bpstConnection ρ x μ) (ymCurvature su2 (bpstConnection ρ) x μ ν))) = 0 := by
  set D := euclInner x x + ρ ^ 2 with hDdef
  have hDne : D ≠ 0 := (bpstDenom_pos hρ x).ne'
  funext a
  simp only [Finset.sum_apply, Pi.add_apply, Pi.zero_apply]
  have hpF : ∀ μ : Fin 4,
      pderiv μ (fun y => ymCurvature su2 (bpstConnection ρ) y μ ν) x a =
        16 * ρ ^ 2 * thooftEta a μ ν * x μ / D ^ 3 := by
    intro μ
    have hfun : (fun y : Vec 4 => ymCurvature su2 (bpstConnection ρ) y μ ν) =
        fun y b => (-4 * ρ ^ 2 * thooftEta b μ ν) / (euclInner y y + ρ ^ 2) ^ 2 := by
      funext y b; exact bpst_curvature hρ y μ ν b
    have hdiff : DifferentiableAt ℝ (fun y : Vec 4 => ymCurvature su2 (bpstConnection ρ) y μ ν) x := by
      rw [hfun]
      have hcd : ContDiff ℝ ∞
          (fun y : Vec 4 => fun b : Fin 3 => (-4 * ρ ^ 2 * thooftEta b μ ν) / (euclInner y y + ρ ^ 2) ^ 2) := by
        rw [contDiff_pi]; intro b
        exact contDiff_const.div ((bpstDenom_contDiff ρ).pow 2)
          (fun y => pow_ne_zero 2 (bpstDenom_pos hρ y).ne')
      exact hcd.contDiffAt.differentiableAt (by simp)
    have hfun_a : (fun y : Vec 4 => ymCurvature su2 (bpstConnection ρ) y μ ν a) =
        fun y => (-4 * ρ ^ 2 * thooftEta a μ ν) / (euclInner y y + ρ ^ 2) ^ 2 := by
      funext y; exact bpst_curvature hρ y μ ν a
    rw [← pderiv_pi_apply μ a hdiff, hfun_a]
    have hden_d : DifferentiableAt ℝ (fun y : Vec 4 => euclInner y y + ρ ^ 2) x :=
      (bpstDenom_contDiff ρ).contDiffAt.differentiableAt (by simp)
    have hden2_d : DifferentiableAt ℝ (fun y : Vec 4 => (euclInner y y + ρ ^ 2) ^ 2) x :=
      ((bpstDenom_contDiff ρ).pow 2).contDiffAt.differentiableAt (by simp)
    have hpden2 : pderiv μ (fun y : Vec 4 => (euclInner y y + ρ ^ 2) ^ 2) x = 4 * D * x μ := by
      have hsq : (fun y : Vec 4 => (euclInner y y + ρ ^ 2) ^ 2) =
          fun y => (euclInner y y + ρ ^ 2) * (euclInner y y + ρ ^ 2) := by
        funext y; ring
      rw [hsq, pderiv_mul μ hden_d hden_d, pderiv_bpstDenom]
      rw [← hDdef]; ring
    rw [pderiv_div μ (differentiableAt_const _) hden2_d (pow_ne_zero 2 hDne), pderiv_const, hpden2]
    rw [← hDdef]
    field_simp [hDne]
    ring
  have hbrF : (∑ μ : Fin 4,
      su2.bracket (bpstConnection ρ x μ) (ymCurvature su2 (bpstConnection ρ) x μ ν) a) =
      -(16 * ρ ^ 2 / D ^ 3) * ∑ α : Fin 4, thooftEta a α ν * x α := by
    have hterm : ∀ μ : Fin 4,
        su2.bracket (bpstConnection ρ x μ) (ymCurvature su2 (bpstConnection ρ) x μ ν) a =
        (-8 * ρ ^ 2 / D ^ 3) * ∑ α : Fin 4,
          x α * su2.bracket (fun b => thooftEta b μ α) (fun c => thooftEta c μ ν) a := by
      intro μ
      have hA_eq : bpstConnection ρ x μ =
          (2 / D) • ∑ α : Fin 4, x α • (fun b : Fin 3 => thooftEta b μ α) := by
        funext b
        simp only [bpstConnection, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
        rw [← hDdef, div_eq_mul_inv, mul_comm _ D⁻¹, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by ring
      have hF_eq : ymCurvature su2 (bpstConnection ρ) x μ ν =
          (-4 * ρ ^ 2 / D ^ 2) • (fun c : Fin 3 => thooftEta c μ ν) := by
        funext c
        rw [bpst_curvature hρ x μ ν c, ← hDdef]
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hA_eq, hF_eq, su2.bracket_smul_left, su2.bracket_smul_right, su2.bracket_sum_left]
      simp_rw [su2.bracket_smul_left]
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      field_simp [hDne]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ α : Fin 4,
        (∑ μ : Fin 4, x α * su2.bracket (fun b => thooftEta b μ α) (fun c => thooftEta c μ ν) a) =
        2 * (thooftEta a α ν * x α) := fun α => by
      rw [← Finset.mul_sum, thooftEta_ym_contract]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
    ring
  rw [Finset.sum_add_distrib, hbrF]
  simp_rw [hpF]
  have h1 : (∑ μ : Fin 4, 16 * ρ ^ 2 * thooftEta a μ ν * x μ / D ^ 3) =
      (16 * ρ ^ 2 / D ^ 3) * ∑ μ : Fin 4, thooftEta a μ ν * x μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => by ring
  rw [h1]
  ring

theorem bpst_action_density {ρ : ℝ} (hρ : 0 < ρ) (x : Vec 4) :
    ymActionDensity su2 (bpstConnection ρ) x =
      48 * ρ ^ 4 / (euclInner x x + ρ ^ 2) ^ 4 := by
  have hDne : euclInner x x + ρ ^ 2 ≠ 0 := (bpstDenom_pos hρ x).ne'
  dsimp only [ymActionDensity]
  have hpt : ∀ (μ ν : Fin 4),
      euclInner (ymCurvature su2 (bpstConnection ρ) x μ ν)
        (ymCurvature su2 (bpstConnection ρ) x μ ν) =
        (16 * ρ ^ 4 / (euclInner x x + ρ ^ 2) ^ 4) * ∑ a : Fin 3, (thooftEta a μ ν) ^ 2 := by
    intro μ ν
    change (∑ a : Fin 3, ymCurvature su2 (bpstConnection ρ) x μ ν a *
        ymCurvature su2 (bpstConnection ρ) x μ ν a) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [bpst_curvature hρ x μ ν a]
    field_simp [hDne]
    ring
  simp_rw [hpt, ← Finset.mul_sum, thooftEta_sum_sq]
  ring

theorem bpst_topo_density {ρ : ℝ} (hρ : 0 < ρ) (x : Vec 4) :
    ymTopoDensity su2 (bpstConnection ρ) x =
      48 * ρ ^ 4 / (euclInner x x + ρ ^ 2) ^ 4 := by
  have hEq : ymActionDensity su2 (bpstConnection ρ) x = ymTopoDensity su2 (bpstConnection ρ) x :=
    (bogomolnyi_eq_selfDual_iff su2 (bpstConnection ρ) x).mpr (bpst_self_dual hρ x)
  rw [← hEq, bpst_action_density hρ x]

end BPSTInstanton

section BPSTIntegral

private def fin4EquivProd2 : Vec 4 ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) where
  toFun x := ((x 3, x 2), (x 1, x 0))
  invFun p := ![p.2.2, p.2.1, p.1.2, p.1.1]
  left_inv x := by
    funext i; fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl
  measurable_toFun :=
    ((measurable_pi_apply 3).prodMk (measurable_pi_apply 2)).prodMk
      ((measurable_pi_apply 1).prodMk (measurable_pi_apply 0))
  measurable_invFun := by
    rw [measurable_pi_iff]
    intro i
    fin_cases i
    · exact measurable_snd.comp measurable_snd
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_fst
    · exact measurable_fst.comp measurable_fst

private lemma volume_preserving_fin4EquivProd2_symm :
    MeasurePreserving fin4EquivProd2.symm volume volume := by
  refine ⟨fin4EquivProd2.symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
  rw [fin4EquivProd2.symm.map_apply]
  have hpre : fin4EquivProd2.symm ⁻¹' (Set.univ.pi s) = (s 3 ×ˢ s 2) ×ˢ (s 1 ×ˢ s 0) := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    change (∀ i : Fin 4, ![d, c, b, a] i ∈ s i) ↔ (a ∈ s 3 ∧ b ∈ s 2) ∧ c ∈ s 1 ∧ d ∈ s 0
    constructor
    · intro h
      exact ⟨⟨h 3, h 2⟩, h 1, h 0⟩
    · rintro ⟨⟨h3, h2⟩, h1, h0⟩ i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
  rw [hpre]
  simp only [Measure.volume_eq_prod, Measure.prod_prod, Fin.prod_univ_four]
  ac_rfl

private lemma lintegral_even_eq_two_mul_Ioi (f : ℝ → ℝ≥0∞) (heven : ∀ x, f (-x) = f x) :
    (∫⁻ x : ℝ, f x) = 2 * ∫⁻ x in Set.Ioi (0 : ℝ), f x := by
  have huniv : Set.Iio (0 : ℝ) ∪ Set.Ici (0 : ℝ) = Set.univ := Set.Iio_union_Ici
  rw [← setLIntegral_univ, ← huniv,
    lintegral_union measurableSet_Ici (Set.Iio_disjoint_Ici le_rfl)]
  have hIci : (∫⁻ x in Set.Ici (0 : ℝ), f x) = ∫⁻ x in Set.Ioi (0 : ℝ), f x :=
    setLIntegral_congr Ioi_ae_eq_Ici.symm
  have hIio : (∫⁻ x in Set.Iio (0 : ℝ), f x) = ∫⁻ x in Set.Ioi (0 : ℝ), f x := by
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext x; simp
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding f (Set.Ioi (0 : ℝ))
    change ∫⁻ x in (fun x : ℝ => -x) ⁻¹' Set.Ioi (0 : ℝ), f (-x) =
      ∫⁻ x in Set.Ioi (0 : ℝ), f x at hmp
    simpa only [hpre, heven] using hmp
  rw [hIci, hIio, two_mul]

private lemma tendsto_x_div_sq_add_pow {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun x : ℝ => x / (x ^ 2 + c) ^ (k + 1)) atTop (𝓝 0) := by
  have hbound : ∀ᶠ x : ℝ in atTop,
      ‖x / (x ^ 2 + c) ^ (k + 1)‖ ≤ x⁻¹ / c ^ k := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hpos : 0 < x ^ 2 + c := add_pos_of_nonneg_of_pos (sq_nonneg x) hc
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hx (pow_pos hpos _))]
    have hpow : x ^ 2 * c ^ k ≤ (x ^ 2 + c) ^ (k + 1) := by
      rw [pow_succ' (x ^ 2 + c) k]
      have h1 : x ^ 2 ≤ x ^ 2 + c := by linarith
      have h2 : c ^ k ≤ (x ^ 2 + c) ^ k :=
        pow_le_pow_left₀ hc.le (by nlinarith [sq_nonneg x]) k
      exact mul_le_mul h1 h2 (pow_nonneg hc.le k) hpos.le
    have hstep : x / (x ^ 2 + c) ^ (k + 1) ≤ x / (x ^ 2 * c ^ k) :=
      div_le_div_of_nonneg_left hx.le (mul_pos (sq_pos_of_pos hx) (pow_pos hc k)) hpow
    calc x / (x ^ 2 + c) ^ (k + 1) ≤ x / (x ^ 2 * c ^ k) := hstep
      _ = x⁻¹ / c ^ k := by field_simp [hx.ne', (pow_pos hc k).ne']
  have hzero : Tendsto (fun x : ℝ => x⁻¹ / c ^ k) atTop (𝓝 0) := by
    simpa [zero_div] using tendsto_inv_atTop_zero.div_const (c ^ k)
  exact squeeze_zero_norm' hbound hzero

private lemma tendsto_x_div_sqrt_sq_add {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => x / Real.sqrt (x ^ 2 + c)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => (Real.sqrt (1 + c * (x ^ 2)⁻¹))⁻¹) atTop (𝓝 1) := by
    have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hinv : Tendsto (fun x : ℝ => (x ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsq
    have hmul : Tendsto (fun x : ℝ => 1 + c * (x ^ 2)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hinv.const_mul c)
    have hrt : Tendsto (fun x : ℝ => Real.sqrt (1 + c * (x ^ 2)⁻¹)) atTop (𝓝 1) := by
      have h := (Real.continuous_sqrt.tendsto 1).comp hmul
      rw [Real.sqrt_one] at h
      exact h
    simpa using hrt.inv₀ one_ne_zero
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hfac : x ^ 2 + c = x ^ 2 * (1 + c * (x ^ 2)⁻¹) := by
    field_simp [hx.ne']
  rw [hfac, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  have hrtpos : Real.sqrt (1 + c * (x ^ 2)⁻¹) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hx.ne', hrtpos]

private lemma tendsto_x_div_pow_sqrt_sq_add {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun x : ℝ => x / ((x ^ 2 + c) ^ (k + 1) * Real.sqrt (x ^ 2 + c))) atTop (𝓝 0) := by
  have h1 := tendsto_x_div_sqrt_sq_add hc
  have hpow : Tendsto (fun x : ℝ => ((x ^ 2 + c) ^ (k + 1))⁻¹) atTop (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hadd : Tendsto (fun x : ℝ => x ^ 2 + c) atTop atTop :=
      tendsto_atTop_add_const_right atTop c hsq
    have hp : Tendsto (fun x : ℝ => (x ^ 2 + c) ^ (k + 1)) atTop atTop :=
      (tendsto_pow_atTop (Nat.succ_ne_zero k)).comp hadd
    exact tendsto_inv_atTop_zero.comp hp
  have hprod : Tendsto
      (fun x : ℝ => (x / Real.sqrt (x ^ 2 + c)) * ((x ^ 2 + c) ^ (k + 1))⁻¹)
      atTop (𝓝 (1 * 0)) := h1.mul hpow
  rw [mul_zero] at hprod
  exact hprod.congr fun x => by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc, mul_comm (Real.sqrt (x ^ 2 + c))⁻¹]

private lemma integrable_and_integral_Ioi_inv_sq_add {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => 1 / (x ^ 2 + c)) (Set.Ioi 0) ∧
    (∫ x in Set.Ioi (0 : ℝ), 1 / (x ^ 2 + c)) = Real.pi / (2 * Real.sqrt c) := by
  set a := Real.sqrt c with hadef
  have ha : 0 < a := Real.sqrt_pos.mpr hc
  have ha2 : a ^ 2 = c := Real.sq_sqrt hc.le
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => (1 / a) * Real.arctan (t / a)) (1 / (x ^ 2 + c)) x := by
    intro x _
    have hdiv : HasDerivAt (fun t : ℝ => t / a) (1 / a) x := (hasDerivAt_id' x).div_const a
    have hat : HasDerivAt (fun t : ℝ => Real.arctan (t / a))
        ((1 / (1 + (x / a) ^ 2)) * (1 / a)) x := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_arctan (x / a)).comp x hdiv
    have hmul := hat.const_mul (1 / a)
    convert hmul using 1
    have hpos : 0 < x ^ 2 + c := add_pos_of_nonneg_of_pos (sq_nonneg x) hc
    rw [← ha2] at hpos ⊢
    field_simp [ha.ne', hpos.ne']
    ring
  have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ 1 / (x ^ 2 + c) := fun x _ => by
    have hpos : 0 < x ^ 2 + c := add_pos_of_nonneg_of_pos (sq_nonneg x) hc
    positivity
  have htend : Tendsto (fun t : ℝ => (1 / a) * Real.arctan (t / a)) atTop
      (𝓝 ((1 / a) * (Real.pi / 2))) := by
    have hdiv : Tendsto (fun t : ℝ => t / a) atTop atTop :=
      Filter.Tendsto.atTop_div_const ha tendsto_id
    have hat : Tendsto (fun t : ℝ => Real.arctan (t / a)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv
    exact hat.const_mul (1 / a)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]
  simp only [zero_div, Real.arctan_zero, mul_zero, sub_zero]
  ring

private lemma integrable_and_integral_Ioi_inv_sq_add_succ {c : ℝ} (hc : 0 < c) (k : ℕ)
    (hInt : IntegrableOn (fun x : ℝ => 1 / (x ^ 2 + c) ^ (k + 1)) (Set.Ioi 0)) :
    IntegrableOn (fun x : ℝ => 1 / (x ^ 2 + c) ^ (k + 2)) (Set.Ioi 0) ∧
    (∫ x in Set.Ioi (0 : ℝ), 1 / (x ^ 2 + c) ^ (k + 2)) =
      (((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1) * c))) *
        (∫ x in Set.Ioi (0 : ℝ), 1 / (x ^ 2 + c) ^ (k + 1)) := by
  have hInt_next : IntegrableOn (fun x : ℝ => 1 / (x ^ 2 + c) ^ (k + 2)) (Set.Ioi 0) := by
    have hcont : Continuous (fun x : ℝ => 1 / (x ^ 2 + c) ^ (k + 2)) :=
      continuous_const.div ((continuous_pow 2 |>.add continuous_const).pow (k + 2))
        (fun x => pow_ne_zero _ (add_pos_of_nonneg_of_pos (sq_nonneg x) hc).ne')
    refine (hInt.const_mul (1 / c)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with x
    have hpos : 0 < x ^ 2 + c := add_pos_of_nonneg_of_pos (sq_nonneg x) hc
    rw [Real.norm_eq_abs, abs_of_pos (div_pos one_pos (pow_pos hpos _))]
    have hle : c * (x ^ 2 + c) ^ (k + 1) ≤ (x ^ 2 + c) ^ (k + 2) := by
      rw [pow_succ' (x ^ 2 + c) (k + 1)]
      exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg x]) (pow_nonneg hpos.le _)
    calc 1 / (x ^ 2 + c) ^ (k + 2) ≤ 1 / (c * (x ^ 2 + c) ^ (k + 1)) :=
          div_le_div_of_nonneg_left zero_le_one (mul_pos hc (pow_pos hpos _)) hle
      _ = (1 / c) * (1 / (x ^ 2 + c) ^ (k + 1)) := by
          rw [one_div_mul_one_div]
  refine ⟨hInt_next, ?_⟩
  set C : ℝ := 2 * ((k : ℝ) + 1) * c
  have hC : 0 < C := by positivity
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => t / (C * (t ^ 2 + c) ^ (k + 1)))
        (1 / (x ^ 2 + c) ^ (k + 2) -
          ((2 * (k : ℝ) + 1) / C) * (1 / (x ^ 2 + c) ^ (k + 1))) x := by
    intro x _
    have hpos : 0 < x ^ 2 + c := add_pos_of_nonneg_of_pos (sq_nonneg x) hc
    have hpoly : HasDerivAt (fun t : ℝ => t ^ 2 + c) (2 * x) x := by
      have h := (hasDerivAt_pow 2 x).fun_add (hasDerivAt_const x c)
      simpa using h
    have hpow : HasDerivAt (fun t : ℝ => (t ^ 2 + c) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (x ^ 2 + c) ^ k * (2 * x)) x :=
      hpoly.pow (k + 1)
    have hden : HasDerivAt (fun t : ℝ => C * (t ^ 2 + c) ^ (k + 1))
        (C * (((k + 1 : ℕ) : ℝ) * (x ^ 2 + c) ^ k * (2 * x))) x :=
      hpow.const_mul C
    have hq := (hasDerivAt_id' x).fun_div hden (mul_ne_zero hC.ne' (pow_ne_zero _ hpos.ne'))
    convert hq using 1
    push_cast
    have hpow_succ : (x ^ 2 + c) ^ (k + 1) = (x ^ 2 + c) ^ k * (x ^ 2 + c) := pow_succ _ k
    have hpow_succ2 : (x ^ 2 + c) ^ (k + 2) = (x ^ 2 + c) ^ k * (x ^ 2 + c) ^ 2 := by
      rw [pow_add]
    have hpowk_ne : (x ^ 2 + c) ^ k ≠ 0 := pow_ne_zero k hpos.ne'
    rw [hpow_succ, hpow_succ2]
    field_simp [hC.ne', hpos.ne', hpowk_ne]
    simp only [C]
    ring
  have hInt_diff : IntegrableOn
      (fun x : ℝ => 1 / (x ^ 2 + c) ^ (k + 2) -
        ((2 * (k : ℝ) + 1) / C) * (1 / (x ^ 2 + c) ^ (k + 1))) (Set.Ioi 0) :=
    hInt_next.sub (hInt.const_mul _)
  have htend : Tendsto (fun t : ℝ => t / (C * (t ^ 2 + c) ^ (k + 1))) atTop (𝓝 0) := by
    have h := (tendsto_x_div_sq_add_pow hc k).const_mul (1 / C)
    rw [mul_zero] at h
    exact h.congr fun t => by
      have hpos : 0 < t ^ 2 + c := add_pos_of_nonneg_of_pos (sq_nonneg t) hc
      field_simp [hC.ne', (pow_pos hpos _).ne']
  have hzero := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hInt_diff htend
  simp only [zero_div, sub_zero] at hzero
  rw [integral_sub hInt_next (hInt.const_mul _), integral_const_mul] at hzero
  linarith

private lemma integrable_and_integral_Ioi_inv_sqrt_base {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => 1 / ((x ^ 2 + c) * Real.sqrt (x ^ 2 + c))) (Set.Ioi 0) ∧
    (∫ x in Set.Ioi (0 : ℝ), 1 / ((x ^ 2 + c) * Real.sqrt (x ^ 2 + c))) = 1 / c := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => t / (c * Real.sqrt (t ^ 2 + c)))
        (1 / ((x ^ 2 + c) * Real.sqrt (x ^ 2 + c))) x := by
    intro x _
    have hpos : 0 < x ^ 2 + c := add_pos_of_nonneg_of_pos (sq_nonneg x) hc
    have hrtpos : 0 < Real.sqrt (x ^ 2 + c) := Real.sqrt_pos.mpr hpos
    have hpoly : HasDerivAt (fun t : ℝ => t ^ 2 + c) (2 * x) x := by
      have h := (hasDerivAt_pow 2 x).fun_add (hasDerivAt_const x c)
      simpa using h
    have hrt : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + c))
        ((1 / (2 * Real.sqrt (x ^ 2 + c))) * (2 * x)) x := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_sqrt hpos.ne').comp x hpoly
    have hden := hrt.const_mul c
    have hq := (hasDerivAt_id' x).fun_div hden (mul_ne_zero hc.ne' hrtpos.ne')
    convert hq using 1
    have hsq : Real.sqrt (x ^ 2 + c) ^ 2 = x ^ 2 + c := Real.sq_sqrt hpos.le
    field_simp [hc.ne', hpos.ne', hrtpos.ne']
    nlinarith [hsq]
  have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ 1 / ((x ^ 2 + c) * Real.sqrt (x ^ 2 + c)) := by
    intro x _
    have hpos : 0 < x ^ 2 + c := add_pos_of_nonneg_of_pos (sq_nonneg x) hc
    positivity
  have htend : Tendsto (fun t : ℝ => t / (c * Real.sqrt (t ^ 2 + c))) atTop (𝓝 (1 / c)) := by
    have h := (tendsto_x_div_sqrt_sq_add hc).const_mul (1 / c)
    rw [mul_one] at h
    exact h.congr fun t => by
      have hpos : 0 < t ^ 2 + c := add_pos_of_nonneg_of_pos (sq_nonneg t) hc
      field_simp [hc.ne', (Real.sqrt_pos.mpr hpos).ne']
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]
  simp

private lemma integrable_and_integral_Ioi_inv_sqrt_succ {c : ℝ} (hc : 0 < c) (k : ℕ)
    (hInt : IntegrableOn (fun x : ℝ => 1 / ((x ^ 2 + c) ^ (k + 1) * Real.sqrt (x ^ 2 + c)))
      (Set.Ioi 0)) :
    IntegrableOn (fun x : ℝ => 1 / ((x ^ 2 + c) ^ (k + 2) * Real.sqrt (x ^ 2 + c))) (Set.Ioi 0) ∧
    (∫ x in Set.Ioi (0 : ℝ), 1 / ((x ^ 2 + c) ^ (k + 2) * Real.sqrt (x ^ 2 + c))) =
      ((2 * ((k : ℝ) + 1)) / ((2 * (k : ℝ) + 3) * c)) *
        (∫ x in Set.Ioi (0 : ℝ), 1 / ((x ^ 2 + c) ^ (k + 1) * Real.sqrt (x ^ 2 + c))) := by
  have hInt_next : IntegrableOn
      (fun x : ℝ => 1 / ((x ^ 2 + c) ^ (k + 2) * Real.sqrt (x ^ 2 + c))) (Set.Ioi 0) := by
    have hcont : Continuous
        (fun x : ℝ => 1 / ((x ^ 2 + c) ^ (k + 2) * Real.sqrt (x ^ 2 + c))) :=
      continuous_const.div
        (((continuous_pow 2 |>.add continuous_const).pow (k + 2)).mul
          (Real.continuous_sqrt.comp (continuous_pow 2 |>.add continuous_const)))
        (fun x => mul_ne_zero (pow_ne_zero _ (add_pos_of_nonneg_of_pos (sq_nonneg x) hc).ne')
          (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg x) hc)).ne')
    refine (hInt.const_mul (1 / c)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with x
    have hpos : 0 < x ^ 2 + c := add_pos_of_nonneg_of_pos (sq_nonneg x) hc
    have hrtpos : 0 < Real.sqrt (x ^ 2 + c) := Real.sqrt_pos.mpr hpos
    rw [Real.norm_eq_abs, abs_of_pos (div_pos one_pos (mul_pos (pow_pos hpos _) hrtpos))]
    have hle : c * ((x ^ 2 + c) ^ (k + 1) * Real.sqrt (x ^ 2 + c)) ≤
        (x ^ 2 + c) ^ (k + 2) * Real.sqrt (x ^ 2 + c) := by
      have h1 : c * (x ^ 2 + c) ^ (k + 1) ≤ (x ^ 2 + c) ^ (k + 2) := by
        rw [pow_succ' (x ^ 2 + c) (k + 1)]
        exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg x]) (pow_nonneg hpos.le _)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1 hrtpos.le
    calc 1 / ((x ^ 2 + c) ^ (k + 2) * Real.sqrt (x ^ 2 + c))
        ≤ 1 / (c * ((x ^ 2 + c) ^ (k + 1) * Real.sqrt (x ^ 2 + c))) :=
          div_le_div_of_nonneg_left zero_le_one (mul_pos hc (mul_pos (pow_pos hpos _) hrtpos)) hle
      _ = (1 / c) * (1 / ((x ^ 2 + c) ^ (k + 1) * Real.sqrt (x ^ 2 + c))) := by
          rw [one_div_mul_one_div]
  refine ⟨hInt_next, ?_⟩
  set C : ℝ := (2 * (k : ℝ) + 3) * c
  have hC : 0 < C := by positivity
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => t / (C * ((t ^ 2 + c) ^ (k + 1) * Real.sqrt (t ^ 2 + c))))
        (1 / ((x ^ 2 + c) ^ (k + 2) * Real.sqrt (x ^ 2 + c)) -
          ((2 * ((k : ℝ) + 1)) / C) *
            (1 / ((x ^ 2 + c) ^ (k + 1) * Real.sqrt (x ^ 2 + c)))) x := by
    intro x _
    have hpos : 0 < x ^ 2 + c := add_pos_of_nonneg_of_pos (sq_nonneg x) hc
    have hrtpos : 0 < Real.sqrt (x ^ 2 + c) := Real.sqrt_pos.mpr hpos
    have hpoly : HasDerivAt (fun t : ℝ => t ^ 2 + c) (2 * x) x := by
      have h := (hasDerivAt_pow 2 x).fun_add (hasDerivAt_const x c)
      simpa using h
    have hpow : HasDerivAt (fun t : ℝ => (t ^ 2 + c) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (x ^ 2 + c) ^ k * (2 * x)) x :=
      hpoly.pow (k + 1)
    have hrt : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + c))
        ((1 / (2 * Real.sqrt (x ^ 2 + c))) * (2 * x)) x := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_sqrt hpos.ne').comp x hpoly
    have hprod := hpow.fun_mul hrt
    have hden := hprod.const_mul C
    have hq := (hasDerivAt_id' x).fun_div hden
      (mul_ne_zero hC.ne' (mul_ne_zero (pow_ne_zero _ hpos.ne') hrtpos.ne'))
    convert hq using 1
    push_cast
    have hsq : Real.sqrt (x ^ 2 + c) ^ 2 = x ^ 2 + c := Real.sq_sqrt hpos.le
    have hpow_succ : (x ^ 2 + c) ^ (k + 1) = (x ^ 2 + c) ^ k * (x ^ 2 + c) := pow_succ _ k
    have hpow_succ2 : (x ^ 2 + c) ^ (k + 2) = (x ^ 2 + c) ^ k * (x ^ 2 + c) ^ 2 := by
      rw [pow_add]
    have hpowk_ne : (x ^ 2 + c) ^ k ≠ 0 := pow_ne_zero k hpos.ne'
    rw [hpow_succ, hpow_succ2]
    field_simp [hC.ne', hpos.ne', hrtpos.ne', hpowk_ne]
    rw [hsq]
    simp only [C]
    ring
  have hInt_diff : IntegrableOn
      (fun x : ℝ => 1 / ((x ^ 2 + c) ^ (k + 2) * Real.sqrt (x ^ 2 + c)) -
        ((2 * ((k : ℝ) + 1)) / C) *
          (1 / ((x ^ 2 + c) ^ (k + 1) * Real.sqrt (x ^ 2 + c)))) (Set.Ioi 0) :=
    hInt_next.sub (hInt.const_mul _)
  have htend : Tendsto
      (fun t : ℝ => t / (C * ((t ^ 2 + c) ^ (k + 1) * Real.sqrt (t ^ 2 + c)))) atTop (𝓝 0) := by
    have h := (tendsto_x_div_pow_sqrt_sq_add hc k).const_mul (1 / C)
    rw [mul_zero] at h
    exact h.congr fun t => by
      have hpos : 0 < t ^ 2 + c := add_pos_of_nonneg_of_pos (sq_nonneg t) hc
      field_simp [hC.ne', (pow_pos hpos _).ne', (Real.sqrt_pos.mpr hpos).ne']
  have hzero := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hInt_diff htend
  simp only [zero_div, sub_zero] at hzero
  rw [integral_sub hInt_next (hInt.const_mul _), integral_const_mul] at hzero
  linarith

private lemma lintegral_inv_sq_add_pow3 {c : ℝ} (hc : 0 < c) :
    (∫⁻ x : ℝ, ENNReal.ofReal (1 / (x ^ 2 + c) ^ 3)) =
      ENNReal.ofReal (3 * Real.pi / (8 * c ^ 2 * Real.sqrt c)) := by
  have ⟨h1i, h1v⟩ := integrable_and_integral_Ioi_inv_sq_add hc
  have h1i' : IntegrableOn (fun x : ℝ => 1 / (x ^ 2 + c) ^ 1) (Set.Ioi 0) := by
    simpa only [pow_one] using h1i
  have ⟨h2i, h2v⟩ := integrable_and_integral_Ioi_inv_sq_add_succ hc 0 h1i'
  have ⟨h3i, h3v⟩ := integrable_and_integral_Ioi_inv_sq_add_succ hc 1 h2i
  simp only [zero_add, pow_one, Nat.cast_zero, Nat.cast_one] at h2v h3v
  rw [lintegral_even_eq_two_mul_Ioi _ (fun x => by simp)]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun x : ℝ => 1 / (x ^ 2 + c) ^ 3 :=
    Eventually.of_forall fun x => by
      have hpos : 0 < x ^ 2 + c := add_pos_of_nonneg_of_pos (sq_nonneg x) hc
      positivity
  rw [← ofReal_integral_eq_lintegral_ofReal h3i hnn, h3v, h2v, h1v]
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  field_simp [hc.ne', (Real.sqrt_pos.mpr hc).ne']
  ring

private lemma lintegral_inv_sq_add_pow4 {c : ℝ} (hc : 0 < c) :
    (∫⁻ x : ℝ, ENNReal.ofReal (1 / (x ^ 2 + c) ^ 4)) =
      ENNReal.ofReal (5 * Real.pi / (16 * c ^ 3 * Real.sqrt c)) := by
  have ⟨h1i, h1v⟩ := integrable_and_integral_Ioi_inv_sq_add hc
  have h1i' : IntegrableOn (fun x : ℝ => 1 / (x ^ 2 + c) ^ 1) (Set.Ioi 0) := by
    simpa only [pow_one] using h1i
  have ⟨h2i, h2v⟩ := integrable_and_integral_Ioi_inv_sq_add_succ hc 0 h1i'
  have ⟨h3i, h3v⟩ := integrable_and_integral_Ioi_inv_sq_add_succ hc 1 h2i
  have ⟨h4i, h4v⟩ := integrable_and_integral_Ioi_inv_sq_add_succ hc 2 h3i
  simp only [zero_add, pow_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h2v h3v h4v
  rw [lintegral_even_eq_two_mul_Ioi _ (fun x => by simp)]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun x : ℝ => 1 / (x ^ 2 + c) ^ 4 :=
    Eventually.of_forall fun x => by
      have hpos : 0 < x ^ 2 + c := add_pos_of_nonneg_of_pos (sq_nonneg x) hc
      positivity
  rw [← ofReal_integral_eq_lintegral_ofReal h4i hnn, h4v, h3v, h2v, h1v]
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  field_simp [hc.ne', (Real.sqrt_pos.mpr hc).ne']
  ring

private lemma lintegral_inv_sq_add_pow2_sqrt {c : ℝ} (hc : 0 < c) :
    (∫⁻ x : ℝ, ENNReal.ofReal (1 / ((x ^ 2 + c) ^ 2 * Real.sqrt (x ^ 2 + c)))) =
      ENNReal.ofReal (4 / (3 * c ^ 2)) := by
  have ⟨h0i, h0v⟩ := integrable_and_integral_Ioi_inv_sqrt_base hc
  have h0i' : IntegrableOn
      (fun x : ℝ => 1 / ((x ^ 2 + c) ^ 1 * Real.sqrt (x ^ 2 + c))) (Set.Ioi 0) := by
    simpa only [pow_one] using h0i
  have ⟨h1i, h1v⟩ := integrable_and_integral_Ioi_inv_sqrt_succ hc 0 h0i'
  simp only [zero_add, pow_one, Nat.cast_zero] at h1v
  rw [lintegral_even_eq_two_mul_Ioi _ (fun x => by simp)]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun x : ℝ => 1 / ((x ^ 2 + c) ^ 2 * Real.sqrt (x ^ 2 + c)) :=
    Eventually.of_forall fun x => by
      have hpos : 0 < x ^ 2 + c := add_pos_of_nonneg_of_pos (sq_nonneg x) hc
      positivity
  rw [← ofReal_integral_eq_lintegral_ofReal h1i hnn, h1v, h0v]
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  field_simp [hc.ne']
  ring

private lemma lintegral_inv_sq_add_pow3_sqrt {c : ℝ} (hc : 0 < c) :
    (∫⁻ x : ℝ, ENNReal.ofReal (1 / ((x ^ 2 + c) ^ 3 * Real.sqrt (x ^ 2 + c)))) =
      ENNReal.ofReal (16 / (15 * c ^ 3)) := by
  have ⟨h0i, h0v⟩ := integrable_and_integral_Ioi_inv_sqrt_base hc
  have h0i' : IntegrableOn
      (fun x : ℝ => 1 / ((x ^ 2 + c) ^ 1 * Real.sqrt (x ^ 2 + c))) (Set.Ioi 0) := by
    simpa only [pow_one] using h0i
  have ⟨h1i, h1v⟩ := integrable_and_integral_Ioi_inv_sqrt_succ hc 0 h0i'
  have ⟨h2i, h2v⟩ := integrable_and_integral_Ioi_inv_sqrt_succ hc 1 h1i
  simp only [zero_add, pow_one, Nat.cast_zero, Nat.cast_one] at h1v h2v
  rw [lintegral_even_eq_two_mul_Ioi _ (fun x => by simp)]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun x : ℝ => 1 / ((x ^ 2 + c) ^ 3 * Real.sqrt (x ^ 2 + c)) :=
    Eventually.of_forall fun x => by
      have hpos : 0 < x ^ 2 + c := add_pos_of_nonneg_of_pos (sq_nonneg x) hc
      positivity
  rw [← ofReal_integral_eq_lintegral_ofReal h2i hnn, h2v, h1v, h0v]
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  field_simp [hc.ne']
  ring

private lemma lintegral_bpst_action_density {ρ : ℝ} (hρ : 0 < ρ) :
    (∫⁻ x : Vec 4, ENNReal.ofReal (ymActionDensity su2 (bpstConnection ρ) x)) =
      ENNReal.ofReal (8 * Real.pi ^ 2) := by
  have heq : (fun x : Vec 4 => ENNReal.ofReal (ymActionDensity su2 (bpstConnection ρ) x)) =
      fun x : Vec 4 => ENNReal.ofReal (48 * ρ ^ 4) *
        ENNReal.ofReal (1 / (euclInner x x + ρ ^ 2) ^ 4) := by
    funext x
    rw [bpst_action_density hρ x, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 48 * ρ ^ 4)]
    congr 1; ring
  have hmeas_base : Measurable (fun x : Vec 4 => ENNReal.ofReal (1 / (euclInner x x + ρ ^ 2) ^ 4)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.div ((bpstDenom_contDiff ρ).continuous.measurable.pow_const 4))
  rw [heq, lintegral_const_mul _ hmeas_base]
  rw [← volume_preserving_fin4EquivProd2_symm.lintegral_comp_emb
    fin4EquivProd2.symm.measurableEmbedding]
  have hcomp : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      euclInner (fin4EquivProd2.symm p) (fin4EquivProd2.symm p) + ρ ^ 2 =
        p.2.2 ^ 2 + (p.2.1 ^ 2 + (p.1.2 ^ 2 + (p.1.1 ^ 2 + ρ ^ 2))) := by
    rintro ⟨⟨x3, x2⟩, ⟨x1, x0⟩⟩
    have hs : fin4EquivProd2.symm ((x3, x2), (x1, x0)) = ![x0, x1, x2, x3] := rfl
    rw [hs]
    simp only [euclInner, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  simp_rw [hcomp]
  have hmeas_prod : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ENNReal.ofReal (1 / (p.2.2 ^ 2 + (p.2.1 ^ 2 + (p.1.2 ^ 2 + (p.1.1 ^ 2 + ρ ^ 2)))) ^ 4)) := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.div (Measurable.pow_const ?_ 4))
    have mx0 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.2) := measurable_snd.comp measurable_snd
    have mx1 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.1) := measurable_fst.comp measurable_snd
    have mx2 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.2) := measurable_snd.comp measurable_fst
    have mx3 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1) := measurable_fst.comp measurable_fst
    exact (mx0.pow_const 2).add ((mx1.pow_const 2).add ((mx2.pow_const 2).add
      ((mx3.pow_const 2).add measurable_const)))
  rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_prod.aemeasurable]

  have hstep12 : ∀ p1 : ℝ × ℝ,
      (∫⁻ p2 : ℝ × ℝ,
        ENNReal.ofReal (1 / (p2.2 ^ 2 + (p2.1 ^ 2 + (p1.2 ^ 2 + (p1.1 ^ 2 + ρ ^ 2)))) ^ 4)) =
      ENNReal.ofReal (Real.pi / 3) *
        ENNReal.ofReal (1 / (p1.2 ^ 2 + (p1.1 ^ 2 + ρ ^ 2)) ^ 3) := by
    intro p1
    set d := p1.2 ^ 2 + (p1.1 ^ 2 + ρ ^ 2)
    have hd : 0 < d := by positivity
    have hm2 : Measurable (fun p2 : ℝ × ℝ =>
        ENNReal.ofReal (1 / (p2.2 ^ 2 + (p2.1 ^ 2 + d)) ^ 4)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.div
        (((measurable_snd.pow_const 2).add ((measurable_fst.pow_const 2).add measurable_const)).pow_const 4))
    rw [Measure.volume_eq_prod, lintegral_prod _ hm2.aemeasurable]
    have hx0 : ∀ x1 : ℝ,
        (∫⁻ x0 : ℝ, ENNReal.ofReal (1 / (x0 ^ 2 + (x1 ^ 2 + d)) ^ 4)) =
        ENNReal.ofReal (5 * Real.pi / 16) *
          ENNReal.ofReal (1 / ((x1 ^ 2 + d) ^ 3 * Real.sqrt (x1 ^ 2 + d))) := by
      intro x1
      have hc : 0 < x1 ^ 2 + d := add_pos_of_nonneg_of_pos (sq_nonneg x1) hd
      rw [lintegral_inv_sq_add_pow4 hc,
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 5 * Real.pi / 16)]
      congr 1
      field_simp [hc.ne', (Real.sqrt_pos.mpr hc).ne']
    simp_rw [hx0]
    have hm1 : Measurable (fun x1 : ℝ =>
        ENNReal.ofReal (1 / ((x1 ^ 2 + d) ^ 3 * Real.sqrt (x1 ^ 2 + d)))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.div
        (((measurable_id.pow_const 2).add measurable_const |>.pow_const 3).mul
          (Real.continuous_sqrt.measurable.comp ((measurable_id.pow_const 2).add measurable_const))))
    rw [lintegral_const_mul _ hm1, lintegral_inv_sq_add_pow3_sqrt hd,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 5 * Real.pi / 16),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Real.pi / 3)]
    congr 1
    field_simp [hd.ne']
    ring
  simp_rw [hstep12]
  have hm_outer : Measurable (fun p1 : ℝ × ℝ =>
      ENNReal.ofReal (1 / (p1.2 ^ 2 + (p1.1 ^ 2 + ρ ^ 2)) ^ 3)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.div
      (((measurable_snd.pow_const 2).add ((measurable_fst.pow_const 2).add measurable_const)).pow_const 3))
  rw [lintegral_const_mul _ hm_outer, Measure.volume_eq_prod, lintegral_prod _ hm_outer.aemeasurable]

  have hx2 : ∀ x3 : ℝ,
      (∫⁻ x2 : ℝ, ENNReal.ofReal (1 / (x2 ^ 2 + (x3 ^ 2 + ρ ^ 2)) ^ 3)) =
      ENNReal.ofReal (3 * Real.pi / 8) *
        ENNReal.ofReal (1 / ((x3 ^ 2 + ρ ^ 2) ^ 2 * Real.sqrt (x3 ^ 2 + ρ ^ 2))) := by
    intro x3
    have he : 0 < x3 ^ 2 + ρ ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg x3) (sq_pos_of_pos hρ)
    rw [lintegral_inv_sq_add_pow3 he,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3 * Real.pi / 8)]
    congr 1
    field_simp [he.ne', (Real.sqrt_pos.mpr he).ne']
  simp_rw [hx2]
  have hm3 : Measurable (fun x3 : ℝ =>
      ENNReal.ofReal (1 / ((x3 ^ 2 + ρ ^ 2) ^ 2 * Real.sqrt (x3 ^ 2 + ρ ^ 2)))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.div
      (((measurable_id.pow_const 2).add measurable_const |>.pow_const 2).mul
        (Real.continuous_sqrt.measurable.comp ((measurable_id.pow_const 2).add measurable_const))))
  rw [lintegral_const_mul _ hm3, lintegral_inv_sq_add_pow2_sqrt (sq_pos_of_pos hρ)]
  rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3 * Real.pi / 8),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Real.pi / 3),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 48 * ρ ^ 4)]
  congr 1
  have hρne : ρ ≠ 0 := hρ.ne'
  field_simp [hρne]
  ring

theorem bpst_integrable {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (ymActionDensity su2 (bpstConnection ρ)) volume := by
  have hcont : Continuous (ymActionDensity su2 (bpstConnection ρ)) := by
    have heq : ymActionDensity su2 (bpstConnection ρ) =
        fun x : Vec 4 => 48 * ρ ^ 4 / (euclInner x x + ρ ^ 2) ^ 4 :=
      funext fun x => bpst_action_density hρ x
    rw [heq]
    exact continuous_const.div ((bpstDenom_contDiff ρ).continuous.pow 4)
      (fun x => pow_ne_zero 4 (bpstDenom_pos hρ x).ne')
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm : (fun x : Vec 4 => ‖ymActionDensity su2 (bpstConnection ρ) x‖ₑ) =
      fun x : Vec 4 => ENNReal.ofReal (ymActionDensity su2 (bpstConnection ρ) x) := by
    funext x
    rw [Real.eNorm_eq_ofReal (ymActionDensity_nonneg su2 (bpstConnection ρ) x)]
  rw [hnorm, lintegral_bpst_action_density hρ]
  exact ENNReal.ofReal_lt_top

theorem bpst_total_action_eq_eight_pi_sq {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ x : Vec 4, ymActionDensity su2 (bpstConnection ρ) x) = 8 * Real.pi ^ 2 := by
  have hofReal : ENNReal.ofReal (∫ x : Vec 4, ymActionDensity su2 (bpstConnection ρ) x) =
      ENNReal.ofReal (8 * Real.pi ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal (bpst_integrable hρ)
      (Eventually.of_forall (ymActionDensity_nonneg su2 (bpstConnection ρ))),
      lintegral_bpst_action_density hρ]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (ymActionDensity_nonneg su2 (bpstConnection ρ)))
    (by positivity)).mp hofReal

theorem bpst_total_topo_eq_eight_pi_sq {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ x : Vec 4, ymTopoDensity su2 (bpstConnection ρ) x) = 8 * Real.pi ^ 2 := by
  have heq : ymTopoDensity su2 (bpstConnection ρ) = ymActionDensity su2 (bpstConnection ρ) := by
    funext x
    rw [bpst_topo_density hρ x, bpst_action_density hρ x]
  rw [heq, bpst_total_action_eq_eight_pi_sq hρ]

end BPSTIntegral

end YMMassGap
end
