import MassGap.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix RealInnerProductSpace
open Gromov.Physics Gromov.Physics.YangMills YMMassGap

namespace YMMassGap.StatementAudit

theorem su2_and_su3_casimir_audit :
    HasAdjointCasimir su2 2 ∧ HasAdjointCasimir su3 3 :=
  ⟨su2_hasAdjointCasimir, su3_hasAdjointCasimir⟩

theorem su3_nonabelian_audit : su3.bracket (eVec 0) (eVec 1) = eVec 2 ∧ eVec (0 : Fin 8) ≠ eVec 2 := by
  refine ⟨?_, fun h => by have := congrFun h 0; simp [eVec] at this⟩
  funext c
  simp only [su3, su3Bracket, eVec]
  rw [Finset.sum_eq_single_of_mem (0 : Fin 8) (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem (1 : Fin 8) (Finset.mem_univ _)]
    · simp only [Pi.single_eq_same, mul_one, Pi.single_apply]
      fin_cases c <;> simp [su3F, evalZ3Half, su3CoeffInt, su3TripleCoeff]
    · intro b _ hb; simp [hb]
  · intro a _ ha; refine Finset.sum_eq_zero fun b _ => by simp [ha]

def su2I : SU2 := ⟨![0, 1, 0, 0], by norm_num⟩
def su2J : SU2 := ⟨![0, 0, 1, 0], by norm_num⟩

theorem su2_group_nonabelian_audit : su2I * su2J ≠ su2J * su2I := by
  intro h
  have h3 := congrFun (congrArg Subtype.val h) 3
  change (SU2.qmul su2I.1 su2J.1) 3 = (SU2.qmul su2J.1 su2I.1) 3 at h3
  simp [SU2.qmul, su2I, su2J] at h3
  norm_num at h3

theorem su2_trace_and_conj_audit (g h : SU2) :
    SU2.trace 1 = 2 ∧
    SU2.normTrace (h * g * h⁻¹) = SU2.normTrace g ∧
    SU2.normTrace (g * h⁻¹) = SU2.inner g h ∧
    |SU2.normTrace g| ≤ 1 := by
  refine ⟨?_, SU2.normTrace_conj h g, SU2.normTrace_mul_inv g h, SU2.abs_normTrace_le_one g⟩
  change 2 * SU2.normTrace 1 = 2
  rw [SU2.normTrace_one]; norm_num

theorem chebyshevU_one_eq (m : ℕ) : chebyshevU m 1 = (m : ℝ) + 1 := by
  induction m using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [chebyshevU]
    | 1 => simp [chebyshevU]; norm_num
    | k + 2 =>
      simp only [chebyshevU, ih (k + 1) (by omega), ih k (by omega)]
      push_cast; ring

theorem su2_char_and_casimir_audit (m : ℕ) :
    su2Char m 1 = (m : ℝ) + 1 ∧
    su2Casimir 0 = 0 ∧ su2Casimir 1 = 3 / 4 ∧ su2Casimir 2 = 2 := by
  refine ⟨?_, by norm_num [su2Casimir], by norm_num [su2Casimir], by norm_num [su2Casimir]⟩
  rw [su2Char, SU2.normTrace_one, chebyshevU_one_eq]

private def eps4Int (i j k l : Nat) : Int :=
  if Nat.beq i j || Nat.beq i k || Nat.beq i l || Nat.beq j k || Nat.beq j l || Nat.beq k l then 0
  else
    let inv : Nat :=
      (if Nat.blt j i then 1 else 0) + (if Nat.blt k i then 1 else 0) +
      (if Nat.blt l i then 1 else 0) + (if Nat.blt k j then 1 else 0) +
      (if Nat.blt l j then 1 else 0) + (if Nat.blt l k then 1 else 0)
    if Nat.beq (inv % 2) 0 then 1 else -1

private def all4 (p : Nat → Bool) : Bool := p 0 && p 1 && p 2 && p 3

private lemma all4_true {p : Nat → Bool} (h : all4 p = true) (i : Fin 4) : p i.val = true := by
  simp only [all4, Bool.and_eq_true] at h
  fin_cases i
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private def sum4Int (g : Nat → Int) : Int := g 0 + g 1 + g 2 + g 3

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

private lemma checkEps4Contract_eq : checkEps4Contract = true := rfl
private lemma checkEps4Symm_eq : checkEps4Symm = true := rfl

private lemma eps4_eq_int (i j k l : Fin 4) :
    eps4 i j k l = (eps4Int i.val j.val k.val l.val : ℝ) := by
  unfold eps4 eps4Int
  have hbeq (x y : Fin 4) : (Nat.beq x.val y.val = true) ↔ x = y := by
    simp [Fin.ext_iff]
  have hblt (x y : Fin 4) : (Nat.blt x.val y.val = true) ↔ x.val < y.val := by
    simp [Nat.blt_eq]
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

theorem hodgeDual2_involution {d : ℕ} (F : Fin 4 → Fin 4 → Vec d)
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

private lemma hodgeDual2_inner_symm {d : ℕ} (F G : Fin 4 → Fin 4 → Vec d) :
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

theorem bogomolnyi_pointwise_audit {d : ℕ} (L : MetricLieAlg d) (A : YMField 4 d) (x : Vec 4) :
    |ymTopoDensity L A x| ≤ ymActionDensity L A x := by
  let F := ymCurvature L A x
  have hskew : ∀ i j, F j i = -F i j := fun i j => by
    dsimp only [F, ymCurvature]
    rw [L.bracket_antisymm (A x j) (A x i)]
    abel
  have hnorm_star : (∑ i : Fin 4, ∑ j : Fin 4, euclInner (hodgeDual2 F i j) (hodgeDual2 F i j)) =
      ∑ i : Fin 4, ∑ j : Fin 4, euclInner (F i j) (F i j) := by
    rw [← hodgeDual2_inner_symm F (hodgeDual2 F), hodgeDual2_involution F hskew]
  have hplus : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, euclInner (F i j + hodgeDual2 F i j) (F i j + hodgeDual2 F i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => euclInner_self_nonneg _
  have hminus : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, euclInner (F i j - hodgeDual2 F i j) (F i j - hodgeDual2 F i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => euclInner_self_nonneg _
  have hexp_add : (∑ i : Fin 4, ∑ j : Fin 4, euclInner (F i j + hodgeDual2 F i j) (F i j + hodgeDual2 F i j)) =
      2 * (∑ i : Fin 4, ∑ j : Fin 4, euclInner (F i j) (F i j)) +
      2 * (∑ i : Fin 4, ∑ j : Fin 4, euclInner (F i j) (hodgeDual2 F i j)) := by
    have hpt : ∀ i j, euclInner (F i j + hodgeDual2 F i j) (F i j + hodgeDual2 F i j) =
        euclInner (F i j) (F i j) + euclInner (hodgeDual2 F i j) (hodgeDual2 F i j) +
        2 * euclInner (F i j) (hodgeDual2 F i j) := fun i j => by
      simp only [euclInner, Pi.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hexp_sub : (∑ i : Fin 4, ∑ j : Fin 4, euclInner (F i j - hodgeDual2 F i j) (F i j - hodgeDual2 F i j)) =
      2 * (∑ i : Fin 4, ∑ j : Fin 4, euclInner (F i j) (F i j)) -
      2 * (∑ i : Fin 4, ∑ j : Fin 4, euclInner (F i j) (hodgeDual2 F i j)) := by
    have hpt : ∀ i j, euclInner (F i j - hodgeDual2 F i j) (F i j - hodgeDual2 F i j) =
        euclInner (F i j) (F i j) + euclInner (hodgeDual2 F i j) (hodgeDual2 F i j) -
        2 * euclInner (F i j) (hodgeDual2 F i j) := fun i j => by
      simp only [euclInner, Pi.sub_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  rw [abs_le]
  simp only [ymTopoDensity, ymActionDensity]
  constructor <;> linarith

def twoStateTransfer (Δ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![v 0, Real.exp (-Δ) * v 1]
      map_add' := fun u v => by
        ext i; fin_cases i
        · simp
        · simp; ring
      map_smul' := fun c v => by
        ext i; fin_cases i
        · simp
        · simp; ring }

def twoStateVac : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

theorem hasTransferGap_nonvacuous_and_sharp {Δ : ℝ} (hΔ : 0 < Δ) :
    HasTransferGap (twoStateTransfer Δ) twoStateVac Δ ∧
    ∀ Δ' : ℝ, Δ < Δ' → ¬ HasTransferGap (twoStateTransfer Δ) twoStateVac Δ' := by
  have hle1 : Real.exp (-Δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpos : 0 ≤ Real.exp (-Δ) := (Real.exp_pos _).le
  refine ⟨⟨hΔ, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [EuclideanSpace.norm_eq]
    simp [twoStateVac, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [twoStateTransfer, twoStateVac]
  · intro x y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      twoStateTransfer, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    simp; ring
  · intro x
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      twoStateTransfer, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    simp
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · intro x
    rw [EuclideanSpace.norm_sq_eq]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      twoStateTransfer, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Real.norm_eq_abs, sq_abs]
    simp
    nlinarith [sq_nonneg (x 1)]
  · intro ψ hψ
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      twoStateVac] at hψ
    have hψ0 : ψ 0 = 0 := by simpa using hψ
    rw [EuclideanSpace.norm_sq_eq]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      twoStateTransfer, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Real.norm_eq_abs, sq_abs]
    simp [hψ0]
    exact le_of_eq (by ring)
  · intro Δ' hgt hgap
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have horth : inner ℝ e1 twoStateVac = 0 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, e1, twoStateVac]
    have hbound := hgap.2.2.2.2.2.2 e1 horth
    have hlhs : inner ℝ e1 (twoStateTransfer Δ e1) = Real.exp (-Δ) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, e1,
        twoStateTransfer]
    have hnorm : ‖e1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, e1]
    rw [hlhs, hnorm, mul_one] at hbound
    have hlt : Real.exp (-Δ') < Real.exp (-Δ) := Real.exp_lt_exp.mpr (by linarith)
    linarith

def twoStateShift (Δ : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun F := ![F 0, Real.exp (-Δ) * F 1]
  map_add' F G := by
    funext i; fin_cases i
    · simp
    · simp; ring
  map_smul' c F := by
    funext i; fin_cases i
    · simp
    · simp; ring

def twoStateOS (Δ : ℝ) (hΔ : 0 < Δ) : DiscreteOSSystem where
  Obs := Fin 2 → ℝ
  vac := ![1, 0]
  osForm F G := F 0 * G 0 + F 1 * G 1
  osForm_add_left F G H := by simp; ring
  osForm_smul_left c F G := by simp; ring
  osForm_symm F G := by ring
  osForm_nonneg F := by nlinarith [sq_nonneg (F 0), sq_nonneg (F 1)]
  osForm_vac := by norm_num
  shift := twoStateShift Δ
  shift_vac := by funext i; fin_cases i <;> simp [twoStateShift]
  shift_symm F G := by simp [twoStateShift]; ring
  shift_nonneg F := by
    have hpos : 0 ≤ Real.exp (-Δ) := (Real.exp_pos _).le
    simp [twoStateShift]; nlinarith [sq_nonneg (F 0), sq_nonneg (F 1)]
  shift_le F := by
    have hle : Real.exp (-Δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simp [twoStateShift]; nlinarith [sq_nonneg (F 1)]

theorem discreteOSSystem_nonvacuous {Δ : ℝ} (hΔ : 0 < Δ) :
    OSHasExpDecay (twoStateOS Δ hΔ) Δ := by
  refine ⟨hΔ, fun F G k => ?_⟩
  have hiter : ∀ (m : ℕ) (H : Fin 2 → ℝ), (twoStateShift Δ)^[m] H =
      ![H 0, (Real.exp (-Δ)) ^ m * H 1] := by
    intro m
    induction m with
    | zero => intro H; funext i; fin_cases i <;> simp
    | succ m ih =>
      intro H
      rw [Function.iterate_succ_apply', ih]
      funext i
      fin_cases i
      · simp [twoStateShift]
      · simp [twoStateShift, pow_succ]; ring
  have hconn : OSConnectedTwoPoint (twoStateOS Δ hΔ) F G k =
      F 1 * G 1 * Real.exp (-Δ * (k : ℝ)) := by
    change F 0 * ((twoStateShift Δ)^[k] G) 0 + F 1 * ((twoStateShift Δ)^[k] G) 1 -
        (F 0 * 1 + F 1 * 0) * (1 * G 0 + 0 * G 1) = _
    rw [hiter k G]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Real.exp_natCast_mul]
    rw [show (k : ℝ) * -Δ = -Δ * (k : ℝ) by ring]
    ring
  have hcF : (twoStateOS Δ hΔ).osForm (osCenter (twoStateOS Δ hΔ) F)
      (osCenter (twoStateOS Δ hΔ) F) = (F 1) ^ 2 := by
    change (F 0 - (F 0 * 1 + F 1 * 0) * 1) * (F 0 - (F 0 * 1 + F 1 * 0) * 1) +
        (F 1 - (F 0 * 1 + F 1 * 0) * 0) * (F 1 - (F 0 * 1 + F 1 * 0) * 0) = (F 1) ^ 2
    ring
  have hcG : (twoStateOS Δ hΔ).osForm (osCenter (twoStateOS Δ hΔ) G)
      (osCenter (twoStateOS Δ hΔ) G) = (G 1) ^ 2 := by
    change (G 0 - (G 0 * 1 + G 1 * 0) * 1) * (G 0 - (G 0 * 1 + G 1 * 0) * 1) +
        (G 1 - (G 0 * 1 + G 1 * 0) * 0) * (G 1 - (G 0 * 1 + G 1 * 0) * 0) = (G 1) ^ 2
    ring
  rw [hconn, hcF, hcG, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _)]

end YMMassGap.StatementAudit

#print axioms YMMassGap.StatementAudit.su2_and_su3_casimir_audit
#print axioms YMMassGap.StatementAudit.su3_nonabelian_audit
#print axioms YMMassGap.StatementAudit.su2_group_nonabelian_audit
#print axioms YMMassGap.StatementAudit.su2_trace_and_conj_audit
#print axioms YMMassGap.StatementAudit.su2_char_and_casimir_audit
#print axioms YMMassGap.StatementAudit.hodgeDual2_involution
#print axioms YMMassGap.StatementAudit.bogomolnyi_pointwise_audit
#print axioms YMMassGap.StatementAudit.hasTransferGap_nonvacuous_and_sharp
#print axioms YMMassGap.StatementAudit.discreteOSSystem_nonvacuous
