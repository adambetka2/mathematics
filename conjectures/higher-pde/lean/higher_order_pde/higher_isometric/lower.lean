module

public import higher_order_pde.defs.higher_isometric
public import higher_order_pde.waring.lower

@[expose] public section

/-! Sharp Spencer lower bound for Gromov Items 73–74 (`l = 2` higher isometric immersions
`Ψ₂(f) = (g(f), K⁺(f))`):
for every `n ≥ 1` and `q ≤ qThreshold n = s_{n,2} + s_{n,4}`, no smooth map `X : O → ℝ^q`
on a nonempty open set `O ⊆ ℝ^n` admits a finite-order linear differential right inverse for
`linPsi2 X` (`¬ HasChartRightInverse2 pt X`). -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators ContDiff
open Gromov.Jets Gromov.Jets.RealChart
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring

namespace HigherOrderPDE.HigherIsometric

section Helpers

variable {n : ℕ} {O : Set (Space n)}

private def formulaSum {S : Type} {pt : O} :
    List (Formula (calculus pt) S) → Formula (calculus pt) S
  | [] => .zero
  | f :: fs => .add f (formulaSum fs)

private lemma formulaSum_value {S : Type} {pt : O} (fs : List (Formula (calculus pt) S))
    (x : O) (z : Jet n S ℝ) :
    (formulaSum fs).value x z = (fs.map (fun f => f.value x z)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [formulaSum, Formula.value, ih]

private lemma formulaSum_bound {S : Type} {pt : O} (fs : List (Formula (calculus pt) S)) {r : ℕ}
    (h : ∀ f ∈ fs, f.bound ≤ r) : (formulaSum fs).bound ≤ r := by
  induction fs with
  | nil => exact Nat.zero_le _
  | cons f fs ih =>
    simp only [formulaSum, Formula.bound, max_le_iff]
    exact ⟨h f (List.mem_cons_self ..), ih fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

private def firstOrderTerm {S : Type} (hO : IsOpen O) (pt : O) (s : S) (i : Fin n)
    (c : O → ℝ) (hc : Smooth pt c) : Formula (calculus pt) S :=
  Formula.term s (unitMI i) (lift pt c) (lift_regular hc hO)

private lemma firstOrderTerm_bound {S : Type} (hO : IsOpen O) (pt : O) (s : S) (i : Fin n)
    (c : O → ℝ) (hc : Smooth pt c) : (firstOrderTerm hO pt s i c hc).bound ≤ 2 := by
  simp [firstOrderTerm, Formula.bound, unitMI]

private lemma firstOrderTerm_value {S : Type} (hO : IsOpen O) (pt : O) (s : S) (i : Fin n)
    (c : O → ℝ) (hc : Smooth pt c) (x : O) (z : Jet n S ℝ) :
    (firstOrderTerm hO pt s i c hc).value x z = c x * z s (unitMI i) := by
  simp [firstOrderTerm, Formula.value, lift_zero hc hO]

private lemma firstOrderTerm_const_zero {S : Type} (hO : IsOpen O) (pt : O) (s s' : S) (i : Fin n)
    (c : O → ℝ) (hc : Smooth pt c) (x : O) :
    (firstOrderTerm hO pt s i c hc).value x (spike s' 0) = 0 := by
  rw [firstOrderTerm_value]
  have hne : unitMI i ≠ 0 := by
    intro h; have := congrFun h i; simp [unitMI] at this
  simp [spike, hne]

private def secondOrderTerm {S : Type} (hO : IsOpen O) (pt : O) (s : S) (i j : Fin n)
    (c : O → ℝ) (hc : Smooth pt c) : Formula (calculus pt) S :=
  Formula.term s (unitMI i + unitMI j) (lift pt c) (lift_regular hc hO)

private lemma secondOrderTerm_bound {S : Type} (hO : IsOpen O) (pt : O) (s : S) (i j : Fin n)
    (c : O → ℝ) (hc : Smooth pt c) : (secondOrderTerm hO pt s i j c hc).bound ≤ 2 := by
  simp [secondOrderTerm, Formula.bound, unitMI, Finset.sum_add_distrib]

private lemma secondOrderTerm_value {S : Type} (hO : IsOpen O) (pt : O) (s : S) (i j : Fin n)
    (c : O → ℝ) (hc : Smooth pt c) (x : O) (z : Jet n S ℝ) :
    (secondOrderTerm hO pt s i j c hc).value x z = c x * z s (unitMI i + unitMI j) := by
  simp [secondOrderTerm, Formula.value, lift_zero hc hO]

private lemma secondOrderTerm_const_zero {S : Type} (hO : IsOpen O) (pt : O) (s s' : S)
    (i j : Fin n) (c : O → ℝ) (hc : Smooth pt c) (x : O) :
    (secondOrderTerm hO pt s i j c hc).value x (spike s' 0) = 0 := by
  rw [secondOrderTerm_value]
  have hne : unitMI i + unitMI j ≠ 0 := by
    intro h
    have hi := congrFun h i
    simp [unitMI] at hi
  simp [spike, hne]

private lemma smooth_third_d2 {q : ℕ} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ a, Smooth pt (X a)) (a : Fin q) (i j : Fin n) :
    Smooth pt (fun y => (1 / 3 : ℝ) * partialD pt i (partialD pt j (X a)) y) :=
  fun y => contDiffAt_const.mul (((hX a).partial hO j).partial hO i y)

private def metricTerm {q : ℕ} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ a, Smooth pt (X a))
    (i j : Fin n) (r : Fin q) : Formula (calculus pt) (Fin q) :=
  Formula.add
    (firstOrderTerm hO pt r j (partialD pt i (X r)) ((hX r).partial hO i))
    (firstOrderTerm hO pt r i (partialD pt j (X r)) ((hX r).partial hO j))

private def gramTerm {q : ℕ} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ a, Smooth pt (X a))
    (J : Fin 4 → Fin n) (r : Fin q) : Formula (calculus pt) (Fin q) :=
  Formula.add
    (secondOrderTerm hO pt r (J 2) (J 3)
      (fun y => (1 / 3 : ℝ) * partialD pt (J 0) (partialD pt (J 1) (X r)) y)
      (smooth_third_d2 hO pt X hX r (J 0) (J 1)))
    (secondOrderTerm hO pt r (J 0) (J 1)
      (fun y => (1 / 3 : ℝ) * partialD pt (J 2) (partialD pt (J 3) (X r)) y)
      (smooth_third_d2 hO pt X hX r (J 2) (J 3)))

private def extrTerm {q : ℕ} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ a, Smooth pt (X a))
    (I : Fin 4 → Fin n) (r : Fin q) : Formula (calculus pt) (Fin q) :=
  Formula.add
    (Formula.add (gramTerm hO pt X hX I r) (gramTerm hO pt X hX ![I 0, I 2, I 1, I 3] r))
    (gramTerm hO pt X hX ![I 0, I 3, I 1, I 2] r)

private def psi2FormulaRow {q : ℕ} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ a, Smooth pt (X a))
    (t : Slot2 n) : Formula (calculus pt) (Fin q) :=
  match t with
  | .inl t2 =>
    let I := (symOfTuple_surjective t2).choose
    formulaSum ((List.finRange q).map fun r => metricTerm hO pt X hX (I 0) (I 1) r)
  | .inr t4 =>
    let I := (symOfTuple_surjective t4).choose
    formulaSum ((List.finRange q).map fun r => extrTerm hO pt X hX I r)

private lemma gramTerm_bound {q : ℕ} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ a, Smooth pt (X a)) (J : Fin 4 → Fin n) (r : Fin q) :
    (gramTerm hO pt X hX J r).bound ≤ 2 := by
  unfold gramTerm
  simp only [Formula.bound, max_le_iff]
  exact ⟨secondOrderTerm_bound .., secondOrderTerm_bound ..⟩

private lemma gramTerm_const {q : ℕ} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ a, Smooth pt (X a)) (J : Fin 4 → Fin n) (r s : Fin q) (x : O) :
    (gramTerm hO pt X hX J r).value x (spike s 0) = 0 := by
  unfold gramTerm
  rw [Formula.value, secondOrderTerm_const_zero, secondOrderTerm_const_zero, add_zero]

private lemma psi2FormulaRow_bound {q : ℕ} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ a, Smooth pt (X a)) (t : Slot2 n) :
    (psi2FormulaRow hO pt X hX t).bound ≤ 2 := by
  cases t with
  | inl t2 =>
    unfold psi2FormulaRow
    dsimp only
    refine formulaSum_bound _ fun f hf => ?_
    rw [List.mem_map] at hf; obtain ⟨r, _, rfl⟩ := hf
    unfold metricTerm; simp only [Formula.bound, max_le_iff]
    exact ⟨firstOrderTerm_bound .., firstOrderTerm_bound ..⟩
  | inr t4 =>
    unfold psi2FormulaRow
    dsimp only
    refine formulaSum_bound _ fun f hf => ?_
    rw [List.mem_map] at hf; obtain ⟨r, _, rfl⟩ := hf
    unfold extrTerm; simp only [Formula.bound, max_le_iff]
    exact ⟨⟨gramTerm_bound .., gramTerm_bound ..⟩, gramTerm_bound ..⟩

private lemma psi2FormulaRow_const {q : ℕ} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ a, Smooth pt (X a)) (t : Slot2 n) (x : O) (s : Fin q) :
    (psi2FormulaRow hO pt X hX t).value x (spike s 0) = 0 := by
  cases t with
  | inl t2 =>
    unfold psi2FormulaRow; dsimp only
    rw [formulaSum_value]
    refine List.sum_eq_zero fun v hv => ?_
    rw [List.mem_map] at hv; obtain ⟨f, hf, rfl⟩ := hv
    rw [List.mem_map] at hf; obtain ⟨r, _, rfl⟩ := hf
    unfold metricTerm
    rw [Formula.value, firstOrderTerm_const_zero, firstOrderTerm_const_zero, add_zero]
  | inr t4 =>
    unfold psi2FormulaRow; dsimp only
    rw [formulaSum_value]
    refine List.sum_eq_zero fun v hv => ?_
    rw [List.mem_map] at hv; obtain ⟨f, hf, rfl⟩ := hv
    rw [List.mem_map] at hf; obtain ⟨r, _, rfl⟩ := hf
    unfold extrTerm
    rw [Formula.value, Formula.value, gramTerm_const, gramTerm_const, gramTerm_const, add_zero, add_zero]

private lemma gramTerm_value_lift {q : ℕ} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ a, Smooth pt (X a))
    (U : Fin q → O → ℝ) (hU : ∀ a, Smooth pt (U a))
    (J : Fin 4 → Fin n) (r : Fin q) (x : O) :
    (gramTerm hO pt X hX J r).value x (liftAll pt U x) =
      (1 / 3 : ℝ) *
        (partialD pt (J 0) (partialD pt (J 1) (X r)) x *
           partialD pt (J 2) (partialD pt (J 3) (U r)) x +
         partialD pt (J 0) (partialD pt (J 1) (U r)) x *
           partialD pt (J 2) (partialD pt (J 3) (X r)) x) := by
  unfold gramTerm
  rw [Formula.value, secondOrderTerm_value, secondOrderTerm_value]
  have h1 : liftAll pt U x r (unitMI (J 2) + unitMI (J 3)) =
      partialD pt (J 2) (partialD pt (J 3) (U r)) x := lift_second hO (hU r) (J 2) (J 3) x
  have h2 : liftAll pt U x r (unitMI (J 0) + unitMI (J 1)) =
      partialD pt (J 0) (partialD pt (J 1) (U r)) x := lift_second hO (hU r) (J 0) (J 1) x
  rw [h1, h2]
  ring

private lemma psi2FormulaRow_value_lift {q : ℕ} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ a, Smooth pt (X a))
    (U : Fin q → O → ℝ) (hU : ∀ a, Smooth pt (U a))
    (t : Slot2 n) (x : O) :
    (psi2FormulaRow hO pt X hX t).value x (liftAll pt U x) =
      match t with
      | .inl t2 =>
        let I := (symOfTuple_surjective t2).choose
        chartLinMetric2 pt X U x (I 0) (I 1)
      | .inr t4 =>
        let I := (symOfTuple_surjective t4).choose
        chartLinExtrinsic4 pt X U x I := by
  cases t with
  | inl t2 =>
    let I := (symOfTuple_surjective t2).choose
    unfold psi2FormulaRow chartLinMetric2
    dsimp only
    rw [formulaSum_value, List.map_map]
    have hmap : List.map
        ((fun f : Formula (calculus pt) (Fin q) => f.value x (liftAll pt U x)) ∘
          fun r : Fin q => metricTerm hO pt X hX (I 0) (I 1) r)
        (List.finRange q) =
        (List.finRange q).map fun r =>
          partialD pt (I 0) (X r) x * partialD pt (I 1) (U r) x +
            partialD pt (I 0) (U r) x * partialD pt (I 1) (X r) x := by
      refine List.map_congr_left fun r _ => ?_
      simp only [Function.comp_apply, metricTerm, Formula.value, firstOrderTerm_value]
      have h1 : liftAll pt U x r (unitMI (I 1)) = partialD pt (I 1) (U r) x :=
        lift_first hO (hU r) (I 1) x
      have h2 : liftAll pt U x r (unitMI (I 0)) = partialD pt (I 0) (U r) x :=
        lift_first hO (hU r) (I 0) x
      rw [h1, h2]
      ring
    rw [hmap, ← Fin.sum_univ_def]
  | inr t4 =>
    let I := (symOfTuple_surjective t4).choose
    unfold psi2FormulaRow chartLinExtrinsic4 chartLinGram2
    dsimp only
    rw [formulaSum_value, List.map_map]
    have hmap : List.map
        ((fun f : Formula (calculus pt) (Fin q) => f.value x (liftAll pt U x)) ∘
          fun r : Fin q => extrTerm hO pt X hX I r)
        (List.finRange q) =
        (List.finRange q).map fun r =>
          (1 / 3 : ℝ) *
            ((partialD pt (I 0) (partialD pt (I 1) (X r)) x *
                partialD pt (I 2) (partialD pt (I 3) (U r)) x +
              partialD pt (I 0) (partialD pt (I 1) (U r)) x *
                partialD pt (I 2) (partialD pt (I 3) (X r)) x) +
             (partialD pt (I 0) (partialD pt (I 2) (X r)) x *
                partialD pt (I 1) (partialD pt (I 3) (U r)) x +
              partialD pt (I 0) (partialD pt (I 2) (U r)) x *
                partialD pt (I 1) (partialD pt (I 3) (X r)) x) +
             (partialD pt (I 0) (partialD pt (I 3) (X r)) x *
                partialD pt (I 1) (partialD pt (I 2) (U r)) x +
              partialD pt (I 0) (partialD pt (I 3) (U r)) x *
                partialD pt (I 1) (partialD pt (I 2) (X r)) x)) := by
      refine List.map_congr_left fun r _ => ?_
      simp only [Function.comp_apply, extrTerm, Formula.value,
        gramTerm_value_lift hO pt X hX U hU, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    rw [hmap, ← Fin.sum_univ_def, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rfl

end Helpers

/-- Cardinality of `Slot2 n = SymSlotP n 2 ⊕ SymSlotP n 4` equals `qThreshold n`. -/
lemma slot2_card (n : ℕ) : Fintype.card (Slot2 n) = qThreshold n := by
  rw [Fintype.card_sum, symSlotP_card, symSlotP_card, qThreshold]

/-- **Sharp Spencer Impossibility Theorem for Gromov 73–74 (`l = 2`)**:
for every `n ≥ 1` and `q ≤ qThreshold n = s_{n,2} + s_{n,4}`, NO smooth map `X : O → ℝ^q`
on a nonempty open set `O ⊆ ℝ^n` admits a finite-order linear differential right inverse for
`linPsi2 X`! -/
theorem no_right_inverse_le_threshold {n q : ℕ} (hn : 0 < n) (hq : q ≤ qThreshold n)
    {O : Set (Space n)} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ a, Smooth pt (X a)) :
    ¬ HasChartRightInverse2 pt X := by
  rintro ⟨R, hinv⟩
  have hne : Nonempty (Slot2 n) := ⟨.inl (symOfTuple fun _ => ⟨0, hn⟩)⟩
  have hlt := chart_spencer_lower_bound (r := 2) hO pt
    (psi2FormulaRow hO pt X hX)
    (psi2FormulaRow_bound hO pt X hX)
    (psi2FormulaRow_const hO pt X hX)
    R
    (by
      intro h hh x t
      have hhol := lift_holonomic hO hh
      have hsmU : ∀ r, Smooth pt (evalRow pt (R r) h) := fun r => by
        have hreg := (translateTerms hO (R r)).regular (frame hO pt) _ hhol.regular 0
        have heq : (fun y => (translateTerms hO (R r)).act y (liftAll pt h y) 0) =
            evalRow pt (R r) h := funext fun y => by
          rw [Formula.act_value]
          have htr := translateTerms_eval hO (R r) hhol y
          have h0 : (fun t' y' => liftAll pt h y' t' 0) = h := funext fun t' => funext fun y' =>
            lift_zero (hh t') hO y'
          rwa [h0] at htr
        rwa [heq] at hreg
      rw [psi2FormulaRow_value_lift hO pt X hX _ hsmU t x]
      cases t with
      | inl t2 =>
        dsimp only
        have hspec := (symOfTuple_surjective t2).choose_spec
        have hI : ![(symOfTuple_surjective t2).choose 0, (symOfTuple_surjective t2).choose 1] =
            (symOfTuple_surjective t2).choose := by
          funext k; fin_cases k <;> rfl
        have he := (hinv h hh x).1 ((symOfTuple_surjective t2).choose 0)
          ((symOfTuple_surjective t2).choose 1)
        rwa [hI, hspec] at he
      | inr t4 =>
        dsimp only
        have he := (hinv h hh x).2 (symOfTuple_surjective t4).choose
        rwa [(symOfTuple_surjective t4).choose_spec] at he)
  rw [slot2_card, Fintype.card_fin] at hlt
  omega

end HigherOrderPDE.HigherIsometric
end
