module

public import higher_order_pde.defs.waring
public import higher_order_pde.engine.spencer_bound

@[expose] public section

/-! Sharp Spencer lower bound for the Differential Waring operator `Φ_p(f) = ∑_{a=1}^q (df^a)^{⊗p}`:
for every `n ≥ 1`, `p ≥ 1`, and `q ≤ s_{n,p} = C(n + p - 1, p)`, no smooth map `X : O → ℝ^q`
on a nonempty open set `O ⊆ ℝ^n` admits a finite-order linear differential right inverse for
`linPhiP p X`. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators ContDiff
open Gromov.Jets Gromov.Jets.RealChart
open HigherOrderPDE HigherOrderPDE.Engine

namespace HigherOrderPDE.Waring

section Helpers

lemma symSlotP_card (n p : ℕ) : Fintype.card (SymSlotP n p) = symDim n p := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin]
  rfl

lemma symOfTuple_surjective {n p : ℕ} (t : SymSlotP n p) :
    ∃ I : Fin p → Fin n, symOfTuple I = t := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep t.val
  have hlen : l.length = p := by
    have := t.property
    rw [← hl] at this
    simpa using this
  refine ⟨fun k => l.get (k.cast hlen.symm), ?_⟩
  apply Subtype.ext
  rw [← hl]
  change Multiset.ofList (List.ofFn fun k : Fin p => l.get (k.cast hlen.symm)) = Multiset.ofList l
  congr 1
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    simp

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
    (c : O → ℝ) (hc : Smooth pt c) : (firstOrderTerm hO pt s i c hc).bound ≤ 1 := by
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
    intro h
    have := congrFun h i
    simp [unitMI] at this
  simp [spike, hne]

private lemma smooth_finset_prod {ι : Type*} (pt : O) (S : Finset ι)
    (g : ι → O → ℝ) (hg : ∀ m ∈ S, Smooth pt (g m)) :
    Smooth pt (fun y => ∏ m ∈ S, g m y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro y
    simpa using (contDiffAt_const (c := (1 : ℝ)))
  | insert a s ha ih =>
    intro y
    have h1 : Smooth pt (g a) := hg a (Finset.mem_insert_self a s)
    have h2 : Smooth pt (fun y => ∏ m ∈ s, g m y) :=
      ih fun m hm => hg m (Finset.mem_insert_of_mem hm)
    have heq : (fun y => ∏ m ∈ insert a s, g m y) = fun y => g a y * ∏ m ∈ s, g m y := by
      funext z; exact Finset.prod_insert ha
    rw [heq]
    exact (h1 y).mul (h2 y)

private def waringCoeff {p q : ℕ} (pt : O) (X : Fin q → O → ℝ)
    (I : Fin p → Fin n) (a : Fin q) (k : Fin p) : O → ℝ :=
  fun y => ∏ m ∈ Finset.univ.erase k, partialD pt (I m) (X a) y

private lemma smooth_waringCoeff {p q : ℕ} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ a, Smooth pt (X a))
    (I : Fin p → Fin n) (a : Fin q) (k : Fin p) :
    Smooth pt (waringCoeff pt X I a k) :=
  smooth_finset_prod pt (Finset.univ.erase k) (fun m => partialD pt (I m) (X a))
    (fun m _ => (hX a).partial hO (I m))

private def waringTerm {p q : ℕ} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ a, Smooth pt (X a))
    (I : Fin p → Fin n) (a : Fin q) (k : Fin p) : Formula (calculus pt) (Fin q) :=
  firstOrderTerm hO pt a (I k) (waringCoeff pt X I a k) (smooth_waringCoeff hO pt X hX I a k)

private def waringFormulaRow {p q : ℕ} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ a, Smooth pt (X a))
    (t : SymSlotP n p) : Formula (calculus pt) (Fin q) :=
  let I := (symOfTuple_surjective t).choose
  formulaSum ((List.finRange q).map fun a =>
    formulaSum ((List.finRange p).map fun k => waringTerm hO pt X hX I a k))

private lemma waringFormulaRow_bound {p q : ℕ} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ a, Smooth pt (X a)) (t : SymSlotP n p) :
    (waringFormulaRow hO pt X hX t).bound ≤ 1 := by
  unfold waringFormulaRow
  dsimp only
  refine formulaSum_bound _ fun f hf => ?_
  rw [List.mem_map] at hf
  obtain ⟨a, _, rfl⟩ := hf
  refine formulaSum_bound _ fun g hg => ?_
  rw [List.mem_map] at hg
  obtain ⟨k, _, rfl⟩ := hg
  exact firstOrderTerm_bound ..

private lemma waringFormulaRow_const {p q : ℕ} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ a, Smooth pt (X a))
    (t : SymSlotP n p) (x : O) (s : Fin q) :
    (waringFormulaRow hO pt X hX t).value x (spike s 0) = 0 := by
  unfold waringFormulaRow
  dsimp only
  rw [formulaSum_value]
  refine List.sum_eq_zero fun r hr => ?_
  rw [List.mem_map] at hr
  obtain ⟨f, hf, rfl⟩ := hr
  rw [List.mem_map] at hf
  obtain ⟨a, _, rfl⟩ := hf
  rw [formulaSum_value]
  refine List.sum_eq_zero fun r' hr' => ?_
  rw [List.mem_map] at hr'
  obtain ⟨g, hg, rfl⟩ := hr'
  rw [List.mem_map] at hg
  obtain ⟨k, _, rfl⟩ := hg
  exact firstOrderTerm_const_zero ..

private lemma waringFormulaRow_value_lift {p q : ℕ} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ a, Smooth pt (X a))
    (U : Fin q → O → ℝ) (hU : ∀ a, Smooth pt (U a))
    (t : SymSlotP n p) (x : O) :
    (waringFormulaRow hO pt X hX t).value x (liftAll pt U x) =
      chartLinPhiP p pt X U x (symOfTuple_surjective t).choose := by
  let I := (symOfTuple_surjective t).choose
  unfold waringFormulaRow chartLinPhiP
  dsimp only
  rw [formulaSum_value, List.map_map]
  have houter : List.map
      ((fun f : Formula (calculus pt) (Fin q) => f.value x (liftAll pt U x)) ∘
        fun a : Fin q => formulaSum ((List.finRange p).map fun k => waringTerm hO pt X hX I a k))
      (List.finRange q) =
      (List.finRange q).map fun a =>
        ∑ k : Fin p,
          partialD pt (I k) (U a) x * ∏ m ∈ Finset.univ.erase k, partialD pt (I m) (X a) x := by
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply, formulaSum_value, List.map_map]
    have hinner : List.map
        ((fun f : Formula (calculus pt) (Fin q) => f.value x (liftAll pt U x)) ∘
          fun k : Fin p => waringTerm hO pt X hX I a k)
        (List.finRange p) =
        (List.finRange p).map fun k =>
          partialD pt (I k) (U a) x * ∏ m ∈ Finset.univ.erase k, partialD pt (I m) (X a) x := by
      refine List.map_congr_left fun k _ => ?_
      simp only [Function.comp_apply, waringTerm, firstOrderTerm_value, waringCoeff]
      have hl : liftAll pt U x a (unitMI (I k)) = partialD pt (I k) (U a) x :=
        lift_first hO (hU a) (I k) x
      rw [hl, mul_comm]
    rw [hinner, ← Fin.sum_univ_def]
  rw [houter, ← Fin.sum_univ_def]

end Helpers

/-- **Sharp Spencer Impossibility Theorem for Differential Waring `Φ_p`** (Gromov Items 13–15, 53):
for every `n ≥ 1`, `p ≥ 1`, and `q ≤ s_{n,p} = C(n + p - 1, p)`, NO smooth map `X : O → ℝ^q`
on a nonempty open set `O ⊆ ℝ^n` admits a finite-order linear differential right inverse for
`linPhiP p X`. -/
theorem no_right_inverse_le_threshold {n p q : ℕ} (hn : 0 < n) (hq : q ≤ symDim n p)
    {O : Set (Space n)} (hO : IsOpen O) (pt : O)
    (X : Fin q → O → ℝ) (hX : ∀ a, Smooth pt (X a)) :
    ¬ HasChartRightInverseP p pt X := by
  rintro ⟨R, hinv⟩
  have hne : Nonempty (SymSlotP n p) := ⟨symOfTuple fun _ => ⟨0, hn⟩⟩
  have hlt := chart_spencer_lower_bound (r := 1) hO pt
    (waringFormulaRow hO pt X hX)
    (waringFormulaRow_bound hO pt X hX)
    (waringFormulaRow_const hO pt X hX)
    R
    (by
      intro h hh x t
      have hhol := lift_holonomic hO hh
      have hsmU : ∀ a, Smooth pt (evalRow pt (R a) h) := fun a => by
        have hreg := (translateTerms hO (R a)).regular (frame hO pt) _ hhol.regular 0
        have heq : (fun y => (translateTerms hO (R a)).act y (liftAll pt h y) 0) =
            evalRow pt (R a) h := funext fun y => by
          rw [Formula.act_value]
          have htr := translateTerms_eval hO (R a) hhol y
          have h0 : (fun t' y' => liftAll pt h y' t' 0) = h := funext fun t' => funext fun y' =>
            lift_zero (hh t') hO y'
          rwa [h0] at htr
        rwa [heq] at hreg
      rw [waringFormulaRow_value_lift hO pt X hX _ hsmU t x]
      have he := hinv h hh x (symOfTuple_surjective t).choose
      rwa [(symOfTuple_surjective t).choose_spec] at he)
  rw [symSlotP_card, Fintype.card_fin] at hlt
  omega

end HigherOrderPDE.Waring
end
