module

public import higher_order_pde.defs.monge_ampere
public import higher_order_pde.engine.spencer_bound

@[expose] public section

/-! Sharp Spencer lower bound for the linearized Monge–Ampère / Von Kármán system `linVK`:
for every `n ≥ 1` and `k ≤ kThreshold n = n(n - 1)/2`, no smooth map `v : O → ℝ^k` on a
nonempty open set `O ⊆ ℝ^n` admits a finite-order linear differential right inverse for `linVK v`. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators ContDiff
open Gromov.Jets Gromov.Jets.RealChart
open HigherOrderPDE HigherOrderPDE.Engine

namespace HigherOrderPDE.MongeAmpere

section Sym2Helpers

lemma symSlotP_two_card (n : ℕ) : Fintype.card (SymSlotP n 2) = symDim n 2 := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin]
  unfold symDim
  cases n with
  | zero => simp
  | succ m =>
    have : m + 1 + 2 - 1 = m + 1 + 2 - 1 := rfl
    congr 1

lemma symDim_two_eq (n : ℕ) : symDim n 2 = n * (n + 1) / 2 := by
  unfold symDim
  cases n with
  | zero => simp
  | succ m =>
    have h1 : m + 1 + 2 - 1 = m + 2 := by omega
    rw [h1, Nat.choose_two_right]
    have h2 : m + 2 - 1 = m + 1 := by omega
    rw [h2, mul_comm]

lemma kThreshold_add_n_eq (n : ℕ) : kThreshold n + n = n * (n + 1) / 2 := by
  unfold kThreshold
  cases n with
  | zero => simp
  | succ m =>
    have h1 : (m + 1) * (m + 1 - 1) = (m + 1) * m := by rfl
    rw [h1]
    have h2 : (m + 1) * (m + 2) = (m + 1) * m + 2 * (m + 1) := by ring
    rw [h2, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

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

end Sym2Helpers

section SpencerLower

variable {n k : ℕ} {O : Set (Space n)}

/-- Finite sum of `Formula` terms over a `List`. -/
def formulaSum {S : Type} {p : O} : List (Formula (calculus p) S) → Formula (calculus p) S
  | [] => .zero
  | f :: fs => .add f (formulaSum fs)

lemma formulaSum_value {S : Type} {p : O} (fs : List (Formula (calculus p) S))
    (x : O) (z : Jet n S ℝ) :
    (formulaSum fs).value x z = (fs.map (fun f => f.value x z)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [formulaSum, Formula.value, ih]

lemma formulaSum_bound {S : Type} {p : O} (fs : List (Formula (calculus p) S)) {r : ℕ}
    (h : ∀ f ∈ fs, f.bound ≤ r) : (formulaSum fs).bound ≤ r := by
  induction fs with
  | nil => exact Nat.zero_le _
  | cons f fs ih =>
    simp only [formulaSum, Formula.bound, max_le_iff]
    exact ⟨h f (List.mem_cons_self ..), ih fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

/-- Helper to construct a single scalar-coefficient first-order `Formula` term `c(x) ∂_i z_s`. -/
def firstOrderTerm {S : Type} (hO : IsOpen O) (p : O) (s : S) (i : Fin n)
    (c : O → ℝ) (hc : Smooth p c) : Formula (calculus p) S :=
  Formula.term s (unitMI i) (lift p c) (lift_regular hc hO)

lemma firstOrderTerm_bound {S : Type} (hO : IsOpen O) (p : O) (s : S) (i : Fin n)
    (c : O → ℝ) (hc : Smooth p c) : (firstOrderTerm hO p s i c hc).bound ≤ 1 := by
  simp [firstOrderTerm, Formula.bound, unitMI]

lemma firstOrderTerm_value {S : Type} (hO : IsOpen O) (p : O) (s : S) (i : Fin n)
    (c : O → ℝ) (hc : Smooth p c) (x : O) (z : Jet n S ℝ) :
    (firstOrderTerm hO p s i c hc).value x z = c x * z s (unitMI i) := by
  simp [firstOrderTerm, Formula.value, lift_zero hc hO]

lemma firstOrderTerm_const_zero {S : Type} (hO : IsOpen O) (p : O) (s s' : S) (i : Fin n)
    (c : O → ℝ) (hc : Smooth p c) (x : O) :
    (firstOrderTerm hO p s i c hc).value x (spike s' 0) = 0 := by
  rw [firstOrderTerm_value]
  have hne : unitMI i ≠ 0 := by
    intro h
    have := congrFun h i
    simp [unitMI] at this
  simp [spike, hne]

lemma smooth_half_const (p : O) : Smooth p (fun _ : O => (1 / 2 : ℝ)) :=
  fun _ => contDiffAt_const

lemma smooth_half_partial (hO : IsOpen O) (p : O) {f : O → ℝ} (hf : Smooth p f) (i : Fin n) :
    Smooth p (fun y => (1 / 2 : ℝ) * partialD p i f y) :=
  fun y => contDiffAt_const.mul (hf.partial hO i y)

/-- Single `v`-component pair term in `vkFormulaRow`. -/
def vkVTerm (hO : IsOpen O) (p : O) (V : Fin k → O → ℝ) (hV : ∀ a, Smooth p (V a))
    (i j : Fin n) (a : Fin k) : Formula (calculus p) (Fin k ⊕ Fin n) :=
  Formula.add
    (firstOrderTerm hO p (Sum.inl a) j
      (fun y => (1 / 2 : ℝ) * partialD p i (V a) y)
      (smooth_half_partial hO p (hV a) i))
    (firstOrderTerm hO p (Sum.inl a) i
      (fun y => (1 / 2 : ℝ) * partialD p j (V a) y)
      (smooth_half_partial hO p (hV a) j))

lemma vkVTerm_bound (hO : IsOpen O) (p : O) (V : Fin k → O → ℝ) (hV : ∀ a, Smooth p (V a))
    (i j : Fin n) (a : Fin k) : (vkVTerm hO p V hV i j a).bound ≤ 1 := by
  unfold vkVTerm
  simp only [Formula.bound, max_le_iff]
  exact ⟨firstOrderTerm_bound .., firstOrderTerm_bound ..⟩

lemma vkVTerm_const (hO : IsOpen O) (p : O) (V : Fin k → O → ℝ) (hV : ∀ a, Smooth p (V a))
    (i j : Fin n) (a : Fin k) (x : O) (s : Fin k ⊕ Fin n) :
    (vkVTerm hO p V hV i j a).value x (spike s 0) = 0 := by
  unfold vkVTerm
  rw [Formula.value, firstOrderTerm_const_zero, firstOrderTerm_const_zero, add_zero]

lemma vkVTerm_value (hO : IsOpen O) (p : O) (V : Fin k → O → ℝ) (hV : ∀ a, Smooth p (V a))
    (i j : Fin n) (a : Fin k) (x : O) (z : Jet n (Fin k ⊕ Fin n) ℝ) :
    (vkVTerm hO p V hV i j a).value x z =
      (1 / 2 : ℝ) * (partialD p i (V a) x * z (Sum.inl a) (unitMI j) +
                     partialD p j (V a) x * z (Sum.inl a) (unitMI i)) := by
  unfold vkVTerm
  rw [Formula.value, firstOrderTerm_value, firstOrderTerm_value]
  ring

/-- The linearized Von Kármán row at a symmetric 2-slot `t = symOfTuple ![i, j]` as a first-order
`Formula` on `Fin k ⊕ Fin n`. -/
def vkFormulaRow (hO : IsOpen O) (p : O) (V : Fin k → O → ℝ) (hV : ∀ a, Smooth p (V a))
    (t : SymSlotP n 2) : Formula (calculus p) (Fin k ⊕ Fin n) :=
  let I := (symOfTuple_surjective t).choose
  let i := I 0
  let j := I 1
  Formula.add (formulaSum ((List.finRange k).map (vkVTerm hO p V hV i j)))
    (Formula.add
      (firstOrderTerm hO p (Sum.inr j) i (fun _ => 1 / 2) (smooth_half_const p))
      (firstOrderTerm hO p (Sum.inr i) j (fun _ => 1 / 2) (smooth_half_const p)))

lemma vkFormulaRow_bound (hO : IsOpen O) (p : O) (V : Fin k → O → ℝ) (hV : ∀ a, Smooth p (V a))
    (t : SymSlotP n 2) : (vkFormulaRow hO p V hV t).bound ≤ 1 := by
  unfold vkFormulaRow
  dsimp only
  simp only [Formula.bound, max_le_iff]
  refine ⟨formulaSum_bound _ ?_, firstOrderTerm_bound .., firstOrderTerm_bound ..⟩
  intro f hf
  rw [List.mem_map] at hf
  obtain ⟨a, _, rfl⟩ := hf
  exact vkVTerm_bound ..

lemma vkFormulaRow_const (hO : IsOpen O) (p : O) (V : Fin k → O → ℝ) (hV : ∀ a, Smooth p (V a))
    (t : SymSlotP n 2) (x : O) (s : Fin k ⊕ Fin n) :
    (vkFormulaRow hO p V hV t).value x (spike s 0) = 0 := by
  unfold vkFormulaRow
  dsimp only
  rw [Formula.value, Formula.value, formulaSum_value,
    firstOrderTerm_const_zero, firstOrderTerm_const_zero, add_zero, add_zero]
  exact List.sum_eq_zero fun r hr => by
    rw [List.mem_map] at hr
    obtain ⟨f, hf, rfl⟩ := hr
    rw [List.mem_map] at hf
    obtain ⟨a, _, rfl⟩ := hf
    exact vkVTerm_const ..

lemma vkFormulaRow_value_lift (hO : IsOpen O) (p : O) (V : Fin k → O → ℝ)
    (hV : ∀ a, Smooth p (V a))
    (dV : Fin k → O → ℝ) (hdV : ∀ a, Smooth p (dV a))
    (dW : Fin n → O → ℝ) (hdW : ∀ j, Smooth p (dW j))
    (t : SymSlotP n 2) (x : O) :
    (vkFormulaRow hO p V hV t).value x (liftAll p (Sum.elim dV dW) x) =
      chartLinVK p V dV dW x ((symOfTuple_surjective t).choose 0)
        ((symOfTuple_surjective t).choose 1) := by
  let I := (symOfTuple_surjective t).choose
  let i := I 0
  let j := I 1
  unfold vkFormulaRow chartLinVK
  dsimp only
  rw [Formula.value, Formula.value, formulaSum_value, firstOrderTerm_value, firstOrderTerm_value]
  have hlV (a : Fin k) (m : Fin n) :
      liftAll p (Sum.elim dV dW) x (Sum.inl a) (unitMI m) = partialD p m (dV a) x :=
    lift_first hO (hdV a) m x
  have hlW (r : Fin n) (m : Fin n) :
      liftAll p (Sum.elim dV dW) x (Sum.inr r) (unitMI m) = partialD p m (dW r) x :=
    lift_first hO (hdW r) m x
  rw [hlW j i, hlW i j, List.map_map]
  have hcongr : List.map
      ((fun f : Formula (calculus p) (Fin k ⊕ Fin n) => f.value x (liftAll p (Sum.elim dV dW) x)) ∘
        vkVTerm hO p V hV i j) (List.finRange k) =
      (List.finRange k).map (fun a =>
        (1 / 2 : ℝ) * (partialD p i (V a) x * partialD p j (dV a) x +
                       partialD p j (V a) x * partialD p i (dV a) x)) := by
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply, vkVTerm_value, hlV]
  rw [hcongr, ← Fin.sum_univ_def, ← Finset.mul_sum]
  ring

/-- Sharp Spencer impossibility theorem for Monge–Ampère / Von Kármán:
if `n ≥ 1` and `k ≤ kThreshold n = n(n - 1)/2`, NO smooth map `V : O → ℝ^k` admits a
finite-order linear differential right inverse for `linVK`. -/
theorem no_right_inverse_le_threshold (hn : 0 < n) (hk : k ≤ kThreshold n)
    (hO : IsOpen O) (p : O) (V : Fin k → O → ℝ) (hV : ∀ a, Smooth p (V a)) :
    ¬ HasChartRightInverseVK p V := by
  rintro ⟨Rv, Rw, hinv⟩
  have hne : Nonempty (SymSlotP n 2) := ⟨symOfTuple ![⟨0, hn⟩, ⟨0, hn⟩]⟩
  have hlt := chart_spencer_lower_bound (r := 1) hO p
    (vkFormulaRow hO p V hV)
    (vkFormulaRow_bound hO p V hV)
    (vkFormulaRow_const hO p V hV)
    (Sum.elim Rv Rw)
    (by
      intro h hh x t
      have hhol := lift_holonomic hO hh
      have hsmV : ∀ a, Smooth p (evalRow p (Rv a) h) := fun a => by
        have hreg := (translateTerms hO (Rv a)).regular (frame hO p) _ hhol.regular 0
        have heq : (fun y => (translateTerms hO (Rv a)).act y (liftAll p h y) 0) =
            evalRow p (Rv a) h := funext fun y => by
          rw [Formula.act_value]
          have htr := translateTerms_eval hO (Rv a) hhol y
          have h0 : (fun t' y' => liftAll p h y' t' 0) = h := funext fun t' => funext fun y' =>
            lift_zero (hh t') hO y'
          rwa [h0] at htr
        rwa [heq] at hreg
      have hsmW : ∀ j, Smooth p (evalRow p (Rw j) h) := fun j => by
        have hreg := (translateTerms hO (Rw j)).regular (frame hO p) _ hhol.regular 0
        have heq : (fun y => (translateTerms hO (Rw j)).act y (liftAll p h y) 0) =
            evalRow p (Rw j) h := funext fun y => by
          rw [Formula.act_value]
          have htr := translateTerms_eval hO (Rw j) hhol y
          have h0 : (fun t' y' => liftAll p h y' t' 0) = h := funext fun t' => funext fun y' =>
            lift_zero (hh t') hO y'
          rwa [h0] at htr
        rwa [heq] at hreg
      have hsum_elim : (fun s => evalRow p (Sum.elim Rv Rw s) h) =
          Sum.elim (fun a => evalRow p (Rv a) h) (fun j => evalRow p (Rw j) h) := by
        funext s; cases s <;> rfl
      rw [hsum_elim, vkFormulaRow_value_lift hO p V hV _ hsmV _ hsmW t x]
      have he := hinv h hh x ((symOfTuple_surjective t).choose 0) ((symOfTuple_surjective t).choose 1)
      have hpair : symOfTuple ![(symOfTuple_surjective t).choose 0,
          (symOfTuple_surjective t).choose 1] = t := by
        have hI : ![(symOfTuple_surjective t).choose 0,
            (symOfTuple_surjective t).choose 1] = (symOfTuple_surjective t).choose := by
          funext idx; fin_cases idx <;> rfl
        rw [hI]
        exact (symOfTuple_surjective t).choose_spec
      rwa [hpair] at he)
  rw [symSlotP_two_card, symDim_two_eq, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hlt
  have hkn := kThreshold_add_n_eq n
  omega

end SpencerLower
end HigherOrderPDE.MongeAmpere
end
