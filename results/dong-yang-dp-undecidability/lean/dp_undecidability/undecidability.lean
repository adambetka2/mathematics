import dp_undecidability.flat_covers

namespace DPUndecidability

open Finset
open scoped Classical
noncomputable section

/-!
# Dong–Yang Problem 2 Undecidability Reduction

Formalizes `docs/results/dp/decision.md` completely:

Given ANY finite group presentation `R = ⟨S | W⟩` and a marked generator `g ∈ S`, we construct
explicitly a finite connected simple graph `G(R, g) = presGraph (extendPres R g)` (adjoining
fresh `h, z` with `z = [g, h]`, `z² = 1`, cyclically reducing relators, and applying the 3-ring
bouquet construction) and prove the exact dichotomy:

1. **Branch 1 (`HasFinActionSeeingGen R g`):**
   - `¬ EventuallyPolynomial (dpMin G)` (equivalently `¬ EventuallyPolynomial (dpMinPartial G)`),
   - `EventuallyLtChrom G` (`dpMin G q < chromCount G q` for all large `q`),
   - `¬ EventuallyEqChrom G`.
2. **Branch 2 (`¬ HasFinActionSeeingGen R g`):**
   - `EventuallyEqChrom G` (`dpMin G q = chromCount G q` for all large `q`),
   - `EventuallyPolynomial (dpMin G)`,
   - `¬ EventuallyLtChrom G`.

Together with Bridson–Wilton Theorem A (undecidability of having a nontrivial finite quotient),
this reduces the undecidable marked-generator finite-image problem to all three graph decision
problems of Dong–Yang Problem 2 (eventual polynomiality, eventual equality with the chromatic
polynomial, and eventual strict inequality below it).
-/

/-- `Equiv.permCongr` packaged as a group homomorphism `Perm α →* Perm β`. -/
def permCongrHom {α β : Type*} (e : α ≃ β) : Equiv.Perm α →* Equiv.Perm β where
  toFun := e.permCongr
  map_one' := by ext y; simp [Equiv.permCongr]
  map_mul' f g := by ext y; simp [Equiv.permCongr]

/-! ## Section 1: Raw finite group presentations and finite-image equivalence -/

/-- An arbitrary finite group presentation `⟨x₀, ..., x_{k-1} | w₀, ..., w_{m-1}⟩`. -/
structure RawPres where
  numGens : ℕ
  numRels : ℕ
  rels : Fin numRels → List (Fin numGens × Bool)

/-- Evaluate a raw signed letter in any group `G`. -/
def evalRawLitG {k : ℕ} {G : Type*} [Group G] (φ : Fin k → G) (l : Fin k × Bool) : G :=
  if l.2 then φ l.1 else (φ l.1)⁻¹

/-- Evaluate a raw word in any group `G` (left-to-right composition, matching `evalWord`). -/
def evalRawWordG {k : ℕ} {G : Type*} [Group G] (φ : Fin k → G) : List (Fin k × Bool) → G
  | [] => 1
  | l :: ws => evalRawWordG φ ws * evalRawLitG φ l

/-- A permutation action of a raw presentation `R` on `Lab q`. -/
def IsRawAction (R : RawPres) {q : ℕ} (ρ : Fin R.numGens → Equiv.Perm (Lab q)) : Prop :=
  ∀ r : Fin R.numRels, evalRawWordG ρ (R.rels r) = 1

/-- Whether `R` has a finite permutation action moving generator `g` nontrivially. -/
def HasFinActionSeeingGen (R : RawPres) (g : Fin R.numGens) : Prop :=
  ∃ (q : ℕ) (ρ : Fin R.numGens → Equiv.Perm (Lab q)), IsRawAction R ρ ∧ ρ g ≠ 1

/-- Equivalence between finite permutation actions seeing `g` and homomorphisms into finite groups
sending `g` to a non-identity element (Cayley representation). -/
theorem hasFinActionSeeingGen_iff_finGroup (R : RawPres) (g : Fin R.numGens) :
    HasFinActionSeeingGen R g ↔
      ∃ (G : Type) (_ : Group G) (_ : Fintype G) (φ : Fin R.numGens → G),
        (∀ r : Fin R.numRels, evalRawWordG φ (R.rels r) = 1) ∧ φ g ≠ 1 := by
  constructor
  · rintro ⟨q, ρ, hact, hne⟩
    exact ⟨Equiv.Perm (Lab q), inferInstance, inferInstance, ρ, hact, hne⟩
  · rintro ⟨G, _, _, φ, hrel, hne⟩
    let q := Fintype.card G
    let e : G ≃ Lab q := Fintype.equivFin G
    let leftPerm : G →* Equiv.Perm (Lab q) :=
      { toFun := fun x => e.permCongr (Equiv.mulLeft x)
        map_one' := by ext y; simp [Equiv.permCongr]
        map_mul' := fun x y => by ext z; simp [Equiv.permCongr] }
    have heval : ∀ w : List (Fin R.numGens × Bool),
        evalRawWordG (fun i => leftPerm (φ i)) w = leftPerm (evalRawWordG φ w) := by
      intro w
      induction w with
      | nil => simp [evalRawWordG]
      | cons l ws ih =>
        rw [evalRawWordG, evalRawWordG, ih, map_mul]
        congr 1
        rcases l with ⟨i, b⟩
        cases b <;> simp [evalRawLitG]
    refine ⟨q, fun i => leftPerm (φ i), fun r => ?_, ?_⟩
    · rw [heval, hrel r, map_one]
    · intro h1
      have hact := Equiv.Perm.ext_iff.mp h1 (e 1)
      have hfeq : φ g * 1 = 1 := by
        simpa [leftPerm, Equiv.permCongr] using hact
      rw [mul_one] at hfeq
      exact hne hfeq

/-! ## Section 2: Eventual DP predicates -/

lemma chromCount_eq_poly {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V) :
    ∃ P : Polynomial ℝ, ∀ q : ℕ, (chromCount G q : ℝ) = P.eval (q : ℝ) := by
  refine ⟨∑ A ∈ (edges G).powerset,
      Polynomial.C ((-1 : ℝ) ^ A.card) * Polynomial.X ^ (comps A).card, fun q => ?_⟩
  rw [chromCount_eq_sum_powerset]
  change _ = Polynomial.evalRingHom (q : ℝ) _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro A _
  simp

lemma eventuallyPolynomial_of_eventuallyEqChrom {V : Type*} [Fintype V] [LinearOrder V]
    (G : FinGraph V) (h : EventuallyEqChrom G) : EventuallyPolynomial (dpMin G) := by
  obtain ⟨Q₀, hQ₀⟩ := h
  obtain ⟨P, hP⟩ := chromCount_eq_poly G
  exact ⟨P, Q₀, fun q hq => by rw [hQ₀ q hq, hP q]⟩

lemma not_eventuallyEqChrom_of_eventuallyLtChrom {V : Type*} [Fintype V] [LinearOrder V]
    (G : FinGraph V) (h : EventuallyLtChrom G) : ¬ EventuallyEqChrom G := by
  rintro ⟨Q₁, h1⟩
  obtain ⟨Q₂, h2⟩ := h
  have := h1 (max Q₁ Q₂) (le_max_left _ _)
  have := h2 (max Q₁ Q₂) (le_max_right _ _)
  omega

lemma not_eventuallyLtChrom_of_eventuallyEqChrom {V : Type*} [Fintype V] [LinearOrder V]
    (G : FinGraph V) (h : EventuallyEqChrom G) : ¬ EventuallyLtChrom G :=
  fun hlt => not_eventuallyEqChrom_of_eventuallyLtChrom G hlt h

/-! ## Section 3: Free and cyclic reduction of words -/

lemma evalLit_inv {k q : ℕ} (ρ : GenSym k → Equiv.Perm (Lab q)) (l : Lit k) :
    evalLit ρ l.inv = (evalLit ρ l)⁻¹ := by
  rcases l with ⟨g, b⟩
  cases b <;> simp [Lit.inv, evalLit, Equiv.Perm.inv_def]

lemma lit_ne_inv {k : ℕ} (l : Lit k) : l ≠ l.inv := by
  rcases l with ⟨g, b⟩
  cases b <;> simp [Lit.inv]

/-- Inductively defined no-adjacent-inverse predicate on a list of signed letters. -/
def AdjReduced {k : ℕ} : List (Lit k) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≠ b.inv ∧ AdjReduced (b :: rest)

lemma adjReduced_append_left {k : ℕ} : ∀ {u v : List (Lit k)}, AdjReduced (u ++ v) → AdjReduced u
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: _ :: _, _, ⟨hne, hrest⟩ => ⟨hne, adjReduced_append_left hrest⟩

lemma adjReduced_dropLast {k : ℕ} (u : List (Lit k)) (h : AdjReduced u) :
    AdjReduced u.dropLast := by
  cases u with
  | nil => simp [AdjReduced]
  | cons a rest =>
    have heq' : (a :: rest).dropLast ++ [(a :: rest).getLast (by simp)] = a :: rest :=
      List.dropLast_append_getLast (List.cons_ne_nil a rest)
    rw [← heq'] at h
    exact adjReduced_append_left h

lemma adjReduced_append_singleton {k : ℕ} : ∀ {u : List (Lit k)} {x : Lit k},
    AdjReduced u → (∀ hne : u ≠ [], u.getLast hne ≠ x.inv) → AdjReduced (u ++ [x])
  | [], _, _, _ => trivial
  | [a], x, _, hlast => ⟨hlast (by simp), trivial⟩
  | a :: b :: rest, x, ⟨hne, hrest⟩, hlast =>
    ⟨hne, adjReduced_append_singleton hrest (fun _ => by simpa using hlast (by simp))⟩

lemma adjReduced_reverse {k : ℕ} : ∀ {u : List (Lit k)}, AdjReduced u → AdjReduced u.reverse
  | [], _ => trivial
  | [a], _ => trivial
  | a :: b :: rest, ⟨hne, hrest⟩ => by
    rw [List.reverse_cons]
    refine adjReduced_append_singleton (adjReduced_reverse hrest) ?_
    intro _
    have hlast : (b :: rest).reverse.getLast (by simp) = b := by
      simp [List.reverse_cons]
    rw [hlast]
    intro heq
    exact hne (by rw [heq, Lit.inv_inv])

lemma adjReduced_getElem {k : ℕ} : ∀ (u : List (Lit k)), AdjReduced u →
    ∀ (i : ℕ) (hi : i + 1 < u.length), u[i]'(by omega) ≠ (u[i + 1]'hi).inv
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | a :: b :: rest, ⟨hne, hrest⟩, i, hi => by
    cases i with
    | zero => exact hne
    | succ i =>
      exact adjReduced_getElem (b :: rest) hrest i (by simp only [List.length_cons] at hi ⊢; omega)

/-- Stack-based free reduction canceling adjacent inverse pairs. -/
def reduceStack {k : ℕ} : List (Lit k) → List (Lit k) → List (Lit k)
  | [], acc => acc.reverse
  | l :: rest, [] => reduceStack rest [l]
  | l :: rest, top :: acc =>
      if l = top.inv then reduceStack rest acc
      else reduceStack rest (l :: top :: acc)

def freeReduce {k : ℕ} (w : List (Lit k)) : List (Lit k) :=
  reduceStack w []

lemma evalWord_reduceStack {k q : ℕ} (ρ : GenSym k → Equiv.Perm (Lab q)) :
    ∀ (w acc : List (Lit k)),
      evalWord ρ (reduceStack w acc) = evalWord ρ w * evalWord ρ acc.reverse
  | [], acc => by simp [reduceStack, evalWord]
  | l :: rest, [] => by
    simp only [reduceStack, List.reverse_nil, evalWord, mul_one]
    rw [evalWord_reduceStack ρ rest [l]]
    simp [evalWord]
  | l :: rest, top :: acc => by
    unfold reduceStack
    split_ifs with h
    · rw [evalWord_reduceStack ρ rest acc]
      simp only [evalWord, List.reverse_cons, evalWord_append, one_mul, mul_assoc]
      rw [h, evalLit_inv]
      simp only [← mul_assoc]
      congr 1
      rw [mul_assoc, inv_mul_cancel, mul_one]
    · rw [evalWord_reduceStack ρ rest (l :: top :: acc)]
      simp only [evalWord, List.reverse_cons, evalWord_append, one_mul, mul_assoc]

lemma evalWord_freeReduce {k q : ℕ} (ρ : GenSym k → Equiv.Perm (Lab q)) (w : List (Lit k)) :
    evalWord ρ (freeReduce w) = evalWord ρ w := by
  simpa [freeReduce, evalWord] using evalWord_reduceStack ρ w []

lemma adjReduced_reduceStack {k : ℕ} :
    ∀ (w acc : List (Lit k)), AdjReduced acc → AdjReduced (reduceStack w acc)
  | [], acc, hacc => adjReduced_reverse hacc
  | l :: rest, [], _ => adjReduced_reduceStack rest [l] trivial
  | l :: rest, top :: acc, hacc => by
    unfold reduceStack
    split_ifs with h
    · apply adjReduced_reduceStack rest acc
      cases acc with
      | nil => trivial
      | cons _ _ => exact hacc.2
    · exact adjReduced_reduceStack rest (l :: top :: acc) ⟨h, hacc⟩

lemma adjReduced_freeReduce {k : ℕ} (w : List (Lit k)) : AdjReduced (freeReduce w) :=
  adjReduced_reduceStack w [] trivial

lemma mem_reduceStack_subset {k : ℕ} :
    ∀ (w acc : List (Lit k)) (x : Lit k), x ∈ reduceStack w acc → x ∈ w ∨ x ∈ acc
  | [], acc, x, hx => Or.inr (List.mem_reverse.mp hx)
  | l :: rest, [], x, hx => by
    rcases mem_reduceStack_subset rest [l] x hx with hr | hl
    · exact Or.inl (List.mem_cons_of_mem l hr)
    · simp only [List.mem_singleton] at hl; exact Or.inl (hl ▸ List.mem_cons_self)
  | l :: rest, top :: acc, x, hx => by
    unfold reduceStack at hx
    split_ifs at hx with h
    · rcases mem_reduceStack_subset rest acc x hx with hr | ha
      · exact Or.inl (List.mem_cons_of_mem l hr)
      · exact Or.inr (List.mem_cons_of_mem top ha)
    · rcases mem_reduceStack_subset rest (l :: top :: acc) x hx with hr | ha
      · exact Or.inl (List.mem_cons_of_mem l hr)
      · rcases List.mem_cons.mp ha with rfl | ha'
        · exact Or.inl List.mem_cons_self
        · exact Or.inr ha'

lemma mem_freeReduce_subset {k : ℕ} {w : List (Lit k)} {x : Lit k} (hx : x ∈ freeReduce w) :
    x ∈ w := by
  rcases mem_reduceStack_subset w [] x hx with hw | hnil
  · exact hw
  · simp at hnil

/-- Peel matching inverse pairs from the front and back of a word to obtain a cyclically reduced word. -/
def peelEnds {k : ℕ} : List (Lit k) → List (Lit k)
  | [] => []
  | [a] => [a]
  | a :: b :: rest =>
      if a = ((b :: rest).getLast (by simp)).inv then
        peelEnds (b :: rest).dropLast
      else
        a :: b :: rest
termination_by u => u.length
decreasing_by
  simp only [List.length_dropLast, List.length_cons]
  omega

/-- Full cyclic reduction: free reduction followed by end-peeling. -/
def cycReduce {k : ℕ} (w : List (Lit k)) : List (Lit k) :=
  peelEnds (freeReduce w)

lemma evalWord_peelEnds_eq_one_iff {k q : ℕ} (ρ : GenSym k → Equiv.Perm (Lab q)) :
    ∀ u : List (Lit k), evalWord ρ (peelEnds u) = 1 ↔ evalWord ρ u = 1 := by
  intro u
  induction hlen : u.length using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    match u with
    | [] => simp [peelEnds]
    | [a] => simp [peelEnds]
    | a :: b :: rest =>
      unfold peelEnds
      split_ifs with h
      · have hlt : (b :: rest).dropLast.length < n := by
          simp only [List.length_dropLast, List.length_cons] at hlen ⊢; omega
        rw [ih _ hlt _ rfl]
        let mid := (b :: rest).dropLast
        let last := (b :: rest).getLast (by simp)
        have hdecomp : b :: rest = mid ++ [last] := (List.dropLast_append_getLast (by simp)).symm
        have heval : evalWord ρ (a :: b :: rest) =
            evalLit ρ last * evalWord ρ mid * (evalLit ρ last)⁻¹ := by
          rw [evalWord, hdecomp, evalWord_append]
          simp only [evalWord, one_mul, h, evalLit_inv, mul_assoc]
          rfl
        rw [heval]
        constructor
        · intro hmid; rw [hmid, mul_one, mul_inv_cancel]
        · intro hconj
          have h1 := congrArg (fun x => (evalLit ρ last)⁻¹ * x * evalLit ρ last) hconj
          simpa [mul_assoc] using h1
      · rfl

lemma evalWord_cycReduce_eq_one_iff {k q : ℕ} (ρ : GenSym k → Equiv.Perm (Lab q))
    (w : List (Lit k)) : evalWord ρ (cycReduce w) = 1 ↔ evalWord ρ w = 1 := by
  unfold cycReduce
  rw [evalWord_peelEnds_eq_one_iff, evalWord_freeReduce]

lemma peelEnds_cyc_reduced {k : ℕ} :
    ∀ u : List (Lit k), AdjReduced u →
      AdjReduced (peelEnds u) ∧
      (∀ (hne : 1 ≤ (peelEnds u).length),
        (peelEnds u)[(peelEnds u).length - 1]'(by omega) ≠ ((peelEnds u)[0]'(by omega)).inv) := by
  intro u
  induction hlen : u.length using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    intro hred
    match u with
    | [] => simp [peelEnds, AdjReduced]
    | [a] =>
      refine ⟨by simp [peelEnds, AdjReduced], fun _ => ?_⟩
      simpa [peelEnds] using lit_ne_inv a
    | a :: b :: rest =>
      unfold peelEnds
      split_ifs with h
      · have hlt : (b :: rest).dropLast.length < n := by
          simp only [List.length_dropLast, List.length_cons] at hlen ⊢; omega
        exact ih _ hlt _ rfl (adjReduced_dropLast (b :: rest) hred.2)
      · refine ⟨hred, fun _ => ?_⟩
        intro heq
        have hlast_eq : (a :: b :: rest)[(a :: b :: rest).length - 1]'(by simp) =
            (b :: rest).getLast (by simp) := by
          rw [List.getLast_eq_getElem]
          simp only [List.length_cons, Nat.add_sub_cancel]
          have hidx : (b :: rest).length = ((b :: rest).length - 1) + 1 := by simp
          have h1 : (a :: b :: rest)[(b :: rest).length]'(by simp) =
              (a :: b :: rest)[((b :: rest).length - 1) + 1]'(by simp) := by
            congr 1
          exact h1.trans (List.getElem_cons_succ ..)
        rw [hlast_eq] at heq
        simp only [List.getElem_cons_zero] at heq
        exact h (by rw [← Lit.inv_inv a, ← heq])

lemma cycReduce_cyc_red {k : ℕ} (w : List (Lit k)) :
    ∀ (i : ℕ) (hi : i < (cycReduce w).length),
      (cycReduce w)[i]'hi ≠
        ((cycReduce w)[(i + 1) % (cycReduce w).length]'(Nat.mod_lt _ (by omega))).inv := by
  obtain ⟨hadj, hwrap⟩ := peelEnds_cyc_reduced (freeReduce w) (adjReduced_freeReduce w)
  intro i hi
  by_cases htop : i + 1 < (cycReduce w).length
  · simpa [Nat.mod_eq_of_lt htop] using adjReduced_getElem (cycReduce w) hadj i htop
  · have heq : i + 1 = (cycReduce w).length := by omega
    have hmod : (i + 1) % (cycReduce w).length = 0 := by rw [heq, Nat.mod_self]
    have hieq : i = (cycReduce w).length - 1 := by omega
    have h1 : 1 ≤ (cycReduce w).length := by omega
    have hw := hwrap h1
    have hL : (cycReduce w)[i]'hi = (cycReduce w)[(cycReduce w).length - 1]'(by omega) := by
      congr 1
    have hR : (cycReduce w)[(i + 1) % (cycReduce w).length]'(Nat.mod_lt _ (by omega)) =
        (cycReduce w)[0]'(by omega) := by
      congr 1
    rw [hL, hR]
    exact hw

lemma mem_peelEnds_subset {k : ℕ} :
    ∀ (u : List (Lit k)) (x : Lit k), x ∈ peelEnds u → x ∈ u := by
  intro u
  induction hlen : u.length using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    intro x hx
    match u with
    | [] => simp [peelEnds] at hx
    | [a] => simpa [peelEnds] using hx
    | a :: b :: rest =>
      unfold peelEnds at hx
      split_ifs at hx with h
      · have hlt : (b :: rest).dropLast.length < n := by
          simp only [List.length_dropLast, List.length_cons] at hlen ⊢; omega
        have hmem := ih _ hlt _ rfl x hx
        have hsub : x ∈ b :: rest := by
          have heq := List.dropLast_append_getLast (List.cons_ne_nil b rest)
          rw [← heq]; exact List.mem_append_left _ hmem
        exact List.mem_cons_of_mem a hsub
      · exact hx

lemma mem_cycReduce_subset {k : ℕ} {w : List (Lit k)} {x : Lit k} (hx : x ∈ cycReduce w) :
    x ∈ w :=
  mem_freeReduce_subset (mem_peelEnds_subset (freeReduce w) x hx)

/-! ## Section 4: The extension `extendPres R g` and its 2-copy action equivalence -/

/-- Lift a raw relator of `R` into `Lit (R.numGens + 1)` using `some (Fin.castSucc i)`. -/
def liftRawWord {k : ℕ} (w : List (Fin k × Bool)) : List (Lit (k + 1)) :=
  w.map fun p => (some (Fin.castSucc p.1), p.2)

lemma evalWord_liftRawWord {k q : ℕ} (ρ : GenSym (k + 1) → Equiv.Perm (Lab q))
    (w : List (Fin k × Bool)) :
    evalWord ρ (liftRawWord w) = evalRawWordG (fun i => ρ (some (Fin.castSucc i))) w := by
  induction w with
  | nil => rfl
  | cons p ws ih =>
    rcases p with ⟨i, b⟩
    change evalWord ρ ((some (Fin.castSucc i), b) :: liftRawWord ws) =
      evalRawWordG (fun j => ρ (some (Fin.castSucc j))) ws *
        evalRawLitG (fun j => ρ (some (Fin.castSucc j))) (i, b)
    rw [evalWord, ih]
    congr 1

/-- The two adjoined relators `z² = 1` and `z⁻¹ g h g⁻¹ h⁻¹ = 1`. -/
def zSqWord (k : ℕ) : List (Lit (k + 1)) :=
  [(none, true), (none, true)]

def commWord {k : ℕ} (g : Fin k) : List (Lit (k + 1)) :=
  [(none, false), (some (Fin.castSucc g), true), (some (Fin.last k), true),
   (some (Fin.castSucc g), false), (some (Fin.last k), false)]

/-- The filtered list of nonempty cyclically reduced relators of `extendPres R g`. -/
def extendRelList (R : RawPres) (g : Fin R.numGens) : List (List (Lit (R.numGens + 1))) :=
  zSqWord R.numGens ::
  commWord g ::
  ((List.ofFn (fun r : Fin R.numRels => cycReduce (liftRawWord (R.rels r)))).filter
    fun w => !w.isEmpty)

/-- The marked presentation `R⁺ = ⟨S, h, z | R, z = [g, h], z² = 1⟩` after cyclic reduction. -/
def extendPres (R : RawPres) (g : Fin R.numGens) : MarkedPres where
  numLong := R.numGens + 1
  numRels := (extendRelList R g).length
  rels r := (extendRelList R g)[r.val]'r.isLt
  rel_nonempty r := by
    rcases r with ⟨idx, hidx⟩
    cases idx with
    | zero => simp [extendRelList, zSqWord]
    | succ idx =>
      cases idx with
      | zero => simp [extendRelList, commWord]
      | succ idx =>
        have hmem : (extendRelList R g)[idx + 2]'hidx ∈
            (List.ofFn (fun r0 : Fin R.numRels => cycReduce (liftRawWord (R.rels r0)))).filter
              (fun w => !w.isEmpty) := by
          have : (extendRelList R g)[idx + 2]'hidx =
              ((List.ofFn (fun r0 : Fin R.numRels => cycReduce (liftRawWord (R.rels r0)))).filter
                (fun w => !w.isEmpty))[idx]'(by simp [extendRelList] at hidx; omega) := rfl
          rw [this]
          exact List.getElem_mem _
        have hne := (List.mem_filter.mp hmem).2
        cases h : (extendRelList R g)[idx + 2]'hidx with
        | nil => simp [h] at hne
        | cons _ _ => simp
  rel_walk_ge7 r := by
    rcases r with ⟨idx, hidx⟩
    cases idx with
    | zero => simp [extendRelList, zSqWord, wordWalk, letterWalk]
    | succ idx =>
      cases idx with
      | zero => simp [extendRelList, commWord, wordWalk, letterWalk]
      | succ idx =>
        have hmem : (extendRelList R g)[idx + 2]'hidx ∈
            (List.ofFn (fun r0 : Fin R.numRels => cycReduce (liftRawWord (R.rels r0)))).filter
              (fun w => !w.isEmpty) := by
          have : (extendRelList R g)[idx + 2]'hidx =
              ((List.ofFn (fun r0 : Fin R.numRels => cycReduce (liftRawWord (R.rels r0)))).filter
                (fun w => !w.isEmpty))[idx]'(by simp [extendRelList] at hidx; omega) := rfl
          rw [this]
          exact List.getElem_mem _
        obtain ⟨hof, hne⟩ := List.mem_filter.mp hmem
        obtain ⟨r0, hr0⟩ := List.mem_ofFn.mp hof
        cases hw : (extendRelList R g)[idx + 2]'hidx with
        | nil => simp [hw] at hne
        | cons l ws =>
          have hl_mem : l ∈ cycReduce (liftRawWord (R.rels r0)) := by
            rw [hr0, hw]; exact List.mem_cons_self
          have hl_lift : l ∈ liftRawWord (R.rels r0) := mem_cycReduce_subset hl_mem
          obtain ⟨p, _, hp⟩ := List.mem_map.mp hl_lift
          simp only [wordWalk, List.flatMap_cons, List.length_append]
          rw [← hp]
          cases p.2 <;> simp [letterWalk]
  rel_cyc_red r := by
    rcases r with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      intro i hi
      simp only [extendRelList, zSqWord, List.getElem_cons_zero, List.length_cons,
        List.length_nil] at hi ⊢
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> simp [Lit.inv]
    | succ idx =>
      cases idx with
      | zero =>
        intro i hi
        simp only [extendRelList, commWord, List.getElem_cons_succ, List.getElem_cons_zero,
          List.length_cons, List.length_nil] at hi ⊢
        have h5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
        rcases h5 with rfl | rfl | rfl | rfl | rfl
        · simp [Lit.inv]
        · intro h; simp [Lit.inv] at h
        · intro h; simp [Lit.inv] at h; exact absurd h.symm (Fin.castSucc_ne_last g)
        · intro h; simp [Lit.inv] at h
        · simp [Lit.inv]
      | succ idx =>
        have hmem : (extendRelList R g)[idx + 2]'hidx ∈
            (List.ofFn (fun r0 : Fin R.numRels => cycReduce (liftRawWord (R.rels r0)))).filter
              (fun w => !w.isEmpty) := by
          have : (extendRelList R g)[idx + 2]'hidx =
              ((List.ofFn (fun r0 : Fin R.numRels => cycReduce (liftRawWord (R.rels r0)))).filter
                (fun w => !w.isEmpty))[idx]'(by simp [extendRelList] at hidx; omega) := rfl
          rw [this]
          exact List.getElem_mem _
        obtain ⟨r0, hr0⟩ := List.mem_ofFn.mp (List.mem_filter.mp hmem).1
        have haux : ∀ (w : List (Lit (R.numGens + 1))),
            cycReduce (liftRawWord (R.rels r0)) = w →
            ∀ (i : ℕ) (hi : i < w.length),
              w[i]'hi ≠ (w[(i + 1) % w.length]'(Nat.mod_lt _ (by omega))).inv := by
          rintro _ rfl
          exact cycReduce_cyc_red (liftRawWord (R.rels r0))
        exact haux _ hr0

/-- Characterization of permutation actions of `extendPres R g`. -/
lemma isAction_extendPres_iff (R : RawPres) (g : Fin R.numGens) {q : ℕ}
    (ρ : GenSym (R.numGens + 1) → Equiv.Perm (Lab q)) :
    IsAction (extendPres R g) ρ ↔
      IsRawAction R (fun i => ρ (some (Fin.castSucc i))) ∧
      ρ none * ρ none = 1 ∧
      ρ none = (ρ (some (Fin.last R.numGens)))⁻¹ * (ρ (some (Fin.castSucc g)))⁻¹ *
        ρ (some (Fin.last R.numGens)) * ρ (some (Fin.castSucc g)) := by
  have hz_eval : evalWord ρ (zSqWord R.numGens) = ρ none * ρ none := by
    simp [zSqWord, evalWord, evalLit]
  have hcomm_eval : evalWord ρ (commWord g) = 1 ↔
      ρ none = (ρ (some (Fin.last R.numGens)))⁻¹ * (ρ (some (Fin.castSucc g)))⁻¹ *
        ρ (some (Fin.last R.numGens)) * ρ (some (Fin.castSucc g)) := by
    simp only [commWord, evalWord, evalLit, Bool.false_eq_true, ↓reduceIte, one_mul,
      ← Equiv.Perm.inv_def, mul_assoc]
    constructor
    · intro h
      have h1 := congrArg (fun x => x * ρ none) h
      simpa [mul_assoc] using h1.symm
    · intro h
      rw [h]
      simp [mul_assoc]
  constructor
  · intro hact
    have h0 : evalWord ρ (zSqWord R.numGens) = 1 := hact ⟨0, by simp [extendPres, extendRelList]⟩
    have h1 : evalWord ρ (commWord g) = 1 := hact ⟨1, by simp [extendPres, extendRelList]⟩
    refine ⟨fun r => ?_, hz_eval ▸ h0, hcomm_eval.mp h1⟩
    rw [← evalWord_liftRawWord ρ (R.rels r), ← evalWord_cycReduce_eq_one_iff]
    generalize hw_eq : cycReduce (liftRawWord (R.rels r)) = w
    by_cases hw : w.isEmpty
    · cases w with
      | nil => rfl
      | cons _ _ => simp at hw
    · have hmem : w ∈ (List.ofFn (fun r0 : Fin R.numRels => cycReduce (liftRawWord (R.rels r0)))).filter
          (fun u => !u.isEmpty) :=
        List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨r, hw_eq⟩, by simp [hw]⟩
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
      have hlt : j + 2 < (extendPres R g).numRels := by
        simp only [extendPres, extendRelList, List.length_cons]; omega
      have hrel := hact ⟨j + 2, hlt⟩
      change evalWord ρ ((extendRelList R g)[j + 2]'hlt) = 1 at hrel
      have hget : (extendRelList R g)[j + 2]'hlt = w := by
        change ((List.ofFn (fun r0 : Fin R.numRels => cycReduce (liftRawWord (R.rels r0)))).filter
          (fun u => !u.isEmpty))[j]'hj = w
        exact hjeq
      rwa [hget] at hrel
  · rintro ⟨hraw, hzsq, hcomm⟩ ⟨idx, hidx⟩
    cases idx with
    | zero => simpa [extendPres, extendRelList, hz_eval] using hzsq
    | succ idx =>
      cases idx with
      | zero => simpa [extendPres, extendRelList] using hcomm_eval.mpr hcomm
      | succ idx =>
        have hidx' : idx < ((List.ofFn (fun r0 : Fin R.numRels =>
            cycReduce (liftRawWord (R.rels r0)))).filter (fun u => !u.isEmpty)).length := by
          simp only [extendPres, extendRelList, List.length_cons] at hidx; omega
        have hmem : (extendRelList R g)[idx + 2]'hidx ∈
            (List.ofFn (fun r0 : Fin R.numRels => cycReduce (liftRawWord (R.rels r0)))).filter
              (fun u => !u.isEmpty) := by
          have : (extendRelList R g)[idx + 2]'hidx =
              ((List.ofFn (fun r0 : Fin R.numRels => cycReduce (liftRawWord (R.rels r0)))).filter
                (fun u => !u.isEmpty))[idx]'hidx' := rfl
          rw [this]
          exact List.getElem_mem _
        obtain ⟨r0, hr0⟩ := List.mem_ofFn.mp (List.mem_filter.mp hmem).1
        change evalWord ρ ((extendRelList R g)[idx + 2]'hidx) = 1
        rw [← hr0, evalWord_cycReduce_eq_one_iff, evalWord_liftRawWord]
        exact hraw r0

/-- **Action-detection equivalence (2-copy transposition trick):** `extendPres R g` has a finite
action with `ρ none ≠ 1` if and only if `R` has a finite action with `ρ₀ g ≠ 1`! -/
theorem exists_action_seeing_z_iff (R : RawPres) (g : Fin R.numGens) :
    (∃ (q : ℕ) (ρ : GenSym (R.numGens + 1) → Equiv.Perm (Lab q)),
        IsAction (extendPres R g) ρ ∧ ρ none ≠ 1) ↔
      HasFinActionSeeingGen R g := by
  constructor
  · rintro ⟨q, ρ, hact, hzne⟩
    obtain ⟨hraw, _, hcomm⟩ := (isAction_extendPres_iff R g ρ).mp hact
    refine ⟨q, fun i => ρ (some (Fin.castSucc i)), hraw, ?_⟩
    intro hg1
    dsimp only at hg1
    apply hzne
    rw [hcomm, hg1]
    simp
  · rintro ⟨q, ρ₀, hraw, hgne⟩
    -- Pick a point `x₀ : Lab q` moved by `ρ₀ g`!
    have hex : ∃ x₀ : Lab q, ρ₀ g x₀ ≠ x₀ := by
      by_contra hall; push Not at hall
      exact hgne (Equiv.Perm.ext hall)
    obtain ⟨x₀, hx₀⟩ := hex
    -- Build the 2-copy action on `Lab q × Bool ≃ Lab (2 * q)`:
    let e : Lab q × Bool ≃ Lab (2 * q) :=
      { toFun := fun p => ⟨p.1.val + if p.2 then q else 0, by have := p.1.isLt; split_ifs <;> omega⟩
        invFun := fun n => (⟨n.val % q, Nat.mod_lt _ (by have := x₀.isLt; omega)⟩, decide (q ≤ n.val))
        left_inv := fun ⟨x, b⟩ => by
          have hx := x.isLt
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero, decide_eq_false (by omega : ¬ q ≤ x.val),
              Nat.mod_eq_of_lt hx]
          | true =>
            simp only [↓reduceIte, decide_eq_true (by omega : q ≤ x.val + q), Nat.add_mod_right,
              Nat.mod_eq_of_lt hx]
        right_inv := fun n => by
          have hn := n.isLt
          apply Fin.ext; dsimp only
          by_cases hq : q ≤ n.val
          · simp only [decide_eq_true hq, ↓reduceIte]
            have : n.val = (n.val - q) + q := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · simp only [decide_eq_false hq, Bool.false_eq_true, ↓reduceIte, add_zero]
            exact Nat.mod_eq_of_lt (by omega) }
    -- Action of original generator `i`: act as `ρ₀ i` on the first coordinate, fixing `Bool`
    let liftP : Equiv.Perm (Lab q) →* Equiv.Perm (Lab q × Bool) :=
      { toFun := fun π =>
          { toFun := fun p => (π p.1, p.2)
            invFun := fun p => (π.symm p.1, p.2)
            left_inv := fun ⟨x, b⟩ => by simp
            right_inv := fun ⟨x, b⟩ => by simp }
        map_one' := by ext ⟨x, b⟩ <;> rfl
        map_mul' := fun π₁ π₂ => by ext ⟨x, b⟩ <;> rfl }
    -- Transposition `h` swapping `(x₀, false) ↔ (x₀, true)` and fixing everything else:
    let hPerm : Equiv.Perm (Lab q × Bool) :=
      { toFun := fun p => if p.1 = x₀ then (x₀, !p.2) else p
        invFun := fun p => if p.1 = x₀ then (x₀, !p.2) else p
        left_inv := fun ⟨x, b⟩ => by by_cases hx : x = x₀ <;> simp [hx]
        right_inv := fun ⟨x, b⟩ => by by_cases hx : x = x₀ <;> simp [hx] }
    have hh_inv : hPerm⁻¹ = hPerm := by ext ⟨x, b⟩ <;> rfl
    let zPerm : Equiv.Perm (Lab q × Bool) :=
      hPerm⁻¹ * (liftP (ρ₀ g))⁻¹ * hPerm * liftP (ρ₀ g)
    have hlift_app : ∀ (π : Equiv.Perm (Lab q)) (x : Lab q) (b : Bool),
        liftP π (x, b) = (π x, b) := fun _ _ _ => rfl
    have hlift_symm : ∀ (π : Equiv.Perm (Lab q)) (x : Lab q) (b : Bool),
        (liftP π).symm (x, b) = (π.symm x, b) := fun _ _ _ => rfl
    have hh_app : ∀ (x : Lab q) (b : Bool),
        hPerm (x, b) = if x = x₀ then (x₀, !b) else (x, b) := fun _ _ => rfl
    have hz_eval : ∀ p : Lab q × Bool,
        zPerm p = if p.1 = x₀ ∨ ρ₀ g p.1 = x₀ then (p.1, !p.2) else p := by
      intro ⟨x, b⟩
      simp only [zPerm, hh_inv, Equiv.Perm.coe_mul, Function.comp_apply]
      change hPerm ((liftP (ρ₀ g)).symm (hPerm (liftP (ρ₀ g) (x, b)))) = _
      rw [hlift_app, hh_app]
      by_cases hgx : ρ₀ g x = x₀
      · have hxne : x ≠ x₀ := fun h => hx₀ (h ▸ hgx)
        have hback : (ρ₀ g).symm x₀ = x := by rw [← hgx, Equiv.symm_apply_apply]
        simp only [hgx, ↓reduceIte, hlift_symm, hback, hh_app, hxne, or_true]
      · by_cases hx : x = x₀
        · subst hx
          simp only [hx₀, ↓reduceIte, hlift_symm, Equiv.symm_apply_apply, hh_app, true_or]
        · simp only [hgx, ↓reduceIte, hlift_symm, Equiv.symm_apply_apply, hh_app, hx, or_self]
    have hz_sq : zPerm * zPerm = 1 := by
      ext ⟨x, b⟩
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id_eq, hz_eval]
        split_ifs <;> simp
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id_eq, hz_eval]
        by_cases h : x = x₀ ∨ ρ₀ g x = x₀ <;> simp [h]
    have hz_ne : zPerm ≠ 1 := by
      intro h1
      have hact := Equiv.Perm.ext_iff.mp h1 (x₀, false)
      rw [hz_eval] at hact
      simp at hact
    -- Conjugate by `e` to `Equiv.Perm (Lab (2 * q))`:
    let ρ : GenSym (R.numGens + 1) → Equiv.Perm (Lab (2 * q)) := fun s =>
      match s with
      | none => permCongrHom e zPerm
      | some j =>
          if hj : j.val < R.numGens then permCongrHom e (liftP (ρ₀ ⟨j.val, hj⟩))
          else permCongrHom e hPerm
    refine ⟨2 * q, ρ, (isAction_extendPres_iff R g ρ).mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · intro r
      have hev : ∀ w : List (Fin R.numGens × Bool),
          evalRawWordG (fun i => ρ (some (Fin.castSucc i))) w =
            permCongrHom e (liftP (evalRawWordG ρ₀ w)) := by
        intro w
        induction w with
        | nil => simp [evalRawWordG]
        | cons p ws ih =>
          rcases p with ⟨i, b⟩
          simp only [evalRawWordG, ih, map_mul]
          congr 1
          cases b with
          | true => simp [evalRawLitG, ρ, i.isLt]
          | false => simp [evalRawLitG, ρ, i.isLt]
      rw [hev, hraw r, map_one, map_one]
    · simp only [ρ, ← map_mul, hz_sq, map_one]
    · have hg_lt : (Fin.castSucc g).val < R.numGens := g.isLt
      have hh_not : ¬ (Fin.last R.numGens).val < R.numGens := by simp
      simp only [ρ, hg_lt, hh_not, ↓reduceDIte, ← map_inv, ← map_mul]
      rfl
    · intro h1
      apply hz_ne
      have h2 : e.permCongr zPerm = e.permCongr 1 := by
        have : permCongrHom e zPerm = permCongrHom e 1 := by simpa [ρ] using h1
        exact this
      exact e.permCongr.injective h2

/-! ## Section 5: Regular block actions and odd-`q` fixed point lower bound -/

/-- Any involution on an odd-sized finite set has at least one fixed point. -/
lemma involution_fixed_point_of_odd {q : ℕ} (hq : q % 2 = 1)
    (π : Equiv.Perm (Lab q)) (hinv : π * π = 1) : 1 ≤ q - moved π := by
  by_contra hlt
  have hmov : moved π = q := by have := moved_le π; omega
  have hnofix : ∀ x : Lab q, π x ≠ x := by
    intro x hfix
    have hnot : x ∉ Finset.univ.filter (fun y : Lab q => π y ≠ y) := by simp [hfix]
    have hsub : Finset.univ.filter (fun y : Lab q => π y ≠ y) ⊆ Finset.univ.erase x :=
      fun y hy => mem_erase.mpr ⟨fun heq => hnot (heq ▸ hy), mem_univ y⟩
    have hcard := card_le_card hsub
    rw [card_erase_of_mem (mem_univ x), Finset.card_univ, Fintype.card_fin] at hcard
    unfold moved at hmov
    have := x.isLt
    omega
  have hpp : ∀ x : Lab q, π (π x) = x := fun x => by
    have := Equiv.Perm.ext_iff.mp hinv x
    simpa [Equiv.Perm.coe_mul] using this
  let A : Finset (Lab q) := Finset.univ.filter (fun x => x < π x)
  let B : Finset (Lab q) := Finset.univ.filter (fun x => π x < x)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hA hB
    exact lt_asymm (mem_filter.mp hA).2 (mem_filter.mp hB).2
  have hunion : A ∪ B = Finset.univ := by
    ext x; simp only [A, B, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (hnofix x).symm
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun x _ => π x) ?_ ?_ ?_
    · intro x hx
      simp only [A, B, mem_filter, mem_univ, true_and] at hx ⊢
      rwa [hpp x]
    · intro x₁ _ x₂ _ heq; exact π.injective heq
    · intro y hy
      refine ⟨π y, ?_, hpp y⟩
      simp only [A, B, mem_filter, mem_univ, true_and] at hy ⊢
      rwa [hpp y]
  have htot : q = A.card + B.card := by
    have := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  omega

/-- Given any action `ρ₀` of `P` with `ρ₀ none ≠ 1` and `ρ₀ none * ρ₀ none = 1`,
there exists `L ≥ 1` such that for EVERY `q : ℕ`, there is an action `ρ` of `P` on `Lab q` with
`ρ none * ρ none = 1` and `q - moved (ρ none) = q % L`. -/
lemma exists_block_action_of_action (P : MarkedPres) {q₀ : ℕ}
    {ρ₀ : GenSym P.numLong → Equiv.Perm (Lab q₀)}
    (hact : IsAction P ρ₀) (hzne : ρ₀ none ≠ 1) (hinv : ρ₀ none * ρ₀ none = 1) :
    ∃ L : ℕ, 1 ≤ L ∧
      ∀ q : ℕ, ∃ ρ : GenSym P.numLong → Equiv.Perm (Lab q),
        IsAction P ρ ∧ ρ none * ρ none = 1 ∧ q - moved (ρ none) = q % L := by
  let G := Equiv.Perm (Lab q₀)
  let L := Fintype.card G
  have hLpos : 1 ≤ L := Fintype.card_pos_iff.mpr ⟨1⟩
  let eG : G ≃ Lab L := Fintype.equivFin G
  let leftP : G →* Equiv.Perm (Lab L) :=
    { toFun := fun x => eG.permCongr (Equiv.mulLeft x)
      map_one' := by ext y; simp [Equiv.permCongr]
      map_mul' := fun x y => by ext z; simp [Equiv.permCongr] }
  let ρL : GenSym P.numLong → Equiv.Perm (Lab L) := fun s => leftP (ρ₀ s)
  have hevalL : ∀ w : List (Lit P.numLong), evalWord ρL w = leftP (evalWord ρ₀ w) := by
    intro w
    induction w with
    | nil => simp [evalWord]
    | cons l ws ih =>
      rw [evalWord, evalWord, ih, map_mul]
      congr 1
      rcases l with ⟨s, b⟩
      cases b with
      | true => rfl
      | false => simp only [evalLit, Bool.false_eq_true, ↓reduceIte, ρL, ← Equiv.Perm.inv_def, map_inv]
  have hL_nofix : ∀ x : Lab L, ρL none x ≠ x := by
    intro x hfix
    have h1 : ρ₀ none * eG.symm x = eG.symm x := by
      have := congrArg eG.symm hfix
      simpa [ρL, leftP, Equiv.permCongr] using this
    exact hzne (mul_eq_right.mp h1)
  refine ⟨L, hLpos, fun q => ?_⟩
  let k := q / L
  let u := q % L
  have hdiv : k * L + u = q := by
    have := Nat.div_add_mod q L
    rw [mul_comm]; exact this
  -- Explicit bijection `(Fin k × Lab L) ⊕ Fin u ≃ Lab q`:
  let eqv : (Fin k × Lab L) ⊕ Fin u ≃ Lab q :=
    { toFun := fun
        | Sum.inl (i, x) => ⟨i.val * L + x.val, by
            have hi := i.isLt; have hx := x.isLt
            have : (i.val + 1) * L ≤ k * L := Nat.mul_le_mul_right L hi
            nlinarith⟩
        | Sum.inr r => ⟨k * L + r.val, by have := r.isLt; omega⟩
      invFun := fun n =>
        if hlt : n.val < k * L then
          Sum.inl (⟨n.val / L, by
            have : n.val / L < (k * L) / L := Nat.div_lt_div_of_lt_of_dvd (dvd_mul_left L k) hlt
            rwa [Nat.mul_div_cancel k (by omega : 0 < L)] at this⟩,
            ⟨n.val % L, Nat.mod_lt _ (by omega)⟩)
        else
          Sum.inr ⟨n.val - k * L, by have := n.isLt; omega⟩
      left_inv := fun s => by
        rcases s with ⟨i, x⟩ | r
        · have hi := i.isLt; have hx := x.isLt
          have hlt : i.val * L + x.val < k * L := by
            have : (i.val + 1) * L ≤ k * L := Nat.mul_le_mul_right L hi
            nlinarith
          simp only [hlt, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq]
          constructor
          · apply Fin.ext; dsimp only
            rw [mul_comm i.val L, Nat.mul_add_div (by omega : 0 < L), Nat.div_eq_of_lt hx, add_zero]
          · apply Fin.ext; dsimp only
            rw [mul_comm i.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
        · have hnot : ¬ (k * L + r.val < k * L) := by omega
          simp only [hnot, ↓reduceDIte, Sum.inr.injEq]
          apply Fin.ext; dsimp only; omega
      right_inv := fun n => by
        apply Fin.ext
        by_cases hlt : n.val < k * L
        · simp only [hlt, ↓reduceDIte]
          have := Nat.div_add_mod n.val L
          rw [mul_comm] at this; exact this
        · simp only [hlt, ↓reduceDIte]
          omega }
  let liftB : Equiv.Perm (Lab L) →* Equiv.Perm ((Fin k × Lab L) ⊕ Fin u) :=
    { toFun := fun π =>
        { toFun := fun
            | Sum.inl (i, x) => Sum.inl (i, π x)
            | Sum.inr r => Sum.inr r
          invFun := fun
            | Sum.inl (i, x) => Sum.inl (i, π.symm x)
            | Sum.inr r => Sum.inr r
          left_inv := fun s => by rcases s with ⟨i, x⟩ | r <;> simp
          right_inv := fun s => by rcases s with ⟨i, x⟩ | r <;> simp }
      map_one' := by ext s; rcases s with ⟨i, x⟩ | r <;> rfl
      map_mul' := fun π₁ π₂ => by ext s; rcases s with ⟨i, x⟩ | r <;> rfl }
  let ρ : GenSym P.numLong → Equiv.Perm (Lab q) := fun s => permCongrHom eqv (liftB (ρL s))
  have heval_q : ∀ w : List (Lit P.numLong),
      evalWord ρ w = permCongrHom eqv (liftB (evalWord ρL w)) := by
    intro w
    induction w with
    | nil => simp [evalWord]
    | cons l ws ih =>
      rw [evalWord, evalWord, ih, map_mul, map_mul]
      congr 1
      rcases l with ⟨s, b⟩
      cases b with
      | true => rfl
      | false =>
        simp only [evalLit, Bool.false_eq_true, ↓reduceIte, ρ, ← Equiv.Perm.inv_def, map_inv]
  refine ⟨ρ, ?_, ?_, ?_⟩
  · intro r
    rw [heval_q, hevalL, hact r, map_one, map_one, map_one]
  · simp only [ρ, ρL, ← map_mul, hinv, map_one]
  · -- Compute `q - moved (ρ none) = u` via bijection `Fin u ≃ fixed points of ρ none`:
    have hfix_card : u = (Finset.univ.filter (fun n : Lab q => ρ none n = n)).card := by
      rw [← Fintype.card_fin u, ← Finset.card_univ]
      refine Finset.card_bij (fun r _ => eqv (Sum.inr r)) ?_ ?_ ?_
      · intro r _
        refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
        simp only [ρ, permCongrHom, MonoidHom.coe_mk, OneHom.coe_mk,
          Equiv.permCongr_apply, Equiv.symm_apply_apply]
        rfl
      · intro r₁ _ r₂ _ heq
        exact Sum.inr.inj (eqv.injective heq)
      · intro n hn
        have hfn := congrArg eqv.symm (mem_filter.mp hn).2
        simp only [ρ, permCongrHom, MonoidHom.coe_mk, OneHom.coe_mk,
          Equiv.permCongr_apply, Equiv.symm_apply_apply] at hfn
        cases hsym : eqv.symm n with
        | inr r => exact ⟨r, mem_univ r, eqv.symm.injective (by simp [hsym])⟩
        | inl p =>
          exfalso
          rw [hsym] at hfn
          exact hL_nofix p.2 (Prod.mk.inj (Sum.inl.inj hfn)).2
    have hsplit : (Finset.univ.filter (fun n : Lab q => ρ none n = n)).card + moved (ρ none) = q := by
      unfold moved
      have hdisj : Disjoint (Finset.univ.filter (fun n : Lab q => ρ none n = n))
          (Finset.univ.filter (fun n : Lab q => ρ none n ≠ n)) := by
        rw [Finset.disjoint_left]
        intro n h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hunion : Finset.univ.filter (fun n : Lab q => ρ none n = n) ∪
          Finset.univ.filter (fun n : Lab q => ρ none n ≠ n) = Finset.univ := by
        ext n; simp [em]
      have := congrArg Finset.card hunion
      rw [card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at this
      exact this
    omega

/-! ## Section 6: Canonical cover identity and exact Dong–Yang Problem 2 dichotomy -/

lemma coverOfAction_one_eq_canonical (P : MarkedPres) (q : ℕ) :
    dpCount (coverOfAction P (fun _ => (1 : Equiv.Perm (Lab q)))) = chromCount (presGraph P) q := by
  unfold chromCount
  have hbouq1 : ∀ a b : BouquetV P.numLong, bouquetTrans (fun _ => (1 : Equiv.Perm (Lab q))) a b = 1 := by
    intro a b
    cases a <;> cases b <;> simp [bouquetTrans, ← Equiv.Perm.inv_def]
  have hpre1 : ∀ (r : Fin P.numRels) (m : ℕ),
      prefixTrans P (fun _ => (1 : Equiv.Perm (Lab q))) r m = 1 := by
    intro r m
    induction m with
    | zero => rfl
    | succ m ih =>
      unfold prefixTrans
      split_ifs with h
      · rw [ih, mul_one]; exact hbouq1 _ _
      · exact ih
  have heq : ∀ {u v : PresV P} (h : (presGraph P).adj u v),
      (coverOfAction P (fun _ => (1 : Equiv.Perm (Lab q)))).trans h =
        (canonicalCover (presGraph P) q).trans h := by
    intro u v h
    change coverOfActionMap P (fun _ => (1 : Equiv.Perm (Lab q))) u v = 1
    cases u <;> cases v <;> simp [coverOfActionMap, hbouq1, hpre1, ← Equiv.Perm.inv_def]
  have hiff : ∀ x : PresV P → Lab q,
      Proper (coverOfAction P (fun _ => (1 : Equiv.Perm (Lab q)))) x ↔
      Proper (canonicalCover (presGraph P) q) x := by
    intro x
    unfold Proper
    constructor <;> intro hx u v h <;> simpa only [heq h] using hx h
  unfold dpCount
  convert Fintype.card_congr (Equiv.subtypeEquivRight hiff)

/-- **Branch 1 (`HasFinActionSeeingGen R g`):**
`dpMin (presGraph (extendPres R g))` is NOT eventually a polynomial, is eventually strictly below
the chromatic polynomial, and is NOT eventually equal to the chromatic polynomial! -/
theorem branch1_of_seeing_gen (R : RawPres) (g : Fin R.numGens)
    (hsee : HasFinActionSeeingGen R g) :
    ¬ EventuallyPolynomial (dpMin (presGraph (extendPres R g))) ∧
    EventuallyLtChrom (presGraph (extendPres R g)) ∧
    ¬ EventuallyEqChrom (presGraph (extendPres R g)) := by
  let P := extendPres R g
  let G := presGraph P
  let n := Fintype.card (PresV P)
  let E := (edges G).card
  let C : ℝ := (2 ^ E : ℝ)
  have hCpos : 1 ≤ C := by
    dsimp only [C]
    have : 1 ≤ 2 ^ E := Nat.one_le_pow E 2 (by omega)
    exact_mod_cast this
  have hn10 : 10 ≤ n := by
    change 10 ≤ Fintype.card (PresV P)
    rw [card_presV]
    have hlong : 1 ≤ P.numLong := by simp [P, extendPres]
    omega
  have hn4 : 4 ≤ n := by omega
  have hn5 : 5 ≤ n := by omega
  -- Extract a finite action `ρ₀` of `P` seeing `z`, then regular block actions of period `L ≥ 1`:
  obtain ⟨q₀, ρ₀, hact₀, hzne₀⟩ := (exists_action_seeing_z_iff R g).mpr hsee
  have hinv₀ : ρ₀ none * ρ₀ none = 1 := ((isAction_extendPres_iff R g ρ₀).mp hact₀).2.1
  obtain ⟨L, hLpos, hblock⟩ := exists_block_action_of_action P hact₀ hzne₀ hinv₀
  let B : Polynomial ℝ := basePoly G (isZTriv P)
  -- Uniform lower bound on ALL covers `σ` for `q > 3 * 2^E` and `q ≥ 4 * 2^E`:
  -- Every cover either is flat (and obeys `flat_rank4_of_involution`) or nonflat (`> chromCount`)!
  have hchrom_est : ∀ q : ℕ, 1 ≤ q →
      |(chromCount G q : ℝ) - (B.eval (q : ℝ) + (q : ℝ) * (q : ℝ) ^ (n - 4))| ≤
        C * ((q : ℝ) + 1) * (q : ℝ) ^ (n - 5) := by
    intro q hq1
    have hact1 : IsAction P (fun _ => (1 : Equiv.Perm (Lab q))) := by
      refine (isAction_extendPres_iff R g _).mpr ⟨fun r => ?_, by simp, by simp⟩
      induction R.rels r with
      | nil => rfl
      | cons p ws ih =>
        rcases p with ⟨i, b⟩
        cases b <;> simp [evalRawWordG, evalRawLitG, ih]
    have h := flat_rank4_of_involution P hn5 hq1 hact1 (by simp)
    rw [coverOfAction_one_eq_canonical, moved_one, Nat.sub_zero] at h
    exact h
  have hflat_est : ∀ {q : ℕ} (hq1 : 1 ≤ q) (σ : Cover G q), IsFlat G σ →
      let f : ℕ := q - moved (actionOfCover P σ none)
      |(dpCount σ : ℝ) - (B.eval (q : ℝ) + (f : ℝ) * (q : ℝ) ^ (n - 4))| ≤
        C * ((f : ℝ) + 1) * (q : ℝ) ^ (n - 5) := by
    intro q hq1 σ hfl
    have ⟨hact, hgau⟩ := gauge_eq_coverOfAction P σ hfl
    have hinv : actionOfCover P σ none * actionOfCover P σ none = 1 :=
      ((isAction_extendPres_iff R g _).mp hact).2.1
    have heq_cnt : dpCount σ = dpCount (coverOfAction P (actionOfCover P σ)) :=
      dpCount_eq_coverOfAction P σ hfl
    rw [heq_cnt]
    exact flat_rank4_of_involution P hn5 hq1 hact hinv
  have hnonflat_gt : ∀ {q : ℕ}, 3 * 2 ^ E < q → ∀ σ : Cover G q, ¬ IsFlat G σ →
      chromCount G q < dpCount σ := fun hq σ hnf =>
    uniform_nonflat_exclusion G (presGraph_isK4Free P) hn4
      (presGraph_chordlessSquares_card_le_one P) σ hnf hq
  -- Upper bound on `dpMin G q` from `hblock q`:
  have hmin_le_block : ∀ q : ℕ, 1 ≤ q →
      (dpMin G q : ℝ) ≤ B.eval (q : ℝ) + ((q % L : ℕ) : ℝ) * (q : ℝ) ^ (n - 4) +
        C * (((q % L : ℕ) : ℝ) + 1) * (q : ℝ) ^ (n - 5) := by
    intro q hq1
    obtain ⟨ρ, hact, hinv, hmod⟩ := hblock q
    have hle : (dpMin G q : ℝ) ≤ (dpCount (coverOfAction P ρ) : ℝ) := by
      exact_mod_cast dpMin_le (coverOfAction P ρ)
    have hest := flat_rank4_of_involution P hn5 hq1 hact hinv
    rw [hmod] at hest
    have habs := (abs_le.mp hest).2
    linarith
  -- Step 1: `EventuallyLtChrom G`!
  have hlt_chrom : EventuallyLtChrom G := by
    let Q₀ : ℕ := max (L + 1) (4 * 2 ^ E * (L + 2) + 10)
    refine ⟨Q₀, fun q hq => ?_⟩
    have hq1 : 1 ≤ q := by omega
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hpow5_pos : (0 : ℝ) < (q : ℝ) ^ (n - 5) := pow_pos hqpos _
    have hpow4 : (q : ℝ) ^ (n - 4) = (q : ℝ) * (q : ℝ) ^ (n - 5) := by
      conv_lhs => rw [show n - 4 = (n - 5) + 1 by omega, pow_succ']
    have hmod_le : ((q % L : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (Nat.mod_lt q (by omega)).le
    have hub := hmin_le_block q hq1
    have hch := (abs_le.mp (hchrom_est q hq1)).1
    have hqbig : (4 : ℝ) * C * ((L : ℝ) + 2) + 10 ≤ (q : ℝ) := by
      dsimp only [C]
      have h1 : 4 * 2 ^ E * (L + 2) + 10 ≤ q := le_trans (le_max_right _ _) hq
      exact_mod_cast h1
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have h1 : (dpMin G q : ℝ) < (chromCount G q : ℝ) := by
      rw [hpow4] at hub hch
      have hC_bound : C * (((q % L : ℕ) : ℝ) + 1) ≤ C * ((L : ℝ) + 1) := by
        nlinarith only [hCpos, hmod_le]
      have hL_bound : ((q % L : ℕ) : ℝ) * (q : ℝ) ≤ (L : ℝ) * (q : ℝ) := by
        nlinarith only [hqpos, hmod_le]
      have hgap : (L : ℝ) * (q : ℝ) + C * ((L : ℝ) + 1) + C * ((q : ℝ) + 1) < (q : ℝ) * (q : ℝ) := by
        have h1 : (L : ℝ) + C + C * ((L : ℝ) + 2) < (q : ℝ) := by
          nlinarith only [hCpos, hL0, hqbig]
        have h2 : (1 : ℝ) ≤ (q : ℝ) := by nlinarith only [hCpos, hL0, hqbig]
        have h3 : ((L : ℝ) + C) * (q : ℝ) + C * ((L : ℝ) + 2) * (q : ℝ) < (q : ℝ) * (q : ℝ) := by
          nlinarith only [h1, h2]
        have h4 : C * ((L : ℝ) + 2) ≤ C * ((L : ℝ) + 2) * (q : ℝ) :=
          le_mul_of_one_le_right (by positivity) h2
        linarith only [h3, h4]
      have hdiff : ((L : ℝ) * (q : ℝ) + C * ((L : ℝ) + 1)) * (q : ℝ) ^ (n - 5) <
          ((q : ℝ) * (q : ℝ) - C * ((q : ℝ) + 1)) * (q : ℝ) ^ (n - 5) :=
        mul_lt_mul_of_pos_right (by linarith only [hgap]) hpow5_pos
      have hub' : (dpMin G q : ℝ) ≤ B.eval (q : ℝ) +
          ((L : ℝ) * (q : ℝ) + C * ((L : ℝ) + 1)) * (q : ℝ) ^ (n - 5) := by
        nlinarith only [hub, hC_bound, hL_bound, hpow5_pos]
      have hch' : B.eval (q : ℝ) +
          ((q : ℝ) * (q : ℝ) - C * ((q : ℝ) + 1)) * (q : ℝ) ^ (n - 5) ≤ (chromCount G q : ℝ) := by
        linarith only [hch]
      linarith only [hub', hch', hdiff]
    exact_mod_cast h1
  -- Step 2: `¬ EventuallyPolynomial (dpMin G)` via `not_poly_of_two_asymptotics`!
  have hnot_poly : ¬ EventuallyPolynomial (dpMin G) := by
    refine not_poly_of_two_asymptotics (f := dpMin G) (B := B) (k := n - 5) (C := C) (c := (1 : ℝ) / 2)
      (by norm_num) ?_ ?_
    · -- Infinitely many `q = m * L`: `|dpMin q - B.eval q| ≤ C * q^(n-5)`!
      intro M
      let m := max M (4 * 2 ^ E + 10)
      let q := m * L
      have hqm : M ≤ q := by
        have h1 : M ≤ m := le_max_left _ _
        calc M ≤ m := h1
          _ = m * 1 := (mul_one m).symm
          _ ≤ m * L := Nat.mul_le_mul_left m hLpos
      have hqbig : 4 * 2 ^ E + 10 ≤ q := by
        have h1 : 4 * 2 ^ E + 10 ≤ m := le_max_right _ _
        calc 4 * 2 ^ E + 10 ≤ m := h1
          _ = m * 1 := (mul_one m).symm
          _ ≤ m * L := Nat.mul_le_mul_left m hLpos
      have hq1 : 1 ≤ q := by omega
      have hq_mod : q % L = 0 := Nat.mul_mod_left m L
      refine ⟨q, hqm, abs_le.mpr ⟨?_, ?_⟩⟩
      · -- Lower bound: EVERY cover `σ` satisfies `dpCount σ ≥ B.eval q - C * q^(n-5)`!
        obtain ⟨σ, hσ_eq⟩ := exists_minimizer G q
        rw [← hσ_eq]
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        have hpow5_pos : (0 : ℝ) < (q : ℝ) ^ (n - 5) := pow_pos hqpos _
        have hpow4 : (q : ℝ) ^ (n - 4) = (q : ℝ) * (q : ℝ) ^ (n - 5) := by
          conv_lhs => rw [show n - 4 = (n - 5) + 1 by omega, pow_succ']
        by_cases hfl : IsFlat G σ
        · have hest := (abs_le.mp (hflat_est hq1 σ hfl)).1
          let f : ℕ := q - moved (actionOfCover P σ none)
          have hqC : C ≤ (q : ℝ) := by
            dsimp only [C]
            have : 2 ^ E ≤ q := by omega
            exact_mod_cast this
          have hf0 : (0 : ℝ) ≤ (f : ℝ) := Nat.cast_nonneg f
          have hcoeff : -C ≤ (f : ℝ) * (q : ℝ) - C * ((f : ℝ) + 1) := by
            nlinarith only [hqC, hf0]
          have hmul := mul_le_mul_of_nonneg_right hcoeff hpow5_pos.le
          rw [hpow4] at hest
          linarith only [hest, hmul]
        · have hgt : (chromCount G q : ℝ) < (dpCount σ : ℝ) := by
            exact_mod_cast hnonflat_gt (by omega) σ hfl
          have hch := (abs_le.mp (hchrom_est q hq1)).1
          have hqC : 2 * C ≤ (q : ℝ) := by
            dsimp only [C]
            have : 2 * 2 ^ E ≤ q := by omega
            exact_mod_cast this
          have hcoeff : -C ≤ (q : ℝ) * (q : ℝ) - C * ((q : ℝ) + 1) := by
            nlinarith only [hqC, hCpos]
          have hmul := mul_le_mul_of_nonneg_right hcoeff hpow5_pos.le
          rw [hpow4] at hch
          linarith only [hgt, hch, hmul]
      · -- Upper bound from `hmin_le_block` with `q % L = 0`:
        have hub := hmin_le_block q hq1
        rw [hq_mod] at hub
        simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, mul_one] at hub
        linarith only [hub]
    · -- Infinitely many odd `q = 2 * m + 1`: `dpMin q - B.eval q ≥ (1/2) * q^(n-4)`!
      intro M
      let m := max M (4 * 2 ^ E + 10)
      let q := 2 * m + 1
      have hqm : M ≤ q := by have : M ≤ m := le_max_left _ _; omega
      have hqbig : 8 * 2 ^ E + 20 ≤ q := by have : 4 * 2 ^ E + 10 ≤ m := le_max_right _ _; omega
      have hq1 : 1 ≤ q := by omega
      have hq_odd : q % 2 = 1 := by omega
      have hpow_succ : n - 5 + 1 = n - 4 := by omega
      refine ⟨q, hqm, ?_⟩
      rw [hpow_succ]
      obtain ⟨σ, hσ_eq⟩ := exists_minimizer G q
      rw [← hσ_eq]
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have hpow5_pos : (0 : ℝ) < (q : ℝ) ^ (n - 5) := pow_pos hqpos _
      have hpow4 : (q : ℝ) ^ (n - 4) = (q : ℝ) * (q : ℝ) ^ (n - 5) := by
        conv_lhs => rw [show n - 4 = (n - 5) + 1 by omega, pow_succ']
      have hq4C : 4 * C ≤ (q : ℝ) := by
        dsimp only [C]
        have : 4 * 2 ^ E ≤ q := by omega
        exact_mod_cast this
      by_cases hfl : IsFlat G σ
      · have ⟨hact, _⟩ := gauge_eq_coverOfAction P σ hfl
        have hinv : actionOfCover P σ none * actionOfCover P σ none = 1 :=
          ((isAction_extendPres_iff R g _).mp hact).2.1
        have hf1 : 1 ≤ q - moved (actionOfCover P σ none) :=
          involution_fixed_point_of_odd hq_odd (actionOfCover P σ none) hinv
        have hf1' : (1 : ℝ) ≤ ((q - moved (actionOfCover P σ none) : ℕ) : ℝ) := by
          exact_mod_cast hf1
        have hest := (abs_le.mp (hflat_est hq1 σ hfl)).1
        have hcoeff : (1 : ℝ) / 2 * (q : ℝ) ≤
            ((q - moved (actionOfCover P σ none) : ℕ) : ℝ) * (q : ℝ) -
              C * (((q - moved (actionOfCover P σ none) : ℕ) : ℝ) + 1) := by
          nlinarith only [hq4C, hCpos, hf1']
        have hmul := mul_le_mul_of_nonneg_right hcoeff hpow5_pos.le
        rw [hpow4] at hest ⊢
        linarith only [hest, hmul]
      · have hgt : (chromCount G q : ℝ) < (dpCount σ : ℝ) := by
          exact_mod_cast hnonflat_gt (by omega) σ hfl
        have hch := (abs_le.mp (hchrom_est q hq1)).1
        have hcoeff : (1 : ℝ) / 2 * (q : ℝ) ≤ (q : ℝ) * (q : ℝ) - C * ((q : ℝ) + 1) := by
          nlinarith only [hq4C, hCpos]
        have hmul := mul_le_mul_of_nonneg_right hcoeff hpow5_pos.le
        rw [hpow4] at hch ⊢
        linarith only [hgt, hch, hmul]
  exact ⟨hnot_poly, hlt_chrom, not_eventuallyEqChrom_of_eventuallyLtChrom G hlt_chrom⟩

/-- **Branch 2 (`¬ HasFinActionSeeingGen R g`):**
`dpMin (presGraph (extendPres R g))` is eventually EQUAL to the chromatic polynomial, is therefore
eventually a polynomial, and is NOT eventually strictly below the chromatic polynomial! -/
theorem branch2_of_not_seeing_gen (R : RawPres) (g : Fin R.numGens)
    (hnot : ¬ HasFinActionSeeingGen R g) :
    EventuallyEqChrom (presGraph (extendPres R g)) ∧
    EventuallyPolynomial (dpMin (presGraph (extendPres R g))) ∧
    ¬ EventuallyLtChrom (presGraph (extendPres R g)) := by
  let P := extendPres R g
  let G := presGraph P
  let n := Fintype.card (PresV P)
  let E := (edges G).card
  have hn10 : 10 ≤ n := by
    change 10 ≤ Fintype.card (PresV P)
    rw [card_presV]
    have hlong : 1 ≤ P.numLong := by simp [P, extendPres]
    omega
  have hn4 : 4 ≤ n := by omega
  have hn8 : 8 ≤ n := by omega
  let T1 : ℕ := 3 * 2 ^ E
  let T2 : ℕ := 2 ^ E * (E * (2 * n + 1) * (1 + ∑ r : Fin P.numRels, P.walkLen r))
  have heq_chrom : EventuallyEqChrom G := by
    refine ⟨max T1 T2 + 1, fun q hq => ?_⟩
    apply le_antisymm
    · exact dpMin_le (canonicalCover G q)
    · obtain ⟨σ, hσ_eq⟩ := exists_minimizer G q
      rw [← hσ_eq]
      by_cases hfl : IsFlat G σ
      · obtain ⟨hact, _⟩ := gauge_eq_coverOfAction P σ hfl
        let ρ := actionOfCover P σ
        have hz1 : ρ none = 1 := by
          by_contra hne
          exact hnot ((exists_action_seeing_z_iff R g).mp ⟨q, ρ, hact, hne⟩)
        rw [dpCount_eq_coverOfAction P σ hfl]
        by_cases hall : ∀ i : Fin P.numLong, ρ (some i) = 1
        · have hρ1 : ρ = fun _ => 1 := by
            funext s
            cases s with
            | none => exact hz1
            | some i => exact hall i
          change chromCount G q ≤ dpCount (coverOfAction P ρ)
          rw [hρ1, coverOfAction_one_eq_canonical]
        · push Not at hall
          have hq_gt : 2 ^ (edges (presGraph P)).card *
              ((edges (presGraph P)).card * (2 * Fintype.card (PresV P) + 1) *
                (1 + ∑ r : Fin P.numRels, P.walkLen r)) < q := by
            have : T2 < q := by omega
            exact this
          have hlt := branch2_of_rho_z_one P hn8 hact hz1 hall hq_gt
          exact hlt.le
      · have hq_gt : 3 * 2 ^ (edges G).card < q := by
          have : T1 < q := by omega
          exact this
        have hlt := uniform_nonflat_exclusion G (presGraph_isK4Free P) hn4
          (presGraph_chordlessSquares_card_le_one P) σ hfl hq_gt
        exact hlt.le
  exact ⟨heq_chrom, eventuallyPolynomial_of_eventuallyEqChrom G heq_chrom,
    not_eventuallyLtChrom_of_eventuallyEqChrom G heq_chrom⟩

/-- **Master Theorem (Dong–Yang Problem 2 Reduction):**
For every finite presentation `R` and marked generator `g`, the finite connected simple graph
`G = presGraph (extendPres R g)` simultaneously reduces `HasFinActionSeeingGen R g` to:
1. `¬ EventuallyPolynomial (dpMin G)` (and `¬ EventuallyPolynomial (dpMinPartial G)`),
2. `EventuallyLtChrom G`, and
3. `¬ EventuallyEqChrom G`! -/
theorem dong_yang_problem2_reduction (R : RawPres) (g : Fin R.numGens) :
    (HasFinActionSeeingGen R g ↔ ¬ EventuallyPolynomial (dpMin (presGraph (extendPres R g)))) ∧
    (HasFinActionSeeingGen R g ↔ ¬ EventuallyPolynomial (dpMinPartial (presGraph (extendPres R g)))) ∧
    (HasFinActionSeeingGen R g ↔ EventuallyLtChrom (presGraph (extendPres R g))) ∧
    (HasFinActionSeeingGen R g ↔ ¬ EventuallyEqChrom (presGraph (extendPres R g))) := by
  have hpart : dpMinPartial (presGraph (extendPres R g)) = dpMin (presGraph (extendPres R g)) := by
    funext q; exact dpMinPartial_eq_dpMin (presGraph (extendPres R g)) q
  rw [hpart]
  by_cases h : HasFinActionSeeingGen R g
  · obtain ⟨hnp, hlt, hne⟩ := branch1_of_seeing_gen R g h
    exact ⟨⟨fun _ => hnp, fun _ => h⟩, ⟨fun _ => hnp, fun _ => h⟩,
           ⟨fun _ => hlt, fun _ => h⟩, ⟨fun _ => hne, fun _ => h⟩⟩
  · obtain ⟨heq, hp, hnlt⟩ := branch2_of_not_seeing_gen R g h
    exact ⟨⟨fun h' => False.elim (h h'), fun hnp => False.elim (hnp hp)⟩,
           ⟨fun h' => False.elim (h h'), fun hnp => False.elim (hnp hp)⟩,
           ⟨fun h' => False.elim (h h'), fun hlt => False.elim (hnlt hlt)⟩,
           ⟨fun h' => False.elim (h h'), fun hne => False.elim (hne heq)⟩⟩

end
end DPUndecidability
