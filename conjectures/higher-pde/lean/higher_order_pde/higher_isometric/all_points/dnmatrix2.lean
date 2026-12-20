module

public import higher_order_pde.higher_isometric.all_points.dndescent

@[expose] public section

/-!
Douglis–Nirenberg prolongation matrix for `n = 2` (`Psi2` on `ℝ² → ℝ^q`, `D = 2, w = 2`):

1. Fast pure computable `ℕ`/`ℤ`/`Bool` coefficient tables (`coeffT2Int`, `coeffT4Int`, `cHigh`,
   `cE0`, `cE1`) and kernel-checked identities via definitional `Bool` reduction `rfl`
   (zero `native_decide`, replays in milliseconds in all 4 paranoid kernels):
   - `RED_HIGH` (57 nonzeros, denom 12): expresses all 35 non-pivot DN-weight-`≥ 3` columns as
     integer combinations of the 31 pivot columns `pivCol`.
   - `LEFT_INV` (85 nonzeros, denom 36): certifies `cE0` has full column rank 39 (`W(u) = 0 → u = 0`).
   - `Q_SWAP` (59 nonzeros, denom 12): exact involution `Q² = I₃₉` relating `cE1` to coordinate-swapped `cE0`.
   - Exact 1-to-4-term row syzygies of `cE0` (Facts 1–3) used in `exclusion2.lean`.
2. Exact algebraic bridge connecting `wordDT2 a b (F_Psi2 2 q r)` to `coeffT2Int` / `coeffT4Int`
   (including permutation invariance of `gramSum` under `repT`).
3. Polynomial pencil `dnMatrix2 q ξ` (`6q × 39`), its `L`-valued specialization `dnMatrix2L p ξ`,
   coordinate swap `swapPoint p`, and Cramer contradiction lift `clearsDN_contradiction_of_dn39`.
-/

set_option autoImplicit false

open scoped BigOperators
open MvPolynomial Matrix
open Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Descent
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.AllPoints

/-! ### 1. Fast Pure Computable `ℤ` Tables and Kernel-Checked Identities -/

section ComputableTables

/-- Flat structurally recursive universal quantifier over `Fin m` (zero nested closures). -/
def allFinAux (m : ℕ) (p : Fin m → Bool) : (k : ℕ) → k ≤ m → Bool
  | 0, _ => true
  | k + 1, hk => p ⟨k, hk⟩ && allFinAux m p k (Nat.le_of_lt hk)

def allFin (m : ℕ) (p : Fin m → Bool) : Bool :=
  allFinAux m p m (Nat.le_refl m)

lemma allFinAux_eq_true {m : ℕ} {p : Fin m → Bool} {k : ℕ} {hk : k ≤ m}
    (h : allFinAux m p k hk = true) {i : Fin m} (hi : i.val < k) :
    p i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [allFinAux, Bool.and_eq_true] at h
    by_cases he : i.val = k
    · have : i = ⟨k, hk⟩ := Fin.ext he
      rw [this]; exact h.1
    · exact ih h.2 (by omega)

lemma allFin_eq_true {m : ℕ} {p : Fin m → Bool} (h : allFin m p = true) (i : Fin m) :
    p i = true :=
  allFinAux_eq_true h i.isLt

/-- Sparse integer dot product over a list of `(index, coeff)` pairs. -/
def sparseSum {α : Type} (terms : List (α × Int)) (f : α → Int) : Int :=
  match terms with
  | [] => 0
  | (a, c) :: rest => c * f a + sparseSum rest f

lemma sparseSum_cast {α R : Type} [CommRing R] (terms : List (α × Int)) (f : α → Int) :
    (sparseSum terms f : R) = (terms.map fun p => (p.2 : R) * (f p.1 : R)).sum := by
  induction terms with
  | nil => simp [sparseSum]
  | cons p rest ih => simp [sparseSum, ih]

/-- O(1) lookup table for `Nat.choose a b` when `a ≤ 4`. -/
def binom4 : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ => 0
  | 1, 1 => 1
  | 2, 1 => 2
  | 2, 2 => 1
  | 3, 1 => 3
  | 3, 2 => 3
  | 3, 3 => 1
  | 4, 1 => 4
  | 4, 2 => 6
  | 4, 3 => 4
  | 4, 4 => 1
  | _, _ => 0

lemma binom4_eq_choose {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ a) :
    binom4 a b = Nat.choose a b := by
  have : b ≤ 4 := by omega
  interval_cases a <;> interval_cases b <;> first | omega | rfl

/-- Pure `ℕ` unit indicators (`0 ↦ (1,0)`, `1 ↦ (0,1)`). -/
def e0n (k : ℕ) : ℕ := if Nat.beq k 0 then 1 else 0
def e1n (k : ℕ) : ℕ := if Nat.beq k 1 then 1 else 0

/-- Coordinate unit helpers on `Fin 2`. -/
def e0 (i : Fin 2) : ℕ := e0n i.val
def e1 (i : Fin 2) : ℕ := e1n i.val

/-- The 6 prolongation multi-indices `α` with `deg α ≤ 2`. -/
def ball2 (ai : Fin 6) : ℕ × ℕ :=
  match ai.val with
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 1)
  | 3 => (2, 0)
  | 4 => (1, 1)
  | _ => (0, 2)

/-- Involution swapping coordinates `0 ↔ 1` on `Fin 6`. -/
def swapBall (ai : Fin 6) : Fin 6 :=
  match ai.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨5, by decide⟩
  | 4 => ⟨4, by decide⟩
  | _ => ⟨3, by decide⟩

/-- The 14 multi-indices `γ` with `1 ≤ deg γ ≤ 4`. -/
def j4Pair (gi : Fin 14) : ℕ × ℕ :=
  match gi.val with
  | 0  => (1, 0)
  | 1  => (0, 1)
  | 2  => (2, 0)
  | 3  => (1, 1)
  | 4  => (0, 2)
  | 5  => (3, 0)
  | 6  => (2, 1)
  | 7  => (1, 2)
  | 8  => (0, 3)
  | 9  => (4, 0)
  | 10 => (3, 1)
  | 11 => (2, 2)
  | 12 => (1, 3)
  | _  => (0, 4)

/-- Involution swapping coordinates `0 ↔ 1` on `Fin 14`. -/
def swapJ4 (gi : Fin 14) : Fin 14 :=
  match gi.val with
  | 0  => ⟨1, by decide⟩
  | 1  => ⟨0, by decide⟩
  | 2  => ⟨4, by decide⟩
  | 3  => ⟨3, by decide⟩
  | 4  => ⟨2, by decide⟩
  | 5  => ⟨8, by decide⟩
  | 6  => ⟨7, by decide⟩
  | 7  => ⟨6, by decide⟩
  | 8  => ⟨5, by decide⟩
  | 9  => ⟨13, by decide⟩
  | 10 => ⟨12, by decide⟩
  | 11 => ⟨11, by decide⟩
  | 12 => ⟨10, by decide⟩
  | _  => ⟨9, by decide⟩

lemma swapBall_swapBall (ai : Fin 6) : swapBall (swapBall ai) = ai := by
  fin_cases ai <;> rfl

lemma swapJ4_swapJ4 (gi : Fin 14) : swapJ4 (swapJ4 gi) = gi := by
  fin_cases gi <;> rfl

/-- Canonical ordered pairs representing the 3 symmetric 2-slots on `Fin 2`. -/
def sym2PairNat (ti : Fin 3) : ℕ × ℕ :=
  match ti.val with
  | 0 => (0, 0)
  | 1 => (0, 1)
  | _ => (1, 1)

def sym2Pair (ti : Fin 3) : Fin 2 × Fin 2 :=
  match ti.val with
  | 0 => (0, 0)
  | 1 => (0, 1)
  | _ => (1, 1)

/-- Canonical ordered 4-tuples (flat `ℕ × ℕ × ℕ × ℕ` for fast reduction) for `SymSlotP 2 4`. -/
def sym4TupleNat (ti : Fin 5) : ℕ × ℕ × ℕ × ℕ :=
  match ti.val with
  | 0 => (0, 0, 0, 0)
  | 1 => (0, 0, 0, 1)
  | 2 => (0, 0, 1, 1)
  | 3 => (0, 1, 1, 1)
  | _ => (1, 1, 1, 1)

/-- Fast pure-`Bool`/`ℕ` integer coefficient of `X (r, (ga, gb))` in
`wordDT2 a b (single (s, 0) (X (r, (g0a, g0b))))` at target derivative order `(ba, bb)`. -/
def coeffSingleInt (a b g0a g0b ba bb ga gb : ℕ) : Int :=
  if Nat.ble ba a && Nat.ble bb b && Nat.beq (g0a + (a - ba)) ga && Nat.beq (g0b + (b - bb)) gb then
    Int.ofNat (binom4 a ba * binom4 b bb)
  else 0

/-- Integer coefficient of `X (r, j4Pair gi)` in `(wordDT2 (ball2 ai) (F_Psi2 2 q r)) (.inl ti, (b0, b1))`. -/
def coeffT2Int (ai : Fin 6) (ti : Fin 3) (b0 b1 : ℕ) (gi : Fin 14) : Int :=
  let (a, b) := ball2 ai
  let (i0, i1) := sym2PairNat ti
  let (ga, gb) := j4Pair gi
  coeffSingleInt (a + e0n i1) (b + e1n i1) (e0n i0) (e1n i0) b0 b1 ga gb +
  coeffSingleInt (a + e0n i0) (b + e1n i0) (e0n i1) (e1n i1) b0 b1 ga gb

/-- Helper for one pairing `(j0, j1; j2, j3)` in `gramRow`. -/
def coeffGramPairInt (a b j0 j1 j2 j3 b0 b1 ga gb : ℕ) : Int :=
  coeffSingleInt (a + e0n j2 + e0n j3) (b + e1n j2 + e1n j3) (e0n j0 + e0n j1) (e1n j0 + e1n j1) b0 b1 ga gb +
  coeffSingleInt (a + e0n j0 + e0n j1) (b + e1n j0 + e1n j1) (e0n j2 + e0n j3) (e1n j2 + e1n j3) b0 b1 ga gb

/-- Integer coefficient of `X (r, j4Pair gi)` in `(-3) * (wordDT2 (ball2 ai) (F_Psi2 2 q r)) (.inr ti, (b0, b1))`. -/
def coeffT4Int (ai : Fin 6) (ti : Fin 5) (b0 b1 : ℕ) (gi : Fin 14) : Int :=
  let (a, b) := ball2 ai
  let (i0, i1, i2, i3) := sym4TupleNat ti
  let (ga, gb) := j4Pair gi
  coeffGramPairInt a b i0 i1 i2 i3 b0 b1 ga gb +
  coeffGramPairInt a b i0 i2 i1 i3 b0 b1 ga gb +
  coeffGramPairInt a b i0 i3 i1 i2 b0 b1 ga gb

/-- Enumeration of all 66 target slots of DN-weight `≥ 3` reachable from `deg α ≤ 2`:
- `0..20`: 21 metric slots (`ti : Fin 3`, `deg β ∈ {2, 3}`),
- `21..65`: 45 quartic slots (`ti : Fin 5`, `deg β ∈ {3, 4}`). -/
abbrev HighSlot := Sum (Fin 3 × (ℕ × ℕ)) (Fin 5 × (ℕ × ℕ))

def highSlot (h : Fin 66) : HighSlot :=
  if hlt : h.val < 21 then
    let ti : Fin 3 := ⟨h.val / 7, by omega⟩
    let r := h.val % 7
    if r < 3 then .inl (ti, (2 - r, r))
    else .inl (ti, (6 - r, r - 3))
  else
    let k := h.val - 21
    let ti : Fin 5 := ⟨k / 9, by omega⟩
    let r := k % 9
    if r < 4 then .inr (ti, (3 - r, r))
    else .inr (ti, (8 - r, r - 4))

/-- The 31 pivot columns of `cHigh` spanning its entire 66-column image. -/
def pivCol (i : Fin 31) : Fin 66 :=
  match i.val with
  | 0  => ⟨0, by decide⟩
  | 1  => ⟨1, by decide⟩
  | 2  => ⟨2, by decide⟩
  | 3  => ⟨3, by decide⟩
  | 4  => ⟨4, by decide⟩
  | 5  => ⟨5, by decide⟩
  | 6  => ⟨7, by decide⟩
  | 7  => ⟨8, by decide⟩
  | 8  => ⟨9, by decide⟩
  | 9  => ⟨10, by decide⟩
  | 10 => ⟨11, by decide⟩
  | 11 => ⟨12, by decide⟩
  | 12 => ⟨14, by decide⟩
  | 13 => ⟨15, by decide⟩
  | 14 => ⟨16, by decide⟩
  | 15 => ⟨21, by decide⟩
  | 16 => ⟨22, by decide⟩
  | 17 => ⟨23, by decide⟩
  | 18 => ⟨25, by decide⟩
  | 19 => ⟨26, by decide⟩
  | 20 => ⟨30, by decide⟩
  | 21 => ⟨31, by decide⟩
  | 22 => ⟨32, by decide⟩
  | 23 => ⟨34, by decide⟩
  | 24 => ⟨35, by decide⟩
  | 25 => ⟨39, by decide⟩
  | 26 => ⟨40, by decide⟩
  | 27 => ⟨41, by decide⟩
  | 28 => ⟨48, by decide⟩
  | 29 => ⟨49, by decide⟩
  | _  => ⟨50, by decide⟩

/-- The 35 non-pivot columns of `cHigh`. -/
def nonPivCol (j : Fin 35) : Fin 66 :=
  match j.val with
  | 0  => ⟨6, by decide⟩
  | 1  => ⟨13, by decide⟩
  | 2  => ⟨17, by decide⟩
  | 3  => ⟨18, by decide⟩
  | 4  => ⟨19, by decide⟩
  | 5  => ⟨20, by decide⟩
  | 6  => ⟨24, by decide⟩
  | 7  => ⟨27, by decide⟩
  | 8  => ⟨28, by decide⟩
  | 9  => ⟨29, by decide⟩
  | 10 => ⟨33, by decide⟩
  | 11 => ⟨36, by decide⟩
  | 12 => ⟨37, by decide⟩
  | 13 => ⟨38, by decide⟩
  | 14 => ⟨42, by decide⟩
  | 15 => ⟨43, by decide⟩
  | 16 => ⟨44, by decide⟩
  | 17 => ⟨45, by decide⟩
  | 18 => ⟨46, by decide⟩
  | 19 => ⟨47, by decide⟩
  | 20 => ⟨51, by decide⟩
  | 21 => ⟨52, by decide⟩
  | 22 => ⟨53, by decide⟩
  | 23 => ⟨54, by decide⟩
  | 24 => ⟨55, by decide⟩
  | 25 => ⟨56, by decide⟩
  | 26 => ⟨57, by decide⟩
  | 27 => ⟨58, by decide⟩
  | 28 => ⟨59, by decide⟩
  | 29 => ⟨60, by decide⟩
  | 30 => ⟨61, by decide⟩
  | 31 => ⟨62, by decide⟩
  | 32 => ⟨63, by decide⟩
  | 33 => ⟨64, by decide⟩
  | _  => ⟨65, by decide⟩

/-- Partition of `Fin 66` into `Fin 31 ⊕ Fin 35` (`pivCol` vs `nonPivCol`). -/
def classifyHigh (h : Fin 66) : Fin 31 ⊕ Fin 35 :=
  match h.val with
  | 0  => .inl ⟨0, by decide⟩
  | 1  => .inl ⟨1, by decide⟩
  | 2  => .inl ⟨2, by decide⟩
  | 3  => .inl ⟨3, by decide⟩
  | 4  => .inl ⟨4, by decide⟩
  | 5  => .inl ⟨5, by decide⟩
  | 6  => .inr ⟨0, by decide⟩
  | 7  => .inl ⟨6, by decide⟩
  | 8  => .inl ⟨7, by decide⟩
  | 9  => .inl ⟨8, by decide⟩
  | 10 => .inl ⟨9, by decide⟩
  | 11 => .inl ⟨10, by decide⟩
  | 12 => .inl ⟨11, by decide⟩
  | 13 => .inr ⟨1, by decide⟩
  | 14 => .inl ⟨12, by decide⟩
  | 15 => .inl ⟨13, by decide⟩
  | 16 => .inl ⟨14, by decide⟩
  | 17 => .inr ⟨2, by decide⟩
  | 18 => .inr ⟨3, by decide⟩
  | 19 => .inr ⟨4, by decide⟩
  | 20 => .inr ⟨5, by decide⟩
  | 21 => .inl ⟨15, by decide⟩
  | 22 => .inl ⟨16, by decide⟩
  | 23 => .inl ⟨17, by decide⟩
  | 24 => .inr ⟨6, by decide⟩
  | 25 => .inl ⟨18, by decide⟩
  | 26 => .inl ⟨19, by decide⟩
  | 27 => .inr ⟨7, by decide⟩
  | 28 => .inr ⟨8, by decide⟩
  | 29 => .inr ⟨9, by decide⟩
  | 30 => .inl ⟨20, by decide⟩
  | 31 => .inl ⟨21, by decide⟩
  | 32 => .inl ⟨22, by decide⟩
  | 33 => .inr ⟨10, by decide⟩
  | 34 => .inl ⟨23, by decide⟩
  | 35 => .inl ⟨24, by decide⟩
  | 36 => .inr ⟨11, by decide⟩
  | 37 => .inr ⟨12, by decide⟩
  | 38 => .inr ⟨13, by decide⟩
  | 39 => .inl ⟨25, by decide⟩
  | 40 => .inl ⟨26, by decide⟩
  | 41 => .inl ⟨27, by decide⟩
  | 42 => .inr ⟨14, by decide⟩
  | 43 => .inr ⟨15, by decide⟩
  | 44 => .inr ⟨16, by decide⟩
  | 45 => .inr ⟨17, by decide⟩
  | 46 => .inr ⟨18, by decide⟩
  | 47 => .inr ⟨19, by decide⟩
  | 48 => .inl ⟨28, by decide⟩
  | 49 => .inl ⟨29, by decide⟩
  | 50 => .inl ⟨30, by decide⟩
  | 51 => .inr ⟨20, by decide⟩
  | 52 => .inr ⟨21, by decide⟩
  | 53 => .inr ⟨22, by decide⟩
  | 54 => .inr ⟨23, by decide⟩
  | 55 => .inr ⟨24, by decide⟩
  | 56 => .inr ⟨25, by decide⟩
  | 57 => .inr ⟨26, by decide⟩
  | 58 => .inr ⟨27, by decide⟩
  | 59 => .inr ⟨28, by decide⟩
  | 60 => .inr ⟨29, by decide⟩
  | 61 => .inr ⟨30, by decide⟩
  | 62 => .inr ⟨31, by decide⟩
  | 63 => .inr ⟨32, by decide⟩
  | 64 => .inr ⟨33, by decide⟩
  | _  => .inr ⟨34, by decide⟩

lemma classifyHigh_spec (h : Fin 66) :
    match classifyHigh h with
    | .inl i => pivCol i = h
    | .inr j => nonPivCol j = h := by
  fin_cases h <;> rfl

/-- Integer matrix `cHigh` (`(Fin 6 × Fin 14) × Fin 66`) for all 66 DN-weight-`≥ 3` slots. -/
def cHigh (ai : Fin 6) (gi : Fin 14) (h : Fin 66) : Int :=
  match highSlot h with
  | .inl (ti, (b0, b1)) => coeffT2Int ai ti b0 b1 gi
  | .inr (ti, (b0, b1)) => coeffT4Int ai ti b0 b1 gi

/-- Sparse exact linear dependence `12 * cHigh(nonPivCol j) = ∑ coef * cHigh(pivCol i)`
(57 nonzeros total across all 35 non-pivot columns). -/
def redHighTerms (j : Fin 35) : List (Fin 31 × Int) :=
  match j.val with
  | 0  => []
  | 1  => [(⟨5, by decide⟩, 6)]
  | 2  => []
  | 3  => [(⟨9, by decide⟩, 24)]
  | 4  => [(⟨3, by decide⟩, -12), (⟨10, by decide⟩, 24)]
  | 5  => [(⟨4, by decide⟩, -12), (⟨11, by decide⟩, 24)]
  | 6  => []
  | 7  => [(⟨2, by decide⟩, 36)]
  | 8  => []
  | 9  => []
  | 10 => [(⟨17, by decide⟩, 3)]
  | 11 => [(⟨1, by decide⟩, -9), (⟨8, by decide⟩, 18), (⟨19, by decide⟩, 9)]
  | 12 => [(⟨2, by decide⟩, 18)]
  | 13 => []
  | 14 => [(⟨16, by decide⟩, -2), (⟨22, by decide⟩, 8)]
  | 15 => [(⟨12, by decide⟩, 6)]
  | 16 => [(⟨6, by decide⟩, -12), (⟨13, by decide⟩, 6), (⟨23, by decide⟩, 24)]
  | 17 => [(⟨0, by decide⟩, 6), (⟨7, by decide⟩, -12), (⟨14, by decide⟩, 6), (⟨18, by decide⟩, -12), (⟨24, by decide⟩, 24)]
  | 18 => [(⟨1, by decide⟩, -12), (⟨8, by decide⟩, 24), (⟨19, by decide⟩, 6)]
  | 19 => [(⟨2, by decide⟩, 6)]
  | 20 => [(⟨15, by decide⟩, 3), (⟨21, by decide⟩, -12), (⟨27, by decide⟩, 18)]
  | 21 => []
  | 22 => [(⟨12, by decide⟩, 18)]
  | 23 => [(⟨6, by decide⟩, -36), (⟨13, by decide⟩, 18), (⟨23, by decide⟩, 36)]
  | 24 => [(⟨0, by decide⟩, 18), (⟨7, by decide⟩, -36), (⟨14, by decide⟩, 18), (⟨18, by decide⟩, -24), (⟨24, by decide⟩, 36)]
  | 25 => [(⟨1, by decide⟩, -9), (⟨8, by decide⟩, 18), (⟨19, by decide⟩, 3)]
  | 26 => []
  | 27 => [(⟨28, by decide⟩, 48)]
  | 28 => [(⟨25, by decide⟩, -72), (⟨29, by decide⟩, 48)]
  | 29 => [(⟨20, by decide⟩, 48), (⟨26, by decide⟩, -72), (⟨30, by decide⟩, 48)]
  | 30 => []
  | 31 => []
  | 32 => [(⟨12, by decide⟩, 36)]
  | 33 => [(⟨6, by decide⟩, -72), (⟨13, by decide⟩, 36), (⟨23, by decide⟩, 48)]
  | _  => [(⟨0, by decide⟩, 36), (⟨7, by decide⟩, -72), (⟨14, by decide⟩, 36), (⟨18, by decide⟩, -36), (⟨24, by decide⟩, 48)]

def checkRedHigh : Bool :=
  allFin 35 fun j =>
    allFin 6 fun ai =>
      allFin 14 fun gi =>
        12 * cHigh ai gi (nonPivCol j) ==
          sparseSum (redHighTerms j) (fun i => cHigh ai gi (pivCol i))

private lemma checkRedHigh_eq : checkRedHigh = true := rfl

lemma redHigh_identity (j : Fin 35) (ai : Fin 6) (gi : Fin 14) :
    12 * cHigh ai gi (nonPivCol j) =
      sparseSum (redHighTerms j) (fun i => cHigh ai gi (pivCol i)) :=
  beq_iff_eq.mp (allFin_eq_true (allFin_eq_true (allFin_eq_true checkRedHigh_eq j) ai) gi)

/-- The `84 × 39` integer matrix `cE0` at covector `ξ = (1, 0)`. -/
def cE0 (ai : Fin 6) (gi : Fin 14) (c : Fin 39) : Int :=
  if h1 : c.val < 31 then
    cHigh ai gi (pivCol ⟨c.val, h1⟩)
  else if h2 : c.val < 34 then
    coeffT2Int ai ⟨c.val - 31, by omega⟩ 1 0 gi
  else
    coeffT4Int ai ⟨c.val - 34, by omega⟩ 2 0 gi

/-- The `84 × 39` integer matrix `cE1` at covector `ξ = (0, 1)`. -/
def cE1 (ai : Fin 6) (gi : Fin 14) (c : Fin 39) : Int :=
  if h1 : c.val < 31 then
    cHigh ai gi (pivCol ⟨c.val, h1⟩)
  else if h2 : c.val < 34 then
    coeffT2Int ai ⟨c.val - 31, by omega⟩ 0 1 gi
  else
    coeffT4Int ai ⟨c.val - 34, by omega⟩ 0 2 gi

/-- Selected 39 rows of `cE0` certifying injectivity (`LEFT_INV * cE0[SEL_ROWS] = 36 • I₃₉`). -/
def selRow (k : Fin 39) : Fin 6 × Fin 14 :=
  match k.val with
  | 0  => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | 1  => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | 2  => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | 3  => (⟨0, by decide⟩, ⟨3, by decide⟩)
  | 4  => (⟨0, by decide⟩, ⟨4, by decide⟩)
  | 5  => (⟨1, by decide⟩, ⟨0, by decide⟩)
  | 6  => (⟨1, by decide⟩, ⟨1, by decide⟩)
  | 7  => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | 8  => (⟨1, by decide⟩, ⟨3, by decide⟩)
  | 9  => (⟨1, by decide⟩, ⟨4, by decide⟩)
  | 10 => (⟨1, by decide⟩, ⟨8, by decide⟩)
  | 11 => (⟨2, by decide⟩, ⟨0, by decide⟩)
  | 12 => (⟨2, by decide⟩, ⟨1, by decide⟩)
  | 13 => (⟨2, by decide⟩, ⟨2, by decide⟩)
  | 14 => (⟨2, by decide⟩, ⟨3, by decide⟩)
  | 15 => (⟨2, by decide⟩, ⟨4, by decide⟩)
  | 16 => (⟨3, by decide⟩, ⟨0, by decide⟩)
  | 17 => (⟨3, by decide⟩, ⟨1, by decide⟩)
  | 18 => (⟨3, by decide⟩, ⟨2, by decide⟩)
  | 19 => (⟨3, by decide⟩, ⟨3, by decide⟩)
  | 20 => (⟨3, by decide⟩, ⟨4, by decide⟩)
  | 21 => (⟨3, by decide⟩, ⟨5, by decide⟩)
  | 22 => (⟨3, by decide⟩, ⟨6, by decide⟩)
  | 23 => (⟨3, by decide⟩, ⟨7, by decide⟩)
  | 24 => (⟨3, by decide⟩, ⟨8, by decide⟩)
  | 25 => (⟨3, by decide⟩, ⟨13, by decide⟩)
  | 26 => (⟨4, by decide⟩, ⟨0, by decide⟩)
  | 27 => (⟨4, by decide⟩, ⟨1, by decide⟩)
  | 28 => (⟨4, by decide⟩, ⟨2, by decide⟩)
  | 29 => (⟨4, by decide⟩, ⟨3, by decide⟩)
  | 30 => (⟨4, by decide⟩, ⟨4, by decide⟩)
  | 31 => (⟨4, by decide⟩, ⟨5, by decide⟩)
  | 32 => (⟨4, by decide⟩, ⟨8, by decide⟩)
  | 33 => (⟨5, by decide⟩, ⟨0, by decide⟩)
  | 34 => (⟨5, by decide⟩, ⟨1, by decide⟩)
  | 35 => (⟨5, by decide⟩, ⟨2, by decide⟩)
  | 36 => (⟨5, by decide⟩, ⟨3, by decide⟩)
  | 37 => (⟨5, by decide⟩, ⟨4, by decide⟩)
  | _  => (⟨5, by decide⟩, ⟨5, by decide⟩)

/-- Sparse 85-nonzero integer left inverse of `cE0` (`denom = 36`). -/
def leftInvTerms (i : Fin 39) : List (Fin 39 × Int) :=
  match i.val with
  | 0  => [(⟨5, by decide⟩, 18), (⟨12, by decide⟩, -54), (⟨37, by decide⟩, 18)]
  | 1  => [(⟨11, by decide⟩, 36), (⟨36, by decide⟩, -9)]
  | 2  => [(⟨35, by decide⟩, 18)]
  | 3  => [(⟨16, by decide⟩, 18), (⟨27, by decide⟩, -18)]
  | 4  => [(⟨26, by decide⟩, 18), (⟨34, by decide⟩, -18)]
  | 5  => [(⟨33, by decide⟩, 18)]
  | 6  => [(⟨6, by decide⟩, 72), (⟨30, by decide⟩, -36)]
  | 7  => [(⟨12, by decide⟩, 108), (⟨37, by decide⟩, -36)]
  | 8  => [(⟨11, by decide⟩, -36), (⟨36, by decide⟩, 18)]
  | 9  => [(⟨17, by decide⟩, 36)]
  | 10 => [(⟨27, by decide⟩, 36)]
  | 11 => [(⟨34, by decide⟩, 36)]
  | 12 => [(⟨20, by decide⟩, 18)]
  | 13 => [(⟨6, by decide⟩, -18), (⟨30, by decide⟩, 18)]
  | 14 => [(⟨12, by decide⟩, -36), (⟨37, by decide⟩, 18)]
  | 15 => [(⟨0, by decide⟩, 30), (⟨7, by decide⟩, -30), (⟨14, by decide⟩, 3), (⟨21, by decide⟩, 9)]
  | 16 => [(⟨13, by decide⟩, -12), (⟨31, by decide⟩, 6)]
  | 17 => [(⟨38, by decide⟩, 3)]
  | 18 => [(⟨5, by decide⟩, -12), (⟨12, by decide⟩, 60), (⟨18, by decide⟩, 6), (⟨29, by decide⟩, -6), (⟨37, by decide⟩, -18)]
  | 19 => [(⟨11, by decide⟩, -18), (⟨28, by decide⟩, 6), (⟨36, by decide⟩, 3)]
  | 20 => [(⟨1, by decide⟩, 60), (⟨8, by decide⟩, -48), (⟨15, by decide⟩, 24), (⟨22, by decide⟩, 12)]
  | 21 => [(⟨0, by decide⟩, -108), (⟨7, by decide⟩, 96), (⟨14, by decide⟩, -12), (⟨21, by decide⟩, -24)]
  | 22 => [(⟨13, by decide⟩, 36), (⟨31, by decide⟩, -12)]
  | 23 => [(⟨6, by decide⟩, -72), (⟨19, by decide⟩, 12), (⟨30, by decide⟩, 24)]
  | 24 => [(⟨5, by decide⟩, -12), (⟨12, by decide⟩, -84), (⟨29, by decide⟩, 12), (⟨37, by decide⟩, 24)]
  | 25 => [(⟨9, by decide⟩, 6), (⟨23, by decide⟩, 6), (⟨32, by decide⟩, -18)]
  | 26 => [(⟨1, by decide⟩, -84), (⟨8, by decide⟩, 60), (⟨15, by decide⟩, -36), (⟨22, by decide⟩, -12)]
  | 27 => [(⟨0, by decide⟩, 72), (⟨7, by decide⟩, -72), (⟨14, by decide⟩, 18), (⟨21, by decide⟩, 18)]
  | 28 => [(⟨24, by decide⟩, 12)]
  | 29 => [(⟨9, by decide⟩, -12), (⟨32, by decide⟩, 12)]
  | 30 => [(⟨1, by decide⟩, 16), (⟨8, by decide⟩, -20), (⟨15, by decide⟩, 24), (⟨22, by decide⟩, 4)]
  | 31 => [(⟨0, by decide⟩, 18)]
  | 32 => [(⟨1, by decide⟩, 36)]
  | 33 => [(⟨9, by decide⟩, 33), (⟨23, by decide⟩, -3), (⟨32, by decide⟩, -9)]
  | 34 => [(⟨2, by decide⟩, 6)]
  | 35 => [(⟨3, by decide⟩, 12)]
  | 36 => [(⟨4, by decide⟩, 36)]
  | 37 => [(⟨10, by decide⟩, 12)]
  | _  => [(⟨25, by decide⟩, 6)]

def checkLeftInv : Bool :=
  allFin 39 fun i =>
    allFin 39 fun j =>
      sparseSum (leftInvTerms i) (fun k => cE0 (selRow k).1 (selRow k).2 j) ==
        (if i == j then 36 else 0)

private lemma checkLeftInv_eq : checkLeftInv = true := rfl

lemma leftInv_identity (i j : Fin 39) :
    sparseSum (leftInvTerms i) (fun k => cE0 (selRow k).1 (selRow k).2 j) =
      if i = j then 36 else 0 := by
  have h := beq_iff_eq.mp (allFin_eq_true (allFin_eq_true checkLeftInv_eq i) j)
  by_cases hij : i = j <;> simpa [hij] using h

/-- Sparse 59-nonzero column list of `Qint = 12 * Q` (where `Q² = I₃₉` and `cE0_swap * Q = cE1`). -/
def qSwapCol (j : Fin 39) : List (Fin 39 × Int) :=
  match j.val with
  | 0  => [(⟨14, by decide⟩, 12)]
  | 1  => [(⟨13, by decide⟩, 12)]
  | 2  => [(⟨12, by decide⟩, 12)]
  | 3  => [(⟨4, by decide⟩, -12), (⟨11, by decide⟩, 24)]
  | 4  => [(⟨3, by decide⟩, -12), (⟨10, by decide⟩, 24)]
  | 5  => [(⟨9, by decide⟩, 24)]
  | 6  => [(⟨8, by decide⟩, 12)]
  | 7  => [(⟨7, by decide⟩, 12)]
  | 8  => [(⟨6, by decide⟩, 12)]
  | 9  => [(⟨5, by decide⟩, 6)]
  | 10 => [(⟨11, by decide⟩, 12)]
  | 11 => [(⟨10, by decide⟩, 12)]
  | 12 => [(⟨2, by decide⟩, 12)]
  | 13 => [(⟨1, by decide⟩, 12)]
  | 14 => [(⟨0, by decide⟩, 12)]
  | 15 => [(⟨20, by decide⟩, 48), (⟨26, by decide⟩, -72), (⟨30, by decide⟩, 48)]
  | 16 => [(⟨25, by decide⟩, -72), (⟨29, by decide⟩, 48)]
  | 17 => [(⟨28, by decide⟩, 48)]
  | 18 => [(⟨0, by decide⟩, 36), (⟨7, by decide⟩, -72), (⟨14, by decide⟩, 36), (⟨18, by decide⟩, -36), (⟨24, by decide⟩, 48)]
  | 19 => [(⟨6, by decide⟩, -72), (⟨13, by decide⟩, 36), (⟨23, by decide⟩, 48)]
  | 20 => [(⟨15, by decide⟩, 3), (⟨21, by decide⟩, -12), (⟨27, by decide⟩, 18)]
  | 21 => [(⟨30, by decide⟩, 12)]
  | 22 => [(⟨29, by decide⟩, 12)]
  | 23 => [(⟨1, by decide⟩, -9), (⟨8, by decide⟩, 18), (⟨19, by decide⟩, 3)]
  | 24 => [(⟨0, by decide⟩, 18), (⟨7, by decide⟩, -36), (⟨14, by decide⟩, 18), (⟨18, by decide⟩, -24), (⟨24, by decide⟩, 36)]
  | 25 => [(⟨16, by decide⟩, -2), (⟨22, by decide⟩, 8)]
  | 26 => [(⟨27, by decide⟩, 12)]
  | 27 => [(⟨26, by decide⟩, 12)]
  | 28 => [(⟨17, by decide⟩, 3)]
  | 29 => [(⟨22, by decide⟩, 12)]
  | 30 => [(⟨21, by decide⟩, 12)]
  | 31 => [(⟨33, by decide⟩, 12)]
  | 32 => [(⟨32, by decide⟩, 12)]
  | 33 => [(⟨31, by decide⟩, 12)]
  | 34 => [(⟨38, by decide⟩, 12)]
  | 35 => [(⟨37, by decide⟩, 12)]
  | 36 => [(⟨36, by decide⟩, 12)]
  | 37 => [(⟨35, by decide⟩, 12)]
  | _  => [(⟨34, by decide⟩, 12)]

/-- Entry `(k, j)` of the `39 × 39` integer swap matrix `Qint = 12 * Q`. -/
def qSwapEntry (k j : Fin 39) : Int :=
  sparseSum (qSwapCol j) (fun i => if i == k then 1 else 0)

def checkQSwapRel : Bool :=
  allFin 6 fun ai =>
    allFin 14 fun gi =>
      allFin 39 fun j =>
        sparseSum (qSwapCol j) (fun k => cE0 (swapBall ai) (swapJ4 gi) k) ==
          12 * cE1 ai gi j

private lemma checkQSwapRel_eq : checkQSwapRel = true := rfl

lemma qSwap_sparse_eq_sum (j : Fin 39) (f : Fin 39 → Int) :
    sparseSum (qSwapCol j) f = ∑ k : Fin 39, f k * qSwapEntry k j := by
  have h1 : ∀ (terms : List (Fin 39 × Int)),
      sparseSum terms f = ∑ k : Fin 39, f k * sparseSum terms (fun i => if i == k then 1 else 0) := by
    intro terms
    induction terms with
    | nil => simp [sparseSum]
    | cons p rest ih =>
      simp only [sparseSum, mul_add, Finset.sum_add_distrib, ← ih]
      congr 1
      rw [Finset.sum_eq_single_of_mem p.1 (Finset.mem_univ _)]
      · simp [mul_comm]
      · intro k _ hkp
        have hne : (p.1 == k) = false := beq_false_of_ne (Ne.symm hkp)
        simp [hne]
  exact h1 (qSwapCol j)

lemma qSwap_rel (ai : Fin 6) (gi : Fin 14) (j : Fin 39) :
    ∑ k : Fin 39, cE0 (swapBall ai) (swapJ4 gi) k * qSwapEntry k j = 12 * cE1 ai gi j := by
  rw [← qSwap_sparse_eq_sum]
  exact beq_iff_eq.mp (allFin_eq_true (allFin_eq_true (allFin_eq_true checkQSwapRel_eq ai) gi) j)

def checkQSwapSq : Bool :=
  allFin 39 fun i =>
    allFin 39 fun j =>
      sparseSum (qSwapCol j) (fun k => qSwapEntry i k) == (if i == j then 144 else 0)

private lemma checkQSwapSq_eq : checkQSwapSq = true := rfl

lemma qSwap_sq (i j : Fin 39) :
    ∑ k : Fin 39, qSwapEntry i k * qSwapEntry k j = if i = j then 144 else 0 := by
  rw [← qSwap_sparse_eq_sum]
  have h := beq_iff_eq.mp (allFin_eq_true (allFin_eq_true checkQSwapSq_eq i) j)
  by_cases hij : i = j <;> simpa [hij] using h

/-! #### Exact 1-to-4-term Row Syzygies of `cE0` (Facts 1, 2, 3) -/

private lemma syz_of_allFin {f g : Fin 39 → Int}
    (h : allFin 39 (fun c => f c == g c) = true) (c : Fin 39) : f c = g c :=
  beq_iff_eq.mp (allFin_eq_true h c)

lemma cE0_syz_zero_high (gi : Fin 14) (hgi : 5 ≤ gi.val) (c : Fin 39) : cE0 0 gi c = 0 := by
  have h : allFin 14 (fun g => if Nat.ble 5 g.val then allFin 39 (fun c => cE0 0 g c == 0) else true) = true := rfl
  have hg := allFin_eq_true h gi
  have hble : Nat.ble 5 gi.val = true := Nat.ble_eq.mpr hgi
  rw [hble, ite_eq_left rfl] at hg
  exact beq_iff_eq.mp (allFin_eq_true hg c)

lemma cE0_syz_10_j4 (gi : Fin 14) (hgi : 9 ≤ gi.val) (c : Fin 39) : cE0 1 gi c = 0 := by
  have h : allFin 14 (fun g => if Nat.ble 9 g.val then allFin 39 (fun c => cE0 1 g c == 0) else true) = true := rfl
  have hg := allFin_eq_true h gi
  have hble : Nat.ble 9 gi.val = true := Nat.ble_eq.mpr hgi
  rw [hble, ite_eq_left rfl] at hg
  exact beq_iff_eq.mp (allFin_eq_true hg c)

lemma cE0_syz_10_30 (c : Fin 39) : cE0 1 5 c = 3 * cE0 0 2 c :=
  beq_iff_eq.mp (allFin_eq_true (p := fun c => cE0 1 5 c == 3 * cE0 0 2 c) rfl c)
lemma cE0_syz_10_21 (c : Fin 39) : cE0 1 6 c = 4 * cE0 0 3 c :=
  beq_iff_eq.mp (allFin_eq_true (p := fun c => cE0 1 6 c == 4 * cE0 0 3 c) rfl c)
lemma cE0_syz_10_12 (c : Fin 39) : cE0 1 7 c = 7 * cE0 0 4 c :=
  beq_iff_eq.mp (allFin_eq_true (p := fun c => cE0 1 7 c == 7 * cE0 0 4 c) rfl c)

lemma cE0_syz_01_zero (gi : Fin 14) (hgi : gi.val = 5 ∨ 9 ≤ gi.val) (c : Fin 39) :
    cE0 2 gi c = 0 := by
  have h : allFin 14 (fun g =>
      if Nat.beq g.val 5 || Nat.ble 9 g.val then allFin 39 (fun c => cE0 2 g c == 0) else true) = true := rfl
  have hg := allFin_eq_true h gi
  have hc : (Nat.beq gi.val 5 || Nat.ble 9 gi.val) = true := by
    rcases hgi with h5 | h9
    · simp [h5]
    · rw [Nat.ble_eq.mpr h9, Bool.or_true]
  rw [hc, ite_eq_left rfl] at hg
  exact beq_iff_eq.mp (allFin_eq_true hg c)

lemma cE0_syz_01_21 (c : Fin 39) : cE0 2 6 c = cE0 0 2 c :=
  beq_iff_eq.mp (allFin_eq_true (p := fun c => cE0 2 6 c == cE0 0 2 c) rfl c)
lemma cE0_syz_01_12 (c : Fin 39) : cE0 2 7 c = cE0 0 3 c :=
  beq_iff_eq.mp (allFin_eq_true (p := fun c => cE0 2 7 c == cE0 0 3 c) rfl c)
lemma cE0_syz_01_03 (c : Fin 39) : cE0 2 8 c = cE0 0 4 c :=
  beq_iff_eq.mp (allFin_eq_true (p := fun c => cE0 2 8 c == cE0 0 4 c) rfl c)

lemma cE0_syz_11_40 (c : Fin 39) : cE0 4 9 c = 0 :=
  beq_iff_eq.mp (allFin_eq_true (p := fun c => cE0 4 9 c == 0) rfl c)
lemma cE0_syz_11_31 (c : Fin 39) : cE0 4 10 c = 3 * cE0 0 2 c :=
  beq_iff_eq.mp (allFin_eq_true (p := fun c => cE0 4 10 c == 3 * cE0 0 2 c) rfl c)
lemma cE0_syz_11_22 (c : Fin 39) : cE0 4 11 c = 4 * cE0 0 3 c :=
  beq_iff_eq.mp (allFin_eq_true (p := fun c => cE0 4 11 c == 4 * cE0 0 3 c) rfl c)
lemma cE0_syz_11_13 (c : Fin 39) : cE0 4 12 c = 7 * cE0 0 4 c :=
  beq_iff_eq.mp (allFin_eq_true (p := fun c => cE0 4 12 c == 7 * cE0 0 4 c) rfl c)
lemma cE0_syz_11_04 (c : Fin 39) : cE0 4 13 c = cE0 1 8 c :=
  beq_iff_eq.mp (allFin_eq_true (p := fun c => cE0 4 13 c == cE0 1 8 c) rfl c)

lemma cE0_syz_02_40 (c : Fin 39) : cE0 5 9 c = 0 :=
  beq_iff_eq.mp (allFin_eq_true (p := fun c => cE0 5 9 c == 0) rfl c)
lemma cE0_syz_02_31 (c : Fin 39) : cE0 5 10 c = 0 :=
  beq_iff_eq.mp (allFin_eq_true (p := fun c => cE0 5 10 c == 0) rfl c)
lemma cE0_syz_02_22 (c : Fin 39) : cE0 5 11 c = cE0 0 2 c :=
  beq_iff_eq.mp (allFin_eq_true (p := fun c => cE0 5 11 c == cE0 0 2 c) rfl c)
lemma cE0_syz_02_13 (c : Fin 39) : cE0 5 12 c = cE0 0 3 c :=
  beq_iff_eq.mp (allFin_eq_true (p := fun c => cE0 5 12 c == cE0 0 3 c) rfl c)
lemma cE0_syz_02_04 (c : Fin 39) : cE0 5 13 c = cE0 0 4 c :=
  beq_iff_eq.mp (allFin_eq_true (p := fun c => cE0 5 13 c == cE0 0 4 c) rfl c)

lemma cE0_magic1 (c : Fin 39) : 3 * cE0 4 5 c + cE0 5 6 c = 11 * cE0 2 2 c :=
  beq_iff_eq.mp (allFin_eq_true (p := fun c => 3 * cE0 4 5 c + cE0 5 6 c == 11 * cE0 2 2 c) rfl c)
lemma cE0_magic2 (c : Fin 39) :
    cE0 4 6 c + cE0 5 7 c = -5 * cE0 0 0 c + cE0 1 2 c + 6 * cE0 2 3 c :=
  beq_iff_eq.mp (allFin_eq_true
    (p := fun c => cE0 4 6 c + cE0 5 7 c == -5 * cE0 0 0 c + cE0 1 2 c + 6 * cE0 2 3 c) rfl c)
lemma cE0_magic3 (c : Fin 39) :
    cE0 4 7 c + 3 * cE0 5 8 c = -10 * cE0 0 1 c + cE0 1 3 c + 13 * cE0 2 4 c :=
  beq_iff_eq.mp (allFin_eq_true
    (p := fun c => cE0 4 7 c + 3 * cE0 5 8 c == -10 * cE0 0 1 c + cE0 1 3 c + 13 * cE0 2 4 c) rfl c)

lemma cE0_syz_20_40 (c : Fin 39) : cE0 3 9 c = 6 * cE0 0 2 c :=
  beq_iff_eq.mp (allFin_eq_true (p := fun c => cE0 3 9 c == 6 * cE0 0 2 c) rfl c)
lemma cE0_syz_20_31 (c : Fin 39) : cE0 3 10 c = 9 * cE0 0 3 c :=
  beq_iff_eq.mp (allFin_eq_true (p := fun c => cE0 3 10 c == 9 * cE0 0 3 c) rfl c)
lemma cE0_syz_20_22 (c : Fin 39) : cE0 3 11 c = 19 * cE0 0 4 c :=
  beq_iff_eq.mp (allFin_eq_true (p := fun c => cE0 3 11 c == 19 * cE0 0 4 c) rfl c)
lemma cE0_syz_20_13 (c : Fin 39) : cE0 3 12 c = 4 * cE0 1 8 c :=
  beq_iff_eq.mp (allFin_eq_true (p := fun c => cE0 3 12 c == 4 * cE0 1 8 c) rfl c)
lemma cE0_syz_20_30 (c : Fin 39) :
    3 * cE0 3 5 c = -16 * cE0 0 0 c + 13 * cE0 1 2 c + cE0 2 3 c - cE0 4 6 c :=
  beq_iff_eq.mp (allFin_eq_true
    (p := fun c => 3 * cE0 3 5 c == -16 * cE0 0 0 c + 13 * cE0 1 2 c + cE0 2 3 c - cE0 4 6 c) rfl c)
lemma cE0_syz_20_21 (c : Fin 39) :
    cE0 3 6 c = -11 * cE0 0 1 c + 6 * cE0 1 3 c + cE0 2 4 c - cE0 4 7 c :=
  beq_iff_eq.mp (allFin_eq_true
    (p := fun c => cE0 3 6 c == -11 * cE0 0 1 c + 6 * cE0 1 3 c + cE0 2 4 c - cE0 4 7 c) rfl c)

end ComputableTables

/-! ### 2. Algebraic Bridge from `wordDT2 (F_Psi2 2 q r)` to `coeffT2Int` / `coeffT4Int` -/

noncomputable section AlgebraicBridge

/-- Concrete multi-index `![a, b] : MI 2`. -/
def mi2 (a b : ℕ) : MI 2 := ![a, b]

lemma mi2_eta (β : MI 2) : β = mi2 (β 0) (β 1) := by
  ext i; fin_cases i <;> rfl

lemma deg_mi2 (a b : ℕ) : deg (mi2 a b) = a + b := by
  simp [deg, mi2, Fin.sum_univ_two]

lemma mi2_add (a b c d : ℕ) : mi2 a b + mi2 c d = mi2 (a + c) (b + d) := by
  ext i; fin_cases i <;> rfl

lemma unitMI_eq_mi2 (i : Fin 2) : unitMI i = mi2 (e0 i) (e1 i) := by
  fin_cases i <;> ext j <;> fin_cases j <;> decide

/-- Coordinate swap involution `0 ↔ 1` on `MI 2` and `Index 2 q`. -/
def swapMI (β : MI 2) : MI 2 := mi2 (β 1) (β 0)

lemma swapMI_swapMI (β : MI 2) : swapMI (swapMI β) = β := by
  ext i; fin_cases i <;> rfl

def swapIndex {q : ℕ} (t : Index 2 q) : Index 2 q := (t.1, swapMI t.2)

lemma swapIndex_swapIndex {q : ℕ} (t : Index 2 q) : swapIndex (swapIndex t) = t :=
  Prod.ext rfl (swapMI_swapMI t.2)

def swapIndexEquiv (q : ℕ) : Index 2 q ≃ Index 2 q where
  toFun := swapIndex
  invFun := swapIndex
  left_inv := swapIndex_swapIndex
  right_inv := swapIndex_swapIndex

/-- Algebra automorphism of `RingX 2 q` swapping base coordinates `0 ↔ 1`. -/
def swapRing (q : ℕ) : RingX 2 q ≃ₐ[ℝ] RingX 2 q :=
  MvPolynomial.renameEquiv ℝ (swapIndexEquiv q)

/-- Coordinate-swapped generic point `swapPoint p` on `ℝ² → ℝ^q`. -/
def swapPoint {q : ℕ} {L : Type} [Field L] [Algebra ℝ L] (p : Point 2 q L) : Point 2 q L :=
  p.comp (swapRing q).toAlgHom

lemma swapPoint_X {q : ℕ} {L : Type} [Field L] [Algebra ℝ L] (p : Point 2 q L)
    (r : Fin q) (γ : MI 2) :
    swapPoint p (X (r, γ)) = p (X (r, swapMI γ)) := by
  simp [swapPoint, swapRing, swapIndexEquiv, swapIndex]

/-- The 14 concrete multi-indices `γ : MI 2` with `1 ≤ deg γ ≤ 4`. -/
def j4MI (gi : Fin 14) : MI 2 := mi2 (j4Pair gi).1 (j4Pair gi).2

lemma swapMI_j4MI (gi : Fin 14) : swapMI (j4MI gi) = j4MI (swapJ4 gi) := by
  fin_cases gi <;> ext i <;> fin_cases i <;> rfl

lemma j4MI_deg_le_four (gi : Fin 14) : deg (j4MI gi) ≤ 4 := by
  fin_cases gi <;> simp [j4MI, j4Pair, deg_mi2]

lemma j4MI_injective : Function.Injective j4MI := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases a <;> fin_cases b <;> simp [j4MI, j4Pair, mi2] at h0 h1 ⊢

lemma j4MI_surjective {γ : MI 2} (h1 : 1 ≤ deg γ) (h4 : deg γ ≤ 4) :
    ∃ gi : Fin 14, j4MI gi = γ := by
  rw [mi2_eta γ, deg_mi2] at h1 h4
  rw [mi2_eta γ]
  generalize γ 0 = a, γ 1 = b at h1 h4 ⊢
  have ha : a ≤ 4 := by omega
  have hb : b ≤ 4 := by omega
  interval_cases a <;> interval_cases b
  all_goals first
    | omega
    | exact ⟨⟨0, by decide⟩, rfl⟩ | exact ⟨⟨1, by decide⟩, rfl⟩
    | exact ⟨⟨2, by decide⟩, rfl⟩ | exact ⟨⟨3, by decide⟩, rfl⟩ | exact ⟨⟨4, by decide⟩, rfl⟩
    | exact ⟨⟨5, by decide⟩, rfl⟩ | exact ⟨⟨6, by decide⟩, rfl⟩ | exact ⟨⟨7, by decide⟩, rfl⟩
    | exact ⟨⟨8, by decide⟩, rfl⟩ | exact ⟨⟨9, by decide⟩, rfl⟩ | exact ⟨⟨10, by decide⟩, rfl⟩
    | exact ⟨⟨11, by decide⟩, rfl⟩ | exact ⟨⟨12, by decide⟩, rfl⟩ | exact ⟨⟨13, by decide⟩, rfl⟩

/-- Canonical ordered 4-tuples `Fin 5 → Fin 4 → Fin 2` for `SymSlotP 2 4`. -/
def sym4Quad (ti : Fin 5) : Fin 4 → Fin 2 :=
  match ti.val with
  | 0 => ![0, 0, 0, 0]
  | 1 => ![0, 0, 0, 1]
  | 2 => ![0, 0, 1, 1]
  | 3 => ![0, 1, 1, 1]
  | _ => ![1, 1, 1, 1]

/-- Canonical equivalences `Fin 3 ≃ SymSlotP 2 2` and `Fin 5 ≃ SymSlotP 2 4`. -/
def sym2Of (ti : Fin 3) : SymSlotP 2 2 :=
  symOfTuple ![(sym2Pair ti).1, (sym2Pair ti).2]

def sym4Of (ti : Fin 5) : SymSlotP 2 4 :=
  symOfTuple (sym4Quad ti)

private lemma sym2_count_sum (t : SymSlotP 2 2) :
    Multiset.count (0 : Fin 2) t.val + Multiset.count (1 : Fin 2) t.val = 2 := by
  have h1 : t.val.card = ∑ j : Fin 2, Multiset.count j t.val := by
    rw [← Multiset.toFinset_sum_count_eq t.val]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    exact Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hj)
  rw [Fin.sum_univ_two] at h1
  exact h1.symm.trans t.2

private lemma sym4_count_sum (t : SymSlotP 2 4) :
    Multiset.count (0 : Fin 2) t.val + Multiset.count (1 : Fin 2) t.val = 4 := by
  have h1 : t.val.card = ∑ j : Fin 2, Multiset.count j t.val := by
    rw [← Multiset.toFinset_sum_count_eq t.val]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    exact Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hj)
  rw [Fin.sum_univ_two] at h1
  exact h1.symm.trans t.2

def sym2Equiv : Fin 3 ≃ SymSlotP 2 2 where
  toFun := sym2Of
  invFun t := ⟨Multiset.count (1 : Fin 2) t.val, by have := sym2_count_sum t; omega⟩
  left_inv ti := by
    fin_cases ti <;> apply Fin.ext <;>
      simp [sym2Of, symOfTuple, sym2Pair, List.ofFn_succ]
  right_inv t := by
    have hsum := sym2_count_sum t
    have hcnt : ∀ (k : Fin 3) (j : Fin 2),
        Multiset.count j (sym2Of k).val = if j = 1 then k.val else 2 - k.val := by
      intro k j; fin_cases k <;> fin_cases j <;>
        simp [sym2Of, symOfTuple, sym2Pair, List.ofFn_succ]
    apply Subtype.ext
    rw [Multiset.ext]
    intro j
    rw [hcnt]
    fin_cases j
    · change 2 - Multiset.count (1 : Fin 2) t.val = Multiset.count (0 : Fin 2) t.val
      omega
    · rfl

def sym4Equiv : Fin 5 ≃ SymSlotP 2 4 where
  toFun := sym4Of
  invFun t := ⟨Multiset.count (1 : Fin 2) t.val, by have := sym4_count_sum t; omega⟩
  left_inv ti := by
    fin_cases ti <;> apply Fin.ext <;>
      simp [sym4Of, symOfTuple, sym4Quad, List.ofFn_succ]
  right_inv t := by
    have hsum := sym4_count_sum t
    have hcnt : ∀ (k : Fin 5) (j : Fin 2),
        Multiset.count j (sym4Of k).val = if j = 1 then k.val else 4 - k.val := by
      intro k j; fin_cases k <;> fin_cases j <;>
        simp [sym4Of, symOfTuple, sym4Quad, List.ofFn_succ]
    apply Subtype.ext
    rw [Multiset.ext]
    intro j
    rw [hcnt]
    fin_cases j
    · change 4 - Multiset.count (1 : Fin 2) t.val = Multiset.count (0 : Fin 2) t.val
      omega
    · rfl

lemma miOf12_sym2Equiv_0 : miOf12 (.inr (sym2Equiv 0)) = mi2 2 0 := by
  have hcount (t : SymSlotP 2 2) (k : Fin 2) :
      miOf12 (.inr t) k = Multiset.count k t.val := by
    have hrep : ![repT t 0, repT t 1] = repT t := by ext m; fin_cases m <;> rfl
    have h1 : t.val = Multiset.ofList (List.ofFn ![repT t 0, repT t 1]) := by
      rw [hrep]; exact (congrArg Subtype.val (symOfTuple_repT t)).symm
    rw [h1]
    simp only [miOf12, Pi.add_apply, unitMI, List.ofFn_succ, List.ofFn_zero,
      Multiset.coe_count, List.count_cons, List.count_nil]
    generalize repT t 0 = a0, repT t 1 = a1
    fin_cases k <;> fin_cases a0 <;> fin_cases a1 <;> decide
  ext k; rw [hcount]; fin_cases k <;>
    simp [sym2Equiv, sym2Of, symOfTuple, sym2Pair, List.ofFn_succ, mi2]

lemma miOf12_sym2Equiv_1 : miOf12 (.inr (sym2Equiv 1)) = mi2 1 1 := by
  have hcount (t : SymSlotP 2 2) (k : Fin 2) :
      miOf12 (.inr t) k = Multiset.count k t.val := by
    have hrep : ![repT t 0, repT t 1] = repT t := by ext m; fin_cases m <;> rfl
    have h1 : t.val = Multiset.ofList (List.ofFn ![repT t 0, repT t 1]) := by
      rw [hrep]; exact (congrArg Subtype.val (symOfTuple_repT t)).symm
    rw [h1]
    simp only [miOf12, Pi.add_apply, unitMI, List.ofFn_succ, List.ofFn_zero,
      Multiset.coe_count, List.count_cons, List.count_nil]
    generalize repT t 0 = a0, repT t 1 = a1
    fin_cases k <;> fin_cases a0 <;> fin_cases a1 <;> decide
  ext k; rw [hcount]; fin_cases k <;>
    simp [sym2Equiv, sym2Of, symOfTuple, sym2Pair, List.ofFn_succ, mi2]

lemma miOf12_sym2Equiv_2 : miOf12 (.inr (sym2Equiv 2)) = mi2 0 2 := by
  have hcount (t : SymSlotP 2 2) (k : Fin 2) :
      miOf12 (.inr t) k = Multiset.count k t.val := by
    have hrep : ![repT t 0, repT t 1] = repT t := by ext m; fin_cases m <;> rfl
    have h1 : t.val = Multiset.ofList (List.ofFn ![repT t 0, repT t 1]) := by
      rw [hrep]; exact (congrArg Subtype.val (symOfTuple_repT t)).symm
    rw [h1]
    simp only [miOf12, Pi.add_apply, unitMI, List.ofFn_succ, List.ofFn_zero,
      Multiset.coe_count, List.count_cons, List.count_nil]
    generalize repT t 0 = a0, repT t 1 = a1
    fin_cases k <;> fin_cases a0 <;> fin_cases a1 <;> decide
  ext k; rw [hcount]; fin_cases k <;>
    simp [sym2Equiv, sym2Of, symOfTuple, sym2Pair, List.ofFn_succ, mi2]

/-- Commutativity of `nextT q i` and `nextT q j` for arbitrary `n, q, T`. -/
lemma nextT_comm {n q : ℕ} {T : Type} (i j : Fin n) (w : RowT n q T) :
    nextT q i (nextT q j w) = nextT q j (nextT q i w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s g =>
    simp only [nextT_single, map_add, total_comm_ringX i j g]
    have hinc : incT i (incT j s) = incT j (incT i s) := by
      simp only [incT, Prod.mk.injEq, true_and]
      exact add_right_comm _ _ _
    rw [hinc]
    abel

/-- Coordinate formula for `nextT q i w` at `(t, γ)`. -/
private lemma nextT_apply_coord {n q : ℕ} {T : Type} (i : Fin n) (w : RowT n q T)
    (t : T) (γ : MI n) :
    (nextT q i w) (t, γ) =
      total q i (w (t, γ)) +
        if 1 ≤ γ i then w (t, fun k => if k = i then γ k - 1 else γ k) else 0 := by
  classical
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, add_apply, ha, hb]
    split_ifs <;> ring
  | single s g =>
    rcases s with ⟨s₀, β⟩
    rw [nextT_single, add_apply, Finsupp.single_apply, Finsupp.single_apply,
      Finsupp.single_apply, Finsupp.single_apply]
    have h1 : total q i (if (t, γ) = (s₀, β) then g else 0) =
        if (t, γ) = (s₀, β) then total q i g else 0 := by
      split_ifs <;> simp
    rw [h1]
    congr 1
    by_cases hge : 1 ≤ γ i
    · simp only [hge, ↓reduceIte]
      have hiff : (t, γ) = incT i (s₀, β) ↔
          (t, fun k => if k = i then γ k - 1 else γ k) = (s₀, β) := by
        simp only [incT, Prod.mk.injEq, and_congr_right_iff]
        intro _
        constructor
        · intro he
          funext k
          have hk := congrFun he k
          simp only [Pi.add_apply, unitMI] at hk
          by_cases hki : k = i
          · subst hki; simp only [↓reduceIte] at hk ⊢; omega
          · simp only [hki, ↓reduceIte, add_zero] at hk ⊢; exact hk
        · intro he
          funext k
          have hk := congrFun he k
          simp only [Pi.add_apply, unitMI]
          by_cases hki : k = i
          · subst hki; simp only [↓reduceIte] at hk ⊢; omega
          · simp only [hki, ↓reduceIte, add_zero] at hk ⊢; exact hk
      by_cases hp : (t, γ) = incT i (s₀, β)
      · rw [ite_eq_left hp, ite_eq_left (hiff.mp hp)]
      · rw [ite_eq_right hp, ite_eq_right (mt hiff.mpr hp)]
    · simp only [hge, ↓reduceIte]
      refine ite_eq_right ?_
      intro he
      have hk := congrFun (congrArg Prod.snd he) i
      simp only [incT, Pi.add_apply, unitMI, ↓reduceIte] at hk
      omega

/-- Ordered 2D total prolongation `wordDT2 q a b = ∂_0^a ∂_1^b`. -/
def wordDT2 (q : ℕ) (a b : ℕ) : RowT 2 q (Slot2 2) →+ RowT 2 q (Slot2 2) :=
  wordDT q (List.replicate a 0 ++ List.replicate b 1)

lemma wordDT2_mem {q : ℕ} (a b : ℕ) (r : Fin q) :
    wordDT2 q a b (F_Psi2 2 q r) ∈ equationsT (F_Psi2 2 q) :=
  wordT_mem (F_Psi2 2 q) r _

lemma wordDT2_nextT_zero {q : ℕ} (a b : ℕ) (w : RowT 2 q (Slot2 2)) :
    wordDT2 q a b (nextT q 0 w) = wordDT2 q (a + 1) b w := by
  unfold wordDT2
  rw [List.replicate_succ, List.cons_append]
  rfl

lemma wordDT2_nextT_one {q : ℕ} (a b : ℕ) (w : RowT 2 q (Slot2 2)) :
    wordDT2 q a b (nextT q 1 w) = wordDT2 q a (b + 1) w := by
  unfold wordDT2
  induction a generalizing w with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ]
    rfl
  | succ a ih =>
    simp only [List.replicate_succ, List.cons_append, wordDT, AddMonoidHom.comp_apply]
    rw [nextT_comm 0 1 w]
    exact ih (nextT q 0 w)

lemma wordDT2_nextT {q : ℕ} (a b : ℕ) (i : Fin 2) (w : RowT 2 q (Slot2 2)) :
    wordDT2 q a b (nextT q i w) = wordDT2 q (a + e0 i) (b + e1 i) w := by
  fin_cases i
  · exact wordDT2_nextT_zero a b w
  · exact wordDT2_nextT_one a b w

lemma wordDT2_succ_left {q : ℕ} (a b : ℕ) (w : RowT 2 q (Slot2 2)) :
    wordDT2 q (a + 1) b w = nextT q 0 (wordDT2 q a b w) := by
  induction a generalizing w with
  | zero =>
    rw [← wordDT2_nextT_zero 0 b w]
    unfold wordDT2
    simp only [List.replicate_zero, List.nil_append]
    induction b generalizing w with
    | zero => rfl
    | succ b ihb =>
      simp only [List.replicate_succ, wordDT, AddMonoidHom.comp_apply]
      rw [← nextT_comm 0 1 w]
      exact ihb (nextT q 1 w)
  | succ a ih =>
    rw [← wordDT2_nextT_zero (a + 1) b w, ih (nextT q 0 w), wordDT2_nextT_zero]

lemma wordDT2_succ_right {q : ℕ} (a b : ℕ) (w : RowT 2 q (Slot2 2)) :
    wordDT2 q a (b + 1) w = nextT q 1 (wordDT2 q a b w) := by
  unfold wordDT2
  rw [List.replicate_succ', ← List.append_assoc, ← wordDT_append]

private lemma wordDT2_const_smul {q : ℕ} (a b : ℕ) (c : ℝ) (w : RowT 2 q (Slot2 2)) :
    wordDT2 q a b ((MvPolynomial.C c : RingX 2 q) • w) =
      (MvPolynomial.C c : RingX 2 q) • wordDT2 q a b w := by
  have hnext (i : Fin 2) (v : RowT 2 q (Slot2 2)) :
      nextT q i ((MvPolynomial.C c : RingX 2 q) • v) =
        (MvPolynomial.C c : RingX 2 q) • nextT q i v := by
    rw [nextT_product]
    have hz : rationalTotal q i (MvPolynomial.C c : RingX 2 q) = 0 := by
      change total q i (MvPolynomial.C c : RingX 2 q) = 0; simp
    rw [hz, zero_smul, zero_add]
  induction a with
  | zero =>
    induction b with
    | zero => rfl
    | succ b ihb => rw [wordDT2_succ_right, wordDT2_succ_right, ihb, hnext]
  | succ a iha => rw [wordDT2_succ_left, wordDT2_succ_left, iha, hnext]

/-- Exact closed-form binomial expansion of `wordDT2 q a b` on a single generator `X (r, g0)`. -/
lemma wordDT2_single_X {q : ℕ} (a b : ℕ) (s : Slot2 2) (r : Fin q) (g0 : MI 2)
    (s' : Slot2 2) (β : MI 2) :
    (wordDT2 q a b (Finsupp.single (s, (0 : MI 2)) (X (r, g0)))) (s', β) =
      if s' = s ∧ β 0 ≤ a ∧ β 1 ≤ b then
        (MvPolynomial.C ((Nat.choose a (β 0) * Nat.choose b (β 1) : ℕ) : ℝ) : RingX 2 q) *
          X (r, g0 + mi2 (a - β 0) (b - β 1))
      else 0 := by
  have htotal_C_X (i : Fin 2) (c : ℝ) (γ : MI 2) :
      total q i ((MvPolynomial.C c : RingX 2 q) * X (r, γ)) =
        (MvPolynomial.C c : RingX 2 q) * X (r, γ + unitMI i) := by
    rw [Derivation.leibniz, MvPolynomial.derivation_C, smul_zero, add_zero, smul_eq_mul, total_X]
  induction a generalizing β with
  | zero =>
    induction b generalizing β with
    | zero =>
      change (Finsupp.single (s, (0 : MI 2)) (X (r, g0))) (s', β) = _
      rw [Finsupp.single_apply]
      have hiff : (s', β) = (s, (0 : MI 2)) ↔ s' = s ∧ β 0 ≤ 0 ∧ β 1 ≤ 0 := by
        constructor
        · intro h; obtain ⟨h1, h2⟩ := Prod.mk.inj h
          exact ⟨h1, by simp [h2], by simp [h2]⟩
        · rintro ⟨rfl, h0, h1⟩
          refine Prod.ext rfl ?_
          ext i; fin_cases i <;> simp <;> omega
      by_cases hp : s' = s ∧ β 0 ≤ 0 ∧ β 1 ≤ 0
      · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
        have hmi : mi2 (0 - β 0) (0 - β 1) = 0 := by
          ext i; fin_cases i <;> simp [mi2]
        have hb0 : β 0 = 0 := by omega
        have hb1 : β 1 = 0 := by omega
        rw [hmi, add_zero, hb0, hb1]
        simp
      · rw [ite_eq_right (mt hiff.mp hp), ite_eq_right hp]
    | succ b ihb =>
      rw [wordDT2_succ_right, nextT_apply_coord 1, ihb β]
      have hsub : (fun k : Fin 2 => if k = 1 then β k - 1 else β k) = mi2 (β 0) (β 1 - 1) := by
        ext k; fin_cases k <;> rfl
      by_cases hok : s' = s ∧ β 0 ≤ 0 ∧ β 1 ≤ b + 1
      · rw [ite_eq_left hok]
        rcases hok with ⟨rfl, h0, h1⟩
        cases hb1 : β 1 with
        | zero =>
          simp only [↓reduceIte, Nat.zero_le, h0, and_self]
          rw [htotal_C_X]
          have hmi : g0 + mi2 (0 - β 0) (b - 0) + unitMI 1 = g0 + mi2 (0 - β 0) (b + 1 - 0) := by
            funext m; fin_cases m <;>
              (simp only [Pi.add_apply, mi2, unitMI, Matrix.cons_val_zero, Matrix.cons_val_one,
                Fin.zero_eta, Fin.mk_one, Fin.isValue]; split_ifs <;> first | contradiction | omega)
          rw [hmi]; simp
        | succ k =>
          have hge1 : 1 ≤ k + 1 := by omega
          rw [ite_eq_left hge1, hsub, ihb (mi2 (β 0) (β 1 - 1))]
          have hsub_val : (mi2 (β 0) (β 1 - 1)) 0 = β 0 ∧ (mi2 (β 0) (β 1 - 1)) 1 = k := by
            simp [mi2, hb1]
          rw [hsub_val.1, hsub_val.2]
          by_cases hle : k + 1 ≤ b
          · have hle' : k ≤ b := by omega
            simp only [h0, hle, hle', and_self, ↓reduceIte]
            rw [htotal_C_X]
            have hmi1 : g0 + mi2 (0 - β 0) (b - (k + 1)) + unitMI 1 =
                g0 + mi2 (0 - β 0) (b + 1 - (k + 1)) := by
              funext m; fin_cases m <;>
                (simp only [Pi.add_apply, mi2, unitMI, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Fin.zero_eta, Fin.mk_one, Fin.isValue]; split_ifs <;> first | contradiction | omega)
            have hmi2 : g0 + mi2 (0 - β 0) (b - k) = g0 + mi2 (0 - β 0) (b + 1 - (k + 1)) := by
              rw [Nat.succ_sub_succ_eq_sub]
            rw [hmi1, hmi2, ← add_mul, ← map_add, ← Nat.cast_add, ← mul_add,
              Nat.choose_succ_succ b k, add_comm (Nat.choose b k)]
          · have hkeq : k = b := by omega
            rw [hkeq]
            have hnot : ¬ (b + 1 ≤ b) := by omega
            simp only [h0, hnot, Nat.le_refl, and_self, and_false, ↓reduceIte, map_zero,
              zero_add, Nat.sub_self, Nat.choose_self]
      · rw [ite_eq_right hok]
        have hnot1 : ¬ (s' = s ∧ β 0 ≤ 0 ∧ β 1 ≤ b) := fun h => hok ⟨h.1, h.2.1, by omega⟩
        rw [ite_eq_right hnot1, map_zero, zero_add]
        split_ifs with hge
        · rw [hsub, ihb (mi2 (β 0) (β 1 - 1))]
          refine ite_eq_right ?_
          rintro ⟨rfl, h0, h1⟩
          simp only [mi2, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
          exact hok ⟨rfl, h0, by omega⟩
        · rfl
  | succ a iha =>
    rw [wordDT2_succ_left, nextT_apply_coord 0, iha β]
    have hsub : (fun k : Fin 2 => if k = 0 then β k - 1 else β k) = mi2 (β 0 - 1) (β 1) := by
      ext k; fin_cases k <;> rfl
    by_cases hok : s' = s ∧ β 0 ≤ a + 1 ∧ β 1 ≤ b
    · rw [ite_eq_left hok]
      rcases hok with ⟨rfl, h0, h1⟩
      cases hb0 : β 0 with
      | zero =>
        simp only [↓reduceIte, Nat.zero_le, h1, and_self]
        rw [htotal_C_X]
        have hmi : g0 + mi2 (a - 0) (b - β 1) + unitMI 0 = g0 + mi2 (a + 1 - 0) (b - β 1) := by
          funext m; fin_cases m <;>
            (simp only [Pi.add_apply, mi2, unitMI, Matrix.cons_val_zero, Matrix.cons_val_one,
              Fin.zero_eta, Fin.mk_one, Fin.isValue]; split_ifs <;> first | contradiction | omega)
        rw [hmi]; simp
      | succ k =>
        have hge1 : 1 ≤ k + 1 := by omega
        rw [ite_eq_left hge1, hsub, iha (mi2 (β 0 - 1) (β 1))]
        have hsub_val : (mi2 (β 0 - 1) (β 1)) 0 = k ∧ (mi2 (β 0 - 1) (β 1)) 1 = β 1 := by
          simp [mi2, hb0]
        rw [hsub_val.1, hsub_val.2]
        by_cases hle : k + 1 ≤ a
        · have hle' : k ≤ a := by omega
          simp only [h1, hle, hle', and_self, ↓reduceIte]
          rw [htotal_C_X]
          have hmi1 : g0 + mi2 (a - (k + 1)) (b - β 1) + unitMI 0 =
              g0 + mi2 (a + 1 - (k + 1)) (b - β 1) := by
            funext m; fin_cases m <;>
              (simp only [Pi.add_apply, mi2, unitMI, Matrix.cons_val_zero, Matrix.cons_val_one,
                Fin.zero_eta, Fin.mk_one, Fin.isValue]; split_ifs <;> first | contradiction | omega)
          have hmi2 : g0 + mi2 (a - k) (b - β 1) = g0 + mi2 (a + 1 - (k + 1)) (b - β 1) := by
            rw [Nat.succ_sub_succ_eq_sub]
          rw [hmi1, hmi2, ← add_mul, ← map_add, ← Nat.cast_add, ← add_mul,
            Nat.choose_succ_succ a k, add_comm (Nat.choose a k)]
        · have hkeq : k = a := by omega
          rw [hkeq]
          have hnot : ¬ (a + 1 ≤ a) := by omega
          simp only [h1, hnot, Nat.le_refl, and_self, and_false, false_and, ↓reduceIte,
            map_zero, zero_add, Nat.sub_self, Nat.choose_self]
    · rw [ite_eq_right hok]
      have hnot1 : ¬ (s' = s ∧ β 0 ≤ a ∧ β 1 ≤ b) := fun h => hok ⟨h.1, by omega, h.2.2⟩
      rw [ite_eq_right hnot1, map_zero, zero_add]
      split_ifs with hge
      · rw [hsub, iha (mi2 (β 0 - 1) (β 1))]
        refine ite_eq_right ?_
        rintro ⟨rfl, h0, h1⟩
        simp only [mi2, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        exact hok ⟨rfl, by omega, h1⟩
      · rfl

/-- Converting `wordDT2_single_X` at `s' = s` into a sum over `gi : Fin 14` via `coeffSingleInt`. -/
private lemma wordDT2_single_X_eq_j4 {q : ℕ} (a b g0a g0b : ℕ) (s : Slot2 2) (r : Fin q)
    (β : MI 2) (ha : a ≤ 4) (hb : b ≤ 4) (hlo : 1 ≤ g0a + g0b) (hhi : g0a + g0b + a + b ≤ 4 + β 0 + β 1) :
    (wordDT2 q a b (Finsupp.single (s, (0 : MI 2)) (X (r, mi2 g0a g0b)))) (s, β) =
      ∑ gi : Fin 14,
        (MvPolynomial.C (coeffSingleInt a b g0a g0b (β 0) (β 1) (j4Pair gi).1 (j4Pair gi).2 : ℝ) :
          RingX 2 q) * X (r, j4MI gi) := by
  rw [wordDT2_single_X]
  by_cases hle : β 0 ≤ a ∧ β 1 ≤ b
  · rw [ite_eq_left ⟨rfl, hle⟩]
    let γ : MI 2 := mi2 g0a g0b + mi2 (a - β 0) (b - β 1)
    have hdeg1 : 1 ≤ deg γ := by simp only [γ, mi2_add, deg_mi2]; omega
    have hdeg4 : deg γ ≤ 4 := by simp only [γ, mi2_add, deg_mi2]; omega
    obtain ⟨gi₀, hgi₀⟩ := j4MI_surjective hdeg1 hdeg4
    rw [Finset.sum_eq_single_of_mem gi₀ (Finset.mem_univ _)]
    · have hp0 : g0a + (a - β 0) = (j4Pair gi₀).1 := by
        have := congrFun hgi₀ 0; simpa [γ, j4MI, mi2] using this.symm
      have hp1 : g0b + (b - β 1) = (j4Pair gi₀).2 := by
        have := congrFun hgi₀ 1; simpa [γ, j4MI, mi2] using this.symm
      have hcond : (Nat.ble (β 0) a && Nat.ble (β 1) b &&
          Nat.beq (g0a + (a - β 0)) (j4Pair gi₀).1 &&
          Nat.beq (g0b + (b - β 1)) (j4Pair gi₀).2) = true := by
        simp [Nat.ble_eq.mpr hle.1, Nat.ble_eq.mpr hle.2, hp0, hp1]
      rw [hgi₀]
      simp only [coeffSingleInt, hcond, ↓reduceIte, binom4_eq_choose ha hle.1,
        binom4_eq_choose hb hle.2, Int.ofNat_eq_natCast, Int.cast_natCast]
      rfl
    · intro gi _ hne
      have hcond : (Nat.ble (β 0) a && Nat.ble (β 1) b &&
          Nat.beq (g0a + (a - β 0)) (j4Pair gi).1 &&
          Nat.beq (g0b + (b - β 1)) (j4Pair gi).2) = false := by
        by_contra ht
        have htrue : (Nat.ble (β 0) a && Nat.ble (β 1) b &&
            Nat.beq (g0a + (a - β 0)) (j4Pair gi).1 &&
            Nat.beq (g0b + (b - β 1)) (j4Pair gi).2) = true := by
          cases h : (Nat.ble (β 0) a && Nat.ble (β 1) b &&
              Nat.beq (g0a + (a - β 0)) (j4Pair gi).1 &&
              Nat.beq (g0b + (b - β 1)) (j4Pair gi).2) <;> simp_all
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at htrue
        apply hne
        apply j4MI_injective
        rw [hgi₀]
        ext k; fin_cases k <;> simp [γ, j4MI, mi2, htrue.1.2, htrue.2]
      simp [coeffSingleInt, hcond]
  · rw [ite_eq_right (fun h => hle h.2)]
    refine (Finset.sum_eq_zero fun gi _ => ?_).symm
    have hcond : (Nat.ble (β 0) a && Nat.ble (β 1) b &&
        Nat.beq (g0a + (a - β 0)) (j4Pair gi).1 &&
        Nat.beq (g0b + (b - β 1)) (j4Pair gi).2) = false := by
      by_cases h0 : β 0 ≤ a
      · have h1 : ¬ (β 1 ≤ b) := fun h => hle ⟨h0, h⟩
        have hb1 : Nat.ble (β 1) b = false := by
          cases hb' : Nat.ble (β 1) b
          · rfl
          · exact absurd (Nat.ble_eq.mp hb') h1
        simp [hb1]
      · have hb0 : Nat.ble (β 0) a = false := by
          cases hb' : Nat.ble (β 0) a
          · rfl
          · exact absurd (Nat.ble_eq.mp hb') h0
        simp [hb0]
    simp [coeffSingleInt, hcond]

/-- Permutation invariance of the 3-pairing `gramSum` on `Fin 2` via a 6-comparator sorting network. -/
def gramSum {q : ℕ} (t4 : SymSlotP 2 4) (r : Fin q) (I : Fin 4 → Fin 2) :
    RowT 2 q (Slot2 2) :=
  gramRow t4 r I +
  gramRow t4 r ![I 0, I 2, I 1, I 3] +
  gramRow t4 r ![I 0, I 3, I 1, I 2]

private lemma gramRow_swap01 {q : ℕ} (t4 : SymSlotP 2 4) (r : Fin q) (a b c d : Fin 2) :
    gramRow t4 r ![a, b, c, d] = gramRow t4 r ![b, a, c, d] := by
  unfold gramRow
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [add_comm (unitMI a) (unitMI b), nextT_comm a b]

private lemma gramRow_swap23 {q : ℕ} (t4 : SymSlotP 2 4) (r : Fin q) (a b c d : Fin 2) :
    gramRow t4 r ![a, b, c, d] = gramRow t4 r ![a, b, d, c] := by
  unfold gramRow
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [add_comm (unitMI c) (unitMI d), nextT_comm c d]

private lemma gramRow_swapPairs {q : ℕ} (t4 : SymSlotP 2 4) (r : Fin q) (a b c d : Fin 2) :
    gramRow t4 r ![a, b, c, d] = gramRow t4 r ![c, d, a, b] := by
  unfold gramRow
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact add_comm _ _

private lemma gramSum_eta {q : ℕ} (t4 : SymSlotP 2 4) (r : Fin q) (I : Fin 4 → Fin 2) :
    gramSum t4 r I = gramSum t4 r ![I 0, I 1, I 2, I 3] := by
  have h : I = ![I 0, I 1, I 2, I 3] := by ext k; fin_cases k <;> rfl
  conv_lhs => rw [h]

private lemma gramSum_swap01 {q : ℕ} (t4 : SymSlotP 2 4) (r : Fin q) (a b c d : Fin 2) :
    gramSum t4 r ![a, b, c, d] = gramSum t4 r ![b, a, c, d] := by
  unfold gramSum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [gramRow_swap01 t4 r a b c d,
    show gramRow t4 r ![a, c, b, d] = gramRow t4 r ![b, d, a, c] from gramRow_swapPairs _ _ _ _ _ _,
    gramRow_swap01 t4 r b d a c, gramRow_swap23 t4 r d b a c,
    show gramRow t4 r ![a, d, b, c] = gramRow t4 r ![b, c, a, d] from gramRow_swapPairs _ _ _ _ _ _]
  rw [gramRow_swap01 t4 r b c a d, gramRow_swap23 t4 r c b a d,
    gramRow_swap01 t4 r d b c a, gramRow_swap23 t4 r b d c a,
    gramRow_swap01 t4 r c b d a, gramRow_swap23 t4 r b c d a]
  abel

private lemma gramSum_swap12 {q : ℕ} (t4 : SymSlotP 2 4) (r : Fin q) (a b c d : Fin 2) :
    gramSum t4 r ![a, b, c, d] = gramSum t4 r ![a, c, b, d] := by
  unfold gramSum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [gramRow_swap23 t4 r a d b c]
  abel

private lemma gramSum_swap23 {q : ℕ} (t4 : SymSlotP 2 4) (r : Fin q) (a b c d : Fin 2) :
    gramSum t4 r ![a, b, c, d] = gramSum t4 r ![a, b, d, c] := by
  unfold gramSum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [gramRow_swap23 t4 r a b c d]
  abel

private def cmp01 (I : Fin 4 → Fin 2) : Fin 4 → Fin 2 :=
  if I 0 ≤ I 1 then I else ![I 1, I 0, I 2, I 3]

private def cmp12 (I : Fin 4 → Fin 2) : Fin 4 → Fin 2 :=
  if I 1 ≤ I 2 then I else ![I 0, I 2, I 1, I 3]

private def cmp23 (I : Fin 4 → Fin 2) : Fin 4 → Fin 2 :=
  if I 2 ≤ I 3 then I else ![I 0, I 1, I 3, I 2]

private def sort4 (I : Fin 4 → Fin 2) : Fin 4 → Fin 2 :=
  cmp01 (cmp12 (cmp01 (cmp23 (cmp12 (cmp01 I)))))

private lemma gramSum_cmp01 {q : ℕ} (t4 : SymSlotP 2 4) (r : Fin q) (I : Fin 4 → Fin 2) :
    gramSum t4 r (cmp01 I) = gramSum t4 r I := by
  unfold cmp01; split_ifs
  · rfl
  · rw [gramSum_eta t4 r I]; exact (gramSum_swap01 t4 r (I 0) (I 1) (I 2) (I 3)).symm

private lemma gramSum_cmp12 {q : ℕ} (t4 : SymSlotP 2 4) (r : Fin q) (I : Fin 4 → Fin 2) :
    gramSum t4 r (cmp12 I) = gramSum t4 r I := by
  unfold cmp12; split_ifs
  · rfl
  · rw [gramSum_eta t4 r I]; exact (gramSum_swap12 t4 r (I 0) (I 1) (I 2) (I 3)).symm

private lemma gramSum_cmp23 {q : ℕ} (t4 : SymSlotP 2 4) (r : Fin q) (I : Fin 4 → Fin 2) :
    gramSum t4 r (cmp23 I) = gramSum t4 r I := by
  unfold cmp23; split_ifs
  · rfl
  · rw [gramSum_eta t4 r I]; exact (gramSum_swap23 t4 r (I 0) (I 1) (I 2) (I 3)).symm

private lemma sort4_eq_sym4Quad (I : Fin 4 → Fin 2) (ti : Fin 5)
    (hcount : Multiset.count (1 : Fin 2) (symOfTuple I).val = ti.val) :
    sort4 I = sym4Quad ti := by
  have h1 : I = ![I 0, I 1, I 2, I 3] := by ext k; fin_cases k <;> rfl
  have hcheck_count : ∀ a b c d : Fin 2,
      List.count (1 : Fin 2) [a, b, c, d] = a.val + b.val + c.val + d.val := by decide
  have hc_eq : (I 0).val + (I 1).val + (I 2).val + (I 3).val = ti.val := by
    rw [h1] at hcount
    simp only [symOfTuple, List.ofFn_succ, List.ofFn_zero, Multiset.coe_count,
      Matrix.cons_val_zero, Matrix.cons_val_succ] at hcount
    rw [← hcheck_count]
    exact hcount
  have hcheck_sort : ∀ (a b c d : Fin 2) (t : Fin 5),
      a.val + b.val + c.val + d.val = t.val →
      ∀ k : Fin 4, sort4 ![a, b, c, d] k = sym4Quad t k := by decide
  rw [h1]
  funext k
  exact hcheck_sort (I 0) (I 1) (I 2) (I 3) ti hc_eq k

private lemma gramSum_eq_sym4Quad {q : ℕ} (ti : Fin 5) (r : Fin q) :
    gramSum (sym4Equiv ti) r (repT (sym4Equiv ti)) =
      gramSum (sym4Equiv ti) r (sym4Quad ti) := by
  have hcount : Multiset.count (1 : Fin 2) (symOfTuple (repT (sym4Equiv ti))).val = ti.val := by
    rw [symOfTuple_repT]
    exact congrArg Fin.val (sym4Equiv.left_inv ti)
  rw [← sort4_eq_sym4Quad (repT (sym4Equiv ti)) ti hcount]
  unfold sort4
  rw [gramSum_cmp01, gramSum_cmp12, gramSum_cmp01, gramSum_cmp23, gramSum_cmp12, gramSum_cmp01]

private lemma metricSum_eq_sym2Pair {q : ℕ} (ti : Fin 3) (r : Fin q) :
    let t2 := sym2Equiv ti
    nextT q (repT t2 1) (Finsupp.single ((.inl t2 : Slot2 2), (0 : MI 2)) (U r (repT t2 0))) +
    nextT q (repT t2 0) (Finsupp.single ((.inl t2 : Slot2 2), (0 : MI 2)) (U r (repT t2 1))) =
    nextT q (sym2Pair ti).2 (Finsupp.single ((.inl t2 : Slot2 2), (0 : MI 2)) (U r (sym2Pair ti).1)) +
    nextT q (sym2Pair ti).1 (Finsupp.single ((.inl t2 : Slot2 2), (0 : MI 2)) (U r (sym2Pair ti).2)) := by
  dsimp only
  have hcount : Multiset.count (1 : Fin 2) (symOfTuple (repT (sym2Equiv ti))).val = ti.val := by
    rw [symOfTuple_repT]
    exact congrArg Fin.val (sym2Equiv.left_inv ti)
  generalize ha : repT (sym2Equiv ti) 0 = a
  generalize hb : repT (sym2Equiv ti) 1 = b
  have hrep : repT (sym2Equiv ti) = ![a, b] := by
    ext k; fin_cases k <;> simp [ha, hb]
  rw [hrep] at hcount
  simp only [symOfTuple, List.ofFn_succ, List.ofFn_zero, Multiset.coe_count,
    List.count_cons, List.count_nil] at hcount
  fin_cases ti <;> fin_cases a <;> fin_cases b <;> simp_all [sym2Pair]
  exact add_comm _ _

/-- Canonical `n = 2` expansion of `F_Psi2 2 q r` using `sym2Pair` and `sym4Quad`. -/
lemma F_Psi2_n2_eq {q : ℕ} (r : Fin q) :
    F_Psi2 2 q r =
      (∑ ti : Fin 3,
        (nextT q (sym2Pair ti).2 (Finsupp.single ((.inl (sym2Equiv ti) : Slot2 2), (0 : MI 2)) (U r (sym2Pair ti).1)) +
         nextT q (sym2Pair ti).1 (Finsupp.single ((.inl (sym2Equiv ti) : Slot2 2), (0 : MI 2)) (U r (sym2Pair ti).2)))) +
      (MvPolynomial.C (-(1 / 3 : ℝ)) : RingX 2 q) •
        (∑ ti : Fin 5, gramSum (sym4Equiv ti) r (sym4Quad ti)) := by
  unfold F_Psi2
  refine congrArg₂ (· + ·) ?_ (congrArg ((MvPolynomial.C (-(1 / 3 : ℝ)) : RingX 2 q) • ·) ?_)
  · rw [← Equiv.sum_comp sym2Equiv]
    refine Finset.sum_congr rfl fun ti _ => metricSum_eq_sym2Pair ti r
  · rw [← Equiv.sum_comp sym4Equiv]
    refine Finset.sum_congr rfl fun ti _ => gramSum_eq_sym4Quad ti r

private lemma wordDT2_single_other {q : ℕ} (a b : ℕ) {s s' : Slot2 2} (hne : s' ≠ s)
    (r : Fin q) (g0 : MI 2) (β : MI 2) :
    (wordDT2 q a b (Finsupp.single (s, (0 : MI 2)) (X (r, g0)))) (s', β) = 0 := by
  rw [wordDT2_single_X, ite_eq_right (fun h => hne h.1)]

private lemma wordDT2_gramRow_other {q : ℕ} (a b : ℕ) (t4 : SymSlotP 2 4) (r : Fin q)
    (J : Fin 4 → Fin 2) {s' : Slot2 2} (hne : s' ≠ .inr t4) (β : MI 2) :
    (wordDT2 q a b (gramRow t4 r J)) (s', β) = 0 := by
  unfold gramRow
  simp only [map_add, wordDT2_nextT, add_apply, wordDT2_single_other _ _ hne, add_zero]

private lemma wordDT2_gramSum_other {q : ℕ} (a b : ℕ) (t4 : SymSlotP 2 4) (r : Fin q)
    (I : Fin 4 → Fin 2) {s' : Slot2 2} (hne : s' ≠ .inr t4) (β : MI 2) :
    (wordDT2 q a b (gramSum t4 r I)) (s', β) = 0 := by
  unfold gramSum
  simp only [map_add, add_apply, wordDT2_gramRow_other _ _ _ _ _ hne, add_zero]

private lemma sym2Pair_val (ti : Fin 3) :
    ((sym2Pair ti).1.val, (sym2Pair ti).2.val) = sym2PairNat ti := by
  fin_cases ti <;> rfl

private lemma sym4Quad_val (ti : Fin 5) :
    ((sym4Quad ti 0).val, (sym4Quad ti 1).val, (sym4Quad ti 2).val, (sym4Quad ti 3).val) =
      sym4TupleNat ti := by
  fin_cases ti <;> rfl

private lemma C_intCast {n q : ℕ} (z : Int) :
    (MvPolynomial.C (z : ℝ) : RingX n q) = (z : RingX n q) :=
  map_intCast (MvPolynomial.C : ℝ →+* RingX n q) z

private lemma neg_three_ne_zero_ringX {q : ℕ} : (-3 : RingX 2 q) ≠ 0 := by
  intro h0
  have h1 := congrArg (MvPolynomial.eval (0 : Index 2 q → ℝ)) h0
  simp only [map_neg, map_ofNat, map_zero] at h1
  norm_num at h1

private lemma twelve_ne_zero_ringX {q : ℕ} : (12 : RingX 2 q) ≠ 0 := by
  intro h0
  have h1 := congrArg (MvPolynomial.eval (0 : Index 2 q → ℝ)) h0
  simp only [map_ofNat, map_zero] at h1
  norm_num at h1

/-- Master bridge for metric slots (`deg β ≥ 1` and `deg β ≥ 4 → 0`). -/
lemma wordDT2_F_Psi2_inl {q : ℕ} (ai : Fin 6) (r : Fin q) (ti : Fin 3) (β : MI 2)
    (hβ : 1 ≤ deg β) :
    (wordDT2 q (ball2 ai).1 (ball2 ai).2 (F_Psi2 2 q r)) (.inl (sym2Equiv ti), β) =
      ∑ gi : Fin 14,
        (MvPolynomial.C (coeffT2Int ai ti (β 0) (β 1) gi : ℝ) : RingX 2 q) * X (r, j4MI gi) := by
  rw [F_Psi2_n2_eq, map_add, wordDT2_const_smul, map_sum, map_sum,
    add_apply, smul_apply, smul_eq_mul, rowT_sum_apply, rowT_sum_apply]
  have h4 : (∑ tj : Fin 5,
      (wordDT2 q (ball2 ai).1 (ball2 ai).2 (gramSum (sym4Equiv tj) r (sym4Quad tj)))
        (.inl (sym2Equiv ti), β)) = 0 :=
    Finset.sum_eq_zero fun tj _ => wordDT2_gramSum_other _ _ _ _ _ Sum.inl_ne_inr β
  rw [h4, mul_zero, add_zero]
  rw [Finset.sum_eq_single_of_mem ti (Finset.mem_univ _)]
  · simp only [map_add, wordDT2_nextT, add_apply, U, unitMI_eq_mi2]
    have hab : (ball2 ai).1 + (ball2 ai).2 ≤ 2 := by fin_cases ai <;> decide
    have hdegβ : β 0 + β 1 = deg β := by simp [deg, Fin.sum_univ_two]
    have he (k : Fin 2) : e0 k + e1 k = 1 := by fin_cases k <;> decide
    have h0 := he (sym2Pair ti).1; have h1 := he (sym2Pair ti).2
    rw [wordDT2_single_X_eq_j4 _ _ _ _ _ _ β (by omega) (by omega) (by omega) (by omega),
      wordDT2_single_X_eq_j4 _ _ _ _ _ _ β (by omega) (by omega) (by omega) (by omega)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun gi _ => ?_
    have hp := sym2Pair_val ti
    simp only [coeffT2Int, ← hp, e0, e1, Int.cast_add, map_add, add_mul]
  · intro tj _ hne
    have hne' : (Sum.inl (sym2Equiv ti) : Slot2 2) ≠ .inl (sym2Equiv tj) :=
      fun e => hne (sym2Equiv.injective (Sum.inl.inj e)).symm
    simp only [map_add, wordDT2_nextT, add_apply, U, wordDT2_single_other _ _ hne', add_zero]

lemma wordDT2_F_Psi2_inl_high_zero {q : ℕ} (ai : Fin 6) (r : Fin q) (ti : Fin 3) (β : MI 2)
    (hβ : 4 ≤ deg β) :
    (wordDT2 q (ball2 ai).1 (ball2 ai).2 (F_Psi2 2 q r)) (.inl (sym2Equiv ti), β) = 0 := by
  rw [wordDT2_F_Psi2_inl ai r ti β (by omega)]
  refine Finset.sum_eq_zero fun gi _ => ?_
  have hab : (ball2 ai).1 + (ball2 ai).2 ≤ 2 := by fin_cases ai <;> decide
  have hdegβ : β 0 + β 1 = deg β := by simp [deg, Fin.sum_univ_two]
  have he (k : ℕ) (hk : k ≤ 1) : e0n k + e1n k = 1 := by interval_cases k <;> decide
  have hz (d : ℕ) (hd : d ≤ 1) (g0a g0b ga gb : ℕ) :
      coeffSingleInt ((ball2 ai).1 + e0n d) ((ball2 ai).2 + e1n d) g0a g0b (β 0) (β 1) ga gb = 0 := by
    have := he d hd
    have hfalse : (Nat.ble (β 0) ((ball2 ai).1 + e0n d) && Nat.ble (β 1) ((ball2 ai).2 + e1n d)) = false := by
      cases h0 : Nat.ble (β 0) ((ball2 ai).1 + e0n d)
      · rfl
      · cases h1 : Nat.ble (β 1) ((ball2 ai).2 + e1n d)
        · rfl
        · have := Nat.ble_eq.mp h0; have := Nat.ble_eq.mp h1; omega
    simp [coeffSingleInt, hfalse]
  have hp1 : (sym2PairNat ti).1 ≤ 1 := by fin_cases ti <;> decide
  have hp2 : (sym2PairNat ti).2 ≤ 1 := by fin_cases ti <;> decide
  simp [coeffT2Int, hz _ hp1, hz _ hp2]

/-- Master bridge for quartic slots (`deg β ≥ 2` and `deg β ≥ 5 → 0`). -/
lemma wordDT2_F_Psi2_inr {q : ℕ} (ai : Fin 6) (r : Fin q) (ti : Fin 5) (β : MI 2)
    (hβ : 2 ≤ deg β) :
    (-3 : RingX 2 q) *
      (wordDT2 q (ball2 ai).1 (ball2 ai).2 (F_Psi2 2 q r)) (.inr (sym4Equiv ti), β) =
      ∑ gi : Fin 14,
        (MvPolynomial.C (coeffT4Int ai ti (β 0) (β 1) gi : ℝ) : RingX 2 q) * X (r, j4MI gi) := by
  rw [F_Psi2_n2_eq, map_add, wordDT2_const_smul, map_sum, map_sum,
    add_apply, smul_apply, smul_eq_mul, rowT_sum_apply, rowT_sum_apply]
  have h2 : (∑ tj : Fin 3,
      (wordDT2 q (ball2 ai).1 (ball2 ai).2
        (nextT q (sym2Pair tj).2 (Finsupp.single ((.inl (sym2Equiv tj) : Slot2 2), (0 : MI 2)) (U r (sym2Pair tj).1)) +
         nextT q (sym2Pair tj).1 (Finsupp.single ((.inl (sym2Equiv tj) : Slot2 2), (0 : MI 2)) (U r (sym2Pair tj).2))))
        (.inr (sym4Equiv ti), β)) = 0 := by
    refine Finset.sum_eq_zero fun tj _ => ?_
    simp only [map_add, wordDT2_nextT, add_apply, U,
      wordDT2_single_other _ _ Sum.inr_ne_inl, add_zero]
  rw [h2, zero_add, ← mul_assoc]
  have hcancel : (-3 : RingX 2 q) * (MvPolynomial.C (-(1 / 3 : ℝ)) : RingX 2 q) = 1 := by
    rw [show (-3 : RingX 2 q) = MvPolynomial.C (-3 : ℝ) by simp only [map_neg, map_ofNat],
      ← map_mul]
    norm_num
  rw [hcancel, one_mul, Finset.sum_eq_single_of_mem ti (Finset.mem_univ _)]
  · have hab : (ball2 ai).1 + (ball2 ai).2 ≤ 2 := by fin_cases ai <;> decide
    have hdegβ : β 0 + β 1 = deg β := by simp [deg, Fin.sum_univ_two]
    have he (k : Fin 2) : e0 k + e1 k = 1 := by fin_cases k <;> decide
    have hgram (j0 j1 j2 j3 : Fin 2) :
        (wordDT2 q (ball2 ai).1 (ball2 ai).2 (gramRow (sym4Equiv ti) r ![j0, j1, j2, j3]))
          (.inr (sym4Equiv ti), β) =
        ∑ gi : Fin 14,
          (MvPolynomial.C (coeffGramPairInt (ball2 ai).1 (ball2 ai).2 j0.val j1.val j2.val j3.val
              (β 0) (β 1) (j4Pair gi).1 (j4Pair gi).2 : ℝ) : RingX 2 q) * X (r, j4MI gi) := by
      unfold gramRow
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_add, wordDT2_nextT, add_apply, unitMI_eq_mi2, mi2_add]
      have h0 := he j0; have h1 := he j1; have h2' := he j2; have h3 := he j3
      rw [wordDT2_single_X_eq_j4 _ _ _ _ _ _ β (by omega) (by omega) (by omega) (by omega),
        wordDT2_single_X_eq_j4 _ _ _ _ _ _ β (by omega) (by omega) (by omega) (by omega),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun gi _ => ?_
      simp only [coeffGramPairInt, e0, e1, Int.cast_add, map_add, add_mul, add_assoc]
    unfold gramSum
    simp only [map_add, add_apply]
    have hI : sym4Quad ti = ![sym4Quad ti 0, sym4Quad ti 1, sym4Quad ti 2, sym4Quad ti 3] := by
      ext k; fin_cases k <;> rfl
    conv_lhs => rw [hI]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hgram, hgram, hgram, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun gi _ => ?_
    have hq4 := sym4Quad_val ti
    simp only [coeffT4Int, ← hq4, Int.cast_add, map_add, add_mul]
  · intro tj _ hne
    exact wordDT2_gramSum_other _ _ _ _ _
      (fun e => hne (sym4Equiv.injective (Sum.inr.inj e)).symm) β

lemma wordDT2_F_Psi2_inr_high_zero {q : ℕ} (ai : Fin 6) (r : Fin q) (ti : Fin 5) (β : MI 2)
    (hβ : 5 ≤ deg β) :
    (wordDT2 q (ball2 ai).1 (ball2 ai).2 (F_Psi2 2 q r)) (.inr (sym4Equiv ti), β) = 0 := by
  have hmul := wordDT2_F_Psi2_inr ai r ti β (by omega)
  have hsum : (∑ gi : Fin 14,
      (MvPolynomial.C (coeffT4Int ai ti (β 0) (β 1) gi : ℝ) : RingX 2 q) * X (r, j4MI gi)) = 0 := by
    refine Finset.sum_eq_zero fun gi _ => ?_
    have hab : (ball2 ai).1 + (ball2 ai).2 ≤ 2 := by fin_cases ai <;> decide
    have hdegβ : β 0 + β 1 = deg β := by simp [deg, Fin.sum_univ_two]
    have he (k : ℕ) (hk : k ≤ 1) : e0n k + e1n k = 1 := by interval_cases k <;> decide
    have hz (j0 j1 j2 j3 ga gb : ℕ) (h0 : j0 ≤ 1) (h1 : j1 ≤ 1) (h2 : j2 ≤ 1) (h3 : j3 ≤ 1) :
        coeffGramPairInt (ball2 ai).1 (ball2 ai).2 j0 j1 j2 j3 (β 0) (β 1) ga gb = 0 := by
      have ha' := he j0 h0; have hb' := he j1 h1; have hc' := he j2 h2; have hd' := he j3 h3
      have hf1 : (Nat.ble (β 0) ((ball2 ai).1 + e0n j2 + e0n j3) &&
          Nat.ble (β 1) ((ball2 ai).2 + e1n j2 + e1n j3)) = false := by
        cases u : Nat.ble (β 0) ((ball2 ai).1 + e0n j2 + e0n j3)
        · rfl
        · cases v : Nat.ble (β 1) ((ball2 ai).2 + e1n j2 + e1n j3)
          · rfl
          · have := Nat.ble_eq.mp u; have := Nat.ble_eq.mp v; omega
      have hf2 : (Nat.ble (β 0) ((ball2 ai).1 + e0n j0 + e0n j1) &&
          Nat.ble (β 1) ((ball2 ai).2 + e1n j0 + e1n j1)) = false := by
        cases u : Nat.ble (β 0) ((ball2 ai).1 + e0n j0 + e0n j1)
        · rfl
        · cases v : Nat.ble (β 1) ((ball2 ai).2 + e1n j0 + e1n j1)
          · rfl
          · have := Nat.ble_eq.mp u; have := Nat.ble_eq.mp v; omega
      simp [coeffGramPairInt, coeffSingleInt, hf1, hf2]
    have hq4 : (sym4TupleNat ti).1 ≤ 1 ∧ (sym4TupleNat ti).2.1 ≤ 1 ∧
        (sym4TupleNat ti).2.2.1 ≤ 1 ∧ (sym4TupleNat ti).2.2.2 ≤ 1 := by fin_cases ti <;> decide
    simp [coeffT4Int, hz _ _ _ _ _ _ hq4.1 hq4.2.1 hq4.2.2.1 hq4.2.2.2,
      hz _ _ _ _ _ _ hq4.1 hq4.2.2.1 hq4.2.1 hq4.2.2.2,
      hz _ _ _ _ _ _ hq4.1 hq4.2.2.2 hq4.2.1 hq4.2.2.1]
  rw [hsum] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left neg_three_ne_zero_ringX

/-! ### 3. The `6q × 39` Douglis–Nirenberg Pencil, Swap Relation, and Cramer Lift -/

/-- Exact `6q × 39` polynomial DN matrix `dnMatrix2 q ξ` over `RingX 2 q`. -/
def dnMatrix2 (q : ℕ) (ξ : Fin 2 → RingX 2 q) : Matrix (Fin q × Fin 6) (Fin 39) (RingX 2 q) :=
  Matrix.of fun row col =>
    let W := wordDT2 q (ball2 row.2).1 (ball2 row.2).2 (F_Psi2 2 q row.1)
    if h1 : col.val < 31 then
      match highSlot (pivCol ⟨col.val, h1⟩) with
      | .inl (ti, (b0, b1)) => W (.inl (sym2Equiv ti), mi2 b0 b1)
      | .inr (ti, (b0, b1)) => (-3 : RingX 2 q) * W (.inr (sym4Equiv ti), mi2 b0 b1)
    else if h2 : col.val < 34 then
      dnSymbol2 W ξ (.inl (sym2Equiv ⟨col.val - 31, by omega⟩))
    else
      (-3 : RingX 2 q) * dnSymbol2 W ξ (.inr (sym4Equiv ⟨col.val - 34, by omega⟩))

/-- Pure `ℤ`-coefficient helper for column `col : Fin 39` at arbitrary covector `ξ : Fin 2 → R`. -/
def dnColPoly {R : Type*} [CommRing R] (ai : Fin 6) (gi : Fin 14) (ξ : Fin 2 → R)
    (col : Fin 39) : R :=
  if h1 : col.val < 31 then
    (cHigh ai gi (pivCol ⟨col.val, h1⟩) : R)
  else if h2 : col.val < 34 then
    let ti : Fin 3 := ⟨col.val - 31, by omega⟩
    (coeffT2Int ai ti 1 0 gi : R) * ξ 0 + (coeffT2Int ai ti 0 1 gi : R) * ξ 1
  else
    let ti : Fin 5 := ⟨col.val - 34, by omega⟩
    (coeffT4Int ai ti 2 0 gi : R) * (ξ 0 ^ 2) +
    (coeffT4Int ai ti 1 1 gi : R) * (ξ 0 * ξ 1) +
    (coeffT4Int ai ti 0 2 gi : R) * (ξ 1 ^ 2)

/-- Exact expansion of every entry of `dnMatrix2 q ξ` over `X (r, j4MI gi)` and `ξ`. -/
lemma dnMatrix2_apply_expand {q : ℕ} (ξ : Fin 2 → RingX 2 q) (r : Fin q) (ai : Fin 6)
    (col : Fin 39) :
    dnMatrix2 q ξ (r, ai) col =
      ∑ gi : Fin 14, X (r, j4MI gi) * dnColPoly ai gi ξ col := by
  simp only [dnMatrix2, Matrix.of_apply, dnColPoly]
  split_ifs with h1 h2
  · have hdeg : ∀ h : Fin 66,
        match highSlot h with
        | .inl (_, (b0, b1)) => 2 ≤ b0 + b1
        | .inr (_, (b0, b1)) => 3 ≤ b0 + b1 := by
      intro h; have := h.isLt; unfold highSlot; dsimp only; split_ifs <;> dsimp only <;> omega
    have hd := hdeg (pivCol ⟨col.val, h1⟩)
    unfold cHigh
    cases hs : highSlot (pivCol ⟨col.val, h1⟩) with
    | inl p =>
      rcases p with ⟨ti, b0, b1⟩
      rw [hs] at hd
      dsimp only at hd ⊢
      rw [wordDT2_F_Psi2_inl ai r ti (mi2 b0 b1) (by rw [deg_mi2]; omega)]
      refine Finset.sum_congr rfl fun gi _ => ?_
      simp [mi2, mul_comm]
    | inr p =>
      rcases p with ⟨ti, b0, b1⟩
      rw [hs] at hd
      dsimp only at hd ⊢
      rw [wordDT2_F_Psi2_inr ai r ti (mi2 b0 b1) (by rw [deg_mi2]; omega)]
      refine Finset.sum_congr rfl fun gi _ => ?_
      simp [mi2, mul_comm]
  · let ti : Fin 3 := ⟨col.val - 31, by omega⟩
    change dnSymbol2 (wordDT2 q (ball2 ai).1 (ball2 ai).2 (F_Psi2 2 q r)) ξ (.inl (sym2Equiv ti)) = _
    simp only [dnSymbol2, Fin.sum_univ_two]
    have hu0 : unitMI (0 : Fin 2) = mi2 1 0 := unitMI_eq_mi2 0
    have hu1 : unitMI (1 : Fin 2) = mi2 0 1 := unitMI_eq_mi2 1
    rw [hu0, hu1, wordDT2_F_Psi2_inl ai r ti (mi2 1 0) (by rw [deg_mi2]),
      wordDT2_F_Psi2_inl ai r ti (mi2 0 1) (by rw [deg_mi2]),
      Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun gi _ => ?_
    simp only [mi2, Matrix.cons_val_zero, Matrix.cons_val_one, C_intCast, ti]
    ring
  · let ti : Fin 5 := ⟨col.val - 34, by omega⟩
    change (-3 : RingX 2 q) *
        dnSymbol2 (wordDT2 q (ball2 ai).1 (ball2 ai).2 (F_Psi2 2 q r)) ξ (.inr (sym4Equiv ti)) = _
    simp only [dnSymbol2]
    rw [← Equiv.sum_comp sym2Equiv, Fin.sum_univ_three]
    rw [miOf12_sym2Equiv_0, miOf12_sym2Equiv_1, miOf12_sym2Equiv_2]
    have hpow0 : miPow ξ (mi2 2 0) = ξ 0 ^ 2 := by
      simp [miPow, Fin.prod_univ_two, mi2]
    have hpow1 : miPow ξ (mi2 1 1) = ξ 0 * ξ 1 := by
      simp [miPow, Fin.prod_univ_two, mi2]
    have hpow2 : miPow ξ (mi2 0 2) = ξ 1 ^ 2 := by
      simp [miPow, Fin.prod_univ_two, mi2]
    rw [hpow0, hpow1, hpow2, mul_add, mul_add]
    have hmul (β : MI 2) (m : RingX 2 q) (hβ : 2 ≤ deg β) :
        (-3 : RingX 2 q) *
          ((wordDT2 q (ball2 ai).1 (ball2 ai).2 (F_Psi2 2 q r)) (.inr (sym4Equiv ti), β) * m) =
        (∑ gi : Fin 14,
          (MvPolynomial.C (coeffT4Int ai ti (β 0) (β 1) gi : ℝ) : RingX 2 q) * X (r, j4MI gi)) * m := by
      rw [← mul_assoc, wordDT2_F_Psi2_inr ai r ti β hβ]
    rw [hmul (mi2 2 0) _ (by rw [deg_mi2]),
      hmul (mi2 1 1) _ (by rw [deg_mi2]),
      hmul (mi2 0 2) _ (by rw [deg_mi2]),
      Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun gi _ => ?_
    simp only [mi2, Matrix.cons_val_zero, Matrix.cons_val_one, C_intCast, ti]
    ring

/-- The `L`-valued specialization `dnMatrix2L p ξ` of `dnMatrix2 q ξ`. -/
def dnMatrix2L {q : ℕ} {L : Type} [Field L] [Algebra ℝ L]
    (p : Point 2 q L) (ξ : Fin 2 → L) : Matrix (Fin q × Fin 6) (Fin 39) L :=
  Matrix.of fun row col =>
    ∑ gi : Fin 14, p (X (row.1, j4MI gi)) * dnColPoly row.2 gi ξ col

lemma map_dnMatrix2 {q : ℕ} {L : Type} [Field L] [Algebra ℝ L]
    (p : Point 2 q L) (ξ : Fin 2 → RingX 2 q) :
    (dnMatrix2 q ξ).map p.toRingHom = dnMatrix2L p (fun i => p (ξ i)) := by
  ext ⟨r, ai⟩ col
  simp only [Matrix.map_apply, dnMatrix2_apply_expand, dnMatrix2L, Matrix.of_apply,
    map_sum, map_mul]
  refine Finset.sum_congr rfl fun gi _ => ?_
  congr 1
  simp only [dnColPoly]
  split_ifs <;> simp

lemma dnMatrix2L_e0 {q : ℕ} {L : Type} [Field L] [Algebra ℝ L]
    (p : Point 2 q L) (r : Fin q) (ai : Fin 6) (c : Fin 39) :
    dnMatrix2L p ![1, 0] (r, ai) c =
      ∑ gi : Fin 14, p (X (r, j4MI gi)) * (cE0 ai gi c : L) := by
  simp only [dnMatrix2L, Matrix.of_apply]
  refine Finset.sum_congr rfl fun gi _ => ?_
  congr 1
  simp only [dnColPoly, cE0]
  split_ifs <;> simp

lemma dnMatrix2L_e1 {q : ℕ} {L : Type} [Field L] [Algebra ℝ L]
    (p : Point 2 q L) (r : Fin q) (ai : Fin 6) (c : Fin 39) :
    dnMatrix2L p ![0, 1] (r, ai) c =
      ∑ gi : Fin 14, p (X (r, j4MI gi)) * (cE1 ai gi c : L) := by
  simp only [dnMatrix2L, Matrix.of_apply]
  refine Finset.sum_congr rfl fun gi _ => ?_
  congr 1
  simp only [dnColPoly, cE1]
  split_ifs <;> simp

/-- Exact swap relation between `dnMatrix2L p ![0, 1]` and `dnMatrix2L (swapPoint p) ![1, 0]`. -/
lemma dnMatrix2L_e1_swap {q : ℕ} {L : Type} [Field L] [Algebra ℝ L]
    (p : Point 2 q L) (r : Fin q) (ai : Fin 6) (j : Fin 39) :
    (12 : L) * dnMatrix2L p ![0, 1] (r, ai) j =
      ∑ k : Fin 39, dnMatrix2L (swapPoint p) ![1, 0] (r, swapBall ai) k * (qSwapEntry k j : L) := by
  rw [dnMatrix2L_e1, Finset.mul_sum]
  simp_rw [dnMatrix2L_e0, Finset.sum_mul]
  rw [Finset.sum_comm]
  let e : Fin 14 ≃ Fin 14 := ⟨swapJ4, swapJ4, swapJ4_swapJ4, swapJ4_swapJ4⟩
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun gi _ => ?_
  simp only [e, Equiv.coe_fn_mk, swapPoint_X, swapMI_j4MI, swapJ4_swapJ4]
  have hrel : (∑ k : Fin 39, (cE0 (swapBall ai) (swapJ4 gi) k : L) * (qSwapEntry k j : L)) =
      (12 : L) * (cE1 ai gi j : L) := by
    have h := congrArg (Int.cast (R := L)) (qSwap_rel ai gi j)
    simpa [Int.cast_sum, Int.cast_mul] using h
  calc (12 : L) * (p (X (r, j4MI gi)) * (cE1 ai gi j : L))
      = p (X (r, j4MI gi)) * ((12 : L) * (cE1 ai gi j : L)) := by ring
    _ = p (X (r, j4MI gi)) *
        ∑ k : Fin 39, (cE0 (swapBall ai) (swapJ4 gi) k : L) * (qSwapEntry k j : L) := by
        rw [hrel]
    _ = ∑ k : Fin 39,
        p (X (r, j4MI gi)) * (cE0 (swapBall ai) (swapJ4 gi) k : L) * (qSwapEntry k j : L) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring

/-- Every slot of `dnWeight ≥ 3` with reachable degree (`≤ 3` on `.inl`, `≤ 4` on `.inr`)
appears in `highSlot : Fin 66 → HighSlot` via a direct O(1) index formula. -/
private lemma highSlot_complete_inl (ti : Fin 3) (b0 b1 : ℕ) (h2 : 2 ≤ b0 + b1) (h3 : b0 + b1 ≤ 3) :
    ∃ h : Fin 66, highSlot h = .inl (ti, (b0, b1)) := by
  have hti := ti.isLt
  by_cases hd : b0 + b1 = 2
  · refine ⟨⟨ti.val * 7 + b1, by omega⟩, ?_⟩
    unfold highSlot
    dsimp only
    rw [dite_eq_left (by omega)]
    have hdiv : (ti.val * 7 + b1) / 7 = ti.val := by omega
    have hmod : (ti.val * 7 + b1) % 7 = b1 := by omega
    rw [hmod, ite_eq_left (by omega)]
    exact congrArg Sum.inl (Prod.ext (Fin.ext hdiv) (Prod.ext (by dsimp; omega) rfl))
  · refine ⟨⟨ti.val * 7 + (3 + b1), by omega⟩, ?_⟩
    unfold highSlot
    dsimp only
    rw [dite_eq_left (by omega)]
    have hdiv : (ti.val * 7 + (3 + b1)) / 7 = ti.val := by omega
    have hmod : (ti.val * 7 + (3 + b1)) % 7 = 3 + b1 := by omega
    rw [hmod, ite_eq_right (by omega)]
    exact congrArg Sum.inl (Prod.ext (Fin.ext hdiv) (Prod.ext (by dsimp; omega) (by dsimp; omega)))

private lemma highSlot_complete_inr (ti : Fin 5) (b0 b1 : ℕ) (h3 : 3 ≤ b0 + b1) (h4 : b0 + b1 ≤ 4) :
    ∃ h : Fin 66, highSlot h = .inr (ti, (b0, b1)) := by
  have hti := ti.isLt
  by_cases hd : b0 + b1 = 3
  · refine ⟨⟨21 + ti.val * 9 + b1, by omega⟩, ?_⟩
    unfold highSlot
    dsimp only
    rw [dite_eq_right (by omega)]
    have hdiv : (21 + ti.val * 9 + b1 - 21) / 9 = ti.val := by omega
    have hmod : (21 + ti.val * 9 + b1 - 21) % 9 = b1 := by omega
    rw [hmod, ite_eq_left (by omega)]
    exact congrArg Sum.inr (Prod.ext (Fin.ext hdiv) (Prod.ext (by dsimp; omega) rfl))
  · refine ⟨⟨21 + ti.val * 9 + (4 + b1), by omega⟩, ?_⟩
    unfold highSlot
    dsimp only
    rw [dite_eq_right (by omega)]
    have hdiv : (21 + ti.val * 9 + (4 + b1) - 21) / 9 = ti.val := by omega
    have hmod : (21 + ti.val * 9 + (4 + b1) - 21) % 9 = 4 + b1 := by omega
    rw [hmod, ite_eq_right (by omega)]
    exact congrArg Sum.inr (Prod.ext (Fin.ext hdiv) (Prod.ext (by dsimp; omega) (by dsimp; omega)))

/-- **Pivot Reduction Theorem** (`RED_HIGH`): any linear combination `W = ∑ k, a k • wordDT2 (ρ k)`
whose coefficients kill the 31 pivot columns of `dnMatrix2` automatically has `IsDNWeightLeTwo W`! -/
lemma isDNWeightLeTwo_of_piv_zero {q : ℕ} {ι : Type*} [Fintype ι]
    (ρ : ι → Fin q × Fin 6) (a : ι → RingX 2 q) (ξ : Fin 2 → RingX 2 q)
    (hpiv : ∀ i : Fin 31, ∑ k : ι, a k * dnMatrix2 q ξ (ρ k) ⟨i.val, by omega⟩ = 0) :
    IsDNWeightLeTwo (∑ k : ι, a k • wordDT2 q (ball2 (ρ k).2).1 (ball2 (ρ k).2).2 (F_Psi2 2 q (ρ k).1)) := by
  have hval (h : Fin 66) (k : ι) :
      (match highSlot h with
        | .inl (ti, (b0, b1)) =>
          (wordDT2 q (ball2 (ρ k).2).1 (ball2 (ρ k).2).2 (F_Psi2 2 q (ρ k).1))
            (.inl (sym2Equiv ti), mi2 b0 b1)
        | .inr (ti, (b0, b1)) =>
          (-3 : RingX 2 q) * (wordDT2 q (ball2 (ρ k).2).1 (ball2 (ρ k).2).2 (F_Psi2 2 q (ρ k).1))
            (.inr (sym4Equiv ti), mi2 b0 b1)) =
      ∑ gi : Fin 14, X ((ρ k).1, j4MI gi) * (cHigh (ρ k).2 gi h : RingX 2 q) := by
    have hdeg : ∀ h' : Fin 66,
        match highSlot h' with
        | .inl (_, (b0, b1)) => 2 ≤ b0 + b1
        | .inr (_, (b0, b1)) => 3 ≤ b0 + b1 := by
      intro h'; have := h'.isLt; unfold highSlot; dsimp only; split_ifs <;> dsimp only <;> omega
    have hd := hdeg h
    unfold cHigh
    cases hs : highSlot h with
    | inl p =>
      rcases p with ⟨ti, b0, b1⟩
      rw [hs] at hd
      dsimp only at hd ⊢
      rw [wordDT2_F_Psi2_inl (ρ k).2 (ρ k).1 ti (mi2 b0 b1) (by rw [deg_mi2]; omega)]
      refine Finset.sum_congr rfl fun gi _ => ?_
      simp [mi2, mul_comm]
    | inr p =>
      rcases p with ⟨ti, b0, b1⟩
      rw [hs] at hd
      dsimp only at hd ⊢
      rw [wordDT2_F_Psi2_inr (ρ k).2 (ρ k).1 ti (mi2 b0 b1) (by rw [deg_mi2]; omega)]
      refine Finset.sum_congr rfl fun gi _ => ?_
      simp [mi2, mul_comm]
  have hpiv_sum (i : Fin 31) :
      (∑ k : ι, a k * ∑ gi : Fin 14, X ((ρ k).1, j4MI gi) * (cHigh (ρ k).2 gi (pivCol i) : RingX 2 q)) = 0 := by
    have h := hpiv i
    refine (Eq.trans ?_ h)
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [dnMatrix2_apply_expand]
    refine Finset.sum_congr rfl fun gi _ => ?_
    simp [dnColPoly, i.isLt]
  have hall_high (h : Fin 66) :
      (∑ k : ι, a k * ∑ gi : Fin 14, X ((ρ k).1, j4MI gi) * (cHigh (ρ k).2 gi h : RingX 2 q)) = 0 := by
    have hcl := classifyHigh_spec h
    cases hc : classifyHigh h with
    | inl i =>
      rw [hc] at hcl; rw [← hcl]; exact hpiv_sum i
    | inr j =>
      rw [hc] at hcl; rw [← hcl]
      have h12 : (12 : RingX 2 q) *
          (∑ k : ι, a k * ∑ gi : Fin 14, X ((ρ k).1, j4MI gi) * (cHigh (ρ k).2 gi (nonPivCol j) : RingX 2 q)) = 0 := by
        rw [Finset.mul_sum]
        have hstep (k : ι) :
            (12 : RingX 2 q) * (a k * ∑ gi : Fin 14, X ((ρ k).1, j4MI gi) * (cHigh (ρ k).2 gi (nonPivCol j) : RingX 2 q)) =
            ((redHighTerms j).map fun p => (p.2 : RingX 2 q) *
              (a k * ∑ gi : Fin 14, X ((ρ k).1, j4MI gi) * (cHigh (ρ k).2 gi (pivCol p.1) : RingX 2 q))).sum := by
          have hinner (gi : Fin 14) :
              (12 : RingX 2 q) * (cHigh (ρ k).2 gi (nonPivCol j) : RingX 2 q) =
              ((redHighTerms j).map fun p => (p.2 : RingX 2 q) * (cHigh (ρ k).2 gi (pivCol p.1) : RingX 2 q)).sum := by
            have := congrArg (Int.cast (R := RingX 2 q)) (redHigh_identity j (ρ k).2 gi)
            rw [sparseSum_cast] at this
            simpa using this
          rw [mul_left_comm, Finset.mul_sum]
          have hlin : ∀ (terms : List (Fin 31 × Int)),
              a k * ∑ gi : Fin 14, X ((ρ k).1, j4MI gi) *
                (terms.map fun p => (p.2 : RingX 2 q) * (cHigh (ρ k).2 gi (pivCol p.1) : RingX 2 q)).sum =
              (terms.map fun p => (p.2 : RingX 2 q) *
                (a k * ∑ gi : Fin 14, X ((ρ k).1, j4MI gi) * (cHigh (ρ k).2 gi (pivCol p.1) : RingX 2 q))).sum := by
            intro terms
            induction terms with
            | nil => simp
            | cons p rest ih =>
              simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ← ih]
              congr 1
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun gi _ => by ring
          rw [← hlin (redHighTerms j)]
          congr 1
          refine Finset.sum_congr rfl fun gi _ => by rw [mul_left_comm, hinner gi]
        simp_rw [hstep]
        have hswap : ∀ (terms : List (Fin 31 × Int)),
            ∑ k : ι, (terms.map fun p => (p.2 : RingX 2 q) *
              (a k * ∑ gi : Fin 14, X ((ρ k).1, j4MI gi) * (cHigh (ρ k).2 gi (pivCol p.1) : RingX 2 q))).sum =
            (terms.map fun p => (p.2 : RingX 2 q) *
              ∑ k : ι, a k * ∑ gi : Fin 14, X ((ρ k).1, j4MI gi) * (cHigh (ρ k).2 gi (pivCol p.1) : RingX 2 q)).sum := by
          intro terms
          induction terms with
          | nil => simp
          | cons p rest ih =>
            simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
        rw [hswap]
        have hall0 : ∀ p ∈ redHighTerms j,
            (p.2 : RingX 2 q) *
              ∑ k : ι, a k * ∑ gi : Fin 14, X ((ρ k).1, j4MI gi) * (cHigh (ρ k).2 gi (pivCol p.1) : RingX 2 q) = 0 := by
          intro p _; rw [hpiv_sum p.1, mul_zero]
        exact List.sum_eq_zero (by intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact hall0 p hp)
      exact (mul_eq_zero.mp h12).resolve_left twelve_ne_zero_ringX
  intro ⟨s, β⟩ hwt
  rw [rowT_sum_apply]
  simp only [smul_apply, smul_eq_mul]
  have hdegβ : β 0 + β 1 = deg β := by simp [deg, Fin.sum_univ_two]
  cases s with
  | inl t2 =>
    have hge2 : 2 ≤ deg β := by simp [dnWeight] at hwt; omega
    obtain ⟨ti, rfl⟩ := sym2Equiv.surjective t2
    by_cases hge4 : 4 ≤ deg β
    · exact Finset.sum_eq_zero fun k _ => by rw [wordDT2_F_Psi2_inl_high_zero _ _ _ _ hge4, mul_zero]
    · obtain ⟨h, hh⟩ := highSlot_complete_inl ti (β 0) (β 1) (by omega) (by omega)
      have h0 := hall_high h
      refine (Eq.trans ?_ h0)
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      have hv := hval h k
      rw [hh] at hv
      dsimp only at hv
      rwa [← mi2_eta β] at hv
  | inr t4 =>
    have hge3 : 3 ≤ deg β := by simp [dnWeight] at hwt; exact hwt
    obtain ⟨ti, rfl⟩ := sym4Equiv.surjective t4
    by_cases hge5 : 5 ≤ deg β
    · exact Finset.sum_eq_zero fun k _ => by rw [wordDT2_F_Psi2_inr_high_zero _ _ _ _ hge5, mul_zero]
    · obtain ⟨h, hh⟩ := highSlot_complete_inr ti (β 0) (β 1) (by omega) (by omega)
      have h0 := hall_high h
      have hmul : (-3 : RingX 2 q) *
          ∑ k : ι, a k * (wordDT2 q (ball2 (ρ k).2).1 (ball2 (ρ k).2).2 (F_Psi2 2 q (ρ k).1))
            (.inr (sym4Equiv ti), β) = 0 := by
        rw [Finset.mul_sum]
        refine (Eq.trans ?_ h0)
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_left_comm]
        congr 1
        have hv := hval h k
        rw [hh] at hv
        dsimp only at hv
        rwa [← mi2_eta β] at hv
      exact (mul_eq_zero.mp hmul).resolve_left neg_three_ne_zero_ringX

/-- **Cramer Contradiction Lift for `n = 2`**: if ANY `39 × 39` submatrix of
`dnMatrix2L p (gradient p f)` is nonsingular (for `f ∈ ker p`), then `False`! -/
theorem clearsDN_contradiction_of_dn39 {q : ℕ} {L : Type} [Field L] [Algebra ℝ L] [CharZero L]
    (hq : qThreshold 2 < q)
    (p : Point 2 q L) (hP : RingHom.ker p.toRingHom ∈ (idealPsi2 2 q).minimalPrimes)
    (hind2 : Independent p (indices 2 q 2))
    {f : RingX 2 q} (hf0 : p f = 0)
    (ρ : Fin 39 → Fin q × Fin 6)
    (hdet : ((dnMatrix2L p (gradient p f)).submatrix ρ id).det ≠ 0) :
    False := by
  let Df : Fin 2 → RingX 2 q := fun i => rationalTotal q i f
  let A : Matrix (Fin 39) (Fin 39) (RingX 2 q) := (dnMatrix2 q Df).submatrix ρ id
  have hAdet_ne : p A.det ≠ 0 := by
    have hmap : p.toRingHom.mapMatrix A = (dnMatrix2L p (gradient p f)).submatrix ρ id := by
      ext i j
      have h1 := congrFun (congrFun (map_dnMatrix2 p Df) (ρ i)) j
      have hgrad : (fun k => p (Df k)) = gradient p f := rfl
      rw [hgrad] at h1
      simpa [A, Matrix.submatrix_apply] using h1
    rw [show p A.det = p.toRingHom A.det from rfl, RingHom.map_det, hmap]
    exact hdet
  have hAdet_notP : A.det ∉ RingHom.ker p.toRingHom := hAdet_ne
  refine clearsDN_contradiction_of_symbol (by decide : 0 < 2) hq p hP hind2 hf0 fun s => ?_
  let colOf : Slot2 2 → Fin 39
    | .inl t2 => ⟨31 + (sym2Equiv.symm t2).val, by omega⟩
    | .inr t4 => ⟨34 + (sym4Equiv.symm t4).val, by omega⟩
  let c0 : Fin 39 := colOf s
  let W : RowT 2 q (Slot2 2) :=
    ∑ k : Fin 39, A.adjugate c0 k • wordDT2 q (ball2 (ρ k).2).1 (ball2 (ρ k).2).2 (F_Psi2 2 q (ρ k).1)
  have hW_mem : W ∈ equationsT (F_Psi2 2 q) :=
    (equationsT (F_Psi2 2 q)).sum_mem fun k _ =>
      (equationsT (F_Psi2 2 q)).smul_mem _ (wordDT2_mem _ _ _)
  have hmul (j : Fin 39) :
      ∑ k : Fin 39, A.adjugate c0 k * dnMatrix2 q Df (ρ k) j =
        if c0 = j then A.det else 0 := by
    have h := congrFun (congrFun (Matrix.adjugate_mul A) c0) j
    simpa [A, Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply] using h
  have hW_wt : IsDNWeightLeTwo W := by
    refine isDNWeightLeTwo_of_piv_zero ρ (fun k => A.adjugate c0 k) Df fun i => ?_
    rw [hmul ⟨i.val, by omega⟩]
    refine ite_eq_right ?_
    intro he
    have hv := congrArg Fin.val he
    cases s with
    | inl t2 => dsimp only [c0, colOf] at hv; omega
    | inr t4 => dsimp only [c0, colOf] at hv; omega
  have hdn_lin {T : Finset (Fin 39)} (g : Fin 39 → RingX 2 q) (w : Fin 39 → RowT 2 q (Slot2 2))
      (s' : Slot2 2) :
      dnSymbol2 (∑ k ∈ T, g k • w k) Df s' = ∑ k ∈ T, g k * dnSymbol2 (w k) Df s' := by
    cases s' with
    | inl t2 =>
      simp only [dnSymbol2, rowT_sum_apply, smul_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    | inr t4 =>
      simp only [dnSymbol2, rowT_sum_apply, smul_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s2 _ => by ring
  have hcol_inj : Function.Injective colOf := by
    intro a b he
    have hv := congrArg Fin.val he
    cases a with
    | inl ta =>
      cases b with
      | inl tb =>
        dsimp only [colOf] at hv
        exact congrArg Sum.inl (sym2Equiv.symm.injective (Fin.ext (by omega)))
      | inr tb => dsimp only [colOf] at hv; omega
    | inr ta =>
      cases b with
      | inl tb => dsimp only [colOf] at hv; omega
      | inr tb =>
        dsimp only [colOf] at hv
        exact congrArg Sum.inr (sym4Equiv.symm.injective (Fin.ext (by omega)))
  have hdn_inl (t2 : SymSlotP 2 2) :
      dnSymbol2 W Df (.inl t2) = if (.inl t2 : Slot2 2) = s then A.det else 0 := by
    rw [hdn_lin]
    have heq : (∑ k : Fin 39, A.adjugate c0 k *
        dnSymbol2 (wordDT2 q (ball2 (ρ k).2).1 (ball2 (ρ k).2).2 (F_Psi2 2 q (ρ k).1)) Df (.inl t2)) =
      ∑ k : Fin 39, A.adjugate c0 k * dnMatrix2 q Df (ρ k) (colOf (.inl t2)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      simp only [dnMatrix2, Matrix.of_apply, colOf]
      have h1 : ¬ (31 + (sym2Equiv.symm t2).val < 31) := by omega
      have h2 : 31 + (sym2Equiv.symm t2).val < 34 := by omega
      rw [dite_eq_right h1, dite_eq_left h2]
      have hfin : (⟨31 + (sym2Equiv.symm t2).val - 31, by omega⟩ : Fin 3) = sym2Equiv.symm t2 := by
        apply Fin.ext; dsimp; omega
      rw [hfin, Equiv.apply_symm_apply]
    rw [heq, hmul (colOf (.inl t2))]
    by_cases hse : (Sum.inl t2 : Slot2 2) = s
    · rw [ite_eq_left hse, ite_eq_left (congrArg colOf hse.symm)]
    · rw [ite_eq_right hse, ite_eq_right (fun e => hse (hcol_inj e).symm)]
  have hdn_inr (t4 : SymSlotP 2 4) :
      dnSymbol2 W Df (.inr t4) =
        if (.inr t4 : Slot2 2) = s then (MvPolynomial.C (-(1 / 3 : ℝ)) : RingX 2 q) * A.det else 0 := by
    have hmul3 : (-3 : RingX 2 q) * dnSymbol2 W Df (.inr t4) =
        if (.inr t4 : Slot2 2) = s then A.det else 0 := by
      rw [hdn_lin, Finset.mul_sum]
      have heq : (∑ k : Fin 39, (-3 : RingX 2 q) * (A.adjugate c0 k *
          dnSymbol2 (wordDT2 q (ball2 (ρ k).2).1 (ball2 (ρ k).2).2 (F_Psi2 2 q (ρ k).1)) Df (.inr t4))) =
        ∑ k : Fin 39, A.adjugate c0 k * dnMatrix2 q Df (ρ k) (colOf (.inr t4)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_left_comm]
        congr 1
        simp only [dnMatrix2, Matrix.of_apply, colOf]
        have h1 : ¬ (34 + (sym4Equiv.symm t4).val < 31) := by omega
        have h2 : ¬ (34 + (sym4Equiv.symm t4).val < 34) := by omega
        rw [dite_eq_right h1, dite_eq_right h2]
        have hfin : (⟨34 + (sym4Equiv.symm t4).val - 34, by omega⟩ : Fin 5) = sym4Equiv.symm t4 := by
          apply Fin.ext; dsimp; omega
        rw [hfin, Equiv.apply_symm_apply]
      rw [heq, hmul (colOf (.inr t4))]
      by_cases hse : (Sum.inr t4 : Slot2 2) = s
      · rw [ite_eq_left hse, ite_eq_left (congrArg colOf hse.symm)]
      · rw [ite_eq_right hse, ite_eq_right (fun e => hse (hcol_inj e).symm)]
    have hinv : (MvPolynomial.C (-(1 / 3 : ℝ)) : RingX 2 q) * (-3 : RingX 2 q) = 1 := by
      rw [show (-3 : RingX 2 q) = MvPolynomial.C (-3 : ℝ) by simp only [map_neg, map_ofNat],
        ← map_mul]
      norm_num
    have hstep := congrArg ((MvPolynomial.C (-(1 / 3 : ℝ)) : RingX 2 q) * ·) hmul3
    rw [← mul_assoc, hinv, one_mul] at hstep
    rw [hstep]
    split_ifs <;> simp
  cases s with
  | inl t2 =>
    refine ⟨W, hW_mem, hW_wt, A.det, hAdet_notP, fun s' => ?_⟩
    cases s' with
    | inl t2' => exact hdn_inl t2'
    | inr t4' => rw [hdn_inr t4', ite_eq_right Sum.inr_ne_inl, ite_eq_right Sum.inr_ne_inl]
  | inr t4 =>
    have hc_notP : (MvPolynomial.C (-(1 / 3 : ℝ)) : RingX 2 q) * A.det ∉ RingHom.ker p.toRingHom := by
      intro hmem
      have h0 : p ((MvPolynomial.C (-(1 / 3 : ℝ)) : RingX 2 q) * A.det) = 0 := hmem
      rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes] at h0
      have hc0 : (algebraMap ℝ L) (-(1 / 3 : ℝ)) ≠ 0 := by
        rw [map_ne_zero_iff _ (algebraMap ℝ L).injective]; norm_num
      exact hAdet_ne ((mul_eq_zero.mp h0).resolve_left hc0)
    refine ⟨W, hW_mem, hW_wt, (MvPolynomial.C (-(1 / 3 : ℝ)) : RingX 2 q) * A.det, hc_notP, fun s' => ?_⟩
    cases s' with
    | inl t2' => rw [hdn_inl t2', ite_eq_right Sum.inl_ne_inr, ite_eq_right Sum.inl_ne_inr]
    | inr t4' => exact hdn_inr t4'

end AlgebraicBridge

end HigherOrderPDE.HigherIsometric.AllPoints
end
