module

public import gromov.local_decomp.flat_germ_one
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-!
Universal `3 → 7` order-8 polynomial multiplier `multiplier37 ∈ coeffs 3 7 8 ∩ ideal 3 7`.

Overview of the exact polynomial-ring reduction over `RingX 3 7` (no denominators anywhere):
1. From `F 3 7 r` (`r : Fin 7`), define the metric `G37`, its determinant `detG37`, adjugate
   `adjG37`, numerator Christoffel symbols `GammaNum37`, tangential rows `Tnum37 k ∈ equations`,
   and purely 0th-order normal rows `Nnum37 r = ∑ s, IINum37 r s • eSlot37 s ∈ equations`.
2. Taking the `4 × 4` submatrix `ANum37` on pivot rows `(0, 1, 2, 3)` and pivot slots
   `(0, 1, 3, 5)` (leaving free slots `fcols = (2, 4)`), Cramer's rule eliminates the 4 pivot
   slots via `Elim37 s = detA37 • eSlot37 s - ∑ c, BNum37 s c • uFree37 c ∈ equations`.
3. Eliminating the pivot slots from `Tnum37 k` yields 3 first-order reduced PDEs
   `Rnum37 k ∈ equations` in the 2 free unknowns `uFree37 0, uFree37 1`, with coefficients
   `Pcoef37 k i c ∈ coeffs 3 7 2` and `Qcoef37 k c ∈ coeffs 3 7 3`.
4. Prolonging `Rnum37 k` up to multi-index degree `5` (`56 × 3 = 168` rows) against the
   `84 × 2 = 168` jet unknowns `∂^β uFree37 c` (`|β| ≤ 6`) produces the `168 × 168` matrix
   `MNum37` with entries in `coeffs 3 7 8`.
5. Dropping 3 rows `((3,2,0),0), ((4,1,0),0), ((5,0,0),0)` and appending 3 degree-6 unit rows
   `e_{((0,6,0),0)}, e_{((6,0,0),0)}, e_{((6,0,0),1)}` gives `QNum37 : Matrix (Fin 168) (Fin 168) (RingX 3 7)`.
6. At every real jet where `detG37`, `detA37`, `QNum37.det`, and the cubic pencil discriminant
   `discSymbol37` are nonzero, the degree-6 constant-coefficient symbol `S₆(B₀, B₁)` has 3
   linearly independent plane-wave kernel vectors over `ℂ` (from the 3 distinct generalized
   eigenvalues of `det(u B₀ + v B₁) = 0`), forcing `ker(P_ℂ) ⊆ {deg 6}` and hence forcing
   `QNum37.adjugate (zeroCol c) (165 + m) = 0` identically in `RingX 3 7`.
7. Therefore `multiplier37 := detA37 * QNum37.det ∈ coeffs 3 7 8 ∩ ideal 3 7`, with `8 ≤ limit 3`.
-/

set_option autoImplicit false
noncomputable section

open scoped Matrix BigOperators
open MvPolynomial Gromov Gromov.Jets Gromov.Universal

namespace Gromov.LocalDecomp.Multiplier37

-- ============================================================================
-- Section 1: Concrete 3-Variable Multi-Indices and 6 Symmetric Slots
-- ============================================================================

/-- Concrete 3-variable multi-index `(a, b, c) : ℕ × ℕ × ℕ`. -/
abbrev MI3 := ℕ × ℕ × ℕ

def MI3.deg (α : MI3) : ℕ := α.1 + α.2.1 + α.2.2

def MI3.toMI (α : MI3) : MI 3 := ![α.1, α.2.1, α.2.2]

def MI3.zero : MI3 := (0, 0, 0)

def MI3.add (α β : MI3) : MI3 := (α.1 + β.1, α.2.1 + β.2.1, α.2.2 + β.2.2)

def MI3.sub (α β : MI3) : MI3 := (α.1 - β.1, α.2.1 - β.2.1, α.2.2 - β.2.2)

def MI3.le (α β : MI3) : Bool := α.1 ≤ β.1 && α.2.1 ≤ β.2.1 && α.2.2 ≤ β.2.2

def MI3.unit : Fin 3 → MI3
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | 2 => (0, 0, 1)

def MI3.choose (α β : MI3) : ℕ :=
  α.1.choose β.1 * α.2.1.choose β.2.1 * α.2.2.choose β.2.2

def MI3.fact (α : MI3) : ℕ :=
  α.1.factorial * α.2.1.factorial * α.2.2.factorial

def MI3.word (α : MI3) : List (Fin 3) :=
  List.replicate α.1 0 ++ List.replicate α.2.1 1 ++ List.replicate α.2.2 2

lemma MI3.toMI_zero : MI3.zero.toMI = (0 : MI 3) := by
  funext i; fin_cases i <;> rfl

lemma MI3.toMI_unit (i : Fin 3) : (MI3.unit i).toMI = unitMI i := by
  fin_cases i <;> funext j <;> fin_cases j <;> rfl

lemma MI3.toMI_add (α β : MI3) : (α.add β).toMI = α.toMI + β.toMI := by
  funext i; fin_cases i <;> rfl

lemma MI3.deg_eq (α : MI3) : Gromov.Jets.deg α.toMI = α.deg := by
  unfold Gromov.Jets.deg MI3.deg MI3.toMI
  simp [Fin.sum_univ_three, add_assoc]

lemma MI3.toMI_injective : Function.Injective MI3.toMI := by
  intro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [MI3.toMI] at h0 h1 h2
  simp [h0, h1, h2]

/-- Graded-lexicographic list of all `MI3` with exact total degree `d`. -/
def homMI3List (d : ℕ) : List MI3 :=
  (List.range (d + 1)).flatMap fun a =>
    (List.range (d + 1 - a)).map fun b => (a, b, d - a - b)

/-- Graded-lexicographic list of all `MI3` with total degree `≤ d`. -/
def leMI3List (d : ℕ) : List MI3 :=
  (List.range (d + 1)).flatMap homMI3List

/-- All `168` rows `(α, k)` (`|α| ≤ 5`, `k : Fin 3`) in graded-lex order. -/
def allRowsList : List (MI3 × Fin 3) :=
  (leMI3List 5).flatMap fun α => [(α, 0), (α, 1), (α, 2)]

/-- The 3 dropped rows from `allRowsList`. -/
def isDroppedRow (r : MI3 × Fin 3) : Bool :=
  r == ((3, 2, 0), 0) || r == ((4, 1, 0), 0) || r == ((5, 0, 0), 0)

/-- The `165` kept rows of `MNum37`. -/
def keptRowsList : List (MI3 × Fin 3) :=
  allRowsList.filter fun r => !isDroppedRow r

/-- All `168` columns `(β, c)` (`|β| ≤ 6`, `c : Fin 2`) in graded-lex order. -/
def allColsList : List (MI3 × Fin 2) :=
  (leMI3List 6).flatMap fun β => [(β, 0), (β, 1)]

/-- The 3 appended degree-6 free column targets. -/
def freeCols3 : Fin 3 → MI3 × Fin 2
  | 0 => ((0, 6, 0), 0)
  | 1 => ((6, 0, 0), 0)
  | 2 => ((6, 0, 0), 1)

lemma homMI3List_mem_deg {d : ℕ} {α : MI3} (hα : α ∈ homMI3List d) : α.deg = d := by
  simp only [homMI3List, List.mem_flatMap, List.mem_range, List.mem_map] at hα
  rcases hα with ⟨a, ha, b, hb, rfl⟩
  simp only [MI3.deg]; omega

lemma homMI3List_length (d : ℕ) : (homMI3List d).length = (d + 1) * (d + 2) / 2 := by
  induction d with
  | zero => decide
  | succ d _ =>
    -- Direct calculation for small `d` or induction; here we only need `d ≤ 6`!
    unfold homMI3List
    simp only [List.length_flatMap, List.length_map, List.length_range]
    -- Sum `∑ a ∈ range (d + 2), (d + 2 - a)`
    have hsum : ∀ n : ℕ, 2 * ((List.range n).map fun a => n - a).sum = n * (n + 1) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
        have hcomp : ((fun a => n + 1 - a) ∘ Nat.succ) = fun a => n - a := by
          funext a; simp
        rw [hcomp, Nat.sub_zero, Nat.mul_add, ih]
        ring
    have h2 := hsum (d + 2)
    have hdiv : ((List.range (d + 2)).map fun a => d + 2 - a).sum = (d + 2) * (d + 2 + 1) / 2 := by
      omega
    simpa [Nat.add_assoc] using hdiv

lemma homMI3List_nodup (d : ℕ) : (homMI3List d).Nodup := by
  unfold homMI3List
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => (List.nodup_range).map fun b₁ b₂ h => ?_, ?_⟩
  · exact (Prod.mk.inj (Prod.mk.inj h).2).1
  · refine List.nodup_range.imp fun hne x hx₁ hx₂ => ?_
    simp only [List.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨b₁, _, rfl⟩
    rcases hx₂ with ⟨b₂, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

lemma leMI3List_nodup (d : ℕ) : (leMI3List d).Nodup := by
  unfold leMI3List
  rw [List.nodup_flatMap]
  refine ⟨fun k _ => homMI3List_nodup k, ?_⟩
  refine List.nodup_range.imp fun hne α h₁ h₂ => ?_
  exact hne ((homMI3List_mem_deg h₁).symm.trans (homMI3List_mem_deg h₂))

lemma leMI3List_mem_deg {d : ℕ} {α : MI3} (hα : α ∈ leMI3List d) : α.deg ≤ d := by
  simp only [leMI3List, List.mem_flatMap, List.mem_range] at hα
  rcases hα with ⟨k, hk, hmem⟩
  have := homMI3List_mem_deg hmem; omega

lemma leMI3List_length_five : (leMI3List 5).length = 56 := by
  simp only [leMI3List, List.length_flatMap, homMI3List_length]; decide

lemma leMI3List_length_six : (leMI3List 6).length = 84 := by
  simp only [leMI3List, List.length_flatMap, homMI3List_length]; decide

lemma allRowsList_nodup : allRowsList.Nodup := by
  unfold allRowsList
  rw [List.nodup_flatMap]
  refine ⟨fun α _ => by simp, ?_⟩
  refine (leMI3List_nodup 5).imp fun hne x hx₁ hx₂ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
  rcases hx₁ with rfl | rfl | rfl <;> rcases hx₂ with h | h | h <;>
    exact hne (Prod.mk.inj h).1

lemma allColsList_length : allColsList.length = 168 := by
  unfold allColsList
  simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
    List.sum_replicate, smul_eq_mul, leMI3List_length_six]

lemma allColsList_nodup : allColsList.Nodup := by
  unfold allColsList
  rw [List.nodup_flatMap]
  refine ⟨fun β _ => by simp, ?_⟩
  refine (leMI3List_nodup 6).imp fun hne x hx₁ hx₂ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;>
    exact hne (Prod.mk.inj h).1

lemma keptRowsList_length : keptRowsList.length = 165 := by
  have hall : allRowsList.length = 168 := by
    unfold allRowsList
    simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, smul_eq_mul, leMI3List_length_five]
  have hdrop : (allRowsList.filter isDroppedRow).length = 3 := by
    have hsub : ∀ r, r ∈ allRowsList.filter isDroppedRow ↔
        r ∈ [((3, 2, 0), (0 : Fin 3)), ((4, 1, 0), 0), ((5, 0, 0), 0)] := by
      intro r
      simp only [List.mem_filter, isDroppedRow, Bool.or_eq_true, beq_iff_eq,
        List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro ⟨_, h⟩
        rcases h with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · intro h
        have hmem_deg5 (α : MI3) (hα : α.deg = 5) : (α, (0 : Fin 3)) ∈ allRowsList := by
          have h1 : α ∈ homMI3List 5 := by
            rcases α with ⟨a, b, d⟩
            simp only [MI3.deg] at hα
            simp only [homMI3List, List.mem_flatMap, List.mem_range, List.mem_map]
            exact ⟨a, by omega, b, by omega, Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))⟩
          simp only [allRowsList, List.mem_flatMap, leMI3List, List.mem_range, List.mem_cons]
          exact ⟨α, ⟨5, by omega, h1⟩, Or.inl rfl⟩
        rcases h with rfl | rfl | rfl
        · exact ⟨hmem_deg5 _ (by decide), Or.inl (Or.inl rfl)⟩
        · exact ⟨hmem_deg5 _ (by decide), Or.inl (Or.inr rfl)⟩
        · exact ⟨hmem_deg5 _ (by decide), Or.inr rfl⟩
    have hnd1 : (allRowsList.filter isDroppedRow).Nodup := allRowsList_nodup.filter _
    have hnd2 : ([((3, 2, 0), (0 : Fin 3)), ((4, 1, 0), 0), ((5, 0, 0), 0)]).Nodup := by decide
    have hperm : (allRowsList.filter isDroppedRow).Perm
        [((3, 2, 0), (0 : Fin 3)), ((4, 1, 0), 0), ((5, 0, 0), 0)] :=
      (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hsub
    rw [hperm.length_eq]; rfl
  have hpart : ∀ (l : List (MI3 × Fin 3)) (p : MI3 × Fin 3 → Bool),
      (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
    intro l p
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p a <;> simp <;> omega
  have hlen := hpart allRowsList isDroppedRow
  unfold keptRowsList
  omega

/-- Indexed lookup for the `165` kept rows. -/
def keptRow (i : Fin 165) : MI3 × Fin 3 :=
  keptRowsList.get (i.cast keptRowsList_length.symm)

/-- Indexed lookup for the `168` columns. -/
def colOf (j : Fin 168) : MI3 × Fin 2 :=
  allColsList.get (j.cast allColsList_length.symm)

lemma colOf_injective : Function.Injective colOf := by
  intro i j h
  have h1 := (List.Nodup.get_inj_iff allColsList_nodup).mp h
  exact Fin.ext (congrArg Fin.val h1)

def zeroColIdx : Fin 2 → Fin 168
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩

def freeColIdx : Fin 3 → Fin 168
  | 0 => ⟨124, by decide⟩
  | 1 => ⟨166, by decide⟩
  | 2 => ⟨167, by decide⟩

lemma colOf_zeroColIdx (c : Fin 2) : colOf (zeroColIdx c) = (MI3.zero, c) := by
  fin_cases c
  · rfl
  · rfl

lemma colOf_freeColIdx (m : Fin 3) : colOf (freeColIdx m) = freeCols3 m := by
  fin_cases m
  · rfl
  · rfl
  · rfl

lemma keptRow_deg_le (i : Fin 165) : (keptRow i).1.deg ≤ 5 := by
  have hmem : keptRow i ∈ keptRowsList := List.get_mem _ _
  have hmem' : keptRow i ∈ allRowsList := (List.mem_filter.mp hmem).1
  simp only [allRowsList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem'
  rcases hmem' with ⟨α, hα, heq | heq | heq⟩ <;> (rw [heq]; exact leMI3List_mem_deg hα)

lemma colOf_deg_le (j : Fin 168) : (colOf j).1.deg ≤ 6 := by
  have hmem : colOf j ∈ allColsList := List.get_mem _ _
  simp only [allColsList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨β, hβ, heq | heq⟩ <;> (rw [heq]; exact leMI3List_mem_deg hβ)

lemma colOf_mem_deg6 (β : MI3) (hβ : β.deg = 6) (c : Fin 2) :
    ∃ j : Fin 168, colOf j = (β, c) := by
  have hmem : (β, c) ∈ allColsList := by
    have hβ_hom : β ∈ homMI3List 6 := by
      rcases β with ⟨a, b, d⟩
      simp only [MI3.deg] at hβ
      simp only [homMI3List, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨a, by omega, b, by omega, Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))⟩
    simp only [allColsList, List.mem_flatMap, leMI3List]
    refine ⟨β, ⟨6, List.mem_range.mpr (by omega), hβ_hom⟩, ?_⟩
    fin_cases c <;> simp
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp hmem
  exact ⟨k.cast allColsList_length, by simpa [colOf] using hk⟩

lemma colOf_mem_le6 (β : MI3) (hβ : β.deg ≤ 6) (c : Fin 2) :
    ∃ j : Fin 168, colOf j = (β, c) := by
  have hmem : (β, c) ∈ allColsList := by
    have hβ_hom : β ∈ homMI3List β.deg := by
      rcases β with ⟨a, b, d⟩
      simp only [MI3.deg, homMI3List, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨a, by omega, b, by omega, Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))⟩
    simp only [allColsList, List.mem_flatMap, leMI3List]
    refine ⟨β, ⟨β.deg, List.mem_range.mpr (by omega), hβ_hom⟩, ?_⟩
    fin_cases c <;> simp
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp hmem
  exact ⟨k.cast allColsList_length, by simpa [colOf] using hk⟩

/-- Canonical 6 symmetric slots of `Fin 3 × Fin 3`:
`0:(0,0), 1:(0,1), 2:(0,2), 3:(1,1), 4:(1,2), 5:(2,2)`. -/
def slotPair3 : Fin 6 → Fin 3 × Fin 3
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 2)
  | 3 => (1, 1) | 4 => (1, 2) | 5 => (2, 2)

def symId3 (i j : Fin 3) : Fin 6 :=
  match i.val, j.val with
  | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 0, 2 => 2 | 2, 0 => 2
  | 1, 1 => 3 | 1, 2 => 4 | 2, 1 => 4
  | _, _ => 5

def slotMult3 (s : Fin 6) : ℕ :=
  if (slotPair3 s).1 = (slotPair3 s).2 then 1 else 2

def pivRows4 : Fin 4 → Fin 7
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3

def pivCols4 : Fin 4 → Fin 6
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 5

def freeCols2 : Fin 2 → Fin 6
  | 0 => 2 | 1 => 4

lemma symId3_comm (i j : Fin 3) : symId3 i j = symId3 j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma symId3_slotPair3 (s : Fin 6) : symId3 (slotPair3 s).1 (slotPair3 s).2 = s := by
  fin_cases s <;> rfl

lemma sum_pair3_eq_sum_slot {M : Type*} [AddCommMonoid M] (f : Fin 3 → Fin 3 → M)
    (hf : ∀ i j, f i j = f j i) :
    (∑ i : Fin 3, ∑ j : Fin 3, f i j) =
      ∑ s : Fin 6, slotMult3 s • f (slotPair3 s).1 (slotPair3 s).2 := by
  rw [Fin.sum_univ_three]
  simp_rw [Fin.sum_univ_three]
  rw [Fin.sum_univ_six]
  simp only [slotMult3, slotPair3, Fin.isValue, ↓reduceIte, one_smul, two_smul,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide]
  rw [hf 1 0, hf 2 0, hf 2 1]
  abel

-- ============================================================================
-- Section 2: Commuting Derivations & Iterated Leibniz Rule on `RingX 3 7`
-- ============================================================================

/-- Iterated total derivative `∂^l` on `RingX 3 7`. -/
def wordTotal : List (Fin 3) → RingX 3 7 →+ RingX 3 7
  | [] => AddMonoidHom.id _
  | i :: l => (wordTotal l).comp (total 7 i).toLinearMap.toAddMonoidHom

@[simp] lemma wordTotal_nil (f : RingX 3 7) : wordTotal [] f = f := rfl

@[simp] lemma wordTotal_cons (i : Fin 3) (l : List (Fin 3)) (f : RingX 3 7) :
    wordTotal (i :: l) f = wordTotal l (total 7 i f) := rfl

lemma wordTotal_append (l₁ l₂ : List (Fin 3)) (f : RingX 3 7) :
    wordTotal (l₁ ++ l₂) f = wordTotal l₂ (wordTotal l₁ f) := by
  induction l₁ generalizing f with
  | nil => rfl
  | cons i l ih => simp [ih]

lemma wordD_append_list (l₁ l₂ : List (Fin 3)) (w : Row 3 7) :
    wordD 7 (l₁ ++ l₂) w = wordD 7 l₂ (wordD 7 l₁ w) := by
  induction l₁ generalizing w with
  | nil => rfl
  | cons i l ih => exact ih (next 7 i w)

lemma total_comm (i j : Fin 3) (f : RingX 3 7) :
    total 7 i (total 7 j f) = total 7 j (total 7 i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p t hp =>
    rcases t with ⟨r, a⟩
    simp only [Derivation.leibniz, smul_eq_mul, total_X, map_add, hp]
    rw [add_assoc a (unitMI j) (unitMI i), add_comm (unitMI j) (unitMI i), ← add_assoc]
    ring

lemma next_comm (i j : Fin 3) (w : Row 3 7) :
    next 7 i (next 7 j w) = next 7 j (next 7 i w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single s f =>
    simp only [next_single, map_add, total_comm, inc]
    have h1 : (s.1, s.2 + unitMI j + unitMI i) = (s.1, s.2 + unitMI i + unitMI j) := by
      congr 1; rw [add_assoc, add_comm (unitMI j) (unitMI i), ← add_assoc]
    rw [h1]
    abel

lemma wordD_replicate_succ (i : Fin 3) (m : ℕ) (w : Row 3 7) :
    wordD 7 (List.replicate (m + 1) i) w = next 7 i (wordD 7 (List.replicate m i) w) := by
  rw [List.replicate_succ', wordD_append_list]; rfl

lemma wordTotal_replicate_succ (i : Fin 3) (m : ℕ) (f : RingX 3 7) :
    wordTotal (List.replicate (m + 1) i) f = total 7 i (wordTotal (List.replicate m i) f) := by
  rw [List.replicate_succ', wordTotal_append]; rfl

lemma wordTotal_mem_coeffs {k : ℕ} (l : List (Fin 3)) {f : RingX 3 7} (hf : f ∈ coeffs 3 7 k) :
    wordTotal l f ∈ coeffs 3 7 (k + l.length) := by
  induction l generalizing k f with
  | nil => simpa using hf
  | cons i l ih =>
    have h1 : total 7 i f ∈ coeffs 3 7 (k + 1) := deriv_raises i hf
    have h2 := ih h1
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 l.length] using h2

lemma wordTotal_miWord_mem_coeffs {k : ℕ} (α : MI3) {f : RingX 3 7} (hf : f ∈ coeffs 3 7 k) :
    wordTotal α.word f ∈ coeffs 3 7 (k + α.deg) := by
  have hlen : α.word.length = α.deg := by
    simp [MI3.word, MI3.deg, add_assoc]
  rw [← hlen]
  exact wordTotal_mem_coeffs α.word hf

/-- 1D iterated Leibniz rule along a single coordinate `i : Fin 3`. -/
lemma wordD_replicate_smul (i : Fin 3) (m : ℕ) (f : RingX 3 7) (w : Row 3 7) :
    wordD 7 (List.replicate m i) (f • w) =
      ∑ k ∈ Finset.range (m + 1),
        ((m.choose k : RingX 3 7) * wordTotal (List.replicate (m - k) i) f) •
          wordD 7 (List.replicate k i) w := by
  induction m with
  | zero => simp [wordD]
  | succ m ih =>
    rw [wordD_replicate_succ, ih, map_sum]
    simp_rw [next_product]
    rw [Finset.sum_add_distrib]
    have hnat (n : ℕ) : rationalTotal 7 i (n : RingX 3 7) = 0 := by
      change total 7 i (n : RingX 3 7) = 0
      induction n with
      | zero => simp
      | succ n ihn => simp [Nat.cast_succ, ihn]
    -- First sum: `k = 0..m`, differentiating the coefficient
    have hsum1 :
        (∑ k ∈ Finset.range (m + 1),
          rationalTotal 7 i ((m.choose k : RingX 3 7) * wordTotal (List.replicate (m - k) i) f) •
            wordD 7 (List.replicate k i) w) =
        ∑ k ∈ Finset.range (m + 1),
          ((m.choose k : RingX 3 7) * wordTotal (List.replicate (m + 1 - k) i) f) •
            wordD 7 (List.replicate k i) w := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      rw [Derivation.leibniz, hnat, smul_zero, add_zero, smul_eq_mul, hsub]
      change ((m.choose k : RingX 3 7) * total 7 i (wordTotal (List.replicate (m - k) i) f)) • _ = _
      rw [← wordTotal_replicate_succ]
    -- Second sum: `k = 0..m`, shifting index `k ↦ k + 1`
    have hsum2 :
        (∑ k ∈ Finset.range (m + 1),
          ((m.choose k : RingX 3 7) * wordTotal (List.replicate (m - k) i) f) •
            next 7 i (wordD 7 (List.replicate k i) w)) =
        ∑ k ∈ Finset.range (m + 1),
          ((m.choose k : RingX 3 7) * wordTotal (List.replicate (m + 1 - (k + 1)) i) f) •
            wordD 7 (List.replicate (k + 1) i) w := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.add_sub_add_right, wordD_replicate_succ]
    rw [hsum1, hsum2]
    -- Split `range (m + 2)` into `k = 0`, `k = 1..m`, `k = m + 1` using Pascal's identity
    rw [Finset.sum_range_succ' (f := fun k => ((m.choose k : RingX 3 7) *
        wordTotal (List.replicate (m + 1 - k) i) f) • wordD 7 (List.replicate k i) w)]
    rw [Finset.sum_range_succ (f := fun k => ((m.choose k : RingX 3 7) *
        wordTotal (List.replicate (m + 1 - (k + 1)) i) f) • wordD 7 (List.replicate (k + 1) i) w)]
    rw [Finset.sum_range_succ' (f := fun k => (((m + 1).choose k : RingX 3 7) *
        wordTotal (List.replicate (m + 1 - k) i) f) • wordD 7 (List.replicate k i) w)]
    rw [Finset.sum_range_succ (f := fun k => (((m + 1).choose (k + 1) : RingX 3 7) *
        wordTotal (List.replicate (m + 1 - (k + 1)) i) f) • wordD 7 (List.replicate (k + 1) i) w)]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul]
    have hrearr (A B C D : Row 3 7) : A + B + (C + D) = (A + C) + D + B := by abel
    rw [hrearr, ← Finset.sum_add_distrib]
    have hmid :
        (∑ k ∈ Finset.range m,
          (((m.choose (k + 1) : RingX 3 7) * wordTotal (List.replicate (m + 1 - (k + 1)) i) f) •
              wordD 7 (List.replicate (k + 1) i) w +
            ((m.choose k : RingX 3 7) * wordTotal (List.replicate (m + 1 - (k + 1)) i) f) •
              wordD 7 (List.replicate (k + 1) i) w)) =
        ∑ k ∈ Finset.range m,
          (((m + 1).choose (k + 1) : RingX 3 7) * wordTotal (List.replicate (m + 1 - (k + 1)) i) f) •
            wordD 7 (List.replicate (k + 1) i) w := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← add_smul, ← add_mul, Nat.choose_succ_succ m k]
      push_cast
      rw [add_comm (m.choose k : RingX 3 7)]
    rw [hmid]

/-- 3D multi-index Leibniz rule for `wordD 7 α.word (f • w)`. -/
lemma wordD_miWord_smul (α : MI3) (f : RingX 3 7) (w : Row 3 7) :
    wordD 7 α.word (f • w) =
      ∑ a ∈ Finset.range (α.1 + 1), ∑ b ∈ Finset.range (α.2.1 + 1), ∑ c ∈ Finset.range (α.2.2 + 1),
        ((MI3.choose α (a, b, c) : RingX 3 7) * wordTotal (MI3.sub α (a, b, c)).word f) •
          wordD 7 (MI3.word (a, b, c)) w := by
  rcases α with ⟨a₀, b₀, c₀⟩
  change wordD 7 ((List.replicate a₀ 0 ++ List.replicate b₀ 1) ++ List.replicate c₀ 2) (f • w) = _
  rw [wordD_append_list, wordD_append_list]
  rw [wordD_replicate_smul 0 a₀ f w, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [wordD_replicate_smul 1 b₀, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [wordD_replicate_smul 2 c₀]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hwt_nat : ∀ (i : Fin 3) (n m : ℕ) (g : RingX 3 7),
      wordTotal (List.replicate m i) ((n : RingX 3 7) * g) =
        (n : RingX 3 7) * wordTotal (List.replicate m i) g := by
    intro i n m g
    induction m with
    | zero => simp
    | succ m ih =>
      rw [wordTotal_replicate_succ, ih, Derivation.leibniz, wordTotal_replicate_succ]
      have h0 : total 7 i (n : RingX 3 7) = 0 := by
        induction n with
        | zero => simp
        | succ n _ => simp [Nat.cast_succ]
      rw [h0, smul_zero, add_zero, smul_eq_mul]
  rw [hwt_nat 1, hwt_nat 2, hwt_nat 2]
  simp only [MI3.choose, MI3.sub, MI3.word, wordTotal_append, wordD_append_list, Nat.cast_mul]
  congr 1
  ring

/-- `wordD 7 (α.word)` applied to `next 7 i w` equals `wordD 7 ((α.add (MI3.unit i)).word) w`. -/
lemma wordD_miWord_next (α : MI3) (i : Fin 3) (w : Row 3 7) :
    wordD 7 α.word (next 7 i w) = wordD 7 (α.add (MI3.unit i)).word w := by
  have hcomm : ∀ (l : List (Fin 3)) (j : Fin 3) (u : Row 3 7),
      wordD 7 l (next 7 j u) = next 7 j (wordD 7 l u) := by
    intro l j u
    induction l generalizing u with
    | nil => rfl
    | cons a l ih =>
      change wordD 7 l (next 7 a (next 7 j u)) = next 7 j (wordD 7 l (next 7 a u))
      rw [next_comm a j u, ih]
  rcases α with ⟨a, b, c⟩
  fin_cases i
  · change wordD 7 (MI3.word (a, b, c)) (next 7 0 w) = wordD 7 (MI3.add (a, b, c) (MI3.unit 0)).word w
    simp only [MI3.add, MI3.unit, MI3.word, add_zero]
    rw [wordD_append_list, wordD_append_list, wordD_append_list, wordD_append_list]
    rw [hcomm (List.replicate a 0) 0 w, ← wordD_replicate_succ 0 a]
  · change wordD 7 (MI3.word (a, b, c)) (next 7 1 w) = wordD 7 (MI3.add (a, b, c) (MI3.unit 1)).word w
    simp only [MI3.add, MI3.unit, MI3.word, add_zero]
    rw [wordD_append_list, wordD_append_list, wordD_append_list, wordD_append_list]
    rw [hcomm (List.replicate a 0) 1 w, hcomm (List.replicate b 1) 1, ← wordD_replicate_succ 1 b]
  · change wordD 7 (MI3.word (a, b, c)) (next 7 2 w) = wordD 7 (MI3.add (a, b, c) (MI3.unit 2)).word w
    simp only [MI3.add, MI3.unit, MI3.word, add_zero]
    rw [wordD_append_list, wordD_append_list, wordD_append_list, wordD_append_list]
    rw [hcomm (List.replicate a 0) 2 w, hcomm (List.replicate b 1) 2,
      hcomm (List.replicate c 2) 2, ← wordD_replicate_succ 2 c]

-- ============================================================================
-- Section 3: Exact Polynomial Reduction `F 3 7 → Tnum37, Nnum37 → Elim37 → Rnum37`
-- ============================================================================

def u37 (r : Fin 7) (i : Fin 3) : RingX 3 7 := U (n := 3) (q := 7) r i
def h37 (r : Fin 7) (i j : Fin 3) : RingX 3 7 := total 7 i (u37 r j)

lemma h37_symm (r : Fin 7) (i j : Fin 3) : h37 r i j = h37 r j i := by
  simp only [h37, u37, U, total_X, add_comm]

lemma u37_mem (r : Fin 7) (i : Fin 3) : u37 r i ∈ coeffs 3 7 1 :=
  first_mem (k := 0) r i

lemma h37_mem (r : Fin 7) (i j : Fin 3) : h37 r i j ∈ coeffs 3 7 2 :=
  deriv_raises (k := 1) i (first_mem (k := 0) r j)

lemma det_mem_coeffs37 {m k : ℕ} (A : Matrix (Fin m) (Fin m) (RingX 3 7))
    (hA : ∀ i j, A i j ∈ coeffs 3 7 k) : A.det ∈ coeffs 3 7 k := by
  rw [Matrix.det_apply]
  refine (coeffs 3 7 k).sum_mem fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  exact mul_mem (intCast_mem _ _) ((coeffs 3 7 k).prod_mem fun i _ => hA (σ i) i)

lemma adjugate_mem_coeffs37 {m k : ℕ} (A : Matrix (Fin m) (Fin m) (RingX 3 7))
    (hA : ∀ i j, A i j ∈ coeffs 3 7 k) (i j : Fin m) : A.adjugate i j ∈ coeffs 3 7 k := by
  rw [Matrix.adjugate_apply]
  exact det_mem_coeffs37 _ fun a b => by
    by_cases ha : a = j
    · subst ha
      simp only [Matrix.updateRow_self, Pi.single_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · simp only [Matrix.updateRow_ne ha]
      exact hA a b

/-- Symmetric row basis `eSym37 i j`: `2 • valueRow (i, i)` on diagonal, `valueRow (i, j)` off-diagonal. -/
def eSym37 (i j : Fin 3) : Row 3 7 :=
  if i = j then (2 : RingX 3 7) • valueRow 7 (Sym2.mk i j)
  else valueRow 7 (Sym2.mk i j)

def eSlot37 (s : Fin 6) : Row 3 7 :=
  eSym37 (slotPair3 s).1 (slotPair3 s).2

def uFree37 (c : Fin 2) : Row 3 7 :=
  eSlot37 (freeCols2 c)

lemma eSym37_comm (i j : Fin 3) : eSym37 i j = eSym37 j i := by
  unfold eSym37
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', Sym2.eq_swap]

lemma eSlot37_symId3 (i j : Fin 3) : eSlot37 (symId3 i j) = eSym37 i j := by
  fin_cases i <;> fin_cases j <;> simp [eSlot37, symId3, slotPair3, eSym37] <;>
    exact congrArg (valueRow 7) Sym2.eq_swap

/-- Exact expansion of `F 3 7 r` in the `eSym37` basis. -/
lemma F37_expand (r : Fin 7) :
    F 3 7 r = ∑ i : Fin 3, ∑ j : Fin 3, (h37 r i j • eSym37 i j + u37 r j • next 7 i (eSym37 i j)) := by
  rw [F_div, divergence_expansion (rationalTotal 7) (next 7) (next_product 7)]
  simp only [hessian, Fin.sum_univ_three, weighted_mk, h37, u37, eSym37,
    rationalTotal, Derivation.restrictScalars_apply]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hs10 : Sym2.mk (1 : Fin 3) 0 = Sym2.mk 0 1 := Sym2.eq_swap
  have hs20 : Sym2.mk (2 : Fin 3) 0 = Sym2.mk 0 2 := Sym2.eq_swap
  have hs21 : Sym2.mk (2 : Fin 3) 1 = Sym2.mk 1 2 := Sym2.eq_swap
  simp only [↓reduceIte, h01, h10, h02, h20, h12, h21, hs10, hs20, hs21]
  have h2R : (2 : RingX 3 7) = 1 + 1 := by norm_num
  simp only [h2R, add_smul, one_smul, smul_add, map_add]
  abel

/-- First fundamental form (metric matrix) `G37 i j = ∑ r, u37 r i * u37 r j ∈ coeffs 3 7 1`. -/
def G37 : Matrix (Fin 3) (Fin 3) (RingX 3 7) :=
  Matrix.of fun i j => ∑ r : Fin 7, u37 r i * u37 r j

def detG37 : RingX 3 7 := G37.det
def adjG37 : Matrix (Fin 3) (Fin 3) (RingX 3 7) := G37.adjugate

lemma G37_mem (i j : Fin 3) : G37 i j ∈ coeffs 3 7 1 := by
  dsimp only [G37, Matrix.of_apply]
  exact (coeffs 3 7 1).sum_mem fun r _ => mul_mem (u37_mem r i) (u37_mem r j)

lemma detG37_mem : detG37 ∈ coeffs 3 7 1 := det_mem_coeffs37 G37 G37_mem
lemma adjG37_mem (i j : Fin 3) : adjG37 i j ∈ coeffs 3 7 1 := adjugate_mem_coeffs37 G37 G37_mem i j

/-- Numerator Christoffel symbols `Γ_num i j k = ∑ l, adjG37 k l * (∑ r, h37 r i j * u37 r l)`. -/
def GammaNum37 (i j k : Fin 3) : RingX 3 7 :=
  ∑ l : Fin 3, adjG37 k l * (∑ r : Fin 7, h37 r i j * u37 r l)

lemma GammaNum37_mem (i j k : Fin 3) : GammaNum37 i j k ∈ coeffs 3 7 2 :=
  (coeffs 3 7 2).sum_mem fun l _ =>
    mul_mem (coeff_mono (by decide : 1 ≤ 2) (adjG37_mem k l))
      ((coeffs 3 7 2).sum_mem fun r _ =>
        mul_mem (h37_mem r i j) (coeff_mono (by decide : 1 ≤ 2) (u37_mem r l)))

lemma GammaNum37_symm (i j k : Fin 3) : GammaNum37 i j k = GammaNum37 j i k := by
  unfold GammaNum37; simp_rw [h37_symm _ i j]

/-- Raw numerator second fundamental form `detG * H_{r,ij} - ∑_k Γ_num_{ij}^k U_{r,k}`. -/
def IIRaw37 (r : Fin 7) (i j : Fin 3) : RingX 3 7 :=
  detG37 * h37 r i j - ∑ k : Fin 3, GammaNum37 i j k * u37 r k

lemma IIRaw37_symm (r : Fin 7) (i j : Fin 3) : IIRaw37 r i j = IIRaw37 r j i := by
  unfold IIRaw37; rw [h37_symm r i j]; simp_rw [GammaNum37_symm i j]

lemma IIRaw37_mem (r : Fin 7) (i j : Fin 3) : IIRaw37 r i j ∈ coeffs 3 7 2 :=
  sub_mem (mul_mem (coeff_mono (by decide : 1 ≤ 2) detG37_mem) (h37_mem r i j))
    ((coeffs 3 7 2).sum_mem fun k _ =>
      mul_mem (GammaNum37_mem i j k) (coeff_mono (by decide : 1 ≤ 2) (u37_mem r k)))

/-- Slot-multiplicity-weighted numerator second fundamental form `IINum37 : Fin 7 → Fin 6 → RingX 3 7`. -/
def IINum37 (r : Fin 7) (s : Fin 6) : RingX 3 7 :=
  (slotMult3 s : RingX 3 7) * IIRaw37 r (slotPair3 s).1 (slotPair3 s).2

lemma IINum37_mem (r : Fin 7) (s : Fin 6) : IINum37 r s ∈ coeffs 3 7 2 :=
  mul_mem (natCast_mem _ _) (IIRaw37_mem r _ _)

/-- Tangential projection rows `Tnum37 k ∈ equations (F 3 7)`. -/
def Tnum37 (k : Fin 3) : Row 3 7 :=
  ∑ r : Fin 7, (∑ l : Fin 3, adjG37 k l * u37 r l) • F 3 7 r

lemma Tnum37_mem (k : Fin 3) : Tnum37 k ∈ equations (F 3 7) :=
  (equations (F 3 7)).sum_mem fun r _ =>
    (equations (F 3 7)).smul_mem _ (word_mem (F 3 7) r [])

lemma Tnum37_eq (k : Fin 3) :
    Tnum37 k =
      detG37 • (∑ i : Fin 3, next 7 i (eSym37 i k)) +
      ∑ i : Fin 3, ∑ j : Fin 3, GammaNum37 i j k • eSym37 i j := by
  unfold Tnum37
  simp_rw [F37_expand, Finset.smul_sum, smul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  conv_lhs => arg 1; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin 7))]
  conv_lhs => arg 2; arg 2; ext i; rw [Finset.sum_comm]
  rw [add_comm]
  congr 1
  · -- Derivative part: `∑_i ∑_j (∑_r (∑_l adjG k l * u r l) * u r j) • next i (eSym i j)`
    have hcoeff (i j : Fin 3) :
        (∑ r : Fin 7, (∑ l : Fin 3, adjG37 k l * u37 r l) • (u37 r j • next 7 i (eSym37 i j))) =
          (if k = j then detG37 else 0) • next 7 i (eSym37 i j) := by
      simp_rw [smul_smul, ← Finset.sum_smul]
      congr 1
      calc
        ∑ r : Fin 7, (∑ l : Fin 3, adjG37 k l * u37 r l) * u37 r j
          = ∑ r : Fin 7, ∑ l : Fin 3, adjG37 k l * (u37 r l * u37 r j) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ l : Fin 3, adjG37 k l * (∑ r : Fin 7, u37 r l * u37 r j) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
        _ = (adjG37 * G37) k j := rfl
        _ = (detG37 • (1 : Matrix (Fin 3) (Fin 3) (RingX 3 7))) k j := by
              rw [adjG37, detG37, Matrix.adjugate_mul]
        _ = if k = j then detG37 else 0 := by simp [Matrix.one_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [hcoeff i]
    simp [ite_smul]
  · -- Zero-order part: `GammaNum37`
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp_rw [smul_smul, ← Finset.sum_smul]
    congr 1
    unfold GammaNum37
    calc
      ∑ r : Fin 7, (∑ l : Fin 3, adjG37 k l * u37 r l) * h37 r i j
        = ∑ r : Fin 7, ∑ l : Fin 3, adjG37 k l * (h37 r i j * u37 r l) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ l : Fin 3, adjG37 k l * (∑ r : Fin 7, h37 r i j * u37 r l) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm

/-- Normal projection rows `Nnum37 r = detG37 • F 3 7 r - ∑ k, u37 r k • Tnum37 k ∈ equations`. -/
def Nnum37 (r : Fin 7) : Row 3 7 :=
  detG37 • F 3 7 r - ∑ k : Fin 3, u37 r k • Tnum37 k

lemma Nnum37_mem (r : Fin 7) : Nnum37 r ∈ equations (F 3 7) :=
  (equations (F 3 7)).sub_mem
    ((equations (F 3 7)).smul_mem _ (word_mem (F 3 7) r []))
    ((equations (F 3 7)).sum_mem fun k _ => (equations (F 3 7)).smul_mem _ (Tnum37_mem k))

lemma Nnum37_eq (r : Fin 7) :
    Nnum37 r = ∑ s : Fin 6, IINum37 r s • eSlot37 s := by
  have hraw : Nnum37 r = ∑ i : Fin 3, ∑ j : Fin 3, IIRaw37 r i j • eSym37 i j := by
    unfold Nnum37
    rw [F37_expand]
    simp_rw [Tnum37_eq, smul_add, Finset.smul_sum, Finset.sum_add_distrib, smul_smul]
    -- Cancel the derivative sums `∑ i, ∑ j, (detG37 * u37 r j) • next 7 i (eSym37 i j)`
    have hfirst :
        (∑ i : Fin 3, ∑ j : Fin 3, detG37 • (h37 r i j • eSym37 i j + u37 r j • next 7 i (eSym37 i j))) =
          (∑ i : Fin 3, ∑ j : Fin 3, (detG37 * h37 r i j) • eSym37 i j) +
          (∑ i : Fin 3, ∑ j : Fin 3, (detG37 * u37 r j) • next 7 i (eSym37 i j)) := by
      simp_rw [smul_add, smul_smul, Finset.sum_add_distrib]
    have hderiv :
        (∑ k : Fin 3, ∑ i : Fin 3, (u37 r k * detG37) • next 7 i (eSym37 i k)) =
          ∑ i : Fin 3, ∑ j : Fin 3, (detG37 * u37 r j) • next 7 i (eSym37 i j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
    rw [hfirst, hderiv]
    have hcancel (A B C : Row 3 7) : A + B - (B + C) = A - C := by abel
    rw [hcancel]
    have hgam :
        (∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, (u37 r k * GammaNum37 i j k) • eSym37 i j) =
          ∑ i : Fin 3, ∑ j : Fin 3, (∑ k : Fin 3, GammaNum37 i j k * u37 r k) • eSym37 i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_comm]
    rw [hgam, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sub_smul]; rfl
  rw [hraw, sum_pair3_eq_sum_slot (fun i j => IIRaw37 r i j • eSym37 i j)
    (fun i j => by rw [IIRaw37_symm, eSym37_comm])]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold IINum37 eSlot37
  rw [← Nat.cast_smul_eq_nsmul (RingX 3 7), smul_smul]

/-- `4 × 4` pivot submatrix `ANum37` and `4 × 2` free submatrix `FNum37` of `IINum37`. -/
def ANum37 : Matrix (Fin 4) (Fin 4) (RingX 3 7) :=
  Matrix.of fun a b => IINum37 (pivRows4 a) (pivCols4 b)

def FNum37 : Matrix (Fin 4) (Fin 2) (RingX 3 7) :=
  Matrix.of fun a c => IINum37 (pivRows4 a) (freeCols2 c)

def detA37 : RingX 3 7 := ANum37.det
def adjA37 : Matrix (Fin 4) (Fin 4) (RingX 3 7) := ANum37.adjugate

lemma ANum37_mem (a b : Fin 4) : ANum37 a b ∈ coeffs 3 7 2 := IINum37_mem _ _
lemma FNum37_mem (a : Fin 4) (c : Fin 2) : FNum37 a c ∈ coeffs 3 7 2 := IINum37_mem _ _
lemma detA37_mem : detA37 ∈ coeffs 3 7 2 := det_mem_coeffs37 ANum37 ANum37_mem
lemma adjA37_mem (a b : Fin 4) : adjA37 a b ∈ coeffs 3 7 2 := adjugate_mem_coeffs37 ANum37 ANum37_mem a b

/-- Numerator kernel basis `BNum37 : Fin 6 → Fin 2 → RingX 3 7`.
On free slots `2, 4`: `detA37 • δ`. On pivot slots `0, 1, 3, 5`: `-(adjA37 * FNum37)`. -/
def BNum37 (s : Fin 6) (c : Fin 2) : RingX 3 7 :=
  match s with
  | 0 => -(∑ b : Fin 4, adjA37 0 b * FNum37 b c)
  | 1 => -(∑ b : Fin 4, adjA37 1 b * FNum37 b c)
  | 2 => if c = 0 then detA37 else 0
  | 3 => -(∑ b : Fin 4, adjA37 2 b * FNum37 b c)
  | 4 => if c = 1 then detA37 else 0
  | 5 => -(∑ b : Fin 4, adjA37 3 b * FNum37 b c)

lemma BNum37_mem (s : Fin 6) (c : Fin 2) : BNum37 s c ∈ coeffs 3 7 2 := by
  fin_cases s <;> dsimp only [BNum37]
  · exact neg_mem ((coeffs 3 7 2).sum_mem fun b _ => mul_mem (adjA37_mem _ _) (FNum37_mem _ _))
  · exact neg_mem ((coeffs 3 7 2).sum_mem fun b _ => mul_mem (adjA37_mem _ _) (FNum37_mem _ _))
  · split_ifs; exact detA37_mem; exact zero_mem _
  · exact neg_mem ((coeffs 3 7 2).sum_mem fun b _ => mul_mem (adjA37_mem _ _) (FNum37_mem _ _))
  · split_ifs; exact detA37_mem; exact zero_mem _
  · exact neg_mem ((coeffs 3 7 2).sum_mem fun b _ => mul_mem (adjA37_mem _ _) (FNum37_mem _ _))

/-- Cramer elimination row for every slot `s : Fin 6`:
`Elim37 s = detA37 • eSlot37 s - ∑ c : Fin 2, BNum37 s c • uFree37 c ∈ equations (F 3 7)`. -/
def Elim37 (s : Fin 6) : Row 3 7 :=
  detA37 • eSlot37 s - ∑ c : Fin 2, BNum37 s c • uFree37 c

lemma Elim37_mem (s : Fin 6) : Elim37 s ∈ equations (F 3 7) := by
  have hpiv (a : Fin 4) :
      Elim37 (pivCols4 a) = ∑ b : Fin 4, adjA37 a b • Nnum37 (pivRows4 b) := by
    simp_rw [Nnum37_eq, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    -- Split `Fin 6` sum into `pivCols4` (`0, 1, 3, 5`) and `freeCols2` (`2, 4`)
    have hmul (j : Fin 4) :
        (∑ b : Fin 4, adjA37 a b * IINum37 (pivRows4 b) (pivCols4 j)) =
          if a = j then detA37 else 0 := by
      have h := congrFun (congrFun (Matrix.adjugate_mul ANum37) a) j
      simpa [adjA37, detA37, ANum37, Matrix.mul_apply, Matrix.one_apply] using h
    have hfree (c : Fin 2) :
        (∑ b : Fin 4, adjA37 a b * IINum37 (pivRows4 b) (freeCols2 c)) =
          -BNum37 (pivCols4 a) c := by
      fin_cases a <;> simp [pivCols4, BNum37, FNum37]
    rw [Fin.sum_univ_six]
    have h0 := hmul 0; have h1 := hmul 1; have h2 := hmul 2; have h3 := hmul 3
    have hf0 := hfree 0; have hf1 := hfree 1
    simp only [pivCols4, freeCols2] at h0 h1 h2 h3 hf0 hf1
    rw [h0, h1, h2, h3, hf0, hf1]
    unfold Elim37
    rw [Fin.sum_univ_two]
    fin_cases a <;>
      simp [pivCols4, uFree37, freeCols2, sub_eq_add_neg] <;> abel
  fin_cases s <;> dsimp only
  · change Elim37 (pivCols4 0) ∈ equations (F 3 7)
    rw [hpiv 0]
    exact (equations (F 3 7)).sum_mem fun b _ => (equations (F 3 7)).smul_mem _ (Nnum37_mem _)
  · change Elim37 (pivCols4 1) ∈ equations (F 3 7)
    rw [hpiv 1]
    exact (equations (F 3 7)).sum_mem fun b _ => (equations (F 3 7)).smul_mem _ (Nnum37_mem _)
  · have hzero : Elim37 2 = 0 := by
      unfold Elim37; rw [Fin.sum_univ_two]; simp [BNum37, uFree37, freeCols2]
    change Elim37 2 ∈ equations (F 3 7)
    rw [hzero]; exact (equations (F 3 7)).zero_mem
  · change Elim37 (pivCols4 2) ∈ equations (F 3 7)
    rw [hpiv 2]
    exact (equations (F 3 7)).sum_mem fun b _ => (equations (F 3 7)).smul_mem _ (Nnum37_mem _)
  · have hzero : Elim37 4 = 0 := by
      unfold Elim37; rw [Fin.sum_univ_two]; simp [BNum37, uFree37, freeCols2]
    change Elim37 4 ∈ equations (F 3 7)
    rw [hzero]; exact (equations (F 3 7)).zero_mem
  · change Elim37 (pivCols4 3) ∈ equations (F 3 7)
    rw [hpiv 3]
    exact (equations (F 3 7)).sum_mem fun b _ => (equations (F 3 7)).smul_mem _ (Nnum37_mem _)

/-- Leading first-order reduced coefficients `Pcoef37 k i c ∈ coeffs 3 7 2`. -/
def Pcoef37 (k i : Fin 3) (c : Fin 2) : RingX 3 7 :=
  detG37 * detA37 * BNum37 (symId3 i k) c

/-- Zero-order reduced coefficients `Qcoef37 k c ∈ coeffs 3 7 3`. -/
def Qcoef37 (k : Fin 3) (c : Fin 2) : RingX 3 7 :=
  (∑ i : Fin 3, detG37 * (detA37 * total 7 i (BNum37 (symId3 i k) c) -
      total 7 i detA37 * BNum37 (symId3 i k) c)) +
  ∑ i : Fin 3, ∑ j : Fin 3, detA37 * GammaNum37 i j k * BNum37 (symId3 i j) c

lemma Pcoef37_mem (k i : Fin 3) (c : Fin 2) : Pcoef37 k i c ∈ coeffs 3 7 2 :=
  mul_mem (mul_mem (coeff_mono (by decide : 1 ≤ 2) detG37_mem) detA37_mem) (BNum37_mem _ _)

lemma Qcoef37_mem (k : Fin 3) (c : Fin 2) : Qcoef37 k c ∈ coeffs 3 7 3 := by
  unfold Qcoef37
  have h1 : detG37 ∈ coeffs 3 7 3 := coeff_mono (by decide : 1 ≤ 3) detG37_mem
  have hA : detA37 ∈ coeffs 3 7 3 := coeff_mono (by decide : 2 ≤ 3) detA37_mem
  have hdA (i : Fin 3) : total 7 i detA37 ∈ coeffs 3 7 3 := deriv_raises i detA37_mem
  have hB (s : Fin 6) : BNum37 s c ∈ coeffs 3 7 3 := coeff_mono (by decide : 2 ≤ 3) (BNum37_mem s c)
  have hdB (i : Fin 3) (s : Fin 6) : total 7 i (BNum37 s c) ∈ coeffs 3 7 3 :=
    deriv_raises i (BNum37_mem s c)
  have hG (i j : Fin 3) : GammaNum37 i j k ∈ coeffs 3 7 3 :=
    coeff_mono (by decide : 2 ≤ 3) (GammaNum37_mem i j k)
  refine add_mem ((coeffs 3 7 3).sum_mem fun i _ => ?_)
    ((coeffs 3 7 3).sum_mem fun i _ => (coeffs 3 7 3).sum_mem fun j _ => ?_)
  · exact mul_mem h1 (sub_mem (mul_mem hA (hdB i _)) (mul_mem (hdA i) (hB _)))
  · exact mul_mem (mul_mem hA (hG i j)) (hB _)

/-- Reduced tangential PDE rows `Rnum37 k` (purely in the 2 free unknowns `uFree37 0, uFree37 1`). -/
def Rnum37 (k : Fin 3) : Row 3 7 :=
  ∑ c : Fin 2, ((∑ i : Fin 3, Pcoef37 k i c • next 7 i (uFree37 c)) + Qcoef37 k c • uFree37 c)

/-- Abstract algebraic cancellation helper for `Rnum37_mem` (opaque coefficients keep `abel` instant). -/
private lemma Rnum37_cancel_aux {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (dG dA : R) (ddA : Fin 3 → R) (B : Fin 3 → Fin 2 → R) (dB : Fin 3 → Fin 2 → R)
    (G2 : Fin 3 → Fin 3 → R) (B2 : Fin 3 → Fin 3 → Fin 2 → R)
    (e1 : Fin 3 → W) (de1 : Fin 3 → W) (e2 : Fin 3 → Fin 3 → W)
    (u : Fin 2 → W) (du : Fin 3 → Fin 2 → W) :
    (dA * dA) • (dG • (∑ i : Fin 3, de1 i) + ∑ i : Fin 3, ∑ j : Fin 3, G2 i j • e2 i j) -
    dG • (∑ i : Fin 3,
      ((dA * ddA i) • e1 i + (dA * dA) • de1 i -
        (∑ c : Fin 2, ((dA * dB i c) • u c + (dA * B i c) • du i c)) -
        ((ddA i * dA) • e1 i - ∑ c : Fin 2, (ddA i * B i c) • u c))) -
    ∑ i : Fin 3, ∑ j : Fin 3, (dA * G2 i j) • (dA • e2 i j - ∑ c : Fin 2, B2 i j c • u c) =
    ∑ c : Fin 2, ((∑ i : Fin 3, (dG * dA * B i c) • du i c) +
      ((∑ i : Fin 3, dG * (dA * dB i c - ddA i * B i c)) +
        ∑ i : Fin 3, ∑ j : Fin 3, dA * G2 i j * B2 i j c) • u c) := by
  have hstep (i : Fin 3) :
      (dA * ddA i) • e1 i + (dA * dA) • de1 i -
        (∑ c : Fin 2, ((dA * dB i c) • u c + (dA * B i c) • du i c)) -
        ((ddA i * dA) • e1 i - ∑ c : Fin 2, (ddA i * B i c) • u c) =
      (dA * dA) • de1 i -
        (∑ c : Fin 2, (dA * B i c) • du i c) -
        (∑ c : Fin 2, (dA * dB i c - ddA i * B i c) • u c) := by
    rw [mul_comm (ddA i) dA]
    simp_rw [Finset.sum_add_distrib, sub_smul, Finset.sum_sub_distrib]
    abel
  simp_rw [hstep, smul_add, smul_sub, Finset.smul_sum, smul_smul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, add_smul, Finset.sum_smul]
  simp_rw [smul_sub, Finset.smul_sum, smul_smul, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin 3, ((dA * dA) * dG) • de1 i) = ∑ i : Fin 3, (dG * (dA * dA)) • de1 i :=
    Finset.sum_congr rfl fun i _ => by rw [mul_comm]
  have h2 : (∑ i : Fin 3, ∑ j : Fin 3, ((dA * dA) * G2 i j) • e2 i j) =
      ∑ i : Fin 3, ∑ j : Fin 3, (dA * G2 i j * dA) • e2 i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by congr 1; ring
  have h3 : (∑ i : Fin 3, ∑ c : Fin 2, (dG * (dA * B i c)) • du i c) =
      ∑ c : Fin 2, ∑ i : Fin 3, (dG * dA * B i c) • du i c := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by rw [mul_assoc]
  have h4 : (∑ i : Fin 3, ∑ c : Fin 2, (dG * (dA * dB i c - ddA i * B i c)) • u c) =
      ∑ c : Fin 2, ∑ i : Fin 3, (dG * (dA * dB i c - ddA i * B i c)) • u c := Finset.sum_comm
  have h5 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ c : Fin 2, (dA * G2 i j * B2 i j c) • u c) =
      ∑ c : Fin 2, ∑ i : Fin 3, ∑ j : Fin 3, (dA * G2 i j * B2 i j c) • u c := by
    trans ∑ i : Fin 3, ∑ c : Fin 2, ∑ j : Fin 3, (dA * G2 i j * B2 i j c) • u c
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [h1, h2, h3, h4, h5, Finset.sum_add_distrib]
  abel

lemma Rnum37_mem (k : Fin 3) : Rnum37 k ∈ equations (F 3 7) := by
  let S := equations (F 3 7)
  have hcomb :
      (detA37 * detA37) • Tnum37 k -
      detG37 • (∑ i : Fin 3,
        (detA37 • next 7 i (Elim37 (symId3 i k)) - total 7 i detA37 • Elim37 (symId3 i k))) -
      ∑ i : Fin 3, ∑ j : Fin 3, (detA37 * GammaNum37 i j k) • Elim37 (symId3 i j) ∈ S := by
    refine S.sub_mem (S.sub_mem (S.smul_mem _ (Tnum37_mem k)) ?_) ?_
    · refine S.smul_mem _ (S.sum_mem fun i _ => S.sub_mem ?_ ?_)
      · exact S.smul_mem _ (equations_closed _ i _ (Elim37_mem _))
      · exact S.smul_mem _ (Elim37_mem _)
    · exact S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem _ (Elim37_mem _)
  have heq :
      (detA37 * detA37) • Tnum37 k -
      detG37 • (∑ i : Fin 3,
        (detA37 • next 7 i (Elim37 (symId3 i k)) - total 7 i detA37 • Elim37 (symId3 i k))) -
      ∑ i : Fin 3, ∑ j : Fin 3, (detA37 * GammaNum37 i j k) • Elim37 (symId3 i j) = Rnum37 k := by
    rw [Tnum37_eq]
    have hE (i : Fin 3) :
        detA37 • next 7 i (Elim37 (symId3 i k)) - total 7 i detA37 • Elim37 (symId3 i k) =
          (detA37 * total 7 i detA37) • eSym37 i k + (detA37 * detA37) • next 7 i (eSym37 i k) -
            (∑ c : Fin 2, ((detA37 * total 7 i (BNum37 (symId3 i k) c)) • uFree37 c +
              (detA37 * BNum37 (symId3 i k) c) • next 7 i (uFree37 c))) -
            ((total 7 i detA37 * detA37) • eSym37 i k -
              ∑ c : Fin 2, (total 7 i detA37 * BNum37 (symId3 i k) c) • uFree37 c) := by
      unfold Elim37
      rw [eSlot37_symId3]
      simp only [map_sub, map_sum, next_product, rationalTotal, Derivation.restrictScalars_apply,
        smul_sub, smul_add, Finset.smul_sum, smul_smul]
    simp_rw [hE]
    have hE2 (i j : Fin 3) :
        Elim37 (symId3 i j) = detA37 • eSym37 i j - ∑ c : Fin 2, BNum37 (symId3 i j) c • uFree37 c := by
      unfold Elim37; rw [eSlot37_symId3]
    simp_rw [hE2]
    exact Rnum37_cancel_aux detG37 detA37 (fun i => total 7 i detA37)
      (fun i c => BNum37 (symId3 i k) c) (fun i c => total 7 i (BNum37 (symId3 i k) c))
      (fun i j => GammaNum37 i j k) (fun i j c => BNum37 (symId3 i j) c)
      (fun i => eSym37 i k) (fun i => next 7 i (eSym37 i k)) eSym37
      uFree37 (fun i c => next 7 i (uFree37 c))
  rwa [heq] at hcomb

-- ============================================================================
-- Section 4: Prolongation Matrix `MNum37` (`|α| ≤ 5`) and `168 × 168` Matrix `QNum37`
-- ============================================================================

/-- Entry of the `d = 5` prolonged reduced matrix `MNum37 (α, k) (β, c) ∈ coeffs 3 7 8`. -/
def MEntry37 (row : MI3 × Fin 3) (col : MI3 × Fin 2) : RingX 3 7 :=
  let α := row.1
  let k := row.2
  let β := col.1
  let c := col.2
  (if MI3.le β α then
      (MI3.choose α β : RingX 3 7) * wordTotal (MI3.sub α β).word (Qcoef37 k c)
    else 0) +
  ∑ i : Fin 3,
    let b_i := match i with | 0 => β.1 | 1 => β.2.1 | 2 => β.2.2
    let β' := MI3.sub β (MI3.unit i)
    if 0 < b_i ∧ MI3.le β' α then
      (MI3.choose α β' : RingX 3 7) * wordTotal (MI3.sub α β').word (Pcoef37 k i c)
    else 0

lemma MEntry37_mem_coeffs (row : MI3 × Fin 3) (hrow : row.1.deg ≤ 5) (col : MI3 × Fin 2) :
    MEntry37 row col ∈ coeffs 3 7 8 := by
  unfold MEntry37
  refine add_mem ?_ ((coeffs 3 7 8).sum_mem fun i _ => ?_)
  · split_ifs
    · have hd : 3 + (MI3.sub row.1 col.1).deg ≤ 8 := by
        simp only [MI3.deg, MI3.sub] at hrow ⊢; omega
      exact mul_mem (natCast_mem _ _)
        (coeff_mono hd (wordTotal_miWord_mem_coeffs _ (Qcoef37_mem row.2 col.2)))
    · exact zero_mem _
  · dsimp only
    split_ifs
    · have hd : 2 + (MI3.sub row.1 (MI3.sub col.1 (MI3.unit i))).deg ≤ 8 := by
        simp only [MI3.deg, MI3.sub] at hrow ⊢; omega
      exact mul_mem (natCast_mem _ _)
        (coeff_mono hd (wordTotal_miWord_mem_coeffs _ (Pcoef37_mem row.2 i col.2)))
    · exact zero_mem _

/-- Exact prolongation identity: `wordD 7 α.word (Rnum37 k) = ∑ j : Fin 168, MEntry37 (α, k) (colOf j) • wordD 7 (colOf j).1.word (uFree37 (colOf j).2)`. -/
lemma wordD_Rnum37_eq (α : MI3) (hα : α.deg ≤ 5) (k : Fin 3) :
    wordD 7 α.word (Rnum37 k) =
      ∑ j : Fin 168, MEntry37 (α, k) (colOf j) •
        wordD 7 (colOf j).1.word (uFree37 (colOf j).2) := by
  unfold Rnum37
  simp only [map_sum, map_add, wordD_miWord_smul, wordD_miWord_next]
  -- Rewrite RHS using `MEntry37` split into `Q` sum and `P` sum
  simp_rw [MEntry37, add_smul, Finset.sum_add_distrib, Finset.sum_smul]
  rw [add_comm (∑ j : Fin 168, _)]
  congr 1
  · -- `Pcoef37` sum
    rw [Finset.sum_comm (s := Finset.univ (α := Fin 168))]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin 2))]
    refine Finset.sum_congr rfl fun i _ => ?_
    -- Show RHS `∑ j, (if ...) • wordD` equals LHS `∑ c, ∑ a, ∑ b, ∑ d, ...`
    have hsplit :
        (∑ j : Fin 168,
          (if 0 < (match i with | 0 => (colOf j).1.1 | 1 => (colOf j).1.2.1 | 2 => (colOf j).1.2.2) ∧
              MI3.le (MI3.sub (colOf j).1 (MI3.unit i)) α then
            ((MI3.choose α (MI3.sub (colOf j).1 (MI3.unit i)) : RingX 3 7) *
              wordTotal (MI3.sub α (MI3.sub (colOf j).1 (MI3.unit i))).word (Pcoef37 k i (colOf j).2)) •
              wordD 7 (colOf j).1.word (uFree37 (colOf j).2)
          else 0)) =
        ∑ c : Fin 2, ∑ a ∈ Finset.range (α.1 + 1), ∑ b ∈ Finset.range (α.2.1 + 1),
          ∑ d ∈ Finset.range (α.2.2 + 1),
            ((MI3.choose α (a, b, d) : RingX 3 7) *
              wordTotal (MI3.sub α (a, b, d)).word (Pcoef37 k i c)) •
              wordD 7 (MI3.add (a, b, d) (MI3.unit i)).word (uFree37 c) := by
      -- Turn the 4-fold sum into a product Finset and match via `Finset.sum_nbij'`
      let box := (Finset.univ : Finset (Fin 2)) ×ˢ
        ((Finset.range (α.1 + 1) ×ˢ Finset.range (α.2.1 + 1)) ×ˢ Finset.range (α.2.2 + 1))
      have hbox :
          (∑ c : Fin 2, ∑ a ∈ Finset.range (α.1 + 1), ∑ b ∈ Finset.range (α.2.1 + 1),
            ∑ d ∈ Finset.range (α.2.2 + 1),
              ((MI3.choose α (a, b, d) : RingX 3 7) *
                wordTotal (MI3.sub α (a, b, d)).word (Pcoef37 k i c)) •
                wordD 7 (MI3.add (a, b, d) (MI3.unit i)).word (uFree37 c)) =
          ∑ p ∈ box,
            ((MI3.choose α (p.2.1.1, p.2.1.2, p.2.2) : RingX 3 7) *
              wordTotal (MI3.sub α (p.2.1.1, p.2.1.2, p.2.2)).word (Pcoef37 k i p.1)) •
              wordD 7 (MI3.add (p.2.1.1, p.2.1.2, p.2.2) (MI3.unit i)).word (uFree37 p.1) := by
        simp only [box, Finset.sum_product]
      rw [hbox, ← Finset.sum_filter]
      refine Finset.sum_nbij'
        (fun j =>
          let β' := MI3.sub (colOf j).1 (MI3.unit i)
          ((colOf j).2, ((β'.1, β'.2.1), β'.2.2)))
        (fun p =>
          if hp : p ∈ box then
            (colOf_mem_le6 (MI3.add (p.2.1.1, p.2.1.2, p.2.2) (MI3.unit i))
              (by
                simp only [box, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hp
                rcases hp with ⟨_, ⟨h1, h2⟩, h3⟩
                fin_cases i <;> simp only [MI3.add, MI3.unit, MI3.deg] at hα ⊢ <;> omega)
              p.1).choose
          else 0) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [box, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range,
          Nat.lt_succ_iff]
        have hle := hj.2
        simp only [MI3.le, Bool.and_eq_true, decide_eq_true_eq] at hle
        exact ⟨⟨hle.1.1, hle.1.2⟩, hle.2⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, dite_eq_left hp]
        set hdeg : (MI3.add (p.2.1.1, p.2.1.2, p.2.2) (MI3.unit i)).deg ≤ 6 := by
          simp only [box, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hp
          rcases hp with ⟨_, ⟨h1, h2⟩, h3⟩
          fin_cases i <;> simp only [MI3.add, MI3.unit, MI3.deg] at hα ⊢ <;> omega
        have hc := (colOf_mem_le6 (MI3.add (p.2.1.1, p.2.1.2, p.2.2) (MI3.unit i)) hdeg p.1).choose_spec
        rw [hc]
        simp only [box, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hp
        rcases hp with ⟨_, ⟨h1, h2⟩, h3⟩
        fin_cases i <;> simp [MI3.add, MI3.sub, MI3.unit, MI3.le, h1, h2, h3]
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hmem : ((colOf j).2, (((MI3.sub (colOf j).1 (MI3.unit i)).1,
            (MI3.sub (colOf j).1 (MI3.unit i)).2.1),
            (MI3.sub (colOf j).1 (MI3.unit i)).2.2)) ∈ box := by
          simp only [box, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range,
            Nat.lt_succ_iff]
          have hle := hj.2
          simp only [MI3.le, Bool.and_eq_true, decide_eq_true_eq] at hle
          exact ⟨⟨hle.1.1, hle.1.2⟩, hle.2⟩
        simp only [dite_eq_left hmem]
        apply colOf_injective
        have hdeg : MI3.deg (MI3.add ((colOf j).1.sub (MI3.unit i)) (MI3.unit i)) ≤ 6 := by
          have hle := hj.2
          simp only [MI3.le, Bool.and_eq_true, decide_eq_true_eq] at hle
          fin_cases i <;> simp only [MI3.add, MI3.unit, MI3.deg] at hα hle ⊢ <;> omega
        have hc := (colOf_mem_le6 (MI3.add ((colOf j).1.sub (MI3.unit i)) (MI3.unit i))
          hdeg (colOf j).2).choose_spec
        rw [hc]
        rcases hcj : colOf j with ⟨⟨b0, b1, b2⟩, cc⟩
        rw [hcj] at hj
        rcases hj with ⟨hpos, _⟩
        fin_cases i <;> simp only [MI3.add, MI3.sub, MI3.unit] at hpos ⊢ <;>
          exact Prod.ext (Prod.ext (by dsimp only; omega)
            (Prod.ext (by dsimp only; omega) (by dsimp only; omega))) rfl
      · intro p hp
        simp only [dite_eq_left hp]
        set hdeg : (MI3.add (p.2.1.1, p.2.1.2, p.2.2) (MI3.unit i)).deg ≤ 6 := by
          simp only [box, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hp
          rcases hp with ⟨_, ⟨h1, h2⟩, h3⟩
          fin_cases i <;> simp only [MI3.add, MI3.unit, MI3.deg] at hα ⊢ <;> omega
        have hc := (colOf_mem_le6 (MI3.add (p.2.1.1, p.2.1.2, p.2.2) (MI3.unit i)) hdeg p.1).choose_spec
        rw [hc]
        rcases p with ⟨cc, ⟨⟨a, b⟩, d⟩⟩
        fin_cases i <;> simp [MI3.add, MI3.sub, MI3.unit]
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rcases hcj : colOf j with ⟨⟨b0, b1, b2⟩, cc⟩
        rw [hcj] at hj
        rcases hj with ⟨hpos, _⟩
        have hadd : MI3.add (MI3.sub (b0, b1, b2) (MI3.unit i)) (MI3.unit i) = (b0, b1, b2) := by
          fin_cases i <;> simp only [MI3.add, MI3.sub, MI3.unit] at hpos ⊢ <;>
            exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
        dsimp only
        rw [hadd]
    simpa [ite_smul, zero_smul] using hsplit.symm
  · -- `Qcoef37` sum
    let box := (Finset.univ : Finset (Fin 2)) ×ˢ
      ((Finset.range (α.1 + 1) ×ˢ Finset.range (α.2.1 + 1)) ×ˢ Finset.range (α.2.2 + 1))
    have hbox :
        (∑ c : Fin 2, ∑ a ∈ Finset.range (α.1 + 1), ∑ b ∈ Finset.range (α.2.1 + 1),
          ∑ d ∈ Finset.range (α.2.2 + 1),
            ((MI3.choose α (a, b, d) : RingX 3 7) *
              wordTotal (MI3.sub α (a, b, d)).word (Qcoef37 k c)) •
              wordD 7 (MI3.word (a, b, d)) (uFree37 c)) =
        ∑ p ∈ box,
          ((MI3.choose α (p.2.1.1, p.2.1.2, p.2.2) : RingX 3 7) *
            wordTotal (MI3.sub α (p.2.1.1, p.2.1.2, p.2.2)).word (Qcoef37 k p.1)) •
            wordD 7 (MI3.word (p.2.1.1, p.2.1.2, p.2.2)) (uFree37 p.1) := by
      simp only [box, Finset.sum_product]
    simp_rw [ite_smul, zero_smul]
    rw [hbox, ← Finset.sum_filter]
    symm
    refine Finset.sum_nbij'
      (fun j => ((colOf j).2, (((colOf j).1.1, (colOf j).1.2.1), (colOf j).1.2.2)))
      (fun p =>
        if hp : p ∈ box then
          (colOf_mem_le6 (p.2.1.1, p.2.1.2, p.2.2)
            (by
              simp only [box, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hp
              rcases hp with ⟨_, ⟨h1, h2⟩, h3⟩
              simp only [MI3.deg] at hα ⊢; omega)
            p.1).choose
        else 0) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, MI3.le, Bool.and_eq_true,
        decide_eq_true_eq] at hj
      simp only [box, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range,
        Nat.lt_succ_iff]
      exact ⟨⟨hj.1.1, hj.1.2⟩, hj.2⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dite_eq_left hp]
      have hdeg : MI3.deg (p.2.1.1, p.2.1.2, p.2.2) ≤ 6 := by
        simp only [box, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hp
        rcases hp with ⟨_, ⟨h1, h2⟩, h3⟩
        simp only [MI3.deg] at hα ⊢; omega
      rw [(colOf_mem_le6 (p.2.1.1, p.2.1.2, p.2.2) hdeg p.1).choose_spec]
      simp only [box, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hp
      rcases hp with ⟨_, ⟨h1, h2⟩, h3⟩
      simp [MI3.le, h1, h2, h3]
    · intro j hj
      have hmem : ((colOf j).2, (((colOf j).1.1, (colOf j).1.2.1), (colOf j).1.2.2)) ∈ box := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, MI3.le, Bool.and_eq_true,
          decide_eq_true_eq] at hj
        simp only [box, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range,
          Nat.lt_succ_iff]
        exact ⟨⟨hj.1.1, hj.1.2⟩, hj.2⟩
      simp only [dite_eq_left hmem]
      apply colOf_injective
      have hdeg : MI3.deg ((colOf j).1.1, (colOf j).1.2.1, (colOf j).1.2.2) ≤ 6 := colOf_deg_le j
      rw [(colOf_mem_le6 ((colOf j).1.1, (colOf j).1.2.1, (colOf j).1.2.2) hdeg (colOf j).2).choose_spec]
    · intro p hp
      simp only [dite_eq_left hp]
      have hdeg : MI3.deg (p.2.1.1, p.2.1.2, p.2.2) ≤ 6 := by
        simp only [box, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hp
        rcases hp with ⟨_, ⟨h1, h2⟩, h3⟩
        simp only [MI3.deg] at hα ⊢; omega
      rw [(colOf_mem_le6 (p.2.1.1, p.2.1.2, p.2.2) hdeg p.1).choose_spec]
    · intro j _; rfl

/-- The `168 × 168` augmented prolongation matrix `QNum37` over `RingX 3 7`:
rows `0..164` are `MEntry37 (keptRow i) (colOf j)`,
rows `165, 166, 167` are the 3 degree-6 standard unit rows `e_{freeColIdx m}`. -/
def QNum37 : Matrix (Fin 168) (Fin 168) (RingX 3 7) :=
  Matrix.of fun i j =>
    if hi : i.val < 165 then MEntry37 (keptRow ⟨i.val, hi⟩) (colOf j)
    else if j = freeColIdx ⟨i.val - 165, by omega⟩ then 1 else 0

lemma QNum37_mem_coeffs (i j : Fin 168) : QNum37 i j ∈ coeffs 3 7 8 := by
  dsimp only [QNum37, Matrix.of_apply]
  split_ifs with hi
  · exact MEntry37_mem_coeffs _ (keptRow_deg_le _) _
  · exact one_mem _
  · exact zero_mem _

lemma QNum37_det_mem_coeffs : QNum37.det ∈ coeffs 3 7 8 :=
  det_mem_coeffs37 QNum37 QNum37_mem_coeffs

/-- The explicit universal `3 → 7` order-8 polynomial multiplier `detA37 * QNum37.det`. -/
def multiplier37 : RingX 3 7 := detA37 * QNum37.det

theorem multiplier37_mem_coeffs : multiplier37 ∈ coeffs 3 7 8 :=
  mul_mem (coeff_mono (by decide : 2 ≤ 8) detA37_mem) QNum37_det_mem_coeffs

-- ============================================================================
-- Section 5: Degree-6 Symbol Kernel & Vanishing of `QNum37.adjugate` on Free Rows
-- ============================================================================

/-- The two `3 × 3` symmetric matrices `B₀, B₁` of `BNum37` over `RingX 3 7`. -/
def symMatB (c : Fin 2) : Matrix (Fin 3) (Fin 3) (RingX 3 7) :=
  Matrix.of fun i j => BNum37 (symId3 i j) c

/-- Cubic coefficients `(c₃, c₂, c₁, c₀)` of `det(u B₀ + v B₁)` over any commutative ring `R`,
extracted by evaluating at `(1,0), (0,1), (1,1), (1,-1)` with factor `2` cleared:
`2 * c₃ = 2 det B₀`, `2 * c₀ = 2 det B₁`, `2 * c₂ = det(B₀+B₁) - det(B₀-B₁) - 2 det B₁`,
`2 * c₁ = det(B₀+B₁) + det(B₀-B₁) - 2 det B₀`. -/
def cubicDisc {R : Type*} [CommRing R] (B₀ B₁ : Matrix (Fin 3) (Fin 3) R) : R :=
  let d10 := B₀.det
  let d01 := B₁.det
  let d11 := (B₀ + B₁).det
  let d1m := (B₀ - B₁).det
  -- Scaled by 2 to avoid dividing by 2: `a = 2 c₃, b = 2 c₂, c = 2 c₁, d = 2 c₀`,
  -- discriminant of `(a,b,c,d)` is `16 * disc(c₃,c₂,c₁,c₀)`.
  let a := 2 * d10
  let d := 2 * d01
  let b := d11 - d1m - 2 * d01
  let c := d11 + d1m - 2 * d10
  b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d

/-- Polynomial certificate for 3 distinct complex roots of the degree-6 pencil:
`det(B₀ + 2 B₁) * cubicDisc B₀ B₁ ∈ RingX 3 7`. -/
def discSymbol37 : RingX 3 7 :=
  (symMatB 0 + (2 : RingX 3 7) • symMatB 1).det * cubicDisc (symMatB 0) (symMatB 1)

/-- Elementary `3 × 3` determinant expansion of `det(u B₀ + v B₁)` as a homogeneous cubic. -/
lemma det_pencil_cubic {R : Type*} [CommRing R] (B₀ B₁ : Matrix (Fin 3) (Fin 3) R) (u v : R) :
    2 * (u • B₀ + v • B₁).det =
      (2 * B₀.det) * u ^ 3 +
      ((B₀ + B₁).det - (B₀ - B₁).det - 2 * B₁.det) * u ^ 2 * v +
      ((B₀ + B₁).det + (B₀ - B₁).det - 2 * B₀.det) * u * v ^ 2 +
      (2 * B₁.det) * v ^ 3 := by
  simp only [Matrix.det_fin_three, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- Over `ℂ`, any degree-3 polynomial `a X³ + b X² + c X + d` with `a ≠ 0` and nonzero
discriminant has 3 pairwise distinct roots `λ₀, λ₁, λ₂ : ℂ`. -/
lemma cubic_three_distinct_roots {a b c d : ℂ} (ha : a ≠ 0)
    (hdisc : b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 +
      18 * a * b * c * d ≠ 0) :
    ∃ (r : Fin 3 → ℂ),
      Function.Injective r ∧
      ∀ m : Fin 3, a * (r m) ^ 3 + b * (r m) ^ 2 + c * (r m) + d = 0 := by
  let P : Polynomial ℂ :=
    Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2 +
    Polynomial.C c * Polynomial.X + Polynomial.C d
  have hP_eval (z : ℂ) : P.eval z = a * z ^ 3 + b * z ^ 2 + c * z + d := by
    simp [P]
  have hP_deg : P.degree = 3 := by
    have h1 : (Polynomial.C a * Polynomial.X ^ 3 : Polynomial ℂ).degree = 3 :=
      Polynomial.degree_C_mul_X_pow 3 ha
    have h2 : (Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X +
        Polynomial.C d : Polynomial ℂ).degree < (3 : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 2 b) (by decide)
        · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le c) (by decide)
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have hP_eq : P = Polynomial.C a * Polynomial.X ^ 3 +
        (Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + Polynomial.C d) := by
      simp only [P]; ring
    rw [hP_eq, Polynomial.degree_add_eq_left_of_degree_lt (h1.symm ▸ h2), h1]
  have hP_ne0 : P.degree ≠ 0 := by rw [hP_deg]; decide
  obtain ⟨r0, hr0⟩ := IsAlgClosed.exists_root P hP_ne0
  have hr0' : a * r0 ^ 3 + b * r0 ^ 2 + c * r0 + d = 0 := by
    simpa [Polynomial.IsRoot, hP_eval] using hr0
  let b1 : ℂ := b + a * r0
  let c1 : ℂ := c + b * r0 + a * r0 ^ 2
  let Q : Polynomial ℂ :=
    Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b1 * Polynomial.X + Polynomial.C c1
  have hQ_eval (z : ℂ) : Q.eval z = a * z ^ 2 + b1 * z + c1 := by simp [Q]
  have hQ_deg : Q.degree = 2 := by
    have h1 : (Polynomial.C a * Polynomial.X ^ 2 : Polynomial ℂ).degree = 2 :=
      Polynomial.degree_C_mul_X_pow 2 ha
    have h2 : (Polynomial.C b1 * Polynomial.X + Polynomial.C c1 : Polynomial ℂ).degree <
        (2 : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le b1) (by decide)
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have hQ_eq : Q = Polynomial.C a * Polynomial.X ^ 2 +
        (Polynomial.C b1 * Polynomial.X + Polynomial.C c1) := by simp only [Q]; ring
    rw [hQ_eq, Polynomial.degree_add_eq_left_of_degree_lt (h1.symm ▸ h2), h1]
  have hQ_ne0 : Q.degree ≠ 0 := by rw [hQ_deg]; decide
  obtain ⟨r1, hr1⟩ := IsAlgClosed.exists_root Q hQ_ne0
  have hr1' : a * r1 ^ 2 + (b + a * r0) * r1 + (c + b * r0 + a * r0 ^ 2) = 0 := by
    simpa [Polynomial.IsRoot, hQ_eval, b1, c1] using hr1
  let r2 : ℂ := -(b1 / a + r1)
  have hfact (z : ℂ) :
      a * z ^ 3 + b * z ^ 2 + c * z + d = a * (z - r0) * (z - r1) * (z - r2) := by
    have hd_eq : d = -(a * r0 ^ 3 + b * r0 ^ 2 + c * r0) := by linear_combination hr0'
    have hc_eq : c = -(a * r1 ^ 2 + (b + a * r0) * r1 + b * r0 + a * r0 ^ 2) := by
      linear_combination hr1'
    rw [hd_eq, hc_eq]
    dsimp only [r2, b1]
    field_simp
    ring
  have hroots_eq :
      b = -a * (r0 + r1 + r2) ∧
      c = a * (r0 * r1 + r0 * r2 + r1 * r2) ∧
      d = -a * r0 * r1 * r2 := by
    have hb_eq : b = -a * (r0 + r1 + r2) := by
      dsimp only [r2, b1]; field_simp; ring
    have hc_eq : c = a * (r0 * r1 + r0 * r2 + r1 * r2) := by
      dsimp only [r2, b1]
      field_simp
      linear_combination hr1'
    have hd_eq : d = -a * r0 * r1 * r2 := by
      have h0 := hfact 0
      simp only [zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add,
        zero_sub] at h0
      linear_combination h0
    exact ⟨hb_eq, hc_eq, hd_eq⟩
  have hdisc_prod :
      b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d =
        a ^ 4 * (r0 - r1) ^ 2 * (r0 - r2) ^ 2 * (r1 - r2) ^ 2 := by
    rw [hroots_eq.1, hroots_eq.2.1, hroots_eq.2.2]
    ring
  rw [hdisc_prod] at hdisc
  have h01 : r0 ≠ r1 := fun h => hdisc (by simp [h])
  have h02 : r0 ≠ r2 := fun h => hdisc (by simp [h])
  have h12 : r1 ≠ r2 := fun h => hdisc (by simp [h])
  refine ⟨![r0, r1, r2], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact absurd hij h01
    · exact absurd hij h02
    · exact absurd hij.symm h01
    · exact absurd hij h12
    · exact absurd hij.symm h02
    · exact absurd hij.symm h12
  · intro m
    fin_cases m <;> rw [hfact] <;> simp

/-- Multinomial identity: `∑_{|β|=6} (6! / β!) * (η 0 ^ β₀ * η 1 ^ β₁ * η 2 ^ β₂) * (ξ 0 ^ β₀ * ξ 1 ^ β₁ * ξ 2 ^ β₂) = (η · ξ)^6`. -/
lemma multinomial_six (η ξ : Fin 3 → ℂ) :
    (∑ β ∈ (homMI3List 6).toFinset,
      ((Nat.factorial 6 / β.fact : ℕ) : ℂ) *
        (η 0 ^ β.1 * η 1 ^ β.2.1 * η 2 ^ β.2.2) *
        (ξ 0 ^ β.1 * ξ 1 ^ β.2.1 * ξ 2 ^ β.2.2)) =
      (η 0 * ξ 0 + η 1 * ξ 1 + η 2 * ξ 2) ^ 6 := by
  have hlist : (homMI3List 6).toFinset =
      {(0,0,6), (0,1,5), (0,2,4), (0,3,3), (0,4,2), (0,5,1), (0,6,0),
       (1,0,5), (1,1,4), (1,2,3), (1,3,2), (1,4,1), (1,5,0),
       (2,0,4), (2,1,3), (2,2,2), (2,3,1), (2,4,0),
       (3,0,3), (3,1,2), (3,2,1), (3,3,0),
       (4,0,2), (4,1,1), (4,2,0),
       (5,0,1), (5,1,0),
       (6,0,0)} := by decide
  rw [hlist]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Prod.mk.injEq, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, and_false, false_and, or_self,
    not_false_eq_true, MI3.fact, Nat.factorial]
  norm_num
  ring

/-- Opaque helper so Lean never unfolds `168 × 168` matrices during `nonsing_inv_mul`. -/
private lemma mulVec_eq_zero_of_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.det ≠ 0) {v : Fin n → ℂ} (hv : A *ᵥ v = 0) : v = 0 := by
  have h := congrArg (A⁻¹ *ᵥ ·) hv
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec] at h
  exact h

/-- Core linear-algebra lemma at any real jet `Z` where `detG37`, `detA37`, `QNum37.det`,
and `discSymbol37` are all nonzero: the 3 augmented adjugate entries `QNum37.adjugate (zeroColIdx c) (165 + m)`
vanish at `Z`. -/
lemma atJet_QNum37_adj_free_zero (Z : Jet 3 (Fin 7) ℝ)
    (hQ : atJet Z QNum37.det ≠ 0) (hD : atJet Z discSymbol37 ≠ 0)
    (c : Fin 2) (m : Fin 3) :
    atJet Z (QNum37.adjugate (zeroColIdx c) ⟨165 + m.val, by omega⟩) = 0 := by
  -- Lift evaluation to `ℂ` via `φ : RingX 3 7 →+* ℂ`
  let φ : RingX 3 7 →+* ℂ := (Complex.ofRealHom).comp (atJet Z)
  suffices hC : φ (QNum37.adjugate (zeroColIdx c) ⟨165 + m.val, by omega⟩) = 0 by
    exact Complex.ofReal_eq_zero.mp hC
  let Qℂ : Matrix (Fin 168) (Fin 168) ℂ := φ.mapMatrix QNum37
  have hQℂ_det : Qℂ.det ≠ 0 := by
    change (φ.mapMatrix QNum37).det ≠ 0
    rw [← RingHom.map_det]
    exact Complex.ofReal_ne_zero.mpr hQ
  -- Extract the two symmetric `3 × 3` matrices `B₀, B₁` over `ℂ`
  let B₀ : Matrix (Fin 3) (Fin 3) ℂ := φ.mapMatrix (symMatB 0)
  let B₁ : Matrix (Fin 3) (Fin 3) ℂ := φ.mapMatrix (symMatB 1)
  have hB0p2B1 : (B₀ + (2 : ℂ) • B₁).det ≠ 0 := by
    have hD' : φ discSymbol37 ≠ 0 := Complex.ofReal_ne_zero.mpr hD
    unfold discSymbol37 at hD'
    rw [map_mul] at hD'
    have h1 := left_ne_zero_of_mul hD'
    rw [RingHom.map_det] at h1
    have hmat : φ.mapMatrix (symMatB 0 + (2 : RingX 3 7) • symMatB 1) = B₀ + (2 : ℂ) • B₁ := by
      ext i j; simp [B₀, B₁, map_add, map_mul, map_ofNat]
    rwa [hmat] at h1
  have hdiscB : cubicDisc B₀ B₁ ≠ 0 := by
    have hD' : φ discSymbol37 ≠ 0 := Complex.ofReal_ne_zero.mpr hD
    unfold discSymbol37 at hD'
    rw [map_mul] at hD'
    have h2 := right_ne_zero_of_mul hD'
    have hmap : φ (cubicDisc (symMatB 0) (symMatB 1)) = cubicDisc B₀ B₁ := by
      unfold cubicDisc
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, RingHom.map_det]
      rfl
    rwa [← hmap]
  -- Change basis in the pencil: `B₀' = B₀ + 2 B₁` (invertible!), `B₁' = B₁`.
  -- Note `λ B₀' - B₁' = λ B₀ + (2 λ - 1) B₁`.
  let B₀' : Matrix (Fin 3) (Fin 3) ℂ := B₀ + (2 : ℂ) • B₁
  have hdisc' : cubicDisc B₀' (-B₁) ≠ 0 := by
    -- Express the 4 scalar determinants of `(B₀', -B₁)` via `det_pencil_cubic B₀ B₁`!
    set a := 2 * B₀.det
    set d := 2 * B₁.det
    set b := (B₀ + B₁).det - (B₀ - B₁).det - 2 * B₁.det
    set c := (B₀ + B₁).det + (B₀ - B₁).det - 2 * B₀.det
    have h10 : 2 * B₀'.det = a + 2 * b + 4 * c + 8 * d := by
      have h := det_pencil_cubic B₀ B₁ 1 2
      have hm : (1 : ℂ) • B₀ + (2 : ℂ) • B₁ = B₀' := by simp [B₀']
      rw [hm] at h; rw [h]; dsimp only [a, b, c, d]; ring
    have h01 : 2 * (-B₁).det = -d := by
      have h := det_pencil_cubic B₀ B₁ 0 (-1)
      have hm : (0 : ℂ) • B₀ + (-1 : ℂ) • B₁ = -B₁ := by simp
      rw [hm] at h; rw [h]; dsimp only [a, b, c, d]; ring
    have h11 : 2 * (B₀' + (-B₁)).det = a + b + c + d := by
      have h := det_pencil_cubic B₀ B₁ 1 1
      have hm : (1 : ℂ) • B₀ + (1 : ℂ) • B₁ = B₀' + (-B₁) := by
        ext i j; simp [B₀']; ring
      rw [hm] at h; rw [h]; dsimp only [a, b, c, d]; ring
    have h1m : 2 * (B₀' - (-B₁)).det = a + 3 * b + 9 * c + 27 * d := by
      have h := det_pencil_cubic B₀ B₁ 1 3
      have hm : (1 : ℂ) • B₀ + (3 : ℂ) • B₁ = B₀' - (-B₁) := by
        ext i j; simp [B₀']; ring
      rw [hm] at h; rw [h]; dsimp only [a, b, c, d]; ring
    have hb' : (B₀' + (-B₁)).det - (B₀' - (-B₁)).det - 2 * (-B₁).det = -b - 4 * c - 12 * d := by
      have h2 : 2 * ((B₀' + (-B₁)).det - (B₀' - (-B₁)).det - 2 * (-B₁).det) =
          2 * (-b - 4 * c - 12 * d) := by
        linear_combination h11 - h1m - 2 * h01
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
    have hc' : (B₀' + (-B₁)).det + (B₀' - (-B₁)).det - 2 * B₀'.det = c + 6 * d := by
      have h2 : 2 * ((B₀' + (-B₁)).det + (B₀' - (-B₁)).det - 2 * B₀'.det) =
          2 * (c + 6 * d) := by
        linear_combination h11 + h1m - 2 * h10
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
    have heq : cubicDisc B₀' (-B₁) = cubicDisc B₀ B₁ := by
      unfold cubicDisc
      dsimp only
      rw [hb', hc', h10, h01]
      change (-b - 4 * c - 12 * d) ^ 2 * (c + 6 * d) ^ 2 -
          4 * (a + 2 * b + 4 * c + 8 * d) * (c + 6 * d) ^ 3 -
          4 * (-b - 4 * c - 12 * d) ^ 3 * (-d) -
          27 * (a + 2 * b + 4 * c + 8 * d) ^ 2 * (-d) ^ 2 +
          18 * (a + 2 * b + 4 * c + 8 * d) * (-b - 4 * c - 12 * d) * (c + 6 * d) * (-d) =
        b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d
      ring
    rwa [heq]
  -- Extract 3 distinct complex roots `λ₀, λ₁, λ₂` of `det(λ B₀' - B₁') = 0`
  have h2det : (2 : ℂ) * B₀'.det ≠ 0 := mul_ne_zero (by norm_num) hB0p2B1
  obtain ⟨lam, hlam_inj, hlam_root⟩ := cubic_three_distinct_roots h2det hdisc'
  -- For each `k : Fin 3`, `det(lam k • B₀' - B₁') = 0`, so there is a nonzero nullvector `ξ k : Fin 3 → ℂ`
  have hdet_zero (k : Fin 3) : (lam k • B₀' - B₁).det = 0 := by
    have h2 := det_pencil_cubic B₀' (-B₁) (lam k) 1
    simp only [one_pow, mul_one, one_smul, sub_eq_add_neg] at h2 ⊢
    have hr := hlam_root k
    have hmul : (2 : ℂ) * (lam k • B₀' + -B₁).det = 0 := by rw [h2]; exact hr
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have hex_xi (k : Fin 3) : ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ (lam k • B₀' - B₁) *ᵥ v = 0 := by
    have hker := Matrix.exists_mulVec_eq_zero_iff.mpr (hdet_zero k)
    exact hker
  choose ξ hξ_ne hξ_ker using hex_xi
  -- Show `ξ 0, ξ 1, ξ 2` are linearly independent over `ℂ` (eigenvectors of `B₀'⁻¹ * B₁` for distinct eigenvalues!)
  have hξ_lin : LinearIndependent ℂ ξ := by
    -- Let `M := B₀'⁻¹ * B₁`, then `M *ᵥ (ξ k) = lam k • (ξ k)`
    have hB0'_unit : IsUnit B₀'.det := isUnit_iff_ne_zero.mpr hB0p2B1
    let M : Matrix (Fin 3) (Fin 3) ℂ := B₀'⁻¹ * B₁
    have heig (k : Fin 3) : M *ᵥ ξ k = lam k • ξ k := by
      have h0 : B₁ *ᵥ ξ k = lam k • (B₀' *ᵥ ξ k) := by
        funext r
        have hk := congrFun (hξ_ker k) r
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib] at hk ⊢
        rw [Finset.mul_sum]
        have hpull : (∑ x : Fin 3, lam k * B₀' r x * ξ k x) = ∑ x : Fin 3, lam k * (B₀' r x * ξ k x) :=
          Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
        rw [hpull] at hk
        linear_combination -hk
      dsimp only [M]
      rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hB0'_unit, Matrix.one_mulVec]
    -- Standard Vandermonde argument for 3 eigenvectors with distinct eigenvalues
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg1 : ∑ k : Fin 3, (g k * lam k) • ξ k = 0 := by
      have hM := congrArg (M *ᵥ ·) hg
      simp only [Matrix.mulVec_zero, Matrix.mulVec_sum, Matrix.mulVec_smul, heig, smul_smul] at hM
      exact hM
    have hg2 : ∑ k : Fin 3, (g k * lam k ^ 2) • ξ k = 0 := by
      have hM := congrArg (M *ᵥ ·) hg1
      simp only [Matrix.mulVec_zero, Matrix.mulVec_sum, Matrix.mulVec_smul, heig, smul_smul] at hM
      simpa [sq, mul_assoc] using hM
    intro k
    -- Eliminate the other two indices `j₁, j₂ ≠ k` using `(M - lam j₁)(M - lam j₂)`
    fin_cases k
    · have hcomb : (g 0 * ((lam 0 - lam 1) * (lam 0 - lam 2))) • ξ 0 = 0 := by
        have h := congrFun (show
          (∑ i : Fin 3, (g i * lam i ^ 2) • ξ i) -
          (lam 1 + lam 2) • (∑ i : Fin 3, (g i * lam i) • ξ i) +
          (lam 1 * lam 2) • (∑ i : Fin 3, g i • ξ i) = 0 by rw [hg2, hg1, hg]; simp)
        ext r; have hr := h r
        simp only [Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
          smul_eq_mul] at hr ⊢
        linear_combination hr
      rcases smul_eq_zero.mp hcomb with hsc | hvec
      · have hne1 : lam 0 - lam 1 ≠ 0 := sub_ne_zero.mpr (fun e => by have := hlam_inj e; simp at this)
        have hne2 : lam 0 - lam 2 ≠ 0 := sub_ne_zero.mpr (fun e => by have := hlam_inj e; simp at this)
        exact (mul_eq_zero.mp hsc).resolve_right (mul_ne_zero hne1 hne2)
      · exact (hξ_ne 0 hvec).elim
    · have hcomb : (g 1 * ((lam 1 - lam 0) * (lam 1 - lam 2))) • ξ 1 = 0 := by
        have h := congrFun (show
          (∑ i : Fin 3, (g i * lam i ^ 2) • ξ i) -
          (lam 0 + lam 2) • (∑ i : Fin 3, (g i * lam i) • ξ i) +
          (lam 0 * lam 2) • (∑ i : Fin 3, g i • ξ i) = 0 by rw [hg2, hg1, hg]; simp)
        ext r; have hr := h r
        simp only [Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
          smul_eq_mul] at hr ⊢
        linear_combination hr
      rcases smul_eq_zero.mp hcomb with hsc | hvec
      · have hne1 : lam 1 - lam 0 ≠ 0 := sub_ne_zero.mpr (fun e => by have := hlam_inj e; simp at this)
        have hne2 : lam 1 - lam 2 ≠ 0 := sub_ne_zero.mpr (fun e => by have := hlam_inj e; simp at this)
        exact (mul_eq_zero.mp hsc).resolve_right (mul_ne_zero hne1 hne2)
      · exact (hξ_ne 1 hvec).elim
    · have hcomb : (g 2 * ((lam 2 - lam 0) * (lam 2 - lam 1))) • ξ 2 = 0 := by
        have h := congrFun (show
          (∑ i : Fin 3, (g i * lam i ^ 2) • ξ i) -
          (lam 0 + lam 1) • (∑ i : Fin 3, (g i * lam i) • ξ i) +
          (lam 0 * lam 1) • (∑ i : Fin 3, g i • ξ i) = 0 by rw [hg2, hg1, hg]; simp)
        ext r; have hr := h r
        simp only [Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
          smul_eq_mul] at hr ⊢
        linear_combination hr
      rcases smul_eq_zero.mp hcomb with hsc | hvec
      · have hne1 : lam 2 - lam 0 ≠ 0 := sub_ne_zero.mpr (fun e => by have := hlam_inj e; simp at this)
        have hne2 : lam 2 - lam 1 ≠ 0 := sub_ne_zero.mpr (fun e => by have := hlam_inj e; simp at this)
        exact (mul_eq_zero.mp hsc).resolve_right (mul_ne_zero hne1 hne2)
      · exact (hξ_ne 2 hvec).elim
  -- Build the dual basis `η : Fin 3 → Fin 3 → ℂ` with `∑ r, η j r * ξ k r = if j = k then 1 else 0`
  let Ξ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun r k => ξ k r
  have hΞ_det : Ξ.det ≠ 0 := by
    intro h0
    obtain ⟨g, hg_ne, hg_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hlin : ∑ k : Fin 3, g k • ξ k = 0 := by
      funext r
      have hr := congrFun hg_zero r
      simpa [Ξ, Matrix.mulVec, dotProduct, mul_comm] using hr
    exact hg_ne (funext ((Fintype.linearIndependent_iff.mp hξ_lin) g hlin))
  let η : Fin 3 → Fin 3 → ℂ := fun j r => Ξ⁻¹ j r
  have hdual (j k : Fin 3) : η j 0 * ξ k 0 + η j 1 * ξ k 1 + η j 2 * ξ k 2 = if j = k then 1 else 0 := by
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul Ξ (isUnit_iff_ne_zero.mpr hΞ_det)) j) k
    simpa [η, Ξ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using h
  -- Define the 3 degree-6 plane-wave vectors `W : Fin 3 → Fin 168 → ℂ`!
  -- `u_k = lam k`, `v_k = 2 * lam k - 1`, so `u_k B₀ + v_k B₁ = lam k B₀' - B₁` and `2 u_k - v_k = 1`!
  let uVal (k : Fin 3) (cc : Fin 2) : ℂ := if cc = 0 then lam k else 2 * lam k - 1
  let W : Fin 3 → Fin 168 → ℂ := fun k j =>
    let col := colOf j
    if col.1.deg = 6 then
      uVal k col.2 * (ξ k 0 ^ col.1.1 * ξ k 1 ^ col.1.2.1 * ξ k 2 ^ col.1.2.2)
    else 0
  -- Step A: Every `W k` vanishes on the first `165` rows of `Qℂ`!
  have hW_ker (k : Fin 3) (i : Fin 165) :
      (Qℂ *ᵥ W k) ⟨i.val, by omega⟩ = 0 := by
    simp only [Matrix.mulVec, dotProduct, Qℂ, RingHom.mapMatrix_apply, Matrix.map_apply, QNum37,
      Matrix.of_apply, i.isLt, ↓reduceDIte]
    set row := keptRow i
    have hrow_deg : row.1.deg ≤ 5 := keptRow_deg_le i
    -- Only columns `j` with `(colOf j).1.deg = 6` contribute
    have hterm (j : Fin 168) :
        φ (MEntry37 row (colOf j)) * W k j =
          if (colOf j).1.deg = 6 then
            (∑ dir : Fin 3,
              if colOf j = (row.1.add (MI3.unit dir), (colOf j).2) then
                φ (Pcoef37 row.2 dir (colOf j).2)
              else 0) * W k j
          else 0 := by
      by_cases h6 : (colOf j).1.deg = 6
      · simp only [h6, ↓reduceIte]
        congr 1
        unfold MEntry37
        rw [map_add, map_sum]
        have hle_false : MI3.le (colOf j).1 row.1 = false := by
          by_contra htrue
          have ht : MI3.le (colOf j).1 row.1 = true := by
            cases h : MI3.le (colOf j).1 row.1 <;> simp_all
          simp only [MI3.le, Bool.and_eq_true, decide_eq_true_eq] at ht
          simp only [MI3.deg] at h6 hrow_deg
          omega
        simp only [hle_false, Bool.false_eq_true, ↓reduceIte, map_zero, zero_add]
        refine Finset.sum_congr rfl fun dir _ => ?_
        by_cases hcond : 0 < (match dir with | 0 => (colOf j).1.1 | 1 => (colOf j).1.2.1 | 2 => (colOf j).1.2.2) ∧
            MI3.le (MI3.sub (colOf j).1 (MI3.unit dir)) row.1
        · have heq_col : colOf j = (row.1.add (MI3.unit dir), (colOf j).2) := by
            rcases hcj : colOf j with ⟨⟨b0, b1, b2⟩, cc⟩
            rcases hrow : row with ⟨⟨a0, a1, a2⟩, kk⟩
            rw [hcj] at h6 hcond
            rw [hrow] at hrow_deg hcond
            rcases hcond with ⟨hpos, hle⟩
            simp [MI3.deg] at h6 hrow_deg
            fin_cases dir <;>
              simp [MI3.le, MI3.sub, MI3.add, MI3.unit] at hpos hle ⊢ <;>
              exact ⟨by omega, by omega, by omega⟩
          have hsub_eq : MI3.sub (colOf j).1 (MI3.unit dir) = row.1 := by
            have h1 := congrArg Prod.fst heq_col
            dsimp only at h1; rw [h1]
            fin_cases dir <;> rcases row.1 with ⟨a0, a1, a2⟩ <;> simp [MI3.add, MI3.sub, MI3.unit]
          have hsub_self : MI3.sub row.1 row.1 = MI3.zero := by
            rcases row.1 with ⟨a0, a1, a2⟩; simp [MI3.sub, MI3.zero]
          have hchoose_self : MI3.choose row.1 row.1 = 1 := by
            rcases row.1 with ⟨a0, a1, a2⟩; simp [MI3.choose]
          rw [ite_eq_left hcond, ite_eq_left heq_col, hsub_eq, hsub_self, hchoose_self]
          simp only [Nat.cast_one, one_mul, MI3.zero, MI3.word, List.replicate_zero, List.append_nil,
            wordTotal_nil]
        · have hne_col : colOf j ≠ (row.1.add (MI3.unit dir), (colOf j).2) := by
            intro heq
            apply hcond
            rcases hr : row.1 with ⟨a0, a1, a2⟩
            have h1 : (colOf j).1 = MI3.add (a0, a1, a2) (MI3.unit dir) := by
              have hfst := congrArg Prod.fst heq; dsimp only at hfst; rwa [hr] at hfst
            rw [h1]
            fin_cases dir <;> simp [MI3.add, MI3.sub, MI3.unit, MI3.le]
          simp [hcond, hne_col]
      · simp [W, h6]
    simp_rw [hterm]
    by_cases h5 : row.1.deg = 5
    · -- Only `row.1 + unit dir` (degree 6) hits!
      have hdeg6 (dir : Fin 3) : (row.1.add (MI3.unit dir)).deg = 6 := by
        fin_cases dir <;> simp only [MI3.add, MI3.unit, MI3.deg] at h5 ⊢ <;> omega
      -- Swap sums over `j` and `dir`
      have hre :
          (∑ j : Fin 168,
            if (colOf j).1.deg = 6 then
              (∑ dir : Fin 3, if colOf j = (row.1.add (MI3.unit dir), (colOf j).2) then
                φ (Pcoef37 row.2 dir (colOf j).2) else 0) * W k j
            else 0) =
          ∑ dir : Fin 3, ∑ cc : Fin 2,
            φ (Pcoef37 row.2 dir cc) *
              (uVal k cc * (ξ k 0 ^ (row.1.add (MI3.unit dir)).1 *
                ξ k 1 ^ (row.1.add (MI3.unit dir)).2.1 *
                ξ k 2 ^ (row.1.add (MI3.unit dir)).2.2)) := by
        simp_rw [Finset.sum_mul, ite_mul, zero_mul]
        have hif (j : Fin 168) :
            (if (colOf j).1.deg = 6 then
              ∑ dir : Fin 3, if colOf j = (row.1.add (MI3.unit dir), (colOf j).2) then
                φ (Pcoef37 row.2 dir (colOf j).2) * W k j else 0
            else 0) =
            ∑ dir : Fin 3, ∑ cc : Fin 2,
              if colOf j = (row.1.add (MI3.unit dir), cc) then
                φ (Pcoef37 row.2 dir cc) * W k j else 0 := by
          by_cases h6 : (colOf j).1.deg = 6
          · simp only [h6, ↓reduceIte]
            refine Finset.sum_congr rfl fun dir _ => ?_
            rw [Finset.sum_eq_single (colOf j).2]
            · intro cc _ hcc
              have hne : colOf j ≠ (row.1.add (MI3.unit dir), cc) := fun e => hcc (congrArg Prod.snd e).symm
              simp [hne]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · simp only [h6, ↓reduceIte]
            symm
            refine Finset.sum_eq_zero fun dir _ => Finset.sum_eq_zero fun cc _ => ?_
            have hne : colOf j ≠ (row.1.add (MI3.unit dir), cc) := by
              intro e; exact h6 (by rw [e]; exact hdeg6 dir)
            simp [hne]
        simp_rw [hif]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun dir _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun cc _ => ?_
        obtain ⟨j₀, hj₀⟩ := colOf_mem_deg6 (row.1.add (MI3.unit dir)) (hdeg6 dir) cc
        rw [Finset.sum_eq_single j₀]
        · simp only [hj₀, ↓reduceIte, W, hdeg6 dir]
        · intro j _ hjne
          have hne : colOf j ≠ (row.1.add (MI3.unit dir), cc) := fun e =>
            hjne (colOf_injective (e.trans hj₀.symm))
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hre]
      -- Factor out `φ detG37 * φ detA37 * ξ^α` and use `(lam k • B₀' - B₁) *ᵥ (ξ k) = 0`!
      have hfac :
          (∑ dir : Fin 3, ∑ cc : Fin 2,
            φ (Pcoef37 row.2 dir cc) *
              (uVal k cc * (ξ k 0 ^ (row.1.add (MI3.unit dir)).1 *
                ξ k 1 ^ (row.1.add (MI3.unit dir)).2.1 *
                ξ k 2 ^ (row.1.add (MI3.unit dir)).2.2))) =
          (φ detG37 * φ detA37 * (ξ k 0 ^ row.1.1 * ξ k 1 ^ row.1.2.1 * ξ k 2 ^ row.1.2.2)) *
            ((lam k • B₀' - B₁) *ᵥ ξ k) row.2 := by
        have hBsym (dir : Fin 3) (cc : Fin 2) :
            φ (BNum37 (symId3 dir row.2) cc) = (if cc = 0 then B₀ row.2 dir else B₁ row.2 dir) := by
          fin_cases cc <;> simp [B₀, B₁, symMatB, symId3_comm dir row.2]
        simp only [Pcoef37, map_mul, Fin.sum_univ_two, uVal, ↓reduceIte,
          show (1 : Fin 2) ≠ 0 by decide, hBsym]
        rw [Fin.sum_univ_three]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.add_apply, smul_eq_mul, B₀', MI3.add, MI3.unit, add_zero, pow_succ]
        ring
      rw [hfac, hξ_ker k, Pi.zero_apply, mul_zero]
    · -- `row.1.deg < 5`, so `(row.1 + unit dir).deg < 6`, every term is 0!
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h6
      · have hzero :
            (∑ dir : Fin 3, if colOf j = (row.1.add (MI3.unit dir), (colOf j).2) then
              φ (Pcoef37 row.2 dir (colOf j).2) else 0) = 0 := by
          refine Finset.sum_eq_zero fun dir _ => ?_
          have hne : colOf j ≠ (row.1.add (MI3.unit dir), (colOf j).2) := by
            intro e
            have hd : (row.1.add (MI3.unit dir)).deg = 6 := by rw [← h6, e]
            fin_cases dir <;> simp only [MI3.add, MI3.unit, MI3.deg] at hd hrow_deg h5 <;> omega
          simp [hne]
        rw [hzero, zero_mul]
      · rfl
  -- Step B: `W 0, W 1, W 2` are linearly independent over `ℂ` (via the dual-basis functional!)
  have hW_lin : LinearIndependent ℂ W := by
    let colOfDeg6 (β : MI3) (cc : Fin 2) : Fin 168 :=
      if h : β.deg = 6 then (colOf_mem_deg6 β h cc).choose else 0
    have hcol6 {β : MI3} (hβ : β.deg = 6) (cc : Fin 2) : colOf (colOfDeg6 β cc) = (β, cc) := by
      dsimp only [colOfDeg6]
      rw [dite_eq_left hβ]
      exact (colOf_mem_deg6 β hβ cc).choose_spec
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hΦ (m' : Fin 3) :
        (∑ β ∈ (homMI3List 6).toFinset,
          ((Nat.factorial 6 / β.fact : ℕ) : ℂ) * (η k 0 ^ β.1 * η k 1 ^ β.2.1 * η k 2 ^ β.2.2) *
            (2 * W m' (colOfDeg6 β 0) - W m' (colOfDeg6 β 1))) =
          if k = m' then 1 else 0 := by
      have hsum :
          (∑ β ∈ (homMI3List 6).toFinset,
            ((Nat.factorial 6 / β.fact : ℕ) : ℂ) * (η k 0 ^ β.1 * η k 1 ^ β.2.1 * η k 2 ^ β.2.2) *
              (2 * W m' (colOfDeg6 β 0) - W m' (colOfDeg6 β 1))) =
          ∑ β ∈ (homMI3List 6).toFinset,
            ((Nat.factorial 6 / β.fact : ℕ) : ℂ) * (η k 0 ^ β.1 * η k 1 ^ β.2.1 * η k 2 ^ β.2.2) *
              (ξ m' 0 ^ β.1 * ξ m' 1 ^ β.2.1 * ξ m' 2 ^ β.2.2) := by
        refine Finset.sum_congr rfl fun β hβ => ?_
        have hdeg : β.deg = 6 := homMI3List_mem_deg (List.mem_toFinset.mp hβ)
        congr 1
        dsimp only [W]
        rw [hcol6 hdeg 0, hcol6 hdeg 1]
        simp only [hdeg, ↓reduceIte, uVal, show (1 : Fin 2) ≠ 0 by decide]
        ring
      rw [hsum, multinomial_six, hdual k m']
      split_ifs <;> simp
    have hzero :
        (∑ m' : Fin 3, g m' *
          (∑ β ∈ (homMI3List 6).toFinset,
            ((Nat.factorial 6 / β.fact : ℕ) : ℂ) * (η k 0 ^ β.1 * η k 1 ^ β.2.1 * η k 2 ^ β.2.2) *
              (2 * W m' (colOfDeg6 β 0) - W m' (colOfDeg6 β 1)))) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun β _ => ?_
      have h0 := congrFun hg (colOfDeg6 β 0)
      have h1 := congrFun hg (colOfDeg6 β 1)
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h0 h1
      calc
        ∑ m' : Fin 3, g m' * (((Nat.factorial 6 / β.fact : ℕ) : ℂ) *
            (η k 0 ^ β.1 * η k 1 ^ β.2.1 * η k 2 ^ β.2.2) *
            (2 * W m' (colOfDeg6 β 0) - W m' (colOfDeg6 β 1)))
          = ((Nat.factorial 6 / β.fact : ℕ) : ℂ) * (η k 0 ^ β.1 * η k 1 ^ β.2.1 * η k 2 ^ β.2.2) *
              (2 * (∑ m' : Fin 3, g m' * W m' (colOfDeg6 β 0)) -
                ∑ m' : Fin 3, g m' * W m' (colOfDeg6 β 1)) := by
              rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun m' _ => by ring
        _ = 0 := by rw [h0, h1]; ring
    simp_rw [hΦ] at hzero
    simpa using hzero
  -- Step C: The `3 × 3` matrix `F_mat r k = W k (freeColIdx r)` is invertible,
  -- and pairing row `zeroColIdx c` of `Qℂ.adjugate` with `Qℂ *ᵥ W k` forces the last 3 entries to be 0!
  let Fmat : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun r k => W k (freeColIdx r)
  have hQ_W (k : Fin 3) (i : Fin 168) :
      (Qℂ *ᵥ W k) i =
        if hi : i.val < 165 then 0 else Fmat ⟨i.val - 165, by omega⟩ k := by
    by_cases hi : i.val < 165
    · simp only [hi, ↓reduceDIte]
      exact hW_ker k ⟨i.val, hi⟩
    · simp only [hi, ↓reduceDIte]
      simp only [Matrix.mulVec, dotProduct, Qℂ, RingHom.mapMatrix_apply, Matrix.map_apply,
        QNum37, Matrix.of_apply, hi, ↓reduceDIte, Fmat]
      rw [Finset.sum_eq_single (freeColIdx ⟨i.val - 165, by omega⟩)]
      · simp
      · intro j _ hne; simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hF_det : Fmat.det ≠ 0 := by
    intro h0
    obtain ⟨g, hg_ne, hg_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hQW_zero : Qℂ *ᵥ (∑ k : Fin 3, g k • W k) = 0 := by
      rw [Matrix.mulVec_sum]
      funext i
      simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        hQ_W]
      by_cases hi : i.val < 165
      · simp [hi]
      · simp only [hi, ↓reduceDIte]
        have hr := congrFun hg_zero ⟨i.val - 165, by omega⟩
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr
        rw [← hr]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hW_zero : ∑ k : Fin 3, g k • W k = 0 :=
      mulVec_eq_zero_of_det_ne_zero hQℂ_det hQW_zero
    exact hg_ne (funext ((Fintype.linearIndependent_iff.mp hW_lin) g hW_zero))
  -- Now multiply `Qℂ.adjugate * Qℂ = Qℂ.det • 1` on the right by `W k` and evaluate at `zeroColIdx c`!
  let y : Fin 3 → ℂ := fun r => Qℂ.adjugate (zeroColIdx c) ⟨165 + r.val, by omega⟩
  have hy_F : y ᵥ* Fmat = 0 := by
    funext k
    have hmul : (Qℂ.adjugate *ᵥ (Qℂ *ᵥ W k)) (zeroColIdx c) = Qℂ.det * W k (zeroColIdx c) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    have hW0 : W k (zeroColIdx c) = 0 := by
      dsimp only [W]
      rw [colOf_zeroColIdx]
      simp [MI3.zero, MI3.deg]
    rw [hW0, mul_zero] at hmul
    -- Expand LHS using `hQ_W`: only `i = 165, 166, 167` survive!
    have hlhs :
        (Qℂ.adjugate *ᵥ (Qℂ *ᵥ W k)) (zeroColIdx c) = (y ᵥ* Fmat) k := by
      change ∑ i : Fin 168, Qℂ.adjugate (zeroColIdx c) i * (Qℂ *ᵥ W k) i =
        ∑ r : Fin 3, y r * Fmat r k
      simp_rw [hQ_W]
      let emb : Fin 3 → Fin 168 := fun r => ⟨165 + r.val, by omega⟩
      have hemb_inj : Function.Injective emb := fun a b h =>
        Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
      rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hnot : ¬ (emb r).val < 165 := by dsimp [emb]; omega
        simp [hnot, y, emb]
      · intro i _ hnot
        by_cases hi : i.val < 165
        · simp [hi]
        · exfalso; apply hnot
          refine Finset.mem_image.mpr ⟨⟨i.val - 165, by omega⟩, Finset.mem_univ _, ?_⟩
          ext; dsimp [emb]; omega
    rw [← hlhs, hmul]; rfl
  have hy_zero : y = 0 := by
    have h := congrArg (· ᵥ* Fmat⁻¹) hy_F
    rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv Fmat (isUnit_iff_ne_zero.mpr hF_det), Matrix.vecMul_one] at h
    exact h
  have hm := congrFun hy_zero m
  change Qℂ.adjugate (zeroColIdx c) ⟨165 + m.val, by omega⟩ = 0 at hm
  rwa [← RingHom.map_adjugate] at hm

/-- **Universal `3 → 7` Polynomial Multiplier Theorem**:
assuming nonvanishing of the 4 algebraic factors in `RingX 3 7` (discharged at `f₀` in
`flat_germ_three.lean`), `multiplier37 = detA37 * QNum37.det` lies in `ideal 3 7`. -/
theorem multiplier37_mem_ideal
    (hdetQ : QNum37.det ≠ 0) (hdisc : discSymbol37 ≠ 0) :
    multiplier37 ∈ ideal 3 7 := by
  let S := equations (F 3 7)
  -- Step 1: `QNum37.adjugate (zeroColIdx c) (165 + m) = 0` in `RingX 3 7`!
  have hadj_zero (c : Fin 2) (m : Fin 3) :
      QNum37.adjugate (zeroColIdx c) ⟨165 + m.val, by omega⟩ = 0 := by
    let p := QNum37.adjugate (zeroColIdx c) ⟨165 + m.val, by omega⟩
    let D := QNum37.det * discSymbol37
    have hD_ne : D ≠ 0 := mul_ne_zero hdetQ hdisc
    have hpD : p * D = 0 := by
      apply MvPolynomial.funext
      intro z
      let Z : Jet 3 (Fin 7) ℝ := fun r a => z (r, a)
      change atJet Z (p * D) = atJet Z 0
      rw [map_zero, map_mul]
      by_cases hz : atJet Z D = 0
      · rw [hz, mul_zero]
      · simp only [D, map_mul] at hz
        have h3 : atJet Z QNum37.det ≠ 0 := fun h => hz (by simp [h])
        have h4 : atJet Z discSymbol37 ≠ 0 := fun h => hz (by simp [h])
        rw [atJet_QNum37_adj_free_zero Z h3 h4 c m, zero_mul]
    exact (mul_eq_zero.mp hpD).resolve_right hD_ne
  -- Step 2: `QNum37.det • uFree37 c ∈ equations (F 3 7)` for `c = 0, 1`!
  have huFree_mem (c : Fin 2) : QNum37.det • uFree37 c ∈ S := by
    have hmem :
        ∑ i : Fin 165,
          QNum37.adjugate (zeroColIdx c) ⟨i.val, by omega⟩ •
            wordD 7 (keptRow i).1.word (Rnum37 (keptRow i).2) ∈ S := by
      refine S.sum_mem fun i _ => S.smul_mem _ ?_
      -- `wordD` preserves `equations (F 3 7)`!
      have hwd : ∀ (l : List (Fin 3)) (w : Row 3 7), w ∈ S → wordD 7 l w ∈ S := by
        intro l
        induction l with
        | nil => intro w hw; exact hw
        | cons a l ih => intro w hw; exact ih _ (equations_closed (F 3 7) a w hw)
      exact hwd _ _ (Rnum37_mem _)
    have hcomb :
        (∑ i : Fin 165,
          QNum37.adjugate (zeroColIdx c) ⟨i.val, by omega⟩ •
            wordD 7 (keptRow i).1.word (Rnum37 (keptRow i).2)) =
          QNum37.det • uFree37 c := by
      -- Rewrite each `wordD (keptRow i).1.word (Rnum37 ...)` using `wordD_Rnum37_eq`
      have hexp (i : Fin 165) :
          wordD 7 (keptRow i).1.word (Rnum37 (keptRow i).2) =
            ∑ j : Fin 168, QNum37 ⟨i.val, by omega⟩ j •
              wordD 7 (colOf j).1.word (uFree37 (colOf j).2) := by
        rw [wordD_Rnum37_eq _ (keptRow_deg_le i)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [QNum37, i.isLt]
      simp_rw [hexp, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul]
      -- Complete the `Fin 165` sum to `Fin 168` using `hadj_zero`!
      have hcol (j : Fin 168) :
          (∑ i : Fin 165, QNum37.adjugate (zeroColIdx c) ⟨i.val, by omega⟩ *
            QNum37 ⟨i.val, by omega⟩ j) =
            if zeroColIdx c = j then QNum37.det else 0 := by
        have hfull :
            (∑ i : Fin 168, QNum37.adjugate (zeroColIdx c) i * QNum37 i j) =
              if zeroColIdx c = j then QNum37.det else 0 := by
          have h := congrFun (congrFun (Matrix.adjugate_mul QNum37) (zeroColIdx c)) j
          simpa [Matrix.mul_apply, Matrix.one_apply] using h
        rw [← hfull]
        let emb : Fin 165 → Fin 168 := fun i => ⟨i.val, by omega⟩
        have hinj : Function.Injective emb := fun a b h => by
          have hv : (emb a).val = (emb b).val := congrArg Fin.val h
          exact Fin.ext hv
        rw [← Finset.sum_image (f := fun i : Fin 168 => QNum37.adjugate (zeroColIdx c) i * QNum37 i j)
          (fun a _ b _ h => hinj h)]
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hnot => ?_
        have hge : 165 ≤ i.val := by
          by_contra hlt
          push Not at hlt
          exact hnot (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        have hi_eq : i = ⟨165 + (i.val - 165), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi_eq, hadj_zero c ⟨i.val - 165, by omega⟩, zero_mul]
      simp_rw [hcol]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ite_smul, zero_smul]
      rw [colOf_zeroColIdx c]
      simp [MI3.zero, MI3.word, wordD]
    rwa [hcomb] at hmem
  -- Step 3: For all 6 slots `s : Fin 6`, `multiplier37 • eSlot37 s ∈ S`!
  have heSlot_mem (s : Fin 6) : multiplier37 • eSlot37 s ∈ S := by
    have h1 : QNum37.det • Elim37 s ∈ S := S.smul_mem _ (Elim37_mem s)
    have h2 : ∑ c : Fin 2, BNum37 s c • (QNum37.det • uFree37 c) ∈ S :=
      S.sum_mem fun c _ => S.smul_mem _ (huFree_mem c)
    have h3 := S.add_mem h1 h2
    have heq :
        QNum37.det • Elim37 s + ∑ c : Fin 2, BNum37 s c • (QNum37.det • uFree37 c) =
          multiplier37 • eSlot37 s := by
      unfold Elim37 multiplier37
      simp only [smul_sub, Finset.smul_sum, smul_smul, mul_comm QNum37.det]
      abel
    rwa [heq] at h3
  -- Step 4: Cancel factor `2` on diagonal slots to get `multiplier37 ∈ ideal 3 7`!
  have half_cancel : ∀ g : RingX 3 7, (C (1 / 2 : ℝ)) * g * (2 : RingX 3 7) = g := by
    intro g
    have h2 : (2 : RingX 3 7) = C (2 : ℝ) := (map_ofNat C 2).symm
    rw [h2, mul_right_comm, ← map_mul]
    norm_num
  intro d
  rcases d with ⟨i, j⟩
  have h := heSlot_mem (symId3 i j)
  rw [eSlot37_symId3] at h
  unfold eSym37 at h
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte] at h
    have h' := S.smul_mem (C (1 / 2 : ℝ)) h
    rw [smul_smul, smul_smul, half_cancel] at h'
    exact h'
  · simp only [hij, ↓reduceIte] at h
    exact h

theorem limit_three_ge_eight : 8 ≤ limit 3 := by
  unfold limit Universal.start side slots
  decide

end Gromov.LocalDecomp.Multiplier37
end
