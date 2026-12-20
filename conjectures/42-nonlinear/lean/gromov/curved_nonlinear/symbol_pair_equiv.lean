module

public import gromov.curved.symbol_pair.words
public import gromov.curved.mixed.assemble
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-! # `GL₃(K) × GL₂(K)` Equivariance of `SymbolPair.Hidden`

Defines the invariant `(Qmat, Smat)` decomposition of a skew `6 × 6` form `Ω : Quadratic.Form K`,
the three classification loci `IsotropicRoot`, `Planar4`, `ScalarSL2Orbit`, algebraic-closure
root helpers, compact 9-term `GL₃(K)` and 4-term `GL₂(K)` equivariance of `SymbolPair.Hidden`,
and depth `≤ 3` observation helpers.
-/

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.SymbolPairClass

open Gromov.Curved.Conormal Quadratic Mixed SymbolPair Matrix Polynomial

section Definitions

variable {K : Type} [Field K]

/-- The `3 × 3` matrix `Q(Ω) = [A, ax, C]` whose columns are the three vectors of the quadratic
pencil `a(y) = A + y ax + y² C` extracted from `Ω`. -/
def Qmat (Ω : Form K) : Matrix H H K :=
  let U := extract false Ω
  fun i j =>
    match j with
    | 0 => U.1 i
    | 1 => axial U.2.1 i
    | 2 => U.2.2 i

/-- The symmetric `3 × 3` block `S(Ω) = (B + Bᵀ) / 2` extracted from `Ω`. -/
def Smat (Ω : Form K) : Matrix H H K :=
  let U := extract false Ω
  fun i j => (U.2.1 i j + U.2.1 j i) / 2

/-- The `SL₂`-invariant symmetric Gram matrix `J₀ = [[0, 0, 1], [0, -2, 0], [1, 0, 0]]`. -/
def J0 : Matrix H H K :=
  !![0, 0, 1; 0, -2, 0; 1, 0, 0]

/-- `IsotropicRoot Ω`: the quadratic pencil `s² A + s t ax + t² C` vanishes at some `[s : t] ∈ ℙ¹`. -/
def IsotropicRoot (Ω : Form K) : Prop :=
  let U := extract false Ω
  ∃ s t : K, (s ≠ 0 ∨ t ≠ 0) ∧
    ∀ i : H, s ^ 2 * U.1 i + s * t * axial U.2.1 i + t ^ 2 * U.2.2 i = 0

/-- `Planar4 Ω`: some `v ≠ 0` annihilates `A, ax, C` and the quadratic form of `B` vanishes on `v^⊥`. -/
def Planar4 (Ω : Form K) : Prop :=
  let U := extract false Ω
  ∃ v : H → K, v ≠ 0 ∧
    (∀ j : H, ∑ i : H, v i * Qmat Ω i j = 0) ∧
    (∀ u : H → K, (∑ i : H, v i * u i = 0) →
      ∑ i : H, ∑ j : H, u i * U.2.1 i j * u j = 0)

/-- `ScalarSL2Orbit Ω`: `Q(Ω)` is invertible and `Q(Ω)ᵀ S(Ω) Q(Ω)` is a scalar multiple of `J₀`. -/
def ScalarSL2Orbit (Ω : Form K) : Prop :=
  (Qmat Ω).det ≠ 0 ∧ ∃ t : K, (Qmat Ω)ᵀ * Smat Ω * Qmat Ω = t • J0

/-- Build a skew `6 × 6` form from `(A, ax, C, S)` directly via `Mixed.pack false`.
Note `axial B i = B (prv i) (nxt i) - B (nxt i) (prv i) = -2 * skewPart`, so
`B i j = S i j - (1 / 2) * skewOf ax i j`. -/
def buildForm (A ax C : H → K) (S : Matrix H H K) : Form K :=
  pack false (A, fun i j => S i j - (1 / 2 : K) * skewOf ax i j, C)

lemma buildForm_skew (A ax C : H → K) (S : Matrix H H K) :
    skew (buildForm A ax C S) :=
  pack_skew false _

def rowOf (a : Quadratic.I) : H :=
  match a with
  | 0 | 1 => 0
  | 2 | 3 => 1
  | 4 | 5 => 2

def colOf (a : Quadratic.I) : Bool :=
  match a with
  | 0 | 2 | 4 => false
  | 1 | 3 | 5 => true

def mkI (i : H) (c : Bool) : Quadratic.I :=
  if c then sndCol i else fstCol i

lemma mkI_rowOf_colOf (a : Quadratic.I) : mkI (rowOf a) (colOf a) = a := by
  fin_cases a <;> rfl

def skewOfFn (v : H → K) (i j : H) : K :=
  match i, j with
  | 0, 1 => v 2
  | 0, 2 => -v 1
  | 1, 0 => -v 2
  | 1, 2 => v 0
  | 2, 0 => v 1
  | 2, 1 => -v 0
  | _, _ => 0

def buildFormFn (A ax C : H → K) (S : Matrix H H K) (a b : Quadratic.I) : K :=
  let i := rowOf a
  let j := rowOf b
  match colOf a, colOf b with
  | false, false => skewOfFn A i j
  | false, true  => S i j - (1 / 2 : K) * skewOfFn ax i j
  | true,  false => -(S j i - (1 / 2 : K) * skewOfFn ax j i)
  | true,  true  => skewOfFn C i j

lemma buildForm_apply (A ax C : H → K) (S : Matrix H H K) (a b : Quadratic.I) :
    buildForm A ax C S a b = buildFormFn A ax C S a b := by
  fin_cases a <;> fin_cases b <;>
    simp [buildForm, buildFormFn, skewOfFn, rowOf, colOf, pack, Quadratic.join, skewOf]

lemma Smat_symm (Ω : Form K) (i j : H) : Smat Ω i j = Smat Ω j i := by
  simp only [Smat, add_comm]

lemma buildForm_of_skew [CharZero K] {Ω : Form K} (hs : skew Ω) :
    Ω = buildForm (extract false Ω).1 (axial (extract false Ω).2.1) (extract false Ω).2.2 (Smat Ω) := by
  funext a b
  rw [buildForm_apply]
  have hdiag (i : Quadratic.I) : Ω i i = 0 := by
    have h2 : (2 : K) * Ω i i = 0 := by linear_combination hs i i
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  fin_cases a <;> fin_cases b <;>
    simp only [buildFormFn, skewOfFn, rowOf, colOf, Smat, extract, index, axial, nxt, prv,
      fstCol, sndCol, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
      Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hdiag,
      show Ω 1 0 = -Ω 0 1 from hs 1 0, show Ω 2 0 = -Ω 0 2 from hs 2 0,
      show Ω 3 0 = -Ω 0 3 from hs 3 0, show Ω 4 0 = -Ω 0 4 from hs 4 0,
      show Ω 5 0 = -Ω 0 5 from hs 5 0, show Ω 2 1 = -Ω 1 2 from hs 2 1,
      show Ω 3 1 = -Ω 1 3 from hs 3 1, show Ω 4 1 = -Ω 1 4 from hs 4 1,
      show Ω 5 1 = -Ω 1 5 from hs 5 1, show Ω 3 2 = -Ω 2 3 from hs 3 2,
      show Ω 4 2 = -Ω 2 4 from hs 4 2, show Ω 5 2 = -Ω 2 5 from hs 5 2,
      show Ω 4 3 = -Ω 3 4 from hs 4 3, show Ω 5 3 = -Ω 3 5 from hs 5 3,
      show Ω 5 4 = -Ω 4 5 from hs 5 4] <;>
    ring

lemma eq_buildForm_of_Qmat_Smat [CharZero K] {Ω : Form K} (hs : skew Ω)
    {A ax C : H → K} {S : Matrix H H K}
    (hQ0 : ∀ i, Qmat Ω i 0 = A i) (hQ1 : ∀ i, Qmat Ω i 1 = ax i) (hQ2 : ∀ i, Qmat Ω i 2 = C i)
    (hS : Smat Ω = S) :
    Ω = buildForm A ax C S := by
  rw [buildForm_of_skew hs, hS]
  congr 1 <;> funext i
  · exact hQ0 i
  · exact hQ1 i
  · exact hQ2 i

end Definitions

/-! ### 1. Algebraic Closure Helpers and `GL₃(K) × GL₂(K)` Equivariance -/

section AlgClosedHelpers

variable {K : Type} [Field K] [IsAlgClosed K]

lemma exists_pow_eq {n : ℕ} (hn : 0 < n) (c : K) : ∃ x : K, x ^ n = c := by
  let p : K[X] := X ^ n - C c
  have hdeg : p.degree ≠ 0 := by
    have h1 : (X ^ n : K[X]).degree = (n : WithBot ℕ) := degree_X_pow n
    have h2 : (C c : K[X]).degree < (X ^ n : K[X]).degree := by
      rw [h1]
      exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr hn)
    rw [show p = X ^ n - C c from rfl, degree_sub_eq_left_of_degree_lt h2, h1]
    exact_mod_cast hn.ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p hdeg
  rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
  exact ⟨x, hx⟩

lemma exists_sq_eq (c : K) : ∃ x : K, x ^ 2 = c := exists_pow_eq (by decide) c

lemma exists_cubic_root {a b c d : K} (ha : a ≠ 0) :
    ∃ x : K, a * x ^ 3 + b * x ^ 2 + c * x + d = 0 := by
  let p : K[X] := C a * X ^ 3 + C b * X ^ 2 + C c * X + C d
  have hdeg : p.degree = 3 := by
    have h3 : (C a * X ^ 3 : K[X]).degree = 3 := by
      rw [degree_C_mul_X_pow 3 ha]; rfl
    have hlow : (C b * X ^ 2 + C c * X + C d : K[X]).degree < 3 := by
      have hb : (C b * X ^ 2 : K[X]).degree ≤ 2 :=
        (degree_mul_le _ _).trans (by rw [degree_X_pow]; exact add_le_of_nonpos_left degree_C_le)
      have hc : (C c * X : K[X]).degree ≤ 1 :=
        (degree_mul_le _ _).trans (by rw [degree_X]; exact add_le_of_nonpos_left degree_C_le)
      have hd : (C d : K[X]).degree ≤ 0 := degree_C_le
      have hbc : (C b * X ^ 2 + C c * X : K[X]).degree ≤ 2 :=
        (degree_add_le _ _).trans (max_le hb (hc.trans (by decide)))
      have hbcd : (C b * X ^ 2 + C c * X + C d : K[X]).degree ≤ 2 :=
        (degree_add_le _ _).trans (max_le hbc (hd.trans (by decide)))
      exact lt_of_le_of_lt hbcd (by decide)
    have hp : p = C a * X ^ 3 + (C b * X ^ 2 + C c * X + C d) := by ring
    rw [hp, degree_add_eq_left_of_degree_lt (by rw [h3]; exact hlow), h3]
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p (by rw [hdeg]; decide)
  rw [IsRoot] at hx
  simp only [p, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hx
  exact ⟨x, hx⟩

end AlgClosedHelpers

section Equivariance

variable {K : Type} [Field K]

lemma action_add (Ω : Form K) (k : Cut) (z₁ z₂ : Value K) :
    action Ω k (z₁ + z₂) = action Ω k z₁ + action Ω k z₂ := by
  funext u
  rcases u with ⟨i, _ | _⟩ <;> simp only [action, term, twist, Pi.add_apply, Bool.false_eq_true,
    ↓reduceIte] <;> ring

lemma action_smul (Ω : Form K) (k : Cut) (c : K) (z : Value K) :
    action Ω k (c • z) = c • action Ω k z := by
  funext u
  rcases u with ⟨i, _ | _⟩ <;> simp only [action, term, twist, Pi.smul_apply, smul_eq_mul,
    Bool.false_eq_true, ↓reduceIte] <;> ring

lemma action_zero (Ω : Form K) (k : Cut) : action Ω k (0 : Value K) = 0 := by
  simpa using action_smul Ω k 0 0

lemma iter_add (Ω : Form K) (z₁ z₂ : Value K) (w : List Cut) :
    iter Ω (z₁ + z₂) w = iter Ω z₁ w + iter Ω z₂ w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [iter, ih, action_add]

lemma iter_smul (Ω : Form K) (c : K) (z : Value K) (w : List Cut) :
    iter Ω (c • z) w = c • iter Ω z w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [iter, ih, action_smul]

lemma iter_zero (Ω : Form K) (w : List Cut) : iter Ω (0 : Value K) w = 0 := by
  simpa using iter_smul Ω 0 0 w

lemma iter_sum {ι : Type} (s : Finset ι) (Ω : Form K) (f : ι → Value K) (w : List Cut) :
    iter Ω (∑ i ∈ s, f i) w = ∑ i ∈ s, iter Ω (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iter_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, iter_add, ih, Finset.sum_insert ha]

lemma iter_append (Ω : Form K) (z : Value K) (w₁ w₂ : List Cut) :
    iter Ω z (w₁ ++ w₂) = iter Ω (iter Ω z w₂) w₁ := by
  induction w₁ with
  | nil => rfl
  | cons a w₁ ih => simp only [List.cons_append, iter, ih]

lemma observe_add (z₁ z₂ : Value K) (j : Cut) :
    observe (z₁ + z₂) j = observe z₁ j + observe z₂ j := by
  simp only [observe, Pi.add_apply]; ring

lemma observe_smul (c : K) (z : Value K) (j : Cut) :
    observe (c • z) j = c * observe z j := by
  simp only [observe, Pi.smul_apply, smul_eq_mul]; ring

lemma observe_sum {ι : Type} (s : Finset ι) (f : ι → Value K) (j : Cut) :
    observe (∑ i ∈ s, f i) j = ∑ i ∈ s, observe (f i) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [observe]
  | insert a s ha ih => rw [Finset.sum_insert ha, observe_add, ih, Finset.sum_insert ha]

lemma _root_.Gromov.Curved.Conormal.SymbolPair.Hidden.add {Ω : Form K} {z₁ z₂ : Value K}
    (h₁ : Hidden Ω z₁) (h₂ : Hidden Ω z₂) : Hidden Ω (z₁ + z₂) := fun w i => by
  rw [iter_add, observe_add, h₁ w i, h₂ w i, add_zero]

lemma _root_.Gromov.Curved.Conormal.SymbolPair.Hidden.smul {Ω : Form K} {z : Value K}
    (c : K) (h : Hidden Ω z) : Hidden Ω (c • z) := fun w i => by
  rw [iter_smul, observe_smul, h w i, mul_zero]

lemma _root_.Gromov.Curved.Conormal.SymbolPair.Hidden.sub {Ω : Form K} {z₁ z₂ : Value K}
    (h₁ : Hidden Ω z₁) (h₂ : Hidden Ω z₂) : Hidden Ω (z₁ - z₂) := by
  simpa [sub_eq_add_neg, neg_one_smul] using h₁.add (h₂.smul (-1))

lemma _root_.Gromov.Curved.Conormal.SymbolPair.Hidden.step {Ω : Form K} {z : Value K}
    (h : Hidden Ω z) (k : Cut) : Hidden Ω (action Ω k z) := fun w i => by
  have h1 := h (w ++ [k]) i
  rw [iter_append] at h1
  exact h1

/-! #### 1a. Compact 9-term `GL₃(K)` Action -/

def conjG (G : Matrix H H K) (Ω : Form K) : Form K :=
  fun a b => ∑ i : H, ∑ j : H, G (rowOf a) i * Ω (mkI i (colOf a)) (mkI j (colOf b)) * G (rowOf b) j

def actValG (G : Matrix H H K) (z : Value K) : Value K :=
  fun u => ∑ j : H, G (rowOf u.1) j * z (mkI j (colOf u.1), u.2)

def cutRows : Cut → H × H := ![(0, 1), (0, 2), (1, 2)]

def minorG (G : Matrix H H K) (k l : Cut) : K :=
  let (i₁, i₂) := cutRows k
  let (j₁, j₂) := cutRows l
  G i₁ j₁ * G i₂ j₂ - G i₁ j₂ * G i₂ j₁

lemma conjG_skew (G : Matrix H H K) {Ω : Form K} (hs : skew Ω) : skew (conjG G Ω) := by
  intro a b
  simp only [conjG]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs (mkI j (colOf a)) (mkI i (colOf b))]; ring

lemma observe_actValG (G : Matrix H H K) (z : Value K) (i : Cut) :
    observe (actValG G z) i = ∑ j : H, G i j * observe z j := by
  fin_cases i <;>
    simp only [observe, actValG, Fin.sum_univ_three, fstCol, sndCol, rowOf, colOf, mkI,
      Fin.isValue, Fin.reduceFinMk, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    ring

private lemma action_conjG_at [CharZero K] (G : Matrix H H K) {Ω : Form K} (hs : skew Ω)
    (k : Cut) (z : Value K) (a : Quadratic.I) (b : Bool) :
    action (conjG G Ω) k (actValG G z) (a, b) =
      (∑ l : Cut, minorG G k l • actValG G (action Ω l z)) (a, b) := by
  have hd (i : Quadratic.I) : Ω i i = 0 := by
    have h2 : (2 : K) * Ω i i = 0 := by linear_combination hs i i
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  fin_cases k <;> fin_cases a <;> cases b <;>
    simp only [action, term, twist, conjG, actValG, minorG, cutRows, left, right,
      rowOf, colOf, mkI, fstCol, sndCol, Fin.sum_univ_three,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte,
      Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hd,
      show Ω 1 0 = -Ω 0 1 from hs 1 0, show Ω 2 0 = -Ω 0 2 from hs 2 0,
      show Ω 3 0 = -Ω 0 3 from hs 3 0, show Ω 4 0 = -Ω 0 4 from hs 4 0,
      show Ω 5 0 = -Ω 0 5 from hs 5 0, show Ω 2 1 = -Ω 1 2 from hs 2 1,
      show Ω 3 1 = -Ω 1 3 from hs 3 1, show Ω 4 1 = -Ω 1 4 from hs 4 1,
      show Ω 5 1 = -Ω 1 5 from hs 5 1, show Ω 3 2 = -Ω 2 3 from hs 3 2,
      show Ω 4 2 = -Ω 2 4 from hs 4 2, show Ω 5 2 = -Ω 2 5 from hs 5 2,
      show Ω 4 3 = -Ω 3 4 from hs 4 3, show Ω 5 3 = -Ω 3 5 from hs 5 3,
      show Ω 5 4 = -Ω 4 5 from hs 5 4] <;>
    ring

lemma action_conjG [CharZero K] (G : Matrix H H K) {Ω : Form K} (hs : skew Ω)
    (k : Cut) (z : Value K) :
    action (conjG G Ω) k (actValG G z) =
      ∑ l : Cut, minorG G k l • actValG G (action Ω l z) :=
  funext fun ⟨a, b⟩ => action_conjG_at G hs k z a b

theorem hidden_conjG [CharZero K] (G : Matrix H H K) {Ω : Form K} (hs : skew Ω) {z : Value K}
    (hz : Hidden Ω z) : Hidden (conjG G Ω) (actValG G z) := by
  intro w
  induction w using List.reverseRecOn generalizing z with
  | nil =>
    intro i
    rw [iter, observe_actValG]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h0 : observe z j = 0 := hz [] j
    rw [h0, mul_zero]
  | append_singleton w k ih =>
    intro i
    rw [iter_append, iter, iter, action_conjG G hs, iter_sum, observe_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [iter_smul, observe_smul, ih (hz.step l) i, mul_zero]

lemma actValG_ne_zero {G : Matrix H H K} (hG : G.det ≠ 0) {z : Value K} (hz : z ≠ 0) :
    actValG G z ≠ 0 := by
  intro h0
  apply hz
  funext u
  rcases u with ⟨a, b⟩
  have hv (i : H) : ∑ j : H, G i j * z (mkI j (colOf a), b) = 0 := by
    have := congrFun h0 (mkI i (colOf a), b)
    fin_cases a <;> fin_cases i <;>
      simpa [actValG, mkI, rowOf, colOf, fstCol, sndCol] using this
  have hmul : G *ᵥ (fun j : H => z (mkI j (colOf a), b)) = 0 := funext hv
  have hzero : (fun j : H => z (mkI j (colOf a), b)) = 0 := by
    have h1 := congrArg (G.adjugate *ᵥ ·) hmul
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at h1
    funext j
    exact (mul_eq_zero.mp (congrFun h1 j)).resolve_left hG
  have := congrFun hzero (rowOf a)
  rwa [mkI_rowOf_colOf] at this

/-! #### 1b. Compact 4-term `GL₂(K)` Action -/

def Hentry (a b c d : K) (r s : Bool) : K :=
  match r, s with
  | false, false => a
  | false, true  => b
  | true,  false => c
  | true,  true  => d

def conjH (a b c d : K) (Ω : Form K) : Form K :=
  fun u v =>
    let ru := rowOf u; let rv := rowOf v
    let h0 := Hentry a b c d (colOf u) false; let h1 := Hentry a b c d (colOf u) true
    let k0 := Hentry a b c d (colOf v) false; let k1 := Hentry a b c d (colOf v) true
    h0 * k0 * Ω (fstCol ru) (fstCol rv) + h0 * k1 * Ω (fstCol ru) (sndCol rv) +
    h1 * k0 * Ω (sndCol ru) (fstCol rv) + h1 * k1 * Ω (sndCol ru) (sndCol rv)

def actValH (a b c d : K) (z : Value K) : Value K :=
  fun u =>
    let r := rowOf u.1
    let z00 := z (fstCol r, false)
    let z01 := z (fstCol r, true)
    let z10 := z (sndCol r, false)
    let z11 := z (sndCol r, true)
    match colOf u.1, u.2 with
    | false, false => a * (d * z00 - c * z01) + b * (d * z10 - c * z11)
    | false, true  => a * (-b * z00 + a * z01) + b * (-b * z10 + a * z11)
    | true,  false => c * (d * z00 - c * z01) + d * (d * z10 - c * z11)
    | true,  true  => c * (-b * z00 + a * z01) + d * (-b * z10 + a * z11)

def shiftH (a b c d : K) (Ω : Form K) (k : Cut) : K :=
  b * d * Ω (left k).2 (right k).1 - a * c * Ω (left k).1 (right k).2 -
    b * c * (Ω (left k).1 (left k).2 + Ω (right k).1 (right k).2)

lemma conjH_skew (a b c d : K) {Ω : Form K} (hs : skew Ω) : skew (conjH a b c d Ω) := by
  intro u v
  simp only [conjH]
  rw [hs (fstCol (rowOf v)) (fstCol (rowOf u)), hs (fstCol (rowOf v)) (sndCol (rowOf u)),
      hs (sndCol (rowOf v)) (fstCol (rowOf u)), hs (sndCol (rowOf v)) (sndCol (rowOf u))]
  ring

lemma observe_actValH (a b c d : K) (z : Value K) (i : Cut) :
    observe (actValH a b c d z) i = (a * d - b * c) * observe z i := by
  fin_cases i <;>
    simp only [observe, actValH, fstCol, sndCol, rowOf, colOf, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;>
    ring

private lemma action_conjH_at [CharZero K] (a b c d : K) {Ω : Form K} (hs : skew Ω)
    (k : Cut) (z : Value K) (i : Quadratic.I) (fl : Bool) :
    action (conjH a b c d Ω) k (actValH a b c d z) (i, fl) =
      ((a * d - b * c) • actValH a b c d (action Ω k z) +
        shiftH a b c d Ω k • actValH a b c d z) (i, fl) := by
  have hd (j : Quadratic.I) : Ω j j = 0 := by
    have h2 : (2 : K) * Ω j j = 0 := by linear_combination hs j j
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  fin_cases k <;> fin_cases i <;> cases fl <;>
    simp only [action, term, twist, conjH, Hentry, actValH, shiftH, left, right,
      rowOf, colOf, fstCol, sndCol, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Bool.false_eq_true, ↓reduceIte, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hd,
      show Ω 1 0 = -Ω 0 1 from hs 1 0, show Ω 2 0 = -Ω 0 2 from hs 2 0,
      show Ω 3 0 = -Ω 0 3 from hs 3 0, show Ω 4 0 = -Ω 0 4 from hs 4 0,
      show Ω 5 0 = -Ω 0 5 from hs 5 0, show Ω 2 1 = -Ω 1 2 from hs 2 1,
      show Ω 3 1 = -Ω 1 3 from hs 3 1, show Ω 4 1 = -Ω 1 4 from hs 4 1,
      show Ω 5 1 = -Ω 1 5 from hs 5 1, show Ω 3 2 = -Ω 2 3 from hs 3 2,
      show Ω 4 2 = -Ω 2 4 from hs 4 2, show Ω 5 2 = -Ω 2 5 from hs 5 2,
      show Ω 4 3 = -Ω 3 4 from hs 4 3, show Ω 5 3 = -Ω 3 5 from hs 5 3,
      show Ω 5 4 = -Ω 4 5 from hs 5 4] <;>
    ring

lemma action_conjH [CharZero K] (a b c d : K) {Ω : Form K} (hs : skew Ω)
    (k : Cut) (z : Value K) :
    action (conjH a b c d Ω) k (actValH a b c d z) =
      (a * d - b * c) • actValH a b c d (action Ω k z) +
        shiftH a b c d Ω k • actValH a b c d z :=
  funext fun ⟨i, fl⟩ => action_conjH_at a b c d hs k z i fl

theorem hidden_conjH [CharZero K] (a b c d : K) {Ω : Form K} (hs : skew Ω) {z : Value K}
    (hz : Hidden Ω z) : Hidden (conjH a b c d Ω) (actValH a b c d z) := by
  intro w
  induction w using List.reverseRecOn generalizing z with
  | nil =>
    intro i
    have h0 : observe z i = 0 := hz [] i
    rw [iter, observe_actValH, h0, mul_zero]
  | append_singleton w k ih =>
    intro i
    rw [iter_append, iter, iter, action_conjH a b c d hs, iter_add, iter_smul, iter_smul,
      observe_add, observe_smul, observe_smul, ih (hz.step k) i, ih hz i, mul_zero, mul_zero,
      add_zero]

lemma actValH_ne_zero {a b c d : K} (hdet : a * d - b * c ≠ 0) {z : Value K} (hz : z ≠ 0) :
    actValH a b c d z ≠ 0 := by
  intro h0
  apply hz
  funext u
  rcases u with ⟨i, fl⟩
  let r := rowOf i
  have h00 := congrFun h0 (fstCol r, false)
  have h01 := congrFun h0 (fstCol r, true)
  have h10 := congrFun h0 (sndCol r, false)
  have h11 := congrFun h0 (sndCol r, true)
  have hdet2 : (a * d - b * c) ^ 2 ≠ 0 := pow_ne_zero 2 hdet
  fin_cases i <;> cases fl <;>
    simp only [r, actValH, rowOf, colOf, fstCol, sndCol, Pi.zero_apply, Fin.isValue,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h00 h01 h10 h11 ⊢ <;>
    apply mul_left_cancel₀ hdet2 <;>
    first
    | linear_combination a * d * h00 + c * d * h01 - a * b * h10 - b * c * h11
    | linear_combination b * d * h00 + d ^ 2 * h01 - b ^ 2 * h10 - b * d * h11
    | linear_combination -a * c * h00 - c ^ 2 * h01 + a ^ 2 * h10 + a * c * h11
    | linear_combination -b * c * h00 - c * d * h01 + a * b * h10 + a * d * h11

/-! #### 1c. Transformation Laws for `(Qmat, Smat)` -/

def cofG (G : Matrix H H K) : Matrix H H K :=
  fun i j => G (nxt i) (nxt j) * G (prv i) (prv j) - G (nxt i) (prv j) * G (prv i) (nxt j)

def MH (a b c d : K) : Matrix H H K :=
  !![a ^ 2, -2 * a * c, c ^ 2;
     -a * b, a * d + b * c, -c * d;
     b ^ 2, -2 * b * d, d ^ 2]

lemma MH_det (a b c d : K) : (MH a b c d).det = (a * d - b * c) ^ 3 := by
  simp only [MH, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma MH_mul_J0 (a b c d : K) :
    (MH a b c d)ᵀ * J0 * MH a b c d = (a * d - b * c) ^ 2 • J0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_three, MH, J0, Fin.isValue, Fin.reduceFinMk, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;>
    ring

lemma cofG_mul_transpose (G : Matrix H H K) : cofG G * Gᵀ = G.det • (1 : Matrix H H K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cofG, nxt, prv, Matrix.mul_apply, Matrix.det_fin_three, Fin.sum_univ_three] <;>
    ring

lemma cofG_transpose_mul (G : Matrix H H K) : (cofG G)ᵀ * G = G.det • (1 : Matrix H H K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cofG, nxt, prv, Matrix.mul_apply, Matrix.det_fin_three, Fin.sum_univ_three] <;>
    ring

lemma Qmat_conjG [CharZero K] (G : Matrix H H K) {Ω : Form K} (hs : skew Ω) :
    Qmat (conjG G Ω) = cofG G * Qmat Ω := by
  have hd (i : Quadratic.I) : Ω i i = 0 := by
    have h2 : (2 : K) * Ω i i = 0 := by linear_combination hs i i
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [Qmat, conjG, cofG, extract, index, axial, nxt, prv, fstCol, sndCol,
      rowOf, colOf, mkI, Fin.sum_univ_three, Bool.false_eq_true, Bool.not_false,
      ↓reduceIte, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hd,
      show Ω 2 0 = -Ω 0 2 from hs 2 0, show Ω 4 0 = -Ω 0 4 from hs 4 0,
      show Ω 2 1 = -Ω 1 2 from hs 2 1, show Ω 3 1 = -Ω 1 3 from hs 3 1,
      show Ω 4 1 = -Ω 1 4 from hs 4 1, show Ω 5 1 = -Ω 1 5 from hs 5 1,
      show Ω 4 2 = -Ω 2 4 from hs 4 2, show Ω 4 3 = -Ω 3 4 from hs 4 3,
      show Ω 5 3 = -Ω 3 5 from hs 5 3] <;>
    ring

lemma Smat_conjG [CharZero K] (G : Matrix H H K) {Ω : Form K} (hs : skew Ω) :
    Smat (conjG G Ω) = G * Smat Ω * Gᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [Smat, conjG, extract, index, fstCol, sndCol, rowOf, colOf, mkI,
      Fin.sum_univ_three, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
      Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      show Ω 2 1 = -Ω 1 2 from hs 2 1, show Ω 4 1 = -Ω 1 4 from hs 4 1,
      show Ω 4 3 = -Ω 3 4 from hs 4 3] <;>
    ring

lemma Qmat_conjH [CharZero K] (a b c d : K) {Ω : Form K} (hs : skew Ω) :
    Qmat (conjH a b c d Ω) = Qmat Ω * MH a b c d := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [Qmat, conjH, Hentry, MH, extract, index, axial, nxt, prv, fstCol, sndCol,
      rowOf, colOf, Matrix.of_apply, Bool.false_eq_true, Bool.not_false,
      ↓reduceIte, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      show Ω 2 0 = -Ω 0 2 from hs 2 0, show Ω 3 0 = -Ω 0 3 from hs 3 0,
      show Ω 4 0 = -Ω 0 4 from hs 4 0, show Ω 5 0 = -Ω 0 5 from hs 5 0,
      show Ω 2 1 = -Ω 1 2 from hs 2 1, show Ω 3 1 = -Ω 1 3 from hs 3 1,
      show Ω 4 1 = -Ω 1 4 from hs 4 1, show Ω 5 1 = -Ω 1 5 from hs 5 1,
      show Ω 4 2 = -Ω 2 4 from hs 4 2, show Ω 5 2 = -Ω 2 5 from hs 5 2,
      show Ω 4 3 = -Ω 3 4 from hs 4 3, show Ω 5 3 = -Ω 3 5 from hs 5 3] <;>
    ring

lemma Smat_conjH [CharZero K] (a b c d : K) {Ω : Form K} (hs : skew Ω) :
    Smat (conjH a b c d Ω) = (a * d - b * c) • Smat Ω := by
  have hd (i : Quadratic.I) : Ω i i = 0 := by
    have h2 : (2 : K) * Ω i i = 0 := by linear_combination hs i i
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [Smat, conjH, Hentry, extract, index, fstCol, sndCol, rowOf, colOf,
      Bool.false_eq_true, Bool.not_false, ↓reduceIte,
      Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hd,
      show Ω 1 0 = -Ω 0 1 from hs 1 0, show Ω 2 0 = -Ω 0 2 from hs 2 0,
      show Ω 3 0 = -Ω 0 3 from hs 3 0, show Ω 4 0 = -Ω 0 4 from hs 4 0,
      show Ω 5 0 = -Ω 0 5 from hs 5 0, show Ω 2 1 = -Ω 1 2 from hs 2 1,
      show Ω 3 1 = -Ω 1 3 from hs 3 1, show Ω 4 1 = -Ω 1 4 from hs 4 1,
      show Ω 5 1 = -Ω 1 5 from hs 5 1, show Ω 3 2 = -Ω 2 3 from hs 3 2,
      show Ω 4 2 = -Ω 2 4 from hs 4 2, show Ω 5 2 = -Ω 2 5 from hs 5 2,
      show Ω 4 3 = -Ω 3 4 from hs 4 3, show Ω 5 3 = -Ω 3 5 from hs 5 3,
      show Ω 5 4 = -Ω 4 5 from hs 5 4] <;>
    ring

lemma Qmat_smul (s : K) (Ω : Form K) : Qmat (s • Ω) = s • Qmat Ω := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [Qmat, extract, index, axial, nxt, prv, fstCol, sndCol,
      Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
      Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    ring

lemma Smat_smul (s : K) (Ω : Form K) : Smat (s • Ω) = s • Smat Ω := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  simp only [Smat, extract, index, Pi.smul_apply, smul_eq_mul]
  ring

lemma skew_smul (s : K) {Ω : Form K} (hs : skew Ω) : skew (s • Ω) := fun i j => by
  simp only [Pi.smul_apply, smul_eq_mul, hs i j, mul_neg]

end Equivariance

/-! ### 2. Depth `≤ 3` Observers and `FREE9` Elimination Helpers -/

section Equations

variable {K : Type} [Field K]

lemma obs_eq {Ω : Form K} {z : Value K} (h : Hidden Ω z) (i : Cut) : observe z i = 0 := h [] i
lemma obs1_eq {Ω : Form K} {z : Value K} (h : Hidden Ω z) (a i : Cut) :
    observe (action Ω a z) i = 0 := h [a] i
/-- `obs2_eq h a b i`: apply `action Ω a` first, then `action Ω b`, then observe `i`. -/
lemma obs2_eq {Ω : Form K} {z : Value K} (h : Hidden Ω z) (a b i : Cut) :
    observe (action Ω b (action Ω a z)) i = 0 := h [b, a] i
/-- `obs3_eq h a b c i`: apply `action Ω a` first, then `b`, then `c`, then observe `i`. -/
lemma obs3_eq {Ω : Form K} {z : Value K} (h : Hidden Ω z) (a b c i : Cut) :
    observe (action Ω c (action Ω b (action Ω a z))) i = 0 := h [c, b, a] i

lemma obs_elim {Ω : Form K} {z : Value K} (h : Hidden Ω z) :
    z (1, true) = -z (0, false) ∧ z (3, true) = -z (2, false) ∧ z (5, true) = -z (4, false) := by
  have o0 : observe z 0 = 0 := h [] 0
  have o1 : observe z 1 = 0 := h [] 1
  have o2 : observe z 2 = 0 := h [] 2
  simp only [observe, fstCol, sndCol, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at o0 o1 o2
  exact ⟨by linear_combination o0, by linear_combination o1, by linear_combination o2⟩

lemma value_eq_zero_of_free9 {Ω : Form K} {z : Value K} (h : Hidden Ω z)
    (h0 : z (0, false) = 0) (h1 : z (0, true) = 0) (h2 : z (1, false) = 0)
    (h3 : z (2, false) = 0) (h4 : z (2, true) = 0) (h5 : z (3, false) = 0)
    (h6 : z (4, false) = 0) (h7 : z (4, true) = 0) (h8 : z (5, false) = 0) : z = 0 := by
  obtain ⟨h1t, h3t, h5t⟩ := obs_elim h
  rw [h0, neg_zero] at h1t
  rw [h3, neg_zero] at h3t
  rw [h6, neg_zero] at h5t
  funext u
  rcases u with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    simp only [Fin.isValue, Fin.reduceFinMk, Pi.zero_apply,
      h0, h1, h2, h3, h4, h5, h6, h7, h8, h1t, h3t, h5t]

end Equations

end Gromov.CurvedNonlinear.SymbolPairClass
end
