module

public import gromov.local_decomp.conf_cov

@[expose] public section

/-!
Infrastructure for the `n ≥ 3, q = s_n` conformal seed theorem (`conf_seed.lean`):
1. `evalRow` bridge between symbolic differential rows (`F`, `confG`, `normalRow`)
   and smooth partial derivatives (`adjF`, `adjG`, `adjH`), plus monomial Taylor
   realizations `polyOfJet` and `polyOfE`.
2. Nonempty open-set vanishing lemma `mvPoly_eq_zero_of_open` for real `MvPolynomial`.
3. Nonlinear rank-maximization tangent lemma (`nonlinear_maximal`, `nonlinear_tangent`).
4. Homogeneous PDE solvers in Taylor coefficients:
   - Exact 3-cycle + star right inverse (`cycleStar_solve`) for `n ≥ 3`.
   - Lexicographic surjectivity of any nonzero constant-coefficient 2nd-order symbol
     (`sigma_surj`).
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Matrix
open Filter Metric Set Topology Gromov Gromov.Jets Gromov.Universal Gromov.Targets
  Gromov.LocalDecomp.Conf Gromov.LocalDecomp.ConfCov MvPolynomial Matrix

namespace Gromov.LocalDecomp.ConfSeed

-- ============================================================================
-- Section 1: Cofactor Normal Rows, `evalRow` Bridge & Monomial Realizations
-- ============================================================================

/-- Cofactor `(-1)^(k + n) * det(U_{I ∘ k.succAbove})` in `RingX n q`. -/
def cof {n q : ℕ} (I : Fin (n + 1) → Fin q) (k : Fin (n + 1)) : RingX n q :=
  (-1 : RingX n q) ^ (k.val + n) *
    (Matrix.of fun (a b : Fin n) => U (I (k.succAbove a)) b).det

lemma cof_mem {n q : ℕ} (I : Fin (n + 1) → Fin q) (k : Fin (n + 1)) :
    cof I k ∈ coeffs n q 1 := by
  unfold cof
  refine mul_mem (pow_mem (neg_mem (one_mem _)) _) ?_
  apply determinant_mem (coeffs n q 1).toSubring
  intro a b
  exact first_mem (k := 0) (I (k.succAbove a)) b

/-- Determinant expansion along the last column `Fin.last n`. -/
lemma det_last_col {R : Type*} [CommRing R] {n : ℕ}
    (B : Fin (n + 1) → Fin n → R) (v : Fin (n + 1) → R) :
    (Matrix.of fun (k l : Fin (n + 1)) => Fin.lastCases (v k) (B k) l).det =
      ∑ k : Fin (n + 1), (-1 : R) ^ (k.val + n) *
        (Matrix.of fun (a b : Fin n) => B (k.succAbove a) b).det * v k := by
  rw [← Matrix.det_transpose, Matrix.det_succ_row _ (Fin.last n)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : (Matrix.of fun (k l : Fin (n + 1)) => Fin.lastCases (v k) (B k) l)ᵀ (Fin.last n) k = v k := by
    simp
  have hsub : ((Matrix.of fun (k l : Fin (n + 1)) => Fin.lastCases (v k) (B k) l)ᵀ.submatrix
      (Fin.last n).succAbove k.succAbove) =
      (Matrix.of fun (a b : Fin n) => B (k.succAbove a) b)ᵀ := by
    ext b a; simp [Function.swap, Fin.succAbove_last]
  rw [h1, hsub, Matrix.det_transpose]
  have hexp : (Fin.last n : Fin (n + 1)).val + k.val = k.val + n := by
    simp [add_comm]
  rw [hexp]
  ring

lemma cof_annihilates_U {n q : ℕ} (I : Fin (n + 1) → Fin q) (j : Fin n) :
    ∑ k : Fin (n + 1), cof I k * U (I k) j = 0 := by
  have h := det_last_col (R := RingX n q) (fun k b => U (I k) b) (fun k => U (I k) j)
  unfold cof
  rw [← h]
  apply Matrix.det_zero_of_column_eq (i := j.castSucc) (j := Fin.last n)
    (Fin.castSucc_ne_last j)
  intro k
  simp

/-- Normal row `normalRow I = ∑ k, cof I k • hessian (I k) = ∑ k, cof I k • F (I k)`. -/
def normalRow {n q : ℕ} (I : Fin (n + 1) → Fin q) : Row n q :=
  ∑ k : Fin (n + 1), cof I k • hessian (rationalTotal q) U Sym2.mk (weighted q) (I k)

lemma normalRow_eq_sum_F {n q : ℕ} (I : Fin (n + 1) → Fin q) :
    normalRow I = ∑ k : Fin (n + 1), cof I k • F n q (I k) := by
  have hzero : (∑ k : Fin (n + 1), cof I k •
      ∑ i : Fin n, ∑ j : Fin n, U (I k) j • next q i (weighted q (Sym2.mk i j))) = 0 := by
    simp only [Finset.smul_sum, ← mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_smul, cof_annihilates_U I j, zero_smul]
  have heq : ∑ k : Fin (n + 1), cof I k • F n q (I k) =
      normalRow I + ∑ k : Fin (n + 1), cof I k •
        ∑ i : Fin n, ∑ j : Fin n, U (I k) j • next q i (weighted q (Sym2.mk i j)) := by
    unfold normalRow
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [F_div (I k), divergence_expansion (rationalTotal q) (next q) (next_product q), smul_add]
  rw [heq, hzero, add_zero]

lemma normalRow_mem {n q : ℕ} (I : Fin (n + 1) → Fin q) :
    normalRow I ∈ confEquations n q := by
  rw [normalRow_eq_sum_F]
  exact (confEquations n q).sum_mem fun k _ =>
    (confEquations n q).smul_mem _ (confWord_F_mem n q (I k) [])

/-- `Row` coefficient/slot degree bound: every nonzero slot `(s, b)` has `deg b ≤ d_e`
and every coefficient lies in `coeffs n q d_x`. -/
def RowBounded {n q : ℕ} (d_x d_e : ℕ) (w : Row n q) : Prop :=
  (∀ t, w t ∈ coeffs n q d_x) ∧ ∀ t, w t ≠ 0 → deg t.2 ≤ d_e

lemma rowBounded_mono {n q d_x₁ d_x₂ d_e₁ d_e₂ : ℕ} (hx : d_x₁ ≤ d_x₂) (he : d_e₁ ≤ d_e₂)
    {w : Row n q} (hw : RowBounded d_x₁ d_e₁ w) : RowBounded d_x₂ d_e₂ w :=
  ⟨fun t => coeff_mono hx (hw.1 t), fun t ht => (hw.2 t ht).trans he⟩

lemma rowBounded_add {n q d_x d_e : ℕ} {v w : Row n q}
    (hv : RowBounded d_x d_e v) (hw : RowBounded d_x d_e w) : RowBounded d_x d_e (v + w) := by
  refine ⟨fun t => add_mem (hv.1 t) (hw.1 t), fun t ht => ?_⟩
  by_cases h1 : v t = 0
  · rw [add_apply, h1, zero_add] at ht; exact hw.2 t ht
  · exact hv.2 t h1

lemma rowBounded_smul {n q d_x d_e : ℕ} {c : RingX n q} (hc : c ∈ coeffs n q d_x)
    {w : Row n q} (hw : RowBounded d_x d_e w) : RowBounded d_x d_e (c • w) := by
  refine ⟨fun t => mul_mem hc (hw.1 t), fun t ht => ?_⟩
  rw [smul_apply, smul_eq_mul] at ht
  exact hw.2 t (right_ne_zero_of_mul ht)

lemma rowBounded_sum {n q d_x d_e : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Row n q)
    (hf : ∀ k ∈ s, RowBounded d_x d_e (f k)) : RowBounded d_x d_e (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => zero_mem _, fun _ h => (h rfl).elim⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact rowBounded_add (hf a (Finset.mem_insert_self a s))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

lemma rowBounded_single {n q d_x d_e : ℕ} {t : Slot n} {c : RingX n q}
    (hc : c ∈ coeffs n q d_x) (ht : deg t.2 ≤ d_e) :
    RowBounded d_x d_e (Finsupp.single t c) := by
  classical
  refine ⟨fun s => ?_, fun s hs => ?_⟩
  · by_cases h : s = t
    · subst h; simpa using hc
    · rw [Finsupp.single_apply, ite_eq_right h]; exact zero_mem _
  · by_cases h : s = t
    · subst h; exact ht
    · rw [Finsupp.single_apply, ite_eq_right h] at hs; exact (hs rfl).elim

lemma rowBounded_next {n q d_x d_e : ℕ} (i : Fin n) {w : Row n q}
    (hw : RowBounded d_x d_e w) : RowBounded (d_x + 1) (d_e + 1) (next q i w) := by
  classical
  have heq : w = ∑ t ∈ w.support, Finsupp.single t (w t) := (Finsupp.sum_single w).symm
  rw [heq, map_sum]
  refine rowBounded_sum w.support _ fun t ht => ?_
  rw [next_single]
  have hwt : w t ≠ 0 := Finsupp.mem_support_iff.mp ht
  refine rowBounded_add
    (rowBounded_single (deriv_raises i (hw.1 t)) ((hw.2 t hwt).trans (Nat.le_succ _)))
    (rowBounded_single (coeff_mono (Nat.le_succ _) (hw.1 t)) ?_)
  simp only [inc, deg_step]
  exact Nat.add_le_add_right (hw.2 t hwt) 1

lemma rowBounded_wordD {n q d_x d_e : ℕ} (l : List (Fin n)) {w : Row n q}
    (hw : RowBounded d_x d_e w) : RowBounded (d_x + l.length) (d_e + l.length) (wordD q l w) := by
  induction l generalizing d_x d_e w with
  | nil => simpa [wordD] using hw
  | cons i l ih =>
    have h1 := ih (rowBounded_next i hw)
    simpa [wordD, List.length_cons, Nat.add_assoc, Nat.add_comm 1 l.length] using h1

lemma rowBounded_weighted {n q : ℕ} (s : SymSlot n) : RowBounded 0 0 (weighted q s) := by
  unfold weighted
  split_ifs
  · exact rowBounded_add (rowBounded_single (one_mem _) (by simp [deg]))
      (rowBounded_single (one_mem _) (by simp [deg]))
  · exact rowBounded_single (one_mem _) (by simp [deg])

lemma rowBounded_F {n q : ℕ} (r : Fin q) : RowBounded 2 1 (F n q r) := by
  rw [F_div r]
  unfold div flux
  refine rowBounded_sum Finset.univ _ fun i _ => ?_
  rw [map_sum]
  refine rowBounded_sum Finset.univ _ fun j _ => ?_
  have h1 : RowBounded 1 0 (U r j • weighted q (Sym2.mk i j)) :=
    rowBounded_smul (first_mem (k := 0) r j) (rowBounded_mono (Nat.zero_le 1) le_rfl (rowBounded_weighted _))
  exact rowBounded_next i h1

lemma rowBounded_confG {n q : ℕ} : RowBounded 1 0 (confG n q) := by
  unfold confG
  refine rowBounded_sum Finset.univ _ fun i _ => rowBounded_sum Finset.univ _ fun j _ => ?_
  refine rowBounded_smul ((coeffs n q 1).sum_mem fun r _ =>
    mul_mem (first_mem (k := 0) r i) (first_mem (k := 0) r j))
    (rowBounded_mono (Nat.zero_le 1) le_rfl (rowBounded_weighted _))

lemma rowBounded_normalRow {n q : ℕ} (I : Fin (n + 1) → Fin q) : RowBounded 2 0 (normalRow I) := by
  unfold normalRow hessian
  refine rowBounded_sum Finset.univ _ fun k _ => rowBounded_smul (coeff_mono (by omega) (cof_mem I k)) ?_
  refine rowBounded_sum Finset.univ _ fun i _ => rowBounded_sum Finset.univ _ fun j _ => ?_
  refine rowBounded_smul (deriv_raises i (first_mem (k := 0) (I k) j))
    (rowBounded_mono (Nat.zero_le 2) le_rfl (rowBounded_weighted _))

lemma word_exists_length {n : ℕ} (a : MI n) : (word_exists a).choose.length = deg a := by
  have h1 : ∀ l : List (Fin n), l.length = ∑ i : Fin n, l.count i := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.length_cons, ih]
      have hcnt (i : Fin n) : (j :: l).count i = l.count i + if i = j then 1 else 0 := by
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      simp [hcnt, Finset.sum_add_distrib]
  rw [h1]
  unfold deg
  refine Finset.sum_congr rfl fun i _ => (word_exists a).choose_spec i

/-- Two jets agreeing on `1 ≤ deg ≤ d_x` evaluate every `f ∈ coeffs n q d_x` identically. -/
lemma atJet_congr_of_coeffs {n q d_x : ℕ} {Z₁ Z₂ : Jet n (Fin q) ℝ}
    (hZ : ∀ r a, a ≠ 0 → deg a ≤ d_x → Z₁ r a = Z₂ r a)
    {f : RingX n q} (hf : f ∈ coeffs n q d_x) :
    atJet Z₁ f = atJet Z₂ f := by
  unfold Universal.coeffs at hf
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨r, a⟩, ⟨ha0, had⟩, rfl⟩ := hz
    simp only [atJet, MvPolynomial.eval_X]
    exact hZ r a ha0 had
  | algebraMap r => simp [atJet]
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [hx, hy]

/-- Two pairs `(Z, u)` agreeing on `1 ≤ deg ≤ d_x` and `deg ≤ d_e` evaluate every
`RowBounded d_x d_e` row identically. -/
lemma eval_rowBounded_congr {n q d_x d_e : ℕ} {Z₁ Z₂ : Jet n (Fin q) ℝ} {u₁ u₂ : Slot n → ℝ}
    (hZ : ∀ r a, a ≠ 0 → deg a ≤ d_x → Z₁ r a = Z₂ r a)
    (hu : ∀ s a, deg a ≤ d_e → u₁ (s, a) = u₂ (s, a))
    {w : Row n q} (hw : RowBounded d_x d_e w) :
    atJet Z₁ (test q u₁ w) = atJet Z₂ (test q u₂ w) := by
  classical
  have h1 (Z : Jet n (Fin q) ℝ) (u : Slot n → ℝ) :
      atJet Z (test q u w) = ∑ t ∈ w.support, atJet Z (w t) * u t := by
    rw [test, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [atJet, smul_eq_mul, mul_comm]
  rw [h1 Z₁ u₁, h1 Z₂ u₂]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hwt : w t ≠ 0 := Finsupp.mem_support_iff.mp ht
  rw [atJet_congr_of_coeffs hZ (hw.1 t), hu t.1 t.2 (hw.2 t hwt)]

/-- Jet of a smooth map `P : R n → R q` at `x`. -/
def jetAt {n q : ℕ} (P : R n → R q) (x : R n) : Jet n (Fin q) ℝ :=
  fun r a => iterPartD a (fun y => P y r) x

/-- Derivative-jet of a smooth symmetric density `e : R n → SymSlot n → ℝ` at `x`. -/
def slotAt {n : ℕ} (e : R n → SymSlot n → ℝ) (x : R n) : Slot n → ℝ :=
  fun t => iterPartD t.2 (fun y => e y t.1) x

/-- Pointwise evaluation of a symbolic row `w : Row n q` on smooth `(P, e)` at `x`. -/
def evalRow {n q : ℕ} (P : R n → R q) (e : R n → SymSlot n → ℝ) (w : Row n q) (x : R n) : ℝ :=
  atJet (jetAt P x) (test q (slotAt e x) w)

/-- Symmetric matrix `M_e(x)_{i j} = (if i = j then 2 else 1) * e x (Sym2.mk i j)`. -/
def matOfE {n : ℕ} (e : R n → SymSlot n → ℝ) (x : R n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if i = j then 2 else 1) * e x (Sym2.mk i j)

lemma matOfE_symm {n : ℕ} (e : R n → SymSlot n → ℝ) (x : R n) : (matOfE e x)ᵀ = matOfE e x := by
  ext i j
  simp only [Matrix.transpose_apply, matOfE, Matrix.of_apply, Sym2.eq_swap, eq_comm]

lemma smoothNear_matOfE {n : ℕ} {e : R n → SymSlot n → ℝ} {x : R n}
    (he : ∀ s, SmoothNear (fun y => e y s) x) (i j : Fin n) :
    SmoothNear (fun y => matOfE e y i j) x :=
  (smoothNear_const _ x).mul (he (Sym2.mk i j))

lemma smoothNear_atJet_eval {n q : ℕ} {P : R n → R q} {x : R n}
    (hP : SmoothNear P x) (f : RingX n q) :
    SmoothNear (fun y => atJet (jetAt P y) f) x ∧
    ∀ i : Fin n, partD i (fun y => atJet (jetAt P y) f) x = atJet (jetAt P x) (total q i f) := by
  induction f using MvPolynomial.induction_on generalizing x with
  | C c =>
    refine ⟨by simpa [atJet] using smoothNear_const c x, fun i => ?_⟩
    simp [atJet, partD_const]
  | add f g ihf ihg =>
    obtain ⟨hf_sm, hf_d⟩ := ihf hP
    obtain ⟨hg_sm, hg_d⟩ := ihg hP
    refine ⟨by simpa only [map_add] using hf_sm.add hg_sm, fun i => ?_⟩
    simp only [map_add]
    rw [partD_add (hf_sm.at.differentiableAt (by simp)) (hg_sm.at.differentiableAt (by simp)) i,
      hf_d i, hg_d i]
  | mul_X f t ihf =>
    obtain ⟨r, a⟩ := t
    obtain ⟨hf_sm, hf_d⟩ := ihf hP
    have hX_sm : SmoothNear (fun y => iterPartD a (fun z => P z r) y) x :=
      smoothNear_foldr_partD (hP.pi_coord r) _
    have heq : (fun y => atJet (jetAt P y) (f * X (r, a))) =
        fun y => atJet (jetAt P y) f * iterPartD a (fun z => P z r) y := by
      funext y; simp [atJet, jetAt]
    refine ⟨by rw [heq]; exact hf_sm.mul hX_sm, fun i => ?_⟩
    rw [heq, partD_mul (hf_sm.at.differentiableAt (by simp)) (hX_sm.at.differentiableAt (by simp)) i,
      hf_d i, ← iterPartD_step_outer (hP.pi_coord r) a i]
    simp [Derivation.leibniz, atJet, jetAt, total_X, smul_eq_mul, add_comm, mul_comm]

lemma smoothNear_evalRow {n q : ℕ} {P : R n → R q} {e : R n → SymSlot n → ℝ} {x : R n}
    (hP : SmoothNear P x) (he : ∀ s, SmoothNear (fun y => e y s) x) (w : Row n q) :
    SmoothNear (evalRow P e w) x ∧
    ∀ i : Fin n, partD i (evalRow P e w) x = evalRow P e (next q i w) x := by
  induction w using Finsupp.induction_linear generalizing x with
  | zero =>
    have h0 : evalRow P e 0 = fun _ => 0 := by funext y; simp [evalRow]
    rw [h0]
    exact ⟨smoothNear_const 0 x, fun i => by simp [evalRow, partD_const]⟩
  | add u v ihu ihv =>
    obtain ⟨hu_sm, hu_d⟩ := ihu hP he
    obtain ⟨hv_sm, hv_d⟩ := ihv hP he
    have heq : evalRow P e (u + v) = fun y => evalRow P e u y + evalRow P e v y := by
      funext y; simp [evalRow]
    refine ⟨by rw [heq]; exact hu_sm.add hv_sm, fun i => ?_⟩
    rw [heq, partD_add (hu_sm.at.differentiableAt (by simp)) (hv_sm.at.differentiableAt (by simp)) i,
      hu_d i, hv_d i]
    simp [evalRow]
  | single t f =>
    obtain ⟨s, a⟩ := t
    obtain ⟨hf_sm, hf_d⟩ := smoothNear_atJet_eval hP f
    have he_sm : SmoothNear (fun y => iterPartD a (fun z => e z s) y) x :=
      smoothNear_foldr_partD (he s) _
    have heq : evalRow P e (Finsupp.single (s, a) f) =
        fun y => atJet (jetAt P y) f * iterPartD a (fun z => e z s) y := by
      funext y
      simp [evalRow, test_single, atJet, slotAt]
    refine ⟨by rw [heq]; exact hf_sm.mul he_sm, fun i => ?_⟩
    rw [heq, partD_mul (hf_sm.at.differentiableAt (by simp)) (he_sm.at.differentiableAt (by simp)) i,
      hf_d i, ← iterPartD_step_outer (he s) a i, next_single]
    simp [evalRow, test_single, atJet, slotAt, inc]

lemma evalRow_wordD {n q : ℕ} {P : R n → R q} {e : R n → SymSlot n → ℝ} {x : R n}
    (hP : SmoothNear P x) (he : ∀ s, SmoothNear (fun y => e y s) x)
    (l : List (Fin n)) (w : Row n q) :
    evalRow P e (wordD q l w) x = l.foldr partD (evalRow P e w) x := by
  induction l generalizing w x with
  | nil => rfl
  | cons i l ih =>
    have hperm : (i :: l).Perm (l ++ [i]) := List.perm_append_singleton i l |>.symm
    rw [foldr_partD_perm (smoothNear_evalRow hP he w).1 hperm, List.foldr_append]
    change evalRow P e (wordD q l (next q i w)) x = l.foldr partD (partD i (evalRow P e w)) x
    rw [ih hP he (next q i w)]
    have hev : evalRow P e (next q i w) =ᶠ[𝓝 x] partD i (evalRow P e w) := by
      have hall : ∀ᶠ y in 𝓝 x, ∀ s : SymSlot n, SmoothNear (fun z => e z s) y := by
        rw [Filter.eventually_all]; intro s; exact (he s).eventually
      filter_upwards [hP.eventually, hall] with y hyP hye
      exact ((smoothNear_evalRow hyP hye w).2 i).symm
    have hfold : ∀ (m : List (Fin n)) (f g : R n → ℝ) (y : R n),
        f =ᶠ[𝓝 y] g → m.foldr partD f y = m.foldr partD g y := by
      intro m
      induction m with
      | nil => intro f g y h; exact h.self_of_nhds
      | cons j m ihm =>
        intro f g y h
        exact partD_congr_of_ev (h.eventually_nhds.mono fun _ hz => ihm _ _ _ hz) j
    exact hfold l _ _ x hev

lemma evalRow_word_iterPartD {n q : ℕ} {P : R n → R q} {e : R n → SymSlot n → ℝ} {x : R n}
    (hP : SmoothNear P x) (he : ∀ s, SmoothNear (fun y => e y s) x)
    (a : MI n) (w : Row n q) :
    evalRow P e (wordD q (word_exists a).choose w) x = iterPartD a (evalRow P e w) x :=
  evalRow_wordD hP he (word_exists a).choose w

lemma evalRow_weighted {n q : ℕ} (P : R n → R q) (e : R n → SymSlot n → ℝ) (x : R n) (i j : Fin n) :
    evalRow P e (weighted q (Sym2.mk i j)) x = matOfE e x i j := by
  unfold evalRow
  rw [weighted_mk]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, map_add, valueRow, test_single, one_mul, atJet, MvPolynomial.eval_C,
      slotAt, iterPartD_zero, matOfE, Matrix.of_apply]
    ring
  · simp only [h, ↓reduceIte, valueRow, test_single, one_mul, atJet, MvPolynomial.eval_C,
      slotAt, iterPartD_zero, matOfE, Matrix.of_apply]

lemma evalRow_F {n q : ℕ} {P : R n → R q} {e : R n → SymSlot n → ℝ} {x : R n}
    (hP : SmoothNear P x) (he : ∀ s, SmoothNear (fun y => e y s) x) (r : Fin q) :
    evalRow P e (F n q r) x = adjF P (matOfE e) r x := by
  rw [F_div r]
  unfold div flux adjF
  simp only [evalRow, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change evalRow P e (next q i (U r j • weighted q (Sym2.mk i j))) x = _
  rw [← (smoothNear_evalRow hP he (U r j • weighted q (Sym2.mk i j))).2 i]
  have hev : evalRow P e (U r j • weighted q (Sym2.mk i j)) =ᶠ[𝓝 x]
      fun y => matOfE e y i j * partD j (fun z => P z r) y := by
    filter_upwards [hP.eventually] with y hyP
    have hU : atJet (jetAt P y) (U r j) = partD j (fun z => P z r) y := by
      simp only [U, atJet, MvPolynomial.eval_X, jetAt]
      have h0 := iterPartD_step (hyP.pi_coord r) 0 j
      simpa [iterPartD_zero] using h0
    unfold evalRow
    rw [map_smul, smul_eq_mul, map_mul, hU]
    exact (congrArg (partD j (fun z => P z r) y * ·) (evalRow_weighted P e y i j)).trans (mul_comm _ _)
  exact partD_congr_of_ev hev i

lemma evalRow_confG {n q : ℕ} {P : R n → R q} {e : R n → SymSlot n → ℝ} {x : R n}
    (hP : SmoothNear P x) :
    evalRow P e (confG n q) x = adjG P (matOfE e) x := by
  unfold confG adjG
  simp only [evalRow, map_sum, map_smul, smul_eq_mul, map_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hU (r : Fin q) (k : Fin n) : atJet (jetAt P x) (U r k) = partD k (fun z => P z r) x := by
    simp only [U, atJet, MvPolynomial.eval_X, jetAt]
    have h0 := iterPartD_step (hP.pi_coord r) 0 k
    simpa [iterPartD_zero] using h0
  simp only [hU]
  exact congrArg (_ * ·) (evalRow_weighted P e x i j)

lemma evalRow_normalRow {n q : ℕ} {P : R n → R q} {e : R n → SymSlot n → ℝ} {x : R n}
    (hP : SmoothNear P x) (he : ∀ s, SmoothNear (fun y => e y s) x)
    (I : Fin (n + 1) → Fin q) :
    evalRow P e (normalRow I) x = adjH P (matOfE e) I x := by
  rw [normalRow_eq_sum_F]
  unfold evalRow adjH
  rw [det_last_col (fun k j => partD j (fun z => P z (I k)) x) (fun k => adjF P (matOfE e) (I k) x)]
  simp only [map_sum, map_smul, smul_eq_mul, map_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hF : atJet (jetAt P x) (test q (slotAt e x) (F n q (I k))) = adjF P (matOfE e) (I k) x :=
    evalRow_F hP he (I k)
  rw [hF]
  congr 1
  unfold cof
  rw [map_mul, map_pow, map_neg, map_one]
  congr 1
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, U, atJet,
    MvPolynomial.eval_X, jetAt]
  have h0 := iterPartD_step (hP.pi_coord (I (k.succAbove a))) 0 b
  simpa [iterPartD_zero] using h0

-- ============================================================================
-- Section 2: Monomial Realizations `polyOfJet` and `polyOfE`
-- ============================================================================

/-- Monomial function `x ↦ ∏ i, (x i) ^ (b i)` on `ℝⁿ`. -/
def monoFn {n : ℕ} (b : MI n) (x : R n) : ℝ :=
  ∏ i : Fin n, (x i) ^ (b i)

lemma smoothNear_monoFn {n : ℕ} (b : MI n) (x : R n) : SmoothNear (monoFn b) x :=
  Filter.Eventually.of_forall fun _ =>
    contDiffAt_finset_prod Finset.univ _ fun i _ =>
      ((contDiffAt_pi.mp contDiffAt_id) i).pow (b i)

lemma partD_monoFn {n : ℕ} (b : MI n) (k : Fin n) (x : R n) :
    partD k (monoFn b) x =
      if b k = 0 then 0 else (b k : ℝ) * monoFn (fun i => if i = k then b k - 1 else b i) x := by
  unfold monoFn
  rw [partD_finset_prod Finset.univ (fun i y => (y i) ^ (b i))
    (fun i _ => (((contDiffAt_pi.mp (contDiffAt_id (n := ∞))) i).pow (b i)).differentiableAt (by simp)) k]
  have hterm (i : Fin n) :
      partD k (fun y : R n => (y i) ^ (b i)) x =
        if i = k then (b k : ℝ) * (x k) ^ (b k - 1) else 0 := by
    have hproj : HasFDerivAt (fun y : R n => y i) (ContinuousLinearMap.proj (R := ℝ) i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
    have hpow := ((hasDerivAt_pow (b i) (x i)).comp_hasFDerivAt x hproj).fderiv
    change fderiv ℝ ((fun t : ℝ => t ^ (b i)) ∘ fun y : R n => y i) x (basisVector k) = _
    rw [hpow]
    simp only [basisVector]
    by_cases h : i = k
    · subst h; simp
    · simp [h]
  simp_rw [hterm]
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte]
    split_ifs with h0
    · simp [h0]
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [↓reduceIte]
      have hrest : (∏ i ∈ Finset.univ.erase k, (x i) ^ (if i = k then b k - 1 else b i)) =
          ∏ i ∈ Finset.univ.erase k, (x i) ^ (b i) :=
        Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
      rw [hrest]; ring
  · intro i _ hik; simp [hik]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma iterPartD_monoFn_zero {n : ℕ} (a b : MI n) :
    iterPartD a (monoFn b) 0 =
      if a = b then ∏ i : Fin n, ((b i).factorial : ℝ) else 0 := by
  induction a using mi_induction generalizing b with
  | base =>
    rw [iterPartD_zero]
    by_cases hb : b = 0
    · subst hb; simp [monoFn]
    · have hne : (0 : MI n) ≠ b := Ne.symm hb
      simp only [hne, ↓reduceIte, monoFn]
      obtain ⟨i, hi⟩ : ∃ i : Fin n, b i ≠ 0 := by
        by_contra! h; exact hb (funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
  | step a k ih =>
    rw [iterPartD_step (smoothNear_monoFn b 0)]
    by_cases hbk : b k = 0
    · have hzero : partD k (monoFn b) =ᶠ[𝓝 0] fun _ => 0 :=
        Filter.Eventually.of_forall fun y => by simp [partD_monoFn, hbk]
      rw [iterPartD_congr_of_ev hzero]
      have hne : a + unitMI k ≠ b := fun h => by
        have := congrFun h k; simp [unitMI, hbk] at this
      simp only [hne, ↓reduceIte]
      have hz : ∀ c : MI n, iterPartD c (fun _ : R n => (0 : ℝ)) 0 = 0 := by
        intro c
        induction c using mi_induction with
        | base => simp [iterPartD_zero]
        | step c j ihc =>
          rw [iterPartD_step (smoothNear_const 0 0)]
          have h1 : partD j (fun _ : R n => (0 : ℝ)) =ᶠ[𝓝 0] fun _ => 0 :=
            Filter.Eventually.of_forall fun _ => partD_const 0 j _
          rwa [iterPartD_congr_of_ev h1]
      exact hz a
    · let b' : MI n := fun i => if i = k then b k - 1 else b i
      have hfn : partD k (monoFn b) =ᶠ[𝓝 0] fun y => (b k : ℝ) * monoFn b' y :=
        Filter.Eventually.of_forall fun y => by simp [partD_monoFn, hbk, b']
      rw [iterPartD_congr_of_ev hfn, iterPartD_const_mul _ (smoothNear_monoFn b' 0), ih b']
      have heq_iff : a = b' ↔ a + unitMI k = b := by
        constructor
        · intro h; subst h; funext i
          by_cases hik : i = k
          · subst hik; simp [b', unitMI]; omega
          · simp [b', unitMI, hik]
        · intro h; funext i
          have hi := congrFun h i
          by_cases hik : i = k
          · subst hik; simp [b', unitMI] at hi ⊢; omega
          · simp [b', unitMI, hik] at hi ⊢; exact hi
      by_cases hab : a = b'
      · have hab2 : a + unitMI k = b := heq_iff.mp hab
        rw [ite_eq_left hab, ite_eq_left hab2]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
          ← Finset.mul_prod_erase Finset.univ (fun i => ((b i).factorial : ℝ)) (Finset.mem_univ k)]
        have hfacN : b k * (b' k).factorial = (b k).factorial := by
          simp only [b', ↓reduceIte]
          have h1 : b k = (b k - 1) + 1 := by omega
          conv_rhs => rw [h1, Nat.factorial_succ]
          rw [← h1]
        have hfac : (b k : ℝ) * ((b' k).factorial : ℝ) = ((b k).factorial : ℝ) := by
          exact_mod_cast hfacN
        have hrest : (∏ i ∈ Finset.univ.erase k, ((b' i).factorial : ℝ)) =
            ∏ i ∈ Finset.univ.erase k, ((b i).factorial : ℝ) :=
          Finset.prod_congr rfl fun i hi => by simp [b', Finset.ne_of_mem_erase hi]
        rw [hrest, ← mul_assoc, hfac]
      · have hab2 : a + unitMI k ≠ b := fun h => hab (heq_iff.mpr h)
        rw [ite_eq_right hab, ite_eq_right hab2, mul_zero]

/-- Space of finite total-degree jets of order `≤ k`. -/
abbrev JetTD (n q k : ℕ) := Fin q × TD n k → ℝ

/-- Space of finite total-degree symmetric densities of order `≤ d`. -/
abbrev DensTD (n d : ℕ) := SymSlot n × TD n d → ℝ

/-- Polynomial map `ℝⁿ → ℝ^q` with `P(0) = 0` realizing any finite jet `Z : JetTD n q k`. -/
def polyOfJet {n q k : ℕ} (Z : JetTD n q k) (x : R n) : R q :=
  fun r => ∑ a : TD n k,
    if a.val = 0 then 0
    else (Z (r, a) / (∏ i : Fin n, ((a.val i).factorial : ℝ))) * monoFn a.val x

lemma polyOfJet_zero {n q k : ℕ} (Z : JetTD n q k) : polyOfJet Z 0 = 0 := by
  funext r
  simp only [polyOfJet, Pi.zero_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  split_ifs with h0
  · rfl
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, a.val i ≠ 0 := by
      by_contra! h; exact h0 (funext h)
    have hm : monoFn a.val 0 = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
    simp [hm]

lemma smoothNear_polyOfJet {n q k : ℕ} (Z : JetTD n q k) (x : R n) :
    SmoothNear (polyOfJet Z) x := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ r : Fin q, ContDiffAt ℝ ∞ (fun z => polyOfJet Z z r) y := by
    rw [Filter.eventually_all]
    intro r
    refine SmoothNear.sum Finset.univ _ fun a _ => ?_
    split_ifs
    · exact smoothNear_const 0 x
    · exact (smoothNear_const _ x).mul (smoothNear_monoFn a.val x)
  exact hall.mono fun _ hy => contDiffAt_pi.mpr hy

lemma iterPartD_polyOfJet_zero {n q k : ℕ} (Z : JetTD n q k) (r : Fin q) (a : MI n) :
    iterPartD a (fun x => polyOfJet Z x r) 0 =
      if h : a ≠ 0 ∧ deg a ≤ k then Z (r, ⟨a, h.2⟩) else 0 := by
  unfold polyOfJet
  rw [iterPartD_sum Finset.univ _ (fun b _ => by
    split_ifs
    · exact smoothNear_const 0 0
    · exact (smoothNear_const _ 0).mul (smoothNear_monoFn b.val 0))]
  by_cases h : a ≠ 0 ∧ deg a ≤ k
  · rw [dite_eq_left h]
    rw [Finset.sum_eq_single (⟨a, h.2⟩ : TD n k)]
    · simp only [h.1, ↓reduceIte]
      rw [iterPartD_const_mul _ (smoothNear_monoFn a 0), iterPartD_monoFn_zero]
      simp only [↓reduceIte]
      have hpos : (∏ i : Fin n, ((a i).factorial : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast Nat.factorial_ne_zero (a i)
      exact div_mul_cancel₀ _ hpos
    · intro b _ hba
      split_ifs with hb0
      · have hz : ∀ c : MI n, iterPartD c (fun _ : R n => (0 : ℝ)) 0 = 0 := by
          intro c; induction c using mi_induction with
          | base => simp [iterPartD_zero]
          | step c j ihc =>
            rw [iterPartD_step (smoothNear_const 0 0)]
            have h1 : partD j (fun _ : R n => (0 : ℝ)) =ᶠ[𝓝 0] fun _ => 0 :=
              Filter.Eventually.of_forall fun _ => partD_const 0 j _
            rwa [iterPartD_congr_of_ev h1]
        exact hz a
      · rw [iterPartD_const_mul _ (smoothNear_monoFn b.val 0), iterPartD_monoFn_zero]
        have hne : a ≠ b.val := fun he => hba (Subtype.ext he.symm)
        simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [dite_eq_right h]
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with hb0
    · have hz : ∀ c : MI n, iterPartD c (fun _ : R n => (0 : ℝ)) 0 = 0 := by
        intro c; induction c using mi_induction with
        | base => simp [iterPartD_zero]
        | step c j ihc =>
          rw [iterPartD_step (smoothNear_const 0 0)]
          have h1 : partD j (fun _ : R n => (0 : ℝ)) =ᶠ[𝓝 0] fun _ => 0 :=
            Filter.Eventually.of_forall fun _ => partD_const 0 j _
          rwa [iterPartD_congr_of_ev h1]
      exact hz a
    · rw [iterPartD_const_mul _ (smoothNear_monoFn b.val 0), iterPartD_monoFn_zero]
      have hne : a ≠ b.val := fun he => h ⟨he ▸ hb0, he ▸ b.property⟩
      simp [hne]

/-- Polynomial symmetric density `ℝⁿ → SymSlot n → ℝ` realizing any `e : DensTD n d`. -/
def polyOfE {n d : ℕ} (e : DensTD n d) (x : R n) (s : SymSlot n) : ℝ :=
  ∑ a : TD n d, (e (s, a) / (∏ i : Fin n, ((a.val i).factorial : ℝ))) * monoFn a.val x

lemma smoothNear_polyOfE {n d : ℕ} (e : DensTD n d) (x : R n) (s : SymSlot n) :
    SmoothNear (fun y => polyOfE e y s) x :=
  SmoothNear.sum Finset.univ _ fun a _ => (smoothNear_const _ x).mul (smoothNear_monoFn a.val x)

lemma iterPartD_polyOfE_zero {n d : ℕ} (e : DensTD n d) (s : SymSlot n) (a : MI n) :
    iterPartD a (fun x => polyOfE e x s) 0 =
      if h : deg a ≤ d then e (s, ⟨a, h⟩) else 0 := by
  unfold polyOfE
  rw [iterPartD_sum Finset.univ _ (fun b _ => (smoothNear_const _ 0).mul (smoothNear_monoFn b.val 0))]
  by_cases h : deg a ≤ d
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨a, h⟩ : TD n d)]
    · rw [iterPartD_const_mul _ (smoothNear_monoFn a 0), iterPartD_monoFn_zero]
      simp only [↓reduceIte]
      have hpos : (∏ i : Fin n, ((a i).factorial : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast Nat.factorial_ne_zero (a i)
      exact div_mul_cancel₀ _ hpos
    · intro b _ hba
      rw [iterPartD_const_mul _ (smoothNear_monoFn b.val 0), iterPartD_monoFn_zero]
      have hne : a ≠ b.val := fun he => hba (Subtype.ext he.symm)
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [iterPartD_const_mul _ (smoothNear_monoFn b.val 0), iterPartD_monoFn_zero]
    have hne : a ≠ b.val := fun he => h (he ▸ b.property)
    simp [hne]

-- ============================================================================
-- Section 3: Nonempty Open-Set Vanishing for Real Multivariate Polynomials
-- ============================================================================

/-- If a real multivariate polynomial over a finite index type `ι` vanishes on a
nonempty open subset of `ι → ℝ`, then it is identically zero. -/
theorem mvPoly_eq_zero_of_open {ι : Type*} [Fintype ι] {U : Set (ι → ℝ)}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (p : MvPolynomial ι ℝ)
    (hp : ∀ x ∈ U, MvPolynomial.eval x p = 0) : p = 0 := by
  classical
  -- Induction on the cardinality of `ι` via `Fintype.equivFin`:
  have hfin : ∀ (m : ℕ) (U : Set (Fin m → ℝ)), IsOpen U → U.Nonempty →
      ∀ (p : MvPolynomial (Fin m) ℝ), (∀ x ∈ U, MvPolynomial.eval x p = 0) → p = 0 := by
    intro m
    induction m with
    | zero =>
      intro U _ ⟨x₀, hx₀⟩ p hp
      have hpC : p = MvPolynomial.C (MvPolynomial.eval x₀ p) := by
        apply MvPolynomial.funext
        intro x
        have hx : x = x₀ := funext fun i => Fin.elim0 i
        rw [hx, MvPolynomial.eval_C]
      rw [hpC, hp x₀ hx₀, map_zero]
    | succ m ih =>
      intro U hU_open ⟨x₀, hx₀⟩ p hp
      -- Split `Fin (m + 1) → ℝ` into `(ℝ × (Fin m → ℝ))` via `Fin.cons`:
      let e : MvPolynomial (Fin (m + 1)) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial (Fin m) ℝ) :=
        MvPolynomial.finSuccEquiv ℝ m
      suffices he : e p = 0 by
        exact e.injective (he.trans (map_zero e).symm)
      -- Choose an open box `Ioo (x₀ 0 - δ) (x₀ 0 + δ) × V ⊆ U` around `x₀`:
      let consFun : ℝ × (Fin m → ℝ) → (Fin (m + 1) → ℝ) :=
        fun z => Fin.cons (α := fun _ => ℝ) z.1 z.2
      have hcons_cont : Continuous consFun := by
        refine continuous_pi fun i => ?_
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [consFun] using continuous_fst
        · show Continuous fun z : ℝ × (Fin m → ℝ) => z.2 j
          exact (continuous_apply j).comp continuous_snd
      have hpre_open : IsOpen (consFun ⁻¹' U) :=
        hU_open.preimage hcons_cont
      have hpre_mem : (x₀ 0, fun j => x₀ j.succ) ∈ consFun ⁻¹' U := by
        have heq : consFun (x₀ 0, fun j => x₀ j.succ) = x₀ := by
          funext i; refine Fin.cases rfl (fun _ => rfl) i
        show consFun (x₀ 0, fun j => x₀ j.succ) ∈ U
        rw [heq]; exact hx₀
      rw [isOpen_prod_iff] at hpre_open
      obtain ⟨I, V, hI_open, hV_open, hxI, hxV, hIV⟩ := hpre_open _ _ hpre_mem
      have hI_inf : I.Infinite := by
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI_open _ hxI
        have hsub : Set.Ioo (x₀ 0 - δ) (x₀ 0 + δ) ⊆ I := by
          intro t ht
          apply hball
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [ht.1, ht.2]
        exact (Set.Ioo_infinite (by linarith)).mono hsub
      -- For every `y ∈ V`, the 1-variable polynomial `(e p).map (eval y)` vanishes on infinite `I`:
      have hmap_zero (y : Fin m → ℝ) (hy : y ∈ V) :
          (e p).map (MvPolynomial.eval y) = 0 := by
        by_contra hne
        have hroots : I ⊆ ((e p).map (MvPolynomial.eval y)).roots.toFinset := by
          intro t ht
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
          have hmem : consFun (t, y) ∈ U := hIV (Set.mk_mem_prod ht hy)
          have hev := hp (consFun (t, y)) hmem
          dsimp only [e]
          rw [← MvPolynomial.eval_eq_eval_mv_eval']
          exact hev
        exact hI_inf (((e p).map (MvPolynomial.eval y)).roots.toFinset.finite_toSet.subset hroots)
      -- Hence every coefficient `(e p).coeff k` vanishes on the nonempty open set `V ⊆ (Fin m → ℝ)`:
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
      change (e p).coeff k = 0
      apply ih V hV_open ⟨fun j => x₀ j.succ, hxV⟩ ((e p).coeff k)
      intro y hy
      have h1 := congrArg (fun q => q.coeff k) (hmap_zero y hy)
      simpa [Polynomial.coeff_map] using h1
  let eqv := Fintype.equivFin ι
  let U' : Set (Fin (Fintype.card ι) → ℝ) := (fun x => x ∘ eqv) ⁻¹' U
  have hcont : Continuous (fun x : Fin (Fintype.card ι) → ℝ => x ∘ eqv) :=
    continuous_pi fun i => continuous_apply (eqv i)
  have hU'_open : IsOpen U' := hU_open.preimage hcont
  obtain ⟨x₀, hx₀⟩ := hU_ne
  have hU'_ne : U'.Nonempty := ⟨x₀ ∘ eqv.symm, by
    change (x₀ ∘ eqv.symm) ∘ eqv ∈ U
    simpa [Function.comp_assoc] using hx₀⟩
  let p' : MvPolynomial (Fin (Fintype.card ι)) ℝ := MvPolynomial.rename eqv p
  have hp' : p' = 0 := hfin _ U' hU'_open hU'_ne p' fun x hx => by
    simpa [p', MvPolynomial.eval_rename] using hp (x ∘ eqv) hx
  exact (MvPolynomial.rename_injective eqv eqv.injective) (hp'.trans (map_zero _).symm)

-- ============================================================================
-- Section 4: Nonlinear Rank-Maximization & Tangent Lemma
-- ============================================================================

/-- At any linear map `A₀ : E →ₗ[ℝ] W` of rank `k`, select `k` basis inputs `f`
and `k` projections `π` such that `π (A₀ (f j)) i = δ_{i j}`. -/
lemma select_rank_minor {E W : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (A₀ : E →ₗ[ℝ] W) :
    let k := Module.finrank ℝ (LinearMap.range A₀)
    ∃ (f : Fin k → E) (π : W →ₗ[ℝ] (Fin k → ℝ)),
      (Matrix.of fun i j => π (A₀ (f j)) i) = 1 := by
  classical
  intro k
  let bR := Module.finBasis ℝ (LinearMap.range A₀)
  have hcard : ∀ i : Fin k, ∃ e : E, A₀ e = (bR i).val := fun i => (bR i).property
  choose f hf using hcard
  obtain ⟨projR, hprojR⟩ := (LinearMap.range A₀).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let π : W →ₗ[ℝ] (Fin k → ℝ) := (bR.equivFun.toLinearMap).comp projR
  refine ⟨f, π, ?_⟩
  ext i j
  simp only [Matrix.of_apply, Matrix.one_apply, π, LinearMap.comp_apply, hf j]
  have h1 : projR (bR j).val = bR j := LinearMap.congr_fun hprojR (bR j)
  rw [h1]
  simp [eq_comm]

lemma hasDerivAt_finset_prod' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) {x : ℝ} (hf : ∀ c ∈ s, DifferentiableAt ℝ (f c) x) :
    HasDerivAt (fun t => ∏ c ∈ s, f c t)
      (∑ c ∈ s, (∏ c' ∈ s.erase c, f c' x) * deriv (f c) x) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | @insert a s ha ih =>
    have heq : (fun t => ∏ c ∈ insert a s, f c t) = fun t => f a t * ∏ c ∈ s, f c t := by
      funext t; exact Finset.prod_insert ha
    rw [heq, Finset.sum_insert ha]
    have h1 := (hf a (Finset.mem_insert_self a s)).hasDerivAt.mul
      (ih fun c hc => hf c (Finset.mem_insert_of_mem hc))
    convert h1 using 1
    rw [Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun c hc => ?_
      have hca : a ≠ c := fun h => ha (h ▸ hc)
      rw [Finset.erase_insert_of_ne hca, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring

/-- Nonlinear `Pencil.tangent`: if `A : V → (E →ₗ[ℝ] W)` is smooth along every line
and attains a local maximum of `finrank (range (A Z))` at `Z₀ ∈ U` (`U` open), then
for every `e ∈ ker (A Z₀)` and every direction `H : V`, the directional derivative
`deriv (fun t => A (Z₀ + t • H) e) 0` lies in `range (A Z₀)`. -/
theorem nonlinear_tangent {V E W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A : V → (E →ₗ[ℝ] W))
    (hdiff : ∀ (Z H : V) (e : E) (φ : Module.Dual ℝ W),
      DifferentiableAt ℝ (fun t : ℝ => φ (A (Z + t • H) e)) 0)
    (hdiffW : ∀ (Z H : V) (e : E),
      DifferentiableAt ℝ (fun t : ℝ => A (Z + t • H) e) 0)
    {U : Set V} (hU : IsOpen U) {Z₀ : V} (hZ₀ : Z₀ ∈ U)
    (hmax : ∀ Z ∈ U, Module.finrank ℝ (LinearMap.range (A Z)) ≤
      Module.finrank ℝ (LinearMap.range (A Z₀)))
    {e : E} (he : A Z₀ e = 0) (H : V) :
    deriv (fun t : ℝ => A (Z₀ + t • H) e) 0 ∈ LinearMap.range (A Z₀) := by
  classical
  let k := Module.finrank ℝ (LinearMap.range (A Z₀))
  obtain ⟨f, π, hM1⟩ := select_rank_minor (A Z₀)
  by_contra hnot
  obtain ⟨ψ, hψ_range, hψ_ne⟩ : ∃ ψ : Module.Dual ℝ W,
      (∀ w ∈ LinearMap.range (A Z₀), ψ w = 0) ∧
      ψ (deriv (fun t : ℝ => A (Z₀ + t • H) e) 0) ≠ 0 := by
    let S := LinearMap.range (A Z₀)
    let q : W →ₗ[ℝ] W ⧸ S := S.mkQ
    let v : W ⧸ S := q (deriv (fun t : ℝ => A (Z₀ + t • H) e) 0)
    have hv_ne : v ≠ 0 := fun h0 => hnot ((Submodule.Quotient.mk_eq_zero S).mp h0)
    let g : ℝ →ₗ[ℝ] W ⧸ S := LinearMap.toSpanSingleton ℝ (W ⧸ S) v
    have hker : LinearMap.ker g = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro a b hab
      have h0 : (a - b) • v = 0 := by
        rw [sub_smul, sub_eq_zero]; exact hab
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv_ne)
    obtain ⟨φ, hφ⟩ := g.exists_leftInverse_of_injective hker
    refine ⟨φ.comp q, fun w hw => ?_, ?_⟩
    · simp only [LinearMap.comp_apply, q, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero S).mpr hw, map_zero]
    · have h1 : φ v = 1 := by
        have h2 := LinearMap.congr_fun hφ (1 : ℝ)
        simpa [g] using h2
      change φ v ≠ 0
      rw [h1]; exact one_ne_zero
  -- Define the `(k + 1) × (k + 1)` matrix `N(t)` obtained by bordering `M(t)` with `(e, ψ)`:
  let inputs : Fin (k + 1) → E := Fin.lastCases e f
  let evals : Fin (k + 1) → Module.Dual ℝ W :=
    Fin.lastCases ψ (fun i => (LinearMap.proj i).comp π)
  let N : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun t =>
    Matrix.of fun r c => evals r (A (Z₀ + t • H) (inputs c))
  -- For `t` near `0`, `Z₀ + t • H ∈ U`, so `rank (A (Z₀ + t • H)) ≤ k`, hence `(N t).det = 0`:
  have hN_det_ev : ∀ᶠ t in 𝓝 (0 : ℝ), (N t).det = 0 := by
    have hcont : ContinuousAt (fun t : ℝ => Z₀ + t • H) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), Z₀ + t • H ∈ U :=
      hcont.eventually (by simpa using hU.mem_nhds hZ₀)
    filter_upwards [hmem] with t ht
    let L₁ : (Fin (k + 1) → ℝ) →ₗ[ℝ] LinearMap.range (A (Z₀ + t • H)) :=
      (A (Z₀ + t • H)).rangeRestrict.comp (Fintype.linearCombination ℝ inputs)
    let L₂ : LinearMap.range (A (Z₀ + t • H)) →ₗ[ℝ] (Fin (k + 1) → ℝ) :=
      LinearMap.pi fun r => (evals r).comp (LinearMap.range (A (Z₀ + t • H))).subtype
    have hfac : (N t).mulVecLin = L₂.comp L₁ := by
      ext c r
      simp [N, L₁, L₂, Matrix.mulVec, dotProduct, Fintype.linearCombination_apply,
        Pi.single_apply]
    have hrank : Module.finrank ℝ (LinearMap.range (N t).mulVecLin) ≤ k := by
      rw [hfac]
      calc Module.finrank ℝ (LinearMap.range (L₂.comp L₁))
          ≤ Module.finrank ℝ (LinearMap.range (A (Z₀ + t • H))) := by
            rw [LinearMap.range_comp]
            exact (Submodule.finrank_map_le L₂ _).trans (Submodule.finrank_le _)
        _ ≤ k := hmax _ ht
    by_contra hdet_ne
    have hsurj : Function.Surjective (N t).mulVecLin := by
      rw [← LinearMap.injective_iff_surjective, injective_iff_map_eq_zero]
      intro v hv
      have h1 := congrArg (fun w => (N t).adjugate *ᵥ w) hv
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact (smul_eq_zero.mp h1).resolve_left hdet_ne
    have hfull : Module.finrank ℝ (LinearMap.range (N t).mulVecLin) = k + 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin]
    omega
  -- Compute `N 0`: top-left is `1`, last row is `0`, last column is `0`!
  have hN0 (r c : Fin (k + 1)) :
      N 0 r c = Fin.lastCases 0 (fun i => Fin.lastCases 0 (fun j => if i = j then 1 else 0) c) r := by
    simp only [N, Matrix.of_apply, zero_smul, add_zero]
    refine Fin.lastCases ?_ (fun i => ?_) r
    · simp only [Fin.lastCases_last, evals]
      exact hψ_range _ ⟨inputs c, rfl⟩
    · simp only [Fin.lastCases_castSucc, evals, LinearMap.comp_apply, LinearMap.proj_apply]
      refine Fin.lastCases ?_ (fun j => ?_) c
      · simp [inputs, he]
      · simp only [Fin.lastCases_castSucc, inputs]
        have h := congrFun (congrFun hM1 i) j
        simpa [Matrix.one_apply] using h
  -- Differentiate `(N t).det` at `0`: every `σ ≠ 1` has ≥ 2 factors vanishing at `0`!
  have hN_diff (r c : Fin (k + 1)) : DifferentiableAt ℝ (fun t => N t r c) 0 :=
    hdiff Z₀ H (inputs c) (evals r)
  have hprod_hasDeriv (σ : Equiv.Perm (Fin (k + 1))) :
      HasDerivAt (fun t => ∏ c : Fin (k + 1), N t (σ c) c)
        (∑ c : Fin (k + 1), (∏ c' ∈ Finset.univ.erase c, N 0 (σ c') c') *
          deriv (fun t => N t (σ c) c) 0) 0 :=
    hasDerivAt_finset_prod' Finset.univ (fun c t => N t (σ c) c) fun c _ => hN_diff (σ c) c
  have hprod_deriv (σ : Equiv.Perm (Fin (k + 1))) :
      deriv (fun t => ∏ c : Fin (k + 1), N t (σ c) c) 0 =
        ∑ c : Fin (k + 1), (∏ c' ∈ Finset.univ.erase c, N 0 (σ c') c') *
          deriv (fun t => N t (σ c) c) 0 :=
    (hprod_hasDeriv σ).deriv
  have hN0_zero_of_ne_or_last (r c : Fin (k + 1)) :
      (r ≠ c ∨ c = Fin.last k) → N 0 r c = 0 := by
    refine Fin.lastCases (fun _ => by rw [hN0]; simp) (fun i => ?_) r
    refine Fin.lastCases (fun _ => by rw [hN0]; simp) (fun j h => ?_) c
    rw [hN0]
    simp only [Fin.lastCases_castSucc]
    rcases h with hne | hlast
    · have hij : i ≠ j := fun he => hne (congrArg Fin.castSucc he)
      simp [hij]
    · exact ((Fin.castSucc_ne_last j) hlast).elim
  have hσ_ne_one (σ : Equiv.Perm (Fin (k + 1))) (hσ : σ ≠ 1) :
      deriv (fun t => ∏ c : Fin (k + 1), N t (σ c) c) 0 = 0 := by
    rw [hprod_deriv]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hex : ∃ c' : Fin (k + 1), c' ≠ c ∧ N 0 (σ c') c' = 0 := by
      by_cases hc : c = Fin.last k
      · have hex' : ∃ c' : Fin (k + 1), c' ≠ Fin.last k ∧ σ c' ≠ c' := by
          by_contra! hall
          apply hσ
          refine Equiv.ext fun x => ?_
          simp only [Equiv.Perm.coe_one, id_eq]
          by_cases hx : x = Fin.last k
          · subst hx
            by_contra hne
            have h1 := hall (σ (Fin.last k)) hne
            exact hne (σ.injective h1)
          · exact hall x hx
        obtain ⟨c', hc'ne, hσne⟩ := hex'
        exact ⟨c', hc ▸ hc'ne, hN0_zero_of_ne_or_last _ _ (Or.inl hσne)⟩
      · exact ⟨Fin.last k, Ne.symm hc, hN0_zero_of_ne_or_last _ _ (Or.inr rfl)⟩
    obtain ⟨c', hc'ne, h0⟩ := hex
    have hp0 : (∏ x ∈ Finset.univ.erase c, N 0 (σ x) x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hc'ne, Finset.mem_univ _⟩) h0
    rw [hp0, zero_mul]
  have hσ_one : deriv (fun t => ∏ c : Fin (k + 1), N t c c) 0 =
      deriv (fun t => N t (Fin.last k) (Fin.last k)) 0 := by
    rw [show (fun t => ∏ c : Fin (k + 1), N t c c) =
      fun t => ∏ c : Fin (k + 1), N t ((1 : Equiv.Perm (Fin (k + 1))) c) c from rfl,
      hprod_deriv 1]
    rw [Finset.sum_eq_single (Fin.last k)]
    · have hprod1 : (∏ c' ∈ Finset.univ.erase (Fin.last k), N 0 c' c') = 1 := by
        refine Finset.prod_eq_one fun c' hc' => ?_
        have hne : c' ≠ Fin.last k := Finset.ne_of_mem_erase hc'
        rw [hN0]
        exact Fin.lastCases (fun h => (h rfl).elim) (fun i _ => by simp) c' hne
      simp [hprod1]
    · intro c _ hc
      have hp0 : (∏ c' ∈ Finset.univ.erase c, N 0 c' c') = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hc, Finset.mem_univ _⟩)
          (hN0_zero_of_ne_or_last _ _ (Or.inr rfl))
      simp [hp0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdet_deriv : deriv (fun t => (N t).det) 0 =
      deriv (fun t => N t (Fin.last k) (Fin.last k)) 0 := by
    have heq : (fun t => (N t).det) =
        fun t => ∑ σ : Equiv.Perm (Fin (k + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ c : Fin (k + 1), N t (σ c) c := by
      funext t; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    have hsum_d : HasDerivAt (fun t => ∑ σ : Equiv.Perm (Fin (k + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ c : Fin (k + 1), N t (σ c) c)
        (∑ σ : Equiv.Perm (Fin (k + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * deriv (fun t => ∏ c : Fin (k + 1), N t (σ c) c) 0) 0 := by
      refine HasDerivAt.fun_sum fun σ _ => ?_
      exact (hprod_hasDeriv σ).differentiableAt.hasDerivAt.const_mul _
    rw [hsum_d.deriv, Finset.sum_eq_single (1 : Equiv.Perm (Fin (k + 1)))]
    · simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
      exact hσ_one
    · intro σ _ hσ; rw [hσ_ne_one σ hσ, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdet_zero : deriv (fun t => (N t).det) 0 = 0 := by
    rw [Filter.EventuallyEq.deriv_eq hN_det_ev, deriv_const]
  have hchain : deriv (fun t => N t (Fin.last k) (Fin.last k)) 0 =
      ψ (deriv (fun t : ℝ => A (Z₀ + t • H) e) 0) := by
    have h1 : (fun t => N t (Fin.last k) (Fin.last k)) =
        (ψ.toContinuousLinearMap) ∘ (fun t : ℝ => A (Z₀ + t • H) e) := by
      funext t; simp [N, evals, inputs]
    rw [h1]
    exact (ψ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      (hdiffW Z₀ H e).hasDerivAt).deriv
  rw [hdet_deriv, hchain] at hdet_zero
  exact hψ_ne hdet_zero

-- ============================================================================
-- Section 5: Homogeneous PDE Solvers (3-Cycle + Star & Constant-Coeff Symbol)
-- ============================================================================

/-- Formal partial derivative shift on `MI n → ℝ`: `(dMI i u) a = u (a + unitMI i)`. -/
def dMI {n : ℕ} (i : Fin n) (u : MI n → ℝ) (a : MI n) : ℝ :=
  u (a + unitMI i)

/-- Formal integration shift on `MI n → ℝ`: `(iMI i w) a = if a i = 0 then 0 else w (a - unitMI i)`. -/
def iMI {n : ℕ} (i : Fin n) (w : MI n → ℝ) (a : MI n) : ℝ :=
  if a i = 0 then 0 else w (fun j => if j = i then a i - 1 else a j)

lemma dMI_iMI_self {n : ℕ} (i : Fin n) (w : MI n → ℝ) :
    dMI i (iMI i w) = w := by
  funext a
  simp only [dMI, iMI, Pi.add_apply, unitMI, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
    and_false]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma dMI_iMI_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j) (w : MI n → ℝ) :
    dMI i (iMI j w) = iMI j (dMI i w) := by
  funext a
  simp only [dMI, iMI, Pi.add_apply, unitMI, hij.symm, ↓reduceIte, add_zero]
  split_ifs with h0
  · rfl
  · congr 1
    funext l
    by_cases hlj : l = j
    · subst hlj; simp [unitMI, hij.symm]
    · simp [unitMI, hlj]

lemma dMI_add {n : ℕ} (i : Fin n) (u v : MI n → ℝ) :
    dMI i (fun a => u a + v a) = fun a => dMI i u a + dMI i v a := rfl

lemma dMI_sub {n : ℕ} (i : Fin n) (u v : MI n → ℝ) :
    dMI i (fun a => u a - v a) = fun a => dMI i u a - dMI i v a := rfl

lemma dMI_const_mul {n : ℕ} (i : Fin n) (c : ℝ) (u : MI n → ℝ) :
    dMI i (fun a => c * u a) = fun a => c * dMI i u a := rfl

lemma dMI_iMI_zero_coord {n : ℕ} {i j : Fin n} (hij : i ≠ j) {r : MI n → ℝ}
    (hr : ∀ a, a i ≠ 0 → r a = 0) :
    dMI i (iMI j r) = 0 := by
  funext a
  simp only [dMI, iMI, Pi.add_apply, unitMI, hij.symm, ↓reduceIte, add_zero, Pi.zero_apply]
  split_ifs with h0
  · rfl
  · apply hr
    simp [hij]

lemma iMI_support_deg {n : ℕ} (i : Fin n) {t : ℕ} {w : MI n → ℝ}
    (hw : ∀ a, deg a ≠ t → w a = 0) (a : MI n) (ha : deg a ≠ t + 1) :
    iMI i w a = 0 := by
  unfold iMI
  split_ifs with h0
  · rfl
  · apply hw
    intro heq
    apply ha
    have hsum : deg a = deg (fun j => if j = i then a i - 1 else a j) + 1 := by
      unfold deg
      rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun j => if j = i then a i - 1 else a j) (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hrest : (∑ j ∈ Finset.univ.erase i, (if j = i then a i - 1 else a j)) =
          ∑ j ∈ Finset.univ.erase i, a j :=
        Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hrest]; omega
    omega

lemma dMI_support_deg {n : ℕ} (i : Fin n) {t : ℕ} {u : MI n → ℝ}
    (hu : ∀ a, deg a ≠ t + 1 → u a = 0) (a : MI n) (ha : deg a ≠ t) :
    dMI i u a = 0 := by
  apply hu
  rw [deg_step]
  omega

/-- Edge table for the 3-cycle `{(0,1), (0,2), (1,2)}` + star `{(0, r) | r ≥ 3}`. -/
def mkCycleStar {n : ℕ} {α : Type*} (e01 e02 e12 : α) (e0r : Fin n → α) (z : α)
    (i j : Fin n) : α :=
  if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then e01
  else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) then e02
  else if (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) then e12
  else if i.val = 0 ∧ 3 ≤ j.val then e0r j
  else if j.val = 0 ∧ 3 ≤ i.val then e0r i
  else z

lemma mkCycleStar_symm {n : ℕ} {α : Type*} (e01 e02 e12 : α) (e0r : Fin n → α) (z : α)
    (i j : Fin n) : mkCycleStar e01 e02 e12 e0r z i j = mkCycleStar e01 e02 e12 e0r z j i := by
  unfold mkCycleStar
  split_ifs <;> try rfl
  all_goals omega

lemma mkCycleStar_diag {n : ℕ} {α : Type*} (e01 e02 e12 : α) (e0r : Fin n → α) (z : α)
    (i : Fin n) : mkCycleStar e01 e02 e12 e0r z i i = z := by
  unfold mkCycleStar
  split_ifs <;> try rfl
  all_goals omega

/-- Exact 3-cycle + star right inverse in Taylor coefficients for `n ≥ 3`:
for any `t ≥ 1` and any `R : Fin n → MI n → ℝ` supported on degree `t - 1`,
constructs a symmetric off-diagonal array `u : Fin n → Fin n → MI n → ℝ`
(`u i j = u j i`, `u i i = 0`, supported on degree `t`) satisfying
`∑ j ≠ i, (dMI j (u i j)) b = R i b` for all `i : Fin n` and all `b : MI n`! -/
theorem cycleStar_solve {n : ℕ} (hn : 3 ≤ n) {t : ℕ} (ht : 1 ≤ t)
    (R : Fin n → MI n → ℝ) (hR : ∀ i a, deg a ≠ t - 1 → R i a = 0) :
    ∃ u : Fin n → Fin n → MI n → ℝ,
      (∀ i j, u i j = u j i) ∧
      (∀ i, u i i = 0) ∧
      (∀ i j a, deg a ≠ t → u i j a = 0) ∧
      (∀ i b, ∑ j ∈ Finset.univ.erase i, dMI j (u i j) b = R i b) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega
  have h02 : i0 ≠ i2 := by intro h; have hv := congrArg Fin.val h; dsimp [i0, i2] at hv; omega
  have h12 : i1 ≠ i2 := by intro h; have hv := congrArg Fin.val h; dsimp [i1, i2] at hv; omega
  let u0r : Fin n → MI n → ℝ := fun r => iMI i0 (R r)
  let R0' : MI n → ℝ := fun b =>
    R i0 b - ∑ r ∈ Finset.univ.filter (fun r : Fin n => 3 ≤ r.val), dMI r (u0r r) b
  let rem : MI n → ℝ := fun b => R0' b - dMI i1 (iMI i0 (R i1)) b - dMI i2 (iMI i0 (R i2)) b
  let rem0 : MI n → ℝ := fun b => if b i0 = 0 then rem b else 0
  let d0rem : MI n → ℝ := dMI i0 rem
  let u12 : MI n → ℝ := fun a => -(1 / 2 : ℝ) * iMI i1 (iMI i2 d0rem) a
  let u01 : MI n → ℝ := fun a =>
    iMI i0 (R i1) a + (1 / 2 : ℝ) * iMI i0 (iMI i1 d0rem) a + iMI i1 rem0 a
  let u02 : MI n → ℝ := fun a =>
    iMI i0 (R i2) a + (1 / 2 : ℝ) * iMI i0 (iMI i2 d0rem) a
  let u : Fin n → Fin n → MI n → ℝ := mkCycleStar u01 u02 u12 u0r 0
  have hu_symm (i j : Fin n) : u i j = u j i := mkCycleStar_symm u01 u02 u12 u0r 0 i j
  have hu_diag (i : Fin n) : u i i = 0 := mkCycleStar_diag u01 u02 u12 u0r 0 i
  have ht1 : t - 1 + 1 = t := Nat.sub_add_cancel ht
  have hsup_u0r (r : Fin n) (a : MI n) (ha : deg a ≠ t) : u0r r a = 0 :=
    iMI_support_deg i0 (hR r) a (by omega)
  have hsup_R0' (b : MI n) (hb : deg b ≠ t - 1) : R0' b = 0 := by
    simp only [R0', hR i0 b hb, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun r _ => dMI_support_deg r (fun a ha => hsup_u0r r a (by omega)) b hb
  have hsup_rem (b : MI n) (hb : deg b ≠ t - 1) : rem b = 0 := by
    simp only [rem, hsup_R0' b hb,
      dMI_support_deg i1 (fun a ha => iMI_support_deg i0 (hR i1) a (by omega)) b hb,
      dMI_support_deg i2 (fun a ha => iMI_support_deg i0 (hR i2) a (by omega)) b hb, sub_self]
  have hsup_rem0 (b : MI n) (hb : deg b ≠ t - 1) : rem0 b = 0 := by
    simp only [rem0, hsup_rem b hb, ite_self]
  have hsup_d0rem (a : MI n) (ha : deg a + 1 ≠ t - 1) : d0rem a = 0 := by
    apply hsup_rem; rw [deg_step]; exact ha
  have hsup_i1i2 (j₁ j₂ : Fin n) (a : MI n) (ha : deg a ≠ t) :
      iMI j₁ (iMI j₂ d0rem) a = 0 := by
    by_cases ht2 : t = 1
    · subst ht2
      have h0 : d0rem = 0 := funext fun c => hsup_d0rem c (by omega)
      simp [iMI, h0]
    · have h1 : ∀ c, deg c ≠ t - 2 → d0rem c = 0 := fun c hc => hsup_d0rem c (by omega)
      have h2 : ∀ c, deg c ≠ t - 1 → iMI j₂ d0rem c = 0 :=
        fun c hc => iMI_support_deg j₂ h1 c (by omega)
      exact iMI_support_deg j₁ h2 a (by omega)
  have hu_sup (i j : Fin n) (a : MI n) (ha : deg a ≠ t) : u i j a = 0 := by
    dsimp only [u, mkCycleStar]
    split_ifs
    · simp [u01, iMI_support_deg i0 (hR i1) a (by omega), hsup_i1i2 i0 i1 a ha,
        iMI_support_deg i1 hsup_rem0 a (by omega)]
    · simp [u02, iMI_support_deg i0 (hR i2) a (by omega), hsup_i1i2 i0 i2 a ha]
    · simp [u12, hsup_i1i2 i1 i2 a ha]
    · exact hsup_u0r j a ha
    · exact hsup_u0r i a ha
    · rfl
  have hu_01 : u i0 i1 = u01 := by dsimp [u, mkCycleStar, i0, i1]
  have hu_10 : u i1 i0 = u01 := by rw [hu_symm, hu_01]
  have hu_02 : u i0 i2 = u02 := by dsimp [u, mkCycleStar, i0, i2]
  have hu_20 : u i2 i0 = u02 := by rw [hu_symm, hu_02]
  have hu_12 : u i1 i2 = u12 := by dsimp [u, mkCycleStar, i1, i2]
  have hu_21 : u i2 i1 = u12 := by rw [hu_symm, hu_12]
  have hu_0r (r : Fin n) (hr : 3 ≤ r.val) : u i0 r = u0r r := by
    dsimp only [u, mkCycleStar, i0]; split_ifs <;> try rfl
    all_goals omega
  have hu_r0 (r : Fin n) (hr : 3 ≤ r.val) : u r i0 = u0r r := by rw [hu_symm, hu_0r r hr]
  have hu_rj (r j : Fin n) (hr : 3 ≤ r.val) (hj : j ≠ i0) : u r j = 0 := by
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    dsimp only [u, mkCycleStar]; split_ifs <;> try rfl
    all_goals omega
  refine ⟨u, hu_symm, hu_diag, hu_sup, fun i b => ?_⟩
  by_cases hi0 : i = i0
  · subst hi0
    have hsplit : Finset.univ.erase i0 =
        insert i1 (insert i2 (Finset.univ.filter fun r : Fin n => 3 ≤ r.val)) := by
      ext r
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_filter,
        true_and]
      constructor
      · intro hr
        have hne0 : r.val ≠ 0 := fun h => hr (Fin.ext h)
        by_cases h1 : r.val = 1
        · exact Or.inl (Fin.ext h1)
        · by_cases h2 : r.val = 2
          · exact Or.inr (Or.inl (Fin.ext h2))
          · exact Or.inr (Or.inr (by omega))
      · rintro (rfl | rfl | hr)
        · exact h01.symm
        · exact h02.symm
        · intro h; rw [h] at hr; simp [i0] at hr
    have hnot1 : i1 ∉ insert i2 (Finset.univ.filter fun r : Fin n => 3 ≤ r.val) := by
      simp [i1, i2, h12]
    have hnot2 : i2 ∉ Finset.univ.filter (fun r : Fin n => 3 ≤ r.val) := by
      simp [i2]
    rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, hu_01, hu_02]
    have hsumr : (∑ r ∈ Finset.univ.filter (fun r : Fin n => 3 ≤ r.val), dMI r (u i0 r) b) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin n => 3 ≤ r.val), dMI r (u0r r) b :=
      Finset.sum_congr rfl fun r hr => by rw [hu_0r r (Finset.mem_filter.mp hr).2]
    rw [hsumr]
    have h1 : dMI i1 u01 b =
        dMI i1 (iMI i0 (R i1)) b + (1 / 2 : ℝ) * iMI i0 d0rem b + rem0 b := by
      change dMI i1 (fun a => (iMI i0 (R i1) a + (1 / 2 : ℝ) * iMI i0 (iMI i1 d0rem) a) + iMI i1 rem0 a) b = _
      rw [dMI_add, dMI_add, dMI_const_mul]
      dsimp only
      rw [dMI_iMI_comm h01.symm (iMI i1 d0rem), dMI_iMI_self, dMI_iMI_self]
    have h2 : dMI i2 u02 b =
        dMI i2 (iMI i0 (R i2)) b + (1 / 2 : ℝ) * iMI i0 d0rem b := by
      change dMI i2 (fun a => iMI i0 (R i2) a + (1 / 2 : ℝ) * iMI i0 (iMI i2 d0rem) a) b = _
      rw [dMI_add, dMI_const_mul]
      dsimp only
      rw [dMI_iMI_comm h02.symm (iMI i2 d0rem), dMI_iMI_self]
    have hrem_split : rem0 b + iMI i0 d0rem b = rem b := by
      simp only [rem0, iMI, d0rem, dMI]
      split_ifs with h0
      · ring
      · rw [zero_add]
        congr 1; funext j
        by_cases hj : j = i0
        · subst hj
          have hb0 : b i0 ≠ 0 := h0
          simp only [Pi.add_apply, ↓reduceIte, unitMI]; omega
        · simp [hj, unitMI]
    rw [h1, h2]
    have : rem b = R0' b - dMI i1 (iMI i0 (R i1)) b - dMI i2 (iMI i0 (R i2)) b := rfl
    have : R0' b = R i0 b - ∑ r ∈ Finset.univ.filter (fun r : Fin n => 3 ≤ r.val), dMI r (u0r r) b := rfl
    linarith
  · by_cases hi1 : i = i1
    · subst hi1
      have hsub : ∀ j ∈ Finset.univ.erase i1, j ≠ i0 → j ≠ i2 → dMI j (u i1 j) b = 0 := by
        intro j _ hj0 hj2
        have h1 : u i1 j = 0 := by
          have hj3 : 3 ≤ j.val ∨ j = i1 := by
            by_cases h1 : j.val = 0
            · exact (hj0 (Fin.ext h1)).elim
            · by_cases h2 : j.val = 1
              · exact Or.inr (Fin.ext h2)
              · by_cases h3 : j.val = 2
                · exact (hj2 (Fin.ext h3)).elim
                · exact Or.inl (by omega)
          rcases hj3 with hj3 | rfl
          · rw [hu_symm]; exact hu_rj j i1 hj3 h01.symm
          · exact hu_diag i1
        simp [h1, dMI]
      have hpair : (∑ j ∈ Finset.univ.erase i1, dMI j (u i1 j) b) =
          dMI i0 (u i1 i0) b + dMI i2 (u i1 i2) b := by
        have hsub2 : ({i0, i2} : Finset (Fin n)) ⊆ Finset.univ.erase i1 := by
          intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · exact Finset.mem_erase.mpr ⟨h01, Finset.mem_univ _⟩
          · exact Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩
        rw [← Finset.sum_subset hsub2]
        · rw [Finset.sum_pair h02]
        · intro j hj hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact hsub j hj hnot.1 hnot.2
      rw [hpair, hu_10, hu_12]
      have h1 : dMI i0 u01 b = R i1 b + (1 / 2 : ℝ) * iMI i1 d0rem b := by
        change dMI i0 (fun a => (iMI i0 (R i1) a + (1 / 2 : ℝ) * iMI i0 (iMI i1 d0rem) a) + iMI i1 rem0 a) b = _
        rw [dMI_add, dMI_add, dMI_const_mul, dMI_iMI_self, dMI_iMI_self]
        dsimp only
        have hrem0_kill : dMI i0 (iMI i1 rem0) b = 0 :=
          congrFun (dMI_iMI_zero_coord h01 (fun a ha => by simp [rem0, ha])) b
        rw [hrem0_kill, add_zero]
      have h2 : dMI i2 u12 b = -(1 / 2 : ℝ) * iMI i1 d0rem b := by
        change dMI i2 (fun a => -(1 / 2 : ℝ) * iMI i1 (iMI i2 d0rem) a) b = _
        rw [dMI_const_mul, dMI_iMI_comm h12.symm, dMI_iMI_self]
      rw [h1, h2]; ring
    · by_cases hi2 : i = i2
      · subst hi2
        have hsub : ∀ j ∈ Finset.univ.erase i2, j ≠ i0 → j ≠ i1 → dMI j (u i2 j) b = 0 := by
          intro j _ hj0 hj1
          have h1 : u i2 j = 0 := by
            have hj3 : 3 ≤ j.val ∨ j = i2 := by
              by_cases h1 : j.val = 0
              · exact (hj0 (Fin.ext h1)).elim
              · by_cases h2 : j.val = 1
                · exact (hj1 (Fin.ext h2)).elim
                · by_cases h3 : j.val = 2
                  · exact Or.inr (Fin.ext h3)
                  · exact Or.inl (by omega)
            rcases hj3 with hj3 | rfl
            · rw [hu_symm]; exact hu_rj j i2 hj3 h02.symm
            · exact hu_diag i2
          simp [h1, dMI]
        have hpair : (∑ j ∈ Finset.univ.erase i2, dMI j (u i2 j) b) =
            dMI i0 (u i2 i0) b + dMI i1 (u i2 i1) b := by
          have hsub2 : ({i0, i1} : Finset (Fin n)) ⊆ Finset.univ.erase i2 := by
            intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl
            · exact Finset.mem_erase.mpr ⟨h02, Finset.mem_univ _⟩
            · exact Finset.mem_erase.mpr ⟨h12, Finset.mem_univ _⟩
          rw [← Finset.sum_subset hsub2]
          · rw [Finset.sum_pair h01]
          · intro j hj hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            exact hsub j hj hnot.1 hnot.2
        rw [hpair, hu_20, hu_21]
        have h1 : dMI i0 u02 b = R i2 b + (1 / 2 : ℝ) * iMI i2 d0rem b := by
          change dMI i0 (fun a => iMI i0 (R i2) a + (1 / 2 : ℝ) * iMI i0 (iMI i2 d0rem) a) b = _
          rw [dMI_add, dMI_const_mul, dMI_iMI_self, dMI_iMI_self]
        have h2 : dMI i1 u12 b = -(1 / 2 : ℝ) * iMI i2 d0rem b := by
          change dMI i1 (fun a => -(1 / 2 : ℝ) * iMI i1 (iMI i2 d0rem) a) b = _
          rw [dMI_const_mul, dMI_iMI_self]
        rw [h1, h2]; ring
      · have hi3 : 3 ≤ i.val := by
          have h0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
          have h1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
          have h2 : i.val ≠ 2 := fun h => hi2 (Fin.ext h)
          omega
        rw [Finset.sum_eq_single i0]
        · rw [hu_r0 i hi3]
          exact congrFun (dMI_iMI_self i0 (R i)) b
        · intro j _ hj0
          rw [hu_rj i j hi3 hj0]; rfl
        · intro hmem
          exact (hmem (Finset.mem_erase.mpr ⟨Ne.symm hi0, Finset.mem_univ _⟩)).elim

/-- Homogeneous multi-indices of exact total degree `k`. -/
abbrev HomMI (n k : ℕ) := { a : MI n // deg a = k }

instance instFintypeHomMI (n k : ℕ) : Fintype (HomMI n k) :=
  Fintype.ofEquiv { a : TD n k // deg a.val = k }
    { toFun := fun a => ⟨a.val.val, a.property⟩
      invFun := fun a => ⟨⟨a.val, a.property.le⟩, a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Surjectivity of any nonzero constant-coefficient homogeneous 2nd-order differential
operator `σ_c(v)(a) = ∑ p : SymSlot n, c p * v (a + pairIndex p)` from degree `t + 2`
to degree `t`. -/
theorem sigma_surj {n : ℕ} (c : SymSlot n → ℝ) (hc : c ≠ 0) (t : ℕ) :
    ∀ w : HomMI n t → ℝ, ∃ v : HomMI n (t + 2) → ℝ,
      ∀ a : HomMI n t,
        (∑ p : SymSlot n, c p * v ⟨a.val + pairIndex p, by rw [deg_add, a.property, pair_degree]⟩) =
          w a := by
  classical
  let F := Finset.univ.filter fun p : SymSlot n => c p ≠ 0
  have hF : F.Nonempty := by
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hc
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := F.exists_max_image (fun p => toLex (pairIndex p)) hF
  have hp₀_ne : c p₀ ≠ 0 := (Finset.mem_filter.mp hp₀_mem).2
  let pack : (HomMI n t → ℝ) →ₗ[ℝ] (HomMI n (t + 2) → ℝ) :=
    { toFun := fun z b => ∑ a : HomMI n t, if b.val = a.val + pairIndex p₀ then z a else 0
      map_add' := fun z₁ z₂ => by
        funext b; simp [ite_add_zero, Finset.sum_add_distrib]
      map_smul' := fun r z => by
        funext b; simp [Finset.mul_sum, mul_ite] }
  let sig : (HomMI n (t + 2) → ℝ) →ₗ[ℝ] (HomMI n t → ℝ) :=
    { toFun := fun v a =>
        ∑ p : SymSlot n, c p * v ⟨a.val + pairIndex p, by rw [deg_add, a.property, pair_degree]⟩
      map_add' := fun v₁ v₂ => by
        funext a; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        funext a; simp [Finset.mul_sum, mul_left_comm] }
  have hinj : Function.Injective (sig.comp pack) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hne
    let S := Finset.univ.filter fun a : HomMI n t => z a ≠ 0
    have hS : S.Nonempty := by
      obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := S.exists_min_image (fun a => toLex a.val) hS
    have ha₀_ne : z a₀ ≠ 0 := (Finset.mem_filter.mp ha₀_mem).2
    have h0 := congrFun hz a₀
    change ∑ p : SymSlot n, c p *
      (∑ b : HomMI n t, if a₀.val + pairIndex p = b.val + pairIndex p₀ then z b else 0) = 0 at h0
    have hinner (p : SymSlot n) (hp : c p ≠ 0) :
        (∑ b : HomMI n t, if a₀.val + pairIndex p = b.val + pairIndex p₀ then z b else 0) =
          if p = p₀ then z a₀ else 0 := by
      by_cases hpp : p = p₀
      · subst hpp
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single a₀]
        · simp
        · intro b _ hba
          have hne' : a₀.val + pairIndex p ≠ b.val + pairIndex p :=
            fun h => hba (Subtype.ext (add_right_cancel h).symm)
          simp [hne']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hpp, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ => ?_
        split_ifs with heq
        · by_contra hzb
          have hb_mem : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzb⟩
          have hle_b : toLex a₀.val ≤ toLex b.val := ha₀_min b hb_mem
          have hlt_p : toLex (pairIndex p) < toLex (pairIndex p₀) := by
            refine lt_of_le_of_ne (hp₀_max p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)) ?_
            intro he; exact hpp (pair_injective (toLex.injective he))
          have hlt : toLex (a₀.val + pairIndex p) < toLex (b.val + pairIndex p₀) := by
            change toLex a₀.val + toLex (pairIndex p) < toLex b.val + toLex (pairIndex p₀)
            exact add_lt_add_of_le_of_lt hle_b hlt_p
          exact hlt.ne (congrArg toLex heq)
        · rfl
    have hsum : (∑ p : SymSlot n, c p *
        (∑ b : HomMI n t, if a₀.val + pairIndex p = b.val + pairIndex p₀ then z b else 0)) =
        c p₀ * z a₀ := by
      rw [Finset.sum_eq_single p₀]
      · rw [hinner p₀ hp₀_ne]; simp
      · intro p _ hpp
        by_cases hp : c p = 0
        · simp [hp]
        · rw [hinner p hp, ite_eq_right hpp, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum] at h0
    exact (mul_ne_zero hp₀_ne ha₀_ne) h0
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  intro w
  obtain ⟨z, hz⟩ := hsurj w
  exact ⟨pack z, fun a => congrFun hz a⟩

end Gromov.LocalDecomp.ConfSeed
end
