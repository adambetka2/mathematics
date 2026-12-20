module
public import gromov.curved_nonlinear.symbol_pair_equiv

@[expose] public section

/-! # Pure Algebraic Classification of `SymbolPair.Hidden Ω z`
Over an algebraically closed field `K` of characteristic zero, any skew-symmetric `6 × 6` form
`Ω : Quadratic.Form K` carrying a nonzero hidden vector `z : SymbolPair.Value K`
(`SymbolPair.Hidden Ω z ∧ z ≠ 0`) lies in one of three invariant algebraic loci:
1. `IsotropicRoot Ω` (`codim 2`);
2. `Planar4 Ω` (`codim 4`);
3. `ScalarSL2Orbit Ω` (`codim 5–6`).
-/
set_option autoImplicit false
noncomputable section
namespace Gromov.CurvedNonlinear.SymbolPairClass
open Gromov.Curved.Conormal Quadratic Mixed SymbolPair Matrix Polynomial

/-! ### 3. Case 2: `det Q = 0 ∧ ¬IsotropicRoot Ω → Planar4 Ω` -/
section Case2Elim
variable {K : Type} [Field K] [CharZero K]
lemma Qmat_buildForm (A ax C : H → K) (S : Matrix H H K) (hS : ∀ i j, S i j = S j i) :
    Qmat (buildForm A ax C S) = fun i j =>
      match j with | 0 => A i | 1 => ax i | 2 => C i := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Qmat, extract, index, axial, nxt, prv, fstCol, sndCol, buildForm_apply, buildFormFn,
      skewOfFn, rowOf, colOf, hS 1 0, hS 2 0, hS 2 1] <;>
    ring
lemma Smat_buildForm (A ax C : H → K) (S : Matrix H H K) (hS : ∀ i j, S i j = S j i) :
    Smat (buildForm A ax C S) = S := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Smat, extract, index, fstCol, sndCol, buildForm_apply, buildFormFn, skewOfFn,
      rowOf, colOf, hS 1 0, hS 2 0, hS 2 1]
def formCase2 (s00 s01 s02 s11 s12 s22 : K) : Form K :=
  buildForm ![1, 0, 0] ![0, 0, 0] ![0, 1, 0]
    !![s00, s01, s02; s01, s11, s12; s02, s12, s22]
lemma case2a_step1 {s00 s01 s11 s22 : K} (hdet : s00 * s11 - s01 ^ 2 ≠ 0)
    {z : Value K} (h : Hidden (formCase2 s00 s01 0 s11 0 s22) z) :
    z (0, false) = 0 ∧ z (2, false) = 0 ∧ z (4, true) = 0 ∧ z (5, false) = 0 ∧
      z (1, false) = z (2, true) := by
  obtain ⟨h1t, h3t, h5t⟩ := obs_elim h
  have d1 := obs1_eq h 2 0
  have d2_1 := obs2_eq h 1 2 0
  have d2_2 := obs2_eq h 2 2 0
  have d3_01 := obs3_eq h 1 0 2 0
  have d3_20 := obs3_eq h 0 2 2 0
  simp only [observe, action, term, twist, formCase2, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul, left, right,
    fstCol, sndCol, Fin.isValue, Bool.false_eq_true, ↓reduceIte,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    h1t, h3t, h5t] at d1 d2_1 d2_2 d3_01 d3_20
  have h24 : z (1, false) = z (2, true) := by linear_combination -d1
  have h8 : z (5, false) = 0 := by
    apply mul_left_cancel₀ hdet
    linear_combination -s11 * d2_1 + s01 * d2_2 - (3 / 4 : K) * d3_20
  have h7 : z (4, true) = 0 := by
    apply mul_left_cancel₀ hdet
    linear_combination (1 / 2 : K) * s01 * d2_1 + (1 / 4 : K) * s00 * d2_2 - (3 / 4 : K) * d3_01
  have h0 : z (0, false) = 0 := by
    linear_combination -(1 / 3 : K) * d2_1 + (1 / 3 : K) * s01 * h7 - (1 / 3 : K) * s00 * h8
  have h3 : z (2, false) = 0 := by
    linear_combination -(1 / 3 : K) * d2_2 + (1 / 3 : K) * s11 * h7 - (1 / 3 : K) * s01 * h8
  exact ⟨h0, h3, h7, h8, h24⟩
lemma case2a_zero {s00 s01 s11 s22 : K} (hdet : s00 * s11 - s01 ^ 2 ≠ 0)
    {z : Value K} (h : Hidden (formCase2 s00 s01 0 s11 0 s22) z) : z = 0 := by
  have step2 {w : Value K} (hw : Hidden (formCase2 s00 s01 0 s11 0 s22) w) :
      w (0, false) = 0 ∧ w (0, true) = 0 ∧ w (2, false) = 0 ∧ w (3, false) = 0 ∧
      w (4, false) = 0 ∧ w (4, true) = 0 ∧ w (5, false) = 0 ∧ w (1, false) = w (2, true) := by
    obtain ⟨h1t, h3t, h5t⟩ := obs_elim hw
    obtain ⟨h0, h3, h7, h8, h24⟩ := case2a_step1 hdet hw
    obtain ⟨a1_0, _, _, a1_8, _⟩ := case2a_step1 hdet (hw.step 1)
    obtain ⟨_, a2_3, a2_7, _, _⟩ := case2a_step1 hdet (hw.step 2)
    simp only [action, term, twist, formCase2, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, add_zero, neg_zero, sub_zero, zero_sub, neg_one_mul, left, right,
      Fin.isValue, Bool.false_eq_true, ↓reduceIte,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      h3t, h5t, h0, h3, h7, h8, h24] at a1_0 a1_8 a2_3 a2_7
    have h6 : w (4, false) = 0 := by linear_combination (1 / 4 : K) * (a1_8 - a2_7)
    have h1 : w (0, true) = 0 := by linear_combination -a1_0 + s00 * h6
    have h5 : w (3, false) = 0 := by linear_combination a2_3 - s11 * h6
    exact ⟨h0, h1, h3, h5, h6, h7, h8, h24⟩
  obtain ⟨h1t, h3t, h5t⟩ := obs_elim h
  obtain ⟨h0, h1, h3, h5, h6, h7, h8, h24⟩ := step2 h
  obtain ⟨_, _, _, _, a0_6, _, _, _⟩ := step2 (h.step 0)
  simp only [action, term, twist, formCase2, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, mul_zero, one_mul, zero_add, add_zero, neg_zero, sub_zero, zero_sub, left, right,
    Fin.isValue, Bool.false_eq_true, ↓reduceIte,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    h0, h3, h5, h7, h24] at a0_6
  have h4 : z (2, true) = 0 := by linear_combination -a0_6
  have h2 : z (1, false) = 0 := h24.trans h4
  exact value_eq_zero_of_free9 h h0 h1 h2 h3 h4 h5 h6 h7 h8
lemma case2b_base {t s12 s22 : K} {z : Value K}
    (h : Hidden (formCase2 1 t 0 (t ^ 2) s12 s22) z) :
    z (1, false) = z (2, true) ∧
    z (2, false) = t * z (0, false) ∧
    z (3, false) = 2 * t * z (2, true) - t ^ 2 * z (0, true) ∧
    z (5, false) = -3 * z (0, false) - s12 * z (0, true) + t * z (4, true) ∧
    s12 * (z (2, true) - t * z (0, true)) = 0 := by
  obtain ⟨h1t, h3t, h5t⟩ := obs_elim h
  have d1 := obs1_eq h 2 0
  have d2_0 := obs2_eq h 0 2 0
  have d2_1 := obs2_eq h 1 2 0
  have d2_2 := obs2_eq h 2 2 0
  have d3_10 := obs3_eq h 0 1 2 0
  simp only [observe, action, term, twist, formCase2, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul, left, right,
    fstCol, sndCol, Fin.isValue, Bool.false_eq_true, ↓reduceIte,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    h1t, h3t, h5t] at d1 d2_0 d2_1 d2_2 d3_10
  have h24 : z (1, false) = z (2, true) := by linear_combination -d1
  have h30 : z (2, false) = t * z (0, false) := by
    linear_combination -(1 / 4 : K) * d3_10 + (1 / 4 : K) * s12 * h24
  have h5 : z (3, false) = 2 * t * z (2, true) - t ^ 2 * z (0, true) := by
    linear_combination -d2_0
  have h8 : z (5, false) = -3 * z (0, false) - s12 * z (0, true) + t * z (4, true) := by
    linear_combination -d2_1
  have h12 : s12 * (z (2, true) - t * z (0, true)) = 0 := by
    linear_combination -d2_2 + t * d2_1 - 3 * h30
  exact ⟨h24, h30, h5, h8, h12⟩
lemma case2b_zero {t s12 s22 : K} {z : Value K}
    (h : Hidden (formCase2 1 t 0 (t ^ 2) s12 s22) z) : z = 0 := by
  by_cases ht : t = 0
  · subst ht
    have sub0 {w : Value K} (hw : Hidden (formCase2 1 0 0 (0 ^ 2) s12 s22) w) :
        w (1, false) = w (2, true) ∧ w (2, false) = 0 ∧ w (3, false) = 0 ∧
        w (5, false) = -3 * w (0, false) - s12 * w (0, true) ∧
        s12 * w (2, true) = 0 ∧ s12 * w (0, false) = 0 ∧ s12 * w (0, true) = 0 ∧
        3 * w (0, true) + s22 * w (2, true) - 5 * w (4, false) - s12 * w (4, true) = 0 := by
      obtain ⟨h1t, h3t, h5t⟩ := obs_elim hw
      obtain ⟨h24, h30, h5, h8, h12⟩ := case2b_base hw
      simp only [zero_mul, mul_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, add_zero] at h30 h5 h8 h12
      have d3_11 := obs3_eq hw 1 1 2 0
      have d3_12 := obs3_eq hw 2 1 2 0
      obtain ⟨_, a1_30, _, _, _⟩ := case2b_base (hw.step 1)
      simp only [observe, action, term, twist, formCase2, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul, left, right,
        fstCol, sndCol, Fin.isValue, Bool.false_eq_true,
        ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_pow (by norm_num : 2 ≠ 0), h1t, h3t, h5t, h24, h30, h5, h8] at d3_11 d3_12 a1_30
      have hs0 : s12 * w (0, false) = 0 := by linear_combination -a1_30
      have hs1 : s12 * w (0, true) = 0 := by
        by_cases h12' : s12 = 0
        · simp [h12']
        · have hs12 : s12 ^ 2 * w (0, true) = 0 := by linear_combination d3_12 - 4 * hs0
          exact mul_left_cancel₀ h12' (by linear_combination hs12)
      have hd11 : 3 * w (0, true) + s22 * w (2, true) - 5 * w (4, false) - s12 * w (4, true) = 0 := by
        linear_combination d3_11
      exact ⟨h24, h30, h5, h8, h12, hs0, hs1, hd11⟩
    by_cases hs12 : s12 = 0
    · subst hs12
      have step_diag {w : Value K} (hw : Hidden (formCase2 1 0 0 (0 ^ 2) 0 s22) w) :
          w (0, false) = 0 ∧ w (1, false) = 0 ∧ w (2, false) = 0 ∧ w (2, true) = 0 ∧
          w (3, false) = 0 ∧ w (4, true) = 0 ∧ w (5, false) = 0 ∧
          5 * w (4, false) = 3 * w (0, true) := by
        obtain ⟨h1t, h3t, h5t⟩ := obs_elim hw
        obtain ⟨h24, h30, h5, h8, _, _, _, hd11⟩ := sub0 hw
        simp only [zero_mul, sub_zero] at h8 hd11
        obtain ⟨_, _, _, _, _, _, _, a0_11⟩ := sub0 (hw.step 0)
        obtain ⟨_, _, _, _, _, _, _, a1_11⟩ := sub0 (hw.step 1)
        obtain ⟨_, _, _, _, _, _, _, a2_11⟩ := sub0 (hw.step 2)
        simp only [action, term, twist, formCase2, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul, left, right,
          Fin.isValue, Bool.false_eq_true,
          ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          zero_pow (by norm_num : 2 ≠ 0), h1t, h3t, h5t, h24, h30, h5, h8] at a0_11 a1_11 a2_11
        have h4 : w (2, true) = 0 := by linear_combination (1 / 8 : K) * a0_11
        have h0 : w (0, false) = 0 := by linear_combination (1 / 12 : K) * a2_11
        have h7 : w (4, true) = 0 := by linear_combination (1 / 8 : K) * a1_11 - (1 / 2 : K) * s22 * h0
        have h2 : w (1, false) = 0 := h24.trans h4
        have h8' : w (5, false) = 0 := by linear_combination h8 - 3 * h0
        have h61 : 5 * w (4, false) = 3 * w (0, true) := by linear_combination -hd11 + s22 * h4
        exact ⟨h0, h2, h30, h4, h5, h7, h8', h61⟩
      obtain ⟨h1t, h3t, h5t⟩ := obs_elim h
      obtain ⟨h0, h2, h3, h4, h5, h7, h8, h61⟩ := step_diag h
      obtain ⟨a1_0, _, _, _, _, _, _, _⟩ := step_diag (h.step 1)
      simp only [action, term, twist, formCase2, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, mul_zero, one_mul, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul, left, right,
        Fin.isValue, Bool.false_eq_true,
        ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_pow (by norm_num : 2 ≠ 0), h0, h2, h8] at a1_0
      have h16 : z (4, false) = z (0, true) := by linear_combination a1_0
      have h1 : z (0, true) = 0 := by linear_combination (1 / 2 : K) * (h61 - 5 * h16)
      have h6 : z (4, false) = 0 := h16.trans h1
      exact value_eq_zero_of_free9 h h0 h1 h2 h3 h4 h5 h6 h7 h8
    · have kill05 {w : Value K} (hw : Hidden (formCase2 1 0 0 (0 ^ 2) s12 s22) w) :
          w (0, false) = 0 ∧ w (0, true) = 0 ∧ w (1, false) = 0 ∧ w (2, false) = 0 ∧
          w (2, true) = 0 ∧ w (3, false) = 0 ∧ w (5, false) = 0 := by
        obtain ⟨h24, h30, h5, h8, h12, hs0, hs1, _⟩ := sub0 hw
        have h4 : w (2, true) = 0 := (mul_eq_zero.mp h12).resolve_left hs12
        have h0 : w (0, false) = 0 := (mul_eq_zero.mp hs0).resolve_left hs12
        have h1 : w (0, true) = 0 := (mul_eq_zero.mp hs1).resolve_left hs12
        have h2 : w (1, false) = 0 := h24.trans h4
        have h8' : w (5, false) = 0 := by linear_combination h8 - 3 * h0 - s12 * h1
        exact ⟨h0, h1, h2, h30, h4, h5, h8'⟩
      obtain ⟨h1t, h3t, h5t⟩ := obs_elim h
      obtain ⟨h0, h1, h2, h3, h4, h5, h8⟩ := kill05 h
      obtain ⟨a1_0, a1_1, _, _, _, _, _⟩ := kill05 (h.step 1)
      simp only [action, term, twist, formCase2, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul, left, right,
        Fin.isValue, Bool.false_eq_true,
        ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_pow (by norm_num : 2 ≠ 0), h1t, h5t, h0, h1, h2, h8] at a1_0 a1_1
      have h6 : z (4, false) = 0 := by linear_combination a1_0
      have h7 : z (4, true) = 0 := by linear_combination a1_1
      exact value_eq_zero_of_free9 h h0 h1 h2 h3 h4 h5 h6 h7 h8
  · have step_t0 {u : Value K} (hu : Hidden (formCase2 1 t 0 (t ^ 2) s12 s22) u) :
        u (1, false) = t * u (0, true) ∧ u (2, true) = t * u (0, true) ∧
        u (2, false) = t * u (0, false) ∧ u (3, false) = t ^ 2 * u (0, true) ∧
        u (5, false) = -3 * u (0, false) - s12 * u (0, true) + t * u (4, true) ∧
        s12 * u (0, false) = t * u (0, true) := by
      obtain ⟨h1t, h3t, h5t⟩ := obs_elim hu
      obtain ⟨h24, h30, h5, h8, _⟩ := case2b_base hu
      obtain ⟨_, a1_30, _, _, _⟩ := case2b_base (hu.step 1)
      obtain ⟨_, a2_30, _, _, _⟩ := case2b_base (hu.step 2)
      simp only [action, term, twist, formCase2, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul, left, right,
        Fin.isValue, Bool.false_eq_true,
        ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        h24, h30, h5, h8] at a1_30 a2_30
      have hs0 : s12 * u (0, false) = t * u (0, true) := by linear_combination -a1_30
      have h41 : u (2, true) = t * u (0, true) := by
        apply mul_left_cancel₀ (mul_ne_zero two_ne_zero ht)
        linear_combination a2_30 - t * a1_30
      have h21 : u (1, false) = t * u (0, true) := h24.trans h41
      have h5' : u (3, false) = t ^ 2 * u (0, true) := by linear_combination h5 + 2 * t * h41
      exact ⟨h21, h41, h30, h5', h8, hs0⟩
    have step_t1 {u : Value K} (hu : Hidden (formCase2 1 t 0 (t ^ 2) s12 s22) u) :
        u (1, false) = t * u (0, true) ∧ u (2, true) = t * u (0, true) ∧
        u (2, false) = t * u (0, false) ∧ u (3, false) = t ^ 2 * u (0, true) ∧
        u (5, false) = -3 * u (0, false) - s12 * u (0, true) + t * u (4, true) ∧
        s12 * u (0, false) = t * u (0, true) ∧
        u (0, false) = -s12 * u (0, true) ∧
        3 * u (0, true) - 5 * u (4, false) - s12 * u (4, true) = 0 ∧
        s12 * u (4, false) - s12 * u (0, true) - t * u (4, true) = 0 := by
      obtain ⟨h1t, h3t, h5t⟩ := obs_elim hu
      obtain ⟨h21, h41, h30, h5', h8, hs0⟩ := step_t0 hu
      have d3_11 := obs3_eq hu 1 1 2 0
      obtain ⟨_, a1_41, _, _, _, a1_s0⟩ := step_t0 (hu.step 1)
      simp only [observe, action, term, twist, formCase2, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul, left, right,
        fstCol, sndCol, Fin.isValue, Bool.false_eq_true,
        ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        h1t, h3t, h5t, h21, h41, h30, h5', h8] at d3_11 a1_41 a1_s0
      have h01 : u (0, false) = -s12 * u (0, true) := by linear_combination -a1_41
      have hd11 : 3 * u (0, true) - 5 * u (4, false) - s12 * u (4, true) = 0 := by
        linear_combination d3_11
      have ha1s : s12 * u (4, false) - s12 * u (0, true) - t * u (4, true) = 0 := by
        linear_combination a1_s0
      exact ⟨h21, h41, h30, h5', h8, hs0, h01, hd11, ha1s⟩
    by_cases hsum : t + s12 ^ 2 = 0
    · have hs12 : s12 ≠ 0 := by
        intro hz; apply ht; linear_combination hsum - hz * s12
      have ht_eq : t = -s12 ^ 2 := by linear_combination hsum
      have line_rel {u : Value K} (hu : Hidden (formCase2 1 t 0 (t ^ 2) s12 s22) u) :
          u (0, true) = 2 * u (4, false) ∧ s12 * u (4, true) = u (4, false) ∧
          u (0, false) = -2 * s12 * u (4, false) ∧
          u (1, false) = 2 * t * u (4, false) ∧ u (2, true) = 2 * t * u (4, false) ∧
          u (2, false) = -2 * t * s12 * u (4, false) ∧ u (3, false) = 2 * t ^ 2 * u (4, false) ∧
          u (5, false) = 4 * s12 * u (4, false) + t * u (4, true) := by
        obtain ⟨h21, h41, h30, h5', h8, _, h01, hd11, ha1s⟩ := step_t1 hu
        have h16 : u (0, true) = 2 * u (4, false) := by
          apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hs12)
          linear_combination s12 * hd11 + ha1s + u (4, true) * hsum
        have h76 : s12 * u (4, true) = u (4, false) := by linear_combination -hd11 + 3 * h16
        refine ⟨h16, h76, by linear_combination h01 - s12 * h16,
          by linear_combination h21 + t * h16, by linear_combination h41 + t * h16,
          by linear_combination h30 + t * h01 - t * s12 * h16,
          by linear_combination h5' + t ^ 2 * h16,
          by linear_combination h8 - 3 * h01 + 2 * s12 * h16⟩
      obtain ⟨h1t, h3t, h5t⟩ := obs_elim h
      obtain ⟨h16, h76, h06, h26, h46, h36, h56, h86⟩ := line_rel h
      obtain ⟨a0_16, _, _, _, _, _, _, _⟩ := line_rel (h.step 0)
      simp only [action, term, twist, formCase2, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, zero_add, add_zero, neg_zero, sub_zero, neg_one_mul, left, right,
        Fin.isValue, Bool.false_eq_true,
        ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        h1t, h3t, h16, h06, h26, h46, h36, h56] at a0_16
      have h6 : z (4, false) = 0 := by
        have h8s : (-8 : K) * s12 ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hs12)
        apply mul_left_cancel₀ h8s
        rw [ht_eq] at a0_16
        linear_combination a0_16
      have h7 : z (4, true) = 0 := (mul_eq_zero.mp (h76.trans h6)).resolve_left hs12
      exact value_eq_zero_of_free9 h
        (by linear_combination h06 - 2 * s12 * h6)
        (by linear_combination h16 + 2 * h6)
        (by linear_combination h26 + 2 * t * h6)
        (by linear_combination h36 - 2 * t * s12 * h6)
        (by linear_combination h46 + 2 * t * h6)
        (by linear_combination h56 + 2 * t ^ 2 * h6)
        h6 h7 (by linear_combination h86 + 4 * s12 * h6 + t * h7)
    · have kill_t {u : Value K} (hu : Hidden (formCase2 1 t 0 (t ^ 2) s12 s22) u) :
          u (0, false) = 0 ∧ u (0, true) = 0 ∧ u (1, false) = 0 ∧ u (2, false) = 0 ∧
          u (2, true) = 0 ∧ u (3, false) = 0 ∧ u (5, false) = t * u (4, true) := by
        obtain ⟨h21, h41, h30, h5', h8, hs0, h01, _, _⟩ := step_t1 hu
        have h1 : u (0, true) = 0 := by
          apply mul_left_cancel₀ hsum
          linear_combination -hs0 + s12 * h01
        have h0 : u (0, false) = 0 := by linear_combination h01 - s12 * h1
        exact ⟨h0, h1, by linear_combination h21 + t * h1, by linear_combination h30 + t * h0,
          by linear_combination h41 + t * h1, by linear_combination h5' + t ^ 2 * h1,
          by linear_combination h8 - 3 * h0 - s12 * h1⟩
      obtain ⟨h1t, h3t, h5t⟩ := obs_elim h
      obtain ⟨h0, h1, h2, h3, h4, h5, h8⟩ := kill_t h
      obtain ⟨a1_0, a1_1, _, _, _, _, _⟩ := kill_t (h.step 1)
      simp only [action, term, twist, formCase2, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul, left, right,
        Fin.isValue, Bool.false_eq_true,
        ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        h1t, h5t, h0, h1, h2, h8] at a1_0 a1_1
      have h6 : z (4, false) = 0 := by linear_combination a1_0
      have h7 : z (4, true) = 0 := by linear_combination a1_1
      exact value_eq_zero_of_free9 h h0 h1 h2 h3 h4 h5 h6 h7 (by linear_combination h8 + t * h7)
lemma Qmat_formCase2 (s00 s01 s02 s11 s12 s22 : K) :
    Qmat (formCase2 s00 s01 s02 s11 s12 s22) =
      fun i j => match j with | 0 => (![1, 0, 0] : H → K) i | 1 => 0 | 2 => (![0, 1, 0] : H → K) i := by
  have hS : ∀ i j : H, (!![s00, s01, s02; s01, s11, s12; s02, s12, s22] : Matrix H H K) i j =
      (!![s00, s01, s02; s01, s11, s12; s02, s12, s22] : Matrix H H K) j i := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  rw [formCase2, Qmat_buildForm _ _ _ _ hS]
  ext i j; fin_cases i <;> fin_cases j <;> rfl
lemma Smat_formCase2 (s00 s01 s02 s11 s12 s22 : K) :
    Smat (formCase2 s00 s01 s02 s11 s12 s22) =
      !![s00, s01, s02; s01, s11, s12; s02, s12, s22] :=
  Smat_buildForm _ _ _ _ (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
theorem case2_standard {s00 s01 s02 s11 s12 s22 : K} {z : Value K}
    (h : Hidden (formCase2 s00 s01 s02 s11 s12 s22) z) (hne : z ≠ 0) :
    s00 = 0 ∧ s01 = 0 ∧ s11 = 0 := by
  by_contra hnot
  by_cases hdet : s00 * s11 - s01 ^ 2 ≠ 0
  · let u := (-s02 * s11 + s01 * s12) / (s00 * s11 - s01 ^ 2)
    let v := (s01 * s02 - s00 * s12) / (s00 * s11 - s01 ^ 2)
    let G : Matrix H H K := !![1, 0, 0; 0, 1, 0; u, v, 1]
    have hG : G.det ≠ 0 := by simp [G, Matrix.det_fin_three]
    let Ω₀ := formCase2 s00 s01 s02 s11 s12 s22
    have hs₀ : skew Ω₀ := buildForm_skew _ _ _ _
    have hΩ : conjG G Ω₀ = formCase2 s00 s01 0 s11 0
        (s22 + 2 * u * s02 + 2 * v * s12 + u ^ 2 * s00 + 2 * u * v * s01 + v ^ 2 * s11) := by
      apply eq_buildForm_of_Qmat_Smat (conjG_skew G hs₀)
      · intro i; rw [Qmat_conjG G hs₀, Matrix.mul_apply, Fin.sum_univ_three]
        simp only [Ω₀, Qmat_formCase2]
        fin_cases i <;> simp [G, cofG, nxt, prv]
      · intro i; rw [Qmat_conjG G hs₀, Matrix.mul_apply, Fin.sum_univ_three]
        simp only [Ω₀, Qmat_formCase2]
        fin_cases i <;> simp [G, cofG, nxt, prv]
      · intro i; rw [Qmat_conjG G hs₀, Matrix.mul_apply, Fin.sum_univ_three]
        simp only [Ω₀, Qmat_formCase2]
        fin_cases i <;> simp [G, cofG, nxt, prv]
      · rw [Smat_conjG G hs₀]
        have hu : u * (s00 * s11 - s01 ^ 2) = -s02 * s11 + s01 * s12 := div_mul_cancel₀ _ hdet
        have hv : v * (s00 * s11 - s01 ^ 2) = s01 * s02 - s00 * s12 := div_mul_cancel₀ _ hdet
        ext i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Ω₀, Smat_formCase2]
        fin_cases i <;> fin_cases j <;>
          simp only [G, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons] <;>
          first
          | ring1
          | (apply mul_right_cancel₀ hdet; linear_combination s00 * hu + s01 * hv)
          | (apply mul_right_cancel₀ hdet; linear_combination s01 * hu + s11 * hv)
    have hz' := hidden_conjG G hs₀ h
    rw [hΩ] at hz'
    exact actValG_ne_zero hG hne (case2a_zero hdet hz')
  · push Not at hdet
    have hnz : s00 ≠ 0 ∨ s11 ≠ 0 := by
      by_contra h0; push Not at h0
      have h01 : s01 = 0 := sq_eq_zero_iff.mp (by linear_combination -hdet + h0.1 * s11 : s01 ^ 2 = 0)
      exact hnot ⟨h0.1, h01, h0.2⟩
    have kill_s00_ne {a00 a01 a02 a11 a12 a22 : K} (ha00 : a00 ≠ 0) (hd : a00 * a11 - a01 ^ 2 = 0)
        {w : Value K} (hw : Hidden (formCase2 a00 a01 a02 a11 a12 a22) w) : w = 0 := by
      let u := -a02 / a00
      let G : Matrix H H K := !![1, 0, 0; 0, 1, 0; u * a00, 0, a00]
      have hG : G.det ≠ 0 := by simp [G, Matrix.det_fin_three, ha00]
      let Ω₀ := formCase2 a00 a01 a02 a11 a12 a22
      have hs₀ : skew Ω₀ := buildForm_skew _ _ _ _
      let t := a01 / a00
      let b12 := u * a01 + a12
      let b22 := a00 * (a22 + 2 * u * a02 + u ^ 2 * a00)
      have hΩ : a00⁻¹ • conjG G Ω₀ = formCase2 1 t 0 (t ^ 2) b12 b22 := by
        apply eq_buildForm_of_Qmat_Smat (skew_smul _ (conjG_skew G hs₀))
        · intro i; rw [Qmat_smul, Qmat_conjG G hs₀, Matrix.smul_apply, smul_eq_mul,
            Matrix.mul_apply, Fin.sum_univ_three]
          simp only [Ω₀, Qmat_formCase2]
          fin_cases i <;> simp [G, cofG, nxt, prv, ha00]
        · intro i; rw [Qmat_smul, Qmat_conjG G hs₀, Matrix.smul_apply, smul_eq_mul,
            Matrix.mul_apply, Fin.sum_univ_three]
          simp only [Ω₀, Qmat_formCase2]
          fin_cases i <;> simp [G, cofG, nxt, prv]
        · intro i; rw [Qmat_smul, Qmat_conjG G hs₀, Matrix.smul_apply, smul_eq_mul,
            Matrix.mul_apply, Fin.sum_univ_three]
          simp only [Ω₀, Qmat_formCase2]
          fin_cases i <;> simp [G, cofG, nxt, prv, ha00]
        · rw [Smat_smul, Smat_conjG G hs₀]
          ext i j
          simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
            Fin.sum_univ_three, Ω₀, Smat_formCase2]
          fin_cases i <;> fin_cases j <;>
            simp only [G, u, t, b12, b22, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
              Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons] <;>
            field_simp <;> first | ring1 | linear_combination hd
      have hw' : Hidden (a00⁻¹ • conjG G Ω₀) (actValG G w) := by
        simpa using (hidden_conjG G hs₀ hw).scale a00⁻¹ 1
      rw [hΩ] at hw'
      by_contra hwn
      exact actValG_ne_zero hG hwn (case2b_zero hw')
    rcases hnz with hs00 | hs11
    · exact hne (kill_s00_ne hs00 hdet h)
    · let G : Matrix H H K := !![0, 1, 0; 1, 0, 0; 0, 0, -1]
      have hG : G.det ≠ 0 := by simp [G, Matrix.det_fin_three]
      let Ω₀ := formCase2 s00 s01 s02 s11 s12 s22
      have hs₀ : skew Ω₀ := buildForm_skew _ _ _ _
      let Ω₁ := conjH 0 1 (-1) 0 (conjG G Ω₀)
      have hΩ₁ : Ω₁ = formCase2 s11 s01 (-s12) s00 (-s02) s22 := by
        apply eq_buildForm_of_Qmat_Smat (conjH_skew 0 1 (-1) 0 (conjG_skew G hs₀))
        · intro i; rw [Qmat_conjH 0 1 (-1) 0 (conjG_skew G hs₀), Qmat_conjG G hs₀]
          simp only [Matrix.mul_apply, Fin.sum_univ_three]
          simp only [Ω₀, Qmat_formCase2]
          fin_cases i <;> simp [G, cofG, MH, nxt, prv]
        · intro i; rw [Qmat_conjH 0 1 (-1) 0 (conjG_skew G hs₀), Qmat_conjG G hs₀]
          simp only [Matrix.mul_apply, Fin.sum_univ_three]
          simp only [Ω₀, Qmat_formCase2]
          fin_cases i <;> simp [G, cofG, MH, nxt, prv]
        · intro i; rw [Qmat_conjH 0 1 (-1) 0 (conjG_skew G hs₀), Qmat_conjG G hs₀]
          simp only [Matrix.mul_apply, Fin.sum_univ_three]
          simp only [Ω₀, Qmat_formCase2]
          fin_cases i <;> simp [G, cofG, MH, nxt, prv]
        · rw [Smat_conjH 0 1 (-1) 0 (conjG_skew G hs₀), Smat_conjG G hs₀]
          ext i j
          simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
            Fin.sum_univ_three, Ω₀, Smat_formCase2]
          fin_cases i <;> fin_cases j <;> simp [G]
      have hz₁ : Hidden Ω₁ (actValH 0 1 (-1) 0 (actValG G z)) :=
        hidden_conjH 0 1 (-1) 0 (conjG_skew G hs₀) (hidden_conjG G hs₀ h)
      rw [hΩ₁] at hz₁
      have hdet' : s11 * s00 - s01 ^ 2 = 0 := by linear_combination hdet
      have hzero := kill_s00_ne hs11 hdet' hz₁
      have hdetH : (0 : K) * 0 - 1 * (-1) ≠ 0 := by norm_num
      exact actValH_ne_zero hdetH (actValG_ne_zero hG hne) hzero

/-- Complete Case 2 classification over an algebraically closed field of characteristic zero. -/
theorem case2_classification [IsAlgClosed K] {Ω : Form K} (hs : skew Ω)
    {z : Value K} (hz : Hidden Ω z) (hne : z ≠ 0)
    (hdet : (Qmat Ω).det = 0) (hnr : ¬IsotropicRoot Ω) : Planar4 Ω := by
  obtain ⟨p, hp_ne, hp_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hp_eq (i : H) : p 0 * (extract false Ω).1 i + p 1 * axial (extract false Ω).2.1 i +
      p 2 * (extract false Ω).2.2 i = 0 := by
    have := congrFun hp_mul i
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Qmat, Pi.zero_apply] at this
    linear_combination this
  -- Discriminant p1^2 - p0*p2 must be nonzero (otherwise IsotropicRoot Ω!)
  have hdisc : p 1 ^ 2 - p 0 * p 2 ≠ 0 := by
    intro hd
    apply hnr
    by_cases hp0 : p 0 = 0
    · have hp1 : p 1 = 0 := sq_eq_zero_iff.mp (by linear_combination hd + hp0 * p 2 : p 1 ^ 2 = 0)
      have hp2 : p 2 ≠ 0 := by
        intro h2; apply hp_ne; funext i; fin_cases i <;> simp [hp0, hp1, h2]
      refine ⟨0, 1, Or.inr one_ne_zero, fun i => ?_⟩
      have hi := hp_eq i
      simp only [hp0, hp1, zero_mul, zero_add] at hi
      have hC : (extract false Ω).2.2 i = 0 := (mul_eq_zero.mp hi).resolve_left hp2
      simp [hC]
    · refine ⟨p 0, p 1, Or.inl hp0, fun i => ?_⟩
      linear_combination p 0 * hp_eq i + hd * (extract false Ω).2.2 i
  -- Choose H = [[a, b], [c, d]] with det H ≠ 0 and col 1 of MH = (p 0, p 1, p 2)!
  obtain ⟨a, b, c, d, hdetH, hc0, hc1, hc2⟩ :
      ∃ a b c d : K, a * d - b * c ≠ 0 ∧
        -2 * a * c = p 0 ∧ a * d + b * c = p 1 ∧ -2 * b * d = p 2 := by
    by_cases hp0 : p 0 = 0
    · have hp1 : p 1 ≠ 0 := by
        intro h1; apply hdisc; simp [hp0, h1]
      refine ⟨1, -p 2 / (2 * p 1), 0, p 1, by simp [hp1], by simp [hp0], by simp, ?_⟩
      field_simp [hp1]
    · obtain ⟨δ, hδ⟩ := exists_sq_eq (p 1 ^ 2 - p 0 * p 2)
      have hδne : δ ≠ 0 := fun h0 => hdisc (by rw [← hδ, h0]; ring)
      refine ⟨1, (δ - p 1) / p 0, -p 0 / 2, (p 1 + δ) / 2, ?_, ?_, ?_, ?_⟩
      · have heq : 1 * ((p 1 + δ) / 2) - (δ - p 1) / p 0 * (-p 0 / 2) = δ := by
          field_simp [hp0]; ring
        rw [heq]; exact hδne
      · ring
      · field_simp [hp0]; ring
      · field_simp [hp0]; linear_combination -hδ
  let Ω₁ := conjH a b c d Ω
  have hs₁ : skew Ω₁ := conjH_skew a b c d hs
  have hz₁ : Hidden Ω₁ (actValH a b c d z) := hidden_conjH a b c d hs hz
  have hne₁ : actValH a b c d z ≠ 0 := actValH_ne_zero hdetH hne
  let A₁ : H → K := fun i => Qmat Ω₁ i 0
  let C₁ : H → K := fun i => Qmat Ω₁ i 2
  have hax₁ (i : H) : Qmat Ω₁ i 1 = 0 := by
    rw [Qmat_conjH a b c d hs]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, MH, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hc0, hc1, hc2]
    have hi := hp_eq i
    simp only [Qmat]
    linear_combination hi
  -- Cross product v = A₁ × C₁ must be nonzero (otherwise A₁, C₁ linearly dependent → IsotropicRoot Ω!)
  let v : H → K := fun i => A₁ (nxt i) * C₁ (prv i) - A₁ (prv i) * C₁ (nxt i)
  have hv_ne : v ≠ 0 := by
    intro hv0
    -- A₁ × C₁ = 0 implies ∃ α β, (α ≠ 0 ∨ β ≠ 0) ∧ α A₁ + β C₁ = 0
    have hdep : ∃ α β : K, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ i, α * A₁ i + β * C₁ i = 0 := by
      by_cases hA0 : ∀ i, A₁ i = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, fun i => by simp [hA0 i]⟩
      · push Not at hA0
        obtain ⟨k, hk⟩ := hA0
        refine ⟨-C₁ k, A₁ k, Or.inr hk, fun i => ?_⟩
        have h0 := congrFun hv0 0; have h1 := congrFun hv0 1; have h2 := congrFun hv0 2
        simp [v, nxt, prv] at h0 h1 h2
        fin_cases k <;> fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          first
          | ring1
          | linear_combination h0
          | linear_combination -h0
          | linear_combination h1
          | linear_combination -h1
          | linear_combination h2
          | linear_combination -h2
    obtain ⟨α, β, hab, hlin⟩ := hdep
    obtain ⟨s, hs_sq⟩ := exists_sq_eq α
    obtain ⟨t, ht_sq⟩ := exists_sq_eq β
    have hst : s ≠ 0 ∨ t ≠ 0 := by
      rcases hab with hα | hβ
      · exact Or.inl fun h0 => hα (by rw [← hs_sq, h0]; ring)
      · exact Or.inr fun h0 => hβ (by rw [← ht_sq, h0]; ring)
    let s' := a * s - c * t
    let t' := -b * s + d * t
    have hst' : s' ≠ 0 ∨ t' ≠ 0 := by
      by_contra h0; push Not at h0
      rcases hst with hs0 | ht0
      · exact hs0 (mul_left_cancel₀ hdetH (by linear_combination d * h0.1 + c * h0.2))
      · exact ht0 (mul_left_cancel₀ hdetH (by linear_combination b * h0.1 + a * h0.2))
    apply hnr
    refine ⟨s', t', hst', fun i => ?_⟩
    have h1 := hlin i
    rw [← hs_sq, ← ht_sq] at h1
    have h0' := hax₁ i
    have hQ1 : Qmat Ω₁ = Qmat Ω * MH a b c d := Qmat_conjH a b c d hs
    have hA_eq : A₁ i = (Qmat Ω * MH a b c d) i 0 := congrFun (congrFun hQ1 i) 0
    have hB_eq : (Qmat Ω * MH a b c d) i 1 = 0 := by rw [← hQ1]; exact h0'
    have hC_eq : C₁ i = (Qmat Ω * MH a b c d) i 2 := congrFun (congrFun hQ1 i) 2
    rw [Matrix.mul_apply, Fin.sum_univ_three] at hA_eq hB_eq hC_eq
    simp [MH, Qmat] at hA_eq hB_eq hC_eq
    linear_combination h1 - s ^ 2 * hA_eq + s * t * hB_eq - t ^ 2 * hC_eq
  -- Pick k with v k ≠ 0, form P = [A₁, C₁, e_k] with det P = v k ≠ 0, and set G = Pᵀ!
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv_ne
  let P : Matrix H H K := fun i j =>
    match j with
    | 0 => A₁ i
    | 1 => C₁ i
    | 2 => if i = k then 1 else 0
  have hPdet : P.det = v k := by
    rw [Matrix.det_fin_three]
    fin_cases k <;> simp [P, v, nxt, prv] <;> ring
  have hPne : P.det ≠ 0 := by rw [hPdet]; exact hk
  let G : Matrix H H K := Pᵀ
  have hGne : G.det ≠ 0 := by rw [Matrix.det_transpose]; exact hPne
  let Ω₂ := P.det⁻¹ • conjG G Ω₁
  have hQ₂_cols : (∀ i, Qmat Ω₂ i 0 = (![1, 0, 0] : H → K) i) ∧
      (∀ i, Qmat Ω₂ i 1 = (![0, 0, 0] : H → K) i) ∧
      (∀ i, Qmat Ω₂ i 2 = (![0, 1, 0] : H → K) i) := by
    have hmul : cofG G * P = P.det • (1 : Matrix H H K) := by
      simpa [G, Matrix.det_transpose] using cofG_mul_transpose G
    have hcol0 (i : H) : (cofG G * Qmat Ω₁) i 0 = P.det * (![1, 0, 0] : H → K) i := by
      have h := congrFun (congrFun hmul i) 0
      rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul] at h
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      have hP0 (r : H) : P r 0 = Qmat Ω₁ r 0 := rfl
      rw [hP0 0, hP0 1, hP0 2] at h
      fin_cases i <;> simpa [Matrix.one_apply] using h
    have hcol1 (i : H) : (cofG G * Qmat Ω₁) i 1 = 0 := by
      simp only [Matrix.mul_apply, hax₁, mul_zero, Finset.sum_const_zero]
    have hcol2 (i : H) : (cofG G * Qmat Ω₁) i 2 = P.det * (![0, 1, 0] : H → K) i := by
      have h := congrFun (congrFun hmul i) 1
      rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul] at h
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      have hP1 (r : H) : P r 1 = Qmat Ω₁ r 2 := rfl
      rw [hP1 0, hP1 1, hP1 2] at h
      fin_cases i <;> simpa [Matrix.one_apply] using h
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · rw [Qmat_smul, Qmat_conjG G hs₁, Matrix.smul_apply, smul_eq_mul, hcol0 i, inv_mul_cancel_left₀ hPne]
    · rw [Qmat_smul, Qmat_conjG G hs₁, Matrix.smul_apply, smul_eq_mul, hcol1 i, mul_zero]
      fin_cases i <;> rfl
    · rw [Qmat_smul, Qmat_conjG G hs₁, Matrix.smul_apply, smul_eq_mul, hcol2 i, inv_mul_cancel_left₀ hPne]
  let S₂ := Smat Ω₂
  have hΩ₂ : Ω₂ = formCase2 (S₂ 0 0) (S₂ 0 1) (S₂ 0 2) (S₂ 1 1) (S₂ 1 2) (S₂ 2 2) := by
    apply eq_buildForm_of_Qmat_Smat (skew_smul _ (conjG_skew G hs₁)) hQ₂_cols.1 hQ₂_cols.2.1 hQ₂_cols.2.2
    change Smat Ω₂ = _
    ext i j
    have hsym := Smat_symm Ω₂
    fin_cases i <;> fin_cases j <;> simp [S₂, hsym 1 0, hsym 2 0, hsym 2 1]
  have hz₂ : Hidden Ω₂ (actValG G (actValH a b c d z)) := by
    simpa [Ω₂] using (hidden_conjG G hs₁ hz₁).scale P.det⁻¹ 1
  rw [hΩ₂] at hz₂
  obtain ⟨hs00, hs01, hs11⟩ := case2_standard hz₂ (actValG_ne_zero hGne hne₁)
  -- Translate S₂ 0 0 = S₂ 0 1 = S₂ 1 1 = 0 back to Planar4 Ω using v = A₁ × C₁!
  have hv_ortho (j : H) : ∑ i : H, v i * Qmat Ω₁ i j = 0 := by
    fin_cases j
    · change ∑ i : H, v i * Qmat Ω₁ i 0 = 0
      simp only [Fin.sum_univ_three, v, A₁, C₁, nxt, prv, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
    · change ∑ i : H, v i * Qmat Ω₁ i 1 = 0
      exact Finset.sum_eq_zero fun i _ => by rw [hax₁ i, mul_zero]
    · change ∑ i : H, v i * Qmat Ω₁ i 2 = 0
      simp only [Fin.sum_univ_three, v, A₁, C₁, nxt, prv, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have hv_Q (j : H) : ∑ i : H, v i * Qmat Ω i j = 0 := by
    -- vᵀ * Q * MH = 0 and det(MH) = (ad - bc)^3 ≠ 0 => vᵀ * Q = 0
    have hMH : (MH a b c d).det ≠ 0 := by rw [MH_det]; exact pow_ne_zero 3 hdetH
    have hprod : (fun r => ∑ i, v i * Qmat Ω i r) ᵥ* MH a b c d = 0 := by
      funext r
      have hr := hv_ortho r
      rw [Qmat_conjH a b c d hs] at hr
      simp only [vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_three, Pi.zero_apply] at hr ⊢
      linear_combination hr
    have hmul := congrArg (· ᵥ* (MH a b c d).adjugate) hprod
    rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one, zero_vecMul] at hmul
    exact (mul_eq_zero.mp (congrFun hmul j)).resolve_left hMH
  -- Check that S₂ = P.det⁻¹ • (a*d - b*c) • (Pᵀ * S * P)
  have hS₂_eq : S₂ = (P.det⁻¹ * (a * d - b * c)) • (Pᵀ * Smat Ω * P) := by
    simp only [S₂, Ω₂, Ω₁, Smat_smul, Smat_conjG G hs₁, Smat_conjH a b c d hs, G,
      Matrix.transpose_transpose, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have hquad_S (c0 c1 : K) :
      let u : H → K := fun i => c0 * A₁ i + c1 * C₁ i
      ∑ i : H, ∑ j : H, u i * Smat Ω i j * u j = 0 := by
    intro u
    let w : H → K := ![c0, c1, 0]
    have hu (i : H) : u i = (P *ᵥ w) i := by
      simp [u, w, P, mulVec, dotProduct, Fin.sum_univ_three]; ring
    have hquad_S2 : ∑ a' : H, ∑ b' : H, w a' * S₂ a' b' * w b' = 0 := by
      have h10 : S₂ 1 0 = 0 := (Smat_symm Ω₂ 1 0).trans hs01
      simp only [Fin.sum_univ_three, w, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hs00, hs01, h10, hs11]
      ring
    have hscale : (P.det⁻¹ * (a * d - b * c)) ≠ 0 := mul_ne_zero (inv_ne_zero hPne) hdetH
    apply mul_left_cancel₀ hscale
    rw [mul_zero]
    rw [← hquad_S2, hS₂_eq]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      Fin.sum_univ_three, hu, mulVec, dotProduct]
    ring
  refine ⟨v, hv_ne, hv_Q, fun u hu => ?_⟩
  -- Express u ∈ v^⊥ as c0 • A₁ + c1 • C₁ via Cramer's rule on the nonvanishing minor v k ≠ 0!
  let c0 := (u (nxt k) * C₁ (prv k) - u (prv k) * C₁ (nxt k)) / v k
  let c1 := (A₁ (nxt k) * u (prv k) - A₁ (prv k) * u (nxt k)) / v k
  have hu_eq (i : H) : u i = c0 * A₁ i + c1 * C₁ i := by
    apply mul_left_cancel₀ hk
    have hnum : v k * (c0 * A₁ i + c1 * C₁ i) =
        (u (nxt k) * C₁ (prv k) - u (prv k) * C₁ (nxt k)) * A₁ i +
        (A₁ (nxt k) * u (prv k) - A₁ (prv k) * u (nxt k)) * C₁ i := by
      simp only [c0, c1, mul_add, ← mul_assoc, mul_div_cancel₀ _ hk]
    rw [hnum]
    simp [Fin.sum_univ_three, v, nxt, prv] at hu
    fin_cases k <;> fin_cases i <;>
      simp [v, nxt, prv] <;>
      first | ring1 | linear_combination hu
  have hS_eq : ∑ i : H, ∑ j : H, u i * (extract false Ω).2.1 i j * u j =
      ∑ i : H, ∑ j : H, u i * Smat Ω i j * u j := by
    simp only [Smat, Fin.sum_univ_three]; ring
  rw [hS_eq]
  simpa only [← hu_eq] using hquad_S c0 c1
end Case2Elim

/-! ### 4. Case 1: `det Q ≠ 0 → ScalarSL2Orbit Ω` -/
section Case1Elim
variable {K : Type} [Field K] [CharZero K]
def formCase1 (S : Matrix H H K) : Form K :=
  buildForm ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] S
lemma Qmat_formCase1 {S : Matrix H H K} (hS : ∀ i j, S i j = S j i) :
    Qmat (formCase1 S) = (1 : Matrix H H K) := by
  rw [formCase1, Qmat_buildForm _ _ _ _ hS]
  ext i j; fin_cases i <;> fin_cases j <;> simp
lemma Smat_formCase1 {S : Matrix H H K} (hS : ∀ i j, S i j = S j i) :
    Smat (formCase1 S) = S :=
  Smat_buildForm _ _ _ _ hS

/-! #### 4a. Type C: `S = [[0, 1, L], [1, -2L, 0], [L, 0, 0]]` → `z = 0` -/
def formTypeC (L : K) : Form K :=
  formCase1 !![0, 1, L; 1, -2 * L, 0; L, 0, 0]
lemma typeC_zero (L : K) {z : Value K} (h : Hidden (formTypeC L) z) : z = 0 := by
  by_cases hL : (L - 1) * (2 * L - 3) ≠ 0
  · have hL1 : L - 1 ≠ 0 := left_ne_zero_of_mul hL
    have hL3 : 2 * L - 3 ≠ 0 := right_ne_zero_of_mul hL
    obtain ⟨h1t, h3t, h5t⟩ := obs_elim h
    have d1 := obs1_eq h 2 0
    have d2_0 := obs2_eq h 0 2 0
    have d2_1 := obs2_eq h 1 2 0
    have d2_2 := obs2_eq h 2 2 0
    have d3_00 := obs3_eq h 0 0 2 0
    have d3_10 := obs3_eq h 0 1 2 0
    have d3_11 := obs3_eq h 1 1 2 0
    have d3_12 := obs3_eq h 2 1 2 0
    have d3_22 := obs3_eq h 2 2 2 0
    simp only [observe, action, term, twist, formTypeC, formCase1, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul,
      left, right, fstCol, sndCol, Fin.isValue,
      Bool.false_eq_true, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, h1t, h3t, h5t] at d1 d2_0 d2_1 d2_2 d3_00 d3_10 d3_11 d3_12 d3_22
    have h2 : z (1, false) = z (4, true) - z (2, false) := by linear_combination -d1
    have h8 : z (5, false) = 0 := by
      apply mul_left_cancel₀ hL; linear_combination -d3_22
    have h6 : z (4, false) = 0 := by
      apply mul_left_cancel₀ hL; linear_combination d3_12 + 2 * h8
    have h5 : z (3, false) = 0 := by
      apply mul_left_cancel₀ hL3; linear_combination 2 * d2_2 - (4 * L - 6) * h6 + 2 * h8
    have h37 : z (2, false) = 2 * z (4, true) := by
      apply mul_left_cancel₀ hL3; linear_combination -2 * d2_1 - 2 * h2 - 2 * h6
    have h7 : z (4, true) = 0 := by
      apply mul_left_cancel₀ hL
      linear_combination d3_11 + (L - (1 / 2 : K)) * d1 + (2 * L - 1) * h6
    have h3 : z (2, false) = 0 := by linear_combination h37 + 2 * h7
    have h2' : z (1, false) = 0 := by linear_combination h2 + h7 - h3
    have h40 : z (2, true) = 2 * z (0, false) := by
      apply mul_left_cancel₀ hL3; linear_combination 2 * d2_0 + 4 * h3 - 2 * h7
    have h0 : z (0, false) = 0 := by
      apply mul_left_cancel₀ hL
      linear_combination d3_10 - 2 * h2' - (1 - 2 * L) * h3 + h7 - ((3 / 2 : K) - 4 * L + 2 * L ^ 2) * h40
    have h4 : z (2, true) = 0 := by linear_combination h40 + 2 * h0
    have h1 : z (0, true) = 0 := by
      apply mul_left_cancel₀ hL
      linear_combination d3_00 + (2 + 2 * L) * h0 + 2 * h3 + (4 - 2 * L) * h4
    exact value_eq_zero_of_free9 h h0 h1 h2' h3 h4 h5 h6 h7 h8
  · push Not at hL
    rcases mul_eq_zero.mp hL with hL1 | hL3
    · have hLeq : L = 1 := by linear_combination hL1
      subst hLeq
      have step1 {w : Value K} (hw : Hidden (formTypeC 1) w) :
          w (0, false) = 0 ∧ w (1, false) = 0 ∧ w (2, false) = 0 ∧ w (2, true) = 0 ∧
          w (3, false) = 0 ∧ w (4, false) = 0 ∧ w (4, true) = 0 ∧ w (5, false) = 0 := by
        obtain ⟨h1t, h3t, h5t⟩ := obs_elim hw
        have d1 := obs1_eq hw 2 0
        have d2_0 := obs2_eq hw 0 2 0
        have d2_1 := obs2_eq hw 1 2 0
        have d2_2 := obs2_eq hw 2 2 0
        have d3_00 := obs3_eq hw 0 0 2 0
        have d3_01 := obs3_eq hw 1 0 2 0
        have d3_11 := obs3_eq hw 1 1 2 0
        have d3_12 := obs3_eq hw 2 1 2 0
        simp only [observe, action, term, twist, formTypeC, formCase1, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul,
          left, right, fstCol, sndCol, Fin.isValue,
          Bool.false_eq_true, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, h1t, h3t, h5t] at d1 d2_0 d2_1 d2_2 d3_00 d3_01 d3_11 d3_12
        have h8 : w (5, false) = 0 := by linear_combination -(1 / 2 : K) * d3_12
        have h6 : w (4, false) = 0 := by linear_combination -d3_11 - (1 / 2 : K) * d1
        have h7 : w (4, true) = 0 := by linear_combination -(1 / 2 : K) * (d2_0 + d3_01 - d1) - h6
        have h3 : w (2, false) = 0 := by linear_combination 2 * d2_1 - 2 * d1 + 2 * h6 + 2 * h7
        have h2 : w (1, false) = 0 := by linear_combination -d1 - h3 + h7
        have h5 : w (3, false) = 0 := by linear_combination -2 * d2_2 - 2 * h6 - 2 * h8
        have h0 : w (0, false) = 0 := by
          linear_combination -(1 / 8 : K) * d3_00 + (1 / 2 : K) * d2_0 + (3 / 4 : K) * h3 - (1 / 2 : K) * h7
        have h4 : w (2, true) = 0 := by
          linear_combination -2 * d2_0 + 2 * h0 - 4 * h3 + 2 * h7
        exact ⟨h0, h2, h3, h4, h5, h6, h7, h8⟩
      obtain ⟨h1t, h3t, h5t⟩ := obs_elim h
      obtain ⟨h0, h2, h3, h4, h5, h6, h7, h8⟩ := step1 h
      obtain ⟨_, _, _, a0_4, _, _, _, _⟩ := step1 (h.step 0)
      simp only [action, term, twist, formTypeC, formCase1, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, mul_zero, mul_one, zero_add, add_zero, neg_zero, sub_zero, neg_neg, left, right,
        Fin.isValue,
        ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        h1t, h3t, h0, h3, h4] at a0_4
      have h1 : z (0, true) = 0 := by linear_combination (1 / 2 : K) * a0_4
      exact value_eq_zero_of_free9 h h0 h1 h2 h3 h4 h5 h6 h7 h8
    · have hLeq : L = 3 / 2 := by linear_combination hL3 / 2
      subst hLeq
      have step32 {w : Value K} (hw : Hidden (formTypeC (3 / 2)) w) :
          w (1, false) = 0 ∧ w (2, false) = 0 ∧ w (3, false) = 0 ∧ w (4, false) = 0 ∧
          w (4, true) = 0 ∧ w (5, false) = 0 ∧ 5 * w (0, false) + w (2, true) = 0 := by
        obtain ⟨h1t, h3t, h5t⟩ := obs_elim hw
        have d1 := obs1_eq hw 2 0
        have d2_0 := obs2_eq hw 0 2 0
        have d2_1 := obs2_eq hw 1 2 0
        have d2_2 := obs2_eq hw 2 2 0
        have d3_00 := obs3_eq hw 0 0 2 0
        have d3_01 := obs3_eq hw 1 0 2 0
        have d3_02 := obs3_eq hw 2 0 2 0
        simp only [observe, action, term, twist, formTypeC, formCase1, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul,
          left, right, fstCol, sndCol, Fin.isValue,
          Bool.false_eq_true, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, h1t, h3t, h5t] at d1 d2_0 d2_1 d2_2 d3_00 d3_01 d3_02
        have h8 : w (5, false) = 0 := by linear_combination -d2_2
        have h73 : w (4, true) = 2 * w (2, false) := by linear_combination d2_0
        have h23 : w (1, false) = w (2, false) := by linear_combination -d1 + h73
        have h6 : w (4, false) = 0 := by linear_combination -d2_1 - h23 + h73
        have h3 : w (2, false) = 0 := by
          linear_combination -(1 / 2 : K) * (d3_01 + h23 + 2 * h6 + h73)
        have h7 : w (4, true) = 0 := by linear_combination h73 + 2 * h3
        have h2 : w (1, false) = 0 := by linear_combination h23 + h3
        have h5 : w (3, false) = 0 := by
          linear_combination -(1 / 2 : K) * d3_02 + (5 / 2 : K) * h2 + (5 / 2 : K) * h3 + 2 * h6 - (5 / 2 : K) * h7
        have h04 : 5 * w (0, false) + w (2, true) = 0 := by
          linear_combination -d3_00 - 2 * h3
        exact ⟨h2, h3, h5, h6, h7, h8, h04⟩
      obtain ⟨h1t, h3t, h5t⟩ := obs_elim h
      obtain ⟨h2, h3, h5, h6, h7, h8, h04⟩ := step32 h
      obtain ⟨_, _, _, _, a0_7, _, a0_04⟩ := step32 (h.step 0)
      simp only [action, term, twist, formTypeC, formCase1, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_one_mul, left, right,
        Fin.isValue, Bool.false_eq_true,
        ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        h1t, h3t, h2, h3, h5, h6, h7] at a0_7 a0_04
      have h4 : z (2, true) = 0 := by linear_combination (5 / 4 : K) * a0_7 - (1 / 4 : K) * h04
      have h0 : z (0, false) = 0 := by linear_combination (1 / 5 : K) * (h04 - h4)
      have h1 : z (0, true) = 0 := by linear_combination (1 / 8 : K) * a0_04 + (5 / 8 : K) * h0 - (1 / 8 : K) * h4
      exact value_eq_zero_of_free9 h h0 h1 h2 h3 h4 h5 h6 h7 h8

/-! #### 4b. Unified Diagonal-Anti-Diagonal Forms `S = [[u, 0, a], [0, b, 0], [a, 0, v]]` -/
def formDiag (u v a b : K) : Form K :=
  formCase1 !![u, 0, a; 0, b, 0; a, 0, v]

/-- Pure Block 1 predicate (`x1 = x2 = x3 = x7 = x8 = 0`). -/
def IsBlock1 (z : Value K) : Prop :=
  z (0, true) = 0 ∧ z (1, false) = 0 ∧ z (2, false) = 0 ∧ z (4, true) = 0 ∧ z (5, false) = 0

/-- Pure Block 2 predicate (`x0 = x4 = x5 = x6 = 0`). -/
def IsBlock2 (z : Value K) : Prop :=
  z (0, false) = 0 ∧ z (2, true) = 0 ∧ z (3, false) = 0 ∧ z (4, false) = 0

/-- Parity involution `σ` induced by `G = diag(1, -1, 1), H = diag(1, -1)` fixing `formDiag u v a b`. -/
def sigmaVal (z : Value K) : Value K :=
  (-1 : K) • actValH 1 0 0 (-1) (actValG !![1, 0, 0; 0, -1, 0; 0, 0, 1] z)
lemma hidden_sigmaVal {u v a b : K} {z : Value K} (h : Hidden (formDiag u v a b) z) :
    Hidden (formDiag u v a b) (sigmaVal z) := by
  let Gσ : Matrix H H K := !![1, 0, 0; 0, -1, 0; 0, 0, 1]
  have hs : skew (formDiag u v a b) := buildForm_skew _ _ _ _
  have hS : ∀ i j : H, (!![u, 0, a; 0, b, 0; a, 0, v] : Matrix H H K) i j =
      (!![u, 0, a; 0, b, 0; a, 0, v] : Matrix H H K) j i := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  have hfix : (-1 : K) • conjH 1 0 0 (-1) (conjG Gσ (formDiag u v a b)) = formDiag u v a b := by
    apply eq_buildForm_of_Qmat_Smat (skew_smul _ (conjH_skew 1 0 0 (-1) (conjG_skew Gσ hs)))
    · intro i; rw [Qmat_smul, Qmat_conjH 1 0 0 (-1) (conjG_skew Gσ hs), Qmat_conjG Gσ hs,
        formDiag, Qmat_formCase1 hS, Matrix.mul_one]
      simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_three]
      fin_cases i <;> simp [Gσ, cofG, MH, nxt, prv]
    · intro i; rw [Qmat_smul, Qmat_conjH 1 0 0 (-1) (conjG_skew Gσ hs), Qmat_conjG Gσ hs,
        formDiag, Qmat_formCase1 hS, Matrix.mul_one]
      simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_three]
      fin_cases i <;> simp [Gσ, cofG, MH, nxt, prv]
    · intro i; rw [Qmat_smul, Qmat_conjH 1 0 0 (-1) (conjG_skew Gσ hs), Qmat_conjG Gσ hs,
        formDiag, Qmat_formCase1 hS, Matrix.mul_one]
      simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_three]
      fin_cases i <;> simp [Gσ, cofG, MH, nxt, prv]
    · rw [Smat_smul, Smat_conjH 1 0 0 (-1) (conjG_skew Gσ hs), Smat_conjG Gσ hs,
        formDiag, Smat_formCase1 hS]
      ext i j
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
        Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [Gσ]
  have hz' := (hidden_conjH 1 0 0 (-1) (conjG_skew Gσ hs) (hidden_conjG Gσ hs h)).scale (-1) (-1)
  rwa [hfix] at hz'
omit [CharZero K] in
lemma sigmaVal_split (z : Value K) :
    IsBlock1 (z + sigmaVal z) ∧ IsBlock2 (z - sigmaVal z) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp only [sigmaVal, actValH, actValG, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      rowOf, colOf, mkI, fstCol, sndCol, Fin.sum_univ_three, Fin.isValue,
      Bool.false_eq_true, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;>
    ring
lemma action_block1_block2 {u v a b : K} {z : Value K} (h : Hidden (formDiag u v a b) z) :
    (IsBlock1 z → IsBlock1 (action (formDiag u v a b) 1 z) ∧
      IsBlock2 (action (formDiag u v a b) 0 z) ∧ IsBlock2 (action (formDiag u v a b) 2 z)) ∧
    (IsBlock2 z → IsBlock2 (action (formDiag u v a b) 1 z) ∧
      IsBlock1 (action (formDiag u v a b) 0 z) ∧ IsBlock1 (action (formDiag u v a b) 2 z)) := by
  obtain ⟨h1t, h3t, h5t⟩ := obs_elim h
  constructor
  · rintro ⟨h1, h2, h3, h7, h8⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      simp only [action, term, twist, formDiag, formCase1, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, mul_one, add_zero, neg_zero, sub_zero, left, right,
        Fin.isValue, Bool.false_eq_true,
        ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        h1t, h3t, h5t, h1, h2, h3, h7, h8]
  · rintro ⟨h0, h4, h5, h6⟩
    have d1 := obs1_eq h 2 0
    simp only [observe, action, term, twist, formDiag, formCase1, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_one_mul,
      left, right, fstCol, sndCol, Fin.isValue,
      Bool.false_eq_true, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, h1t, h3t, h5t] at d1
    have h2 : z (1, false) = z (4, true) - z (2, false) := by linear_combination -d1
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      simp only [action, term, twist, formDiag, formCase1, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, mul_one, add_zero, neg_zero, sub_zero, left, right,
        Fin.isValue, Bool.false_eq_true,
        ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        h1t, h3t, h5t, h0, h4, h5, h6, h2]

/-- Master reduction for `formDiag u v a b`: if EVERY Pure Block 1 hidden vector is `0`,
then EVERY hidden vector is `0` (except possibly at `u = v = 0, a = 3/2, b = -3` or `a = 1, b = -2`). -/
lemma diag_zero_of_block1_zero {u v a b : K}
    (hb1 : ∀ w : Value K, Hidden (formDiag u v a b) w → IsBlock1 w → w = 0)
    (_hne_exc : ¬(u = 0 ∧ v = 0 ∧ ((a = 1 ∧ b = -2) ∨ (a = 3 / 2 ∧ b = -3))))
    {z : Value K} (h : Hidden (formDiag u v a b) z) : z = 0 := by
  have b2_x3 {w : Value K} (hw : Hidden (formDiag u v a b) w) (hb2 : IsBlock2 w) :
      w (2, false) = 0 := by
    have ha0 : action (formDiag u v a b) 0 w = 0 :=
      hb1 _ (hw.step 0) ((action_block1_block2 hw).2 hb2).2.1
    have ha2 : action (formDiag u v a b) 2 w = 0 :=
      hb1 _ (hw.step 2) ((action_block1_block2 hw).2 hb2).2.2
    obtain ⟨h1t, h3t, h5t⟩ := obs_elim hw
    obtain ⟨h0, h4, h5, h6⟩ := hb2
    have d1 := obs1_eq hw 2 0
    have e0_0 := congrFun ha0 (0, false); have e0_4 := congrFun ha0 (2, true)
    have e0_5 := congrFun ha0 (3, false); have e0_6 := congrFun ha0 (4, false)
    have e2_4 := congrFun ha2 (2, true); have e2_5 := congrFun ha2 (3, false)
    have e2_6 := congrFun ha2 (4, false)
    simp only [observe, action, term, twist, formDiag, formCase1, buildForm_apply, buildFormFn,
      skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero,
      sub_zero, zero_sub, neg_neg, neg_one_mul, left, right, fstCol, sndCol, Pi.zero_apply,
      Fin.isValue, Bool.false_eq_true, ↓reduceIte,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, h1t, h3t, h5t, h0, h4, h5, h6] at d1 e0_0 e0_4 e0_5 e0_6 e2_4 e2_5 e2_6
    have h2 : w (1, false) = w (4, true) - w (2, false) := by linear_combination -d1
    simp only [h2] at e0_0 e0_4 e0_5 e0_6 e2_4 e2_5 e2_6
    by_cases hb : b = 4
    · rw [hb] at e0_4 e2_4 e2_5
      have h73 : 2 * w (4, true) = w (2, false) := by linear_combination (1 / 2 : K) * e2_4
      have h13 : w (0, true) = 0 := by linear_combination -(1 / 4 : K) * e0_4
      have h83 : w (5, false) = 0 := by linear_combination (1 / 4 : K) * e2_5
      by_cases ha : a = -(1 / 2 : K)
      · have d3_11 := obs3_eq hw 1 1 2 0
        simp only [observe, action, term, twist, formDiag, formCase1, buildForm_apply, buildFormFn,
          skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero,
          sub_zero, zero_sub, neg_neg, neg_one_mul, left, right, fstCol, sndCol, Fin.isValue,
          Bool.false_eq_true, ↓reduceIte,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, h1t, h3t, h5t, h0, h4, h5, h6, h2, ha, hb, h13,
          h83] at d3_11
        have hux : u * w (2, false) = 0 := by linear_combination e0_0 - h13
        linear_combination (1 / 3 : K) * d3_11 + (1 / 3 : K) * v * hux - h73
      · apply mul_left_cancel₀ (sub_ne_zero.mpr ha)
        linear_combination e0_6
    · apply mul_left_cancel₀ (sub_ne_zero.mpr hb)
      linear_combination e0_5 + e2_4
  have hz_b2 {w : Value K} (hw : Hidden (formDiag u v a b) w) (hb2 : IsBlock2 w) : w = 0 := by
    have ha0 : action (formDiag u v a b) 0 w = 0 :=
      hb1 _ (hw.step 0) ((action_block1_block2 hw).2 hb2).2.1
    have ha2 : action (formDiag u v a b) 2 w = 0 :=
      hb1 _ (hw.step 2) ((action_block1_block2 hw).2 hb2).2.2
    obtain ⟨h1t, h3t, h5t⟩ := obs_elim hw
    obtain ⟨h0, h4, h5, h6⟩ := hb2
    have h3 : w (2, false) = 0 := b2_x3 hw ⟨h0, h4, h5, h6⟩
    have d1 := obs1_eq hw 2 0
    have d2_1 := obs2_eq hw 1 2 0
    have e0_0 := congrFun ha0 (0, false); have e2_4 := congrFun ha2 (2, true)
    have e2_6 := congrFun ha2 (4, false)
    simp only [observe, action, term, twist, formDiag, formCase1, buildForm_apply, buildFormFn,
      skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero,
      sub_zero, zero_sub, neg_neg, neg_one_mul, left, right, fstCol, sndCol, Pi.zero_apply,
      Fin.isValue, Bool.false_eq_true, ↓reduceIte,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, h1t, h3t, h5t, h0, h4, h5, h6, h3] at d1 d2_1 e0_0 e2_4 e2_6
    have h2 : w (1, false) = w (4, true) := by linear_combination -d1
    simp only [h2] at d2_1 e0_0 e2_4 e2_6
    have h1 : w (0, true) = 0 := by linear_combination e0_0
    have h8 : w (5, false) = 0 := by linear_combination e2_6
    have h7 : w (4, true) = 0 := by
      by_cases hb0 : b = 0
      · by_cases ha32 : 2 * a - 3 = 0
        · have ha : a = 3 / 2 := by linear_combination ha32 / 2
          have ha1_3 := b2_x3 (hw.step 1) ((action_block1_block2 hw).2 ⟨h0, h4, h5, h6⟩).1
          simp only [action, term, twist, formDiag, formCase1, buildForm_apply, buildFormFn,
            skewOfFn, rowOf, colOf, mul_zero, zero_add, add_zero,
            neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul, left, right,
            Fin.isValue, Bool.false_eq_true, ↓reduceIte, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, h0, h4, h6, h2, h8, hb0, ha] at ha1_3
          linear_combination ha1_3
        · rw [h1, h8] at d2_1
          apply mul_left_cancel₀ ha32
          linear_combination d2_1
      · apply mul_left_cancel₀ hb0
        linear_combination e2_4
    have h2' : w (1, false) = 0 := by linear_combination h2 + h7
    exact value_eq_zero_of_free9 hw h0 h1 h2' h3 h4 h5 h6 h7 h8
  have hsig := hidden_sigmaVal h
  have h1 : z + sigmaVal z = 0 := hb1 _ (h.add hsig) (sigmaVal_split z).1
  have h2 : z - sigmaVal z = 0 := hz_b2 (h.sub hsig) (sigmaVal_split z).2
  funext i
  have hi1 := congrFun h1 i; have hi2 := congrFun h2 i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi1 hi2 ⊢
  linear_combination (hi1 + hi2) / 2

/-! #### 4c. Type B: `u = 1, v = 0` (`S = [[1, 0, a], [0, b, 0], [a, 0, 0]]`) → `z = 0` -/
set_option maxHeartbeats 600000 in
lemma typeB_zero (a b : K) {z : Value K} (h : Hidden (formDiag 1 0 a b) z) : z = 0 := by
  have hb1 : ∀ w : Value K, Hidden (formDiag 1 0 a b) w → IsBlock1 w → w = 0 := by
    intro w hw hb1w
    -- First handle concrete special cases (a=1, b=-2) and (a=3/2, b=-3)
    by_cases h12 : a = 1 ∧ b = -2
    · rcases h12 with ⟨rfl, rfl⟩
      have b2_kill {y : Value K} (hy : Hidden (formDiag 1 0 1 (-2)) y) (hb2y : IsBlock2 y) :
          y (4, true) = 0 := by
        obtain ⟨h1t, h3t, h5t⟩ := obs_elim hy
        obtain ⟨h0, h4, h5, h6⟩ := hb2y
        have d1 := obs1_eq hy 2 0
        have d3_00 := obs3_eq hy 0 0 2 0
        have d3_11 := obs3_eq hy 1 1 2 0
        have d3_20 := obs3_eq hy 0 2 2 0
        simp only [observe, action, term, twist, formDiag, formCase1, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul,
          left, right, fstCol, sndCol, Fin.isValue,
          Bool.false_eq_true, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, h1t, h3t, h5t, h0, h4, h5, h6] at d1 d3_00 d3_11 d3_20
        have h2 : y (1, false) = y (4, true) - y (2, false) := by linear_combination -d1
        rw [h2] at d3_00 d3_11 d3_20
        have h8 : y (5, false) = 0 := by linear_combination -(2 / 5 : K) * d3_11
        have h37 : y (2, false) = 2 * y (4, true) := by linear_combination 2 * d3_20
        linear_combination (1 / 8 : K) * d3_00 - (5 / 8 : K) * h37
      obtain ⟨h1t, h3t, h5t⟩ := obs_elim hw
      obtain ⟨h1, h2, h3, h7, h8⟩ := hb1w
      have d2_0 := obs2_eq hw 0 2 0
      have d2_2 := obs2_eq hw 2 2 0
      have d3_10 := obs3_eq hw 0 1 2 0
      have a0_7 := b2_kill (hw.step 0) ((action_block1_block2 hw).1 ⟨h1, h2, h3, h7, h8⟩).2.1
      simp only [observe, action, term, twist, formDiag, formCase1, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul,
        left, right, fstCol, sndCol, Fin.isValue,
        Bool.false_eq_true, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, h1t, h3t, h5t, h1, h2, h3, h7, h8] at d2_0 d2_2 d3_10 a0_7
      have h56 : w (3, false) = -2 * w (4, false) := by linear_combination -2 * d2_2
      have h6 : w (4, false) = 0 := by
        linear_combination (1 / 4 : K) * (d3_10 - d2_0) + (3 / 8 : K) * h56
      have h5 : w (3, false) = 0 := by linear_combination h56 - 2 * h6
      have h40 : w (2, true) = 2 * w (0, false) := by linear_combination -2 * d2_0 - 2 * h5
      have h0 : w (0, false) = 0 := by linear_combination (1 / 2 : K) * a0_7 - (1 / 4 : K) * h40
      have h4 : w (2, true) = 0 := by linear_combination h40 + 2 * h0
      exact value_eq_zero_of_free9 hw h0 h1 h2 h3 h4 h5 h6 h7 h8
    · by_cases h32 : a = 3 / 2 ∧ b = -3
      · rcases h32 with ⟨rfl, rfl⟩
        have b1_56 {y : Value K} (hy : Hidden (formDiag 1 0 (3 / 2) (-3)) y) (hb1y : IsBlock1 y) :
            y (3, false) = 0 ∧ y (4, false) = 0 := by
          obtain ⟨h1t, h3t, h5t⟩ := obs_elim hy
          obtain ⟨h1, h2, h3, h7, h8⟩ := hb1y
          have d2_0 := obs2_eq hy 0 2 0
          have d3_10 := obs3_eq hy 0 1 2 0
          simp only [observe, action, term, twist, formDiag, formCase1, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul,
            left, right, fstCol, sndCol, Fin.isValue,
            Bool.false_eq_true, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, h1t, h3t, h5t, h1, h2, h3, h7, h8] at d2_0 d3_10
          have h5 : y (3, false) = 0 := by linear_combination -d2_0
          have h6 : y (4, false) = 0 := by linear_combination d3_10 + 3 * h5
          exact ⟨h5, h6⟩
        have b2_37 {y : Value K} (hy : Hidden (formDiag 1 0 (3 / 2) (-3)) y) (hb2y : IsBlock2 y) :
            y (2, false) = 0 ∧ y (4, true) = 0 := by
          obtain ⟨h1t, h3t, h5t⟩ := obs_elim hy
          obtain ⟨h0, h4, h5, h6⟩ := hb2y
          have d1 := obs1_eq hy 2 0
          have d3_00 := obs3_eq hy 0 0 2 0
          have a0_56 := b1_56 (hy.step 0) ((action_block1_block2 hy).2 ⟨h0, h4, h5, h6⟩).2.1
          simp only [observe, action, term, twist, formDiag, formCase1, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul,
            left, right, fstCol, sndCol, Fin.isValue,
            Bool.false_eq_true, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, h1t, h3t, h5t, h0, h4, h5, h6] at d1 d3_00 a0_56
          have h2 : y (1, false) = y (4, true) - y (2, false) := by linear_combination -d1
          rw [h2] at d3_00 a0_56
          have h3 : y (2, false) = 0 := by linear_combination (1 / 2 : K) * a0_56.2
          have h7 : y (4, true) = 0 := by linear_combination -(1 / 3 : K) * d3_00 + (5 / 3 : K) * h3
          exact ⟨h3, h7⟩
        obtain ⟨h1t, h3t, h5t⟩ := obs_elim hw
        obtain ⟨h1, h2, h3, h7, h8⟩ := hb1w
        obtain ⟨h5, h6⟩ := b1_56 hw ⟨h1, h2, h3, h7, h8⟩
        obtain ⟨a0_3, a0_7⟩ := b2_37 (hw.step 0) ((action_block1_block2 hw).1 ⟨h1, h2, h3, h7, h8⟩).2.1
        simp only [action, term, twist, formDiag, formCase1, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul, left, right,
          Fin.isValue, Bool.false_eq_true,
          ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          h1t, h3t, h1, h2, h3, h5, h6, h7] at a0_3 a0_7
        have h0 : w (0, false) = 0 := by linear_combination (1 / 2 : K) * (a0_3 - a0_7)
        have h4 : w (2, true) = 0 := by linear_combination a0_7 - h0
        exact value_eq_zero_of_free9 hw h0 h1 h2 h3 h4 h5 h6 h7 h8
      · -- Generic Type B: ¬(a=1 ∧ b=-2) ∧ ¬(a=3/2 ∧ b=-3)
        let q1 : K := 3 + b / 2 - 4 * a - a * b
        have hq1_or_a : q1 ≠ 0 ∨ (a - 1) * (2 * a - 3) ≠ 0 := by
          by_contra h0; push Not at h0
          rcases mul_eq_zero.mp h0.2 with ha1 | ha32
          · have ha : a = 1 := by linear_combination ha1
            have hb : b = -2 := by
              have hq := h0.1; simp only [q1] at hq; rw [ha] at hq; linear_combination -2 * hq
            exact h12 ⟨ha, hb⟩
          · have ha : a = 3 / 2 := by linear_combination ha32 / 2
            have hb : b = -3 := by
              have hq := h0.1; simp only [q1] at hq; rw [ha] at hq; linear_combination -hq
            exact h32 ⟨ha, hb⟩
        have b1_x6 {y : Value K} (hy : Hidden (formDiag 1 0 a b) y) (hb1y : IsBlock1 y) :
            y (4, false) = 0 := by
          obtain ⟨h1t, h3t, h5t⟩ := obs_elim hy
          obtain ⟨h1, h2, h3, h7, h8⟩ := hb1y
          have d2_2 := obs2_eq hy 2 2 0
          have d3_21 := obs3_eq hy 1 2 2 0
          have ha2_11 := obs3_eq (hy.step 2) 1 1 2 0
          simp only [observe, action, term, twist, formDiag, formCase1, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul,
            left, right, fstCol, sndCol, Fin.isValue,
            Bool.false_eq_true, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, h1t, h3t, h5t, h1, h2, h3, h7, h8] at d2_2 d3_21 ha2_11
          rcases hq1_or_a with hq1 | ha
          · apply mul_left_cancel₀ hq1; simp only [q1]; linear_combination d3_21
          · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2 : K) ≠ 0) ha)
            linear_combination ha2_11 + (a - 1 / 2) * d2_2
        obtain ⟨h1t, h3t, h5t⟩ := obs_elim hw
        obtain ⟨h1, h2, h3, h7, h8⟩ := hb1w
        have h6 : w (4, false) = 0 := b1_x6 hw ⟨h1, h2, h3, h7, h8⟩
        have d2_0 := obs2_eq hw 0 2 0
        have d2_2 := obs2_eq hw 2 2 0
        have d3_01 := obs3_eq hw 1 0 2 0
        have d3_10 := obs3_eq hw 0 1 2 0
        have ha0_11 := obs3_eq (hw.step 0) 1 1 2 0
        have ha0_20 := obs3_eq (hw.step 0) 0 2 2 0
        have ha0_00 := obs3_eq (hw.step 0) 0 0 2 0
        simp only [observe, action, term, twist, formDiag, formCase1, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul,
          left, right, fstCol, sndCol, Fin.isValue,
          Bool.false_eq_true, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, h1t, h3t, h5t, h1, h2, h3, h6, h7, h8] at d2_0 d2_2 d3_01 d3_10
        simp only [observe, action, term, twist, formDiag, formCase1, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul,
          left, right, fstCol, sndCol, Fin.isValue,
          Bool.false_eq_true, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, h1t, h3t, h5t, h1, h2, h3, h6, h7, h8] at ha0_11 ha0_20 ha0_00
        have h5 : w (3, false) = 0 := by
          by_cases ha32 : a - 3 / 2 = 0
          · have ha : a = 3 / 2 := by linear_combination ha32
            have hb3 : b + 3 ≠ 0 := fun h => h32 ⟨ha, by linear_combination h⟩
            rw [ha] at d2_0 d3_01
            have h0 : w (0, false) = 0 := by
              apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2 : K) ≠ 0) hb3)
              linear_combination d3_01
            linear_combination -d2_0 + (3 + b) * h0
          · apply mul_left_cancel₀ ha32; linear_combination d2_2
        simp only [h5] at d2_0 d3_01 d3_10 ha0_11 ha0_20 ha0_00
        have hq1x0 : q1 * w (0, false) = 0 := by simp only [q1]; linear_combination d2_0 + d3_01
        have h0_4 : w (0, false) = 0 ∧ w (2, true) = 0 := by
          by_cases hq1 : q1 = 0
          · have ha_nz : (a - 1) * (2 * a - 3) ≠ 0 := hq1_or_a.resolve_left (not_not.mpr hq1)
            have h2a1 : 2 * a - 1 ≠ 0 := by
              intro h1
              have ha : a = 1 / 2 := by linear_combination h1 / 2
              have hq := hq1; simp only [q1] at hq; rw [ha] at hq
              have : (1 : K) = 0 := by linear_combination hq
              exact one_ne_zero this
            have hx04 : w (0, false) = (a - 1 / 2) * w (2, true) := by
              apply mul_left_cancel₀ (right_ne_zero_of_mul ha_nz)
              have hq := hq1; simp only [q1] at hq
              linear_combination -d3_10 - w (0, false) * hq
            have h4 : w (2, true) = 0 := by
              apply mul_left_cancel₀ (mul_ne_zero ha_nz h2a1)
              have hq := hq1; simp only [q1] at hq
              linear_combination ha0_11 - w (0, false) * hq -
                (a - 3 / 2) * (2 * a - 1) * hx04
            exact ⟨by linear_combination hx04 + (a - 1 / 2) * h4, h4⟩
          · have h0 : w (0, false) = 0 := (mul_eq_zero.mp hq1x0).resolve_left hq1
            have h4 : w (2, true) = 0 := by
              by_cases ha32 : a - 3 / 2 = 0
              · have ha : a = 3 / 2 := by linear_combination ha32
                rw [ha, h0] at ha0_00 ha0_20
                linear_combination (1 / 2 : K) * (ha0_00 + ha0_20)
              · apply mul_left_cancel₀ ha32
                linear_combination d2_0 - (3 + b) * h0
            exact ⟨h0, h4⟩
        exact value_eq_zero_of_free9 hw h0_4.1 h1 h2 h3 h0_4.2 h5 h6 h7 h8
  exact diag_zero_of_block1_zero hb1 (by simp) h

/-! #### 4d. Type A (`u = v = c ≠ 0` → `z = 0`) and (`u = v = 0` → `S ∈ {J₀, (3/2) J₀}`) -/

/-- Swap involution `τ` (`G = [[0,0,1],[0,-1,0],[1,0,0]], H = [[0,1],[-1,0]]`) fixing `formDiag c c a b`. -/
def tauVal (z : Value K) : Value K :=
  actValH 0 1 (-1) 0 (actValG !![0, 0, 1; 0, -1, 0; 1, 0, 0] z)
lemma hidden_tauVal {c a b : K} {z : Value K} (h : Hidden (formDiag c c a b) z) :
    Hidden (formDiag c c a b) (tauVal z) := by
  let Gτ : Matrix H H K := !![0, 0, 1; 0, -1, 0; 1, 0, 0]
  have hs : skew (formDiag c c a b) := buildForm_skew _ _ _ _
  have hS : ∀ i j : H, (!![c, 0, a; 0, b, 0; a, 0, c] : Matrix H H K) i j =
      (!![c, 0, a; 0, b, 0; a, 0, c] : Matrix H H K) j i := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  have hfix : conjH 0 1 (-1) 0 (conjG Gτ (formDiag c c a b)) = formDiag c c a b := by
    apply eq_buildForm_of_Qmat_Smat (conjH_skew 0 1 (-1) 0 (conjG_skew Gτ hs))
    · intro i; rw [Qmat_conjH 0 1 (-1) 0 (conjG_skew Gτ hs), Qmat_conjG Gτ hs,
        formDiag, Qmat_formCase1 hS, Matrix.mul_one]
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> simp [Gτ, cofG, MH, nxt, prv]
    · intro i; rw [Qmat_conjH 0 1 (-1) 0 (conjG_skew Gτ hs), Qmat_conjG Gτ hs,
        formDiag, Qmat_formCase1 hS, Matrix.mul_one]
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> simp [Gτ, cofG, MH, nxt, prv]
    · intro i; rw [Qmat_conjH 0 1 (-1) 0 (conjG_skew Gτ hs), Qmat_conjG Gτ hs,
        formDiag, Qmat_formCase1 hS, Matrix.mul_one]
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> simp [Gτ, cofG, MH, nxt, prv]
    · rw [Smat_conjH 0 1 (-1) 0 (conjG_skew Gτ hs), Smat_conjG Gτ hs,
        formDiag, Smat_formCase1 hS]
      ext i j
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
        Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [Gτ]
  have hz' := hidden_conjH 0 1 (-1) 0 (conjG_skew Gτ hs) (hidden_conjG Gτ hs h)
  rwa [hfix] at hz'
lemma typeA_eplus_zero {c a b : K} (hc : c ≠ 0) {w : Value K}
    (hw : Hidden (formDiag c c a b) w) (hb1 : IsBlock1 w)
    (he6 : w (4, false) = -w (0, false)) (he5 : w (3, false) = w (2, true)) :
    w (0, false) = 0 ∧ w (2, true) = 0 := by
  obtain ⟨h1t, h3t, h5t⟩ := obs_elim hw
  obtain ⟨h1, h2, h3, h7, h8⟩ := hb1
  have d2_0 := obs2_eq hw 0 2 0
  have d3_01 := obs3_eq hw 1 0 2 0
  -- z'' := action 1 w + (1/2) • w is in E_-!
  let w' : Value K := action (formDiag c c a b) 1 w + (1 / 2 : K) • w
  have hw' : Hidden (formDiag c c a b) w' := (hw.step 1).add (hw.smul (1 / 2))
  have d2_0' := obs2_eq hw' 0 2 0
  have d3_01' := obs3_eq hw' 1 0 2 0
  have ha0_00 := obs3_eq (hw.step 0) 0 0 2 0
  have ha0_11 := obs3_eq (hw.step 0) 1 1 2 0
  simp only [w', observe, action, term, twist, formDiag, formCase1, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul,
    left, right, fstCol, sndCol, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Fin.isValue, Bool.false_eq_true, ↓reduceIte, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons,
    h1t, h3t, h5t, h1, h2, h3, h7, h8, he5, he6] at d2_0 d3_01 d2_0' d3_01' ha0_00 ha0_11
  let q1 : K := 3 + b / 2 - 4 * a - a * b
  -- r0 = d2_0: (3+b)*x0 + (a - 3/2 - c)*x4 = 0
  -- r1 = d2_0 + d3_01: (q1 - c*(4+b))*x0 - c*x4 = 0
  -- r5 = d2_0' + d3_01': (-(q1 + c*(4+b))*(a+c) - c)*x0 - (c/2)*x4 = 0
  have hr0 : (3 + b) * w (0, false) + (a - 3 / 2 - c) * w (2, true) = 0 := by
    linear_combination d2_0
  have hr1 : (q1 - c * (4 + b)) * w (0, false) - c * w (2, true) = 0 := by
    simp only [q1]; linear_combination d2_0 + d3_01
  have hr5 : (-(q1 + c * (4 + b)) * (a + c) - c) * w (0, false) - (c / 2) * w (2, true) = 0 := by
    simp only [q1]; linear_combination d2_0' + d3_01'
  let E1 : K := -c * (3 + b) - (a - 3 / 2 - c) * (q1 - c * (4 + b))
  let E2 : K := q1 * (1 + 2 * a + 2 * c) + c * (4 + b) * (2 * a + 2 * c - 1) + 2 * c
  have hE1x : E1 * w (0, false) = 0 := by
    simp only [E1]; linear_combination -c * hr0 - (a - 3 / 2 - c) * hr1
  have hE2x : E2 * w (0, false) = 0 := by
    simp only [E2]; linear_combination hr1 - 2 * hr5
  have h0 : w (0, false) = 0 := by
    by_contra hx0
    have hE1 : E1 = 0 := (mul_eq_zero.mp hE1x).resolve_right hx0
    have hE2 : E2 = 0 := (mul_eq_zero.mp hE2x).resolve_right hx0
    let B1 : K := a ^ 2 - c ^ 2 - 2 * a - 2 * c + 3 / 4
    let B2 : K := 1 / 2 - 2 * a ^ 2 + 2 * c ^ 2
    have hres : -8 * c * (a + c) * (a - c - 3 / 2) = 0 := by
      simp only [E1, E2, q1] at hE1 hE2 ⊢
      linear_combination B2 * hE1 - B1 * hE2
    have hfac : (a + c) * (a - c - 3 / 2) = 0 :=
      (mul_eq_zero.mp (by linear_combination hres : (-8 * c) * ((a + c) * (a - c - 3 / 2)) = 0)).resolve_left
        (mul_ne_zero (by norm_num) hc)
    rcases mul_eq_zero.mp hfac with hac | hac32
    · -- a = -c, b = -4c - 6, x4 = -2*x0
      have ha : a = -c := by linear_combination hac
      have hb : b = -4 * c - 6 := by
        simp only [E2, q1, ha] at hE2; linear_combination 2 * hE2
      have hx4 : w (2, true) = -2 * w (0, false) := by
        apply mul_left_cancel₀ hc
        simp only [q1, ha, hb] at hr1; linear_combination -hr1
      have h00_eq : 32 * c * (c + 1) * w (0, false) = 0 := by
        rw [ha, hb, hx4] at ha0_00
        linear_combination ha0_00
      by_cases hc1 : c + 1 = 0
      · have hceq : c = -1 := by linear_combination hc1
        rw [hceq] at ha hb; norm_num at ha hb
        rw [hceq, ha, hb, hx4] at ha0_11
        apply hx0; linear_combination -(1 / 10 : K) * ha0_11
      · exact hx0 ((mul_eq_zero.mp h00_eq).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hc) hc1))
    · -- a = c + 3/2, b = -3, x4 = -2*x0
      have ha : a = c + 3 / 2 := by linear_combination hac32
      have hb : b = -3 := by
        apply mul_left_cancel₀ hc
        simp only [E1, q1, ha] at hE1; linear_combination -hE1
      have hx4 : w (2, true) = -2 * w (0, false) := by
        apply mul_left_cancel₀ hc
        simp only [q1, ha, hb] at hr1; linear_combination -hr1
      rw [ha, hb, hx4] at ha0_00
      exact hx0 ((mul_eq_zero.mp (by linear_combination ha0_00 : 8 * c * w (0, false) = 0)).resolve_left
        (mul_ne_zero (by norm_num) hc))
  have h4 : w (2, true) = 0 := by
    apply mul_left_cancel₀ hc
    linear_combination -hr1 + (q1 - c * (4 + b)) * h0
  exact ⟨h0, h4⟩
lemma typeA_c_ne_zero {c a b : K} (hc : c ≠ 0) {z : Value K}
    (h : Hidden (formDiag c c a b) z) : z = 0 := by
  have hb1 : ∀ w : Value K, Hidden (formDiag c c a b) w → IsBlock1 w → w = 0 := by
    intro w hw hb1w
    have htau : Hidden (formDiag c c a b) (tauVal w) := hidden_tauVal hw
    obtain ⟨h1t, h3t, h5t⟩ := obs_elim hw
    obtain ⟨h1, h2, h3, h7, h8⟩ := hb1w
    have htau_b1 : IsBlock1 (tauVal w) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [tauVal, actValH, actValG, rowOf, colOf, mkI, fstCol, sndCol, Fin.sum_univ_three,
          Fin.isValue, Bool.false_eq_true, ↓reduceIte, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, h1t, h3t, h5t,
          h1, h2, h3, h7, h8] <;>
        ring
    let wp := w + tauVal w
    have hwp_b1 : IsBlock1 wp :=
      ⟨by simp [wp, h1, htau_b1.1], by simp [wp, h2, htau_b1.2.1],
       by simp [wp, h3, htau_b1.2.2.1], by simp [wp, h7, htau_b1.2.2.2.1],
       by simp [wp, h8, htau_b1.2.2.2.2]⟩
    have hwp_6 : wp (4, false) = -wp (0, false) := by
      simp only [wp, tauVal, actValH, actValG, Pi.add_apply, rowOf, colOf, mkI, fstCol, sndCol,
        Fin.sum_univ_three, Fin.isValue, Bool.false_eq_true, ↓reduceIte,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        h1t, h3t, h5t]; ring
    have hwp_5 : wp (3, false) = wp (2, true) := by
      simp only [wp, tauVal, actValH, actValG, Pi.add_apply, rowOf, colOf, mkI, fstCol, sndCol,
        Fin.sum_univ_three, Fin.isValue, Bool.false_eq_true, ↓reduceIte,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        h1t, h3t, h5t]; ring
    obtain ⟨hwp0, hwp4⟩ := typeA_eplus_zero hc (hw.add htau) hwp_b1 hwp_6 hwp_5
    let wm := w - tauVal w
    have hwm_h : Hidden (formDiag c c a b) wm := hw.sub htau
    have hwm_b1 : IsBlock1 wm :=
      ⟨by simp [wm, h1, htau_b1.1], by simp [wm, h2, htau_b1.2.1],
       by simp [wm, h3, htau_b1.2.2.1], by simp [wm, h7, htau_b1.2.2.2.1],
       by simp [wm, h8, htau_b1.2.2.2.2]⟩
    have hwm_6 : wm (4, false) = wm (0, false) := by
      simp only [wm, tauVal, actValH, actValG, Pi.sub_apply, rowOf, colOf, mkI, fstCol, sndCol,
        Fin.sum_univ_three, Fin.isValue, Bool.false_eq_true, ↓reduceIte,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        h1t, h3t, h5t]; ring
    have hwm_5 : wm (3, false) = -wm (2, true) := by
      simp only [wm, tauVal, actValH, actValG, Pi.sub_apply, rowOf, colOf, mkI, fstCol, sndCol,
        Fin.sum_univ_three, Fin.isValue, Bool.false_eq_true, ↓reduceIte,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        h1t, h3t, h5t]; ring
    let wm' := action (formDiag c c a b) 1 wm + (1 / 2 : K) • wm
    have hwm'_h : Hidden (formDiag c c a b) wm' := (hwm_h.step 1).add (hwm_h.smul (1 / 2))
    have hwm'_b1 : IsBlock1 wm' := by
      have ha1 := ((action_block1_block2 hwm_h).1 hwm_b1).1
      exact ⟨by simp [wm', ha1.1, hwm_b1.1], by simp [wm', ha1.2.1, hwm_b1.2.1],
        by simp [wm', ha1.2.2.1, hwm_b1.2.2.1], by simp [wm', ha1.2.2.2.1, hwm_b1.2.2.2.1],
        by simp [wm', ha1.2.2.2.2, hwm_b1.2.2.2.2]⟩
    obtain ⟨hm1t, hm3t, hm5t⟩ := obs_elim hwm_h
    have hwm'_6 : wm' (4, false) = -wm' (0, false) := by
      simp only [wm', action, term, twist, formDiag, formCase1, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, mul_zero, mul_one, zero_add, add_zero, neg_zero, sub_zero, left, right,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue,
        Bool.false_eq_true, ↓reduceIte, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hwm_b1.1, hwm_b1.2.1,
        hwm_b1.2.2.2.1, hwm_b1.2.2.2.2, hwm_6]; ring
    have hwm'_5 : wm' (3, false) = wm' (2, true) := by
      simp only [wm', action, term, twist, formDiag, formCase1, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul, left, right,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue,
        Bool.false_eq_true, ↓reduceIte, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hm1t, hm3t, hm5t, hwm_b1.1, hwm_b1.2.1, hwm_b1.2.2.1,
        hwm_b1.2.2.2.1, hwm_b1.2.2.2.2, hwm_5, hwm_6]; ring
    obtain ⟨hwm'0, hwm'4⟩ := typeA_eplus_zero hc hwm'_h hwm'_b1 hwm'_6 hwm'_5
    simp only [wm', action, term, twist, formDiag, formCase1, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, mul_one, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul, left, right,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue,
      Bool.false_eq_true, ↓reduceIte, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hm1t, hm5t, hwm_b1.1, hwm_b1.2.1, hwm_b1.2.2.1,
      hwm_b1.2.2.2.1, hwm_b1.2.2.2.2, hwm_6] at hwm'0 hwm'4
    have hwm4_eq : wm (2, true) = -2 * wm (0, false) := by linear_combination -2 * hwm'4
    have hwm0 : wm (0, false) = 0 := by
      by_cases hac : a - c = 0
      · have ha : a = c := by linear_combination hac
        have d2_0m := obs2_eq hwm_h 0 2 0
        have ha0_00m := obs3_eq (hwm_h.step 0) 0 0 2 0
        have ha0_11m := obs3_eq (hwm_h.step 0) 1 1 2 0
        simp only [observe, action, term, twist, formDiag, formCase1, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul,
          left, right, fstCol, sndCol, Fin.isValue,
          Bool.false_eq_true, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, hm1t, hm3t, hm5t, hwm_b1.1, hwm_b1.2.1, hwm_b1.2.2.1,
          hwm_b1.2.2.2.1, hwm_b1.2.2.2.2, hwm_5, hwm_6, ha, hwm4_eq] at d2_0m ha0_00m ha0_11m
        by_contra hx0
        have hb : b = 4 * c - 6 := by
          have := (mul_eq_zero.mp (by linear_combination d2_0m : (b - 4 * c + 6) * wm (0, false) = 0)).resolve_right hx0
          linear_combination this
        rw [hb] at ha0_00m ha0_11m
        by_cases hc1 : c - 1 = 0
        · have hceq : c = 1 := by linear_combination hc1
          rw [hceq] at ha0_11m
          exact hx0 (by linear_combination -(1 / 10 : K) * ha0_11m)
        · have h00' : -32 * c * (c - 1) * wm (0, false) = 0 := by linear_combination ha0_00m
          exact hx0 ((mul_eq_zero.mp h00').resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hc) hc1))
      · apply mul_left_cancel₀ hac; linear_combination -hwm'0
    have hwm4 : wm (2, true) = 0 := by linear_combination hwm4_eq - 2 * hwm0
    simp only [wm, tauVal, actValH, actValG, Pi.add_apply, Pi.sub_apply, rowOf, colOf, mkI,
      fstCol, sndCol, Fin.sum_univ_three, Fin.isValue, Bool.false_eq_true,
      ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      h1t, h3t, h5t] at hwp0 hwp4 hwm0 hwm4
    have hw0 : w (0, false) = 0 := by linear_combination (hwp0 + hwm0) / 2
    have hw6 : w (4, false) = 0 := by linear_combination (hwm0 - hwp0) / 2
    have hw4 : w (2, true) = 0 := by linear_combination (hwp4 + hwm4) / 2
    have hw5 : w (3, false) = 0 := by linear_combination (hwp4 - hwm4) / 2
    exact value_eq_zero_of_free9 hw hw0 h1 h2 h3 hw4 hw5 hw6 h7 h8
  exact diag_zero_of_block1_zero hb1 (by simp [hc]) h
set_option maxHeartbeats 600000 in
lemma typeA_c_eq_zero {a b : K} {z : Value K}
    (h : Hidden (formDiag 0 0 a b) z) (hne : z ≠ 0) :
    (a = 1 ∧ b = -2) ∨ (a = 3 / 2 ∧ b = -3) := by
  by_contra hnot
  apply hne
  have hb1 : ∀ w : Value K, Hidden (formDiag 0 0 a b) w → IsBlock1 w → w = 0 := by
    intro w hw hb1w
    let q1 : K := 3 + b / 2 - 4 * a - a * b
    obtain ⟨h1t, h3t, h5t⟩ := obs_elim hw
    obtain ⟨h1, h2, h3, h7, h8⟩ := hb1w
    have d2_0 := obs2_eq hw 0 2 0
    have d2_2 := obs2_eq hw 2 2 0
    have d3_01 := obs3_eq hw 1 0 2 0
    have d3_10 := obs3_eq hw 0 1 2 0
    have d3_21 := obs3_eq hw 1 2 2 0
    have ha0_11 := obs3_eq (hw.step 0) 1 1 2 0
    have ha0_20 := obs3_eq (hw.step 0) 0 2 2 0
    have ha2_11 := obs3_eq (hw.step 2) 1 1 2 0
    have ha2_20 := obs3_eq (hw.step 2) 0 2 2 0
    simp only [observe, action, term, twist, formDiag, formCase1, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul,
      left, right, fstCol, sndCol, Fin.isValue,
      Bool.false_eq_true, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, h1t, h3t, h5t, h1, h2, h3, h7, h8] at d2_0 d2_2 d3_01 d3_10 d3_21
    simp only [observe, action, term, twist, formDiag, formCase1, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero, zero_sub, neg_neg, neg_one_mul,
      left, right, fstCol, sndCol, Fin.isValue,
      Bool.false_eq_true, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, h1t, h3t, h5t, h1, h2, h3, h7, h8] at ha0_11 ha0_20 ha2_11 ha2_20
    have hq1_0 : q1 * w (0, false) = 0 := by simp only [q1]; linear_combination d2_0 + d3_01
    have hq1_6 : q1 * w (4, false) = 0 := by simp only [q1]; linear_combination d3_21
    have h0_4_5_6 : w (0, false) = 0 ∧ w (2, true) = 0 ∧ w (3, false) = 0 ∧ w (4, false) = 0 := by
      by_cases hq1 : q1 = 0
      · have ha_nz : (a - 1) * (2 * a - 3) ≠ 0 := by
          intro hf
          rcases mul_eq_zero.mp hf with ha1 | ha32
          · have ha : a = 1 := by linear_combination ha1
            have hb : b = -2 := by simp only [q1, ha] at hq1; linear_combination -2 * hq1
            exact hnot (Or.inl ⟨ha, hb⟩)
          · have ha : a = 3 / 2 := by linear_combination ha32 / 2
            have hb : b = -3 := by simp only [q1, ha] at hq1; linear_combination -hq1
            exact hnot (Or.inr ⟨ha, hb⟩)
        have h2a1 : 2 * a - 1 ≠ 0 := by
          intro h1
          have ha : a = 1 / 2 := by linear_combination h1 / 2
          have hq := hq1; simp only [q1] at hq; rw [ha] at hq
          have : (1 : K) = 0 := by linear_combination hq
          exact one_ne_zero this
        have h6 : w (4, false) = 0 := by
          apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2 : K) ≠ 0) ha_nz)
          linear_combination ha2_11 + (a - 1 / 2) * d2_2
        have h5 : w (3, false) = 0 := by
          apply mul_left_cancel₀ (right_ne_zero_of_mul ha_nz)
          linear_combination 2 * d2_2 + 2 * (3 + b) * h6
        have hx04 : w (0, false) = (a - 1 / 2) * w (2, true) := by
          apply mul_left_cancel₀ (right_ne_zero_of_mul ha_nz)
          have hq := hq1; simp only [q1] at hq
          linear_combination -d3_10 - w (0, false) * hq
        have h4 : w (2, true) = 0 := by
          apply mul_left_cancel₀ (mul_ne_zero ha_nz h2a1)
          have hq := hq1; simp only [q1] at hq
          linear_combination ha0_11 - w (0, false) * hq - (a - 3 / 2) * (2 * a - 1) * hx04
        have h0 : w (0, false) = 0 := by linear_combination hx04 + (a - 1 / 2) * h4
        exact ⟨h0, h4, h5, h6⟩
      · have h0 : w (0, false) = 0 := (mul_eq_zero.mp hq1_0).resolve_left hq1
        have h6 : w (4, false) = 0 := (mul_eq_zero.mp hq1_6).resolve_left hq1
        have h4 : w (2, true) = 0 := by
          by_cases ha32 : a - 3 / 2 = 0
          · have ha : a = 3 / 2 := by linear_combination ha32
            have hb3 : b + 3 ≠ 0 := fun hb => hnot (Or.inr ⟨ha, by linear_combination hb⟩)
            rw [ha, h0] at ha0_20
            apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2 : K) ≠ 0) hb3)
            linear_combination ha0_20
          · apply mul_left_cancel₀ ha32; linear_combination d2_0 - (3 + b) * h0
        have h5 : w (3, false) = 0 := by
          by_cases ha32 : a - 3 / 2 = 0
          · have ha : a = 3 / 2 := by linear_combination ha32
            have hb3 : b + 3 ≠ 0 := fun hb => hnot (Or.inr ⟨ha, by linear_combination hb⟩)
            rw [ha, h6] at ha2_20
            apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2 : K) ≠ 0) hb3)
            linear_combination ha2_20
          · apply mul_left_cancel₀ ha32; linear_combination d2_2 + (3 + b) * h6
        exact ⟨h0, h4, h5, h6⟩
    exact value_eq_zero_of_free9 hw h0_4_5_6.1 h1 h2 h3 h0_4_5_6.2.1 h0_4_5_6.2.2.1 h0_4_5_6.2.2.2 h7 h8
  exact diag_zero_of_block1_zero hb1 (by simpa using hnot) h

/-! #### 4e. `SL₂(K)` Normal Form Reduction over `IsAlgClosed K` -/

/-- Applying `H ∈ SL₂(K)` together with `G = (MH a b c d)ᵀ` keeps `Q = I₃` and sends `S ↦ Mᵀ S M`. -/
lemma hidden_SL2 {a b c d : K} (hdet : a * d - b * c = 1) {S : Matrix H H K}
    (hS : ∀ i j, S i j = S j i) {z : Value K} (hz : Hidden (formCase1 S) z) (hne : z ≠ 0) :
    ∃ z' : Value K, z' ≠ 0 ∧ Hidden (formCase1 ((MH a b c d)ᵀ * S * MH a b c d)) z' := by
  let M := MH a b c d
  have hMdet : M.det = 1 := by simp [M, MH_det, hdet]
  have hMdet_ne : M.det ≠ 0 := by rw [hMdet]; exact one_ne_zero
  let Ω₀ := formCase1 S
  have hs₀ : skew Ω₀ := buildForm_skew _ _ _ _
  let Ω₁ := conjG Mᵀ (conjH a b c d Ω₀)
  have hΩ₁ : Ω₁ = formCase1 (Mᵀ * S * M) := by
    apply eq_buildForm_of_Qmat_Smat (conjG_skew Mᵀ (conjH_skew a b c d hs₀))
    · intro i
      rw [Qmat_conjG Mᵀ (conjH_skew a b c d hs₀), Qmat_conjH a b c d hs₀,
        Qmat_formCase1 hS, Matrix.one_mul]
      have hcm : cofG Mᵀ * M = (1 : Matrix H H K) := by
        have := cofG_mul_transpose Mᵀ
        rwa [Matrix.transpose_transpose, Matrix.det_transpose, hMdet, one_smul] at this
      change (cofG Mᵀ * M) i 0 = _
      rw [hcm]; fin_cases i <;> simp [Matrix.one_apply]
    · intro i
      rw [Qmat_conjG Mᵀ (conjH_skew a b c d hs₀), Qmat_conjH a b c d hs₀,
        Qmat_formCase1 hS, Matrix.one_mul]
      have hcm : cofG Mᵀ * M = (1 : Matrix H H K) := by
        have := cofG_mul_transpose Mᵀ
        rwa [Matrix.transpose_transpose, Matrix.det_transpose, hMdet, one_smul] at this
      change (cofG Mᵀ * M) i 1 = _
      rw [hcm]; fin_cases i <;> simp [Matrix.one_apply]
    · intro i
      rw [Qmat_conjG Mᵀ (conjH_skew a b c d hs₀), Qmat_conjH a b c d hs₀,
        Qmat_formCase1 hS, Matrix.one_mul]
      have hcm : cofG Mᵀ * M = (1 : Matrix H H K) := by
        have := cofG_mul_transpose Mᵀ
        rwa [Matrix.transpose_transpose, Matrix.det_transpose, hMdet, one_smul] at this
      change (cofG Mᵀ * M) i 2 = _
      rw [hcm]; fin_cases i <;> simp [Matrix.one_apply]
    · rw [Smat_conjG Mᵀ (conjH_skew a b c d hs₀), Smat_conjH a b c d hs₀, hdet, one_smul,
        Matrix.transpose_transpose, Smat_formCase1 hS]
  have hz₁ : Hidden Ω₁ (actValG Mᵀ (actValH a b c d z)) :=
    hidden_conjG Mᵀ (conjH_skew a b c d hs₀) (hidden_conjH a b c d hs₀ hz)
  rw [hΩ₁] at hz₁
  exact ⟨_, actValG_ne_zero (by rw [Matrix.det_transpose]; exact hMdet_ne)
    (actValH_ne_zero (by rw [hdet]; exact one_ne_zero) hne), hz₁⟩

omit [CharZero K] in
/-- Pull back `Mᵀ S M = t • J₀` along `M = MH a b c d` (`ad - bc = 1`). -/
lemma eq_smul_J0_of_SL2 {a b c d t : K} (hdet : a * d - b * c = 1) {S : Matrix H H K}
    (h : (MH a b c d)ᵀ * S * MH a b c d = t • J0) : S = t • J0 := by
  let M := MH a b c d
  have hMdet : M.det = 1 := by simp [M, MH_det, hdet]
  have hMinv : M * M.adjugate = 1 := by rw [mul_adjugate, hMdet, one_smul]
  have hMinvT : M.adjugateᵀ * Mᵀ = 1 := by
    rw [← Matrix.transpose_mul, hMinv, Matrix.transpose_one]
  have hJ : Mᵀ * J0 * M = J0 := by simpa [M, hdet] using MH_mul_J0 a b c d
  have h1 : Mᵀ * S * M = Mᵀ * (t • J0) * M := by
    rw [h, Matrix.mul_smul, Matrix.smul_mul, hJ]
  have h2 := congrArg (fun X => M.adjugateᵀ * X * M.adjugate) h1
  have hL : M.adjugateᵀ * (Mᵀ * S * M) * M.adjugate = S := by
    calc M.adjugateᵀ * (Mᵀ * S * M) * M.adjugate
        = (M.adjugateᵀ * Mᵀ) * S * (M * M.adjugate) := by simp [Matrix.mul_assoc]
      _ = 1 * S * 1 := by rw [hMinvT, hMinv]
      _ = S := by simp
  have hR : M.adjugateᵀ * (Mᵀ * (t • J0) * M) * M.adjugate = t • J0 := by
    calc M.adjugateᵀ * (Mᵀ * (t • J0) * M) * M.adjugate
        = (M.adjugateᵀ * Mᵀ) * (t • J0) * (M * M.adjugate) := by simp [Matrix.mul_assoc]
      _ = 1 * (t • J0) * 1 := by rw [hMinvT, hMinv]
      _ = t • J0 := by simp
  rwa [hL, hR] at h2

/-- Case 1 for diagonal-antidiagonal `S = [[u, 0, a], [0, b, 0], [a, 0, v]]` over `IsAlgClosed K`. -/
lemma case1_diag_classification [IsAlgClosed K] {u v a b : K} {z : Value K}
    (h : Hidden (formDiag u v a b) z) (hne : z ≠ 0) :
    (!![u, 0, a; 0, b, 0; a, 0, v] : Matrix H H K) = a • J0 := by
  let S : Matrix H H K := !![u, 0, a; 0, b, 0; a, 0, v]
  have hS : ∀ i j, S i j = S j i := by intro i j; fin_cases i <;> fin_cases j <;> simp [S]
  by_cases hu : u = 0
  · subst hu
    by_cases hv : v = 0
    · subst hv
      rcases typeA_c_eq_zero h hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (ext i j; fin_cases i <;> fin_cases j <;> simp [J0])
    · obtain ⟨t, ht⟩ := exists_pow_eq (by decide : 0 < 4) v
      have htne : t ≠ 0 := fun h0 => hv (by rw [← ht, h0]; ring)
      obtain ⟨z', hz'ne, hz'⟩ := hidden_SL2 (a := 0) (b := t⁻¹) (c := -t) (d := 0)
        (by field_simp [htne]; ring) hS h hne
      have hM : (MH 0 t⁻¹ (-t) 0)ᵀ * S * MH 0 t⁻¹ (-t) 0 = !![1, 0, a; 0, b, 0; a, 0, 0] := by
        have hbc : t⁻¹ * (-t) = -1 := by field_simp [htne]
        have h4 : (t⁻¹) ^ 4 * v = 1 := by rw [inv_pow, ht, inv_mul_cancel₀ hv]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [MH, S, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
            Fin.isValue, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, hbc] <;>
          first | ring1 | (field_simp [htne]; ring1) | linear_combination h4
      rw [hM] at hz'
      exact absurd (typeB_zero a b hz') hz'ne
  · by_cases hv : v = 0
    · subst hv
      obtain ⟨t, ht⟩ := exists_pow_eq (by decide : 0 < 4) u⁻¹
      have htne : t ≠ 0 := fun h0 => inv_ne_zero hu (by rw [← ht, h0]; ring)
      obtain ⟨z', hz'ne, hz'⟩ := hidden_SL2 (a := t) (b := 0) (c := 0) (d := t⁻¹)
        (by field_simp [htne]; ring) hS h hne
      have hM : (MH t 0 0 t⁻¹)ᵀ * S * MH t 0 0 t⁻¹ = !![1, 0, a; 0, b, 0; a, 0, 0] := by
        have h4 : t ^ 4 * u = 1 := by rw [ht, inv_mul_cancel₀ hu]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [MH, S, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
            Fin.isValue, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons] <;>
          first | ring1 | (field_simp [htne]; ring1) | linear_combination h4
      rw [hM] at hz'
      exact absurd (typeB_zero a b hz') hz'ne
    · obtain ⟨t, ht⟩ := exists_pow_eq (by decide : 0 < 8) (v / u)
      have htne : t ≠ 0 := fun h0 => div_ne_zero hv hu (by rw [← ht, h0]; ring)
      let c := t ^ 4 * u
      have hcne : c ≠ 0 := mul_ne_zero (pow_ne_zero 4 htne) hu
      obtain ⟨z', hz'ne, hz'⟩ := hidden_SL2 (a := t) (b := 0) (c := 0) (d := t⁻¹)
        (by field_simp [htne]; ring) hS h hne
      have hM : (MH t 0 0 t⁻¹)ᵀ * S * MH t 0 0 t⁻¹ = !![c, 0, a; 0, b, 0; a, 0, c] := by
        have hu_eq : t ^ 4 * u = c := rfl
        have hv_eq : (t⁻¹) ^ 4 * v = c := by
          have ht8 : t ^ 4 * (t ^ 4 * u) = v := by
            have := congrArg (· * u) ht
            rw [div_mul_cancel₀ v hu] at this
            linear_combination this
          simp only [c]; field_simp [htne]; linear_combination -ht8
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [MH, S, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
            Fin.isValue, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons] <;>
          first | ring1 | (field_simp [htne]; ring1) | linear_combination hu_eq | linear_combination hv_eq
      rw [hM] at hz'
      exact absurd (typeA_c_ne_zero hcne hz') hz'ne

/-- Helper: given a symmetric `S` with a `J₀`-non-isotropic eigenvector of `J₀⁻¹ S`, classify `S`. -/
lemma case1_of_nonisotropic_eigvec [IsAlgClosed K] {S : Matrix H H K} (hS : ∀ i j, S i j = S j i)
    {z : Value K} (hz : Hidden (formCase1 S) z) (hne : z ≠ 0)
    {lam : K} {v : H → K} (heig : (S - lam • J0) *ᵥ v = 0) (hiso : v 1 ^ 2 - v 0 * v 2 ≠ 0) :
    ∃ t : K, S = t • J0 := by
  obtain ⟨a, b, c, d, sc, hdet, _hsc_ne, hM1⟩ :
      ∃ a b c d sc : K, a * d - b * c = 1 ∧ sc ≠ 0 ∧
        (MH a b c d) *ᵥ (![0, 1, 0] : H → K) = sc • v := by
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h1 => hiso (by simp [hv0, h1])
      refine ⟨1, -v 2 / (2 * v 1), 0, 1, (v 1)⁻¹, by ring, inv_ne_zero hv1, ?_⟩
      funext i; fin_cases i <;>
        simp [MH, mulVec, dotProduct, Fin.sum_univ_three, hv0] <;> field_simp [hv1]
    · obtain ⟨δ, hδ⟩ := exists_sq_eq (v 1 ^ 2 - v 0 * v 2)
      have hδne : δ ≠ 0 := fun h0 => hiso (by rw [← hδ, h0]; ring)
      refine ⟨1, (δ - v 1) / v 0, -v 0 / (2 * δ), (v 1 + δ) / (2 * δ), δ⁻¹, ?_, inv_ne_zero hδne, ?_⟩
      · field_simp [hv0, hδne]; ring
      · funext i; fin_cases i <;>
          simp [MH, mulVec, dotProduct, Fin.sum_univ_three] <;>
          field_simp [hv0, hδne] <;>
          first | ring1 | linear_combination -hδ
  let M := MH a b c d
  obtain ⟨z', hz'ne, hz'⟩ := hidden_SL2 hdet hS hz hne
  let S' := Mᵀ * S * M
  have hS'_eig : (S' - lam • J0) *ᵥ (![0, 1, 0] : H → K) = 0 := by
    have hJ : Mᵀ * J0 * M = J0 := by simpa [M, hdet] using MH_mul_J0 a b c d
    have h1 : S' - lam • J0 = Mᵀ * (S - lam • J0) * M := by
      simp [S', Matrix.mul_sub, Matrix.sub_mul, hJ]
    rw [h1, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hM1, mulVec_smul, heig,
      smul_zero, mulVec_zero]
  have hS'_01 : S' 0 1 = 0 := by
    have := congrFun hS'_eig 0
    simp [J0, mulVec, dotProduct, Fin.sum_univ_three] at this
    exact this
  have hS'_21 : S' 2 1 = 0 := by
    have := congrFun hS'_eig 2
    simp [J0, mulVec, dotProduct, Fin.sum_univ_three] at this
    exact this
  have hS'_sym : ∀ i j, S' i j = S' j i := by
    intro i j
    simp only [S', Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    linear_combination M 0 i * M 1 j * (hS 0 1) + M 1 i * M 0 j * (hS 1 0) +
      M 0 i * M 2 j * (hS 0 2) + M 2 i * M 0 j * (hS 2 0) +
      M 1 i * M 2 j * (hS 1 2) + M 2 i * M 1 j * (hS 2 1)
  have hS'_eq : S' = !![S' 0 0, 0, S' 0 2; 0, S' 1 1, 0; S' 0 2, 0, S' 2 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hS'_01, hS'_21, (hS'_sym 1 0).trans hS'_01, (hS'_sym 1 2).trans hS'_21, hS'_sym 2 0]
  change Hidden (formCase1 S') z' at hz'
  rw [hS'_eq] at hz'
  have hJ0 := case1_diag_classification hz' hz'ne
  rw [← hS'_eq] at hJ0
  exact ⟨S' 0 2, eq_smul_J0_of_SL2 hdet hJ0⟩

/-- Complete Case 1 classification over an algebraically closed field of characteristic zero. -/
theorem case1_classification [IsAlgClosed K] {Ω : Form K} (hs : skew Ω)
    {z : Value K} (hz : Hidden Ω z) (hne : z ≠ 0) (hdet : (Qmat Ω).det ≠ 0) :
    ScalarSL2Orbit Ω := by
  let Q := Qmat Ω
  let G := Qᵀ
  have hGne : G.det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet
  let Ω₁ := Q.det⁻¹ • conjG G Ω
  let S₁ := Q.det⁻¹ • (Qᵀ * Smat Ω * Q)
  have hS₁_sym : ∀ i j, S₁ i j = S₁ j i := by
    intro i j
    simp only [S₁, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      Fin.sum_univ_three]
    have h01 := Smat_symm Ω 0 1; have h02 := Smat_symm Ω 0 2; have h12 := Smat_symm Ω 1 2
    linear_combination Q.det⁻¹ * (Q 0 i * Q 1 j - Q 1 i * Q 0 j) * h01 +
      Q.det⁻¹ * (Q 0 i * Q 2 j - Q 2 i * Q 0 j) * h02 +
      Q.det⁻¹ * (Q 1 i * Q 2 j - Q 2 i * Q 1 j) * h12
  have hΩ₁ : Ω₁ = formCase1 S₁ := by
    apply eq_buildForm_of_Qmat_Smat (skew_smul _ (conjG_skew G hs))
    · intro i
      rw [Qmat_smul, Qmat_conjG G hs]
      have hcm : cofG G * Q = Q.det • (1 : Matrix H H K) := by
        simpa [G, Matrix.det_transpose] using cofG_mul_transpose G
      rw [hcm, smul_smul, inv_mul_cancel₀ hdet, one_smul]
      fin_cases i <;> simp [Matrix.one_apply]
    · intro i
      rw [Qmat_smul, Qmat_conjG G hs]
      have hcm : cofG G * Q = Q.det • (1 : Matrix H H K) := by
        simpa [G, Matrix.det_transpose] using cofG_mul_transpose G
      rw [hcm, smul_smul, inv_mul_cancel₀ hdet, one_smul]
      fin_cases i <;> simp [Matrix.one_apply]
    · intro i
      rw [Qmat_smul, Qmat_conjG G hs]
      have hcm : cofG G * Q = Q.det • (1 : Matrix H H K) := by
        simpa [G, Matrix.det_transpose] using cofG_mul_transpose G
      rw [hcm, smul_smul, inv_mul_cancel₀ hdet, one_smul]
      fin_cases i <;> simp [Matrix.one_apply]
    · rw [Smat_smul, Smat_conjG G hs]; simp [S₁, G]
  have hz₁ : Hidden (formCase1 S₁) (actValG G z) := by
    rw [← hΩ₁]; simpa [Ω₁] using (hidden_conjG G hs hz).scale Q.det⁻¹ 1
  have hne₁ : actValG G z ≠ 0 := actValG_ne_zero hGne hne
  -- Step 2: Find eigenvalue lam of (S₁ - lam • J₀) via cubic root over IsAlgClosed K!
  obtain ⟨lam, hlam⟩ : ∃ lam : K, (S₁ - lam • J0).det = 0 := by
    let a₃ : K := -2
    let a₂ : K := 4 * S₁ 0 2 - S₁ 1 1
    let a₁ : K := 2 * (S₁ 0 0 * S₁ 2 2 - S₁ 0 2 ^ 2) + 2 * (S₁ 0 2 * S₁ 1 1 - S₁ 0 1 * S₁ 1 2)
    let a₀ : K := S₁.det
    obtain ⟨lam, hroot⟩ := exists_cubic_root (a := a₃) (b := a₂) (c := a₁) (d := a₀)
      (neg_ne_zero.mpr two_ne_zero)
    refine ⟨lam, ?_⟩
    have h01 := hS₁_sym 1 0; have h02 := hS₁_sym 2 0; have h12 := hS₁_sym 2 1
    rw [Matrix.det_fin_three]
    simp only [Matrix.sub_apply, Matrix.smul_apply, J0, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      h01, h02, h12]
    dsimp only [a₃, a₂, a₁, a₀] at hroot
    rw [Matrix.det_fin_three] at hroot
    simp only [h01, h02, h12] at hroot
    linear_combination hroot
  obtain ⟨v, hv_ne, hv_eig⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hlam
  -- Step 3: Split on whether v is J₀-isotropic (v 1 ^ 2 - v 0 * v 2 = 0)!
  have hS₁_J0 : ∃ t : K, S₁ = t • J0 := by
    by_cases hiso : v 1 ^ 2 - v 0 * v 2 ≠ 0
    · exact case1_of_nonisotropic_eigvec hS₁_sym hz₁ hne₁ hv_eig hiso
    · push Not at hiso
      obtain ⟨a, b, c, d, sc, hdetH, _hsc_ne, hM0⟩ :
          ∃ a b c d sc : K, a * d - b * c = 1 ∧ sc ≠ 0 ∧
            (MH a b c d) *ᵥ (![1, 0, 0] : H → K) = sc • v := by
        by_cases hv0 : v 0 = 0
        · have hv1 : v 1 = 0 := sq_eq_zero_iff.mp (by linear_combination hiso + hv0 * v 2 : v 1 ^ 2 = 0)
          have hv2 : v 2 ≠ 0 := fun h2 => hv_ne (by funext i; fin_cases i <;> simp [hv0, hv1, h2])
          refine ⟨0, 1, -1, 0, (v 2)⁻¹, by ring, inv_ne_zero hv2, ?_⟩
          funext i; fin_cases i <;>
            simp [MH, mulVec, dotProduct, Fin.sum_univ_three, hv0, hv1, hv2]
        · refine ⟨1, -v 1 / v 0, 0, 1, (v 0)⁻¹, by ring, inv_ne_zero hv0, ?_⟩
          funext i; fin_cases i <;>
            simp [MH, mulVec, dotProduct, Fin.sum_univ_three] <;>
            field_simp [hv0]
          linear_combination hiso
      let M := MH a b c d
      obtain ⟨z₂, hz₂ne, hz₂⟩ := hidden_SL2 hdetH hS₁_sym hz₁ hne₁
      let S₂ := Mᵀ * S₁ * M
      have hS₂_sym : ∀ i j, S₂ i j = S₂ j i := by
        intro i j
        simp only [S₂, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
        linear_combination M 0 i * M 1 j * (hS₁_sym 0 1) + M 1 i * M 0 j * (hS₁_sym 1 0) +
          M 0 i * M 2 j * (hS₁_sym 0 2) + M 2 i * M 0 j * (hS₁_sym 2 0) +
          M 1 i * M 2 j * (hS₁_sym 1 2) + M 2 i * M 1 j * (hS₁_sym 2 1)
      have hS₂_eig : (S₂ - lam • J0) *ᵥ (![1, 0, 0] : H → K) = 0 := by
        have hJ : Mᵀ * J0 * M = J0 := by simpa [M, hdetH] using MH_mul_J0 a b c d
        have h1 : S₂ - lam • J0 = Mᵀ * (S₁ - lam • J0) * M := by
          simp [S₂, Matrix.mul_sub, Matrix.sub_mul, hJ]
        rw [h1, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hM0, mulVec_smul, hv_eig,
          smul_zero, mulVec_zero]
      have h00 : S₂ 0 0 = 0 := by
        have := congrFun hS₂_eig 0; simp [J0, mulVec, dotProduct, Fin.sum_univ_three] at this; exact this
      have h10 : S₂ 1 0 = 0 := by
        have := congrFun hS₂_eig 1; simp [J0, mulVec, dotProduct, Fin.sum_univ_three] at this; exact this
      have h20 : S₂ 2 0 = lam := by
        have := congrFun hS₂_eig 2; simp [J0, mulVec, dotProduct, Fin.sum_univ_three] at this
        linear_combination this
      have h01 : S₂ 0 1 = 0 := (hS₂_sym 0 1).trans h10
      have h02 : S₂ 0 2 = lam := (hS₂_sym 0 2).trans h20
      have hS₂_J0 : ∃ t : K, S₂ = t • J0 := by
        by_cases h11 : S₂ 1 1 + 2 * lam ≠ 0
        · let μ : K := -(S₂ 1 1) / 2
          let w : H → K := ![-2 * S₂ 1 2 / (S₂ 1 1 + 2 * lam), 1, 0]
          have hw_eig : (S₂ - μ • J0) *ᵥ w = 0 := by
            have hdiv : (S₂ 1 1 + 2 * lam) * (-2 * S₂ 1 2 / (S₂ 1 1 + 2 * lam)) = -2 * S₂ 1 2 :=
              mul_div_cancel₀ _ h11
            funext i; fin_cases i <;>
              simp only [J0, w, μ, mulVec, dotProduct, Fin.sum_univ_three, h00, h01, h02, h10, h20,
                hS₂_sym 2 1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
                Matrix.tail_cons, Pi.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                Fin.isValue] <;>
              first | ring1 | linear_combination (1 / 2 : K) * hdiv
          have hw_iso : w 1 ^ 2 - w 0 * w 2 ≠ 0 := by simp [w]
          exact case1_of_nonisotropic_eigvec hS₂_sym hz₂ hz₂ne hw_eig hw_iso
        · push Not at h11
          have hs11 : S₂ 1 1 = -2 * lam := by linear_combination h11
          by_cases h12 : S₂ 1 2 = 0
          · have hS₂_eq : S₂ = !![0, 0, lam; 0, -2 * lam, 0; lam, 0, S₂ 2 2] := by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [h00, h01, h02, h10, h20, hs11, h12, (hS₂_sym 2 1).trans h12]
            change Hidden (formCase1 S₂) z₂ at hz₂
            rw [hS₂_eq] at hz₂
            have hres := case1_diag_classification hz₂ hz₂ne
            rw [← hS₂_eq] at hres
            exact ⟨lam, hres⟩
          · let s12 := S₂ 1 2
            let s22 := S₂ 2 2
            let t := s22 / (2 * s12)
            obtain ⟨z₃, hz₃ne, hz₃⟩ := hidden_SL2 (a := 1) (b := 0) (c := t) (d := 1) (by ring) hS₂_sym hz₂ hz₂ne
            let S₃ := (MH 1 0 t 1)ᵀ * S₂ * MH 1 0 t 1
            have hS₃_eq : S₃ = !![0, 0, lam; 0, -2 * lam, s12; lam, s12, 0] := by
              ext i j
              fin_cases i <;> fin_cases j <;>
                simp only [S₃, MH, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
                  Fin.isValue, Fin.reduceFinMk, Matrix.of_apply,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                  Matrix.head_cons, Matrix.tail_cons,
                  h00, h01, h02, h10, h20, hs11, hS₂_sym 2 1] <;>
                first | ring1 | (simp only [t, s12, s22]; field_simp [h12]; ring1)
            have hS₃_sym : ∀ i j, S₃ i j = S₃ j i := by
              rw [hS₃_eq]; intro i j; fin_cases i <;> fin_cases j <;> simp
            obtain ⟨r, hr⟩ := exists_sq_eq (-s12)
            have hrne : r ≠ 0 := fun h0 => h12 (by linear_combination hr - h0 * r)
            obtain ⟨z₄, hz₄ne, hz₄⟩ := hidden_SL2 (a := 0) (b := r⁻¹) (c := -r) (d := 0)
              (by field_simp [hrne]; ring) hS₃_sym hz₃ hz₃ne
            have hS₄ : (MH 0 r⁻¹ (-r) 0)ᵀ * S₃ * MH 0 r⁻¹ (-r) 0 =
                !![0, 1, lam; 1, -2 * lam, 0; lam, 0, 0] := by
              rw [hS₃_eq]
              have hbc : r⁻¹ * (-r) = -1 := by field_simp [hrne]
              have hunit : -((r⁻¹) ^ 2 * s12) = 1 := by
                rw [inv_pow, hr]; field_simp [h12]; exact div_self h12
              ext i j
              fin_cases i <;> fin_cases j <;>
                simp only [MH, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
                  Fin.isValue, Fin.reduceFinMk, Matrix.of_apply,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                  Matrix.head_cons, Matrix.tail_cons, hbc] <;>
                first | ring1 | (field_simp [hrne]; ring1) | linear_combination hunit
            rw [hS₄] at hz₄
            exact absurd (typeC_zero lam hz₄) hz₄ne
      obtain ⟨t, ht⟩ := hS₂_J0
      exact ⟨t, eq_smul_J0_of_SL2 hdetH ht⟩
  obtain ⟨t, ht⟩ := hS₁_J0
  refine ⟨hdet, t * Q.det, ?_⟩
  have h1 := congrArg (Q.det • ·) ht
  simp only [S₁, smul_smul] at h1
  rw [mul_inv_cancel₀ hdet, one_smul, mul_comm] at h1
  exact h1
end Case1Elim

/-! ### 5. Main Classification Theorem -/

/-- **Pure Algebraic Classification of `SymbolPair.Hidden`**:
Over an algebraically closed field `K` of characteristic zero, any skew-symmetric `6 × 6` form `Ω`
carrying a nonzero hidden vector `z` lies in `IsotropicRoot Ω ∨ Planar4 Ω ∨ ScalarSL2Orbit Ω`. -/
theorem symbolPair_classification {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {Ω : Form K} (hs : skew Ω) {z : Value K} (hz : Hidden Ω z) (hne : z ≠ 0) :
    IsotropicRoot Ω ∨ Planar4 Ω ∨ ScalarSL2Orbit Ω := by
  by_cases hir : IsotropicRoot Ω
  · exact Or.inl hir
  · by_cases hdet : (Qmat Ω).det = 0
    · exact Or.inr (Or.inl (case2_classification hs hz hne hdet hir))
    · exact Or.inr (Or.inr (case1_classification hs hz hne hdet))
end Gromov.CurvedNonlinear.SymbolPairClass
end
