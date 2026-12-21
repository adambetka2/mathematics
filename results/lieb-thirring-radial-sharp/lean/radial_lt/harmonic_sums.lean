module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace RadialLiebThirring

/-- Multiplicity `dim H_ℓ(S^{d-1})` of degree-`ℓ` spherical harmonics in `ℝ^d` (`d ≥ 3`). -/
def harmonicDim (d ℓ : ℕ) : ℝ :=
  ((2 * (ℓ : ℝ) + (d : ℝ) - 2) / ((d : ℝ) - 2)) * (Nat.choose (ℓ + d - 3) (d - 3) : ℝ)

/-- Radial centrifugal eigenvalue `c_d(ℓ) = ℓ(ℓ + d - 2) + (d - 1)(d - 3)/4` on `L²(0, ∞; dr)`. -/
def centrifugal (d ℓ : ℕ) : ℝ :=
  (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 2) + ((d : ℝ) - 1) * ((d : ℝ) - 3) / 4

/-- Cumulative spherical-harmonic multiplicity `M_d(L) = ∑_{ℓ=0}^L d_d(ℓ)`. -/
def cumDim (d L : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.range (L + 1), harmonicDim d ℓ

/-- Cumulative centrifugal energy `E_d(L) = ∑_{ℓ=0}^L d_d(ℓ) c_d(ℓ)`. -/
def cumCentrifugal (d L : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.range (L + 1), harmonicDim d ℓ * centrifugal d ℓ

lemma centrifugal_eq_sq (d ℓ : ℕ) :
    centrifugal d ℓ = ((ℓ : ℝ) + ((d : ℝ) - 2) / 2) ^ 2 - 1 / 4 := by
  unfold centrifugal
  ring

lemma centrifugal_nonneg {d : ℕ} (hd : 3 ≤ d) (ℓ : ℕ) : 0 ≤ centrifugal d ℓ := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  unfold centrifugal
  nlinarith

lemma centrifugal_strictMono {d : ℕ} (hd : 3 ≤ d) : StrictMono (centrifugal d) := by
  intro a b hab
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  unfold centrifugal
  nlinarith

lemma harmonicDim_nonneg {d : ℕ} (hd : 3 ≤ d) (ℓ : ℕ) : 0 ≤ harmonicDim d ℓ := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hnum : 0 ≤ 2 * (ℓ : ℝ) + (d : ℝ) - 2 := by linarith
  have hden : 0 < (d : ℝ) - 2 := by linarith
  unfold harmonicDim
  positivity

lemma harmonicDim_zero {d : ℕ} (hd : 3 ≤ d) : harmonicDim d 0 = 1 := by
  have hd2 : ((d : ℝ) - 2) ≠ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold harmonicDim
  simp [Nat.choose_self, hd2]

lemma harmonicDim_one {d : ℕ} (hd : 3 ≤ d) : harmonicDim d 1 = d := by
  have hd2 : ((d : ℝ) - 2) ≠ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hch : Nat.choose (1 + d - 3) (d - 3) = d - 2 := by
    have h1 : 1 + d - 3 = (d - 3) + 1 := by omega
    rw [h1, Nat.choose_succ_self_right]
    omega
  unfold harmonicDim
  rw [hch]
  have hd_cast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ d)]
    norm_num
  rw [hd_cast]
  field_simp [hd2]
  ring

lemma harmonicDim_3d (ℓ : ℕ) : harmonicDim 3 ℓ = 2 * (ℓ : ℝ) + 1 := by
  unfold harmonicDim
  norm_num
  ring

lemma centrifugal_3d (ℓ : ℕ) : centrifugal 3 ℓ = (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
  unfold centrifugal
  ring

/-- Helper: `(k)! * C(n + k, k) = ∏_{j=1}^k (n + j)`. -/
lemma factorial_mul_choose_eq_prod (n k : ℕ) :
    (Nat.factorial k : ℝ) * (Nat.choose (n + k) k : ℝ) =
      ∏ j ∈ Finset.Icc 1 k, ((n : ℝ) + (j : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.prod_insert (by simp), ← ih]
    have hrec : (k + 1) * Nat.choose (n + (k + 1)) (k + 1) =
        (n + k + 1) * Nat.choose (n + k) k := by
      have h := Nat.add_one_mul_choose_eq (n + k) k
      have h1 : n + k + 1 = n + (k + 1) := by omega
      rw [h1] at h
      linarith
    have hrecR : ((k + 1 : ℕ) : ℝ) * (Nat.choose (n + (k + 1)) (k + 1) : ℝ) =
        ((n + k + 1 : ℕ) : ℝ) * (Nat.choose (n + k) k : ℝ) := by
      exact_mod_cast hrec
    rw [Nat.factorial_succ, Nat.cast_mul]
    push_cast at hrecR ⊢
    linear_combination (Nat.factorial k : ℝ) * hrecR

/-- Exact combinatorial identity: `harmonicDim d ℓ = C(ℓ+d-1, d-1) - C(ℓ+d-3, d-1)` for `ℓ ≥ 2`. -/
lemma harmonicDim_eq_choose_sub {d ℓ : ℕ} (hd : 3 ≤ d) (hℓ : 2 ≤ ℓ) :
    harmonicDim d ℓ =
      (Nat.choose (ℓ + d - 1) (d - 1) : ℝ) - (Nat.choose (ℓ + d - 3) (d - 1) : ℝ) := by
  have hd2 : ((d : ℝ) - 2) ≠ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hfac_pos : (0 : ℝ) < (Nat.factorial (d - 1) : ℝ) := by positivity
  have hfac_ne : (Nat.factorial (d - 1) : ℝ) ≠ 0 := hfac_pos.ne'
  apply mul_left_cancel₀ hfac_ne
  have h1 : (Nat.factorial (d - 1) : ℝ) * (Nat.choose (ℓ + d - 1) (d - 1) : ℝ) =
      ∏ j ∈ Finset.Icc 1 (d - 1), ((ℓ : ℝ) + (j : ℝ)) := by
    have heq : ℓ + d - 1 = ℓ + (d - 1) := by omega
    rw [heq]
    exact factorial_mul_choose_eq_prod ℓ (d - 1)
  have h2 : (Nat.factorial (d - 1) : ℝ) * (Nat.choose (ℓ + d - 3) (d - 1) : ℝ) =
      ∏ j ∈ Finset.Icc 1 (d - 1), (((ℓ - 2 : ℕ) : ℝ) + (j : ℝ)) := by
    have heq : ℓ + d - 3 = (ℓ - 2) + (d - 1) := by omega
    rw [heq]
    exact factorial_mul_choose_eq_prod (ℓ - 2) (d - 1)
  have h3 : (Nat.factorial (d - 3) : ℝ) * (Nat.choose (ℓ + d - 3) (d - 3) : ℝ) =
      ∏ j ∈ Finset.Icc 1 (d - 3), ((ℓ : ℝ) + (j : ℝ)) := by
    have heq : ℓ + d - 3 = ℓ + (d - 3) := by omega
    rw [heq]
    exact factorial_mul_choose_eq_prod ℓ (d - 3)
  have hprod1 : ∏ j ∈ Finset.Icc 1 (d - 1), ((ℓ : ℝ) + (j : ℝ)) =
      ((ℓ : ℝ) + (d : ℝ) - 1) * ((ℓ : ℝ) + (d : ℝ) - 2) *
        ∏ j ∈ Finset.Icc 1 (d - 3), ((ℓ : ℝ) + (j : ℝ)) := by
    have hs1 : Finset.Icc 1 (d - 1) = insert (d - 1) (Finset.Icc 1 (d - 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hs2 : Finset.Icc 1 (d - 2) = insert (d - 2) (Finset.Icc 1 (d - 3)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs1, Finset.prod_insert (by simp; omega), hs2, Finset.prod_insert (by simp; omega)]
    have hc1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hc2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc1, hc2]; ring
  have hprod2 : ∏ j ∈ Finset.Icc 1 (d - 1), (((ℓ - 2 : ℕ) : ℝ) + (j : ℝ)) =
      ((ℓ : ℝ) - 1) * (ℓ : ℝ) * ∏ j ∈ Finset.Icc 1 (d - 3), ((ℓ : ℝ) + (j : ℝ)) := by
    have hs1 : Finset.Icc 1 (d - 1) = insert 1 (insert 2 (Finset.Icc 3 (d - 1))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs1, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    have hshift : ∏ j ∈ Finset.Icc 3 (d - 1), (((ℓ - 2 : ℕ) : ℝ) + (j : ℝ)) =
        ∏ j ∈ Finset.Icc 1 (d - 3), ((ℓ : ℝ) + (j : ℝ)) := by
      refine Finset.prod_bij (fun j _ => j - 2) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro b hb; refine ⟨b + 2, ?_, by omega⟩; simp only [Finset.mem_Icc] at hb ⊢; omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        have hℓ2 : ((ℓ - 2 : ℕ) : ℝ) = (ℓ : ℝ) - 2 := by rw [Nat.cast_sub hℓ]; norm_num
        have hj2 : ((j - 2 : ℕ) : ℝ) = (j : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [hℓ2, hj2]; ring
    rw [hshift]
    have hℓ2 : ((ℓ - 2 : ℕ) : ℝ) = (ℓ : ℝ) - 2 := by rw [Nat.cast_sub hℓ]; norm_num
    rw [hℓ2]; push_cast; ring
  have hfac_split : (Nat.factorial (d - 1) : ℝ) =
      ((d : ℝ) - 1) * ((d : ℝ) - 2) * (Nat.factorial (d - 3) : ℝ) := by
    have hA : d - 1 = (d - 2) + 1 := by omega
    have hB : d - 2 = (d - 3) + 1 := by omega
    rw [hA, Nat.factorial_succ, hB, Nat.factorial_succ]
    push_cast
    have hc3 : ((d - 3 : ℕ) : ℝ) = (d : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc3]
    ring
  rw [mul_sub, h1, h2, hprod1, hprod2]
  unfold harmonicDim
  rw [hfac_split]
  have hcancel :
      ((d : ℝ) - 1) * ((d : ℝ) - 2) * (Nat.factorial (d - 3) : ℝ) *
        ((2 * (ℓ : ℝ) + (d : ℝ) - 2) / ((d : ℝ) - 2) * (Nat.choose (ℓ + d - 3) (d - 3) : ℝ)) =
      ((d : ℝ) - 1) * (2 * (ℓ : ℝ) + (d : ℝ) - 2) *
        ((Nat.factorial (d - 3) : ℝ) * (Nat.choose (ℓ + d - 3) (d - 3) : ℝ)) := by
    field_simp [hd2]
  rw [hcancel, h3]
  ring

/-- Helper: `((d - 1)! / 2) * harmonicDim d (L + 1) = ((d - 1)/2) * (2L + d) * ∏_{j=2}^{d-2} (L + j)`. -/
lemma half_fac_mul_harmonicDim_succ {d : ℕ} (hd : 3 ≤ d) (L : ℕ) :
    (Nat.factorial (d - 1) : ℝ) / 2 * harmonicDim d (L + 1) =
      (((d : ℝ) - 1) / 2) * (2 * (L : ℝ) + (d : ℝ)) *
        ∏ j ∈ Finset.Icc 2 (d - 2), ((L : ℝ) + (j : ℝ)) := by
  have hd2 : ((d : ℝ) - 2) ≠ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hfac_split : (Nat.factorial (d - 1) : ℝ) =
      ((d : ℝ) - 1) * ((d : ℝ) - 2) * (Nat.factorial (d - 3) : ℝ) := by
    have hA : d - 1 = (d - 2) + 1 := by omega
    have hB : d - 2 = (d - 3) + 1 := by omega
    rw [hA, Nat.factorial_succ, hB, Nat.factorial_succ]
    push_cast
    have h3 : ((d - 3 : ℕ) : ℝ) = (d : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [h3]; ring
  have h3 : (Nat.factorial (d - 3) : ℝ) * (Nat.choose (L + 1 + d - 3) (d - 3) : ℝ) =
      ∏ j ∈ Finset.Icc 2 (d - 2), ((L : ℝ) + (j : ℝ)) := by
    have heq : L + 1 + d - 3 = (L + 1) + (d - 3) := by omega
    rw [heq, factorial_mul_choose_eq_prod (L + 1) (d - 3)]
    refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro a _ b _ hab; omega
    · intro b hb; simp only [Finset.mem_Icc] at hb; refine ⟨b - 1, ?_, by omega⟩; simp only [Finset.mem_Icc]; omega
    · intro j _; push_cast; ring
  unfold harmonicDim
  rw [hfac_split]
  have hstep :
      ((d : ℝ) - 1) * ((d : ℝ) - 2) * (Nat.factorial (d - 3) : ℝ) / 2 *
        ((2 * ((L + 1 : ℕ) : ℝ) + (d : ℝ) - 2) / ((d : ℝ) - 2) *
          (Nat.choose (L + 1 + d - 3) (d - 3) : ℝ)) =
      (((d : ℝ) - 1) / 2) * (2 * (L : ℝ) + (d : ℝ)) *
        ((Nat.factorial (d - 3) : ℝ) * (Nat.choose (L + 1 + d - 3) (d - 3) : ℝ)) := by
    push_cast
    field_simp [hd2]
    ring
  rw [hstep, h3]

/-- Exact cumulative spherical-harmonic dimension product formula for all `d ≥ 3, L : ℕ`. -/
theorem cumDim_formula {d : ℕ} (hd : 3 ≤ d) (L : ℕ) :
    (Nat.factorial (d - 1) : ℝ) / 2 * cumDim d L =
      ((L : ℝ) + ((d : ℝ) - 1) / 2) * ∏ j ∈ Finset.Icc 1 (d - 2), ((L : ℝ) + (j : ℝ)) := by
  induction L with
  | zero =>
    unfold cumDim
    simp only [Finset.sum_range_one, harmonicDim_zero hd, mul_one, Nat.cast_zero, zero_add]
    have hprod : ∏ j ∈ Finset.Icc 1 (d - 2), (j : ℝ) = (Nat.factorial (d - 2) : ℝ) := by
      have h := factorial_mul_choose_eq_prod 0 (d - 2)
      simp only [zero_add, Nat.choose_self, Nat.cast_one, mul_one, Nat.cast_zero] at h
      exact h.symm
    rw [hprod]
    have hfac : d - 1 = (d - 2) + 1 := by omega
    rw [hfac, Nat.factorial_succ]
    push_cast
    have hc : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc]; ring
  | succ L ih =>
    unfold cumDim at ih ⊢
    rw [Finset.sum_range_succ, mul_add, ih, half_fac_mul_harmonicDim_succ hd L]
    have hsplit_L : ∏ j ∈ Finset.Icc 1 (d - 2), ((L : ℝ) + (j : ℝ)) =
        ((L : ℝ) + 1) * ∏ j ∈ Finset.Icc 2 (d - 2), ((L : ℝ) + (j : ℝ)) := by
      have hs : Finset.Icc 1 (d - 2) = insert 1 (Finset.Icc 2 (d - 2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.prod_insert (by simp)]
      push_cast; ring
    have hsplit_succ : ∏ j ∈ Finset.Icc 1 (d - 2), (((L + 1 : ℕ) : ℝ) + (j : ℝ)) =
        ((L : ℝ) + (d : ℝ) - 1) * ∏ j ∈ Finset.Icc 2 (d - 2), ((L : ℝ) + (j : ℝ)) := by
      have hshift : ∏ j ∈ Finset.Icc 1 (d - 2), (((L + 1 : ℕ) : ℝ) + (j : ℝ)) =
          ∏ j ∈ Finset.Icc 2 (d - 1), ((L : ℝ) + (j : ℝ)) := by
        refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro a _ b _ hab; omega
        · intro b hb; simp only [Finset.mem_Icc] at hb; refine ⟨b - 1, ?_, by omega⟩; simp only [Finset.mem_Icc]; omega
        · intro j _; push_cast; ring
      rw [hshift]
      have hs : Finset.Icc 2 (d - 1) = insert (d - 1) (Finset.Icc 2 (d - 2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.prod_insert (by simp; omega)]
      have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [hc]; ring
    rw [hsplit_L, hsplit_succ]
    push_cast
    ring

/-- Exact telescoping identity for the cumulative centrifugal energy `E_d(L)` for all `d ≥ 3, L : ℕ`. -/
theorem cumCentrifugal_eq {d : ℕ} (hd : 3 ≤ d) (L : ℕ) :
    cumCentrifugal d L =
      (((d : ℝ) - 1) / ((d : ℝ) + 1)) *
        (((L : ℝ) + ((d : ℝ) - 1) / 2) ^ 2 - 1) * cumDim d L := by
  have hfac_ne : (Nat.factorial (d - 1) : ℝ) / 2 ≠ 0 := by positivity
  have hd1_ne : ((d : ℝ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hfac_ne
  rw [show (Nat.factorial (d - 1) : ℝ) / 2 *
        ((((d : ℝ) - 1) / ((d : ℝ) + 1)) *
          (((L : ℝ) + ((d : ℝ) - 1) / 2) ^ 2 - 1) * cumDim d L) =
      (((d : ℝ) - 1) / ((d : ℝ) + 1)) *
        (((L : ℝ) + ((d : ℝ) - 1) / 2) ^ 2 - 1) *
        ((Nat.factorial (d - 1) : ℝ) / 2 * cumDim d L) by ring]
  rw [cumDim_formula hd L]
  induction L with
  | zero =>
    unfold cumCentrifugal
    simp only [Finset.sum_range_one, harmonicDim_zero hd, one_mul, Nat.cast_zero, zero_add]
    have hprod : ∏ j ∈ Finset.Icc 1 (d - 2), (j : ℝ) = (Nat.factorial (d - 2) : ℝ) := by
      have h := factorial_mul_choose_eq_prod 0 (d - 2)
      simp only [zero_add, Nat.choose_self, Nat.cast_one, mul_one, Nat.cast_zero] at h
      exact h.symm
    rw [hprod]
    have hfac : d - 1 = (d - 2) + 1 := by omega
    rw [hfac, Nat.factorial_succ]
    have hc : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    unfold centrifugal
    push_cast
    rw [hc]
    field_simp [hd1_ne]
    ring
  | succ L ih =>
    unfold cumCentrifugal at ih ⊢
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [show (Nat.factorial (d - 1) : ℝ) / 2 * (harmonicDim d (L + 1) * centrifugal d (L + 1)) =
        ((Nat.factorial (d - 1) : ℝ) / 2 * harmonicDim d (L + 1)) * centrifugal d (L + 1) by ring,
      half_fac_mul_harmonicDim_succ hd L]
    have hsplit_L : ∏ j ∈ Finset.Icc 1 (d - 2), ((L : ℝ) + (j : ℝ)) =
        ((L : ℝ) + 1) * ∏ j ∈ Finset.Icc 2 (d - 2), ((L : ℝ) + (j : ℝ)) := by
      have hs : Finset.Icc 1 (d - 2) = insert 1 (Finset.Icc 2 (d - 2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.prod_insert (by simp)]
      push_cast; ring
    have hsplit_succ : ∏ j ∈ Finset.Icc 1 (d - 2), (((L + 1 : ℕ) : ℝ) + (j : ℝ)) =
        ((L : ℝ) + (d : ℝ) - 1) * ∏ j ∈ Finset.Icc 2 (d - 2), ((L : ℝ) + (j : ℝ)) := by
      have hshift : ∏ j ∈ Finset.Icc 1 (d - 2), (((L + 1 : ℕ) : ℝ) + (j : ℝ)) =
          ∏ j ∈ Finset.Icc 2 (d - 1), ((L : ℝ) + (j : ℝ)) := by
        refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro a _ b _ hab; omega
        · intro b hb; simp only [Finset.mem_Icc] at hb; refine ⟨b - 1, ?_, by omega⟩; simp only [Finset.mem_Icc]; omega
        · intro j _; push_cast; ring
      rw [hshift]
      have hs : Finset.Icc 2 (d - 1) = insert (d - 1) (Finset.Icc 2 (d - 2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.prod_insert (by simp; omega)]
      have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [hc]; ring
    rw [hsplit_L, hsplit_succ]
    unfold centrifugal
    push_cast
    field_simp [hd1_ne]
    ring

/-- Index-reversal pairing identity: `((d-1)!/2 * M_d(L))^2 = Y^2 ∏_{j=1}^{d-2} (Y^2 - ((d-1)/2 - j)^2)`. -/
theorem cumDim_sq_eq_paired_prod {d : ℕ} (hd : 3 ≤ d) (L : ℕ) :
    ((Nat.factorial (d - 1) : ℝ) / 2 * cumDim d L) ^ 2 =
      ((L : ℝ) + ((d : ℝ) - 1) / 2) ^ 2 *
        ∏ j ∈ Finset.Icc 1 (d - 2),
          (((L : ℝ) + ((d : ℝ) - 1) / 2) ^ 2 - (((d : ℝ) - 1) / 2 - (j : ℝ)) ^ 2) := by
  rw [cumDim_formula hd L, mul_pow]
  congr 1
  rw [sq]
  have hrev : ∏ j ∈ Finset.Icc 1 (d - 2), ((L : ℝ) + (j : ℝ)) =
      ∏ j ∈ Finset.Icc 1 (d - 2), ((L : ℝ) + (((d - 1 - j : ℕ) : ℝ))) := by
    refine Finset.prod_bij (fun j _ => d - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
    · intro b hb; refine ⟨d - 1 - b, ?_, by simp only [Finset.mem_Icc] at hb; omega⟩
      simp only [Finset.mem_Icc] at hb ⊢; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      congr 1; exact_mod_cast (show j = d - 1 - (d - 1 - j) by omega)
  conv_lhs => rhs; rw [hrev]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  simp only [Finset.mem_Icc] at hj
  have hsub : ((d - 1 - j : ℕ) : ℝ) = (d : ℝ) - 1 - (j : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  rw [hsub]
  ring

/-- Exact discrete variance sum: `∑_{j=1}^{d-2} ((d - 1)/2 - j)^2 = (d - 1)(d - 2)(d - 3)/12`. -/
theorem centered_sq_sum (d : ℕ) (hd : 3 ≤ d) :
    ∑ j ∈ Finset.Icc 1 (d - 2), (((d : ℝ) - 1) / 2 - (j : ℝ)) ^ 2 =
      ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((d : ℝ) - 3) / 12 := by
  have hsum1 : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, (j : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hs : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert (by simp), ih]
      push_cast; ring
  have hsum2 : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hs : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert (by simp), ih]
      push_cast; ring
  have hexpand : ∑ j ∈ Finset.Icc 1 (d - 2), (((d : ℝ) - 1) / 2 - (j : ℝ)) ^ 2 =
      ∑ j ∈ Finset.Icc 1 (d - 2),
        ((((d : ℝ) - 1) / 2) ^ 2 - ((d : ℝ) - 1) * (j : ℝ) + (j : ℝ) ^ 2) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    ← Finset.mul_sum, hsum1, hsum2]
  have hcard : (Finset.Icc 1 (d - 2)).card = d - 2 := by
    rw [Nat.card_Icc]; omega
  rw [hcard, nsmul_eq_mul]
  have hc : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [hc]
  ring

end RadialLiebThirring
