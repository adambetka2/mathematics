module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open Real Filter Topology Finset Set

namespace YMMassGap.Axis.Row

def rowP {m : ℕ} (c : Fin (m + 1) → ℝ) (z : ℝ) : ℝ :=
  ∑ r : Fin (m + 1), c r * z ^ (2 * r.val)

def rowDP {m : ℕ} (c : Fin (m + 1) → ℝ) (z : ℝ) : ℝ :=
  ∑ r : Fin (m + 1), c r * ((2 * r.val : ℕ) : ℝ) * z ^ (2 * r.val - 1)

def rowF {m : ℕ} (c : Fin (m + 1) → ℝ) (z : ℝ) : ℝ :=
  (rowP c z) ^ (1 / ((2 * m : ℕ) : ℝ))

def rowTheta {m : ℕ} (c : Fin (m + 1) → ℝ) (z : ℝ) : ℝ :=
  (∑ r : Fin (m + 1), (r.val : ℝ) * c r * z ^ (2 * r.val)) / ((m : ℝ) * rowP c z)

def rowV {m : ℕ} (c : Fin (m + 1) → ℝ) (z : ℝ) : ℝ := 1 - rowTheta c z

lemma rowP_ge_one {m : ℕ} {c : Fin (m + 1) → ℝ} (hc0 : c 0 = 1) (hcnn : ∀ r, 0 ≤ c r) (z : ℝ) :
    1 ≤ rowP c z := by
  unfold rowP
  have h0 : (1 : ℝ) = c 0 * z ^ (2 * (0 : Fin (m + 1)).val) := by simp [hc0]
  rw [h0]
  exact Finset.single_le_sum (f := fun r : Fin (m + 1) => c r * z ^ (2 * r.val))
    (fun r _ => mul_nonneg (hcnn r) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg z) r.val))
    (Finset.mem_univ 0)

lemma rowP_pos {m : ℕ} {c : Fin (m + 1) → ℝ} (hc0 : c 0 = 1) (hcnn : ∀ r, 0 ≤ c r) (z : ℝ) :
    0 < rowP c z := lt_of_lt_of_le zero_lt_one (rowP_ge_one hc0 hcnn z)

lemma rowP_hasDerivAt {m : ℕ} (c : Fin (m + 1) → ℝ) (z : ℝ) :
    HasDerivAt (rowP c) (rowDP c z) z := by
  unfold rowP rowDP
  refine HasDerivAt.fun_sum fun r _ => ?_
  convert (hasDerivAt_pow (2 * r.val) z).const_mul (c r) using 1
  ring

lemma mul_rowDP_eq {m : ℕ} (c : Fin (m + 1) → ℝ) (z : ℝ) :
    z * rowDP c z = ∑ r : Fin (m + 1), 2 * (r.val : ℝ) * c r * z ^ (2 * r.val) := by
  unfold rowDP
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  cases h : r.val with
  | zero => simp
  | succ k =>
    have hpow : z * z ^ (2 * (k + 1) - 1) = z ^ (2 * (k + 1)) := by
      have : 2 * (k + 1) = (2 * (k + 1) - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
    have hcast : ((2 * (k + 1) : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    calc z * (c r * (2 * ((k + 1 : ℕ) : ℝ)) * z ^ (2 * (k + 1) - 1))
        = 2 * ((k + 1 : ℕ) : ℝ) * c r * (z * z ^ (2 * (k + 1) - 1)) := by ring
      _ = 2 * ((k + 1 : ℕ) : ℝ) * c r * z ^ (2 * (k + 1)) := by rw [hpow]

theorem rowTheta_eq_logDeriv_F {m : ℕ} (hm : 1 ≤ m) {c : Fin (m + 1) → ℝ}
    (hc0 : c 0 = 1) (hcnn : ∀ r, 0 ≤ c r) (z : ℝ) :
    HasDerivAt (rowF c) (rowF c z * (rowDP c z / (((2 * m : ℕ) : ℝ) * rowP c z))) z ∧
    rowTheta c z = z * deriv (rowF c) z / rowF c z := by
  have hP : 0 < rowP c z := rowP_pos hc0 hcnn z
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * m by omega)
  let α : ℝ := 1 / ((2 * m : ℕ) : ℝ)
  have hF_deriv : HasDerivAt (rowF c) (α * (rowP c z) ^ (α - 1) * rowDP c z) z := by
    have h1 := (Real.hasDerivAt_rpow_const (Or.inl hP.ne') (p := α)).comp z (rowP_hasDerivAt c z)
    exact h1
  have hval : α * (rowP c z) ^ (α - 1) * rowDP c z =
      rowF c z * (rowDP c z / (((2 * m : ℕ) : ℝ) * rowP c z)) := by
    unfold rowF
    have hrpow : (rowP c z) ^ (α - 1) = (rowP c z) ^ α / rowP c z := by
      rw [Real.rpow_sub hP, Real.rpow_one]
    rw [hrpow]; dsimp only [α]; field_simp [hP.ne', h2m_pos.ne']
  rw [hval] at hF_deriv
  refine ⟨hF_deriv, ?_⟩
  rw [hF_deriv.deriv]
  have hF_pos : 0 < rowF c z := Real.rpow_pos_of_pos hP _
  unfold rowTheta
  have hsum : ∑ r : Fin (m + 1), 2 * (r.val : ℝ) * c r * z ^ (2 * r.val) =
      2 * ∑ r : Fin (m + 1), (r.val : ℝ) * c r * z ^ (2 * r.val) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
  have hmul : z * rowDP c z = 2 * ∑ r : Fin (m + 1), (r.val : ℝ) * c r * z ^ (2 * r.val) := by
    rw [mul_rowDP_eq, hsum]
  have hcast2m : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  rw [hcast2m]
  have hrhs : z * (rowF c z * (rowDP c z / (2 * (m : ℝ) * rowP c z))) / rowF c z =
      (z * rowDP c z) / (2 * (m : ℝ) * rowP c z) := by
    field_simp [hF_pos.ne', hm_pos.ne', hP.ne']
  rw [hrhs, hmul]
  field_simp [hm_pos.ne', hP.ne']

theorem rowTheta_hasDerivAt_var {m : ℕ} (hm : 1 ≤ m) {c : Fin (m + 1) → ℝ}
    (hc0 : c 0 = 1) (hcm : 0 < c (Fin.last m)) (hcnn : ∀ r, 0 ≤ c r) {z : ℝ} (hz : 0 < z) :
    let w : Fin (m + 1) → ℝ := fun r => c r * z ^ (2 * r.val) / rowP c z
    let var : ℝ := ∑ r : Fin (m + 1), w r * ((r.val : ℝ) / (m : ℝ) - rowTheta c z) ^ 2
    HasDerivAt (rowTheta c) (((2 * m : ℕ) : ℝ) * var / z) z ∧
    0 < var ∧
    0 < rowTheta c z ∧ rowTheta c z < 1 := by
  dsimp only
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hP : 0 < rowP c z := rowP_pos hc0 hcnn z
  let S0 : ℝ → ℝ := fun x => rowP c x
  let S1 : ℝ → ℝ := fun x => ∑ r : Fin (m + 1), (r.val : ℝ) * c r * x ^ (2 * r.val)
  let S2 : ℝ → ℝ := fun x => ∑ r : Fin (m + 1), (r.val : ℝ) ^ 2 * c r * x ^ (2 * r.val)
  have hS1_deriv : HasDerivAt S1 ((2 * S2 z) / z) z := by
    have hterm : ∀ r : Fin (m + 1), HasDerivAt (fun x : ℝ => (r.val : ℝ) * c r * x ^ (2 * r.val))
        ((2 * (r.val : ℝ) ^ 2 * c r * z ^ (2 * r.val)) / z) z := fun r => by
      have hd := (hasDerivAt_pow (2 * r.val) z).const_mul ((r.val : ℝ) * c r)
      convert hd using 1
      cases h : r.val with
      | zero => simp
      | succ k =>
        have hpow : z * z ^ (2 * (k + 1) - 1) = z ^ (2 * (k + 1)) := by
          have : 2 * (k + 1) = (2 * (k + 1) - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ']
        have hcast : ((2 * (k + 1) : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast, ← hpow]; field_simp [hz.ne']
    have hs := HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) => hterm r
    convert hs using 1
    dsimp only [S2]; rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hS0_deriv : HasDerivAt S0 ((2 * S1 z) / z) z := by
    have hd := rowP_hasDerivAt c z
    convert hd using 1
    have hmul : z * rowDP c z = 2 * S1 z := by
      rw [mul_rowDP_eq]; dsimp only [S1]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [← hmul]; field_simp [hz.ne']

  have hth_deriv : HasDerivAt (rowTheta c)
      (2 * (S2 z * S0 z - (S1 z) ^ 2) / ((m : ℝ) * (S0 z) ^ 2 * z)) z := by
    have heq : rowTheta c = fun x => S1 x / ((m : ℝ) * S0 x) := rfl
    rw [heq]
    have hd := hS1_deriv.fun_div (hS0_deriv.const_mul (m : ℝ)) (mul_ne_zero hm_pos.ne' hP.ne')
    convert hd using 1
    field_simp [hm_pos.ne', hP.ne', hz.ne']

  let w : Fin (m + 1) → ℝ := fun r => c r * z ^ (2 * r.val) / rowP c z
  have hw_sum : ∑ r : Fin (m + 1), w r = 1 := by
    dsimp only [w]; rw [← Finset.sum_div]; exact div_self hP.ne'
  have hw_mean : ∑ r : Fin (m + 1), w r * ((r.val : ℝ) / (m : ℝ)) = rowTheta c z := by
    dsimp only [w]; unfold rowTheta
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hw_sq : ∑ r : Fin (m + 1), w r * ((r.val : ℝ) / (m : ℝ)) ^ 2 = S2 z / ((m : ℝ) ^ 2 * S0 z) := by
    dsimp only [w, S2, S0]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hvar_eq : ∑ r : Fin (m + 1), w r * ((r.val : ℝ) / (m : ℝ) - rowTheta c z) ^ 2 =
      (S2 z * S0 z - (S1 z) ^ 2) / ((m : ℝ) ^ 2 * (S0 z) ^ 2) := by
    have hexp : ∑ r : Fin (m + 1), w r * ((r.val : ℝ) / (m : ℝ) - rowTheta c z) ^ 2 =
        (∑ r : Fin (m + 1), w r * ((r.val : ℝ) / (m : ℝ)) ^ 2) -
        2 * rowTheta c z * (∑ r : Fin (m + 1), w r * ((r.val : ℝ) / (m : ℝ))) +
        (rowTheta c z) ^ 2 * (∑ r : Fin (m + 1), w r) := by
      have h1 : ∀ r : Fin (m + 1), w r * ((r.val : ℝ) / (m : ℝ) - rowTheta c z) ^ 2 =
          w r * ((r.val : ℝ) / (m : ℝ)) ^ 2 - 2 * rowTheta c z * (w r * ((r.val : ℝ) / (m : ℝ))) +
          (rowTheta c z) ^ 2 * w r := fun r => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hw_sq, hw_mean, hw_sum, mul_one]
    have hth : rowTheta c z = S1 z / ((m : ℝ) * S0 z) := rfl
    rw [hth]
    field_simp [hm_pos.ne', hP.ne']; ring
  have hth_pos : 0 < rowTheta c z := by
    unfold rowTheta
    refine div_pos ?_ (mul_pos hm_pos hP)
    have hlast : 0 < ((Fin.last m).val : ℝ) * c (Fin.last m) * z ^ (2 * (Fin.last m).val) := by
      simp only [Fin.val_last]; positivity
    have hle := Finset.single_le_sum (f := fun r : Fin (m + 1) => (r.val : ℝ) * c r * z ^ (2 * r.val))
      (fun r _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hcnn r)) (pow_nonneg hz.le _))
      (Finset.mem_univ (Fin.last m))
    linarith
  have hth_lt1 : rowTheta c z < 1 := by
    unfold rowTheta
    rw [div_lt_one (mul_pos hm_pos hP)]
    have hdiff : (m : ℝ) * rowP c z - ∑ r : Fin (m + 1), (r.val : ℝ) * c r * z ^ (2 * r.val) =
        ∑ r : Fin (m + 1), ((m : ℝ) - (r.val : ℝ)) * c r * z ^ (2 * r.val) := by
      unfold rowP; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    have h0_pos : 0 < ((m : ℝ) - ((0 : Fin (m + 1)).val : ℝ)) * c 0 * z ^ (2 * (0 : Fin (m + 1)).val) := by
      simp [hc0]; omega
    have hge := Finset.single_le_sum
      (f := fun r : Fin (m + 1) => ((m : ℝ) - (r.val : ℝ)) * c r * z ^ (2 * r.val))
      (fun r _ => by
        have hrm : (r.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ r.isLt
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hrm) (hcnn r)) (pow_nonneg hz.le _))
      (Finset.mem_univ 0)
    linarith
  have hvar_pos : 0 < ∑ r : Fin (m + 1), w r * ((r.val : ℝ) / (m : ℝ) - rowTheta c z) ^ 2 := by
    have h0_pos : 0 < w 0 * (((0 : Fin (m + 1)).val : ℝ) / (m : ℝ) - rowTheta c z) ^ 2 := by
      dsimp only [w]
      have hw0 : 0 < c 0 * z ^ (2 * (0 : Fin (m + 1)).val) / rowP c z := by
        simp [hc0]; exact hP
      exact mul_pos hw0 (sq_pos_of_ne_zero (by simp; linarith))
    have hle := Finset.single_le_sum
      (f := fun r : Fin (m + 1) => w r * ((r.val : ℝ) / (m : ℝ) - rowTheta c z) ^ 2)
      (fun r _ => mul_nonneg (div_nonneg (mul_nonneg (hcnn r) (pow_nonneg hz.le _)) hP.le) (sq_nonneg _))
      (Finset.mem_univ 0)
    linarith
  refine ⟨?_, hvar_pos, hth_pos, hth_lt1⟩
  convert hth_deriv using 1
  rw [hvar_eq]
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  rw [hcast]
  field_simp [hm_pos.ne', hP.ne', hz.ne']

theorem row_unique_crossing {m : ℕ} (hm : 1 ≤ m) {c : Fin (m + 1) → ℝ}
    (hc0 : c 0 = 1) (hcm : 0 < c (Fin.last m)) (hcnn : ∀ r, 0 ≤ c r) :
    StrictMonoOn (rowTheta c) (Ioi 0) ∧
    ∃! z_star : ℝ, 0 < z_star ∧ rowTheta c z_star = 1 / 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmono : StrictMonoOn (rowTheta c) (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · intro z hz
      exact (rowTheta_hasDerivAt_var hm hc0 hcm hcnn hz).1.continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ioi] at hz
      obtain ⟨hd, hvar, _, _⟩ := rowTheta_hasDerivAt_var hm hc0 hcm hcnn hz
      rw [hd.deriv]
      have hz' : 0 < z := hz
      have h2m : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * m by omega)
      positivity

  have hcont_nn : ContinuousOn (rowTheta c) (Ici 0) := by
    unfold rowTheta
    refine ContinuousOn.div ?_ ?_ fun z _ => (mul_pos hm_pos (rowP_pos hc0 hcnn z)).ne'
    · exact (by fun_prop : Continuous fun z : ℝ => ∑ r : Fin (m + 1), (r.val : ℝ) * c r * z ^ (2 * r.val)).continuousOn
    · refine ContinuousOn.mul continuousOn_const ?_
      unfold rowP; exact (by fun_prop : Continuous fun z : ℝ => ∑ r : Fin (m + 1), c r * z ^ (2 * r.val)).continuousOn
  have hth0 : rowTheta c 0 = 0 := by
    unfold rowTheta
    have hnum : ∑ r : Fin (m + 1), (r.val : ℝ) * c r * (0 : ℝ) ^ (2 * r.val) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      cases h : r.val with
      | zero => simp
      | succ k => simp [zero_pow (by omega : 2 * (k + 1) ≠ 0)]
    rw [hnum, zero_div]

  have hex_hi : ∃ R : ℝ, 0 < R ∧ 1 / 2 < rowTheta c R := by
    let C : ℝ := ∑ r : Fin (m + 1), c r
    have hC_pos : 0 < C := lt_of_lt_of_le (by linarith [hc0] : (0 : ℝ) < c 0)
      (Finset.single_le_sum (fun r _ => hcnn r) (Finset.mem_univ 0))
    let R : ℝ := max 1 (2 * C / c (Fin.last m) + 1)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hR_big : 2 * C / c (Fin.last m) < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hR2 : 2 * C / c (Fin.last m) < R ^ 2 := by nlinarith

    have hlow_sum : ∑ r ∈ Finset.univ.erase (Fin.last m), c r * R ^ (2 * r.val) ≤
        C * R ^ (2 * m - 2) := by
      calc ∑ r ∈ Finset.univ.erase (Fin.last m), c r * R ^ (2 * r.val)
          ≤ ∑ r ∈ Finset.univ.erase (Fin.last m), c r * R ^ (2 * m - 2) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hlt : r.val < m := lt_of_le_of_ne (Nat.le_of_lt_succ r.isLt)
              (fun hEq => (Finset.ne_of_mem_erase hr) (Fin.ext hEq))
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 (by omega)) (hcnn r)
        _ = (∑ r ∈ Finset.univ.erase (Fin.last m), c r) * R ^ (2 * m - 2) := (Finset.sum_mul _ _ _).symm
        _ ≤ C * R ^ (2 * m - 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR_pos.le _)
            exact Finset.sum_le_univ_sum_of_nonneg hcnn
    have htop_big : 2 * (C * R ^ (2 * m - 2)) < c (Fin.last m) * R ^ (2 * m) := by
      have hpow : R ^ (2 * m) = R ^ (2 * m - 2) * R ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      have hpos_p : 0 < R ^ (2 * m - 2) := pow_pos hR_pos _
      have h1 : 2 * C < R ^ 2 * c (Fin.last m) := (div_lt_iff₀ hcm).mp hR2
      nlinarith
    have hP_eq : rowP c R = c (Fin.last m) * R ^ (2 * m) +
        ∑ r ∈ Finset.univ.erase (Fin.last m), c r * R ^ (2 * r.val) := by
      unfold rowP
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last m))]
      simp only [Fin.val_last]
    have hP_lt : rowP c R < 2 * (c (Fin.last m) * R ^ (2 * m)) := by
      have hnn_low : 0 ≤ C * R ^ (2 * m - 2) := by positivity
      linarith
    have hnum_ge : (m : ℝ) * (c (Fin.last m) * R ^ (2 * m)) ≤
        ∑ r : Fin (m + 1), (r.val : ℝ) * c r * R ^ (2 * r.val) := by
      have hle := Finset.single_le_sum (f := fun r : Fin (m + 1) => (r.val : ℝ) * c r * R ^ (2 * r.val))
        (fun r _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hcnn r)) (pow_nonneg hR_pos.le _))
        (Finset.mem_univ (Fin.last m))
      simp only [Fin.val_last] at hle; linarith
    refine ⟨R, hR_pos, ?_⟩
    unfold rowTheta
    rw [lt_div_iff₀ (mul_pos hm_pos (rowP_pos hc0 hcnn R))]
    nlinarith
  rcases hex_hi with ⟨R, hR_pos, hR_gt⟩
  have hivt := intermediate_value_Icc hR_pos.le (hcont_nn.mono (fun x hx => hx.1))
  have hmem : (1 / 2 : ℝ) ∈ Icc (rowTheta c 0) (rowTheta c R) := by
    rw [hth0]; exact ⟨by norm_num, hR_gt.le⟩
  rcases hivt hmem with ⟨z_star, hz_mem, hz_eq⟩
  have hz_pos : 0 < z_star := by
    rcases eq_or_lt_of_le hz_mem.1 with h0 | hpos
    · rw [← h0, hth0] at hz_eq; norm_num at hz_eq
    · exact hpos
  refine ⟨hmono, z_star, ⟨hz_pos, hz_eq⟩, fun z ⟨hz_p, hz_e⟩ => ?_⟩
  rcases lt_trichotomy z z_star with hlt | rfl | hgt
  · linarith [hmono hz_p hz_pos hlt]
  · rfl
  · linarith [hmono hz_pos hz_p hgt]

theorem tracial_log_convex {ι : Type*} [Fintype ι] {m : ℕ}
    {w x y : ι → ℝ} (hw : ∀ k, 0 ≤ w k)
    {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 1 ≤ m) :
    (∑ k : ι, w k * (x k) ^ (2 * m - 2 * r) * (y k) ^ (2 * r)) ^ 2 ≤
      (∑ k : ι, w k * (x k) ^ (2 * m - 2 * (r - 1)) * (y k) ^ (2 * (r - 1))) *
      (∑ k : ι, w k * (x k) ^ (2 * m - 2 * (r + 1)) * (y k) ^ (2 * (r + 1))) := by
  let A : ι → ℝ := fun k => Real.sqrt (w k) * (x k) ^ (m - (r - 1)) * (y k) ^ (r - 1)
  let B : ι → ℝ := fun k => Real.sqrt (w k) * (x k) ^ (m - (r + 1)) * (y k) ^ (r + 1)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) A B
  have hAB : ∀ k : ι, A k * B k = w k * (x k) ^ (2 * m - 2 * r) * (y k) ^ (2 * r) := fun k => by
    dsimp only [A, B]
    have hx : (x k) ^ (m - (r - 1)) * (x k) ^ (m - (r + 1)) = (x k) ^ (2 * m - 2 * r) := by
      rw [← pow_add]; congr 1; omega
    have hy : (y k) ^ (r - 1) * (y k) ^ (r + 1) = (y k) ^ (2 * r) := by
      rw [← pow_add]; congr 1; omega
    calc (Real.sqrt (w k) * x k ^ (m - (r - 1)) * y k ^ (r - 1)) *
          (Real.sqrt (w k) * x k ^ (m - (r + 1)) * y k ^ (r + 1))
        = (Real.sqrt (w k) * Real.sqrt (w k)) *
          (x k ^ (m - (r - 1)) * x k ^ (m - (r + 1))) *
          (y k ^ (r - 1) * y k ^ (r + 1)) := by ring
      _ = w k * (x k) ^ (2 * m - 2 * r) * (y k) ^ (2 * r) := by
          rw [Real.mul_self_sqrt (hw k), hx, hy]
  have hA2 : ∀ k : ι, (A k) ^ 2 = w k * (x k) ^ (2 * m - 2 * (r - 1)) * (y k) ^ (2 * (r - 1)) := fun k => by
    dsimp only [A]
    rw [mul_pow, mul_pow, Real.sq_sqrt (hw k), ← pow_mul, ← pow_mul,
      show (m - (r - 1)) * 2 = 2 * m - 2 * (r - 1) by omega,
      show (r - 1) * 2 = 2 * (r - 1) by omega]
  have hB2 : ∀ k : ι, (B k) ^ 2 = w k * (x k) ^ (2 * m - 2 * (r + 1)) * (y k) ^ (2 * (r + 1)) := fun k => by
    dsimp only [B]
    rw [mul_pow, mul_pow, Real.sq_sqrt (hw k), ← pow_mul, ← pow_mul,
      show (m - (r + 1)) * 2 = 2 * m - 2 * (r + 1) by omega,
      show (r + 1) * 2 = 2 * (r + 1) by omega]
  simp_rw [hAB, hA2, hB2] at hcs
  exact hcs

theorem tracial_second_deriv_nonneg {ι : Type*} [Fintype ι] {m : ℕ} (hm : 1 ≤ m)
    {w x y : ι → ℝ} (hw : ∀ k, 0 ≤ w k)
    (P : ℝ → ℝ) (hP_eq : ∀ z, P z = ∑ k : ι, w k * (x k + z * y k) ^ (2 * m))
    (hP_pos : ∀ z, 0 < P z) :
    let M : ℝ := ((2 * m : ℕ) : ℝ)
    let f : ℝ → ℝ := fun z => (P z) ^ (1 / M)
    let f' : ℝ → ℝ := fun z => (P z) ^ (1 / M - 1) * (∑ k : ι, w k * y k * (x k + z * y k) ^ (2 * m - 1))
    let f'' : ℝ → ℝ := fun z =>
      (M - 1) * (P z) ^ (1 / M - 2) *
        (P z * (∑ k : ι, w k * (y k) ^ 2 * (x k + z * y k) ^ (2 * m - 2)) -
         (∑ k : ι, w k * y k * (x k + z * y k) ^ (2 * m - 1)) ^ 2)
    (∀ z, HasDerivAt f (f' z) z) ∧
    (∀ z, HasDerivAt f' (f'' z) z) ∧
    (∀ z, 0 ≤ f'' z) ∧
    ConvexOn ℝ Set.univ f := by
  dsimp only
  let M : ℝ := ((2 * m : ℕ) : ℝ)
  have hM_pos : 0 < M := by dsimp only [M]; exact_mod_cast (show 0 < 2 * m by omega)
  have hM_ge2 : 2 ≤ M := by dsimp only [M]; exact_mod_cast (show 2 ≤ 2 * m by omega)
  let Q1 : ℝ → ℝ := fun z => ∑ k : ι, w k * y k * (x k + z * y k) ^ (2 * m - 1)
  let Q2 : ℝ → ℝ := fun z => ∑ k : ι, w k * (y k) ^ 2 * (x k + z * y k) ^ (2 * m - 2)
  have hP_deriv : ∀ z, HasDerivAt P (M * Q1 z) z := fun z => by
    have heq : P = fun t => ∑ k : ι, w k * (x k + t * y k) ^ (2 * m) := funext hP_eq
    rw [heq]
    have ht : ∀ k : ι, HasDerivAt (fun t : ℝ => w k * (x k + t * y k) ^ (2 * m))
        (M * (w k * y k * (x k + z * y k) ^ (2 * m - 1))) z := fun k => by
      have hlin : HasDerivAt (fun t : ℝ => x k + t * y k) (y k) z := by
        convert (hasDerivAt_const z (x k)).fun_add ((hasDerivAt_id' z).mul_const (y k)) using 1; ring
      convert (hlin.pow (2 * m)).const_mul (w k) using 1
      dsimp only [M]; ring
    convert HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => ht k using 1
    dsimp only [Q1]; rw [Finset.mul_sum]
  have hQ1_deriv : ∀ z, HasDerivAt Q1 ((M - 1) * Q2 z) z := fun z => by
    have ht : ∀ k : ι, HasDerivAt (fun t : ℝ => w k * y k * (x k + t * y k) ^ (2 * m - 1))
        ((M - 1) * (w k * (y k) ^ 2 * (x k + z * y k) ^ (2 * m - 2))) z := fun k => by
      have hlin : HasDerivAt (fun t : ℝ => x k + t * y k) (y k) z := by
        convert (hasDerivAt_const z (x k)).fun_add ((hasDerivAt_id' z).mul_const (y k)) using 1; ring
      convert (hlin.pow (2 * m - 1)).const_mul (w k * y k) using 1
      have hcast : ((2 * m - 1 : ℕ) : ℝ) = M - 1 := by
        dsimp only [M]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; simp
      have hexp : 2 * m - 1 - 1 = 2 * m - 2 := by omega
      rw [hcast, hexp]; ring
    convert HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => ht k using 1
    dsimp only [Q2]; rw [Finset.mul_sum]
  let f : ℝ → ℝ := fun z => (P z) ^ (1 / M)
  let f' : ℝ → ℝ := fun z => (P z) ^ (1 / M - 1) * Q1 z
  let f'' : ℝ → ℝ := fun z => (M - 1) * (P z) ^ (1 / M - 2) * (P z * Q2 z - (Q1 z) ^ 2)
  have hf_d : ∀ z, HasDerivAt f (f' z) z := fun z => by
    have h1 := (Real.hasDerivAt_rpow_const (Or.inl (hP_pos z).ne') (p := 1 / M)).comp z (hP_deriv z)
    convert h1 using 1
    · rfl
    · dsimp only [f']; field_simp [hM_pos.ne']
  have hf'_d : ∀ z, HasDerivAt f' (f'' z) z := fun z => by
    have hp : HasDerivAt (fun t : ℝ => (P t) ^ (1 / M - 1))
        ((1 / M - 1) * (P z) ^ (1 / M - 2) * (M * Q1 z)) z := by
      have h1 := (Real.hasDerivAt_rpow_const (Or.inl (hP_pos z).ne') (p := 1 / M - 1)).comp z (hP_deriv z)
      convert h1 using 1
      · rfl
      · rw [show (1 / M - 1 - 1 : ℝ) = 1 / M - 2 by ring]
    have hmul := hp.fun_mul (hQ1_deriv z)
    convert hmul using 1
    have hrpow : (P z) ^ (1 / M - 1) = (P z) ^ (1 / M - 2) * P z := by
      rw [show (1 / M - 1 : ℝ) = (1 / M - 2) + 1 by ring, Real.rpow_add (hP_pos z), Real.rpow_one]
    rw [hrpow]; dsimp only [f'']; field_simp [hM_pos.ne']; ring
  have hf''_nn : ∀ z, 0 ≤ f'' z := fun z => by
    dsimp only [f'']
    refine mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (hP_pos z).le _)) ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun k => Real.sqrt (w k) * (x k + z * y k) ^ m)
      (fun k => Real.sqrt (w k) * y k * (x k + z * y k) ^ (m - 1))
    have hL : ∀ k : ι, (Real.sqrt (w k) * (x k + z * y k) ^ m) *
          (Real.sqrt (w k) * y k * (x k + z * y k) ^ (m - 1)) =
        w k * y k * (x k + z * y k) ^ (2 * m - 1) := fun k => by
      have hp : (x k + z * y k) ^ m * (x k + z * y k) ^ (m - 1) = (x k + z * y k) ^ (2 * m - 1) := by
        rw [← pow_add]; congr 1; omega
      calc (Real.sqrt (w k) * (x k + z * y k) ^ m) * (Real.sqrt (w k) * y k * (x k + z * y k) ^ (m - 1))
          = (Real.sqrt (w k) * Real.sqrt (w k)) * y k * ((x k + z * y k) ^ m * (x k + z * y k) ^ (m - 1)) := by ring
        _ = w k * y k * (x k + z * y k) ^ (2 * m - 1) := by rw [Real.mul_self_sqrt (hw k), hp]
    have hR1 : ∀ k : ι, (Real.sqrt (w k) * (x k + z * y k) ^ m) ^ 2 = w k * (x k + z * y k) ^ (2 * m) := fun k => by
      rw [mul_pow, Real.sq_sqrt (hw k), ← pow_mul]; congr 2; omega
    have hR2 : ∀ k : ι, (Real.sqrt (w k) * y k * (x k + z * y k) ^ (m - 1)) ^ 2 =
        w k * (y k) ^ 2 * (x k + z * y k) ^ (2 * m - 2) := fun k => by
      rw [mul_pow, mul_pow, Real.sq_sqrt (hw k), ← pow_mul]; congr 2; omega
    simp_rw [hL, hR1, hR2] at hcs
    rw [hP_eq z]
    dsimp only [Q1, Q2]; linarith
  have hconv : ConvexOn ℝ Set.univ f := by
    refine convexOn_of_deriv2_nonneg convex_univ
      (continuous_iff_continuousAt.mpr fun z => (hf_d z).continuousAt).continuousOn
      (fun z _ => (hf_d z).differentiableAt.differentiableWithinAt)
      (fun z _ => by
        have : deriv f = f' := funext fun t => (hf_d t).deriv
        rw [this]; exact (hf'_d z).differentiableAt.differentiableWithinAt)
      fun z _ => by
        have h1 : deriv f = f' := funext fun t => (hf_d t).deriv
        rw [Function.iterate_succ_apply', Function.iterate_one, h1, (hf'_d z).deriv]; exact hf''_nn z
  exact ⟨hf_d, hf'_d, hf''_nn, hconv⟩

theorem row_factor_nine_crossover {f f' f'' : ℝ → ℝ}
    (hf_pos : ∀ z > 0, 0 < f z)
    (hd1 : ∀ z > 0, HasDerivAt f (f' z) z)
    (hd2 : ∀ z > 0, HasDerivAt f' (f'' z) z)
    (hf''_nn : ∀ z > 0, 0 ≤ f'' z) :
    let θ : ℝ → ℝ := fun z => z * f' z / f z
    (∀ z > 0, HasDerivAt θ ((θ z * (1 - θ z) + z ^ 2 * f'' z / f z) / z) z) ∧
    (∀ {z₁ z₂ : ℝ}, 0 < z₁ → z₁ ≤ z₂ →
      (∀ z ∈ Icc z₁ z₂, 0 < θ z ∧ θ z < 1) →
      z₂ / z₁ ≤ (θ z₂ / (1 - θ z₂)) / (θ z₁ / (1 - θ z₁))) ∧
    (∀ {z₁ z₂ : ℝ}, 0 < z₁ → z₁ ≤ z₂ →
      (∀ z ∈ Icc z₁ z₂, 0 < θ z ∧ θ z < 1) →
      θ z₁ = 1 / 4 → θ z₂ = 3 / 4 → z₂ ≤ 9 * z₁) := by
  dsimp only
  let θ : ℝ → ℝ := fun z => z * f' z / f z
  have hθ_deriv : ∀ z > 0, HasDerivAt θ ((θ z * (1 - θ z) + z ^ 2 * f'' z / f z) / z) z := fun z hz => by
    have hnum : HasDerivAt (fun t : ℝ => t * f' t) (f' z + z * f'' z) z := by
      convert (hasDerivAt_id' z).fun_mul (hd2 z hz) using 1; ring
    have hd := hnum.fun_div (hd1 z hz) (hf_pos z hz).ne'
    convert hd using 1
    dsimp only [θ]; field_simp [(hf_pos z hz).ne', hz.ne']; ring
  have hlog_odds : ∀ {z₁ z₂ : ℝ}, 0 < z₁ → z₁ ≤ z₂ →
      (∀ z ∈ Icc z₁ z₂, 0 < θ z ∧ θ z < 1) →
      z₂ / z₁ ≤ (θ z₂ / (1 - θ z₂)) / (θ z₁ / (1 - θ z₁)) := fun {z₁ z₂} hz₁ hle hmem => by
    let ψ : ℝ → ℝ := fun z => Real.log (θ z) - Real.log (1 - θ z) - Real.log z
    have hψ_deriv : ∀ z ∈ Icc z₁ z₂,
        HasDerivAt ψ (z * f'' z / (f z * θ z * (1 - θ z))) z := fun z hz => by
      have hz_pos : 0 < z := lt_of_lt_of_le hz₁ hz.1
      have hth := hmem z hz
      have hdθ := hθ_deriv z hz_pos
      have hd1' : HasDerivAt (fun t => Real.log (θ t)) (((θ z * (1 - θ z) + z ^ 2 * f'' z / f z) / z) / θ z) z :=
        hdθ.log hth.1.ne'
      have hd2' : HasDerivAt (fun t => Real.log (1 - θ t))
          (-((θ z * (1 - θ z) + z ^ 2 * f'' z / f z) / z) / (1 - θ z)) z :=
        ((hasDerivAt_const z (1 : ℝ)).fun_sub hdθ).log (sub_pos.mpr hth.2).ne' |> fun h => by
          convert h using 1; ring
      have hd3' : HasDerivAt Real.log (1 / z) z := by
        simpa [one_div] using Real.hasDerivAt_log hz_pos.ne'
      convert (hd1'.fun_sub hd2').fun_sub hd3' using 1
      field_simp [hz_pos.ne', (hf_pos z hz_pos).ne', hth.1.ne', (sub_pos.mpr hth.2).ne']; ring
    have hmono : MonotoneOn ψ (Icc z₁ z₂) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc z₁ z₂)
        (fun z hz => (hψ_deriv z hz).continuousAt.continuousWithinAt)
        (fun z hz => (hψ_deriv z (interior_subset hz)).differentiableAt.differentiableWithinAt)
        fun z hz => ?_
      have hzm : z ∈ Icc z₁ z₂ := interior_subset hz
      have hz_pos : 0 < z := lt_of_lt_of_le hz₁ hzm.1
      rw [(hψ_deriv z hzm).deriv]
      have hth := hmem z hzm
      have hθp : 0 < θ z := hth.1
      have hf2 := hf''_nn z hz_pos
      have hfp := hf_pos z hz_pos
      have h1m : 0 < 1 - θ z := sub_pos.mpr hth.2
      positivity
    have hineq := hmono ⟨le_refl z₁, hle⟩ ⟨hle, le_refl z₂⟩ hle
    have hz₂ : 0 < z₂ := lt_of_lt_of_le hz₁ hle
    have h1 := hmem z₁ ⟨le_refl z₁, hle⟩
    have h2 := hmem z₂ ⟨hle, le_refl z₂⟩
    have hlog_le : Real.log (z₂ / z₁) ≤ Real.log ((θ z₂ / (1 - θ z₂)) / (θ z₁ / (1 - θ z₁))) := by
      have hL : Real.log (z₂ / z₁) = Real.log z₂ - Real.log z₁ := Real.log_div hz₂.ne' hz₁.ne'
      have hR : Real.log ((θ z₂ / (1 - θ z₂)) / (θ z₁ / (1 - θ z₁))) =
          (Real.log (θ z₂) - Real.log (1 - θ z₂)) - (Real.log (θ z₁) - Real.log (1 - θ z₁)) := by
        rw [Real.log_div (div_pos h2.1 (sub_pos.mpr h2.2)).ne' (div_pos h1.1 (sub_pos.mpr h1.2)).ne',
          Real.log_div h2.1.ne' (sub_pos.mpr h2.2).ne', Real.log_div h1.1.ne' (sub_pos.mpr h1.2).ne']
      rw [hL, hR]; dsimp only [ψ] at hineq; linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (div_pos hz₂ hz₁),
      Real.exp_log (div_pos (div_pos h2.1 (sub_pos.mpr h2.2)) (div_pos h1.1 (sub_pos.mpr h1.2)))] at hexp
    exact hexp
  refine ⟨hθ_deriv, fun hz₁ hle hmem => hlog_odds hz₁ hle hmem, fun {z₁ z₂} hz₁ hle hmem hq1 hq2 => ?_⟩
  have h := hlog_odds hz₁ hle hmem
  dsimp only [θ] at h
  rw [hq1, hq2] at h
  have h9 : ((3 / 4 : ℝ) / (1 - 3 / 4)) / ((1 / 4 : ℝ) / (1 - 1 / 4)) = 9 := by norm_num
  rw [h9] at h
  exact (div_le_iff₀ hz₁).mp h

theorem row_crossing_bounds {f f' : ℝ → ℝ} {t : ℝ}
    (hconv : ConvexOn ℝ (Ici 0) f) (hf0 : f 0 = 1)
    (htri : ∀ z > 0, max 1 (z * t) ≤ f z ∧ f z ≤ 1 + z * t)
    (hd : ∀ z > 0, HasDerivAt f (f' z) z) :
    let θ : ℝ → ℝ := fun z => z * f' z / f z
    let v : ℝ → ℝ := fun z => 1 - θ z
    (∀ z > 0, v z * f z ≤ 1 ∧ θ z * f z ≤ z * t) ∧
    (∀ z > 0, θ z / z ≤ t ∧ (0 < v z → t ≤ 1 / (z * v z))) ∧
    (∀ z_star > 0, θ z_star = 1 / 2 → 1 / (2 * z_star) ≤ t ∧ t ≤ 2 / z_star) := by
  dsimp only
  let θ : ℝ → ℝ := fun z => z * f' z / f z
  let v : ℝ → ℝ := fun z => 1 - θ z
  have hmain : ∀ z > 0, v z * f z ≤ 1 ∧ θ z * f z ≤ z * t := fun z hz => by
    have hf_ge1 : 1 ≤ f z := le_trans (le_max_left _ _) (htri z hz).1
    have hf_pos : 0 < f z := lt_of_lt_of_le zero_lt_one hf_ge1

    have hsec_left : (f z - 1) / z ≤ f' z := by
      have hlim := hasDerivAt_iff_tendsto_slope.mp (hd z hz)
      have hleft : Tendsto (slope f z) (𝓝[<] z) (𝓝 (f' z)) :=
        hlim.mono_left (nhdsWithin_mono z fun x hx => ne_of_lt hx)
      refine ge_of_tendsto hleft ?_
      rw [eventually_nhdsWithin_iff]
      refine (eventually_gt_nhds hz).mono fun x hx hlt => ?_
      have hx0 : 0 < x := hx
      have hxz : x < z := hlt
      have hconv_x := hconv.2 (show (0 : ℝ) ∈ Set.Ici 0 from le_refl 0) (show z ∈ Set.Ici 0 from hz.le)
        (div_nonneg (by linarith : 0 ≤ z - x) hz.le) (div_nonneg hx0.le hz.le)
        (by field_simp [hz.ne']; ring)
      have hcomb : ((z - x) / z) • (0 : ℝ) + (x / z) • z = x := by
        simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [hz.ne']
      rw [hcomb, hf0] at hconv_x
      simp only [smul_eq_mul, mul_one] at hconv_x
      rw [slope_def_field]
      have hden_neg : x - z < 0 := sub_neg.mpr hxz
      rw [le_div_iff_of_neg hden_neg]
      have hmul := (mul_le_mul_of_nonneg_left hconv_x hz.le)
      have hsimp1 : z * ((z - x) / z + x / z * f z) = (z - x) + x * f z := by field_simp [hz.ne']
      rw [hsimp1] at hmul
      have hdiv_eq : (f z - 1) / z * (x - z) = ((f z - 1) * (x - z)) / z := by ring
      rw [hdiv_eq, le_div_iff₀ hz]
      nlinarith
    have hvf : v z * f z ≤ 1 := by
      have h1 : f z - 1 ≤ z * f' z := by
        have := (div_le_iff₀ hz).mp hsec_left; linarith
      have h2 : v z * f z = f z - z * f' z := by
        dsimp only [v, θ]; field_simp [hf_pos.ne']
      linarith

    have hf'_le_t : f' z ≤ t := by
      have hsec_right : ∀ R > z, f' z ≤ (1 + R * t - f z) / (R - z) := fun R hR => by
        have hR_pos : 0 < R := lt_trans hz hR
        have hlim := hasDerivAt_iff_tendsto_slope.mp (hd z hz)
        have hright : Tendsto (slope f z) (𝓝[>] z) (𝓝 (f' z)) :=
          hlim.mono_left (nhdsWithin_mono z fun x hx => ne_of_gt hx)
        have hle_slope : f' z ≤ (f R - f z) / (R - z) := by
          refine le_of_tendsto hright ?_
          rw [eventually_nhdsWithin_iff]
          refine (eventually_lt_nhds hR).mono fun x hx hgt => ?_
          have hzx : z < x := hgt
          have hxR : x < R := hx
          have hRz : 0 < R - z := sub_pos.mpr hR
          have hconv_x := hconv.2 (show z ∈ Set.Ici 0 from hz.le) (show R ∈ Set.Ici 0 from hR_pos.le)
            (div_nonneg (by linarith : 0 ≤ R - x) hRz.le) (div_nonneg (by linarith : 0 ≤ x - z) hRz.le)
            (by field_simp [hRz.ne']; ring)
          have hcomb : ((R - x) / (R - z)) • z + ((x - z) / (R - z)) • R = x := by
            simp only [smul_eq_mul]; field_simp [hRz.ne']; ring
          rw [hcomb] at hconv_x
          simp only [smul_eq_mul] at hconv_x
          rw [slope_def_field, div_le_div_iff₀ (sub_pos.mpr hzx) hRz]
          have hmul := mul_le_mul_of_nonneg_left hconv_x hRz.le
          have hsimp1 : (R - z) * ((R - x) / (R - z) * f z + (x - z) / (R - z) * f R) =
              (R - x) * f z + (x - z) * f R := by field_simp [hRz.ne']
          rw [hsimp1] at hmul
          nlinarith
        exact le_trans hle_slope (div_le_div_of_nonneg_right (by linarith [(htri R hR_pos).2]) (sub_pos.mpr hR).le)
      have hlim_R : Tendsto (fun R : ℝ => (1 + R * t - f z) / (R - z)) atTop (𝓝 t) := by
        have h1 : Tendsto (fun R : ℝ => t + (1 - f z + z * t) / (R - z)) atTop (𝓝 (t + 0)) := by
          refine tendsto_const_nhds.add ?_
          refine tendsto_const_nhds.div_atTop ?_
          exact tendsto_id.atTop_add tendsto_const_nhds
        rw [add_zero] at h1
        refine h1.congr' (eventually_atTop.mpr ⟨z + 1, fun R hR => ?_⟩)
        have hne : R - z ≠ 0 := by linarith
        field_simp [hne]; ring
      exact ge_of_tendsto hlim_R (eventually_atTop.mpr ⟨z + 1, fun R hR => hsec_right R (by linarith)⟩)
    have hθf : θ z * f z ≤ z * t := by
      have hEq : θ z * f z = z * f' z := by dsimp only [θ]; field_simp [hf_pos.ne']
      rw [hEq]; exact mul_le_mul_of_nonneg_left hf'_le_t hz.le
    exact ⟨hvf, hθf⟩
  have hmid : ∀ z > 0, θ z / z ≤ t ∧ (0 < v z → t ≤ 1 / (z * v z)) := fun z hz => by
    obtain ⟨hvf, hθf⟩ := hmain z hz
    have hf_ge1 : 1 ≤ f z := le_trans (le_max_left _ _) (htri z hz).1
    have hf_ge_zt : z * t ≤ f z := le_trans (le_max_right _ _) (htri z hz).1
    have hf_pos : 0 < f z := lt_of_lt_of_le zero_lt_one hf_ge1
    constructor
    · rw [div_le_iff₀ hz]
      by_cases hθnn : 0 ≤ θ z
      · have h1 : θ z ≤ θ z * f z := by nlinarith
        linarith
      · push Not at hθnn; linarith [hf_ge1, (htri z hz).2]
    · intro hv
      rw [le_div_iff₀ (mul_pos hz hv)]
      have h1 : t * (z * v z) = v z * (z * t) := by ring
      rw [h1]
      exact le_trans (mul_le_mul_of_nonneg_left hf_ge_zt hv.le) hvf
  refine ⟨hmain, hmid, fun z_star hz hhalf => ?_⟩
  obtain ⟨hlo, hhi⟩ := hmid z_star hz
  have hv_half : v z_star = 1 / 2 := by dsimp only [v, θ]; rw [hhalf]; norm_num
  have h1 : 1 / (2 * z_star) ≤ t := by
    dsimp only [θ] at hlo
    rw [hhalf] at hlo
    have heq : (1 / 2 : ℝ) / z_star = 1 / (2 * z_star) := by ring
    rwa [heq] at hlo
  have h2 : t ≤ 2 / z_star := by
    have h := hhi (by rw [hv_half]; norm_num)
    rw [hv_half] at h
    have heq : 1 / (z_star * (1 / 2 : ℝ)) = 2 / z_star := by field_simp [hz.ne']
    rwa [heq] at h
  exact ⟨h1, h2⟩

theorem row_perturbation_bounds {t t_k fL f_kL L η v_k : ℝ} (hL : 0 < L)
    (ht_diff : |t_k - t| ≤ η)
    (hf_diff : |f_kL - fL| ≤ L * η)
    (htri : max 1 (L * t) ≤ fL ∧ fL ≤ 1 + L * t)
    (hvk : t_k ≤ 1 / (L * v_k)) :
    t ≤ η + 1 / (L * v_k) ∧ |t - f_kL / L| ≤ 1 / L + η := by
  constructor
  · linarith [(abs_le.mp ht_diff).1, hvk]
  · have h1 : L * t ≤ fL := le_trans (le_max_right _ _) htri.1
    have h2 : fL ≤ 1 + L * t := htri.2
    have h3 : |fL / L - t| ≤ 1 / L := by
      rw [abs_le]
      constructor
      · have : t ≤ fL / L := (le_div_iff₀ hL).mpr (by linarith)
        have : 0 ≤ 1 / L := by positivity
        linarith
      · have : fL / L ≤ 1 / L + t := by
          rw [div_le_iff₀ hL]; field_simp [hL.ne']; linarith
        linarith
    have h4 : |f_kL / L - fL / L| ≤ η := by
      rw [← sub_div, abs_div, abs_of_pos hL, div_le_iff₀ hL]
      linarith
    have htri_abs : |t - f_kL / L| ≤ |fL / L - t| + |f_kL / L - fL / L| := by
      have : t - f_kL / L = -(fL / L - t) - (f_kL / L - fL / L) := by ring
      rw [this]
      calc |-(fL / L - t) - (f_kL / L - fL / L)|
          ≤ |-(fL / L - t)| + |f_kL / L - fL / L| := abs_sub _ _
        _ = |fL / L - t| + |f_kL / L - fL / L| := by rw [abs_neg]
    linarith

end YMMassGap.Axis.Row
