module

public import gromov.curved.slice.line

@[expose] public section

/-! A perturbation of a single map derivative, transported by the formal Taylor homomorphism. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Slice
open MvPowerSeries

open Gromov.Jets
variable {n : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]

abbrev Plane (n : ℕ) (K : Type) := Series (Option (Fin n)) K
abbrev Expn (n : ℕ) := Power (Option (Fin n))

def index (d : Expn n) (i : Fin n) := d (some i)

lemma index_add (d : Expn n) (i : Fin n) :
    index (d + unit (some i)) = index d + unitMI i := by
  ext j
  simp [index,unit,unitMI,Finsupp.single_apply,eq_comm]

def pulse (K : Type) [Field K] (a b : MI n) : Plane n K :=
  fun d => if d none = 0 ∧ b + index d = a then (fact d : K)⁻¹ else 0

omit [CharZero K] in
lemma pulse_coeff (a b : MI n) (d : Expn n) :
    coeff d (pulse K a b) = if d none = 0 ∧ b + index d = a then (fact d : K)⁻¹ else 0 := rfl

omit [CharZero K] in
lemma pulse_const (a b : MI n) :
    constantCoeff (pulse K a b) = if b = a then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,pulse_coeff]
  have h : index (0 : Expn n) = 0 := rfl
  simp [h,fact]

omit [CharZero K] in
lemma pulse_none (a b : MI n) : pderiv none (pulse K a b) = 0 := by
  ext d
  simp [coeff_pderiv,pulse_coeff]

lemma pulse_some (a b : MI n) (i : Fin n) :
    pderiv (some i) (pulse K a b) = pulse K a (b+unitMI i) := by
  ext d
  rw [coeff_pderiv,pulse_coeff,pulse_coeff,show Finsupp.single (some i) (1 : ℕ) = unit (some i) from rfl,
    fact_step,index_add,add_left_comm b,add_comm (index d) (b + unitMI i)]
  simp only [add_apply,unit,Finsupp.single_eq_of_ne (by simp : none ≠ some i),
    add_zero,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  split
  · have hn : (d (some i) : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d (some i))
    field_simp
  · rw [zero_mul]

omit [CharZero K] in
lemma pulse_self (a : MI n) : pulse K a a = 1 := by
  ext d
  by_cases hd : d = 0
  · rw [hd,coeff_zero_eq_constantCoeff_apply,pulse_const,ite_eq_left rfl,coeff_zero_eq_constantCoeff_apply,map_one]
  rw [pulse_coeff,coeff_one]
  have hn : ¬(d none = 0 ∧ a + index d = a) := by
    rintro ⟨h,h'⟩
    have hh : index d = 0 := add_left_cancel (h'.trans (add_zero _).symm)
    apply hd
    ext x
    cases x with
    | none => exact h
    | some i => exact congrFun hh i
  rw [ite_eq_right hn]
  simp [hd]

omit [CharZero K] in
lemma pulse_low {a : MI n} (b : MI n) (i : Fin n) (ha : a i = 0) :
    (b i : K) • pulse K a b = 0 := by
  ext d
  rw [map_smul,pulse_coeff,map_zero]
  split
  · rename_i h
    have hh : b i + index d i = 0 := (congrFun h.2 i).trans ha
    rw [show b i = 0 from by omega,Nat.cast_zero,zero_smul]
  · rw [smul_zero]

lemma pulse_up (a b : MI n) (i : Fin n) :
    ((a i : K) + 1 - (b i : K)) • pulse K (a+unitMI i) b =
    X (some i) * pulse K a b := by
  ext d
  by_cases hd : d (some i) = 0
  · rw [map_smul,pulse_coeff,X_def,coeff_monomial_mul,ite_eq_right
      (show ¬Finsupp.single (some i) 1 ≤ d from by rw [Finsupp.single_le_iff,hd]; decide)]
    split
    · rename_i h
      have hh := congrFun h.2 i
      simp [index,unitMI,hd] at hh
      rw [hh,Nat.cast_add,Nat.cast_one,sub_self,zero_smul]
    · rw [smul_zero]
  have hv : unit (some i) ≤ d := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hd)
  obtain ⟨e,he⟩ := exists_add_of_le hv
  rw [he,add_comm _ e,map_smul,X_def,coeff_monomial_mul,
    ite_eq_left (show Finsupp.single (some i) 1 ≤ e + unit (some i) from le_add_self),
    show (e + unit (some i)) - Finsupp.single (some i) 1 = e from add_tsub_cancel_right _ _,
    one_mul,pulse_coeff,pulse_coeff,index_add,fact_step]
  simp only [add_apply,unit,Finsupp.single_eq_of_ne (by simp : none ≠ some i),
    add_zero,← add_assoc,add_left_inj,smul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  split
  · rename_i h
    have hh : a i = b i + e (some i) := (congrFun h.2 i).symm
    rw [hh,Nat.cast_add,show (↑(b i):K) + ↑(e (some i)) + 1 - ↑(b i) = ↑(e (some i)) + 1 by ring]
    have hn : (e (some i) : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (e (some i))
    field_simp
  · rw [mul_zero]

end Gromov.Curved.Conormal.Slice
end
