module

public import gromov.curved.extension.tests
public import Mathlib.RingTheory.MvPowerSeries.Equiv

@[expose] public section

/-! Each arbitrary table of connection derivatives gives a Taylor model
with finitely many target variables. The formal identities hold in all
Taylor degrees at once. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Extension
open Gromov.Jets Ambient MvPolynomial

variable {n q : ℕ} {S : Type} [CommRing S]

variable {K : Type} [Field K] [CharZero K] [Algebra ℝ K]

abbrev Table (q : ℕ) (K : Type) := Component q → MI q → K
abbrev Series (q : ℕ) (K : Type) [Field K] := MvPowerSeries (Fin q) K

variable (a : Table q K)

omit [Algebra ℝ K] [CharZero K] in
def series (g : Component q) (b : MI q) : Series q K :=
  fun c => a g (b + (fun i => c i)) / (Slice.fact c : K)

omit [Algebra ℝ K] [CharZero K] in
theorem series_coeff (g : Component q) (b : MI q) (c : Slice.Power (Fin q)) :
    MvPowerSeries.coeff c (series a g b) =
      a g (b + (fun i => c i)) / (Slice.fact c : K) := rfl

omit [Algebra ℝ K] [CharZero K] in
theorem series_value (g : Component q) (b : MI q) :
    MvPowerSeries.constantCoeff (series a g b) = a g b := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,series_coeff]
  simpa [Slice.fact] using congrArg (a g) (show b + (fun _ => 0) = b from add_zero b)

omit [Algebra ℝ K] in
theorem series_step (i : Fin q) (g : Component q) (b : MI q) :
    MvPowerSeries.pderiv i (series a g b) = series a g (b+unitMI i) := by
  ext c
  rw [MvPowerSeries.coeff_pderiv,series_coeff,series_coeff,
    show Finsupp.single i (1 : ℕ) = Slice.unit i from rfl,Slice.fact_step,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have h : (c i : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (c i)
  have he : b + (fun j => (c + Slice.unit i) j) = b + unitMI i + (fun j => c j) := by
    funext j
    by_cases h : j = i
    · simp [h,Slice.unit,unitMI,add_assoc,add_comm]
    simp [h,unitMI,Slice.unit]
  rw [he]
  field_simp

def formal : Coefficients q (Series q K) where
  D i := (MvPowerSeries.pderiv i).restrictScalars ℝ
  Γ := series a
  step := series_step a

theorem formal_tests (hn : 0 < n) (hq : slots n < q) :
    FiniteTests (ideal (read (formal a) n)) :=
  tests (formal a) hn hq

end Gromov.Curved.Conormal.Extension
