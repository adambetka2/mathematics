module

public import MinimumWidth.CKSolution
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

abbrev Curve := PowerSeries ℝ
abbrev Sheet := PowerSeries Curve

def real : ℝ →+* Sheet := C.comp C
def z : Sheet := C X
def initial : Sheet →+* Curve := constantCoeff
def origin : Sheet →+* ℝ := constantCoeff.comp initial
def flat : Sheet →+* Sheet := PowerSeries.map (C.comp constantCoeff)
def shift (f : Sheet) : Sheet := mk fun n => mk fun k => coeff (k+1) (coeff n f)

lemma diff_one {R : Type} [CommRing R] : derivative (1 : PowerSeries R) = 0 :=
  derivative.map_one_eq_zero

lemma diff_mul {R : Type} [CommRing R] (f g : PowerSeries R) :
    derivative (f*g) = f • derivative g + g • derivative f := derivative.leibniz f g

def Dx : Derivation ℝ Sheet Sheet where
  toFun f := derivative f
  map_add' f g := map_add derivative _ _
  map_smul' c f := by
    change derivative (c • f) = c • derivative f
    apply PowerSeries.ext
    intro n
    rw [coeff_derivative, coeff_smul, coeff_smul, coeff_derivative, smul_mul_assoc]
  map_one_eq_zero' := diff_one
  leibniz' f g := diff_mul f g

def across (f : Sheet) : Sheet := mk fun n => derivative (coeff n f)

@[simp] lemma coeff_across (f : Sheet) (n : ℕ) :
    coeff n (across f) = derivative (coeff n f) := by rw [across, coeff_mk]

def Ds : Derivation ℝ Sheet Sheet where
  toFun := across
  map_add' f g := by
    apply PowerSeries.ext
    intro n
    simp only [map_add, coeff_across]
  map_smul' c f := by
    apply PowerSeries.ext
    intro n
    simp only [RingHom.id_apply, coeff_across, coeff_smul]
    apply PowerSeries.ext
    intro j
    simp only [coeff_derivative, coeff_smul, smul_eq_mul, mul_assoc]
  map_one_eq_zero' := by
    change across 1 = 0
    apply PowerSeries.ext
    intro n
    simp [coeff_one, apply_ite]
  leibniz' f g := by
    change across (f*g) = f • across g + g • across f
    apply PowerSeries.ext
    intro n
    simp only [coeff_across, coeff_mul, map_sum, Derivation.leibniz, smul_eq_mul, map_add,
      Finset.sum_add_distrib]
    congr 1
    rw [← Finset.Nat.sum_antidiagonal_swap]
    rfl

@[simp] lemma coeff_Ds (f : Sheet) (n : ℕ) :
    coeff n (Ds f) = derivative (coeff n f) := coeff_across _ _

lemma coeff_Dx (f : Sheet) (n : ℕ) :
    coeff n (Dx f) = coeff (n+1) f * (n+1 : Curve) :=
  coeff_derivative f n

@[simp] lemma initial_Ds (f : Sheet) :
    initial (Ds f) = derivative (initial f) := by
  simp only [initial, ← coeff_zero_eq_constantCoeff, coeff_Ds]

lemma Ds_Dx (f : Sheet) : Ds (Dx f) = Dx (Ds f) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_Ds, coeff_Dx, Derivation.leibniz, map_add, Derivation.map_natCast,
    Derivation.map_one_eq_zero, add_zero, smul_eq_mul, zero_mul, mul_comm]

lemma Dx_C (f : Curve) : Dx (C f) = 0 := derivative_C

@[simp] lemma Ds_C (f : Curve) : Ds (C f) = C (derivative f) := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0 <;> simp [coeff_C, hn]

@[simp] lemma Ds_z : Ds z = 1 := by simp [z]
@[simp] lemma Dx_z : Dx z = 0 := Dx_C _
@[simp] lemma Ds_real (r : ℝ) : Ds (real r) = 0 := by simp [real]
@[simp] lemma Dx_real (r : ℝ) : Dx (real r) = 0 := Dx_C _

@[simp] lemma Ds_flat (f : Sheet) : Ds (flat f) = 0 := by
  apply PowerSeries.ext
  intro n
  simp [flat, coeff_map]

lemma z_shift (f : Sheet) : z * shift f = f - flat f := by
  apply PowerSeries.ext
  intro n
  rw [z, coeff_C_mul, map_sub, flat, coeff_map, RingHom.comp_apply]
  apply PowerSeries.ext
  rintro (_|k)
  · rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul,
      map_sub, constantCoeff_C, sub_self]
  rw [coeff_succ_X_mul, shift, coeff_mk, coeff_mk, map_sub, coeff_C, ite_eq_right (by omega), sub_zero]

def series (f : Curve) : Series := fun i => coeff i f
def rows (f : Sheet) : BiSeries := fun n => series (coeff n f)

lemma series_inj : Function.Injective series :=
  fun _ _ h => PowerSeries.ext fun n => congrFun h n

lemma rows_inj : Function.Injective rows :=
  fun _ _ h => PowerSeries.ext fun n => series_inj (congrFun h n)

@[simp] lemma series_C (r : ℝ) : series (C r) = sconst r :=
  funext fun n => coeff_C n r

@[simp] lemma series_X : series X = svar := funext coeff_X
@[simp] lemma series_zero : series 0 = 0 := funext fun n => map_zero (coeff n)
@[simp] lemma series_one : series 1 = sconst 1 := funext coeff_one

@[simp] lemma series_add (f g : Curve) : series (f+g) = series f + series g :=
  funext fun n => map_add (coeff n) _ _

@[simp] lemma series_sub (f g : Curve) : series (f-g) = series f - series g :=
  funext fun n => map_sub (coeff n) _ _

@[simp] lemma series_neg (f : Curve) : series (-f) = -series f :=
  funext fun n => map_neg (coeff n) _

lemma series_sum {ι : Type*} (s : Finset ι) (f : ι → Curve) :
    series (∑ i ∈ s, f i) = ∑ i ∈ s, series (f i) := by
  ext i
  simp [series, map_sum]

@[simp] lemma series_mul (f g : Curve) : series (f*g) = series f ⋆ series g := by
  funext n
  rw [series, coeff_mul, smul_apply, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j g)]
  rfl

@[simp] lemma series_derivative (f : Curve) :
    series (derivative f) = sderiv (series f) := by
  funext n
  simp [series, sderiv, coeff_derivative, mul_comm]

@[simp] lemma rows_C (f : Curve) : rows (C f) = bconstS (series f) := by
  funext n
  by_cases hn : n = 0 <;> simp [rows, bconstS, coeff_C, hn]

@[simp] lemma rows_zero : rows 0 = 0 := by funext n; simp [rows]
@[simp] lemma rows_real (r : ℝ) : rows (real r) = bconst r := by simp [real, bconst]
@[simp] lemma rows_add (f g : Sheet) : rows (f+g) = rows f + rows g := by
  funext n
  simp [rows]

@[simp] lemma rows_sub (f g : Sheet) : rows (f-g) = rows f - rows g := by
  funext n
  simp [rows]

@[simp] lemma rows_neg (f : Sheet) : rows (-f) = -rows f := by funext n; simp [rows]

@[simp] lemma rows_mul (f g : Sheet) : rows (f*g) = rows f ⊛ rows g := by
  funext n
  rw [rows, coeff_mul, bmul_apply, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j g), series_sum]
  simp only [series_mul, rows]

@[simp] lemma rows_Ds (f : Sheet) : rows (Ds f) = bsderiv (rows f) := by
  funext n
  simp [rows, bsderiv]

@[simp] lemma rows_Dx (f : Sheet) : rows (Dx f) = bxderiv (rows f) := by
  funext n
  rw [rows, coeff_Dx]
  have h : (n : Curve) + 1 = C (n+1 : ℝ) := by simp
  rw [h, series_mul, series_C, CK.smul_comm, sconst_smul]
  simp [bxderiv, rows]

@[simp] lemma rows_shift (f : Sheet) : rows (shift f) = bsshift (rows f) := by
  funext n k
  simp [rows, series, shift, bsshift, sshift]

@[simp] lemma rows_flat (f : Sheet) : rows (flat f) = bsev0 (rows f) := by
  funext n
  simp [rows, series, flat, coeff_map, bsev0, coeff_zero_eq_constantCoeff]

end Wave3.Width.Powers
end
