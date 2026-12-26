module

public import MinimumWidth.Powers.DoubleSeries

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

instance curveCharZero : CharZero Curve := ⟨fun m n h => by
  apply Nat.cast_injective (R := ℝ)
  simpa only [map_natCast] using congrArg (constantCoeff : Curve →+* ℝ) h⟩

instance sheetCharZero : CharZero Sheet := ⟨fun m n h => by
  apply Nat.cast_injective (R := ℝ)
  simpa only [map_natCast] using congrArg origin h⟩

def Agree (N : ℕ) (f g : Sheet) := ∀ n ≤ N, coeff n f = coeff n g

namespace Agree

variable {N : ℕ} {a b d e : Sheet}

protected lemma refl (f : Sheet) : Agree N f f := fun _ _ => rfl
protected lemma symm (h : Agree N a b) : Agree N b a := fun n hn => (h n hn).symm
protected lemma trans (h : Agree N a b) (g : Agree N b e) : Agree N a e :=
  fun n hn => (h n hn).trans (g n hn)

lemma init (h : Agree N a b) : initial a = initial b := by
  rw [initial, ← coeff_zero_eq_constantCoeff]
  exact h 0 (Nat.zero_le _)

lemma coeffs (h : Agree N a b) : ∀ n ≤ N, rows a n = rows b n :=
  fun n hn => congrArg series (h n hn)

lemma add (h : Agree N a b) (g : Agree N d e) : Agree N (a+d) (b+e) := by
  intro n hn
  rw [map_add, map_add, h n hn, g n hn]

lemma sub (h : Agree N a b) (g : Agree N d e) : Agree N (a-d) (b-e) := by
  intro n hn
  rw [map_sub, map_sub, h n hn, g n hn]

lemma neg (h : Agree N a b) : Agree N (-a) (-b) := by
  intro n hn
  rw [map_neg, map_neg, h n hn]

lemma mul (h : Agree N a b) (g : Agree N d e) : Agree N (a*d) (b*e) := by
  intro n hn
  apply series_inj
  change rows (a*d) n = rows (b*e) n
  rw [rows_mul, rows_mul]
  exact bmul_eq_of_eq_le h.coeffs g.coeffs n hn

lemma right (h : Agree N a 0) (c : Sheet) : Agree N (a*c) 0 :=
  (zero_mul c) ▸ h.mul (.refl c)
lemma left (h : Agree N a 0) (c : Sheet) : Agree N (c*a) 0 :=
  (mul_zero c) ▸ (Agree.refl c).mul h

lemma deriv (h : Agree N a b) : Agree N (Ds a) (Ds b) := by
  intro n hn
  rw [coeff_Ds, coeff_Ds, h n hn]

lemma flat (h : Agree N a b) : Agree N (flat a) (flat b) := by
  intro n hn
  rw [Powers.flat, coeff_map, coeff_map, h n hn]

lemma shift (h : Agree N a b) : Agree N (shift a) (shift b) := by
  intro n hn
  rw [Powers.shift, Powers.shift, coeff_mk, coeff_mk, h n hn]

lemma inverse (h : Agree N a b) (ha : IsUnit a) (hb : IsUnit b) :
    Agree N (Ring.inverse a) (Ring.inverse b) := by
  have hh := ((Agree.refl (Ring.inverse a)).mul h).mul (.refl (Ring.inverse b))
  rw [Ring.inverse_mul_cancel _ ha, one_mul, mul_assoc, Ring.mul_inverse_cancel _ hb,
    mul_one] at hh
  exact hh.symm

lemma integrate (h : Agree N (Dx a) (Dx b)) (hz : initial a = initial b) :
    Agree (N+1) a b := by
  rintro (_|n) hn
  · rw [coeff_zero_eq_constantCoeff]
    exact hz
  have ht := h n (Nat.le_of_succ_le_succ hn)
  rw [coeff_Dx, coeff_Dx] at ht
  apply mul_right_cancel₀ _ ht
  have hv : (n : Curve)+1 = ((n+1 : ℕ) : Curve) := by simp
  rw [hv]
  exact Nat.cast_ne_zero.mpr (by omega)

lemma of_init (h : initial a = initial b) : Agree 0 a b := by
  intro n hn
  rw [Nat.eq_zero_of_le_zero hn, coeff_zero_eq_constantCoeff]
  exact h

lemma all (h : ∀ N, Agree N a b) : a = b :=
  PowerSeries.ext fun n => h n n le_rfl

end Agree

lemma inverse_unique {R : Type*} [CommRing R] {a b : R} (e : a * b = 1) :
    Ring.inverse a = b := by
  have h : IsUnit a := ⟨⟨a,b,e,(mul_comm _ _).trans e⟩, rfl⟩
  exact h.mul_left_cancel ((Ring.mul_inverse_cancel _ h).trans e.symm)

lemma unit_sheet {f : Sheet} : IsUnit f ↔ IsUnit (initial f) :=
  PowerSeries.isUnit_iff_constantCoeff

lemma unit_curve {f : Curve} : IsUnit f ↔ constantCoeff f ≠ 0 :=
  PowerSeries.isUnit_iff_constantCoeff.trans isUnit_iff_ne_zero

lemma constant_inverse {A B : Type*} [CommRing A] [CommRing B] (r : A →+* B)
    {f : A} (h : IsUnit f) : r (Ring.inverse f) = Ring.inverse (r f) :=
  (inverse_unique (by rw [← map_mul, Ring.mul_inverse_cancel _ h, map_one])).symm

end Wave3.Width.Powers
end
