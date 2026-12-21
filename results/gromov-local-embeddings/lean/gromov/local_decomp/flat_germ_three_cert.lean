module

public import gromov.local_decomp.multiplier37
public import gromov.local_decomp.flat_germ_three_data
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

/-!
Exact algebraic certificate over `ℤ_{(11)}[√3]` and `ZMod 11` for the `3 → 7` flat germ
`coneTorus37Coord` at `x = 0` (zero `native_decide`, zero `sorry`, zero custom axioms).

1. `Rat11 := { q : ℚ | ¬ 11 ∣ q.den }` and `Rat11Sqrt3 := ℤ_{(11)}[√3]` with injective
   `toReal : Rat11Sqrt3 →+* ℝ` and mod-11 reduction `toZMod11 : Rat11Sqrt3 →+* ZMod 11`.
2. 3-variable formal power series `FPS K` (`MI3 → K`) with Cauchy product, formal partial
   derivatives `FPS.D`, degree-`d` truncation equivalence `FPS.EqUpTo d`, and uniqueness theorems
   for square roots, inverses, LU determinants, and Cramer eliminations.
3. Polymorphic pipeline `f0FPS → ANumFPS, FNumFPS → detAFPS, BNumFPS → PcoefFPS, QcoefFPS →
   QNumFPS, discSymbolVal` over any `RingData K` (`Rat11Sqrt3`, `ℝ`, `ZMod 11`).
4. Pure-kernel `ZMod 11` verification via base-`65536` (`2^16`) 2D-slice packing and depth-8
   binary-split checks on `flat_germ_three_data.lean`:
   - `detAVal rdZMod11 = 10 ≠ 0`,
   - `discSymbolVal rdZMod11 = 1 ≠ 0`,
   - `(QNumFPS rdZMod11) * QInv11 = 1`, hence `(QNumFPS rdZMod11).det ≠ 0`.
5. Nonvanishing lift to `ℝ`: `detAVal_real_ne_zero`, `discSymbolVal_real_ne_zero`,
   `QNumFPS_real_det_ne_zero`.
-/

set_option autoImplicit false

open scoped Matrix BigOperators
open Gromov.LocalDecomp.Multiplier37 Gromov.LocalDecomp.FlatGermThreeData

namespace Gromov.LocalDecomp.FlatGermThreeCert

-- ============================================================================
-- Section 1: The Ring `Rat11 = ℤ_{(11)}` and `Rat11Sqrt3 = ℤ_{(11)}[√3]`
-- ============================================================================

instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The subring `ℤ_{(11)} ⊂ ℚ` of rationals whose reduced denominator is not divisible by `11`. -/
def Rat11 : Subring ℚ where
  carrier := { q : ℚ | ¬ (11 ∣ q.den) }
  mul_mem' {a b} ha hb h := by
    have hdvd : (a * b).den ∣ a.den * b.den := Rat.mul_den_dvd a b
    have h11 : 11 ∣ a.den * b.den := h.trans hdvd
    rcases (by decide : Nat.Prime 11).dvd_mul.mp h11 with h1 | h2
    · exact ha h1
    · exact hb h2
  one_mem' := by decide
  add_mem' {a b} ha hb h := by
    have hdvd : (a + b).den ∣ a.den * b.den := Rat.add_den_dvd a b
    have h11 : 11 ∣ a.den * b.den := h.trans hdvd
    rcases (by decide : Nat.Prime 11).dvd_mul.mp h11 with h1 | h2
    · exact ha h1
    · exact hb h2
  zero_mem' := by decide
  neg_mem' {a} ha := by simpa [Rat.neg_den] using ha

/-- Exact reciprocal `1/n ∈ Rat11` with transparent `num = 1, den = n` for instant `decide`. -/
def Rat11.unitInv (n : ℕ) (hn : n ≠ 0 := by decide) (h11 : ¬ 11 ∣ n := by decide) : Rat11 :=
  ⟨{ num := 1, den := n, den_nz := hn, reduced := Nat.coprime_one_left n }, h11⟩

lemma Rat11.unitInv_val (n : ℕ) (hn : n ≠ 0) (h11 : ¬ 11 ∣ n) :
    (Rat11.unitInv n hn h11 : ℚ) = (n : ℚ)⁻¹ := by
  have h := Rat.num_div_den (Rat11.unitInv n hn h11 : ℚ)
  simpa [Rat11.unitInv] using h.symm

/-- Real embedding `Rat11 →+* ℝ`. -/
noncomputable def Rat11.toReal : Rat11 →+* ℝ :=
  (Rat.castHom ℝ).comp Rat11.subtype

lemma Rat11.toReal_injective : Function.Injective Rat11.toReal :=
  Rat.cast_injective.comp Subtype.val_injective

lemma Rat11.den_ne_zero_mod11 (q : Rat11) : ((q.1.den : ℕ) : ZMod 11) ≠ 0 := by
  intro h
  exact q.2 ((ZMod.natCast_eq_zero_iff q.1.den 11).mp h)

/-- Explicit computable inverse on `ZMod 11` (avoids non-reducing `Nat.gcdA` in `decide`). -/
def inv11 (x : ZMod 11) : ZMod 11 :=
  match x.val with
  | 1 => 1 | 2 => 6 | 3 => 4 | 4 => 3 | 5 => 9
  | 6 => 2 | 7 => 8 | 8 => 7 | 9 => 5 | 10 => 10
  | _ => 0

lemma inv11_mul (x : ZMod 11) (hx : x ≠ 0) : x * inv11 x = 1 := by
  fin_cases x <;> first | exact absurd rfl hx | decide

lemma inv11_mul_distrib (x y : ZMod 11) : inv11 (x * y) = inv11 x * inv11 y := by
  fin_cases x <;> fin_cases y <;> decide

lemma rat11_mod11_eq_div (q : Rat11) (a : ℤ) (b : ℕ) (hb : ¬ 11 ∣ b)
    (hq : q.1 = (a : ℚ) / (b : ℚ)) :
    (q.1.num : ZMod 11) * inv11 ((q.1.den : ℕ) : ZMod 11) =
      (a : ZMod 11) * inv11 ((b : ℕ) : ZMod 11) := by
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h
    have hb0' : b = 0 := by exact_mod_cast h
    exact hb (hb0' ▸ dvd_zero 11)
  have hQ : (q.1.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.1.den : ℚ) := by
    have h1 : q.1 * (q.1.den : ℚ) = (q.1.num : ℚ) := Rat.mul_den_eq_num q.1
    calc
      (q.1.num : ℚ) * (b : ℚ) = (q.1 * (q.1.den : ℚ)) * (b : ℚ) := by rw [h1]
      _ = (q.1 * (b : ℚ)) * (q.1.den : ℚ) := by ring
      _ = (a : ℚ) * (q.1.den : ℚ) := by rw [hq, div_mul_cancel₀ _ hb0]
  have hZ : q.1.num * (b : ℤ) = a * (q.1.den : ℤ) := by exact_mod_cast hQ
  have hM : (q.1.num : ZMod 11) * ((b : ℕ) : ZMod 11) =
      (a : ZMod 11) * ((q.1.den : ℕ) : ZMod 11) := by
    have := congrArg (Int.cast (R := ZMod 11)) hZ
    simpa using this
  have hbnz : ((b : ℕ) : ZMod 11) ≠ 0 := fun h => hb ((ZMod.natCast_eq_zero_iff b 11).mp h)
  have hdnz : ((q.1.den : ℕ) : ZMod 11) ≠ 0 := Rat11.den_ne_zero_mod11 q
  have h1 : ((b : ℕ) : ZMod 11) * inv11 ((b : ℕ) : ZMod 11) = 1 := inv11_mul _ hbnz
  have h2 : ((q.1.den : ℕ) : ZMod 11) * inv11 ((q.1.den : ℕ) : ZMod 11) = 1 := inv11_mul _ hdnz
  calc
    (q.1.num : ZMod 11) * inv11 ((q.1.den : ℕ) : ZMod 11)
      = (q.1.num : ZMod 11) * (((b : ℕ) : ZMod 11) * inv11 ((b : ℕ) : ZMod 11)) *
          inv11 ((q.1.den : ℕ) : ZMod 11) := by rw [h1, mul_one]
    _ = ((q.1.num : ZMod 11) * ((b : ℕ) : ZMod 11)) *
          inv11 ((b : ℕ) : ZMod 11) * inv11 ((q.1.den : ℕ) : ZMod 11) := by ring
    _ = ((a : ZMod 11) * ((q.1.den : ℕ) : ZMod 11)) *
          inv11 ((b : ℕ) : ZMod 11) * inv11 ((q.1.den : ℕ) : ZMod 11) := by rw [hM]
    _ = (a : ZMod 11) * inv11 ((b : ℕ) : ZMod 11) *
          (((q.1.den : ℕ) : ZMod 11) * inv11 ((q.1.den : ℕ) : ZMod 11)) := by ring
    _ = (a : ZMod 11) * inv11 ((b : ℕ) : ZMod 11) := by rw [h2, mul_one]

/-- Reduction homomorphism `Rat11 →+* ZMod 11`. -/
def Rat11.toZMod11 : Rat11 →+* ZMod 11 where
  toFun q := (q.1.num : ZMod 11) * inv11 ((q.1.den : ℕ) : ZMod 11)
  map_one' := by
    change ((1 : ℚ).num : ZMod 11) * inv11 (((1 : ℚ).den : ℕ) : ZMod 11) = 1
    decide
  map_zero' := by
    change ((0 : ℚ).num : ZMod 11) * inv11 (((0 : ℚ).den : ℕ) : ZMod 11) = 0
    decide
  map_mul' a b := by
    have hab : ¬ 11 ∣ (a.1.den * b.1.den) := fun h => by
      rcases (by decide : Nat.Prime 11).dvd_mul.mp h with h1 | h2
      · exact a.2 h1
      · exact b.2 h2
    have hq : (a * b).1 = ((a.1.num * b.1.num : ℤ) : ℚ) / ((a.1.den * b.1.den : ℕ) : ℚ) := by
      change a.1 * b.1 = _
      have ha : a.1 = (a.1.num : ℚ) / (a.1.den : ℚ) := (Rat.num_div_den a.1).symm
      have hb : b.1 = (b.1.num : ℚ) / (b.1.den : ℚ) := (Rat.num_div_den b.1).symm
      conv_lhs => rw [ha, hb]
      push_cast; ring
    rw [rat11_mod11_eq_div (a * b) (a.1.num * b.1.num) (a.1.den * b.1.den) hab hq]
    push_cast
    rw [inv11_mul_distrib]
    ring
  map_add' a b := by
    have hab : ¬ 11 ∣ (a.1.den * b.1.den) := fun h => by
      rcases (by decide : Nat.Prime 11).dvd_mul.mp h with h1 | h2
      · exact a.2 h1
      · exact b.2 h2
    have ha0 : (a.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.1.den_nz
    have hb0 : (b.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.1.den_nz
    have hq : (a + b).1 =
        ((a.1.num * (b.1.den : ℤ) + b.1.num * (a.1.den : ℤ) : ℤ) : ℚ) /
          ((a.1.den * b.1.den : ℕ) : ℚ) := by
      change a.1 + b.1 = _
      have ha : a.1 = (a.1.num : ℚ) / (a.1.den : ℚ) := (Rat.num_div_den a.1).symm
      have hb : b.1 = (b.1.num : ℚ) / (b.1.den : ℚ) := (Rat.num_div_den b.1).symm
      conv_lhs => rw [ha, hb]
      push_cast; field_simp
    rw [rat11_mod11_eq_div (a + b) (a.1.num * b.1.den + b.1.num * a.1.den)
      (a.1.den * b.1.den) hab hq]
    have hanz : ((a.1.den : ℕ) : ZMod 11) ≠ 0 := Rat11.den_ne_zero_mod11 a
    have hbnz : ((b.1.den : ℕ) : ZMod 11) ≠ 0 := Rat11.den_ne_zero_mod11 b
    push_cast
    rw [inv11_mul_distrib, add_mul]
    have h1 : (a.1.num : ZMod 11) * (b.1.den : ZMod 11) *
        (inv11 (a.1.den : ZMod 11) * inv11 (b.1.den : ZMod 11)) =
        (a.1.num : ZMod 11) * inv11 (a.1.den : ZMod 11) := by
      calc
        (a.1.num : ZMod 11) * (b.1.den : ZMod 11) *
            (inv11 (a.1.den : ZMod 11) * inv11 (b.1.den : ZMod 11))
          = (a.1.num : ZMod 11) * inv11 (a.1.den : ZMod 11) *
              ((b.1.den : ZMod 11) * inv11 (b.1.den : ZMod 11)) := by ring
        _ = (a.1.num : ZMod 11) * inv11 (a.1.den : ZMod 11) := by rw [inv11_mul _ hbnz, mul_one]
    have h2 : (b.1.num : ZMod 11) * (a.1.den : ZMod 11) *
        (inv11 (a.1.den : ZMod 11) * inv11 (b.1.den : ZMod 11)) =
        (b.1.num : ZMod 11) * inv11 (b.1.den : ZMod 11) := by
      calc
        (b.1.num : ZMod 11) * (a.1.den : ZMod 11) *
            (inv11 (a.1.den : ZMod 11) * inv11 (b.1.den : ZMod 11))
          = (b.1.num : ZMod 11) * inv11 (b.1.den : ZMod 11) *
              ((a.1.den : ZMod 11) * inv11 (a.1.den : ZMod 11)) := by ring
        _ = (b.1.num : ZMod 11) * inv11 (b.1.den : ZMod 11) := by rw [inv11_mul _ hanz, mul_one]
    rw [h1, h2]

/-- Quadratic ring extension `ℤ_{(11)}[√3]`. -/
@[ext]
structure Rat11Sqrt3 where
  re : Rat11
  im : Rat11

namespace Rat11Sqrt3

instance : CommRing Rat11Sqrt3 where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  sub x y := ⟨x.re - y.re, x.im - y.im⟩
  neg x := ⟨-x.re, -x.im⟩
  mul x y := ⟨x.re * y.re + 3 * x.im * y.im, x.re * y.im + x.im * y.re⟩
  natCast n := ⟨n, 0⟩
  intCast z := ⟨z, 0⟩
  nsmul n x := ⟨n • x.re, n • x.im⟩
  nsmul_zero x := by ext <;> exact zero_nsmul _
  nsmul_succ n x := by ext <;> exact succ_nsmul _ _
  zsmul z x := ⟨z • x.re, z • x.im⟩
  zsmul_zero' x := by ext <;> exact zero_zsmul _
  zsmul_succ' n x := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n x := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  left_distrib a b c := by
    apply Rat11Sqrt3.ext
    · change a.re * (b.re + c.re) + 3 * a.im * (b.im + c.im) =
        (a.re * b.re + 3 * a.im * b.im) + (a.re * c.re + 3 * a.im * c.im); ring
    · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
        (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring
  right_distrib a b c := by
    apply Rat11Sqrt3.ext
    · change (a.re + b.re) * c.re + 3 * (a.im + b.im) * c.im =
        (a.re * c.re + 3 * a.im * c.im) + (b.re * c.re + 3 * b.im * c.im); ring
    · change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
        (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); ring
  zero_mul a := by
    apply Rat11Sqrt3.ext
    · change 0 * a.re + 3 * 0 * a.im = 0; ring
    · change 0 * a.im + 0 * a.re = 0; ring
  mul_zero a := by
    apply Rat11Sqrt3.ext
    · change a.re * 0 + 3 * a.im * 0 = 0; ring
    · change a.re * 0 + a.im * 0 = 0; ring
  mul_assoc a b c := by
    apply Rat11Sqrt3.ext
    · change (a.re * b.re + 3 * a.im * b.im) * c.re + 3 * (a.re * b.im + a.im * b.re) * c.im =
        a.re * (b.re * c.re + 3 * b.im * c.im) + 3 * a.im * (b.re * c.im + b.im * c.re); ring
    · change (a.re * b.re + 3 * a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
        a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re + 3 * b.im * c.im); ring
  one_mul a := by
    apply Rat11Sqrt3.ext
    · change 1 * a.re + 3 * 0 * a.im = a.re; ring
    · change 1 * a.im + 0 * a.re = a.im; ring
  mul_one a := by
    apply Rat11Sqrt3.ext
    · change a.re * 1 + 3 * a.im * 0 = a.re; ring
    · change a.re * 0 + a.im * 1 = a.im; ring
  mul_comm a b := by
    apply Rat11Sqrt3.ext
    · change a.re * b.re + 3 * a.im * b.im = b.re * a.re + 3 * b.im * a.im; ring
    · change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring
  natCast_zero := by ext <;> rfl
  natCast_succ n := by ext <;> [exact Nat.cast_succ n; exact (add_zero 0).symm]
  intCast_ofNat n := by ext <;> rfl
  intCast_negSucc n := by ext <;> [exact Int.cast_negSucc n; exact neg_zero.symm]

@[simp] lemma zero_re : (0 : Rat11Sqrt3).re = 0 := rfl
@[simp] lemma zero_im : (0 : Rat11Sqrt3).im = 0 := rfl
@[simp] lemma one_re : (1 : Rat11Sqrt3).re = 1 := rfl
@[simp] lemma one_im : (1 : Rat11Sqrt3).im = 0 := rfl
@[simp] lemma add_re (x y : Rat11Sqrt3) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : Rat11Sqrt3) : (x + y).im = x.im + y.im := rfl
@[simp] lemma sub_re (x y : Rat11Sqrt3) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : Rat11Sqrt3) : (x - y).im = x.im - y.im := rfl
@[simp] lemma neg_re (x : Rat11Sqrt3) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : Rat11Sqrt3) : (-x).im = -x.im := rfl
@[simp] lemma mul_re (x y : Rat11Sqrt3) : (x * y).re = x.re * y.re + 3 * x.im * y.im := rfl
@[simp] lemma mul_im (x y : Rat11Sqrt3) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : Rat11Sqrt3).re = n := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : Rat11Sqrt3).im = 0 := rfl

/-- Real embedding `Rat11Sqrt3 →+* ℝ` sending `(a, b) ↦ a + b √3`. -/
noncomputable def toReal : Rat11Sqrt3 →+* ℝ where
  toFun x := Rat11.toReal x.re + Rat11.toReal x.im * Real.sqrt 3
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp only [add_re, add_im, map_add]; ring
  map_mul' x y := by
    simp only [mul_re, mul_im, map_add, map_mul, map_ofNat]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linear_combination -(Rat11.toReal x.im * Rat11.toReal y.im) * h3

lemma toReal_injective : Function.Injective toReal := by
  have hirr : Irrational (Real.sqrt 3) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, irrational_sqrt_natCast_iff]
    rintro ⟨k, hk⟩
    have : k ≤ 1 ∨ 2 ≤ k := by omega
    rcases this with h1 | h2 <;> nlinarith
  intro x y hxy
  have h0 : toReal (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have him : (x - y).im = 0 := by
    by_contra hne
    have hne_r : Rat11.toReal (x - y).im ≠ 0 := fun h =>
      hne (Rat11.toReal_injective (h.trans (map_zero _).symm))
    have hsq : Real.sqrt 3 = ((-((x - y).re.1) / (x - y).im.1 : ℚ) : ℝ) := by
      have h1 : Rat11.toReal (x - y).re + Rat11.toReal (x - y).im * Real.sqrt 3 = 0 := h0
      have h2 : Real.sqrt 3 = -Rat11.toReal (x - y).re / Rat11.toReal (x - y).im := by
        field_simp [hne_r]; linarith
      rw [h2]; simp [Rat11.toReal]
    exact hirr ⟨-((x - y).re.1) / (x - y).im.1, hsq.symm⟩
  have hre : (x - y).re = 0 := by
    have h1 : Rat11.toReal (x - y).re + Rat11.toReal (x - y).im * Real.sqrt 3 = 0 := h0
    rw [him, map_zero, zero_mul, add_zero] at h1
    exact Rat11.toReal_injective (h1.trans (map_zero _).symm)
  exact sub_eq_zero.mp (Rat11Sqrt3.ext hre him)

/-- Reduction mod 11 `Rat11Sqrt3 →+* ZMod 11` sending `√3 ↦ 5` (since `5^2 = 25 ≡ 3 (mod 11)`). -/
def toZMod11 : Rat11Sqrt3 →+* ZMod 11 where
  toFun x := Rat11.toZMod11 x.re + 5 * Rat11.toZMod11 x.im
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp only [add_re, add_im, map_add]; ring
  map_mul' x y := by
    simp only [mul_re, mul_im, map_add, map_mul, map_ofNat]
    have h5 : (5 : ZMod 11) * 5 = 3 := by decide
    linear_combination -(Rat11.toZMod11 x.im * Rat11.toZMod11 y.im) * h5

/-- Master nonvanishing lift: nonzero mod 11 implies nonzero in `ℝ`! -/
lemma toReal_ne_zero_of_toZMod11_ne_zero {x : Rat11Sqrt3} (h : toZMod11 x ≠ 0) :
    toReal x ≠ 0 := by
  intro hz
  have hx : x = 0 := toReal_injective (hz.trans (map_zero _).symm)
  exact h (hx ▸ map_zero _)

end Rat11Sqrt3

-- ============================================================================
-- Section 2: 3-Variable Formal Power Series `FPS K`
-- ============================================================================

/-- Formal 3-variable power series `∑_α c_α x^α` over a commutative ring `K`. -/
@[ext]
structure FPS (K : Type*) where
  coeff : MI3 → K

namespace FPS

/-- Equality of formal power series up to total degree `d`. -/
def EqUpTo {K : Type*} (d : ℕ) (f g : FPS K) : Prop :=
  ∀ α : MI3, α.deg ≤ d → f.coeff α = g.coeff α

lemma EqUpTo.refl {K : Type*} {d : ℕ} (f : FPS K) : EqUpTo d f f := fun _ _ => rfl
lemma EqUpTo.symm {K : Type*} {d : ℕ} {f g : FPS K} (h : EqUpTo d f g) : EqUpTo d g f :=
  fun α hα => (h α hα).symm
lemma EqUpTo.trans {K : Type*} {d : ℕ} {f g h : FPS K} (h1 : EqUpTo d f g) (h2 : EqUpTo d g h) :
    EqUpTo d f h := fun α hα => (h1 α hα).trans (h2 α hα)
lemma EqUpTo.mono {K : Type*} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {f g : FPS K} (h : EqUpTo d₂ f g) :
    EqUpTo d₁ f g := fun α hα => h α (hα.trans hd)

section RingOps

variable {K : Type*} [CommRing K]

/-- Constant power series `C c`. -/
def C (c : K) : FPS K := ⟨fun α => if α = MI3.zero then c else 0⟩

/-- Cauchy product of 3-variable formal power series. -/
def mulRaw (f g : FPS K) : FPS K := ⟨fun α =>
  ∑ p₀ ∈ Finset.antidiagonal α.1,
  ∑ p₁ ∈ Finset.antidiagonal α.2.1,
  ∑ p₂ ∈ Finset.antidiagonal α.2.2,
    f.coeff (p₀.1, p₁.1, p₂.1) * g.coeff (p₀.2, p₁.2, p₂.2)⟩

lemma sum_antidiagonal_assoc {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → ℕ → ℕ → M) :
    (∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1, F q.1 q.2 p.2) =
    (∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2, F p.1 q.1 q.2) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun s => ⟨(s.2.1, s.2.2 + s.1.2), (s.2.2, s.1.2)⟩)
    (fun t => ⟨(t.1.1 + t.2.1, t.2.2), (t.1.1, t.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hs ⊢
    exact ⟨by omega, trivial⟩
  · intro t ht
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at ht ⊢
    exact ⟨by omega, trivial⟩
  · intro s hs
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hs
    rcases s with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    dsimp only at hs ⊢
    have : c + d = a := hs.2
    subst this; rfl
  · intro t ht
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at ht
    rcases t with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    dsimp only at ht ⊢
    have : c + d = b := ht.2
    subst this; rfl
  · intro _ _; rfl

lemma mulRaw_assoc (f g h : FPS K) : mulRaw (mulRaw f g) h = mulRaw f (mulRaw g h) := by
  ext α
  simp only [mulRaw]
  have hlhs :
      (∑ p₀ ∈ Finset.antidiagonal α.1, ∑ p₁ ∈ Finset.antidiagonal α.2.1,
        ∑ p₂ ∈ Finset.antidiagonal α.2.2,
          (∑ q₀ ∈ Finset.antidiagonal p₀.1, ∑ q₁ ∈ Finset.antidiagonal p₁.1,
            ∑ q₂ ∈ Finset.antidiagonal p₂.1,
              f.coeff (q₀.1, q₁.1, q₂.1) * g.coeff (q₀.2, q₁.2, q₂.2)) *
          h.coeff (p₀.2, p₁.2, p₂.2)) =
      ∑ p₀ ∈ Finset.antidiagonal α.1, ∑ q₀ ∈ Finset.antidiagonal p₀.1,
      ∑ p₁ ∈ Finset.antidiagonal α.2.1, ∑ q₁ ∈ Finset.antidiagonal p₁.1,
      ∑ p₂ ∈ Finset.antidiagonal α.2.2, ∑ q₂ ∈ Finset.antidiagonal p₂.1,
        f.coeff (q₀.1, q₁.1, q₂.1) * g.coeff (q₀.2, q₁.2, q₂.2) * h.coeff (p₀.2, p₁.2, p₂.2) := by
    refine Finset.sum_congr rfl fun p₀ _ => ?_
    simp_rw [Finset.sum_mul]
    trans ∑ p₁ ∈ Finset.antidiagonal α.2.1, ∑ q₀ ∈ Finset.antidiagonal p₀.1,
        ∑ p₂ ∈ Finset.antidiagonal α.2.2, ∑ q₁ ∈ Finset.antidiagonal p₁.1,
          ∑ q₂ ∈ Finset.antidiagonal p₂.1,
            f.coeff (q₀.1, q₁.1, q₂.1) * g.coeff (q₀.2, q₁.2, q₂.2) * h.coeff (p₀.2, p₁.2, p₂.2)
    · refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₀ _ => Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_comm]
  have hrhs :
      (∑ p₀ ∈ Finset.antidiagonal α.1, ∑ p₁ ∈ Finset.antidiagonal α.2.1,
        ∑ p₂ ∈ Finset.antidiagonal α.2.2,
          f.coeff (p₀.1, p₁.1, p₂.1) *
          (∑ q₀ ∈ Finset.antidiagonal p₀.2, ∑ q₁ ∈ Finset.antidiagonal p₁.2,
            ∑ q₂ ∈ Finset.antidiagonal p₂.2,
              g.coeff (q₀.1, q₁.1, q₂.1) * h.coeff (q₀.2, q₁.2, q₂.2))) =
      ∑ p₀ ∈ Finset.antidiagonal α.1, ∑ q₀ ∈ Finset.antidiagonal p₀.2,
      ∑ p₁ ∈ Finset.antidiagonal α.2.1, ∑ q₁ ∈ Finset.antidiagonal p₁.2,
      ∑ p₂ ∈ Finset.antidiagonal α.2.2, ∑ q₂ ∈ Finset.antidiagonal p₂.2,
        f.coeff (p₀.1, p₁.1, p₂.1) * g.coeff (q₀.1, q₁.1, q₂.1) * h.coeff (q₀.2, q₁.2, q₂.2) := by
    refine Finset.sum_congr rfl fun p₀ _ => ?_
    simp_rw [Finset.mul_sum]
    trans ∑ p₁ ∈ Finset.antidiagonal α.2.1, ∑ q₀ ∈ Finset.antidiagonal p₀.2,
        ∑ p₂ ∈ Finset.antidiagonal α.2.2, ∑ q₁ ∈ Finset.antidiagonal p₁.2,
          ∑ q₂ ∈ Finset.antidiagonal p₂.2,
            f.coeff (p₀.1, p₁.1, p₂.1) * (g.coeff (q₀.1, q₁.1, q₂.1) * h.coeff (q₀.2, q₁.2, q₂.2))
    · refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₀ _ => Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun p₂ _ =>
        Finset.sum_congr rfl fun q₂ _ => (mul_assoc _ _ _).symm
  rw [hlhs, hrhs]
  rw [sum_antidiagonal_assoc α.1 (fun a₁ a₂ a₃ =>
    ∑ p₁ ∈ Finset.antidiagonal α.2.1, ∑ q₁ ∈ Finset.antidiagonal p₁.1,
    ∑ p₂ ∈ Finset.antidiagonal α.2.2, ∑ q₂ ∈ Finset.antidiagonal p₂.1,
      f.coeff (a₁, q₁.1, q₂.1) * g.coeff (a₂, q₁.2, q₂.2) * h.coeff (a₃, p₁.2, p₂.2))]
  refine Finset.sum_congr rfl fun p₀ _ => Finset.sum_congr rfl fun q₀ _ => ?_
  rw [sum_antidiagonal_assoc α.2.1 (fun b₁ b₂ b₃ =>
    ∑ p₂ ∈ Finset.antidiagonal α.2.2, ∑ q₂ ∈ Finset.antidiagonal p₂.1,
      f.coeff (p₀.1, b₁, q₂.1) * g.coeff (q₀.1, b₂, q₂.2) * h.coeff (q₀.2, b₃, p₂.2))]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ => ?_
  exact sum_antidiagonal_assoc α.2.2 (fun c₁ c₂ c₃ =>
    f.coeff (p₀.1, p₁.1, c₁) * g.coeff (q₀.1, q₁.1, c₂) * h.coeff (q₀.2, q₁.2, c₃))

lemma mulRaw_comm (f g : FPS K) : mulRaw f g = mulRaw g f := by
  ext α
  simp only [mulRaw]
  rw [← Finset.Nat.sum_antidiagonal_swap (n := α.1)]
  refine Finset.sum_congr rfl fun p₀ _ => ?_
  rw [← Finset.Nat.sum_antidiagonal_swap (n := α.2.1)]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [← Finset.Nat.sum_antidiagonal_swap (n := α.2.2)]
  refine Finset.sum_congr rfl fun p₂ _ => mul_comm _ _

lemma one_mulRaw (f : FPS K) : mulRaw (C 1) f = f := by
  ext ⟨a, b, c⟩
  simp only [mulRaw, C, MI3.zero]
  rw [Finset.sum_eq_single (0, a)]
  · rw [Finset.sum_eq_single (0, b)]
    · rw [Finset.sum_eq_single (0, c)]
      · simp
      · intro p₂ hp₂ hp₂ne
        have hne : (0, 0, p₂.1) ≠ (0, 0, 0) := by
          intro heq
          have h1 : p₂.1 = 0 := (Prod.mk.inj (Prod.mk.inj heq).2).2
          have h2 := Finset.mem_antidiagonal.mp hp₂
          exact hp₂ne (Prod.ext h1 (by omega))
        simp [hne]
      · intro h; exact (h (Finset.mem_antidiagonal.mpr (zero_add c))).elim
    · intro p₁ hp₁ hne1
      refine Finset.sum_eq_zero fun p₂ _ => ?_
      have hne : (0, p₁.1, p₂.1) ≠ (0, 0, 0) := by
        intro heq
        have h1 : p₁.1 = 0 := (Prod.mk.inj (Prod.mk.inj heq).2).1
        have h2 := Finset.mem_antidiagonal.mp hp₁
        exact hne1 (Prod.ext h1 (by omega))
      simp [hne]
    · intro h; exact (h (Finset.mem_antidiagonal.mpr (zero_add b))).elim
  · intro p₀ hp₀ hne0
    refine Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun p₂ _ => ?_
    have hne : (p₀.1, p₁.1, p₂.1) ≠ (0, 0, 0) := by
      intro heq
      have h1 : p₀.1 = 0 := (Prod.mk.inj heq).1
      have h2 := Finset.mem_antidiagonal.mp hp₀
      exact hne0 (Prod.ext h1 (by omega))
    simp [hne]
  · intro h; exact (h (Finset.mem_antidiagonal.mpr (zero_add a))).elim

instance : CommRing (FPS K) where
  zero := ⟨fun _ => 0⟩
  one := C 1
  add f g := ⟨fun α => f.coeff α + g.coeff α⟩
  sub f g := ⟨fun α => f.coeff α - g.coeff α⟩
  neg f := ⟨fun α => -f.coeff α⟩
  mul := mulRaw
  natCast n := C (n : K)
  intCast z := C (z : K)
  nsmul n f := ⟨fun α => n • f.coeff α⟩
  nsmul_zero f := by ext α; exact zero_nsmul _
  nsmul_succ n f := by ext α; exact succ_nsmul _ _
  zsmul z f := ⟨fun α => z • f.coeff α⟩
  zsmul_zero' f := by ext α; exact zero_zsmul _
  zsmul_succ' n f := by ext α; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n f := by ext α; exact SubNegMonoid.zsmul_neg' n _
  add_assoc a b c := by ext α; exact add_assoc _ _ _
  zero_add a := by ext α; exact zero_add _
  add_zero a := by ext α; exact add_zero _
  neg_add_cancel a := by ext α; exact neg_add_cancel _
  add_comm a b := by ext α; exact add_comm _ _
  sub_eq_add_neg a b := by ext α; exact sub_eq_add_neg _ _
  left_distrib a b c := by
    ext α
    change (mulRaw a ⟨fun β => b.coeff β + c.coeff β⟩).coeff α = (mulRaw a b).coeff α + (mulRaw a c).coeff α
    simp only [mulRaw, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext α
    change (mulRaw ⟨fun β => a.coeff β + b.coeff β⟩ c).coeff α = (mulRaw a c).coeff α + (mulRaw b c).coeff α
    simp only [mulRaw, add_mul, Finset.sum_add_distrib]
  zero_mul a := by
    ext α
    change (mulRaw ⟨fun _ => 0⟩ a).coeff α = 0
    simp [mulRaw]
  mul_zero a := by
    ext α
    change (mulRaw a ⟨fun _ => 0⟩).coeff α = 0
    simp [mulRaw]
  mul_assoc := mulRaw_assoc
  one_mul := one_mulRaw
  mul_one a := by change mulRaw a (C 1) = a; rw [mulRaw_comm, one_mulRaw]
  mul_comm := mulRaw_comm
  natCast_zero := by ext α; change (C ((0 : ℕ) : K)).coeff α = 0; simp [C]
  natCast_succ n := by
    ext α; change (C ((n + 1 : ℕ) : K)).coeff α = (C (n : K)).coeff α + (C 1).coeff α
    simp only [C, Nat.cast_succ]; split_ifs <;> simp
  intCast_ofNat n := by ext α; change (C (((n : ℕ) : ℤ) : K)).coeff α = (C (n : K)).coeff α; simp
  intCast_negSucc n := by
    ext α; change (C (Int.negSucc n : K)).coeff α = -((C ((n + 1 : ℕ) : K)).coeff α)
    simp only [C, Int.cast_negSucc]; split_ifs <;> simp

@[simp] lemma zero_coeff (α : MI3) : (0 : FPS K).coeff α = 0 := rfl
@[simp] lemma one_coeff (α : MI3) : (1 : FPS K).coeff α = if α = MI3.zero then 1 else 0 := rfl
@[simp] lemma C_coeff (c : K) (α : MI3) : (C c).coeff α = if α = MI3.zero then c else 0 := rfl
@[simp] lemma add_coeff (f g : FPS K) (α : MI3) : (f + g).coeff α = f.coeff α + g.coeff α := rfl
@[simp] lemma sub_coeff (f g : FPS K) (α : MI3) : (f - g).coeff α = f.coeff α - g.coeff α := rfl
@[simp] lemma neg_coeff (f : FPS K) (α : MI3) : (-f).coeff α = -f.coeff α := rfl

lemma mul_coeff (f g : FPS K) (α : MI3) :
    (f * g).coeff α =
      ∑ p₀ ∈ Finset.antidiagonal α.1,
      ∑ p₁ ∈ Finset.antidiagonal α.2.1,
      ∑ p₂ ∈ Finset.antidiagonal α.2.2,
        f.coeff (p₀.1, p₁.1, p₂.1) * g.coeff (p₀.2, p₁.2, p₂.2) := rfl

lemma C_mul_coeff (c : K) (f : FPS K) (α : MI3) :
    (C c * f).coeff α = c * f.coeff α := by
  have h : C c * f = ⟨fun β => c * f.coeff β⟩ := by
    ext ⟨a, b, d⟩
    simp only [mul_coeff, C_coeff, MI3.zero]
    rw [Finset.sum_eq_single (0, a)]
    · rw [Finset.sum_eq_single (0, b)]
      · rw [Finset.sum_eq_single (0, d)]
        · simp
        · intro p₂ hp₂ hne2
          have hne : (0, 0, p₂.1) ≠ (0, 0, 0) := by
            intro heq
            have h1 := (Prod.mk.inj (Prod.mk.inj heq).2).2
            have h2 := Finset.mem_antidiagonal.mp hp₂
            exact hne2 (Prod.ext h1 (by omega))
          simp [hne]
        · intro h; exact (h (Finset.mem_antidiagonal.mpr (zero_add d))).elim
      · intro p₁ hp₁ hne1
        refine Finset.sum_eq_zero fun p₂ _ => ?_
        have hne : (0, p₁.1, p₂.1) ≠ (0, 0, 0) := by
          intro heq
          have h1 := (Prod.mk.inj (Prod.mk.inj heq).2).1
          have h2 := Finset.mem_antidiagonal.mp hp₁
          exact hne1 (Prod.ext h1 (by omega))
        simp [hne]
      · intro h; exact (h (Finset.mem_antidiagonal.mpr (zero_add b))).elim
    · intro p₀ hp₀ hne0
      refine Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun p₂ _ => ?_
      have hne : (p₀.1, p₁.1, p₂.1) ≠ (0, 0, 0) := by
        intro heq
        have h1 := (Prod.mk.inj heq).1
        have h2 := Finset.mem_antidiagonal.mp hp₀
        exact hne0 (Prod.ext h1 (by omega))
      simp [hne]
    · intro h; exact (h (Finset.mem_antidiagonal.mpr (zero_add a))).elim
  exact congrArg (fun g => g.coeff α) h

lemma C_zero : (C (0 : K) : FPS K) = 0 := by ext α; simp
lemma C_one : (C (1 : K) : FPS K) = 1 := rfl
lemma C_add (a b : K) : C (a + b) = C a + C b := by ext α; simp; split_ifs <;> simp
lemma C_mul (a b : K) : C (a * b) = C a * C b := by
  ext α; rw [C_mul_coeff]; simp only [C_coeff]; split_ifs <;> simp
lemma C_neg (a : K) : C (-a) = -C a := by ext α; simp; split_ifs <;> simp

/-- Ring homomorphism induced on `FPS` by `φ : K₁ →+* K₂`. -/
def map {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (φ : K₁ →+* K₂) : FPS K₁ →+* FPS K₂ where
  toFun f := ⟨fun α => φ (f.coeff α)⟩
  map_one' := by ext α; simp only [one_coeff]; split_ifs <;> simp
  map_zero' := by ext α; simp
  map_add' f g := by ext α; simp
  map_mul' f g := by ext α; simp only [mul_coeff, map_sum, map_mul]

@[simp] lemma map_coeff {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (φ : K₁ →+* K₂)
    (f : FPS K₁) (α : MI3) : (map φ f).coeff α = φ (f.coeff α) := rfl

lemma map_C {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (φ : K₁ →+* K₂) (c : K₁) :
    map φ (C c) = C (φ c) := by
  ext α; simp only [map_coeff, C_coeff]; split_ifs <;> simp

/-- Constant term extraction `FPS K →+* K`. -/
def constHom : FPS K →+* K where
  toFun f := f.coeff MI3.zero
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' f g := by
    simp only [mul_coeff, MI3.zero, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

/-- Formal partial derivative `D i` along coordinate `i : Fin 3`. -/
def D (i : Fin 3) (f : FPS K) : FPS K :=
  match i with
  | 0 => ⟨fun α => ((α.1 + 1 : ℕ) : K) * f.coeff (α.1 + 1, α.2.1, α.2.2)⟩
  | 1 => ⟨fun α => ((α.2.1 + 1 : ℕ) : K) * f.coeff (α.1, α.2.1 + 1, α.2.2)⟩
  | 2 => ⟨fun α => ((α.2.2 + 1 : ℕ) : K) * f.coeff (α.1, α.2.1, α.2.2 + 1)⟩

lemma D_map {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (φ : K₁ →+* K₂)
    (i : Fin 3) (f : FPS K₁) : map φ (D i f) = D i (map φ f) := by
  ext α; fin_cases i <;> simp [D]

lemma D_add (i : Fin 3) (f g : FPS K) : D i (f + g) = D i f + D i g := by
  ext α; fin_cases i <;> simp [D, mul_add]

lemma D_sub (i : Fin 3) (f g : FPS K) : D i (f - g) = D i f - D i g := by
  ext α; fin_cases i <;> simp [D, mul_sub]

lemma D_C_mul (i : Fin 3) (c : K) (f : FPS K) : D i (C c * f) = C c * D i f := by
  ext α; fin_cases i <;> simp [D, C_mul_coeff] <;> ring

private lemma antidiagonal_leibniz (n : ℕ) (u v : ℕ → K) :
    ((n + 1 : ℕ) : K) * (∑ p ∈ Finset.antidiagonal (n + 1), u p.1 * v p.2) =
      ∑ p ∈ Finset.antidiagonal n,
        (((p.1 + 1 : ℕ) : K) * u (p.1 + 1) * v p.2 + u p.1 * (((p.2 + 1 : ℕ) : K) * v (p.2 + 1))) := by
  rw [Finset.mul_sum, Finset.sum_add_distrib]
  have h1 : (∑ p ∈ Finset.antidiagonal (n + 1), ((n + 1 : ℕ) : K) * (u p.1 * v p.2)) =
      (∑ p ∈ Finset.antidiagonal (n + 1), ((p.1 : ℕ) : K) * (u p.1 * v p.2)) +
      (∑ p ∈ Finset.antidiagonal (n + 1), ((p.2 : ℕ) : K) * (u p.1 * v p.2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = n + 1 := Finset.mem_antidiagonal.mp hp
    rw [← add_mul, ← Nat.cast_add, hsum]
  rw [h1]
  congr 1
  · rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun p _ => by ring
  · rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun p _ => by ring

lemma D_mul (i : Fin 3) (f g : FPS K) : D i (f * g) = D i f * g + f * D i g := by
  ext ⟨a, b, c⟩
  fin_cases i
  · simp only [D, add_coeff, mul_coeff]
    trans ∑ p₁ ∈ Finset.antidiagonal b, ∑ p₂ ∈ Finset.antidiagonal c,
        ((a + 1 : ℕ) : K) * ∑ p₀ ∈ Finset.antidiagonal (a + 1),
          f.coeff (p₀.1, p₁.1, p₂.1) * g.coeff (p₀.2, p₁.2, p₂.2)
    · have hswap :
          (∑ p₀ ∈ Finset.antidiagonal (a + 1), ∑ p₁ ∈ Finset.antidiagonal b, ∑ p₂ ∈ Finset.antidiagonal c,
            f.coeff (p₀.1, p₁.1, p₂.1) * g.coeff (p₀.2, p₁.2, p₂.2)) =
          ∑ p₁ ∈ Finset.antidiagonal b, ∑ p₂ ∈ Finset.antidiagonal c, ∑ p₀ ∈ Finset.antidiagonal (a + 1),
            f.coeff (p₀.1, p₁.1, p₂.1) * g.coeff (p₀.2, p₁.2, p₂.2) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ => by rw [Finset.mul_sum]
    · have hstep :
          (∑ p₁ ∈ Finset.antidiagonal b, ∑ p₂ ∈ Finset.antidiagonal c,
            ((a + 1 : ℕ) : K) * ∑ p₀ ∈ Finset.antidiagonal (a + 1),
              f.coeff (p₀.1, p₁.1, p₂.1) * g.coeff (p₀.2, p₁.2, p₂.2)) =
          (∑ p₁ ∈ Finset.antidiagonal b, ∑ p₂ ∈ Finset.antidiagonal c,
            ∑ p₀ ∈ Finset.antidiagonal a,
              ((p₀.1 + 1 : ℕ) : K) * f.coeff (p₀.1 + 1, p₁.1, p₂.1) * g.coeff (p₀.2, p₁.2, p₂.2)) +
          (∑ p₁ ∈ Finset.antidiagonal b, ∑ p₂ ∈ Finset.antidiagonal c,
            ∑ p₀ ∈ Finset.antidiagonal a,
              f.coeff (p₀.1, p₁.1, p₂.1) * (((p₀.2 + 1 : ℕ) : K) * g.coeff (p₀.2 + 1, p₁.2, p₂.2))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [antidiagonal_leibniz a (fun k => f.coeff (k, p₁.1, p₂.1)) (fun k => g.coeff (k, p₁.2, p₂.2)),
          Finset.sum_add_distrib]
      rw [hstep]
      congr 1
      · trans ∑ p₁ ∈ Finset.antidiagonal b, ∑ p₀ ∈ Finset.antidiagonal a, ∑ p₂ ∈ Finset.antidiagonal c,
            ((p₀.1 + 1 : ℕ) : K) * f.coeff (p₀.1 + 1, p₁.1, p₂.1) * g.coeff (p₀.2, p₁.2, p₂.2)
        · exact Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
        · exact Finset.sum_comm
      · trans ∑ p₁ ∈ Finset.antidiagonal b, ∑ p₀ ∈ Finset.antidiagonal a, ∑ p₂ ∈ Finset.antidiagonal c,
            f.coeff (p₀.1, p₁.1, p₂.1) * (((p₀.2 + 1 : ℕ) : K) * g.coeff (p₀.2 + 1, p₁.2, p₂.2))
        · exact Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
        · exact Finset.sum_comm
  · simp only [D, add_coeff, mul_coeff]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₀ _ => ?_
    trans ∑ p₂ ∈ Finset.antidiagonal c,
        ((b + 1 : ℕ) : K) * ∑ p₁ ∈ Finset.antidiagonal (b + 1),
          f.coeff (p₀.1, p₁.1, p₂.1) * g.coeff (p₀.2, p₁.2, p₂.2)
    · rw [Finset.sum_comm (s := Finset.antidiagonal (b + 1)), Finset.mul_sum]
    · have hstep :
          (∑ p₂ ∈ Finset.antidiagonal c,
            ((b + 1 : ℕ) : K) * ∑ p₁ ∈ Finset.antidiagonal (b + 1),
              f.coeff (p₀.1, p₁.1, p₂.1) * g.coeff (p₀.2, p₁.2, p₂.2)) =
          (∑ p₂ ∈ Finset.antidiagonal c, ∑ p₁ ∈ Finset.antidiagonal b,
            ((p₁.1 + 1 : ℕ) : K) * f.coeff (p₀.1, p₁.1 + 1, p₂.1) * g.coeff (p₀.2, p₁.2, p₂.2)) +
          (∑ p₂ ∈ Finset.antidiagonal c, ∑ p₁ ∈ Finset.antidiagonal b,
            f.coeff (p₀.1, p₁.1, p₂.1) * (((p₁.2 + 1 : ℕ) : K) * g.coeff (p₀.2, p₁.2 + 1, p₂.2))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [antidiagonal_leibniz b (fun k => f.coeff (p₀.1, k, p₂.1)) (fun k => g.coeff (p₀.2, k, p₂.2)),
          Finset.sum_add_distrib]
      rw [hstep]
      congr 1 <;> exact Finset.sum_comm
  · simp only [D, add_coeff, mul_coeff]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₀ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [antidiagonal_leibniz c (fun k => f.coeff (p₀.1, p₁.1, k)) (fun k => g.coeff (p₀.2, p₁.2, k)),
      Finset.sum_add_distrib]

/-- Iterated partial derivative `D^α` on `FPS K`. -/
def iterD (i : Fin 3) : ℕ → FPS K → FPS K
  | 0, f => f
  | m + 1, f => D i (iterD i m f)

def wordD (α : MI3) (f : FPS K) : FPS K :=
  iterD 2 α.2.2 (iterD 1 α.2.1 (iterD 0 α.1 f))

lemma iterD_map {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (φ : K₁ →+* K₂)
    (i : Fin 3) (m : ℕ) (f : FPS K₁) : map φ (iterD i m f) = iterD i m (map φ f) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [iterD, D_map, ih]

lemma wordD_map {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (φ : K₁ →+* K₂)
    (α : MI3) (f : FPS K₁) : map φ (wordD α f) = wordD α (map φ f) := by
  simp [wordD, iterD_map]

lemma wordD_zero_coeff (α : MI3) (f : FPS K) :
    (wordD α f).coeff MI3.zero = (α.fact : K) * f.coeff α := by
  have hfac (a m : ℕ) : (a + 1) * ((a + 1 + m).factorial / (a + 1).factorial) =
      (a + (m + 1)).factorial / a.factorial := by
    have hd1 : (a + 1).factorial ∣ (a + 1 + m).factorial := Nat.factorial_dvd_factorial (by omega)
    have heq : a + 1 + m = a + (m + 1) := by omega
    have hmul : a.factorial * ((a + 1) * ((a + 1 + m).factorial / (a + 1).factorial)) =
        (a + (m + 1)).factorial := by
      calc
        a.factorial * ((a + 1) * ((a + 1 + m).factorial / (a + 1).factorial))
          = (a + 1).factorial * ((a + 1 + m).factorial / (a + 1).factorial) := by
              rw [Nat.factorial_succ]; ring
        _ = (a + 1 + m).factorial := Nat.mul_div_cancel' hd1
        _ = (a + (m + 1)).factorial := by rw [heq]
    exact Nat.eq_div_of_mul_eq_right (Nat.factorial_ne_zero a) hmul
  have h0 : ∀ m a b c (g : FPS K),
      (iterD 0 m g).coeff (a, b, c) =
        (((a + m).factorial / a.factorial : ℕ) : K) * g.coeff (a + m, b, c) := by
    intro m; induction m with
    | zero => intro a b c g; simp [iterD, Nat.div_self (Nat.factorial_pos a)]
    | succ m ih =>
      intro a b c g; simp only [iterD, D]; rw [ih (a + 1) b c g, ← mul_assoc, ← Nat.cast_mul, hfac]
      rw [show a + 1 + m = a + (m + 1) by omega]
  have h1 : ∀ m a b c (g : FPS K),
      (iterD 1 m g).coeff (a, b, c) =
        (((b + m).factorial / b.factorial : ℕ) : K) * g.coeff (a, b + m, c) := by
    intro m; induction m with
    | zero => intro a b c g; simp [iterD, Nat.div_self (Nat.factorial_pos b)]
    | succ m ih =>
      intro a b c g; simp only [iterD, D]; rw [ih a (b + 1) c g, ← mul_assoc, ← Nat.cast_mul, hfac]
      rw [show b + 1 + m = b + (m + 1) by omega]
  have h2 : ∀ m a b c (g : FPS K),
      (iterD 2 m g).coeff (a, b, c) =
        (((c + m).factorial / c.factorial : ℕ) : K) * g.coeff (a, b, c + m) := by
    intro m; induction m with
    | zero => intro a b c g; simp [iterD, Nat.div_self (Nat.factorial_pos c)]
    | succ m ih =>
      intro a b c g; simp only [iterD, D]; rw [ih a b (c + 1) g, ← mul_assoc, ← Nat.cast_mul, hfac]
      rw [show c + 1 + m = c + (m + 1) by omega]
  rcases α with ⟨a, b, c⟩
  unfold wordD MI3.zero MI3.fact
  rw [h2 c 0 0 0, h1 b 0 0 (0 + c), h0 a 0 (0 + b) (0 + c)]
  simp only [zero_add, Nat.factorial_zero, Nat.div_one, Nat.cast_mul]
  ring

lemma EqUpTo.add {d : ℕ} {f₁ f₂ g₁ g₂ : FPS K} (hf : EqUpTo d f₁ f₂) (hg : EqUpTo d g₁ g₂) :
    EqUpTo d (f₁ + g₁) (f₂ + g₂) := fun α hα => by simp [hf α hα, hg α hα]

lemma EqUpTo.sub {d : ℕ} {f₁ f₂ g₁ g₂ : FPS K} (hf : EqUpTo d f₁ f₂) (hg : EqUpTo d g₁ g₂) :
    EqUpTo d (f₁ - g₁) (f₂ - g₂) := fun α hα => by simp [hf α hα, hg α hα]

lemma EqUpTo.neg {d : ℕ} {f g : FPS K} (hf : EqUpTo d f g) : EqUpTo d (-f) (-g) :=
  fun α hα => by simp [hf α hα]

lemma EqUpTo.mul {d : ℕ} {f₁ f₂ g₁ g₂ : FPS K} (hf : EqUpTo d f₁ f₂) (hg : EqUpTo d g₁ g₂) :
    EqUpTo d (f₁ * g₁) (f₂ * g₂) := by
  intro α hα
  simp only [mul_coeff]
  refine Finset.sum_congr rfl fun p₀ hp₀ => Finset.sum_congr rfl fun p₁ hp₁ =>
    Finset.sum_congr rfl fun p₂ hp₂ => ?_
  have h0 := Finset.mem_antidiagonal.mp hp₀
  have h1 := Finset.mem_antidiagonal.mp hp₁
  have h2 := Finset.mem_antidiagonal.mp hp₂
  have hd1 : MI3.deg (p₀.1, p₁.1, p₂.1) ≤ d := by simp only [MI3.deg] at hα ⊢; omega
  have hd2 : MI3.deg (p₀.2, p₁.2, p₂.2) ≤ d := by simp only [MI3.deg] at hα ⊢; omega
  rw [hf _ hd1, hg _ hd2]

lemma EqUpTo.D {d : ℕ} (i : Fin 3) {f g : FPS K} (h : EqUpTo (d + 1) f g) :
    EqUpTo d (D i f) (D i g) := by
  intro α hα
  fin_cases i
  · change ((α.1 + 1 : ℕ) : K) * f.coeff (α.1 + 1, α.2.1, α.2.2) =
      ((α.1 + 1 : ℕ) : K) * g.coeff (α.1 + 1, α.2.1, α.2.2)
    rw [h _ (by simp only [MI3.deg] at hα ⊢; omega)]
  · change ((α.2.1 + 1 : ℕ) : K) * f.coeff (α.1, α.2.1 + 1, α.2.2) =
      ((α.2.1 + 1 : ℕ) : K) * g.coeff (α.1, α.2.1 + 1, α.2.2)
    rw [h _ (by simp only [MI3.deg] at hα ⊢; omega)]
  · change ((α.2.2 + 1 : ℕ) : K) * f.coeff (α.1, α.2.1, α.2.2 + 1) =
      ((α.2.2 + 1 : ℕ) : K) * g.coeff (α.1, α.2.1, α.2.2 + 1)
    rw [h _ (by simp only [MI3.deg] at hα ⊢; omega)]

lemma EqUpTo.sum {ι : Type*} {s : Finset ι} {d : ℕ} {f g : ι → FPS K}
    (h : ∀ i ∈ s, EqUpTo d (f i) (g i)) : EqUpTo d (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact EqUpTo.refl 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma EqUpTo.prod {ι : Type*} {s : Finset ι} {d : ℕ} {f g : ι → FPS K}
    (h : ∀ i ∈ s, EqUpTo d (f i) (g i)) : EqUpTo d (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact EqUpTo.refl 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma EqUpTo.det {m d : ℕ} {A B : Matrix (Fin m) (Fin m) (FPS K)}
    (h : ∀ i j, EqUpTo d (A i j) (B i j)) : EqUpTo d A.det B.det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  refine EqUpTo.sum fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
  exact (EqUpTo.refl _).mul (EqUpTo.prod fun i _ => h (σ i) i)

lemma mul_left_cancel_upTo {d : ℕ} {u a b : FPS K}
    (hu : IsUnit (u.coeff MI3.zero)) (heq : EqUpTo d (u * a) (u * b)) :
    EqUpTo d a b := by
  suffices hzero : ∀ k ≤ d, ∀ α : MI3, α.deg = k → (a - b).coeff α = 0 by
    intro α hα; exact sub_eq_zero.mp (hzero α.deg hα α rfl)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hkd α hα
    have hmul : (u * (a - b)).coeff α = 0 := by
      rw [mul_sub, sub_coeff, heq α (hα ▸ hkd), sub_self]
    rw [mul_coeff] at hmul
    have hrest :
        (∑ p₀ ∈ Finset.antidiagonal α.1, ∑ p₁ ∈ Finset.antidiagonal α.2.1,
          ∑ p₂ ∈ Finset.antidiagonal α.2.2,
            u.coeff (p₀.1, p₁.1, p₂.1) * (a - b).coeff (p₀.2, p₁.2, p₂.2)) =
        u.coeff MI3.zero * (a - b).coeff α := by
      rw [Finset.sum_eq_single (0, α.1)]
      · rw [Finset.sum_eq_single (0, α.2.1)]
        · rw [Finset.sum_eq_single (0, α.2.2)]
          · rfl
          · intro p₂ hp₂ hne2
            have h2 := Finset.mem_antidiagonal.mp hp₂
            have hlt : MI3.deg (α.1, α.2.1, p₂.2) < k := by
              have hp1 : p₂.1 ≠ 0 := fun hz => hne2 (Prod.ext hz (by omega))
              simp only [MI3.deg] at hα ⊢; omega
            rw [ih _ hlt (by omega) _ rfl, mul_zero]
          · intro h; exact (h (Finset.mem_antidiagonal.mpr (zero_add _))).elim
        · intro p₁ hp₁ hne1
          refine Finset.sum_eq_zero fun p₂ hp₂ => ?_
          have h1 := Finset.mem_antidiagonal.mp hp₁
          have h2 := Finset.mem_antidiagonal.mp hp₂
          have hlt : MI3.deg (α.1, p₁.2, p₂.2) < k := by
            have hp1 : p₁.1 ≠ 0 := fun hz => hne1 (Prod.ext hz (by omega))
            simp only [MI3.deg] at hα ⊢; omega
          rw [ih _ hlt (by omega) _ rfl, mul_zero]
        · intro h; exact (h (Finset.mem_antidiagonal.mpr (zero_add _))).elim
      · intro p₀ hp₀ hne0
        refine Finset.sum_eq_zero fun p₁ hp₁ => Finset.sum_eq_zero fun p₂ hp₂ => ?_
        have h0 := Finset.mem_antidiagonal.mp hp₀
        have h1 := Finset.mem_antidiagonal.mp hp₁
        have h2 := Finset.mem_antidiagonal.mp hp₂
        have hlt : MI3.deg (p₀.2, p₁.2, p₂.2) < k := by
          have hp0 : p₀.1 ≠ 0 := fun hz => hne0 (Prod.ext hz (by omega))
          simp only [MI3.deg] at hα ⊢; omega
        rw [ih _ hlt (by omega) _ rfl, mul_zero]
      · intro h; exact (h (Finset.mem_antidiagonal.mpr (zero_add _))).elim
    rw [hrest] at hmul
    exact hu.mul_right_eq_zero.mp hmul

lemma sq_unique_upTo {d : ℕ} {a b : FPS K}
    (h0 : a.coeff MI3.zero = b.coeff MI3.zero)
    (hu : IsUnit ((2 : K) * a.coeff MI3.zero))
    (hsq : EqUpTo d (a * a) (b * b)) : EqUpTo d a b := by
  have hfac : EqUpTo d ((a + b) * (a - b)) 0 := by
    intro α hα
    have h1 : (a + b) * (a - b) = a * a - b * b := by ring
    rw [h1, sub_coeff, hsq α hα, sub_self, zero_coeff]
  have hu' : IsUnit ((a + b).coeff MI3.zero) := by
    rw [add_coeff, ← h0, ← two_mul]; exact hu
  have hmul : EqUpTo d ((a + b) * a) ((a + b) * b) := by
    intro α hα
    have h1 : (a + b) * a - (a + b) * b = (a + b) * (a - b) := by ring
    exact sub_eq_zero.mp (by rw [← sub_coeff, h1, hfac α hα, zero_coeff])
  exact mul_left_cancel_upTo hu' hmul

lemma inv_unique_upTo {d : ℕ} {u v w : FPS K}
    (hv : EqUpTo d (u * v) 1) (hw : EqUpTo d (u * w) 1) : EqUpTo d v w := by
  have hu : IsUnit (u.coeff MI3.zero) := by
    have h1 := hv MI3.zero (Nat.zero_le d)
    have h2 : (u * v).coeff MI3.zero = u.coeff MI3.zero * v.coeff MI3.zero := constHom.map_mul u v
    rw [h2, one_coeff] at h1; simp only [↓reduceIte] at h1
    exact isUnit_iff_exists_inv.mpr ⟨v.coeff MI3.zero, h1⟩
  exact mul_left_cancel_upTo hu (hv.trans hw.symm)

lemma pow_coeff_eq_zero {t : FPS K} (ht : t.coeff MI3.zero = 0) :
    ∀ k (α : MI3), α.deg < k → (t ^ k).coeff α = 0 := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    intro α hα
    rw [pow_succ, mul_coeff]
    refine Finset.sum_eq_zero fun p₀ hp₀ => Finset.sum_eq_zero fun p₁ hp₁ =>
      Finset.sum_eq_zero fun p₂ hp₂ => ?_
    have h0 := Finset.mem_antidiagonal.mp hp₀
    have h1 := Finset.mem_antidiagonal.mp hp₁
    have h2 := Finset.mem_antidiagonal.mp hp₂
    by_cases hz : (p₀.2, p₁.2, p₂.2) = MI3.zero
    · rw [hz, ht, mul_zero]
    · have hpos : 0 < MI3.deg (p₀.2, p₁.2, p₂.2) := by
        simp only [MI3.deg, MI3.zero] at hz ⊢
        by_contra hle
        have h' : p₀.2 = 0 ∧ p₁.2 = 0 ∧ p₂.2 = 0 := by omega
        exact hz (Prod.ext h'.1 (Prod.ext h'.2.1 h'.2.2))
      have hlt : MI3.deg (p₀.1, p₁.1, p₂.1) < k := by
        simp only [MI3.deg] at hα hpos ⊢; omega
      rw [ih _ hlt, zero_mul]

lemma mul_pow_eqUpTo_zero {t q : FPS K} (ht : t.coeff MI3.zero = 0) (d : ℕ) :
    EqUpTo d (t ^ (d + 1) * q) 0 := by
  intro α hα
  rw [mul_coeff, zero_coeff]
  refine Finset.sum_eq_zero fun p₀ hp₀ => Finset.sum_eq_zero fun p₁ hp₁ =>
    Finset.sum_eq_zero fun p₂ hp₂ => ?_
  have h0 := Finset.mem_antidiagonal.mp hp₀
  have h1 := Finset.mem_antidiagonal.mp hp₁
  have h2 := Finset.mem_antidiagonal.mp hp₂
  have hlt : MI3.deg (p₀.1, p₁.1, p₂.1) < d + 1 := by simp only [MI3.deg] at hα ⊢; omega
  rw [pow_coeff_eq_zero ht (d + 1) _ hlt, zero_mul]

lemma det_lu_upTo {d : ℕ} {L U A : Matrix (Fin 4) (Fin 4) (FPS K)}
    (hL_diag : ∀ i : Fin 4, L i i = 1)
    (hL_low : ∀ i j : Fin 4, i < j → L i j = 0)
    (hU_up : ∀ i j : Fin 4, j < i → U i j = 0)
    (hLU : ∀ r c : Fin 4, EqUpTo d ((L * U) r c) (A r c)) :
    EqUpTo d A.det (U 0 0 * U 1 1 * U 2 2 * U 3 3) := by
  have hdet_eq : EqUpTo d (L * U).det A.det := EqUpTo.det hLU
  have hL_det : L.det = 1 := by
    have htri : L.IsLowerTriangular := fun i j hij => hL_low i j hij
    rw [Matrix.det_of_isLowerTriangular L htri]
    simp [hL_diag]
  have hU_det : U.det = U 0 0 * U 1 1 * U 2 2 * U 3 3 := by
    have htri : U.IsUpperTriangular := fun i j hij => hU_up i j hij
    rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_four]
  rw [Matrix.det_mul, hL_det, one_mul, hU_det] at hdet_eq
  exact hdet_eq.symm

lemma cramer_unique_upTo {d : ℕ}
    {A : Matrix (Fin 4) (Fin 4) (FPS K)}
    {F B : Matrix (Fin 4) (Fin 2) (FPS K)}
    (hdet : IsUnit (A.det.coeff MI3.zero))
    (hAB : ∀ r c, EqUpTo d ((A * B) r c + A.det * F r c) 0) :
    ∀ a c, EqUpTo d (B a c) (-(∑ b : Fin 4, A.adjugate a b * F b c)) := by
  intro a c
  have h1 : EqUpTo d (∑ r : Fin 4, A.adjugate a r * ((A * B) r c + A.det * F r c)) 0 := by
    have h0 : (0 : FPS K) = ∑ _r : Fin 4, (0 : FPS K) := by simp
    rw [h0]
    refine EqUpTo.sum fun r _ => ?_
    simpa [mul_zero] using (EqUpTo.refl (A.adjugate a r)).mul (hAB r c)
  have h2 :
      (∑ r : Fin 4, A.adjugate a r * ((A * B) r c + A.det * F r c)) =
        A.det * B a c - A.det * (-(∑ b : Fin 4, A.adjugate a b * F b c)) := by
    have hmul : (A.adjugate * (A * B)) a c = A.det * B a c := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_apply, smul_eq_mul]
    have hsum1 : (∑ r : Fin 4, A.adjugate a r * (A * B) r c) = A.det * B a c := hmul
    have hsum2 : (∑ r : Fin 4, A.adjugate a r * (A.det * F r c)) =
        A.det * (∑ r : Fin 4, A.adjugate a r * F r c) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    calc
      ∑ r : Fin 4, A.adjugate a r * ((A * B) r c + A.det * F r c)
        = (∑ r : Fin 4, A.adjugate a r * (A * B) r c) +
          (∑ r : Fin 4, A.adjugate a r * (A.det * F r c)) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
      _ = A.det * B a c + A.det * (∑ r : Fin 4, A.adjugate a r * F r c) := by rw [hsum1, hsum2]
      _ = A.det * B a c - A.det * (-(∑ b : Fin 4, A.adjugate a b * F b c)) := by ring
  rw [h2] at h1
  have heq : EqUpTo d (A.det * B a c) (A.det * (-(∑ b : Fin 4, A.adjugate a b * F b c))) :=
    fun α hα => sub_eq_zero.mp (by simpa [sub_coeff] using h1 α hα)
  exact mul_left_cancel_upTo hdet heq

end RingOps
end FPS

-- ============================================================================
-- Section 3: Polymorphic `f₀` Series Pipeline over `RingData K`
-- ============================================================================

/-- Ring data sufficient to express all Taylor coefficients of `coneTorus37Coord` up to degree 8. -/
structure RingData (K : Type*) [CommRing K] where
  inv2 : K
  inv3 : K
  inv5 : K
  inv7 : K
  s3 : K
  h2 : 2 * inv2 = 1
  h3 : 3 * inv3 = 1
  h5 : 5 * inv5 = 1
  h7 : 7 * inv7 = 1
  hs3 : s3 * s3 = 3

/-- Homomorphism preserving `RingData`. -/
structure RingDataHom {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂]
    (D₁ : RingData K₁) (D₂ : RingData K₂) where
  toRingHom : K₁ →+* K₂
  map_inv2 : toRingHom D₁.inv2 = D₂.inv2
  map_inv3 : toRingHom D₁.inv3 = D₂.inv3
  map_inv5 : toRingHom D₁.inv5 = D₂.inv5
  map_inv7 : toRingHom D₁.inv7 = D₂.inv7
  map_s3 : toRingHom D₁.s3 = D₂.s3

def rdRat11Sqrt3 : RingData Rat11Sqrt3 where
  inv2 := ⟨Rat11.unitInv 2, 0⟩
  inv3 := ⟨Rat11.unitInv 3, 0⟩
  inv5 := ⟨Rat11.unitInv 5, 0⟩
  inv7 := ⟨Rat11.unitInv 7, 0⟩
  s3 := ⟨0, 1⟩
  h2 := by
    apply Rat11Sqrt3.ext
    · apply Subtype.ext; change (2 : ℚ) * (Rat11.unitInv 2 : ℚ) + 3 * 0 * 0 = 1
      rw [Rat11.unitInv_val]; norm_num
    · apply Subtype.ext; change (2 : ℚ) * 0 + 0 * (Rat11.unitInv 2 : ℚ) = 0; ring
  h3 := by
    apply Rat11Sqrt3.ext
    · apply Subtype.ext; change (3 : ℚ) * (Rat11.unitInv 3 : ℚ) + 3 * 0 * 0 = 1
      rw [Rat11.unitInv_val]; norm_num
    · apply Subtype.ext; change (3 : ℚ) * 0 + 0 * (Rat11.unitInv 3 : ℚ) = 0; ring
  h5 := by
    apply Rat11Sqrt3.ext
    · apply Subtype.ext; change (5 : ℚ) * (Rat11.unitInv 5 : ℚ) + 3 * 0 * 0 = 1
      rw [Rat11.unitInv_val]; norm_num
    · apply Subtype.ext; change (5 : ℚ) * 0 + 0 * (Rat11.unitInv 5 : ℚ) = 0; ring
  h7 := by
    apply Rat11Sqrt3.ext
    · apply Subtype.ext; change (7 : ℚ) * (Rat11.unitInv 7 : ℚ) + 3 * 0 * 0 = 1
      rw [Rat11.unitInv_val]; norm_num
    · apply Subtype.ext; change (7 : ℚ) * 0 + 0 * (Rat11.unitInv 7 : ℚ) = 0; ring
  hs3 := by
    apply Rat11Sqrt3.ext
    · apply Subtype.ext; change (0 : ℚ) * 0 + 3 * 1 * 1 = 3; ring
    · apply Subtype.ext; change (0 : ℚ) * 1 + 1 * 0 = 0; ring

noncomputable def rdReal : RingData ℝ where
  inv2 := 1 / 2
  inv3 := 1 / 3
  inv5 := 1 / 5
  inv7 := 1 / 7
  s3 := Real.sqrt 3
  h2 := by norm_num
  h3 := by norm_num
  h5 := by norm_num
  h7 := by norm_num
  hs3 := Real.mul_self_sqrt (by norm_num)

def rdZMod11 : RingData (ZMod 11) where
  inv2 := 6
  inv3 := 4
  inv5 := 9
  inv7 := 8
  s3 := 5
  h2 := by decide
  h3 := by decide
  h5 := by decide
  h7 := by decide
  hs3 := by decide

noncomputable def rdhToReal : RingDataHom rdRat11Sqrt3 rdReal where
  toRingHom := Rat11Sqrt3.toReal
  map_inv2 := by simp [rdRat11Sqrt3, rdReal, Rat11Sqrt3.toReal, Rat11.toReal, Rat11.unitInv_val]
  map_inv3 := by simp [rdRat11Sqrt3, rdReal, Rat11Sqrt3.toReal, Rat11.toReal, Rat11.unitInv_val]
  map_inv5 := by simp [rdRat11Sqrt3, rdReal, Rat11Sqrt3.toReal, Rat11.toReal, Rat11.unitInv_val]
  map_inv7 := by simp [rdRat11Sqrt3, rdReal, Rat11Sqrt3.toReal, Rat11.toReal, Rat11.unitInv_val]
  map_s3 := by simp [rdRat11Sqrt3, rdReal, Rat11Sqrt3.toReal, Rat11.toReal]

def rdhToZMod11 : RingDataHom rdRat11Sqrt3 rdZMod11 where
  toRingHom := Rat11Sqrt3.toZMod11
  map_inv2 := by decide
  map_inv3 := by decide
  map_inv5 := by decide
  map_inv7 := by decide
  map_s3 := by decide

section Pipeline

variable {K : Type*} [CommRing K]

/-- Exact inverse of `k!` for `k ≤ 8` built from `inv2, inv3, inv5, inv7`. -/
def invFact8 (D : RingData K) : ℕ → K
  | 0 => 1
  | 1 => 1
  | 2 => D.inv2
  | 3 => D.inv2 * D.inv3
  | 4 => D.inv2 ^ 3 * D.inv3
  | 5 => D.inv2 ^ 3 * D.inv3 * D.inv5
  | 6 => D.inv2 ^ 4 * D.inv3 ^ 2 * D.inv5
  | 7 => D.inv2 ^ 4 * D.inv3 ^ 2 * D.inv5 * D.inv7
  | 8 => D.inv2 ^ 7 * D.inv3 ^ 2 * D.inv5 * D.inv7
  | _ => 0

lemma invFact8_mul (D : RingData K) (k : ℕ) (hk : k ≤ 8) :
    (k.factorial : K) * invFact8 D k = 1 := by
  have h2 := D.h2; have h3 := D.h3; have h5 := D.h5; have h7 := D.h7
  interval_cases k <;> simp only [Nat.factorial, invFact8, Nat.cast_mul, Nat.cast_one]
  · ring
  · ring
  · linear_combination h2
  · linear_combination 3 * D.inv3 * h2 + h3
  · linear_combination (12 * D.inv2 ^ 2 * D.inv3 + 6 * D.inv2 * D.inv3 + 3 * D.inv3) * h2 + h3
  · linear_combination (60 * D.inv2 ^ 2 * D.inv3 * D.inv5 + 30 * D.inv2 * D.inv3 * D.inv5 +
      15 * D.inv3 * D.inv5) * h2 + 5 * D.inv5 * h3 + h5
  · linear_combination (360 * D.inv2 ^ 3 * D.inv3 ^ 2 * D.inv5 + 180 * D.inv2 ^ 2 * D.inv3 ^ 2 * D.inv5 +
      90 * D.inv2 * D.inv3 ^ 2 * D.inv5 + 45 * D.inv3 ^ 2 * D.inv5) * h2 +
      (15 * D.inv3 * D.inv5 + 5 * D.inv5) * h3 + h5
  · linear_combination (2520 * D.inv2 ^ 3 * D.inv3 ^ 2 * D.inv5 * D.inv7 +
      1260 * D.inv2 ^ 2 * D.inv3 ^ 2 * D.inv5 * D.inv7 +
      630 * D.inv2 * D.inv3 ^ 2 * D.inv5 * D.inv7 +
      315 * D.inv3 ^ 2 * D.inv5 * D.inv7) * h2 +
      (105 * D.inv3 * D.inv5 * D.inv7 + 35 * D.inv5 * D.inv7) * h3 + 7 * D.inv7 * h5 + h7
  · linear_combination (20160 * D.inv2 ^ 6 * D.inv3 ^ 2 * D.inv5 * D.inv7 +
      10080 * D.inv2 ^ 5 * D.inv3 ^ 2 * D.inv5 * D.inv7 +
      5040 * D.inv2 ^ 4 * D.inv3 ^ 2 * D.inv5 * D.inv7 +
      2520 * D.inv2 ^ 3 * D.inv3 ^ 2 * D.inv5 * D.inv7 +
      1260 * D.inv2 ^ 2 * D.inv3 ^ 2 * D.inv5 * D.inv7 +
      630 * D.inv2 * D.inv3 ^ 2 * D.inv5 * D.inv7 +
      315 * D.inv3 ^ 2 * D.inv5 * D.inv7) * h2 +
      (105 * D.inv3 * D.inv5 * D.inv7 + 35 * D.inv5 * D.inv7) * h3 + 7 * D.inv7 * h5 + h7

def cosFPS (D : RingData K) (i : Fin 3) : FPS K :=
  ⟨fun α =>
    match i with
    | 0 => if α.2.1 = 0 ∧ α.2.2 = 0 ∧ α.1 % 2 = 0 then
             (if (α.1 / 2) % 2 = 0 then 1 else -1) * invFact8 D α.1 else 0
    | 1 => if α.1 = 0 ∧ α.2.2 = 0 ∧ α.2.1 % 2 = 0 then
             (if (α.2.1 / 2) % 2 = 0 then 1 else -1) * invFact8 D α.2.1 else 0
    | 2 => if α.1 = 0 ∧ α.2.1 = 0 ∧ α.2.2 % 2 = 0 then
             (if (α.2.2 / 2) % 2 = 0 then 1 else -1) * invFact8 D α.2.2 else 0⟩

def sinFPS (D : RingData K) (i : Fin 3) : FPS K :=
  ⟨fun α =>
    match i with
    | 0 => if α.2.1 = 0 ∧ α.2.2 = 0 ∧ α.1 % 2 = 1 then
             (if (α.1 / 2) % 2 = 0 then 1 else -1) * invFact8 D α.1 else 0
    | 1 => if α.1 = 0 ∧ α.2.2 = 0 ∧ α.2.1 % 2 = 1 then
             (if (α.2.1 / 2) % 2 = 0 then 1 else -1) * invFact8 D α.2.1 else 0
    | 2 => if α.1 = 0 ∧ α.2.1 = 0 ∧ α.2.2 % 2 = 1 then
             (if (α.2.2 / 2) % 2 = 0 then 1 else -1) * invFact8 D α.2.2 else 0⟩

def zrFPS (D : RingData K) : Fin 3 → FPS K
  | 0 => cosFPS D 0
  | 1 => -sinFPS D 1
  | 2 => FPS.C (-3 * D.inv5) * cosFPS D 2 + FPS.C (4 * D.inv5) * sinFPS D 2

def ziFPS (D : RingData K) : Fin 3 → FPS K
  | 0 => sinFPS D 0
  | 1 => cosFPS D 1
  | 2 => FPS.C (-4 * D.inv5) * cosFPS D 2 + FPS.C (-3 * D.inv5) * sinFPS D 2

def wrFPS (D : RingData K) : Fin 3 → FPS K
  | 0 => FPS.C (6 * D.inv7) * zrFPS D 0 + FPS.C (3 * D.inv7) * zrFPS D 1 + FPS.C (2 * D.inv7) * zrFPS D 2
  | 1 => FPS.C (-3 * D.inv7) * zrFPS D 0 + FPS.C (2 * D.inv7) * zrFPS D 1 + FPS.C (6 * D.inv7) * zrFPS D 2
  | 2 => FPS.C (2 * D.inv7) * zrFPS D 0 + FPS.C (-6 * D.inv7) * zrFPS D 1 + FPS.C (3 * D.inv7) * zrFPS D 2

def wiFPS (D : RingData K) : Fin 3 → FPS K
  | 0 => FPS.C (6 * D.inv7) * ziFPS D 0 + FPS.C (3 * D.inv7) * ziFPS D 1 + FPS.C (2 * D.inv7) * ziFPS D 2
  | 1 => FPS.C (-3 * D.inv7) * ziFPS D 0 + FPS.C (2 * D.inv7) * ziFPS D 1 + FPS.C (6 * D.inv7) * ziFPS D 2
  | 2 => FPS.C (2 * D.inv7) * ziFPS D 0 + FPS.C (-6 * D.inv7) * ziFPS D 1 + FPS.C (3 * D.inv7) * ziFPS D 2

def u0FPS (D : RingData K) : FPS K := wrFPS D 0
def u1FPS (D : RingData K) : FPS K := wiFPS D 0
def rho2FPS (D : RingData K) : FPS K := u0FPS D * u0FPS D + u1FPS D * u1FPS D

/-- Explicit degree-8 binomial series `√(1 + t)` written as `(inv2^15) * P(t)` over `ℤ[inv2]`. -/
def binomSqrt8 (D : RingData K) (t : FPS K) : FPS K :=
  FPS.C (D.inv2 ^ 15) *
    (32768 + 16384 * t - 4096 * t ^ 2 + 2048 * t ^ 3 - 1280 * t ^ 4 +
     896 * t ^ 5 - 672 * t ^ 6 + 528 * t ^ 7 - 429 * t ^ 8)

lemma binomSqrt8_const (D : RingData K) {t : FPS K} (ht : t.coeff MI3.zero = 0) :
    (binomSqrt8 D t).coeff MI3.zero = 1 := by
  have h32 : (32768 : K) * D.inv2 ^ 15 = 1 := by
    have : (32768 : K) * D.inv2 ^ 15 = (2 * D.inv2) ^ 15 := by ring
    rw [this, D.h2, one_pow]
  change FPS.constHom (binomSqrt8 D t) = 1
  unfold binomSqrt8
  have ht0 : FPS.constHom t = 0 := ht
  have hC : FPS.constHom (FPS.C (D.inv2 ^ 15)) = D.inv2 ^ 15 := by
    change (FPS.C (D.inv2 ^ 15)).coeff MI3.zero = D.inv2 ^ 15
    simp
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, ht0, hC]
  linear_combination h32

lemma binomSqrt8_sq (D : RingData K) {t : FPS K} (ht : t.coeff MI3.zero = 0) :
    FPS.EqUpTo 8 (binomSqrt8 D t * binomSqrt8 D t) (1 + t) := by
  set P : FPS K := 32768 + 16384 * t - 4096 * t ^ 2 + 2048 * t ^ 3 - 1280 * t ^ 4 +
      896 * t ^ 5 - 672 * t ^ 6 + 528 * t ^ 7 - 429 * t ^ 8
  set Q : FPS K := -23429120 + 8200192 * t - 4313088 * t ^ 2 + 2496000 * t ^ 3 -
      1478400 * t ^ 4 + 855360 * t ^ 5 - 453024 * t ^ 6 + 184041 * t ^ 7
  have hpoly : P * P - 1073741824 * (1 + t) = t ^ 9 * Q := by
    dsimp only [P, Q]; ring
  have he30 : FPS.C (D.inv2 ^ 15) * FPS.C (D.inv2 ^ 15) * (1073741824 : FPS K) = 1 := by
    have h1 : (1073741824 : K) * (D.inv2 ^ 15 * D.inv2 ^ 15) = (2 * D.inv2) ^ 30 := by ring
    have h2 : (1073741824 : FPS K) = FPS.C 1073741824 := rfl
    rw [h2, ← FPS.C_mul, ← FPS.C_mul, mul_comm _ (1073741824 : K), h1, D.h2, one_pow, FPS.C_one]
  have hdiff : binomSqrt8 D t * binomSqrt8 D t - (1 + t) =
      t ^ 9 * (FPS.C (D.inv2 ^ 15) * FPS.C (D.inv2 ^ 15) * Q) := by
    change (FPS.C (D.inv2 ^ 15) * P) * (FPS.C (D.inv2 ^ 15) * P) - (1 + t) = _
    calc
      (FPS.C (D.inv2 ^ 15) * P) * (FPS.C (D.inv2 ^ 15) * P) - (1 + t)
        = FPS.C (D.inv2 ^ 15) * FPS.C (D.inv2 ^ 15) * (P * P) -
          (FPS.C (D.inv2 ^ 15) * FPS.C (D.inv2 ^ 15) * 1073741824) * (1 + t) := by rw [he30, one_mul]; ring
      _ = FPS.C (D.inv2 ^ 15) * FPS.C (D.inv2 ^ 15) * (P * P - 1073741824 * (1 + t)) := by ring
      _ = FPS.C (D.inv2 ^ 15) * FPS.C (D.inv2 ^ 15) * (t ^ 9 * Q) := by rw [hpoly]
      _ = t ^ 9 * (FPS.C (D.inv2 ^ 15) * FPS.C (D.inv2 ^ 15) * Q) := by ring
  intro α hα
  have hz := FPS.mul_pow_eqUpTo_zero ht 8 (q := FPS.C (D.inv2 ^ 15) * FPS.C (D.inv2 ^ 15) * Q) α hα
  rw [← hdiff, FPS.sub_coeff, FPS.zero_coeff] at hz
  exact sub_eq_zero.mp hz

/-- Explicit degree-8 geometric inverse `(1 - t)⁻¹ = 1 + t + … + t⁸`. -/
def geomInv8 (t : FPS K) : FPS K :=
  1 + t + t ^ 2 + t ^ 3 + t ^ 4 + t ^ 5 + t ^ 6 + t ^ 7 + t ^ 8

lemma geomInv8_mul {t : FPS K} (ht : t.coeff MI3.zero = 0) :
    FPS.EqUpTo 8 ((1 - t) * geomInv8 t) 1 := by
  have hdiff : (1 - t) * geomInv8 t - 1 = t ^ 9 * (-1) := by unfold geomInv8; ring
  intro α hα
  have hz := FPS.mul_pow_eqUpTo_zero ht 8 (q := -1) α hα
  rw [← hdiff, FPS.sub_coeff, FPS.zero_coeff] at hz
  exact sub_eq_zero.mp hz

lemma u0FPS_zero (D : RingData K) : (u0FPS D).coeff MI3.zero = 24 * D.inv5 * D.inv7 := by
  have h5 := D.h5
  simp [u0FPS, wrFPS, zrFPS, cosFPS, sinFPS, MI3.zero, FPS.C_mul_coeff, invFact8]
  linear_combination -6 * D.inv7 * h5

lemma u1FPS_zero (D : RingData K) : (u1FPS D).coeff MI3.zero = D.inv5 := by
  have h5 := D.h5; have h7 := D.h7
  simp [u1FPS, wiFPS, ziFPS, cosFPS, sinFPS, MI3.zero, FPS.C_mul_coeff, invFact8]
  linear_combination -3 * D.inv7 * h5 + D.inv5 * h7

lemma rho2FPS_zero (D : RingData K) : (rho2FPS D).coeff MI3.zero = 25 * D.inv7 ^ 2 := by
  have h5 := D.h5; have h7 := D.h7
  have h : (rho2FPS D).coeff MI3.zero =
      (u0FPS D).coeff MI3.zero * (u0FPS D).coeff MI3.zero +
      (u1FPS D).coeff MI3.zero * (u1FPS D).coeff MI3.zero := by
    have hmul0 (f g : FPS K) : (f * g).coeff MI3.zero = f.coeff MI3.zero * g.coeff MI3.zero :=
      FPS.constHom.map_mul f g
    unfold rho2FPS
    rw [FPS.add_coeff, hmul0, hmul0]
  rw [h, u0FPS_zero, u1FPS_zero]
  have h5sq : 25 * D.inv5 ^ 2 = 1 := by
    have : 25 * D.inv5 ^ 2 = (5 * D.inv5) ^ 2 := by ring
    rw [this, h5, one_pow]
  have h7sq : 49 * D.inv7 ^ 2 = 1 := by
    have : 49 * D.inv7 ^ 2 = (7 * D.inv7) ^ 2 := by ring
    rw [this, h7, one_pow]
  linear_combination (25 * D.inv7 ^ 2) * h5sq - D.inv5 ^ 2 * h7sq

/-- Radius series `ρ = (5/7) * √(1 + (49/25) ρ² - 1)` and its reciprocal `ρ⁻¹` in `FPS K`. -/
def rhoFPS (D : RingData K) : FPS K :=
  FPS.C (5 * D.inv7) * binomSqrt8 D (FPS.C (49 * D.inv5 ^ 2) * rho2FPS D - 1)

def invRhoFPS (D : RingData K) : FPS K :=
  FPS.C (7 * D.inv5) * geomInv8 (1 - FPS.C (7 * D.inv5) * rhoFPS D)

lemma rhoRel_zero (D : RingData K) :
    (FPS.C (49 * D.inv5 ^ 2) * rho2FPS D - 1).coeff MI3.zero = 0 := by
  have h5 := D.h5; have h7 := D.h7
  rw [FPS.sub_coeff, FPS.C_mul_coeff, rho2FPS_zero, FPS.one_coeff]
  simp only [↓reduceIte]
  have h5sq : 25 * D.inv5 ^ 2 = 1 := by
    have : 25 * D.inv5 ^ 2 = (5 * D.inv5) ^ 2 := by ring
    rw [this, h5, one_pow]
  have h7sq : 49 * D.inv7 ^ 2 = 1 := by
    have : 49 * D.inv7 ^ 2 = (7 * D.inv7) ^ 2 := by ring
    rw [this, h7, one_pow]
  calc
    49 * D.inv5 ^ 2 * (25 * D.inv7 ^ 2) - 1
      = (49 * D.inv7 ^ 2) * (25 * D.inv5 ^ 2) - 1 := by ring
    _ = 1 * 1 - 1 := by rw [h7sq, h5sq]
    _ = 0 := by ring

lemma rhoFPS_zero (D : RingData K) : (rhoFPS D).coeff MI3.zero = 5 * D.inv7 := by
  unfold rhoFPS
  rw [FPS.C_mul_coeff, binomSqrt8_const D (rhoRel_zero D), mul_one]

lemma rhoFPS_sq (D : RingData K) : FPS.EqUpTo 8 (rhoFPS D * rhoFPS D) (rho2FPS D) := by
  have hsq := binomSqrt8_sq D (rhoRel_zero D)
  have h5sq : 25 * D.inv5 ^ 2 = 1 := by
    have : 25 * D.inv5 ^ 2 = (5 * D.inv5) ^ 2 := by ring
    rw [this, D.h5, one_pow]
  have h7sq : 49 * D.inv7 ^ 2 = 1 := by
    have : 49 * D.inv7 ^ 2 = (7 * D.inv7) ^ 2 := by ring
    rw [this, D.h7, one_pow]
  have hlhs : rhoFPS D * rhoFPS D =
      FPS.C (25 * D.inv7 ^ 2) *
        (binomSqrt8 D (FPS.C (49 * D.inv5 ^ 2) * rho2FPS D - 1) *
         binomSqrt8 D (FPS.C (49 * D.inv5 ^ 2) * rho2FPS D - 1)) := by
    unfold rhoFPS
    have hc : FPS.C (5 * D.inv7) * FPS.C (5 * D.inv7) = FPS.C (25 * D.inv7 ^ 2) := by
      rw [← FPS.C_mul]; congr 1; ring
    calc
      FPS.C (5 * D.inv7) * binomSqrt8 D _ * (FPS.C (5 * D.inv7) * binomSqrt8 D _)
        = (FPS.C (5 * D.inv7) * FPS.C (5 * D.inv7)) * (binomSqrt8 D _ * binomSqrt8 D _) := by ring
      _ = _ := by rw [hc]
  have hrhs : FPS.C (25 * D.inv7 ^ 2) * (1 + (FPS.C (49 * D.inv5 ^ 2) * rho2FPS D - 1)) = rho2FPS D := by
    rw [add_sub_cancel, ← mul_assoc, ← FPS.C_mul]
    have h1 : (25 * D.inv7 ^ 2) * (49 * D.inv5 ^ 2) = 1 := by
      calc
        (25 * D.inv7 ^ 2) * (49 * D.inv5 ^ 2) = (25 * D.inv5 ^ 2) * (49 * D.inv7 ^ 2) := by ring
        _ = 1 * 1 := by rw [h5sq, h7sq]
        _ = 1 := one_mul 1
    rw [h1, FPS.C_one, one_mul]
  rw [hlhs]
  conv_rhs => rw [← hrhs]
  exact (FPS.EqUpTo.refl _).mul hsq

lemma invRhoFPS_mul (D : RingData K) : FPS.EqUpTo 8 (rhoFPS D * invRhoFPS D) 1 := by
  have ht0 : (1 - FPS.C (7 * D.inv5) * rhoFPS D).coeff MI3.zero = 0 := by
    rw [FPS.sub_coeff, FPS.one_coeff, FPS.C_mul_coeff, rhoFPS_zero]
    simp only [↓reduceIte]
    have h1 : 7 * D.inv5 * (5 * D.inv7) = (5 * D.inv5) * (7 * D.inv7) := by ring
    rw [h1, D.h5, D.h7]; ring
  have hg := geomInv8_mul ht0
  have heq : rhoFPS D * invRhoFPS D =
      (1 - (1 - FPS.C (7 * D.inv5) * rhoFPS D)) * geomInv8 (1 - FPS.C (7 * D.inv5) * rhoFPS D) := by
    unfold invRhoFPS; ring
  rw [heq]; exact hg

/-- First 7 coordinates of `coneTorus37Coord` in `FPS K`. -/
def f0FPS (D : RingData K) : Fin 7 → FPS K
  | 0 => FPS.C D.inv2 * (u0FPS D * u0FPS D - u1FPS D * u1FPS D) * invRhoFPS D
  | 1 => (u0FPS D * u1FPS D) * invRhoFPS D
  | 2 => FPS.C (D.s3 * D.inv2) * rhoFPS D
  | 3 => wrFPS D 1
  | 4 => wiFPS D 1
  | 5 => wrFPS D 2
  | 6 => wiFPS D 2

/-- Flat-metric second fundamental form slots `IINumFPS` on rows `r : Fin 4` (with `detG = 1, Γ = 0`). -/
def IINumFPS (D : RingData K) (r : Fin 4) (s : Fin 6) : FPS K :=
  FPS.C (slotMult3 s : K) * FPS.D (slotPair3 s).1 (FPS.D (slotPair3 s).2 (f0FPS D (pivRows4 r)))

def ANumFPS (D : RingData K) : Matrix (Fin 4) (Fin 4) (FPS K) :=
  Matrix.of fun a b => IINumFPS D a (pivCols4 b)

def FNumFPS (D : RingData K) : Matrix (Fin 4) (Fin 2) (FPS K) :=
  Matrix.of fun a c => IINumFPS D a (freeCols2 c)

def detAFPS (D : RingData K) : FPS K := (ANumFPS D).det
def adjAFPS (D : RingData K) : Matrix (Fin 4) (Fin 4) (FPS K) := (ANumFPS D).adjugate

def BNumFPS (D : RingData K) (s : Fin 6) (c : Fin 2) : FPS K :=
  match s with
  | 0 => -(∑ b : Fin 4, adjAFPS D 0 b * FNumFPS D b c)
  | 1 => -(∑ b : Fin 4, adjAFPS D 1 b * FNumFPS D b c)
  | 2 => if c = 0 then detAFPS D else 0
  | 3 => -(∑ b : Fin 4, adjAFPS D 2 b * FNumFPS D b c)
  | 4 => if c = 1 then detAFPS D else 0
  | 5 => -(∑ b : Fin 4, adjAFPS D 3 b * FNumFPS D b c)

def PcoefFPS (D : RingData K) (k i : Fin 3) (c : Fin 2) : FPS K :=
  detAFPS D * BNumFPS D (symId3 i k) c

def QcoefFPS (D : RingData K) (k : Fin 3) (c : Fin 2) : FPS K :=
  ∑ i : Fin 3, (detAFPS D * FPS.D i (BNumFPS D (symId3 i k) c) -
    FPS.D i (detAFPS D) * BNumFPS D (symId3 i k) c)

/-- Scalar entry of `MNum37` at `x = 0` computed from `PcoefFPS, QcoefFPS`. -/
def MEntryVal (D : RingData K) (row : MI3 × Fin 3) (col : MI3 × Fin 2) : K :=
  let α := row.1; let k := row.2; let β := col.1; let c := col.2
  (if MI3.le β α then
      (MI3.choose α β : K) * ((MI3.sub α β).fact : K) * (QcoefFPS D k c).coeff (MI3.sub α β)
    else 0) +
  ∑ i : Fin 3,
    let b_i := match i with | 0 => β.1 | 1 => β.2.1 | 2 => β.2.2
    let β' := MI3.sub β (MI3.unit i)
    if 0 < b_i ∧ MI3.le β' α then
      (MI3.choose α β' : K) * ((MI3.sub α β').fact : K) * (PcoefFPS D k i c).coeff (MI3.sub α β')
    else 0

/-- Scalar `168 × 168` matrix `QNumVal D` matching `QNum37` at `x = 0`. -/
def QNumVal (D : RingData K) : Matrix (Fin 168) (Fin 168) K :=
  Matrix.of fun i j =>
    if hi : i.val < 165 then MEntryVal D (keptRow ⟨i.val, hi⟩) (colOf j)
    else if j = freeColIdx ⟨i.val - 165, by omega⟩ then 1 else 0

def detAVal (D : RingData K) : K := (detAFPS D).coeff MI3.zero

def symMatBVal (D : RingData K) (c : Fin 2) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => (BNumFPS D (symId3 i j) c).coeff MI3.zero

def discSymbolVal (D : RingData K) : K :=
  (symMatBVal D 0 + (2 : K) • symMatBVal D 1).det * cubicDisc (symMatBVal D 0) (symMatBVal D 1)

end Pipeline

-- Functoriality of the entire pipeline under `RingDataHom`!
section Functoriality

variable {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂]
variable {D₁ : RingData K₁} {D₂ : RingData K₂} (h : RingDataHom D₁ D₂)

private lemma map_invFact8 (k : ℕ) : h.toRingHom (invFact8 D₁ k) = invFact8 D₂ k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
    simp [invFact8, h.map_inv2, h.map_inv3, h.map_inv5, h.map_inv7]
  | k + 9 => simp [invFact8]

private lemma map_cosFPS (i : Fin 3) : FPS.map h.toRingHom (cosFPS D₁ i) = cosFPS D₂ i := by
  ext α; fin_cases i <;> simp only [FPS.map_coeff, cosFPS] <;> split_ifs <;> simp [map_invFact8]

private lemma map_sinFPS (i : Fin 3) : FPS.map h.toRingHom (sinFPS D₁ i) = sinFPS D₂ i := by
  ext α; fin_cases i <;> simp only [FPS.map_coeff, sinFPS] <;> split_ifs <;> simp [map_invFact8]

private lemma map_zrFPS (i : Fin 3) : FPS.map h.toRingHom (zrFPS D₁ i) = zrFPS D₂ i := by
  fin_cases i <;> simp [zrFPS, map_cosFPS, map_sinFPS, FPS.map_C, h.map_inv5, map_ofNat]

private lemma map_ziFPS (i : Fin 3) : FPS.map h.toRingHom (ziFPS D₁ i) = ziFPS D₂ i := by
  fin_cases i <;> simp [ziFPS, map_cosFPS, map_sinFPS, FPS.map_C, h.map_inv5, map_ofNat]

private lemma map_wrFPS (i : Fin 3) : FPS.map h.toRingHom (wrFPS D₁ i) = wrFPS D₂ i := by
  fin_cases i <;> simp [wrFPS, map_zrFPS, FPS.map_C, h.map_inv7, map_ofNat]

private lemma map_wiFPS (i : Fin 3) : FPS.map h.toRingHom (wiFPS D₁ i) = wiFPS D₂ i := by
  fin_cases i <;> simp [wiFPS, map_ziFPS, FPS.map_C, h.map_inv7, map_ofNat]

private lemma map_binomSqrt8 (t : FPS K₁) :
    FPS.map h.toRingHom (binomSqrt8 D₁ t) = binomSqrt8 D₂ (FPS.map h.toRingHom t) := by
  simp [binomSqrt8, FPS.map_C, h.map_inv2, map_ofNat]

private lemma map_geomInv8 (t : FPS K₁) :
    FPS.map h.toRingHom (geomInv8 t) = geomInv8 (FPS.map h.toRingHom t) := by
  simp [geomInv8]

private lemma map_f0FPS (r : Fin 7) : FPS.map h.toRingHom (f0FPS D₁ r) = f0FPS D₂ r := by
  have hu0 : FPS.map h.toRingHom (u0FPS D₁) = u0FPS D₂ := map_wrFPS h 0
  have hu1 : FPS.map h.toRingHom (u1FPS D₁) = u1FPS D₂ := map_wiFPS h 0
  have hrho2 : FPS.map h.toRingHom (rho2FPS D₁) = rho2FPS D₂ := by
    simp [rho2FPS, hu0, hu1]
  have hrho : FPS.map h.toRingHom (rhoFPS D₁) = rhoFPS D₂ := by
    simp [rhoFPS, FPS.map_C, map_binomSqrt8, hrho2, h.map_inv5, h.map_inv7, map_ofNat]
  have hinv : FPS.map h.toRingHom (invRhoFPS D₁) = invRhoFPS D₂ := by
    simp [invRhoFPS, FPS.map_C, map_geomInv8, hrho, h.map_inv5, map_ofNat]
  fin_cases r <;>
    simp [f0FPS, hu0, hu1, hrho, hinv, map_wrFPS, map_wiFPS, FPS.map_C, h.map_inv2, h.map_s3]

private lemma map_IINumFPS (r : Fin 4) (s : Fin 6) :
    FPS.map h.toRingHom (IINumFPS D₁ r s) = IINumFPS D₂ r s := by
  simp [IINumFPS, FPS.map_C, FPS.D_map, map_f0FPS]

private lemma map_ANumFPS : (FPS.map h.toRingHom).mapMatrix (ANumFPS D₁) = ANumFPS D₂ := by
  apply Matrix.ext; intro a b; exact map_IINumFPS h a (pivCols4 b)

private lemma map_FNumFPS (a : Fin 4) (c : Fin 2) :
    FPS.map h.toRingHom (FNumFPS D₁ a c) = FNumFPS D₂ a c :=
  map_IINumFPS h a (freeCols2 c)

private lemma map_detAFPS : FPS.map h.toRingHom (detAFPS D₁) = detAFPS D₂ := by
  unfold detAFPS
  rw [RingHom.map_det (FPS.map h.toRingHom), map_ANumFPS]

private lemma map_adjAFPS : (FPS.map h.toRingHom).mapMatrix (adjAFPS D₁) = adjAFPS D₂ := by
  unfold adjAFPS
  rw [RingHom.map_adjugate (FPS.map h.toRingHom), map_ANumFPS]

private lemma map_BNumFPS (s : Fin 6) (c : Fin 2) :
    FPS.map h.toRingHom (BNumFPS D₁ s c) = BNumFPS D₂ s c := by
  have hadj (a b : Fin 4) : FPS.map h.toRingHom (adjAFPS D₁ a b) = adjAFPS D₂ a b :=
    congrFun (congrFun (map_adjAFPS h) a) b
  have hF (b : Fin 4) (c' : Fin 2) : FPS.map h.toRingHom (FNumFPS D₁ b c') = FNumFPS D₂ b c' :=
    map_FNumFPS h b c'
  fin_cases s <;> fin_cases c <;>
    simp [BNumFPS, hadj, hF, map_detAFPS]

private lemma map_PcoefFPS (k i : Fin 3) (c : Fin 2) :
    FPS.map h.toRingHom (PcoefFPS D₁ k i c) = PcoefFPS D₂ k i c := by
  simp [PcoefFPS, map_detAFPS, map_BNumFPS]

private lemma map_QcoefFPS (k : Fin 3) (c : Fin 2) :
    FPS.map h.toRingHom (QcoefFPS D₁ k c) = QcoefFPS D₂ k c := by
  simp [QcoefFPS, map_detAFPS, map_BNumFPS, FPS.D_map]

lemma map_detAVal : h.toRingHom (detAVal D₁) = detAVal D₂ := by
  have := congrArg (fun f => f.coeff MI3.zero) (map_detAFPS h)
  simpa [detAVal] using this

lemma map_discSymbolVal : h.toRingHom (discSymbolVal D₁) = discSymbolVal D₂ := by
  have hB (c : Fin 2) : h.toRingHom.mapMatrix (symMatBVal D₁ c) = symMatBVal D₂ c := by
    ext i j
    have := congrArg (fun f => f.coeff MI3.zero) (map_BNumFPS h (symId3 i j) c)
    simpa [symMatBVal] using this
  have hB2 : h.toRingHom.mapMatrix (symMatBVal D₁ 0 + (2 : K₁) • symMatBVal D₁ 1) =
      symMatBVal D₂ 0 + (2 : K₂) • symMatBVal D₂ 1 := by
    ext i j
    have h0 := congrFun (congrFun (hB 0) i) j
    have h1 := congrFun (congrFun (hB 1) i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, map_add, map_mul, map_ofNat] at h0 h1 ⊢
    rw [h0, h1]
  unfold discSymbolVal cubicDisc
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
  rw [RingHom.map_det h.toRingHom, hB2]
  have h10 : h.toRingHom (symMatBVal D₁ 0).det = (symMatBVal D₂ 0).det := by
    rw [RingHom.map_det h.toRingHom, hB 0]
  have h01 : h.toRingHom (symMatBVal D₁ 1).det = (symMatBVal D₂ 1).det := by
    rw [RingHom.map_det h.toRingHom, hB 1]
  have h11 : h.toRingHom (symMatBVal D₁ 0 + symMatBVal D₁ 1).det =
      (symMatBVal D₂ 0 + symMatBVal D₂ 1).det := by
    rw [RingHom.map_det h.toRingHom, map_add, hB 0, hB 1]
  have h1m : h.toRingHom (symMatBVal D₁ 0 - symMatBVal D₁ 1).det =
      (symMatBVal D₂ 0 - symMatBVal D₂ 1).det := by
    rw [RingHom.map_det h.toRingHom, map_sub, hB 0, hB 1]
  rw [h10, h01, h11, h1m]

lemma map_QNumVal_det : h.toRingHom (QNumVal D₁).det = (QNumVal D₂).det := by
  rw [RingHom.map_det h.toRingHom]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, QNumVal, Matrix.of_apply]
  split_ifs with hi hfree
  · unfold MEntryVal
    simp only [map_add, map_sum]
    congr 1
    · split_ifs
      · simp only [map_mul, map_natCast]
        have hq := congrArg (fun f : FPS K₂ => f.coeff (MI3.sub (keptRow ⟨i.val, hi⟩).1 (colOf j).1))
          (map_QcoefFPS h (keptRow ⟨i.val, hi⟩).2 (colOf j).2)
        simp only [FPS.map_coeff] at hq
        rw [hq]
      · simp
    · refine Finset.sum_congr rfl fun dir _ => ?_
      split_ifs
      · simp only [map_mul, map_natCast]
        have hp := congrArg (fun f : FPS K₂ => f.coeff (MI3.sub (keptRow ⟨i.val, hi⟩).1 (MI3.sub (colOf j).1 (MI3.unit dir))))
          (map_PcoefFPS h (keptRow ⟨i.val, hi⟩).2 dir (colOf j).2)
        simp only [FPS.map_coeff] at hp
        rw [hp]
      · simp
  · exact map_one _
  · exact map_zero _

end Functoriality

-- ============================================================================
-- Section 4: Base-`65536` Packing Infrastructure & Pure-Kernel `ZMod 11` Proof
-- ============================================================================

lemma sum_base_lt (j : ℕ) (c : ℕ → ℕ) (hc : ∀ k < j, c k < B16) :
    ∑ k ∈ Finset.range j, c k * B16 ^ k < B16 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hlt := ih fun k hk => hc k (Nat.lt_succ_of_lt hk)
    have hcj : c j ≤ B16 - 1 := Nat.le_sub_one_of_lt (hc j (Nat.lt_succ_self j))
    have hB : 0 < B16 := by decide
    have hstep : c j * B16 ^ j ≤ (B16 - 1) * B16 ^ j := Nat.mul_le_mul_right _ hcj
    have hexp : B16 ^ (j + 1) = B16 ^ j + (B16 - 1) * B16 ^ j := by
      rw [pow_succ]; unfold B16; ring
    omega

lemma sum_pow_div_mod {n : ℕ} (c : ℕ → ℕ) (hc : ∀ k < n, c k < B16) {j : ℕ} (hj : j < n) :
    ((∑ k ∈ Finset.range n, c k * B16 ^ k) / B16 ^ j) % B16 = c j := by
  have hBpos : 0 < B16 ^ j := pow_pos (by decide) j
  have hsplit :
      (∑ k ∈ Finset.range n, c k * B16 ^ k) =
        (∑ k ∈ Finset.range j, c k * B16 ^ k) +
        (c j + B16 * ∑ m ∈ Finset.range (n - (j + 1)), c (j + 1 + m) * B16 ^ m) * B16 ^ j := by
    have hn : n = (j + 1) + (n - (j + 1)) := by omega
    conv_lhs => rw [hn, Finset.sum_range_add, Finset.sum_range_succ]
    rw [add_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    rw [add_assoc]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pow_add, pow_succ]; ring
  rw [hsplit, Nat.add_mul_div_right _ _ hBpos]
  have hlow : (∑ k ∈ Finset.range j, c k * B16 ^ k) / B16 ^ j = 0 :=
    Nat.div_eq_of_lt (sum_base_lt j c fun k hk => hc k (hk.trans hj))
  rw [hlow, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc j hj)]

lemma sum_base_unique {n : ℕ} (a b : ℕ → ℕ)
    (ha : ∀ k < n, a k < B16) (hb : ∀ k < n, b k < B16)
    (heq : ∑ k ∈ Finset.range n, a k * B16 ^ k = ∑ k ∈ Finset.range n, b k * B16 ^ k) :
    ∀ k < n, a k = b k := by
  intro k hk
  have h1 := congrArg (fun x => (x / B16 ^ k) % B16) heq
  rwa [sum_pow_div_mod a ha hk, sum_pow_div_mod b hb hk] at h1

-- Depth-8 binary-split computable evaluators (pure structural recursion on `fuel`!)
def checkBaseB (limit : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, 0, x => x == 0
  | _, 1, x => x < limit
  | 0, _, _ => false
  | fuel + 1, n + 2, x =>
    let h := (n + 2) / 2
    let m := B16 ^ h
    checkBaseB limit fuel h (x % m) && checkBaseB limit fuel (n + 2 - h) (x / m)

def allRange (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | _, lo, 1 => f lo
  | 0, _, _ => false
  | fuel + 1, lo, n + 2 =>
    let h := (n + 2) / 2
    allRange f fuel lo h && allRange f fuel (lo + h) (n + 2 - h)

def sumRange (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 0
  | _, lo, 1 => f lo
  | 0, _, _ => 0
  | fuel + 1, lo, n + 2 =>
    let h := (n + 2) / 2
    sumRange f fuel lo h + sumRange f fuel (lo + h) (n + 2 - h)

lemma allRange_spec (f : ℕ → Bool) :
    ∀ fuel lo n, allRange f fuel lo n = true → ∀ k < n, f (lo + k) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo n h k hk
    match n with
    | 0 => omega
    | 1 =>
      have hk0 : k = 0 := by omega
      subst hk0
      simpa [allRange] using h
    | n + 2 => simp [allRange] at h
  | succ fuel ih =>
    intro lo n h k hk
    match n with
    | 0 => omega
    | 1 =>
      have hk0 : k = 0 := by omega
      subst hk0
      simpa [allRange] using h
    | n + 2 =>
      simp only [allRange, Bool.and_eq_true] at h
      set m := (n + 2) / 2
      by_cases hkm : k < m
      · exact ih lo m h.1 k hkm
      · have h2 := ih (lo + m) (n + 2 - m) h.2 (k - m) (by omega)
        have heq : lo + m + (k - m) = lo + k := by omega
        rwa [heq] at h2

lemma allRange_spec0 (f : ℕ → Bool) (fuel n : ℕ) (h : allRange f fuel 0 n = true) :
    ∀ k < n, f k = true := fun k hk => by simpa using allRange_spec f fuel 0 n h k hk

lemma sumRange_spec (f : ℕ → ℕ) :
    ∀ fuel lo n, n ≤ 2 ^ fuel → sumRange f fuel lo n = ∑ k ∈ Finset.range n, f (lo + k) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo n hn
    match n with
    | 0 => simp [sumRange]
    | 1 => simp [sumRange]
    | n + 2 => simp at hn
  | succ fuel ih =>
    intro lo n hn
    match n with
    | 0 => simp [sumRange]
    | 1 => simp [sumRange]
    | n + 2 =>
      simp only [sumRange]
      set m := (n + 2) / 2
      have hm1 : m ≤ 2 ^ fuel := by rw [pow_succ] at hn; omega
      have hm2 : n + 2 - m ≤ 2 ^ fuel := by rw [pow_succ] at hn; omega
      rw [ih lo m hm1, ih (lo + m) (n + 2 - m) hm2]
      have hsplit : n + 2 = m + (n + 2 - m) := by omega
      conv_rhs => rw [hsplit, Finset.sum_range_add]
      congr 1; refine Finset.sum_congr rfl fun k _ => by rw [Nat.add_assoc]

lemma checkBaseB_spec {limit : ℕ} (hlim : limit ≤ B16) :
    ∀ fuel n x, checkBaseB limit fuel n x = true →
      (∀ k < n, (x / B16 ^ k) % B16 < limit) ∧
      x = ∑ k ∈ Finset.range n, ((x / B16 ^ k) % B16) * B16 ^ k := by
  intro fuel
  induction fuel with
  | zero =>
    intro n x h
    match n with
    | 0 =>
      simp only [checkBaseB, beq_iff_eq] at h
      exact ⟨fun _ hk => by omega, by simp [h]⟩
    | 1 =>
      simp only [checkBaseB, decide_eq_true_eq] at h
      refine ⟨fun k hk => ?_, ?_⟩
      · have : k = 0 := by omega
        subst this; simpa [Nat.mod_eq_of_lt (h.trans_le hlim)] using h
      · simp [Nat.mod_eq_of_lt (h.trans_le hlim)]
    | n + 2 => simp [checkBaseB] at h
  | succ fuel ih =>
    intro n x h
    match n with
    | 0 =>
      simp only [checkBaseB, beq_iff_eq] at h
      exact ⟨fun _ hk => by omega, by simp [h]⟩
    | 1 =>
      simp only [checkBaseB, decide_eq_true_eq] at h
      refine ⟨fun k hk => ?_, ?_⟩
      · have : k = 0 := by omega
        subst this; simpa [Nat.mod_eq_of_lt (h.trans_le hlim)] using h
      · simp [Nat.mod_eq_of_lt (h.trans_le hlim)]
    | n + 2 =>
      simp only [checkBaseB, Bool.and_eq_true] at h
      set m := (n + 2) / 2
      obtain ⟨hlo_lt, hlo_eq⟩ := ih m (x % B16 ^ m) h.1
      obtain ⟨hhi_lt, hhi_eq⟩ := ih (n + 2 - m) (x / B16 ^ m) h.2
      have hx_eq : x = (x % B16 ^ m) + (x / B16 ^ m) * B16 ^ m := by
        have := Nat.div_add_mod x (B16 ^ m); linarith
      have hx_sum : x = ∑ k ∈ Finset.range (n + 2),
          (if k < m then ((x % B16 ^ m) / B16 ^ k) % B16
           else ((x / B16 ^ m) / B16 ^ (k - m)) % B16) * B16 ^ k := by
        have hn : n + 2 = m + (n + 2 - m) := by omega
        conv_rhs => rw [hn, Finset.sum_range_add]
        have h1 : (∑ k ∈ Finset.range m,
            (if k < m then ((x % B16 ^ m) / B16 ^ k) % B16
             else ((x / B16 ^ m) / B16 ^ (k - m)) % B16) * B16 ^ k) = x % B16 ^ m := by
          conv_rhs => rw [hlo_eq]
          refine Finset.sum_congr rfl fun k hk => ?_
          simp [Finset.mem_range.mp hk]
        have h2 : (∑ k ∈ Finset.range (n + 2 - m),
            (if m + k < m then ((x % B16 ^ m) / B16 ^ (m + k)) % B16
             else ((x / B16 ^ m) / B16 ^ (m + k - m)) % B16) * B16 ^ (m + k)) =
            (x / B16 ^ m) * B16 ^ m := by
          conv_rhs => rw [hhi_eq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hnot : ¬ (m + k < m) := by omega
          simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left, pow_add]; ring
        rw [h1, h2]; exact hx_eq
      set d : ℕ → ℕ := fun k =>
        if k < m then ((x % B16 ^ m) / B16 ^ k) % B16
        else ((x / B16 ^ m) / B16 ^ (k - m)) % B16
      have hd_lt : ∀ k < n + 2, d k < limit := by
        intro k hk
        dsimp only [d]
        split_ifs with hkm
        · exact hlo_lt k hkm
        · exact hhi_lt (k - m) (by omega)
      have hd_eq : ∀ k < n + 2, (x / B16 ^ k) % B16 = d k := fun k hk => by
        conv_lhs => rw [hx_sum]
        exact sum_pow_div_mod d (fun j hj => (hd_lt j hj).trans_le hlim) hk
      refine ⟨fun k hk => by rw [hd_eq k hk]; exact hd_lt k hk, ?_⟩
      conv_lhs => rw [hx_sum]
      exact Finset.sum_congr rfl fun k hk => by rw [hd_eq k (Finset.mem_range.mp hk)]

-- ============================================================================
-- 2D-Slice Packing (`M = 17` for deg 8, `M = 13` for deg 6 and deg 5)
-- ============================================================================

/-- Extract digit `(a, b, c)` from a 2D-slice packed series `S : ℕ → ℕ`. -/
def decS (M : ℕ) (S : ℕ → ℕ) (a b c : ℕ) : ℕ :=
  (S a / B16 ^ (b + M * c)) % B16

/-- Convert a 2D-slice packed series `S` (degree `≤ d`, stride `M`) into `FPS (ZMod 11)`. -/
def toFPS11 (d M : ℕ) (S : ℕ → ℕ) : FPS (ZMod 11) :=
  ⟨fun α => if α.deg ≤ d then (decS M S α.1 α.2.1 α.2.2 : ZMod 11) else 0⟩

/-- Reconstruct a slice integer from its `(b, c)` digits (`b + c ≤ rem`). -/
def packSliceVal (rem M : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  ∑ b ∈ Finset.range (rem + 1), ∑ c ∈ Finset.range (rem + 1 - b), f b c * B16 ^ (b + M * c)

/-- Computable validity check for one 2D slice `s` (`b + c ≤ rem`, every digit `< 11`, no stray bits). -/
def checkSliceValidAux (rem M s : ℕ) : Bool :=
  let okDigits := allRange (fun b =>
    allRange (fun c => (s / B16 ^ (b + M * c)) % B16 < 11) 4 0 (rem + 1 - b)) 4 0 (rem + 1)
  let recon := sumRange (fun b =>
    sumRange (fun c => ((s / B16 ^ (b + M * c)) % B16) * B16 ^ (b + M * c)) 4 0 (rem + 1 - b)) 4 0 (rem + 1)
  okDigits && (recon == s)

/-- Strict wrapper forcing WHNF of `s` once before the `(b, c)` loop in kernel `decide`. -/
def checkSliceValid (rem M s : ℕ) : Bool :=
  match s with
  | 0 => checkSliceValidAux rem M 0
  | s' + 1 => checkSliceValidAux rem M (s' + 1)

lemma checkSliceValid_eq (rem M s : ℕ) : checkSliceValid rem M s = checkSliceValidAux rem M s := by
  cases s <;> rfl

def checkSeriesValid (d M : ℕ) (S : ℕ → ℕ) : Bool :=
  allRange (fun a => checkSliceValid (d - a) M (S a)) 4 0 (d + 1)

lemma checkSeriesValid_spec {d M : ℕ} (hd : d ≤ 8) (S : ℕ → ℕ) (h : checkSeriesValid d M S = true) :
    (∀ a b c, a + b + c ≤ d → decS M S a b c < 11) ∧
    (∀ a ≤ d, S a = packSliceVal (d - a) M (fun b c => decS M S a b c)) := by
  have hall := allRange_spec0 _ 4 (d + 1) h
  constructor
  · intro a b c habc
    have ha := hall a (by omega)
    rw [checkSliceValid_eq] at ha
    simp only [checkSliceValidAux, Bool.and_eq_true] at ha
    have hb := allRange_spec0 _ 4 (d - a + 1) ha.1 b (by omega)
    have hc := allRange_spec0 _ 4 (d - a + 1 - b) hb c (by omega)
    simpa [decS] using hc
  · intro a ha
    have h1 := hall a (by omega)
    rw [checkSliceValid_eq] at h1
    simp only [checkSliceValidAux, Bool.and_eq_true, beq_iff_eq] at h1
    rw [← h1.2]
    unfold packSliceVal
    rw [sumRange_spec _ 4 0 (d - a + 1) (by omega)]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hblt : b < d - a + 1 := Finset.mem_range.mp hb
    rw [zero_add, sumRange_spec _ 4 0 (d - a + 1 - b) (by omega)]
    refine Finset.sum_congr rfl fun c _ => by simp [decS]

/-- Slice convolution `∑_{k ≤ a} S k * T (a - k)`. -/
def mulSl (S T : ℕ → ℕ) (a : ℕ) : ℕ :=
  sumRange (fun k => S k * T (a - k)) 4 0 (a + 1)

lemma mulSl_eq (S T : ℕ → ℕ) {a : ℕ} (ha : a ≤ 8) :
    mulSl S T a = ∑ p ∈ Finset.antidiagonal a, S p.1 * T p.2 := by
  unfold mulSl
  rw [sumRange_spec _ 4 0 (a + 1) (by omega),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => S x * T y)]
  refine Finset.sum_congr rfl fun k _ => by simp

/-- Core 2D-slice product expansion: for valid `(dS, M)` and `(dT, M)` series with `dS + dT < M`
and `dS ≤ 8, dT ≤ 8`, the product `∑_{a₁+a₂=a} S a₁ * T a₂` is a base-`B16` polynomial whose
`(b + M * c)`-th coefficient (for `b + c ≤ d`) is the exact Cauchy convolution! -/
lemma mulSl_as_baseB {dS dT M : ℕ} (hdS : dS ≤ 8) (hdT : dT ≤ 8) (hM : dS + dT < M)
    {S T : ℕ → ℕ}
    (hS : checkSeriesValid dS M S = true) (hT : checkSeriesValid dT M T = true)
    {a : ℕ} (haS : a ≤ dS) (haT : a ≤ dT) :
    ∃ coef : ℕ → ℕ,
      (∀ s, coef s ≤ (dS + 1) * (dS + 2) * (dS + 3) / 6 * 100) ∧
      mulSl S T a = ∑ s ∈ Finset.range (M * (dS + dT + 1)), coef s * B16 ^ s ∧
      ∀ b c, b ≤ dS → c ≤ dS → a + b + c ≤ dS → a + b + c ≤ dT →
        coef (b + M * c) =
          ∑ p₀ ∈ Finset.antidiagonal a,
          ∑ p₁ ∈ Finset.antidiagonal b,
          ∑ p₂ ∈ Finset.antidiagonal c,
            decS M S p₀.1 p₁.1 p₂.1 * decS M T p₀.2 p₁.2 p₂.2 := by
  obtain ⟨hS_lt, hS_eq⟩ := checkSeriesValid_spec hdS S hS
  obtain ⟨hT_lt, hT_eq⟩ := checkSeriesValid_spec hdT T hT
  -- Index set `I` of all 6-tuples `(a₁, b₁, c₁, b₂, c₂)` with `a₁ ≤ a`, `b₁+c₁ ≤ dS-a₁`, `b₂+c₂ ≤ dT-(a-a₁)`
  let boxS (a₁ : ℕ) := (Finset.range (dS - a₁ + 1)).sigma fun b₁ => Finset.range (dS - a₁ + 1 - b₁)
  let boxT (a₂ : ℕ) := (Finset.range (dT - a₂ + 1)).sigma fun b₂ => Finset.range (dT - a₂ + 1 - b₂)
  let idxSet := (Finset.antidiagonal a).sigma fun p₀ => (boxS p₀.1) ×ˢ (boxT p₀.2)
  let slotOf (x : (Σ _p₀ : ℕ × ℕ, (Σ _ : ℕ, ℕ) × (Σ _ : ℕ, ℕ))) : ℕ :=
    (x.2.1.1 + x.2.2.1) + M * (x.2.1.2 + x.2.2.2)
  let valOf (x : (Σ _p₀ : ℕ × ℕ, (Σ _ : ℕ, ℕ) × (Σ _ : ℕ, ℕ))) : ℕ :=
    decS M S x.1.1 x.2.1.1 x.2.1.2 * decS M T x.1.2 x.2.2.1 x.2.2.2
  let coef (s : ℕ) : ℕ := ∑ x ∈ idxSet.filter (fun x => slotOf x = s), valOf x
  have hslot_lt : ∀ x ∈ idxSet, slotOf x < M * (dS + dT + 1) := by
    intro x hx
    simp only [idxSet, boxS, boxT, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      Finset.mem_range] at hx
    rcases hx with ⟨h0, ⟨hb1, hc1⟩, ⟨hb2, hc2⟩⟩
    dsimp only [slotOf]
    have h1 : x.2.1.1 + x.2.2.1 < M := by omega
    have h2 : x.2.1.2 + x.2.2.2 ≤ dS + dT := by omega
    calc
      x.2.1.1 + x.2.2.1 + M * (x.2.1.2 + x.2.2.2)
        < M + M * (dS + dT) := by
          have := Nat.mul_le_mul_left M h2; omega
      _ = M * (dS + dT + 1) := by ring
  refine ⟨coef, ?_, ?_, ?_⟩
  · -- Bound `coef s` by counting distinct `(a₁, b₁, c₁)` with `a₁ + b₁ + c₁ ≤ dS`
    intro s
    have hcard : (idxSet.filter (fun x => slotOf x = s)).card ≤ (dS + 1) * (dS + 2) * (dS + 3) / 6 := by
      -- Map `x ↦ (x.1.1, x.2.1.1, x.2.1.2) ∈ leMI3List dS`; injective for fixed `slotOf x = s`!
      let proj (x : Σ _p₀ : ℕ × ℕ, (Σ _ : ℕ, ℕ) × (Σ _ : ℕ, ℕ)) : MI3 := (x.1.1, x.2.1.1, x.2.1.2)
      have hinj : Set.InjOn proj (idxSet.filter (fun x => slotOf x = s) : Set _) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_filter, idxSet, boxS, boxT, Finset.mem_sigma,
          Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_range] at hx hy
        have h1 : x.1.1 = y.1.1 := (Prod.mk.inj hxy).1
        have h2 : x.2.1.1 = y.2.1.1 := (Prod.mk.inj (Prod.mk.inj hxy).2).1
        have h3 : x.2.1.2 = y.2.1.2 := (Prod.mk.inj (Prod.mk.inj hxy).2).2
        have ha2 : x.1.2 = y.1.2 := by omega
        have hslot : slotOf x = slotOf y := hx.2.trans hy.2.symm
        dsimp only [slotOf] at hslot
        have hbx : x.2.1.1 + x.2.2.1 < M := by omega
        have hby : y.2.1.1 + y.2.2.1 < M := by omega
        have hMpos : 0 < M := by omega
        have hdiv : x.2.1.2 + x.2.2.2 = y.2.1.2 + y.2.2.2 := by
          have hx' := congrArg (· / M) hslot
          rw [Nat.add_mul_div_left _ _ hMpos, Nat.add_mul_div_left _ _ hMpos,
            Nat.div_eq_of_lt hbx, Nat.div_eq_of_lt hby, zero_add, zero_add] at hx'
          exact hx'
        have hmod : x.2.1.1 + x.2.2.1 = y.2.1.1 + y.2.2.1 := by
          have hx' := congrArg (· % M) hslot
          rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hbx, Nat.mod_eq_of_lt hby] at hx'
          exact hx'
        have hb2 : x.2.2.1 = y.2.2.1 := by omega
        have hc2 : x.2.2.2 = y.2.2.2 := by omega
        rcases x with ⟨⟨xa1, xa2⟩, ⟨⟨xb1, xc1⟩, ⟨xb2, xc2⟩⟩⟩
        rcases y with ⟨⟨ya1, ya2⟩, ⟨⟨yb1, yc1⟩, ⟨yb2, yc2⟩⟩⟩
        dsimp only at h1 h2 h3 ha2 hb2 hc2
        subst h1 h2 h3 ha2 hb2 hc2; rfl
      have himg : (idxSet.filter (fun x => slotOf x = s)).image proj ⊆ (leMI3List dS).toFinset := by
        intro α hα
        rw [Finset.mem_image] at hα
        rcases hα with ⟨x, hx, rfl⟩
        simp only [Finset.mem_filter, idxSet, boxS, boxT, Finset.mem_sigma,
          Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_range] at hx
        rw [List.mem_toFinset]
        simp only [leMI3List, List.mem_flatMap, List.mem_range, homMI3List, List.mem_map]
        refine ⟨x.1.1 + x.2.1.1 + x.2.1.2, by omega, x.1.1, by omega, x.2.1.1, by omega, ?_⟩
        exact Prod.ext rfl (Prod.ext rfl (by dsimp only [proj]; omega))
      have hle1 : (idxSet.filter (fun x => slotOf x = s)).card ≤ ((leMI3List dS).toFinset).card := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card himg
      have hlen : (leMI3List dS).length = (dS + 1) * (dS + 2) * (dS + 3) / 6 := by
        interval_cases dS <;> (simp only [leMI3List, List.length_flatMap, homMI3List_length]; decide)
      exact hle1.trans ((List.toFinset_card_le _).trans (le_of_eq hlen))
    have hval : ∀ x ∈ idxSet.filter (fun x => slotOf x = s), valOf x ≤ 100 := by
      intro x hx
      simp only [Finset.mem_filter, idxSet, boxS, boxT, Finset.mem_sigma,
        Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_range] at hx
      have h1 : decS M S x.1.1 x.2.1.1 x.2.1.2 ≤ 10 :=
        Nat.le_of_lt_succ (hS_lt x.1.1 x.2.1.1 x.2.1.2 (by omega))
      have h2 : decS M T x.1.2 x.2.2.1 x.2.2.2 ≤ 10 :=
        Nat.le_of_lt_succ (hT_lt x.1.2 x.2.2.1 x.2.2.2 (by omega))
      exact Nat.mul_le_mul h1 h2
    calc
      coef s ≤ ∑ _x ∈ idxSet.filter (fun x => slotOf x = s), 100 := Finset.sum_le_sum hval
      _ = (idxSet.filter (fun x => slotOf x = s)).card * 100 := by simp
      _ ≤ (dS + 1) * (dS + 2) * (dS + 3) / 6 * 100 := Nat.mul_le_mul_right 100 hcard
  · -- Expand `mulSl S T a` into `∑ s, coef s * B16^s`
    rw [mulSl_eq S T (haS.trans hdS)]
    have hexp :
        (∑ p₀ ∈ Finset.antidiagonal a, S p₀.1 * T p₀.2) =
          ∑ x ∈ idxSet, valOf x * B16 ^ (slotOf x) := by
      dsimp only [idxSet]
      conv_rhs => rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun p₀ hp₀ => ?_
      have hp0 := Finset.mem_antidiagonal.mp hp₀
      rw [hS_eq p₀.1 (by omega), hT_eq p₀.2 (by omega)]
      unfold packSliceVal
      dsimp only
      rw [← Finset.sum_sigma (s := Finset.range (dS - p₀.1 + 1)) (t := fun b => Finset.range (dS - p₀.1 + 1 - b))
            (f := fun u : Σ _ : ℕ, ℕ => decS M S p₀.1 u.1 u.2 * B16 ^ (u.1 + M * u.2)),
          ← Finset.sum_sigma (s := Finset.range (dT - p₀.2 + 1)) (t := fun b => Finset.range (dT - p₀.2 + 1 - b))
            (f := fun u : Σ _ : ℕ, ℕ => decS M T p₀.2 u.1 u.2 * B16 ^ (u.1 + M * u.2))]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
      dsimp only [valOf, slotOf]
      rw [pow_add, pow_add, pow_add, mul_add, pow_add]
      ring
    rw [hexp]
    rw [← Finset.sum_fiberwise_of_maps_to (g := slotOf) (t := Finset.range (M * (dS + dT + 1)))
      (fun x hx => Finset.mem_range.mpr (hslot_lt x hx))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  · -- Exact Cauchy convolution at `(b + M * c)`!
    intro b c hb hc habcS habcT
    dsimp only [coef]
    let target := (Finset.antidiagonal a).sigma fun _ =>
      (Finset.antidiagonal b) ×ˢ (Finset.antidiagonal c)
    have htgt :
        (∑ p₀ ∈ Finset.antidiagonal a, ∑ p₁ ∈ Finset.antidiagonal b, ∑ p₂ ∈ Finset.antidiagonal c,
          decS M S p₀.1 p₁.1 p₂.1 * decS M T p₀.2 p₁.2 p₂.2) =
        ∑ t ∈ target, decS M S t.1.1 t.2.1.1 t.2.2.1 * decS M T t.1.2 t.2.1.2 t.2.2.2 := by
      dsimp only [target]
      conv_rhs => rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun p₀ _ => ?_
      conv_rhs => rw [Finset.sum_product]
    rw [htgt]
    refine Finset.sum_nbij'
      (fun x => ⟨x.1, ((x.2.1.1, x.2.2.1), (x.2.1.2, x.2.2.2))⟩)
      (fun t => ⟨t.1, (⟨t.2.1.1, t.2.2.1⟩, ⟨t.2.1.2, t.2.2.2⟩)⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, idxSet, boxS, boxT, Finset.mem_sigma,
        Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_range] at hx
      simp only [target, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product]
      have hbx : x.2.1.1 + x.2.2.1 < M := by omega
      have hb_lt : b < M := by omega
      have hMpos : 0 < M := by omega
      have hslot := hx.2; dsimp only [slotOf] at hslot
      have hc_eq : x.2.1.2 + x.2.2.2 = c := by
        have h1 := congrArg (· / M) hslot
        rw [Nat.add_mul_div_left _ _ hMpos, Nat.add_mul_div_left _ _ hMpos,
          Nat.div_eq_of_lt hbx, Nat.div_eq_of_lt hb_lt, zero_add, zero_add] at h1
        exact h1
      have hb_eq : x.2.1.1 + x.2.2.1 = b := by
        have h1 := congrArg (· % M) hslot
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hbx, Nat.mod_eq_of_lt hb_lt] at h1
        exact h1
      exact ⟨hx.1.1, hb_eq, hc_eq⟩
    · intro t ht
      simp only [target, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product] at ht
      simp only [Finset.mem_filter, idxSet, boxS, boxT, Finset.mem_sigma,
        Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_range, slotOf]
      exact ⟨⟨ht.1, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by rw [ht.2.1, ht.2.2]⟩
    · intro x _; rcases x with ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩; rfl
    · intro t _; rcases t with ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩; rfl
    · intro _ _; rfl

/-- Computable equality check on a single 2D slice (`lhs ≡ rhs (mod 11)` at every `(b, c)`). -/
def checkSliceMod11Aux (rem M lhs rhs : ℕ) : Bool :=
  allRange (fun b =>
    allRange (fun c =>
      let pw := B16 ^ (b + M * c)
      ((lhs / pw) % B16) % 11 == ((rhs / pw) % B16) % 11) 4 0 (rem + 1 - b)) 4 0 (rem + 1)

/-- Strict wrapper forcing WHNF of `lhs, rhs` ONCE before the `(b, c)` loop in kernel `decide` (50× speedup!). -/
def checkSliceMod11 (rem M lhs rhs : ℕ) : Bool :=
  match lhs, rhs with
  | 0, 0 => checkSliceMod11Aux rem M 0 0
  | 0, r + 1 => checkSliceMod11Aux rem M 0 (r + 1)
  | l + 1, 0 => checkSliceMod11Aux rem M (l + 1) 0
  | l + 1, r + 1 => checkSliceMod11Aux rem M (l + 1) (r + 1)

lemma checkSliceMod11_eq (rem M lhs rhs : ℕ) :
    checkSliceMod11 rem M lhs rhs = checkSliceMod11Aux rem M lhs rhs := by
  cases lhs <;> cases rhs <;> rfl

/-- Check `S * T = R` up to degree `d` (`M = 2*d + 1` or `d ≤ 5, M = 13`). -/
def checkMulSeries (d M : ℕ) (S T R : ℕ → ℕ) : Bool :=
  allRange (fun a => checkSliceMod11 (d - a) M (mulSl S T a) (R a)) 4 0 (d + 1)

lemma checkMulSeries_spec {d dS dT M : ℕ} (hd : d ≤ dS) (hd' : d ≤ dT)
    (hdS : dS ≤ 8) (hdT : dT ≤ 8) (hM : dS + dT < M)
    {S T R : ℕ → ℕ}
    (hS : checkSeriesValid dS M S = true) (hT : checkSeriesValid dT M T = true)
    (hR : checkSeriesValid d M R = true)
    (hchk : checkMulSeries d M S T R = true) :
    FPS.EqUpTo d (toFPS11 dS M S * toFPS11 dT M T) (toFPS11 d M R) := by
  obtain ⟨hR_lt, hR_eq⟩ := checkSeriesValid_spec (hd.trans hdS) R hR
  intro ⟨a, b, c⟩ habc
  simp only [MI3.deg] at habc
  have hchk_a := allRange_spec0 _ 4 (d + 1) hchk a (by omega)
  rw [checkSliceMod11_eq] at hchk_a
  simp only [checkSliceMod11Aux] at hchk_a
  have hchk_b := allRange_spec0 _ 4 (d - a + 1) hchk_a b (by omega)
  have hchk_c := allRange_spec0 _ 4 (d - a + 1 - b) hchk_b c (by omega)
  simp only [beq_iff_eq] at hchk_c
  obtain ⟨coef, hcoef_le, hmul_eq, hcoef_at⟩ :=
    mulSl_as_baseB (a := a) hdS hdT hM hS hT (by omega) (by omega)
  have hlt_B : ∀ s < M * (dS + dT + 1), coef s < B16 := fun s _ => by
    have h1 := hcoef_le s
    have h2 : (dS + 1) * (dS + 2) * (dS + 3) / 6 ≤ 165 := by interval_cases dS <;> decide
    unfold B16; omega
  have hslot_lt : b + M * c < M * (dS + dT + 1) := by
    have h1 : b < M := by omega
    have h2 : c ≤ dS + dT := by omega
    calc b + M * c < M + M * (dS + dT) := by have := Nat.mul_le_mul_left M h2; omega
      _ = M * (dS + dT + 1) := by ring
  have hlhs_ex : (mulSl S T a / B16 ^ (b + M * c)) % B16 = coef (b + M * c) := by
    rw [hmul_eq]; exact sum_pow_div_mod coef hlt_B hslot_lt
  rw [hlhs_ex, hcoef_at b c (by omega) (by omega) (by omega) (by omega)] at hchk_c
  -- Cast `ℕ` mod 11 equality to `ZMod 11`!
  have hzmod : ((∑ p₀ ∈ Finset.antidiagonal a, ∑ p₁ ∈ Finset.antidiagonal b,
      ∑ p₂ ∈ Finset.antidiagonal c, decS M S p₀.1 p₁.1 p₂.1 * decS M T p₀.2 p₁.2 p₂.2 : ℕ) : ZMod 11) =
      ((decS M R a b c : ℕ) : ZMod 11) := by
    have h1 := congrArg (Nat.cast (R := ZMod 11)) hchk_c
    simpa [decS, ZMod.natCast_mod] using h1
  simp only [FPS.mul_coeff, toFPS11, MI3.deg, habc, ↓reduceIte]
  rw [← hzmod, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p₀ hp₀ => ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
  have h0 := Finset.mem_antidiagonal.mp hp₀
  have h1 := Finset.mem_antidiagonal.mp hp₁
  have h2 := Finset.mem_antidiagonal.mp hp₂
  have hd1 : p₀.1 + p₁.1 + p₂.1 ≤ dS := by omega
  have hd2 : p₀.2 + p₁.2 + p₂.2 ≤ dT := by omega
  simp [hd1, hd2]

/-- General sum-of-products check (`∑ m ∈ range k, S m * T m = R + ∑ m ∈ range k', S' m * T' m`)
up to degree `d ≤ 6` with `M = 13` (works for `L*U = ANum`, `ANum*BPiv + detA*FNum = 0`, `Qcoef`). -/
lemma checkLinComb_spec {d k₁ k₂ : ℕ} (hd : d ≤ 6) (hk₁ : k₁ ≤ 5) (hk₂ : k₂ ≤ 4)
    {S₁ T₁ : Fin k₁ → ℕ → ℕ} {S₂ T₂ : Fin k₂ → ℕ → ℕ} {R : ℕ → ℕ}
    (hS₁ : ∀ m, checkSeriesValid 6 13 (S₁ m) = true)
    (hT₁ : ∀ m, checkSeriesValid 6 13 (T₁ m) = true)
    (hS₂ : ∀ m, checkSeriesValid 6 13 (S₂ m) = true)
    (hT₂ : ∀ m, checkSeriesValid 6 13 (T₂ m) = true)
    (hR : checkSeriesValid d 13 R = true)
    (hchk : allRange (fun a => checkSliceMod11 (d - a) 13
      (∑ m : Fin k₁, mulSl (S₁ m) (T₁ m) a)
      (R a + ∑ m : Fin k₂, mulSl (S₂ m) (T₂ m) a)) 4 0 (d + 1) = true) :
    FPS.EqUpTo d
      (∑ m : Fin k₁, toFPS11 6 13 (S₁ m) * toFPS11 6 13 (T₁ m))
      (toFPS11 d 13 R + ∑ m : Fin k₂, toFPS11 6 13 (S₂ m) * toFPS11 6 13 (T₂ m)) := by
  obtain ⟨hR_lt, hR_eq⟩ := checkSeriesValid_spec (hd.trans (by decide : 6 ≤ 8)) R hR
  intro ⟨a, b, c⟩ habc
  simp only [MI3.deg] at habc
  have hchk_a := allRange_spec0 _ 4 (d + 1) hchk a (by omega)
  rw [checkSliceMod11_eq] at hchk_a
  simp only [checkSliceMod11Aux] at hchk_a
  have hchk_b := allRange_spec0 _ 4 (d - a + 1) hchk_a b (by omega)
  have hchk_c := allRange_spec0 _ 4 (d - a + 1 - b) hchk_b c (by omega)
  simp only [beq_iff_eq] at hchk_c
  -- Obtain base-B expansions for every product on LHS and RHS
  have hL (m : Fin k₁) := mulSl_as_baseB (dS := 6) (dT := 6) (M := 13) (a := a) (by decide) (by decide)
    (by decide) (hS₁ m) (hT₁ m) (by omega) (by omega)
  have hRr (m : Fin k₂) := mulSl_as_baseB (dS := 6) (dT := 6) (M := 13) (a := a) (by decide) (by decide)
    (by decide) (hS₂ m) (hT₂ m) (by omega) (by omega)
  choose cL hcL_le hcL_eq hcL_at using hL
  choose cR hcR_le hcR_eq hcR_at using hRr
  -- Sum the LHS base-B expansions (max digit ≤ 5 * 84 * 100 = 42000 < 65536!)
  have hL_sum : (∑ m : Fin k₁, mulSl (S₁ m) (T₁ m) a) =
      ∑ s ∈ Finset.range (13 * (6 + 6 + 1)), (∑ m : Fin k₁, cL m s) * B16 ^ s := by
    simp_rw [hcL_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hL_lt : ∀ s < 13 * (6 + 6 + 1), (∑ m : Fin k₁, cL m s) < B16 := fun s _ => by
    have h1 : (∑ m : Fin k₁, cL m s) ≤ k₁ * 8400 := by
      simpa using Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hcL_le m s
    unfold B16; omega
  -- Express `R a` as a base-B sum over `range (13 * 13)`
  let cR0 (s : ℕ) : ℕ :=
    if s % 13 + s / 13 ≤ d - a then decS 13 R a (s % 13) (s / 13) else 0
  have hR_sum : R a = ∑ s ∈ Finset.range (13 * (6 + 6 + 1)), cR0 s * B16 ^ s := by
    rw [hR_eq a (by omega)]
    unfold packSliceVal
    dsimp only
    rw [← Finset.sum_sigma (s := Finset.range (d - a + 1)) (t := fun b => Finset.range (d - a + 1 - b))
      (f := fun u : Σ _ : ℕ, ℕ => decS 13 R a u.1 u.2 * B16 ^ (u.1 + 13 * u.2))]
    symm
    rw [← Finset.sum_subset (s₁ := (Finset.range (13 * (6 + 6 + 1))).filter (fun s => s % 13 + s / 13 ≤ d - a))
      (Finset.filter_subset _ _)]
    · refine Finset.sum_nbij'
        (fun s => ⟨s % 13, s / 13⟩)
        (fun u => u.1 + 13 * u.2) ?_ ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_range] at hs
        simp only [Finset.mem_sigma, Finset.mem_range]
        omega
      · intro u hu
        simp only [Finset.mem_sigma, Finset.mem_range] at hu
        have hu1 : u.1 < 13 := by omega
        have hmod : (u.1 + 13 * u.2) % 13 = u.1 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu1]
        have hdiv : (u.1 + 13 * u.2) / 13 = u.2 := by
          rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hu1, zero_add]
        simp only [Finset.mem_filter, Finset.mem_range, hmod, hdiv]
        omega
      · intro s _; dsimp only; have := Nat.div_add_mod s 13; omega
      · intro u hu
        simp only [Finset.mem_sigma, Finset.mem_range] at hu
        have hu1 : u.1 < 13 := by omega
        have hmod : (u.1 + 13 * u.2) % 13 = u.1 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu1]
        have hdiv : (u.1 + 13 * u.2) / 13 = u.2 := by
          rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hu1, zero_add]
        rcases u with ⟨u1, u2⟩; dsimp only at hmod hdiv ⊢; rw [hmod, hdiv]
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_range] at hs
        have h1 : s % 13 + 13 * (s / 13) = s := by have := Nat.div_add_mod s 13; omega
        simp [cR0, hs.2, h1]
    · intro s hs hnot
      simp only [Finset.mem_filter, Finset.mem_range] at hnot
      have hne : ¬ (s % 13 + s / 13 ≤ d - a) := fun h => hnot ⟨Finset.mem_range.mp hs, h⟩
      simp [cR0, hne]
  have hR_tot_sum : R a + (∑ m : Fin k₂, mulSl (S₂ m) (T₂ m) a) =
      ∑ s ∈ Finset.range (13 * (6 + 6 + 1)), (cR0 s + ∑ m : Fin k₂, cR m s) * B16 ^ s := by
    rw [hR_sum]
    simp_rw [hcR_eq, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    exact congrArg (∑ s ∈ Finset.range (13 * (6 + 6 + 1)), cR0 s * B16 ^ s + ·) Finset.sum_comm
  have hR_tot_lt : ∀ s < 13 * (6 + 6 + 1), (cR0 s + ∑ m : Fin k₂, cR m s) < B16 := fun s _ => by
    have h0 : cR0 s < 11 := by
      dsimp only [cR0]
      split_ifs with hle
      · exact hR_lt a (s % 13) (s / 13) (by omega)
      · decide
    have h1 : (∑ m : Fin k₂, cR m s) ≤ k₂ * 8400 := by
      simpa using Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hcR_le m s
    unfold B16; omega
  have hslot_lt : b + 13 * c < 13 * (6 + 6 + 1) := by omega
  have hlhs_ex : ((∑ m : Fin k₁, mulSl (S₁ m) (T₁ m) a) / B16 ^ (b + 13 * c)) % B16 =
      ∑ m : Fin k₁, cL m (b + 13 * c) := by
    rw [hL_sum]; exact sum_pow_div_mod _ hL_lt hslot_lt
  have hrhs_ex : ((R a + ∑ m : Fin k₂, mulSl (S₂ m) (T₂ m) a) / B16 ^ (b + 13 * c)) % B16 =
      cR0 (b + 13 * c) + ∑ m : Fin k₂, cR m (b + 13 * c) := by
    rw [hR_tot_sum]; exact sum_pow_div_mod _ hR_tot_lt hslot_lt
  rw [hlhs_ex, hrhs_ex] at hchk_c
  have hcR0_val : cR0 (b + 13 * c) = decS 13 R a b c := by
    have hb13 : b < 13 := by omega
    have hmod : (b + 13 * c) % 13 = b := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb13]
    have hdiv : (b + 13 * c) / 13 = c := by rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hb13, zero_add]
    simp [cR0, hmod, hdiv, show b + c ≤ d - a by omega]
  rw [hcR0_val] at hchk_c
  have hzmod := congrArg (Nat.cast (R := ZMod 11)) hchk_c
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sum] at hzmod
  have hsum_coeff : ∀ (n : ℕ) (f : Fin n → FPS (ZMod 11)) (α : MI3),
      (∑ m : Fin n, f m).coeff α = ∑ m : Fin n, (f m).coeff α := by
    intro n f α
    induction n with
    | zero => simp
    | succ n ih => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, FPS.add_coeff, ih]
  rw [hsum_coeff, FPS.add_coeff, hsum_coeff]
  have hR_coeff : (toFPS11 d 13 R).coeff (a, b, c) = (decS 13 R a b c : ZMod 11) := by
    simp [toFPS11, MI3.deg, habc]
  rw [hR_coeff]
  have hprod_eq : ∀ {S T : ℕ → ℕ} {cf : ℕ → ℕ}
      (hcf : cf (b + 13 * c) = ∑ p₀ ∈ Finset.antidiagonal a, ∑ p₁ ∈ Finset.antidiagonal b,
        ∑ p₂ ∈ Finset.antidiagonal c, decS 13 S p₀.1 p₁.1 p₂.1 * decS 13 T p₀.2 p₁.2 p₂.2),
      (toFPS11 6 13 S * toFPS11 6 13 T).coeff (a, b, c) = (cf (b + 13 * c) : ZMod 11) := by
    intro S T cf hcf
    rw [hcf, FPS.mul_coeff, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p₀ hp₀ => ?_
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
    have h0 := Finset.mem_antidiagonal.mp hp₀
    have h1 := Finset.mem_antidiagonal.mp hp₁
    have h2 := Finset.mem_antidiagonal.mp hp₂
    simp [toFPS11, MI3.deg, show p₀.1 + p₁.1 + p₂.1 ≤ 6 by omega,
      show p₀.2 + p₁.2 + p₂.2 ≤ 6 by omega]
  calc
    ∑ m : Fin k₁, (toFPS11 6 13 (S₁ m) * toFPS11 6 13 (T₁ m)).coeff (a, b, c)
      = ∑ m : Fin k₁, (cL m (b + 13 * c) : ZMod 11) :=
          Finset.sum_congr rfl fun m _ => hprod_eq (hcL_at m b c (by omega) (by omega) (by omega) (by omega))
    _ = (decS 13 R a b c : ZMod 11) + ∑ m : Fin k₂, (cR m (b + 13 * c) : ZMod 11) := hzmod
    _ = (decS 13 R a b c : ZMod 11) +
          ∑ m : Fin k₂, (toFPS11 6 13 (S₂ m) * toFPS11 6 13 (T₂ m)).coeff (a, b, c) := by
          congr 1; exact Finset.sum_congr rfl fun m _ =>
            (hprod_eq (hcR_at m b c (by omega) (by omega) (by omega) (by omega))).symm

-- Helper: check `toFPS11 d M S` equals a pointwise formula up to degree `d`
def checkEqSeries (d M : ℕ) (S : ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℕ) : Bool :=
  allRange (fun a => allRange (fun b => allRange (fun c =>
    decS M S a b c == f a b c % 11) 4 0 (d + 1 - a - b)) 4 0 (d + 1 - a)) 4 0 (d + 1)

lemma checkEqSeries_spec {d M : ℕ} (_ : d ≤ 8) (S : ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℕ)
    (h : checkEqSeries d M S f = true) :
    ∀ a b c, a + b + c ≤ d → (decS M S a b c : ZMod 11) = (f a b c : ZMod 11) := by
  intro a b c habc
  have ha := allRange_spec0 _ 4 (d + 1) h a (by omega)
  have hb := allRange_spec0 _ 4 (d + 1 - a) ha b (by omega)
  have hc := allRange_spec0 _ 4 (d + 1 - a - b) hb c (by omega)
  simp only [beq_iff_eq] at hc
  have hcast := congrArg (Nat.cast (R := ZMod 11)) hc
  simpa [ZMod.natCast_mod] using hcast

-- ============================================================================
-- Section 4A: Verify Degree-8 Series `f0W, f1W, f2W, f3W` Match `f0FPS rdZMod11`
-- ============================================================================

private lemma valid_deg8 :
    (checkSeriesValid 8 17 u0W && checkSeriesValid 8 17 u1W &&
     checkSeriesValid 8 17 u0sqW && checkSeriesValid 8 17 u1sqW &&
     checkSeriesValid 8 17 rho2W && checkSeriesValid 8 17 rhoW &&
     checkSeriesValid 8 17 invRhoW && checkSeriesValid 8 17 diffsqW &&
     checkSeriesValid 8 17 f0W && checkSeriesValid 8 17 u0u1W &&
     checkSeriesValid 8 17 f1W && checkSeriesValid 8 17 f2W &&
     checkSeriesValid 8 17 f3W) = true := by decide

-- Computable `ZMod 11` cos/sin Taylor coefficients (0..10) for degree ≤ 8
private def invFact11 : ℕ → ℕ
  | 0 => 1 | 1 => 1 | 2 => 6 | 3 => 2 | 4 => 6 | 5 => 10 | 6 => 9 | 7 => 6 | 8 => 9 | _ => 0

private def cos11 (k : ℕ) : ℕ :=
  if k % 2 = 0 then (if (k / 2) % 2 = 0 then invFact11 k else (11 - invFact11 k) % 11) else 0

private def sin11 (k : ℕ) : ℕ :=
  if k % 2 = 1 then (if (k / 2) % 2 = 0 then invFact11 k else (11 - invFact11 k) % 11) else 0

private def u0Formula11 (a b c : ℕ) : ℕ :=
  let c0 := if b = 0 ∧ c = 0 then cos11 a else 0
  let s1 := if a = 0 ∧ c = 0 then (11 - sin11 b) % 11 else 0
  let c2 := if a = 0 ∧ b = 0 then (6 * cos11 c + 3 * sin11 c) % 11 else 0
  (4 * c0 + 2 * s1 + 5 * c2) % 11  -- 6/7=4, 3/7=2, 2/7=5; -3/5=6, 4/5=3 mod 11!

private def u1Formula11 (a b c : ℕ) : ℕ :=
  let s0 := if b = 0 ∧ c = 0 then sin11 a else 0
  let c1 := if a = 0 ∧ c = 0 then cos11 b else 0
  let s2 := if a = 0 ∧ b = 0 then (8 * cos11 c + 6 * sin11 c) % 11 else 0
  (4 * s0 + 2 * c1 + 5 * s2) % 11  -- -4/5=8, -3/5=6 mod 11!

private def f3Formula11 (a b c : ℕ) : ℕ :=
  let c0 := if b = 0 ∧ c = 0 then cos11 a else 0
  let s1 := if a = 0 ∧ c = 0 then (11 - sin11 b) % 11 else 0
  let c2 := if a = 0 ∧ b = 0 then (6 * cos11 c + 3 * sin11 c) % 11 else 0
  (9 * c0 + 5 * s1 + 4 * c2) % 11  -- -3/7=9, 2/7=5, 6/7=4 mod 11!

private lemma invFact11_eq (k : ℕ) (hk : k ≤ 8) : (invFact11 k : ZMod 11) = invFact8 rdZMod11 k := by
  interval_cases k <;> decide

private lemma cos11_eq (k : ℕ) (hk : k ≤ 8) :
    (cos11 k : ZMod 11) = if k % 2 = 0 then (if (k / 2) % 2 = 0 then 1 else -1) * invFact8 rdZMod11 k else 0 := by
  interval_cases k <;> decide

private lemma sin11_eq (k : ℕ) (hk : k ≤ 8) :
    (sin11 k : ZMod 11) = if k % 2 = 1 then (if (k / 2) % 2 = 0 then 1 else -1) * invFact8 rdZMod11 k else 0 := by
  interval_cases k <;> decide

private lemma check_deg8_formulas :
    (checkEqSeries 8 17 u0W u0Formula11 &&
     checkEqSeries 8 17 u1W u1Formula11 &&
     checkEqSeries 8 17 f3W f3Formula11) = true := by decide

private def one8W : ℕ → ℕ | 0 => 1 | _ => 0

private lemma valid_one8W : checkSeriesValid 8 17 one8W = true := by decide

private lemma check_deg8_muls :
    (checkMulSeries 8 17 u0W u0W u0sqW &&
     checkMulSeries 8 17 u1W u1W u1sqW &&
     checkEqSeries 8 17 rho2W (fun a b c => decS 17 u0sqW a b c + decS 17 u1sqW a b c) &&
     checkMulSeries 8 17 rhoW rhoW rho2W &&
     (decS 17 rhoW 0 0 0 == 7) &&
     checkMulSeries 8 17 rhoW invRhoW one8W &&
     checkEqSeries 8 17 diffsqW (fun a b c => decS 17 u0sqW a b c + 10 * decS 17 u1sqW a b c) &&
     allRange (fun a => checkSliceMod11 (8 - a) 17 (mulSl diffsqW invRhoW a) (2 * f0W a)) 4 0 9 &&
     checkMulSeries 8 17 u0W u1W u0u1W &&
     checkMulSeries 8 17 u0u1W invRhoW f1W &&
     checkEqSeries 8 17 f2W (fun a b c => 8 * decS 17 rhoW a b c)) = true := by decide


private def f0WVec : Fin 4 → ℕ → ℕ
  | 0 => f0W
  | 1 => f1W
  | 2 => f2W
  | 3 => f3W

private lemma neg_sin11_eq (b : ℕ) (hb : b ≤ 8) :
    (((11 - sin11 b) % 11 : ℕ) : ZMod 11) = -(sin11 b : ZMod 11) := by
  interval_cases b <;> decide

private lemma check_f0_deg8_mul :
    FPS.EqUpTo 8 (toFPS11 8 17 diffsqW * toFPS11 8 17 invRhoW)
      (FPS.C (2 : ZMod 11) * toFPS11 8 17 f0W) := by
  have hv := valid_deg8
  simp only [Bool.and_eq_true] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hv_inv⟩, hv_diff⟩, hv_f0⟩, _⟩, _⟩, _⟩, _⟩
  have hm := check_deg8_muls
  simp only [Bool.and_eq_true] at hm
  have hchk := hm.1.1.1.2
  obtain ⟨hf0_lt, hf0_eq⟩ := checkSeriesValid_spec (by decide) f0W hv_f0
  intro ⟨a, b, c⟩ habc
  simp only [MI3.deg] at habc
  have hchk_a := allRange_spec0 _ 4 9 hchk a (by omega)
  rw [checkSliceMod11_eq] at hchk_a
  simp only [checkSliceMod11Aux] at hchk_a
  have hchk_b := allRange_spec0 _ 4 (8 - a + 1) hchk_a b (by omega)
  have hchk_c := allRange_spec0 _ 4 (8 - a + 1 - b) hchk_b c (by omega)
  simp only [beq_iff_eq] at hchk_c
  obtain ⟨coef, hcoef_le, hmul_eq, hcoef_at⟩ :=
    mulSl_as_baseB (dS := 8) (dT := 8) (M := 17) (a := a) (by decide) (by decide) (by decide)
      hv_diff hv_inv (by omega) (by omega)
  have hlt_B : ∀ s < 17 * (8 + 8 + 1), coef s < B16 := fun s _ => by
    have h1 := hcoef_le s; unfold B16; omega
  have hslot_lt : b + 17 * c < 17 * (8 + 8 + 1) := by omega
  have hlhs_ex : (mulSl diffsqW invRhoW a / B16 ^ (b + 17 * c)) % B16 = coef (b + 17 * c) := by
    rw [hmul_eq]; exact sum_pow_div_mod coef hlt_B hslot_lt
  -- RHS: `2 * f0W a` has max digit `2 * 10 = 20 < B16`!
  let cR (s : ℕ) : ℕ :=
    if s % 17 + s / 17 ≤ 8 - a then 2 * decS 17 f0W a (s % 17) (s / 17) else 0
  have h2f0_eq : 2 * f0W a = ∑ s ∈ Finset.range (17 * (8 + 8 + 1)), cR s * B16 ^ s := by
    rw [hf0_eq a (by omega)]
    unfold packSliceVal
    dsimp only
    rw [← Finset.sum_sigma (s := Finset.range (8 - a + 1)) (t := fun b => Finset.range (8 - a + 1 - b))
      (f := fun u : Σ _ : ℕ, ℕ => decS 17 f0W a u.1 u.2 * B16 ^ (u.1 + 17 * u.2)), Finset.mul_sum]
    symm
    rw [← Finset.sum_subset (s₁ := (Finset.range (17 * (8 + 8 + 1))).filter (fun s => s % 17 + s / 17 ≤ 8 - a))
      (Finset.filter_subset _ _)]
    · refine Finset.sum_nbij'
        (fun s => ⟨s % 17, s / 17⟩)
        (fun u => u.1 + 17 * u.2) ?_ ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_range] at hs
        simp only [Finset.mem_sigma, Finset.mem_range]
        omega
      · intro u hu
        simp only [Finset.mem_sigma, Finset.mem_range] at hu
        have hu1 : u.1 < 17 := by omega
        have hmod : (u.1 + 17 * u.2) % 17 = u.1 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu1]
        have hdiv : (u.1 + 17 * u.2) / 17 = u.2 := by
          rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hu1, zero_add]
        simp only [Finset.mem_filter, Finset.mem_range, hmod, hdiv]
        omega
      · intro s _; dsimp only; have := Nat.div_add_mod s 17; omega
      · intro u hu
        simp only [Finset.mem_sigma, Finset.mem_range] at hu
        have hu1 : u.1 < 17 := by omega
        have hmod : (u.1 + 17 * u.2) % 17 = u.1 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu1]
        have hdiv : (u.1 + 17 * u.2) / 17 = u.2 := by
          rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hu1, zero_add]
        rcases u with ⟨u1, u2⟩; dsimp only at hmod hdiv ⊢; rw [hmod, hdiv]
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_range] at hs
        have h1 : s % 17 + 17 * (s / 17) = s := by have := Nat.div_add_mod s 17; omega
        simp only [cR, hs.2, ↓reduceIte, h1]; ring
    · intro s hs hnot
      simp only [Finset.mem_filter, Finset.mem_range] at hnot
      have hne : ¬ (s % 17 + s / 17 ≤ 8 - a) := fun h => hnot ⟨Finset.mem_range.mp hs, h⟩
      simp [cR, hne]
  have hcR_lt : ∀ s < 17 * (8 + 8 + 1), cR s < B16 := fun s _ => by
    dsimp only [cR]
    split_ifs with hle
    · have := hf0_lt a (s % 17) (s / 17) (by omega); unfold B16; omega
    · unfold B16; omega
  have hrhs_ex : (2 * f0W a / B16 ^ (b + 17 * c)) % B16 = 2 * decS 17 f0W a b c := by
    rw [h2f0_eq, sum_pow_div_mod cR hcR_lt hslot_lt]
    have hb17 : b < 17 := by omega
    have hmod : (b + 17 * c) % 17 = b := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb17]
    have hdiv : (b + 17 * c) / 17 = c := by rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hb17, zero_add]
    simp [cR, hmod, hdiv, show b + c ≤ 8 - a by omega]
  rw [hlhs_ex, hrhs_ex, hcoef_at b c (by omega) (by omega) (by omega) (by omega)] at hchk_c
  have hzmod := congrArg (Nat.cast (R := ZMod 11)) hchk_c
  simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat] at hzmod
  rw [FPS.C_mul_coeff, FPS.mul_coeff]
  simp only [toFPS11, MI3.deg, habc, ↓reduceIte]
  rw [← hzmod, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p₀ hp₀ => ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
  have h0 := Finset.mem_antidiagonal.mp hp₀
  have h1 := Finset.mem_antidiagonal.mp hp₁
  have h2 := Finset.mem_antidiagonal.mp hp₂
  simp [show p₀.1 + p₁.1 + p₂.1 ≤ 8 by omega, show p₀.2 + p₁.2 + p₂.2 ≤ 8 by omega]

private lemma f0FPS_mod11_eq (r : Fin 4) :
    FPS.EqUpTo 8 (f0FPS rdZMod11 (pivRows4 r)) (toFPS11 8 17 (f0WVec r)) := by
  have hv := valid_deg8
  simp only [Bool.and_eq_true] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv_u0, hv_u1⟩, hv_u0sq⟩, hv_u1sq⟩, hv_rho2⟩, hv_rho⟩, hv_inv⟩, hv_diff⟩,
    hv_f0⟩, hv_u0u1⟩, hv_f1⟩, hv_f2⟩, hv_f3⟩
  have hf := check_deg8_formulas
  simp only [Bool.and_eq_true] at hf
  rcases hf with ⟨⟨hf_u0, hf_u1⟩, hf_f3⟩
  have hm := check_deg8_muls
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  rcases hm with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm_u0sq, hm_u1sq⟩, hm_rho2⟩, hm_rho⟩, hm_rho0⟩, hm_inv⟩, hm_diff⟩,
    _hm_f0⟩, hm_u0u1⟩, hm_f1⟩, hm_f2⟩
  -- `u0, u1, f3` equal `toFPS11 8 17`
  have hC0 (a b c : ℕ) (habc : a + b + c ≤ 8) :
      (cosFPS rdZMod11 0).coeff (a, b, c) = ((if b = 0 ∧ c = 0 then cos11 a else 0 : ℕ) : ZMod 11) := by
    by_cases hbc : b = 0 ∧ c = 0
    · rcases hbc with ⟨rfl, rfl⟩
      simpa [cosFPS] using (cos11_eq a (by omega)).symm
    · have hnot : ¬ (b = 0 ∧ c = 0 ∧ a % 2 = 0) := fun h => hbc ⟨h.1, h.2.1⟩
      simp [cosFPS, hbc, hnot]
  have hS0 (a b c : ℕ) (habc : a + b + c ≤ 8) :
      (sinFPS rdZMod11 0).coeff (a, b, c) = ((if b = 0 ∧ c = 0 then sin11 a else 0 : ℕ) : ZMod 11) := by
    by_cases hbc : b = 0 ∧ c = 0
    · rcases hbc with ⟨rfl, rfl⟩
      simpa [sinFPS] using (sin11_eq a (by omega)).symm
    · have hnot : ¬ (b = 0 ∧ c = 0 ∧ a % 2 = 1) := fun h => hbc ⟨h.1, h.2.1⟩
      simp [sinFPS, hbc, hnot]
  have hC1 (a b c : ℕ) (habc : a + b + c ≤ 8) :
      (cosFPS rdZMod11 1).coeff (a, b, c) = ((if a = 0 ∧ c = 0 then cos11 b else 0 : ℕ) : ZMod 11) := by
    by_cases hac : a = 0 ∧ c = 0
    · rcases hac with ⟨rfl, rfl⟩
      simpa [cosFPS] using (cos11_eq b (by omega)).symm
    · have hnot : ¬ (a = 0 ∧ c = 0 ∧ b % 2 = 0) := fun h => hac ⟨h.1, h.2.1⟩
      simp [cosFPS, hac, hnot]
  have hS1 (a b c : ℕ) (habc : a + b + c ≤ 8) :
      (-(sinFPS rdZMod11 1)).coeff (a, b, c) =
        ((if a = 0 ∧ c = 0 then (11 - sin11 b) % 11 else 0 : ℕ) : ZMod 11) := by
    by_cases hac : a = 0 ∧ c = 0
    · rcases hac with ⟨rfl, rfl⟩
      simp only [FPS.neg_coeff, sinFPS, true_and, ↓reduceIte, neg_sin11_eq b (by omega),
        sin11_eq b (by omega)]
    · have hnot : ¬ (a = 0 ∧ c = 0 ∧ b % 2 = 1) := fun h => hac ⟨h.1, h.2.1⟩
      simp [FPS.neg_coeff, sinFPS, hac, hnot]
  have hC2 (a b c : ℕ) (habc : a + b + c ≤ 8) :
      -3 * rdZMod11.inv5 * (cosFPS rdZMod11 2).coeff (a, b, c) +
        4 * rdZMod11.inv5 * (sinFPS rdZMod11 2).coeff (a, b, c) =
        ((if a = 0 ∧ b = 0 then (6 * cos11 c + 3 * sin11 c) % 11 else 0 : ℕ) : ZMod 11) := by
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      simp only [cosFPS, sinFPS, true_and, ↓reduceIte,
        ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        show (-3 * rdZMod11.inv5 : ZMod 11) = 6 by decide,
        show (4 * rdZMod11.inv5 : ZMod 11) = 3 by decide,
        cos11_eq c (by omega), sin11_eq c (by omega)]
    · have h1 : ¬ (a = 0 ∧ b = 0 ∧ c % 2 = 0) := fun h => hab ⟨h.1, h.2.1⟩
      have h2 : ¬ (a = 0 ∧ b = 0 ∧ c % 2 = 1) := fun h => hab ⟨h.1, h.2.1⟩
      simp [cosFPS, sinFPS, hab, h1, h2]
  have hS2 (a b c : ℕ) (habc : a + b + c ≤ 8) :
      -4 * rdZMod11.inv5 * (cosFPS rdZMod11 2).coeff (a, b, c) +
        -3 * rdZMod11.inv5 * (sinFPS rdZMod11 2).coeff (a, b, c) =
        ((if a = 0 ∧ b = 0 then (8 * cos11 c + 6 * sin11 c) % 11 else 0 : ℕ) : ZMod 11) := by
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      simp only [cosFPS, sinFPS, true_and, ↓reduceIte,
        ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        show (-4 * rdZMod11.inv5 : ZMod 11) = 8 by decide,
        show (-3 * rdZMod11.inv5 : ZMod 11) = 6 by decide,
        cos11_eq c (by omega), sin11_eq c (by omega)]
    · have h1 : ¬ (a = 0 ∧ b = 0 ∧ c % 2 = 0) := fun h => hab ⟨h.1, h.2.1⟩
      have h2 : ¬ (a = 0 ∧ b = 0 ∧ c % 2 = 1) := fun h => hab ⟨h.1, h.2.1⟩
      simp [cosFPS, sinFPS, hab, h1, h2]
  have hu0 : FPS.EqUpTo 8 (u0FPS rdZMod11) (toFPS11 8 17 u0W) := by
    intro ⟨a, b, c⟩ habc
    simp only [MI3.deg] at habc
    have h1 := checkEqSeries_spec (by decide) u0W u0Formula11 hf_u0 a b c habc
    simp only [toFPS11, MI3.deg, habc, ↓reduceIte, h1, u0FPS, wrFPS, zrFPS,
      FPS.add_coeff, FPS.C_mul_coeff, u0Formula11, ZMod.natCast_mod,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hC0 a b c habc, hS1 a b c habc, hC2 a b c habc,
      show (6 * rdZMod11.inv7 : ZMod 11) = 4 by decide,
      show (3 * rdZMod11.inv7 : ZMod 11) = 2 by decide,
      show (2 * rdZMod11.inv7 : ZMod 11) = 5 by decide]
  have hu1 : FPS.EqUpTo 8 (u1FPS rdZMod11) (toFPS11 8 17 u1W) := by
    intro ⟨a, b, c⟩ habc
    simp only [MI3.deg] at habc
    have h1 := checkEqSeries_spec (by decide) u1W u1Formula11 hf_u1 a b c habc
    simp only [toFPS11, MI3.deg, habc, ↓reduceIte, h1, u1FPS, wiFPS, ziFPS,
      FPS.add_coeff, FPS.C_mul_coeff, u1Formula11, ZMod.natCast_mod,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hS0 a b c habc, hC1 a b c habc, hS2 a b c habc,
      show (6 * rdZMod11.inv7 : ZMod 11) = 4 by decide,
      show (3 * rdZMod11.inv7 : ZMod 11) = 2 by decide,
      show (2 * rdZMod11.inv7 : ZMod 11) = 5 by decide]
  have hf3 : FPS.EqUpTo 8 (f0FPS rdZMod11 3) (toFPS11 8 17 f3W) := by
    intro ⟨a, b, c⟩ habc
    simp only [MI3.deg] at habc
    have h1 := checkEqSeries_spec (by decide) f3W f3Formula11 hf_f3 a b c habc
    simp only [toFPS11, MI3.deg, habc, ↓reduceIte, h1, f0FPS, wrFPS, zrFPS,
      FPS.add_coeff, FPS.C_mul_coeff, f3Formula11, ZMod.natCast_mod,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hC0 a b c habc, hS1 a b c habc, hC2 a b c habc,
      show (-3 * rdZMod11.inv7 : ZMod 11) = 9 by decide,
      show (2 * rdZMod11.inv7 : ZMod 11) = 5 by decide,
      show (6 * rdZMod11.inv7 : ZMod 11) = 4 by decide]
  -- `u0sq, u1sq, rho2, rho, invRho, diffsq, f0, f1, f2`
  have hu0sq : FPS.EqUpTo 8 (u0FPS rdZMod11 * u0FPS rdZMod11) (toFPS11 8 17 u0sqW) :=
    (hu0.mul hu0).trans (checkMulSeries_spec le_rfl le_rfl le_rfl le_rfl (by decide) hv_u0 hv_u0 hv_u0sq hm_u0sq)
  have hu1sq : FPS.EqUpTo 8 (u1FPS rdZMod11 * u1FPS rdZMod11) (toFPS11 8 17 u1sqW) :=
    (hu1.mul hu1).trans (checkMulSeries_spec le_rfl le_rfl le_rfl le_rfl (by decide) hv_u1 hv_u1 hv_u1sq hm_u1sq)
  have hrho2 : FPS.EqUpTo 8 (rho2FPS rdZMod11) (toFPS11 8 17 rho2W) := by
    refine (hu0sq.add hu1sq).trans fun ⟨a, b, c⟩ habc => ?_
    simp only [MI3.deg] at habc
    have h := checkEqSeries_spec (by decide) rho2W _ hm_rho2 a b c habc
    simp [toFPS11, MI3.deg, habc, h]
  have hrho : FPS.EqUpTo 8 (rhoFPS rdZMod11) (toFPS11 8 17 rhoW) := by
    refine FPS.sq_unique_upTo ?_ ?_ ?_
    · rw [rhoFPS_zero]
      simp only [toFPS11, MI3.zero, hm_rho0]
      decide
    · rw [rhoFPS_zero]
      exact isUnit_iff_exists_inv.mpr ⟨4, by decide⟩
    · exact (rhoFPS_sq rdZMod11).trans (hrho2.trans
        (checkMulSeries_spec le_rfl le_rfl le_rfl le_rfl (by decide) hv_rho hv_rho hv_rho2 hm_rho).symm)
  have hone8 : FPS.EqUpTo 8 (toFPS11 8 17 one8W) 1 := by
    intro ⟨a, b, c⟩ habc
    simp only [toFPS11, habc, ↓reduceIte, FPS.one_coeff, MI3.zero]
    by_cases ha : a = 0
    · subst ha
      by_cases hbc : b = 0 ∧ c = 0
      · rcases hbc with ⟨rfl, rfl⟩; decide
      · have hne : ((0, b, c) : MI3) ≠ (0, 0, 0) := fun h => hbc ⟨(Prod.mk.inj (Prod.mk.inj h).2).1, (Prod.mk.inj (Prod.mk.inj h).2).2⟩
        have hpos : 0 < b + 17 * c := by omega
        have hlt : 1 < B16 ^ (b + 17 * c) :=
          one_lt_pow₀ (by decide : 1 < B16) (Nat.ne_of_gt hpos)
        simp [hne, decS, one8W, Nat.div_eq_of_lt hlt]
    · have hne : ((a, b, c) : MI3) ≠ (0, 0, 0) := fun h => ha (Prod.mk.inj h).1
      simp [hne, decS, one8W]
  have hinv : FPS.EqUpTo 8 (invRhoFPS rdZMod11) (toFPS11 8 17 invRhoW) := by
    have hmul : FPS.EqUpTo 8 (rhoFPS rdZMod11 * toFPS11 8 17 invRhoW) 1 :=
      ((hrho.mul (FPS.EqUpTo.refl _)).trans
        (checkMulSeries_spec le_rfl le_rfl le_rfl le_rfl (by decide) hv_rho hv_inv valid_one8W hm_inv)).trans hone8
    exact FPS.inv_unique_upTo (invRhoFPS_mul rdZMod11) hmul
  have hdiff : FPS.EqUpTo 8 (u0FPS rdZMod11 * u0FPS rdZMod11 - u1FPS rdZMod11 * u1FPS rdZMod11)
      (toFPS11 8 17 diffsqW) := by
    refine (hu0sq.sub hu1sq).trans fun ⟨a, b, c⟩ habc => ?_
    simp only [MI3.deg] at habc
    have h := checkEqSeries_spec (by decide) diffsqW _ hm_diff a b c habc
    simp only [FPS.sub_coeff, toFPS11, MI3.deg, habc, ↓reduceIte, h, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
    have h10 : (10 : ZMod 11) = -1 := by decide
    rw [h10]; ring
  have hf0 : FPS.EqUpTo 8 (f0FPS rdZMod11 0) (toFPS11 8 17 f0W) := by
    have h1 : FPS.EqUpTo 8 ((u0FPS rdZMod11 * u0FPS rdZMod11 - u1FPS rdZMod11 * u1FPS rdZMod11) *
        invRhoFPS rdZMod11) (FPS.C (2 : ZMod 11) * toFPS11 8 17 f0W) :=
      (hdiff.mul hinv).trans check_f0_deg8_mul
    have h2 : FPS.EqUpTo 8 (FPS.C rdZMod11.inv2 *
        ((u0FPS rdZMod11 * u0FPS rdZMod11 - u1FPS rdZMod11 * u1FPS rdZMod11) * invRhoFPS rdZMod11))
        (FPS.C rdZMod11.inv2 * (FPS.C (2 : ZMod 11) * toFPS11 8 17 f0W)) :=
      (FPS.EqUpTo.refl _).mul h1
    have hL : FPS.C rdZMod11.inv2 *
        ((u0FPS rdZMod11 * u0FPS rdZMod11 - u1FPS rdZMod11 * u1FPS rdZMod11) * invRhoFPS rdZMod11) =
        f0FPS rdZMod11 0 := by unfold f0FPS; ring
    have hR : FPS.C rdZMod11.inv2 * (FPS.C (2 : ZMod 11) * toFPS11 8 17 f0W) = toFPS11 8 17 f0W := by
      rw [← mul_assoc, ← FPS.C_mul, show rdZMod11.inv2 * (2 : ZMod 11) = 1 by decide, FPS.C_one, one_mul]
    rwa [hL, hR] at h2
  have hf1 : FPS.EqUpTo 8 (f0FPS rdZMod11 1) (toFPS11 8 17 f1W) := by
    have hu01 := (hu0.mul hu1).trans
      (checkMulSeries_spec le_rfl le_rfl le_rfl le_rfl (by decide) hv_u0 hv_u1 hv_u0u1 hm_u0u1)
    exact (hu01.mul hinv).trans
      (checkMulSeries_spec le_rfl le_rfl le_rfl le_rfl (by decide) hv_u0u1 hv_inv hv_f1 hm_f1)
  have hf2 : FPS.EqUpTo 8 (f0FPS rdZMod11 2) (toFPS11 8 17 f2W) := by
    refine ((FPS.EqUpTo.refl _).mul hrho).trans fun ⟨a, b, c⟩ habc => ?_
    simp only [MI3.deg] at habc
    have h := checkEqSeries_spec (by decide) f2W _ hm_f2 a b c habc
    have h8 : rdZMod11.s3 * rdZMod11.inv2 = (8 : ZMod 11) := by decide
    simp [FPS.C_mul_coeff, h8, toFPS11, MI3.deg, habc, h]
  fin_cases r <;> [exact hf0; exact hf1; exact hf2; exact hf3]

-- ============================================================================
-- Section 4B: Verify Degree-6 `ANumW, FNumW, detAW, BSlotW` and `detAVal, discSymbolVal`
-- ============================================================================

private lemma valid_deg6 :
    (allRange (fun r => allRange (fun c =>
       checkSeriesValid 6 13 (ANumW r c) &&
       checkSeriesValid 6 13 (LW r c) &&
       checkSeriesValid 6 13 (UW r c)) 4 0 4) 4 0 4 &&
     allRange (fun r => allRange (fun c =>
       checkSeriesValid 6 13 (FNumW r c) &&
       checkSeriesValid 6 13 (BPivW r c)) 4 0 2) 4 0 4 &&
     checkSeriesValid 6 13 u01W &&
     checkSeriesValid 6 13 u23W &&
     checkSeriesValid 6 13 detAW) = true := by decide

private def slotD2Formula11 (r s a b c : ℕ) : ℕ :=
  let S := match r with | 0 => f0W | 1 => f1W | 2 => f2W | _ => f3W
  match s with
  | 0 => (a + 2) * (a + 1) * decS 17 S (a + 2) b c
  | 1 => 2 * (a + 1) * (b + 1) * decS 17 S (a + 1) (b + 1) c
  | 2 => 2 * (a + 1) * (c + 1) * decS 17 S (a + 1) b (c + 1)
  | 3 => (b + 2) * (b + 1) * decS 17 S a (b + 2) c
  | 4 => 2 * (b + 1) * (c + 1) * decS 17 S a (b + 1) (c + 1)
  | _ => (c + 2) * (c + 1) * decS 17 S a b (c + 2)

private def pivColNat : ℕ → ℕ | 0 => 0 | 1 => 1 | 2 => 3 | _ => 5
private def freeColNat : ℕ → ℕ | 0 => 2 | _ => 4

private lemma check_AF_deg6 :
    (allRange (fun r => allRange (fun b =>
       checkEqSeries 6 13 (ANumW r b) (slotD2Formula11 r (pivColNat b))) 4 0 4) 4 0 4 &&
     allRange (fun r => allRange (fun c =>
       checkEqSeries 6 13 (FNumW r c) (slotD2Formula11 r (freeColNat c))) 4 0 2) 4 0 4) = true := by
  decide

private lemma check_LU_deg6 :
    (allRange (fun r => allRange (fun c =>
       allRange (fun a => checkSliceMod11 (6 - a) 13
         (mulSl (LW r 0) (UW 0 c) a + mulSl (LW r 1) (UW 1 c) a +
          mulSl (LW r 2) (UW 2 c) a + mulSl (LW r 3) (UW 3 c) a)
         (ANumW r c a)) 4 0 7) 4 0 4) 4 0 4 &&
     checkMulSeries 6 13 (UW 0 0) (UW 1 1) u01W &&
     checkMulSeries 6 13 (UW 2 2) (UW 3 3) u23W &&
     checkMulSeries 6 13 u01W u23W detAW) = true := by decide

private lemma check_LU_tri :
    (allRange (fun i => allRange (fun j =>
       if i == j then (LW i j 0 == 1) && allRange (fun a => LW i j (a + 1) == 0) 4 0 6
       else if i < j then allRange (fun a => LW i j a == 0) 4 0 7
       else true) 4 0 4) 4 0 4 &&
     allRange (fun i => allRange (fun j =>
       if j < i then allRange (fun a => UW i j a == 0) 4 0 7
       else true) 4 0 4) 4 0 4) = true := by decide

private lemma check_cramer_deg6 :
    allRange (fun r => allRange (fun c =>
      allRange (fun a => checkSliceMod11 (6 - a) 13
        (mulSl (ANumW r 0) (BPivW 0 c) a + mulSl (ANumW r 1) (BPivW 1 c) a +
         mulSl (ANumW r 2) (BPivW 2 c) a + mulSl (ANumW r 3) (BPivW 3 c) a +
         mulSl detAW (FNumW r c) a)
        0) 4 0 7) 4 0 2) 4 0 4 = true := by decide

private def BSlotW (s c : ℕ) : ℕ → ℕ :=
  match s with
  | 0 => BPivW 0 c
  | 1 => BPivW 1 c
  | 2 => if c = 0 then detAW else fun _ => 0
  | 3 => BPivW 2 c
  | 4 => if c = 1 then detAW else fun _ => 0
  | _ => BPivW 3 c

private lemma valid_zero6 : checkSeriesValid 6 13 (fun _ => 0) = true := by decide

private lemma IINum_mod11_eq (r : Fin 4) (s : Fin 6) (S : ℕ → ℕ)
    (hchk : checkEqSeries 6 13 S (slotD2Formula11 r.val s.val) = true) :
    FPS.EqUpTo 6 (IINumFPS rdZMod11 r s) (toFPS11 6 13 S) := by
  have hf := f0FPS_mod11_eq r
  have hD2 : FPS.EqUpTo 6 (IINumFPS rdZMod11 r s)
      (FPS.C (slotMult3 s : ZMod 11) *
        FPS.D (slotPair3 s).1 (FPS.D (slotPair3 s).2 (toFPS11 8 17 (f0WVec r)))) :=
    (FPS.EqUpTo.refl _).mul ((hf.D (slotPair3 s).2).D (slotPair3 s).1)
  refine hD2.trans fun ⟨a, b, c⟩ habc => ?_
  simp only [MI3.deg] at habc
  have h1 := checkEqSeries_spec (by decide) S (slotD2Formula11 r.val s.val) hchk a b c habc
  simp only [toFPS11, MI3.deg, habc, ↓reduceIte, h1, FPS.C_mul_coeff]
  fin_cases r <;> fin_cases s <;>
    simp [slotMult3, slotPair3, FPS.D, slotD2Formula11, f0WVec,
      show a + 2 + b + c ≤ 8 by omega, show a + 1 + (b + 1) + c ≤ 8 by omega,
      show a + 1 + b + (c + 1) ≤ 8 by omega, show a + (b + 2) + c ≤ 8 by omega,
      show a + (b + 1) + (c + 1) ≤ 8 by omega, show a + b + (c + 2) ≤ 8 by omega] <;>
    ring

private lemma deg6_certs_mod11 :
    (∀ r b : Fin 4, FPS.EqUpTo 6 (ANumFPS rdZMod11 r b) (toFPS11 6 13 (ANumW r.val b.val))) ∧
    (∀ r : Fin 4, ∀ c : Fin 2, FPS.EqUpTo 6 (FNumFPS rdZMod11 r c) (toFPS11 6 13 (FNumW r.val c.val))) ∧
    FPS.EqUpTo 6 (detAFPS rdZMod11) (toFPS11 6 13 detAW) ∧
    (∀ s : Fin 6, ∀ c : Fin 2, FPS.EqUpTo 6 (BNumFPS rdZMod11 s c) (toFPS11 6 13 (BSlotW s.val c.val))) := by
  have hv := valid_deg6
  simp only [Bool.and_eq_true] at hv
  rcases hv with ⟨⟨⟨⟨hv_ALU, hv_FB⟩, hv_u01⟩, hv_u23⟩, hv_detA⟩
  have hvA (r c : Fin 4) : checkSeriesValid 6 13 (ANumW r.val c.val) = true := by
    have h1 := allRange_spec _ 4 0 4 hv_ALU r.val r.isLt
    have h2 := allRange_spec _ 4 0 4 h1 c.val c.isLt
    simp only [zero_add, Bool.and_eq_true] at h2; exact h2.1.1
  have hvL (r c : Fin 4) : checkSeriesValid 6 13 (LW r.val c.val) = true := by
    have h1 := allRange_spec _ 4 0 4 hv_ALU r.val r.isLt
    have h2 := allRange_spec _ 4 0 4 h1 c.val c.isLt
    simp only [zero_add, Bool.and_eq_true] at h2; exact h2.1.2
  have hvU (r c : Fin 4) : checkSeriesValid 6 13 (UW r.val c.val) = true := by
    have h1 := allRange_spec _ 4 0 4 hv_ALU r.val r.isLt
    have h2 := allRange_spec _ 4 0 4 h1 c.val c.isLt
    simp only [zero_add, Bool.and_eq_true] at h2; exact h2.2
  have hvF (r : Fin 4) (c : Fin 2) : checkSeriesValid 6 13 (FNumW r.val c.val) = true := by
    have h1 := allRange_spec _ 4 0 4 hv_FB r.val r.isLt
    have h2 := allRange_spec _ 4 0 2 h1 c.val c.isLt
    simp only [zero_add, Bool.and_eq_true] at h2; exact h2.1
  have hvB (r : Fin 4) (c : Fin 2) : checkSeriesValid 6 13 (BPivW r.val c.val) = true := by
    have h1 := allRange_spec _ 4 0 4 hv_FB r.val r.isLt
    have h2 := allRange_spec _ 4 0 2 h1 c.val c.isLt
    simp only [zero_add, Bool.and_eq_true] at h2; exact h2.2
  have hAF := check_AF_deg6
  simp only [Bool.and_eq_true] at hAF
  have hA_eq (r b : Fin 4) : FPS.EqUpTo 6 (ANumFPS rdZMod11 r b) (toFPS11 6 13 (ANumW r.val b.val)) := by
    have h1 := allRange_spec _ 4 0 4 hAF.1 r.val r.isLt
    have h2 := allRange_spec _ 4 0 4 h1 b.val b.isLt
    simp only [zero_add] at h2
    have hpc : pivColNat b.val = (pivCols4 b).val := by fin_cases b <;> rfl
    rw [hpc] at h2
    exact IINum_mod11_eq r (pivCols4 b) (ANumW r.val b.val) h2
  have hF_eq (r : Fin 4) (c : Fin 2) : FPS.EqUpTo 6 (FNumFPS rdZMod11 r c) (toFPS11 6 13 (FNumW r.val c.val)) := by
    have h1 := allRange_spec _ 4 0 4 hAF.2 r.val r.isLt
    have h2 := allRange_spec _ 4 0 2 h1 c.val c.isLt
    simp only [zero_add] at h2
    have hfc : freeColNat c.val = (freeCols2 c).val := by fin_cases c <;> rfl
    rw [hfc] at h2
    exact IINum_mod11_eq r (freeCols2 c) (FNumW r.val c.val) h2
  -- LU factorization ⇒ `detAFPS rdZMod11 ≡ detAW`
  have hLU_chk := check_LU_deg6
  simp only [Bool.and_eq_true] at hLU_chk
  rcases hLU_chk with ⟨⟨⟨hLU_mat, hu01_chk⟩, hu23_chk⟩, hdetA_chk⟩
  have htri := check_LU_tri
  simp only [Bool.and_eq_true] at htri
  let LMat : Matrix (Fin 4) (Fin 4) (FPS (ZMod 11)) := Matrix.of fun i j =>
    if i = j then 1 else if i < j then 0 else toFPS11 6 13 (LW i.val j.val)
  let UMat : Matrix (Fin 4) (Fin 4) (FPS (ZMod 11)) := Matrix.of fun i j =>
    if j < i then 0 else toFPS11 6 13 (UW i.val j.val)
  have hL_eq_toFPS (i j : Fin 4) : LMat i j = toFPS11 6 13 (LW i.val j.val) := by
    have h1 := allRange_spec _ 4 0 4 htri.1 i.val i.isLt
    have h2 := allRange_spec _ 4 0 4 h1 j.val j.isLt
    simp only [zero_add] at h2
    dsimp only [LMat, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, beq_self_eq_true, Bool.and_eq_true, beq_iff_eq] at h2 ⊢
      ext ⟨a, b, c⟩
      simp only [FPS.one_coeff, MI3.zero, toFPS11, MI3.deg]
      by_cases habc : a + b + c ≤ 6
      · simp only [habc, ↓reduceIte]
        by_cases ha : a = 0
        · subst ha
          by_cases hbc : b = 0 ∧ c = 0
          · rcases hbc with ⟨rfl, rfl⟩; simp [decS, h2.1, show 1 % B16 = 1 by decide]
          · have hne : ((0, b, c) : MI3) ≠ (0, 0, 0) := fun h => hbc ⟨(Prod.mk.inj (Prod.mk.inj h).2).1, (Prod.mk.inj (Prod.mk.inj h).2).2⟩
            have hlt : 1 < B16 ^ (b + 13 * c) := one_lt_pow₀ (by decide) (by omega)
            simp [hne, decS, h2.1, Nat.div_eq_of_lt hlt]
        · have hne : ((a, b, c) : MI3) ≠ (0, 0, 0) := fun h => ha (Prod.mk.inj h).1
          have ha0 := allRange_spec _ 4 0 6 h2.2 (a - 1) (by omega)
          simp only [zero_add, beq_iff_eq, show a - 1 + 1 = a by omega] at ha0
          simp [hne, decS, ha0]
      · simp only [habc, ↓reduceIte]
        have hne : ((a, b, c) : MI3) ≠ (0, 0, 0) := fun h => by
          rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; omega
        simp [hne]
    · have hne : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
      simp only [hij, ↓reduceIte, hne, Bool.false_eq_true] at h2 ⊢
      by_cases hlt : i < j
      · have hlt' : i.val < j.val := hlt
        simp only [hlt, hlt', ↓reduceIte] at h2 ⊢
        ext ⟨a, b, c⟩
        simp only [FPS.zero_coeff, toFPS11, MI3.deg]
        by_cases habc : a + b + c ≤ 6
        · have ha0 := allRange_spec _ 4 0 7 h2 a (by omega)
          simp only [zero_add, beq_iff_eq] at ha0
          simp [habc, decS, ha0]
        · simp [habc]
      · simp [hlt]
  have hU_eq_toFPS (i j : Fin 4) : UMat i j = toFPS11 6 13 (UW i.val j.val) := by
    have h1 := allRange_spec _ 4 0 4 htri.2 i.val i.isLt
    have h2 := allRange_spec _ 4 0 4 h1 j.val j.isLt
    simp only [zero_add] at h2
    dsimp only [UMat, Matrix.of_apply]
    by_cases hlt : j < i
    · have hlt' : j.val < i.val := hlt
      simp only [hlt, hlt', ↓reduceIte] at h2 ⊢
      ext ⟨a, b, c⟩
      simp only [FPS.zero_coeff, toFPS11, MI3.deg]
      by_cases habc : a + b + c ≤ 6
      · have ha0 := allRange_spec _ 4 0 7 h2 a (by omega)
        simp only [zero_add, beq_iff_eq] at ha0
        simp [habc, decS, ha0]
      · simp [habc]
    · simp [hlt]
  have hLU_eq (r c : Fin 4) : FPS.EqUpTo 6 ((LMat * UMat) r c) (ANumFPS rdZMod11 r c) := by
    have h1 := allRange_spec _ 4 0 4 hLU_mat r.val r.isLt
    have h2 := allRange_spec _ 4 0 4 h1 c.val c.isLt
    simp only [zero_add] at h2
    have hlc := checkLinComb_spec (d := 6) (k₁ := 4) (k₂ := 0) (by decide) (by decide) (by decide)
      (S₁ := fun m => LW r.val m.val) (T₁ := fun m => UW m.val c.val)
      (S₂ := Fin.elim0) (T₂ := Fin.elim0) (R := ANumW r.val c.val)
      (fun m => hvL r m) (fun m => hvU m c) (fun m => Fin.elim0 m) (fun m => Fin.elim0 m)
      (hvA r c) (by simpa [Fin.sum_univ_four, add_zero] using h2)
    have hlhs : (LMat * UMat) r c =
        ∑ m : Fin 4, toFPS11 6 13 (LW r.val m.val) * toFPS11 6 13 (UW m.val c.val) := by
      simp only [Matrix.mul_apply, hL_eq_toFPS, hU_eq_toFPS]
    have hrhs : toFPS11 6 13 (ANumW r.val c.val) +
        (∑ m : Fin 0, toFPS11 6 13 (Fin.elim0 m) * toFPS11 6 13 (Fin.elim0 m)) =
        toFPS11 6 13 (ANumW r.val c.val) := by simp
    rw [hlhs]
    rw [hrhs] at hlc
    exact hlc.trans (hA_eq r c).symm
  have hdet_prod : FPS.EqUpTo 6 (detAFPS rdZMod11) (UMat 0 0 * UMat 1 1 * UMat 2 2 * UMat 3 3) :=
    FPS.det_lu_upTo (fun i => by simp [LMat]) (fun i j hij => by simp [LMat, hij, ne_of_lt hij])
      (fun i j hij => by simp [UMat, hij]) hLU_eq
  have hu01_eq : FPS.EqUpTo 6 (UMat 0 0 * UMat 1 1) (toFPS11 6 13 u01W) := by
    rw [hU_eq_toFPS 0 0, hU_eq_toFPS 1 1]
    exact checkMulSeries_spec le_rfl le_rfl (by decide) (by decide) (by decide)
      (hvU 0 0) (hvU 1 1) hv_u01 hu01_chk
  have hu23_eq : FPS.EqUpTo 6 (UMat 2 2 * UMat 3 3) (toFPS11 6 13 u23W) := by
    rw [hU_eq_toFPS 2 2, hU_eq_toFPS 3 3]
    exact checkMulSeries_spec le_rfl le_rfl (by decide) (by decide) (by decide)
      (hvU 2 2) (hvU 3 3) hv_u23 hu23_chk
  have hdetA_eq : FPS.EqUpTo 6 (detAFPS rdZMod11) (toFPS11 6 13 detAW) := by
    have hmul : UMat 0 0 * UMat 1 1 * UMat 2 2 * UMat 3 3 =
        (UMat 0 0 * UMat 1 1) * (UMat 2 2 * UMat 3 3) := by ring
    rw [hmul] at hdet_prod
    exact hdet_prod.trans ((hu01_eq.mul hu23_eq).trans
      (checkMulSeries_spec le_rfl le_rfl (by decide) (by decide) (by decide)
        hv_u01 hv_u23 hv_detA hdetA_chk))
  -- Cramer uniqueness ⇒ `BNumFPS rdZMod11 s c ≡ BSlotW s c`
  have hdetA0 : (detAFPS rdZMod11).coeff MI3.zero = 10 := by
    rw [hdetA_eq MI3.zero (by decide)]
    decide
  have hdetA_unit : IsUnit ((ANumFPS rdZMod11).det.coeff MI3.zero) := by
    change IsUnit ((detAFPS rdZMod11).coeff MI3.zero)
    rw [hdetA0]; exact isUnit_iff_exists_inv.mpr ⟨10, by decide⟩
  let BMat : Matrix (Fin 4) (Fin 2) (FPS (ZMod 11)) :=
    Matrix.of fun a c => toFPS11 6 13 (BPivW a.val c.val)
  have hAB_zero (r : Fin 4) (c : Fin 2) :
      FPS.EqUpTo 6 ((ANumFPS rdZMod11 * BMat) r c + (ANumFPS rdZMod11).det * FNumFPS rdZMod11 r c) 0 := by
    have h1 := allRange_spec _ 4 0 4 check_cramer_deg6 r.val r.isLt
    have h2 := allRange_spec _ 4 0 2 h1 c.val c.isLt
    simp only [zero_add] at h2
    let S₁ : Fin 5 → ℕ → ℕ := fun m =>
      match m with
      | 0 => ANumW r.val 0 | 1 => ANumW r.val 1 | 2 => ANumW r.val 2
      | 3 => ANumW r.val 3 | 4 => detAW
    let T₁ : Fin 5 → ℕ → ℕ := fun m =>
      match m with
      | 0 => BPivW 0 c.val | 1 => BPivW 1 c.val | 2 => BPivW 2 c.val
      | 3 => BPivW 3 c.val | 4 => FNumW r.val c.val
    have hS₁ (m : Fin 5) : checkSeriesValid 6 13 (S₁ m) = true := by
      fin_cases m <;> [exact hvA r 0; exact hvA r 1; exact hvA r 2; exact hvA r 3; exact hv_detA]
    have hT₁ (m : Fin 5) : checkSeriesValid 6 13 (T₁ m) = true := by
      fin_cases m <;> [exact hvB 0 c; exact hvB 1 c; exact hvB 2 c; exact hvB 3 c; exact hvF r c]
    have hlc := checkLinComb_spec (d := 6) (k₁ := 5) (k₂ := 0) (by decide) (by decide) (by decide)
      (S₁ := S₁) (T₁ := T₁) (S₂ := Fin.elim0) (T₂ := Fin.elim0) (R := fun _ => 0)
      hS₁ hT₁ (fun m => Fin.elim0 m) (fun m => Fin.elim0 m) valid_zero6
      (by simpa [S₁, T₁, Fin.sum_univ_five, add_zero] using h2)
    have hz : toFPS11 6 13 (fun _ => 0) +
        (∑ m : Fin 0, toFPS11 6 13 (Fin.elim0 m) * toFPS11 6 13 (Fin.elim0 m)) = 0 := by
      ext α; simp [toFPS11, decS]
    rw [hz] at hlc
    have hstep : FPS.EqUpTo 6
        ((ANumFPS rdZMod11 * BMat) r c + (ANumFPS rdZMod11).det * FNumFPS rdZMod11 r c)
        (∑ m : Fin 5, toFPS11 6 13 (S₁ m) * toFPS11 6 13 (T₁ m)) := by
      simp only [Matrix.mul_apply, BMat, Matrix.of_apply, Fin.sum_univ_four, Fin.sum_univ_five, S₁, T₁]
      exact ((((hA_eq r 0).mul (FPS.EqUpTo.refl _)).add ((hA_eq r 1).mul (FPS.EqUpTo.refl _))).add
        ((hA_eq r 2).mul (FPS.EqUpTo.refl _))).add ((hA_eq r 3).mul (FPS.EqUpTo.refl _)) |>.add
        (hdetA_eq.mul (hF_eq r c))
    exact hstep.trans hlc
  have hBcram := FPS.cramer_unique_upTo hdetA_unit hAB_zero
  have hB_eq (s : Fin 6) (c : Fin 2) :
      FPS.EqUpTo 6 (BNumFPS rdZMod11 s c) (toFPS11 6 13 (BSlotW s.val c.val)) := by
    fin_cases s
    · exact (hBcram 0 c).symm
    · exact (hBcram 1 c).symm
    · fin_cases c
      · simpa [BNumFPS, BSlotW] using hdetA_eq
      · intro α _; simp [BNumFPS, BSlotW, toFPS11, decS]
    · exact (hBcram 2 c).symm
    · fin_cases c
      · intro α _; simp [BNumFPS, BSlotW, toFPS11, decS]
      · simpa [BNumFPS, BSlotW] using hdetA_eq
    · exact (hBcram 3 c).symm
  exact ⟨hA_eq, hF_eq, hdetA_eq, hB_eq⟩

lemma detAVal_mod11_eq : detAVal rdZMod11 = 10 := by
  have h := deg6_certs_mod11.2.2.1 MI3.zero (by decide)
  rw [detAVal, h]; decide

lemma discSymbolVal_mod11_eq : discSymbolVal rdZMod11 = 1 := by
  have hB := deg6_certs_mod11.2.2.2
  have hM (c : Fin 2) : symMatBVal rdZMod11 c =
      Matrix.of fun i j => (decS 13 (BSlotW (symId3 i j).val c.val) 0 0 0 : ZMod 11) := by
    ext i j
    have h := hB (symId3 i j) c MI3.zero (by decide)
    simpa [symMatBVal, toFPS11, MI3.zero, MI3.deg] using h
  unfold discSymbolVal cubicDisc
  rw [hM 0, hM 1]
  simp only [Matrix.det_fin_three, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  decide

-- ============================================================================
-- Section 4C: Verify Degree-5 `PW, QW` Match `PcoefFPS rdZMod11, QcoefFPS rdZMod11`
-- ============================================================================

private def DBSlotW (i s c : ℕ) : ℕ → ℕ :=
  match s with
  | 0 => DBPivW i 0 c
  | 1 => DBPivW i 1 c
  | 2 => if c = 0 then DdetAW i 0 else fun _ => 0
  | 3 => DBPivW i 2 c
  | 4 => if c = 1 then DdetAW i 0 else fun _ => 0
  | _ => DBPivW i 3 c

private lemma valid_deg5 :
    (allRange (fun i => checkSeriesValid 6 13 (DdetAW i 0) &&
       allRange (fun a => allRange (fun c =>
         checkSeriesValid 6 13 (DBPivW i a c)) 4 0 2) 4 0 4) 4 0 3 &&
     allRange (fun s => allRange (fun c => checkSeriesValid 5 13 (PW s c)) 4 0 2) 4 0 6 &&
     allRange (fun k => allRange (fun c => checkSeriesValid 5 13 (QW k c)) 4 0 2) 4 0 3) = true := by
  decide

private def derivFormula11 (i : ℕ) (S : ℕ → ℕ) (a b c : ℕ) : ℕ :=
  match i with
  | 0 => (a + 1) * decS 13 S (a + 1) b c
  | 1 => (b + 1) * decS 13 S a (b + 1) c
  | _ => (c + 1) * decS 13 S a b (c + 1)

private def symIdNat (i k : ℕ) : ℕ :=
  match i, k with
  | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 0, 2 => 2 | 2, 0 => 2
  | 1, 1 => 3 | 1, 2 => 4 | 2, 1 => 4 | _, _ => 5

private lemma check_deriv_deg5 :
    allRange (fun i =>
      checkEqSeries 5 13 (DdetAW i 0) (derivFormula11 i detAW) &&
      allRange (fun a => allRange (fun c =>
        checkEqSeries 5 13 (DBPivW i a c) (derivFormula11 i (BPivW a c))) 4 0 2) 4 0 4) 4 0 3 = true := by
  decide

private lemma check_PQ_deg5 :
    (allRange (fun s => allRange (fun c =>
       checkMulSeries 5 13 detAW (BSlotW s c) (PW s c)) 4 0 2) 4 0 6 &&
     allRange (fun k => allRange (fun c =>
       allRange (fun a => checkSliceMod11 (5 - a) 13
         (mulSl detAW (DBSlotW 0 (symIdNat 0 k) c) a +
          mulSl detAW (DBSlotW 1 (symIdNat 1 k) c) a +
          mulSl detAW (DBSlotW 2 (symIdNat 2 k) c) a)
         (QW k c a +
          mulSl (DdetAW 0 0) (BSlotW (symIdNat 0 k) c) a +
          mulSl (DdetAW 1 0) (BSlotW (symIdNat 1 k) c) a +
          mulSl (DdetAW 2 0) (BSlotW (symIdNat 2 k) c) a)) 4 0 6) 4 0 2) 4 0 3) = true := by
  decide

private lemma PQ_mod11_eq :
    (∀ k i : Fin 3, ∀ c : Fin 2,
      FPS.EqUpTo 5 (PcoefFPS rdZMod11 k i c) (toFPS11 5 13 (PW (symId3 i k).val c.val))) ∧
    (∀ k : Fin 3, ∀ c : Fin 2,
      FPS.EqUpTo 5 (QcoefFPS rdZMod11 k c) (toFPS11 5 13 (QW k.val c.val))) := by
  have hv6 := valid_deg6
  simp only [Bool.and_eq_true] at hv6
  rcases hv6 with ⟨⟨⟨⟨_, hv_FB⟩, _⟩, _⟩, hv_detA⟩
  have hvB (a : Fin 4) (c : Fin 2) : checkSeriesValid 6 13 (BPivW a.val c.val) = true := by
    have h1 := allRange_spec _ 4 0 4 hv_FB a.val a.isLt
    have h2 := allRange_spec _ 4 0 2 h1 c.val c.isLt
    simp only [zero_add, Bool.and_eq_true] at h2; exact h2.2
  have hvBSlot (s : Fin 6) (c : Fin 2) : checkSeriesValid 6 13 (BSlotW s.val c.val) = true := by
    fin_cases s
    · exact hvB 0 c
    · exact hvB 1 c
    · fin_cases c <;> [exact hv_detA; exact valid_zero6]
    · exact hvB 2 c
    · fin_cases c <;> [exact valid_zero6; exact hv_detA]
    · exact hvB 3 c
  have hv5 := valid_deg5
  simp only [Bool.and_eq_true] at hv5
  rcases hv5 with ⟨⟨hv_D, hv_P⟩, hv_Q⟩
  have hvDdetA (i : Fin 3) : checkSeriesValid 6 13 (DdetAW i.val 0) = true := by
    have h1 := allRange_spec _ 4 0 3 hv_D i.val i.isLt
    simp only [zero_add, Bool.and_eq_true] at h1; exact h1.1
  have hvDBPiv (i : Fin 3) (a : Fin 4) (c : Fin 2) : checkSeriesValid 6 13 (DBPivW i.val a.val c.val) = true := by
    have h1 := allRange_spec _ 4 0 3 hv_D i.val i.isLt
    simp only [zero_add, Bool.and_eq_true] at h1
    have h2 := allRange_spec _ 4 0 4 h1.2 a.val a.isLt
    have h3 := allRange_spec _ 4 0 2 h2 c.val c.isLt
    simpa [zero_add] using h3
  have hvDBSlot (i : Fin 3) (s : Fin 6) (c : Fin 2) : checkSeriesValid 6 13 (DBSlotW i.val s.val c.val) = true := by
    fin_cases s
    · exact hvDBPiv i 0 c
    · exact hvDBPiv i 1 c
    · fin_cases c <;> [exact hvDdetA i; exact valid_zero6]
    · exact hvDBPiv i 2 c
    · fin_cases c <;> [exact valid_zero6; exact hvDdetA i]
    · exact hvDBPiv i 3 c
  have hdetA_eq := deg6_certs_mod11.2.2.1
  have hB_eq := deg6_certs_mod11.2.2.2
  have hPQ := check_PQ_deg5
  simp only [Bool.and_eq_true] at hPQ
  -- `DdetAW` and `DBSlotW` match `FPS.D i` up to deg 5
  have hD_helper {S DS : ℕ → ℕ} (i : Fin 3) (h : checkEqSeries 5 13 DS (derivFormula11 i.val S) = true) :
      FPS.EqUpTo 5 (FPS.D i (toFPS11 6 13 S)) (toFPS11 6 13 DS) := by
    intro ⟨a, b, c⟩ habc
    simp only [MI3.deg] at habc
    have h1 := checkEqSeries_spec (by decide) DS (derivFormula11 i.val S) h a b c habc
    fin_cases i <;>
      simp [FPS.D, toFPS11, MI3.deg, show a + b + c ≤ 6 by omega,
        show a + 1 + b + c ≤ 6 by omega, show a + (b + 1) + c ≤ 6 by omega,
        show a + b + (c + 1) ≤ 6 by omega, h1, derivFormula11]
  have hDdetA_eq (i : Fin 3) : FPS.EqUpTo 5 (FPS.D i (detAFPS rdZMod11)) (toFPS11 6 13 (DdetAW i.val 0)) := by
    have h1 := allRange_spec _ 4 0 3 check_deriv_deg5 i.val i.isLt
    simp only [zero_add, Bool.and_eq_true] at h1
    exact (hdetA_eq.D i).trans (hD_helper i h1.1)
  have hDBSlot_eq (i : Fin 3) (s : Fin 6) (c : Fin 2) :
      FPS.EqUpTo 5 (FPS.D i (BNumFPS rdZMod11 s c)) (toFPS11 6 13 (DBSlotW i.val s.val c.val)) := by
    have h1 := allRange_spec _ 4 0 3 check_deriv_deg5 i.val i.isLt
    simp only [zero_add, Bool.and_eq_true] at h1
    have hPiv (a : Fin 4) : FPS.EqUpTo 5 (FPS.D i (toFPS11 6 13 (BPivW a.val c.val)))
        (toFPS11 6 13 (DBPivW i.val a.val c.val)) := by
      have h2 := allRange_spec _ 4 0 4 h1.2 a.val a.isLt
      have h3 := allRange_spec _ 4 0 2 h2 c.val c.isLt
      exact hD_helper i (by simpa [zero_add] using h3)
    refine ((hB_eq s c).D i).trans ?_
    fin_cases s
    · exact hPiv 0
    · exact hPiv 1
    · fin_cases c
      · exact hD_helper i h1.1
      · intro ⟨a, b, d⟩ habd; fin_cases i <;> simp [BSlotW, DBSlotW, FPS.D, toFPS11, decS]
    · exact hPiv 2
    · fin_cases c
      · intro ⟨a, b, d⟩ habd; fin_cases i <;> simp [BSlotW, DBSlotW, FPS.D, toFPS11, decS]
      · exact hD_helper i h1.1
    · exact hPiv 3
  -- `PcoefFPS`
  have hP_eq (k i : Fin 3) (c : Fin 2) :
      FPS.EqUpTo 5 (PcoefFPS rdZMod11 k i c) (toFPS11 5 13 (PW (symId3 i k).val c.val)) := by
    set s := symId3 i k
    have hvP : checkSeriesValid 5 13 (PW s.val c.val) = true := by
      have h1 := allRange_spec _ 4 0 6 hv_P s.val s.isLt
      have h2 := allRange_spec _ 4 0 2 h1 c.val c.isLt
      simpa [zero_add] using h2
    have hchk : checkMulSeries 5 13 detAW (BSlotW s.val c.val) (PW s.val c.val) = true := by
      have h1 := allRange_spec _ 4 0 6 hPQ.1 s.val s.isLt
      have h2 := allRange_spec _ 4 0 2 h1 c.val c.isLt
      simpa [zero_add] using h2
    exact ((hdetA_eq.mono (by decide)).mul ((hB_eq s c).mono (by decide))).trans
      (checkMulSeries_spec (by decide) (by decide) (by decide) (by decide) (by decide)
        hv_detA (hvBSlot s c) hvP hchk)
  -- `QcoefFPS`
  have hQ_eq (k : Fin 3) (c : Fin 2) :
      FPS.EqUpTo 5 (QcoefFPS rdZMod11 k c) (toFPS11 5 13 (QW k.val c.val)) := by
    have hvQ : checkSeriesValid 5 13 (QW k.val c.val) = true := by
      have h1 := allRange_spec _ 4 0 3 hv_Q k.val k.isLt
      have h2 := allRange_spec _ 4 0 2 h1 c.val c.isLt
      simpa [zero_add] using h2
    have hchk := allRange_spec _ 4 0 2 (allRange_spec _ 4 0 3 hPQ.2 k.val k.isLt) c.val c.isLt
    simp only [zero_add] at hchk
    have hsym0 : symIdNat 0 k.val = (symId3 0 k).val := by fin_cases k <;> rfl
    have hsym1 : symIdNat 1 k.val = (symId3 1 k).val := by fin_cases k <;> rfl
    have hsym2 : symIdNat 2 k.val = (symId3 2 k).val := by fin_cases k <;> rfl
    have hlc := checkLinComb_spec (d := 5) (k₁ := 3) (k₂ := 3) (by decide) (by decide) (by decide)
      (S₁ := fun _ => detAW) (T₁ := fun i => DBSlotW i.val (symId3 i k).val c.val)
      (S₂ := fun i => DdetAW i.val 0) (T₂ := fun i => BSlotW (symId3 i k).val c.val)
      (R := QW k.val c.val)
      (fun _ => hv_detA) (fun i => hvDBSlot i (symId3 i k) c)
      (fun i => hvDdetA i) (fun i => hvBSlot (symId3 i k) c) hvQ
      (by simpa [Fin.sum_univ_three, hsym0, hsym1, hsym2, add_assoc] using hchk)
    have hL : FPS.EqUpTo 5
        (∑ i : Fin 3, detAFPS rdZMod11 * FPS.D i (BNumFPS rdZMod11 (symId3 i k) c))
        (∑ i : Fin 3, toFPS11 6 13 detAW * toFPS11 6 13 (DBSlotW i.val (symId3 i k).val c.val)) :=
      FPS.EqUpTo.sum fun i _ => (hdetA_eq.mono (by decide)).mul (hDBSlot_eq i (symId3 i k) c)
    have hR : FPS.EqUpTo 5
        (∑ i : Fin 3, FPS.D i (detAFPS rdZMod11) * BNumFPS rdZMod11 (symId3 i k) c)
        (∑ i : Fin 3, toFPS11 6 13 (DdetAW i.val 0) * toFPS11 6 13 (BSlotW (symId3 i k).val c.val)) :=
      FPS.EqUpTo.sum fun i _ => (hDdetA_eq i).mul ((hB_eq (symId3 i k) c).mono (by decide))
    have hsub : QcoefFPS rdZMod11 k c =
        (∑ i : Fin 3, detAFPS rdZMod11 * FPS.D i (BNumFPS rdZMod11 (symId3 i k) c)) -
        (∑ i : Fin 3, FPS.D i (detAFPS rdZMod11) * BNumFPS rdZMod11 (symId3 i k) c) := by
      unfold QcoefFPS; rw [Finset.sum_sub_distrib]
    rw [hsub]
    intro α hα
    have h1 := (hL.trans hlc) α hα
    have h2 := hR α hα
    simp only [FPS.sub_coeff, FPS.add_coeff] at h1 ⊢
    rw [h1, h2]; ring
  exact ⟨hP_eq, hQ_eq⟩

-- ============================================================================
-- Section 4D: `168 × 168` Matrix Inversion Certificate `QNumVal rdZMod11 * QInv11 = 1`
-- ============================================================================

private def factNat : ℕ → ℕ
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 6 | 4 => 24 | 5 => 120 | _ => 1

private def chooseNat (n k : ℕ) : ℕ :=
  if k > n then 0 else factNat n / (factNat k * factNat (n - k))

private lemma factNat_eq (n : ℕ) (hn : n ≤ 5) : factNat n = n.factorial := by
  interval_cases n <;> decide

private lemma chooseNat_eq (n k : ℕ) (hn : n ≤ 5) (hk : k ≤ n) : chooseNat n k = n.choose k := by
  interval_cases n <;> interval_cases k <;> decide

private def miEntryNat (row : MI3 × ℕ) (col : MI3 × ℕ) : ℕ :=
  let (a0, a1, a2) := row.1; let k := row.2
  let (b0, b1, b2) := col.1; let c := col.2
  let tQ :=
    if b0 ≤ a0 ∧ b1 ≤ a1 ∧ b2 ≤ a2 then
      let g0 := a0 - b0; let g1 := a1 - b1; let g2 := a2 - b2
      let cc := chooseNat a0 b0 * chooseNat a1 b1 * chooseNat a2 b2
      let gf := factNat g0 * factNat g1 * factNat g2
      cc * gf * decS 13 (QW k c) g0 g1 g2
    else 0
  let tP0 :=
    if 0 < b0 ∧ b0 - 1 ≤ a0 ∧ b1 ≤ a1 ∧ b2 ≤ a2 then
      let g0 := a0 - (b0 - 1); let g1 := a1 - b1; let g2 := a2 - b2
      let cc := chooseNat a0 (b0 - 1) * chooseNat a1 b1 * chooseNat a2 b2
      let gf := factNat g0 * factNat g1 * factNat g2
      cc * gf * decS 13 (PW (symIdNat 0 k) c) g0 g1 g2
    else 0
  let tP1 :=
    if 0 < b1 ∧ b0 ≤ a0 ∧ b1 - 1 ≤ a1 ∧ b2 ≤ a2 then
      let g0 := a0 - b0; let g1 := a1 - (b1 - 1); let g2 := a2 - b2
      let cc := chooseNat a0 b0 * chooseNat a1 (b1 - 1) * chooseNat a2 b2
      let gf := factNat g0 * factNat g1 * factNat g2
      cc * gf * decS 13 (PW (symIdNat 1 k) c) g0 g1 g2
    else 0
  let tP2 :=
    if 0 < b2 ∧ b0 ≤ a0 ∧ b1 ≤ a1 ∧ b2 - 1 ≤ a2 then
      let g0 := a0 - b0; let g1 := a1 - b1; let g2 := a2 - (b2 - 1)
      let cc := chooseNat a0 b0 * chooseNat a1 b1 * chooseNat a2 (b2 - 1)
      let gf := factNat g0 * factNat g1 * factNat g2
      cc * gf * decS 13 (PW (symIdNat 2 k) c) g0 g1 g2
    else 0
  (tQ + tP0 + tP1 + tP2) % 11

private def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with | 0 => f 0 | k + 1 => f (k + 1)

private lemma forceNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

private def colIdxOf (b0 b1 b2 c : ℕ) : ℕ :=
  forceNat (b0 + b1 + b2) fun d =>
    2 * (d * (d + 1) * (d + 2) / 6 + (b0 * (d + 1) - b0 * (b0 - 1) / 2 + b1)) + c

private def miIdxOf (b0 b1 b2 : ℕ) : ℕ :=
  forceNat (b0 + b1 + b2) fun d =>
    d * (d + 1) * (d + 2) / 6 + (b0 * (d + 1) - b0 * (b0 - 1) / 2 + b1)

private def mi5Get (mi : ℕ) : MI3 :=
  forceNat (if mi < 1 then 0 else if mi < 4 then 1 else if mi < 10 then 2
            else if mi < 20 then 3 else if mi < 35 then 4 else 5) fun d =>
  forceNat (mi - d * (d + 1) * (d + 2) / 6) fun rem =>
  forceNat (if rem < d + 1 then 0
            else if rem < 2 * d + 1 then 1
            else if rem < 3 * d then 2
            else if rem < 4 * d - 2 then 3
            else if rem < 5 * d - 5 then 4
            else 5) fun a0 =>
  forceNat (rem - (a0 * (d + 1) - a0 * (a0 - 1) / 2)) fun a1 =>
  (a0, a1, d - a0 - a1)

private def keptRowIdxToAll (i : ℕ) : ℕ :=
  if i < 156 then i
  else if i < 161 then i + 1
  else if i < 163 then i + 2
  else i + 3

private def allRowsGet (r : ℕ) : MI3 × ℕ := (mi5Get (r / 3), r % 3)

private def rowDotFast (a0 a1 a2 k : ℕ) : ℕ :=
  let row := ((a0, a1, a2), k)
  sumRange (fun b0 =>
    sumRange (fun b1 =>
      sumRange (fun b2 =>
        if b0 + b1 + b2 ≤ a0 + a1 + a2 + 1 then
          let t0 := match miEntryNat row ((b0, b1, b2), 0) with
            | 0 => 0
            | v0 + 1 => (v0 + 1) * RPack (colIdxOf b0 b1 b2 0)
          let t1 := match miEntryNat row ((b0, b1, b2), 1) with
            | 0 => 0
            | v1 + 1 => (v1 + 1) * RPack (colIdxOf b0 b1 b2 1)
          t0 + t1
        else 0) 4 0 (a2 + 2)) 4 0 (a1 + 2)) 4 0 (a0 + 2)

-- Fast `by decide` checks on `flat_germ_three_data`!
private lemma check_valid_RQ :
    allRange (fun i =>
      checkBaseB 11 8 168 (RPack i) && checkBaseB 5000 8 168 (QuotPack i)) 8 0 168 = true := by
  decide

private lemma check_Q_rows_165 :
    allRange (fun i =>
      forceNat (keptRowIdxToAll i) fun r =>
      let m := allRowsGet r
      forceNat m.1.1 fun a0 =>
      forceNat m.1.2.1 fun a1 =>
      forceNat m.1.2.2 fun a2 =>
      forceNat m.2 fun k =>
      rowDotFast a0 a1 a2 k == B16 ^ i + 11 * QuotPack i) 8 0 165 = true := by
  decide

private lemma check_Q_rows_unit3 :
    ((RPack 124 == B16 ^ 165 + 11 * QuotPack 165) &&
     (RPack 166 == B16 ^ 166 + 11 * QuotPack 166) &&
     (RPack 167 == B16 ^ 167 + 11 * QuotPack 167)) = true := by
  decide

-- Small structural indexing lemmas linking `miIdxOf` / `mi5Get` to `leMI3List 6` / `keptRow` / `colOf`!
private lemma leMI3List6_get_idx :
    allRange (fun b0 => allRange (fun b1 => allRange (fun b2 =>
      (leMI3List 6)[miIdxOf b0 b1 b2]? == some (b0, b1, b2)) 4 0 (7 - b0 - b1)) 4 0 (7 - b0)) 4 0 7 = true := by
  decide

private lemma leMI3List5_get_mi5 :
    allRange (fun i => (leMI3List 5)[i]? == some (mi5Get i)) 6 0 56 = true := by
  decide

private lemma list_getElem_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (m : ℕ)
    (hm : 0 < m) (hflen : ∀ a ∈ l, (f a).length = m) (r : ℕ) (hr : r < l.length * m) :
    (l.flatMap f)[r]? = (l[r / m]?).bind fun a => (f a)[r % m]? := by
  induction l generalizing r with
  | nil => simp at hr
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_cons] at hr ⊢
    have hfx : (f x).length = m := hflen x (List.mem_cons_self ..)
    by_cases hrm : r < m
    · rw [List.getElem?_append_left (by omega), Nat.div_eq_of_lt hrm, Nat.mod_eq_of_lt hrm]; rfl
    · rw [List.getElem?_append_right (by omega), hfx]
      have hlt : r - m < xs.length * m := by
        have : (xs.length + 1) * m = xs.length * m + m := by ring
        omega
      rw [ih (fun a ha => hflen a (List.mem_cons_of_mem x ha)) (r - m) hlt]
      have hdiv : r / m = (r - m) / m + 1 := by
        have h1 : r = (r - m) + m := by omega
        conv_lhs => rw [h1, Nat.add_div_right _ hm]
      have hmod : r % m = (r - m) % m := by
        have h1 : r = (r - m) + m := by omega
        conv_lhs => rw [h1, Nat.add_mod_right]
      rw [hdiv, hmod]; rfl

private lemma colOf_colIdxOf {b0 b1 b2 : ℕ} (hdeg : b0 + b1 + b2 ≤ 6) (c : Fin 2) :
    ∃ hlt : colIdxOf b0 b1 b2 c.val < 168, colOf ⟨colIdxOf b0 b1 b2 c.val, hlt⟩ = ((b0, b1, b2), c) := by
  have hmi_get : (leMI3List 6)[miIdxOf b0 b1 b2]? = some (b0, b1, b2) := by
    have h0 := allRange_spec0 _ 4 7 leMI3List6_get_idx b0 (by omega)
    have h1 := allRange_spec0 _ 4 (7 - b0) h0 b1 (by omega)
    have h2 := allRange_spec0 _ 4 (7 - b0 - b1) h1 b2 (by omega)
    simpa using h2
  have hmi_lt : miIdxOf b0 b1 b2 < 84 := by
    by_contra hge
    have hnone : (leMI3List 6)[miIdxOf b0 b1 b2]? = none :=
      List.getElem?_eq_none (by rw [leMI3List_length_six]; omega)
    rw [hnone] at hmi_get; cases hmi_get
  have hci : colIdxOf b0 b1 b2 c.val = 2 * miIdxOf b0 b1 b2 + c.val := by
    unfold colIdxOf miIdxOf; simp only [forceNat_eq]
  have hcol_lt : colIdxOf b0 b1 b2 c.val < 168 := by rw [hci]; omega
  refine ⟨hcol_lt, ?_⟩
  have hflat := list_getElem_flatMap_const (leMI3List 6) (fun β => [(β, (0 : Fin 2)), (β, 1)]) 2
    (by decide) (fun _ _ => rfl) (colIdxOf b0 b1 b2 c.val) (by rw [leMI3List_length_six]; omega)
  have hdiv : colIdxOf b0 b1 b2 c.val / 2 = miIdxOf b0 b1 b2 := by rw [hci]; omega
  have hmod : colIdxOf b0 b1 b2 c.val % 2 = c.val := by rw [hci]; omega
  rw [hdiv, hmod, hmi_get] at hflat
  have hget : allColsList[colIdxOf b0 b1 b2 c.val]? = some ((b0, b1, b2), c) := by
    simpa [allColsList] using (by fin_cases c <;> simpa using hflat)
  have hget' : allColsList[colIdxOf b0 b1 b2 c.val]'(by rw [allColsList_length]; exact hcol_lt) =
      ((b0, b1, b2), c) := Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact hget)
  simpa [colOf] using hget'

private lemma allRowsList_get_eq (r : ℕ) (hr : r < 168) :
    allRowsList[r]? = some ((allRowsGet r).1, ⟨(allRowsGet r).2, by unfold allRowsGet; omega⟩) := by
  have hflat := list_getElem_flatMap_const (leMI3List 5) (fun α => [(α, (0 : Fin 3)), (α, 1), (α, 2)]) 3
    (by decide) (fun _ _ => rfl) r (by rw [leMI3List_length_five]; omega)
  have hmi := allRange_spec _ 6 0 56 leMI3List5_get_mi5 (r / 3) (by omega)
  simp only [zero_add, beq_iff_eq] at hmi
  rw [hmi] at hflat
  change ((leMI3List 5).flatMap fun α => [(α, (0 : Fin 3)), (α, 1), (α, 2)])[r]? = _
  rw [hflat]
  have hmod : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · simp [allRowsGet, h0]
  · simp [allRowsGet, h1]
  · simp [allRowsGet, h2]

private lemma keptRow_eq_allRowsGet (i : Fin 165) :
    (keptRow i).1 = (allRowsGet (keptRowIdxToAll i.val)).1 ∧
    (keptRow i).2.val = (allRowsGet (keptRowIdxToAll i.val)).2 := by
  -- Express `allRowsList` as `(List.range 168).map f` and filter explicitly!
  let f (r : ℕ) : MI3 × Fin 3 := ((allRowsGet r).1, ⟨(allRowsGet r).2, by unfold allRowsGet; omega⟩)
  have hall_len : allRowsList.length = 168 := by
    unfold allRowsList
    simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, smul_eq_mul, leMI3List_length_five]
  have hall_eq : allRowsList = (List.range 168).map f := by
    refine List.ext_getElem (by simp [hall_len]) fun r hr1 _ => ?_
    have h1 := allRowsList_get_eq r (by omega)
    rw [List.getElem?_eq_getElem hr1] at h1
    simp [Option.some.inj h1, f]
  have hdrop_idx : allRange (fun r => isDroppedRow (f r) == (r == 156 || r == 162 || r == 165)) 8 0 168 = true := by
    decide
  have hfilt : keptRowsList = ((List.range 168).filter fun r => !(r == 156 || r == 162 || r == 165)).map f := by
    unfold keptRowsList
    rw [hall_eq, List.filter_map]
    refine congrArg (List.map f) ?_
    refine List.filter_congr fun r hr => ?_
    have hr' : r < 168 := List.mem_range.mp hr
    have h := allRange_spec _ 8 0 168 hdrop_idx r hr'
    simp only [zero_add, beq_iff_eq] at h
    simp [Function.comp, h]
  have hidx_eq : ((List.range 168).filter fun r => !(r == 156 || r == 162 || r == 165)) =
      (List.range 165).map keptRowIdxToAll := by
    -- Split `List.range 168` into `[0..155] ++ [156] ++ [157..161] ++ [162] ++ [163..164] ++ [165] ++ [166..167]`!
    have h168 : List.range 168 =
        List.range 156 ++ ([156] ++ (List.range 5).map (157 + ·) ++ [162] ++
        (List.range 2).map (163 + ·) ++ [165] ++ (List.range 2).map (166 + ·)) := by
      rw [show (168 : ℕ) = 166 + 2 by decide, List.range_add,
          show (166 : ℕ) = 165 + 1 by decide, List.range_add,
          show (165 : ℕ) = 163 + 2 by decide, List.range_add,
          show (163 : ℕ) = 162 + 1 by decide, List.range_add,
          show (162 : ℕ) = 157 + 5 by decide, List.range_add,
          show (157 : ℕ) = 156 + 1 by decide, List.range_add]
      simp [List.range_one, List.append_assoc]
    have h165 : List.range 165 =
        List.range 156 ++ ((List.range 5).map (156 + ·) ++
        (List.range 2).map (161 + ·) ++ (List.range 2).map (163 + ·)) := by
      rw [show (165 : ℕ) = 163 + 2 by decide, List.range_add,
          show (163 : ℕ) = 161 + 2 by decide, List.range_add,
          show (161 : ℕ) = 156 + 5 by decide, List.range_add]
      simp only [List.append_assoc]
    rw [h168, h165, List.filter_append, List.map_append]
    have h1 : (List.range 156).filter (fun r => !(r == 156 || r == 162 || r == 165)) = List.range 156 :=
      List.filter_eq_self.mpr fun r hr => by have := List.mem_range.mp hr; simp; omega
    have h2 : (List.range 156).map keptRowIdxToAll = List.range 156 := by
      conv_rhs => rw [← List.map_id (List.range 156)]
      exact List.map_congr_left fun r hr => by have := List.mem_range.mp hr; simp [keptRowIdxToAll, this]
    rw [h1, h2]
    exact congrArg (List.range 156 ++ ·) (by decide)
  rw [hidx_eq, List.map_map] at hfilt
  have hget : keptRow i = f (keptRowIdxToAll i.val) := by
    unfold keptRow
    have h1 : keptRowsList[i.val]'(by rw [keptRowsList_length]; exact i.isLt) =
        f (keptRowIdxToAll i.val) := by
      simp [hfilt]
    exact h1
  rw [hget]; exact ⟨rfl, rfl⟩

/-- Main `ZMod 11` nonsingularity theorem: `QNumVal rdZMod11` has an explicit right inverse! -/
theorem QNumVal_mod11_det_ne_zero : (QNumVal rdZMod11).det ≠ 0 := by
  let QInv11 : Matrix (Fin 168) (Fin 168) (ZMod 11) :=
    Matrix.of fun k j => (((RPack k.val / B16 ^ j.val) % B16 : ℕ) : ZMod 11)
  have hRQ_valid (i : Fin 168) :
      checkBaseB 11 8 168 (RPack i.val) = true ∧ checkBaseB 5000 8 168 (QuotPack i.val) = true := by
    have h := allRange_spec _ 8 0 168 check_valid_RQ i.val i.isLt
    simp only [zero_add, Bool.and_eq_true] at h
    exact h
  have hR_spec (k : Fin 168) := checkBaseB_spec (by decide : 11 ≤ B16) 8 168 (RPack k.val) (hRQ_valid k).1
  have hQuot_spec (i : Fin 168) := checkBaseB_spec (by decide : 5000 ≤ B16) 8 168 (QuotPack i.val) (hRQ_valid i).2
  -- First connect `miEntryNat` to `MEntryVal rdZMod11`!
  have hEntry_eq (i : Fin 165) (j : Fin 168) :
      (miEntryNat ((keptRow i).1, (keptRow i).2.val) ((colOf j).1, (colOf j).2.val) : ZMod 11) =
        MEntryVal rdZMod11 (keptRow i) (colOf j) := by
    rcases hrow : keptRow i with ⟨⟨a0, a1, a2⟩, k⟩
    rcases hcol : colOf j with ⟨⟨b0, b1, b2⟩, c⟩
    have hdeg_a : a0 + a1 + a2 ≤ 5 := by
      have := keptRow_deg_le i; rw [hrow] at this; exact this
    have hP := PQ_mod11_eq.1
    have hQ := PQ_mod11_eq.2
    have hsym0 : symIdNat 0 k.val = (symId3 0 k).val := by fin_cases k <;> rfl
    have hsym1 : symIdNat 1 k.val = (symId3 1 k).val := by fin_cases k <;> rfl
    have hsym2 : symIdNat 2 k.val = (symId3 2 k).val := by fin_cases k <;> rfl
    unfold miEntryNat MEntryVal
    simp only [ZMod.natCast_mod, Nat.cast_add, Fin.sum_univ_three, hsym0, hsym1, hsym2]
    -- Show Q term + 3 P terms agree in `ZMod 11`
    have hQ_t :
        ((if b0 ≤ a0 ∧ b1 ≤ a1 ∧ b2 ≤ a2 then
          chooseNat a0 b0 * chooseNat a1 b1 * chooseNat a2 b2 *
          (factNat (a0 - b0) * factNat (a1 - b1) * factNat (a2 - b2)) *
          decS 13 (QW k.val c.val) (a0 - b0) (a1 - b1) (a2 - b2) else 0 : ℕ) : ZMod 11) =
        if MI3.le (b0, b1, b2) (a0, a1, a2) then
          (MI3.choose (a0, a1, a2) (b0, b1, b2) : ZMod 11) *
          ((MI3.sub (a0, a1, a2) (b0, b1, b2)).fact : ZMod 11) *
          (QcoefFPS rdZMod11 k c).coeff (MI3.sub (a0, a1, a2) (b0, b1, b2))
        else 0 := by
      have hiff : (b0 ≤ a0 ∧ b1 ≤ a1 ∧ b2 ≤ a2) ↔ MI3.le (b0, b1, b2) (a0, a1, a2) = true := by
        simp [MI3.le, and_assoc]
      by_cases hle : b0 ≤ a0 ∧ b1 ≤ a1 ∧ b2 ≤ a2
      · simp only [hle, hiff.mp hle, and_self, ↓reduceIte]
        rcases hle with ⟨h0, h1, h2⟩
        have hq := hQ k c (a0 - b0, a1 - b1, a2 - b2) (by simp only [MI3.deg]; omega)
        simp only [toFPS11, MI3.deg, show a0 - b0 + (a1 - b1) + (a2 - b2) ≤ 5 by omega, ↓reduceIte] at hq
        simp only [MI3.choose, MI3.sub, MI3.fact, hq, chooseNat_eq a0 b0 (by omega) h0,
          chooseNat_eq a1 b1 (by omega) h1, chooseNat_eq a2 b2 (by omega) h2,
          factNat_eq (a0 - b0) (by omega), factNat_eq (a1 - b1) (by omega),
          factNat_eq (a2 - b2) (by omega), Nat.cast_mul]
      · simp only [hle, mt hiff.mpr hle, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]
    have hP0_t :
        ((if 0 < b0 ∧ b0 - 1 ≤ a0 ∧ b1 ≤ a1 ∧ b2 ≤ a2 then
          chooseNat a0 (b0 - 1) * chooseNat a1 b1 * chooseNat a2 b2 *
          (factNat (a0 - (b0 - 1)) * factNat (a1 - b1) * factNat (a2 - b2)) *
          decS 13 (PW (symId3 0 k).val c.val) (a0 - (b0 - 1)) (a1 - b1) (a2 - b2) else 0 : ℕ) : ZMod 11) =
        if 0 < b0 ∧ MI3.le (MI3.sub (b0, b1, b2) (MI3.unit 0)) (a0, a1, a2) = true then
          (MI3.choose (a0, a1, a2) (MI3.sub (b0, b1, b2) (MI3.unit 0)) : ZMod 11) *
          ((MI3.sub (a0, a1, a2) (MI3.sub (b0, b1, b2) (MI3.unit 0))).fact : ZMod 11) *
          (PcoefFPS rdZMod11 k 0 c).coeff (MI3.sub (a0, a1, a2) (MI3.sub (b0, b1, b2) (MI3.unit 0)))
        else 0 := by
      have hiff : (0 < b0 ∧ b0 - 1 ≤ a0 ∧ b1 ≤ a1 ∧ b2 ≤ a2) ↔
          (0 < b0 ∧ MI3.le (MI3.sub (b0, b1, b2) (MI3.unit 0)) (a0, a1, a2) = true) := by
        simp [MI3.le, MI3.sub, MI3.unit, and_assoc]
      by_cases hc : 0 < b0 ∧ b0 - 1 ≤ a0 ∧ b1 ≤ a1 ∧ b2 ≤ a2
      · simp only [hc, hiff.mp hc, and_self, ↓reduceIte]
        rcases hc with ⟨_, h0, h1, h2⟩
        have hp := hP k 0 c (a0 - (b0 - 1), a1 - b1, a2 - b2) (by simp only [MI3.deg]; omega)
        simp only [toFPS11, MI3.deg, show a0 - (b0 - 1) + (a1 - b1) + (a2 - b2) ≤ 5 by omega, ↓reduceIte] at hp
        simp only [MI3.choose, MI3.sub, MI3.unit, MI3.fact, Nat.sub_zero, hp,
          chooseNat_eq a0 (b0 - 1) (by omega) h0, chooseNat_eq a1 b1 (by omega) h1,
          chooseNat_eq a2 b2 (by omega) h2, factNat_eq (a0 - (b0 - 1)) (by omega),
          factNat_eq (a1 - b1) (by omega), factNat_eq (a2 - b2) (by omega), Nat.cast_mul]
      · simp only [hc, mt hiff.mpr hc, ↓reduceIte, Nat.cast_zero]
    have hP1_t :
        ((if 0 < b1 ∧ b0 ≤ a0 ∧ b1 - 1 ≤ a1 ∧ b2 ≤ a2 then
          chooseNat a0 b0 * chooseNat a1 (b1 - 1) * chooseNat a2 b2 *
          (factNat (a0 - b0) * factNat (a1 - (b1 - 1)) * factNat (a2 - b2)) *
          decS 13 (PW (symId3 1 k).val c.val) (a0 - b0) (a1 - (b1 - 1)) (a2 - b2) else 0 : ℕ) : ZMod 11) =
        if 0 < b1 ∧ MI3.le (MI3.sub (b0, b1, b2) (MI3.unit 1)) (a0, a1, a2) = true then
          (MI3.choose (a0, a1, a2) (MI3.sub (b0, b1, b2) (MI3.unit 1)) : ZMod 11) *
          ((MI3.sub (a0, a1, a2) (MI3.sub (b0, b1, b2) (MI3.unit 1))).fact : ZMod 11) *
          (PcoefFPS rdZMod11 k 1 c).coeff (MI3.sub (a0, a1, a2) (MI3.sub (b0, b1, b2) (MI3.unit 1)))
        else 0 := by
      have hiff : (0 < b1 ∧ b0 ≤ a0 ∧ b1 - 1 ≤ a1 ∧ b2 ≤ a2) ↔
          (0 < b1 ∧ MI3.le (MI3.sub (b0, b1, b2) (MI3.unit 1)) (a0, a1, a2) = true) := by
        simp [MI3.le, MI3.sub, MI3.unit, and_assoc]
      by_cases hc : 0 < b1 ∧ b0 ≤ a0 ∧ b1 - 1 ≤ a1 ∧ b2 ≤ a2
      · simp only [hc, hiff.mp hc, and_self, ↓reduceIte]
        rcases hc with ⟨_, h0, h1, h2⟩
        have hp := hP k 1 c (a0 - b0, a1 - (b1 - 1), a2 - b2) (by simp only [MI3.deg]; omega)
        simp only [toFPS11, MI3.deg, show a0 - b0 + (a1 - (b1 - 1)) + (a2 - b2) ≤ 5 by omega, ↓reduceIte] at hp
        simp only [MI3.choose, MI3.sub, MI3.unit, MI3.fact, Nat.sub_zero, hp,
          chooseNat_eq a0 b0 (by omega) h0, chooseNat_eq a1 (b1 - 1) (by omega) h1,
          chooseNat_eq a2 b2 (by omega) h2, factNat_eq (a0 - b0) (by omega),
          factNat_eq (a1 - (b1 - 1)) (by omega), factNat_eq (a2 - b2) (by omega), Nat.cast_mul]
      · simp only [hc, mt hiff.mpr hc, ↓reduceIte, Nat.cast_zero]
    have hP2_t :
        ((if 0 < b2 ∧ b0 ≤ a0 ∧ b1 ≤ a1 ∧ b2 - 1 ≤ a2 then
          chooseNat a0 b0 * chooseNat a1 b1 * chooseNat a2 (b2 - 1) *
          (factNat (a0 - b0) * factNat (a1 - b1) * factNat (a2 - (b2 - 1))) *
          decS 13 (PW (symId3 2 k).val c.val) (a0 - b0) (a1 - b1) (a2 - (b2 - 1)) else 0 : ℕ) : ZMod 11) =
        if 0 < b2 ∧ MI3.le (MI3.sub (b0, b1, b2) (MI3.unit 2)) (a0, a1, a2) = true then
          (MI3.choose (a0, a1, a2) (MI3.sub (b0, b1, b2) (MI3.unit 2)) : ZMod 11) *
          ((MI3.sub (a0, a1, a2) (MI3.sub (b0, b1, b2) (MI3.unit 2))).fact : ZMod 11) *
          (PcoefFPS rdZMod11 k 2 c).coeff (MI3.sub (a0, a1, a2) (MI3.sub (b0, b1, b2) (MI3.unit 2)))
        else 0 := by
      have hiff : (0 < b2 ∧ b0 ≤ a0 ∧ b1 ≤ a1 ∧ b2 - 1 ≤ a2) ↔
          (0 < b2 ∧ MI3.le (MI3.sub (b0, b1, b2) (MI3.unit 2)) (a0, a1, a2) = true) := by
        simp [MI3.le, MI3.sub, MI3.unit, and_assoc]
      by_cases hc : 0 < b2 ∧ b0 ≤ a0 ∧ b1 ≤ a1 ∧ b2 - 1 ≤ a2
      · simp only [hc, hiff.mp hc, and_self, ↓reduceIte]
        rcases hc with ⟨_, h0, h1, h2⟩
        have hp := hP k 2 c (a0 - b0, a1 - b1, a2 - (b2 - 1)) (by simp only [MI3.deg]; omega)
        simp only [toFPS11, MI3.deg, show a0 - b0 + (a1 - b1) + (a2 - (b2 - 1)) ≤ 5 by omega, ↓reduceIte] at hp
        simp only [MI3.choose, MI3.sub, MI3.unit, MI3.fact, Nat.sub_zero, hp,
          chooseNat_eq a0 b0 (by omega) h0, chooseNat_eq a1 b1 (by omega) h1,
          chooseNat_eq a2 (b2 - 1) (by omega) h2, factNat_eq (a0 - b0) (by omega),
          factNat_eq (a1 - b1) (by omega), factNat_eq (a2 - (b2 - 1)) (by omega), Nat.cast_mul]
      · simp only [hc, mt hiff.mpr hc, ↓reduceIte, Nat.cast_zero]
    rw [hQ_t, hP0_t, hP1_t, hP2_t]; ring
  -- Define `QNat i k < 11` matching `QNumVal rdZMod11 i k`
  let QNat (i k : Fin 168) : ℕ :=
    if hi : i.val < 165 then
      miEntryNat ((keptRow ⟨i.val, hi⟩).1, (keptRow ⟨i.val, hi⟩).2.val) ((colOf k).1, (colOf k).2.val)
    else if k = freeColIdx ⟨i.val - 165, by omega⟩ then 1 else 0
  have hQNat_lt (i k : Fin 168) : QNat i k < 11 := by
    dsimp only [QNat]
    split_ifs
    · exact Nat.mod_lt _ (by decide)
    · decide
    · decide
  have hQNat_cast (i k : Fin 168) : (QNat i k : ZMod 11) = QNumVal rdZMod11 i k := by
    dsimp only [QNat, QNumVal, Matrix.of_apply]
    split_ifs with hi hfree
    · exact hEntry_eq ⟨i.val, hi⟩ k
    · simp
    · simp
  -- Show `∑ k : Fin 168, QNat i k * RPack k.val = B16 ^ i.val + 11 * QuotPack i.val` for ALL `i : Fin 168`!
  have hrow_pack (i : Fin 168) :
      (∑ k : Fin 168, QNat i k * RPack k.val) = B16 ^ i.val + 11 * QuotPack i.val := by
    by_cases hi : i.val < 165
    · set row := keptRow ⟨i.val, hi⟩
      have hkr := keptRow_eq_allRowsGet ⟨i.val, hi⟩
      have hchk := allRange_spec _ 8 0 165 check_Q_rows_165 i.val hi
      simp only [zero_add, forceNat_eq, beq_iff_eq] at hchk
      have hrow_deg : row.1.deg ≤ 5 := keptRow_deg_le ⟨i.val, hi⟩
      -- Show `rowDotFast row.1.1 row.1.2.1 row.1.2.2 row.2.val = ∑ k : Fin 168, QNat i k * RPack k.val`!
      rw [← hchk]
      rcases hrg : allRowsGet (keptRowIdxToAll i.val) with ⟨⟨a0, a1, a2⟩, k⟩
      rw [hrg] at hkr
      have hrow_eq : row.1 = (a0, a1, a2) ∧ row.2.val = k := hkr
      have ha_deg : a0 + a1 + a2 ≤ 5 := by
        have := hrow_deg; rw [hrow_eq.1] at this; exact this
      dsimp only [rowDotFast]
      rw [sumRange_spec _ 4 0 (a0 + 2) (by omega)]
      have hinner :
          (∑ b0 ∈ Finset.range (a0 + 2),
            sumRange (fun b1 => sumRange (fun b2 =>
              if 0 + b0 + b1 + b2 ≤ a0 + a1 + a2 + 1 then
                (match miEntryNat ((a0, a1, a2), k) ((0 + b0, b1, b2), 0) with
                 | 0 => 0 | v0 + 1 => (v0 + 1) * RPack (colIdxOf (0 + b0) b1 b2 0)) +
                (match miEntryNat ((a0, a1, a2), k) ((0 + b0, b1, b2), 1) with
                 | 0 => 0 | v1 + 1 => (v1 + 1) * RPack (colIdxOf (0 + b0) b1 b2 1))
              else 0) 4 0 (a2 + 2)) 4 0 (a1 + 2)) =
          ∑ b0 ∈ Finset.range (a0 + 2), ∑ b1 ∈ Finset.range (a1 + 2), ∑ b2 ∈ Finset.range (a2 + 2),
            ∑ c : Fin 2,
              if b0 + b1 + b2 ≤ a0 + a1 + a2 + 1 then
                miEntryNat ((a0, a1, a2), k) ((b0, b1, b2), c.val) * RPack (colIdxOf b0 b1 b2 c.val)
              else 0 := by
        refine Finset.sum_congr rfl fun b0 _ => ?_
        rw [sumRange_spec _ 4 0 (a1 + 2) (by omega)]
        refine Finset.sum_congr rfl fun b1 _ => ?_
        rw [sumRange_spec _ 4 0 (a2 + 2) (by omega)]
        refine Finset.sum_congr rfl fun b2 _ => ?_
        simp only [zero_add, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
        by_cases hle : b0 + b1 + b2 ≤ a0 + a1 + a2 + 1
        · simp only [hle, ↓reduceIte]
          congr 1
          · cases miEntryNat ((a0, a1, a2), k) ((b0, b1, b2), 0) <;> simp
          · cases miEntryNat ((a0, a1, a2), k) ((b0, b1, b2), 1) <;> simp
        · simp only [hle, ↓reduceIte, add_zero]
      rw [hinner]
      -- Match the nonzero box sum with `∑ j : Fin 168, QNat i j * RPack j.val` via `colOf_colIdxOf`!
      let box := ((Finset.range (a0 + 2) ×ˢ Finset.range (a1 + 2)) ×ˢ Finset.range (a2 + 2)) ×ˢ
        (Finset.univ : Finset (Fin 2))
      have hbox_sum :
          (∑ b0 ∈ Finset.range (a0 + 2), ∑ b1 ∈ Finset.range (a1 + 2), ∑ b2 ∈ Finset.range (a2 + 2),
            ∑ c : Fin 2,
              if b0 + b1 + b2 ≤ a0 + a1 + a2 + 1 then
                miEntryNat ((a0, a1, a2), k) ((b0, b1, b2), c.val) * RPack (colIdxOf b0 b1 b2 c.val)
              else 0) =
          ∑ p ∈ box.filter (fun p => p.1.1.1 + p.1.1.2 + p.1.2 ≤ a0 + a1 + a2 + 1),
            miEntryNat ((a0, a1, a2), k) ((p.1.1.1, p.1.1.2, p.1.2), p.2.val) *
              RPack (colIdxOf p.1.1.1 p.1.1.2 p.1.2 p.2.val) := by
        rw [Finset.sum_filter]
        simp only [box, Finset.sum_product]
      rw [hbox_sum]
      -- Restrict `∑ j : Fin 168` to columns inside the filtered box (outside it `QNat i j = 0`!)
      let inBox (j : Fin 168) : Prop :=
        (colOf j).1.1 ≤ a0 + 1 ∧ (colOf j).1.2.1 ≤ a1 + 1 ∧ (colOf j).1.2.2 ≤ a2 + 1 ∧
        (colOf j).1.deg ≤ a0 + a1 + a2 + 1
      have hzero_out : ∀ j : Fin 168, ¬ inBox j → QNat i j * RPack j.val = 0 := by
        intro j hout
        have hq0 : QNat i j = 0 := by
          dsimp only [QNat]
          rw [dite_eq_left hi]
          change miEntryNat (row.1, row.2.val) ((colOf j).1, (colOf j).2.val) = 0
          rw [hrow_eq.1, hrow_eq.2]
          unfold miEntryNat
          rcases hcj : colOf j with ⟨⟨b0, b1, b2⟩, cc⟩
          dsimp only [inBox, MI3.deg] at hout
          rw [hcj] at hout
          dsimp only at hout
          have h1 : ¬ (b0 ≤ a0 ∧ b1 ≤ a1 ∧ b2 ≤ a2) := fun h => hout ⟨by omega, by omega, by omega, by omega⟩
          have h2 : ¬ (0 < b0 ∧ b0 - 1 ≤ a0 ∧ b1 ≤ a1 ∧ b2 ≤ a2) := fun h => hout ⟨by omega, by omega, by omega, by omega⟩
          have h3 : ¬ (0 < b1 ∧ b0 ≤ a0 ∧ b1 - 1 ≤ a1 ∧ b2 ≤ a2) := fun h => hout ⟨by omega, by omega, by omega, by omega⟩
          have h4 : ¬ (0 < b2 ∧ b0 ≤ a0 ∧ b1 ≤ a1 ∧ b2 - 1 ≤ a2) := fun h => hout ⟨by omega, by omega, by omega, by omega⟩
          simp only [h1, h2, h3, h4, ↓reduceIte, add_zero, Nat.zero_mod]
        rw [hq0, zero_mul]
      let S : Finset (Fin 168) := Finset.univ.filter inBox
      have hmemS (j : Fin 168) : j ∈ S ↔ inBox j := by simp [S]
      rw [← Finset.sum_subset (s₁ := S) (Finset.subset_univ _)]
      · refine Finset.sum_nbij'
          (fun j => ((((colOf j).1.1, (colOf j).1.2.1), (colOf j).1.2.2), (colOf j).2))
          (fun p => if hp : p.1.1.1 + p.1.1.2 + p.1.2 ≤ 6 then
            ⟨colIdxOf p.1.1.1 p.1.1.2 p.1.2 p.2.val, (colOf_colIdxOf hp p.2).1⟩ else 0) ?_ ?_ ?_ ?_ ?_
        · intro j hj
          have hj' : inBox j := (hmemS j).mp hj
          simp only [inBox, MI3.deg] at hj'
          simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_univ, and_true,
            Finset.mem_range]
          exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hj'.2.2.2⟩
        · intro p hp
          simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_univ, and_true,
            Finset.mem_range] at hp
          have h6 : p.1.1.1 + p.1.1.2 + p.1.2 ≤ 6 := by omega
          rw [dite_eq_left h6, hmemS]
          simp only [inBox, MI3.deg, (colOf_colIdxOf h6 p.2).2]
          exact ⟨by omega, by omega, by omega, hp.2⟩
        · intro j hj
          have hj' : inBox j := (hmemS j).mp hj
          simp only [inBox, MI3.deg] at hj'
          have h6 : (colOf j).1.1 + (colOf j).1.2.1 + (colOf j).1.2.2 ≤ 6 := by omega
          simp only [dite_eq_left h6]
          exact colOf_injective (colOf_colIdxOf h6 (colOf j).2).2
        · intro p hp
          simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_univ, and_true,
            Finset.mem_range] at hp
          have h6 : p.1.1.1 + p.1.1.2 + p.1.2 ≤ 6 := by omega
          simp only [dite_eq_left h6, (colOf_colIdxOf h6 p.2).2]
        · intro j hj
          have hj' : inBox j := (hmemS j).mp hj
          simp only [inBox, MI3.deg] at hj'
          have h6 : (colOf j).1.1 + (colOf j).1.2.1 + (colOf j).1.2.2 ≤ 6 := by omega
          have hj_eq : j = ⟨colIdxOf (colOf j).1.1 (colOf j).1.2.1 (colOf j).1.2.2 (colOf j).2.val,
              (colOf_colIdxOf h6 (colOf j).2).1⟩ :=
            (colOf_injective (colOf_colIdxOf h6 (colOf j).2).2).symm
          have hv : j.val = colIdxOf (colOf j).1.1 (colOf j).1.2.1 (colOf j).1.2.2 (colOf j).2.val :=
            congrArg Fin.val hj_eq
          dsimp only [QNat]
          rw [dite_eq_left hi, hv]
          change miEntryNat (row.1, row.2.val) _ * _ = _
          rw [hrow_eq.1, hrow_eq.2]
      · intro j _ hnot
        exact hzero_out j (mt (hmemS j).mpr hnot)
    · -- Last 3 unit rows: `i = 165, 166, 167`!
      have hsum : (∑ k : Fin 168, QNat i k * RPack k.val) =
          RPack (freeColIdx ⟨i.val - 165, by omega⟩).val := by
        rw [Finset.sum_eq_single (freeColIdx ⟨i.val - 165, by omega⟩)]
        · simp [QNat, hi]
        · intro k _ hne; simp [QNat, hi, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum]
      have hu3 := check_Q_rows_unit3
      simp only [Bool.and_eq_true, beq_iff_eq] at hu3
      have hcases : i.val = 165 ∨ i.val = 166 ∨ i.val = 167 := by omega
      rcases hcases with h165 | h166 | h167
      · have hfc : (freeColIdx ⟨i.val - 165, by omega⟩).val = 124 := by simp [h165, freeColIdx]
        rw [hfc, h165]; exact hu3.1.1
      · have hfc : (freeColIdx ⟨i.val - 165, by omega⟩).val = 166 := by simp [h166, freeColIdx]
        rw [hfc, h166]; exact hu3.1.2
      · have hfc : (freeColIdx ⟨i.val - 165, by omega⟩).val = 167 := by simp [h167, freeColIdx]
        rw [hfc, h167]; exact hu3.2
  -- Extract every `(i, j)` slot via `sum_base_unique` (zero carries!) → `QNumVal * QInv11 = 1`!
  have hmul_one : QNumVal rdZMod11 * QInv11 = 1 := by
    ext i j
    have hL : (∑ k : Fin 168, QNat i k * RPack k.val) =
        ∑ m ∈ Finset.range 168,
          (∑ k : Fin 168, QNat i k * ((RPack k.val / B16 ^ m) % B16)) * B16 ^ m := by
      have h1 : ∀ k : Fin 168, QNat i k * RPack k.val =
          ∑ m ∈ Finset.range 168, (QNat i k * ((RPack k.val / B16 ^ m) % B16)) * B16 ^ m := fun k => by
        conv_lhs => rw [(hR_spec k).2]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => (Finset.sum_mul _ _ _).symm
    have hR : B16 ^ i.val + 11 * QuotPack i.val =
        ∑ m ∈ Finset.range 168,
          ((if m = i.val then 1 else 0) + 11 * ((QuotPack i.val / B16 ^ m) % B16)) * B16 ^ m := by
      have hBi : B16 ^ i.val = ∑ m ∈ Finset.range 168, (if m = i.val then 1 else 0) * B16 ^ m := by
        rw [Finset.sum_eq_single i.val]
        · simp
        · intro m _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_range.mpr i.isLt)).elim
      conv_lhs => rw [hBi, (hQuot_spec i).2, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    have heq_base := hL.symm.trans ((hrow_pack i).trans hR)
    have ha_lt : ∀ m < 168, (∑ k : Fin 168, QNat i k * ((RPack k.val / B16 ^ m) % B16)) < B16 := fun m hm => by
      have h1 : (∑ k : Fin 168, QNat i k * ((RPack k.val / B16 ^ m) % B16)) ≤ ∑ _k : Fin 168, 100 :=
        Finset.sum_le_sum fun k _ => Nat.mul_le_mul (Nat.le_of_lt_succ (hQNat_lt i k))
          (Nat.le_of_lt_succ ((hR_spec k).1 m hm))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
      exact lt_of_le_of_lt h1 (by decide)
    have hb_lt : ∀ m < 168, (if m = i.val then 1 else 0) + 11 * ((QuotPack i.val / B16 ^ m) % B16) < B16 := fun m hm => by
      have hq := (hQuot_spec i).1 m hm
      have hle : (if m = i.val then 1 else 0) + 11 * ((QuotPack i.val / B16 ^ m) % B16) ≤ 1 + 11 * 5000 := by
        split_ifs <;> omega
      exact lt_of_le_of_lt hle (by decide)
    have hslot := sum_base_unique _ _ ha_lt hb_lt heq_base j.val j.isLt
    have hcast := congrArg (Nat.cast (R := ZMod 11)) hslot
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
      show (11 : ZMod 11) = 0 by decide, zero_mul, add_zero] at hcast
    simp only [Matrix.mul_apply, QInv11, Matrix.of_apply, Matrix.one_apply, ← hQNat_cast]
    rw [hcast]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
      simp [hij, hne]
  intro h0
  have h1 := congrArg Matrix.det hmul_one
  rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
  exact zero_ne_one h1

-- ============================================================================
-- Section 5: Lift All Three Nonvanishings from `ZMod 11` via `Rat11Sqrt3` to `ℝ`!
-- ============================================================================

theorem detAVal_real_ne_zero : detAVal rdReal ≠ 0 := by
  rw [← map_detAVal rdhToReal]
  refine Rat11Sqrt3.toReal_ne_zero_of_toZMod11_ne_zero ?_
  change rdhToZMod11.toRingHom (detAVal rdRat11Sqrt3) ≠ 0
  rw [map_detAVal rdhToZMod11, detAVal_mod11_eq]
  decide

theorem discSymbolVal_real_ne_zero : discSymbolVal rdReal ≠ 0 := by
  rw [← map_discSymbolVal rdhToReal]
  refine Rat11Sqrt3.toReal_ne_zero_of_toZMod11_ne_zero ?_
  change rdhToZMod11.toRingHom (discSymbolVal rdRat11Sqrt3) ≠ 0
  rw [map_discSymbolVal rdhToZMod11, discSymbolVal_mod11_eq]
  decide

theorem QNumVal_real_det_ne_zero : (QNumVal rdReal).det ≠ 0 := by
  rw [← map_QNumVal_det rdhToReal]
  refine Rat11Sqrt3.toReal_ne_zero_of_toZMod11_ne_zero ?_
  change rdhToZMod11.toRingHom (QNumVal rdRat11Sqrt3).det ≠ 0
  rw [map_QNumVal_det rdhToZMod11]
  exact QNumVal_mod11_det_ne_zero

end Gromov.LocalDecomp.FlatGermThreeCert
end
