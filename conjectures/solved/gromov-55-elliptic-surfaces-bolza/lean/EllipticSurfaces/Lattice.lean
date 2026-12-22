module
public import EllipticSurfaces.QuotientBridge
@[expose] public section
noncomputable section
namespace Wave3.Elliptic
open scoped ComplexConjugate

structure Cyclotomic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

namespace Cyclotomic

def at_ (z : ℂ) (x : Cyclotomic) : ℂ := x.a + x.b * z + x.c * z ^ 2 + x.d * z ^ 3

def mul (x y : Cyclotomic) : Cyclotomic where
  a := x.a * y.a - x.b * y.d - x.c * y.c - x.d * y.b
  b := x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c
  c := x.a * y.c + x.b * y.b + x.c * y.a - x.d * y.d
  d := x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a

def star (x : Cyclotomic) : Cyclotomic := ⟨x.a, -x.d, -x.c, -x.b⟩
def add (x y : Cyclotomic) : Cyclotomic := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def neg (x : Cyclotomic) : Cyclotomic := ⟨-x.a, -x.b, -x.c, -x.d⟩
def unit : Cyclotomic := ⟨2, 2, 0, -2⟩

variable {z : ℂ}

lemma at_mul (hz : z ^ 4 = -1) (x y : Cyclotomic) : (mul x y).at_ z = x.at_ z * y.at_ z := by
  simp only [at_, mul]
  push_cast
  linear_combination (-(x.b * y.d + x.c * y.c + x.d * y.b : ℂ) -
    (x.c * y.d + x.d * y.c : ℂ) * z - (x.d * y.d : ℂ) * z ^ 2) * hz

lemma at_add (x y : Cyclotomic) : (add x y).at_ z = x.at_ z + y.at_ z := by
  simp only [at_, add]
  push_cast
  ring

lemma at_neg (x : Cyclotomic) : (neg x).at_ z = -x.at_ z := by
  simp only [at_, neg]
  push_cast
  ring

lemma conj_root (hz : z ^ 4 = -1) (hn : ‖z‖ = 1) : conj z = -z ^ 3 := by
  have h : conj z * z = 1 := by rw [Complex.conj_mul', hn]; norm_num
  linear_combination (-z ^ 3) * h + conj z * hz

lemma at_star (hz : z ^ 4 = -1) (hn : ‖z‖ = 1) (x : Cyclotomic) :
    (star x).at_ z = conj (x.at_ z) := by
  simp only [at_, star, map_add, map_mul, map_pow, map_intCast, conj_root hz hn]
  push_cast
  linear_combination (-(x.c : ℂ) * z ^ 2 + (x.d : ℂ) * z * (z ^ 4 - 1)) * hz

end Cyclotomic

open Cyclotomic

lemma rho_three_unit : ‖rho ^ 3‖ = 1 := by rw [norm_pow, rho_unit, one_pow]
lemma rho_three_four : (rho ^ 3) ^ 4 = -1 := by
  linear_combination (rho ^ 8 - rho ^ 4 + 1) * rho_four

def scale : ℝ := 2 + 2 * √2

lemma scale_pos : 0 < scale := by unfold scale; positivity

lemma rho_value : rho = ⟨√2 / 2, √2 / 2⟩ := by
  apply Complex.ext <;> simp [rho, Complex.exp_re, Complex.exp_im]

lemma unit_first : unit.at_ rho = scale := by
  have h : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [unit, at_, rho_value, scale, pow_succ, Complex.mul_re, Complex.mul_im]
    linear_combination (√2 / 2) * h
  · simp [unit, at_, rho_value, scale, pow_succ, Complex.mul_re, Complex.mul_im]
    linear_combination (-√2 / 2) * h

lemma unit_second : unit.at_ (rho ^ 3) = ((2 - 2 * √2 : ℝ) : ℂ) := by
  have h : unit.at_ (rho ^ 3) = 4 - unit.at_ rho := by
    simp only [unit, at_]
    push_cast
    linear_combination (-2 * rho ^ 5 + 2 * rho) * rho_four
  rw [h, unit_first]
  unfold scale
  push_cast
  ring

structure Entry (A B : Cyclotomic) : Prop where
  first : A.at_ rho * conj (A.at_ rho) - scale * (B.at_ rho * conj (B.at_ rho)) = 1
  second : A.at_ (rho ^ 3) * conj (A.at_ (rho ^ 3)) -
    ((2 - 2 * √2 : ℝ) : ℂ) * (B.at_ (rho ^ 3) * conj (B.at_ (rho ^ 3))) = 1
  odd : ∃ k, A.a = 2 * k + 1
  even : ∃ k, A.c = 2 * k
  parity : ∃ k, A.b = A.d + 2 * k

def prodFirst (A B A' B' : Cyclotomic) : Cyclotomic :=
  add (mul A A') (mul unit (mul B (star B')))

def prodSecond (A B A' B' : Cyclotomic) : Cyclotomic :=
  add (mul A B') (mul B (star A'))

lemma prodFirst_at {z : ℂ} (hz : z ^ 4 = -1) (hn : ‖z‖ = 1) (A B A' B' : Cyclotomic) :
    (prodFirst A B A' B').at_ z =
      A.at_ z * A'.at_ z + unit.at_ z * (B.at_ z * conj (B'.at_ z)) := by
  simp only [prodFirst, at_add, at_mul hz, at_star hz hn]

lemma prodSecond_at {z : ℂ} (hz : z ^ 4 = -1) (hn : ‖z‖ = 1) (A B A' B' : Cyclotomic) :
    (prodSecond A B A' B').at_ z = A.at_ z * B'.at_ z + B.at_ z * conj (A'.at_ z) := by
  simp only [prodSecond, at_add, at_mul hz, at_star hz hn]

lemma det_mul {a b a' b' : ℂ} (r : ℝ) (h : a * conj a - r * (b * conj b) = 1)
    (h' : a' * conj a' - r * (b' * conj b') = 1) :
    (a * a' + r * (b * conj b')) * conj (a * a' + r * (b * conj b')) -
      r * ((a * b' + b * conj a') * conj (a * b' + b * conj a')) = 1 := by
  simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  linear_combination h + (a * conj a - r * (b * conj b)) * h'

theorem Entry.mul {A B A' B' : Cyclotomic} (h : Entry A B) (h' : Entry A' B') :
    Entry (prodFirst A B A' B') (prodSecond A B A' B') := by
  obtain ⟨p, hp⟩ := h.odd
  obtain ⟨q, hq⟩ := h.even
  obtain ⟨r, hr⟩ := h.parity
  obtain ⟨p', hp'⟩ := h'.odd
  obtain ⟨q', hq'⟩ := h'.even
  obtain ⟨r', hr'⟩ := h'.parity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [prodFirst_at rho_four rho_unit, prodSecond_at rho_four rho_unit, unit_first]
    exact det_mul scale h.first h'.first
  · rw [prodFirst_at rho_three_four rho_three_unit, prodSecond_at rho_three_four rho_three_unit,
      unit_second]
    exact det_mul _ h.second h'.second
  · let e := Cyclotomic.mul B (star B')
    refine ⟨2 * p * p' + p + p' - A'.d * A.d - r * A'.d - 2 * q * q' - A.d * r' + (e.a - e.d + e.b), ?_⟩
    simp only [prodFirst, Cyclotomic.add, Cyclotomic.mul, unit, e, hp, hq, hr, hp', hq', hr']
    ring
  · let e := Cyclotomic.mul B (star B')
    refine ⟨2 * p * q' + q' + A.d * r' + r * A'.d + 2 * r * r' + 2 * q * p' + q +
      (e.c + e.b + e.d), ?_⟩
    simp only [prodFirst, Cyclotomic.add, Cyclotomic.mul, unit, e, hp, hq, hr, hp', hq', hr']
    ring
  · let e := Cyclotomic.mul B (star B')
    refine ⟨2 * p * r' + r' + 2 * r * p' + r - 2 * q * A'.d - 2 * A.d * q' - 2 * r * q' -
      2 * q * r' + (e.b + e.a + e.c - (e.d + e.c - e.a)), ?_⟩
    simp only [prodFirst, Cyclotomic.add, Cyclotomic.mul, unit, e, hp, hq, hr, hp', hq', hr']
    ring

theorem Entry.inverse {A B : Cyclotomic} (h : Entry A B) : Entry (star A) (neg B) := by
  obtain ⟨p, hp⟩ := h.odd
  obtain ⟨q, hq⟩ := h.even
  obtain ⟨r, hr⟩ := h.parity
  refine ⟨?_, ?_, ⟨p, hp⟩, ⟨-q, by simp only [Cyclotomic.star, hq]; ring⟩, ⟨r, by simp only [Cyclotomic.star, hr]; ring⟩⟩
  · rw [at_star rho_four rho_unit, at_neg, map_neg, Complex.conj_conj]
    linear_combination h.first
  · rw [at_star rho_three_four rho_three_unit, at_neg, map_neg, Complex.conj_conj]
    linear_combination h.second

theorem Entry.identity : Entry ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ :=
  ⟨by simp [at_], by simp [at_], ⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩⟩

end Wave3.Elliptic
