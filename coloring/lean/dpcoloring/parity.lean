import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Even

open Finset
noncomputable section
namespace DP

-- In a tree frame, p 64 is identity. The other indices follow cube.json.
abbrev Lab (q : ℕ) := Fin q
abbrev Cover (q : ℕ) := Fin 65 → Equiv.Perm (Lab q)
abbrev Tri := Fin 65 × Fin 65 × Fin 65

variable {q : ℕ}
def ok (p : Cover q) (t : Tri) (x : Lab q) :=
  p t.2.1 (p t.1 x) = p t.2.2 x
def triangles : List Tri :=
  [(64, 17, 64),
   (64, 25, 64),
   (64, 33, 64),
   (64, 18, 64),
   (64, 41, 64),
   (64, 49, 64),
   (64, 26, 64),
   (64, 42, 64),
   (64, 57, 64),
   (3, 34, 64),
   (3, 50, 64),
   (3, 58, 64),
   (64, 19, 17),
   (64, 45, 64),
   (64, 53, 64),
   (64, 27, 25),
   (64, 46, 64),
   (64, 61, 64),
   (6, 35, 33),
   (6, 54, 64),
   (6, 62, 64),
   (7, 19, 18),
   (7, 29, 64),
   (7, 37, 64),
   (8, 38, 64),
   (8, 51, 49),
   (8, 61, 63),
   (64, 30, 64),
   (64, 43, 41),
   (64, 62, 63),
   (10, 39, 37),
   (10, 55, 53),
   (10, 57, 59),
   (64, 31, 29),
   (64, 47, 45),
   (64, 58, 59),
   (12, 21, 64),
   (12, 27, 26),
   (12, 38, 39),
   (13, 22, 64),
   (13, 43, 42),
   (13, 54, 55),
   (14, 23, 21),
   (14, 47, 46),
   (14, 50, 51),
   (15, 23, 22),
   (15, 31, 30),
   (15, 34, 35)]
def active : List (Fin 65) := [3, 6, 7, 8, 10, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 64]
def twisted : List (Fin 65) := [3, 6, 8, 10, 34, 35, 38, 39, 50, 51, 54, 55, 58, 59, 62, 63]

def Good (p : Cover q) (x : Lab q) :=
  ∀ t ∈ triangles, ok p t x

def Clean (p : Cover q) (x : Lab q) := Good p x ∧ Good p (p 3 x)

set_option maxHeartbeats 8000000 in
theorem transport (p : Cover q) (ht : p 64 = 1) (x y : Lab q) (h3x : p 3 x = y)
    (h : ∀ t ∈ triangles, ∀ u : Lab q, u = x ∨ u = y → ok p t u) :
    ∀ i ∈ active, (p i x = if i ∈ twisted then y else x) ∧
                    (p i y = if i ∈ twisted then x else y) := by
  have h64x : p 64 x = x := by rw [ht]; rfl
  have h64y : p 64 y = y := by rw [ht]; rfl
  have h17x : p 17 x = x := by
    have e : p 17 (p 64 x) = p 64 x := h (64,17,64) (by decide) x (by simp)
    conv_lhs at e => rw [h64x]
    exact e.trans h64x
  have h17y : p 17 y = y := by
    have e : p 17 (p 64 y) = p 64 y := h (64,17,64) (by decide) y (by simp)
    conv_lhs at e => rw [h64y]
    exact e.trans h64y
  have h25x : p 25 x = x := by
    have e : p 25 (p 64 x) = p 64 x := h (64,25,64) (by decide) x (by simp)
    conv_lhs at e => rw [h64x]
    exact e.trans h64x
  have h25y : p 25 y = y := by
    have e : p 25 (p 64 y) = p 64 y := h (64,25,64) (by decide) y (by simp)
    conv_lhs at e => rw [h64y]
    exact e.trans h64y
  have h33x : p 33 x = x := by
    have e : p 33 (p 64 x) = p 64 x := h (64,33,64) (by decide) x (by simp)
    conv_lhs at e => rw [h64x]
    exact e.trans h64x
  have h33y : p 33 y = y := by
    have e : p 33 (p 64 y) = p 64 y := h (64,33,64) (by decide) y (by simp)
    conv_lhs at e => rw [h64y]
    exact e.trans h64y
  have h18x : p 18 x = x := by
    have e : p 18 (p 64 x) = p 64 x := h (64,18,64) (by decide) x (by simp)
    conv_lhs at e => rw [h64x]
    exact e.trans h64x
  have h18y : p 18 y = y := by
    have e : p 18 (p 64 y) = p 64 y := h (64,18,64) (by decide) y (by simp)
    conv_lhs at e => rw [h64y]
    exact e.trans h64y
  have h41x : p 41 x = x := by
    have e : p 41 (p 64 x) = p 64 x := h (64,41,64) (by decide) x (by simp)
    conv_lhs at e => rw [h64x]
    exact e.trans h64x
  have h41y : p 41 y = y := by
    have e : p 41 (p 64 y) = p 64 y := h (64,41,64) (by decide) y (by simp)
    conv_lhs at e => rw [h64y]
    exact e.trans h64y
  have h49x : p 49 x = x := by
    have e : p 49 (p 64 x) = p 64 x := h (64,49,64) (by decide) x (by simp)
    conv_lhs at e => rw [h64x]
    exact e.trans h64x
  have h49y : p 49 y = y := by
    have e : p 49 (p 64 y) = p 64 y := h (64,49,64) (by decide) y (by simp)
    conv_lhs at e => rw [h64y]
    exact e.trans h64y
  have h26x : p 26 x = x := by
    have e : p 26 (p 64 x) = p 64 x := h (64,26,64) (by decide) x (by simp)
    conv_lhs at e => rw [h64x]
    exact e.trans h64x
  have h26y : p 26 y = y := by
    have e : p 26 (p 64 y) = p 64 y := h (64,26,64) (by decide) y (by simp)
    conv_lhs at e => rw [h64y]
    exact e.trans h64y
  have h42x : p 42 x = x := by
    have e : p 42 (p 64 x) = p 64 x := h (64,42,64) (by decide) x (by simp)
    conv_lhs at e => rw [h64x]
    exact e.trans h64x
  have h42y : p 42 y = y := by
    have e : p 42 (p 64 y) = p 64 y := h (64,42,64) (by decide) y (by simp)
    conv_lhs at e => rw [h64y]
    exact e.trans h64y
  have h57x : p 57 x = x := by
    have e : p 57 (p 64 x) = p 64 x := h (64,57,64) (by decide) x (by simp)
    conv_lhs at e => rw [h64x]
    exact e.trans h64x
  have h57y : p 57 y = y := by
    have e : p 57 (p 64 y) = p 64 y := h (64,57,64) (by decide) y (by simp)
    conv_lhs at e => rw [h64y]
    exact e.trans h64y
  have h34y : p 34 y = x := by
    have e : p 34 (p 3 x) = p 64 x := h (3,34,64) (by decide) x (by simp)
    conv_lhs at e => rw [h3x]
    exact e.trans h64x
  have h50y : p 50 y = x := by
    have e : p 50 (p 3 x) = p 64 x := h (3,50,64) (by decide) x (by simp)
    conv_lhs at e => rw [h3x]
    exact e.trans h64x
  have h58y : p 58 y = x := by
    have e : p 58 (p 3 x) = p 64 x := h (3,58,64) (by decide) x (by simp)
    conv_lhs at e => rw [h3x]
    exact e.trans h64x
  have h19x : p 19 x = x := by
    have e : p 19 (p 64 x) = p 17 x := h (64,19,17) (by decide) x (by simp)
    conv_lhs at e => rw [h64x]
    exact e.trans h17x
  have h19y : p 19 y = y := by
    have e : p 19 (p 64 y) = p 17 y := h (64,19,17) (by decide) y (by simp)
    conv_lhs at e => rw [h64y]
    exact e.trans h17y
  have h45x : p 45 x = x := by
    have e : p 45 (p 64 x) = p 64 x := h (64,45,64) (by decide) x (by simp)
    conv_lhs at e => rw [h64x]
    exact e.trans h64x
  have h45y : p 45 y = y := by
    have e : p 45 (p 64 y) = p 64 y := h (64,45,64) (by decide) y (by simp)
    conv_lhs at e => rw [h64y]
    exact e.trans h64y
  have h53x : p 53 x = x := by
    have e : p 53 (p 64 x) = p 64 x := h (64,53,64) (by decide) x (by simp)
    conv_lhs at e => rw [h64x]
    exact e.trans h64x
  have h53y : p 53 y = y := by
    have e : p 53 (p 64 y) = p 64 y := h (64,53,64) (by decide) y (by simp)
    conv_lhs at e => rw [h64y]
    exact e.trans h64y
  have h27x : p 27 x = x := by
    have e : p 27 (p 64 x) = p 25 x := h (64,27,25) (by decide) x (by simp)
    conv_lhs at e => rw [h64x]
    exact e.trans h25x
  have h27y : p 27 y = y := by
    have e : p 27 (p 64 y) = p 25 y := h (64,27,25) (by decide) y (by simp)
    conv_lhs at e => rw [h64y]
    exact e.trans h25y
  have h46x : p 46 x = x := by
    have e : p 46 (p 64 x) = p 64 x := h (64,46,64) (by decide) x (by simp)
    conv_lhs at e => rw [h64x]
    exact e.trans h64x
  have h46y : p 46 y = y := by
    have e : p 46 (p 64 y) = p 64 y := h (64,46,64) (by decide) y (by simp)
    conv_lhs at e => rw [h64y]
    exact e.trans h64y
  have h61x : p 61 x = x := by
    have e : p 61 (p 64 x) = p 64 x := h (64,61,64) (by decide) x (by simp)
    conv_lhs at e => rw [h64x]
    exact e.trans h64x
  have h61y : p 61 y = y := by
    have e : p 61 (p 64 y) = p 64 y := h (64,61,64) (by decide) y (by simp)
    conv_lhs at e => rw [h64y]
    exact e.trans h64y
  have h7x : p 7 x = x := by
    have e : p 19 (p 7 x) = p 18 x := h (7,19,18) (by decide) x (by simp)
    exact (p 19).injective (e.trans ((h18x).trans (h19x).symm))
  have h7y : p 7 y = y := by
    have e : p 19 (p 7 y) = p 18 y := h (7,19,18) (by decide) y (by simp)
    exact (p 19).injective (e.trans ((h18y).trans (h19y).symm))
  have h29x : p 29 x = x := by
    have e : p 29 (p 7 x) = p 64 x := h (7,29,64) (by decide) x (by simp)
    conv_lhs at e => rw [h7x]
    exact e.trans h64x
  have h29y : p 29 y = y := by
    have e : p 29 (p 7 y) = p 64 y := h (7,29,64) (by decide) y (by simp)
    conv_lhs at e => rw [h7y]
    exact e.trans h64y
  have h37x : p 37 x = x := by
    have e : p 37 (p 7 x) = p 64 x := h (7,37,64) (by decide) x (by simp)
    conv_lhs at e => rw [h7x]
    exact e.trans h64x
  have h37y : p 37 y = y := by
    have e : p 37 (p 7 y) = p 64 y := h (7,37,64) (by decide) y (by simp)
    conv_lhs at e => rw [h7y]
    exact e.trans h64y
  have h30x : p 30 x = x := by
    have e : p 30 (p 64 x) = p 64 x := h (64,30,64) (by decide) x (by simp)
    conv_lhs at e => rw [h64x]
    exact e.trans h64x
  have h30y : p 30 y = y := by
    have e : p 30 (p 64 y) = p 64 y := h (64,30,64) (by decide) y (by simp)
    conv_lhs at e => rw [h64y]
    exact e.trans h64y
  have h43x : p 43 x = x := by
    have e : p 43 (p 64 x) = p 41 x := h (64,43,41) (by decide) x (by simp)
    conv_lhs at e => rw [h64x]
    exact e.trans h41x
  have h43y : p 43 y = y := by
    have e : p 43 (p 64 y) = p 41 y := h (64,43,41) (by decide) y (by simp)
    conv_lhs at e => rw [h64y]
    exact e.trans h41y
  have h31x : p 31 x = x := by
    have e : p 31 (p 64 x) = p 29 x := h (64,31,29) (by decide) x (by simp)
    conv_lhs at e => rw [h64x]
    exact e.trans h29x
  have h31y : p 31 y = y := by
    have e : p 31 (p 64 y) = p 29 y := h (64,31,29) (by decide) y (by simp)
    conv_lhs at e => rw [h64y]
    exact e.trans h29y
  have h47x : p 47 x = x := by
    have e : p 47 (p 64 x) = p 45 x := h (64,47,45) (by decide) x (by simp)
    conv_lhs at e => rw [h64x]
    exact e.trans h45x
  have h47y : p 47 y = y := by
    have e : p 47 (p 64 y) = p 45 y := h (64,47,45) (by decide) y (by simp)
    conv_lhs at e => rw [h64y]
    exact e.trans h45y
  have h59y : p 59 y = x := by
    have e : p 58 (p 64 y) = p 59 y := h (64,58,59) (by decide) y (by simp)
    conv_lhs at e => rw [h64y]
    exact e.symm.trans h58y
  have h12x : p 12 x = x := by
    have e : p 27 (p 12 x) = p 26 x := h (12,27,26) (by decide) x (by simp)
    exact (p 27).injective (e.trans ((h26x).trans (h27x).symm))
  have h12y : p 12 y = y := by
    have e : p 27 (p 12 y) = p 26 y := h (12,27,26) (by decide) y (by simp)
    exact (p 27).injective (e.trans ((h26y).trans (h27y).symm))
  have h13x : p 13 x = x := by
    have e : p 43 (p 13 x) = p 42 x := h (13,43,42) (by decide) x (by simp)
    exact (p 43).injective (e.trans ((h42x).trans (h43x).symm))
  have h13y : p 13 y = y := by
    have e : p 43 (p 13 y) = p 42 y := h (13,43,42) (by decide) y (by simp)
    exact (p 43).injective (e.trans ((h42y).trans (h43y).symm))
  have h14x : p 14 x = x := by
    have e : p 47 (p 14 x) = p 46 x := h (14,47,46) (by decide) x (by simp)
    exact (p 47).injective (e.trans ((h46x).trans (h47x).symm))
  have h14y : p 14 y = y := by
    have e : p 47 (p 14 y) = p 46 y := h (14,47,46) (by decide) y (by simp)
    exact (p 47).injective (e.trans ((h46y).trans (h47y).symm))
  have h51y : p 51 y = x := by
    have e : p 50 (p 14 y) = p 51 y := h (14,50,51) (by decide) y (by simp)
    conv_lhs at e => rw [h14y]
    exact e.symm.trans h50y
  have h15x : p 15 x = x := by
    have e : p 31 (p 15 x) = p 30 x := h (15,31,30) (by decide) x (by simp)
    exact (p 31).injective (e.trans ((h30x).trans (h31x).symm))
  have h15y : p 15 y = y := by
    have e : p 31 (p 15 y) = p 30 y := h (15,31,30) (by decide) y (by simp)
    exact (p 31).injective (e.trans ((h30y).trans (h31y).symm))
  have h35y : p 35 y = x := by
    have e : p 34 (p 15 y) = p 35 y := h (15,34,35) (by decide) y (by simp)
    conv_lhs at e => rw [h15y]
    exact e.symm.trans h34y
  have h6x : p 6 x = y := by
    have e : p 35 (p 6 x) = p 33 x := h (6,35,33) (by decide) x (by simp)
    exact (p 35).injective (e.trans ((h33x).trans (h35y).symm))
  have h54y : p 54 y = x := by
    have e : p 54 (p 6 x) = p 64 x := h (6,54,64) (by decide) x (by simp)
    conv_lhs at e => rw [h6x]
    exact e.trans h64x
  have h62y : p 62 y = x := by
    have e : p 62 (p 6 x) = p 64 x := h (6,62,64) (by decide) x (by simp)
    conv_lhs at e => rw [h6x]
    exact e.trans h64x
  have h8x : p 8 x = y := by
    have e : p 51 (p 8 x) = p 49 x := h (8,51,49) (by decide) x (by simp)
    exact (p 51).injective (e.trans ((h49x).trans (h51y).symm))
  have h63x : p 63 x = y := by
    have e : p 61 (p 8 x) = p 63 x := h (8,61,63) (by decide) x (by simp)
    conv_lhs at e => rw [h8x]
    exact e.symm.trans h61y
  have h62x : p 62 x = y := by
    have e : p 62 (p 64 x) = p 63 x := h (64,62,63) (by decide) x (by simp)
    conv_lhs at e => rw [h64x]
    exact e.trans h63x
  have h63y : p 63 y = x := by
    have e : p 62 (p 64 y) = p 63 y := h (64,62,63) (by decide) y (by simp)
    conv_lhs at e => rw [h64y]
    exact e.symm.trans h62y
  have h10y : p 10 y = x := by
    have e : p 57 (p 10 y) = p 59 y := h (10,57,59) (by decide) y (by simp)
    exact (p 57).injective (e.trans ((h59y).trans (h57x).symm))
  have h21x : p 21 x = x := by
    have e : p 21 (p 12 x) = p 64 x := h (12,21,64) (by decide) x (by simp)
    conv_lhs at e => rw [h12x]
    exact e.trans h64x
  have h21y : p 21 y = y := by
    have e : p 21 (p 12 y) = p 64 y := h (12,21,64) (by decide) y (by simp)
    conv_lhs at e => rw [h12y]
    exact e.trans h64y
  have h22x : p 22 x = x := by
    have e : p 22 (p 13 x) = p 64 x := h (13,22,64) (by decide) x (by simp)
    conv_lhs at e => rw [h13x]
    exact e.trans h64x
  have h22y : p 22 y = y := by
    have e : p 22 (p 13 y) = p 64 y := h (13,22,64) (by decide) y (by simp)
    conv_lhs at e => rw [h13y]
    exact e.trans h64y
  have h55y : p 55 y = x := by
    have e : p 54 (p 13 y) = p 55 y := h (13,54,55) (by decide) y (by simp)
    conv_lhs at e => rw [h13y]
    exact e.symm.trans h54y
  have h23x : p 23 x = x := by
    have e : p 23 (p 14 x) = p 21 x := h (14,23,21) (by decide) x (by simp)
    conv_lhs at e => rw [h14x]
    exact e.trans h21x
  have h23y : p 23 y = y := by
    have e : p 23 (p 14 y) = p 21 y := h (14,23,21) (by decide) y (by simp)
    conv_lhs at e => rw [h14y]
    exact e.trans h21y
  have h6y : p 6 y = x := by
    have e : p 62 (p 6 y) = p 64 y := h (6,62,64) (by decide) y (by simp)
    exact (p 62).injective (e.trans ((h64y).trans (h62x).symm))
  have h38y : p 38 y = x := by
    have e : p 38 (p 8 x) = p 64 x := h (8,38,64) (by decide) x (by simp)
    conv_lhs at e => rw [h8x]
    exact e.trans h64x
  have h8y : p 8 y = x := by
    have e : p 61 (p 8 y) = p 63 y := h (8,61,63) (by decide) y (by simp)
    exact (p 61).injective (e.trans ((h63y).trans (h61x).symm))
  have h39x : p 39 x = y := by
    have e : p 39 (p 10 y) = p 37 y := h (10,39,37) (by decide) y (by simp)
    conv_lhs at e => rw [h10y]
    exact e.trans h37y
  have h10x : p 10 x = y := by
    have e : p 55 (p 10 x) = p 53 x := h (10,55,53) (by decide) x (by simp)
    exact (p 55).injective (e.trans ((h53x).trans (h55y).symm))
  have h55x : p 55 x = y := by
    have e : p 55 (p 10 y) = p 53 y := h (10,55,53) (by decide) y (by simp)
    conv_lhs at e => rw [h10y]
    exact e.trans h53y
  have h59x : p 59 x = y := by
    have e : p 57 (p 10 x) = p 59 x := h (10,57,59) (by decide) x (by simp)
    conv_lhs at e => rw [h10x]
    exact e.symm.trans h57y
  have h58x : p 58 x = y := by
    have e : p 58 (p 64 x) = p 59 x := h (64,58,59) (by decide) x (by simp)
    conv_lhs at e => rw [h64x]
    exact e.trans h59x
  have h38x : p 38 x = y := by
    have e : p 38 (p 12 x) = p 39 x := h (12,38,39) (by decide) x (by simp)
    conv_lhs at e => rw [h12x]
    exact e.trans h39x
  have h39y : p 39 y = x := by
    have e : p 38 (p 12 y) = p 39 y := h (12,38,39) (by decide) y (by simp)
    conv_lhs at e => rw [h12y]
    exact e.symm.trans h38y
  have h54x : p 54 x = y := by
    have e : p 54 (p 13 x) = p 55 x := h (13,54,55) (by decide) x (by simp)
    conv_lhs at e => rw [h13x]
    exact e.trans h55x
  have h3y : p 3 y = x := by
    have e : p 58 (p 3 y) = p 64 y := h (3,58,64) (by decide) y (by simp)
    exact (p 58).injective (e.trans ((h64y).trans (h58x).symm))
  have h35x : p 35 x = y := by
    have e : p 35 (p 6 y) = p 33 y := h (6,35,33) (by decide) y (by simp)
    conv_lhs at e => rw [h6y]
    exact e.trans h33y
  have h51x : p 51 x = y := by
    have e : p 51 (p 8 y) = p 49 y := h (8,51,49) (by decide) y (by simp)
    conv_lhs at e => rw [h8y]
    exact e.trans h49y
  have h50x : p 50 x = y := by
    have e : p 50 (p 14 x) = p 51 x := h (14,50,51) (by decide) x (by simp)
    conv_lhs at e => rw [h14x]
    exact e.trans h51x
  have h34x : p 34 x = y := by
    have e : p 34 (p 15 x) = p 35 x := h (15,34,35) (by decide) x (by simp)
    conv_lhs at e => rw [h15x]
    exact e.trans h35x
  intro i hi
  simp only [active, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨h3x,h3y⟩
  · exact ⟨h6x,h6y⟩
  · exact ⟨h7x,h7y⟩
  · exact ⟨h8x,h8y⟩
  · exact ⟨h10x,h10y⟩
  · exact ⟨h12x,h12y⟩
  · exact ⟨h13x,h13y⟩
  · exact ⟨h14x,h14y⟩
  · exact ⟨h15x,h15y⟩
  · exact ⟨h17x,h17y⟩
  · exact ⟨h18x,h18y⟩
  · exact ⟨h19x,h19y⟩
  · exact ⟨h21x,h21y⟩
  · exact ⟨h22x,h22y⟩
  · exact ⟨h23x,h23y⟩
  · exact ⟨h25x,h25y⟩
  · exact ⟨h26x,h26y⟩
  · exact ⟨h27x,h27y⟩
  · exact ⟨h29x,h29y⟩
  · exact ⟨h30x,h30y⟩
  · exact ⟨h31x,h31y⟩
  · exact ⟨h33x,h33y⟩
  · exact ⟨h34x,h34y⟩
  · exact ⟨h35x,h35y⟩
  · exact ⟨h37x,h37y⟩
  · exact ⟨h38x,h38y⟩
  · exact ⟨h39x,h39y⟩
  · exact ⟨h41x,h41y⟩
  · exact ⟨h42x,h42y⟩
  · exact ⟨h43x,h43y⟩
  · exact ⟨h45x,h45y⟩
  · exact ⟨h46x,h46y⟩
  · exact ⟨h47x,h47y⟩
  · exact ⟨h49x,h49y⟩
  · exact ⟨h50x,h50y⟩
  · exact ⟨h51x,h51y⟩
  · exact ⟨h53x,h53y⟩
  · exact ⟨h54x,h54y⟩
  · exact ⟨h55x,h55y⟩
  · exact ⟨h57x,h57y⟩
  · exact ⟨h58x,h58y⟩
  · exact ⟨h59x,h59y⟩
  · exact ⟨h61x,h61y⟩
  · exact ⟨h62x,h62y⟩
  · exact ⟨h63x,h63y⟩
  · exact ⟨h64x,h64y⟩

theorem clean_transport (p : Cover q) (ht : p 64 = 1) {x : Lab q} (h : Clean p x) :
    ∀ i ∈ active, (p i x = if i ∈ twisted then p 3 x else x) ∧
             (p i (p 3 x) = if i ∈ twisted then x else p 3 x) := by
  apply transport p ht x (p 3 x) rfl
  rintro t ht' u (rfl|rfl)
  · exact h.1 t ht'
  · exact h.2 t ht'

theorem clean_involution (p : Cover q) (ht : p 64 = 1) {x : Lab q} (h : Clean p x) :
    p 3 (p 3 x) = x := by
  exact (clean_transport p ht h 3 (by decide)).2
end DP
