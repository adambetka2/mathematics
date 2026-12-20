module
public import wave3.higher_freeness.spectrum
public import wave3.higher_freeness.curve3
public import wave3.higher_freeness.curve4
public import wave3.higher_freeness.curve5
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace Wave3.HigherFreeness
open Certifier

def CurveSeed (r : ℕ) : Prop :=
  ∃ a b : Fin r → Fin (r+3) → ℝ, ∀ t : ℝ,
    (Matrix.of (fun i s : Fin r => ∑ j : Fin (r+3), ((j.val:ℝ)+1)^(2*s.val) *
      (2*a i j * Real.cos (((j.val:ℝ)+1)*t) -
       2*b i j * Real.sin (((j.val:ℝ)+1)*t)))).det ≠ 0

lemma seed_of_table {r : ℕ} (a : Fin r → ℕ → G) (M : Table r)
    (he : seedTable a = M) (h : ∀ u : ℂ, ‖u‖ = 1 → (matrix u M).det ≠ 0) : CurveSeed r := by
  refine ⟨fun i j => (a i j.val).1,fun i j => (a i j.val).2,?_⟩
  intro t
  let A := Matrix.of (fun i s : Fin r => ∑ j : Fin (r+3), ((j.val:ℝ)+1)^(2*s.val) *
      (2*((a i j.val).1:ℝ) * Real.cos (((j.val:ℝ)+1)*t) -
       2*((a i j.val).2:ℝ) * Real.sin (((j.val:ℝ)+1)*t)))
  have eq : matrix (phase t) M = (phase t)^(r+3) • Complex.ofRealHom.mapMatrix A := by
    rw [← he]
    ext i s : 1
    exact ev_moments (a i) t (r+3) s.val
  change A.det ≠ 0
  intro hz
  have hn := h (phase t) (Complex.norm_exp_ofReal_mul_I t)
  rw [eq,Matrix.det_smul,← RingHom.map_det,hz,map_zero,mul_zero] at hn
  exact hn rfl

def coeff3 (i : Fin 3) (j : ℕ) : G := match i.val, j with
  | 0, 0 => (-14, 16)
  | 0, 1 => (-279, -73)
  | 0, 2 => (3, 0)
  | 0, 3 => (-5, 2)
  | 0, 4 => (5, -9)
  | 0, 5 => (-1, 8)
  | 1, 0 => (-60, -12)
  | 1, 1 => (128, -220)
  | 1, 2 => (6, -8)
  | 1, 3 => (-37, 23)
  | 1, 4 => (-11, -21)
  | 1, 5 => (7, 82)
  | 2, 0 => (-273, -39)
  | 2, 1 => (-136, 55)
  | 2, 2 => (29, -32)
  | 2, 3 => (-132, 73)
  | 2, 4 => (-46, -104)
  | 2, 5 => (5, 290)
  | _, _ => (0,0)

theorem seed3 : CurveSeed 3 := by
  apply seed_of_table coeff3 curve3 _ curve3_nonsingular
  funext i s
  fin_cases i <;> fin_cases s <;> decide +kernel

def coeff4 (i : Fin 4) (j : ℕ) : G := match i.val, j with
  | 0, 0 => (-19, -2)
  | 0, 1 => (81, -37)
  | 0, 2 => (-48, 23)
  | 0, 3 => (17, 7)
  | 0, 4 => (38, -4)
  | 0, 5 => (-55, 54)
  | 0, 6 => (25, 3)
  | 1, 0 => (18, -3)
  | 1, 1 => (-18, 2)
  | 1, 2 => (15, 16)
  | 1, 3 => (-16, -5)
  | 1, 4 => (1, -11)
  | 1, 5 => (25, 8)
  | 1, 6 => (-2, -11)
  | 2, 0 => (-32, -1)
  | 2, 1 => (33, -57)
  | 2, 2 => (-38, -22)
  | 2, 3 => (66, 41)
  | 2, 4 => (-35, 1)
  | 2, 5 => (-42, -42)
  | 2, 6 => (-14, 26)
  | 3, 0 => (8, -9)
  | 3, 1 => (-17, -82)
  | 3, 2 => (9, 28)
  | 3, 3 => (6, 30)
  | 3, 4 => (-20, -59)
  | 3, 5 => (58, 4)
  | 3, 6 => (-20, -22)
  | _, _ => (0,0)

theorem seed4 : CurveSeed 4 := by
  apply seed_of_table coeff4 curve4 _ curve4_nonsingular
  funext i s
  fin_cases i <;> fin_cases s <;> decide +kernel

def coeff5 (i : Fin 5) (j : ℕ) : G := match i.val, j with
  | 0, 0 => (97, 65)
  | 0, 1 => (11, -13)
  | 0, 2 => (58, 98)
  | 0, 3 => (19, 33)
  | 0, 4 => (74, 38)
  | 0, 5 => (63, 122)
  | 0, 6 => (-106, -19)
  | 0, 7 => (34, -52)
  | 1, 0 => (1, 2)
  | 1, 1 => (-39, -44)
  | 1, 2 => (15, 52)
  | 1, 3 => (47, -20)
  | 1, 4 => (-9, -25)
  | 1, 5 => (-8, -41)
  | 1, 6 => (135, 50)
  | 1, 7 => (-4, -10)
  | 2, 0 => (-58, 21)
  | 2, 1 => (120, -39)
  | 2, 2 => (-15, -18)
  | 2, 3 => (-6, 22)
  | 2, 4 => (-52, -8)
  | 2, 5 => (-68, -57)
  | 2, 6 => (42, 13)
  | 2, 7 => (-2, 54)
  | 3, 0 => (-80, 26)
  | 3, 1 => (159, 162)
  | 3, 2 => (-46, -64)
  | 3, 3 => (-75, -3)
  | 3, 4 => (-48, 38)
  | 3, 5 => (-95, -12)
  | 3, 6 => (-52, -94)
  | 3, 7 => (-1, 71)
  | 4, 0 => (27, -28)
  | 4, 1 => (-23, -17)
  | 4, 2 => (3, -90)
  | 4, 3 => (-29, 9)
  | 4, 4 => (6, 12)
  | 4, 5 => (26, 31)
  | 4, 6 => (-130, -61)
  | 4, 7 => (-5, -1)
  | _, _ => (0,0)

theorem seed5 : CurveSeed 5 := by
  apply seed_of_table coeff5 curve5 _ curve5_nonsingular
  funext i s
  fin_cases i <;> fin_cases s <;> decide +kernel

theorem curve_seeds (r : ℕ) (hr : r = 3 ∨ r = 4 ∨ r = 5) : CurveSeed r := by
  rcases hr with rfl | rfl | rfl
  · exact seed3
  · exact seed4
  · exact seed5
end Wave3.HigherFreeness
