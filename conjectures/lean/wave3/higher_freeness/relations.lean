module
public import wave3.higher_freeness.wave
public import wave3.higher_freeness.bridge

@[expose] public section
noncomputable section
namespace Wave3.HigherFreeness.Seven
open Certifier Complex Matrix
abbrev E := Fin 15 → ℝ
abbrev O := Fin 20 → ℝ

def rel (x y : ℝ) (e : E) (o : O) (f : ℝ × ℝ → ℝ) :=
  (∑ j, jet f (evenP j).1 (evenP j).2 x y * e j) +
    ∑ j, jet f (oddP j).1 (oddP j).2 x y * o j

def dotE (i : Fin 15) (e : E) := ∑ j, (even i j:ℝ) * (sign (evenP j)*e j)
def dotO (i : Fin 15) (o : O) := ∑ j, (odd i j:ℝ) * (sign (oddP j)*o j)

theorem pure (x y : ℝ) (e : E) (o : O) (i : Fin 15) (c : ℂ) :
    rel x y e o (wave c (base i)) =
      (c * phase (angle (base i) x y)).re * dotE i e +
      (c * I * phase (angle (base i) x y)).re * dotO i o := by
  simp only [rel,jet_even,jet_odd,dotE,dotO,even,odd,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring

def ve (e : E) (j : Fin 15) : ℂ := ↑(sign (evenP j)*e j)
def vo (o : O) (j : Fin 20) : ℂ := ↑(sign (oddP j)*o j)

theorem pure_elim (x y : ℝ) (e : E) (o : O)
    (h : ∀ i, rel x y e o (wave 1 (base i)) = 0)
    (g : ∀ i, rel x y e o (wave (-I) (base i)) = 0) :
    e = 0 ∧ C odd *ᵥ vo o = 0 := by
  have hp (i : Fin 15) : dotE i e = 0 ∧ dotO i o = 0 := by
    have a := h i
    have b := g i
    rw [pure] at a b
    simp [phase,mul_re] at a b
    let t := angle (base i) x y
    have ht := Real.cos_sq_add_sin_sq t
    unfold t at *
    constructor
    · linear_combination Real.cos (angle (base i) x y) * a +
        Real.sin (angle (base i) x y) * b - dotE i e * ht
    · linear_combination Real.cos (angle (base i) x y) * b -
        Real.sin (angle (base i) x y) * a - dotO i o * ht
  have he : C even *ᵥ ve e = 0 := by
    funext i
    simpa [C,Matrix.mulVec,dotProduct,ve,dotE] using congrArg Complex.ofReal (hp i).1
  constructor
  · funext j
    have hj := congrFun (even_injective _ he) j
    simpa [ve,sign_ne] using hj
  · funext i
    simpa [C,Matrix.mulVec,dotProduct,vo,dotO] using congrArg Complex.ofReal (hp i).2

def rotate (i : Fin 5) : ℂ := if i.val % 2 = 0 then -I else -1
def component (i : Fin 5) (l : Fin 7) :=
  wave (rotate i * val (amp (block i) l)) (freq (block i),ell l)
def extra (i : Fin 5) (z : ℝ × ℝ) := ∑ l, component i l z
lemma extra_ok (i : Fin 5) : SmoothRow (extra i) :=
  SmoothRow.sum (component i) (fun _ => wave_ok ..)

def modulated (b : Fin 3) (x y : ℝ) (j : Fin 20) :=
  phase (freq b * x) * signal (term b j) y

lemma mode (i : Fin 5) (l : Fin 7) (j : Fin 20) (x y : ℝ) :
    jet (component i l) (oddP j).1 (oddP j).2 x y =
      sign (oddP j) * (rotate i * I * phase (freq (block i)*x) *
        (phase (ell l*y) * val (term (block i) j l))).re := by
  unfold component
  rw [jet_odd]
  simp only [angle,phase_add]
  have e : val (term (block i) j l) = val (amp (block i) l) *
      (mon (oddP j) (freq (block i),ell l) : ℂ) := by
    simp [term,ell,prod,val]
    ring
  rw [e]
  generalize val (amp (block i) l) = a
  generalize phase ((freq (block i):ℝ)*x) = b
  generalize phase ((ell l:ℝ)*y) = c
  simp only [Complex.mul_re,Complex.mul_im,Complex.intCast_re,Complex.intCast_im]
  ring

lemma extra_jet (i : Fin 5) (j : Fin 20) (x y : ℝ) :
    jet (extra i) (oddP j).1 (oddP j).2 x y =
      sign (oddP j) * part i (modulated (block i) x y j) := by
  unfold extra
  rw [jet_sum (component i) (fun _ => wave_ok ..)]
  simp_rw [mode]
  rw [← Finset.mul_sum,← Complex.re_sum,← Finset.mul_sum]
  unfold modulated signal
  rw [mul_assoc (rotate i * I)]
  by_cases h : i.val % 2 = 0 <;> simp [rotate,part,h]

end Wave3.HigherFreeness.Seven
