module
public import wave3.free_tori.three_rank
@[expose] public section
noncomputable section
namespace Wave3.FreeTori.Tri
open Wave3.MixedHessian Real Matrix
abbrev P := Space (Fin 3)
def z : Fin 3 → ℤ := ![0,0,1]
def w (b : ℤ) : Fin 3 → ℤ := ![1,b,0]
def amp (k a b t : ℝ) := k + a*sin t + b*cos t
lemma ok (k a b : ℝ) : Loop (amp k a b) :=
  ⟨by unfold amp; fun_prop, by intro x; simp [amp]⟩
lemma da (k a b : ℝ) : deriv (amp k a b) = amp 0 (-b) a := by
  funext t
  unfold amp
  rw [(((((hasDerivAt_sin t).const_mul a).const_add k).fun_add
    ((hasDerivAt_cos t).const_mul b))).deriv]
  ring

variable {A B : ℝ → ℝ}
set_option maxHeartbeats 1000000 in
lemma dz (ha : Loop A) (hb : Loop B) (b : ℤ) (x : P) :
    let a := angle (w b) x
    let t := angle z x
    let R := D (modR 0 A B (w b) z) 2 x
    let S := D (modI 0 A B (w b) z) 2 x
    (cos a * R + sin a * S = deriv A t) ∧
    (-sin a * R + cos a * S = deriv B t) := by
  simp only [modR,modI,
    add_d (add_ok (wave_ok ..) ((ha.pull z).mul (wave_ok ..))).smooth
      ((hb.pull z).mul (wave_ok ..)).smooth,
    add_d (wave_ok ..).smooth ((ha.pull z).mul (wave_ok ..)).smooth,
    prodD (ha.pull z).smooth (wave_ok ..).smooth,
    prodD (hb.pull z).smooth (wave_ok ..).smooth,Pi.add_apply,Pi.mul_apply,
    wave_d,ha.first,hb.first,Function.comp_apply,wave]
  have hw : w b 2 = 0 := rfl
  have hz : z 2 = 1 := rfl
  simp only [hw,hz,Int.cast_zero,Int.cast_one]
  constructor
  · linear_combination deriv A (angle z x) * cos_sq_add_sin_sq (angle (w b) x)
  · linear_combination deriv B (angle z x) * cos_sq_add_sin_sq (angle (w b) x)

def test (f : P → ℝ) (x : P) (Z W X Y T : ℝ) :=
  D f 2 x*Z + H f 2 2 x*W + H f 0 1 x*X + H f 0 2 x*Y + H f 1 2 x*T

set_option maxHeartbeats 1500000 in
lemma project (ha : Loop A) (hb : Loop B) (b : ℤ) (x : P) (Z W X Y T : ℝ)
    (r : test (modR 0 A B (w b) z) x Z W X Y T = 0)
    (i : test (modI 0 A B (w b) z) x Z W X Y T = 0) :
    let t := angle z x
    (deriv A t*Z + deriv (deriv A) t*W - A t*b*X - deriv B t*(Y+b*T) = 0) ∧
    (deriv B t*Z + deriv (deriv B) t*W - B t*b*X + deriv A t*(Y+b*T) = 0) := by
  have a := dz ha hb b x
  have d := mod_rotate 0 ha hb (w b) z 2 2 x
  have e := mod_rotate 0 ha hb (w b) z 0 1 x
  have f := mod_rotate 0 ha hb (w b) z 0 2 x
  have g := mod_rotate 0 ha hb (w b) z 1 2 x
  have h0 : w b 0 = 1 := rfl
  have h1 : w b 1 = b := rfl
  have h2 : w b 2 = 0 := rfl
  have z0 : z 0 = 0 := rfl
  have z1 : z 1 = 0 := rfl
  have z2 : z 2 = 1 := rfl
  simp only [h0,h1,h2,z0,z1,z2,Int.cast_zero,Int.cast_one] at d e f g
  unfold test at r i
  constructor
  · linear_combination cos (angle (w b) x)*r + sin (angle (w b) x)*i -
      Z*a.1-W*d.1-X*e.1-Y*f.1-T*g.1
  · linear_combination -sin (angle (w b) x)*r + cos (angle (w b) x)*i -
      Z*a.2-W*d.2-X*e.2-Y*f.2-T*g.2
end Wave3.FreeTori.Tri
