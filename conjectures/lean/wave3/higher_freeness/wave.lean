module
public import wave3.higher_freeness.phase
public import wave3.higher_freeness.harmonics

@[expose] public section
noncomputable section
namespace Wave3.HigherFreeness.Seven
open Certifier Complex
open scoped ContDiff

def trigC (c : ℂ) (t : ℝ) : ℝ := (c * phase t).re
def wave (c : ℂ) (f : G) (z : ℝ × ℝ) := trigC c (f.1*z.1+f.2*z.2)

lemma trigC_eq (c : ℂ) (t : ℝ) : trigC c t = c.re * Real.cos t - c.im * Real.sin t := by
  simp [trigC,phase,Complex.mul_re]
lemma trigC_smooth (c : ℂ) : ContDiff ℝ ∞ (trigC c) := by
  simp_rw [show trigC c = fun t => c.re*Real.cos t-c.im*Real.sin t from funext (trigC_eq c)]
  fun_prop

lemma trigC_deriv (c : ℂ) : deriv (trigC c) = trigC (c*I) := by
  funext t
  have e := (((Real.hasDerivAt_cos t).const_mul c.re).sub
    ((Real.hasDerivAt_sin t).const_mul c.im)).deriv
  rw [show trigC c = fun t => c.re*Real.cos t-c.im*Real.sin t from funext (trigC_eq c)]
  change deriv ((fun t => c.re*Real.cos t) - fun t => c.im*Real.sin t) t = _
  rw [e,trigC_eq]
  simp
  ring

lemma trigC_iter (n : ℕ) (c : ℂ) : iteratedDeriv n (trigC c) = trigC (c*I^n) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ',trigC_deriv,ih,pow_succ']
    ring_nf

theorem wave_ok (c : ℂ) (f : G) : SmoothRow (wave c f) := by
  have hp : Function.Periodic (trigC c) (2*Real.pi) := by
    intro x; simp [trigC_eq]
  constructor
  · exact (trigC_smooth c).comp (by fun_prop : ContDiff ℝ ∞
      (fun z : ℝ × ℝ => (f.1:ℝ)*z.1+(f.2:ℝ)*z.2))
  · intro x y
    simp only [wave]
    rw [show (f.1:ℝ)*(x+2*Real.pi)+f.2*y = (f.1*x+f.2*y)+f.1*(2*Real.pi) by ring]
    exact hp.int_mul f.1 _
  · intro x y
    simp only [wave]
    rw [show (f.1:ℝ)*x+f.2*(y+2*Real.pi) = (f.1*x+f.2*y)+f.2*(2*Real.pi) by ring]
    exact hp.int_mul f.2 _

def sign (e : ℕ × ℕ) : ℝ := (-1:ℝ)^((e.1+e.2)/2)
lemma sign_ne (e : ℕ × ℕ) : sign e ≠ 0 := pow_ne_zero _ (by norm_num)
def angle (f : G) (x y : ℝ) : ℝ := (f.1:ℝ)*x+f.2*y

lemma pow_even : ∀ j : Fin 15, ((evenP j).1 + (evenP j).2) % 2 = 0 := by decide +kernel
lemma pow_odd : ∀ j : Fin 20, ((oddP j).1 + (oddP j).2) % 2 = 1 := by decide +kernel

lemma jet_even (j : Fin 15) (c : ℂ) (f : G) (x y : ℝ) :
    jet (wave c f) (evenP j).1 (evenP j).2 x y =
      sign (evenP j) * (mon (evenP j) f : ℝ) * (c * phase (angle f x y)).re := by
  unfold wave
  rw [jet_phase (trigC_smooth c),trigC_iter]
  have e := pow_even j
  have hi : I^((evenP j).1+(evenP j).2) = (sign (evenP j):ℂ) := by
    unfold sign
    push_cast
    rw [← Complex.I_sq,← pow_mul]
    congr 1; omega
  rw [hi]
  simp [trigC,angle,mon,mul_re,mul_im]
  ring

lemma jet_odd (j : Fin 20) (c : ℂ) (f : G) (x y : ℝ) :
    jet (wave c f) (oddP j).1 (oddP j).2 x y =
      sign (oddP j) * (mon (oddP j) f : ℝ) * (c * I * phase (angle f x y)).re := by
  unfold wave
  rw [jet_phase (trigC_smooth c),trigC_iter]
  have e := pow_odd j
  have hi : I^((oddP j).1+(oddP j).2) = I * (sign (oddP j):ℂ) := by
    unfold sign
    push_cast
    rw [← Complex.I_sq,← pow_mul,← pow_succ']
    congr 1; omega
  rw [hi]
  simp [trigC,angle,mon,mul_re,mul_im]
  ring
end Wave3.HigherFreeness.Seven
