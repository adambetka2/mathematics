module
public import wave3.higher_freeness.certifier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
namespace Wave3.HigherFreeness
open Certifier Complex
open scoped ComplexConjugate

def spectrum (a : ℕ → G) : ℕ → P
  | 0 => [(0,0)]
  | n+1 => ((a n).1,-(a n).2) :: (spectrum a n ++ [a n])

def moments (a : ℕ → G) (s j : ℕ) : G :=
  ((a j).1 * ((j:ℤ)+1)^(2*s),(a j).2 * ((j:ℤ)+1)^(2*s))

def seedTable {r : ℕ} (a : Fin r → ℕ → G) : Table r :=
  fun i s => spectrum (moments (a i) s.val) (r+3)

noncomputable section

lemma ev_append (u : ℂ) (p q : P) :
    ev u (p ++ q) = ev u p + u^p.length * ev u q := by
  induction p with
  | nil => simp [ev]
  | cons a p ih => simp only [List.cons_append,ev,ih,List.length_cons,pow_succ]; ring

lemma spectrum_length (a : ℕ → G) (n : ℕ) : (spectrum a n).length = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [spectrum,ih]; omega

def phase (t : ℝ) : ℂ := Complex.exp (t * I)

lemma pair (a : G) (t : ℝ) (n : ℕ) :
    val (a.1,-a.2) + (phase t)^(2*(n+1))*val a =
    (phase t)^(n+1) * ((2*(a.1:ℝ)*Real.cos (((n:ℝ)+1)*t) -
      2*(a.2:ℝ)*Real.sin (((n:ℝ)+1)*t):ℝ):ℂ) := by
  let z := phase t ^ (n+1)
  have he : z = Complex.exp ((((n:ℝ)+1)*t:ℝ)*I) := by
    unfold z phase
    rw [← Complex.exp_natCast_mul]
    push_cast
    ring_nf
  have hn : z * conj z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,he,Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hr : 2*(val a*z).re = 2*(a.1:ℝ)*Real.cos (((n:ℝ)+1)*t) -
      2*(a.2:ℝ)*Real.sin (((n:ℝ)+1)*t) := by
    rw [he,Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    simp [val]; ring
  have hc : val (a.1,-a.2) = conj (val a) := by simp [val]
  rw [← hr, ← Complex.add_conj,hc,mul_comm 2 (n+1),pow_mul]
  change conj (val a) + z^2*val a = z * (val a*z + conj (val a*z))
  rw [map_mul]
  linear_combination -(conj (val a)) * hn

lemma ev_spectrum (a : ℕ → G) (t : ℝ) (m : ℕ) :
    ev (phase t) (spectrum a m) = (phase t)^m *
      ((∑ j : Fin m, (2*((a j.val).1:ℝ)*Real.cos (((j.val:ℝ)+1)*t) -
        2*((a j.val).2:ℝ)*Real.sin (((j.val:ℝ)+1)*t)):ℝ):ℂ) := by
  induction m with
  | zero => simp [spectrum,ev,val]
  | succ n ih =>
    rw [spectrum,ev,ev_append,spectrum_length,ih,Fin.sum_univ_castSucc]
    simp only [ev,Fin.val_castSucc,Fin.val_last,ofReal_add,mul_zero,add_zero]
    have h := pair (a n) t n
    rw [show 2*(n+1) = 2*n+1+1 by omega,pow_succ] at h
    linear_combination h

lemma ev_moments (a : ℕ → G) (t : ℝ) (m s : ℕ) :
    ev (phase t) (spectrum (moments a s) m) = (phase t)^m *
      ((∑ j : Fin m, ((j.val:ℝ)+1)^(2*s) *
        (2*((a j.val).1:ℝ)*Real.cos (((j.val:ℝ)+1)*t) -
        2*((a j.val).2:ℝ)*Real.sin (((j.val:ℝ)+1)*t)):ℝ):ℂ) := by
  rw [ev_spectrum]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  unfold moments
  push_cast
  ring
end
end Wave3.HigherFreeness
