module
public import wave3.higher_freeness.elimination
public import wave3.higher_freeness.spectrum

@[expose] public section
noncomputable section
namespace Wave3.HigherFreeness.Seven
open Certifier Complex
open scoped ComplexConjugate

theorem ev_ofFn (u : ℂ) {n : ℕ} (a : Fin n → G) :
    ev u (List.ofFn a) = ∑ i, u^i.val * val (a i) := by
  induction n with
  | zero => simp [ev]
  | succ n ih =>
    rw [List.ofFn_succ,ev,ih,Fin.sum_univ_succ,Finset.mul_sum]
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

def ell (l : Fin 7) : ℤ := (l.val:ℤ)-3
def signal (a : Fin 7 → G) (y : ℝ) :=
  ∑ l : Fin 7, phase (ell l * y) * val (a l)

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase,add_mul,Complex.exp_add]

lemma phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  simp [phase,← Complex.exp_conj]

lemma shift (y : ℝ) (l : Fin 7) :
    phase y ^ l.val = phase y ^ 3 * phase (ell l*y) := by
  unfold phase ell
  rw [← Complex.exp_natCast_mul,← Complex.exp_natCast_mul,← Complex.exp_add]
  push_cast
  ring_nf

lemma shifted (a : Fin 7 → G) (y : ℝ) :
    ∑ l : Fin 7, phase y ^ l.val * val (a l) = phase y ^ 3 * signal a y := by
  unfold signal
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [shift, mul_assoc]

lemma shifted_rev (a : Fin 7 → G) (y : ℝ) :
    ∑ l : Fin 7, phase y ^ l.val * conj (val (a l.rev)) =
      phase y ^ 3 * conj (signal a y) := by
  rw [← Equiv.sum_comp Fin.revPerm]
  unfold signal
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  change phase y ^ l.rev.val * conj (val (a l.rev.rev)) = _
  have e : ell l.rev = -ell l := by unfold ell; rw [Fin.val_rev]; omega
  rw [Fin.rev_rev,shift,e,Int.cast_neg,neg_mul,phase_neg,map_mul,mul_assoc]

def part (i : Fin 5) (z : ℂ) : ℝ := if i.val % 2 = 0 then z.re else z.im

theorem mixed_entry (i : Fin 5) (j : Fin 20) (y : ℝ) :
    mixed (phase y) i j = phase y^3 * (2 * (part i (signal (term (block i) j) y) : ℂ)) := by
  let a := term (block i) j
  change ev (phase y) (raw i j) = _
  unfold raw
  rw [ev_ofFn]
  by_cases h : i.val % 2 = 0
  · have c (z w : G) : val (z.1+w.1,z.2-w.2) = val z + conj (val w) := by
      simp [val]; ring
    simp only [h,↓reduceIte,c,mul_add,Finset.sum_add_distrib,shifted,shifted_rev,part]
    rw [← mul_add,Complex.add_conj]
    push_cast
    rfl
  · have c (z w : G) : val (z.2+w.2,w.1-z.1) = -(val z - conj (val w))*I := by
      simp [val]
      linear_combination ((z.2 : ℂ) + w.2) * Complex.I_sq
    simp only [h,↓reduceIte,c,part]
    simp_rw [← mul_assoc,mul_neg,mul_sub]
    rw [← Finset.sum_mul,Finset.sum_neg_distrib,Finset.sum_sub_distrib,
      shifted,shifted_rev,← mul_sub,Complex.sub_conj]
    push_cast
    rw [neg_mul, mul_assoc, mul_assoc, Complex.I_mul_I]
    ring
end Wave3.HigherFreeness.Seven
