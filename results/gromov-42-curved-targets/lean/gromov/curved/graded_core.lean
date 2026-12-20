module

public import gromov.curved.conormal_core

@[expose] public section

/-! The largest differential ideal inside a given ideal. Every minimal prime over it is stable in characteristic zero. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R] [Algebra ℚ R] {P Q : Ideal R}
    {D : ι → Derivation ℚ R R} {F G : MvPolynomial ι R}


def repeatD (D : ι → Derivation ℚ R R) : List ι → R → R
  | [], f => f
  | i::l, f => repeatD D l (D i f)

def stays (D : ι → Derivation ℚ R R) (P : Ideal R) (f : R) :=
  ∀ l, repeatD D l f ∈ P

lemma stays.next {f : R} (h : stays D P f) (i : ι) : stays D P (D i f) :=
  fun l => h (i::l)

lemma repeat_add (l : List ι) (f g : R) :
    repeatD D l (f+g) = repeatD D l f + repeatD D l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih => simp only [repeatD,map_add,ih]

lemma repeat_mul {f : R} (h : stays D P f) (g : R) (l : List ι) :
    repeatD D l (g*f) ∈ P := by
  induction l generalizing f g with
  | nil => exact P.mul_mem_left g (h [])
  | cons i l ih =>
    rw [repeatD,Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm f,repeat_add]
    exact P.add_mem (ih (h.next i) g) (ih h (D i g))

def core (D : ι → Derivation ℚ R R) (P : Ideal R) : Ideal R where
  carrier := {f | stays D P f}
  zero_mem' := by
    intro l
    induction l with
    | nil => exact P.zero_mem
    | cons i l ih => rwa [repeatD,map_zero]
  add_mem' := fun {f g} hf hg l => by rw [repeat_add]; exact P.add_mem (hf l) (hg l)
  smul_mem' := fun g _ h => repeat_mul h g

lemma core_le : core D P ≤ P := fun _ h => h []

lemma core_stable : Stable D (core D P) := fun i _ h => stays.next h i

lemma into_core {J : Ideal R} (h : J ≤ P) (hs : Stable D J) : J ≤ core D P := by
  intro f hf l
  induction l generalizing f with
  | nil => exact h hf
  | cons i l ih => exact ih (hs i _ hf)

theorem minimal_stable (hp : P ∈ Q.minimalPrimes) (d : Derivation ℚ R R)
    (hs : ∀ f ∈ Q, d f ∈ Q) : ∀ f ∈ P, d f ∈ P := by
  intro f hf
  have H : ∃ m : ℕ, ∃ b ∉ P, b * f^m ∈ Q := by
    obtain ⟨b,hb,m,hm⟩ := separate_component hp hf
    exact ⟨m,b^m,mt (hp.1.1.mem_of_pow_mem _) hb,by rwa [mul_comm,← mul_pow]⟩
  classical
  obtain ⟨b,hb,hm⟩ := Nat.find_spec H
  generalize he : Nat.find H = m at hm
  cases m with
  | zero =>
    simp only [pow_zero,mul_one] at hm
    exact (hb (hp.1.2 hm)).elim
  | succ m =>
    have hv := Q.sub_mem (Q.mul_mem_left b (hs _ hm)) (Q.mul_mem_left (d b) hm)
    rw [Derivation.leibniz,Derivation.leibniz_pow,Nat.add_sub_cancel,smul_eq_mul,
      smul_eq_mul,smul_eq_mul,nsmul_eq_mul] at hv
    have hh : ((↑(m+1 : ℕ) : R)*b^2*d f)*f^m ∈ Q := by
      convert hv using 1
      ring
    have hP := hp.1.1
    have hn : (↑(m+1 : ℕ) : R) ∉ P := by
      have hh : IsUnit (↑(m+1 : ℕ) : R) := by
        simpa using (isUnit_iff_ne_zero.mpr (by positivity : (↑(m+1 : ℕ) : ℚ) ≠ 0)).map
          (algebraMap ℚ R)
      exact fun ha => hP.ne_top (Ideal.eq_top_of_isUnit_mem _ ha hh)
    by_contra ht
    exact Nat.find_min H (show m < Nat.find H by omega)
      ⟨_,hP.mul_notMem (hP.mul_notMem hn (mt (hP.mem_of_pow_mem _) hb)) ht,hh⟩

end Gromov.Curved.Conormal
end
