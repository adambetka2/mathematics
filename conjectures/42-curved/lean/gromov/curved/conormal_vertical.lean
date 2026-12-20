module

public import gromov.curved.conormal_span

@[expose] public section

/-! Highest map variation of the Poisson bracket under successive pure symmetric jet variations. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R] [Algebra ℚ R] {P Q : Ideal R}
    {D : ι → Derivation ℚ R R} {F G : MvPolynomial ι R}

variable [Fintype ι] {V : ℕ → Derivation ℚ R R} {u : ι → R}

def Shift (D : ι → Derivation ℚ R R) (V : ℕ → Derivation ℚ R R) (u : ι → R) :=
  ∀ k i a, V (k+1) (D i a) = D i (V (k+1) a) + u i * V k a

def Order (V : ℕ → Derivation ℚ R R) (F : MvPolynomial ι R) (k : ℕ) :=
  ∀ j, k < j → dx (V j) F = 0

def speed (u : ι → R) (F : MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ i, pderiv i F * C (u i)

lemma Shift.comm (h : Shift D V u) (k : ℕ) (i : ι) (G : MvPolynomial ι R) :
    dx (V (k+1)) (dx (D i) G) =
      dx (D i) (dx (V (k+1)) G) + C (u i) * dx (V k) G := by
  ext m
  rw [dx_coeff,dx_coeff,AddMonoidAlgebra.coeff_add,add_apply,
    dx_coeff,dx_coeff,coeff_C_mul,dx_coeff,h]

lemma dx_bracket (v : Derivation ℚ R R) (D : ι → Derivation ℚ R R)
    {F G : MvPolynomial ι R} (hf : dx v F = 0) (hg : dx v G = 0) :
    dx v (poisson D F G) =
      ∑ i, (pderiv i F * dx v (dx (D i) G) - pderiv i G * dx v (dx (D i) F)) := by
  rw [← deriv_apply,poisson,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub,deriv_apply,deriv_apply,dx_mul,dx_mul,dx_pderiv,dx_pderiv,hf,hg]
  simp

lemma leading (h : Shift D V u) {k : ℕ} (hf : dx (V (k+1)) F = 0)
    (hg : dx (V (k+1)) G = 0) :
    dx (V (k+1)) (poisson D F G) =
      speed u F * dx (V k) G - speed u G * dx (V k) F := by
  rw [dx_bracket _ D hf hg]
  simp only [h.comm,hf,hg,dx_zero,zero_add,speed,Finset.sum_sub_distrib,
    Finset.sum_mul,mul_assoc]

lemma order_step (h : Shift D V u) {k : ℕ} (hf : Order V F 0) (hg : Order V G k) :
    Order V (poisson D F G) (k+1) := by
  intro j hj
  cases j with
  | zero => omega
  | succ a =>
    rw [leading h (hf _ (by omega)) (hg _ (by omega)),hf _ (by omega),hg _ (by omega)]
    simp

lemma order_iter (h : Shift D V u) (hf : Order V F 0) (hg : Order V G 0) (a : ℕ) :
    Order V ((poisson D F)^[a] G) a := by
  induction a with
  | zero => exact hg
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    exact order_step h hf ih

theorem leading_iter (h : Shift D V u) (hf : Order V F 0) (hg : Order V G 0) (a : ℕ) :
    dx (V (a+1)) ((poisson D F)^[a+1] G) =
      speed u F ^ a * (speed u F * dx (V 0) G - speed u G * dx (V 0) F) := by
  induction a with
  | zero =>
    rw [pow_zero,one_mul]
    exact leading h (hf 1 (by decide)) (hg 1 (by decide))
  | succ a ih =>
    rw [Function.iterate_succ_apply' (n := a+1),
      leading h (hf _ (by omega)) (order_iter h hf hg (a+1) _ (by omega)),
      ih,hf (a+1) (by omega),pow_succ']
    ring


variable {K : Type} [Field K] {p : R →+* K} {ξ : ι → K}

def EventuallyStable (V : ℕ → Derivation ℚ R R) (P : Ideal R) :=
  ∃ b, ∀ i ≥ b, ∀ f ∈ P, V i f ∈ P

theorem proportional (h : Shift D V u) (hf : Order V F 0) (hg : Order V G 0)
    (hs : EventuallyStable V (RingHom.ker p))
    (hz : ∀ j, eval₂Hom p ξ ((poisson D F)^[j] G) = 0)
    (hn : eval₂Hom p ξ (speed u F) ≠ 0) :
    eval₂Hom p ξ (speed u F) * eval₂Hom p ξ (dx (V 0) G) =
      eval₂Hom p ξ (speed u G) * eval₂Hom p ξ (dx (V 0) F) := by
  obtain ⟨b,hb⟩ := triangular (fun j => (poisson D F)^[j] G) V hz
    (fun i j => order_iter h hf hg j i) hs
  have he := hb (b+1) (by omega)
  rw [leading_iter h hf hg,map_mul,map_pow,map_sub,map_mul,map_mul] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hn))

/-- If the two principal variations are independent, every bracket equation forces
zero Hamiltonian velocity in this source direction. -/
theorem speed_zero (h : Shift D V u) (hf : Order V F 0) (hg : Order V G 0)
    (hs : EventuallyStable V (RingHom.ker p))
    (hz : ∀ j, eval₂Hom p ξ ((poisson D F)^[j] G) = 0)
    (h0 : eval₂Hom p ξ (dx (V 0) F) = 0)
    (h1 : eval₂Hom p ξ (dx (V 0) G) ≠ 0) :
    eval₂Hom p ξ (speed u F) = 0 := by
  by_contra hn
  have he := proportional h hf hg hs hz hn
  rw [h0,mul_zero] at he
  exact mul_ne_zero hn h1 he

end Gromov.Curved.Conormal
end
