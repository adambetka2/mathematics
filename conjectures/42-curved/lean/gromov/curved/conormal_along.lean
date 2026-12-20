module

public import gromov.curved.conormal_pivot

@[expose] public section

/-! Differentiate a double Poisson bracket first in the omitted row, then in the original row. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R] [Algebra ℚ R] {P Q : Ideal R}
    {D : ι → Derivation ℚ R R} {F G : MvPolynomial ι R}

variable [Fintype ι] {V : ℕ → Derivation ℚ R R} {u : ι → R}
    {K : Type} [Field K] {p : R →+* K} {ξ : ι → K}

def along (D : ι → Derivation ℚ R R) (F G : MvPolynomial ι R) :=
  ∑ i, pderiv i G * dx (D i) F

lemma along_mul (D : ι → Derivation ℚ R R) (F G H : MvPolynomial ι R) :
    along D F (G * H) = along D F G * H + G * along D F H := by
  simp only [along,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [pderiv_mul]; ring

lemma along_shift (h : Shift D V u) (hf : dx (V 1) F = 0) (H : MvPolynomial ι R) :
    dx (V 1) (along D F H) =
      along D F (dx (V 1) H) + speed u H * dx (V 0) F := by
  rw [← deriv_apply,along,map_sum]
  simp only [deriv_apply,dx_mul,dx_pderiv,h.comm 0,hf,dx_zero,zero_add,along,
    speed,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]

lemma along_double (hf : ∀ i, eval₂Hom p ξ (pderiv i F) = 0)
    (hh : eval₂Hom p ξ (poisson D F (poisson D F G)) = 0) :
    eval₂Hom p ξ (along D F (poisson D F G)) = 0 := by
  unfold poisson at hh ⊢
  simp only [map_sum,map_sub,map_mul,hf,zero_mul,zero_sub,Finset.sum_neg_distrib,
    neg_eq_zero] at hh
  simpa only [along,map_sum,map_mul,map_sub] using hh

lemma along_first (h : Shift D V u) (hf : dx (V 1) F = 0)
    (hg : dx (V 1) G = 0) (h0 : dx (V 0) F = 0)
    (h1 : eval₂Hom p ξ (dx (V 0) G) ≠ 0) (he : ∀ i, eval₂Hom p ξ (pderiv i F) = 0)
    (hz : eval₂Hom p ξ (dx (V 1) (along D F (poisson D F G))) = 0) :
    eval₂Hom p ξ (along D F (speed u F)) = 0 := by
  have hs : eval₂Hom p ξ (speed u F) = 0 := by simp only [speed,map_sum,map_mul,he,zero_mul,Finset.sum_const_zero]
  rw [along_shift h hf,leading (k := 0) h hf hg,h0,mul_zero,sub_zero,mul_zero,add_zero,
    along_mul,map_add,map_mul,map_mul,hs,zero_mul,add_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_right h1

omit [Algebra ℚ R] in
lemma pderiv_speed (u : ι → R) (F : MvPolynomial ι R) (i : ι) :
    pderiv i (speed u F) = speed u (pderiv i F) := by
  simp only [speed,map_sum,pderiv_mul,pderiv_C,mul_zero,add_zero]
  exact Finset.sum_congr rfl fun j _ => by rw [pderiv_comm i j]

lemma along_second (h : Shift D V u) (hf : dx (V 1) F = 0)
    (h0 : eval₂Hom p ξ (dx (V 0) F) ≠ 0) {w : ι → R}
    (hw : Integral w) (hz : eval₂Hom p ξ (dx (V 1) (along D F (speed w F))) = 0) :
    eval₂Hom p ξ (speed u (speed w F)) = 0 := by
  have he : dx (V 1) (speed w F) = 0 := by
    rw [← deriv_apply,speed,map_sum]
    simp [deriv_apply,dx_mul,dx_pderiv,hf,dx_C,show ∀ i, V 1 (w i) = 0 from
      fun i => by obtain ⟨z,hz⟩ := hw i; rw [hz]; simp]
  rw [along_shift h hf,he,show along D F 0 = 0 by simp [along],zero_add,map_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_right h0

end Gromov.Curved.Conormal
end
