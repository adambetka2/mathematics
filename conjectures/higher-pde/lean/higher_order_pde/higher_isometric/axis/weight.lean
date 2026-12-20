module

public import higher_order_pde.higher_isometric.axis.variation

@[expose] public section

/-! The first two derivatives at an annihilating power. The rising factorial
in the second line comes from applying the first identity twice. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Descent
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring
open HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.Axis

variable {R M I : Type} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  {D : I → Derivation ℚ R R} {T : I → M →+ M} {S : Submodule R M}
  {f : R} {k : ℕ} {u : M}

lemma at_first (H : System D T S) (h : f ^ (k+1) • u ∈ S) (i : I) :
    f ^ (k+1) • T i u + (↑(k+1 : ℕ) * D i f) • (f^k • u) ∈ S := by
  have hh := H.closed i _ h
  rw [H.product,Derivation.leibniz_pow,Nat.add_sub_cancel,nsmul_eq_mul,smul_eq_mul] at hh
  rw [add_comm,smul_smul]
  convert hh using 3
  ring

lemma next_power (H : System D T S) (h : f ^ k • u ∈ S) (i : I) :
    f ^ (k+1) • T i u ∈ S := by
  have he : f^(k+1) • u ∈ S := by rw [pow_succ',mul_smul]; exact S.smul_mem _ h
  have hh := at_first H he i
  simpa only [add_sub_cancel_right] using S.sub_mem hh (S.smul_mem (↑(k+1 : ℕ) * D i f) h)

lemma at_second (H : System D T S) (h : f ^ (k+1) • u ∈ S) (i j : I) :
    f ^ (k+2) • T i (T j u) -
      ((↑(k+2 : ℕ) * ↑(k+1 : ℕ)) * (D i f * D j f)) • (f^k • u) ∈ S := by
  have hi := at_first H (next_power H h j) i
  have hj := S.smul_mem (↑(k+2 : ℕ) * D i f) (at_first H h j)
  rw [smul_add,smul_smul (↑(k+2 : ℕ) * D i f) (↑(k+1 : ℕ) * D j f)] at hj
  have ht := S.sub_mem hi hj
  rw [show ∀ x y z : M, x+y-(y+z) = x-z from fun _ _ _ => by abel] at ht
  rw [show (↑(k+2 : ℕ) * ↑(k+1 : ℕ)) * (D i f * D j f) =
     (↑(k+2 : ℕ) * D i f) * (↑(k+1 : ℕ) * D j f) by ring]
  exact ht

end HigherOrderPDE.HigherIsometric.Axis
