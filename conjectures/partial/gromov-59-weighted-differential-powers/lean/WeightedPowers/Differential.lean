module

public import WeightedPowers.Grid
public import WeightedPowers.Proof
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Weighted.EvenPowers

open MvPolynomial

variable {n p d : ℕ}

lemma applyPoly_C (c : ℝ) : applyPoly (n := n) (C c) = fun _ => c := by
  funext x
  exact eval_C c

lemma applyPoly_X (i : Fin n) : applyPoly (X i) =
    ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) := by
  funext x
  exact eval_X i

lemma applyPoly_mul (P Q : Poly n) : applyPoly (P*Q) = applyPoly P * applyPoly Q :=
  funext fun _ => map_mul _ _ _

lemma applyPoly_add (P Q : Poly n) : applyPoly (P+Q) = applyPoly P + applyPoly Q :=
  funext fun _ => map_add _ _ _

lemma applyPoly_mem (P : Poly n) : applyPoly P ∈ polynomials ℝ n := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [applyPoly_C]; exact Subalgebra.algebraMap_mem _ _
  | add P Q hp hq => rw [applyPoly_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X P i hp =>
    rw [applyPoly_mul, applyPoly_X]
    exact Subalgebra.mul_mem _ hp ((polynomial_closed n).lin _)

lemma smooth_poly (P : Poly n) : Differentiable ℝ (applyPoly P) :=
  (polynomial_closed n).smooth _ (applyPoly_mem _)

def linearForm (a : Point n) : Poly n := ∑ i, C (a i) * X i

lemma linearForm_apply (a x : Point n) : eval x (linearForm a) = ∑ i, a i * x i := by
  simp [linearForm]

lemma expand (f : Point n →L[ℝ] ℝ) (x : Point n) :
    f x = ∑ i, f (Pi.single i 1) * x i := by
  have hx : ∑ i, x i • (Pi.single i 1 : Point n) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← hx]
  simp [map_sum,mul_comm]

lemma poly_of_mem {f : Point n → ℝ} (hf : f ∈ polynomials ℝ n) :
    ∃ P : Poly n, applyPoly P = f := by
  induction hf using Algebra.adjoin_induction with
  | mem l hl =>
    obtain ⟨L,rfl⟩ := hl
    exact ⟨linearForm (fun i => L (Pi.single i 1)), funext fun x =>
      (linearForm_apply _ _).trans (expand L x).symm⟩
  | algebraMap c => exact ⟨C c,applyPoly_C _⟩
  | mul f g _ _ hf hg =>
    obtain ⟨P,rfl⟩ := hf
    obtain ⟨Q,rfl⟩ := hg
    exact ⟨P*Q,applyPoly_mul _ _⟩
  | add f g _ _ hf hg =>
    obtain ⟨P,rfl⟩ := hf
    obtain ⟨Q,rfl⟩ := hg
    exact ⟨P+Q,applyPoly_add _ _⟩

lemma coordinate (P : Poly n) (x : Point n) (i : Fin n) :
    fderiv ℝ (applyPoly P) x (Pi.single i 1) = eval x (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [applyPoly_C]
  | add P Q hp hq => simp [applyPoly_add, fderiv_add (smooth_poly P x) (smooth_poly Q x),hp,hq]
  | mul_X P j hp =>
    rw [applyPoly_mul, fderiv_mul (smooth_poly P x) (smooth_poly _ x), pderiv_mul, applyPoly_X,
      ContinuousLinearMap.fderiv]
    by_cases h : j = i
    · subst j
      simp [hp,applyPoly,add_comm,mul_comm]
    simp [hp,pderiv_X_of_ne h,h,mul_comm]

def directional (Q : Poly n) (v : Point n) : Poly n := ∑ i, pderiv i Q * C (v i)

lemma direction (Q : Poly n) (x v : Point n) :
    fderiv ℝ (applyPoly Q) x v = eval x (directional Q v) := by
  rw [expand]
  simp [directional, coordinate]

lemma atom_evaluate (P Q : Poly n) (p : ℕ) (x v : Point n) :
    atom p P Q (x,v) = eval x ((P * directional Q v)^p) := by
  rw [atom, direction]
  simp [applyPoly]

lemma atom_nonneg (he : Even p) (P Q : Poly n) (w : Point n × Point n) : 0 ≤ atom p P Q w :=
  he.pow_nonneg _

lemma atom_scale (P Q : Poly n) (c : ℝ) (p : ℕ) (w : Point n × Point n) :
    atom p (c • P) Q w = c^p * atom p P Q w := by
  simp [atom, applyPoly, smul_eq_C_mul, mul_assoc, mul_pow]

end Wave3.Weighted.EvenPowers
end
