module

public import gromov.curved.conormal_pivot

@[expose] public section

/-! Test the actual normal and divergence rows using a pure symmetric perturbation of one ambient Hessian. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R] [Algebra ℚ R] {P Q : Ideal R}
    {D : ι → Derivation ℚ R R} {F G : MvPolynomial ι R}

open Matrix
variable [Fintype ι] {κ σ : Type} [Fintype κ] [Fintype σ] [DecidableEq σ]
    {W : Type} [AddCommGroup W] [Module R W] {L : ι → W →+ W}
    {S : Submodule R W} {U : κ → ι → R} {e : σ → W} {slot : ι → ι → σ}
    {H : κ → ι → ι → R}

variable {K : Type} [Field K] {p : R →+* K} {ξ : ι → K}
  {M : Matrix σ σ (MvPolynomial ι R)} {k : σ}

variable [DecidableEq κ] {c d a b : σ → κ → R} {l : κ}

def symbolMatrix (U : κ → ι → R) (H : κ → ι → ι → R) (slot : ι → ι → σ)
    (c d : σ → κ → R) : Matrix σ σ (MvPolynomial ι R) :=
  Matrix.of fun r s => C (Stack.matrix H slot c r s) + ∑ i, X i * C (gradientMatrix U slot d i r s)

def Frozen (U : κ → ι → R) (c : σ → κ → R) :=
  ∀ v : Derivation ℚ R R, (∀ l i, v (U l i) = 0) → ∀ r l, v (c r l) = 0

def Probe (D : ι → Derivation ℚ R R) (P : Ideal R)
    (U : κ → ι → R) (H : κ → ι → ι → R) (l : κ) :=
  ∀ u : ι → R, Integral u → ∃ V : ℕ → Derivation ℚ R R, Shift D V u ∧ EventuallyStable V P ∧
    (∀ m r i, V m (U r i) = 0) ∧ (∀ m r i j, V (m+1) (H r i j) = 0) ∧
    (∀ r i j, V 0 (H r i j) = if r = l then u i * u j else 0)

omit [Fintype κ] [Fintype ι] [Fintype σ] in
lemma unit_constant (v : Derivation ℚ R R) (s t : σ) : v (unitRows R s t) = 0 := by
  by_cases h : s = t <;> simp [unitRows,Ne.symm,h]

omit [DecidableEq κ] [Fintype σ] in
lemma symbol_deriv (hc : Frozen U c) (hd : Frozen U d)
    {v : Derivation ℚ R R} (hu : ∀ l i, v (U l i) = 0) (r s : σ) :
    dx v (symbolMatrix U H slot c d r s) =
      C (∑ l, c r l * ∑ i, ∑ j, v (H l i j) * unitRows R (slot i j) s) := by
  have he (i) : v (gradientMatrix U slot d i r s) = 0 := by
    simp only [gradientMatrix,Matrix.of_apply,flux,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      map_sum,Derivation.leibniz,hd v hu,hu,unit_constant,mul_zero,zero_add,Finset.sum_const_zero]
  have hn : v (Stack.matrix H slot c r s) =
      ∑ l, c r l * ∑ i, ∑ j, v (H l i j) * unitRows R (slot i j) s := by
    simp only [Stack.matrix,Matrix.of_apply,Stack.zeroth,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      map_sum,Derivation.leibniz,hc v hu,unit_constant,mul_zero,zero_add,add_zero]
    simp only [mul_comm]
  rw [symbolMatrix,Matrix.of_apply,dx_add,dx_C,hn,← deriv_apply,map_sum (deriv v)]
  simp only [deriv_apply,dx_mul,dx_X,dx_C,he,map_zero,zero_mul,mul_zero,
    add_zero,Finset.sum_const_zero]

omit [DecidableEq κ] [Fintype σ] in
lemma symbol_fixed (hc : Frozen U c) (hd : Frozen U d)
    {v : Derivation ℚ R R} (hu : ∀ l i, v (U l i) = 0) (hh : ∀ l i j, v (H l i j) = 0)
    (r s : σ) : dx v (symbolMatrix U H slot c d r s) = 0 := by
  rw [symbol_deriv hc hd hu]
  simp [hh]

omit [Fintype σ] in
lemma symbol_shift (hc : Frozen U c) (hd : Frozen U d)
    {v : Derivation ℚ R R} {u : ι → R} (hu : ∀ l i, v (U l i) = 0)
    (hh : ∀ r i j, v (H r i j) = if r = l then u i * u j else 0)
    (r s : σ) : dx v (symbolMatrix U H slot c d r s) = C (c r l) * square slot u s := by
  rw [symbol_deriv hc hd hu,Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
  · simp [hh,square]
  intro t _ ht
  simp [hh,ht]


lemma partners (hv : Probe D P U H l)
    (hc : Frozen U c) (hd : Frozen U d) (ha : Frozen U a) (hb : Frozen U b)
    (h0 : ∀ i, c i l = 0) (h1 : ∀ i, i ≠ k → a i l = 0) (hk : a k l ∉ P) :
    Partner D P slot (minor U H slot c d) (symbolMatrix U H slot a b) k := by
  intro u hu
  obtain ⟨V,h,hp,hU,hh,hm⟩ := hv u hu
  refine ⟨V,h,hp,?_,fun m => symbol_fixed ha hb (hU _) (hh m),?_,?_⟩
  · intro n
    apply fixed_det (symbolMatrix U H slot c d)
    cases n with
    | zero =>
      intro i j
      rw [symbol_shift hc hd (hU _) hm,h0,map_zero,zero_mul]
    | succ m => exact symbol_fixed hc hd (hU _) (hh m)
  · intro i hi j
    rw [symbol_shift ha hb (hU _) hm,h1 i hi,map_zero,zero_mul]
  · exact ⟨a k l,hk,symbol_shift ha hb (hU _) hm k⟩

/-- At a characteristic direction, if one new normal row completes a simple pivot,
the determinant avoiding this row is stationary in every covector coordinate. -/
theorem stationary_minor (h : ∀ A, Test D U H slot A → eval₂Hom p ξ A = 0)
    (hs : ∀ i j, slot i j = slot j i) (hv : Probe D (RingHom.ker p) U H l)
    (hc : Frozen U c) (hd : Frozen U d) (ha : Frozen U a) (hb : Frozen U b)
    (hn : ∀ r j, (∑ t, c r t * U t j) = 0) (hn' : ∀ r j, (∑ t, a r t * U t j) = 0)
    (h0 : ∀ i, c i l = 0) (h1 : ∀ i, i ≠ k → a i l = 0) (hk : p (a k l) ≠ 0)
    {i j : ι} (he : eval₂Hom p ξ ((symbolMatrix U H slot a b).adjugate (slot i j) k) ≠ 0) :
    ∀ r, eval₂Hom p ξ (pderiv r (minor U H slot c d)) = 0 :=
  stationary h (.start c d hn) (.start a b hn') hs (partners hv hc hd ha hb h0 h1 hk) he

end Gromov.Curved.Conormal
end
