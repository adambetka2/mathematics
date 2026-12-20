module

public import gromov.multiplier
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

/-! The normal and gradient rows for the divergence system. No rank condition
is used in producing the rows. Normal weights can for example be cofactors
of the matrix of first derivatives. -/

set_option autoImplicit false
noncomputable section

open Matrix

namespace Gromov

variable {R : Type*} [CommRing R] [Algebra ℚ R]
    {W : Type*} [AddCommGroup W] [Module R W]
    {ι κ σ : Type*} [Fintype ι] [Fintype κ]

def hessian (D : ι → Derivation ℚ R R) (U : κ → ι → R)
    (slot : ι → ι → σ) (e : σ → W) (k : κ) : W :=
  ∑ i, ∑ j, D i (U k j) • e (slot i j)

omit [Fintype κ] in
theorem divergence_expansion (D : ι → Derivation ℚ R R) (nabla : ι → W →+ W)
    (product : ∀ i c x, nabla i (c • x) = D i c • x + c • nabla i x)
    (U : κ → ι → R) (slot : ι → ι → σ) (e : σ → W) (k : κ) :
    div nabla (flux U slot e k) =
      hessian D U slot e k + ∑ i, ∑ j, U k j • nabla i (e (slot i j)) := by
  simp only [div, flux, hessian, map_sum, product, Finset.sum_add_distrib]

/-- Every linear combination annihilating the gradient of X eliminates
all first derivatives of the density in the same combination of divergences. -/
theorem normal_mem (S : Submodule R W) (D : ι → Derivation ℚ R R)
    (nabla : ι → W →+ W)
    (product : ∀ i c x, nabla i (c • x) = D i c • x + c • nabla i x)
    (U : κ → ι → R) (slot : ι → ι → σ) (e : σ → W)
    (eqs : ∀ k, div nabla (flux U slot e k) ∈ S)
    (c : κ → R) (hn : ∀ j, (∑ k, c k * U k j) = 0) :
    (∑ k, c k • hessian D U slot e k) ∈ S := by
  have he : (∑ k, c k • div nabla (flux U slot e k)) ∈ S :=
    S.sum_mem fun k _ => S.smul_mem _ (eqs k)
  simp_rw [divergence_expansion D nabla product, smul_add] at he
  rw [Finset.sum_add_distrib] at he
  have zero : (∑ k, c k • ∑ i, ∑ j, U k j • nabla i (e (slot i j))) = 0 := by
    simp only [Finset.smul_sum, ← mul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_smul, hn, zero_smul]
  rwa [zero, add_zero] at he

variable [Fintype σ] [DecidableEq σ]

/-- Coefficient arrays are obtained by evaluating the same expressions on
the formal unit rows. This works for any labeling of symmetric slots. -/
def unitRows (R : Type*) [CommRing R] (s : σ) : σ → R := Pi.single s 1

omit [Algebra ℚ R] in
lemma eval_unit (e : σ → W) (s : σ) :
    Fintype.linearCombination R e (unitRows R s) = e s := by
  simp [Fintype.linearCombination_apply, unitRows, Pi.single_apply, ite_smul]

def normalMatrix (D : ι → Derivation ℚ R R) (U : κ → ι → R)
    (slot : ι → ι → σ) (c : σ → κ → R) : Matrix σ σ R :=
  Matrix.of fun r => ∑ k, c r k • hessian D U slot (unitRows R) k

def gradientMatrix (U : κ → ι → R) (slot : ι → ι → σ)
    (d : σ → κ → R) (i : ι) : Matrix σ σ R :=
  Matrix.of fun r => ∑ k, d r k • flux U slot (unitRows R) k i

def stackMatrix (D : ι → Derivation ℚ R R) (N : Matrix σ σ R)
    (B : ι → Matrix σ σ R) (f : R) : Matrix σ σ R :=
  N + ∑ i, D i f • B i

theorem stacked_divergence (S : Submodule R W) (D : ι → Derivation ℚ R R)
    (nabla : ι → W →+ W)
    (product : ∀ i c x, nabla i (c • x) = D i c • x + c • nabla i x)
    (U : κ → ι → R) (slot : ι → ι → σ) (e : σ → W)
    (eqs : ∀ k, div nabla (flux U slot e k) ∈ S)
    (c d : σ → κ → R) (hn : ∀ r j, (∑ k, c r k * U k j) = 0) (f : R) :
    Stacked S D U slot e f (stackMatrix D (normalMatrix D U slot c)
      (gradientMatrix U slot d) f) := by
  intro r
  refine ⟨d r, ?_⟩
  let L := Fintype.linearCombination R e
  have normal : L (normalMatrix D U slot c r) =
      ∑ k, c r k • hessian D U slot e k := by
    change L (∑ k, c r k • hessian D U slot (unitRows R) k) = _
    simp only [L, hessian, map_sum, map_smul, eval_unit]
  have grad (i : ι) : L (gradientMatrix U slot d i r) =
      ∑ k, d r k • flux U slot e k i := by
    change L (∑ k, d r k • flux U slot (unitRows R) k i) = _
    simp only [L, flux, map_sum, map_smul, eval_unit]
  have hrow :
      (stackMatrix D (normalMatrix D U slot c) (gradientMatrix U slot d) f) r =
      normalMatrix D U slot c r + ∑ i, D i f • (gradientMatrix U slot d i r) := by
    funext j
    simp only [stackMatrix, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  have he : rows (stackMatrix D (normalMatrix D U slot c) (gradientMatrix U slot d) f) e r =
      (∑ k, c r k • hessian D U slot e k) + ∑ k, d r k • symb D (flux U slot e k) f := by
    change L ((stackMatrix D (normalMatrix D U slot c) (gradientMatrix U slot d) f) r) = _
    rw [hrow, map_add, normal, map_sum]
    simp only [map_smul, grad, symb, Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [he, add_sub_cancel_right]
  exact normal_mem S D nabla product U slot e eqs _ (hn r)

end Gromov
end
