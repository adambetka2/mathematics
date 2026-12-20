module

public import gromov.curved.slice.separate

@[expose] public section

/-! Coefficientwise field derivations commute with formal differentiation and fix the source variables. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Slice
open MvPowerSeries

variable {σ K : Type} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]

def raw (δ : Derivation ℚ K K) (f : Series σ K) : Series σ K := fun a => δ (coeff a f)

omit [Fintype σ] [DecidableEq σ] in
lemma raw_coeff (δ : Derivation ℚ K K) (f : Series σ K) (a : Power σ) :
    coeff a (raw δ f) = δ (coeff a f) := rfl

def vary (δ : Derivation ℚ K K) : Derivation ℚ (Series σ K) (Series σ K) where
  toFun := raw δ
  map_add' := by intros; ext; simp [raw_coeff]
  map_smul' := by
    intro a f
    ext d
    change δ (a • (coeff d f)) = a • δ (coeff d f)
    exact δ.toLinearMap.map_smul a (coeff d f)
  map_one_eq_zero' := by
    change raw δ (1 : Series σ K) = 0
    ext d
    rw [raw_coeff,coeff_one]
    split <;> simp
  leibniz' := by
    intro f g
    change raw δ (f*g) = f • raw δ g + g • raw δ f
    ext d
    rw [raw_coeff,smul_eq_mul,smul_eq_mul,mul_comm g,map_add,coeff_mul,coeff_mul,coeff_mul]
    simp only [map_sum,Derivation.leibniz,smul_eq_mul,raw_coeff,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

variable (δ : Derivation ℚ K K)

omit [Fintype σ] in
lemma vary_coeff (f : Series σ K) (a : Power σ) :
    coeff a (vary δ f) = δ (coeff a f) := rfl

omit [Fintype σ] in
lemma vary_const (f : Series σ K) :
    constantCoeff (vary δ f) = δ (constantCoeff f) := rfl

omit [Fintype σ] in
lemma vary_C (v : K) : vary δ (C v : Series σ K) = C (δ v) := by
  ext d
  rw [vary_coeff,coeff_C,coeff_C]
  split <;> simp

omit [Fintype σ] in
lemma vary_X (i : σ) : vary δ (X i) = 0 := by
  ext d
  rw [vary_coeff,coeff_X]
  split <;> simp

omit [Fintype σ] in
lemma vary_deriv (i : σ) (f : Series σ K) :
    pderiv i (vary δ f) = vary δ (pderiv i f) := by
  ext d
  simp [vary_coeff,coeff_pderiv,Derivation.leibniz,mul_comm]

end Gromov.Curved.Conormal.Slice
end
