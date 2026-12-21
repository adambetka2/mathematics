module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time Reversible Markov Semigroups, Varentropy, and Cutoff Window Bridge

Constructs the continuous-time heat kernel `heatKernel K t = exp(t • (P - I))` directly from
a finite symmetric Markov transition matrix `P` using Mathlib's matrix exponential, proves all
semigroup, positivity, stochasticity, Poisson-series, and ODE properties unconditionally,
establishes the exact martingale representation of varentropy, and proves the quantitative
Salez varentropy-to-TV mixing window bridge from spectral gap contraction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix
open Finset Filter Topology Real

namespace ExpanderCutoff

/-! ## 1. Finite Reversible Markov Kernels & Constructive Continuous-Time Semigroup -/

/-- A finite symmetric (reversible w.r.t. uniform measure) Markov transition kernel on `V`. -/
structure RevKernel (V : Type*) [Fintype V] [DecidableEq V] where
  P : Matrix V V ℝ
  nonneg : ∀ x y, 0 ≤ P x y
  row_sum : ∀ x, ∑ y, P x y = 1
  symm : ∀ x y, P x y = P y x

namespace RevKernel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Generator `L = P - I`. -/
def gen (K : RevKernel V) : Matrix V V ℝ := K.P - 1

/-- Continuous-time Markov semigroup `P_t = exp(t (P - I))`. -/
def heatKernel (K : RevKernel V) (t : ℝ) : Matrix V V ℝ :=
  NormedSpace.exp (t • K.gen)

lemma col_sum (K : RevKernel V) (y : V) : ∑ x, K.P x y = 1 := by
  simpa [K.symm] using K.row_sum y

lemma transpose_eq (K : RevKernel V) : K.Pᵀ = K.P := by
  ext x y; exact K.symm y x

lemma gen_transpose (K : RevKernel V) : K.genᵀ = K.gen := by
  simp [gen, K.transpose_eq]

lemma pow_nonneg (K : RevKernel V) : ∀ k : ℕ, ∀ x y, 0 ≤ (K.P ^ k) x y
  | 0, x, y => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | k + 1, x, y => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (pow_nonneg K k x z) (K.nonneg z y)

lemma pow_row_sum (K : RevKernel V) : ∀ k : ℕ, ∀ x, ∑ y, (K.P ^ k) x y = 1
  | 0, x => by simp [Matrix.one_apply]
  | k + 1, x => by
    simp_rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ z, ∑ y, (K.P ^ k) x z * K.P z y
        = ∑ z, (K.P ^ k) x z * ∑ y, K.P z y := by
          refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ z, (K.P ^ k) x z := by simp [K.row_sum]
      _ = 1 := pow_row_sum K k x

lemma pow_symm (K : RevKernel V) (k : ℕ) : (K.P ^ k)ᵀ = K.P ^ k := by
  rw [Matrix.transpose_pow, K.transpose_eq]

lemma heatKernel_zero (K : RevKernel V) : K.heatKernel 0 = 1 := by
  simp [heatKernel]

lemma heatKernel_add (K : RevKernel V) (s t : ℝ) :
    K.heatKernel (s + t) = K.heatKernel s * K.heatKernel t := by
  unfold heatKernel
  rw [add_smul]
  exact Matrix.exp_add_of_commute (s • K.gen) (t • K.gen)
    ((Commute.refl K.gen).smul_left s |>.smul_right t)

lemma heatKernel_symm (K : RevKernel V) (t : ℝ) : (K.heatKernel t)ᵀ = K.heatKernel t := by
  unfold heatKernel
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, K.gen_transpose]

lemma heatKernel_symm_apply (K : RevKernel V) (t : ℝ) (x y : V) :
    K.heatKernel t x y = K.heatKernel t y x := by
  have h := congr_fun (congr_fun (K.heatKernel_symm t) y) x
  simpa [Matrix.transpose_apply] using h

lemma hasSum_exp_real (t : ℝ) :
    HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ)) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp t

lemma exp_smul_one (c : ℝ) :
    NormedSpace.exp (c • (1 : Matrix V V ℝ)) = Real.exp c • (1 : Matrix V V ℝ) := by
  have hd : c • (1 : Matrix V V ℝ) = Matrix.diagonal (fun _ : V => c) := by
    ext x y; simp [Matrix.diagonal, Matrix.one_apply]
  have hd2 : Real.exp c • (1 : Matrix V V ℝ) = Matrix.diagonal (fun _ : V => Real.exp c) := by
    ext x y; simp [Matrix.diagonal, Matrix.one_apply]
  rw [hd, Matrix.exp_diagonal, hd2]
  congr 1
  ext x
  have h1 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • ((fun _ : V => c) ^ n)) x)
      (NormedSpace.exp (fun _ : V => c) x) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (fun _ : V => c)).map
      (Pi.evalAddMonoidHom (fun _ : V => ℝ) x) (continuous_apply x)
  have h2 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • ((fun _ : V => c) ^ n)) x) (Real.exp c) :=
    (hasSum_exp_real c).congr_fun fun n => by
      simp [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, div_eq_inv_mul]
  exact h1.unique h2

lemma heatKernel_eq_exp_neg_smul (K : RevKernel V) (t : ℝ) :
    K.heatKernel t = Real.exp (-t) • NormedSpace.exp (t • K.P) := by
  unfold heatKernel gen
  have hsplit : t • (K.P - (1 : Matrix V V ℝ)) = (-t) • (1 : Matrix V V ℝ) + t • K.P := by
    rw [smul_sub, neg_smul]; abel
  have hcomm : Commute ((-t) • (1 : Matrix V V ℝ)) (t • K.P) := by
    simp [Commute, SemiconjBy]
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one, smul_mul_assoc, one_mul]

set_option backward.isDefEq.respectTransparency false in
lemma exp_matrix_hasSum_apply (A : Matrix V V ℝ) (x y : V) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • (A ^ k)) x y) (NormedSpace.exp A x y) := by
  open scoped Matrix.Norms.Operator in
  have hsum : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (A ^ k)) (NormedSpace.exp A) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have heval : Continuous (fun M : Matrix V V ℝ => M x y) :=
    (continuous_apply y).comp (continuous_apply x)
  exact hsum.map (AddMonoidHom.mk' (fun M : Matrix V V ℝ => M x y) (fun _ _ => rfl)) heval

/-- Exact Poisson-series expansion of every entry of `heatKernel K t`. -/
theorem heatKernel_poisson_hasSum (K : RevKernel V) (t : ℝ) (x y : V) :
    HasSum (fun k : ℕ => Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (K.P ^ k) x y)
      (K.heatKernel t x y) := by
  rw [K.heatKernel_eq_exp_neg_smul, Matrix.smul_apply, smul_eq_mul]
  have h1 := (exp_matrix_hasSum_apply (t • K.P) x y).mul_left (Real.exp (-t))
  refine h1.congr_fun fun k => ?_
  rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Non-negativity of the continuous-time heat kernel for all `t ≥ 0`. -/
theorem heatKernel_nonneg (K : RevKernel V) {t : ℝ} (ht : 0 ≤ t) (x y : V) :
    0 ≤ K.heatKernel t x y := by
  refine (K.heatKernel_poisson_hasSum t x y).nonneg fun k => ?_
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (div_nonneg (_root_.pow_nonneg ht k) (Nat.cast_nonneg _))) (K.pow_nonneg k x y)

/-- Positivity of `heatKernel K t x y` for `t > 0` whenever `y` is reachable from `x`. -/
theorem heatKernel_pos_of_reachable (K : RevKernel V) {t : ℝ} (ht : 0 < t) {x y : V}
    (hreach : ∃ k : ℕ, 0 < (K.P ^ k) x y) :
    0 < K.heatKernel t x y := by
  obtain ⟨k, hk⟩ := hreach
  have hterm : 0 < Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (K.P ^ k) x y := by
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    exact mul_pos (mul_pos (Real.exp_pos _) (div_pos (pow_pos ht k) hfac)) hk
  have hsum := K.heatKernel_poisson_hasSum t x y
  have hle := hsum.summable.le_tsum k fun m _ =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (div_nonneg (_root_.pow_nonneg ht.le m) (Nat.cast_nonneg _))) (K.pow_nonneg m x y)
  rw [hsum.tsum_eq] at hle
  linarith

/-- Row-stochasticity `∑ y, heatKernel K t x y = 1` for every `t : ℝ`. -/
theorem heatKernel_row_sum (K : RevKernel V) (t : ℝ) (x : V) :
    ∑ y, K.heatKernel t x y = 1 := by
  have hsum : HasSum (fun k : ℕ => ∑ y : V, Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (K.P ^ k) x y)
      (∑ y : V, K.heatKernel t x y) :=
    hasSum_sum fun y _ => K.heatKernel_poisson_hasSum t x y
  have hsimp : (fun k : ℕ => ∑ y : V, Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (K.P ^ k) x y) =
      fun k : ℕ => Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) := by
    funext k
    rw [← Finset.mul_sum, K.pow_row_sum k x, mul_one]
  rw [hsimp] at hsum
  have hexp : HasSum (fun k : ℕ => Real.exp (-t) * (t ^ k / (k.factorial : ℝ)))
      (Real.exp (-t) * Real.exp t) :=
    (hasSum_exp_real t).mul_left (Real.exp (-t))
  have heq := hsum.unique hexp
  rw [heq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

lemma heatKernel_col_sum (K : RevKernel V) (t : ℝ) (y : V) :
    ∑ x, K.heatKernel t x y = 1 := by
  simpa [K.heatKernel_symm_apply t] using K.heatKernel_row_sum t y

set_option backward.isDefEq.respectTransparency false in
lemma heatKernel_comm_gen (K : RevKernel V) (t : ℝ) :
    K.gen * K.heatKernel t = K.heatKernel t * K.gen := by
  open scoped Matrix.Norms.Operator in
  unfold heatKernel
  exact Commute.exp_right ((Commute.refl K.gen).smul_right t)

set_option backward.isDefEq.respectTransparency false in
/-- Kolmogorov forward/backward ODE: `d/dt (P_t(x, y)) = (L P_t)(x, y)`. -/
theorem heatKernel_hasDerivAt (K : RevKernel V) (t : ℝ) (x y : V) :
    HasDerivAt (fun s => K.heatKernel s x y) ((K.gen * K.heatKernel t) x y) t := by
  open scoped Matrix.Norms.Operator in
  have hmat : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • K.gen))
      (K.gen * NormedSpace.exp (t • K.gen)) t := by
    have h1 := hasDerivAt_exp_smul_const (𝔸 := Matrix V V ℝ) K.gen t
    have hcomm : NormedSpace.exp (t • K.gen) * K.gen = K.gen * NormedSpace.exp (t • K.gen) :=
      (K.heatKernel_comm_gen t).symm
    simpa [hcomm] using h1
  open scoped Matrix.Norms.Operator in
  let eval : Matrix V V ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M x y
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  exact eval.hasFDerivAt.comp_hasDerivAt t hmat

lemma heatKernel_hasDerivAt_right (K : RevKernel V) (t : ℝ) (x y : V) :
    HasDerivAt (fun s => K.heatKernel s x y) ((K.heatKernel t * K.gen) x y) t := by
  rw [← K.heatKernel_comm_gen t]
  exact K.heatKernel_hasDerivAt t x y

lemma heatKernel_continuous (K : RevKernel V) (x y : V) :
    Continuous (fun s => K.heatKernel s x y) :=
  continuous_iff_continuousAt.mpr fun t => (K.heatKernel_hasDerivAt t x y).continuousAt

/-- Applying the semigroup to a function: `(P_t f)(x) = ∑ y, P_t(x, y) f(y)`. -/
def applySemi (K : RevKernel V) (t : ℝ) (f : V → ℝ) : V → ℝ :=
  K.heatKernel t *ᵥ f

lemma applySemi_hasDerivAt (K : RevKernel V) (t : ℝ) (f : V → ℝ) (x : V) :
    HasDerivAt (fun s => K.applySemi s f x) ((K.gen *ᵥ K.applySemi t f) x) t := by
  have hsum : HasDerivAt (fun s => ∑ y : V, K.heatKernel s x y * f y)
      (∑ y : V, (K.gen * K.heatKernel t) x y * f y) t :=
    HasDerivAt.fun_sum fun y _ => (K.heatKernel_hasDerivAt t x y).mul_const (f y)
  refine hsum.congr_deriv ?_
  change ∑ y, (K.gen * K.heatKernel t) x y * f y = (K.gen *ᵥ (K.heatKernel t *ᵥ f)) x
  rw [Matrix.mulVec_mulVec]
  rfl

lemma applySemi_zero (K : RevKernel V) (f : V → ℝ) : K.applySemi 0 f = f := by
  simp [applySemi, K.heatKernel_zero]

lemma applySemi_add (K : RevKernel V) (s t : ℝ) (f : V → ℝ) :
    K.applySemi (s + t) f = K.applySemi s (K.applySemi t f) := by
  simp [applySemi, K.heatKernel_add, Matrix.mulVec_mulVec]

lemma applySemi_const (K : RevKernel V) (t c : ℝ) (x : V) :
    K.applySemi t (fun _ => c) x = c := by
  simp [applySemi, Matrix.mulVec, dotProduct, ← Finset.sum_mul, K.heatKernel_row_sum]

lemma applySemi_sum_eq (K : RevKernel V) (t : ℝ) (f : V → ℝ) :
    ∑ x, K.applySemi t f x = ∑ x, f x := by
  simp only [applySemi, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, K.heatKernel_col_sum t y, one_mul]

lemma applySemi_nonneg (K : RevKernel V) {t : ℝ} (ht : 0 ≤ t) {f : V → ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : V) : 0 ≤ K.applySemi t f x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (K.heatKernel_nonneg ht x y) (hf y)

end RevKernel

/-! ## 2. Entropy, Varentropy, Dirichlet Forms, and Discrete Carré du Champ -/

section Functionals

variable {V : Type*} [Fintype V]

/-- Shannon entropy `H(μ) = -∑_x μ(x) log μ(x)`. -/
def ent (μ : V → ℝ) : ℝ := -∑ x, μ x * Real.log (μ x)

/-- Relative entropy (KL divergence) `D(μ ‖ ν) = ∑_x μ(x) log (μ(x) / ν(x))`. -/
def kl (μ ν : V → ℝ) : ℝ := ∑ x, μ x * Real.log (μ x / ν x)

/-- Varentropy `V(μ) = Var_μ(-log μ)`. -/
def varentropy (μ : V → ℝ) : ℝ := ∑ x, μ x * (-Real.log (μ x) - ent μ) ^ 2

/-- Total variation distance `d_TV(μ, ν) = (1/2) ∑_x |μ(x) - ν(x)|`. -/
def tvDist (μ ν : V → ℝ) : ℝ := (1 / 2 : ℝ) * ∑ x, |μ x - ν x|

/-- Non-equilibrium Dirichlet bilinear form `E_μ(f, g) = (1/2) ∑_{x,y} μ(x) P(x,y) (f(y)-f(x))(g(y)-g(x))`. -/
def dirichlet (P : Matrix V V ℝ) (μ f g : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, ∑ y, μ x * P x y * (f y - f x) * (g y - g x)

/-- Discrete carré du champ `Γ(f, g)(x) = (1/2) ∑_y P(x,y) (f(y)-f(x))(g(y)-g(x))`. -/
def carre (P : Matrix V V ℝ) (f g : V → ℝ) (x : V) : ℝ :=
  (1 / 2 : ℝ) * ∑ y, P x y * (f y - f x) * (g y - g x)

/-- Generator application `(L f)(x) = ∑_y P(x, y) (f(y) - f(x))`. -/
def genApply (P : Matrix V V ℝ) (f : V → ℝ) (x : V) : ℝ :=
  ∑ y, P x y * (f y - f x)

lemma dirichlet_eq_sum_carre (P : Matrix V V ℝ) (μ f g : V → ℝ) :
    dirichlet P μ f g = ∑ x, μ x * carre P f g x := by
  unfold dirichlet carre
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

/-- Discrete product rule: `L(fg) = (Lf)g + f(Lg) + 2 Γ(f, g)`. -/
lemma genApply_mul (P : Matrix V V ℝ) (f g : V → ℝ) (x : V) :
    genApply P (fun y => f y * g y) x =
      genApply P f x * g x + f x * genApply P g x + 2 * carre P f g x := by
  unfold genApply carre
  rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => by ring

variable [DecidableEq V]

lemma dirichlet_nonneg (K : RevKernel V) {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (f : V → ℝ) :
    0 ≤ dirichlet K.P μ f f := by
  unfold dirichlet
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
  have h1 : 0 ≤ μ x * K.P x y := mul_nonneg (hμ x) (K.nonneg x y)
  have h2 : μ x * K.P x y * (f y - f x) * (f y - f x) = μ x * K.P x y * (f y - f x) ^ 2 := by ring
  rw [h2]
  exact mul_nonneg h1 (sq_nonneg _)

lemma genApply_eq_mulVec (K : RevKernel V) (f : V → ℝ) (x : V) :
    genApply K.P f x = (K.gen *ᵥ f) x := by
  unfold genApply RevKernel.gen
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec, Matrix.mulVec, dotProduct]
  have h1 : ∑ y, K.P x y * (f y - f x) = (∑ y, K.P x y * f y) - (∑ y, K.P x y) * f x := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [h1, K.row_sum x, one_mul]

/-- Self-adjointness of `L = P - I` on `ℓ²(V)`. -/
lemma sum_mul_genApply_symm (K : RevKernel V) (f g : V → ℝ) :
    ∑ x, f x * genApply K.P g x = ∑ x, genApply K.P f x * g x := by
  unfold genApply
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  have h1 : ∑ x, ∑ y, f x * (K.P x y * (g y - g x)) =
      (∑ x, ∑ y, K.P x y * f x * g y) - (∑ x, ∑ y, K.P x y * f x * g x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  have h2 : ∑ x, ∑ y, K.P x y * (f y - f x) * g x =
      (∑ x, ∑ y, K.P x y * f y * g x) - (∑ x, ∑ y, K.P x y * f x * g x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [h1, h2]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [K.symm y x]

/-- Exact identity for the uniform Dirichlet form `∑ f (-Lf) = E_1(f, f)`. -/
lemma sum_mul_neg_genApply_eq_dirichlet (K : RevKernel V) (f : V → ℝ) :
    -(∑ x, f x * genApply K.P f x) = dirichlet K.P (fun _ => 1) f f := by
  unfold dirichlet genApply
  simp_rw [one_mul]
  have hswap : ∑ x, ∑ y, K.P x y * (f y - f x) * (f y - f x) =
      ∑ x, ∑ y, K.P x y * (f y ^ 2 - 2 * f x * f y + f x ^ 2) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have h1 : ∑ x, ∑ y, K.P x y * f y ^ 2 = ∑ x, ∑ y, K.P x y * f x ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [K.symm y x]
  have h2 : ∑ x, f x * ∑ y, K.P x y * (f y - f x) =
      (∑ x, ∑ y, K.P x y * f x * f y) - (∑ x, ∑ y, K.P x y * f x ^ 2) := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  have h3 : ∑ x, ∑ y, K.P x y * (f y ^ 2 - 2 * f x * f y + f x ^ 2) =
      (∑ x, ∑ y, K.P x y * f y ^ 2) - 2 * (∑ x, ∑ y, K.P x y * f x * f y) +
        (∑ x, ∑ y, K.P x y * f x ^ 2) := by
    have ha : ∀ x, ∑ y, K.P x y * (f y ^ 2 - 2 * f x * f y + f x ^ 2) =
        (∑ y, K.P x y * f y ^ 2) - 2 * (∑ y, K.P x y * f x * f y) + (∑ y, K.P x y * f x ^ 2) := by
      intro x
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    simp_rw [ha, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hswap, h3, h1, h2]
  ring

/-! ## 3. Exact Martingale Representation of Varentropy -/

/-- Exact derivative of the conditional second moment `s ↦ E_{p_{t-s}}[(P_s f)^2]`:
it equals `-2 E_{p_{t-s}}(P_s f, P_s f)`. -/
theorem martingale_second_moment_hasDerivAt (K : RevKernel V) (o : V) (t : ℝ) (f : V → ℝ) (s : ℝ) :
    HasDerivAt (fun u => ∑ x, K.heatKernel (t - u) o x * (K.applySemi u f x) ^ 2)
      (-2 * dirichlet K.P (fun x => K.heatKernel (t - s) o x)
        (K.applySemi s f) (K.applySemi s f)) s := by
  have hterm : ∀ x, HasDerivAt
      (fun u => K.heatKernel (t - u) o x * (K.applySemi u f x) ^ 2)
      ((-(K.gen * K.heatKernel (t - s)) o x) * (K.applySemi s f x) ^ 2 +
        K.heatKernel (t - s) o x * (2 * K.applySemi s f x * (K.gen *ᵥ K.applySemi s f) x)) s := by
    intro x
    have h1 : HasDerivAt (fun u => K.heatKernel (t - u) o x)
        (-(K.gen * K.heatKernel (t - s)) o x) s := by
      have hd := (K.heatKernel_hasDerivAt (t - s) o x).comp s
        ((hasDerivAt_const s t).sub (hasDerivAt_id' s))
      refine hd.congr_deriv ?_; ring
    have h2 : HasDerivAt (fun u => (K.applySemi u f x) ^ 2)
        (2 * K.applySemi s f x * (K.gen *ᵥ K.applySemi s f) x) s := by
      have hd := (K.applySemi_hasDerivAt s f x).pow 2
      refine hd.congr_deriv ?_; ring
    exact h1.mul h2
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hterm x
  refine hsum.congr_deriv ?_
  set μ : V → ℝ := fun x => K.heatKernel (t - s) o x
  set g : V → ℝ := K.applySemi s f
  have hLμ : ∀ x, (K.gen * K.heatKernel (t - s)) o x = genApply K.P μ x := by
    intro x
    have hsymm : (K.gen * K.heatKernel (t - s)) o x = (K.gen * K.heatKernel (t - s)) x o := by
      have ht1 : (K.gen * K.heatKernel (t - s))ᵀ = K.gen * K.heatKernel (t - s) := by
        rw [Matrix.transpose_mul, K.heatKernel_symm, K.gen_transpose, K.heatKernel_comm_gen]
      have h := congr_fun (congr_fun ht1 x) o
      simpa [Matrix.transpose_apply] using h
    rw [hsymm, genApply_eq_mulVec]
    change ∑ y, K.gen x y * K.heatKernel (t - s) y o = ∑ y, K.gen x y * K.heatKernel (t - s) o y
    refine Finset.sum_congr rfl fun y _ => by rw [K.heatKernel_symm_apply]
  have hLg : ∀ x, (K.gen *ᵥ g) x = genApply K.P g x := fun x => (genApply_eq_mulVec K g x).symm
  simp_rw [hLμ, hLg]
  have hsplit : ∑ x, (-genApply K.P μ x * g x ^ 2 + μ x * (2 * g x * genApply K.P g x)) =
      -(∑ x, genApply K.P μ x * g x ^ 2) + ∑ x, μ x * (2 * g x * genApply K.P g x) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsplit, ← sum_mul_genApply_symm K μ (fun x => g x ^ 2)]
  have hsq : ∀ x, genApply K.P (fun y => g y ^ 2) x =
      2 * g x * genApply K.P g x + 2 * carre K.P g g x := by
    intro x
    have h := genApply_mul K.P g g x
    have hfun : (fun y => g y * g y) = fun y => g y ^ 2 := funext fun y => (sq _).symm
    rw [hfun] at h
    linarith
  simp_rw [hsq]
  rw [dirichlet_eq_sum_carre]
  have hcomb : -(∑ x, μ x * (2 * g x * genApply K.P g x + 2 * carre K.P g g x)) +
      ∑ x, μ x * (2 * g x * genApply K.P g x) =
      -2 * ∑ x, μ x * carre K.P g g x := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  exact hcomb

/-- **Exact Martingale Representation of Varentropy**: for every finite reversible chain `K`,
origin `o`, and `t ≥ 0`, with `p_s(x) = P_s(o, x)` and `ℓ_t(x) = -log p_t(x)`:
`V(p_t) = ∫_0^t 2 E_{p_{t-s}}(P_s ℓ_t, P_s ℓ_t) ds`. -/
theorem varentropy_eq_integral_dirichlet (K : RevKernel V) (o : V) (t : ℝ) :
    let ell : V → ℝ := fun x => -Real.log (K.heatKernel t o x)
    varentropy (fun x => K.heatKernel t o x) =
      ∫ s in (0 : ℝ)..t, 2 * dirichlet K.P (fun x => K.heatKernel (t - s) o x)
        (K.applySemi s ell) (K.applySemi s ell) := by
  intro ell
  let F : ℝ → ℝ := fun s => ∑ x, K.heatKernel (t - s) o x * (K.applySemi s ell x) ^ 2
  let dF : ℝ → ℝ := fun s =>
    -2 * dirichlet K.P (fun x => K.heatKernel (t - s) o x) (K.applySemi s ell) (K.applySemi s ell)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F (dF s) s :=
    fun s _ => martingale_second_moment_hasDerivAt K o t ell s
  have hcont : Continuous dF := by
    have hsum_cont : ∀ (s : Finset V) (φ : V → ℝ → ℝ),
        (∀ a ∈ s, Continuous (φ a)) → Continuous (fun r => ∑ a ∈ s, φ a r) := by
      intro s φ hφ
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have hfun : (fun r => ∑ b ∈ insert a s, φ b r) = fun r => φ a r + ∑ b ∈ s, φ b r := by
          funext r; exact Finset.sum_insert ha
        rw [hfun]
        exact (hφ a (Finset.mem_insert_self a s)).add
          (ih fun b hb => hφ b (Finset.mem_insert_of_mem hb))
    unfold dF dirichlet RevKernel.applySemi
    refine continuous_const.mul (continuous_const.mul (hsum_cont Finset.univ _ fun x _ =>
      hsum_cont Finset.univ _ fun y _ => ?_))
    have hμ : Continuous (fun s => K.heatKernel (t - s) o x) :=
      (K.heatKernel_continuous o x).comp (continuous_const.sub continuous_id)
    have hfx : Continuous (fun s => (K.heatKernel s *ᵥ ell) x) :=
      hsum_cont Finset.univ _ fun z _ => (K.heatKernel_continuous x z).mul continuous_const
    have hfy : Continuous (fun s => (K.heatKernel s *ᵥ ell) y) :=
      hsum_cont Finset.univ _ fun z _ => (K.heatKernel_continuous y z).mul continuous_const
    exact (((hμ.mul continuous_const).mul (hfy.sub hfx)).mul (hfy.sub hfx))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)
  have hF0 : F 0 = ∑ x, K.heatKernel t o x * (ell x) ^ 2 := by
    simp [F, K.applySemi_zero]
  have hFt : F t = (ent (fun x => K.heatKernel t o x)) ^ 2 := by
    simp only [F, sub_self, K.heatKernel_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single o]
    · simp only [↓reduceIte, one_mul]
      congr 1
      unfold RevKernel.applySemi ent ell
      simp only [Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]
    · intro x _ hxo; simp [Ne.symm hxo]
    · intro h; exact absurd (Finset.mem_univ o) h
  have hv_expand : varentropy (fun x => K.heatKernel t o x) =
      (∑ x, K.heatKernel t o x * (ell x) ^ 2) - (ent (fun x => K.heatKernel t o x)) ^ 2 := by
    unfold varentropy ent ell
    set H := -∑ x, K.heatKernel t o x * Real.log (K.heatKernel t o x)
    have hsum1 : ∑ x, K.heatKernel t o x = 1 := K.heatKernel_row_sum t o
    have hmean : ∑ x, K.heatKernel t o x * (-Real.log (K.heatKernel t o x)) = H := by
      simp [H, mul_neg, Finset.sum_neg_distrib]
    calc ∑ x, K.heatKernel t o x * (-Real.log (K.heatKernel t o x) - H) ^ 2
        = (∑ x, K.heatKernel t o x * (-Real.log (K.heatKernel t o x)) ^ 2)
          - 2 * H * (∑ x, K.heatKernel t o x * (-Real.log (K.heatKernel t o x)))
          + H ^ 2 * (∑ x, K.heatKernel t o x) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ = (∑ x, K.heatKernel t o x * (-Real.log (K.heatKernel t o x)) ^ 2) - H ^ 2 := by
          rw [hmean, hsum1]; ring
  have hneg : ∫ s in (0 : ℝ)..t, 2 * dirichlet K.P (fun x => K.heatKernel (t - s) o x)
        (K.applySemi s ell) (K.applySemi s ell) = -(∫ s in (0 : ℝ)..t, dF s) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ => ?_
    dsimp only [dF]; ring
  rw [hneg, hftc, hF0, hFt, hv_expand]
  ring

/-! ## 4. Spectral Gap `L²` Contraction & Quantitative Salez Varentropy-to-Cutoff Bridge -/

/-- Spectral gap (Poincaré inequality) implies exponential `L²` contraction of the semigroup. -/
theorem spectral_gap_l2_contraction (K : RevKernel V) {γ : ℝ}
    (hgap : ∀ g : V → ℝ, ∑ x, g x = 0 → γ * ∑ x, g x ^ 2 ≤ dirichlet K.P (fun _ => 1) g g)
    (g : V → ℝ) (hg : ∑ x, g x = 0) {s : ℝ} (hs : 0 ≤ s) :
    ∑ x, (K.applySemi s g x) ^ 2 ≤ Real.exp (-2 * γ * s) * ∑ x, g x ^ 2 := by
  let E : ℝ → ℝ := fun u => ∑ x, (K.applySemi u g x) ^ 2
  let G : ℝ → ℝ := fun u => Real.exp (2 * γ * u) * E u
  have hderivE : ∀ u, HasDerivAt E (-2 * dirichlet K.P (fun _ => 1) (K.applySemi u g) (K.applySemi u g)) u := by
    intro u
    have h1 : HasDerivAt E (∑ x, 2 * K.applySemi u g x * (K.gen *ᵥ K.applySemi u g) x) u := by
      refine HasDerivAt.fun_sum fun x _ => ?_
      have hd := (K.applySemi_hasDerivAt u g x).pow 2
      refine hd.congr_deriv ?_; ring
    refine h1.congr_deriv ?_
    have hrew : ∑ x, 2 * K.applySemi u g x * (K.gen *ᵥ K.applySemi u g) x =
        2 * ∑ x, K.applySemi u g x * genApply K.P (K.applySemi u g) x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [genApply_eq_mulVec]; ring
    rw [hrew, ← sum_mul_neg_genApply_eq_dirichlet K (K.applySemi u g)]
    ring
  have hderivG : ∀ u, HasDerivAt G
      (Real.exp (2 * γ * u) * (2 * γ * E u -
        2 * dirichlet K.P (fun _ => 1) (K.applySemi u g) (K.applySemi u g))) u := by
    intro u
    have he : HasDerivAt (fun w => Real.exp (2 * γ * w)) (2 * γ * Real.exp (2 * γ * u)) u := by
      have hd := ((hasDerivAt_id' u).const_mul (2 * γ)).exp
      refine hd.congr_deriv ?_; ring
    have hm := he.mul (hderivE u)
    refine hm.congr_deriv ?_; ring
  have hG_anti : AntitoneOn G (Set.Icc 0 s) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s) ?_ ?_ ?_
    · exact Continuous.continuousOn (continuous_iff_continuousAt.mpr fun u => (hderivG u).continuousAt)
    · exact fun u _ => (hderivG u).differentiableAt.differentiableWithinAt
    · intro u _
      rw [(hderivG u).deriv]
      have hzero : ∑ x, K.applySemi u g x = 0 := by rw [K.applySemi_sum_eq, hg]
      have hpoin := hgap (K.applySemi u g) hzero
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hle : G s ≤ G 0 := hG_anti (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs) hs
  have hG0 : G 0 = ∑ x, g x ^ 2 := by simp [G, E, K.applySemi_zero]
  rw [hG0] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-2 * γ * s)).le
  calc E s = Real.exp (-2 * γ * s) * G s := by
        dsimp only [G]; rw [← mul_assoc, ← Real.exp_add]
        have : -2 * γ * s + 2 * γ * s = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-2 * γ * s) * ∑ x, g x ^ 2 := hmul

omit [DecidableEq V] in
/-- Helper: `tvDist μ ν = ∑_x max (μ x - ν x) 0` for probability distributions `μ, ν`. -/
lemma tvDist_eq_sum_pos_part {μ ν : V → ℝ} (hμ : ∑ x, μ x = 1) (hν : ∑ x, ν x = 1) :
    tvDist μ ν = ∑ x, max (μ x - ν x) 0 := by
  unfold tvDist
  have hsum0 : ∑ x, (μ x - ν x) = 0 := by rw [Finset.sum_sub_distrib, hμ, hν, sub_self]
  have habs : ∀ x, |μ x - ν x| = 2 * max (μ x - ν x) 0 - (μ x - ν x) := by
    intro x
    rcases le_total 0 (μ x - ν x) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  have hsum_eq : ∑ x, |μ x - ν x| = 2 * (∑ x, max (μ x - ν x) 0) - ∑ x, (μ x - ν x) := by
    simp_rw [habs, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum_eq, hsum0, sub_zero]
  ring

omit [DecidableEq V] in
/-- Helper: on a finite state space of size `N > 0` with uniform distribution `unif = 1/N`,
`kl μ unif = log N - ent μ` for every positive probability distribution `μ`. -/
lemma kl_uniform_eq [Nonempty V] {μ : V → ℝ} (hμ_pos : ∀ x, 0 < μ x) (hμ_sum : ∑ x, μ x = 1) :
    let N : ℝ := (Fintype.card V : ℝ)
    kl μ (fun _ => 1 / N) = Real.log N - ent μ := by
  intro N
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  unfold kl ent
  have hpt : ∀ x, μ x * Real.log (μ x / (1 / N)) = μ x * Real.log (μ x) + μ x * Real.log N := by
    intro x
    have hdiv : μ x / (1 / N) = μ x * N := by field_simp [hN.ne']
    rw [hdiv, Real.log_mul (hμ_pos x).ne' hN.ne']
    ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hμ_sum, one_mul]
  ring

/-- **Quantitative Salez Varentropy-to-TV Window Bridge (`varentropy_to_tv_window`)**:
For any reversible Markov chain `K` with spectral gap `γ > 0` and any positive probability
distribution `μ` on `V` (`N = |V|`, `unif = 1/N`) and `ε ∈ (0, 1)`:
1. **(Pre-cutoff lower bound)**: If `D(μ ‖ unif) ≥ √(V(μ)/ε) + log(1/ε)`, then `d_TV(μ, unif) ≥ 1 - 2ε`.
2. **(Post-cutoff upper bound)**: For every extra time `s ≥ 0`,
   `d_TV(P_s μ, unif) ≤ ε + (1/2) * exp(-γ s) * exp((D(μ ‖ unif) + √(V(μ)/ε)) / 2)`.
Consequently, if `V(p_t) = o((log N)^2)` at the entropic time, the mixing window is
`O(√V(p_t) / γ) = o(log N)` — establishing total-variation cutoff! -/
theorem varentropy_to_tv_window [Nonempty V] (K : RevKernel V) {γ : ℝ}
    (hgap : ∀ g : V → ℝ, ∑ x, g x = 0 → γ * ∑ x, g x ^ 2 ≤ dirichlet K.P (fun _ => 1) g g)
    {μ : V → ℝ} (hμ_pos : ∀ x, 0 < μ x) (hμ_sum : ∑ x, μ x = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let N : ℝ := (Fintype.card V : ℝ)
    let unif : V → ℝ := fun _ => 1 / N
    let D : ℝ := kl μ unif
    let W : ℝ := Real.sqrt (varentropy μ / ε)
    (W + Real.log (1 / ε) ≤ D → 1 - 2 * ε ≤ tvDist μ unif) ∧
    (∀ s : ℝ, 0 ≤ s →
      tvDist (K.applySemi s μ) unif ≤ ε + (1 / 2 : ℝ) * Real.exp (-γ * s) * Real.exp ((D + W) / 2)) := by
  intro N unif D W
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hunif_sum : ∑ x : V, unif x = 1 := by
    simp only [unif, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hN_pos.ne'
  have hD_eq : D = Real.log N - ent μ := kl_uniform_eq hμ_pos hμ_sum
  have hV_nn : 0 ≤ varentropy μ :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hμ_pos x).le (sq_nonneg _)
  have hW_nn : 0 ≤ W := Real.sqrt_nonneg _
  have hW_sq : W ^ 2 = varentropy μ / ε := Real.sq_sqrt (div_nonneg hV_nn hε0.le)
  have hdev_eq : ∀ x, Real.log (N * μ x) - D = -(-Real.log (μ x) - ent μ) := by
    intro x
    rw [Real.log_mul hN_pos.ne' (hμ_pos x).ne', hD_eq]
    ring
  have hV_eq : varentropy μ = ∑ x, μ x * (Real.log (N * μ x) - D) ^ 2 := by
    unfold varentropy
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hdev_eq x]; ring
  constructor
  · intro hD_large
    classical
    let B : Finset V := Finset.univ.filter (fun x => Real.log (N * μ x) < Real.log (1 / ε))
    have hcheb : ∑ x ∈ B, μ x ≤ ε := by
      by_cases hW0 : W = 0
      · have hV0 : varentropy μ = 0 := by
          have : varentropy μ / ε = 0 := by rw [← hW_sq, hW0]; norm_num
          exact (div_eq_zero_iff.mp this).resolve_right hε0.ne'
        have hB_empty : B = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          have hxlt : Real.log (N * μ x) < Real.log (1 / ε) := (Finset.mem_filter.mp hx).2
          have hterm0 : μ x * (Real.log (N * μ x) - D) ^ 2 = 0 := by
            have hle : μ x * (Real.log (N * μ x) - D) ^ 2 ≤ ∑ y, μ y * (Real.log (N * μ y) - D) ^ 2 :=
              Finset.single_le_sum (f := fun y => μ y * (Real.log (N * μ y) - D) ^ 2)
                (fun y _ => mul_nonneg (hμ_pos y).le (sq_nonneg _)) (Finset.mem_univ x)
            have hnn : 0 ≤ μ x * (Real.log (N * μ x) - D) ^ 2 := mul_nonneg (hμ_pos x).le (sq_nonneg _)
            linarith [hV_eq]
          have hsq0 : (Real.log (N * μ x) - D) ^ 2 = 0 :=
            (mul_eq_zero.mp hterm0).resolve_left (hμ_pos x).ne'
          have hEq : Real.log (N * μ x) = D := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
          linarith
        simp [hB_empty, hε0.le]
      · have hW_pos : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hW0)
        have hbound : W ^ 2 * (∑ x ∈ B, μ x) ≤ varentropy μ := by
          rw [hV_eq, Finset.mul_sum]
          calc ∑ x ∈ B, W ^ 2 * μ x
              ≤ ∑ x ∈ B, μ x * (Real.log (N * μ x) - D) ^ 2 := by
                refine Finset.sum_le_sum fun x hx => ?_
                have hxlt : Real.log (N * μ x) < Real.log (1 / ε) := (Finset.mem_filter.mp hx).2
                have hdiff : W ≤ D - Real.log (N * μ x) := by linarith
                have hsq : W ^ 2 ≤ (Real.log (N * μ x) - D) ^ 2 := by
                  have := pow_le_pow_left₀ hW_nn hdiff 2
                  linarith [show (D - Real.log (N * μ x)) ^ 2 = (Real.log (N * μ x) - D) ^ 2 by ring]
                nlinarith [hμ_pos x]
            _ ≤ ∑ x ∈ Finset.univ, μ x * (Real.log (N * μ x) - D) ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hμ_pos x).le (sq_nonneg _)
        rw [hW_sq] at hbound
        have hV_pos : 0 < varentropy μ := by
          have : 0 < W ^ 2 := sq_pos_of_pos hW_pos
          rw [hW_sq] at this
          exact (div_pos_iff_of_pos_right hε0).mp this
        have hmul : varentropy μ * (∑ x ∈ B, μ x) ≤ varentropy μ * ε := by
          have := mul_le_mul_of_nonneg_right hbound hε0.le
          rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hε0.ne'] at this
          linarith
        exact le_of_mul_le_mul_left hmul hV_pos
    rw [tvDist_eq_sum_pos_part hμ_sum hunif_sum]
    have hcompl_sum : 1 - ε ≤ ∑ x ∈ Bᶜ, μ x := by
      have htot : ∑ x ∈ B, μ x + ∑ x ∈ Bᶜ, μ x = 1 := by
        rw [Finset.sum_add_sum_compl, hμ_sum]
      linarith
    have hlower : ∑ x ∈ Bᶜ, (1 - ε) * μ x ≤ ∑ x : V, max (μ x - unif x) 0 := by
      calc ∑ x ∈ Bᶜ, (1 - ε) * μ x
          ≤ ∑ x ∈ Bᶜ, max (μ x - unif x) 0 := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hge : Real.log (1 / ε) ≤ Real.log (N * μ x) := by
              have hnot : x ∉ B := Finset.mem_compl.mp hx
              simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
              exact hnot
            have hval : 1 / ε ≤ N * μ x :=
              (Real.log_le_log_iff (div_pos one_pos hε0) (mul_pos hN_pos (hμ_pos x))).mp hge
            have hunif_le : unif x ≤ ε * μ x := by
              dsimp only [unif]
              rw [div_le_iff₀ hN_pos]
              have hmul := mul_le_mul_of_nonneg_left hval hε0.le
              rw [mul_one_div_cancel hε0.ne'] at hmul
              linarith
            exact le_trans (by linarith) (le_max_left (μ x - unif x) 0)
        _ ≤ ∑ x : V, max (μ x - unif x) 0 :=
            Finset.sum_le_univ_sum_of_nonneg fun x => le_max_right _ 0
    rw [← Finset.mul_sum] at hlower
    nlinarith
  · intro s hs
    classical
    let M : ℝ := Real.exp (D + W)
    have hM_pos : 0 < M := Real.exp_pos _
    let A : Finset V := Finset.univ.filter (fun x => N * μ x ≤ M)
    have htail : ∑ x ∈ Aᶜ, μ x ≤ ε := by
      by_cases hW0 : W = 0
      · have hV0 : varentropy μ = 0 := by
          have : varentropy μ / ε = 0 := by rw [← hW_sq, hW0]; norm_num
          exact (div_eq_zero_iff.mp this).resolve_right hε0.ne'
        have hAc_empty : Aᶜ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          have hxgt : M < N * μ x := by
            have hnot : x ∉ A := Finset.mem_compl.mp hx
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
            exact hnot
          have hterm0 : μ x * (Real.log (N * μ x) - D) ^ 2 = 0 := by
            have hle : μ x * (Real.log (N * μ x) - D) ^ 2 ≤ ∑ y, μ y * (Real.log (N * μ y) - D) ^ 2 :=
              Finset.single_le_sum (f := fun y => μ y * (Real.log (N * μ y) - D) ^ 2)
                (fun y _ => mul_nonneg (hμ_pos y).le (sq_nonneg _)) (Finset.mem_univ x)
            have hnn : 0 ≤ μ x * (Real.log (N * μ x) - D) ^ 2 := mul_nonneg (hμ_pos x).le (sq_nonneg _)
            linarith [hV_eq]
          have hEq : Real.log (N * μ x) = D :=
            sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left (hμ_pos x).ne'))
          have hlogM : D + W < Real.log (N * μ x) := by
            rw [← Real.log_exp (D + W)]
            exact (Real.log_lt_log_iff hM_pos (mul_pos hN_pos (hμ_pos x))).mpr hxgt
          linarith
        simp [hAc_empty, hε0.le]
      · have hW_pos : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hW0)
        have hbound : W ^ 2 * (∑ x ∈ Aᶜ, μ x) ≤ varentropy μ := by
          rw [hV_eq, Finset.mul_sum]
          calc ∑ x ∈ Aᶜ, W ^ 2 * μ x
              ≤ ∑ x ∈ Aᶜ, μ x * (Real.log (N * μ x) - D) ^ 2 := by
                refine Finset.sum_le_sum fun x hx => ?_
                have hxgt : M < N * μ x := by
                  have hnot : x ∉ A := Finset.mem_compl.mp hx
                  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
                  exact hnot
                have hlogM : D + W < Real.log (N * μ x) := by
                  rw [← Real.log_exp (D + W)]
                  exact (Real.log_lt_log_iff hM_pos (mul_pos hN_pos (hμ_pos x))).mpr hxgt
                have hsq : W ^ 2 ≤ (Real.log (N * μ x) - D) ^ 2 :=
                  pow_le_pow_left₀ hW_nn (by linarith) 2
                nlinarith [hμ_pos x]
            _ ≤ ∑ x ∈ Finset.univ, μ x * (Real.log (N * μ x) - D) ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hμ_pos x).le (sq_nonneg _)
        rw [hW_sq] at hbound
        have hV_pos : 0 < varentropy μ := by
          have : 0 < W ^ 2 := sq_pos_of_pos hW_pos
          rw [hW_sq] at this
          exact (div_pos_iff_of_pos_right hε0).mp this
        have hmul : varentropy μ * (∑ x ∈ Aᶜ, μ x) ≤ varentropy μ * ε := by
          have := mul_le_mul_of_nonneg_right hbound hε0.le
          rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hε0.ne'] at this
          linarith
        exact le_of_mul_le_mul_left hmul hV_pos
    let μA : V → ℝ := fun x => if x ∈ A then μ x else 0
    let μB : V → ℝ := fun x => if x ∈ A then 0 else μ x
    let mA : ℝ := ∑ x, μA x
    let mB : ℝ := ∑ x, μB x
    have hμ_split : ∀ x, μ x = μA x + μB x := fun x => by dsimp only [μA, μB]; split_ifs <;> ring
    have hmB_eq : mB = ∑ x ∈ Aᶜ, μ x := by
      dsimp only [mB, μB]
      rw [← Finset.sum_filter_not_add_sum_filter Finset.univ (· ∈ A)]
      have h1 : ∑ x ∈ Finset.univ.filter (· ∈ A), (if x ∈ A then (0 : ℝ) else μ x) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
      rw [h1, add_zero]
      have hfilt : Finset.univ.filter (fun x => x ∉ A) = Aᶜ := by ext x; simp
      rw [hfilt]
      refine Finset.sum_congr rfl fun x hx => by simp [Finset.mem_compl.mp hx]
    have hmAB : mA + mB = 1 := by
      dsimp only [mA, mB]
      rw [← Finset.sum_add_distrib]
      simpa [← hμ_split] using hμ_sum
    have hμA_nn : ∀ x, 0 ≤ μA x := fun x => by dsimp only [μA]; split_ifs; exact (hμ_pos x).le; rfl
    have hμB_nn : ∀ x, 0 ≤ μB x := fun x => by dsimp only [μB]; split_ifs; rfl; exact (hμ_pos x).le
    have hmA_le1 : mA ≤ 1 := by
      have : 0 ≤ mB := Finset.sum_nonneg fun x _ => hμB_nn x
      linarith
    let gA : V → ℝ := fun x => μA x - mA * unif x
    let gB : V → ℝ := fun x => μB x - mB * unif x
    have hdecomp : ∀ x, K.applySemi s μ x - unif x = K.applySemi s gA x + K.applySemi s gB x := by
      intro x
      have hlin : K.applySemi s μ x = K.applySemi s μA x + K.applySemi s μB x := by
        simp only [RevKernel.applySemi, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by rw [hμ_split y]; ring
      have hlinA : K.applySemi s gA x = K.applySemi s μA x - mA * unif x := by
        have huc : K.applySemi s (fun _ => mA * (1 / N)) x = mA * (1 / N) := K.applySemi_const s _ x
        simp only [RevKernel.applySemi, Matrix.mulVec, dotProduct, gA, unif, mul_sub, Finset.sum_sub_distrib] at huc ⊢
        rw [huc]
      have hlinB : K.applySemi s gB x = K.applySemi s μB x - mB * unif x := by
        have huc : K.applySemi s (fun _ => mB * (1 / N)) x = mB * (1 / N) := K.applySemi_const s _ x
        simp only [RevKernel.applySemi, Matrix.mulVec, dotProduct, gB, unif, mul_sub, Finset.sum_sub_distrib] at huc ⊢
        rw [huc]
      rw [hlin, hlinA, hlinB]
      have : (mA + mB) * unif x = unif x := by rw [hmAB, one_mul]
      linarith
    have hL1_B : ∑ x, |K.applySemi s gB x| ≤ 2 * ε := by
      have hpt : ∀ x, |K.applySemi s gB x| ≤ K.applySemi s μB x + mB * unif x := by
        intro x
        have hlinB : K.applySemi s gB x = K.applySemi s μB x - mB * unif x := by
          have huc : K.applySemi s (fun _ => mB * (1 / N)) x = mB * (1 / N) := K.applySemi_const s _ x
          simp only [RevKernel.applySemi, Matrix.mulVec, dotProduct, gB, unif, mul_sub, Finset.sum_sub_distrib] at huc ⊢
          rw [huc]
        rw [hlinB]
        have h1 : 0 ≤ K.applySemi s μB x := K.applySemi_nonneg hs hμB_nn x
        have h2 : 0 ≤ mB * unif x := mul_nonneg (Finset.sum_nonneg fun y _ => hμB_nn y) (by dsimp only [unif]; positivity)
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
      calc ∑ x, |K.applySemi s gB x|
          ≤ ∑ x, (K.applySemi s μB x + mB * unif x) := Finset.sum_le_sum fun x _ => hpt x
        _ = (∑ x, K.applySemi s μB x) + mB * ∑ x, unif x := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 2 * mB := by rw [K.applySemi_sum_eq, hunif_sum]; dsimp only [mB]; ring
        _ ≤ 2 * ε := by linarith [hmB_eq ▸ htail]
    have hgA_sum : ∑ x, gA x = 0 := by
      dsimp only [gA]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hunif_sum, mul_one]
      exact sub_self mA
    have hL2_gA : ∑ x, gA x ^ 2 ≤ M / N := by
      have hexp : ∑ x, gA x ^ 2 = (∑ x, μA x ^ 2) - mA ^ 2 / N := by
        calc ∑ x, (μA x - mA * (1 / N)) ^ 2
            = (∑ x, μA x ^ 2) - 2 * (mA / N) * (∑ x, μA x) + (mA / N) ^ 2 * (∑ _x : V, (1 : ℝ)) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => by ring
          _ = (∑ x, μA x ^ 2) - mA ^ 2 / N := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
              change (∑ x, μA x ^ 2) - 2 * (mA / N) * mA + (mA / N) ^ 2 * N = _
              field_simp [hN_pos.ne']
              ring
      have hsq_le : ∑ x, μA x ^ 2 ≤ (M / N) * mA := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        dsimp only [μA]
        split_ifs with hx
        · have hxle : N * μ x ≤ M := (Finset.mem_filter.mp hx).2
          have hμle : μ x ≤ M / N := (le_div_iff₀ hN_pos).mpr (by linarith)
          nlinarith [hμ_pos x]
        · norm_num
      have h1 : 0 ≤ mA ^ 2 / N := div_nonneg (sq_nonneg _) hN_pos.le
      have h2 : (M / N) * mA ≤ M / N := mul_le_of_le_one_right (div_nonneg hM_pos.le hN_pos.le) hmA_le1
      linarith
    have hL2_contr := (spectral_gap_l2_contraction K hgap gA hgA_sum hs).trans
      (mul_le_mul_of_nonneg_left hL2_gA (Real.exp_pos _).le)
    have hCS : (∑ x, |K.applySemi s gA x|) ^ 2 ≤ N * ∑ x, (K.applySemi s gA x) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : V => (1 : ℝ))
        (fun x => |K.applySemi s gA x|)
      simpa [Finset.sum_const, Finset.card_univ, N, sq_abs] using h
    have hL1_A : ∑ x, |K.applySemi s gA x| ≤ Real.exp (-γ * s) * Real.exp ((D + W) / 2) := by
      have hrhs_nn : 0 ≤ Real.exp (-γ * s) * Real.exp ((D + W) / 2) := by positivity
      have hsq_rhs : (Real.exp (-γ * s) * Real.exp ((D + W) / 2)) ^ 2 =
          Real.exp (-2 * γ * s) * M := by
        dsimp only [M]
        rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
        congr 1 <;> congr 1 <;> ring
      have hsq_le : (∑ x, |K.applySemi s gA x|) ^ 2 ≤ (Real.exp (-γ * s) * Real.exp ((D + W) / 2)) ^ 2 := by
        rw [hsq_rhs]
        calc (∑ x, |K.applySemi s gA x|) ^ 2
            ≤ N * ∑ x, (K.applySemi s gA x) ^ 2 := hCS
          _ ≤ N * (Real.exp (-2 * γ * s) * (M / N)) :=
              mul_le_mul_of_nonneg_left hL2_contr hN_pos.le
          _ = Real.exp (-2 * γ * s) * M := by field_simp [hN_pos.ne']
      exact le_of_sq_le_sq hsq_le hrhs_nn
    unfold tvDist
    have htri : ∑ x, |K.applySemi s μ x - unif x| ≤
        (∑ x, |K.applySemi s gA x|) + (∑ x, |K.applySemi s gB x|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hdecomp x]
      exact abs_add_le _ _
    linarith

end Functionals

end ExpanderCutoff
