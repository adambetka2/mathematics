module

public import higher_order_pde.defs.waring
public import higher_order_pde.waring.seed
public import higher_order_pde.engine.bridge
public import gromov.theory_result.constants
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! Cartan-type rigidity for the Differential Waring operator `Φ_p(f) = ∑_{a=1}^q (df^a)^{⊗p}`
(`p ≥ 3`, subcritical regime `q < s_{n,p}`):
1. **Algebraic Waring Preserver Uniqueness** (`waring_preserver_is_signed_perm`):
   for every `p ≥ 3` (odd or even) and every `q`, any linear map `B : ℝ^q → ℝ^q` preserving
   `∑_{a=1}^q t_a^p` is a signed permutation matrix `B_{a,r} = ε_a δ_{r, σ(a)}` with `ε_a^p = 1`.
2. **Smooth Local Nonlinear Cartan-Type Rigidity** (`waring_nonlinear_rigid_of_indep`,
   `waring_nonlinear_rigid_generic`): for every `p ≥ 3`, any smooth map `X : ℝ^n → ℝ^q` with
   linearly independent component gradients at `x₀` satisfies `WaringRigidAt p X x₀` (every smooth
   local `Y` with `Φ_p(Y) = Φ_p(X)` is `SignedPermCongruent p X Y x₀`); for `q ≤ n` this holds on
   a strong Whitney open-dense set `StrongGeneric n q U`.
3. **Smooth Local Infinitesimal Cartan-Type Rigidity** (`waring_infinitesimal_rigid_of_indep`,
   `waring_infinitesimal_rigid_generic`): for every `p ≥ 3`, linearly independent gradients at `x₀`
   force `WaringInfinitesimalRigidAt p X x₀` (`linPhiP p X V = 0 → V` locally constant).
4. **Sharp Differential-Algebraic Cartan-Waring Rigidity at `q < s_{n,p}`**
   (`waring_cartan_symbol_gap`, `waring_cartan_match`, `waring_cartan_constant`):
   generalizes the `76-rigidity` Kähler-differential comparison engine (`Gromov.Theory.Comparison`)
   to arbitrary degree `p ≥ 3`, matching the exact sharp threshold `q < s_{n,p}` via
   `q + s_{n,p-1} < s_{n,p-1} + s_{n,p}` and proving constancy of the transition matrix `B` for
   `n ≥ 2, p ≥ 3, q ≤ s_{n,p-1}` (in particular the entire sharp `n = 2` range `q < s_{2,p} = p + 1`)! -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set Metric Matrix Module
open Gromov Gromov.Targets Gromov.Jets Gromov.Universal Gromov.Theory
open HigherOrderPDE HigherOrderPDE.Engine

namespace HigherOrderPDE.Waring

section AlgebraicUniqueness

/-- Over `ℝ`, a real number `ε` with `ε ^ p = 1` (`p ≥ 1`) satisfies `ε = 1 ∨ ε = -1`. -/
lemma eq_one_or_neg_one_of_pow_eq_one {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (h : ε ^ p = 1) :
    ε = 1 ∨ ε = -1 := by
  have habs : |ε| ^ p = 1 := by rw [← abs_pow, h, abs_one]
  have habs1 : |ε| = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : |ε| ^ p < 1 ^ p := pow_lt_pow_left₀ hlt (abs_nonneg ε) (by omega)
      rw [one_pow] at this
      linarith
    · have : 1 ^ p < |ε| ^ p := pow_lt_pow_left₀ hgt zero_le_one (by omega)
      rw [one_pow] at this
      linarith
  exact eq_or_eq_neg_of_abs_eq habs1

/-- Extract the coefficient of `s ^ k` from `∑ a, (u a + s * v a) ^ p` via univariate `Polynomial`. -/
lemma sum_add_mul_pow_coeff {ι : Type*} [Fintype ι] {p : ℕ} (k : ℕ) (hk : k ≤ p)
    (u v : ι → ℝ) :
    (∑ a : ι, (Polynomial.C (u a) + Polynomial.X * Polynomial.C (v a)) ^ p).coeff k =
      (Nat.choose p k : ℝ) * ∑ a : ι, (u a) ^ (p - k) * (v a) ^ k := by
  change (Polynomial.lcoeff ℝ k) (∑ a : ι, (Polynomial.C (u a) + Polynomial.X * Polynomial.C (v a)) ^ p) = _
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [add_pow, map_sum, Finset.sum_eq_single_of_mem (p - k)
    (Finset.mem_range.mpr (by omega))]
  · have hpk : p - (p - k) = k := Nat.sub_sub_self hk
    rw [hpk, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow]
    have hpoly : Polynomial.C (u a ^ (p - k)) * (Polynomial.X ^ k * Polynomial.C (v a ^ k)) *
        (p.choose (p - k) : Polynomial ℝ) =
        Polynomial.C ((p.choose k : ℝ) * (u a ^ (p - k) * v a ^ k)) * Polynomial.X ^ k := by
      rw [Nat.choose_symm hk, ← Polynomial.C_eq_natCast]
      simp only [map_mul]
      ring
    rw [hpoly, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    simp
  · intro m hm hne
    rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow]
    have hpoly : Polynomial.C (u a ^ m) * (Polynomial.X ^ (p - m) * Polynomial.C (v a ^ (p - m))) *
        (p.choose m : Polynomial ℝ) =
        Polynomial.C ((p.choose m : ℝ) * (u a ^ m * v a ^ (p - m))) * Polynomial.X ^ (p - m) := by
      rw [← Polynomial.C_eq_natCast]
      simp only [map_mul]
      ring
    rw [hpoly, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    have hm_lt : m < p + 1 := Finset.mem_range.mp hm
    have hne' : p - m ≠ k := by omega
    simp [hne'.symm]

/-- Two univariate real polynomials agreeing pointwise everywhere are equal. -/
lemma poly_eq_of_eval_eq {P Q : Polynomial ℝ} (h : ∀ s : ℝ, P.eval s = Q.eval s) : P = Q := by
  apply Polynomial.funext
  exact h

/-- **Algebraic Cartan-Waring Uniqueness** (`p ≥ 3`, ALL `q : ℕ`):
every `q × q` real matrix `B` preserving the diagonal `p`-form `∑_r t_r^p` is a signed permutation
matrix `B a r = if r = σ a then ε a else 0` with `(ε a) ^ p = 1`! -/
theorem waring_preserver_is_signed_perm {p q : ℕ} (hp : 3 ≤ p) (B : Matrix (Fin q) (Fin q) ℝ)
    (hB : ∀ t : Fin q → ℝ, ∑ a : Fin q, (∑ r : Fin q, B a r * t r) ^ p = ∑ r : Fin q, (t r) ^ p) :
    ∃ (σ : Equiv.Perm (Fin q)) (ε : Fin q → ℝ),
      (∀ a, (ε a) ^ p = 1) ∧ ∀ a r, B a r = if r = σ a then ε a else 0 := by
  -- Step 1: derive the quadratic Hessian identity `∑ a, (L_a t)^{p-2} (L_a u)^2 = ∑ r, t_r^{p-2} u_r^2`!
  let L (a : Fin q) (t : Fin q → ℝ) : ℝ := ∑ r : Fin q, B a r * t r
  have hquad (t u : Fin q → ℝ) :
      ∑ a : Fin q, (L a t) ^ (p - 2) * (L a u) ^ 2 = ∑ r : Fin q, (t r) ^ (p - 2) * (u r) ^ 2 := by
    let P : Polynomial ℝ := ∑ a : Fin q, (Polynomial.C (L a t) + Polynomial.X * Polynomial.C (L a u)) ^ p
    let Q : Polynomial ℝ := ∑ r : Fin q, (Polynomial.C (t r) + Polynomial.X * Polynomial.C (u r)) ^ p
    have hPQ : P = Q := by
      apply poly_eq_of_eval_eq
      intro s
      change (Polynomial.evalRingHom s) P = (Polynomial.evalRingHom s) Q
      simp only [P, Q, map_sum, map_pow, map_add, map_mul, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X]
      have hlin (a : Fin q) : L a t + s * L a u = ∑ r : Fin q, B a r * (t r + s * u r) := by
        simp only [L, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [hlin]
      exact hB (fun r => t r + s * u r)
    have hc := congrArg (fun R : Polynomial ℝ => R.coeff 2) hPQ
    rw [sum_add_mul_pow_coeff (ι := Fin q) 2 (by omega),
        sum_add_mul_pow_coeff (ι := Fin q) 2 (by omega)] at hc
    have hch : (Nat.choose p 2 : ℝ) ≠ 0 := by
      have hpos : 0 < Nat.choose p 2 := Nat.choose_pos (by omega)
      exact Nat.cast_ne_zero.mpr hpos.ne'
    exact mul_left_cancel₀ hch hc
  -- Step 2: polarize in `u` to get the matrix equation `Bᵀ * diag((L_a t)^{p-2}) * B = diag(t_r^{p-2})`!
  have hmat (t : Fin q → ℝ) :
      Bᵀ * Matrix.diagonal (fun a => (L a t) ^ (p - 2)) * B =
        Matrix.diagonal (fun r => (t r) ^ (p - 2)) := by
    ext i j
    have hpol := congrArg₂ (· - ·) (hquad t (Pi.single i 1 + Pi.single j 1))
      (hquad t (Pi.single i 1 - Pi.single j 1))
    have hLadd (a : Fin q) : L a (Pi.single i 1 + Pi.single j 1) = B a i + B a j := by
      simp [L, Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.single_apply]
    have hLsub (a : Fin q) : L a (Pi.single i 1 - Pi.single j 1) = B a i - B a j := by
      simp [L, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
    simp_rw [hLadd, hLsub] at hpol
    have hlhs :
        (∑ a : Fin q, (L a t) ^ (p - 2) * (B a i + B a j) ^ 2) -
        (∑ a : Fin q, (L a t) ^ (p - 2) * (B a i - B a j) ^ 2) =
        4 * (Bᵀ * Matrix.diagonal (fun a => (L a t) ^ (p - 2)) * B) i j := by
      rw [← Finset.sum_sub_distrib]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hrhs :
        (∑ r : Fin q, (t r) ^ (p - 2) * ((Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ) : Fin q → ℝ) r) ^ 2) -
        (∑ r : Fin q, (t r) ^ (p - 2) * ((Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ) : Fin q → ℝ) r) ^ 2) =
        4 * (Matrix.diagonal (fun r => (t r) ^ (p - 2))) i j := by
      rw [← Finset.sum_sub_distrib]
      have hterm (r : Fin q) :
          (t r) ^ (p - 2) * ((Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ) : Fin q → ℝ) r) ^ 2 -
          (t r) ^ (p - 2) * ((Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ) : Fin q → ℝ) r) ^ 2 =
          4 * ((t r) ^ (p - 2) * ((Pi.single i (1 : ℝ) : Fin q → ℝ) r * (Pi.single j (1 : ℝ) : Fin q → ℝ) r)) := by
        simp only [Pi.add_apply, Pi.sub_apply]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      · intro r _ hri
        simp [Pi.single_apply, hri]
    rw [hlhs, hrhs] at hpol
    linarith
  -- Step 3: take determinants to get `(det B)^2 * ∏ a, (L a t)^{p-2} = ∏ r, t_r^{p-2}`!
  have hdet_eq (t : Fin q → ℝ) :
      B.det ^ 2 * ∏ a : Fin q, (L a t) ^ (p - 2) = ∏ r : Fin q, (t r) ^ (p - 2) := by
    have hd := congrArg Matrix.det (hmat t)
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at hd
    linarith [hd]
  have hdetB : B.det ≠ 0 := by
    intro h0
    have h1 := hdet_eq (fun _ => 1)
    rw [h0, zero_pow (by decide), zero_mul] at h1
    simp only [one_pow, Finset.prod_const_one] at h1
    exact zero_ne_one h1
  -- Step 4: every row `a` has AT MOST ONE nonzero entry!
  have hrow_unique (a : Fin q) (i j : Fin q) (hi : B a i ≠ 0) (hj : B a j ≠ 0) : i = j := by
    by_contra hij
    let s : ℝ := ∑ k ∈ (Finset.univ.erase i).erase j, B a k
    let τ : ℝ := if B a i + s ≠ 0 then 1 else 2
    have hτ0 : τ ≠ 0 := by unfold τ; split_ifs <;> norm_num
    have hnum0 : B a i * τ + s ≠ 0 := by
      unfold τ
      split_ifs with h1
      · simpa using h1
      · push Not at h1
        intro h2
        have : B a i = 0 := by linarith
        exact hi this
    let t : Fin q → ℝ := fun k =>
      if k = i then τ else if k = j then -(B a i * τ + s) / B a j else 1
    have ht_ne : ∀ r : Fin q, t r ≠ 0 := by
      intro r
      unfold t
      split_ifs
      · exact hτ0
      · exact div_ne_zero (neg_ne_zero.mpr hnum0) hj
      · exact one_ne_zero
    have hLa0 : L a t = 0 := by
      unfold L
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ hj_mem]
      have hti : t i = τ := by simp [t]
      have htj : t j = -(B a i * τ + s) / B a j := by simp [t, Ne.symm hij]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, B a k * t k = s := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
        simp [t, hki, hkj]
      rw [hti, htj, hrest]
      field_simp [hj]
      ring
    have hprod0 : (∏ b : Fin q, (L b t) ^ (p - 2)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      rw [hLa0, zero_pow (by omega)]
    have hrhs_ne : (∏ r : Fin q, (t r) ^ (p - 2)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (ht_ne r)
    have heq := hdet_eq t
    rw [hprod0, mul_zero] at heq
    exact hrhs_ne heq.symm
  -- Step 5: every row `a` has AT LEAST ONE nonzero entry (since `det B ≠ 0`)!
  have hrow_ex (a : Fin q) : ∃ r : Fin q, B a r ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hdetB
    exact Matrix.det_eq_zero_of_row_eq_zero a hall
  choose f hf using hrow_ex
  have hB_eq (a r : Fin q) : B a r = if r = f a then B a (f a) else 0 := by
    split_ifs with hr
    · rw [hr]
    · by_contra hne
      exact hr (hrow_unique a r (f a) hne (hf a))
  have hf_inj : Function.Injective f := by
    intro a₁ a₂ heq
    by_contra hne
    -- Rows `a₁` and `a₂` are proportional (both supported only at column `f a₁`), contradicting `det B ≠ 0`!
    have hcol_dep : ∀ c : Fin q → ℝ,
        (∀ r, ∑ a : Fin q, c a * B a r = 0) → c = 0 := by
      intro c hc
      have hmul : Bᵀ *ᵥ c = 0 := by
        funext r
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hc r
      have eq := congrArg (fun z => (Bᵀ).adjugate *ᵥ z) hmul
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero, Matrix.det_transpose] at eq
      exact (smul_eq_zero.mp eq).resolve_left hdetB
    let c : Fin q → ℝ := B a₂ (f a₂) • Pi.single a₁ 1 - B a₁ (f a₁) • Pi.single a₂ 1
    have hc0 : c = 0 := by
      apply hcol_dep
      intro r
      simp only [c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [hB_eq a₁ r, hB_eq a₂ r, heq]
      split_ifs <;> ring
    have hc1 := congrFun hc0 a₁
    simp [c, hne] at hc1
    exact hf a₂ hc1
  let σ : Equiv.Perm (Fin q) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let ε : Fin q → ℝ := fun a => B a (σ a)
  refine ⟨σ, ε, ?_, fun a r => hB_eq a r⟩
  intro a
  have h1 := hB (Pi.single (σ a) 1)
  have hrhs : ∑ r : Fin q, ((Pi.single (σ a) (1 : ℝ) : Fin q → ℝ) r) ^ p = 1 := by
    rw [Finset.sum_eq_single_of_mem (σ a) (Finset.mem_univ _)]
    · simp
    · intro r _ hr; simp [hr, zero_pow (by omega : p ≠ 0)]
  have hlhs : ∑ b : Fin q, (∑ r : Fin q, B b r * (Pi.single (σ a) (1 : ℝ) : Fin q → ℝ) r) ^ p = (ε a) ^ p := by
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · simp [ε, Pi.single_apply]
    · intro b _ hba
      have hne : σ a ≠ f b := fun h => hba (σ.injective h.symm)
      have h0 : ∑ r : Fin q, B b r * (Pi.single (σ a) (1 : ℝ) : Fin q → ℝ) r = 0 := by
        rw [Finset.sum_eq_single_of_mem (σ a) (Finset.mem_univ _)]
        · rw [hB_eq b (σ a)]
          simp [hne]
        · intro r _ hr; simp [hr]
      rw [h0, zero_pow (by omega : p ≠ 0)]
  rw [hlhs, hrhs] at h1
  exact h1

end AlgebraicUniqueness

section SmoothLocalRigidity

variable {n p q : ℕ}

/-- Pointwise gradient matrix `(a, i) ↦ ∂_i X^a(x)`. -/
def gradMat (X : R n → R q) (x : R n) (a : Fin q) (i : Fin n) : ℝ :=
  d1 i X x a

lemma continuousAt_gradMat {X : R n → R q} {x : R n} (hX : ContDiffAt ℝ 1 X x) :
    ContinuousAt (gradMat X) x := by
  rw [continuousAt_pi]
  intro a
  rw [continuousAt_pi]
  intro i
  have hf1 : ContinuousAt (fderiv ℝ X) x := (hX.fderiv_right (m := 0) (by simp)).continuousAt
  exact ((continuous_apply a).comp
    ((ContinuousLinearMap.apply ℝ (R q) (basisVector i)).continuous)).continuousAt.comp hf1

/-- Contraction of `PhiP p X x` with `ξ^{⊗p}` equals `∑_a ⟨∇X^a(x), ξ⟩^p`. -/
lemma phiP_eval_pow (X : R n → R q) (x : R n) (ξ : Fin n → ℝ) :
    (∑ I : Fin p → Fin n, PhiP p X x I * ∏ m : Fin p, ξ (I m)) =
      ∑ a : Fin q, (∑ i : Fin n, gradMat X x a i * ξ i) ^ p := by
  unfold PhiP gradMat
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.prod_mul_distrib]

/-- Contraction of `linPhiP p X V x` with `ξ^{⊗p}` equals `p * ∑_a ⟨∇V^a(x), ξ⟩ ⟨∇X^a(x), ξ⟩^{p-1}`. -/
lemma linPhiP_eval_pow (_hp : 1 ≤ p) (X V : R n → R q) (x : R n) (ξ : Fin n → ℝ) :
    (∑ I : Fin p → Fin n, linPhiP p X V x I * ∏ m : Fin p, ξ (I m)) =
      (p : ℝ) * ∑ a : Fin q, (∑ i : Fin n, gradMat V x a i * ξ i) *
        (∑ i : Fin n, gradMat X x a i * ξ i) ^ (p - 1) := by
  unfold linPhiP gradMat
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have hterm (k : Fin p) :
      (∑ I : Fin p → Fin n,
        d1 (I k) V x a * (∏ m ∈ Finset.univ.erase k, d1 (I m) X x a) * ∏ m : Fin p, ξ (I m)) =
      (∑ i : Fin n, d1 i V x a * ξ i) * (∑ i : Fin n, d1 i X x a * ξ i) ^ (p - 1) := by
    let eK : (Fin p → Fin n) ≃ (Fin n × ({m : Fin p // m ≠ k} → Fin n)) :=
      { toFun := fun I => (I k, fun m => I m.val)
        invFun := fun pair m => if h : m = k then pair.1 else pair.2 ⟨m, h⟩
        left_inv := fun I => funext fun m => by dsimp only; split_ifs with h <;> simp [h]
        right_inv := fun ⟨i, J⟩ => Prod.ext (by simp) (funext fun ⟨m, hm⟩ => by simp [hm]) }
    rw [← Equiv.sum_comp eK.symm, Fintype.sum_prod_type]
    have hcard : Fintype.card {m : Fin p // m ≠ k} = p - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have hpow : (∑ i : Fin n, d1 i X x a * ξ i) ^ (p - 1) =
        ∑ J : {m : Fin p // m ≠ k} → Fin n, ∏ m : {m : Fin p // m ≠ k}, (d1 (J m) X x a * ξ (J m)) := by
      rw [Fintype.sum_pow]
      let eF : Fin (p - 1) ≃ {m : Fin p // m ≠ k} := (Fintype.equivFinOfCardEq hcard).symm
      refine Equiv.sum_comp (Equiv.arrowCongr eF (Equiv.refl (Fin n)))
        (fun J : {m : Fin p // m ≠ k} → Fin n => ∏ m, d1 (J m) X x a * ξ (J m)) |>.symm.trans ?_ |>.symm
      refine Finset.sum_congr rfl fun J _ => ?_
      exact (Equiv.prod_comp eF (fun m => d1 (J (eF.symm m)) X x a * ξ (J (eF.symm m)))).symm.trans
        (Finset.prod_congr rfl fun m _ => by simp)
    rw [hpow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hsplit : (∏ m : Fin p, ξ (eK.symm (i, J) m)) =
        ξ i * ∏ m ∈ Finset.univ.erase k, ξ (eK.symm (i, J) m) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      simp [eK]
    have hprod_eq :
        (∏ m ∈ Finset.univ.erase k, d1 (eK.symm (i, J) m) X x a) *
        (∏ m ∈ Finset.univ.erase k, ξ (eK.symm (i, J) m)) =
        ∏ m : {m : Fin p // m ≠ k}, (d1 (J m) X x a * ξ (J m)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_bij (fun m hm => ⟨m, (Finset.mem_erase.mp hm).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨m, hm⟩ _ => ⟨m, Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩, rfl⟩)
        (fun m hm => by simp [eK, (Finset.mem_erase.mp hm).1])
    have hek : eK.symm (i, J) k = i := by simp [eK]
    rw [hek, hsplit]
    calc d1 i V x a * (∏ m ∈ Finset.univ.erase k, d1 (eK.symm (i, J) m) X x a) *
          (ξ i * ∏ m ∈ Finset.univ.erase k, ξ (eK.symm (i, J) m))
        = (d1 i V x a * ξ i) *
          ((∏ m ∈ Finset.univ.erase k, d1 (eK.symm (i, J) m) X x a) *
            ∏ m ∈ Finset.univ.erase k, ξ (eK.symm (i, J) m)) := by ring
      _ = (d1 i V x a * ξ i) * ∏ m : {m : Fin p // m ≠ k}, (d1 (J m) X x a * ξ (J m)) := by
          rw [hprod_eq]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.sum_mul]

/-- Pointwise gradient matching: if `p ≥ 3`, `{gradMat X x a}` are linearly independent, and
`PhiP p Y x = PhiP p X x`, then `gradMat Y x a = ε a • gradMat X x (σ a)` for a signed permutation! -/
lemma pointwise_signed_perm_of_phiP_eq (hp : 3 ≤ p) {X Y : R n → R q} {x : R n}
    (hli : LinearIndependent ℝ (gradMat X x))
    (heq : PhiP p Y x = PhiP p X x) :
    ∃ (σ : Equiv.Perm (Fin q)) (ε : Fin q → ℝ),
      (∀ a, (ε a) ^ p = 1) ∧ ∀ a, gradMat Y x a = ε a • gradMat X x (σ a) := by
  have hpow (ξ : Fin n → ℝ) :
      ∑ a : Fin q, (∑ i : Fin n, gradMat Y x a i * ξ i) ^ p =
        ∑ r : Fin q, (∑ i : Fin n, gradMat X x r i * ξ i) ^ p := by
    rw [← phiP_eval_pow, ← phiP_eval_pow, heq]
  -- Construct a linear right inverse `R : (Fin q → ℝ) → (Fin n → ℝ)` to `ξ ↦ (⟨gradMat X x r, ξ⟩)_r`!
  let L := Fintype.linearCombination ℝ (gradMat X x)
  have hinj : Function.Injective L := linearIndependent_iff_injective_fintypeLinearCombination.mp hli
  obtain ⟨π, hπ⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let R (t : Fin q → ℝ) (i : Fin n) : ℝ := ∑ r : Fin q, π (Pi.single i 1) r * t r
  have hRX (t : Fin q → ℝ) (a : Fin q) : ∑ i : Fin n, gradMat X x a i * R t i = t a := by
    simp only [R, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoef (r : Fin q) :
        (∑ i : Fin n, gradMat X x a i * π (Pi.single i 1) r) = if r = a then 1 else 0 := by
      have hdecomp : gradMat X x a = ∑ i : Fin n, (gradMat X x a i) • Pi.single i (1 : ℝ) := by
        funext j
        rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
      have h1 := congrFun (LinearMap.congr_fun hπ (Pi.single a 1)) r
      change π (L (Pi.single a 1)) r = (Pi.single a (1 : ℝ) : Fin q → ℝ) r at h1
      have hL : L (Pi.single a 1) = gradMat X x a := by
        simp [L, Fintype.linearCombination_apply, Pi.single_apply]
      rw [hL, hdecomp, map_sum] at h1
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h1
      exact h1
    have hstep : (∑ r : Fin q, ∑ i : Fin n, gradMat X x a i * (π (Pi.single i 1) r * t r)) =
        ∑ r : Fin q, (if r = a then 1 else 0) * t r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← hcoef r, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hstep]
    simp
  let B : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun a r => ∑ i : Fin n, gradMat Y x a i * R (Pi.single r 1) i
  have hRY (t : Fin q → ℝ) (a : Fin q) :
      ∑ i : Fin n, gradMat Y x a i * R t i = ∑ r : Fin q, B a r * t r := by
    have hRlin (i : Fin n) : R t i = ∑ r : Fin q, R (Pi.single r 1) i * t r := by
      simp [R, Pi.single_apply]
    simp_rw [hRlin, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [B, Matrix.of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hBpres (t : Fin q → ℝ) :
      ∑ a : Fin q, (∑ r : Fin q, B a r * t r) ^ p = ∑ r : Fin q, (t r) ^ p := by
    have h := hpow (R t)
    simp_rw [hRX, hRY] at h
    exact h
  obtain ⟨σ, ε, hε, hBeq⟩ := waring_preserver_is_signed_perm hp B hBpres
  refine ⟨σ, ε, hε, fun a => ?_⟩
  -- Show `⟨gradMat Y x a, η⟩ = 0` for every `η` with `∀ r, ⟨gradMat X x r, η⟩ = 0`!
  have hker (η : Fin n → ℝ) (hη : ∀ r, ∑ i : Fin n, gradMat X x r i * η i = 0) :
      ∑ i : Fin n, gradMat Y x a i * η i = 0 := by
    let t0 : Fin q → ℝ := Pi.single (σ a) 1
    let cY (b : Fin q) : ℝ := ∑ i : Fin n, gradMat Y x b i * η i
    let dY (b : Fin q) : ℝ := if b = a then ε a else 0
    have hpoly_eq (s : ℝ) :
        ∑ b : Fin q, (cY b + s * dY b) ^ p = (0 + s * (1 : ℝ)) ^ p := by
      have h := hpow (fun i => η i + s * R t0 i)
      have hlhs (b : Fin q) :
          (∑ i : Fin n, gradMat Y x b i * (η i + s * R t0 i)) = cY b + s * dY b := by
        simp only [mul_add, Finset.sum_add_distrib, cY]
        congr 1
        have hs : (∑ i : Fin n, gradMat Y x b i * (s * R t0 i)) =
            s * ∑ i : Fin n, gradMat Y x b i * R t0 i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hs, hRY t0 b]
        congr 1
        rw [Finset.sum_eq_single_of_mem (σ a) (Finset.mem_univ _)]
        · rw [hBeq b (σ a)]
          simp only [t0, Pi.single_eq_same, mul_one, dY]
          by_cases hba : b = a
          · subst hba; simp
          · have hne : σ a ≠ σ b := fun h => hba (σ.injective h.symm)
            simp [hba, hne]
        · intro r _ hr; simp [t0, hr]
      have hrhs :
          (∑ r : Fin q, (∑ i : Fin n, gradMat X x r i * (η i + s * R t0 i)) ^ p) =
            (0 + s * 1) ^ p := by
        have hr_eval (r : Fin q) :
            (∑ i : Fin n, gradMat X x r i * (η i + s * R t0 i)) = s * t0 r := by
          simp only [mul_add, Finset.sum_add_distrib, hη r, zero_add]
          have hs : (∑ i : Fin n, gradMat X x r i * (s * R t0 i)) =
              s * ∑ i : Fin n, gradMat X x r i * R t0 i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [hs, hRX]
        simp_rw [hr_eval]
        rw [Finset.sum_eq_single_of_mem (σ a) (Finset.mem_univ _)]
        · simp [t0]
        · intro r _ hr; simp [t0, hr, zero_pow (by omega : p ≠ 0)]
      simp_rw [hlhs] at h
      rw [hrhs] at h
      exact h
    let P : Polynomial ℝ := ∑ b : Fin q, (Polynomial.C (cY b) + Polynomial.X * Polynomial.C (dY b)) ^ p
    let Q : Polynomial ℝ := Polynomial.X ^ p
    have hPQ : P = Q := by
      apply poly_eq_of_eval_eq
      intro s
      change (Polynomial.evalRingHom s) P = (Polynomial.evalRingHom s) Q
      simp only [P, Q, map_sum, map_pow, map_add, map_mul, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X]
      simpa using hpoly_eq s
    have hc := congrArg (fun R : Polynomial ℝ => R.coeff (p - 1)) hPQ
    rw [sum_add_mul_pow_coeff (ι := Fin q) (p - 1) (Nat.sub_le p 1)] at hc
    have hQ0 : Q.coeff (p - 1) = 0 := by
      simp [Q, Polynomial.coeff_X_pow, show p - 1 ≠ p by omega]
    rw [hQ0] at hc
    have hch : (Nat.choose p (p - 1) : ℝ) ≠ 0 := by
      have hpos : 0 < Nat.choose p (p - 1) := Nat.choose_pos (Nat.sub_le p 1)
      exact Nat.cast_ne_zero.mpr hpos.ne'
    have hsum0 := (mul_eq_zero.mp hc).resolve_left hch
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)] at hsum0
    · have hp1 : p - (p - 1) = 1 := by omega
      rw [hp1, pow_one] at hsum0
      have hε_ne : ε a ≠ 0 := by
        intro h0; have := hε a; rw [h0, zero_pow (by omega : p ≠ 0)] at this; exact zero_ne_one this
      have hd_ne : (dY a) ^ (p - 1) ≠ 0 := by
        simpa [dY] using pow_ne_zero (p - 1) hε_ne
      exact (mul_eq_zero.mp hsum0).resolve_right hd_ne
    · intro b _ hba
      simp [dY, hba, zero_pow (by omega : p - 1 ≠ 0)]
  -- Decompose every `ξ = R (T ξ) + η` with `η ∈ ker T`!
  funext i
  let e_i : Fin n → ℝ := Pi.single i 1
  let t_i : Fin q → ℝ := fun r => gradMat X x r i
  let η : Fin n → ℝ := fun j => e_i j - R t_i j
  have hη : ∀ r, ∑ j : Fin n, gradMat X x r j * η j = 0 := by
    intro r
    simp only [η, mul_sub, Finset.sum_sub_distrib, hRX]
    have : ∑ j : Fin n, gradMat X x r j * e_i j = t_i r := by
      simp [e_i, t_i, Pi.single_apply]
    rw [this, sub_self]
  have hk0 := hker η hη
  simp only [η, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hk0
  have hlhs : ∑ j : Fin n, gradMat Y x a j * e_i j = gradMat Y x a i := by
    simp [e_i, Pi.single_apply]
  have hrhs : ∑ j : Fin n, gradMat Y x a j * R t_i j = ε a * gradMat X x (σ a) i := by
    rw [hRY]
    rw [Finset.sum_eq_single_of_mem (σ a) (Finset.mem_univ _)]
    · simp [hBeq, t_i]
    · intro r _ hr; simp [hBeq, hr]
  rw [hlhs, hrhs] at hk0
  exact hk0

/-- Pointwise infinitesimal vanishing: if `p ≥ 3`, `{gradMat X x a}` are linearly independent, and
`linPhiP p X V x = 0`, then `gradMat V x = 0`! -/
lemma pointwise_grad_zero_of_linPhiP_eq (hp : 3 ≤ p) {X V : R n → R q} {x : R n}
    (hli : LinearIndependent ℝ (gradMat X x))
    (hlin : linPhiP p X V x = 0) :
    gradMat V x = 0 := by
  have hp1 : 1 ≤ p := by omega
  have hzero (ξ : Fin n → ℝ) :
      ∑ a : Fin q, (∑ i : Fin n, gradMat V x a i * ξ i) *
        (∑ i : Fin n, gradMat X x a i * ξ i) ^ (p - 1) = 0 := by
    have h := linPhiP_eval_pow hp1 X V x ξ
    rw [hlin] at h
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp h.symm).resolve_left hp_ne
  -- Build right inverse `R` to `gradMat X x`!
  let L := Fintype.linearCombination ℝ (gradMat X x)
  have hinj : Function.Injective L := linearIndependent_iff_injective_fintypeLinearCombination.mp hli
  obtain ⟨π, hπ⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let R (t : Fin q → ℝ) (i : Fin n) : ℝ := ∑ r : Fin q, π (Pi.single i 1) r * t r
  have hRX (t : Fin q → ℝ) (a : Fin q) : ∑ i : Fin n, gradMat X x a i * R t i = t a := by
    simp only [R, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoef (r : Fin q) :
        (∑ i : Fin n, gradMat X x a i * π (Pi.single i 1) r) = if r = a then 1 else 0 := by
      have hdecomp : gradMat X x a = ∑ i : Fin n, (gradMat X x a i) • Pi.single i (1 : ℝ) := by
        funext j
        rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
      have h1 := congrFun (LinearMap.congr_fun hπ (Pi.single a 1)) r
      change π (L (Pi.single a 1)) r = (Pi.single a (1 : ℝ) : Fin q → ℝ) r at h1
      have hL : L (Pi.single a 1) = gradMat X x a := by
        simp [L, Fintype.linearCombination_apply, Pi.single_apply]
      rw [hL, hdecomp, map_sum] at h1
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h1
      exact h1
    have hstep : (∑ r : Fin q, ∑ i : Fin n, gradMat X x a i * (π (Pi.single i 1) r * t r)) =
        ∑ r : Fin q, (if r = a then 1 else 0) * t r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← hcoef r, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hstep]
    simp
  -- For ANY `ξ : Fin n → ℝ` and ANY `a : Fin q`, plug `ξ_s := s • R (Pi.single a 1) + ξ`!
  -- Look at the coefficient of `s ^ (p - 1)` (since `p - 1 ≥ 2`, ONLY term `b = a` has `s^{p-1}`!)!
  funext a i
  have hval (ξ : Fin n → ℝ) : ∑ j : Fin n, gradMat V x a j * ξ j = 0 := by
    let t0 : Fin q → ℝ := Pi.single a 1
    let uX (b : Fin q) : ℝ := ∑ j : Fin n, gradMat X x b j * ξ j
    let uV (b : Fin q) : ℝ := ∑ j : Fin n, gradMat V x b j * ξ j
    let dV (b : Fin q) : ℝ := ∑ j : Fin n, gradMat V x b j * R t0 j
    let P : Polynomial ℝ :=
      ∑ b : Fin q, (Polynomial.C (uV b) + Polynomial.X * Polynomial.C (dV b)) *
        (Polynomial.C (uX b) + Polynomial.X * Polynomial.C (t0 b)) ^ (p - 1)
    have hP0 : P = 0 := by
      apply poly_eq_of_eval_eq
      intro s
      change (Polynomial.evalRingHom s) P = (Polynomial.evalRingHom s) 0
      simp only [P, map_sum, map_mul, map_add, map_pow, map_zero, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X]
      have h1 := hzero (fun j => ξ j + s * R t0 j)
      have hevV (b : Fin q) : ∑ j : Fin n, gradMat V x b j * (ξ j + s * R t0 j) = uV b + s * dV b := by
        simp only [mul_add, Finset.sum_add_distrib, uV, dV, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      have hevX (b : Fin q) : ∑ j : Fin n, gradMat X x b j * (ξ j + s * R t0 j) = uX b + s * t0 b := by
        simp only [mul_add, Finset.sum_add_distrib, uX]
        congr 1
        have hs : (∑ j : Fin n, gradMat X x b j * (s * R t0 j)) =
            s * ∑ j : Fin n, gradMat X x b j * R t0 j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hs, hRX]
      simp_rw [hevV, hevX] at h1
      exact h1
    have hdeg_lin (b : Fin q) :
        (Polynomial.C (uV b) + Polynomial.X * Polynomial.C (dV b)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_mul_le).trans (by simp)
    -- First read the `s ^ p` coefficient to get `dV a = 0`!
    have hdVa0 : dV a = 0 := by
      have hc := congrArg (Polynomial.lcoeff ℝ p) hP0
      rw [map_zero, map_sum] at hc
      simp only [Polynomial.lcoeff_apply] at hc
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)] at hc
      · have ht0a : t0 a = 1 := by simp [t0]
        rw [ht0a, map_one, mul_one] at hc
        have hdeg1 : ((Polynomial.C (uX a) + Polynomial.X) ^ (p - 1)).coeff p = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          calc ((Polynomial.C (uX a) + Polynomial.X) ^ (p - 1)).natDegree
              ≤ (p - 1) * (Polynomial.C (uX a) + Polynomial.X).natDegree := Polynomial.natDegree_pow_le
            _ ≤ (p - 1) * 1 := by
                gcongr
                exact (Polynomial.natDegree_add_le _ _).trans (by simp)
            _ < p := by omega
        have hlead : ((Polynomial.C (uX a) + Polynomial.X) ^ (p - 1)).coeff (p - 1) = 1 := by
          have hm : (Polynomial.C (uX a) + Polynomial.X).Monic := by
            rw [add_comm]; exact Polynomial.monic_X_add_C _
          have hmp : ((Polynomial.C (uX a) + Polynomial.X) ^ (p - 1)).Monic := hm.pow (p - 1)
          have hnd : ((Polynomial.C (uX a) + Polynomial.X) ^ (p - 1)).natDegree = p - 1 := by
            rw [hm.natDegree_pow, add_comm, Polynomial.natDegree_X_add_C, mul_one]
          have hlc : ((Polynomial.C (uX a) + Polynomial.X) ^ (p - 1)).coeff
              ((Polynomial.C (uX a) + Polynomial.X) ^ (p - 1)).natDegree = (1 : ℝ) := hmp.leadingCoeff
          rwa [hnd] at hlc
        have hmulX : ((Polynomial.C (uX a) + Polynomial.X) ^ (p - 1) * Polynomial.X).coeff p = 1 := by
          have h1 : ((Polynomial.C (uX a) + Polynomial.X) ^ (p - 1) * Polynomial.X).coeff ((p - 1) + 1) = 1 := by
            rw [Polynomial.coeff_mul_X, hlead]
          rwa [show (p - 1) + 1 = p by omega] at h1
        rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, hdeg1, mul_zero, zero_add,
          mul_right_comm, Polynomial.coeff_mul_C, mul_comm Polynomial.X, hmulX, one_mul] at hc
        exact hc
      · intro b _ hba
        have ht0b : t0 b = 0 := by simp [t0, hba]
        rw [ht0b, map_zero, mul_zero, add_zero]
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hnd : ((Polynomial.C (uV b) + Polynomial.X * Polynomial.C (dV b)) *
            Polynomial.C (uX b) ^ (p - 1)).natDegree ≤ 1 := by
          calc _ ≤ (Polynomial.C (uV b) + Polynomial.X * Polynomial.C (dV b)).natDegree +
                (Polynomial.C (uX b) ^ (p - 1)).natDegree := Polynomial.natDegree_mul_le
            _ ≤ 1 + 0 := by
                gcongr
                · exact hdeg_lin b
                · rw [← Polynomial.C_pow, Polynomial.natDegree_C]
            _ = 1 := by omega
        omega
    -- Now read the `s ^ (p - 1)` coefficient to get `uV a = 0`!
    have hc := congrArg (Polynomial.lcoeff ℝ (p - 1)) hP0
    rw [map_zero, map_sum] at hc
    simp only [Polynomial.lcoeff_apply] at hc
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)] at hc
    · have ht0a : t0 a = 1 := by simp [t0]
      rw [ht0a, hdVa0, map_zero, mul_zero, add_zero, map_one, mul_one, Polynomial.coeff_C_mul] at hc
      have hm : (Polynomial.C (uX a) + Polynomial.X).Monic := by
        rw [add_comm]; exact Polynomial.monic_X_add_C _
      have hlead : ((Polynomial.C (uX a) + Polynomial.X) ^ (p - 1)).coeff (p - 1) = 1 := by
        have hnd : ((Polynomial.C (uX a) + Polynomial.X) ^ (p - 1)).natDegree = p - 1 := by
          rw [hm.natDegree_pow, add_comm, Polynomial.natDegree_X_add_C, mul_one]
        have hlc : ((Polynomial.C (uX a) + Polynomial.X) ^ (p - 1)).coeff
            ((Polynomial.C (uX a) + Polynomial.X) ^ (p - 1)).natDegree = (1 : ℝ) :=
          (hm.pow (p - 1)).leadingCoeff
        rwa [hnd] at hlc
      rw [hlead, mul_one] at hc
      exact hc
    · intro b _ hba
      have ht0b : t0 b = 0 := by simp [t0, hba]
      rw [ht0b, map_zero, mul_zero, add_zero]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hnd : ((Polynomial.C (uV b) + Polynomial.X * Polynomial.C (dV b)) *
          Polynomial.C (uX b) ^ (p - 1)).natDegree ≤ 1 := by
        calc _ ≤ (Polynomial.C (uV b) + Polynomial.X * Polynomial.C (dV b)).natDegree +
              (Polynomial.C (uX b) ^ (p - 1)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 1 + 0 := by
              gcongr
              · exact hdeg_lin b
              · rw [← Polynomial.C_pow, Polynomial.natDegree_C]
          _ = 1 := by omega
      omega
  have hi := hval (Pi.single i 1)
  simpa [Pi.single_apply] using hi

/-- **Smooth Local Nonlinear Cartan-Type Rigidity** (`p ≥ 3`):
whenever `X : ℝ^n → ℝ^q` is smooth at `x₀` and its component gradients `{∇X^a(x₀)}` are linearly
independent, EVERY smooth local realization `Y` with `Φ_p(Y) = Φ_p(X)` near `x₀` is
`SignedPermCongruent p X Y x₀` (`WaringRigidAt p X x₀`)! -/
theorem waring_nonlinear_rigid_of_indep (hp : 3 ≤ p) {X : R n → R q} {x₀ : R n}
    (hX : ContDiffAt ℝ ∞ X x₀) (hli : LinearIndependent ℝ (gradMat X x₀)) :
    WaringRigidAt p X x₀ := by
  intro O hO hx₀ Y hY heq
  have hX1 : ContDiffAt ℝ 1 X x₀ := hX.of_le (by simp)
  have hX_ev : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 1 X x := hX1.eventually (by simp)
  have hli_ev : ∀ᶠ x in 𝓝 x₀, LinearIndependent ℝ (gradMat X x) :=
    (continuousAt_gradMat hX1).eventually hli.eventually
  have hball_mem : O ∩ {x | ContDiffAt ℝ 1 X x ∧ LinearIndependent ℝ (gradMat X x)} ∈ 𝓝 x₀ :=
    Filter.inter_mem (hO.mem_nhds hx₀) (hX_ev.and hli_ev)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hball_mem
  have hx₀_ball : x₀ ∈ Metric.ball x₀ ρ := Metric.mem_ball_self hρ
  obtain ⟨σ₀, ε₀, hε₀, hgrad₀⟩ := pointwise_signed_perm_of_phiP_eq hp hli (heq x₀ hx₀)
  -- Show `gradMat Y x a = ε₀ a • gradMat X x (σ₀ a)` on the entire connected ball `Metric.ball x₀ ρ`!
  let S : Set (R n) := {x | ∀ a, gradMat Y x a = ε₀ a • gradMat X x (σ₀ a)}
  have hY_cont : ∀ x ∈ Metric.ball x₀ ρ, ContinuousAt (gradMat Y) x := fun x hx =>
    continuousAt_gradMat (((hY x (hball hx).1).contDiffAt (hO.mem_nhds (hball hx).1)).of_le (by simp))
  have hX_cont : ∀ x ∈ Metric.ball x₀ ρ, ContinuousAt (gradMat X) x := fun x hx =>
    continuousAt_gradMat (hball hx).2.1
  have hS_open : ∀ x ∈ Metric.ball x₀ ρ ∩ S, Metric.ball x₀ ρ ∩ S ∈ 𝓝 x := by
    intro x ⟨hx_ball, hxS⟩
    have hli_x : LinearIndependent ℝ (gradMat X x) := (hball hx_ball).2.2
    -- For each `a : Fin q`, every alternative `(r, s) ∈ Fin q × ({-1, 1} : Finset ℝ)` with
    -- `(r, s) ≠ (σ₀ a, ε₀ a)` has `gradMat Y x a ≠ s • gradMat X x r`!
    let signs : Finset ℝ := {1, -1}
    have hsep : ∀ (a r : Fin q) (s : ℝ), s ∈ signs → (r ≠ σ₀ a ∨ s ≠ ε₀ a) →
        ∀ᶠ y in 𝓝 x, gradMat Y y a ≠ s • gradMat X y r := by
      intro a r s hs hdiff
      have hne_x : gradMat Y x a ≠ s • gradMat X x r := by
        rw [hxS a]
        intro hEq
        have hs_ne : s ≠ 0 := by
          simp only [signs, Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl <;> norm_num
        have hε_ne : ε₀ a ≠ 0 := by
          intro h0; have := hε₀ a; rw [h0, zero_pow (by omega : p ≠ 0)] at this; exact zero_ne_one this
        by_cases hra : r = σ₀ a
        · subst hra
          have hsub : (ε₀ a - s) • gradMat X x (σ₀ a) = 0 := by
            rw [sub_smul, hEq, sub_self]
          have hgz : gradMat X x (σ₀ a) ≠ 0 := hli_x.ne_zero (σ₀ a)
          have hseq : ε₀ a = s := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hgz)
          rcases hdiff with hrn | hsn
          · exact hrn rfl
          · exact hsn hseq.symm
        · have hdep := Fintype.linearIndependent_iff.mp hli_x
            (ε₀ a • Pi.single (σ₀ a) 1 - s • Pi.single r 1) (by
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, Finset.sum_sub_distrib,
                Pi.single_apply, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq',
                Finset.mem_univ, ↓reduceIte, hEq, sub_self]) (σ₀ a)
          simp [hra] at hdep
          exact hε_ne hdep
      have hcont_diff : ContinuousAt (fun y => gradMat Y y a - s • gradMat X y r) x :=
        ((continuous_apply a).continuousAt.comp (hY_cont x hx_ball)).sub
          (((continuous_apply r).continuousAt.comp (hX_cont x hx_ball)).const_smul s)
      have hne_sub : gradMat Y x a - s • gradMat X x r ≠ 0 := sub_ne_zero.mpr hne_x
      exact (hcont_diff.eventually (isOpen_ne.mem_nhds hne_sub)).mono fun y hy hEq =>
        hy (sub_eq_zero.mpr hEq)
    have hall : ∀ᶠ y in 𝓝 x, ∀ (a r : Fin q), ∀ s ∈ signs, (r ≠ σ₀ a ∨ s ≠ ε₀ a) →
        gradMat Y y a ≠ s • gradMat X y r := by
      rw [Filter.eventually_all]
      intro a
      rw [Filter.eventually_all]
      intro r
      have h1 : ∀ᶠ y in 𝓝 x, (r ≠ σ₀ a ∨ (1 : ℝ) ≠ ε₀ a) → gradMat Y y a ≠ (1 : ℝ) • gradMat X y r := by
        by_cases h : r ≠ σ₀ a ∨ (1 : ℝ) ≠ ε₀ a
        · exact (hsep a r 1 (by simp [signs]) h).mono fun _ hy _ => hy
        · exact Filter.Eventually.of_forall fun _ hc => (h hc).elim
      have h2 : ∀ᶠ y in 𝓝 x, (r ≠ σ₀ a ∨ (-1 : ℝ) ≠ ε₀ a) → gradMat Y y a ≠ (-1 : ℝ) • gradMat X y r := by
        by_cases h : r ≠ σ₀ a ∨ (-1 : ℝ) ≠ ε₀ a
        · exact (hsep a r (-1) (by simp [signs]) h).mono fun _ hy _ => hy
        · exact Filter.Eventually.of_forall fun _ hc => (h hc).elim
      filter_upwards [h1, h2] with y hy1 hy2 s hs hdiff
      simp only [signs, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact hy1 hdiff
      · exact hy2 hdiff
    filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball, hall] with y hy_ball hy_sep
    refine ⟨hy_ball, fun a => ?_⟩
    obtain ⟨σ_y, ε_y, hε_y, hgrad_y⟩ :=
      pointwise_signed_perm_of_phiP_eq hp (hball hy_ball).2.2 (heq y (hball hy_ball).1)
    have hε_mem : ε_y a ∈ signs := by
      rcases eq_one_or_neg_one_of_pow_eq_one (by omega) (hε_y a) with h1 | h1 <;> simp [signs, h1]
    have hsame : σ_y a = σ₀ a ∧ ε_y a = ε₀ a := by
      by_contra hne
      have hdiff : σ_y a ≠ σ₀ a ∨ ε_y a ≠ ε₀ a := by
        by_cases h1 : σ_y a = σ₀ a
        · exact Or.inr fun h2 => hne ⟨h1, h2⟩
        · exact Or.inl h1
      exact hy_sep a (σ_y a) (ε_y a) hε_mem hdiff (hgrad_y a)
    rw [hgrad_y a, hsame.1, hsame.2]
  have hS_closed : ∀ x ∈ Metric.ball x₀ ρ \ S, Metric.ball x₀ ρ \ S ∈ 𝓝 x := by
    intro x ⟨hx_ball, hxnotS⟩
    simp only [S, Set.mem_ofPred_eq] at hxnotS
    push Not at hxnotS
    obtain ⟨a, hne⟩ := hxnotS
    have hcont_diff : ContinuousAt (fun y => gradMat Y y a - ε₀ a • gradMat X y (σ₀ a)) x :=
      ((continuous_apply a).continuousAt.comp (hY_cont x hx_ball)).sub
        (((continuous_apply (σ₀ a)).continuousAt.comp (hX_cont x hx_ball)).const_smul (ε₀ a))
    filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball,
      hcont_diff.eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne))] with y hy_ball hy_ne
    exact ⟨hy_ball, fun hyS => hy_ne (sub_eq_zero.mpr (hyS a))⟩
  -- Connectedness of `Metric.ball x₀ ρ` forces `Metric.ball x₀ ρ ⊆ S`!
  have hball_sub_S : Metric.ball x₀ ρ ⊆ S := by
    let U₁ : Set (R n) := Metric.ball x₀ ρ ∩ S
    let U₂ : Set (R n) := Metric.ball x₀ ρ \ S
    have hU₁ : IsOpen U₁ := isOpen_iff_mem_nhds.mpr hS_open
    have hU₂ : IsOpen U₂ := isOpen_iff_mem_nhds.mpr hS_closed
    have hcov : Metric.ball x₀ ρ ⊆ U₁ ∪ U₂ := fun x hx => by
      by_cases h : x ∈ S
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    have hdisj : Disjoint U₁ U₂ := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    have hconn : IsPreconnected (Metric.ball x₀ ρ) := (convex_ball x₀ ρ).isPreconnected
    have hsub := hconn.subset_or_subset hU₁ hU₂ hdisj hcov
    rcases hsub with h1 | h2
    · exact fun x hx => (h1 hx).2
    · exfalso; exact (h2 hx₀_ball).2 hgrad₀
  -- Integrate `fderiv (Y · a - ε₀ a * X · (σ₀ a)) = 0` on the convex ball `Metric.ball x₀ ρ`!
  refine ⟨σ₀, ε₀, fun a => Y x₀ a - ε₀ a * X x₀ (σ₀ a), hε₀, ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds hx₀_ball] with x hx_ball a
  let g : R n → ℝ := fun y => Y y a - ε₀ a * X y (σ₀ a)
  have hg_zero : ∀ y ∈ Metric.ball x₀ ρ, fderiv ℝ g y = 0 := by
    intro y hy
    have hdY : DifferentiableAt ℝ Y y :=
      ((hY y (hball hy).1).contDiffAt (hO.mem_nhds (hball hy).1)).differentiableAt (by simp)
    have hdX : DifferentiableAt ℝ X y := (hball hy).2.1.differentiableAt (by simp)
    have hdYa : DifferentiableAt ℝ (fun z => Y z a) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a).differentiableAt.comp y hdY
    have hdXsa : DifferentiableAt ℝ (fun z => X z (σ₀ a)) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) (σ₀ a)).differentiableAt.comp y hdX
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = ∑ i : Fin n, v i • basisVector i := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simp [basisVector]
      · intro i _ hi; simp [basisVector, Ne.symm hi]
    rw [hv, map_sum]
    change _ = (0 : ℝ)
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul]
    have hbi : fderiv ℝ g y (basisVector i) = 0 := by
      have hfd : fderiv ℝ g y = fderiv ℝ (fun z => Y z a) y - ε₀ a • fderiv ℝ (fun z => X z (σ₀ a)) y :=
        (hdYa.hasFDerivAt.sub (hdXsa.hasFDerivAt.const_smul (ε₀ a))).fderiv
      rw [hfd]
      change fderiv ℝ (fun z => Y z a) y (basisVector i) -
        ε₀ a * fderiv ℝ (fun z => X z (σ₀ a)) y (basisVector i) = 0
      have h1 : fderiv ℝ (fun z => Y z a) y (basisVector i) = gradMat Y y a i := by
        have hp_eq : (fun z => Y z a) = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a) ∘ Y := rfl
        rw [hp_eq, fderiv_comp y (ContinuousLinearMap.proj a).differentiableAt hdY,
          ContinuousLinearMap.fderiv]
        rfl
      have h2 : fderiv ℝ (fun z => X z (σ₀ a)) y (basisVector i) = gradMat X y (σ₀ a) i := by
        have hp_eq : (fun z => X z (σ₀ a)) =
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) (σ₀ a)) ∘ X := rfl
        rw [hp_eq, fderiv_comp y (ContinuousLinearMap.proj (σ₀ a)).differentiableAt hdX,
          ContinuousLinearMap.fderiv]
        rfl
      rw [h1, h2, congrFun (hball_sub_S hy a) i]
      simp
    rw [hbi, smul_zero]
  have hconst : g x = g x₀ := by
    refine (convex_ball x₀ ρ).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun y hy => ?_) (fun y hy => ?_) hx_ball hx₀_ball
    · have hdY : DifferentiableAt ℝ Y y :=
        ((hY y (hball hy).1).contDiffAt (hO.mem_nhds (hball hy).1)).differentiableAt (by simp)
      have hdX : DifferentiableAt ℝ X y := (hball hy).2.1.differentiableAt (by simp)
      have hdYa : DifferentiableAt ℝ (fun z => Y z a) y :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a).differentiableAt.comp y hdY
      have hdXsa : DifferentiableAt ℝ (fun z => X z (σ₀ a)) y :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) (σ₀ a)).differentiableAt.comp y hdX
      exact (hdYa.sub (hdXsa.const_smul (ε₀ a))).differentiableWithinAt
    · rw [fderivWithin_of_isOpen Metric.isOpen_ball hy]
      exact hg_zero y hy
  dsimp only [g] at hconst
  linarith

/-- **Smooth Local Infinitesimal Cartan-Type Rigidity** (`p ≥ 3`):
whenever `X : ℝ^n → ℝ^q` is smooth at `x₀` and `{∇X^a(x₀)}` are linearly independent,
EVERY smooth local infinitesimal deformation `V` with `linPhiP p X V = 0` near `x₀` is
locally constant (`WaringInfinitesimalRigidAt p X x₀`)! -/
theorem waring_infinitesimal_rigid_of_indep (hp : 3 ≤ p) {X : R n → R q} {x₀ : R n}
    (hX : ContDiffAt ℝ ∞ X x₀) (hli : LinearIndependent ℝ (gradMat X x₀)) :
    WaringInfinitesimalRigidAt p X x₀ := by
  intro O hO hx₀ V hV hlin
  have hli_ev : ∀ᶠ x in 𝓝 x₀, LinearIndependent ℝ (gradMat X x) :=
    (continuousAt_gradMat (hX.of_le (by simp))).eventually hli.eventually
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hO.mem_nhds hx₀) hli_ev)
  have hx₀_ball : x₀ ∈ Metric.ball x₀ ρ := Metric.mem_ball_self hρ
  refine ⟨V x₀, ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds hx₀_ball] with x hx_ball
  refine (convex_ball x₀ ρ).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun y hy => ?_) (fun y hy => ?_) hx_ball hx₀_ball
  · exact ((hV y (hball hy).1).contDiffAt (hO.mem_nhds (hball hy).1)).differentiableAt (by simp)
      |>.differentiableWithinAt
  · rw [fderivWithin_of_isOpen Metric.isOpen_ball hy]
    have hgv : gradMat V y = 0 :=
      pointwise_grad_zero_of_linPhiP_eq hp (hball hy).2 (hlin y (hball hy).1)
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = ∑ i : Fin n, v i • basisVector i := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simp [basisVector]
      · intro i _ hi; simp [basisVector, Ne.symm hi]
    rw [hv, map_sum]
    change _ = (0 : R q)
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul]
    have hbi : fderiv ℝ V y (basisVector i) = 0 := by
      funext a
      exact congrFun (congrFun hgv a) i
    rw [hbi, smul_zero]

/-- **Generic Smooth Nonlinear & Infinitesimal Cartan-Type Rigidity** (`p ≥ 3`, `q ≤ n`):
for every `p ≥ 3`, `q ≤ n`, and `x₀ ∈ ℝ^n`, there is a strong Whitney open-dense set
`U ⊆ C^∞(ℝ^n, ℝ^q)` on which EVERY `X ∈ U` is BOTH nonlinearly rigid (`WaringRigidAt p X x₀`)
AND infinitesimally rigid (`WaringInfinitesimalRigidAt p X x₀`)! -/
theorem waring_rigid_generic {n p q : ℕ} (hp : 3 ≤ p) (hq : q ≤ n) (x₀ : R n) :
    ∃ U : Set (R n → R q),
      StrongGeneric n q U ∧
      ∀ X ∈ U, WaringRigidAt p X x₀ ∧ WaringInfinitesimalRigidAt p X x₀ := by
  let M : Matrix (Fin q) (Fin q) (RingX n q) := Matrix.of fun a b => U a (Fin.castLE hq b)
  let b : RingX n q := M.det
  have hb_ne : b ≠ 0 := by
    intro h0
    let Z : Jet n (Fin q) ℝ := fun a α => if α = unitMI (Fin.castLE hq a) then 1 else 0
    have h1 := congrArg (atJet Z) h0
    rw [map_zero, RingHom.map_det] at h1
    have hM1 : (atJet Z).mapMatrix M = 1 := by
      ext a c
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply, U, atJet]
      by_cases hac : a = c
      · subst hac; simp [Z]
      · have hne : unitMI (Fin.castLE hq c) ≠ unitMI (Fin.castLE hq a) := fun h =>
          hac (Fin.castLE_injective hq (unit_inj h.symm))
        simp [Z, hne, hac]
    rw [hM1, Matrix.det_one] at h1
    exact one_ne_zero h1
  let d := Expr.weight b
  let Uset : Set (R n → R q) := {X | ContDiff ℝ ∞ X ∧ denom b d (jet d X x₀) ≠ 0}
  refine ⟨Uset, strongGeneric_nonzero_at hb_ne le_rfl x₀, fun X ⟨hsm, hne⟩ => ?_⟩
  -- Show `denom b d (jet d X x₀) = det (fun a c => gradMat X x₀ a (Fin.castLE hq c))`!
  have hdet_ne : (Matrix.of fun a c : Fin q => gradMat X x₀ a (Fin.castLE hq c)).det ≠ 0 := by
    have hO : IsOpen (Set.univ : Set (R n)) := isOpen_univ
    let pt : (Set.univ : Set (R n)) := ⟨x₀, trivial⟩
    have hXp : OnPatch (Set.univ : Set (R n)) X := fun y => hsm.contDiffAt
    have hdom : denom b d (jet d X x₀) = RealChart.raw (fields hO pt hXp) pt b :=
      Expr.read_weight (gather_reads hO pt pt hXp d) le_rfl
    have hdet_val : RealChart.raw (fields hO pt hXp) pt b =
        (Matrix.of fun a c : Fin q => gradMat X x₀ a (Fin.castLE hq c)).det := by
      change (RealChart.raw (fields hO pt hXp) pt).toRingHom M.det = _
      rw [RingHom.map_det]
      congr 1
      ext a c
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RealChart.raw, RealChart.evaluate, U,
        MvPolynomial.aeval_X]
      exact (RealChart.lift_first hO (fields hO pt hXp a).property (Fin.castLE hq c) pt).trans
        (partial_eq hO pt pt hXp (Fin.castLE hq c) a)
    rw [hdom, hdet_val] at hne
    exact hne
  have hli : LinearIndependent ℝ (gradMat X x₀) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    let M0 : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun a j => gradMat X x₀ a (Fin.castLE hq j)
    have hmul : M0ᵀ *ᵥ c = 0 := by
      funext j
      have hj := congrFun hc (Fin.castLE hq j)
      simpa [M0, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hj
    have eq := congrArg (fun z => (M0ᵀ).adjugate *ᵥ z) hmul
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero, Matrix.det_transpose] at eq
    have hz := (smul_eq_zero.mp eq).resolve_left hdet_ne
    exact fun a => congrFun hz a
  exact ⟨waring_nonlinear_rigid_of_indep hp hsm.contDiffAt hli,
         waring_infinitesimal_rigid_of_indep hp hsm.contDiffAt hli⟩

end SmoothLocalRigidity

section DifferentialCartanRigidity

/-! ### Sharp Differential-Algebraic Cartan Rigidity at `q < symDim n p`
Exact higher-degree generalization of `76-rigidity` (`Gromov.Theory.Comparison`) to `Φ_p` (`p ≥ 3`):
- Exact Kähler-differential identity `waring_second_identity` for two streams `x, y` with `PhiPStream p x = PhiPStream p y`.
- Exact sharp symbol dimension gap `q + s_{n,p-1} < s_{n,p-1} + s_{n,p} ↔ q < s_{n,p}` (`waring_cartan_symbol_gap`).
- `symP_zero`: injectivity of `symP ξ : (SymSlotP n (p - 1) → K) → (SymSlotP n p → K)` for `ξ ≠ 0`.
- `waring_cartan_match` and `waring_cartan_constant`: for `n ≥ 2`, `p ≥ 3`, `q ≤ s_{n,p-1}`
  (covering the ENTIRE sharp `n = 2` range `q < s_{2,p} = p + 1`!), every realization `y` of `Φ_p(x)`
  matches the `(p - 1)`-Veronese and `B_p` jets of `x` via a **horizontally constant** matrix `B`! -/

variable {n p q : ℕ} {K : Type} [Field K] [CharZero K]
  {Fr : Frame n K} {x y : Theory.Stream n q K} {ξ : Fin n → K}

def streamU (x : Theory.Stream n q K) (r : Fin q) (i : Fin n) : K :=
  x r (unitMI i)

def streamH (x : Theory.Stream n q K) (r : Fin q) (i j : Fin n) : K :=
  x r (unitMI i + unitMI j)

def streamVer (d : ℕ) (x : Theory.Stream n q K) (r : Fin q) (t : SymSlotP n d) : K :=
  ∏ k : Fin d, streamU x r (repT t k)

/-- Stream-level Differential Waring `p`-form `Φ_p(x)` on `SymSlotP n p`. -/
def PhiPStream (p : ℕ) (x : Theory.Stream n q K) (t : SymSlotP n p) : K :=
  ∑ r : Fin q, ∏ k : Fin p, streamU x r (repT t k)

/-- Stream-level second-order Waring tensor `B_p(x)_{t, r} = ∑_{k ≠ m} H_{I_k I_m, r} ∏_{l ≠ k, m} U_{I_l, r}`. -/
def streamBp (p : ℕ) (x : Theory.Stream n q K) (t : SymSlotP n p) (r : Fin q) : K :=
  ∑ k : Fin p, ∑ m ∈ Finset.univ.erase k,
    streamH x r (repT t k) (repT t m) *
      ∏ l ∈ (Finset.univ.erase k).erase m, streamU x r (repT t l)

/-- Symmetric multiplication `symP ξ : (SymSlotP n (p - 1) → K) →ₗ[K] (SymSlotP n p → K)`. -/
def symP (p : ℕ) (ξ : Fin n → K) : (SymSlotP n (p - 1) → K) →ₗ[K] (SymSlotP n p → K) where
  toFun w t := ∑ k : Fin p, ξ (repT t k) * w (eraseSlot t k)
  map_add' w₁ w₂ := by funext t; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    funext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring

/-- Exact sharp Cartan symbol gap: `q + s_{n,p-1} < s_{n,p-1} + s_{n,p} ↔ q < s_{n,p}`! -/
theorem waring_cartan_symbol_gap :
    Fintype.card (Fin q ⊕ SymSlotP n (p - 1)) <
      Fintype.card (SymSlotP n (p - 1) ⊕ SymSlotP n p) ↔ q < symDim n p := by
  simp only [Fintype.card_sum, Fintype.card_fin, symSlotP_card]
  omega

/-- Injectivity of `symP p ξ` for every nonzero covector `ξ ≠ 0` and `p ≥ 1` (over any `CharZero` field). -/
theorem symP_zero (hp : 1 ≤ p) (hξ : ξ ≠ 0) (w : SymSlotP n (p - 1) → K)
    (h : symP p ξ w = 0) : w = 0 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, ξ i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hξ (funext hall)
  suffices ∀ d : ℕ, ∀ t' : SymSlotP n (p - 1), (p - 1) - Multiset.count i₀ t'.val = d → w t' = 0 by
    funext t'; exact this _ t' rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro t' hdt'
    have h0 := congrFun h (consSlot hp i₀ t')
    change ∑ k : Fin p, ξ (repT (consSlot hp i₀ t') k) *
      w (eraseSlot (consSlot hp i₀ t') k) = 0 at h0
    have hcount : Multiset.count i₀ (consSlot hp i₀ t').val =
        (Finset.univ.filter fun k : Fin p => repT (consSlot hp i₀ t') k = i₀).card := by
      have hval : (consSlot hp i₀ t').val =
          Multiset.ofList (List.ofFn (repT (consSlot hp i₀ t'))) :=
        (congrArg Subtype.val (symOfTuple_repT (consSlot hp i₀ t'))).symm
      rw [hval, Multiset.coe_count, List.count_ofFn]
    have hsum_eq :
        (∑ k : Fin p, ξ (repT (consSlot hp i₀ t') k) * w (eraseSlot (consSlot hp i₀ t') k)) =
          ((Multiset.count i₀ (consSlot hp i₀ t').val : ℕ) : K) * (ξ i₀ * w t') := by
      rw [hcount, ← nsmul_eq_mul, ← Finset.sum_const,
        ← Finset.sum_subset (Finset.filter_subset (fun k : Fin p => repT (consSlot hp i₀ t') k = i₀) Finset.univ)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hki : repT (consSlot hp i₀ t') k = i₀ := (Finset.mem_filter.mp hk).2
        have her : eraseSlot (consSlot hp i₀ t') k = t' := by
          apply Subtype.ext
          change (consSlot hp i₀ t').val.erase (repT (consSlot hp i₀ t') k) = t'.val
          rw [hki]; simp [consSlot]
        rw [hki, her]
      · intro k _ hk
        have hne : repT (consSlot hp i₀ t') k ≠ i₀ := fun heq =>
          hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        let t₁ := eraseSlot (consSlot hp i₀ t') k
        have hcnt_gt : Multiset.count i₀ t'.val < Multiset.count i₀ t₁.val := by
          have hval : t₁.val = (i₀ ::ₘ t'.val).erase (repT (consSlot hp i₀ t') k) := rfl
          rw [hval, Multiset.count_erase_of_ne (Ne.symm hne), Multiset.count_cons_self]
          omega
        have hcnt_le : Multiset.count i₀ t₁.val ≤ p - 1 := by
          calc Multiset.count i₀ t₁.val ≤ t₁.val.card := Multiset.count_le_card i₀ t₁.val
            _ = p - 1 := t₁.property
        have hwt1 : w t₁ = 0 := ih ((p - 1) - Multiset.count i₀ t₁.val) (by omega) t₁ rfl
        rw [hwt1, mul_zero]
    rw [hsum_eq] at h0
    have hpos : (0 : ℕ) < Multiset.count i₀ (consSlot hp i₀ t').val := by simp [consSlot]
    have h1 := (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hpos.ne')
    exact (mul_eq_zero.mp h1).resolve_left hi₀

/-- Higher-order Kähler tangent 1-form `T_x(J) = ∑_r (∏_{m=1}^{p-1} U_{J_m, r}) • d(x_r)`. -/
def waringTangent (p : ℕ) (x : Theory.Stream n q K) (J : SymSlotP n (p - 1)) : Form K :=
  ∑ r : Fin q, streamVer (p - 1) x r J • d (x r 0)

def waringDelta (p : ℕ) (x y : Theory.Stream n q K) (J : SymSlotP n (p - 1)) : Form K :=
  waringTangent p x J - waringTangent p y J

omit [CharZero K] in
lemma prod_erase_eq_streamVer (x : Theory.Stream n q K) (r : Fin q) (t : SymSlotP n p) (k : Fin p) :
    (∏ m ∈ Finset.univ.erase k, streamU x r (repT t m)) = streamVer (p - 1) x r (eraseSlot t k) := by
  unfold streamVer
  rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod]
  change (Multiset.map (streamU x r ∘ repT t) (Finset.univ.erase k).val).prod =
    (Multiset.map (streamU x r ∘ repT (eraseSlot t k)) (Finset.univ : Finset (Fin (p - 1))).val).prod
  rw [← Multiset.map_map (streamU x r) (repT t),
      ← Multiset.map_map (streamU x r) (repT (eraseSlot t k)),
      ← eraseSlot_val_eq_map, multiset_map_univ_eq]

lemma d_finset_prod {ι : Type*} [DecidableEq ι] (S : Finset ι) (g : ι → K) :
    d (∏ k ∈ S, g k) = ∑ k ∈ S, (∏ m ∈ S.erase k, g m) • d (g k) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    ext δ; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, d_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.smul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hne : k ≠ a := fun h => ha (h ▸ hk)
    have her : (insert a s).erase k = insert a (s.erase k) := by
      ext m; by_cases hm : m = a <;> simp [hm, Ne.symm hne]
    rw [her, Finset.prod_insert (fun hc => ha (Finset.mem_of_mem_erase hc)), smul_smul]

lemma derivation_finset_prod {ι : Type*} [DecidableEq ι] (D : Derivation ℚ K K) (S : Finset ι) (g : ι → K) :
    D (∏ k ∈ S, g k) = ∑ k ∈ S, D (g k) * ∏ m ∈ S.erase k, g m := by
  induction S using Finset.induction_on with
  | empty => simp [Derivation.map_one_eq_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    congr 1
    · rw [mul_comm]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hne : k ≠ a := fun h => ha (h ▸ hk)
      have her : (insert a s).erase k = insert a (s.erase k) := by
        ext m; by_cases hm : m = a <;> simp [hm, Ne.symm hne]
      rw [her, Finset.prod_insert (fun hc => ha (Finset.mem_of_mem_erase hc))]
      ring

/-- Exact higher-order Kähler-differential identity for `Φ_p`! -/
lemma waring_tangent_sym (hx : Theory.Chain Fr x) (t : SymSlotP n p) :
    (∑ k : Fin p, act (Fr.D (repT t k)) (waringTangent p x (eraseSlot t k))) =
      (∑ r : Fin q, streamBp p x t r • d (x r 0)) + d (PhiPStream p x t) := by
  have hD_ver (r : Fin q) (k : Fin p) :
      Fr.D (repT t k) (streamVer (p - 1) x r (eraseSlot t k)) =
        ∑ m ∈ Finset.univ.erase k,
          streamH x r (repT t k) (repT t m) *
            ∏ l ∈ (Finset.univ.erase k).erase m, streamU x r (repT t l) := by
    rw [← prod_erase_eq_streamVer, derivation_finset_prod]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    change Fr.D (repT t k) (x r (unitMI (repT t m))) = x r (unitMI (repT t k) + unitMI (repT t m))
    rw [hx, add_comm]
  have hD_x (r : Fin q) (i : Fin n) : Fr.D i (x r 0) = streamU x r i := by
    rw [hx, zero_add]; rfl
  simp only [waringTangent, map_sum, act_smul, act_d, hD_ver, hD_x, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_smul]
    rfl
  · rw [Finset.sum_comm]
    unfold PhiPStream
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [d_finset_prod]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [prod_erase_eq_streamVer]

/-- Exact differential relation between two realizations `x, y` of the same symmetric `p`-form `Φ_p(x) = Φ_p(y)`. -/
theorem waring_second_identity (hx : Theory.Chain Fr x) (hy : Theory.Chain Fr y)
    (heq : ∀ t : SymSlotP n p, PhiPStream p x t = PhiPStream p y t) (t : SymSlotP n p) :
    (∑ r : Fin q, streamBp p x t r • d (x r 0)) -
    (∑ r : Fin q, streamBp p y t r • d (y r 0)) -
    (∑ k : Fin p, act (Fr.D (repT t k)) (waringDelta p x y (eraseSlot t k))) = 0 := by
  simp only [waringDelta, map_sub, Finset.sum_sub_distrib]
  rw [waring_tangent_sym hx, waring_tangent_sym hy, heq t]
  abel

/-- Combined Kähler differential system for `x, y` with `Φ_p(x) = Φ_p(y)`. -/
abbrev WaringCol (n p q : ℕ) := Fin q ⊕ SymSlotP n (p - 1)
abbrev WaringInputs (n p q : ℕ) := WaringCol n p q ⊕ Fin q
abbrev WaringRows (n p : ℕ) := SymSlotP n (p - 1) ⊕ SymSlotP n p

def waringPairSystem (p : ℕ) (Fr : Frame n K) (x y : Theory.Stream n q K) :
    System n (WaringInputs n p q) K (Form K) :=
  Fr.system (Sum.elim (Sum.elim (fun r => d (x r 0)) (waringDelta p x y)) (fun r => d (y r 0)))
    (Sum.elim (Sum.elim (fun _ => 1) (fun _ => 0)) (fun _ => 1))

def diffWaringPair (p : ℕ) (x y : Theory.Stream n q K) (ξ : Fin n → K) :
    WaringRows n p → (WaringInputs n p q → K) → K
  | .inl J, u => (∑ r, streamVer (p - 1) x r J * u (.inl (.inl r))) -
                 (∑ r, streamVer (p - 1) y r J * u (.inr r))
  | .inr t, u => (∑ r, streamBp p x t r * u (.inl (.inl r))) -
                 (∑ r, streamBp p y t r * u (.inr r)) -
                 symP p ξ (fun J => u (.inl (.inr J))) t

lemma supports_waringPair (hx : Theory.Chain Fr x) (hy : Theory.Chain Fr y)
    (heq : ∀ t : SymSlotP n p, PhiPStream p x t = PhiPStream p y t) (ξ : Fin n → K) :
    ∀ a, (waringPairSystem p Fr x y).Gives ξ 0 (diffWaringPair p x y ξ a) := by
  rintro (J | t)
  · have hxG (r : Fin q) : (waringPairSystem p Fr x y).Gives ξ (d (x r 0)) (fun u => u (.inl (.inl r))) := by
      simpa [waringPairSystem, Frame.system, Frame.jet_zero] using
        (waringPairSystem p Fr x y).heavy (ξ := ξ) (.inl (.inl r)) rfl
    have hyG (r : Fin q) : (waringPairSystem p Fr x y).Gives ξ (d (y r 0)) (fun u => u (.inr r)) := by
      simpa [waringPairSystem, Frame.system, Frame.jet_zero] using
        (waringPairSystem p Fr x y).heavy (ξ := ξ) (.inr r) rfl
    have hdel : (waringPairSystem p Fr x y).Gives ξ (waringDelta p x y J) 0 := by
      simpa [waringPairSystem, Frame.system, Frame.jet_zero] using
        (waringPairSystem p Fr x y).light (ξ := ξ) (.inl (.inr J)) rfl
    have hh := ((System.Gives.sum fun r => (hxG r).smul (streamVer (p - 1) x r J)).sub
      (System.Gives.sum fun r => (hyG r).smul (streamVer (p - 1) y r J))).sub hdel
    have h0 : (∑ r : Fin q, streamVer (p - 1) x r J • d (x r 0)) -
        (∑ r : Fin q, streamVer (p - 1) y r J • d (y r 0)) - waringDelta p x y J = 0 :=
      sub_self _
    rw [h0] at hh
    convert hh using 1
    funext u
    simp [diffWaringPair]
  · have hxG (r : Fin q) : (waringPairSystem p Fr x y).Gives ξ (d (x r 0)) (fun u => u (.inl (.inl r))) := by
      simpa [waringPairSystem, Frame.system, Frame.jet_zero] using
        (waringPairSystem p Fr x y).heavy (ξ := ξ) (.inl (.inl r)) rfl
    have hyG (r : Fin q) : (waringPairSystem p Fr x y).Gives ξ (d (y r 0)) (fun u => u (.inr r)) := by
      simpa [waringPairSystem, Frame.system, Frame.jet_zero] using
        (waringPairSystem p Fr x y).heavy (ξ := ξ) (.inr r) rfl
    have hdG (k : Fin p) :
        (waringPairSystem p Fr x y).Gives ξ (act (Fr.D (repT t k)) (waringDelta p x y (eraseSlot t k)))
          (fun u => ξ (repT t k) * u (.inl (.inr (eraseSlot t k)))) := by
      simpa [waringPairSystem, Frame.system, Frame.jet_unit] using
        (waringPairSystem p Fr x y).first (ξ := ξ) (repT t k) (.inl (.inr (eraseSlot t k))) rfl
    have hh := ((System.Gives.sum fun r => (hxG r).smul (streamBp p x t r)).sub
      (System.Gives.sum fun r => (hyG r).smul (streamBp p y t r))).sub (System.Gives.sum hdG)
    rw [waring_second_identity hx hy heq t] at hh
    exact hh

/-- **Cartan-Waring Differential-Field Matching Theorem** (for every `n ≥ 2`, `p ≥ 3`, `q ≤ s_{n,p-1}`,
in particular covering the ENTIRE sharp `n = 2` range `q < s_{2,p} = p + 1`):
whenever `x` is differentially free (`hfree`) and its `(p - 1)`-Veronese vectors
`{streamVer (p - 1) x r}` are linearly independent over `K`, ANY realization `y` with
`PhiPStream p x = PhiPStream p y` satisfies:
1. `streamVer (p - 1) y t = ∑_r B t r * streamVer (p - 1) x r`, AND
2. `streamBp p y · t = ∑_r B t r * streamBp p x · r`! -/
theorem waring_cartan_match (hn : 2 ≤ n) (hp : 1 ≤ p)
    (hx : Theory.Chain Fr x) (hy : Theory.Chain Fr y)
    (hfree : (waringPairSystem p Fr x y).Free (fun r : Fin q => (.inl (.inl r) : WaringInputs n p q)))
    (hver_li : LinearIndependent K (streamVer (p - 1) x))
    (heq : ∀ t : SymSlotP n p, PhiPStream p x t = PhiPStream p y t) :
    ∃ B : Matrix (Fin q) (Fin q) K,
      (∀ t J, streamVer (p - 1) y t J = ∑ r, B t r * streamVer (p - 1) x r J) ∧
      (∀ t s, streamBp p y s t = ∑ r, B t r * streamBp p x s r) := by
  classical
  -- For every fixed `ξ ≠ 0`, `diffWaringPair` is injective on `WaringCol n p q`!
  have hinj (ξ : Fin n → K) (hξ : ξ ≠ 0) (z : WaringCol n p q → K)
      (hz : ∀ a, diffWaringPair p x y ξ a (Sum.elim z 0) = 0) : z = 0 := by
    have hz1 : (fun r => z (.inl r)) = 0 := by
      funext r
      refine Fintype.linearIndependent_iff.mp hver_li (fun r => z (.inl r)) ?_ r
      funext J
      have hJ := hz (.inl J)
      simpa [diffWaringPair, Finset.sum_apply, mul_comm] using hJ
    have hz2 : (fun J => z (.inr J)) = 0 := by
      apply symP_zero hp hξ
      funext t
      have ht := hz (.inr t)
      have hz1' : ∀ r, z (.inl r) = 0 := fun r => congrFun hz1 r
      simpa [diffWaringPair, hz1'] using ht
    funext c
    rcases c with r | J
    · exact congrFun hz1 r
    · exact congrFun hz2 J
  -- Apply `System.compare` for EVERY `ξ ≠ 0`!
  have hcol (t : Fin q) (ξ : Fin n → K) (hξ : ξ ≠ 0) :
      ∃ (b : Fin q → K) (w : SymSlotP n (p - 1) → K),
        (∀ J, streamVer (p - 1) y t J = ∑ r, b r * streamVer (p - 1) x r J) ∧
        (∀ s, streamBp p y s t = (∑ r, b r * streamBp p x s r) + symP p ξ w s) := by
    obtain ⟨z, hz⟩ := System.compare (supports_waringPair hx hy heq ξ) hfree (hinj ξ hξ) (.inr t)
    refine ⟨fun r => -z (.inl r), fun J => z (.inr J), ?_, ?_⟩
    · intro J
      have hJ := hz (.inl J)
      simp only [diffWaringPair, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, sub_zero, Pi.single_apply, reduceCtorEq, ↓reduceIte,
        Sum.inr.injEq, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, zero_sub] at hJ
      have : (∑ r, -z (.inl r) * streamVer (p - 1) x r J) =
          -(∑ r, streamVer (p - 1) x r J * z (.inl r)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [this]
      linear_combination hJ
    · intro s
      have hs := hz (.inr s)
      simp only [diffWaringPair, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, sub_zero, Pi.single_apply, reduceCtorEq, ↓reduceIte,
        Sum.inr.injEq, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, zero_sub] at hs
      have hsym0 : symP p ξ (fun _ => 0) s = 0 := by simp [symP]
      rw [hsym0, sub_zero] at hs
      have : (∑ r, -z (.inl r) * streamBp p x s r) = -(∑ r, streamBp p x s r * z (.inl r)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [this]
      linear_combination hs
  -- Notice `b` is UNIQUE (independent of `ξ`) because `streamVer (p - 1) x` is linearly independent!
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
  have hξ_ne (k : ℕ) : (fun i : Fin n => if i = i₀ then (1 : K) else if i = i₁ then (k : K) else 0) ≠ 0 := by
    intro h0; have := congrFun h0 i₀; simp at this
  have hfor_t (t : Fin q) :
      ∃ b : Fin q → K,
        (∀ J, streamVer (p - 1) y t J = ∑ r, b r * streamVer (p - 1) x r J) ∧
        (∀ s, streamBp p y s t = ∑ r, b r * streamBp p x s r) := by
    obtain ⟨b, w₀, hb, hbp₀⟩ := hcol t _ (hξ_ne 0)
    refine ⟨b, hb, ?_⟩
    let rem : SymSlotP n p → K := fun s => streamBp p y s t - ∑ r, b r * streamBp p x s r
    have hrem_in (k : ℕ) : ∃ w : SymSlotP n (p - 1) → K,
        rem = symP p (fun i => if i = i₀ then (1 : K) else if i = i₁ then (k : K) else 0) w := by
      obtain ⟨b', w, hb', hbp'⟩ := hcol t _ (hξ_ne k)
      have hbb' : b' = b := by
        have h0 : ∑ r : Fin q, (b' r - b r) • streamVer (p - 1) x r = 0 := by
          funext J
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
            ← hb' J, ← hb J, sub_self, Pi.zero_apply]
        funext r
        exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hver_li _ h0 r)
      subst hbb'
      exact ⟨w, funext fun s => by simp [rem, hbp' s]⟩
    let wt {d : ℕ} (s : SymSlotP n d) : K :=
      ∏ i : Fin n, ((Nat.factorial (Multiset.count i s.val) : ℕ) : K)
    have hwt_ne {d : ℕ} (s : SymSlotP n d) : wt s ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsym_eval (ξ' v : Fin n → K) (w : SymSlotP n (p - 1) → K) :
        (∑ s : SymSlotP n p, (wt s)⁻¹ * (∏ m : Fin p, v (repT s m)) * symP p ξ' w s) =
          (∑ i : Fin n, ξ' i * v i) *
            ∑ J : SymSlotP n (p - 1), (wt J)⁻¹ * (∏ m : Fin (p - 1), v (repT J m)) * w J := by
      have hwt_step (s : SymSlotP n p) (k : Fin p) :
          wt s = ((Multiset.count (repT s k) s.val : ℕ) : K) * wt (eraseSlot s k) := by
        unfold wt
        have hm := repT_mem s k
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (repT s k)),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (repT s k))]
        have hother : (∏ i ∈ Finset.univ.erase (repT s k),
            ((Nat.factorial (Multiset.count i s.val) : ℕ) : K)) =
            ∏ i ∈ Finset.univ.erase (repT s k),
            ((Nat.factorial (Multiset.count i (eraseSlot s k).val) : ℕ) : K) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ repT s k := (Finset.mem_erase.mp hi).1
          simp [eraseSlot, Multiset.count_erase_of_ne hne]
        rw [hother, ← mul_assoc]
        congr 1
        have hpos : 0 < Multiset.count (repT s k) s.val := Multiset.count_pos.mpr hm
        have hcnt : Multiset.count (repT s k) (eraseSlot s k).val =
            Multiset.count (repT s k) s.val - 1 := by
          simp [eraseSlot, Multiset.count_erase_self]
        rw [hcnt, ← Nat.cast_mul, Nat.mul_factorial_pred hpos.ne']
      unfold symP
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hterm (s : SymSlotP n p) (k : Fin p) :
          (wt s)⁻¹ * (∏ m : Fin p, v (repT s m)) * (ξ' (repT s k) * w (eraseSlot s k)) =
            ((Multiset.count (repT s k) s.val : ℕ) : K)⁻¹ *
              (ξ' (repT s k) * v (repT s k)) *
              ((wt (eraseSlot s k))⁻¹ * (∏ m : Fin (p - 1), v (repT (eraseSlot s k) m)) *
                w (eraseSlot s k)) := by
        rw [hwt_step s k, mul_inv]
        have hprod : (∏ m : Fin p, v (repT s m)) =
            v (repT s k) * ∏ m : Fin (p - 1), v (repT (eraseSlot s k) m) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          congr 1
          rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod]
          change (Multiset.map (v ∘ repT s) (Finset.univ.erase k).val).prod =
            (Multiset.map (v ∘ repT (eraseSlot s k)) (Finset.univ : Finset (Fin (p - 1))).val).prod
          rw [← Multiset.map_map v (repT s), ← Multiset.map_map v (repT (eraseSlot s k)),
            ← eraseSlot_val_eq_map, multiset_map_univ_eq]
        rw [hprod]
        ring
      have hgroup :
          (∑ s : SymSlotP n p, ∑ k : Fin p,
            ((Multiset.count (repT s k) s.val : ℕ) : K)⁻¹ * (ξ' (repT s k) * v (repT s k)) *
              ((wt (eraseSlot s k))⁻¹ * (∏ m : Fin (p - 1), v (repT (eraseSlot s k) m)) *
                w (eraseSlot s k))) =
          ∑ i : Fin n, ∑ J : SymSlotP n (p - 1),
            (ξ' i * v i) * ((wt J)⁻¹ * (∏ m : Fin (p - 1), v (repT J m)) * w J) := by
        rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (SymSlotP n p × Fin p)))
          (t := (Finset.univ : Finset (Fin n × SymSlotP n (p - 1))))
          (g := fun sk => (repT sk.1 sk.2, eraseSlot sk.1 sk.2))
          (fun _ _ => Finset.mem_univ _)
          (fun sk => ((Multiset.count (repT sk.1 sk.2) sk.1.val : ℕ) : K)⁻¹ *
            (ξ' (repT sk.1 sk.2) * v (repT sk.1 sk.2)) *
            ((wt (eraseSlot sk.1 sk.2))⁻¹ * (∏ m : Fin (p - 1), v (repT (eraseSlot sk.1 sk.2) m)) *
              w (eraseSlot sk.1 sk.2)))
        rw [← hfib]
        refine Finset.sum_congr rfl fun ⟨i, J⟩ _ => ?_
        have hfilt : (Finset.univ.filter fun sk : SymSlotP n p × Fin p =>
            (repT sk.1 sk.2, eraseSlot sk.1 sk.2) = (i, J)).card =
            Multiset.count i (consSlot hp i J).val := by
          have hbij : (Finset.univ.filter fun sk : SymSlotP n p × Fin p =>
              (repT sk.1 sk.2, eraseSlot sk.1 sk.2) = (i, J)).card =
              (Finset.univ.filter fun k : Fin p => repT (consSlot hp i J) k = i).card := by
            refine Finset.card_bij (fun sk _ => sk.2)
              (fun sk hsk => by
                have he := (Finset.mem_filter.mp hsk).2
                have hi : repT sk.1 sk.2 = i := congrArg Prod.fst he
                have hJ : eraseSlot sk.1 sk.2 = J := congrArg Prod.snd he
                have hs : sk.1 = consSlot hp i J := by
                  apply Subtype.ext
                  have h1 := Multiset.cons_erase (repT_mem sk.1 sk.2)
                  rw [hi] at h1
                  have h2 : sk.1.val.erase i = J.val := by rw [← hi]; exact congrArg Subtype.val hJ
                  rw [← h1, h2]; rfl
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs ▸ hi⟩)
              (fun sk₁ hsk₁ sk₂ hsk₂ hk => by
                have hs_eq (sk : SymSlotP n p × Fin p)
                    (hsk : sk ∈ Finset.univ.filter fun sk : SymSlotP n p × Fin p =>
                      (repT sk.1 sk.2, eraseSlot sk.1 sk.2) = (i, J)) : sk.1 = consSlot hp i J := by
                  have he := (Finset.mem_filter.mp hsk).2
                  have hi : repT sk.1 sk.2 = i := congrArg Prod.fst he
                  have hJ : eraseSlot sk.1 sk.2 = J := congrArg Prod.snd he
                  apply Subtype.ext
                  have h1 := Multiset.cons_erase (repT_mem sk.1 sk.2)
                  rw [hi] at h1
                  have h2 : sk.1.val.erase i = J.val := by rw [← hi]; exact congrArg Subtype.val hJ
                  rw [← h1, h2]; rfl
                exact Prod.ext ((hs_eq sk₁ hsk₁).trans (hs_eq sk₂ hsk₂).symm) hk)
              (fun k hk => ⟨(consSlot hp i J, k), by
                have hki : repT (consSlot hp i J) k = i := (Finset.mem_filter.mp hk).2
                have hJ : eraseSlot (consSlot hp i J) k = J := by
                  apply Subtype.ext
                  change (consSlot hp i J).val.erase (repT (consSlot hp i J) k) = J.val
                  rw [hki]; simp [consSlot]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext hki hJ⟩, rfl⟩)
          rw [hbij]
          have hval : (consSlot hp i J).val =
              Multiset.ofList (List.ofFn (repT (consSlot hp i J))) :=
            (congrArg Subtype.val (symOfTuple_repT (consSlot hp i J))).symm
          rw [hval, Multiset.coe_count, List.count_ofFn]
        have hconst : ∀ sk ∈ Finset.univ.filter (fun sk : SymSlotP n p × Fin p =>
            (repT sk.1 sk.2, eraseSlot sk.1 sk.2) = (i, J)),
            ((Multiset.count (repT sk.1 sk.2) sk.1.val : ℕ) : K)⁻¹ *
              (ξ' (repT sk.1 sk.2) * v (repT sk.1 sk.2)) *
              ((wt (eraseSlot sk.1 sk.2))⁻¹ * (∏ m : Fin (p - 1), v (repT (eraseSlot sk.1 sk.2) m)) *
                w (eraseSlot sk.1 sk.2)) =
            ((Multiset.count i (consSlot hp i J).val : ℕ) : K)⁻¹ *
              ((ξ' i * v i) * ((wt J)⁻¹ * (∏ m : Fin (p - 1), v (repT J m)) * w J)) := by
          intro sk hsk
          have he := (Finset.mem_filter.mp hsk).2
          have hi : repT sk.1 sk.2 = i := congrArg Prod.fst he
          have hJ : eraseSlot sk.1 sk.2 = J := congrArg Prod.snd he
          have hs : sk.1 = consSlot hp i J := by
            apply Subtype.ext
            have h1 := Multiset.cons_erase (repT_mem sk.1 sk.2)
            rw [hi] at h1
            have h2 : sk.1.val.erase i = J.val := by rw [← hi]; exact congrArg Subtype.val hJ
            rw [← h1, h2]; rfl
          rw [hi, hJ, hs, mul_assoc]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfilt, nsmul_eq_mul, ← mul_assoc]
        have hpos : (0 : ℕ) < Multiset.count i (consSlot hp i J).val := by simp [consSlot]
        rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne'), one_mul]
      calc (∑ s : SymSlotP n p, (wt s)⁻¹ * (∏ m : Fin p, v (repT s m)) *
              ∑ k : Fin p, ξ' (repT s k) * w (eraseSlot s k))
          = ∑ s : SymSlotP n p, ∑ k : Fin p,
              ((Multiset.count (repT s k) s.val : ℕ) : K)⁻¹ * (ξ' (repT s k) * v (repT s k)) *
                ((wt (eraseSlot s k))⁻¹ * (∏ m : Fin (p - 1), v (repT (eraseSlot s k) m)) *
                  w (eraseSlot s k)) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => hterm s k
        _ = ∑ i : Fin n, ∑ J : SymSlotP n (p - 1),
              (ξ' i * v i) * ((wt J)⁻¹ * (∏ m : Fin (p - 1), v (repT J m)) * w J) := hgroup
        _ = (∑ i : Fin n, ξ' i * v i) *
              ∑ J : SymSlotP n (p - 1), (wt J)⁻¹ * (∏ m : Fin (p - 1), v (repT J m)) * w J := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
    let P_rem : MvPolynomial (Fin n) K :=
      ∑ s : SymSlotP n p, MvPolynomial.C ((wt s)⁻¹ * rem s) * ∏ m : Fin p, MvPolynomial.X (repT s m)
    have hPrem_eval (v : Fin n → K) :
        MvPolynomial.eval v P_rem =
          ∑ s : SymSlotP n p, (wt s)⁻¹ * (∏ m : Fin p, v (repT s m)) * rem s := by
      simp only [P_rem, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
      refine Finset.sum_congr rfl fun s _ => by ring
    have hPrem_zero_on (v : Fin n → K) (hv1 : v i₁ ≠ 0) : MvPolynomial.eval v P_rem = 0 := by
      let Q : Polynomial K :=
        MvPolynomial.aeval (fun i : Fin n => if i = i₀ then Polynomial.X else Polynomial.C (v i)) P_rem
      have hQeval (t : K) : Q.eval t = MvPolynomial.eval (Function.update v i₀ t) P_rem := by
        change (Polynomial.evalRingHom t) Q = _
        simp only [Q, P_rem, map_sum, map_mul, map_prod, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.eval_C, MvPolynomial.eval_X, Polynomial.coe_evalRingHom,
          Polynomial.algebraMap_eq, Polynomial.eval_C]
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun m _ => ?_
        by_cases hm : repT s m = i₀
        · simp [hm, Function.update]
        · simp [hm, Function.update]
      have hQ_roots (k : ℕ) : Q.eval (-(k : K) * v i₁) = 0 := by
        rw [hQeval, hPrem_eval]
        obtain ⟨w, hw⟩ := hrem_in k
        rw [hw, hsym_eval]
        have hdot : (∑ i : Fin n,
            (if i = i₀ then (1 : K) else if i = i₁ then (k : K) else 0) *
              Function.update v i₀ (-(k : K) * v i₁) i) = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hi₀₁, Finset.mem_univ i₁⟩)]
          have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁,
              (if i = i₀ then (1 : K) else if i = i₁ then (k : K) else 0) *
                Function.update v i₀ (-(k : K) * v i₁) i = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have h1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
            have h0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
            simp [h0, h1]
          rw [hrest, add_zero]
          simp [Ne.symm hi₀₁]
        rw [hdot, zero_mul]
      have hQ0 : Q = 0 := by
        by_contra hQne
        let roots_fin : Finset K := (Finset.range (Q.natDegree + 1)).image fun k : ℕ => -(k : K) * v i₁
        have hsub : roots_fin ⊆ Q.roots.toFinset := by
          intro r hr
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne]
          rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
          exact hQ_roots k
        have hinj_r : Set.InjOn (fun k : ℕ => -(k : K) * v i₁) (Finset.range (Q.natDegree + 1) : Set ℕ) := by
          intro k₁ _ k₂ _ heq'
          have hneg : -(k₁ : K) = -(k₂ : K) := mul_right_cancel₀ hv1 heq'
          exact Nat.cast_injective (neg_inj.mp hneg)
        have hcard1 : roots_fin.card = Q.natDegree + 1 := by
          rw [Finset.card_image_of_injOn hinj_r, Finset.card_range]
        have hcard2 : Q.roots.toFinset.card ≤ Q.natDegree :=
          (Multiset.toFinset_card_le Q.roots).trans (Polynomial.card_roots' Q)
        have hle := Finset.card_le_card hsub
        omega
      have hv_upd : Function.update v i₀ (v i₀) = v := Function.update_eq_self i₀ v
      rw [← hv_upd, ← hQeval, hQ0, Polynomial.eval_zero]
    have hXP0 : (MvPolynomial.X i₁ : MvPolynomial (Fin n) K) * P_rem = 0 := by
      have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
      apply MvPolynomial.funext
      intro v
      rw [map_mul, MvPolynomial.eval_X, map_zero]
      by_cases hv1 : v i₁ = 0
      · rw [hv1, zero_mul]
      · rw [hPrem_zero_on v hv1, mul_zero]
    have hPrem0 : P_rem = 0 :=
      (mul_eq_zero.mp hXP0).resolve_left (MvPolynomial.X_ne_zero i₁)
    intro s
    have hrem_s : rem s = 0 := by
      have hprodK (s' : SymSlotP n p) :
          (∏ m : Fin p, (MvPolynomial.X (repT s' m) : MvPolynomial (Fin n) K)) =
            MvPolynomial.monomial (slotFinsupp s') 1 := by
        have hmon : (∏ m : Fin p, (MvPolynomial.X (repT s' m) : MvPolynomial (Fin n) K)) =
            MvPolynomial.monomial (∑ m : Fin p, Finsupp.single (repT s' m) 1) 1 := by
          induction (Finset.univ : Finset (Fin p)) using Finset.cons_induction with
          | empty => simp [MvPolynomial.monomial_zero']
          | cons a t ha ih =>
            rw [Finset.prod_cons, Finset.sum_cons, ih, MvPolynomial.X,
              MvPolynomial.monomial_mul_monomial, one_mul]
        rw [hmon]
        refine congrArg (fun d => MvPolynomial.monomial d (1 : K)) ?_
        ext i
        rw [slotFinsupp_apply]
        have hsum_apply : (∑ m : Fin p, Finsupp.single (repT s' m) (1 : ℕ)) i =
            ∑ m : Fin p, Finsupp.single (repT s' m) (1 : ℕ) i := by
          induction (Finset.univ : Finset (Fin p)) using Finset.cons_induction with
          | empty => simp
          | cons a t ha ih => simp
        rw [hsum_apply]
        have ht : s'.val = Multiset.ofList (List.ofFn (repT s')) :=
          (congrArg Subtype.val (symOfTuple_repT s')).symm
        rw [ht, Multiset.coe_count, List.count_ofFn]
        simp only [Finsupp.single_apply, Finset.sum_boole, Nat.cast_id]
        congr 1; ext m; simp [eq_comm]
      have hc := congrArg (fun P : MvPolynomial (Fin n) K => P.coeff (slotFinsupp s)) hPrem0
      simp only [P_rem, AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum, hprodK,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, zero_apply] at hc
      rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _)] at hc
      · simp only [↓reduceIte] at hc
        exact (mul_eq_zero.mp hc).resolve_left (inv_ne_zero (hwt_ne s))
      · intro s' _ hs'
        exact ite_eq_right fun heq' => hs' (slotFinsupp_injective heq'.symm)
    exact sub_eq_zero.mp hrem_s
  choose B hB1 hB2 using hfor_t
  exact ⟨Matrix.of B, hB1, hB2⟩

/-- Differentiating `hB1` and comparing with `hB2` forces the horizontal gradient `i ↦ Fr.D i (B t r)`
to satisfy the exact linearized Waring equation `∑ r, symP p (Fr.D · (B t r)) (streamVer (p - 1) x r) = 0`! -/
theorem waring_cartan_sym_deriv_zero (hx : Theory.Chain Fr x) (hy : Theory.Chain Fr y)
    (B : Matrix (Fin q) (Fin q) K)
    (hB1 : ∀ t J, streamVer (p - 1) y t J = ∑ r, B t r * streamVer (p - 1) x r J)
    (hB2 : ∀ t s, streamBp p y s t = ∑ r, B t r * streamBp p x s r) :
    ∀ (t : Fin q) (s : SymSlotP n p),
      ∑ r : Fin q, symP p (fun i => Fr.D i (B t r)) (streamVer (p - 1) x r) s = 0 := by
  have hD_sum (z : Theory.Stream n q K) (hz : Theory.Chain Fr z) (r : Fin q) (s : SymSlotP n p) :
      (∑ k : Fin p, Fr.D (repT s k) (streamVer (p - 1) z r (eraseSlot s k))) = streamBp p z s r := by
    unfold streamBp
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← prod_erase_eq_streamVer, derivation_finset_prod]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    change Fr.D (repT s k) (z r (unitMI (repT s m))) = z r (unitMI (repT s k) + unitMI (repT s m))
    rw [hz, add_comm]
  intro t s
  have h1 : (∑ k : Fin p, Fr.D (repT s k) (streamVer (p - 1) y t (eraseSlot s k))) =
      ∑ r : Fin q, B t r * streamBp p x s r := by
    rw [hD_sum y hy t s, hB2 t s]
  have h2 : (∑ k : Fin p, Fr.D (repT s k) (streamVer (p - 1) y t (eraseSlot s k))) =
      (∑ r : Fin q, symP p (fun i => Fr.D i (B t r)) (streamVer (p - 1) x r) s) +
      (∑ r : Fin q, B t r * streamBp p x s r) := by
    have hstep (k : Fin p) :
        Fr.D (repT s k) (streamVer (p - 1) y t (eraseSlot s k)) =
          (∑ r : Fin q, Fr.D (repT s k) (B t r) * streamVer (p - 1) x r (eraseSlot s k)) +
          (∑ r : Fin q, B t r * Fr.D (repT s k) (streamVer (p - 1) x r (eraseSlot s k))) := by
      rw [hB1 t (eraseSlot s k), map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    simp_rw [hstep]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum, hD_sum x hx r s]
  rw [h2] at h1
  exact add_right_cancel (h1.trans (zero_add _).symm)

/-- **Cartan-Waring Constancy Theorem**:
whenever the `q * n` tangent symmetric `p`-tensors `(r, i) ↦ symP p (Pi.single i 1) (streamVer (p - 1) x r)`
are linearly independent in `SymSlotP n p → K` (the sharp pointwise infinitesimal rigidity locus
`q * n ≤ symDim n p`), the transition matrix `B` from `waring_cartan_match` is **HORIZONTALLY CONSTANT**:
`∀ i t r, Fr.D i (B t r) = 0`! -/
theorem waring_cartan_constant (hx : Theory.Chain Fr x) (hy : Theory.Chain Fr y)
    (htan_li : LinearIndependent K
      (fun ri : Fin q × Fin n => symP p (Pi.single ri.2 1) (streamVer (p - 1) x ri.1)))
    (B : Matrix (Fin q) (Fin q) K)
    (hB1 : ∀ t J, streamVer (p - 1) y t J = ∑ r, B t r * streamVer (p - 1) x r J)
    (hB2 : ∀ t s, streamBp p y s t = ∑ r, B t r * streamBp p x s r) :
    ∀ (i : Fin n) (t r : Fin q), Fr.D i (B t r) = 0 := by
  intro i t r
  have hsym := waring_cartan_sym_deriv_zero hx hy B hB1 hB2 t
  have hdep : ∑ ri : Fin q × Fin n,
      (Fr.D ri.2 (B t ri.1)) • symP p (Pi.single ri.2 1) (streamVer (p - 1) x ri.1) = 0 := by
    funext s
    rw [Finset.sum_apply, Pi.zero_apply, Fintype.sum_prod_type]
    have hrew (r' : Fin q) :
        (∑ i' : Fin n, ((Fr.D i' (B t r')) • symP p (Pi.single i' 1) (streamVer (p - 1) x r')) s) =
          symP p (fun i' => Fr.D i' (B t r')) (streamVer (p - 1) x r') s := by
      simp only [Pi.smul_apply, smul_eq_mul, symP, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single_of_mem (repT s k) (Finset.mem_univ _)]
      · simp
      · intro i' _ hi'; simp [Ne.symm hi']
    simp_rw [hrew]
    exact hsym s
  exact Fintype.linearIndependent_iff.mp htan_li _ hdep (r, i)

end DifferentialCartanRigidity

end HigherOrderPDE.Waring
end
