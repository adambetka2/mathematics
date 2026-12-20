module

public import higher_order_pde.waring.rigidity
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

/-!
# Smooth Local Nonlinear & Infinitesimal Waring Rigidity Beyond `q ≤ n`

Extends `waring_nonlinear_rigid_of_indep`, `waring_infinitesimal_rigid_of_indep`, and
`waring_rigid_generic` (which required `q ≤ n`, i.e. linearly independent component gradients)
into the **super-dimensional subcritical regime** `q > n`:

For EVERY `n ≥ 2`, EVERY `p ≥ 3`, and EVERY `q` with `2 * q ≤ p + 1` (for instance `(2, 5, 3)`,
`(2, 7, 4)`, `(3, 7, 4)`, and in general the **exact sharp** `n = 2` infinitesimal rigidity range
`q * n ≤ symDim n p = p + 1`!), we prove:
1. **Algebraic Identifiability beyond `q ≤ n`** (`pointwise_signed_perm_of_pairwiseNonProp`):
   whenever `{u_a}_{a < q}` in `ℝ^n` are pairwise non-proportional and `2 * q ≤ p + 1`,
   `∑_a (u_a · ξ)^p = ∑_b (v_b · ξ)^p` forces `v_b = ε_b • u_{σ(b)}` with `ε_b^p = 1`
   (proved directly via Lagrange interpolation polynomials in `Polynomial ℝ`, no matrix determinants).
2. **Infinitesimal Vanishing beyond `q ≤ n`** (`pointwise_grad_zero_of_pairwiseNonProp`):
   whenever `{u_a}_{a < q}` are pairwise non-proportional and `2 * q ≤ p + 1`,
   `∑_a (v_a · ξ)(u_a · ξ)^{p-1} = 0` forces `v_a = 0` for all `a`
   (proved directly via Hermite double-root interpolation polynomials in `Polynomial ℝ`).
3. **Smooth Local Nonlinear & Infinitesimal Rigidity** (`waring_nonlinear_rigid_of_pairwiseNonProp`,
   `waring_infinitesimal_rigid_of_pairwiseNonProp`, `waring_rigid_beyond_generic`):
   for every `n ≥ 2`, `p ≥ 3`, `2 * q ≤ p + 1`, and `x₀ : ℝ^n`, there is a strong Whitney
   open-dense set `U ⊆ C^∞(ℝ^n, ℝ^q)` on which EVERY `X ∈ U` is BOTH nonlinearly rigid
   (`WaringRigidAt p X x₀`) AND infinitesimally rigid (`WaringInfinitesimalRigidAt p X x₀`).
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set Metric Matrix Module
open Gromov Gromov.Targets Gromov.Jets Gromov.Universal
open HigherOrderPDE HigherOrderPDE.Engine

namespace HigherOrderPDE.Waring

section PairwiseNonProp

variable {n q : ℕ}

/-- A family of covectors `u : ι → Fin n → ℝ` is pairwise non-proportional if every member is
nonzero and no two distinct members are scalar multiples of each other. -/
def PairwiseNonProp {ι : Type*} (u : ι → Fin n → ℝ) : Prop :=
  (∀ a, u a ≠ 0) ∧ ∀ a b, a ≠ b → ∀ c : ℝ, u a ≠ c • u b

lemma nonProp_iff_exists_det2_ne_zero (v w : Fin n → ℝ) :
    (v ≠ 0 ∧ w ≠ 0 ∧ ∀ c : ℝ, v ≠ c • w) ↔ ∃ i j : Fin n, v i * w j - v j * w i ≠ 0 := by
  constructor
  · rintro ⟨_, hw, hnp⟩
    by_contra hall
    push Not at hall
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
    apply hnp (v j / w j)
    funext i
    have hij := hall i j
    have hmul : v i * w j = v j * w i := sub_eq_zero.mp hij
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, ← hmul, mul_div_cancel_right₀ _ hj]
  · rintro ⟨i, j, hne⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hv; rw [hv] at hne; simp at hne
    · intro hw; rw [hw] at hne; simp at hne
    · intro c hcw
      apply hne
      rw [hcw]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring

lemma isOpen_pairwiseNonProp : IsOpen {u : Fin q → Fin n → ℝ | PairwiseNonProp u} := by
  have heq : {u : Fin q → Fin n → ℝ | PairwiseNonProp u} =
      (⋂ a : Fin q, {u : Fin q → Fin n → ℝ | u a ≠ 0}) ∩
      ⋂ a : Fin q, ⋂ b : Fin q,
        if a = b then Set.univ
        else ⋃ i : Fin n, ⋃ j : Fin n, {u : Fin q → Fin n → ℝ | u a i * u b j - u a j * u b i ≠ 0} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, PairwiseNonProp]
    constructor
    · rintro ⟨h0, hnp⟩
      refine ⟨h0, fun a b => ?_⟩
      split_ifs with hab
      · trivial
      · obtain ⟨i, j, hij⟩ := (nonProp_iff_exists_det2_ne_zero (u a) (u b)).mp
          ⟨h0 a, h0 b, hnp a b hab⟩
        exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hij⟩⟩
    · rintro ⟨h0, hdet⟩
      refine ⟨h0, fun a b hab => ?_⟩
      have h := hdet a b
      rw [ite_eq_right (fun e => hab e)] at h
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      obtain ⟨j, hij⟩ := Set.mem_iUnion.mp hi
      exact ((nonProp_iff_exists_det2_ne_zero (u a) (u b)).mpr ⟨i, j, hij⟩).2.2
  rw [heq]
  refine IsOpen.inter (isOpen_iInter_of_finite fun a => isOpen_ne.preimage (continuous_apply a)) ?_
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
  split_ifs
  · exact isOpen_univ
  · refine isOpen_iUnion fun i => isOpen_iUnion fun j => isOpen_ne.preimage ?_
    have hcont (r : Fin q) (k : Fin n) : Continuous (fun u : Fin q → Fin n → ℝ => u r k) :=
      (continuous_apply k).comp (continuous_apply r)
    exact ((hcont a i).mul (hcont b j)).sub ((hcont a j).mul (hcont b i))

private lemma coeff_finset_sum {ι : Type*} (S : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ S, f i).coeff k = ∑ i ∈ S, (f i).coeff k := by
  change (Polynomial.lcoeff ℝ k) (∑ i ∈ S, f i) = ∑ i ∈ S, (Polynomial.lcoeff ℝ k) (f i)
  exact map_sum (Polynomial.lcoeff ℝ k) f S

/-- Finite hyperplane avoidance over `ℝ`: given any finite set of nonzero vectors in `ℝ^n`,
there exists `x ∈ ℝ^n` having nonzero dot product with every vector in the set. -/
lemma exists_dot_ne_zero (S : Finset (Fin n → ℝ)) (hS : ∀ u ∈ S, u ≠ 0) :
    ∃ x : Fin n → ℝ, ∀ u ∈ S, ∑ i : Fin n, u i * x i ≠ 0 := by
  classical
  let poly (u : Fin n → ℝ) : Polynomial ℝ :=
    ∑ i : Fin n, Polynomial.C (u i) * Polynomial.X ^ i.val
  have hpoly_ne (u : Fin n → ℝ) (hu : u ≠ 0) : poly u ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
    intro h0
    have hc := congrArg (fun P : Polynomial ℝ => P.coeff i₀.val) h0
    simp only [poly, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _)] at hc
    · simp only [↓reduceIte, mul_one] at hc
      exact hi₀ hc
    · intro i _ hi
      have hne : i₀.val ≠ i.val := fun e => hi (Fin.ext e.symm)
      simp [hne]
  let bad : Finset ℝ := S.biUnion fun u => (poly u).roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨fun i => t ^ i.val, fun u hu => ?_⟩
  have hnotroot : t ∉ (poly u).roots.toFinset := fun hmem =>
    ht (Finset.mem_biUnion.mpr ⟨u, hu, hmem⟩)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (hpoly_ne u (hS u hu))] at hnotroot
  have heval : (poly u).eval t = ∑ i : Fin n, u i * t ^ i.val := by
    change (Polynomial.evalRingHom t) (poly u) = _
    simp [poly]
  rwa [← heval]

/-- Given a finite pairwise non-proportional family `u : ι → Fin n → ℝ`, there exist `v₀, w₀ ∈ ℝ^n`
such that `u_a · v₀ ≠ 0` for all `a` and the ratios `(u_a · w₀) / (u_a · v₀)` are pairwise distinct. -/
lemma exists_separating_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → Fin n → ℝ) (hu : PairwiseNonProp u) :
    ∃ v₀ w₀ : Fin n → ℝ,
      (∀ a : ι, ∑ i : Fin n, u a i * v₀ i ≠ 0) ∧
      Function.Injective (fun a : ι => (∑ i : Fin n, u a i * w₀ i) / (∑ i : Fin n, u a i * v₀ i)) := by
  classical
  let S₁ : Finset (Fin n → ℝ) := Finset.univ.image u
  have hS₁ : ∀ z ∈ S₁, z ≠ 0 := by
    intro z hz
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
    exact hu.1 a
  obtain ⟨v₀, hv₀⟩ := exists_dot_ne_zero S₁ hS₁
  have hd (a : ι) : ∑ i : Fin n, u a i * v₀ i ≠ 0 :=
    hv₀ (u a) (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  let d (a : ι) : ℝ := ∑ i : Fin n, u a i * v₀ i
  let pairs := (Finset.univ : Finset (ι × ι)).filter fun ab => ab.1 ≠ ab.2
  let S₂ : Finset (Fin n → ℝ) := pairs.image fun ab => d ab.2 • u ab.1 - d ab.1 • u ab.2
  have hS₂ : ∀ z ∈ S₂, z ≠ 0 := by
    intro z hz
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
    have hne : a ≠ b := (Finset.mem_filter.mp hab).2
    intro h0
    have heq : d b • u a = d a • u b := sub_eq_zero.mp h0
    apply hu.2 a b hne (d a / d b)
    have := congrArg (fun x => (d b)⁻¹ • x) heq
    rw [smul_smul, smul_smul, inv_mul_cancel₀ (hd b), one_smul] at this
    rw [this, div_eq_inv_mul]
  obtain ⟨w₀, hw₀⟩ := exists_dot_ne_zero S₂ hS₂
  refine ⟨v₀, w₀, hd, fun a b hab => ?_⟩
  by_contra hne
  have hmem : d b • u a - d a • u b ∈ S₂ :=
    Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
  apply hw₀ _ hmem
  have hcross : (∑ i : Fin n, u a i * w₀ i) * d b = (∑ i : Fin n, u b i * w₀ i) * d a := by
    have := (div_eq_div_iff (hd a) (hd b)).mp hab
    exact this
  have hlin : ∑ i : Fin n, (d b • u a - d a • u b) i * w₀ i =
      d b * (∑ i : Fin n, u a i * w₀ i) - d a * (∑ i : Fin n, u b i * w₀ i) := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
  rw [hlin]
  linarith

end PairwiseNonProp

section PolynomialInterpolation

/-- Coefficient of `X^k` in `(1 + X * C r)^m` is `C(m, k) * r^k` for EVERY `k : ℕ`. -/
lemma coeff_one_add_X_mul_C_pow (m k : ℕ) (r : ℝ) :
    ((1 + Polynomial.X * Polynomial.C r) ^ m).coeff k = (Nat.choose m k : ℝ) * r ^ k := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, coeff_finset_sum]
  by_cases hkm : k ≤ m
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
    · rw [mul_pow, ← Polynomial.C_pow, mul_assoc, ← Polynomial.C_eq_natCast, ← map_mul,
        mul_comm (Polynomial.X ^ k), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [mul_comm]
    · intro j _ hjk
      rw [mul_pow, ← Polynomial.C_pow, mul_assoc, ← Polynomial.C_eq_natCast, ← map_mul,
        mul_comm (Polynomial.X ^ j), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [Ne.symm hjk]
  · have hch : Nat.choose m k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hch, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjm : j < m + 1 := Finset.mem_range.mp hj
    have hjk : k ≠ j := by omega
    rw [mul_pow, ← Polynomial.C_pow, mul_assoc, ← Polynomial.C_eq_natCast, ← map_mul,
      mul_comm (Polynomial.X ^ j), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [hjk]

/-- Degree bound for a finite product of linear factors `∏ j ∈ S, (X - C (r j))`. -/
lemma natDegree_prod_X_sub_C_le {ι : Type*} (S : Finset ι) (r : ι → ℝ) :
    (∏ j ∈ S, (Polynomial.X - Polynomial.C (r j))).natDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : (Polynomial.X - Polynomial.C (r a)).natDegree = 1 := Polynomial.natDegree_X_sub_C (r a)
    omega

/-- **Lagrange vanishing**: if `∑_{j ∈ S} c_j * (1 + r_j * t)^p = 0` for all `t : ℝ`, where `r` is
injective on `S` and `S.card ≤ p + 1`, then `c_j = 0` for every `j ∈ S`. -/
lemma coeff_zero_of_sum_one_add_pow_eq_zero {ι : Type*} (S : Finset ι) (p : ℕ)
    (c r : ι → ℝ) (hcard : S.card ≤ p + 1) (hinj : Set.InjOn r (S : Set ι))
    (hsum : ∀ t : ℝ, ∑ j ∈ S, c j * (1 + t * r j) ^ p = 0) :
    ∀ j ∈ S, c j = 0 := by
  classical
  let P : Polynomial ℝ := ∑ j ∈ S, Polynomial.C (c j) * (1 + Polynomial.X * Polynomial.C (r j)) ^ p
  have hP0 : P = 0 := by
    apply poly_eq_of_eval_eq
    intro t
    change (Polynomial.evalRingHom t) P = (Polynomial.evalRingHom t) 0
    simp only [P, map_sum, map_mul, map_pow, map_add, map_one, map_zero,
      Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
    exact hsum t
  have hpow0 (k : ℕ) (hk : k ≤ p) : ∑ j ∈ S, c j * (r j) ^ k = 0 := by
    have hc := congrArg (fun Q : Polynomial ℝ => Q.coeff k) hP0
    simp only [P, coeff_finset_sum, Polynomial.coeff_C_mul,
      coeff_one_add_X_mul_C_pow, Polynomial.coeff_zero] at hc
    have hfac : (∑ j ∈ S, c j * ((Nat.choose p k : ℝ) * (r j) ^ k)) =
        (Nat.choose p k : ℝ) * ∑ j ∈ S, c j * (r j) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfac] at hc
    have hch : (Nat.choose p k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
    exact (mul_eq_zero.mp hc).resolve_left hch
  have hpoly0 (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ p) :
      ∑ j ∈ S, c j * Q.eval (r j) = 0 := by
    have hQeq : Q = ∑ k ∈ Finset.range (p + 1), Polynomial.C (Q.coeff k) * Polynomial.X ^ k := by
      ext m
      simp only [coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hm : m < p + 1
      · rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr hm)]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
      · rw [Finset.sum_eq_zero]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · intro k hk
          have hklt : k < p + 1 := Finset.mem_range.mp hk
          have hne : m ≠ k := by omega
          simp [hne]
    have heval (j : ι) : Q.eval (r j) = ∑ k ∈ Finset.range (p + 1), Q.coeff k * (r j) ^ k := by
      conv_lhs => rw [hQeq]
      change (Polynomial.evalRingHom (r j)) _ = _
      simp
    simp_rw [heval, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_le : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hrew : (∑ j ∈ S, c j * (Q.coeff k * (r j) ^ k)) =
        Q.coeff k * ∑ j ∈ S, c j * (r j) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, hpow0 k hk_le, mul_zero]
  intro j₀ hj₀
  let Q : Polynomial ℝ := ∏ j ∈ S.erase j₀, (Polynomial.X - Polynomial.C (r j))
  have hQdeg : Q.natDegree ≤ p := by
    have h1 := natDegree_prod_X_sub_C_le (S.erase j₀) r
    have h2 : (S.erase j₀).card = S.card - 1 := Finset.card_erase_of_mem hj₀
    dsimp only [Q]
    omega
  have h0 := hpoly0 Q hQdeg
  rw [Finset.sum_eq_single_of_mem j₀ hj₀] at h0
  · have hQne : Q.eval (r j₀) ≠ 0 := by
      change (Polynomial.evalRingHom (r j₀)) Q ≠ 0
      simp only [Q, map_prod, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X,
        Polynomial.eval_C]
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      have hjS : j ∈ S := Finset.mem_of_mem_erase hj
      exact sub_ne_zero.mpr fun e => hne (hinj hjS hj₀ e.symm)
    exact (mul_eq_zero.mp h0).resolve_right hQne
  · intro j hj hjj₀
    have hQ0 : Q.eval (r j) = 0 := by
      change (Polynomial.evalRingHom (r j)) Q = 0
      simp only [Q, map_prod, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X,
        Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjj₀, hj⟩) (sub_self _)
    rw [hQ0, mul_zero]

/-- Derivative of a square-divisible polynomial vanishes at the double root. -/
lemma eval_derivative_mul_sq_self (R : Polynomial ℝ) (a : ℝ) :
    (Polynomial.derivative ((Polynomial.X - Polynomial.C a) ^ 2 * R)).eval a = 0 := by
  rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
  simp

/-- **Hermite double-root vanishing**: if `∑_{a : Fin q} (α a + t * β a) * (1 + t * r a)^(p-1) = 0`
for all `t : ℝ`, where `p ≥ 1`, `2 * q ≤ p + 1`, and `r` is injective, then `α a = 0` and
`β a = 0` for all `a : Fin q`. -/
lemma hermite_vanishing {p q : ℕ} (hp : 1 ≤ p) (hq : 2 * q ≤ p + 1)
    (α β r : Fin q → ℝ) (hinj : Function.Injective r)
    (hsum : ∀ t : ℝ, ∑ a : Fin q, (α a + t * β a) * (1 + t * r a) ^ (p - 1) = 0) :
    ∀ a : Fin q, α a = 0 ∧ β a = 0 := by
  classical
  let P : Polynomial ℝ :=
    ∑ a : Fin q, (Polynomial.C (α a) + Polynomial.X * Polynomial.C (β a)) *
      (1 + Polynomial.X * Polynomial.C (r a)) ^ (p - 1)
  have hP0 : P = 0 := by
    apply poly_eq_of_eval_eq
    intro t
    change (Polynomial.evalRingHom t) P = (Polynomial.evalRingHom t) 0
    simp only [P, map_sum, map_mul, map_pow, map_add, map_one, map_zero,
      Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
    exact hsum t
  -- Extract the exact monomial functional identity for all `k ≤ p`!
  have hmon (k : ℕ) (hk : k ≤ p) :
      ∑ a : Fin q,
        ((p : ℝ) * α a * (r a) ^ k +
         (β a - α a * r a) * ((k : ℝ) * (r a) ^ (k - 1))) = 0 := by
    have hc := congrArg (fun Q : Polynomial ℝ => Q.coeff k) hP0
    simp only [P, coeff_finset_sum, Polynomial.coeff_zero] at hc
    have hcoeff_a' (a : Fin q) :
        ((Polynomial.C (α a) + Polynomial.X * Polynomial.C (β a)) *
          (1 + Polynomial.X * Polynomial.C (r a)) ^ (p - 1)).coeff k =
        α a * ((Nat.choose (p - 1) k : ℝ) * (r a) ^ k) +
        (if k = 0 then 0 else β a * ((Nat.choose (p - 1) (k - 1) : ℝ) * (r a) ^ (k - 1))) := by
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_one_add_X_mul_C_pow]
      congr 1
      rw [mul_assoc]
      cases k with
      | zero => simp
      | succ m =>
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, coeff_one_add_X_mul_C_pow]
        simp
    simp_rw [hcoeff_a'] at hc
    -- Multiply by `(p : ℝ) / (Nat.choose p k : ℝ)` using the two binomial absorption identities!
    have hch_ne : (Nat.choose p k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
    have habs1 : (p : ℝ) * (Nat.choose (p - 1) k : ℝ) = ((p : ℝ) - (k : ℝ)) * (Nat.choose p k : ℝ) := by
      have hnat : p * Nat.choose (p - 1) k = (p - k) * Nat.choose p k := by
        cases p with
        | zero => omega
        | succ m =>
          simp only [Nat.add_sub_cancel]
          by_cases hkm : k ≤ m
          · have hsym := Nat.choose_symm (by omega : k ≤ m + 1)
            have hsym' := Nat.choose_symm hkm
            have h3 := Nat.add_one_mul_choose_eq m (m - k)
            have h4 : m - k + 1 = m + 1 - k := by omega
            rw [h4, hsym, hsym'] at h3
            linarith
          · have hkeq : k = m + 1 := by omega
            subst hkeq
            rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.sub_self, mul_zero, zero_mul]
      have hcast : ((p * Nat.choose (p - 1) k : ℕ) : ℝ) = (((p - k) * Nat.choose p k : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      push_cast [Nat.cast_sub hk] at hcast
      exact hcast
    have habs2 (hk0 : k ≠ 0) :
        (p : ℝ) * (Nat.choose (p - 1) (k - 1) : ℝ) = (k : ℝ) * (Nat.choose p k : ℝ) := by
      have hnat : p * Nat.choose (p - 1) (k - 1) = k * Nat.choose p k := by
        cases p with
        | zero => omega
        | succ m =>
          cases k with
          | zero => contradiction
          | succ j =>
            simp only [Nat.add_sub_cancel]
            simpa [mul_comm] using Nat.add_one_mul_choose_eq m j
      exact_mod_cast hnat
    have hmul := congrArg (fun x => (p : ℝ) * x) hc
    rw [mul_zero, Finset.mul_sum] at hmul
    have hrew :
        (∑ a : Fin q, (p : ℝ) * (α a * ((Nat.choose (p - 1) k : ℝ) * (r a) ^ k) +
          (if k = 0 then 0 else β a * ((Nat.choose (p - 1) (k - 1) : ℝ) * (r a) ^ (k - 1))))) =
        (Nat.choose p k : ℝ) * ∑ a : Fin q,
          ((p : ℝ) * α a * (r a) ^ k + (β a - α a * r a) * ((k : ℝ) * (r a) ^ (k - 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      cases k with
      | zero =>
        simp only [↓reduceIte, add_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
          Nat.cast_zero, zero_mul, mul_zero, one_mul]
      | succ m =>
        have hk0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
        simp only [hk0, ↓reduceIte, Nat.add_sub_cancel]
        have h1 := habs1
        have h2 := habs2 hk0
        simp only [Nat.add_sub_cancel] at h2
        have hpow : (r a) ^ (m + 1) = r a * (r a) ^ m := by rw [pow_succ, mul_comm]
        calc (p : ℝ) * (α a * ((Nat.choose (p - 1) (m + 1) : ℝ) * (r a) ^ (m + 1)) +
              β a * ((Nat.choose (p - 1) m : ℝ) * (r a) ^ m))
            = α a * ((p : ℝ) * (Nat.choose (p - 1) (m + 1) : ℝ)) * (r a) ^ (m + 1) +
              β a * ((p : ℝ) * (Nat.choose (p - 1) m : ℝ)) * (r a) ^ m := by ring
          _ = α a * (((p : ℝ) - ((m + 1 : ℕ) : ℝ)) * (Nat.choose p (m + 1) : ℝ)) * (r a) ^ (m + 1) +
              β a * (((m + 1 : ℕ) : ℝ) * (Nat.choose p (m + 1) : ℝ)) * (r a) ^ m := by rw [h1, h2]
          _ = (Nat.choose p (m + 1) : ℝ) *
              ((p : ℝ) * α a * (r a) ^ (m + 1) +
               (β a - α a * r a) * (((m + 1 : ℕ) : ℝ) * (r a) ^ m)) := by
              rw [hpow]; ring
    rw [hrew] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hch_ne
  -- Lift by linearity to EVERY polynomial `Q` with `Q.natDegree ≤ p`!
  have hpoly0 (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ p) :
      ∑ a : Fin q,
        ((p : ℝ) * α a * Q.eval (r a) +
         (β a - α a * r a) * (Polynomial.derivative Q).eval (r a)) = 0 := by
    have hQeq : Q = ∑ k ∈ Finset.range (p + 1), Polynomial.C (Q.coeff k) * Polynomial.X ^ k := by
      ext m
      simp only [coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hm : m < p + 1
      · rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr hm)]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
      · rw [Finset.sum_eq_zero]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · intro k hk
          have hklt : k < p + 1 := Finset.mem_range.mp hk
          have hne : m ≠ k := by omega
          simp [hne]
    have hev (a : Fin q) : Q.eval (r a) = ∑ k ∈ Finset.range (p + 1), Q.coeff k * (r a) ^ k := by
      conv_lhs => rw [hQeq]
      change (Polynomial.evalRingHom (r a)) _ = _
      simp
    have hder (a : Fin q) : (Polynomial.derivative Q).eval (r a) =
        ∑ k ∈ Finset.range (p + 1), Q.coeff k * ((k : ℝ) * (r a) ^ (k - 1)) := by
      conv_lhs => rw [hQeq]
      rw [map_sum]
      change (Polynomial.evalRingHom (r a)) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
      simp
    simp_rw [hev, hder, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_le : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hrew :
        (∑ a : Fin q, ((p : ℝ) * α a * (Q.coeff k * (r a) ^ k) +
          (β a - α a * r a) * (Q.coeff k * ((k : ℝ) * (r a) ^ (k - 1))))) =
        Q.coeff k * ∑ a : Fin q,
          ((p : ℝ) * α a * (r a) ^ k + (β a - α a * r a) * ((k : ℝ) * (r a) ^ (k - 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hrew, hmon k hk_le, mul_zero]
  -- Step 1: Hermite polynomial `Q₁(x) = (x - r b) * ∏_{c ≠ b} (x - r c)^2` forces `β b = α b * r b`!
  have hβ_eq (b : Fin q) : β b = α b * r b := by
    let P_rest : Polynomial ℝ := ∏ c ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (r c))
    let Q₁ : Polynomial ℝ := (Polynomial.X - Polynomial.C (r b)) * P_rest ^ 2
    have hPdeg : P_rest.natDegree ≤ q - 1 := by
      have h1 := natDegree_prod_X_sub_C_le (Finset.univ.erase b) r
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin] at h1
      exact h1
    have hQ₁deg : Q₁.natDegree ≤ p := by
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (Fin.pos b).ne'
      have h1 : Q₁.natDegree ≤ (Polynomial.X - Polynomial.C (r b)).natDegree + (P_rest ^ 2).natDegree :=
        Polynomial.natDegree_mul_le
      have h2 : (P_rest ^ 2).natDegree ≤ 2 * P_rest.natDegree := Polynomial.natDegree_pow_le
      rw [Polynomial.natDegree_X_sub_C] at h1
      omega
    have h0 := hpoly0 Q₁ hQ₁deg
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)] at h0
    · have hQb0 : Q₁.eval (r b) = 0 := by
        simp [Q₁]
      have hQbd : (Polynomial.derivative Q₁).eval (r b) = (P_rest.eval (r b)) ^ 2 := by
        simp [Q₁, Polynomial.derivative_mul]
      rw [hQb0, mul_zero, zero_add, hQbd] at h0
      have hPne : P_rest.eval (r b) ≠ 0 := by
        change (Polynomial.evalRingHom (r b)) P_rest ≠ 0
        simp only [P_rest, map_prod, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X,
          Polynomial.eval_C]
        refine Finset.prod_ne_zero_iff.mpr fun c hc => ?_
        have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
        exact sub_ne_zero.mpr fun e => hcb (hinj e.symm)
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 hPne))
    · intro a _ hab
      have ha_mem : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩
      have hPfac : P_rest = (Polynomial.X - Polynomial.C (r a)) *
          ∏ c ∈ (Finset.univ.erase b).erase a, (Polynomial.X - Polynomial.C (r c)) := by
        dsimp only [P_rest]
        rw [← Finset.mul_prod_erase _ _ ha_mem]
      have hQ₁fac : Q₁ = (Polynomial.X - Polynomial.C (r a)) ^ 2 *
          ((Polynomial.X - Polynomial.C (r b)) *
            (∏ c ∈ (Finset.univ.erase b).erase a, (Polynomial.X - Polynomial.C (r c))) ^ 2) := by
        dsimp only [Q₁]
        rw [hPfac, mul_pow]
        ring
      have hQa0 : Q₁.eval (r a) = 0 := by
        rw [hQ₁fac]; simp
      have hQad0 : (Polynomial.derivative Q₁).eval (r a) = 0 := by
        rw [hQ₁fac]
        exact eval_derivative_mul_sq_self _ (r a)
      rw [hQa0, hQad0, mul_zero, mul_zero, add_zero]
  -- Step 2: Lagrange polynomial `Q₂(x) = ∏_{c ≠ b} (x - r c)` forces `α b = 0`, hence `β b = 0`!
  intro b
  let Q₂ : Polynomial ℝ := ∏ c ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (r c))
  have hQ₂deg : Q₂.natDegree ≤ p := by
    have h1 := natDegree_prod_X_sub_C_le (Finset.univ.erase b) r
    rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin] at h1
    dsimp only [Q₂]
    omega
  have h0 := hpoly0 Q₂ hQ₂deg
  have hsimp : (∑ a : Fin q,
      ((p : ℝ) * α a * Q₂.eval (r a) +
       (β a - α a * r a) * (Polynomial.derivative Q₂).eval (r a))) =
      (p : ℝ) * α b * Q₂.eval (r b) := by
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · rw [hβ_eq b, sub_self, zero_mul, add_zero]
    · intro a _ hab
      rw [hβ_eq a, sub_self, zero_mul, add_zero]
      have hQa0 : Q₂.eval (r a) = 0 := by
        change (Polynomial.evalRingHom (r a)) Q₂ = 0
        simp only [Q₂, map_prod, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩) (sub_self _)
      rw [hQa0, mul_zero]
  rw [hsimp] at h0
  have hQ₂ne : Q₂.eval (r b) ≠ 0 := by
    change (Polynomial.evalRingHom (r b)) Q₂ ≠ 0
    simp only [Q₂, map_prod, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X,
      Polynomial.eval_C]
    refine Finset.prod_ne_zero_iff.mpr fun c hc => ?_
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    exact sub_ne_zero.mpr fun e => hcb (hinj e.symm)
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hαb : α b = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hQ₂ne)).resolve_left hp_ne
  refine ⟨hαb, ?_⟩
  rw [hβ_eq b, hαb, zero_mul]

end PolynomialInterpolation

section PointwiseBeyond

variable {n p q : ℕ}

/-- **Algebraic Identifiability beyond `q ≤ n`**:
whenever `2 * q ≤ p + 1` (`p ≥ 1`), `{gradMat X x a}` are pairwise non-proportional, and
`PhiP p Y x = PhiP p X x`, then `gradMat Y x a = ε a • gradMat X x (σ a)` for a signed
permutation `(σ, ε)` with `(ε a) ^ p = 1`! -/
theorem pointwise_signed_perm_of_pairwiseNonProp (hp : 1 ≤ p) (hq : 2 * q ≤ p + 1)
    {X Y : R n → R q} {x : R n}
    (hnp : PairwiseNonProp (gradMat X x))
    (heq : PhiP p Y x = PhiP p X x) :
    ∃ (σ : Equiv.Perm (Fin q)) (ε : Fin q → ℝ),
      (∀ a, (ε a) ^ p = 1) ∧ ∀ a, gradMat Y x a = ε a • gradMat X x (σ a) := by
  classical
  let u : Fin q → Fin n → ℝ := gradMat X x
  let v : Fin q → Fin n → ℝ := gradMat Y x
  have hpow (ξ : Fin n → ℝ) :
      ∑ a : Fin q, (∑ i : Fin n, v a i * ξ i) ^ p =
        ∑ a : Fin q, (∑ i : Fin n, u a i * ξ i) ^ p := by
    rw [← phiP_eval_pow, ← phiP_eval_pow, heq]
  -- Group all `2q` covectors `(u_a)_{a < q}` and `(v_b)_{b < q}` by projective line!
  -- Every nonzero `v_b` either lies on the line of some unique `u_a` or on a distinct new line.
  let pool : Fin q ⊕ Fin q → Fin n → ℝ := Sum.elim u v
  let active : Finset (Fin q ⊕ Fin q) := Finset.univ.filter fun s => pool s ≠ 0
  -- Choose a minimal set `R ⊆ active` of pairwise non-proportional representatives covering `active`.
  have hex_reps : ∃ R : Finset (Fin q ⊕ Fin q),
      R ⊆ active ∧
      PairwiseNonProp (fun r : R => pool r.val) ∧
      (∀ a : Fin q, Sum.inl a ∈ R) ∧
      ∀ s ∈ active, ∃ r ∈ R, ∃ c : ℝ, pool s = c • pool r := by
    -- Build `R` inductively over `Finset.univ : Finset (Fin q)` starting from `R₀ = Finset.univ.image Sum.inl`!
    let R₀ : Finset (Fin q ⊕ Fin q) := Finset.univ.image Sum.inl
    have hR₀_sub : R₀ ⊆ active := by
      intro s hs
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnp.1 a⟩
    have hR₀_np : PairwiseNonProp (fun r : R₀ => pool r.val) := by
      refine ⟨fun r => (Finset.mem_filter.mp (hR₀_sub r.property)).2, fun r₁ r₂ hne c => ?_⟩
      obtain ⟨a₁, _, hr₁⟩ := Finset.mem_image.mp r₁.property
      obtain ⟨a₂, _, hr₂⟩ := Finset.mem_image.mp r₂.property
      have ha_ne : a₁ ≠ a₂ := fun e => hne (Subtype.ext (hr₁.symm.trans (congrArg Sum.inl e |>.trans hr₂)))
      dsimp only
      rw [← hr₁, ← hr₂]
      exact hnp.2 a₁ a₂ ha_ne c
    suffices ∀ T : Finset (Fin q),
        ∃ R : Finset (Fin q ⊕ Fin q),
          R ⊆ active ∧ R₀ ⊆ R ∧
          PairwiseNonProp (fun r : R => pool r.val) ∧
          ∀ b ∈ T, v b ≠ 0 → ∃ r ∈ R, ∃ c : ℝ, v b = c • pool r by
      obtain ⟨R, hRsub, hR₀R, hRnp, hcov⟩ := this Finset.univ
      refine ⟨R, hRsub, hRnp, fun a => hR₀R (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩), ?_⟩
      intro s hs
      cases s with
      | inl a =>
        exact ⟨Sum.inl a, hR₀R (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩), 1, by simp [pool]⟩
      | inr b =>
        exact hcov b (Finset.mem_univ b) (Finset.mem_filter.mp hs).2
    intro T
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨R₀, hR₀_sub, le_rfl, hR₀_np, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | insert b T' hb ih =>
      obtain ⟨R, hRsub, hR₀R, hRnp, hcov⟩ := ih
      by_cases hvb : v b = 0
      · refine ⟨R, hRsub, hR₀R, hRnp, fun c hc hvc => ?_⟩
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact (hvc hvb).elim
        · exact hcov c hc' hvc
      · by_cases hprop : ∃ r ∈ R, ∃ c : ℝ, v b = c • pool r
        · refine ⟨R, hRsub, hR₀R, hRnp, fun c hc hvc => ?_⟩
          rcases Finset.mem_insert.mp hc with rfl | hc'
          · exact hprop
          · exact hcov c hc' hvc
        · let R' := insert (Sum.inr b) R
          have hsub' : R' ⊆ active := by
            intro s hs
            rcases Finset.mem_insert.mp hs with rfl | hs'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvb⟩
            · exact hRsub hs'
          refine ⟨R', hsub', hR₀R.trans (Finset.subset_insert _ _), ?_, fun c hc hvc => ?_⟩
          · refine ⟨fun r => (Finset.mem_filter.mp (hsub' r.property)).2, fun r₁ r₂ hne c hEq => ?_⟩
            rcases Finset.mem_insert.mp r₁.property with hr₁ | hr₁
            · rcases Finset.mem_insert.mp r₂.property with hr₂ | hr₂
              · exact hne (Subtype.ext (hr₁.trans hr₂.symm))
              · exact hprop ⟨r₂.val, hr₂, c, by simpa [hr₁, pool] using hEq⟩
            · rcases Finset.mem_insert.mp r₂.property with hr₂ | hr₂
              · dsimp only at hEq
                have hc0 : c ≠ 0 := by
                  intro h0
                  have h1 : pool r₁.val = 0 := by rw [hEq, h0, zero_smul]
                  exact (Finset.mem_filter.mp (hRsub hr₁)).2 h1
                have hinv : pool r₂.val = c⁻¹ • pool r₁.val := by
                  have h2 := congrArg (fun x => c⁻¹ • x) hEq.symm
                  rw [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h2
                  exact h2
                exact hprop ⟨r₁.val, hr₁, c⁻¹, by simpa [hr₂, pool] using hinv⟩
              · dsimp only at hEq
                exact hRnp.2 ⟨r₁.val, hr₁⟩ ⟨r₂.val, hr₂⟩ (fun e => hne (Subtype.ext (congrArg (fun x : R => x.val) e))) c hEq
          · rcases Finset.mem_insert.mp hc with rfl | hc'
            · exact ⟨Sum.inr c, Finset.mem_insert_self _ _, 1, by simp [pool]⟩
            · obtain ⟨r, hr, d, hd⟩ := hcov c hc' hvc
              exact ⟨r, Finset.mem_insert_of_mem hr, d, hd⟩
  obtain ⟨R, hRsub, hRnp, hRinl, hRcov⟩ := hex_reps
  have hRcard : R.card ≤ p + 1 := by
    have h1 : R.card ≤ (Finset.univ : Finset (Fin q ⊕ Fin q)).card := Finset.card_le_univ R
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h1
    omega
  -- Map each `b : Fin q` with `v b ≠ 0` to its UNIQUE representative `rep b ∈ R` and scalar `lam b`!
  have hv_rep (b : Fin q) :
      v b = 0 ∨ ∃ r : R, ∃ c : ℝ, v b = c • pool r.val := by
    by_cases hvb : v b = 0
    · exact Or.inl hvb
    · obtain ⟨r, hr, c, hc⟩ := hRcov (Sum.inr b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvb⟩)
      exact Or.inr ⟨⟨r, hr⟩, c, hc⟩
  -- For each `b`, define `(rep b : Option R)` and `lam b : ℝ`!
  let hasRep (b : Fin q) : Prop := v b ≠ 0
  let rep (b : Fin q) (hb : v b ≠ 0) : R :=
    ⟨(hRcov (Sum.inr b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)).choose,
     (hRcov (Sum.inr b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)).choose_spec.1⟩
  let lam (b : Fin q) (hb : v b ≠ 0) : ℝ :=
    (hRcov (Sum.inr b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)).choose_spec.2.choose
  have hrep_eq (b : Fin q) (hb : v b ≠ 0) : v b = lam b hb • pool (rep b hb).val :=
    (hRcov (Sum.inr b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)).choose_spec.2.choose_spec
  -- Total signed weight on each representative line `r : R`!
  let wt (r : R) : ℝ :=
    (∑ b : Fin q, if hb : v b ≠ 0 then if rep b hb = r then (lam b hb) ^ p else 0 else 0) -
    (if ∃ a : Fin q, Sum.inl a = r.val then 1 else 0)
  have hwt_sum (ξ : Fin n → ℝ) :
      ∑ r : R, wt r * (∑ i : Fin n, pool r.val i * ξ i) ^ p = 0 := by
    have hv_split :
        (∑ b : Fin q, (∑ i : Fin n, v b i * ξ i) ^ p) =
        ∑ r : R, (∑ b : Fin q, if hb : v b ≠ 0 then if rep b hb = r then (lam b hb) ^ p else 0 else 0) *
          (∑ i : Fin n, pool r.val i * ξ i) ^ p := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : v b = 0
      · simp only [hb, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_pow (by omega : p ≠ 0),
          ne_eq, not_true_eq_false, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
      · rw [Finset.sum_eq_single_of_mem (rep b hb) (Finset.mem_univ _)]
        · rw [dite_eq_left hb, ite_eq_left rfl]
          have hdot : (∑ i : Fin n, v b i * ξ i) = lam b hb * ∑ i : Fin n, pool (rep b hb).val i * ξ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [congrFun (hrep_eq b hb) i, Pi.smul_apply, smul_eq_mul, mul_assoc]
          rw [hdot, mul_pow]
        · intro r _ hr
          simp [hb, Ne.symm hr]
    have hu_split :
        (∑ a : Fin q, (∑ i : Fin n, u a i * ξ i) ^ p) =
        ∑ r : R, (if ∃ a : Fin q, Sum.inl a = r.val then (1 : ℝ) else 0) *
          (∑ i : Fin n, pool r.val i * ξ i) ^ p := by
      have h1 : (∑ r : R, (if ∃ a : Fin q, Sum.inl a = r.val then (1 : ℝ) else 0) *
            (∑ i : Fin n, pool r.val i * ξ i) ^ p) =
          ∑ r : R, ∑ a : Fin q, if Sum.inl a = r.val then (∑ i : Fin n, u a i * ξ i) ^ p else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs with hex
        · obtain ⟨a, ha⟩ := hex
          rw [one_mul, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
          · simp [← ha, pool]
          · intro a' _ ha'
            have hne : Sum.inl a' ≠ r.val := fun e => ha' (Sum.inl.inj (e.trans ha.symm))
            simp [hne]
        · rw [zero_mul]
          refine (Finset.sum_eq_zero fun a _ => ?_).symm
          have hne : Sum.inl a ≠ r.val := fun e => hex ⟨a, e⟩
          simp [hne]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single_of_mem (⟨Sum.inl a, hRinl a⟩ : R) (Finset.mem_univ _)]
      · simp
      · intro r _ hr
        have hne : Sum.inl a ≠ r.val := fun e => hr (Subtype.ext e.symm)
        simp [hne]
    simp only [wt, sub_mul, Finset.sum_sub_distrib]
    rw [← hv_split, ← hu_split, hpow ξ, sub_self]
  -- Apply `exists_separating_pair` + `coeff_zero_of_sum_one_add_pow_eq_zero` to get `wt r = 0` for all `r : R`!
  obtain ⟨v₀, w₀, hv₀, hrinj⟩ := exists_separating_pair (fun r : R => pool r.val) hRnp
  let d (r : R) : ℝ := ∑ i : Fin n, pool r.val i * v₀ i
  let rho (r : R) : ℝ := (∑ i : Fin n, pool r.val i * w₀ i) / d r
  have hwt0 : ∀ r : R, wt r = 0 := by
    have hsum_t (t : ℝ) : ∑ r ∈ (Finset.univ : Finset R), (wt r * (d r) ^ p) * (1 + t * rho r) ^ p = 0 := by
      have h := hwt_sum (fun i => v₀ i + t * w₀ i)
      rw [← h]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hdot : (∑ i : Fin n, pool r.val i * (v₀ i + t * w₀ i)) = d r * (1 + t * rho r) := by
        simp only [mul_add, Finset.sum_add_distrib]
        have h2 : (∑ i : Fin n, pool r.val i * (t * w₀ i)) = t * ∑ i : Fin n, pool r.val i * w₀ i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [h2]
        dsimp only [rho, d]
        field_simp [hv₀ r]
      rw [hdot, mul_pow, mul_assoc]
    have hzero := coeff_zero_of_sum_one_add_pow_eq_zero (Finset.univ : Finset R) p
      (fun r => wt r * (d r) ^ p) rho (by rw [Finset.card_univ, Fintype.card_coe]; exact hRcard)
      (fun r₁ _ r₂ _ h => hrinj h) hsum_t
    intro r
    exact (mul_eq_zero.mp (hzero r (Finset.mem_univ r))).resolve_right (pow_ne_zero p (hv₀ r))
  -- For EVERY `a : Fin q`, the line `r_a = ⟨Sum.inl a, hRinl a⟩` has `wt r_a = 0`, so SOME `b` maps to `r_a`!
  have hhit (a : Fin q) : ∃ b : Fin q, ∃ hb : v b ≠ 0, rep b hb = ⟨Sum.inl a, hRinl a⟩ := by
    by_contra hnone
    push Not at hnone
    have h0 := hwt0 ⟨Sum.inl a, hRinl a⟩
    have hsum0 : (∑ b : Fin q,
        if hb : v b ≠ 0 then if rep b hb = ⟨Sum.inl a, hRinl a⟩ then (lam b hb) ^ p else 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with hb hreq
      · exact (hnone b hb hreq).elim
      · rfl
      · rfl
    have hex1 : (if ∃ a' : Fin q, Sum.inl a' = (⟨Sum.inl a, hRinl a⟩ : R).val then (1 : ℝ) else 0) = 1 := by
      rw [ite_eq_left ⟨a, rfl⟩]
    dsimp only [wt] at h0
    rw [hsum0, hex1] at h0
    linarith
  -- Choose `g : Fin q → Fin q` with `v (g a) ≠ 0` and `rep (g a) _ = ⟨Sum.inl a, hRinl a⟩`!
  have hrep_congr : ∀ {b₁ b₂ : Fin q} (h1 : v b₁ ≠ 0) (h2 : v b₂ ≠ 0),
      b₁ = b₂ → rep b₁ h1 = rep b₂ h2 := by
    rintro b _ h1 h2 rfl; rfl
  choose g hg_ne hg_rep using hhit
  have hg_inj : Function.Injective g := by
    intro a₁ a₂ h
    have h1 : rep (g a₁) (hg_ne a₁) = rep (g a₂) (hg_ne a₂) := hrep_congr (hg_ne a₁) (hg_ne a₂) h
    rw [hg_rep a₁, hg_rep a₂] at h1
    exact Sum.inl.inj (congrArg Subtype.val h1)
  let σinv : Equiv.Perm (Fin q) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  let σ : Equiv.Perm (Fin q) := σinv.symm
  have hv_ne (b : Fin q) : v b ≠ 0 := by
    have hb : b = g (σ b) := (σinv.apply_symm_apply b).symm
    rw [hb]; exact hg_ne (σ b)
  have hrep_σ (b : Fin q) : rep b (hv_ne b) = ⟨Sum.inl (σ b), hRinl (σ b)⟩ := by
    have hb : b = g (σ b) := (σinv.apply_symm_apply b).symm
    exact (hrep_congr (hv_ne b) (hg_ne (σ b)) hb).trans (hg_rep (σ b))
  let ε : Fin q → ℝ := fun b => lam b (hv_ne b)
  refine ⟨σ, ε, fun b => ?_, fun b => ?_⟩
  · have h0 := hwt0 ⟨Sum.inl (σ b), hRinl (σ b)⟩
    have hsum1 : (∑ c : Fin q,
        if hc : v c ≠ 0 then if rep c hc = ⟨Sum.inl (σ b), hRinl (σ b)⟩ then (lam c hc) ^ p else 0 else 0) =
        (ε b) ^ p := by
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
      · rw [dite_eq_left (hv_ne b), ite_eq_left (hrep_σ b)]
      · intro c _ hcb
        have hne : rep c (hv_ne c) ≠ ⟨Sum.inl (σ b), hRinl (σ b)⟩ := by
          rw [hrep_σ c]
          intro h
          exact hcb (σ.injective (Sum.inl.inj (congrArg Subtype.val h)))
        simp [hv_ne c, hne]
    have hex1 : (if ∃ a' : Fin q, Sum.inl a' = (⟨Sum.inl (σ b), hRinl (σ b)⟩ : R).val then (1 : ℝ) else 0) = 1 := by
      rw [ite_eq_left ⟨σ b, rfl⟩]
    dsimp only [wt] at h0
    rw [hsum1, hex1] at h0
    linarith
  · have h := hrep_eq b (hv_ne b)
    rw [hrep_σ b] at h
    exact h

/-- **Pointwise Infinitesimal Vanishing beyond `q ≤ n`**:
whenever `p ≥ 1`, `2 * q ≤ p + 1`, `{gradMat X x a}` are pairwise non-proportional, and
`linPhiP p X V x = 0`, then `gradMat V x = 0`! -/
theorem pointwise_grad_zero_of_pairwiseNonProp (hp : 1 ≤ p) (hq : 2 * q ≤ p + 1)
    {X V : R n → R q} {x : R n}
    (hnp : PairwiseNonProp (gradMat X x))
    (hlin : linPhiP p X V x = 0) :
    gradMat V x = 0 := by
  classical
  let u : Fin q → Fin n → ℝ := gradMat X x
  let v : Fin q → Fin n → ℝ := gradMat V x
  have hzero (ξ : Fin n → ℝ) :
      ∑ a : Fin q, (∑ i : Fin n, v a i * ξ i) * (∑ i : Fin n, u a i * ξ i) ^ (p - 1) = 0 := by
    have h := linPhiP_eval_pow hp X V x ξ
    rw [hlin] at h
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp h.symm).resolve_left hp_ne
  obtain ⟨v₀, w₀, hv₀, hrinj⟩ := exists_separating_pair u hnp
  let d (a : Fin q) : ℝ := ∑ i : Fin n, u a i * v₀ i
  -- For ANY `w : Fin n → ℝ` whose ratios `(u a · w) / d a` are pairwise distinct, `v a · w = 0` for all `a`!
  have hkill (w : Fin n → ℝ)
      (hw : Function.Injective (fun a : Fin q => (∑ i : Fin n, u a i * w i) / d a)) :
      ∀ a : Fin q, ∑ i : Fin n, v a i * w i = 0 := by
    let rho (a : Fin q) : ℝ := (∑ i : Fin n, u a i * w i) / d a
    let α (a : Fin q) : ℝ := (∑ i : Fin n, v a i * v₀ i) * (d a) ^ (p - 1)
    let β (a : Fin q) : ℝ := (∑ i : Fin n, v a i * w i) * (d a) ^ (p - 1)
    have hsum_t (t : ℝ) : ∑ a : Fin q, (α a + t * β a) * (1 + t * rho a) ^ (p - 1) = 0 := by
      have h := hzero (fun i => v₀ i + t * w i)
      rw [← h]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hdv : (∑ i : Fin n, v a i * (v₀ i + t * w i)) =
          (∑ i : Fin n, v a i * v₀ i) + t * (∑ i : Fin n, v a i * w i) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      have hdu : (∑ i : Fin n, u a i * (v₀ i + t * w i)) = d a * (1 + t * rho a) := by
        simp only [mul_add, Finset.sum_add_distrib]
        have h2 : (∑ i : Fin n, u a i * (t * w i)) = t * ∑ i : Fin n, u a i * w i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [h2]
        dsimp only [rho, d]
        field_simp [hv₀ a]
      rw [hdv, hdu, mul_pow]
      dsimp only [α, β]
      ring
    have hvan := hermite_vanishing hp hq α β rho hw hsum_t
    intro a
    exact (mul_eq_zero.mp (hvan a).2).resolve_right (pow_ne_zero (p - 1) (hv₀ a))
  have hw₀_kill : ∀ a : Fin q, ∑ i : Fin n, v a i * w₀ i = 0 := hkill w₀ hrinj
  -- Perturb `w₀` in each coordinate direction `e_k` avoiding the finite bad set of scalars `s`!
  funext a k
  let e_k : Fin n → ℝ := Pi.single k 1
  -- For each pair `b ≠ c`, `s ↦ (d c • u b - d b • u c) · (w₀ + s • e_k)` is nonzero at `s = 0`!
  let cross (b c : Fin q) (w : Fin n → ℝ) : ℝ :=
    d c * (∑ i : Fin n, u b i * w i) - d b * (∑ i : Fin n, u c i * w i)
  have hcross0 (b c : Fin q) (hbc : b ≠ c) : cross b c w₀ ≠ 0 := by
    intro h0
    apply hbc
    apply hrinj
    exact (div_eq_div_iff (hv₀ b) (hv₀ c)).mpr (by dsimp only [cross] at h0; linarith)
  let bad_s : Finset ℝ :=
    insert 0 (((Finset.univ : Finset (Fin q × Fin q)).filter fun bc => bc.1 ≠ bc.2).image
      fun bc => -(cross bc.1 bc.2 w₀) / (cross bc.1 bc.2 e_k))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset bad_s
  have hs0 : s ≠ 0 := fun h => hs (h ▸ Finset.mem_insert_self 0 _)
  have hwinj : Function.Injective
      (fun b : Fin q => (∑ i : Fin n, u b i * (w₀ i + s * e_k i)) / d b) := by
    intro b c heq
    by_contra hbc
    have hcr : cross b c (fun i => w₀ i + s * e_k i) = 0 := by
      have h1 := (div_eq_div_iff (hv₀ b) (hv₀ c)).mp heq
      dsimp only [cross]
      linarith
    have hlin : cross b c (fun i => w₀ i + s * e_k i) = cross b c w₀ + s * cross b c e_k := by
      dsimp only [cross]
      have hsum_add (r : Fin q) :
          (∑ i : Fin n, u r i * (w₀ i + s * e_k i)) =
            (∑ i : Fin n, u r i * w₀ i) + s * (∑ i : Fin n, u r i * e_k i) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_add b, hsum_add c]
      ring
    rw [hlin] at hcr
    by_cases hce : cross b c e_k = 0
    · rw [hce, mul_zero, add_zero] at hcr
      exact hcross0 b c hbc hcr
    · apply hs
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(b, c),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc⟩, ?_⟩)
      exact (div_eq_iff hce).mpr (by linarith)
  have hws := hkill (fun i => w₀ i + s * e_k i) hwinj a
  have hexp : (∑ i : Fin n, v a i * (w₀ i + s * e_k i)) =
      (∑ i : Fin n, v a i * w₀ i) + s * v a k := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp [e_k, mul_comm]
    · intro i _ hi; simp [e_k, hi]
  rw [hexp, hw₀_kill a, zero_add] at hws
  exact (mul_eq_zero.mp hws).resolve_left hs0

end PointwiseBeyond

section SmoothLocalRigidityBeyond

variable {n p q : ℕ}

/-- **Smooth Local Nonlinear Rigidity beyond `q ≤ n`**:
for ANY `p ≥ 1`, ANY `q` with `2 * q ≤ p + 1`, and ANY smooth map `X : ℝ^n → ℝ^q` whose
component gradients at `x₀` are pairwise non-proportional, EVERY smooth local realization `Y`
with `Φ_p(Y) = Φ_p(X)` near `x₀` is `SignedPermCongruent p X Y x₀` (`WaringRigidAt p X x₀`)! -/
theorem waring_nonlinear_rigid_of_pairwiseNonProp (hp : 1 ≤ p) (hq : 2 * q ≤ p + 1)
    {X : R n → R q} {x₀ : R n}
    (hX : ContDiffAt ℝ ∞ X x₀) (hnp : PairwiseNonProp (gradMat X x₀)) :
    WaringRigidAt p X x₀ := by
  intro O hO hx₀ Y hY heq
  have hX1 : ContDiffAt ℝ 1 X x₀ := hX.of_le (by simp)
  have hX_ev : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 1 X x := hX1.eventually (by simp)
  have hnp_ev : ∀ᶠ x in 𝓝 x₀, PairwiseNonProp (gradMat X x) :=
    (continuousAt_gradMat hX1).eventually (isOpen_pairwiseNonProp.mem_nhds hnp)
  have hball_mem : O ∩ {x | ContDiffAt ℝ 1 X x ∧ PairwiseNonProp (gradMat X x)} ∈ 𝓝 x₀ :=
    Filter.inter_mem (hO.mem_nhds hx₀) (hX_ev.and hnp_ev)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hball_mem
  have hx₀_ball : x₀ ∈ Metric.ball x₀ ρ := Metric.mem_ball_self hρ
  obtain ⟨σ₀, ε₀, hε₀, hgrad₀⟩ := pointwise_signed_perm_of_pairwiseNonProp hp hq hnp (heq x₀ hx₀)
  let S : Set (R n) := {x | ∀ a, gradMat Y x a = ε₀ a • gradMat X x (σ₀ a)}
  have hY_cont : ∀ x ∈ Metric.ball x₀ ρ, ContinuousAt (gradMat Y) x := fun x hx =>
    continuousAt_gradMat (((hY x (hball hx).1).contDiffAt (hO.mem_nhds (hball hx).1)).of_le (by simp))
  have hX_cont : ∀ x ∈ Metric.ball x₀ ρ, ContinuousAt (gradMat X) x := fun x hx =>
    continuousAt_gradMat (hball hx).2.1
  have hS_open : ∀ x ∈ Metric.ball x₀ ρ ∩ S, Metric.ball x₀ ρ ∩ S ∈ 𝓝 x := by
    intro x ⟨hx_ball, hxS⟩
    have hnp_x : PairwiseNonProp (gradMat X x) := (hball hx_ball).2.2
    let signs : Finset ℝ := {1, -1}
    have hsep : ∀ (a r : Fin q) (s : ℝ), s ∈ signs → (r ≠ σ₀ a ∨ s ≠ ε₀ a) →
        ∀ᶠ y in 𝓝 x, gradMat Y y a ≠ s • gradMat X y r := by
      intro a r s hs hdiff
      have hne_x : gradMat Y x a ≠ s • gradMat X x r := by
        rw [hxS a]
        intro hEq
        have hε_ne : ε₀ a ≠ 0 := by
          intro h0; have := hε₀ a; rw [h0, zero_pow (by omega : p ≠ 0)] at this; exact zero_ne_one this
        by_cases hra : r = σ₀ a
        · subst hra
          have hsub : (ε₀ a - s) • gradMat X x (σ₀ a) = 0 := by
            rw [sub_smul, hEq, sub_self]
          have hseq : ε₀ a = s := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hnp_x.1 (σ₀ a)))
          rcases hdiff with hrn | hsn
          · exact hrn rfl
          · exact hsn hseq.symm
        · apply hnp_x.2 (σ₀ a) r (Ne.symm hra) (s / ε₀ a)
          have h1 := congrArg (fun z => (ε₀ a)⁻¹ • z) hEq
          simp only [smul_smul, inv_mul_cancel₀ hε_ne, one_smul] at h1
          rw [h1, div_eq_inv_mul]
      have hcont_diff : ContinuousAt (fun y => gradMat Y y a - s • gradMat X y r) x :=
        ((continuous_apply a).continuousAt.comp (hY_cont x hx_ball)).sub
          (((continuous_apply r).continuousAt.comp (hX_cont x hx_ball)).const_smul s)
      exact (hcont_diff.eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne_x))).mono fun y hy hEq =>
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
      pointwise_signed_perm_of_pairwiseNonProp hp hq (hball hy_ball).2.2 (heq y (hball hy_ball).1)
    have hε_mem : ε_y a ∈ signs := by
      rcases eq_one_or_neg_one_of_pow_eq_one hp (hε_y a) with h1 | h1 <;> simp [signs, h1]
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
    rcases hconn.subset_or_subset hU₁ hU₂ hdisj hcov with h1 | h2
    · exact fun x hx => (h1 hx).2
    · exfalso; exact (h2 hx₀_ball).2 hgrad₀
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

/-- **Smooth Local Infinitesimal Rigidity beyond `q ≤ n`**:
for ANY `p ≥ 1`, ANY `q` with `2 * q ≤ p + 1`, and ANY smooth map `X : ℝ^n → ℝ^q` whose
component gradients at `x₀` are pairwise non-proportional, EVERY smooth local infinitesimal
deformation `V` with `linPhiP p X V = 0` near `x₀` is locally constant! -/
theorem waring_infinitesimal_rigid_of_pairwiseNonProp (hp : 1 ≤ p) (hq : 2 * q ≤ p + 1)
    {X : R n → R q} {x₀ : R n}
    (hX : ContDiffAt ℝ ∞ X x₀) (hnp : PairwiseNonProp (gradMat X x₀)) :
    WaringInfinitesimalRigidAt p X x₀ := by
  intro O hO hx₀ V hV hlin
  have hnp_ev : ∀ᶠ x in 𝓝 x₀, PairwiseNonProp (gradMat X x) :=
    (continuousAt_gradMat (hX.of_le (by simp))).eventually (isOpen_pairwiseNonProp.mem_nhds hnp)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hO.mem_nhds hx₀) hnp_ev)
  have hx₀_ball : x₀ ∈ Metric.ball x₀ ρ := Metric.mem_ball_self hρ
  refine ⟨V x₀, ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds hx₀_ball] with x hx_ball
  refine (convex_ball x₀ ρ).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun y hy => ?_) (fun y hy => ?_) hx_ball hx₀_ball
  · exact ((hV y (hball hy).1).contDiffAt (hO.mem_nhds (hball hy).1)).differentiableAt (by simp)
      |>.differentiableWithinAt
  · rw [fderivWithin_of_isOpen Metric.isOpen_ball hy]
    have hgv : gradMat V y = 0 :=
      pointwise_grad_zero_of_pairwiseNonProp hp hq (hball hy).2 (hlin y (hball hy).1)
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

/-- **Generic Smooth Nonlinear & Infinitesimal Waring Rigidity Beyond `q ≤ n`**:
for EVERY `n ≥ 2`, EVERY `p ≥ 1`, EVERY `q` with `2 * q ≤ p + 1` (which exceeds `n` whenever
`p ≥ 2 * n + 1`, and is **exact sharp** for `n = 2` where `symDim 2 p = p + 1`!), and EVERY
`x₀ : ℝ^n`, there is a strong Whitney open-dense set `U ⊆ C^∞(ℝ^n, ℝ^q)` on which EVERY `X ∈ U`
is BOTH nonlinearly rigid (`WaringRigidAt p X x₀`) AND infinitesimally rigid
(`WaringInfinitesimalRigidAt p X x₀`)! -/
theorem waring_rigid_beyond_generic {n p q : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p) (hq : 2 * q ≤ p + 1)
    (x₀ : R n) :
    ∃ U : Set (R n → R q),
      StrongGeneric n q U ∧
      ∀ X ∈ U, WaringRigidAt p X x₀ ∧ WaringInfinitesimalRigidAt p X x₀ := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let b : RingX n q :=
    (∏ a : Fin q, U a i0) *
    ∏ a : Fin q, ∏ c ∈ Finset.univ.filter (fun c : Fin q => a.val < c.val),
      (U a i0 * U c i1 - U a i1 * U c i0)
  have hb_ne : b ≠ 0 := by
    intro h0
    let Z : Jet n (Fin q) ℝ := fun a α =>
      if α = unitMI i0 then 1 else if α = unitMI i1 then (a.val : ℝ) else 0
    have h1 := congrArg (atJet Z) h0
    have hU0 (a : Fin q) : atJet Z (U a i0) = 1 := by simp [U, atJet, Z]
    have hU1 (a : Fin q) : atJet Z (U a i1) = (a.val : ℝ) := by
      have hne : unitMI i1 ≠ unitMI i0 := fun h => by
        have := congrArg Fin.val (unit_inj h)
        simp [i0, i1] at this
      simp [U, atJet, Z, hne]
    simp only [b, map_zero, map_mul, map_prod, map_sub, hU0, hU1, one_mul, mul_one,
      Finset.prod_const_one] at h1
    have hne0 : (∏ a : Fin q, ∏ c ∈ Finset.univ.filter (fun c : Fin q => a.val < c.val),
        ((c.val : ℝ) - (a.val : ℝ))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun a _ => Finset.prod_ne_zero_iff.mpr fun c hc => ?_
      have hlt : a.val < c.val := (Finset.mem_filter.mp hc).2
      exact sub_ne_zero.mpr (by intro e; have : c.val = a.val := Nat.cast_injective e; omega)
    exact hne0 h1
  let d := Expr.weight b
  let Uset : Set (R n → R q) := {X | ContDiff ℝ ∞ X ∧ denom b d (jet d X x₀) ≠ 0}
  refine ⟨Uset, strongGeneric_nonzero_at hb_ne le_rfl x₀, fun X ⟨hsm, hne⟩ => ?_⟩
  have hO : IsOpen (Set.univ : Set (R n)) := isOpen_univ
  let pt : (Set.univ : Set (R n)) := ⟨x₀, trivial⟩
  have hXp : OnPatch (Set.univ : Set (R n)) X := fun _ => hsm.contDiffAt
  have hdom : denom b d (jet d X x₀) = RealChart.raw (fields hO pt hXp) pt b :=
    Expr.read_weight (gather_reads hO pt pt hXp d) le_rfl
  have hraw_U (a : Fin q) (i : Fin n) :
      RealChart.raw (fields hO pt hXp) pt (U a i) = gradMat X x₀ a i := by
    simp only [RealChart.raw, RealChart.evaluate, U, MvPolynomial.aeval_X]
    exact (RealChart.lift_first hO (fields hO pt hXp a).property i pt).trans
      (partial_eq hO pt pt hXp i a)
  have hval_ne :
      (∏ a : Fin q, gradMat X x₀ a i0) *
      (∏ a : Fin q, ∏ c ∈ Finset.univ.filter (fun c : Fin q => a.val < c.val),
        (gradMat X x₀ a i0 * gradMat X x₀ c i1 - gradMat X x₀ a i1 * gradMat X x₀ c i0)) ≠ 0 := by
    rw [hdom] at hne
    simpa only [b, map_mul, map_prod, map_sub, hraw_U] using hne
  have hfac1 : (∏ a : Fin q, gradMat X x₀ a i0) ≠ 0 := (mul_ne_zero_iff.mp hval_ne).1
  have hfac2 : (∏ a : Fin q, ∏ c ∈ Finset.univ.filter (fun c : Fin q => a.val < c.val),
      (gradMat X x₀ a i0 * gradMat X x₀ c i1 - gradMat X x₀ a i1 * gradMat X x₀ c i0)) ≠ 0 :=
    (mul_ne_zero_iff.mp hval_ne).2
  have hnp : PairwiseNonProp (gradMat X x₀) := by
    refine ⟨fun a => ?_, fun a c hac => ?_⟩
    · intro ha0
      have h0 := Finset.prod_ne_zero_iff.mp hfac1 a (Finset.mem_univ a)
      rw [ha0] at h0; exact h0 rfl
    · have hdet_ne : gradMat X x₀ a i0 * gradMat X x₀ c i1 - gradMat X x₀ a i1 * gradMat X x₀ c i0 ≠ 0 := by
        rcases lt_or_gt_of_ne (fun e => hac (Fin.ext e)) with hlt | hgt
        · exact Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hfac2 a (Finset.mem_univ a))
            c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        · have hca := Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hfac2 c (Finset.mem_univ c))
            a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
          intro h0
          apply hca
          linarith
      exact ((nonProp_iff_exists_det2_ne_zero (gradMat X x₀ a) (gradMat X x₀ c)).mpr
        ⟨i0, i1, hdet_ne⟩).2.2
  exact ⟨waring_nonlinear_rigid_of_pairwiseNonProp hp hq hsm.contDiffAt hnp,
         waring_infinitesimal_rigid_of_pairwiseNonProp hp hq hsm.contDiffAt hnp⟩

end SmoothLocalRigidityBeyond

end HigherOrderPDE.Waring
end
