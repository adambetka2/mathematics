module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A single square as a representation filter

These are the algebraic steps of the local degree estimate. The finite
circle calculation uses ordinary powers of a linear operator, with
strictly positive orders even in the presence of a constant mode.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace YMMassGap.Shift.Band

section Frequencies

variable {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]

omit [DecidableEq K] in
theorem powers (D : V →ₗ[K] V) (x : K) (v : V) (hv : D v = x • v)
    (n : ℕ) : (D^n) v = x^n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, hv, map_smul, ih, smul_smul, pow_succ', mul_comm x]

theorem poly (s : Finset K) (z : K) :
    (∑ t ∈ s.powerset, (∏ y ∈ s \ t, -y) * z^(t.card+1)) =
      z * ∏ y ∈ s, (z-y) := by
  simp only [sub_eq_add_neg]
  rw [Finset.prod_add (fun _ => z) (fun y => -y), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.prod_const]
  ring

/-- A nonzero frequency can be read using derivatives of orders
between one and the number of frequencies. No normalization is needed
for the input modes. -/
theorem read (s : Finset K) (D : V →ₗ[K] V) (v : K → V)
    (hv : ∀ y ∈ s, D (v y) = y • v y) {x : K} (hx : x ∈ s) (hne : x ≠ 0) :
    let a := s.erase x
    let c := x * ∏ y ∈ a, (x-y)
    c ≠ 0 ∧
    (∑ t ∈ a.powerset, (∏ y ∈ a \ t, -y) •
      (D^(t.card+1)) (∑ z ∈ s, v z)) = c • v x := by
  intro a c
  constructor
  · exact mul_ne_zero hne (Finset.prod_ne_zero_iff.mpr fun y hy =>
      sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm)
  simp only [map_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  have h (z : K) (hz : z ∈ s) :
      (∑ t ∈ a.powerset, (∏ y ∈ a \ t, -y) •
        (D^(t.card+1)) (v z)) = (z * ∏ y ∈ a, (z-y)) • v z := by
    rw [← poly, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro t _
    rw [powers D z _ (hv z hz), smul_smul]
  rw [Finset.sum_eq_single_of_mem x hx]
  · exact h x hx
  · intro y hy hyx
    rw [h y hy, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hyx,hy⟩) (sub_self y),
      mul_zero, zero_smul]

end Frequencies

section Forces

variable {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E]

/-- From the product rule and the three Casimir eigenvalues compute
the force at the highest weight. The input c is the scalar product
of the weights, summed over the four links. -/
theorem force (P : V →ₗ[ℝ] E) (D : V →ₗ[ℝ] V)
    (mul : V →ₗ[ℝ] V →ₗ[ℝ] V) (f t g : V) (a b c : ℝ)
    (hf : D f = a • f) (ht : D t = b • t)
    (hd : D (mul t f) = mul (D t) f + mul t (D f) + (2:ℝ) • g)
    (hp : P (D (mul t f)) = (a+b+2*c) • P (mul t f)) :
    P g = c • P (mul t f) := by
  rw [hd, hf, ht, map_smul, LinearMap.smul_apply, map_smul] at hp
  simp only [map_add, map_smul] at hp
  have he : P g = c • P (mul t f) +
      (1/2:ℝ) • ((b • P (mul t f) + a • P (mul t f) + (2:ℝ) • P g)
        - (a+b+2*c) • P (mul t f)) := by module
  rw [← hp, sub_self, smul_zero, add_zero] at he
  exact he

/-- In a filtered linear action, a nonzero leading block at every
positive level forces strict growth in every iterate. -/
theorem orbit (D : V →ₗ[ℝ] V) (P : ℕ → V →ₗ[ℝ] E)
    (M : ℕ → E →ₗ[ℝ] E) (b : ℕ)
    (reg : ∀ r, 0 < r → Function.Injective (M r))
    (top : ∀ r v, 0 < r → (∀ j, r < j → P j v = 0) →
      P (r+b) (D v) = M r (P r v))
    {r : ℕ} (hr : 0 < r) (v : V) (hv : P r v ≠ 0) (hh : ∀ j, r < j → P j v = 0)
    (n : ℕ) : P (r+n*b) ((D^n) v) ≠ 0 ∧ ∀ j, r+n*b < j → P j ((D^n) v) = 0 := by
  induction n with
  | zero => simpa using And.intro hv hh
  | succ n ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, pow_succ', mul_apply_eq_comp]
    have hn : 0 < r+n*b := by omega
    constructor
    · rw [top _ _ hn ih.2]
      exact fun he => ih.1 (reg _ hn (he.trans (map_zero _).symm))
    · intro j hj
      have h : r+n*b < j-b := by omega
      rw [show j = (j-b)+b by omega, top (j-b) _ (by omega) (fun i hi =>
        ih.2 i (h.trans hi)), ih.2 (j-b) h, map_zero]

end Forces

/-- Sum the triangular majorant with the grades in descending order.
The cost E of extracting a coefficient is only paid once. -/
theorem descend (x : ℕ → ℝ) (N : ℕ) {Q E : ℝ} (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (step : ∀ j < N, x j ≤ E + Q * ∑ i ∈ Finset.range j, x i) :
    ∑ i ∈ Finset.range N, x i ≤ N * (1+Q)^N * E := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h := ih (fun j hj => step j (Nat.lt_succ_of_lt hj))
    rw [Finset.sum_range_succ]
    have h1 : 1 ≤ (1+Q)^(n+1) := one_le_pow₀ (by linarith)
    calc
      _ ≤ (1+Q) * (∑ i ∈ Finset.range n, x i) + E := by
        linarith only [step n (Nat.lt_succ_self _)]
      _ ≤ (1+Q) * (n * (1+Q)^n * E) + (1+Q)^(n+1)*E :=
        add_le_add (mul_le_mul_of_nonneg_left h (by linarith))
          (le_mul_of_one_le_left hE h1)
      _ = _ := by push_cast; ring

section Creation

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] := H →ₗ[ℝ] H

/-- Identity for the two-variable quadratic creation operator on one
coordinate. A and B multiply, a and b differentiate. -/
theorem local_pair (A B a b : Op H)
    (ha : ∀ x, a (A x) = A (a x) + x) (hb : ∀ x, b (B x) = B (b x) + x)
    (hab : ∀ x, a (B x) = B (a x)) (hba : ∀ x, b (A x) = A (b x)) (x : H) :
    b (a (A (B x))) = A (B (b (a x))) + (A (a x) + B (b x) + x) := by
  rw [ha, hab, map_add, hba, hb, hb, map_add]
  abel

/-- Squared singular value identity for a contraction of two spinors
in the real Fischer inner product. The coefficients are real, and the
same identity holds on the complexification. -/
theorem pair_norm (A B a b C D c d : Op H)
    (l : ∀ u v, ⟪A (B u), v⟫_ℝ = ⟪u, b (a v)⟫_ℝ)
    (r : ∀ u v, ⟪C (D u), v⟫_ℝ = ⟪u, d (c v)⟫_ℝ)
    (p : ∀ x, b (a (A (B x))) = A (B (b (a x))) + (A (a x) + B (b x) + x))
    (q : ∀ x, d (c (C (D x))) = C (D (d (c x))) + (C (c x) + D (d x) + x))
    (s : ∀ x, b (a (C (D x))) = C (D (b (a x))))
    (t : ∀ x, d (c (A (B x))) = A (B (d (c x))))
    (x : H) (n m : ℝ) (hn : A (a x) + C (c x) = n • x)
    (hm : B (b x) + D (d x) = m • x) :
    ‖A (B x) + C (D x)‖^2 = ‖b (a x) + d (c x)‖^2 + (n+m+2)*‖x‖^2 := by
  let M := A (B x) + C (D x)
  let N := b (a x) + d (c x)
  have hc : b (a M) + d (c M) = A (B N) + C (D N) + (n+m+2) • x := by
    unfold M N
    simp only [map_add, p, q, s, t]
    rw [add_smul, add_smul, ← hm, ← hn]
    module
  have adj : ∀ u v, ⟪A (B u) + C (D u), v⟫_ℝ = ⟪u, b (a v) + d (c v)⟫_ℝ := by
    intro u v
    rw [inner_add_left, l, r, inner_add_right]
  rw [← real_inner_self_eq_norm_sq, adj]
  change ⟪x, b (a M) + d (c M)⟫_ℝ = ‖N‖^2 + (n+m+2)*‖x‖^2
  rw [hc, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (A (B N) + C (D N)) x, adj]
  exact congrArg (· + (n+m+2)*‖x‖^2) (real_inner_self_eq_norm_sq N)

end Creation

end YMMassGap.Shift.Band

