module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Separating three-link paths with a common endpoint test

The mixed bracket of the sum of endpoint gradients can be summed over
a real matrix frame. This gives constant velocities in the partial product
coordinates. The weights on at least one internal coordinate can always
be separated by further brackets.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open scoped InnerProductSpace

namespace YMMassGap.Shift.Staples

variable {M G : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {I J : Type*} [Fintype I] [Fintype J]

section Trace

/-- An orthonormal expansion of the projection of the ambient matrices
onto the Lie algebra. The frame is stored in both spaces. -/
def Projects (P : M →ₗ[ℝ] G) (E : J → M) (e : J → G) : Prop :=
  ∀ x, P x = ∑ j, ⟪x,E j⟫_ℝ • e j

/-- Move a matrix-frame contraction onto the Lie frame. -/
theorem contract (U : I → M) (E : J → M) (e : J → G)
    (P : M →ₗ[ℝ] G) (proj : Projects P E e)
    (F : M →ₗ[ℝ] G →ₗ[ℝ] G) (A B : M →ₗ[ℝ] M)
    (id : ∀ x, ∑ i, ⟪A (U i),x⟫_ℝ • U i = B x) :
    ∑ i, F (U i) (P (A (U i))) = ∑ j, F (B (E j)) (e j) := by
  simp only [proj _, map_sum, map_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← id]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

/-- Bracket at coordinate r, with the endpoint coordinate numbered 3.
D(u,b) represents projection of u times b. T(u,b) is the bracket of
the projection of u with b. -/
def velocity (P : M →ₗ[ℝ] G) (D T : M →ₗ[ℝ] G →ₗ[ℝ] G)
    (r : ℝ) (u v : M) : G :=
  (3*r) • (D u (P v) - D v (P u)) - r^2 • T u (P v)

def weight (Λ c r : ℝ) := 6*r*Λ - r^2*c/2

/-- Polarize the two gradients in the directions U and A U, where A
is skew left multiplication by the color a. Only the two Casimir sums
on a Lie frame are needed to obtain a constant velocity. -/
theorem summed (U : I → M) (E : J → M) (e : J → G)
    (P : M →ₗ[ℝ] G) (proj : Projects P E e)
    (D T : M →ₗ[ℝ] G →ₗ[ℝ] G) (A : M →ₗ[ℝ] M)
    (frame : ∀ x, ∑ i, ⟪U i,x⟫_ℝ • U i = x)
    (skew : ∀ x y, ⟪A x,y⟫_ℝ = -⟪x,A y⟫_ℝ)
    (a : G) (Λ c : ℝ)
    (kinetic : ∑ j, D (A (E j)) (e j) = (-Λ) • a)
    (adjoint : ∑ j, T (A (E j)) (e j) = (-c/2) • a)
    (r : ℝ) :
    ∑ i, velocity P D T r (U i) (A (U i)) = weight Λ c r • a := by
  have neg (x : M) : ∑ i, ⟪A (U i),x⟫_ℝ • U i = (-A) x := by
    simp only [skew, neg_smul, Finset.sum_neg_distrib, frame, LinearMap.neg_apply]
  have first := contract U E e P proj D A (-A) neg
  have second := contract U E e P proj (D.comp A) LinearMap.id LinearMap.id frame
  have third := contract U E e P proj T A (-A) neg
  simp only [LinearMap.neg_apply, map_neg, Finset.sum_neg_distrib,
    kinetic, adjoint, LinearMap.id_apply, LinearMap.comp_apply] at first second third
  rw [show (∑ i, velocity P D T r (U i) (A (U i))) =
      (3*r) • ∑ i, (D (U i) (P (A (U i))) - D (A (U i)) (P (U i))) -
      r^2 • ∑ i, T (U i) (P (A (U i))) by
        simp only [velocity, Finset.sum_sub_distrib, ← Finset.smul_sum]]
  rw [Finset.sum_sub_distrib, first, second, third]
  unfold weight
  module

end Trace

section Colors

/-- The anticommutator contribution is strictly positive in a nonzero
color. We only need the resulting strict inequality 4Λ > c. -/
theorem isolated {Λ c : ℝ} (hc : 0 < c) (hk : c < 4*Λ) :
    (0 < weight Λ c 1 ∧ weight Λ c 1 ≠ weight Λ c 2 ∧
        weight Λ c 1 ≠ weight Λ c 3) ∨
    (0 < weight Λ c 2 ∧ weight Λ c 2 ≠ weight Λ c 1 ∧
        weight Λ c 2 ≠ weight Λ c 3) := by
  unfold weight
  by_cases h : 6*1*Λ - 1^2*c/2 = 6*3*Λ - 3^2*c/2
  · right
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · left
    exact ⟨by linarith, by linarith, h⟩

/-- Interpolate one coordinate by a linear combination of the
first three positive powers. No zeroth power is required. -/
theorem interpolate {a b d : ℝ} (ha : 0 < a) (hab : a ≠ b) (had : a ≠ d) :
    ∃ p q r : ℝ, p*a + q*a^2 + r*a^3 = 1 ∧
      p*b + q*b^2 + r*b^3 = 0 ∧ p*d + q*d^2 + r*d^3 = 0 := by
  let t := a*(a-b)*(a-d)
  have ht : t ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne' (sub_ne_zero.mpr hab))
    (sub_ne_zero.mpr had)
  refine ⟨b*d/t,-(b+d)/t,1/t,?_,?_,?_⟩
  · field_simp
    unfold t
    ring
  · field_simp
    ring
  · field_simp
    ring

end Colors

section Endpoints

variable (L : G →ₗ[ℝ] G →ₗ[ℝ] G)
  (W : Submodule ℝ (I → G))

/-- If every color is available with a scalar weight, the commutator
on an internal coordinate multiplies these weights. -/
def Supplies (W : Submodule ℝ (I → G)) (p : I → ℝ) : Prop :=
  ∀ c : G, (fun i => p i • c) ∈ W

variable (e : J → G) {c : ℝ} (hc : 0 < c)
  (cas : ∀ a, ∑ j, L (e j) (L a (e j)) = c • a)
  (br : ∀ f ∈ W, ∀ g ∈ W, (fun i => L (f i) (g i)) ∈ W)

omit [Fintype I] in
include hc cas br in
theorem product {p q : I → ℝ} (hp : Supplies W p) (hq : Supplies W q) :
    Supplies W (p*q) := by
  intro a
  have h : ∑ j, (fun i => L (p i • e j) (q i • L a (e j))) ∈ W :=
    W.sum_mem fun j _ => br _ (hp _) _ (hq _)
  convert W.smul_mem c⁻¹ h using 1
  funext i
  simp only [Pi.mul_apply, Pi.smul_apply, Finset.sum_apply, map_smul,
    LinearMap.smul_apply, ← Finset.smul_sum, cas]
  simp only [← mul_smul]
  congr 1
  field_simp

variable (Z : I → M)
  (constant : ∀ a : G, (fun _ : I => a) ∈ W)
  (linear : ∀ u : M, Supplies W (fun i => ⟪Z i,u⟫_ℝ))

omit [Fintype I] in
include constant linear in
private theorem separatePair (i j : I) (h : Z i ≠ Z j) :
    ∃ p : I → ℝ, p i = 1 ∧ p j = 0 ∧ Supplies W p := by
  let v := Z i - Z j
  have hv : ⟪v,v⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
  refine ⟨fun l => (⟪v,v⟫_ℝ)⁻¹ * (⟪Z l,v⟫_ℝ - ⟪Z j,v⟫_ℝ), ?_, by simp, ?_⟩
  · have eq : ⟪Z i,v⟫_ℝ - ⟪Z j,v⟫_ℝ = ⟪v,v⟫_ℝ := (inner_sub_left ..).symm
    dsimp only
    rw [eq, inv_mul_cancel₀ hv]
  · intro a
    convert W.smul_mem (⟪v,v⟫_ℝ)⁻¹ (W.sub_mem (linear v a)
      (constant (⟪Z j,v⟫_ℝ • a))) using 1
    funext l
    simp [Pi.smul_apply, sub_smul, mul_smul]

omit [Fintype I] in
include hc cas br constant linear in
private theorem separateFinset (inj : Function.Injective Z) (i : I) (s : Finset I)
    (hi : i ∉ s) : ∃ p : I → ℝ, p i = 1 ∧ (∀ j ∈ s, p j = 0) ∧ Supplies W p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, rfl, by simp, fun a => by simpa using constant a⟩
  | @insert j s hj ih =>
    obtain ⟨hij, his⟩ := by simpa using hi
    obtain ⟨p, pi, ps, pw⟩ := ih his
    obtain ⟨q, qi, qj, qw⟩ := separatePair W Z constant linear i j (inj.ne hij)
    refine ⟨p*q, by simp [pi, qi], ?_, product L W e hc cas br pw qw⟩
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simp [qj]
    · simp [ps l hl]

include hc cas br constant linear in
/-- At distinct endpoints the fields obtained on the internal
coordinate have all independent values. -/
theorem separate (inj : Function.Injective Z) : W = ⊤ := by
  classical
  apply top_unique
  intro f _
  have g (i : I) : (fun j => if i = j then f i else (0 : G)) ∈ W := by
    obtain ⟨p,pi,ps,pw⟩ := separateFinset L W e hc cas br Z constant linear inj i
      (Finset.univ.erase i) (Finset.notMem_erase i _)
    convert pw (f i) using 1
    funext j
    by_cases h : i = j
    · subst j
      simp [pi]
    · simp [h, ps j (by simp [Ne.symm h])]
  convert W.sum_mem (t := Finset.univ) (fun i _ => g i) using 1
  funext j
  simp [Finset.sum_apply]

end Endpoints

end YMMassGap.Shift.Staples
