module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Center
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# The branch count for reconstruction from plaquettes

The ranks can be transcendence degrees capped above the size of the
patch. The input bounds concern one group element and one conjugation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace YMMassGap.Shift.Reconstruct

variable {G : Type*} [Group G]

def act (x a : G) := x * a * x⁻¹
def face (x y b a : G) := (x*b)⁻¹ * (y*a)

theorem normalize (x y b a r s : G) :
    face x y (b*r) (a*s) = r⁻¹ * face x y b a * s := by
  unfold face
  group

/-- Two observed paths coincide in the target frame precisely when
their changes in the source frame agree. -/
theorem compare (x y b a p q u v : G) :
    face (p*x) (q*y) (v*b) (u*a) = face x y b a ↔ p * act x v = q * act y u := by
  unfold act face
  constructor
  · intro h
    have hh := congrArg (fun z => p*x*(v*b) * z * (y*a)⁻¹) h
    group at hh ⊢
    exact hh.symm
  · intro h
    have hh := congrArg (fun z => (p*x*(v*b))⁻¹ * z * (y*a)) h
    group at hh ⊢
    exact hh.symm

theorem central (x : G) {a : G} (h : a ∈ Subgroup.center G) : act x a = a := by
  rw [act, (Subgroup.mem_center_iff.mp h) x]
  group

/-- The remaining freedom is a flat center cochain. -/
theorem remaining (x y b a p q u v : G)
    (hu : u ∈ Subgroup.center G) (hv : v ∈ Subgroup.center G) :
    face (p*x) (q*y) (v*b) (u*a) = face x y b a ↔ p * v = q * u := by
  rw [compare, central x hv, central y hu]

def add (S : Subgroup G) (x : G) : Subgroup G :=
  S ⊔ Subgroup.closure ({x} : Set G)

theorem add_le (S : Subgroup G) (x : G) : S ≤ add S x := le_sup_left
theorem add_mem (S : Subgroup G) (x : G) : x ∈ add S x :=
  Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_singleton _))

structure Ranks (G : Type*) [Group G] where
  D : ℝ
  dim : G → ℝ
  rk : Subgroup G → ℝ
  nonneg : ∀ a, 0 ≤ dim a
  zero : ∀ a, dim a = 0 → a ∈ Subgroup.center G
  element : ∀ S x, rk (add S x) ≤ rk S + D
  stratum : ∀ S x, rk (add S x) ≤ rk S + 3/2 * dim x
  orbit : ∀ (S : Subgroup G) x a, a ∈ S → act x a ∈ S →
                               rk (add S x) ≤ rk S + D - dim a

variable (R : Ranks G)

private theorem known (S : Subgroup G) {x b : G} (hx : x ∈ S) (hb : b ∈ S) :
    act x b ∈ S := S.mul_mem (S.mul_mem hx hb) (S.inv_mem hx)

private theorem solve (S : Subgroup G) {x b p q y a : G}
    (hx : x ∈ S) (hb : b ∈ S) (hp : p ∈ S) (hq : q ∈ S)
    (h : p * act x b = q * act y a) : act y a ∈ S := by
  have hh : q⁻¹ * (p * act x b) ∈ S := S.mul_mem (S.inv_mem hq)
    (S.mul_mem hp (known S hx hb))
  simpa only [h, inv_mul_cancel_left] using hh

private theorem recover (S : Subgroup G) {x b p q y a : G}
    (hx : x ∈ S) (hy : y ∈ S) (hb : b ∈ S) (hp : p ∈ S) (hq : q ∈ S)
    (h : p * act x b = q * act y a) : a ∈ S := by
  have hh := known S (S.inv_mem hy) (solve S hx hb hp hq h)
  simpa only [act, inv_inv, inv_mul_cancel_left, inv_mul_cancel_right,
    mul_assoc, inv_mul_cancel, mul_one] using hh

theorem pair (S : Subgroup G) {x b p q y a : G}
    (ha : a ∈ S) (hb : b ∈ S) (hp : p ∈ S) (hq : q ∈ S)
    (h : p * act x b = q * act y a) :
    ∃ T : Subgroup G, S ≤ T ∧ x ∈ T ∧ y ∈ T ∧
        R.rk T ≤ R.rk S + 2*R.D - (R.dim a+R.dim b)/2 := by
  rcases le_total (R.dim b) (R.dim a) with hs | hs
  · have l := add_le S x
    have r := add_le (add S x) y
    have hk := solve (add S x) (add_mem S x) (l hb) (l hp) (l hq) h
    exact ⟨_, l.trans r, r (add_mem S x), add_mem _ _,
      by linarith only [hs, R.element S x, R.orbit (add S x) y a (l ha) hk]⟩
  · have l := add_le S y
    have r := add_le (add S y) x
    have hk := solve (add S y) (add_mem S y) (l ha) (l hq) (l hp) h.symm
    exact ⟨_, l.trans r, add_mem _ _, r (add_mem S y),
      by linarith only [hs, R.element S y, R.orbit (add S y) x b (l hb) hk]⟩


abbrev Axis := Fin 4

variable (S : Subgroup G) (O B : Axis → Axis → G) (a : Axis → G)

def Independent : Prop :=
  ∀ T : Subgroup G, S ≤ T → (∀ i j, i ≠ j → O i j ∈ T) →
       R.rk S + 12*R.D ≤ R.rk T

variable (base : ∀ i j, i ≠ j → B i j ∈ S)
  (eqn : ∀ i j, i ≠ j → B i j * act (O i j) (a j) =
                              B j i * act (O j i) (a i))
  (ind : Independent R S O)

include base eqn ind in
private theorem first (h : R.dim (a 1) ≤ R.dim (a 0)) :
    R.dim (a 0) = 0 := by
  let T₁ := add S (O 0 1)
  let T₂ := add T₁ (O 1 0)
  let T₃ := add T₂ (a 1)
  let T₄ := add T₃ (a 2)
  let T₅ := add T₄ (a 3)
  have l₁ : S ≤ T₁ := add_le _ _
  have l₂ : T₁ ≤ T₂ := add_le _ _
  have l₃ : T₂ ≤ T₃ := add_le _ _
  have l₄ : T₃ ≤ T₄ := add_le _ _
  have l₅ : T₄ ≤ T₅ := add_le _ _
  have l : S ≤ T₅ := le_trans l₁ (le_trans l₂ (le_trans l₃ (le_trans l₄ l₅)))
  have o01 : O 0 1 ∈ T₅ := l₅ (l₄ (l₃ (l₂ (add_mem _ _))))
  have o10 : O 1 0 ∈ T₅ := l₅ (l₄ (l₃ (add_mem _ _)))
  have a1 : a 1 ∈ T₅ := l₅ (l₄ (add_mem _ _))
  have a2 : a 2 ∈ T₅ := l₅ (add_mem _ _)
  have a3 : a 3 ∈ T₅ := add_mem _ _
  have a0 : a 0 ∈ T₅ := recover T₅ o01 o10 a1
    (l (base 0 1 (by decide))) (l (base 1 0 (by decide))) (eqn 0 1 (by decide))
  have cost : R.rk T₅ ≤ R.rk S + 2*R.D +
      3/2 * (R.dim (a 1) + R.dim (a 2) + R.dim (a 3)) := by
    have q₁ : R.rk T₁ ≤ R.rk S + R.D := R.element S _
    have q₂ : R.rk T₂ ≤ R.rk T₁ + R.D := R.element T₁ _
    have q₃ : R.rk T₃ ≤ R.rk T₂ + 3/2 * R.dim (a 1) := R.stratum T₂ _
    have q₄ : R.rk T₄ ≤ R.rk T₃ + 3/2 * R.dim (a 2) := R.stratum T₃ _
    have q₅ : R.rk T₅ ≤ R.rk T₄ + 3/2 * R.dim (a 3) := R.stratum T₄ _
    linarith only [q₁, q₂, q₃, q₄, q₅]
  obtain ⟨S1, p1, o02, o20, c1⟩ := pair R T₅
    (a0) (a2)
    (l (base 0 2 (by decide)))
    (l (base 2 0 (by decide))) (eqn 0 2 (by decide))
  obtain ⟨S2, p2, o03, o30, c2⟩ := pair R S1
    (p1 (a0)) (p1 (a3))
    (p1 (l (base 0 3 (by decide))))
    (p1 (l (base 3 0 (by decide)))) (eqn 0 3 (by decide))
  obtain ⟨S3, p3, o12, o21, c3⟩ := pair R S2
    (p2 (p1 (a1))) (p2 (p1 (a2)))
    (p2 (p1 (l (base 1 2 (by decide)))))
    (p2 (p1 (l (base 2 1 (by decide))))) (eqn 1 2 (by decide))
  obtain ⟨S4, p4, o13, o31, c4⟩ := pair R S3
    (p3 (p2 (p1 (a1)))) (p3 (p2 (p1 (a3))))
    (p3 (p2 (p1 (l (base 1 3 (by decide))))))
    (p3 (p2 (p1 (l (base 3 1 (by decide)))))) (eqn 1 3 (by decide))
  obtain ⟨S5, p5, o23, o32, c5⟩ := pair R S4
    (p4 (p3 (p2 (p1 (a2))))) (p4 (p3 (p2 (p1 (a3)))))
    (p4 (p3 (p2 (p1 (l (base 2 3 (by decide)))))))
    (p4 (p3 (p2 (p1 (l (base 3 2 (by decide))))))) (eqn 2 3 (by decide))
  have all : ∀ i j, i ≠ j → O i j ∈ S5 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | exact p5 (p4 (p3 (p2 (p1 (o01)))))
      | exact p5 (p4 (p3 (p2 (p1 (o10)))))
      | exact p5 (p4 (p3 (p2 (o02))))
      | exact p5 (p4 (p3 (p2 (o20))))
      | exact p5 (p4 (p3 (o03)))
      | exact p5 (p4 (p3 (o30)))
      | exact p5 (p4 (o12))
      | exact p5 (p4 (o21))
      | exact p5 (o13)
      | exact p5 (o31)
      | exact o23
      | exact o32
  have bound := ind S5 (((((l.trans p1).trans p2).trans p3).trans p4).trans p5) all
  linarith only [bound, cost, c1, c2, c3, c4, c5, h, R.nonneg (a 0)]

include base eqn ind in
/-- The six equalities force all four changes of the last links into
the center, provided the twelve earlier links are generic over the
subgroup containing the twelve earlier changes. -/
theorem rigidity (i : Axis) : a i ∈ Subgroup.center G := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset Axis)
    (fun z => R.dim (a z)) Finset.univ_nonempty
  let σ := Equiv.swap (0 : Axis) j
  have sm : σ 0 = j := by simp [σ]
  have hi : Independent R S (fun x y => O (σ x) (σ y)) := by
    intro T ht ho
    apply ind T ht
    intro p q hpq
    simpa using ho (σ.symm p) (σ.symm q) (σ.symm.injective.ne hpq)
  have e := first R S (fun x y => O (σ x) (σ y)) (fun x y => B (σ x) (σ y))
    (fun x => a (σ x)) (fun _ _ h => base _ _ (σ.injective.ne h))
    (fun _ _ h => eqn _ _ (σ.injective.ne h)) hi
    (by rw [sm]; exact hj _ (Finset.mem_univ _))
  rw [sm] at e
  apply R.zero
  exact le_antisymm ((hj i (Finset.mem_univ _)).trans_eq e) (R.nonneg _)

end YMMassGap.Shift.Reconstruct
