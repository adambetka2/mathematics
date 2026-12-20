module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# A local identity for the covariant curl in four dimensions

The incoming link and three-cell arrays have the same size. Two successive
covariant differences factor through the incoming link array at just one
site. We also check the quaternionic curvature block used to obtain a
nonsingular linearization at the flat field.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace YMMassGap.Shift.Curl

abbrev Axis := Fin 4
abbrev Four (V : Type*) := V × V × V × V

section Grid

variable {X V : Type*} [AddCommGroup X] [AddCommGroup V]
  (e : Axis → X) (U : Axis → X → V →+ V)

def diff (i : Axis) (f : X → V) (x : X) : V :=
  U i x (f (x + e i)) - f x

def curl (h : Axis → X → V) (i j : Axis) (x : X) : V :=
  diff e U i (h j) x - diff e U j (h i) x

def next (f : Axis → Axis → X → V) (i j k : Axis) (x : X) : V :=
  diff e U i (f j k) x - diff e U j (f i k) x + diff e U k (f i j) x

def turn (i j : Axis) (x : X) (v : V) : V :=
  U i x (U j (x + e i) v) - U j x (U i (x + e j) v)

def base (z : X) (i j k : Axis) := z - e i - e j - e k

def row (z : X) (i j k : Axis) (a b c : V) : V :=
  let x := base e z i j k
  turn e U i j x c - turn e U i k x b + turn e U j k x a

def incoming (z : X) (h : Axis → X → V) : Four V :=
  (h 0 (z - e 0), h 1 (z - e 1), h 2 (z - e 2), h 3 (z - e 3))

def block (z : X) (a : Four V) : Four V :=
  (row e U z 1 2 3 a.2.1 a.2.2.1 a.2.2.2,
   -row e U z 0 2 3 a.1 a.2.2.1 a.2.2.2,
   row e U z 0 1 3 a.1 a.2.1 a.2.2.2,
   -row e U z 0 1 2 a.1 a.2.1 a.2.2.1)

def measureAt (z : X) (f : Axis → Axis → X → V) : Four V :=
  (next e U f 1 2 3 (base e z 1 2 3), -next e U f 0 2 3 (base e z 0 2 3),
   next e U f 0 1 3 (base e z 0 1 3), -next e U f 0 1 2 (base e z 0 1 2))

theorem tip (z : X) (i j k : Axis) (h : Axis → X → V) :
    next e U (curl e U h) i j k (base e z i j k) =
    row e U z i j k (h i (z - e i)) (h j (z - e j)) (h k (z - e k)) := by
  have hi : ∀ a b c : Axis, base e z a b c + e a + e b = z - e c := by
    intros
    unfold base
    abel
  have hc : base e z i j k + e j + e i = z - e k := by unfold base; abel
  have hd : base e z i j k + e i + e k = z - e j := by unfold base; abel
  have he : base e z i j k + e k + e i = z - e j := by unfold base; abel
  have hf : base e z i j k + e j + e k = z - e i := by unfold base; abel
  have hg : base e z i j k + e k + e j = z - e i := by unfold base; abel
  simp only [next, curl, diff, row, turn, map_sub, hi i j k, hc, hd, he, hf, hg]
  abel

theorem square_at_tip (z : X) (h : Axis → X → V) :
    measureAt e U z (curl e U h) = block e U z (incoming e z h) := by
  simp only [measureAt, block, incoming, tip]

/-- At one nonsingular block, the nearby curl determines all four incoming
variations. The hypotheses do not require any equation elsewhere. -/
theorem local_unique {z : X} (inj : Function.Injective (block e U z))
    {h g : Axis → X → V} (same : measureAt e U z (curl e U h) =
                                  measureAt e U z (curl e U g)) :
    incoming e z h = incoming e z g := by
  rw [square_at_tip, square_at_tip] at same
  exact inj same

theorem injective_curl (inj : ∀ z, Function.Injective (block e U z)) :
    Function.Injective (curl e U) := by
  intro h g same
  have hm (z : X) := local_unique e U (inj z) (congrArg (measureAt e U z) same)
  funext i x
  suffices hh : h i (x + e i - e i) = g i (x + e i - e i) by simpa using hh
  simp only [incoming, Prod.mk.injEq] at hm
  fin_cases i
  · exact (hm (x + e 0)).1
  · exact (hm (x + e 1)).2.1
  · exact (hm (x + e 2)).2.2.1
  · exact (hm (x + e 3)).2.2.2

end Grid

section Principal

variable {V : Type*} [AddCommGroup V] (P Q R : V →+ V)

def spin (a : Four V) : Four V :=
  (-P a.2.1 - Q a.2.2.1 - R a.2.2.2,
   P a.1 - R a.2.2.1 + Q a.2.2.2,
   Q a.1 + R a.2.1 - P a.2.2.2,
   R a.1 - Q a.2.1 + P a.2.2.1)

def casimir (a : V) : V := P (P a) + Q (Q a) + R (R a)

theorem spin_square
    (pq : ∀ v, P (Q v) = Q (P v) + R v)
    (qr : ∀ v, Q (R v) = R (Q v) + P v)
    (rp : ∀ v, R (P v) = P (R v) + Q v) (a : Four V) :
    spin P Q R (spin P Q R a) = spin P Q R a -
      (casimir P Q R a.1, casimir P Q R a.2.1,
        casimir P Q R a.2.2.1, casimir P Q R a.2.2.2) := by
  simp only [spin, casimir, map_sub, map_neg, map_add, pq, qr, rp]
  simp only [Prod.mk_sub_mk, Prod.mk.injEq]
  exact ⟨by abel, by abel, by abel, by abel⟩

theorem spin_injective
    (pq : ∀ v, P (Q v) = Q (P v) + R v)
    (qr : ∀ v, Q (R v) = R (Q v) + P v)
    (rp : ∀ v, R (P v) = P (R v) + Q v)
    (inv : Function.Injective (casimir P Q R)) :
    Function.Injective (spin P Q R) := by
  intro x y he
  have eq := congrArg (spin P Q R) he
  rw [spin_square P Q R pq qr rp, spin_square P Q R pq qr rp, he] at eq
  have h := sub_right_inj.mp eq
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (inv h.1) (Prod.ext (inv h.2.1) (Prod.ext (inv h.2.2.1) (inv h.2.2.2)))

end Principal

section Compact

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A compact triple with no fixed vector gives an invertible block on
one-forms in finite dimension. Only skewness of the generators and the
bracket equations enter this calculation. -/
theorem principal (P Q R : V →+ V)
    (pq : ∀ v, P (Q v) = Q (P v) + R v)
    (qr : ∀ v, Q (R v) = R (Q v) + P v)
    (rp : ∀ v, R (P v) = P (R v) + Q v)
    (hp : ∀ u v, ⟪u, P v⟫_ℝ = -⟪P u, v⟫_ℝ)
    (hq : ∀ u v, ⟪u, Q v⟫_ℝ = -⟪Q u, v⟫_ℝ)
    (hr : ∀ u v, ⟪u, R v⟫_ℝ = -⟪R u, v⟫_ℝ)
    (cent : ∀ u, P u = 0 → Q u = 0 → R u = 0 → u = 0) :
    Function.Injective (spin P Q R) := by
  apply spin_injective P Q R pq qr rp
  intro u v he
  let w := u - v
  have hw : casimir P Q R w = 0 := by
    unfold casimir at he ⊢
    simp only [w, map_sub]
    rw [sub_add_sub_comm, sub_add_sub_comm, he, sub_self]
  have e : ⟪w, casimir P Q R w⟫_ℝ = 0 := by rw [hw, inner_zero_right]
  simp only [casimir, inner_add_right, hp w (P w), hq w (Q w), hr w (R w),
    real_inner_self_eq_norm_sq] at e
  apply sub_eq_zero.mp
  apply cent w
  · apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖Q w‖, sq_nonneg ‖R w‖]
  · apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖P w‖, sq_nonneg ‖R w‖]
  · apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖Q w‖, sq_nonneg ‖P w‖]

end Compact

end YMMassGap.Shift.Curl
