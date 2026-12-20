module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Abel

/-!
# An integrated estimate from pairs of transverse rotations

The space of smooth functions with its real weighted L² norm need not
be complete. Operators below are linear on that common space. The
hypotheses concern individual rotations and their Lie brackets.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open scoped InnerProductSpace

namespace YMMassGap.Shift.Bracket

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {E C T : Type*} [Fintype E] [Fintype C] [Fintype T]

abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] := H →ₗ[ℝ] H

def comm (A B : Op H) (f : H) := A (B f) - B (A f)

/-- The only contribution is from the common link. The private operators
on separate stencils commute with each other and the common rotations. -/
theorem shared (A B X Y : Op H) (f : H)
    (h : A (B f) = B (A f)) (h' : A (Y f) = Y (A f)) (h'' : B (X f) = X (B f)) :
    comm (A - X) (B - Y) f = comm X Y f := by
  simp only [comm, LinearMap.sub_apply, map_sub, h, h', h'']
  abel

def energy (X : E → C → Op H) (f : H) := ∑ e, ∑ a, ‖X e a f‖ ^ 2
def bending (X : E → C → Op H) (f : H) := ∑ e, ∑ a, energy X (X e a f)
def face (Z : E → T → C → Op H) (f : H) := (∑ e, ∑ j, ∑ a, ‖Z e j a f‖ ^ 2) / 2

/-- The factor 4 comes from the four unit-speed links, and the last
bound is the upper second derivative of the negative log density. -/
structure Rotation (X : E → C → Op H) (M : ℝ) (Z : Op H) where
  adj : Op H
  parts : ∀ u v, ⟪Z u, v⟫_ℝ = ⟪u, adj v⟫_ℝ
  length : ∀ u, ‖Z u‖ ^ 2 ≤ 4 * energy X u
  curvature : ∀ u, ⟪comm Z adj u, u⟫_ℝ ≤ M * ‖u‖ ^ 2

variable {M c : ℝ} {X : E → C → Op H} {Z : E → T → C → Op H}

theorem Rotation.bound {A : Op H} (h : Rotation X M A) (u : H) :
    ‖h.adj u‖ ^ 2 ≤ 4 * energy X u + M * ‖u‖ ^ 2 := by
  have he : ⟪comm A h.adj u, u⟫_ℝ = ‖h.adj u‖ ^ 2 - ‖A u‖ ^ 2 := by
    rw [comm, inner_sub_left, h.parts, real_inner_self_eq_norm_sq, real_inner_comm (x := u),
      ← h.parts, real_inner_self_eq_norm_sq]
  linarith only [h.curvature u, h.length u, he]

section Color
variable [DecidableEq C] (L : C → C → C → ℝ)

def Casimir (c : ℝ) : Prop :=
  ∀ i j, ∑ a, ∑ b, L a b i * L a b j = if i = j then c else 0

def LieFrame (L : C → C → C → ℝ) (X : E → C → Op H) : Prop :=
  ∀ e a b f, comm (X e a) (X e b) f = ∑ i, L a b i • X e i f

theorem color (hc : Casimir L c) (u : C → H) :
    (∑ a, ∑ b, ‖∑ i, L a b i • u i‖ ^ 2) = c * ∑ i, ‖u i‖ ^ 2 := by
  have he (a b) : ‖∑ i, L a b i • u i‖ ^ 2 =
      ∑ i, ∑ j, L a b i * L a b j * ⟪u i, u j⟫_ℝ := by
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, mul_assoc]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [real_inner_comm (u i)]
  simp_rw [he]
  let w (a b : C × C) := L a.1 a.2 b.1 * L a.1 a.2 b.2 * ⟪u b.1, u b.2⟫_ℝ
  have h := Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := w)
  simp only [Fintype.sum_prod_type, w] at h
  rw [h]
  simp only [← Finset.sum_mul, hc _ _, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, real_inner_self_eq_norm_sq, Finset.mul_sum]

omit [Fintype E] in
private theorem commute_sum (hc : Casimir L c) (hx : LieFrame L X)
    (e : E) (f : H) (D : Op H) :
    (∑ a, ∑ b, ‖D (comm (X e a) (X e b) f)‖ ^ 2) =
       c * ∑ a, ‖D (X e a f)‖ ^ 2 := by
  simp only [hx _ _ _ _, map_sum, map_smul]
  exact color L hc _

private theorem comm_energy (hc : Casimir L c) (hx : LieFrame L X)
    (e : E) (f : H) :
    (∑ a, ∑ b, energy X (comm (X e a) (X e b) f)) =
       c * ∑ a, energy X (X e a f) := by
  let w (ab pq : E × C) := X ab.1 ab.2 (X pq.1 pq.2 f)
  let A (p : C × C) (q : E × C) := ‖X q.1 q.2 (comm (X e p.1) (X e p.2) f)‖ ^ 2
  have h := Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := A)
  simp only [Fintype.sum_prod_type, A] at h
  have h' := Finset.sum_comm (s := (Finset.univ : Finset (E × C))) (t := Finset.univ)
    (f := fun q a => ‖w q (e,a)‖ ^ 2)
  simp only [Fintype.sum_prod_type, w] at h'
  unfold energy
  rw [h]
  simp_rw [commute_sum L hc hx]
  simp only [← Finset.mul_sum, h']

omit [DecidableEq C] in
private theorem basic {A B : Op H} (ha : Rotation X M A) (hb : Rotation X M B)
    (f s : H) (t : ℝ) :
    2*t*⟪comm A B f, s⟫_ℝ ≤ ‖A f‖^2 + ‖B f‖^2 +
      t^2*(8*energy X s + 2*M*‖s‖^2) := by
  have p := sq_nonneg ‖B f - t • ha.adj s‖
  have q := sq_nonneg ‖A f + t • hb.adj s‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at p
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at q
  rw [comm, inner_sub_left, ha.parts (B f) s, hb.parts (A f) s]
  have r := mul_le_mul_of_nonneg_left (add_le_add (ha.bound s) (hb.bound s)) (sq_nonneg t)
  linarith only [p, q, r]

private def skip (a b : C) (x : ℝ) : ℝ := x - if a = b then x else 0

private theorem skipped (x y : C → ℝ) :
    (∑ a, ∑ b, (skip a b (x a) + skip b a (y b))) =
       (Fintype.card C - 1 : ℝ)*((∑ a, x a) + ∑ b, y b) := by
  have aux (z : C → ℝ) :
      ∑ a, ∑ b, skip a b (z a) = (Fintype.card C - 1 : ℝ) * ∑ a, z a := by
    simp [skip, Finset.sum_sub_distrib, Finset.mul_sum, sub_mul]
  simp only [Finset.sum_add_distrib]
  rw [aux, Finset.sum_comm (f := fun a b => skip b a (y b)), aux, mul_add]

omit [Fintype T] in
private theorem pair (hc : Casimir L c) (hx : LieFrame L X)
    (hz : ∀ e j a, Rotation X M (Z e j a)) (e : E) (j k : T)
    (hp : ∀ a b f, comm (Z e j a) (Z e k b) f = comm (X e a) (X e b) f)
    (f : H) (t : ℝ) :
    2*t*(c*∑ a, ‖X e a f‖^2) ≤ (Fintype.card C - 1 : ℝ)*
        ((∑ a, ‖Z e j a f‖^2) + ∑ a, ‖Z e k a f‖^2) +
      t^2*(8*(c*∑ a, energy X (X e a f)) + 2*M*(c*∑ a, ‖X e a f‖^2)) := by
  let s (a b : C) := comm (X e a) (X e b) f
  have hn : ∑ a, ∑ b, ‖s a b‖^2 = c * ∑ a, ‖X e a f‖^2 :=
    commute_sum L hc hx e f (LinearMap.id : Op H)
  have he : ∑ a, ∑ b, energy X (s a b) = c * ∑ a, energy X (X e a f) :=
    comm_energy L hc hx e f
  have hb (a b : C) :
      2*t*‖s a b‖^2 ≤
        (skip a b (‖Z e j a f‖^2) + skip b a (‖Z e k b f‖^2)) +
         t^2*(8*energy X (s a b) + 2*M*‖s a b‖^2) := by
    by_cases hab : a = b
    · subst b
      simp [skip, s, comm, energy]
    · have h := basic (hz e j a) (hz e k b) f (s a b) t
      rw [hp, show comm (X e a) (X e b) f = s a b from rfl, real_inner_self_eq_norm_sq] at h
      simpa only [skip, ite_eq_right hab, ite_eq_right (Ne.symm hab), sub_zero] using h
  have ht := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) fun b _ => hb a b
  rw [← hn, ← he, ← skipped (fun a => ‖Z e j a f‖^2) (fun b => ‖Z e k b f‖^2)]
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using ht

/-- Sum over a cycle of transverse faces. In m dimensions the transverse
index has m−1 elements. Each unoriented plaquette occurs twice in the
definition of the face energy. -/
theorem estimate [Nonempty T] (hc : Casimir L c) (hpos : 0 < c) (hx : LieFrame L X)
    (hz : ∀ e j a, Rotation X M (Z e j a))
    (σ : Equiv.Perm T)
    (hp : ∀ e j a b f, comm (Z e j a) (Z e (σ j) b) f = comm (X e a) (X e b) f)
    (f : H) :
    (Fintype.card T : ℝ) * c * (energy X f)^2 ≤
      32 * (Fintype.card C - 1 : ℝ) * face Z f * (bending X f + M * energy X f / 4) := by
  let n : ℝ := Fintype.card T
  let r : ℝ := Fintype.card C
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos (α := T)
  have he (e : E) (t : ℝ) :
      2*t*(c*∑ a, ‖X e a f‖^2)*n ≤ (r-1)*
          (2*∑ j, ∑ a, ‖Z e j a f‖^2) +
      t^2*(8*(c*∑ a, energy X (X e a f)) + 2*M*(c*∑ a, ‖X e a f‖^2))*n := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      pair L hc hx hz e j (σ j) (hp e j) f t
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ] at hh
    rw [Equiv.sum_comp σ (fun j => ∑ a, ‖Z e j a f‖^2)] at hh
    unfold r n
    linarith only [hh]
  have quad (t : ℝ) :
      0 ≤ (n*c*(8*bending X f + 2*M*energy X f))*(t*t) +
         (-2*n*c*energy X f)*t + 4*(r-1)*face Z f := by
    have ht := Finset.sum_le_sum (s := Finset.univ) fun e _ => he e t
    simp only [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at ht
    unfold face bending energy
    unfold energy at ht
    linarith only [ht]
  have hdisc := discrim_le_zero quad
  unfold discrim at hdisc
  apply le_of_mul_le_mul_left _ (mul_pos hn hpos)
  change n*c*(n*c*energy X f^2) ≤ n*c*(32*(r-1)*face Z f*(bending X f + M*energy X f/4))
  linarith only [hdisc]

end Color
end YMMassGap.Shift.Bracket

