module

public import gromov.quantum.polarization
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring

/-!
# Dissemination by reflections on a cycle of arbitrary even size

quantum/notes/polarization.md §4 and quantum/notes/plaquettes.md §1.
A letter can itself be an entire transverse array. No dyadic condition,
positivity of individual letters or invariance of the word is used.
The input is the two-copy comparison for log partition functions.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Gromov.Quantum.Chessboard

variable {L : ℕ} {A : Type*}

/-- Reflection j ↦ 2m−1−j modulo 2L about the boundary following
the first m letters. Only boundaries up to the antipode are needed. -/
def mirror (m : ℕ) (hm : m ≤ L) (j : Fin (2*L)) : Fin (2*L) :=
  if _hj : j.val < 2*m then ⟨2*m-1-j.val, by omega⟩
  else ⟨2*L+2*m-1-j.val, by omega⟩

theorem involutive (m : ℕ) (hm : m ≤ L) : Function.Involutive (mirror m hm) := by
  intro j
  apply Fin.ext
  have val (i : Fin (2*L)) : (mirror m hm i).val =
      if i.val < 2*m then 2*m-1-i.val else 2*L+2*m-1-i.val := by
    unfold mirror
    split <;> simp_all
  rw [val, val]
  split_ifs <;> omega

def keep (m : ℕ) (hm : m ≤ L) (w : Fin (2*L) → A) (j : Fin (2*L)) :=
  if j.val < m ∨ L+m ≤ j.val then w j else w (mirror m hm j)

def other (m : ℕ) (hm : m ≤ L) (w : Fin (2*L) → A) (j : Fin (2*L)) :=
  if j.val < m ∨ L+m ≤ j.val then w (mirror m hm j) else w j

def Comparison (p : (Fin (2*L) → A) → ℝ) :=
  ∀ w m (hm : m ≤ L), 2*p w ≤ p (keep m hm w) + p (other m hm w)

def excess (p : (Fin (2*L) → A) → ℝ) (w : Fin (2*L) → A) :=
  (2*(L:ℝ))*p w - ∑ j, p (fun _ => w j)

theorem normalized {p : (Fin (2*L) → A) → ℝ} (h : Comparison p) :
    Comparison (excess p) := by
  intro w m hm
  let r := (involutive m hm).toPerm
  let g (j : Fin (2*L)) := p (fun _ => w j)
  have e : (∑ j, p (fun _ => keep m hm w j)) + (∑ j, p (fun _ => other m hm w j)) =
      2 * ∑ j, g j := by
    rw [two_mul (∑ j, g j)]
    conv_rhs => rhs; rw [← Equiv.sum_comp r g]
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold keep other
    split_ifs
    · rfl
    · exact add_comm _ _
  unfold excess
  unfold g at e
  linarith only [e,mul_le_mul_of_nonneg_left (h w m hm) (by positivity : 0 ≤ 2*(L:ℝ))]

theorem constant_max [Fintype A] (hL : 0 < L)
    {p : (Fin (2*L) → A) → ℝ} (h : Comparison p) (w : Fin (2*L) → A) :
    ∃ a : A, p w ≤ p (fun _ => a) := by
  classical
  obtain ⟨u,_,hu⟩ := exists_max_image (univ : Finset (Fin (2*L) → A)) p
    ⟨w,mem_univ w⟩
  have max (v) := hu v (mem_univ v)
  have copy (v) (hv : p u ≤ p v) (m) (hm : m ≤ L) : p u ≤ p (keep m hm v) := by
    linarith only [hv, h v m hm, max (other m hm v)]
  let a := u ⟨0,by omega⟩
  have run (k : ℕ) (hk : k ≤ L) :
      ∃ v, p u ≤ p v ∧ ∀ j : Fin (2*L), j.val ≤ k → v j = a := by
    induction k with
    | zero =>
      refine ⟨u,le_rfl,?_⟩
      intro j hj
      exact congrArg u (Fin.ext (by simp only; omega))
    | succ k ih =>
      obtain ⟨v,hv,eq⟩ := ih (by omega)
      refine ⟨keep (k+1) hk v,copy v hv _ hk,?_⟩
      intro j hj
      unfold keep
      split
      · exact eq j (by omega)
      · apply eq
        unfold mirror
        split <;> simp only <;> omega
  obtain ⟨v,hv,eq⟩ := run L le_rfl
  have flat : keep L le_rfl v = fun _ => a := by
    funext j
    unfold keep
    split
    · exact eq j (by omega)
    · apply eq
      unfold mirror
      split <;> simp only <;> omega
  exact ⟨a,(max w).trans ((copy v hv L le_rfl).trans_eq (congrArg p flat))⟩

theorem disseminate [Fintype A] (hL : 0 < L)
    {p : (Fin (2*L) → A) → ℝ} (h : Comparison p) (w : Fin (2*L) → A) :
    2*(L:ℝ)*p w ≤ ∑ j, p (fun _ => w j) := by
  obtain ⟨a,ha⟩ := constant_max hL (normalized h) w
  have ez : excess p (fun _ => a) = 0 := by
    simp [excess]
  exact sub_nonpos.mp (ha.trans_eq ez)

/-- The diagonal checkerboard uses the same letter on the even tiles,
including those whose representative crosses the chosen seam. -/
def tiles (L : ℕ) (u v : A) (i j : Fin (2*L)) :=
  if (i.val+j.val)%2 = 0 then u else v

theorem balanced (g : A → ℝ) (u v : A) (i : Fin (2*L)) :
    ∑ j, g (tiles L u v i j) = (L:ℝ) * (g u + g v) := by
  let r := (involutive 0 (Nat.zero_le L)).toPerm
  let f (j : Fin (2*L)) := g (tiles L u v i j)
  have pair (j : Fin (2*L)) : f j + f (r j) = g u + g v := by
    change f j + f (mirror 0 (Nat.zero_le L) j) = _
    have val : (mirror 0 (Nat.zero_le L) j).val = 2*L-1-j.val := by simp [mirror]
    unfold f tiles
    rw [val]
    split_ifs <;> first | rfl | exact add_comm _ _ | omega
  have b := sum_congr (s₁ := univ) rfl (fun j _ => pair j)
  rw [sum_add_distrib, Equiv.sum_comp r f] at b
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat] at b
  change ∑ j, f j = _
  linarith only [b]

/-- §4. Disseminate the columns, then the rows of the constant-column
patterns. Only these two families of copy inequalities are required. -/
theorem checkerboard [Fintype A] (hL : 0 < L)
    (p : (Fin (2*L) → Fin (2*L) → A) → ℝ)
    (columns : Comparison p) (rows : Comparison (fun w => p (fun _ => w)))
    (u v : A) :
    p (tiles L u v) ≤ (p (fun _ _ => u) + p (fun _ _ => v)) / 2 := by
  let g (a : A) := p (fun _ _ => a)
  have h (i : Fin (2*L)) : p (fun _ => tiles L u v i) ≤ (g u + g v)/2 := by
    have q := disseminate hL rows (tiles L u v i)
    change 2*(L:ℝ)*p (fun _ => tiles L u v i) ≤ ∑ j, g (tiles L u v i j) at q
    rw [balanced] at q
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < L by positivity)
    linarith only [q]
  have b := (disseminate hL columns (tiles L u v)).trans
    (sum_le_sum (s := univ) fun i _ => h i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat] at b
  exact le_of_mul_le_mul_left b (by positivity)

open Filter Polarization
open scoped Topology

/-- Only three pressures pass to infinite volume for each diagonal cut.
The side lengths and tori may vary with the particular cut and colors.
The two letters false and true encode the two original rows. -/
def Tilt (a b c : ℝ) : Prop :=
  ∃ (l : ℕ → ℕ) (p : ∀ n, (Fin (2*l n) → Fin (2*l n) → Bool) → ℝ),
    (∀ n, 0 < l n) ∧ (∀ n, Comparison (p n)) ∧
    (∀ n, Comparison (fun w => p n (fun _ => w))) ∧
    Tendsto (fun n => p n (tiles (l n) false true)) atTop (𝓝 a) ∧
    Tendsto (fun n => p n (fun _ _ => false)) atTop (𝓝 b) ∧
    Tendsto (fun n => p n (fun _ _ => true)) atTop (𝓝 c)

theorem Tilt.bound {a b c : ℝ} (h : Tilt a b c) : a ≤ (b+c)/2 := by
  obtain ⟨l,p,hl,x,y,ha,hb,hc⟩ := h
  exact le_of_tendsto_of_tendsto ha ((hb.add hc).div_const 2)
    (Eventually.of_forall fun n => checkerboard (hl n) (p n) (x n) (y n) false true)

/-- The six choices of the two axes whose rows are exchanged. -/
structure DiagonalCuts (p : Six A → ℝ) : Prop where
  cut12 : ∀ a b c d e f,
    Tilt (p (a,b,c,d,e,f)) (p (a,b,c,b,c,f)) (p (a,d,e,d,e,f))
  cut13 : ∀ a b c d e f,
    Tilt (p (a,b,c,d,e,f)) (p (a,b,c,a,e,c)) (p (d,b,f,d,e,f))
  cut14 : ∀ a b c d e f,
    Tilt (p (a,b,c,d,e,f)) (p (a,b,c,d,a,b)) (p (e,f,c,d,e,f))
  cut23 : ∀ a b c d e f,
    Tilt (p (a,b,c,d,e,f)) (p (a,a,c,d,e,e)) (p (b,b,c,d,f,f))
  cut24 : ∀ a b c d e f,
    Tilt (p (a,b,c,d,e,f)) (p (a,b,a,d,e,d)) (p (c,b,c,f,e,f))
  cut34 : ∀ a b c d e f,
    Tilt (p (a,b,c,d,e,f)) (p (a,b,b,d,d,f)) (p (a,c,c,e,e,f))

theorem DiagonalCuts.polarized {p : Six A → ℝ} (h : DiagonalCuts p) : Polarized p :=
  ⟨fun _ _ _ _ _ _ => (h.cut12 _ _ _ _ _ _).bound,
   fun _ _ _ _ _ _ => (h.cut13 _ _ _ _ _ _).bound,
   fun _ _ _ _ _ _ => (h.cut14 _ _ _ _ _ _).bound,
   fun _ _ _ _ _ _ => (h.cut23 _ _ _ _ _ _).bound,
   fun _ _ _ _ _ _ => (h.cut24 _ _ _ _ _ _).bound,
   fun _ _ _ _ _ _ => (h.cut34 _ _ _ _ _ _).bound⟩

/-- Inequality (1) from the finite cut estimates and three limits.
The analytical input consists of the tilted partition functions,
their reflection inequalities, and their homogeneous limits. -/
theorem six_pressure {p : Six A → ℝ} (h : DiagonalCuts p) (x : Six A) :
    p x ≤ mean p x := comparison h.polarized x

theorem single_pressure {p : Six A → ℝ} (h : DiagonalCuts p) (s t : A) :
    p (s,t,t,t,t,t) - p (mono t) ≤ (p (mono s) - p (mono t))/6 := by
  have b := six_pressure h (s,t,t,t,t,t)
  unfold mean at b
  linarith only [b]

end Gromov.Quantum.Chessboard
