module

public import ym_mass_gap.torus.grid

/-!
The based commutator probe of stress-divergence.md §4. Direction labels
can include both signs. The array can already be flowed. Equivariance
of the flow itself is a separate geometric statement.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace YMMassGap.StressProbe
open Torus
variable {G X I : Type} [Group G] (d : I → X → X) (U : X × I → G)

def transform (g : X → G) (z : X × I) := g z.1 * U z * (g (d z.2 z.1))⁻¹

def segment : ℕ → X × I → G
  | 0, _ => 1
  | n+1, (x,i) => U (x,i) * segment n (d i x,i)

theorem transport (g : X → G) (n : ℕ) (x : X) (i : I) :
    segment d (transform d U g) n (x,i) =
      g x * segment d U n (x,i) * (g ((d i)^[n] x))⁻¹ := by
  induction n generalizing x with
  | zero => simp [segment]
  | succ n ih =>
    rw [segment,segment,ih,Function.iterate_succ_apply]
    unfold transform
    dsimp only
    group

def square (n : ℕ) := hol (fun i => (d i)^[n]) (segment d U n)

theorem based (comm : ∀ i j, Function.Commute (d i) (d j))
    (g : X → G) (n : ℕ) (x : X) (i j : I) :
    square d (transform d U g) n x i j =
      g x * square d U n x i j * (g x)⁻¹ := by
  have e : (d j)^[n] ((d i)^[n] x) = (d i)^[n] ((d j)^[n] x) :=
    ((comm j i).iterate_iterate n n) x
  unfold square hol
  simp only [transport,e]
  group

def loop (n : ℕ) (x : X) (s : I × I × I) :=
  let a := square d U n x s.1 s.2.1
  let b := square d U n x s.1 s.2.2
  a*b*a⁻¹*b⁻¹

theorem conjugate (comm : ∀ i j, Function.Commute (d i) (d j))
    (g : X → G) (n : ℕ) (x : X) (s : I × I × I) :
    loop d (transform d U g) n x s = g x * loop d U n x s * (g x)⁻¹ := by
  simp only [loop,based d U comm]
  group

variable [TopologicalSpace G] (A : Action G)

def probe (S : Finset (I × I × I)) (n : ℕ) (x : X) :=
  (∑ s ∈ S, A.E (loop d U n x s)) / S.card

theorem invariant (comm : ∀ i j, Function.Commute (d i) (d j))
    (g : X → G) (S : Finset (I × I × I)) (n : ℕ) (x : X) :
    probe d (transform d U g) A S n x = probe d U A S n x := by
  unfold probe
  congr 1
  apply sum_congr rfl
  intro s _
  rw [conjugate d U comm,A.cyc (g x * _) _,← mul_assoc,inv_mul_cancel,one_mul]

theorem abelian (h : ∀ a b : G, a*b = b*a) (S : Finset (I × I × I)) (n : ℕ) (x : X) :
    probe d U A S n x = 0 := by
  have e (a b : G) : a*b*a⁻¹*b⁻¹ = 1 := by rw [h a b]; group
  simp [probe,loop,e,A.one]

def difference {Y : Type} [Fintype Y] (w : Y → ℝ) (left right : Y → X) (Q : X → ℝ) :=
  ∑ y, w y * (Q (right y) - Q (left y))

theorem parity {Y : Type} [Fintype Y] (w : Y → ℝ) (left right : Y → X) (Q : X → ℝ)
    (r : X → X) (σ : Equiv.Perm Y) (sym : ∀ y, w (σ y) = w y)
    (a : ∀ y, r (left y) = right (σ y)) (b : ∀ y, r (right y) = left (σ y)) :
    difference w left right (Q ∘ r) = -difference w left right Q := by
  unfold difference
  rw [← Equiv.sum_comp σ (fun y => w y * (Q (right y) - Q (left y))), ← sum_neg_distrib]
  apply sum_congr rfl
  intro y _
  simp only [Function.comp_apply,a,b,sym]
  ring

end YMMassGap.StressProbe
