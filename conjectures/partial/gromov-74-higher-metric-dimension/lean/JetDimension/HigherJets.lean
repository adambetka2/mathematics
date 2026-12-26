module

public import JetDimension.Smooth

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}

abbrev Labels (n m : ℕ) := Σ j : Fin m, SymSlotP n (j.val+1+(j.val+1))

def count (n m : ℕ) := ∑ j : Fin m, symDim n (2*(j.val+1))

abbrev Splits (n : ℕ) := List (MI n × MI n)

def indices (u : Fin d → Fin n) : MI n := fun i => (List.ofFn u).count i

def symmetrize (t : SymSlotP n (d+d)) : Splits n :=
  (Finset.univ : Finset (Equiv.Perm (Fin (d+d)))).toList.map fun σ =>
    (indices (fun i : Fin d => repT t (σ (Fin.castAdd d i))),
      indices (fun i : Fin d => repT t (σ (Fin.natAdd d i))))

def components (t : Labels n m) : Splits n := symmetrize t.2

def shift (z : Scalar n ℝ) (α : MI n) : Scalar n ℝ := fun b => z (b+α)

def mean {ι : Type} (L : List ι) (f : ι → ℝ) :=
  (L.length : ℝ)⁻¹ * (L.map f).sum

def pairing (L : Splits n) (z : Jet n (Fin q) ℝ) (α : MI n) :=
  mean L fun s => ∑ r, times (shift (z r) s.1) (shift (z r) s.2) α

abbrev Output (n k : ℕ) (T : Type) := (T × Box n k) → ℝ

variable {T : Type} {O : Set (Space n)}

def formal (R : T → Splits n) (k : ℕ) (z : Jet n (Fin q) ℝ) : Output n k T :=
  fun p => pairing (R p.1) z (coord p.2)

def chart (R : T → Splits n) (p : O) (f : Fin q → O → ℝ) (x : O) (t : T) : ℝ :=
  mean (R t) fun s => ∑ r, lift p (f r) x s.1 * lift p (f r) x s.2

def fromMap (R : T → Splits n) (p x : O) (k : ℕ) (f : Fin q → O → ℝ) : Output n k T :=
  fun y => lift p (fun u => chart R p f u y.1) x (coord y.2)

abbrev SmoothInput (p : O) (q : ℕ) := {f : Fin q → O → ℝ // ∀ r, Smooth p (f r)}

def HigherThreshold : Prop :=
  ∀ n m q : ℕ, 0 < n → 0 < m →
  ∀ O : Set (Space n), IsOpen O → ∀ (p x : O) (k : ℕ),
    let R := components (n := n) (m := m)
    let A := (interior (Set.range (fun f : SmoothInput p q => fromMap R p x k f.val))).Nonempty
    let B := (interior (Set.range (formal (q := q) R k))).Nonempty
    (count n m ≤ q → A ∧ B) ∧ ((q+1)*n*m < k → (A ↔ count n m ≤ q) ∧ (B ↔ count n m ≤ q))

def SecondThreshold : Prop :=
  ∀ n q : ℕ, 0 < n → ∀ O : Set (Space n), IsOpen O → ∀ (p x : O) (k : ℕ),
    let A := (interior (Set.range (fun f : SmoothInput p q => actual p x k f.val))).Nonempty
    let B := (interior (Set.range (observe (n := n) (q := q) k))).Nonempty
    (qThreshold n ≤ q → A ∧ B) ∧
    ((q+1)*n*2 < k → (A ↔ qThreshold n ≤ q) ∧ (B ↔ qThreshold n ≤ q))

end Wave3.JetDimension.Graded
end
