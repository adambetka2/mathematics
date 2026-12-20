module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
@[expose] public section
noncomputable section
namespace Wave3.Long
open Matrix
open scoped MatrixOrder
abbrev Mat (n m : ℕ) (R : Type) := Matrix (Fin n) (Fin m) R
def cast {n m : ℕ} (X : Mat n m ℤ) : Mat n m ℝ := X.map (Int.castRingHom ℝ)

def basis : Mat 6 10 ℤ :=
  Matrix.of ![![1, 1, 0, 0, 0, 0, 0, 0, 0, -8],
  ![0, 0, 1, 0, 0, 0, 0, 1, 0, -8],
  ![1, 0, 0, 1, 0, 0, 0, 0, 0, 2],
  ![0, 0, 0, 0, 1, 1, 0, 0, 0, -8],
  ![0, 0, 0, 0, 1, 0, 1, 0, 0, 2],
  ![0, 0, 0, 0, 0, 0, 0, 1, 1, 2]]

def quadrics : Mat 4 10 ℤ :=
  Matrix.of ![![1, -1, 0, -1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, -1, -1, 0, 0, 0],
  ![0, 0, -1, 0, 0, 0, 0, 1, -1, 0],
  ![0, 8, 8, -2, 0, 8, -2, 0, -2, 1]]

def metric : Mat 6 6 ℤ :=
  Matrix.of ![![37, -11, 48, -11, 24, 0],
  ![-11, 37, 24, -11, 0, 48],
  ![48, 24, 456, 0, 24, 24],
  ![-11, -11, 0, 37, 48, 24],
  ![24, 0, 24, 48, 456, 24],
  ![0, 48, 24, 24, 24, 456]]

def seed : Mat 10 10 ℤ :=
  Matrix.of ![![589, 85, 13, 504, 37, -11, 48, 37, 24, 456],
  ![85, 37, -11, 48, 13, -11, 24, -11, 0, 24],
  ![13, -11, 37, 24, -11, -11, 0, 85, 48, 24],
  ![504, 48, 24, 456, 24, 0, 24, 48, 24, 432],
  ![37, 13, -11, 24, 589, 85, 504, 37, 48, 456],
  ![-11, -11, -11, 0, 85, 37, 48, 13, 24, 24],
  ![48, 24, 0, 24, 504, 48, 456, 24, 24, 432],
  ![37, -11, 85, 48, 37, 13, 24, 589, 504, 456],
  ![24, 0, 48, 24, 48, 24, 24, 504, 456, 432],
  ![456, 24, 24, 432, 456, 24, 432, 456, 432, 2016]]

def slot : Fin 21 → Fin 6 × Fin 6 :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)]

def curv : Fin 20 → (Fin 4 × Fin 4) × Fin 4 × Fin 4 :=
  ![((0, 1), (0, 1)), ((0, 1), (0, 2)), ((0, 1), (0, 3)), ((0, 1), (1, 2)), ((0, 1), (1, 3)), ((0, 1), (2, 3)), ((0, 2), (0, 2)), ((0, 2), (0, 3)), ((0, 2), (1, 2)), ((0, 2), (1, 3)), ((0, 2), (2, 3)), ((0, 3), (0, 3)), ((0, 3), (1, 3)), ((0, 3), (2, 3)), ((1, 2), (1, 2)), ((1, 2), (1, 3)), ((1, 2), (2, 3)), ((1, 3), (1, 3)), ((1, 3), (2, 3)), ((2, 3), (2, 3))]

def face : Fin 4 → Fin 4 → Fin 10 :=
  ![![0, 1, 2, 3], ![1, 4, 5, 6], ![2, 5, 7, 8], ![3, 6, 8, 9]]


/-- Entries in the 21 symmetric coordinates on the six-dimensional support. -/
def weights : Fin 21 → ℝ := fun t => metric (slot t).1 (slot t).2

def cross (a b : Fin 6) (i j k l : Fin 4) : ℤ :=
  basis a (face i k) * basis b (face j l) - basis a (face i l) * basis b (face j k)

/-- Restricted Gauss map, with one Bianchi-dependent entry omitted. -/
def gauss : Mat 20 21 ℤ := Matrix.of fun r t =>
  let ((i,j),(k,l)) := curv r
  let (a,b) := slot t
  cross a b i j k l + (if a = b then 0 else cross b a i j k l)

def GramCertificate : Prop :=
  seed = basisᵀ * metric * basis ∧
  (∀ i j k l, seed (face i j) (face k l) = seed (face i k) (face j l)) ∧
  (cast seed).PosSemidef ∧ (cast seed).rank = 6 ∧
  (∀ u, (cast seed) *ᵥ u = 0 ↔ ∃ z, (cast quadrics)ᵀ *ᵥ z = u) ∧
  Function.Injective ((cast quadrics)ᵀ).mulVec ∧
  Function.Surjective (cast gauss).mulVec ∧
  (∀ t, (cast gauss) *ᵥ t = 0 ↔ ∃ c : ℝ, t = c • weights)

def jacobian (x : Fin 4 → ℂ) : Mat 4 4 ℂ := Matrix.of fun i j =>
  ∑ r : Fin 4, (if r = j then 2 else 1) * (quadrics i (face j r) : ℂ) * x r

def Regular : Prop :=
  ∀ x : Fin 4 → ℂ, fderiv ℂ (fun y => (jacobian y).det) x = 0 → x = 0
end Wave3.Long
