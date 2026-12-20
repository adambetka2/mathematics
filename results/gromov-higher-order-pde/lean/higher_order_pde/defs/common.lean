module

public import Mathlib.Data.Sym.Card
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import gromov.targets
public import gromov.control
public import gromov.update
public import gromov.orbit_bounds
public import gromov.lower

@[expose] public section

/-!
Shared definitions for the higher-order PDE module:
symmetric p-tensors, binomial dimension thresholds s_{n,p},
coordinate partial derivatives, and compactly supported local openness.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Gromov.Targets Gromov.Nash Filter Set Topology

namespace HigherOrderPDE

/-- Binomial dimension of symmetric p-tensors in n variables: s_{n,p} = C(n+p-1, p). -/
def symDim (n p : ℕ) : ℕ := (n + p - 1).choose p

/-- Canonical finite index set for symmetric p-tensors on ℝ^n. -/
abbrev SymSlotP (n p : ℕ) := Sym (Fin n) p

/-- Map an ordered p-tuple of indices to its unordered symmetric slot. -/
def symOfTuple {n p : ℕ} (I : Fin p → Fin n) : SymSlotP n p :=
  ⟨Multiset.ofList (List.ofFn I), by simp⟩

/-- Space of covariant p-tensors on ℝ^n in coordinate form. -/
abbrev TenP (n p : ℕ) := (Fin p → Fin n) → ℝ

/-- A covariant p-tensor is symmetric iff it is invariant under all permutations of its p slots. -/
def IsSymTen {n p : ℕ} (T : TenP n p) : Prop :=
  ∀ (σ : Equiv.Perm (Fin p)) (I : Fin p → Fin n), T (I ∘ σ) = T I

/-- Full symmetrization operator Sym : TenP n p → TenP n p. -/
def symTen {n p : ℕ} (T : TenP n p) : TenP n p :=
  fun I => (1 / (Nat.factorial p : ℝ)) * ∑ σ : Equiv.Perm (Fin p), T (I ∘ σ)

/-- First coordinate partial derivative ∂_i f(x) = D f(x)(e_i). -/
def d1 {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin n) (f : R n → F) (x : R n) : F :=
  fderiv ℝ f x (basisVector i)

/-- Second coordinate partial derivative ∂_i ∂_j f(x). -/
def d2 {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i j : Fin n) (f : R n → F) (x : R n) : F :=
  d1 i (d1 j f) x

/-- Iterated coordinate partial derivative along a list of coordinate directions. -/
def dList {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    List (Fin n) → (R n → F) → R n → F
  | [], f => f
  | i :: l, f => d1 i (dList l f)

/-- A generic finite-order differential right-inverse rule on an open set of k-jets. -/
structure DiffRule (n q k : ℕ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] where
  domain : Set (Tower n k (R q))
  coeff : Tower n k (R q) → (Tower n k W →L[ℝ] R q)
  isOpen : IsOpen domain
  regular : ContDiffOn ℝ ∞ coeff domain

/-- Compactly supported smooth local openness around a fixed map Y on nested compact sets K ⊆ int L. -/
def CompactLocalOpen {n q : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Phi : (R n → R q) → (R n → W)) (Valid : W → Prop)
    (Y : R n → R q) (K L : Set (R n)) : Prop :=
  ∀ (m : ℕ) (r : ℝ), 0 < r →
    ∃ (s : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ {e : R n → W}, ContDiff ℝ ∞ e → (∀ x, Valid (e x)) →
        Off K e → Gromov.Nash.Small s e ε →
        ∃ u : R n → R q, ContDiff ℝ ∞ u ∧ Off L u ∧ Gromov.Nash.Small m u r ∧
          Phi (Y + u) = Phi Y + e

/-- Uniform compactly supported smooth local openness allowing the base map X near Y to vary too. -/
def UniformCompactOpen {n q : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Phi : (R n → R q) → (R n → W)) (Valid : W → Prop)
    (Y : R n → R q) (K L : Set (R n)) : Prop :=
  ∀ (m : ℕ) (r : ℝ), 0 < r →
    ∃ (s : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ {X : R n → R q} {e : R n → W},
        (∀ x ∈ L, Reg X x) →
        (∀ x ∈ L, Control s (X - Y) x ε) →
        ContDiff ℝ ∞ e → (∀ x, Valid (e x)) →
        Off K e → Gromov.Nash.Small s e ε →
        ∃ u : R n → R q, ContDiff ℝ ∞ u ∧ Off L u ∧ Gromov.Nash.Small m u r ∧
          Phi (X + u) = Phi X + e

/-- A set U of smooth maps ℝ^n → ℝ^q is open and dense in the strong Whitney topology on ℝ^n. -/
def StrongGeneric (n q : ℕ) (U : Set (R n → R q)) : Prop :=
  (∀ X ∈ U, ContDiff ℝ ∞ X) ∧
  (∀ X ∈ U, ∃ w : Window n (R n), ∀ Y, ContDiff ℝ ∞ Y →
    Close w (localMap X) (localMap Y) → Y ∈ U) ∧
  (∀ X, ContDiff ℝ ∞ X → ∀ w : Window n (R n),
    ∃ Y ∈ U, Close w (localMap X) (localMap Y))

/-- A single term a(x) ∂_{i₁}⋯∂_{iₘ} h_t for chart-level Spencer lower bounds
with an arbitrary finite target bundle index type T. -/
structure ChartTerm {n : ℕ} {O : Set (Gromov.Jets.RealChart.Space n)} (p : O) (T : Type) where
  coeff : O → ℝ
  regular : Gromov.Jets.RealChart.Smooth p coeff
  indices : List (Fin n)
  component : T

/-- Evaluate a finite-order linear differential operator row on a target field h : T → O → ℝ. -/
def evalRow {n : ℕ} {O : Set (Gromov.Jets.RealChart.Space n)} {T : Type}
    (p : O) (terms : List (ChartTerm p T)) (h : T → O → ℝ) (x : O) : ℝ :=
  (terms.map (fun t => t.coeff x * Gromov.Jets.RealChart.iterD p t.indices (h t.component) x)).sum

end HigherOrderPDE
end
