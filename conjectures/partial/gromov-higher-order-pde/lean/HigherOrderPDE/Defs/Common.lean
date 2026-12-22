module

public import Mathlib.Data.Sym.Card
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Gromov.Targets
public import Gromov.Control
public import Gromov.Update
public import Gromov.OrbitBounds
public import Gromov.Lower

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Gromov.Targets Gromov.Nash Filter Set Topology

namespace HigherOrderPDE

def symDim (n p : ℕ) : ℕ := (n + p - 1).choose p

abbrev SymSlotP (n p : ℕ) := Sym (Fin n) p

def symOfTuple {n p : ℕ} (I : Fin p → Fin n) : SymSlotP n p :=
  ⟨Multiset.ofList (List.ofFn I), by simp⟩

abbrev TenP (n p : ℕ) := (Fin p → Fin n) → ℝ

def IsSymTen {n p : ℕ} (T : TenP n p) : Prop :=
  ∀ (σ : Equiv.Perm (Fin p)) (I : Fin p → Fin n), T (I ∘ σ) = T I

def symTen {n p : ℕ} (T : TenP n p) : TenP n p :=
  fun I => (1 / (Nat.factorial p : ℝ)) * ∑ σ : Equiv.Perm (Fin p), T (I ∘ σ)

def d1 {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin n) (f : R n → F) (x : R n) : F :=
  fderiv ℝ f x (basisVector i)

def d2 {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i j : Fin n) (f : R n → F) (x : R n) : F :=
  d1 i (d1 j f) x

def dList {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    List (Fin n) → (R n → F) → R n → F
  | [], f => f
  | i :: l, f => d1 i (dList l f)

structure DiffRule (n q k : ℕ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] where
  domain : Set (Tower n k (R q))
  coeff : Tower n k (R q) → (Tower n k W →L[ℝ] R q)
  isOpen : IsOpen domain
  regular : ContDiffOn ℝ ∞ coeff domain

def CompactLocalOpen {n q : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Phi : (R n → R q) → (R n → W)) (Valid : W → Prop)
    (Y : R n → R q) (K L : Set (R n)) : Prop :=
  ∀ (m : ℕ) (r : ℝ), 0 < r →
    ∃ (s : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ {e : R n → W}, ContDiff ℝ ∞ e → (∀ x, Valid (e x)) →
        Off K e → Gromov.Nash.Small s e ε →
        ∃ u : R n → R q, ContDiff ℝ ∞ u ∧ Off L u ∧ Gromov.Nash.Small m u r ∧
          Phi (Y + u) = Phi Y + e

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

def StrongGeneric (n q : ℕ) (U : Set (R n → R q)) : Prop :=
  (∀ X ∈ U, ContDiff ℝ ∞ X) ∧
  (∀ X ∈ U, ∃ w : Window n (R n), ∀ Y, ContDiff ℝ ∞ Y →
    Close w (localMap X) (localMap Y) → Y ∈ U) ∧
  (∀ X, ContDiff ℝ ∞ X → ∀ w : Window n (R n),
    ∃ Y ∈ U, Close w (localMap X) (localMap Y))

structure ChartTerm {n : ℕ} {O : Set (Gromov.Jets.RealChart.Space n)} (p : O) (T : Type) where
  coeff : O → ℝ
  regular : Gromov.Jets.RealChart.Smooth p coeff
  indices : List (Fin n)
  component : T

def evalRow {n : ℕ} {O : Set (Gromov.Jets.RealChart.Space n)} {T : Type}
    (p : O) (terms : List (ChartTerm p T)) (h : T → O → ℝ) (x : O) : ℝ :=
  (terms.map (fun t => t.coeff x * Gromov.Jets.RealChart.iterD p t.indices (h t.component) x)).sum

end HigherOrderPDE
end
