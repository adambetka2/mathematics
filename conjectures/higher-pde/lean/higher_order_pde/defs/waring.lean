module

public import higher_order_pde.defs.common

@[expose] public section

/-!
Definitions for Differential Waring / higher-degree symmetric p-forms
Φ_p(f) = ∑_{a=1}^q (df^a)^{⊗p} (Gromov Items 13–15, p. 9 & Item 53, p. 48):
nonlinear operator, linearization, formal L²-adjoint, sharp threshold s_{n,p},
chart-level right inverse, and Cartan-type (nonlinear and infinitesimal) rigidity.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators ContDiff
open Gromov.Targets Gromov.Jets.RealChart Topology

namespace HigherOrderPDE.Waring

/-- Differential Waring operator Φ_p(f) = ∑_{a=1}^q (df^a)^{⊗p} in coordinates. -/
def PhiP (p : ℕ) {n q : ℕ} (f : R n → R q) (x : R n) : TenP n p :=
  fun I => ∑ a : Fin q, ∏ m : Fin p, d1 (I m) f x a

/-- Linearization of Φ_p at f in direction u. -/
def linPhiP (p : ℕ) {n q : ℕ} (f u : R n → R q) (x : R n) : TenP n p :=
  fun I => ∑ a : Fin q, ∑ k : Fin p,
    d1 (I k) u x a * ∏ m ∈ Finset.univ.erase k, d1 (I m) f x a

/-- Formal L²-adjoint of linPhiP p f acting on a target p-tensor field E. -/
def adjPhiP (p : ℕ) {n q : ℕ} (f : R n → R q) (E : R n → TenP n p) (x : R n) : R q :=
  fun a =>
    -(∑ k : Fin p, ∑ I : Fin p → Fin n,
        d1 (I k) (fun y => E y I * ∏ m ∈ Finset.univ.erase k, d1 (I m) f y a) x)

/-- Chart-level linearized Waring operator for Spencer lower bounds. -/
def chartLinPhiP (p : ℕ) {n q : ℕ} {O : Set (Space n)} (pt : O)
    (X U : Fin q → O → ℝ) (x : O) (I : Fin p → Fin n) : ℝ :=
  ∑ a : Fin q, ∑ k : Fin p,
    partialD pt (I k) (U a) x * ∏ m ∈ Finset.univ.erase k, partialD pt (I m) (X a) x

/-- Existence of a chart-level finite-order linear differential right inverse for linPhiP p. -/
def HasChartRightInverseP (p : ℕ) {n q : ℕ} {O : Set (Space n)} (pt : O)
    (X : Fin q → O → ℝ) : Prop :=
  ∃ R : Fin q → List (ChartTerm pt (SymSlotP n p)),
    ∀ h : SymSlotP n p → O → ℝ, (∀ t, Smooth pt (h t)) → ∀ (x : O) (I : Fin p → Fin n),
      chartLinPhiP p pt X (fun a => evalRow pt (R a) h) x I = h (symOfTuple I) x

/-- Local congruence by the real symmetry group of ∑_{a=1}^q (dy^a)^p:
signed permutations with ε_a^p = 1 (pure permutations for odd p; ±1 permutations for even p)
plus a constant translation. -/
def SignedPermCongruent (p : ℕ) {n q : ℕ} (X Y : R n → R q) (x₀ : R n) : Prop :=
  ∃ (σ : Equiv.Perm (Fin q)) (ε : Fin q → ℝ) (c : R q),
    (∀ a, (ε a) ^ p = 1) ∧
    ∀ᶠ x in 𝓝 x₀, ∀ a, Y x a = ε a * X x (σ a) + c a

/-- Cartan-type local nonlinear rigidity of Φ_p at x₀:
every smooth local map Y with Φ_p(Y) = Φ_p(X) is signed-permutation congruent to X near x₀. -/
def WaringRigidAt (p : ℕ) {n q : ℕ} (X : R n → R q) (x₀ : R n) : Prop :=
  ∀ (O : Set (R n)), IsOpen O → x₀ ∈ O →
    ∀ (Y : R n → R q), ContDiffOn ℝ ∞ Y O →
      (∀ x ∈ O, PhiP p Y x = PhiP p X x) →
      SignedPermCongruent p X Y x₀

/-- Cartan-type infinitesimal rigidity of Φ_p at x₀ (for p ≥ 3):
every smooth infinitesimal deformation V satisfying linPhiP p X V = 0 near x₀ is locally constant. -/
def WaringInfinitesimalRigidAt (p : ℕ) {n q : ℕ} (X : R n → R q) (x₀ : R n) : Prop :=
  ∀ (O : Set (R n)), IsOpen O → x₀ ∈ O →
    ∀ (V : R n → R q), ContDiffOn ℝ ∞ V O →
      (∀ x ∈ O, linPhiP p X V x = 0) →
      ∃ c : R q, ∀ᶠ x in 𝓝 x₀, V x = c

end HigherOrderPDE.Waring
end
