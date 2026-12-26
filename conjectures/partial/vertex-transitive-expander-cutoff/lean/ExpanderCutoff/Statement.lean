module

public import ExpanderCutoff.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace ExpanderCutoff

def RevKernel.mixingTime {V : Type*} [Fintype V] [DecidableEq V] (K : RevKernel V) (ε : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∀ x : V, tvDist (K.heatKernel t x) (fun _ => 1 / Fintype.card V) ≤ ε}

def Peres : Prop :=
  ∀ (V : ℕ → Type) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj]
    (K : ∀ n, RevKernel (V n)),
    Tendsto (fun n => Fintype.card (V n)) atTop atTop →
    (∀ n, (G n).Connected) →
    (∀ n, ∀ x y : V n, ∃ σ : G n ≃g G n, σ x = y) →
    (∃ d : ℕ, ∀ n, ∀ x : V n, (G n).degree x ≤ d) →
    (∀ n, ∀ x y : V n, (K n).P x y = if (G n).Adj x y then 1 / (G n).degree x else 0) →
    (∃ γ : ℝ, 0 < γ ∧ ∀ n, ∀ f : V n → ℝ, ∑ x, f x = 0 →
      γ * ∑ x, f x ^ 2 ≤ dirichlet (K n).P (fun _ => 1) f f) →
    ∀ ε ε' : ℝ, 0 < ε → ε < 1 → 0 < ε' → ε' < 1 →
      Tendsto (fun n => (K n).mixingTime ε' / (K n).mixingTime ε) atTop (𝓝 1)

end ExpanderCutoff
end
