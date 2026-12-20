module
public import higher_order_pde.waring.exact_result.frame
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
noncomputable section
namespace Wave3.Representations
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact
open Gromov.Targets
variable {n p : ℕ} {I J : Type} [Fintype I] [Fintype J]

def tensor (p : ℕ) (A : I → R n) : Slots n p :=
  fun s => ∑ i, veronese p (A i) s

def Regular (p : ℕ) (A : I → R n) : Prop :=
  ∀ b : Slots n p, ∃ V : I → R n, ∀ s,
    HasDerivAt (fun t : ℝ => tensor p (A + t • V) s) (b s) 0

def Fibre (σ : Slots n p) (I : Type) [Fintype I] (reg : Bool) :=
  {A : I → R n | tensor p A = σ ∧ (reg = true → Regular p A)}

def Stabilizes (σ : Slots n p) (I J : Type) [Fintype I] [Fintype J] (reg : Bool) :=
  ∃ (B : J → R n) (H : Set.Icc (0:ℝ) 1 × ↥(Fibre σ I reg) → (I ⊕ J → R n)),
    tensor p B = σ ∧ (reg = true → Regular p B) ∧ Continuous H ∧
    (∀ w, H w ∈ Fibre σ (I ⊕ J) reg) ∧
    (∀ A, H (⟨0,by simp⟩,A) = Sum.elim A.val (0 : J → R n)) ∧
    (∀ A, H (⟨1,by simp⟩,A) = Sum.elim (0 : I → R n) B)

def StableHomotopy : Prop :=
  ∀ n p : ℕ, 0 < n → Odd p → ∀ (σ : Slots n p) (q : ℕ),
    Stabilizes σ (Fin q) (Index n p) false ∧
    Stabilizes σ (Fin q) (Index n p ⊕ Index n p) true
end Wave3.Representations
