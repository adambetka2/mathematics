module

public import higher_order_pde.defs.common

@[expose] public section

/-!
Definitions for Gromov Items 73–74 (higher isometric immersions, l = 2):
the induced metric g(f), the 2-jet Gram tensor B(f), the totally symmetrized
extrinsic 4-tensor K⁺(f) = Sym(B(f)), the combined quadratic operator
Ψ₂(f) = (g(f), K⁺(f)), its linearization, and its formal L²-adjoint.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open Gromov.Targets Gromov.Jets.RealChart

namespace HigherOrderPDE.HigherIsometric

/-- Sharp Gromov dimension threshold for l = 2 higher isometric immersions: s_{n,2} + s_{n,4}. -/
def qThreshold (n : ℕ) : ℕ := symDim n 2 + symDim n 4

/-- Target bundle fiber for l = 2: pairs (g, K⁺) ∈ Mat(n) × TenP(n, 4). -/
abbrev Target2 (n : ℕ) := Mat n × TenP n 4

/-- Pointwise symmetry predicate for the target fiber Sym²(ℝ^n)* × Sym⁴(ℝ^n)*. -/
def ValidTarget2 {n : ℕ} (w : Target2 n) : Prop :=
  (∀ i j, w.1 i j = w.1 j i) ∧ IsSymTen w.2

/-- Induced Euclidean metric g(f)_{ij} = ⟨∂_i f, ∂_j f⟩. -/
def metric2 {n q : ℕ} (f : R n → R q) (x : R n) : Mat n :=
  fun i j => ∑ r : Fin q, d1 i f x r * d1 j f x r

/-- Full 2-jet Gram tensor B(f)_{ij,kl} = ⟨∂_{ij} f, ∂_{kl} f⟩. -/
def gram2 {n q : ℕ} (f : R n → R q) (x : R n) : TenP n 4 :=
  fun I => ∑ r : Fin q, d2 (I 0) (I 1) f x r * d2 (I 2) (I 3) f x r

/-- Totally symmetrized second-order tensor K⁺(f)_{ijkl} = (1/3)(B_{ij,kl} + B_{ik,jl} + B_{il,jk}). -/
def extrinsic4 {n q : ℕ} (f : R n → R q) (x : R n) : TenP n 4 :=
  fun I => (1 / 3 : ℝ) *
    (gram2 f x I +
     gram2 f x ![I 0, I 2, I 1, I 3] +
     gram2 f x ![I 0, I 3, I 1, I 2])

/-- Combined Gromov l = 2 operator Ψ₂(f) = (g(f), K⁺(f)). -/
def Psi2 {n q : ℕ} (f : R n → R q) (x : R n) : Target2 n :=
  (metric2 f x, extrinsic4 f x)

/-- Linearization of g(f) in direction u. -/
def linMetric2 {n q : ℕ} (f u : R n → R q) (x : R n) : Mat n :=
  fun i j => ∑ r : Fin q, (d1 i f x r * d1 j u x r + d1 i u x r * d1 j f x r)

/-- Linearization of the 2-jet Gram tensor B(f) in direction u. -/
def linGram2 {n q : ℕ} (f u : R n → R q) (x : R n) : TenP n 4 :=
  fun I => ∑ r : Fin q,
    (d2 (I 0) (I 1) f x r * d2 (I 2) (I 3) u x r +
     d2 (I 0) (I 1) u x r * d2 (I 2) (I 3) f x r)

/-- Linearization of K⁺(f) in direction u. -/
def linExtrinsic4 {n q : ℕ} (f u : R n → R q) (x : R n) : TenP n 4 :=
  fun I => (1 / 3 : ℝ) *
    (linGram2 f u x I +
     linGram2 f u x ![I 0, I 2, I 1, I 3] +
     linGram2 f u x ![I 0, I 3, I 1, I 2])

/-- Linearization of Ψ₂(f) in direction u. -/
def linPsi2 {n q : ℕ} (f u : R n → R q) (x : R n) : Target2 n :=
  (linMetric2 f u x, linExtrinsic4 f u x)

/-- Formal L²-adjoint of linPsi2 f acting on a symmetric target field E = (E⁽²⁾, E⁽⁴⁾). -/
def adjPsi2 {n q : ℕ} (f : R n → R q) (E : R n → Target2 n) (x : R n) : R q :=
  fun r =>
    2 * (-(∑ i : Fin n, ∑ j : Fin n, d1 i (fun y => (E y).1 i j * d1 j f y r) x) +
         ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
           d2 i j (fun y => (E y).2 ![i, j, k, l] * d2 k l f y r) x)

/-- Target index type for the l = 2 system on a real chart: Sym²(Fin n) ⊕ Sym⁴(Fin n). -/
abbrev Slot2 (n : ℕ) := SymSlotP n 2 ⊕ SymSlotP n 4

/-- Chart-level linearized induced metric for Spencer lower bounds. -/
def chartLinMetric2 {n q : ℕ} {O : Set (Space n)} (p : O)
    (X U : Fin q → O → ℝ) (x : O) (i j : Fin n) : ℝ :=
  ∑ r : Fin q, (partialD p i (X r) x * partialD p j (U r) x +
                partialD p i (U r) x * partialD p j (X r) x)

/-- Chart-level linearized 2-jet Gram tensor for Spencer lower bounds. -/
def chartLinGram2 {n q : ℕ} {O : Set (Space n)} (p : O)
    (X U : Fin q → O → ℝ) (x : O) (I : Fin 4 → Fin n) : ℝ :=
  ∑ r : Fin q,
    (partialD p (I 0) (partialD p (I 1) (X r)) x *
       partialD p (I 2) (partialD p (I 3) (U r)) x +
     partialD p (I 0) (partialD p (I 1) (U r)) x *
       partialD p (I 2) (partialD p (I 3) (X r)) x)

/-- Chart-level linearized K⁺(f) for Spencer lower bounds. -/
def chartLinExtrinsic4 {n q : ℕ} {O : Set (Space n)} (p : O)
    (X U : Fin q → O → ℝ) (x : O) (I : Fin 4 → Fin n) : ℝ :=
  (1 / 3 : ℝ) *
    (chartLinGram2 p X U x I +
     chartLinGram2 p X U x ![I 0, I 2, I 1, I 3] +
     chartLinGram2 p X U x ![I 0, I 3, I 1, I 2])

/-- Existence of a chart-level finite-order linear differential right inverse for linPsi2. -/
def HasChartRightInverse2 {n q : ℕ} {O : Set (Space n)} (p : O)
    (X : Fin q → O → ℝ) : Prop :=
  ∃ R : Fin q → List (ChartTerm p (Slot2 n)),
    ∀ h : Slot2 n → O → ℝ, (∀ t, Smooth p (h t)) → ∀ x : O,
      (∀ i j : Fin n,
        chartLinMetric2 p X (fun r => evalRow p (R r) h) x i j =
          h (.inl (symOfTuple ![i, j])) x) ∧
      (∀ I : Fin 4 → Fin n,
        chartLinExtrinsic4 p X (fun r => evalRow p (R r) h) x I =
          h (.inr (symOfTuple I)) x)

end HigherOrderPDE.HigherIsometric
end
