module

public import higher_order_pde.defs.common

@[expose] public section

/-!
Definitions for Monge–Ampère systems and Von Kármán potentials (cf. Lewicka, arXiv:2210.04363):
the linearized Riemann / Saint-Venant compatibility operator C₂, the Monge–Ampère / Hessian
2×2-minor operator DetHess, algebraic + Bianchi curvature compatibility (1.9), the Von Kármán
operator VK(v, w) = ½ (∇v)^T ∇v + sym(∇w), its linearization, formal L²-adjoint, and
sharp codimension threshold k > n(n-1)/2.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators ContDiff
open Gromov.Targets Gromov.Nash Gromov.Jets.RealChart

namespace HigherOrderPDE.MongeAmpere

/-- Sharp codimension threshold for Monge–Ampère / Von Kármán systems: k > n(n-1)/2. -/
def kThreshold (n : ℕ) : ℕ := n * (n - 1) / 2

/-- Curvature 4-tensor space on ℝ^n. -/
abbrev Curv (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

/-- Pointwise symmetry predicate on Mat n. -/
def IsSymMat {n : ℕ} (A : Mat n) : Prop := ∀ i j, A i j = A j i

/-- Linearized Riemann / Saint-Venant compatibility operator C₂ on matrix fields:
(C₂ A)_{ij,st} = ∂_i∂_s A_{jt} + ∂_j∂_t A_{is} - ∂_i∂_t A_{js} - ∂_j∂_s A_{it}. -/
def C2 {n : ℕ} (A : R n → Mat n) (x : R n) : Curv n :=
  fun i j s t =>
    d2 i s (fun y => A y j t) x + d2 j t (fun y => A y i s) x
    - d2 i t (fun y => A y j s) x - d2 j s (fun y => A y i t) x

/-- Monge–Ampère / Gauss-curvature operator Det(∇² v) for v : ℝ^n → ℝ^k:
(DetHess v)_{ij,st} = ⟨∂_{is} v, ∂_{jt} v⟩ - ⟨∂_{it} v, ∂_{js} v⟩.
For n = 2, k = 1, (DetHess v)_{01,01} = ∂₀₀ v · ∂₁₁ v - (∂₀₁ v)² = det(∇² v). -/
def DetHess {n k : ℕ} (v : R n → R k) (x : R n) : Curv n :=
  fun i j s t =>
    (∑ a : Fin k, d2 i s v x a * d2 j t v x a) -
    (∑ a : Fin k, d2 i t v x a * d2 j s v x a)

/-- Linearization of DetHess at v in direction dv. -/
def linDetHess {n k : ℕ} (v dv : R n → R k) (x : R n) : Curv n :=
  fun i j s t =>
    (∑ a : Fin k, (d2 i s v x a * d2 j t dv x a + d2 i s dv x a * d2 j t v x a)) -
    (∑ a : Fin k, (d2 i t v x a * d2 j s dv x a + d2 i t dv x a * d2 j s v x a))

/-- Algebraic Riemann symmetries + 1st Bianchi + 2nd (differential) Bianchi compatibility
for a curvature 4-tensor field R (cf. Lewicka arXiv:2210.04363 eq. (1.9)). -/
def CurvatureCompat {n : ℕ} (Rcurv : R n → Curv n) (x : R n) : Prop :=
  (∀ i j s t, Rcurv x i j s t = -Rcurv x j i s t) ∧
  (∀ i j s t, Rcurv x i j s t = -Rcurv x i j t s) ∧
  (∀ i j s t, Rcurv x i j s t = Rcurv x s t i j) ∧
  (∀ i j s t, Rcurv x i j s t + Rcurv x i s t j + Rcurv x i t j s = 0) ∧
  (∀ m i j s t,
    d1 m (fun y => Rcurv y i j s t) x +
    d1 s (fun y => Rcurv y i j t m) x +
    d1 t (fun y => Rcurv y i j m s) x = 0)

/-- Symmetrized gradient sym(∇w)_{ij} = ½ (∂_i w_j + ∂_j w_i). -/
def symGrad {n : ℕ} (w : R n → R n) (x : R n) : Mat n :=
  fun i j => (1 / 2 : ℝ) * (d1 i w x j + d1 j w x i)

/-- Von Kármán nonlinear potential operator VK(v, w) = ½ (∇v)^T ∇v + sym(∇w). -/
def VK {n k : ℕ} (v : R n → R k) (w : R n → R n) (x : R n) : Mat n :=
  fun i j =>
    (1 / 2 : ℝ) * (∑ a : Fin k, d1 i v x a * d1 j v x a) + symGrad w x i j

/-- Combined Von Kármán operator on ℝ^{k+n} = ℝ^k × ℝ^n via Fin (k + n) splitting. -/
def splitVK {n k : ℕ} (u : R n → R (k + n)) : (R n → R k) × (R n → R n) :=
  (fun x a => u x (Fin.castAdd n a), fun x j => u x (Fin.natAdd k j))

/-- Combine (v, w) : (ℝ^n → ℝ^k) × (ℝ^n → ℝ^n) into ℝ^n → ℝ^{k+n}. -/
def packVK {n k : ℕ} (v : R n → R k) (w : R n → R n) : R n → R (k + n) :=
  fun x => Fin.append (v x) (w x)

/-- Von Kármán operator on packed maps u : ℝ^n → ℝ^{k+n}. -/
def VKPacked {n k : ℕ} (u : R n → R (k + n)) (x : R n) : Mat n :=
  VK (splitVK u).1 (splitVK u).2 x

/-- Linearization of VK at v in direction (dv, dw) (independent of w since symGrad is linear). -/
def linVK {n k : ℕ} (v dv : R n → R k) (dw : R n → R n) (x : R n) : Mat n :=
  fun i j =>
    (1 / 2 : ℝ) * (∑ a : Fin k, (d1 i v x a * d1 j dv x a + d1 j v x a * d1 i dv x a)) +
    symGrad dw x i j

/-- Formal L²-adjoint of linVK v on a symmetric matrix field E: w-component (-div E). -/
def adjVK_w {n : ℕ} (E : R n → Mat n) (x : R n) : R n :=
  fun j => -(∑ i : Fin n, d1 i (fun y => E y i j) x)

/-- Formal L²-adjoint of linVK v on a symmetric matrix field E: v-component (-div(E ∇v)). -/
def adjVK_v {n k : ℕ} (v : R n → R k) (E : R n → Mat n) (x : R n) : R k :=
  fun a => -(∑ i : Fin n, ∑ j : Fin n, d1 i (fun y => E y i j * d1 j v y a) x)

/-- A compactly supported smooth curvature perturbation δR is compatibly realized in K
iff δR = -C₂(e) for some smooth symmetric matrix field e supported in K. -/
def IsCompactlyCompatible {n : ℕ} (K : Set (R n)) (δR : R n → Curv n) : Prop :=
  ∃ e : R n → Mat n, ContDiff ℝ ∞ e ∧ (∀ x, IsSymMat (e x)) ∧ Off K e ∧
    δR = fun x => -(C2 e x)

/-- Chart-level linearized Von Kármán operator for Spencer lower bounds. -/
def chartLinVK {n k : ℕ} {O : Set (Space n)} (pt : O)
    (V dV : Fin k → O → ℝ) (dW : Fin n → O → ℝ) (x : O) (i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * (∑ a : Fin k,
    (partialD pt i (V a) x * partialD pt j (dV a) x +
     partialD pt j (V a) x * partialD pt i (dV a) x)) +
  (1 / 2 : ℝ) * (partialD pt i (dW j) x + partialD pt j (dW i) x)

/-- Existence of a chart-level finite-order linear differential right inverse for linVK v. -/
def HasChartRightInverseVK {n k : ℕ} {O : Set (Space n)} (pt : O)
    (V : Fin k → O → ℝ) : Prop :=
  ∃ (Rv : Fin k → List (ChartTerm pt (SymSlotP n 2)))
    (Rw : Fin n → List (ChartTerm pt (SymSlotP n 2))),
    ∀ h : SymSlotP n 2 → O → ℝ, (∀ t, Smooth pt (h t)) → ∀ (x : O) (i j : Fin n),
      chartLinVK pt V (fun a => evalRow pt (Rv a) h) (fun j => evalRow pt (Rw j) h) x i j =
        h (symOfTuple ![i, j]) x

end HigherOrderPDE.MongeAmpere
end
