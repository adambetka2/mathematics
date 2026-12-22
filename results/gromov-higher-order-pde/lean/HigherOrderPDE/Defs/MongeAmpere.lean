module

public import HigherOrderPDE.Defs.Common

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators ContDiff
open Gromov.Targets Gromov.Nash Gromov.Jets.RealChart

namespace HigherOrderPDE.MongeAmpere

def kThreshold (n : ℕ) : ℕ := n * (n - 1) / 2

abbrev Curv (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

def IsSymMat {n : ℕ} (A : Mat n) : Prop := ∀ i j, A i j = A j i

def C2 {n : ℕ} (A : R n → Mat n) (x : R n) : Curv n :=
  fun i j s t =>
    d2 i s (fun y => A y j t) x + d2 j t (fun y => A y i s) x
    - d2 i t (fun y => A y j s) x - d2 j s (fun y => A y i t) x

def DetHess {n k : ℕ} (v : R n → R k) (x : R n) : Curv n :=
  fun i j s t =>
    (∑ a : Fin k, d2 i s v x a * d2 j t v x a) -
    (∑ a : Fin k, d2 i t v x a * d2 j s v x a)

def linDetHess {n k : ℕ} (v dv : R n → R k) (x : R n) : Curv n :=
  fun i j s t =>
    (∑ a : Fin k, (d2 i s v x a * d2 j t dv x a + d2 i s dv x a * d2 j t v x a)) -
    (∑ a : Fin k, (d2 i t v x a * d2 j s dv x a + d2 i t dv x a * d2 j s v x a))

def CurvatureCompat {n : ℕ} (Rcurv : R n → Curv n) (x : R n) : Prop :=
  (∀ i j s t, Rcurv x i j s t = -Rcurv x j i s t) ∧
  (∀ i j s t, Rcurv x i j s t = -Rcurv x i j t s) ∧
  (∀ i j s t, Rcurv x i j s t = Rcurv x s t i j) ∧
  (∀ i j s t, Rcurv x i j s t + Rcurv x i s t j + Rcurv x i t j s = 0) ∧
  (∀ m i j s t,
    d1 m (fun y => Rcurv y i j s t) x +
    d1 s (fun y => Rcurv y i j t m) x +
    d1 t (fun y => Rcurv y i j m s) x = 0)

def symGrad {n : ℕ} (w : R n → R n) (x : R n) : Mat n :=
  fun i j => (1 / 2 : ℝ) * (d1 i w x j + d1 j w x i)

def VK {n k : ℕ} (v : R n → R k) (w : R n → R n) (x : R n) : Mat n :=
  fun i j =>
    (1 / 2 : ℝ) * (∑ a : Fin k, d1 i v x a * d1 j v x a) + symGrad w x i j

def splitVK {n k : ℕ} (u : R n → R (k + n)) : (R n → R k) × (R n → R n) :=
  (fun x a => u x (Fin.castAdd n a), fun x j => u x (Fin.natAdd k j))

def packVK {n k : ℕ} (v : R n → R k) (w : R n → R n) : R n → R (k + n) :=
  fun x => Fin.append (v x) (w x)

def VKPacked {n k : ℕ} (u : R n → R (k + n)) (x : R n) : Mat n :=
  VK (splitVK u).1 (splitVK u).2 x

def linVK {n k : ℕ} (v dv : R n → R k) (dw : R n → R n) (x : R n) : Mat n :=
  fun i j =>
    (1 / 2 : ℝ) * (∑ a : Fin k, (d1 i v x a * d1 j dv x a + d1 j v x a * d1 i dv x a)) +
    symGrad dw x i j

def adjVK_w {n : ℕ} (E : R n → Mat n) (x : R n) : R n :=
  fun j => -(∑ i : Fin n, d1 i (fun y => E y i j) x)

def adjVK_v {n k : ℕ} (v : R n → R k) (E : R n → Mat n) (x : R n) : R k :=
  fun a => -(∑ i : Fin n, ∑ j : Fin n, d1 i (fun y => E y i j * d1 j v y a) x)

def IsCompactlyCompatible {n : ℕ} (K : Set (R n)) (δR : R n → Curv n) : Prop :=
  ∃ e : R n → Mat n, ContDiff ℝ ∞ e ∧ (∀ x, IsSymMat (e x)) ∧ Off K e ∧
    δR = fun x => -(C2 e x)

def chartLinVK {n k : ℕ} {O : Set (Space n)} (pt : O)
    (V dV : Fin k → O → ℝ) (dW : Fin n → O → ℝ) (x : O) (i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * (∑ a : Fin k,
    (partialD pt i (V a) x * partialD pt j (dV a) x +
     partialD pt j (V a) x * partialD pt i (dV a) x)) +
  (1 / 2 : ℝ) * (partialD pt i (dW j) x + partialD pt j (dW i) x)

def HasChartRightInverseVK {n k : ℕ} {O : Set (Space n)} (pt : O)
    (V : Fin k → O → ℝ) : Prop :=
  ∃ (Rv : Fin k → List (ChartTerm pt (SymSlotP n 2)))
    (Rw : Fin n → List (ChartTerm pt (SymSlotP n 2))),
    ∀ h : SymSlotP n 2 → O → ℝ, (∀ t, Smooth pt (h t)) → ∀ (x : O) (i j : Fin n),
      chartLinVK pt V (fun a => evalRow pt (Rv a) h) (fun j => evalRow pt (Rw j) h) x i j =
        h (symOfTuple ![i, j]) x

end HigherOrderPDE.MongeAmpere
end
