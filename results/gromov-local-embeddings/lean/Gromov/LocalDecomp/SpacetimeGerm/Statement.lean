module

public import Gromov.LocalDecomp.PseudoEmbed

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Metric Set Topology Gromov.Targets Gromov.Nash Gromov.LocalDecomp

namespace Gromov.LocalDecomp.SpacetimeGerm

def SpacetimeFlatGerm : Prop :=
  RegularPseudoFlatGerm 3 1 10 1

def SpacetimeLocalEmbed : Prop :=
  ∀ {g : R 4 → Mat 4},
    PseudoRiemannianAt (p := 3) (m := 1) g 0 →
    LocalPseudoEmbedding g 10 1

def timeFirstSign (m : ℕ) (r : Fin (m + 1)) : ℝ :=
  if r.val = 0 then -1 else 1

def timeFirstInner {m : ℕ} (u v : R (m + 1)) : ℝ :=
  ∑ r : Fin (m + 1), timeFirstSign m r * u r * v r

def covEval {m : ℕ} (l X : R m) : ℝ :=
  ∑ r : Fin m, l r * X r

def timeFirstSharp {m : ℕ} (l : R (m + 1)) : R (m + 1) :=
  fun r => timeFirstSign m r * l r

def IsTimeFirstNull {m : ℕ} (l : R (m + 1)) : Prop :=
  timeFirstInner (timeFirstSharp l) (timeFirstSharp l) = 0

def nullStep {m : ℕ} (l : R (m + 1)) (X : R (m + 1)) : R (m + 2) :=
  let z := covEval l X
  Fin.snoc (fun r => X r - (z ^ 3 / 6) * timeFirstSharp l r) (z ^ 2 / 2)

def cov1 : R 4 := ![1, 1, 0, 0]
def cov2 : R 5 := ![2, 1, -1, 1, 1]
def cov3 : R 6 := ![2, -1, -1, -1, 0, -1]
def cov4 : R 7 := ![2, 1, -1, -1, 0, 0, -1]
def cov5 : R 8 := ![2, -1, 1, 0, -1, 1, 0, 0]
def cov6 : R 9 := ![2, 0, 1, 1, 0, 0, 0, -1, -1]
def cov7 : R 10 := ![2, -1, -1, 0, 0, 0, -1, 0, 0, -1]

def mapStep0 (x : R 4) : R 4 := x
def mapStep1 (x : R 4) : R 5 := nullStep cov1 (mapStep0 x)
def mapStep2 (x : R 4) : R 6 := nullStep cov2 (mapStep1 x)
def mapStep3 (x : R 4) : R 7 := nullStep cov3 (mapStep2 x)
def mapStep4 (x : R 4) : R 8 := nullStep cov4 (mapStep3 x)
def mapStep5 (x : R 4) : R 9 := nullStep cov5 (mapStep4 x)
def mapStep6 (x : R 4) : R 10 := nullStep cov6 (mapStep5 x)
def mapStep7 (x : R 4) : R 11 := nullStep cov7 (mapStep6 x)

def toTimeFirst {p : ℕ} (v : R (p + 1)) : R (p + 1) :=
  fun r => if h : r.val = 0 then v ⟨p, Nat.lt_succ_self p⟩ else v ⟨r.val - 1, by omega⟩

def toTimeLast {p : ℕ} (v : R (p + 1)) : R (p + 1) :=
  fun r => if h : r.val < p then v ⟨r.val + 1, by omega⟩ else v 0

def spacetimeMap (x : R 4) : R 11 :=
  toTimeLast (mapStep7 (toTimeFirst x))

def ExplicitSpacetimeGerm : Prop :=
  ContDiff ℝ ∞ spacetimeMap ∧
  (∀ x : R 4, pseudoPhi 10 1 spacetimeMap x = pseudoFlatMatrix 3 1) ∧
  ∃ (r₀ : ℝ) (k : ℕ) (S : Machine 4 11 k), 0 < r₀ ∧
    ∀ x ∈ closedBall (0 : R 4) r₀, jet k spacetimeMap x ∈ S.domain

end Gromov.LocalDecomp.SpacetimeGerm
end
