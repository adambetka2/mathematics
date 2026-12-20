module

public import gromov.local_decomp.pseudo_embed

@[expose] public section

/-!
Exact target propositions and explicit 7-step null-cone immersion specification for the
Lorentzian 4-metric flat germ problem (`Gromov.LocalDecomp.RegularPseudoFlatGerm 3 1 10 1`):

- `SpacetimeFlatGerm`: exact target `Gromov.LocalDecomp.RegularPseudoFlatGerm 3 1 10 1`,
  asserting the existence of a smooth flat immersion `f₀ : ℝ^{3,1} → ℝ^{10,1}` (in Lean's
  time-last signature convention `signature 3 1 = (+, +, +, -)` and
  `signature 10 1 = (+, …, +, -)`) carrying a smooth translation-invariant finite-order
  right-inverse `Machine 4 11 k` whose open jet domain covers `closedBall 0 r₀` (`r₀ > 0`).
- `SpacetimeLocalEmbed`: local smooth pseudo-Riemannian isometric embedding of EVERY smooth
  Lorentzian 4-metric germ `g` near `0 ∈ ℝ⁴` (`PseudoRiemannianAt (p := 3) (m := 1) g 0`)
  into 11-dimensional Minkowski space `ℝ^{10,1}` (`LocalPseudoEmbedding g 10 1`).
- Explicit 7-step polynomial map starting from `X₀ = id` on `ℝ^{1,3}` (minus sign in coordinate 0),
  applying `X ↦ (X - (l(X)³ / 6) • l♯, l(X)² / 2)` for the 7 prescribed null covectors, and
  permuting coordinate 0 to coordinate 10 (and source coordinates `(t, x₁, x₂, x₃) ↔ (x₁, x₂, x₃, t)`).

This file contains definitions and statement propositions only. All definitions are audited
independently in `statement_audit.lean` before any main theorems are proved.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Metric Set Topology Gromov.Targets Gromov.Nash Gromov.LocalDecomp

namespace Gromov.LocalDecomp.SpacetimeGerm

/-! ### 1. Exact Target Propositions -/

/-- Exact target flat-germ proposition: `RegularPseudoFlatGerm 3 1 10 1`. -/
def SpacetimeFlatGerm : Prop :=
  RegularPseudoFlatGerm 3 1 10 1

/-- Exact local Lorentzian 4-metric embedding consequence into `ℝ^{10,1}`. -/
def SpacetimeLocalEmbed : Prop :=
  ∀ {g : R 4 → Mat 4},
    PseudoRiemannianAt (p := 3) (m := 1) g 0 →
    LocalPseudoEmbedding g 10 1

/-! ### 2. Time-First Minkowski Metric and 7-Step Null-Cone Construction -/

/-- Time-first Minkowski sign vector on `ℝ^{m+1}`: `-1` in coordinate `0`, `+1` in coordinates `≥ 1`. -/
def timeFirstSign (m : ℕ) (r : Fin (m + 1)) : ℝ :=
  if r.val = 0 then -1 else 1

/-- Time-first Minkowski inner product `⟨u, v⟩_{-,+,…,+} = -u₀ v₀ + ∑_{i ≥ 1} uᵢ vᵢ`. -/
def timeFirstInner {m : ℕ} (u v : R (m + 1)) : ℝ :=
  ∑ r : Fin (m + 1), timeFirstSign m r * u r * v r

/-- Covector evaluation `l(X) = ∑ r, l r * X r`. -/
def covEval {m : ℕ} (l X : R m) : ℝ :=
  ∑ r : Fin m, l r * X r

/-- Metric dual `l♯` of a covector `l` in time-first signature `(-, +, …, +)`:
`(l♯)₀ = -l₀`, `(l♯)ᵢ = lᵢ` for `i ≥ 1`. -/
def timeFirstSharp {m : ℕ} (l : R (m + 1)) : R (m + 1) :=
  fun r => timeFirstSign m r * l r

/-- Nullity predicate for a covector `l` in time-first signature `(-, +, …, +)`:
`⟨l♯, l♯⟩ = -l₀² + ∑_{i ≥ 1} lᵢ² = 0`. -/
def IsTimeFirstNull {m : ℕ} (l : R (m + 1)) : Prop :=
  timeFirstInner (timeFirstSharp l) (timeFirstSharp l) = 0

/-- Single null-cone lifting step `X ↦ (X - (z³ / 6) • l♯, z² / 2)` where `z = l(X)`,
appending one positive coordinate at the end (`Fin (m + 2)`). -/
def nullStep {m : ℕ} (l : R (m + 1)) (X : R (m + 1)) : R (m + 2) :=
  let z := covEval l X
  Fin.snoc (fun r => X r - (z ^ 3 / 6) * timeFirstSharp l r) (z ^ 2 / 2)

/-- The 7 prescribed null covectors in time-first coordinates:
1. `[1, 1, 0, 0]` (`ℝ⁴`)
2. `[2, 1, -1, 1, 1]` (`ℝ⁵`)
3. `[2, -1, -1, -1, 0, -1]` (`ℝ⁶`)
4. `[2, 1, -1, -1, 0, 0, -1]` (`ℝ⁷`)
5. `[2, -1, 1, 0, -1, 1, 0, 0]` (`ℝ⁸`)
6. `[2, 0, 1, 1, 0, 0, 0, -1, -1]` (`ℝ⁹`)
7. `[2, -1, -1, 0, 0, 0, -1, 0, 0, -1]` (`ℝ¹⁰`). -/
def cov1 : R 4 := ![1, 1, 0, 0]
def cov2 : R 5 := ![2, 1, -1, 1, 1]
def cov3 : R 6 := ![2, -1, -1, -1, 0, -1]
def cov4 : R 7 := ![2, 1, -1, -1, 0, 0, -1]
def cov5 : R 8 := ![2, -1, 1, 0, -1, 1, 0, 0]
def cov6 : R 9 := ![2, 0, 1, 1, 0, 0, 0, -1, -1]
def cov7 : R 10 := ![2, -1, -1, 0, 0, 0, -1, 0, 0, -1]

/-- Iterative time-first maps `X₀ : ℝ⁴ → ℝ⁴` through `X₇ : ℝ⁴ → ℝ¹¹`. -/
def mapStep0 (x : R 4) : R 4 := x
def mapStep1 (x : R 4) : R 5 := nullStep cov1 (mapStep0 x)
def mapStep2 (x : R 4) : R 6 := nullStep cov2 (mapStep1 x)
def mapStep3 (x : R 4) : R 7 := nullStep cov3 (mapStep2 x)
def mapStep4 (x : R 4) : R 8 := nullStep cov4 (mapStep3 x)
def mapStep5 (x : R 4) : R 9 := nullStep cov5 (mapStep4 x)
def mapStep6 (x : R 4) : R 10 := nullStep cov6 (mapStep5 x)
def mapStep7 (x : R 4) : R 11 := nullStep cov7 (mapStep6 x)

/-- Cyclic coordinate permutation sending time-last `(x₁, x₂, x₃, t)` to time-first `(t, x₁, x₂, x₃)`. -/
def toTimeFirst {p : ℕ} (v : R (p + 1)) : R (p + 1) :=
  fun r => if h : r.val = 0 then v ⟨p, Nat.lt_succ_self p⟩ else v ⟨r.val - 1, by omega⟩

/-- Inverse cyclic permutation sending time-first `(t, y₁, …, yₚ)` to time-last `(y₁, …, yₚ, t)`. -/
def toTimeLast {p : ℕ} (v : R (p + 1)) : R (p + 1) :=
  fun r => if h : r.val < p then v ⟨r.val + 1, by omega⟩ else v 0

/-- Final time-last flat Lorentzian immersion `f₀ : ℝ^{3,1} → ℝ^{10,1}`:
`f₀(x₁, x₂, x₃, t) = toTimeLast (mapStep7 (t, x₁, x₂, x₃))`. -/
def spacetimeMap (x : R 4) : R 11 :=
  toTimeLast (mapStep7 (toTimeFirst x))

/-- Explicit immersion property statement: `spacetimeMap` is smooth, flat isometric everywhere
on `ℝ⁴` in Lean's time-last `(3,1) → (10,1)` convention, and carries a smooth finite-order
`Machine 4 11 k` covering a closed ball around `0`. -/
def ExplicitSpacetimeGerm : Prop :=
  ContDiff ℝ ∞ spacetimeMap ∧
  (∀ x : R 4, pseudoPhi 10 1 spacetimeMap x = pseudoFlatMatrix 3 1) ∧
  ∃ (r₀ : ℝ) (k : ℕ) (S : Machine 4 11 k), 0 < r₀ ∧
    ∀ x ∈ closedBall (0 : R 4) r₀, jet k spacetimeMap x ∈ S.domain

end Gromov.LocalDecomp.SpacetimeGerm
end
