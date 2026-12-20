module

public import higher_order_pde.higher_isometric.skip_result

@[expose] public section

/-!
Exact target statements for removing the fixed-point restriction from Gromov Items 73–74
(`l = 2` higher isometric immersions `Ψ₂(f) = (g(f), K⁺(f)) ∈ Sym²(ℝ^n)* × Sym⁴(ℝ^n)*`).

All target propositions use the actual `Psi2`, `ValidTarget2`, `psi2Op`, `GenMachine`,
`StrongGeneric`, `UniformCompactOpen`, and `idealPsi2` from `HigherOrderPDE`, preserving the
exact quantifier order: one common finite jet order `d`, one smooth machine `M`, and one strong
Whitney open-dense set `U` on all of `ℝ^n`, working simultaneously at every point `x ∈ ℝ^n`
and on every compact pair `K ⊆ interior L`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Gromov Gromov.Jets Gromov.Universal Gromov.Nash Gromov.Targets
open HigherOrderPDE HigherOrderPDE.Engine

namespace HigherOrderPDE.HigherIsometric.AllPoints

/-- Exact all-points global strong Whitney openness proposition for the Gromov `l = 2`
higher isometric operator `Ψ₂(f) = (g(f), K⁺(f))` in dimension `n` and codimension `q`.

Quantifier order:
1. A single finite jet order `d : ℕ`,
2. A single smooth right-inverse machine `M : GenMachine (psi2Op n q) d`,
3. A single strong Whitney open-dense set `U ⊆ C^∞(ℝ^n, ℝ^q)` (`StrongGeneric n q U`),
4. For every `X ∈ U`, every point `x ∈ ℝ^n` has `jet d X x ∈ M.domain`, and every compact
   pair `K ⊆ interior L` admits `UniformCompactOpen Psi2 ValidTarget2 X K L` for the same `X`. -/
def AllPointsOpenness2 (n q : ℕ) : Prop :=
  ∃ (d : ℕ) (M : GenMachine (psi2Op n q) d) (U : Set (R n → R q)),
    StrongGeneric n q U ∧
    ∀ X ∈ U,
      (∀ x : R n, jet d X x ∈ M.domain) ∧
      ∀ K L : Set (R n), IsCompact K → IsCompact L → K ⊆ interior L →
        UniformCompactOpen (Psi2 (n := n) (q := q)) ValidTarget2 X K L

/-- Existence of an actual polynomial multiplier `b ∈ idealPsi2 n q` carrying a finite regular
codimension-`(n + 1)` cover `Gromov.Curved.Poly.Cover S G b` of its failure locus `{b = 0}`. -/
def HasRegularCoverPsi2 (n q : ℕ) : Prop :=
  ∃ (b : RingX n q) (S : Finset (Index n q)) (G : Finset (RingX n q)),
    S.Nonempty ∧ b ∈ idealPsi2 n q ∧ b ∈ subringOf S ∧ Gromov.Curved.Poly.Cover S G b

/-- Algebraic avoidance of every set `B` of at most `n` jet coordinates by a nonzero multiplier
in `idealPsi2 n q`. -/
def AvoidsSmallSetsPsi2 (n q : ℕ) : Prop :=
  ∀ B : Finset (Index n q), B.card ≤ n →
    ∃ f ∈ idealPsi2 n q, f ≠ 0 ∧ Disjoint f.vars B

/-- Target proposition for `n = 2, q = 9` (the sharp codimension `qThreshold 2 + 1 = 9`). -/
def Target_2_9 : Prop := AllPointsOpenness2 2 9

/-- Target proposition for `n = 2` and all `q > qThreshold 2 = 8`. -/
def Target_n2 : Prop := ∀ q : ℕ, qThreshold 2 < q → AllPointsOpenness2 2 q

/-- Target proposition for `n = 1` and all `q > qThreshold 1 = 2`. -/
def Target_n1 : Prop := ∀ q : ℕ, qThreshold 1 < q → AllPointsOpenness2 1 q

/-- Full general-`n` target proposition above `qThreshold n`. -/
def Target_general : Prop := ∀ n q : ℕ, 0 < n → qThreshold n < q → AllPointsOpenness2 n q

/-- Any finite regular codimension-`(n + 1)` cover of a multiplier in `idealPsi2 n q` directly
compiles to `AllPointsOpenness2 n q` via `higher_isometric_global_openness_of_cover`. -/
theorem allPointsOpenness2_of_cover {n q : ℕ} (h : HasRegularCoverPsi2 n q) :
    AllPointsOpenness2 n q := by
  obtain ⟨b, S, G, hne, hb, _, hcov⟩ := h
  exact higher_isometric_global_openness_of_cover hne hb hcov

/-- Avoidance of every set of at most `n` jet coordinates yields a finite regular
codimension-`(n + 1)` cover `HasRegularCoverPsi2 n q` via `Curved.Poly.certificate_of`. -/
theorem hasRegularCoverPsi2_of_avoids {n q : ℕ} (hq : 0 < q) (h : AvoidsSmallSetsPsi2 n q) :
    HasRegularCoverPsi2 n q := by
  obtain ⟨b, hb, S, G, hne, hbs, hcov⟩ :=
    Gromov.Curved.Poly.certificate_of hq (idealPsi2 n q) h
  exact ⟨b, S, G, hne, hb, hbs, hcov⟩

/-- `AllPointsOpenness2 n q` strictly strengthens the fixed-point theorem
`higher_isometric_sharp_openness`: the same `(d, M, U)` works simultaneously at every `x₀ : R n`
and on every compact neighborhood `L` of `x₀`. -/
theorem allPointsOpenness2_implies_fixed_point {n q : ℕ} (h : AllPointsOpenness2 n q)
    (x₀ : R n) :
    ∃ (d : ℕ) (S : GenMachine (psi2Op n q) d) (U : Set (R n → R q)),
      StrongGeneric n q U ∧
      ∀ X ∈ U,
        ∃ L : Set (R n), IsCompact L ∧ x₀ ∈ interior L ∧
          (∀ x ∈ L, jet d X x ∈ S.domain) ∧
          ∀ K : Set (R n), IsCompact K → K ⊆ interior L →
            UniformCompactOpen (Psi2 (n := n) (q := q)) ValidTarget2 X K L := by
  obtain ⟨d, M, U, hgen, hall⟩ := h
  refine ⟨d, M, U, hgen, fun X hX => ?_⟩
  obtain ⟨hdom, hopen⟩ := hall X hX
  let L : Set (R n) := Metric.closedBall x₀ 1
  have hL : IsCompact L := isCompact_closedBall x₀ 1
  have hx₀ : x₀ ∈ interior L :=
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)
  exact ⟨L, hL, hx₀, fun x _ => hdom x, fun K hK hKL => hopen K L hK hL hKL⟩

end HigherOrderPDE.HigherIsometric.AllPoints
end
