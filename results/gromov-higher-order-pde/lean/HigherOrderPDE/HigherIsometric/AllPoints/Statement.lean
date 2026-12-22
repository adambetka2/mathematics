module

public import HigherOrderPDE.HigherIsometric.SkipResult

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Gromov Gromov.Jets Gromov.Universal Gromov.Nash Gromov.Targets
open HigherOrderPDE HigherOrderPDE.Engine

namespace HigherOrderPDE.HigherIsometric.AllPoints

def AllPointsOpenness2 (n q : ℕ) : Prop :=
  ∃ (d : ℕ) (M : GenMachine (psi2Op n q) d) (U : Set (R n → R q)),
    StrongGeneric n q U ∧
    ∀ X ∈ U,
      (∀ x : R n, jet d X x ∈ M.domain) ∧
      ∀ K L : Set (R n), IsCompact K → IsCompact L → K ⊆ interior L →
        UniformCompactOpen (Psi2 (n := n) (q := q)) ValidTarget2 X K L

def HasRegularCoverPsi2 (n q : ℕ) : Prop :=
  ∃ (b : RingX n q) (S : Finset (Index n q)) (G : Finset (RingX n q)),
    S.Nonempty ∧ b ∈ idealPsi2 n q ∧ b ∈ subringOf S ∧ Gromov.Curved.Poly.Cover S G b

def AvoidsSmallSetsPsi2 (n q : ℕ) : Prop :=
  ∀ B : Finset (Index n q), B.card ≤ n →
    ∃ f ∈ idealPsi2 n q, f ≠ 0 ∧ Disjoint f.vars B

def Target_2_9 : Prop := AllPointsOpenness2 2 9

def Target_n2 : Prop := ∀ q : ℕ, qThreshold 2 < q → AllPointsOpenness2 2 q

def Target_n1 : Prop := ∀ q : ℕ, qThreshold 1 < q → AllPointsOpenness2 1 q

def Target_general : Prop := ∀ n q : ℕ, 0 < n → qThreshold n < q → AllPointsOpenness2 n q

theorem allPointsOpenness2_of_cover {n q : ℕ} (h : HasRegularCoverPsi2 n q) :
    AllPointsOpenness2 n q := by
  obtain ⟨b, S, G, hne, hb, _, hcov⟩ := h
  exact higher_isometric_global_openness_of_cover hne hb hcov

theorem hasRegularCoverPsi2_of_avoids {n q : ℕ} (hq : 0 < q) (h : AvoidsSmallSetsPsi2 n q) :
    HasRegularCoverPsi2 n q := by
  obtain ⟨b, hb, S, G, hne, hbs, hcov⟩ :=
    Gromov.Curved.Poly.certificate_of hq (idealPsi2 n q) h
  exact ⟨b, S, G, hne, hb, hbs, hcov⟩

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
