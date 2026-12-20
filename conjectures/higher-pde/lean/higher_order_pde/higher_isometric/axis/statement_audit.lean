import higher_order_pde.higher_isometric.axis

/-! Expand all quantifiers of compactly supported openness, including
the moving center map and the target symmetry constraints. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov Gromov.Jets Gromov.Targets Gromov.Nash
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.HigherIsometric HigherOrderPDE.HigherIsometric.Axis

example : AllPoints.Target_general := general

example {n q : ℕ} (hn : 0 < n)
    (hq : (n+1).choose 2 + (n+3).choose 4 < q) :
    ∃ (d : ℕ) (M : GenMachine (psi2Op n q) d) (U : Set (R n → R q)),
      ((∀ X ∈ U, ContDiff ℝ ∞ X) ∧
        (∀ X ∈ U, ∃ w : Window n (R n), ∀ Y, ContDiff ℝ ∞ Y →
          Close w (localMap X) (localMap Y) → Y ∈ U) ∧
        (∀ X, ContDiff ℝ ∞ X → ∀ w : Window n (R n),
          ∃ Y ∈ U, Close w (localMap X) (localMap Y))) ∧
      ∀ Y ∈ U, (∀ x : R n, jet d Y x ∈ M.domain) ∧
        ∀ K L : Set (R n), IsCompact K → IsCompact L → K ⊆ interior L →
        ∀ (m : ℕ) (r : ℝ), 0 < r →
          ∃ (s : ℕ) (ε : ℝ), 0 < ε ∧
            ∀ {X : R n → R q} {e : R n → Target2 n},
              (∀ x ∈ L, Reg X x) → (∀ x ∈ L, Control s (X - Y) x ε) →
              ContDiff ℝ ∞ e →
              (∀ x, (∀ i j, (e x).1 i j = (e x).1 j i) ∧ IsSymTen (e x).2) →
              Off K e → Small s e ε →
                ∃ u : R n → R q, ContDiff ℝ ∞ u ∧ Off L u ∧ Small m u r ∧
                  (fun x => (metric2 (X+u) x, extrinsic4 (X+u) x)) =
                    (fun x => (metric2 X x, extrinsic4 X x)) + e := by
  apply all_points hn
  simpa only [qThreshold,symDim,show n+2-1=n+1 by omega,show n+4-1=n+3 by omega] using hq

example : AllPoints.AllPointsOpenness2 3 22 := three
example : AllPoints.AllPointsOpenness2 4 46 := four

example (n q : ℕ) (r : Fin q) :
    ∑ j : Col n, (MvPolynomial.X (r,letter j) : Universal.RingX n q) • unknown n q j =
      (6 : ℕ) • F_Psi2 n q r := row_identity n r
