module

public import HigherOrderPDE.HigherIsometric.AllPoints.Statement
public import HigherOrderPDE.HigherIsometric.AllPoints.Symmetry
public import HigherOrderPDE.HigherIsometric.AllPoints.Dndescent
public import HigherOrderPDE.HigherIsometric.AllPoints.Dnmatrix2
public import HigherOrderPDE.HigherIsometric.AllPoints.Exclusion2
public import HigherOrderPDE.HigherIsometric.AllPoints.GeneralN

@[expose] public section

set_option autoImplicit false
noncomputable section

open Gromov Gromov.Jets Gromov.Universal Gromov.Nash Gromov.Targets
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.AllPoints

theorem gromov_73_74_regular_cover_2_9 :
    ∃ (b : RingX 2 9) (S : Finset (Index 2 9)) (G : Finset (RingX 2 9)),
      S.Nonempty ∧ b ∈ idealPsi2 2 9 ∧ b ∈ subringOf S ∧ Gromov.Curved.Poly.Cover S G b :=
  psi2_cover_n2 (by decide : qThreshold 2 < 9)

theorem gromov_73_74_regular_cover_n2 {q : ℕ} (hq : qThreshold 2 < q) :
    ∃ (b : RingX 2 q) (S : Finset (Index 2 q)) (G : Finset (RingX 2 q)),
      S.Nonempty ∧ b ∈ idealPsi2 2 q ∧ b ∈ subringOf S ∧ Gromov.Curved.Poly.Cover S G b :=
  psi2_cover_n2 hq

theorem gromov_73_74_regular_cover_n1 {q : ℕ} (hq : qThreshold 1 < q) :
    ∃ (b : RingX 1 q) (S : Finset (Index 1 q)) (G : Finset (RingX 1 q)),
      S.Nonempty ∧ b ∈ idealPsi2 1 q ∧ b ∈ subringOf S ∧ Gromov.Curved.Poly.Cover S G b :=
  psi2_cover_n1 hq

theorem gromov_73_74_all_points_openness_2_9 :
    ∃ (d : ℕ) (M : GenMachine (psi2Op 2 9) d) (U : Set (R 2 → R 9)),
      StrongGeneric 2 9 U ∧
      ∀ X ∈ U,
        (∀ x : R 2, jet d X x ∈ M.domain) ∧
        ∀ K L : Set (R 2), IsCompact K → IsCompact L → K ⊆ interior L →
          UniformCompactOpen (Psi2 (n := 2) (q := 9)) ValidTarget2 X K L :=
  higher_isometric_all_points_openness_2_9

theorem gromov_73_74_all_points_openness_n2 {q : ℕ} (hq : qThreshold 2 < q) :
    ∃ (d : ℕ) (M : GenMachine (psi2Op 2 q) d) (U : Set (R 2 → R q)),
      StrongGeneric 2 q U ∧
      ∀ X ∈ U,
        (∀ x : R 2, jet d X x ∈ M.domain) ∧
        ∀ K L : Set (R 2), IsCompact K → IsCompact L → K ⊆ interior L →
          UniformCompactOpen (Psi2 (n := 2) (q := q)) ValidTarget2 X K L :=
  higher_isometric_all_points_openness_n2 hq

theorem gromov_73_74_all_points_openness_n1 {q : ℕ} (hq : qThreshold 1 < q) :
    ∃ (d : ℕ) (M : GenMachine (psi2Op 1 q) d) (U : Set (R 1 → R q)),
      StrongGeneric 1 q U ∧
      ∀ X ∈ U,
        (∀ x : R 1, jet d X x ∈ M.domain) ∧
        ∀ K L : Set (R 1), IsCompact K → IsCompact L → K ⊆ interior L →
          UniformCompactOpen (Psi2 (n := 1) (q := q)) ValidTarget2 X K L :=
  higher_isometric_all_points_openness_n1 hq

end HigherOrderPDE.HigherIsometric.AllPoints
end
