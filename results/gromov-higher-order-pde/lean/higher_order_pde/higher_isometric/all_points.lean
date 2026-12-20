module

public import higher_order_pde.higher_isometric.all_points.statement
public import higher_order_pde.higher_isometric.all_points.symmetry
public import higher_order_pde.higher_isometric.all_points.dndescent
public import higher_order_pde.higher_isometric.all_points.dnmatrix2
public import higher_order_pde.higher_isometric.all_points.exclusion2
public import higher_order_pde.higher_isometric.all_points.general_n

@[expose] public section

/-!
# HigherOrderPDE.HigherIsometric.AllPoints

Public entry point removing the fixed-point restriction (`x₀`) from Gromov Items 73–74
for the second-order higher isometric operator `Ψ₂(f) = (g(f), K⁺(f)) ∈ Sym²(ℝ^n)* × Sym⁴(ℝ^n)*`.

## Main Theorems

* `gromov_73_74_regular_cover_2_9` / `psi2_cover_n2`: constructs an actual polynomial multiplier
  `b ∈ idealPsi2 2 q` (`∀ q > qThreshold 2 = 8`, in particular `q = 9`) carrying a finite regular
  codimension-3 cover `Gromov.Curved.Poly.Cover S G b` of its failure locus `{b = 0}`.
* `gromov_73_74_all_points_openness_2_9` / `gromov_73_74_all_points_openness_n2`: proves that for
  `n = 2` and every `q > qThreshold 2 = 8` (starting at the sharp threshold `q = 9`), there exist
  one finite order `d`, one smooth `GenMachine (psi2Op 2 q) d`, and one strong Whitney open-dense
  set `U` on all of `ℝ²` such that for every `X ∈ U`, every point jet `jet d X x` lies in
  `M.domain` and every compact pair `K ⊆ interior L` admits `UniformCompactOpen Psi2 ValidTarget2 X K L`.
* `gromov_73_74_regular_cover_n1` / `gromov_73_74_all_points_openness_n1`: the complete
  `n = 1, q > qThreshold 1 = 2` (`q ≥ 3`) codimension-2 cover and all-points openness theorem.
* General-`n` unconditional infrastructure (`symmetry.lean`, `dndescent.lean`, `general_n.lean`):
  `shear_minimal_psi2`, `pderiv_zero_minimal_psi2`, `independent_twoJet_of_omit`,
  `last_active_ge_three`, `retarget_and_move_fixing_others`, `clearsDN_contradiction_of_symbol`,
  and the clean reduction `allPointsOpenness2_of_dn_symbol_step` isolating the single remaining
  finite-dimensional prolonged DN symbol step (`DNSymbolIsolationStep n q`) for `n ≥ 3`.
-/

set_option autoImplicit false
noncomputable section

open Gromov Gromov.Jets Gromov.Universal Gromov.Nash Gromov.Targets
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.AllPoints

/-- **Regular Codimension-3 Cover for `n = 2, q = 9`**: there exist an actual polynomial
multiplier `b ∈ idealPsi2 2 9`, a nonempty finite jet support `S`, and a finite regular
codimension-3 cover `Gromov.Curved.Poly.Cover S G b` of `{b = 0}`. -/
theorem gromov_73_74_regular_cover_2_9 :
    ∃ (b : RingX 2 9) (S : Finset (Index 2 9)) (G : Finset (RingX 2 9)),
      S.Nonempty ∧ b ∈ idealPsi2 2 9 ∧ b ∈ subringOf S ∧ Gromov.Curved.Poly.Cover S G b :=
  psi2_cover_n2 (by decide : qThreshold 2 < 9)

/-- **Regular Codimension-3 Cover for `n = 2` and ALL `q > qThreshold 2 = 8`**. -/
theorem gromov_73_74_regular_cover_n2 {q : ℕ} (hq : qThreshold 2 < q) :
    ∃ (b : RingX 2 q) (S : Finset (Index 2 q)) (G : Finset (RingX 2 q)),
      S.Nonempty ∧ b ∈ idealPsi2 2 q ∧ b ∈ subringOf S ∧ Gromov.Curved.Poly.Cover S G b :=
  psi2_cover_n2 hq

/-- **Regular Codimension-2 Cover for `n = 1` and ALL `q > qThreshold 1 = 2` (`q ≥ 3`)**. -/
theorem gromov_73_74_regular_cover_n1 {q : ℕ} (hq : qThreshold 1 < q) :
    ∃ (b : RingX 1 q) (S : Finset (Index 1 q)) (G : Finset (RingX 1 q)),
      S.Nonempty ∧ b ∈ idealPsi2 1 q ∧ b ∈ subringOf S ∧ Gromov.Curved.Poly.Cover S G b :=
  psi2_cover_n1 hq

/-- **All-Points Global Strong Whitney Openness for Gromov 73–74 (`n = 2, q = 9`)**:
explicit expanded quantifier signature with one common finite order `d`, one smooth
`GenMachine (psi2Op 2 9) d`, and one strong Whitney open-dense set `U` on all of `ℝ²`. -/
theorem gromov_73_74_all_points_openness_2_9 :
    ∃ (d : ℕ) (M : GenMachine (psi2Op 2 9) d) (U : Set (R 2 → R 9)),
      StrongGeneric 2 9 U ∧
      ∀ X ∈ U,
        (∀ x : R 2, jet d X x ∈ M.domain) ∧
        ∀ K L : Set (R 2), IsCompact K → IsCompact L → K ⊆ interior L →
          UniformCompactOpen (Psi2 (n := 2) (q := 9)) ValidTarget2 X K L :=
  higher_isometric_all_points_openness_2_9

/-- **All-Points Global Strong Whitney Openness for Gromov 73–74 (`n = 2`, ALL `q > 8`)**. -/
theorem gromov_73_74_all_points_openness_n2 {q : ℕ} (hq : qThreshold 2 < q) :
    ∃ (d : ℕ) (M : GenMachine (psi2Op 2 q) d) (U : Set (R 2 → R q)),
      StrongGeneric 2 q U ∧
      ∀ X ∈ U,
        (∀ x : R 2, jet d X x ∈ M.domain) ∧
        ∀ K L : Set (R 2), IsCompact K → IsCompact L → K ⊆ interior L →
          UniformCompactOpen (Psi2 (n := 2) (q := q)) ValidTarget2 X K L :=
  higher_isometric_all_points_openness_n2 hq

/-- **All-Points Global Strong Whitney Openness for Gromov 73–74 (`n = 1`, ALL `q > 2`)**. -/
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
