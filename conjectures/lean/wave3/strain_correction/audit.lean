import higher_order_pde.monge_ampere.all_points
open scoped BigOperators ContDiff
open MvPolynomial Matrix Module Filter Topology Set
open Gromov Gromov.Jets Gromov.Universal Gromov.Targets Gromov.Nash Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Descent Gromov.Curved.Conormal
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.HigherIsometric.Axis
open HigherOrderPDE.HigherIsometric.AllPoints

open HigherOrderPDE.MongeAmpere
example {n k : ℕ} (hn : 0 < n) (hk : kThreshold n < k) :
    ∃ (d : ℕ) (S : GenMachine (vkOp n k) d) (U : Set (R n → R (k + n))),
      StrongGeneric n (k + n) U ∧
      ∀ v : R n → R k, ∀ w : R n → R n,
        packVK v w ∈ U →
        (∀ x : R n, jet d (packVK v w) x ∈ S.domain) ∧
        ∀ K L : Set (R n), IsCompact K → IsCompact L → K ⊆ interior L →
          UniformCompactOpen (VKPacked (n := n) (k := k)) IsSymMat (packVK v w) K L ∧
          ∀ (m : ℕ) (r : ℝ), 0 < r →
            ∃ (s : ℕ) (ε : ℝ), 0 < ε ∧
              ∀ {e : R n → Mat n}, ContDiff ℝ ∞ e → (∀ x, IsSymMat (e x)) →
                Off K e → Gromov.Nash.Small s e ε →
                ∃ (vt : R n → R k) (wt : R n → R n),
                  ContDiff ℝ ∞ vt ∧ ContDiff ℝ ∞ wt ∧
                  Off L vt ∧ Off L wt ∧
                  Gromov.Nash.Small m vt r ∧ Gromov.Nash.Small m wt r ∧
                  VK (v + vt) (w + wt) = VK v w + e ∧
                  DetHess (v + vt) = DetHess v - C2 e := monge_ampere_all_points_openness hn hk
#print axioms HigherOrderPDE.MongeAmpere.monge_ampere_all_points_openness
