module

public import expander_cutoff.basic
public import expander_cutoff.fisher_harnack
public import expander_cutoff.left_right
public import expander_cutoff.subadditive
public import expander_cutoff.teleportation
public import expander_cutoff.advanced
public import expander_cutoff.parabolic

/-!
# Vertex-Transitive Expander Cutoff: Complete Formalized Theory

Root aggregator importing all seven formalization modules:
1. `expander_cutoff.basic`: constructive continuous-time reversible Markov semigroups,
   martingale varentropy representation, spectral gap `L²` contraction, and quantitative
   Salez varentropy-to-TV cutoff window bridge.
2. `expander_cutoff.fisher_harnack`: universal Poisson–Harnack `χ²` and Fisher information
   bounds via the globally convex supporting-tangent inequality for `f_-(u) = (max 0 (-log u))²`,
   non-equilibrium `χ²` dissipation, and the radial obstruction to Pedrotti–Salez's local
   product condition on expanders.
3. `expander_cutoff.left_right`: curvature-free Twisted Left–Right Bakry–Émery (`κ = 0`)
   contraction on every finite group, Exact Left–Right Inversion-Defect Varentropy Identity,
   sharp `(5/3, 64/3)` Inversion-Defect Varentropy Bound, universal quotient lift for
   vertex-transitive graphs, and unconditional `O(√(log |V|))` cutoff for all weakly
   symmetric (symmetric Gelfand-pair) bounded-degree expanders beyond `κ ≥ 0`.
4. `expander_cutoff.subadditive`: vertex-transitive `s = t` endpoint KL gradient regularity,
   entropy subadditivity, exact `L¹` surprisal concentration from non-negative bridge
   surprisal, and the `L¹`-surprisal-to-TV cutoff window bridge.
5. `expander_cutoff.teleportation`: exact sharpness of the bounded-degree hypothesis in
   ProofAtlas Rank 455 via reversible vertex-transitive teleportation expanders with
   enhanced spectral gap and strictly bounded-away-from-1 mixing-time ratio.
6. `expander_cutoff.advanced`: exact varentropy ODE & Bihari entropy-production-variance
   criterion, supermodular two-parameter left–right variance surface & universal martingale
   first-half dominance, exact Duhamel commutator & middle-insertion `χ²` bound, weighted
   Cartesian product tensorization of entropy & varentropy, and the exact reversal-symmetric
   shift-1-Lipschitz quadratic-variance no-go barrier (`Var ≥ M² / 304`).
7. `expander_cutoff.parabolic`: universal Poisson time-Fisher inequality (`E[(L p_t / p_t)²] ≤ 1/t`),
   universal entropy concavity on every vertex-transitive graph (`H''(u) ≤ 0`), exact local-KL
   varentropy evolution ODE (`V'(u) = 2E - 4H' + 2 Cov(ℓ, R_u)`) & sharp local-KL Bihari bound,
   exact heat-kernel Jensen-gap defect cancellation (`2 δ̃_s = J_s^R - J_s^L`), and finite Rényi-2
   `L¹` surprisal concentration (`E|-log μ - H₁| ≤ 2(H₁ - H₂) + 2 e⁻¹`).
-/
