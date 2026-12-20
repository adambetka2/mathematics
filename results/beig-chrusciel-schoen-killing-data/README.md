# 37. Beig–Chruściel–Schoen, nongeneric Killing initial data

Source — [Beig–Chruściel–Schoen, nongeneric Killing initial data](https://arxiv.org/abs/gr-qc/0403042)

## Target from the shortlist

**Paper.** Start with an open dense finite-jet exclusion in the vacuum data class. Passing to genuine constrained data requires a perturbation theorem.

## Source and statement check

[BCS, §5, pp. 14–19](https://arxiv.org/pdf/gr-qc/0403042#page=14)
defines the vacuum constraints (5.1)–(5.2), the KID equations (5.3)–(5.4)
and their necessary integrability identities (5.6)–(5.8). The argument
after Proposition 5.4 considers the finite space W₁ with constraints and
their first derivatives zero. The open dense test here concerns that
finite order in three spatial dimensions. This is a formalization and
a direct construction in a problem with a published solution. Searches
for the arXiv identifier, authors and KID theorem with Lean and in the
[OpenAI mathematics catalogue](https://github.com/openai/math) found no
Lean proof of this density result. The repository already has a
[KID connection](../../constraints/lean/gromov/physics/einstein/defs.lean)
and an [explicit vacuum family](../../constraints/lean/gromov/physics/einstein/augmented/vacuum_identities.lean)
with a checked Gram determinant.

[The formal statement](lean/killing_data/statement.lean) works in orthonormal covariant
coordinates at one point. The data are Ric, K, ∇Ric, ∇K and ∇²K with
derivative slots first. In dimension three Ric determines the curvature.
The data satisfy symmetry, the contracted differential Bianchi identity,
the derivative commutator on K, and the constraints through first order.
The ten unknowns are the lapse, the shift, the lapse gradient and the
skew part of the shift derivative. Substitution of (5.3) and (5.4)
gives A and Hess. The uncommuted second line of (5.6) gives lie. In
(5.7), rho, J and their first derivatives vanish, leaving the cosmological
term inside the differentiated expression. With antisymmetrization
expanded, this gives curl. The exclusion tested here is that these two
arrays have trivial simultaneous kernel.

The chosen topology is the subspace topology on this explicit constrained
space. No identification theorem with coordinate Taylor coefficients,
differentiation of actual manifold solutions, or realization by perturbing
an exact vacuum solution is included in this formulation.

## Checked argument

[Wave3.KID.generic](lean/killing_data/proof.lean) supplies a single open set for each
cosmological constant Λ. Its intersection with the formal vacuum data
is dense in that space and excludes every nonzero compatible state.

1. Choose $K=0$ and $R_{ij}=2Λδ_{ij}/3$ at the reference point. Give
   the mixed entries of $B=∇K$ with three different indices values
   0, 1, 3 according to the derivative index, and set all others to
   zero. In $H=∇²K$ set $H_{22,01}=H_{22,10}=1$ with all others
   zero. Use the three matrices [seedV](lean/killing_data/seed.lean) for $V=∇Ric$.
   This satisfies all the constraints for every Λ. These data differ
   from the special family (5.9)–(5.11) in the paper.
2. Select ten equations from (5.6) and (5.7). At the reference data,
   the first four give $X_0, -X_0+X_1, -X_2, -N$. After these vanish
   the remaining six give nonzero multiples of the three lapse derivatives
   and three rotation components. [Linearity](lean/killing_data/linear.lean) identifies
   their action with a square matrix. Its [determinant](lean/killing_data/score.lean)
   is analytic in the data and nonzero at the reference point.
3. [The polynomial path](lean/killing_data/path.lean) starts at the reference data and ends
   at an arbitrary vacuum datum. It scales K by $s$ and interpolates Ric
   with weight $s^2$. The mixture for $∇Ric$ needs a trace correction
   that preserves contracted Bianchi. The mixture for $∇²K$ needs a
   commutator correction with zero differentiated momentum. The two
   explicit linear corrections W and L give [all eleven conditions](lean/killing_data/vacuum.lean)
   along the path. The path can change the mean curvature.
4. An open neighborhood of the endpoint missing the good vacuum data
   would force the determinant along the path to vanish on an interval.
   The real analytic identity theorem contradicts its value at the start.

Build with `lake build +killing_data.proof` and check
`lake env lean --root=results/beig-chrusciel-schoen-killing-data/lean -DwarningAsError=true results/beig-chrusciel-schoen-killing-data/lean/killing_data/audit.lean`.
The [audit](lean/killing_data/audit.lean) checks nonvacuity, the path and the final theorem
using only the three standard Lean axioms.
