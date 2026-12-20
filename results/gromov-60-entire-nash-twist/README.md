# 2. G60, entire Nash twist

Source — [G60, entire Nash twist](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=51)

## Target from the shortlist

**Direct, displayed cubic system and higher diagonal analogues.** A polynomial curve cancels every mixed term. See [proof note B](../../docs/plan/targets.md).

## Statement check

Gromov p. 51, question 60, displays both cubic normalizations and a
mixed contraction. For the diagonal tensor the [statement](lean/nash_twist/statement.lean)
requires the entire binary form in the value and derivative to be
$u^p+v^p$. This also forces the other mixed coefficients to vanish.
There is no prescribed target dimension. A targeted public Lean search
on 20 December 2026 for Gromov 60 and entire Nash twists found no match.

## Result

[Polynomial twist](lean/nash_twist/proof.lean) passed for every degree at least two. The
[audit](lean/nash_twist/audit.lean) derives the three printed cubic equations and checks
axioms. The polynomial jets of 1, x, x² and x³ generate both the square
and the cube of the velocity. Multiplication and polarization give all
higher degrees without changing the domain of holomorphy.
