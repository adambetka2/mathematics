# Can one universal multiplier survive at a flat connection?

[Equivalence](../../../results/gromov-42-curved-targets/lean/gromov/curved/dilation/criterion.lean) · [The two residual cases](../../../results/gromov-42-curved-targets/lean/gromov/curved/degeneration/joint.lean) · [Original statement](../../../results/gromov-42-curved-targets/lean/gromov/curved/statement.lean)

Let $R=\mathbb R[X,\gamma]$ be the jet ring and $I$ the [universal multiplier ideal](../../../results/gromov-42-curved-targets/lean/gromov/curved/conormal_system.lean). Write $\pi:R\to\mathbb R[X]$ for setting every connection derivative to zero. A useful test is
$$
\mathrm{Lift}(n,q)\quad\Longleftrightarrow\quad
\exists f\in I,\quad\pi(f)\ne0.
$$
For $n>0$, $q>n(n+1)/2$ and $q\ge2n$, [persistent_iff and canonical](../../../results/gromov-42-curved-targets/lean/gromov/curved/dilation/criterion.lean) prove
$$
\mathrm{Persistent}(n,q)
\ \Longleftrightarrow\ I\subseteq\ker\pi
\ \Longleftrightarrow\ \neg\mathrm{Lift}(n,q).
$$

The order matters. In the Euclidean proof a nonzero multiplier exists for equations **after** setting the connection to zero. Here the identity must hold for the universal equations **before** specialization. The image of the universal ideal is contained in the flat ideal. Equality has not been established.

## Mechanism

For a real $c\ne0$ and an arbitrary translation $z$, [act](../../../results/gromov-42-curved-targets/lean/gromov/curved/dilation/action.lean) sends
$$
X^a_\alpha\mapsto c^{-1}X^a_\alpha+\mathbf 1_{\alpha=0}z^a,\qquad
\gamma^a_{bc,\beta}\mapsto c^{|\beta|+1}\gamma^a_{bc,\beta}.
$$
The chain rule makes this substitution commute with every total source derivative. It multiplies each adjoint row by $c^{-1}$ and [preserves all multiplier identities](../../../results/gromov-42-curved-targets/lean/gromov/curved/dilation/preserve.lean).

A stable prime with all sufficiently high map variables free has all positive map variables free. Vary them while translating the zero-order ones. For each fixed nonzero $c$, a multiplier at the scaled connection vanishes on a [product of infinite sets](../../../results/gromov-42-curved-targets/lean/gromov/curved/dilation/grid.lean) of map values and derivatives. It vanishes identically as a polynomial in the map variables. Only nonnegative powers of $c$ remain in the scaled connection. [Interpolation in $c$](../../../results/gromov-42-curved-targets/lean/gromov/curved/dilation/path.lean) now permits $c=0$.

Conversely, $\ker\pi$ itself is a [stable prime with all map derivatives free](../../../results/gromov-42-curved-targets/lean/gromov/curved/dilation/flat.lean). If it contains $I$, the graded characteristic argument at this prime produces the persistent obstruction.

## What this buys

A single surviving multiplier would remove the persistent branch at the given dimensions. A failure would then require [a jump](../../../results/gromov-42-curved-targets/lean/gromov/curved/dilation/criterion.lean) in the kernel of the symbol at specialization. In particular
$$
\neg\mathrm{Case42}(10,56)\ \Longrightarrow\
\neg\mathrm{Lift}(10,56)\ \lor\ \mathrm{JumpAt}(10,56,2,1).
$$
Neither alternative by itself gives a counterexample to the geometric assertion.
