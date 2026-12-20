# Choosing the rows after the constraints

[Dimension theorem](../../../results/gromov-42-curved-targets/lean/gromov/curved/many/range.lean) · [Further extension](overlap.md) · [Projective pencil](pencil.md) · [Precise target](../../../results/gromov-42-curved-targets/lean/gromov/curved/statement.lean)

Set $s=n(n+1)/2$, $r=q-s>0$. [Many.range42](../../../results/gromov-42-curved-targets/lean/gromov/curved/many/range.lean) proves the simultaneous curved inverse for arbitrary smooth target metrics if $n\le8$ or $n\le3r+4$. For example, $13\to94$ and $16\to140$ lie on this second boundary. [Overlap.range42](../../../results/gromov-42-curved-targets/lean/gromov/curved/overlap/range.lean) improves the bound by one.

## The cost of the kernel

Start beyond the [previous range](mixed.md), so $n\ge 2r+7$. If $n\le3r+4$, the [kernel count](../../../results/gromov-42-curved-targets/lean/gromov/curved/coisotropic/cost.lean) still forces a two-dimensional kernel. Choose independent columns $b,c$ in it. At fixed nonzero covector $\xi$, put $C_\xi z=z\xi$, $S=M(\ker C_\xi)$ for the normal matrix $M$. The quotient by $S$ has dimension at least $r+2$. Both $\dot M b$ and $\dot M c$ have to vanish in that quotient.

Here is the useful linear estimate. Suppose $O$ measures the restrictions on possible changes, $G$ is the surjective map measuring these two quotient outputs, and $\ker O\subseteq\ker G$. For every family $P$ of changes landing in $\ker G$,
$$
\operatorname{rank}(OP)\le \operatorname{rank}O-\operatorname{rank}G\le n-2(r+2).
$$
Indeed $G$ factors through the image of $O$, and $OP$ lands in the kernel of this surjective factor. [Loss](../../../results/gromov-42-curved-targets/lean/gromov/curved/many/loss.lean) allows the original space of changes to be infinite dimensional. The final family of [observations](../../../results/gromov-42-curved-targets/lean/gromov/curved/many/control.lean) tests all selected triples on one finite list of coefficients, with a single common $O$.

## What one row can do

Let $\ell$ bound the remaining rank, with $\ell+8\le n$. For the present argument we can use $\ell=r$. Fix pivot rows for $S$. For any three omitted coordinates, form the same six residual entries and skew bracket matrix $\Omega$ as in the [pencil proof](pencil.md).

1. [Motion](../../../results/gromov-42-curved-targets/lean/gromov/curved/many/motion.lean) varies each kernel member by a symmetric matrix killing $\xi$, modulo the span of $b,c$, with at most $\ell$ further conditions. [Probe](../../../results/gromov-42-curved-targets/lean/gromov/curved/many/probe.lean) then rules out a nontrivial identity $(u^\top b u)(u\cdot v)+(u^\top c u)(u\cdot w)=0$ for every integral $u$.
2. [Frame](../../../results/gromov-42-curved-targets/lean/gromov/curved/many/frame.lean) proves independence of the three left relations modulo $\xi$. A dependence among the six momentum gradients would force their span to have dimension at least $n-1-\ell\ge7$. [Rank](../../../results/gromov-42-curved-targets/lean/gromov/curved/many/rank.lean) therefore proves independence of all six.
3. Before imposing $O$, a pure cubic change in one omitted coordinate can generate any elementary skew matrix touching its two entries. This follows by [dualizing the response](../../../results/gromov-42-curved-targets/lean/gromov/curved/many/row.lean) and applying both independence results. [Cross](../../../results/gromov-42-curved-targets/lean/gromov/curved/many/cross.lean) shows that the same change leaves every other triple with the same pivots omitting this coordinate from its six entries entirely unaffected.

## Picking a triple

Reserve one coordinate as a common first row. This leaves $r+1$ possible rows. Choose a basis for the span of their images under $O$ from individual row changes. Label each basis vector by a row generating it. At most $r$ labels occur counting repetitions. [Choice](../../../results/gromov-42-curved-targets/lean/gromov/curved/many/choice.lean) finds two distinct rows carrying at most one basis vector between them. The other basis vectors can be used freely to cancel restrictions, since they are invisible on the chosen triple.

The pencil $P(x,y)$ has no term internal to the reserved row. Therefore the [two selected rows](../../../results/gromov-42-curved-targets/lean/gromov/curved/many/plane.lean) suffice to generate both $P(1,0)$ and $P(0,1)$. Some nonzero combination survives the one possible remaining restriction. [Move](../../../results/gromov-42-curved-targets/lean/gromov/curved/many/move.lean) lifts it to a field derivation. The previous [moving](../../../results/gromov-42-curved-targets/lean/gromov/curved/pencil/separate.lean) and [persistent](../../../results/gromov-42-curved-targets/lean/gromov/curved/symbol_pair/line.lean) separation theorems each give a contradiction. This choice uses linear algebra over the evaluation field and no probability assumption about the restrictions.
