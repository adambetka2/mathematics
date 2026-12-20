# What a failure of item 42 would require

[Formal alternative](../../../results/gromov-42-curved-targets/lean/gromov/curved/coisotropic/alternative.lean) · [Precise two cases](../../../results/gromov-42-curved-targets/lean/gromov/curved/coisotropic/residual.lean) · [Proved dimension range](layer.md) · [Original statement](../../../results/gromov-42-curved-targets/lean/gromov/curved/statement.lean)

Put $s=n(n+1)/2$ and $r=q-s>0$. The first pair outside the [current dimension theorem](../../../results/gromov-42-curved-targets/lean/gromov/curved/reorder/range.lean) is $10\to56$. The initial reduction gives two specific algebraic configurations. For $8\to37$ the [two-layer argument](../../../results/gromov-42-curved-targets/lean/gromov/curved/symbol_pair/boundary.lean) excludes a persistent component and the [ratio argument](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/exclusion.lean) excludes the moving case in the displacement construction. The implication goes from failure to an obstruction, so finding an obstruction would still leave the geometric problem open.

In adapted coordinates the symbol on a symmetric matrix $z$ is
$$
B(\xi)z=(c z\xi,Mz),\qquad \xi\ne0,\quad c\ne0.
$$
Write $\psi$ for evaluation at the selected point. The construction supplies an ideal $J\subseteq\ker\psi$ closed under Poisson brackets, containing all maximal minors. The dimension $k$ of the kernel of the evaluated matrix satisfies
$$
2\le k,\qquad k(r+k)\le d.
$$

| Origin of the point | Ideal $J$ | Available constraints $d$ | At $8\to37$ |
| --- | --- | --- | --- |
| Persistent component | Annihilator of the graded module | $n-1$ | Excluded by the two-layer calculation |
| Moving component | Prime of the displaced conormal | $n$ | Excluded in [the displacement construction](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/range.lean) using the ratio of the two columns |

For the [count](../../../results/gromov-42-curved-targets/lean/gromov/curved/coisotropic/cost.lean) fix $\xi$ and let $S=M(\ker(z\mapsto z\xi))$. Before imposing compatibility, varying $M$ realizes every map $\ker B\to K^m/S$ by $z\mapsto [\dot Mz]$. Differentiating $Bz=0$ forces that map to vanish. Since $m\ge q-n$ and $\dim S=s-n-k$, this requires at least $k(r+k)$ conditions. In particular $k=2$ if $n<3(r+3)$.

## Why the kernel has to jump

The [low order algebra](../../../results/gromov-42-curved-targets/lean/gromov/curved/coisotropic/low.lean) restricts variations in map derivatives above the Hessian. It puts no order limit on the target coefficients. Suppose a polynomial vector $v$ in this algebra obeys $Bv=0$ modulo $J$, and $b=\psi v\ne0$. Any variation $V$ killing the low order relations of $J$ then has $(VB)b\in\operatorname{im}B$ by the product rule.

If a low order $F\in J$ has nonzero momentum gradient, choose an integral direction $u$ with $u\cdot\psi F_\xi\ne0$ and $u^\top b u\ne0$. [Iterated brackets](../../../results/gromov-42-curved-targets/lean/gromov/curved/coisotropic/rank.lean) and the free high derivatives force each pure normal Hessian variation to agree on the low order relations with a scalar multiple of the same momentum variation $\partial_u$. Consequently every normal basis vector lies in
$$
\operatorname{im}B+K(\partial_u B)b .
$$
The top projection is surjective, so the full space of at least $q$ outputs would be covered. A singular matrix with $s$ columns plus one vector has rank at most $s<q$. Thus every such momentum gradient vanishes. Applying the same argument to pure momentum derivatives gives all the lifts excluded by the [image variation argument](../../../results/gromov-42-curved-targets/lean/gromov/curved/image_motion.lean). This proves [vanishing of every such vector](../../../results/gromov-42-curved-targets/lean/gromov/curved/coisotropic/syzygy.lean). The [exclusion](../../../results/gromov-42-curved-targets/lean/gromov/curved/coisotropic/exclusion.lean) also shows that the full evaluation ideal cannot satisfy the low order bracket tests.

For the moving prime, take its fraction field. If its kernel had dimension at least $k$, choose $k$ coordinate rows separating the special kernel and complete them to an invertible square matrix with rows of $B$. Its determinant remains nonzero over the generic field. The projection of the generic kernel to the $k$ coordinates is then an isomorphism. The [adjugate construction](../../../results/gromov-42-curved-targets/lean/gromov/curved/coisotropic/section_result.lean) clears the denominator and produces exactly the forbidden vector $v$. The maximal minors already give a nonzero generic kernel, proving the [strict jump](../../../results/gromov-42-curved-targets/lean/gromov/curved/coisotropic/jump.lean).

The persistent annihilator need not be prime. Replacing it by a radical would require a separate bracket argument. In the moving case Poisson closure of $J$ need not extend to $\ker\psi$. The [ratio argument](mixed.md) bypasses this issue for $n=2r+6$. The [joint cubic and fourth derivative argument](coupled.md) forces a persistent obstruction for any failure at $9\to46$. The [local square argument](layer.md) excludes it.
