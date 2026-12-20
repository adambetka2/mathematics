# The dimension cost of invisible derivatives

[Lean entry point](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/bounds.lean) · [Unpacked quantifiers](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/bounds/statement_audit.lean) · [Operator](../../../results/gromov-higher-order-pde/lean/higher_order_pde/defs/waring.lean) · [Affine construction](exact.md) · [Nonlinear construction](cone.md)

Let $s_d=\binom{n+d-1}{d}$. For odd $p\ge3$ let $m(n,p)$ be the least $q$ such that a **single** smooth $H(x,a)$ with values in $\mathbb R^q$ works for every symmetric degree $p$ tensor field $c$ on $\mathbb R^n$. At every differentiability point with symmetric value, require

$$
\sum_{i=1}^q \left(d[H_i(x,c(x))]\right)^{\otimes p}=c(x).
$$

The formal input contains all ordered components. Restriction to symmetric inputs and extension by the linear symmetrization convention use the representative of each unordered tuple. Every output identity is checked on ordered tuples.

## Bounds

For $n\ge1$ we obtain

$$
p s_p+n\ \le\ m(n,p)\ \le\ \min\{p(s_p+s_{p-1}),\ (p+1)(s_p+1)\}.
$$

In particular, $64\le m(4,3)\le84$. The formula is allowed to be nonlinear and the lower bound assumes no readout, injectivity, or support condition. A [local version](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/bounds/lower.lean) only needs the full tangent identity on one open patch of the bundle, with a globally smooth map. The lower bound argument works also for $p=2$ if such an identity is assumed.

For $n\ge2$ let $r=\lfloor\sqrt{n+p-1}\rfloor$. The [explicit estimate](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/bounds/asymptotic.lean) is

$$
1+\frac{n}{p s_p}\ \le\ \frac{m(n,p)}{p s_p}\ \le\ 1+\frac{2}{r}.
$$

Thus the leading term $p s_p$ is sharp uniformly as $n+p$ grows in this range. Indeed, for $p\le r$ the affine excess fraction is $s_{p-1}/s_p=p/(n+p-1)\le1/r$. For $p\ge r$ the nonlinear excess fraction is at most $2/p$ since $s_p\ge p+1$. Lean checks the inequalities after multiplication by the positive denominators.

## Why the lower bound grows with the degree

1. Write $z=(x,a)$ for a point of the symmetric tensor bundle and $L_i=dH_i(z)$. Varying the input derivative forces the [identity on the total space](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/exact_result/tautological.lean)
   $\sum_i L_i(v,b)^p=a(v,\ldots,v)$.
   In particular the left side ignores $b$ completely.
2. On an open patch choose a point maximizing the number of nonzero subset sums of the powers, considered as polynomials. Those sums stay nonzero near the point. Maximality forces all zero sums to stay zero there. [Discard a largest zero group](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/bounds/reduce.lean). The reduced family still induces the tautological form on a neighborhood and no nonempty subfamily cancels at the chosen point.
3. Its full differential is [injective](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/bounds/local_result.lean). A kernel vector must be vertical by varying $a$. Differentiating the independence of vertical velocity and commuting the two derivatives shows that the corresponding tensor variation vanishes on all diagonal inputs, hence is zero. The full rank is $n+s_p$ and the vertical rank is $s_p$.
4. Write $b_i$ for the vertical restriction of $L_i$, $k=p-1$, and $w_i=L_i^k$. For every vertical input $y$ one has $\sum_i b_i(y) w_i=0$. Split the $w_i$ into groups whose spans form a direct sum, repeating until each group is connected in the linear matroid. The [annihilation identity holds within each group](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/bounds/orthogonal.lean).
5. In one such group of size $N$, let $d,e,f$ denote the ranks of the $L_i,b_i,w_i$. The annihilation identity gives $N\ge e+f$. The rank drops strictly on vertical restriction, so $d\ge e+1$. Indeed the covector $\sum_i L_i(v)^k L_i$ kills all vertical vectors and is nonzero for some $v$ by step 2.
6. The connected product rank inequality gives $f\ge k(d-1)+1$. This inequality is established in the tensor literature, see [Lovitz and Petrov, Theorems 4 and 6](https://arxiv.org/pdf/2103.15633#page=11). Our [Lean argument](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/bounds/linked.lean) proves the needed version directly. A minimal new group intersecting the previous span adds all but one of its cardinality to the product rank. Contract its shortest relation in each factor to bound the combined rank increase of the factors. For powers, polarization by one derivative provides the contraction.
7. Consequently $N\ge e+k(d-1)+1\ge ke+d$. [Summation over the groups](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/bounds/cost.lean) and step 3 give $q\ge(p-1)s_p+(n+s_p)$.

The lower bound concerns rules that depend only on the point and the prescribed value there. It leaves open the unrestricted minimum in [Gromov's problem 13](https://courant.nyu.edu/~gromov/probability%202022-23/NY2023/nash-Dec-2015.pdf#page=9), which also allows different regularities, domains and methods of choosing the realizing functions. We make no priority claim.

Run `./verify.sh bounds-waring` from the math checkout for the independent statement and axiom checks and four kernel replays.
