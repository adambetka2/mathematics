# Follow the kernel line through a rank jump

[Dimension theorem](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/range.lean) · [Statement of item 42](../../../results/gromov-42-curved-targets/lean/gromov/curved/statement.lean) · [Why the previous test stops](pencil.md#why-a-third-parameter-fails) · [Persistent case](symbol-pair.md)

Let $s=n(n+1)/2$ and $r=q-s>0$. [Mixed.range42](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/range.lean) proves generic infinitesimal invertibility for every allowed smooth target metric of any signature when
$$
n\le 2r+6.
$$
This includes every $n\le8$. The new boundary begins at $8\to37$ and $10\to57$. It concerns a simultaneous finite-order right inverse. The argument gives no numerical order bound, no global solution for a prescribed metric, and no assertion about equality $q=s$.

## The additional datum

On $n=2r+6$ the [two-layer argument](../../../results/gromov-42-curved-targets/lean/gromov/curved/symbol_pair/boundary.lean) excludes a persistent component. [Displacement](slice.md) would therefore give a prime $J$ closed under Poisson brackets, a generic field evaluation $\phi$ with kernel $J$ and a special evaluation $p$ killing $J$. We extend the field at the displaced point to an algebraic closure **before** constructing the allowed variations. At the special point the symbol has a [two-dimensional kernel](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/gap.lean).

Eliminate the independent rows, keeping three omitted normal rows. The [remaining columns](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/board.lean) $f,g$ vanish at the special point. Their minors lie in $J$. If all six entries vanish generically, all brackets vanish there too, contradicting [the cubic variations](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/rich.lean). Otherwise a [choice of column order](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/direction.lean) gives a generically nonzero $g$ and a ratio $u$ with
$$
\phi(f)=u\,\phi(g).
$$
A valuation dominating the specialization gives a finite limiting ratio $t$ in the chosen field. More precisely, for an indeterminate $X$, every relation in the kernel of evaluation at $(\phi,u)$ also vanishes at $(p,t)$. This uses the [univariate specialization lemma](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/specialize_result.lean). Neither column is divided by its value at the special point.

## The equations

Hold $X$ fixed in the brackets. Put $F=f-Xg$. For cyclic indices $i,j,k$ put
$$
a_i=\{F_j,F_k\},\qquad B_{i\ell}=\{F_i,g_\ell\},\qquad
T_{i\ell}=\{F_\ell,\{F_j,F_k\}\},\qquad a_i'=B_{kj}-B_{jk}.
$$
The Hamiltonian of $f_jg_k-f_kg_j$ descends to a derivation $D_i$ in the generic field. The [product rule](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/dynamics.lean) applied to $f=u g$ gives, at $X=u$,
$$
(D_i u) g = a_i g - e_i(a\cdot g).
$$
One nonzero coordinate of $g$ and an off-diagonal equation first give $a\cdot g=0$, then $D_i u=a_i$ for all $i$. Writing $c_i=g\times e_i$, the equations become
$$
D_i g=B^\top c_i,\qquad D_i a=a'a_i+T c_i.
$$
Here and below the dot product is bilinear over a field of characteristic zero.

## If some $a_i(t)$ is nonzero

Differentiating $a\cdot g=0$ gives
$$
(a'\cdot g)a_i+(Ba+T^\top g)\cdot c_i=0.
$$
Eliminating $a'\cdot g$ and cancelling a nonzero generic coordinate of $g$ yields [one scalar relation](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/compatibility.lean)
$$
a^\top B a + g^\top T a=0 .
$$
Every $D_i$ sends the original coefficient ring to elements vanishing at the special point. If $D_i u=a_i$ specializes to a nonzero value, [differentiating a minimal relation](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/ratio.lean) forces every polynomial relation on $u$ to specialize to the zero polynomial. Thus $a(y)^\top B(0)a(y)=0$ for every $y$, since $g$ specializes to zero and the varying part of $B$ is skew.

The kernel constraints cost at least $2(r+2)=n-2$ of the $n$ available conditions. Some [nonzero combination of any three](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/loss.lean) compatible proposals survives. [Motion of the kernel](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/motion.lean), [independence of the probes](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/probes.lean) and [the momentum rank bound](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/rank.lean) imply that unrestricted cubic changes span all skew forms on the six entries. This still leaves two possible linear conditions on them.

The constant term $a(0)$ cannot vanish because one can propose its three coordinate changes. If $a(y)$ stayed in a single line, two independent changes of its quadratic coefficient and one change of its linear coefficient transverse to that line would all be forbidden. Hence there are [linear functions](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/directions.lean) giving two polynomials $P,Q$ on the vector $a(y)$ with $P(0)\ne0$, $Q(0)=0$ and $Q\ne0$. Propose [symmetric changes](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/symmetric.lean) of $B(0)$ measuring $P^2,PQ,Q^2$. They fix the entire vector polynomial. The scalar identity forces a nontrivial linear dependence of the three products, first at all natural numbers, hence polynomially. Evaluation at zero, cancellation of $Q$ and evaluation again [rule this out](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/moving.lean).

## If $a(t)=0$

Three equations and one moving scalar use the remaining two conditions. [Saturation](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/saturation.lean) proves $a'(t)\ne0$ and that every proposed pure variation preserving $a(t)$ with fixed $t$ lifts. Combine it with two changes of $a$ independent modulo the line through $a'(t)$. The differentiated equation forces both extra coefficients and the velocity of $t$ to vanish. Consequently a [compensated cubic change](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/cross.lean) moves $B$ in the direction $B_* - B$ for any prescribed $B_*$.

To see what is left of the generic relation, retain the products $z=a\otimes g$ and $w=g\otimes g$. They have 15 independent coordinates before imposing the trace. At least one product is generically nonzero. A [nonzero linear functional on these generators](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/witness.lean) survives specialization. The trace of $z$ is zero. At this point the $D_i$ also kill the ratio after specialization. The product rule thus forces the trace to vanish after every word in the [induced linear actions](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/action.lean).

There is one more independent change. For the selected kernel member $b$, a fourth derivative of the map in omitted row 2 along $v^{\otimes4}$ fixes $B$ and changes $T$ by
$$
\text{scale}\,(v^\top b v)\,(d\times e_2)d^\top,\qquad
d_i=v^\top b u_i,
$$
where $u_i$ are the normalized left relations. The scale is invertible. [Projection](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/projection.lean) proves that $d$ ranges over the entire three-space. A dependence would force a space of dimension at least $n-1$ into four dimensions plus at most two losses. [Interpolation](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/interpolate.lean) removes the nonzero quadratic factor in the polynomial ring before setting $d=e_1$. This gives the change $\dot T=E_{01}$ even if the quadratic factor vanishes on that particular fibre.

For $B_*=E_{00}+E_{12}$ and $T_*=E_{01}$, [exact linear combinations](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/sparse.lean) of traces through three steps force all 15 coordinates to vanish. [Transfer](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/transfer.lean) uses two differential shifts. First move $B$ with $T_*$ fixed in the test. Then use the change of $T$ fixing $B$ and normalize by its $01$ entry. This forces the actual functional to vanish, a contradiction. [Exclusion](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/exclusion.lean) and [Range](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/range.lean) finish the proof without assuming Poisson closure of a specialized radical.

## Remaining range at this step

[Mixed.reduced42](../../../results/gromov-42-curved-targets/lean/gromov/curved/mixed/range.lean) leaves exactly $n\ge9$ and $1\le r\le\lfloor(n-7)/2\rfloor$ in this reduction. The next pair is $9\to46$. The moving case can have three spare conditions. This reduction alone leaves the persistent case undecided. The implication from failure to either algebraic obstruction has no proved converse.

[Choosing the rows](many.md) and [using their shared interactions](overlap.md) subsequently reach $n\le3r+5$. The [local square argument](layer.md) closes $9\to46$.
