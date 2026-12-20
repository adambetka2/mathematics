# Two consecutive orders in the persistent case

[Statement of item 42](../../../results/gromov-42-curved-targets/lean/gromov/curved/statement.lean) · [Earlier exclusion](../../../results/gromov-42-curved-targets/lean/gromov/curved/graded_stationary.lean) · [Moving case and dimension theorem](pencil.md)

Write $s=n(n+1)/2$ and $r=q-s>0$. At $n=2(r+2)+1$, the old persistent-component count permits equality. [Persistent](../../../results/gromov-42-curved-targets/lean/gromov/curved/symbol_pair/persistent.lean) rules that out. This is one of two arguments needed for the new range.

A persistent component would give a stable prime with all positive map jets free. [Recovery](../../../results/gromov-42-curved-targets/lean/gromov/curved/graded_recovery.lean) gives a nonzero characteristic covector for the annihilator of the graded module. Each [homogeneous layer](../../../results/gromov-42-curved-targets/lean/gromov/curved/symbol_pair/scale.lean) of an annihilator still annihilates. Set one nonzero coordinate of the covector to one. Keeping the rest fixed costs at most $n-1$ linear conditions. The [count](../../../results/gromov-42-curved-targets/lean/gromov/curved/symbol_pair/budget.lean) forces two independent kernel vectors and equality with this smaller budget. The [calculation of the six gradients](quadratic.md) applies with that budget.

## Why keep the second order?

Write $R$ for the symbol ring, $S$ for the module of leading rows, $\pi$ for the quotient map, and $\psi$ for evaluation in the field. The ideal $\operatorname{ann}(R^s/S)$ is closed under Poisson brackets. We have no primality or radicality assumption. In particular, the vanishing of the class of $f^2$ would give no reason to discard the class of $f$.

As in the quadratic argument, choose the matrix with two coordinate rows completing the independent rows of the symbol. Write $D$ for its determinant. The [adjugate identity](../../../results/gromov-42-curved-targets/lean/gromov/curved/symbol_pair/chart.lean) gives two generators $e_0,e_1$ after clearing $D$, with $\psi D\ne0$. For three omitted rows the residual coefficients $f_0,\dots,f_5$ vanish at the point, and
$$
r_a=f_{2a}e_0+f_{2a+1}e_1\in S,\qquad a=0,1,2.
$$
Write $\Omega_{ij}=\psi\{f_i,f_j\}$. If $\Omega\ne0$, there is a nonzero [functional](../../../results/gromov-42-curved-targets/lean/gromov/curved/symbol_pair/readout.lean) on the twelve elements $\pi(f_i e_m)$ respecting their relations after evaluating coefficients at $\psi$. Indeed a common clearing factor $a$ nonzero at the point would put $Da f_i$ in the annihilator for every $i$. Taking brackets would give $(\psi(Da))^2\Omega=0$.

For a minor $g=f_i f_l-f_j f_k$ of rows $(i,j),(k,l)$, use the two original differential relations with first layers $r_a,r_c$. Composition with a multiplier of symbol $u$ sends a pair of layers $(v,w)$ to
$$
(uv,uw+\partial_\xi u\cdot D_x v).
$$
Here $D_x$ denotes total source derivatives. [Compose](../../../results/gromov-42-curved-targets/lean/gromov/curved/symbol_pair/compose.lean) gives pairs with top layers $ge_0,ge_1$. Their second layers share a scalar diagonal term. This term [cancels](../../../results/gromov-42-curved-targets/lean/gromov/curved/symbol_pair/transport.lean) on every relation. The remaining contributions from the unknown lower layers include an extra vanishing factor and so have value zero on the functional after clearing $D$.

More explicitly, a functional with values $z_{b,m}$ gives a [new functional](../../../results/gromov-42-curved-targets/lean/gromov/curved/symbol_pair/action_law.lean) with values
$$
\Omega_{ib}z_{l,m}+\Omega_{lb}z_{i,m}
-\Omega_{jb}z_{k,m}-\Omega_{kb}z_{j,m}
-\begin{cases}
\Omega_{lj} z_{b,1}&m=0,\\
\Omega_{ik} z_{b,0}+(\Omega_{il}-\Omega_{kj})z_{b,1}&m=1 .
\end{cases}
$$
This formula includes the action on the two generators. The first four terms alone differentiate only the $f_b$.

Every functional so obtained satisfies $z_{2a,0}+z_{2a+1,1}=0$. At the [sparse example](../../../results/gromov-42-curved-targets/lean/gromov/curved/symbol_pair/sparse.lean) from the quadratic argument, twelve explicit rational combinations of observations through depth three force $z=0$. [Tree](../../../results/gromov-42-curved-targets/lean/gromov/curved/symbol_pair/tree.lean) transfers the test using a derivation moving $\Omega$ toward that example. The saturated budget supplies such a derivation, which also precludes $\Omega=0$. This contradiction excludes persistence. No involutivity of a radical is used.

## The next even boundary

[SymbolPair.only_moving](../../../results/gromov-42-curved-targets/lean/gromov/curved/symbol_pair/boundary.lean) excludes a persistent obstruction for the whole family $n=2r+6$, including $8\to37$ and $10\to57$. The [projective ratio proof](mixed.md) handles the moving alternative on this boundary.

Normalizing one component of the momentum saves one parameter. The resulting budget is $n-1=2(r+2)+1$. Two kernel vectors already cost $2(r+2)$, leaving one condition. The [pair of candidate changes](../../../results/gromov-42-curved-targets/lean/gromov/curved/pencil/lift.lean) therefore works with this budget. The observable from the two leading layers has twelve coordinates. Its matrix action differs from the one on the 21 symmetric coordinates of the moving problem.

[Words](../../../results/gromov-42-curved-targets/lean/gromov/curved/symbol_pair/words.lean) propagates the twelve coordinates through any finite sequence of actions. For the same skew pencil as in the [odd boundary proof](pencil.md), the [affine](../../../results/gromov-42-curved-targets/lean/gromov/curved/symbol_pair/affine.lean) and [infinite](../../../results/gromov-42-curved-targets/lean/gromov/curved/symbol_pair/endpoint.lean) charts have exact elimination identities. Words through length five suffice. [Line](../../../results/gromov-42-curved-targets/lean/gromov/curved/symbol_pair/line.lean) transfers the identities using a valuation at a pole and separate normalizations of the pencil and functional. This restricts a hypothetical failure on this boundary to a kernel jump from one to two. The [ratio argument](mixed.md) rules out this possibility.
