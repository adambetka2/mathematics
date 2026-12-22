# Can local corrections certify a time-block estimate?

[Framework](../../quantum/README.md) · [Lean transfer theorem](../../quantum/lean/Gromov/Quantum/Transfer.lean) · [Exact matrix check](../../quantum/experiments/blocks.py) · [Earlier current test](../ym/bending/returns.md#one-averaged-current)

This is a finite-dimensional derivation on paper from the Lean criterion, with a symbolic test. Its purpose is to say exactly which correlations would let us test a proposed local construction. It assumes an existing positive symmetric transfer block $T=T_\tau$, after the OS null quotient, with unit vacuum $\Omega$. Set $D=I-T$, $0<d\le1$ and $0\le\varepsilon<1$.

## Four matrices from three times

Let $F$ have the centered source vectors as columns, $J$ the allowed trial vectors. Use real Hilbert space notation as in [Transfer](../../quantum/lean/Gromov/Quantum/Transfer.lean). Fix the family of trials by a physical rule, for example gauge-invariant local operators supported in a specified slab. We want one matrix $C$ such that $x=Fa$ has correction $y=JCa$ for **every** coefficient vector $a$.

| Input | Correlations needed |
| --- | --- |
| $G=F^*F$ | Source Gram matrix at zero |
| $H=J^*J$ | Trial Gram matrix at zero |
| $B=F^*DJ$ | Source-trial correlations at zero minus those at $\tau$ |
| $K=J^*D^2J$ | Trial correlations at $0,\tau,2\tau$ with weights $1,-2,1$ |

By expanding the squared norms, the two inequalities of `Repairs` on this source space are equivalent for this ansatz to

$$
\begin{aligned}
(1-\varepsilon)^2 G-d^2 C^*HC &\succeq 0,\\
(\varepsilon^2-1)G+BC+C^*B^*-C^*KC &\succeq 0.
\end{aligned}
$$

This checks linear combinations, including cancellations. Testing each column separately loses the cross terms. No matrix needs to be invertible. In particular $Fa=0$ forces $JCa=0$ by the cost bound, so the proposed repair descends through the source null space.

For fixed $d,\varepsilon$, searching for $C$ is semidefinite feasibility. Set $L=(\varepsilon^2-1)G+BC+C^*B^*$. The equivalent block tests are

$$
\begin{pmatrix}(1-\varepsilon)^2G & dC^*H\\dHC&H\end{pmatrix}\succeq0,\qquad
\begin{pmatrix}L&C^*K\\KC&K\end{pmatrix}\succeq0.
$$

Complete the squares using the auxiliary vectors $b+dCa$ and $b+Ca$ in the $H$ and $K$ seminorms, respectively. Their minima are zero for each $a$, even for singular matrices. This proves equivalence directly. Exact correlation inputs are assumed. A numerical optimizer by itself would still need certified bounds for the matrix entries and positive-semidefinite inequalities.

## Which quantifiers yield a physical estimate?

Suppose the union of the tested spaces $\operatorname{im} F$ is dense in $\Omega^\perp$ for the **same** system. Uniform $d>0$ and a passing test in each space give $d\|x\|\le\|Dx\|$ on that union by `Block.detect`. The corrections and even the residual fractions $\varepsilon<1$ may vary across spaces. Continuity extends the inequality to $\Omega^\perp$. By `Rigid.coercive` we obtain the same $d$ in the Dirichlet bound and hence the rate $-\log(1-d)/\tau$ for $d<1$. If $d=1$, the centered block vanishes.

Conversely, suppose the reduced inverse satisfies $\|R\|\le1/d$. For any fixed finite source space, price $0<d'<d$ and $0<\varepsilon<1$, one can use trials from a dense linear span. Choose $1-\varepsilon<\alpha<\min(1,(1-\varepsilon)d/d')$. The map $\alpha R$ has residual $1-\alpha<\varepsilon$ and cost at most $\alpha/d<(1-\varepsilon)/d'$. Approximate its values on an orthonormal source basis by finite trial combinations. If the basis has size $n>0$ and each error is at most $\eta$, the operator error is at most $\sqrt n\,\eta$ by Cauchy–Schwarz. This and $\|D\|\sqrt n\,\eta$ fit the two strict margins for small enough $\eta$. Thus a finite $J,C$ exists. This implication gives no bound on support size. Uniform support in physical units is an additional problem.

For **changing cutoffs**, density inside each finite theory alone is insufficient. Use `continuous_of_cutoff_repairs` with one block per physical time $\tau$. For each centered continuum observable we need cutoff sources $v_j$ with the correct limiting norms of $v_j$ and $(I-T_j)v_j$. The latter squared is the same three-time combination applied to the source. Along an unbounded subsequence the two finite tests must hold at prices approaching $1-e^{-m\tau}$. The comparison of sources and the nontrivial continuum theory remain separate requirements.

## A rejection test

Run `uv run python -B quantum/experiments/blocks.py` from `math`. The exact example has

$$
T=\mathrm{diag}(1,1/2,1/4,1-\mu),\qquad 0<\mu\le1/2,
$$

with the vacuum first. Both trial and source families redundantly span the middle two coordinates. All four input matrices stay identical as $\mu$ varies. The test passes at $d=1/2$, $\varepsilon=1/3$. Adding the last excitation changes the sharp full-space constant to $\mu$. Indeed its unit source requires a last correction coordinate of magnitude at least $(1-\varepsilon)/\mu$, attained by the scaled inverse. The script checks $\mu=1/2,10^{-3},10^{-12}$.

This example isolates the distinction between two failures. A small trial space may fail because the chosen corrections are poor. A small source space may pass because it never asks about the slow excitation. For the Wilson problem both spaces and their behavior under refinement must be specified.
