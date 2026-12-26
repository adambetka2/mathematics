# Exact powers on the plane

## Target fixed on 26 December 2026

[Gromov, Geometric, Algebraic and Analytic Descendants of Nash Isometric Embedding Theorems, p. 43, item 44](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=43) asks for the least number of smooth or analytic summands. The display immediately before the questions and the continuation in item 49 use $p$th powers. The display in 44 prints squares on the right, which is independently impossible for negative $y$. Both readings are locked in [Statement.lean](../lean/MinimumWidth/Powers/Statement.lean).

The main target is that for every natural $p,q$, there is a smooth $H\colon\mathbb R^2\to\mathbb R^q$ satisfying
$$
\sum_i(dH_i(x,y)[u,v])^p=y u^p
$$
at every point and on every tangent vector if and only if $p$ is odd, $p\ge3$ and $q\ge p+2$. The same equivalence is required for real analytic maps. The variable $x$ here is Gromov's $z$.

The [strip theorem](../../../partial/gromov-higher-order-pde/lean/HigherOrderPDE/Waring/Cone/Sharp.lean) determines the smooth minimum on $|y|<1$. The [cubic result](../PROOF.md) treats the smooth whole plane in degree three. A whole-plane construction for all odd degrees would determine the minimum and allow arbitrary real coefficients in a universal exact-power formula. My searches of the citation list for Gromov in OpenAlex, preprints, problem registries and formal libraries turned up no general solution. Several indexes could only be searched through public web results. Semantic Scholar rate limited requests. This is a report on the search, with no claim of exhaustiveness.

## Proposed evolution

Write $c=1-s^2$, $e=s/p$, $L=c\partial_s+e$, $T_j=\sum A^jB^{p-j}$ and $q_j=\sum A^jB^{p-1-j}B_s$. Seek $T_0=\cdots=T_{p-1}=q_1=0$ and $T_p=\lambda s$ for some $\lambda>0$, with
$$
 A_x=X+a A+\mu LA,\qquad B_x=LA+\mu LB.
$$
Only $x$ enters $\mu$, so $B_x=L(A+\mu B)$. In the algebraic identities the shear $A\mapsto A+\mu B$ does not change $T_p$.

Choose $X$ by the $p-1$ lower nonconstant moment equations and the derivative of $q_1$, using two additional coordinate rows to complete the matrix. At $s=0$ take distinct nodes $r_i$, $B_i^p$ equal to the inverse products of the differences from the other nodes, $A_i=r_iB_i$ and $B_{s,i}=r_i^{p-1}B_i$. The $p$ rows for $X$ have degrees $0,\ldots,p-1$ at the nodes after scaling the columns.

For $F=p\sum A^{p-1}X$ choose
$$
 \mu=-F(x,0)/\lambda,\qquad a=-\frac{F(x,s)-F(x,0)}{p\lambda s}.
$$
This takes care of the top moment because $c+p e s=1$. The quotient is a coefficient shift, so the system never has to invert a matrix of deficient rank at $s=0$. Evolve the auxiliary $q_j$ for $2\le j<p$ by substituting the differentiated $(j+1)$st moment to remove $A_{ss}$. The resulting right sides use at most one $s$ derivative. An analytic solution on a common strip containing $|s|\le1$ should give a primitive with derivatives $(1-s^2)^{-1/(2p)}(A+\mu B,B/c)$, followed by $y=\lambda s/\sqrt{1-s^2}$ and a horizontal compression.

## Constraint calculation

Put $D=\partial_x-\mu c\partial_s$, $j+k=p-1$, $G_j=\sum A^jB^k A_s$, and use $W_j$ for an independent variable initialized at $q_j$. Define
$$
 H_j=j\sum A^{j-1}B^k X B_s+
 c\left(-\frac{k}{j+1}\partial_s W_{j+1}-j\sum A^{j-1}B^k A_s^2\right)
 +(c'+e)G_j+e'T_{j+1}+ke q_{j+1}.
$$
The extra row for $X$ imposes $H_1=0$. Set $DW_j=H_j+(ja+\mu(c'+p e))W_j$. This makes $W_1$ vanish by uniqueness for a homogeneous transport equation.

For $1\le j<p$, the first $p-1$ rows for $X$ give $DT_j=(ja+\mu pe)T_j$, and the scalar correction gives the corresponding homogeneous equation for $T_p-\lambda s$. These conclusions are independent of agreement between $W$ and $q$. In descending order from $j=p-1$ to $1$, the equation $(j+1)\partial_sG_j+k\partial_s q_{j+1}=\partial_s^2 T_{j+1}=0$ now identifies the two transport equations for $q_j$ and $W_j$. At $k=0$ the term with index $j+1$ drops out. The only omitted term $\mu e'T_j$ vanishes. Finally $T_1=q_1=0$ gives $DT_0=\mu pe T_0$.
