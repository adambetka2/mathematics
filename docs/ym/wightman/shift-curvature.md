# A periodic SU(2) estimate through Wilson coupling 1/2

[Continuum target](shift-edge.md) · [Local calculation](shift-curvature-local.md) · [Exact check](../../../ym/experiments/shifted_curvature.py) · [Output](../../../ym/data/shifted-curvature.txt)

This is a paper proof with a finite rational calculation. The result is for the isotropic **lattice** action. The cutoff sequence for the continuum theorem goes to arbitrarily large coupling.

## Result

Identify $SU(2)$ with the unit quaternions, with the unit round metric and $\tau(U)=\operatorname{Re}(U)=\operatorname{Tr}(U)/2$. Use Haar probability and the weight $\exp\{\sum_p b_p\tau(U_p)\}$ on the four-dimensional periodic lattice. Take all sides at least 12 so the local counts below agree with those on the infinite lattice. Allow the time seam to translate the spatial torus or exchange two identical copies. With
$$
0\le b_p\le 1/2
$$
independently, the Poincaré constant on gauge invariant functions is at most $1/0.042$. If smooth gauge invariant functions $F,G$ involve links whose **time midpoints** lie in sets at circular distance $d$, then
$$
|\operatorname{Cov}(F,G)|\le 500\, e^{-0.22d}
       \|\nabla F\|_2 \|\nabla G\|_2 .
\tag{1}
$$
In the two-copy statement distance can be measured on the shorter time circle, ignoring the copy index.

At common coupling $0\le b\le1/2$ and spatial side $L$ the physical transfer eigenvalues satisfy
$$
\lambda_i/\lambda_0\le e^{-0.22}\quad(i>0).
\tag{2}
$$
Write $Z(N)$ for the ordinary partition function with time length $N$, $Z_s(N)$ for the one translated by $s$ at the seam. Put
$$
D_N=36000\, b^2 L^6 N\exp[-0.22(\lfloor N/2\rfloor-1)] .
$$
Here $D_N$ is only a local error bound in this note. Then
$$
\left|\log\frac{Z_s(N)}{Z(N)}\right|\le D_N,\qquad
0\le 2\log Z(N)-\log Z(2N)\le 4D_N.
\tag{3}
$$
In particular the shifted difference is at most $2D_N$. The bound applies to the actual Haar integrals on the full torus, including the time holonomy.

**Relation to existing work.** This uses the tilted-sphere calculation, the idea of conditioning on the two spare links, and a conditional variance comparison from [H. T. Rajabu, *A uniform transfer gap and a pressure bound for periodic four-dimensional SU(2) Wilson theory*, §§3–5](https://www.academia.edu/183925145/A_uniform_transfer_gap_and_a_pressure_bound_for_periodic_four_dimensional_SU_2_Wilson_theory). That preprint treats $b\le0.45$ in a time gauge. The proof here keeps the four-dimensional gauge constraint, subtracts a specific adjacent pair term, estimates the remaining matrices with their exact conditional moments, and uses four links to control the exterior. The time weight in §4 is arranged to keep the gauge correction small.

## 1. Weighted Laplacian

Let $\mu$ be the above normalized law. Put $V=-\sum_p b_p\tau(U_p)$, $L_\mu=d_\mu^*d$ on functions, and $H=dd_\mu^*+d_\mu^*d$ on one-forms. The form $Q(h)=\langle h,Hh\rangle$ has terms
$$
\|\nabla h\|_2^2+\int(2|h|^2+\nabla^2 V[h,h])\,d\mu .
$$
Indeed $d_\mu^*=d^*+\iota_{\nabla V}$ and the new Lie derivative gives the drift and the Hessian. The factor 2 is the Ricci curvature on each unit three-sphere. All operators used here are on compact smooth manifolds and the densities are smooth and strictly positive.

Use the left frame at the starting vertex of an oriented link, so a coordinate $u$ means the tangent $uU$ with $u$ imaginary. At its other endpoint use the tangent to the inverse link, with coordinate $-U^{-1}uU$. Write $h_i^v$ for the component based at vertex $v$ and
$$
B_v(h)=\sum_{i\ni v}h_i^v.
$$
The main bound, for arbitrary smooth one-forms, is
$$
Q(h)\ge 0.042\,\|h\|_2^2-0.065\sum_v \|B_v(h)\|_2^2 .
\tag{4}
$$
In particular $B_v(dF)=0$ for a gauge invariant function. This follows by performing an infinitesimal gauge rotation only at $v$. It also holds for $d e^{-t L_\mu} F$, since the gauge action preserves the metric and the density. Intertwining $d L_\mu=H d$ and applying (4) to a gauge invariant scalar eigenfunction proves the Poincaré assertion. Constant functions exhaust the zero eigenspace by connectedness.

## 2. Local estimates used in (4)

Here are the precise inputs, proved in the [local calculation](shift-curvature-local.md). For each link $i$, fixing all the other links leaves a linear exponential tilt of the round sphere. Its scalar gap and its one-form lower bound are both at least 3. Thus the terms of $Q$ other than the mixed potential derivatives give at least
$$
3\|h\|_2^2+\sum_{i\ne k}\|\nabla_k h_i\|_2^2 .
\tag{5}
$$
The sum is ordered. For each unordered pair $i,j$ of different links of a plaquette $p$, let $k,l$ be the other two links. Put $b=b_p$, hold all but $k,l$ fixed, and write $H_{ij}$ for the symmetric off-diagonal matrix with the two mixed blocks of $\nabla^2\tau(U_p)$ and zero diagonal. Thus a quadratic form in $H_{ij}$ already includes both orders. For an adjacent pair let $A_{ij}$ have quadratic form $2\langle h_i^v,h_j^v\rangle$ at the common endpoint. For an opposite pair put $A_{ij}=0$.

The conditional exponent, up to a constant and independent orthogonal changes of the two sphere coordinates, is
$$
a\cdot k+c\cdot l+b\, k\cdot l,\qquad
|a|,|c|\le5/2,\qquad \chi_{ij}=2(|a|^2+|c|^2).
$$
For $g=(h_i,h_j)$ in this conditional space,
$$
\begin{split}
\mathbb E\langle g,(H_{ij}-0.26 b A_{ij})g\rangle
&\le (\ell_{ij}+0.015\chi_{ij}) \mathbb E |g|^2\\
&\quad+\mathbb E(\|\nabla_k g\|^2+\|\nabla_l g\|^2),\\
\ell_{\rm adj}&=0.190,\qquad \ell_{\rm opp}=0.201.
\end{split}
\tag{6}
$$
Two distinct links sharing a plaquette will be called neighbors. For fixed $i$ and a neighbor $k$, the remaining five plaquettes through $k$ give five staples. These are the three-link products expressing the trace as a dot product with the link variable. Write their sum, with each staple multiplied by twice its own coupling, as $S_k^{(i)}$. Then $\chi_{ij}=(|S_k^{(i)}|^2+|S_l^{(i)}|^2)/2$. The exterior estimate is
$$
\sum_i\sum_{k\text{ neighbor of }i}
 \mathbb E |S_k^{(i)}|^2 |h_i|^2
\le 18\cdot9\,\|h\|_2^2
 +120\sum_{i,r\text{ distinct nonneighbors}}\|\nabla_r h_i\|_2^2 .
\tag{7}
$$
All three estimates allow the couplings of individual plaquettes to vary throughout $[0,1/2]$.

## 3. Cancellation at vertices

Multiply (6) by $b$ and sum. Each ordered gradient $\nabla_k h_i$ of neighbors occurs twice, each time paid with a coefficient at most $1/2$. For the term in $\chi_{ij}$ first bound $b$ by $1/2$. For fixed $i,k$ the two choices of $j$ and the half in $\chi_{ij}$ leave exactly one copy of $|S_k^{(i)}|^2$. By (7) the cost in derivatives of nonneighbors is at most $0.015\cdot120/2=0.9$ times their sum. Both derivative costs fit (5).

For the contribution from $A_{ij}$ write $b_* =1/2$. At any fixed vertex every pair of incident links in different directions is represented once. Hence
$$
\sum_{p,i<j\in p} \langle g,A_{ij}g\rangle
=\sum_v\left(|B_v(h)|^2-\sum_{\alpha=1}^4
           |h_{+\alpha}^v+h_{-\alpha}^v|^2\right).
$$
Replace $0.26 b^2$ by $0.26 b_*^2$ in front of this term. The cost per incident link of a face is bounded by
$$
2\cdot 0.26(b_*^2-b^2)\le 0.52(b_*-b).
$$
Indeed each link has two adjacent partners on the face. The unused part of the $\ell_{ij}$ allowance when replacing $b$ by $b_*$ is $(2\cdot 0.190+0.201)(b_*-b)$, which covers that cost. This step matters when plaquettes crossing the seam are weakened.

The residual vertex coefficient is $0.26 b_*^2=0.065$. There are six faces through each link. The remaining scalar lower bound is
$$
3-6b_*(2\cdot0.190+0.201+3\cdot0.015\cdot9)=0.042 .
$$
This proves (4).

## 4. A time weight respecting the vertex estimate

For a gauge invariant $F$ let $f_t=e^{-tL_\mu}F$, $g=df_t$, and $h_i=w_i g_i$. Use the positive weights
$$
w_i=e^{\alpha\,\operatorname{dist}(s_i,I)},\qquad \alpha=0.22 ,
$$
where $s_i$ is the link time midpoint on the circle and $I$ contains the time midpoints of the links of $F$. Use the same rule for $w_v$ at a vertex. Spatial links there all have weight $w_v$. Since $B_v(g)=0$, only the two time links contribute to
$$
B_v(h)=\sum_{i\ni v}(1-w_v/w_i)h_i^v.
$$
This gives $\sum_v\|B_v(h)\|_2^2\le4(e^{\alpha/2}-1)^2\sum_{i\ \rm temporal}\|h_i\|_2^2$.

Differentiate the norm,
$$
-\tfrac12\partial_t\|h\|_2^2=\langle w^2g,Hg\rangle .
$$
Every term agrees with $Q(h)$ except the mixed potential derivatives. In each symmetric pair the multiplier changes from one to $\cosh(\log w_i-\log w_j)$. The mixed block has norm at most one before multiplying by $b$, by multiplication of unit quaternions. Use $2xy\le x^2+y^2$ on the excess. For a spatial link, two time plaquettes each give one neighbor at distance one and two at distance $1/2$. For a temporal link all six plaquettes each give two neighbors at distance $1/2$ and one at zero. Including the vertex penalty gives the following costs per squared component,
$$
\begin{array}{ll}
\text{spatial}&\cosh\alpha-1+2(\cosh(\alpha/2)-1)<0.04,\\
\text{temporal}&6(\cosh(\alpha/2)-1)+0.26(e^{\alpha/2}-1)^2<0.04 .
\end{array}
$$
Therefore $\|w\,df_t\|_2\le e^{-0.002t}\|dF\|_2$. Integrate $\langle df_t,dG\rangle$ from zero to infinity. The terminal scalar limit is the mean by connectedness and compactness. On the support of $dG$, $w_i^{-1}\le e^{-\alpha d}$. This proves (1).

## 5. Physical transfer and the two seams

The ordinary one-step transfer $T$ multiplies by a spatial half-weight, applies the temporal convolution and gauge averaging, and multiplies by the other half-weight. Its kernel is smooth and strictly positive. It is positive as an operator by the character power series for $\exp(b\tau)$, with the orthogonal projection to gauge invariants commuting with the convolution and the spatial factors. It is compact, and its simple top eigenfunction $\psi_0$ is smooth and strictly positive. The usual finite gluing gives $Z(N)=\operatorname{Tr}T^N$ for $N\ge2$.

If the next eigenvalue is positive, take a real orthonormal pair $\psi_0,\psi_1$ and the smooth gauge invariant slice function $F=\psi_1/\psi_0$. On a time circle of length $2n$, put the same $F$ at slices zero and $n$. The spectral expansion of $\operatorname{Tr}(F T^n F T^n)$ has nonnegative summands. Keeping the two terms between $\psi_0$ and $\psi_1$ gives
$$
\mathbb E[F_0 F_n]\ \ge\ \frac{2r^n}{1+\sum_{j>0} r_j^{2n}},\qquad
r_j=\lambda_j/\lambda_0,\quad r=r_1 .
$$
The mean is $O_L(r^{2n-2})$ since the top term vanishes and $\sum_j r_j^2<\infty$. The gradient norms in (1) are bounded for fixed spatial side by the supremum of the smooth gradient of $F$. Taking $n$th roots gives (2). The case of a zero second eigenvalue is automatic.

For (3) work on $J=1$ or $2$ copies. Compare two closures, identity and translation or identity and swap. Turn every coupling together from zero to $b$. The derivative of the log partition function is the sum of the expected face traces. To compare a particular face, move each closure to a time step $\lfloor N/2\rfloor$ away from its base time. This uses a relabeling on an arc, preserving the frame of the face in question. If the starting seam crosses the face, relabel the next slice into the frame of the base slice. The two faces now agree.

At common coupling $t$ turn just the $3JL^3$ plaquettes crossing the distant seam from zero to $t$. At zero the two systems agree. The derivative of each expectation is the sum of its covariances with those plaquettes. Each face has gradient norm at most 2, and the separation of the two sets of midpoints is at least $\lfloor N/2\rfloor-1$. Thus the difference in the two expectations is bounded by
$$
2t\cdot 3JL^3\cdot 2000\,\exp[-0.22(\lfloor N/2\rfloor-1)] .
$$
Integrate over $0\le t\le b$ and sum over $6JL^3N$ faces. This gives a log ratio at most $36000 b^2 J^2 L^6 N\exp[-0.22(\lfloor N/2\rfloor-1)]$. A swap joins the two time circles into a single circle of twice the length. The sign of the ordinary pressure follows from the nonnegative spectrum. The spatial translation commutes with $T$ and is unitary, which gives $Z_s(N)\le Z(N)$.

For the original continuum test the lattice coupling is asymptotic to a positive constant times $\log D$ in the denominator of the mesh. The interval proved here does not contain that sequence. The spare-link estimate (6) uses a derivative budget that becomes insufficient as $b$ grows.
