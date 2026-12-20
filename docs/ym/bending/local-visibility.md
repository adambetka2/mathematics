# Which measurements see the neutral gap?

16 December 2026 · [Spectral comparison](growing-box.md) · [Detecting family](weak-box.md#6-which-disturbances-actually-survive) · [Checks](weak-box.md)

**Consequence of the proposed box comparison.** Take $h=b^{-1/2}$, $\epsilon=N^7 h^{1/12}\to0$, and $D=h^{4/3}/N$. We use $P_h$ and its true normalized ground state $\Psi$ as in [WeakBox](weak-box.md). Write $p_0$ for its lowest energy. Consider any subgraph $B$ of the periodic lattice on which **every closed walk has zero integer winding in all three directions**. The graph can vary with $N,h$ and can include almost all links, for example after cutting the three seams. Disconnected subgraphs are allowed.

Let $f$ be any real measurable gauge-invariant function of just those links, centered and normalized by $\langle \Psi,f\Psi\rangle=0$, $\|f\Psi\|=1$. No bound on $\|f\|_\infty$ is imposed. For every fixed $L>0$, the proposed estimate is
$$
\boxed{\|\mathbf 1_{(p_0,p_0+LD]}(P_h) f\Psi\|^2
       \ \le\ C_L\epsilon^{2/3}.} \tag{1}
$$
In particular for each fixed $s>0$ the centered normalized correlation at the matrix time scale tends to zero **uniformly** over this class,
$$
0\le \langle f\Psi,e^{-s(P_h-p_0)/D}f\Psi\rangle
\le C_L\epsilon^{2/3}+e^{-s L}.
$$
First take the specified weak-coupling limit, then $L\to\infty$. This is an overlap statement. At fixed cutoff a tiny overlap could still determine the late-time exponential rate.

The distinction is the support of the measurement. The commutator of two winding loops is contractible, yet its support contains the two separate winding cycles. [The seven readings](weak-box.md#6-which-disturbances-actually-survive) use such supports. Even a single winding cycle allows a center-invariant measurement $G((1-P(L_i)^2)/h^{2/3})$ for bounded continuous $G$. Its limiting value is $G(|X_i|^2/2)$, from the expansion of $L_i$, so it can have a nonzero centered signal. This is a distinction between the observability of a field and the cost of exciting it.

## 1. Reduce to the slow variables times a Gaussian

Any gauge-invariant reading on $B$ is a function of its fundamental cycle holonomies. Set the links of a spanning forest to identity by gauge transformations at the vertices. Each remaining chord reads the product around the corresponding cycle based at its component root. This description also works for measurable invariant functions by choosing the gauge-averaged representative. Seam sign flips leave all these readings invariant by the winding hypothesis, so $f\Psi$ belongs to the trivial electric-flux sector. It suffices to study that sector.

For any real unit vector $u$ in the neutral subspace with spectrum at most $p_0+LD$, the last lower form estimate in [GrowingBox, §4](growing-box.md#4-lower-and-upper-levels-then-splitting) gives
$$
1-\|J_hu\|^2\le C_L\sqrt N R,\qquad
K[J_hu]\le C_L,\qquad \int |X|\,|J_hu|^2\,dX\le C_L,
\quad R=h^{1/6}.
$$
Apply the inner tube cutoffs, transfer to flat measure and use the identical eight pieces, as in the definition of $J_h$. For a multiplier of modulus at most one, the outer contribution is bounded by the discarded squared norm. Replacing the inner vector by $J_hu(X)g_h(y)$ changes a bounded expectation by at most $C_L (\sqrt N R)^{1/2}\le C_L\epsilon$ by Cauchy–Schwarz. Indeed the squared norm removed by the orthogonal Gaussian projection plus the outer squared norm equals $1-\|J_hu\|^2$. Multiplication by the density factor commutes with the readings. Outside the inner chart extend the readings by evaluating the products on the exponential of the slice field. The cut vector is zero there. We can therefore work with the product distribution, up to $O_L(\epsilon)$ for bounded tests.

## 2. Removing the constant field on a graph without winding

Use Lie algebra coordinates with the same orthonormal metric as before. Let $\mathcal Y$ be the fast linear space of divergence-free mean-zero link fields. For each chord take the log holonomy of the based fundamental cycle near the identity. Write the stacked map as $\mathcal C(a)$, and its derivative at zero as $T$. Every row for one color is the signed cycle chain. The path out from the root and back may repeat tree edges, which cancel at linear order. Each chain is divergence-free and has zero directional sums by the winding hypothesis. Thus the rows lie in $\mathcal Y$, and $T$ kills constant fields. The chord columns contain an identity block, so $TT^*\ge I$ even after restricting to $\mathcal Y$. We have a right inverse $U=T^*(TT^*)^{-1}$ with $\|U\|\le 1$. For a forest alone all invariant readings are constant.

Write $a=a_X+y$ with $a_X$ constant of norm $\sqrt{2N} h^{1/3}|X|$ and $y\in\mathcal Y$. Every cycle word has length $\le 2N^3+1$ and uses each tree edge at most twice. On $N^{3/2}|a|$ sufficiently small, ordinary differentiation of the group products gives
$$
|\mathcal C(a)-Ta|\le C N^{9/2}|a|^2,\qquad
\|\mathcal C'(a)-T\|\le C N^{9/2}|a| .
$$
For each word the sum of input lengths is at most $C N^{3/2}|a|$. Two differentiated insertions cost at most $C N^3$ in bilinear norm, also after the smooth log near identity. There are at most $3N^3$ words. The estimates are uniform in the forest and graph.

For $|X|\le A=\epsilon^{-2/3}$ choose a smooth radial cutoff $\zeta$ in $y$, one up to $h^{1/3}$ and zero from twice that radius, with $|\nabla\zeta|\le C h^{-1/3}$. Define on $\mathcal Y$
$$
S_X(y)=y+\zeta(y)U(\mathcal C(a_X+y)-Ty).
$$
Use zero displacement outside the cutoff. The preceding smallness condition holds there on the support of the cutoff since $N^2 h^{1/3} A=o(1)$. On its core $T S_X(y)=\mathcal C(a_X+y)$ exactly. Uniformly,
$$
\|S_X-I\|_\infty\le d_0=C N^{11/2}h^{2/3}A^2,\qquad
\|DS_X-I\|_\infty\le d_1=C N^{11/2} h^{1/3} A^2 .
$$
Here $I$ is the identity map or matrix as appropriate. The second bound is eventually below $1/2$, so $S_X$ is a global diffeomorphism by contraction for its inverse. This step repairs the nonlinear holonomies, allowing arbitrary bounded measurable tests without a continuity estimate on them.

## 3. Price of that correction

For the fast Gaussian density $p=g_h^2$, $\log p=\mathrm{const}-y^\top Q_0^{1/2}y/h$ with $\|Q_0^{1/2}\|\le C$, where $Q_0$ is now the matrix of the fast quadratic form. The dimension is at most $6N^3$. Hence
$$
\left|\log\frac{p(S_Xy)|\det DS_X(y)|}{p(y)}\right|
\le C\left(N^3d_1+\frac{d_0|y|+d_0^2}{h}\right).
$$
The determinant estimate follows by bounding each singular value between $1-d_1$ and $1+d_1$. The density ratio integrates to one under $p$. Its $L^1$ distance from one is twice the integral of its negative deviation, bounded by twice the expected absolute log ratio. With $\mathbb E_p |y|\le C\sqrt h N^2$, the distance is at most
$$
C(N^{17/2} h^{1/3} A^2+N^{15/2} h^{1/6} A^2+
N^{11} h^{1/3} A^4)\le C\epsilon^{2/3}.
$$
This bounds the difference between the laws of $S_X y$ and $y$ on every bounded test by change of variables. The probability beyond the cutoff core is $O(N^4 h^{1/3})$ by the Gaussian second moment. Therefore under the fast Gaussian, the law of the measured cycles is within $O(\epsilon^{2/3})$ on bounded tests of the common law of the componentwise group exponentials of $Ty$. This common law is independent of $X$. It may depend on $B,N,h$.

The slow tail $|X|>A$ costs $O_L(1/A)$ by §1. Consequently a single probability functional $m$ on forest-gauge readings satisfies, for every bounded real invariant reading $G$ on $B$ and every such low unit vector,
$$
|\langle u,Gu\rangle-m(G)|\le \delta\|G\|_\infty,\qquad
\delta=C_L\epsilon^{2/3}. \tag{2}
$$
We take $m$ by evaluating the measurable function of the chord products on the common law. The cycle derivative is onto, and the reference Gaussian has density, so Haar-null sets of holonomies do not affect this statement. In particular the exponential is a local diffeomorphism off a Lebesgue-null set in each Lie algebra factor.

## 4. Normalization cannot recover the missing overlap

By polarization of (2) on $(u\pm\Psi)/\sqrt2$, for every unit low $u\perp\Psi$, $|\langle u,G\Psi\rangle|\le\delta\|G\|_\infty$. Apply it to $G=f\mathbf 1_{|f|\le M}$. On the removed set $E$ the vacuum probability is at most $M^{-2}$. By (2) applied twice, $\|\mathbf 1_E u\|^2\le M^{-2}+2\delta$. Cauchy–Schwarz with $\|f\Psi\|=1$ gives
$$
|\langle u,f\Psi\rangle|\le\delta M+\sqrt{M^{-2}+2\delta}.
$$
Taking $M=\delta^{-1/2}$ and maximizing over the low centered unit sphere proves (1). The argument uses no count of low eigenvalues. The real case suffices for real multiplication operators because the Hamiltonian and spectral projections commute with complex conjugation. Complex tests follow by splitting into real and imaginary parts.

The conclusion pertains to equal-time multiplication operators and to the parameter range of the proposed comparison. Normalizing **after** Euclidean propagation, or using a different continuum scaling or a time-dependent family of insertions, requires a new argument.
