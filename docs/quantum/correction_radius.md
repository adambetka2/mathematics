# How far must the correction reach?

[Local resampling](local_sweep.md) · [Bridge construction](gaussian_bridge.md) · [Finite checks](../../quantum/experiments/locality_check.py)

**Paper result.** A fixed gain from link corrections with arbitrary dependence implies a fixed gain using only a neighborhood of radius $O(n)$ around the source. When $n$ transfer steps represent one physical block, this is a bounded physical radius. Conversely, for a surviving state the links moved must extend through a positive physical interval. The existence of uniform gain remains open.

## 1. Precise comparison

Use the stationary four-dimensional Wilson cylinder and the [refresh probabilities](local_sweep.md#parallel-local-changes). Fix any finite set $R$ of links eligible to move. With $P_e$ conditional expectation given every link except $e$, put
$$
 A_e=p_e(I-P_e),\qquad \Gamma_e=I-A_e,\qquad B_c=\prod_{e\in R_c}\Gamma_e,\qquad Q=\tfrac18\sum_{c=1}^8B_c .
$$
Each $p_e$ is constant under $P_e$. The operators $A_e,\Gamma_e$ are positive contractions. Nonadjacent links commute because their conditional laws and probabilities do not depend on each other. Adjacency means sharing a plaquette, with degree at most $6\cdot3=18$. Within a color all factors commute.

Let $L$ be a unit real path observable supported on a finite set $S$, $n\ge1$, $\theta=4/(3n^2)$. Define
$$
 G_R=\sup_{P_e z_e=0}\left(1-\|L-Z\|^2-\theta\sum_{e\in R}\mathbb E[z_e^2/p_e]\right),
 \quad Z=\sum_{e\in R}z_e,\qquad d=\langle L,(I-Q^{n^2})L\rangle.
$$
The supremum allows arbitrary spatial and temporal dependence. For $L=f(X_0)$ the [two-sided bound](local_sweep.md#direct-local-trials) gives $\|T^n f\|^2\le1-G_R$. We prove

* $G_R\le 8710\,d$.
* If $d\ge\eta>0$, explicit trials give gain at least $3\eta/7$ with targets and dependencies within graph distance $\lceil 2n/\sqrt{\eta}\rceil$ of $S$. Only links in $R$ are moved. Dependencies may include neighbors outside $R$.

Thus $G_R\ge\delta>0$ implies local gain at least $3\delta/(7\cdot8710)$ by taking $\eta=\delta/8710$. The constants are conservative. For a supremum over finite regions one can choose a witness at half the desired gain. The product estimate is related to the [detectability lemma of Anshu, Arad and Vidick](https://arxiv.org/abs/1602.01210). Here the weighted conditional operators need not be projections.

## 2. Arbitrary trials imply resampling loss

Put $H(y)=\sum_e\langle y,A_e y\rangle$ and $E(y)=\langle y,(I-Q)y\rangle$. For every $y$,
$$
 G_R\le\|L-y\|^2+\theta^{-1}H(y).
$$
Indeed, expand the trial gain. Pair $L-y$ with $Z$ and use $2ab\le a^2+b^2$. Pair $y-P_e y$ with each $z_e$ and use the same inequality with weights $p_e/\theta$.

Apply the eight $B_c$ successively to $x$ to produce $y$. Set $h=\|x\|^2-\|y\|^2$ and let $x_{c-1}$ denote the input to color $c$. Since $I-B_c\le I-B_c^2$, Cauchy–Schwarz in the positive forms gives
$$
 (h+\|x-y\|^2)/2
 =\sum_c\langle x,(I-B_c)x_{c-1}\rangle
 \le\sqrt{8 E(x)h}.
$$
Hence $h\le32 E(x)$ and $\|x-y\|^2\le32 E(x)$.

Expand the product in individual link order. With $x_i=\Gamma_i x_{i-1}$ and $h_i=\|x_{i-1}\|^2-\|x_i\|^2$ in this finer indexing, both $\|x_i-x_{i-1}\|$ and $\|A_i^{1/2}x_i\|$ are at most $\sqrt{h_i}$. These follow from $(1-t)^2\le1-t^2$ and $(1-t)t^2\le1-t^2$ for the scalar spectral parameter of $\Gamma_i$. Each later commuting update can only decrease the $A_i^{1/2}$ norm. A noncommuting update $j$ increases it by at most $\sqrt{h_j}$ by the triangle inequality. Hence
$$
 \|A_i^{1/2}y\|\le\sqrt{h_i}+\sum_{j>i,\ j\sim i}\sqrt{h_j},
 \qquad H(y)\le19^2 h.
$$
The sum counts at most 19 terms in each row and column.

Take $N=n^2$, $x=Q^N L$. Scalar calculus on $[0,1]$ gives $\|x-L\|^2\le d$ and $N E(x)\le d$ since $N t^{2N}(1-t)\le 1-t^N$. Thus
$$
 G_R\le\left[(1+\sqrt{32}/n)^2+24\cdot19^2\right]d\le8710\,d .
$$

## 3. Constructing trials in a fixed physical neighborhood

Direct application of $Q^N$ would allow a radius $N$. Instead let $W_N$ be the displacement after $N$ independent fair sign steps. For Chebyshev polynomials $T_j(\cos u)=\cos(ju)$ the identity $t^N=\mathbb E[T_{|W_N|}(t)]$ follows by taking real parts of the characteristic function. With $D=\lceil2\sqrt{N/\eta}\rceil$, define
$$
 S_D(t)=\mathbb E[\mathbf1_{|W_N|\le D}(1-T_{|W_N|}(t))],
 \qquad p(t)=S_D(t)/(1-t).
$$
The quotient extends polynomially at one with degree at most $D-1$. On $[0,1]$ each dropped term lies in $[0,2]$, so $0\le S_D\le 1-t^N\le1$ and $0\le p\le N$. Since $\mathbb E W_N^2=N$, the discarded expectation is at most $2N/D^2\le\eta/2$. Thus $X=p(Q)L$, $Z=(I-Q)X$ satisfy
$$
 s=\langle L,Z\rangle\ge\eta/2,\qquad \|Z\|^2\le s,\qquad E(X)\le N s.
$$

Within each color start with $X$ and apply its factors successively. Let $X_e$ be the input just before link $e$. Set $z_e=A_e X_e/8$. These are centered at their own links and telescope to $Z$. Their total price before multiplication by $\theta$ is
$$
 \sum_e\mathbb E[z_e^2/p_e]
 =\tfrac1{64}\sum_e\langle X_e,A_e X_e\rangle
 \le\tfrac1{64}\sum_c\langle X,(I-B_c)X\rangle=E(X)/8.
$$
For each commuting prefix $C$, use $C^2\le C$ and commutation with $A_e$ to bound $C A_e C\le C A_e$, after which the sum telescopes.

Scale all $z_e$ by $6/7$. Since $\theta N/8=1/6$, the gain is at least $2(6/7)s-(6/7)^2(1+1/6)s=6s/7$. Each color product, including any prefix, increases dependence by just one graph layer. A link absent from the input is left untouched by its update on functions and no other update of that color introduces it. This proves the claimed support and price simultaneously. Exact evaluation of the polynomial can still be expensive.

## 4. Every time slab has a minimum cost

Return to $L=f(X_0)$ of unit norm. Let $\epsilon=\|L-Z\|$ and suppose $\|T^m f\|\ge s>\epsilon$ for an integer $m\ge1$. For each $j\ge0$, $k\ge1$ with $j+k\le m$, let $R_{j,k}$ contain the moved spatial links on layers $j,\ldots,j+k$ and temporal links between them. Then
$$
 \boxed{\quad\sum_{e\in R_{j,k}}\mathbb E[z_e^2/p_e]
 \ \ge\ \tfrac34\,k m\,s^2(s-\epsilon)^2.\quad}
$$
This holds also in the reflected slab. No single-step derivative assumption on the source is required.

Use the [one-sided averaged bridge](gaussian_bridge.md#3-one-physical-block-no-temporal-multiplicity-assumption) in this slab with input $g=T^m f$ and output $U$. Then $\|U\|\le\|g\|$ and $\langle L,U\rangle=\langle f,T^{j+k+m} f\rangle\ge\|g\|^2$ by positivity and contraction. Thus $\langle Z,U\rangle\ge s(s-\epsilon)$. Only links of this slab can contribute. By the one-link estimate and gradient count,
$$
 \sum_{e\in R_{j,k}}\mathbb E[p_e(U-P_eU)^2]
 \le \frac{4(\|T^m f\|^2-\|T^{m+k}f\|^2)}{3k^2}
 \le \frac4{3km}.
$$
The last inequality uses decreasing one-step squared norm losses whose first $m$ terms sum to at most one. Weighted Cauchy–Schwarz proves the claim.

Taking $k=1$ forces cost at least of order $m$ in every adjacent pair. Taking $k=m$ forces total cost at least of order $m^2$ for fixed $s-\epsilon>0$. If an entire spatial slice at $|j|\le m$ is omitted, $Z$ is orthogonal to all readings of that slice. Projection of $L-Z$ onto it gives $\epsilon\ge\|T^{|j|} f\|\ge s$.

**Consequence under refinement.** Suppose a fixed surviving unit source has a gain at least $\delta>0$ with $an\to\tau>0$. Then $\epsilon\le\sqrt{1-\delta}$. Choose $\sqrt{1-\delta}<s<1$. If its physical propagated norms converge at every fixed positive time to those of a strongly continuous transfer, one can choose a small fixed $\sigma>0$ so that $\|T^{\lfloor\sigma/a\rfloor}f\|\ge s$ eventually. Thus $m=\lfloor\sigma/a\rfloor$ forces order $a^{-2}$ unscaled price from below. The gain condition bounds it above by $3n^2/4$. The price order is therefore necessary for each such source, even without differentiability of the limiting correlation at zero. The choice of $\sigma$ may depend on the source.

These statements do not prove a uniform positive gain. If preparation has made the slice source depend on the whole spatial volume, the upper radius is measured from that entire support. It does not by itself localize the prepared source.

[Finite checks](../../quantum/experiments/locality_check.py) use a 256-state periodic Ising chain with two colors to check the weighted product estimates, Chebyshev polynomial, link decomposition and support. This tests the resampling algebra only. The Wilson application is on paper.
