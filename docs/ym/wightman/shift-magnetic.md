# A uniform bound for the determinant change in one subdivision

[Gauge chart](shift-gauge.md) · [Integral remainder](shift-saddle.md) · [Constant-flux value](shift-logarithm.md) · [Fluctuating walls](shift-walls.md)

Use the $H$ norm on link logs in the [gauge chart](shift-gauge.md). Write $C$ for a four-dimensional integer cube of side $2R$ and $C_i$ for the sixteen subcubes of side $R$. In every cube use the restricted field $U=\exp a$ and put
$$
 Q=L+DD^*,\qquad M=D^*D,\qquad
 \mathcal G_C(a)=\tfrac12\log\det Q-\log\det M .
$$
Here $L$ is the Hessian on free links in the coordinates $U'_e=\exp X_e\,U_e$ at $X=0$, and $D\phi(x,y)=\phi_x-\operatorname{Ad}_{U_{xy}}\phi_y$ for vertex fields zero on the exterior. Star denotes real transpose. Set
$$
 \Phi_C(a)=\mathcal G_C(a)-\sum_i\mathcal G_{C_i}(a).
$$
At a stationary field $\mathcal G$ is the tree determinant [by the Schur complement](shift-logarithm.md#2-from-the-tree-determinant-to-the-gauge-determinant). We first work at arbitrary small fields, without assuming stationarity. On a fixed ball $\|a\|_H\le c$ we prove
$$
 \boxed{\quad
 |\Phi_C(a)-\Phi_C(0)|\le C_0,\qquad
 \|D^k\Phi_C(a)\|\le C_k\quad(k\ge1)
 \quad}
 \tag{1}
$$
independently of $R$. For one cube the same bounds hold with an extra $\log(2R)$. The gain in (1) is needed when the walls are far from constant in lattice coordinates. In particular no rate of approach to zero relative to $1/\log R$ is needed for the perturbation of a single subdivision.

## 1. Splitting the free operator

Use initial-vertex frames for link variations. At zero the vertex and four link blocks are scalar Laplacians with color multiplicity. On vertices all directions are Dirichlet. For a direction-$\mu$ link grid the longitudinal direction is reflecting and the three transverse directions are Dirichlet. Denote any of these zero operators by $H_0$. Their inverses satisfy the Sobolev and mode bounds in the [gauge](shift-gauge.md) and [Gaussian](shift-saddle.md) calculations.

Define a block diagonal magnetic Laplacian $K$ on the four link grids. The diagonal is that of $H_0$. An off-diagonal entry between neighbors is the negative of a transport from the second frame to the first, with transpose for the reverse. Longitudinal neighbors use the adjoint of the link joining their initial vertices. For transverse neighbors use the average of two adjoint transports around their common face, one along the single edge joining their initial vertices and the other along the three remaining edges. The vertex operator $M$ is itself a magnetic Laplacian with single-edge transports. In all cases a missing Dirichlet neighbor keeps its diagonal cost, and a missing reflecting neighbor has no cost. Write
$$
 Q=K+E,\qquad f_p=\|I-U_p\|.
$$
The following local estimates hold, with boundedly many blocks per face,
$$
 |E_{ef}|\le C'\sum_{p\supset e,f} f_p,\qquad
 |E_{ef}|\le C'\sum_{p\supset e,f} f_p^2
       \quad\text{if the two links have the same direction}.
 \tag{2}
$$

To see this, orient each face, let $V$ be its product based at the insertion of the first generator and let $P$ go from that insertion to the second along the word. With the two orientation signs factored out the mixed Hessian is represented by $C_V\operatorname{Ad}_P$, with $\langle X,C_V Y\rangle=-\tau(VXY)$. For $V=e^F$,
$$
 C_V=I-\tfrac12\operatorname{ad}F+O(|F|^2)
     =\tfrac12(I+\operatorname{Ad}_{V^{-1}})+O(|F|^2)
$$
by $\tau(FXY)=\tau([F,X]Y)/2$. For opposite links the two paths are exactly $P$ and $V^{-1}P$ and the signs are opposite. For the same link the symmetric part has no linear correction. For turns the $DD^*$ term cancels the transport through the shared vertex, one of the two paths up to orientation, with the remaining difference $O(f_p)$. Two turning free links share an interior vertex. Longitudinal neighbors come entirely from $DD^*$. These facts give (2), including links next to the boundary.

All the magnetic and full matrices are relatively close to the zero operators, in the sense that their differences conjugated by $H_0^{-1/2}$ have operator norm $\le C'\|a\|_H$ for small $\|a\|_H$. Indeed in the magnetic form each transported difference changes by a term bounded by neighboring $|a|$ times a field value. Use Hölder with two $\ell^4$ inputs and the uniform Sobolev bound for $H_0^{-1/2}$. The term (2) costs $C'\|f\|_2$ by the same bound, and $\|f\|_2\le C'\|a\|_H$. This also proves positivity. The estimates on the power series near zero use transpose and the complexification of real analytic entries, with the same operator bounds on a smaller ball.

## 2. A singular value estimate

For a scalar multiplier $b$ on one of the grids and $T=H_0^{-1/2}$ one has
$$
 s_n(bT)\le C'\|b\|_4 n^{-1/4}\qquad(n\ge1)
 \tag{3}
$$
for decreasing singular values. The same holds for taking one neighboring sample at each site with bounded multiplicity before multiplying. Here is a dyadic proof. Split the input into orthogonal bands with square-root frequency comparable to $2^{-j}$ and the output into disjoint regions $2^{-i-1}<|b|\le2^{-i}$. Each block has operator norm $\le C'2^{j-i}$ and squared Hilbert–Schmidt norm $\le C'2^{-2j}\sum_{x\ {\rm in}\ i}|b_x|^2$ by the mode count and the normalized sine-cosine bound as in [the Gaussian estimate (5)](shift-saddle.md#2-operators-and-a-cubic-moment-bound). The blocks with $2^{j-i}\le t$ together have norm at most $C't$ by summing block diagonals. The others have combined squared Hilbert–Schmidt norm at most $C't^{-2}\sum |b_x|^4$, by orthogonality and the geometric sum over $j$. Counting singular values above a sufficiently large multiple of $t$ proves (3). Fixed matrix components and finitely many local shifts change only constants.

It follows from (2)–(3) that
$$
 s_n(K^{-1/2} E K^{-1/2})\le C'\|f\|_2\, n^{-1/2}.
 \tag{4}
$$
Factor each face term through $\sqrt{f_p}$ on each side and a bounded block in between. The ratio $H_0^{1/2}K^{-1/2}$ is bounded. Use $s_{i+j-1}(AB)\le s_i(A)s_j(B)$, which follows by restricting to a subspace of codimension at most $i+j-2$. Finite sums use the corresponding sum estimate by intersecting subspaces.

## 3. Random walks on the grids

Let $H$ be a magnetic block ($K$ on one orientation, or $M$) on its grid. The matrix $I-H/16$ is a lazy nearest-neighbor transition with parallel transport. Each available step has probability $1/16$, and a missing step is killed at a Dirichlet end or held at a reflecting end. The other holding mass is $1/2$. Choose between the two paths independently with probability $1/2$ whenever the transport is an average. For a path $\omega$ let $U(\omega)$ denote the product of its orthogonal color transports. The trace series gives
$$
 \log\det H-\log\det H_0
 =\tfrac12\sum_{n\ge1}\frac1n
       \sum_{\omega:\,x_n=x_0} p(\omega)
                         \|U(\omega)-I\|_{\rm HS}^2 .
 \tag{5}
$$
The sum includes all starting sites, and the path law includes path choices. The scalar killed transition dominates each transported kernel in norm. Its spectral radius is strictly below one, giving convergence of the series.

We record elementary walk estimates used below. On replacing kills by holds, the chain is the folding of the lazy lattice walk by reflection through the half-grid planes outside the end sites. Up to times $n\le R^2$ its kernel is bounded by $C'(1+n)^{-2}$, by the cosine expansion. Its probability of diameter at least $r$ in $n$ steps is at most $C'e^{-c' r^2/n}$ by unfolding and the coordinate exponential martingale bound. Splitting into halves, one of which has diameter at least $r/2$, and using reversal for the last half gives the same tail times $C'(1+n)^{-2}$ for any fixed start and end. The killed kernel satisfies these upper bounds as well. For $n>R^2$ a Dirichlet axis gives a kernel bound $C'R^{-4}e^{-c' n/R^2}$ by the sine-cosine expansion. The same bounds hold with side $2R$ after adjusting constants.

Consequently $G=K^{-1}$ and $G_s$, the sum of the subcube inverses extended by zero on omitted links, satisfy
$$
 \begin{split}
 |G(x,y)|+|G_s(x,y)|&\le C'(1+|x-y|)^{-2},\\
 |G(x,y)-G_s(x,y)|&\le C'(1+|x-y|+\rho(x)+\rho(y))^{-2}.
 \end{split}
 \tag{6}
$$
Here $\rho$ is the distance to the union of the four internal cutting planes, and $x,y$ denote link positions, with shifts of bounded size harmless. Indeed the inverse equals $1/16$ times the sum over lengths of the transition powers. Paths avoiding a fixed width strip at the cuts are identical in the two sums. Any other path has diameter at least the maximum of the endpoint distance and both distances to the strip. Summing the diameter estimates gives (6). The subcube grids of each fixed orientation are disjoint, since links tangent to an internal wall on that wall are omitted from the free grids.

## 4. The curvature terms in the determinant

By (4), for real $a$ the part of $\log\det Q-\log\det K$ beyond
$$
 \operatorname{tr}(GE)-\tfrac12\operatorname{tr}(GEGE)
$$
is bounded by $C'\|f\|_2^3$ independently of size. The linear trace is bounded by $C'\|f\|_2^2$ by the same-direction estimate in (2) and (6). For a single cube the quadratic trace is at most $C'\log(2R)\|f\|_2^2$ by the first line of (6) and summing $(1+|x-y|)^{-4}$ over $y$.

On subtracting the subcube traces we gain the full logarithm. Write $E_s$ for the disjoint sum extended by zero. Its difference from $E$ has support within fixed distance of the cuts. Telescope the two $G$ and the two $E$ factors. In every term with a changed $G$ use both lines of (6). A term with a changed $E$ has one of the positions near a cut and the same bound since $\rho(y)\le\rho(x)+|x-y|$. Bounded incidence and (2) reduce the absolute sum to a constant times $\sum_{x,y} f_x f_y K_*(x,y)$, where $x,y$ now label faces and
$$
 K_*(x,y)=\frac{1}{(1+|x-y|)^2(1+|x-y|+\rho(x)+\rho(y))^2}.
$$
This kernel is bounded on $\ell^2$ uniformly. For $0<\alpha<1$ use the weight $w_x=(1+\rho(x))^{-\alpha}$. A ball of radius $r\ge1$ has weight at most $C'r^4\max(r,1+\rho(x))^{-\alpha}$ by counting layers at each plane. The sum of $K_*(x,y)w_y$ on a dyadic shell of radius $r$ is therefore at most $C'r^2\max(r,1+\rho(x))^{-2-\alpha}$. Summing gives $C'w_x$. Symmetry and weighted Cauchy–Schwarz finish the estimate. The curvature part of the difference is bounded by $C'\|f\|_2^2$.


## 5. A loop bound with an excursion factor

Use first the entirely reflecting walk, and allow arbitrary orthogonal transports $V$ on its steps with reversal-invariant choice probabilities. Holding uses identity. Write
$$
 \mathcal E_V=\sum_{x\sim y}\mathbb E_{\rm choice}\|V_{xy}-I\|_{\rm HS}^2 .
$$
For $1\le n\le R^2$ we have
$$
 \sum_{\omega:\,x_n=x_0,\ \operatorname{diam}\omega\ge r}
 p(\omega)\|V(\omega)-I\|_{\rm HS}^2
 \le C' n^{-1}e^{-c' r^2/n}\mathcal E_V .
 \tag{7}
$$
This remains an upper bound when retaining only paths in a given region or killing some holding steps there.

To prove it, first omit the requirement $x_n=x_0$. With no excursion requirement the sum is at most $C'n\mathcal E_V$ by applying $I-P_V^n\le n(I-P_V)$ to the constant color vectors for the symmetric contraction $P_V$ with transports, and expanding the squared distance. With excursion requirement call the open sum $B(n,r)$. Split $n=n_1+n_2$ as evenly as possible. Bound the total squared distance by twice the sum of those of the two parts by orthogonality. When estimating the term for part $i$, either its diameter is at least $0.9 r$ or the other part has diameter at least $0.1 r$. In the second case use the excursion probability starting at the joining point, reversing the path if necessary. Thus for $n\ge2$,
$$
 B(n,r)\le 2\sum_{i=1,2} B(n_i,0.9r)
             + C'n e^{-c' r^2/n}\mathcal E_V .
$$
This gives $B(n,r)\le C'' n e^{-c''r^2/n}\mathcal E_V$. Indeed $n_i\le2n/3$ so the exponent ratio on the recursive terms grows by at least $0.9^2\cdot3/2>1$. Choose $c''<c'$ and use induction above a large fixed threshold of $r^2/n$ where twice the extra exponential factor is at most $1/2$. Below the threshold use the estimate with no excursion. The one-step case is immediate. For the closed sum split once more. On a large excursion in the part carrying the squared distance use the open bound and the unrestricted kernel bound on the other part. Otherwise use the kernel bound **with** excursion on the other part and the unrestricted open sum. This contributes the additional factor $C'n^{-2}$, proving (7).

## 6. The magnetic terms near the cuts

The contribution of $n>R^2$ in (5) is bounded by an absolute constant, using the long-time kernel bound and the bounded diameter of the orthogonal group. For the rest divide lengths into bands $r^2\le n<4r^2$ with dyadic $r$. Divide diameters into $\le r$ and $(l/2,l]$ for $l=2^j r$, $j\ge1$. Use $l=r$ for the first class. Terms can occur only for $l\le C'R$.

Only paths meeting a fixed width strip at the cuts matter to the subdivision difference. Their starting points are within $C'l$ of a cutting plane. Cover these starts by side-$l$ patches in that strip, using one family for each plane. The paths in question and every edge used for their transport lie in fixed enlargements $B$ of those patches. Use rectangles clipped to the original cube, of comparable side lengths for $l$ below a small fixed fraction of $R$. Overlap of the enlargements at each scale is bounded. For a single cube use the same patches throughout the whole cube.

For any constant Lie-algebra tuple $b=(b_\mu)$ choose local frames by $g(x)=\exp(\sum_\mu (x-x_0)_\mu b_\mu)$ at the vertices near the patch with $x_0$ its center. Use the initial vertex frame on link grids. In these frames a positive bond in direction $\mu$ has distance from identity bounded by
$$
 C'\big(|a_\mu(x)-b_\mu|+l|b|^2\big).
$$
Indeed, for the constant part compare $\exp A\exp b_\mu$ with $\exp(A+b_\mu)$ by the integral exponential formula. The commutator costs $C'|A||b_\mu|$ for skew-Hermitian matrices. Adjoint transports and the three-edge paths obey the corresponding bound by the triangle inequality. Extend the new transports outside the enlarged patch by identity, keeping both choices at each retained step and their inverses at the reverse step. The energy in (7) for this auxiliary walk is bounded by
$$
 C'\left(\sum_B |a-b|^2+l^6|b|^4\right).
$$
On retained loops the distance is unchanged, since the base transport was only conjugated. By (5), (7) and the sum of $1/n$ over a length band, the total absolute contribution for $r,j$ is bounded by
$$
 C' 4^j e^{-c'4^j}\sum_B
       \left(l^{-2}\sum_B |a-b_B|^2+l^4 |b_B|^4\right).
 \tag{8}
$$
The constant absorbs the first diameter class. For $l$ comparable to $R$ use $b=0$ and the $H$ norm. For smaller $l$ a single cube permits the ordinary patch average and Poincaré, giving $C'(\|\nabla a\|_2^2+\|a\|_4^4)$ per scale and hence the asserted log bound.

For the difference we show that the last patch sum in (8) is **summable over all dyadic $l$** for the cutting strips. Fix one plane and call the normal coordinate relative to it $t$. Work separately on each component grid. Choose $b_B$ to be the average on a box $B'$ of comparable side with the same tangential intervals and a normal interval at distances between $c_1 l$ and $c_2 l$ on one side of the plane. Choose constants large enough that translation by a fixed integer multiple of $l$ takes $B$ into such a box, for $l\le c_3 R$ with $c_3$ sufficiently small. These translated boxes have bounded overlap even over all scales, so $l^4|b_B|^4$ sums to at most $C'\|a\|_4^4$. On $B'$ the first term is bounded by the difference energy there by ordinary Poincaré. For comparison with the translated samples use weighted Cauchy–Schwarz along each normal line, $0<\alpha<1$,
$$
 |a(t)-a(t')|^2
 \le C'l^{1-\alpha}\sum_{|k|\le C'l}(1+|k|)^\alpha|\nabla_{\rm n}a(k)|^2
 \quad (|t|,|t'|\le C'l).
$$
After summing over at most $C'l$ initial levels and multiplying by $l^{-2}$, the weight at $k$ is $C'((1+|k|)/l)^\alpha$ for $l\gtrsim 1+|k|$. Its dyadic sum is bounded. The tangential overlap is bounded at each scale. This proves summability, with the finitely many larger scales already covered by $b=0$. The estimates use the original large field also for the subcube walks, so no extension across a cut is needed. Sum (8) first over $r$ for fixed $j$, then over $j$. Together with section 4 this proves the real value estimate of (1).

## 7. Derivatives without a loss in side length

For each of $Q,M$ set
$$
 B(a)=H_0^{-1/2}(H(a)-H_0)H_0^{-1/2},\qquad H=Q\ \text{or}\ M .
$$
The power series $B=\sum_{d\ge1}B_d$ by homogeneous degree converges in operator norm for small complex $\|a\|_H$. We give the singular value bounds
$$
 s_n(B_d)\le C_1^d\|a\|_H^d\, n^{-d/4}\quad(1\le d\le 3),\qquad
 \|B_d\|_{\rm tr}\le C_1^d\|a\|_H^d\quad(d\ge4),
 \tag{9}
$$
where the last norm is the trace norm. For degree one in a magnetic form pair a bounded normalized difference with a local multiplier linear in $a$ followed by $H_0^{-1/2}$ and use (3). The remaining linear terms of $Q$ have the form (2) with the linear curl in place of $f$, so the argument of (4) applies. For degrees two and higher the unnormalized entries are supported within bounded distance with coefficients majorized by $C_1^d b_x^d$ for $b_x$ a sum of neighboring $|a|$ and $\|b\|_4\le C'\|a\|_4$. For degree two use (3) on each side. For degree three additionally use $s_n(\operatorname{diag} b)\le\|b\|_4 n^{-1/4}$ on the middle factor. For higher degrees sum the trace norms of the single-entry terms by the uniformly bounded rows of $H_0^{-1/2}$ and $\sum b_x^d\le\|b\|_4^d$. This proves (9).

In the expansion of $\operatorname{tr}\log(I+B)$, every product of total degree at least five is summable in trace norm with bound $C_2^d\|a\|_H^d$ for total degree $d$. Indeed a factor of degree at least four already suffices. Otherwise take an initial product first reaching degree five or more. It contains at most five factors. Its singular values have exponent at least $5/4$ by (9) and the product inequality, and remaining factors cost operator norms. The number of compositions of $d$ is at most $2^d$. Thus the Taylor tail after degree four has a uniform analytic bound on a fixed complex ball. The same holds for the subdivision difference, with only seventeen terms.

Subtract this tail from the real value estimate just proved. The remaining polynomial of degree at most four is bounded on the real ball by a constant for the difference and by $C'\log(2R)$ for an individual cube. Evaluate on five fixed equally spaced multiples of any unit direction inside that ball to bound its homogeneous parts, and polarize. This controls their fixed derivatives on a smaller ball independent of dimension. Cauchy's formula controls the analytic tail on that ball. This completes (1).

