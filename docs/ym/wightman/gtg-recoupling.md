# Removing local spin parities from the Wilson purity test

[Two-copy swap](gtg-swap.md) · [Physical purity threshold](physical-purity.md) · [Gauge tensor geometry](../rigidity/gauge-tensor-geometry.md)

**Paper result for fundamental $SU(2)$.** One may project the normalized thermal transfer onto fixed local electric parities on one spatial cut. The weighted mean of the resulting purity defects differs from the original defect by $o(1)$ on the actual physical refinement. There are $2^{2L^3-2}$ blocks. Each keeps all eight global electric fluxes and all allowed spins and intertwiner multiplicities. Section 5 gives an additional finite spin cutoff with controlled error. Section 8 extends the center estimate to all defining $SU(d)$ actions. No bound on the defect inside the surviving blocks is proved.

This uses the signed Fourier transform of the center action. The usual spin-network and center-flux constructions are described by [Baez](https://arxiv.org/abs/gr-qc/9411007), [Oeckl and Pfeiffer](https://arxiv.org/abs/hep-th/0008095) and [de Forcrand and von Smekal](https://arxiv.org/abs/hep-lat/0107018). The estimates below involve **nonflat** sign cochains. The flat twists alone have no local plaquette cost.

## 1. The estimate

Use time length $T=2A D_N$ and three spatial lengths $L=2T$ in links, at the same coupling $\beta=b_{N,p}$ as the [physical test](physical-purity.md#1-statement-and-normalization). Take even $T\ge4$, $L\ge 6$ and $T\ge\log(2+\beta)$. Use $s(U)=1-\operatorname{ReTr}(U)/2$. The positive symmetric one-link transfer $K=DCD$ has spatial multiplier $D=\exp(-\beta\sum_{\rm spatial}s/2)$ and temporal convolution $C$ including the vertex gauge projection. Work on slice Haar space, extending by zero on the gauge complement. Write
$$
 \rho=\frac{K^T}{Z(T)},\qquad \mathcal P=\operatorname{Tr}\rho^2,\qquad
 \Delta=1-\mathcal P.
$$

A spatial sign cochain $z$ multiplies each spatial link by $z_e\in\{I,-I\}$. Let $U_z$ denote its unitary action on slice functions. Write $J(z)$ for the spatial plaquettes with product of the four signs $-I$. Choose a linear complement $W$ over $\mathbb F_2$ to the flat cochains $\{z:J(z)=\varnothing\}$. Its order is $M=2^{2L^3-2}$. Indeed the spatial torus has $3L^3$ edges and the flat cochains have dimension $L^3-1+3$ by vertex signs and the three winding numbers. For $c$ a character of $W$, put
$$
 Q_c=\frac1M\sum_{z\in W} c(z)U_z,\qquad R_c=Q_c\rho Q_c,\qquad r_c=\operatorname{Tr}R_c.
$$
The $Q_c$ are mutually orthogonal projections summing to the identity. A spin-network label $n_e\in\mathbb N$ denotes spin $n_e/2$. Its sign character is $\prod_e z_e^{n_e}$ in scalar sign notation. Gauge invariance forces even parity sum at each vertex. Fixing $c$ fixes the restriction of the character to $W$, leaving its values on the three flat winding generators free. Changing the local intertwiner basis does not affect the projections.

For a constant $C$ independent of the rectangle and $\beta\ge1$, put
$$
 x=C^2 e^{-2(41/40)\beta},\qquad
 \epsilon=\exp\left(\frac{6L^3 x^4\,5^3}{1-5x}\right)-1
 \qquad(5x<1).
$$
Then
$$
 \boxed{\quad
 \left|\Delta-\frac{\sum_c \big[r_c^2-\operatorname{Tr}(R_c^2)\big]}
                         {\sum_c r_c^2}\right|\le\epsilon .
 \quad}                                                     \tag{1}
$$
In the [fundamental normalization](thermal-calibration.md) $\beta/\log D_N\to11/(3\pi^2)$ at each retained period. Hence
$$
 \epsilon=O(L^3 e^{-8.2\beta})
          =D_N^{\,3-8.2\cdot11/(3\pi^2)+o(1)}=o(1).
$$
The exponent is about $-0.046$. The estimate uses the actual logarithmic tuning. With just the canceled spatial weights the exponent would be $3-8\cdot11/(3\pi^2)>0$.

For any orthonormal spin-network bases in the blocks, the numerator in (1) is
$$
 2\sum_c\ \sum_{i<j\ \text{in }c}
       \big(\rho_{ii}\rho_{jj}-|\rho_{ij}|^2\big).
$$
These are nonnegative exterior-square contributions **after** all signed contractions. Thus an upper bound on this normalized sum strictly below $100/2601$ by a fixed margin on the nested period and mesh tails would suffice for the [directional purity seed](physical-purity.md). The blocks have exponentially small typical weight, so one must retain the denominator.

## 2. A simultaneous deletion estimate

Let $H$ be either $T$ or $2T$ and $V=HL^3$. For arbitrary sets $S$ of spatial faces and $F$ of temporal faces,
$$
 \mathbb E_H\exp\left(\beta\sum_{p\in S}s_p+
                        \frac\beta2\sum_{p\in F}s_p\right)
       \le C_0^{|S|+|F|}.                                    \tag{2}
$$
No separation or common spatial orientation is required. Here the expectation is on the unmodified isotropic periodic lattice.

To prove this, to each unit four-cell $b$ assign the function
$$
 f_b=\exp\left(\frac\beta4\sum_{p\subset b,\ \rm spatial}s_p+
                \frac\beta8\sum_{p\subset b,\ \rm temporal}s_p\right).
$$
Each plaquette belongs to four cells. Activate every cell touching a face in $S\cup F$. The product on the activated set $I$ pointwise dominates the insertion in (2), and $|I|\le4(|S|+|F|)$.

The site-reflection chessboard estimate is
$$
 \mathbb E_H\prod_{b\in I}f_b
       \le\left(\mathbb E_H\prod_b f_b\right)^{|I|/V}.
$$
For clarity, reflect through opposite layers of **sites**. Each unit cell is in one closed half. Its boundary faces on the reflection planes cause no problem since plane links are shared and conditioned upon. The two base half laws are then independent reflected copies. Cauchy bounds the expectation by the geometric mean for the two doubled patterns. For a proof on arbitrary even sides, divide a pattern's expectation by the claimed right hand side. This preserves the geometric-mean inequality by additivity of the active count. For a maximizing pattern both doubled patterns are maximizers. In any chosen direction double a half containing a run of identical cell layers starting at a reflection plane. A longest run of length less than half the side can thereby be lengthened, and one of at least half the side gives a constant sequence. Constancy in already treated directions is preserved. The final maximizer is empty or full, where the normalized ratio is one.

With every cell activated only temporal weights at $\beta/2$ remain. In temporal gauge, $B=L^3$ seam links remain. Dropping seam costs and integrating temporal plaquettes on each open line successively gives an upper bound $e^{O(V)}\beta^{-3(V-B)\dim G/2}$. The one-face integral at $\beta/2$ has size $O(\beta^{-\dim G/2})$ by the nondegenerate quadratic minimum at identity. For the original integral restrict the remaining $3V+B$ links to balls of radius $c/\sqrt\beta$ to obtain a lower bound $e^{-O(V)}\beta^{-(3V+B)\dim G/2}$. The residual $2B\dim G\log\beta$ is $O(V)$ by the size hypothesis. This proves (2). The deletion argument itself works for a faithful unitary Wilson representation of any compact connected matrix group.

## 3. Two adjacent cubes recover the missing exponent

We claim, with $j=|J(z)|$ and a fixed $C$,
$$
 \begin{aligned}
 0\le \operatorname{Tr}\rho U_z &\le (C e^{-41\beta/40})^j,\\
 0\le \operatorname{Tr}\rho U_z\rho U_z
           &\le \mathcal P (C e^{-41\beta/40})^{2j}.
 \end{aligned}                                               \tag{3}
$$
The first trace uses a time circle of length $T$ with one seam. The second uses length $2T$ with two seams $T$ links apart. At each seam the spatial slice on one side is $x$ and on the other $zx$. Temporal plaquettes on each side use their own endpoint. The integral is positive. For $p\in J(z)$ the two endpoint spatial costs add to
$$
 \tfrac12 s(P_p(x))+\tfrac12 s(P_p(zx))=1.
$$
Extract $e^{-\beta}$ per such face, removing this spatial cost from both endpoint weights. All other endpoint weights are unchanged.

For each removed face consider the cube adjacent to it on each side of the seam. The five other faces on one cube express $P_p(x)$ as an ordered product of five transported, possibly inverted face matrices. The other cube expresses $-P_p(x)$ in the same manner, basing each product at the corresponding seam vertex in the integration coordinates. This is the [closed-cube identity](../rigidity/gauge-tensor-geometry.md). Thus the ten factors from the first product times the inverse second product give $-I$. For the Frobenius norm normalized by $\|I\|=1$, unitary multiplication and inversion preserve distance and $\|I-U\|^2=2s(U)$. It follows that
$$
 2\le\sum_{\rm ten}\sqrt{2s_p},\qquad
 \sum_{\rm ten}s_p\ge1/5 .
$$
Each of the two outer spatial faces occurs once in this construction on its side. A temporal face can occur at most four times since each spatial edge belongs to four spatial plaquettes. The neighborhoods of the seams are disjoint. The sum of costs over the **union** of the neighboring faces is therefore at least $j/20$ per seam. Extract half that cost for a further $e^{-\beta j/40}$ per seam, leaving the neighboring couplings at $\beta/2$ and all others as before.

It remains to justify the required comparison of the residual twisted integral with the ordinary integral. Denote by $K'$ the length-$T$ open kernel with endpoint spatial costs removed on $J(z)$, adjacent outer spatial and temporal couplings halved on the indicated union at both ends, and no seam identification yet. Its two halves are reflections, so $K'=AA^*$ is positive trace class. The modified endpoint multipliers are invariant under $z$ since only faces outside $J(z)$ remain there. The residual one-seam integral is $\operatorname{Tr}K'U_z\le\operatorname{Tr}K'$. The two-seam one is $\operatorname{Tr}K'U_zK'U_z\le\operatorname{Tr}[(K')^2]$ by Hilbert–Schmidt Cauchy. These ordinary traces are the original integrals with at most $11j$ changed faces per seam. Apply (2), paying at most a fixed constant to the power $j$ per seam. Dividing by $Z(T)$ or $Z(T)^2$ gives (3). No pointwise comparison of a hybrid plaquette with its untwisted value is used.

## 4. Sum the signed contractions before estimating them

The map $z\mapsto J(z)$ is injective on $W$. On the spatial dual lattice each image is an even edge set, by multiplying signs around a spatial cube. Every such set decomposes into edge-disjoint simple cycles of length at least four. A cycle of length $l$ has at most $6L^3 5^{l-1}$ choices by choosing a starting vertex, a first edge and nonbacktracking steps. Summing over unordered collections of cycles, allowing overcounting, gives
$$
 \sum_{z\in W\setminus\{1\}} x^{|J(z)|}
 \le \exp\left(\sum_{l\ge4}6L^3 5^{l-1}x^l\right)-1=\epsilon .
$$

Write $X=\sqrt\rho$ and $G_c=XQ_cX$. By cyclicity $G_c$ and $R_c$ have the same nonzero spectrum. Parseval for scalars and for Hilbert–Schmidt operators, followed by (3), gives
$$
 \begin{aligned}
 M\sum_c r_c^2
 &=\sum_{z\in W}|\operatorname{Tr}\rho U_z|^2\in[1,1+\epsilon],\\
 M\sum_c\operatorname{Tr}(R_c^2)
 &=\sum_{z\in W}\|XU_zX\|_{\rm HS}^2\in[\mathcal P,(1+\epsilon)\mathcal P].
 \end{aligned}
$$
Dividing proves (1). In fact under uniform choice of $c$,
$$
 \mathbb E_c|Mr_c-1|^2\le\epsilon,\qquad
 \mathbb E_c\|MG_c-\rho\|_{\rm HS}^2\le\epsilon\mathcal P .
$$
Thus the comparison also holds for a typical block in the sense of convergence in probability of its normalized purity. It gives no such estimate for an arbitrarily prescribed rare block.

The isometry here is the Fourier change of coordinates on the local center signs. At a spatial plaquette in the fundamental representation all allowed spin changes $n_e\mapsto n_e\pm1$ have the same parity change. Keeping that common parity removes the choice of raising versus lowering before using the cubical constraint. A [lower bound on the norm of the component raising all four spins](gtg-star.md) at one fixed profile would not by itself control a thermal minor. Orthogonal normalized columns and parallel normalized columns can have identical column norms. The projections above leave the question of their alignment within each block open.

## 5. A finite bond dimension with controlled relative error

The following truncation preserves signs in all subsequent recouplings. Write $\tau(U)=\operatorname{ReTr}(U)/2$. For both $b=\beta,\beta/2$ replace $w_b=e^{-b}e^{b\tau}$ by
$$
 \widetilde w_b=e^{-b}\sum_{l=0}^{m}\frac{(b\tau)^l}{l!}.
$$
Each term is a nonnegative coefficient times a tensor-power character. Thus the temporal convolution is positive as an operator. For $m+1\ge2e\beta$ the absolute error divided by $w_b$ is at most
$$
 \eta=2 e^\beta 2^{-(m+1)}
$$
by $l!\ge(l/e)^l$. Choose $\eta<1/2$, so the truncated weights are also pointwise positive. In the transfer use the truncated half weights separately on the two ends of each step. Let $\widetilde K$ and $\widetilde \rho$ denote the resulting transfer and its normalized $T$th power.

A one-step kernel has three temporal weights per spatial site and three spatial half weights at each endpoint. In any one- or two-seam integral with sign insertions there are at most $18TL^3$ factors. The truncated integral divided by the original is between $e^{-36TL^3\eta}$ and $e^{36TL^3\eta}$. This holds before any expansion because every integrand is positive in the link coordinates. In particular with $m=O(\beta+\log(TL^3))$ chosen sufficiently large, $TL^3\eta=o(1)$ and the relative errors tend uniformly to zero. Both Parseval sums in §4 compare with their truncated versions by the same reasoning, since they are sums of nonnegative one- or two-seam traces with common normalizers. This avoids multiplying a truncation error by $M$. Consequently the finite-block version of (1) with $R_c=Q_c\widetilde\rho Q_c$ on the right has error at most $\epsilon+O(TL^3\eta)$ against the **original** $\Delta$.

At each spatial boundary link there are four incident spatial faces and one temporal face in the kernel. Its degree there is at most $5m$. A tensor product of $l$ defining or conjugate $SU(2)$ representations has labels $n\le l$. Hence the range is contained in the gauge-invariant spin-network space with every $n_e\le5m$. Each unprojected link space has dimension at most $\sum_{n=0}^{5m}(n+1)^2=O(m^3)$. Haar integration is the orthogonal projection to invariants. Choosing any orthonormal fusion tree bases on its range leaves the signed minors in (1) unchanged. This is a finite **local** dimension bound. The total dimension still grows exponentially in the slice volume.

For any further orthogonal compression $Q$, let $\delta=\operatorname{Tr}((I-Q)\rho)$. At one cut $\operatorname{Tr}((Q\rho Q)^2)\le\mathcal P$ by Hilbert–Schmidt contraction. Thus, for $\delta<1$,
$$
 \Delta\le 2\delta+
       \left[1-\operatorname{Tr}\!\left[\left(\frac{Q\rho Q}{1-\delta}\right)^2\right]\right].
$$
Compressing every step gives a related estimate with $T\delta$ in place of $\delta$ when $T\delta<1$. Indeed the nonzero eigenvalues of $QKQ$ are those of $K^{1/2} Q K^{1/2}\le K$. The trace tangent inequality for the convex power $T$ gives
$$
 \operatorname{Tr}[(QKQ)^T]\ge
 \operatorname{Tr}K^T-T\operatorname{Tr}((I-Q)K^T).
$$
For a direct proof use the $K$ eigenbasis, apply scalar Jensen to the diagonal of the compressed positive operator raised to $T$, and then take scalar tangents. The trace of its power $2T$ is at most $\operatorname{Tr}K^{2T}$ by eigenvalue monotonicity. This gives the asserted defect estimate after normalization. A single fixed parity block has very small mass. The averaging in (1) is essential for that application.

## 6. Why selecting a few whole-spin paths loses the norm

There is a separate estimate on the actual thermal state. Let $I$ be $k$ spatial links on the cut, with no common vertices and no two in one spatial plaquette. If $P_{\boldsymbol n}$ projects to prescribed whole labels $n_e$ on these links while keeping every other degree of freedom, then
$$
 \boxed{\quad p_{\boldsymbol n}=\operatorname{Tr}\rho P_{\boldsymbol n}
                      \le(C_1/\sqrt\beta)^k.\quad}             \tag{4}
$$
In particular even after allowing every multiplicity the fraction retained by a fixed list of full profiles goes to zero. A matching of positive spatial density satisfying the conditions is obtained with edges in direction one starting at sites with all coordinates even.

Here is a proof. Act on those links by left multiplications $g_e=\operatorname{diag}(e^{i\theta_e},e^{-i\theta_e})$ and call the trace of the resulting unitary against $\rho$ the function $f(\boldsymbol\theta)$. The reduced density on these links commutes with independent left and right translations, since all endpoints are distinct and the full density is gauge invariant. Peter–Weyl and Schur's lemma therefore give
$$
 f(\boldsymbol\theta)=\sum_{\boldsymbol n}p_{\boldsymbol n}
 \prod_e\frac{\sin((n_e+1)\theta_e)}{(n_e+1)\sin\theta_e}.
$$
For real angles the seam integral is nonnegative. At any of the four spatial faces containing a given selected edge, the two endpoint face matrices differ by distance $\|I-g_e\|$ in normalized Frobenius norm. Hence their half costs sum to at least $s(g_e)/4$ by the triangle inequality. Delete all four endpoint pairs after extracting this factor. No face was used twice. As in §3 the remaining open kernel is positive by reflection and the endpoint unitary is removed by a trace bound. By (2),
$$
 0\le f(\boldsymbol\theta)\le C_2^k\exp\left[-\beta\sum_e(1-\cos\theta_e)\right].
$$
The seam integral is entire and periodic in the angles, continuing the half trace algebraically. For each selected edge only one temporal face and four half-weight spatial faces at the changed endpoint involve its angle. On real angles each such half trace is $a\cos\theta_e+b\sin\theta_e$ with real coefficients and absolute value at most one. After a shift by $iu_e$ its real part is multiplied by $\cosh u_e$. Therefore
$$
 |f(\boldsymbol\theta+i\boldsymbol u)|
 \le f(\boldsymbol\theta)\exp\left[3\beta\sum_e(\cosh u_e-1)\right].
$$

Write $d=n+1$ on one edge. Character inversion uses $d\sin\theta\sin(d\theta)$ integrated over $[-\pi,\pi]$ with factor $1/\pi$ per edge. Split the last sine into exponentials and shift each contour in the decaying direction by $u=\min(1,d/(6\beta))$. The cost is at most $\exp(-du+3\beta u^2)\le\exp(-du/2)$, using $\cosh u-1\le u^2$ on $[0,1]$. Also
$$
 \int_{-\pi}^{\pi}|\sin(\theta+iu)|e^{-\beta(1-\cos\theta)}\,d\theta
 \le C_3(\beta^{-1}+u\beta^{-1/2})
$$
by $1-\cos\theta\ge2\theta^2/\pi^2$ there. Each factor is thus at most $C_4 d(\beta^{-1}+u\beta^{-1/2})e^{-du/2}\le C_5/\sqrt\beta$, by considering $d\le6\beta$ and $d>6\beta$. The bounds multiply, proving (4).

One consequence separates the role of averaging from a low-rank truncation. Assign each whole profile on $I$ independently and uniformly to one of $b$ bins. Let $Q_j$ sum the projections assigned to bin $j$ and put $Y_j=Q_j\rho Q_j$. Expanding both squares shows
$$
 \begin{aligned}
 \mathbb E\,b\sum_j\operatorname{Tr}(Y_j^2)
  &=\mathcal P+(b-1)\sum_{\boldsymbol n}
        \operatorname{Tr}[(P_{\boldsymbol n}\rho P_{\boldsymbol n})^2],\\
 \mathbb E\,b\sum_j(\operatorname{Tr}Y_j)^2
  &=1+(b-1)\sum_{\boldsymbol n}p_{\boldsymbol n}^2 .
 \end{aligned}
$$
Both errors are nonnegative and at most $b(C_1/\sqrt\beta)^k$. Each unaveraged left hand side before expectation is at least its baseline by Cauchy applied to the $b$ positive operators $XQ_jX$ or their traces. Thus one assignment makes the sum of errors at most $2b(C_1/\sqrt\beta)^k$. This allows further partitions when $b\ll(\sqrt\beta/C_1)^k$ as a separate alternative to (1). Bins may be highly nonlocal. The construction says nothing about smallness of the remaining defect.

## 7. A coherence estimate still needed

For a surviving finite block of positive trace $r_c$, take $p_i=\rho_{ii}/r_c$ on its support and $v_i=\sqrt\rho\,|i\rangle/\sqrt{\rho_{ii}}$. The rank-one projectors $V_i=|v_i\rangle\langle v_i|$ have unit Hilbert–Schmidt norm. Their variance is exactly $1-\operatorname{Tr}(R_c^2)/r_c^2$. If a reversible chain $P$ on the labels has stationary law $p$ and Poincaré constant $C_P$, applying its scalar inequality to the entries of $V_i$ gives
$$
 1-\operatorname{Tr}(R_c^2)/r_c^2
 \le C_P\sum_{i,j}p_iP_{ij}
           \left(1-\frac{|\rho_{ij}|^2}{\rho_{ii}\rho_{jj}}\right).
$$
For the truncated version use $\widetilde\rho$ throughout. This gives a precise local comparison to try with recouplings. A chain preserving all global electric fluxes is disconnected if several sectors have mass. One must either include winding moves or separate the sector weights and pay their own defect. No such mixing bound or uniformly small weighted coherence loss is established here. In particular the norm of a raising operator alone would not prove it.

## 8. Extension to fundamental $SU(d)$ for every $d\ge3$

Replace signs by $\mathbb Z_d$ center elements. At a spatial face write $\zeta_p$ for the oriented product of the edge cochain. The nonflat set $J(z)$ consists of the faces with $\zeta_p\ne1$. The endpoint cost is now
$$
 \tfrac12\big(s(U)+s(\zeta_p U)\big)
 =1-\frac1d\operatorname{Re}\!\left(\frac{1+\zeta_p}{2}\operatorname{Tr}U\right)
 \ge \kappa_d,\qquad \kappa_d=1-\cos(\pi/d).
$$
Extract $e^{-\beta\kappa_d}$ and drop both weights there. The residual endpoint multipliers are invariant under the cochain. As in §3, trace positivity and Cauchy remove the twists, now using $U_z$ and $U_z^*$ for the two-seam integral. The deletion estimate (2) gives
$$
 |\operatorname{Tr}\rho U_z|\le(C_d e^{-\beta\kappa_d})^{|J(z)|},\qquad
 \operatorname{Tr}\rho U_z\rho U_z^*
    \le\mathcal P(C_d e^{-\beta\kappa_d})^{2|J(z)|}.
$$
The adjacent-cube gain is unnecessary here.

A complement $W$ exists even for composite $d$. Take a spanning tree including the three coordinate lines through the origin with their closing edges omitted. Set the cochain to one on the tree and on those three extra edges. Every cochain has a unique such representative modulo flat cochains. A vertex transformation first trivializes the tree, and the three flat winding generators in tree gauge can then prescribe the closing edges arbitrarily. This proves $|W|=d^{2L^3-2}$. Fourier projection uses conjugate characters. Each block retains all $d^3$ global center labels. The injection on $W$ uses the **values** of the plaquette coboundary on $J$, in addition to its support.

The dual support of a nonzero coboundary has no degree-one vertex by the cube relation modulo $d$. Each connected component contains a cycle and thus at least four edges. Root a connected component of $l$ edges and traverse every edge twice by an Euler tour of the doubled graph. There are at most $L^3 6^{2l}$ such walks, and at most $(d-1)^l$ assignments of nontrivial values. Summing collections of connected components as in §4 therefore gives error
$$
 \epsilon_d\le \exp\left(L^3\sum_{l\ge4}
                   [36(d-1) C_d^2 e^{-2\beta\kappa_d}]^l\right)-1.
$$
This tends to zero since $\sigma_d=11d^2/(12\pi^2)$ and
$$
 8\sigma_d\kappa_d\ge 8\,\frac{11\cdot9}{12\pi^2}\cdot\frac12>3 .
$$
Here $d^2(1-\cos(\pi/d))$ increases with $d$ by monotonicity of $\sin u/u$ on $(0,\pi/2]$. Thus (1) holds with this error for all the defining $SU(d)$ actions. This calculation makes no claim about a different faithful presentation or a centerless group. In particular it leaves the center-neutral dynamics unresolved.

## Checks

Run `uv run python -B ym/experiments/gtg_circuits.py` with mpmath installed. The [checks](../../../ym/experiments/gtg_circuits.py) compare both Parseval identities on a synthetic positive density matrix, the three-dimensional nonbacktracking series with its closed form, and the tuning exponents before and after the adjacent-cube estimate. They do not measure an actual Wilson purity.
