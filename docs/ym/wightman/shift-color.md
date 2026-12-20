# Color transport at physical distances on the Wilson torus

[Continuum test](shift-edge.md) · [Local color estimate for the spatial Hamiltonian](../bending/color-cost.md) · [Gauge tensor geometry](../rigidity/gauge-tensor-geometry.md) · [Determinant calculation](shift-magnetic.md)

This note treats the covariant **scalar** Laplacian on a fluctuating four-dimensional field. There is no added mass in the estimate. The vector Hessian of the Wilson action contains another term of indefinite sign, and the physical transfer acts on gauge singlets. The distinction matters for the mass gap. For numerical background on Laplacian modes in the Yang–Mills vacuum see [Greensite, Olejník, Polikarpov, Syritsyn and Zakharov](https://arxiv.org/abs/hep-lat/0504008).

## 1. Results

Take the periodic $L^4$ Wilson ensemble, with compact connected group $G$ and any finite-dimensional unitary representation $\pi:G\to U(W)$ **without invariant vectors**. In particular take complexified adjoint color for compact simple $G$. Choose $b\ge0$ bounding all the nonnegative plaquette couplings, and $B=1+b$. The actual Wilson integral uses the given faithful normalized real trace. Allow an extra fixed flat scalar phase $z$ on oriented links. Put
$$
 D_U v(x,y)=v_x-z_{xy}\pi(U_{xy})v_y,\quad
 M_U=D_U^*D_U,\qquad
 \mathcal K_U^\mu=(M_U+\mu I)^{-1}\quad(\mu\ge0).
$$
All norms on fibers are ordinary operator or Hilbert norms. The constants below depend on the fixed group and representations. For $1\le p<\infty$ and all $L\ge L_0(p)$,
$$
 \boxed{\quad
 \left(\mathbb E\|\mathcal K_U^\mu(x,y)\|^p\right)^{1/p}
       \le C_p B\,e^{-c_p\,\operatorname{dist}(x,y)/\sqrt B} .
 \quad}
 \tag{1}
$$
This holds uniformly in $\mu\ge0$. At zero the inverse exists almost surely, simultaneously for all flat phases. The proof gives the same estimate with the supremum over those phases and $\mu$ **inside** the expectation. For $L\ge K\sqrt B$ we also have
$$
 \Pr\{\inf_z\lambda_{\min}(M_U)<c/B\}
       \le C (L/\sqrt B)^4 e^{-c' B^2}.
 \tag{2}
$$
Here and throughout the infimum is over flat phases. The constants in (2) do not depend on $p$. In contrast to (1), the right side of (2) need not be small at fixed $b$ as $L\to\infty$.

For a real orthogonal representation complexified, let $M_\theta$ have closing phase $e^{i\theta}$ in the time direction and no other twist. For any $\mu\ge0$,
$$
 \boxed{\quad
 \left\|\sup_\theta\left|\log\frac{\det(M_\theta+\mu I)}
                           {\det(M_0+\mu I)}\right|\right\|_{L^p}
       \le C_p L^6 B^2 e^{-c_p L/\sqrt B}.
 \quad}
 \tag{3}
$$
Thus the contribution of temporal winding to this determinant has zero limit at each fixed physical period when $L=R_pD_N$ and $b\sim\sigma\log D_N$. Even the probability of failure in (2) tends to zero faster than any power of $D_N^{-1}$ at fixed period. Equation (3) twists color test functions at fixed gauge field. It does not change the incidence of the closing plaquettes of the Wilson integral.

## 2. A local estimate uniform in all exterior data

Take an integer $J>\dim_{\mathbb R}W$. In a fixed patch at each site $x$ choose $J$ elementary loops with stems based at $x$, with one private edge per loop, each occurring exactly once in its own loop and nowhere in the other loops. For example take a straight stem along axis four of lengths $1,\ldots,J$, and at its tips use squares in directions one and two. Return down the stem. Let $P_j$ be the resulting holonomies and set
$$
 a_x=\min_{|v|=1}\sum_{j=1}^J |(I-\pi(P_j))v|^2 .
$$
Stems and squares stay in a fixed injective patch for $L$ large enough. Given **every link except the private edges**,
$$
 \boxed{\quad
 \Pr\{a_x<\delta^2/B\mid\text{exterior}\}
       \le C_J\delta^{J-\dim_{\mathbb R}W},\qquad 0<\delta\le1 .
 \quad}
 \tag{4}
$$
The tested direction may be selected after seeing the entire configuration. We need the power of $\delta$ without a power of $B$.

Write $u$ for the array of private edges, $p(u)$ for its conditional density, $X_j$ independent uniform Lie algebra points in the unit ball, and $t=c_0/\sqrt B$ for a fixed sufficiently small $c_0$. Under $u_j\mapsto e^{sX_j}u_j$ the second derivative of $\log p$ is bounded below by $-C_J b$. There are at most $6J$ affected faces and the representation is smooth and compact. Hence
$$
 p(u)\le C_J\,\mathbb E_X p(e^{tX}u).
$$
Indeed use the two signs of $X$ and the arithmetic-geometric mean inequality. Integrate over an event and translate Haar variables. Its conditional probability is at most $C_J$ times the **largest**, over deterministic arrays $u$, probability of that event after the independent perturbations. This argument also applies to products of independent noise kernels at the last step of a blocking operation if their log densities have the same second derivative bound from below, and to mixtures of the resulting conditional laws.

Fix the initial array. For each loop the random new unitary is, up to left and right fixed unitary factors, $\pi(e^{tX_j})$ or $\pi(e^{-tX_j})$. Let $A_0:W\to W^J$ stack the initial operators $I-\pi(P_j)$ and $A$ the perturbed ones. Then $\|A-A_0\|\le C_J t$. For a fixed unit vector $v$, absence of invariant vectors and connectedness give
$$
 \inf_{|w|=1}\max_{|X|=1}|d\pi(X)w|>0
$$
by compactness. In each loop choose a Lie coordinate along a maximizing direction for the corresponding fixed rotated $v$ and a real output component along that derivative. Its derivative in the coordinate has absolute value at least $c't$ throughout the unit ball, by Taylor's formula uniformly for small $c_0$. Slicing the ball along this coordinate shows that the probability that the output is within $u_0 t$ of any prescribed point is at most $C' u_0$. Independence of the $J$ perturbations gives $(C'u_0)^J$ for a bound on all $J$ components.

It remains to make the estimate simultaneous in $v$. A unit vector giving $|Av|\le u_0 t$ with $u_0\le1$ must belong to the fixed set
$$
 \{v: |v|=1,\ \|v\|_*:=|v|+t^{-1}|A_0v|\le C_J+2\}.
$$
Take a maximal $u_0$-separated subset **in this norm**. Its cardinality is at most $(C_J'/u_0)^{\dim_{\mathbb R}W}$ by volume comparison of balls in the same norm. The points are unit vectors. A nearest net point has image of size at most $C_J'' u_0 t$ since $\|A-A_0\|\le C_J t$. A union bound proves (4), absorbing $c_0$ into the constants. A Euclidean net at resolution $t u_0$ would have introduced a spurious factor growing with $B$.

For any desired finite $p$, choose $J>\dim_{\mathbb R}W+2p$. By integrating (4),
$$
 \|a_x^{-1}\|_{L^p}\le C_p B .
 \tag{5}
$$
The deterministic loop inequality, for every field $v$ and all flat phases at once, is
$$
 a_x|v_x|^2\le C_J\sum_{e\in\mathrm{patch}(x)}|D_U v(e)|^2 .
 \tag{6}
$$
This is telescoping around each loop with unitary transport, followed by Cauchy–Schwarz. The scalar phase around a contractible loop is one. In particular evaluation at $x$ has norm at most $C_J a_x^{-1/2}$ in the $M_U$ energy norm. This proves almost sure invertibility at any of the stated finite sizes.

## 3. Coloring a positive fraction of each box

Fix one $J$ for (4) with positive exponent, independent of the moment required in (5). Use disjoint coordinate boxes of side lengths between $r$ and $2r$, with $r=\lceil K\sqrt B\rceil$ for $K$ large. If $L<r$ use (5)–(6) alone for (1), since the ratio of distance to $\sqrt B$ is bounded. Otherwise the indicated tiling is possible by dividing each axis as evenly as possible into $\lfloor L/r\rfloor$ intervals.

In every box select a separated set of at least $c_J r^4$ sites whose patches are disjoint and internal to the box. Mark a selected site when $a_x\ge\delta_0^2/B$. By (4), choose a fixed $\delta_0$ so that an unmarked site has conditional probability at most $1/16$, even with all other selected sites revealed. Call a box good when at least half the selected sites are marked. For any specified $k$ distinct boxes,
$$
 \Pr(\text{all $k$ boxes bad})\le e^{-c_3 r^4 k}.
 \tag{7}
$$
Indeed every prescribed collection of unmarked selected sites costs at most $(1/16)^{\#\text{sites}}$ by successive conditioning. Sum over subsets of at least half the selected sites in each box. No independence of different plaquettes is assumed.

In a good box $Q$ the deterministic inequality is
$$
 \sum_{x\in Q}|v_x|^2\le C_K B\sum_{e\subset Q}|D_U v(e)|^2 .
 \tag{8}
$$
On the marked sites use (6), and for all sites use the scalar Neumann Poincaré inequality on $|v|$, whose edge differences are at most the transported differences. Its squared constant is $O(r^2)$ by tensoring the path estimate. The mean is controlled by the norm on the marked positive fraction plus the deviation from the mean. This gives (8). When all boxes are good it proves (2) by (7).

## 4. Crossing bad boxes

For (1) at arbitrarily large volume, assign cost one to an edge if both endpoints are in good boxes, zero otherwise. Let $d_*(x,y)$ be the resulting shortest-path cost. For fixed endpoints with $d=\operatorname{dist}(x,y)\ge C_4 r$ we claim
$$
 \Pr(d_*<c_4 d)\le C_5 e^{-c_5 r^3 d}.
 \tag{9}
$$
Here is a counting proof. Contract the connected zero-cost components, take a simple minimizing path in the quotient and lift it. A nontrivial contracted component contains entire bad boxes and their neighboring vertices. If it contains $k$ bad boxes, any two of its vertices can be joined in it by at most $C r k$ steps. Indeed adjacent boxes in the component can be connected by chains of bad boxes with mutual vertex distance at most two, and internal box diameters are at most $8r$. Thus there is a path of ordinary length at most $d_*+C r k_{\rm tot}$, where $k_{\rm tot}$ counts all the bad boxes in the visited components, without repetition. During passage through a component include a tree traversal to visit all its bad boxes, at another cost at most $C r k_{\rm tot}$.

A path of length $l$ meets at most $C(1+l/r)$ boxes by splitting it into pieces of length $r$. Each piece lies in a ball meeting boundedly many boxes. If $d_*<d/2$ then $k_{\rm tot}\ge c d/r$. Hence the visited boxes form a connected set of size $n\ge c d/r$ containing the initial box, with a fixed positive fraction bad. The number of rooted connected sets of size $n$ is at most $8^{2n}$ by a tree traversal on the neighbor graph. Sum over at most $2^n$ choices of bad subset and apply (7). Taking $K$ large gives (9).

## 5. Weighted resolvent and phase response

Fix $y$, let $u=(M_U+\mu I)^{-1}\delta_y v$ with $|v|=1$, and put $w_x=\exp(\alpha d_*(x,y)/\sqrt B)$. Writing $T_e=z_e\pi(U_e)$ one has
$$
 \operatorname{Re}\langle w^2 u,M_U u\rangle
 =\|D_U(wu)\|_2^2
  -\sum_{e=(i,j)}(w_i-w_j)^2\operatorname{Re}\langle u_i,T_e u_j\rangle .
$$
Only good-good edges contribute to the last sum. Its absolute value is at most $C\alpha^2 B^{-1}$ times the squared norm of $wu$ in good boxes. By (8) choose a fixed small $\alpha$ to absorb it into half the first term. The mass term is nonnegative. Use $w_y=1$ and (6) at $y$, then at $x$, to get
$$
 \|\mathcal K_U^\mu(x,y)\|
 \le C_J (a_x a_y)^{-1/2} e^{-\alpha d_*(x,y)/\sqrt B}.
$$
For $L<r$ use constant $w$ instead. For (1) use (5) with moment $2p$, Hölder and (9). The tests in (5) can use longer stems than the ones fixing the good boxes. The probability calculation never requires independence of the endpoint tests from those boxes. This proves (1).

Put phases $\theta_1,\theta_2$ on two time cuts at separation $\lfloor L/2\rfloor$. A site change of scalar phase shows that the log determinant depends only on $\theta=\theta_1+\theta_2$. Thus its ordinary second derivative equals the mixed one,
$$
 -\operatorname{tr}(\mathcal K^\mu M'_1\mathcal K^\mu M'_2).
$$
Each derivative contains at most $2L^3$ blocks of norm one joining the two sides of its cut. Both inverse entries in each term cross at least $\lfloor L/2\rfloor-1$ time steps. Apply (1) at $2p$ and sum, then integrate twice over $[-\pi,\pi]$. The first derivative at zero vanishes by conjugation for a real representation. This proves (3). For complex representations periodicity and zero mean derivative give the same conclusion with a changed constant.

## 6. Geometric consequences

For the adjoint, $I-D_U M_U^{-1}D_U^*$ is the orthogonal projection onto the tangent space perpendicular to infinitesimal gauge transformations. By (1) its entries between separated bonds have the same exponential estimate, with the distance between the nearest endpoints. This includes fields whose local color is chosen using the full sample, through the simultaneous inequality (8). If an invariant vector is present, restriction to the invariant subspace instead gives the ordinary scalar Laplacian and the estimate fails at zero mass. In particular the adjoint of the circle is entirely invariant.

The proof bounds propagation through parallel transport in a given field and then averages over the Wilson law. It leaves correlations of the law itself open. In particular neither (1) nor (3) bounds the mixed derivatives of an interacting free energy when the background measure changes. A gauge singlet can carry a signal even when the response through $M_U^{-1}$ alone is small.


## 7. The actual published blocking kernels

The bound has a useful uniform version at **every** level of the published run. It uses more of that construction than the abstract continuum axiom `Realizes`. The [published lattice](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/PublishedLattice.lean) is obtained from a [family with `Makes`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Source/Construction.lean#L38), hence from a [selected exact history](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L225). Consider its joint probability space at physical period $P=R_p$ and final cutoff $N$. Start with the fine Wilson field and generate coarser fields $V_m$ by the actual conditional kernels down to $m=0$. Each marginal is the normalized represented density by `History.Transfer` and preservation of the integral.

In the step $m+1\to m$, condition on all finer variables and on the frame and connector choices of the step. The [specific noise law](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Block.lean#L48) is a product over coarse edges,
$$
 p_e(V_e)=Z^{-1}\exp\left[-\kappa\,\beta_{m+1}^{N,p}
          \big(1-\operatorname{Re}\operatorname{Tr}(V_e Q_e^{-1})/d\big)\right].
$$
Here the predictions $Q_e$ are fixed under the conditioning and $\kappa>0$ is the fixed kernel penalty. Consequently (4) holds **conditionally**, including when conditioning also on all but the private coarse edges, with $B_m=1+\kappa\beta_{m+1}^{N,p}$. No description of the effective action as plaquette interactions is used. At $m=N$ use the original Wilson estimate with $B_N=1+\beta_N^{N,p}$. The [calendar band](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L200) and the gentle denominator schedule give
$$
 B_m\le C(1+\log D_m),\qquad L_m=P D_m,\qquad D_m\ge3^m .
$$
Indeed $\log(D_{m+1}/D_m)=o(\log D_m)$, and the finitely many early steps are fixed.

Let $F_m$ be the supremum in (3) at level $m$, with any nonnegative added mass in each term. For any fixed $a\ge0$, fixed finite $p_0\ge1$ and sufficiently large $P$,
$$
 \boxed{\quad
 \sup_N\left\|\sum_{m=0}^N D_m^a F_m\right\|_{L^{p_0}}
          \le C_{a,p_0} e^{-c_{p_0} P}.
 \quad}
 \tag{10}
$$
In fact the summands in the norm triangle inequality are bounded by $C D_m^a(PD_m)^6(1+\log D_m)^2 \exp(-cP\sqrt{D_m})$ by (3). Sum a geometric majorant using $D_m\ge3^m$. No independence between levels is used. With the finest term omitted the same inequality holds after reweighting by **any** nonnegative fine-field function with mean one, since the argument at each lower level is conditional on the finer data. In particular that function may be the squared modulus of a normalized fine state. The same calculation gives exponential suppression for $M^{-1}$ and the horizontal projection between sets separated by a fixed fraction of the period, with polynomially many entries summed.

The scalar determinants in (10) test the sensitivity of the gauge directions to a change in temporal phase. They are defined on the actual random coarse configurations. The working quantity in [the mass-gap theorem](shift-edge.md) is a ratio of two integrals with a spatial permutation in one. No identification of that ratio with these determinants follows from the blocking identities.

