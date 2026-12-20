# The next Wilson slice remembers its predecessor

[Physical target](../../../ym/lean/wightman/physical_decay.lean#L23) · [Lean probability calculation](../../../ym/lean/ym_mass_gap/slice_swap.lean) · [Earlier local Wilson calculation](../rigidity/gtg-dynamical-wilson-flow.md) · [Stress test](../status.md) · [All-order spectral counterexamples](moment-twins.md)

**Scope.** This is a counterexample to a proposed way of obtaining a common decay rate. It applies to the actual vacuum transition of a connected Wilson gauge group, including fundamental $SU(2)$. The Wilson estimate below is a paper proof for review. The continuous probability calculation that uses it has also been checked in Lean. The four-dimensional mass gap stays open.

## 1. Statement

Use the Wilson law on $L^3\times T$ with probability Haar on each link, a fixed compact matrix Lie group of positive dimension $d$ in its faithful representation, $\tau=\operatorname{ReTr}/\dim(\mathrm{rep})$ and cost $\beta(1-\tau)$ per face. Let $X,Y$ be the spatial links at times 0 and 1. Write $\mu$ for their common marginal and $P_x(dy)=p_x(y)\nu(dy)$ for the conditional law of $Y$ given $X=x$, with $\nu$ spatial product Haar. Use the continuous positive version of the densities. Define
$$
o(x,z)=\int\min(p_x,p_z)\,d\nu=1-\|P_x-P_z\|_{\rm TV}.
$$
The total variation convention is the supremum of probability differences. All three conclusions below hold for sufficiently large $\beta$, $L,T\ge\beta$, $T$ even, and also in the limit $T\to\infty$ at fixed $L,\beta$. Constants can depend on the group and representation. For some $c>0$,
$$
\begin{aligned}
\mathbb E_{x,z\sim\mu\text{ independent}}\,o(x,z)&\le e^{-cL^3/2},\\
\sup_x\int o(x,z)\,d\mu(z)&\le e^{-cL^3/4},\\
\frac12\int |f(x)-f(z)|^2 o(x,z)\,d\mu(x)d\mu(z)&\le 2 e^{-cL^3/4}
\qquad (\|f\|_{L^2(\mu)}=1).
\end{aligned}                                                    \tag{1}
$$
In the last line the probe can change with the box and cutoff and can concentrate on rare starting fields. When also centered, its squared difference divided by two is a probability weight on the two starting slices. The witness below uses only gauge-invariant spatial plaquettes. Passing to gauge orbits does not remove the obstruction. The transition density is already invariant under separate spatial gauge transformations of the two ends.

**What fails.** A common part of all one-step transition laws has mass at most the first bound. Even averaging over independently drawn vacuum starts and giving extra weight to the probe's largest differences cannot supply an order-$1/D$ overlap at $D$ links per physical unit. In fact $L=RD$ at fixed physical side $R>0$ and $\beta\sim\sigma\log D$ meet the hypotheses. A one-step contraction certified solely as $1-\delta$ from this common mass gives at most $-D\log(1-\delta)\to0$ in physical units. This is an upper bound on the rate certified by this calculation. It gives **no upper bound on the true gap**.

## 2. A decision using two actual histories

Take independent copies $(X,Y),(Z,W)$. On a slice $x$ put
$$
u_r(x)=\exp[-\beta(1-\tau(P_{12}(x,r)))],\qquad
S(x,z;y,w)=\sum_{r\in(\mathbb Z/L)^3}(u_r(x)-u_r(z))(u_r(y)-u_r(w)).
$$
The same spatial plane is used everywhere. The score is symmetric in the two times and changes sign under the swap $y\leftrightarrow w$. We prove
$$
                   \mathbb E e^{-\lambda S(X,Z;Y,W)}\le e^{-cL^3}       \tag{2}
$$
for a fixed $\lambda>0$. Thus the sign detects which two slices belong to the same history, with error at most $e^{-cL^3}$ including ties. No gauge choice enters the test. There is no independent-plaquette assumption.

Here is the analytic implication of (2). Let $h(x,z)=\int\sqrt{p_xp_z}\,d\nu$. At fixed $x,z$ put $a=p_x(y)p_z(w)$ and $b=p_x(w)p_z(y)$. Integrate
$$
 2\sqrt{ab}\le a e^{-\lambda S}+b e^{\lambda S}.
$$
The two terms on the right integrate equally by the swap. Hence $\int h^2\,d\mu d\mu\le e^{-cL^3}$. Since $0\le o\le h$, Cauchy gives the first line of (1). For the second, put $v_x=\sqrt{p_x}\otimes\sqrt{p_x}$. These vectors are unit and $\langle v_x,v_z\rangle=h(x,z)^2$. Therefore, for every $x$,
$$
 (\textstyle\int o(x,z)\,d\mu(z))^4
 \le (\textstyle\int h(x,z)^2\,d\mu(z))^2
 \le \|\textstyle\int v_z\,d\mu(z)\|^2
 = \textstyle\iint h^2\,d\mu d\mu.
$$
Now use $|f(x)-f(z)|^2/2\le |f(x)|^2+|f(z)|^2$ and symmetry. The Lean results are `SliceSwap.swap_test`, `row_sq`, `row_common`, `ceiling`, and `gain_le`. The last is stated for real continuous probes. The calculation above works for measurable complex $L^2$ probes.

## 3. Spreading the score through Euclidean time

Let $K$ be the symmetric one-step transfer kernel. Split the costs of spatial faces equally between the ends and integrate the temporal links. It is continuous and strictly positive on a compact space. The periodic law of the slices is the normalized product of these kernels. For two copies set $A=K\otimes K$, and let $H$ have kernel $A(x,z;y,w)e^{-\lambda S(x,z;y,w)}$. Both are real symmetric Hilbert–Schmidt kernels. For even $T\ge2$,
$$
 \mathbb E e^{-\lambda S_0}
 =\frac{\operatorname{Tr}(H A^{T-1})}{\operatorname{Tr}A^T}
 \le\left(\frac{\operatorname{Tr}H^T}{\operatorname{Tr}A^T}\right)^{1/T}
 =\left(\mathbb E e^{-\lambda\sum_{t=0}^{T-1} S_t}\right)^{1/T}.         \tag{3}
$$
Here $S_t$ reads adjacent times $t,t+1$ cyclically. In an eigenbasis of $A$ use scalar Hölder and $|\langle e,H e\rangle|^T\le\langle e,H^T e\rangle$ for a unit vector. Evenness takes care of either sign. No positivity of the tilted operator as a quadratic form is required.

For the vacuum limit, strict positivity of $K$ gives a simple maximal eigenvalue $\lambda_0$ with a strictly positive continuous unit eigenfunction $\psi$. Indeed taking absolute values in the extremal Rayleigh quotient is strict for a sign-changing eigenfunction, and a negative extremum of the same modulus is excluded by strict kernel positivity. The spectral expansion gives $\lambda_0^{-T+1}K^{T-1}\to\psi\otimes\psi$ in Hilbert–Schmidt norm. The two-slice density tends in $L^1$ to $\psi(x)K(x,y)\psi(y)/\lambda_0$ by Cauchy. At fixed $L,\beta$ the observable in (2) is bounded. Consequently the same (2) applies with
$$
 d\mu=\psi^2d\nu,\qquad p_x(y)=K(x,y)\psi(y)/(\lambda_0\psi(x)).
$$
The estimate for a finite periodic box already holds before this limit. Neither the finite periodic marginal nor this fixed-cutoff ground law is being identified with the selected continuum phase.

## 4. A negative exponential moment inside an open cube

Let $b$ be the greatest even integer at most $\beta^{1/32}$. Use an open cube of $b^4$ vertices, keeping just internal links and faces. Count only score terms with both spatial faces internal. First replace the curvature by the Gaussian curl on this cube. The comparison to Wilson variables is proved in section 5.

Use the Lie algebra metric $|A|^2=-\tau(A^2)$. Fix a spanning tree and let $a$ run over real edge coordinates, zero on the tree, independently in each orthonormal color. The Gaussian weight is proportional to $e^{-\|d_1 a\|^2/2}$ with $d_1$ the ordinary oriented curl. A curl-free edge array is a gradient, by commuting coordinate steps. Thus the tree removes its kernel, and $d_1 a$ has covariance the orthogonal projection $Q$ onto the open curl space, independently for each color.

**There are order $b^4$ informative pairs.** Extend $Q$ by zero on the missing faces of the periodic cube. If $Q_{\rm per}$ is the periodic curl projection, then
$$
                     \|Q-Q_{\rm per}\|_{\rm HS}^2=O(b^3).
$$
Indeed, curls of link arrays vanishing on all edges touching the boundary extend to the same curls on the periodic cube. They span a common subspace of dimension at least $4(b-1)b^3-b^4+1-O(b^3)$. This uses the open rank and discards only $O(b^3)$ coordinates. Both ranks are at most $3b^4+1$, by the gradient kernel. Taking the trace of the squared projection difference gives the estimate.

For the periodic cube, the covariance between a 12-face and its translate one step in time equals
$$
 \kappa_b=b^{-4}\sum_{p\ne0}\frac{(s_1+s_2)\cos p_4}{\sum_{j=1}^4 s_j},
 \qquad s_j=2-2\cos p_j,\qquad p_j=2\pi k_j/b.
$$
Indeed the symbol of the curl is exterior multiplication by $(e^{ip_j}-1)_j$. In a nonzero mode the projection is that map times its adjoint divided by $\sum s_j$. Pair $p_4$ with $p_4+\pi$. With $B=s_1+s_2+s_3+2\le14$, $u=\cos p_4$, the paired average is
$$
 \frac{2(s_1+s_2)u^2}{B^2-4u^2}\ge \frac{2(s_1+s_2)u^2}{14^2},
$$
taking zero for a zero numerator at a singular mode. The full average is at least $1/49$ since the mean of $s_1+s_2$ is four and that of $u^2$ is $1/2$ for $b\ge4$. For the open adjacent pairs $(i,j)$, the squared difference from this constant covariance sums to $O(b^3)$ by the projection estimate. The number of pairs is $b^4-O(b^3)$. The triangle inequality in $\ell^2$ gives, for large $b$,
$$
                        \sum_{(i,j)}Q_{ij}^2\ge b^4/(2\cdot49^2).       \tag{4}
$$

**The sign survives the color average.** Put $F(z)=e^{-|z|^2/2}$ and use two independent Gaussian curls. At an adjacent pair with single-color variances $v,w\le1$ and covariance $k$, the expected score term is twice the covariance of the two $F$'s. The two-dimensional Gaussian integral in each color gives
$$
 2\left[((1+v)(1+w)-k^2)^{-d/2}-((1+v)(1+w))^{-d/2}\right]
 \ge d\,4^{-d/2-1}k^2.
$$
With $a_0=d\,4^{-d/2-1}/(2\cdot49^2)$, the mean open Gaussian score $G$ is at least $a_0 b^4$.

**An exponential bound rather than a mean estimate.** Generate each curl by projecting independent standard normals. The function $F$ is 1-Lipschitz and takes values in $[0,1]$. Each face in each copy enters at most two terms, giving $\|\nabla G\|^2\le8b^4$. For independent standard Gaussian vectors $U,V$, Jensen first replaces the mean in $G(U)-\mathbb EG$ by $G(V)$ inside an exponential upper bound. Integrate the derivative on $U\cos\theta+V\sin\theta$ for $0\le\theta\le\pi/2$ and apply Jensen again in normalized angle. At each angle the velocity is an independent standard Gaussian. Its conditional exponential moment gives
$$
 \log\mathbb E e^{-\lambda G}\le (-\lambda a_0+\pi^2\lambda^2)b^4.
$$
Fix $\lambda=a_0/(2\pi^2)$. The right side is $-a_0^2 b^4/(4\pi^2)$.

## 5. Paying for the charts and the cuts

We detail the exponential accuracy since an error in a local mean alone would be insufficient. The open cube and cut estimates use the [local Wilson argument, section 3](../rigidity/gtg-dynamical-wilson-flow.md#3-coupling-curvature-with-an-infinite-gaussian-lattice-field).

**Open law.** Take the coordinate tree from the low corner, following axes in order. Change variables to the tree frames and the off-tree links in those frames. Haar invariance makes the nonroot frames independent probability Haar, and the internal action and score depend only on the off-tree variables. Write the latter as $\exp(a_e/\sqrt\beta)$, with $a=0$ on the tree. Closing a link by the two coordinate paths requires at most $4b$ swaps of neighboring steps. Thus its chord from identity is bounded by the sum of at most $4b$ plaquette chords. The linear version bounds each $a_e$ by the sum of at most $4b$ curl magnitudes.

Use the chart $\max_e|a_e|\le C_0 b^{7/2}$ for a sufficiently large fixed $C_0$. Outside it some plaquette chord exceeds $b^{5/2}/\sqrt\beta$ up to a group constant. Here squared chord is $1-\tau$, the normalized squared matrix distance. The omitted unnormalized open integral is at most $e^{-c_1 b^5}$. Restricting all off-tree $a_e$ to the unit ball gives a normalizer at least $e^{-C b^4\log\beta}$. In the Gaussian law the complementary chart probability is at most $C b^4 e^{-c_2 b^5}$ by the linear path formula and bounded face variances. All bounds apply to either copy.

On the chart the total absolute error replacing the face costs by $|(d_1a)_p|^2/2$ is at most $C b^4 b^{21/2}/\sqrt\beta=o(1)$ by third-order Taylor expansion. The Haar Jacobian after removing its value at zero and the fixed coordinate scaling has total logarithmic error $O(b^4 b^7/\beta)=o(1)$ by inversion symmetry. The score changes by $o(1)$ too, since $e^{-x}$ on the positive half-line is 1-Lipschitz and each face is used at most twice. These are uniform bounds on the retained chart, including the normalization comparison. The discarded term after tilting is bounded by $\exp(-c_3 b^5+C b^4\log\beta+\lambda b^4)$ up to a fixed factor. It is negligible even relative to $e^{-\lambda b^4}$. It follows that for the double open Wilson law,
$$
 \log\mathbb E_{\rm open}^{\otimes 2} e^{-\lambda S_{\rm cube}}
 \le -a_0^2 b^4/(4\pi^2)+o(b^4).                                      \tag{5}
$$

**Cost of restoring periodic interactions.** Partition the torus into disjoint complete $b$-cubes of vertices and residual strips shorter than $b$. There are $N$ complete cubes with $N b^4=V-O(V/b)$, $V=L^3T$, since all sides are at least $\beta$. Only $O(V/b)$ links, faces and score terms are outside the open calculation, including terms crossing a cut. Let the reference probability be the independent open laws and independent Haar on unused links. The density of the Wilson law relative to this reference is $e^{-S_{\rm extra}}/\mathbb E e^{-S_{\rm extra}}$ with $S_{\rm extra}\ge0$. We claim
$$
                \mathbb E e^{-S_{\rm extra}}\ge e^{-C(V/b)\log\beta}.
$$

In each cube require $|a_e|\le1$ on all off-tree links touching the boundary. In Gaussian coordinates these $O(b^3)$ entries have joint covariance bounded below by a positive constant times identity. Indeed $d_1$ has bounded operator norm by bounded incidence, so the inverse of its tree-restricted Gram matrix has this lower bound, which passes to any principal submatrix. The diagonal is at most $C b^2$ by the path formula. Bounding the determinant by the product of the diagonal entries and bounding the quadratic form on the product of unit balls gives probability at least $e^{-C b^3\log b}$. The chart tail is negligible at this scale. The uniform density comparison gives the same bound after a change of constant for the open law.

Require also that the frames of boundary vertices are within $\beta^{-1/2}$ of identity, and require this for all unused Haar links. These restrictions cost at most $C(V/b)\log\beta$ in negative log probability. Every internal link in an extra face has both endpoints on a boundary, so each extra face has bounded cost on this event. This proves the claimed lower bound. Equivalently the full density is bounded **above** by $e^{C(V/b)\log\beta}$, which also holds for two copies with twice the constant. Thus
$$
 \log\mathbb E e^{-\lambda\sum_t S_t}
 \le -\frac{a_0^2}{4\pi^2}N b^4 + o(Nb^4)
       + C(V/b)\log\beta+O(\lambda V/b)\le -cV
$$
for large $\beta$, for instance $c=a_0^2/(8\pi^2)$. The errors are uniform in the aspect ratio. Equation (3) proves (2). The explicit constant is very small and the proof is asymptotic.

## 6. The step that loses the mass information

For a real centered unit vector $f$ of the slice law, write $r_f=\mathbb E[f(X)f(Y)]$. Let $B(x,z)=\int\min(a,b)\,d\nu d\nu$ with $a,b$ as in section 2. A common attempt to control the response to a deformation uses the absolute difference of the two assignments. Precisely,
$$
 |r_f|\le 1-\frac12\int (f(x)-f(z))^2 B(x,z)\,d\mu(x)d\mu(z).
$$
Indeed $4 r_f$ is the integral of $(f(x)-f(z))(f(y)-f(w))(a-b)$ against $d\mu(x)d\mu(z)d\nu(y)d\nu(w)$. Bound twice the absolute product of differences by the sum of their squares. The two integrals agree by reversibility. Use $\int |a-b|=2(1-B)$. Projecting to just $y$ gives $B\le o$. Hence even the largest possible subtraction certified this way vanishes exponentially in $L^3$ by (1).

The small subtraction is a failure of this inequality to certify appreciable loss. It does **not** make $r_f$ close to one. The sign of the probe difference relative to the likelihood difference was discarded. Couplings tailored to the output of a particular local observable need not try to make the two entire output configurations equal.

### An exact control with a physical gap

Take $n$ independent fair signs. At a step of duration $1/D$ let each sign keep correlation $r=\exp(-m/D)$, $m>0$, independently. A product of $k$ distinct signs is an eigenfunction of eigenvalue $r^k$. These products are an orthonormal basis by independence and dimension, so the common physical rate on the centered space is exactly $m$, for every $n,D$. Nevertheless for two independent inputs the mean row affinity is
$$
                    \left(\frac{1+\sqrt{1-r^2}}2\right)^n .
$$
Each equal input bit contributes one and each unequal bit contributes $\sqrt{1-r^2}$. This also bounds the mean overlap. With $n=(RD)^3$ it goes to zero exponentially in $n$. Even at a **fixed positive physical time** one can replace $r$ by $e^{-mt}$ and get the same collapse. This example separates distinguishability from a gap. It has no Yang–Mills dynamics.

## 7. Both effects in the same connected Wilson vacuum

Here is a second, independent paper argument. It addresses the converse in the actual lattice model. For fundamental $SU(2)$, all sufficiently small **fixed** $\beta>0$, all sufficiently large $L$, and the infinite-time vacuum transition $P$ on the spatial torus, we have both
$$
 \|P^n f\|_2\le \rho^n\|f\|_2\quad (\mu f=0),\qquad
 \mathbb E_{x,z\sim\mu}\int\min(p_x^{(n)},p_z^{(n)})\,d\nu
      \le \exp[-k^{2n}L^3/(2C)]                                   \tag{6}
$$
where $x,z$ are independent, $\rho=18(e^{4\beta}-1)<1$, $k=\beta^4/2048$ and $C=96/(1-\rho)^2$. Here $p^{(n)}$ denotes the density after $n\ge1$ steps. The overlap goes to zero at every fixed step count even while the actual centered contraction is uniform in $L$. This is a fixed-spacing result. In Wilson conventions small inverse coupling $\beta$ is the strong-coupling regime. The first inequality does not extend to $\beta\sim\sigma\log D$ by this proof.

### A direct comparison and its concentration bound

Use the graph of oriented positive links, adjacent when they occur in a common face. At most 18 neighbors affect a link. With sides large enough each neighbor changes only one common face. Changing it changes the conditional log weight of the link by at most $2\beta$ before normalization. The normalized density ratio is at most $e^{4\beta}$. Write $M$ for the symmetric adjacency matrix times $e^{4\beta}-1$ and $R=\sum_{j\ge0}M^j$. The row and column sums of $M$ are bounded by $\rho$.

For clarity, compare two conditional laws by updating one free link uniformly at random in both, using a maximal coupling and starting in the two required marginals. Each marginal stays fixed. The new disagreement probability at link $i$ is at most $\sum_j M_{ij}d_j$, where $d_j$ are the old probabilities of disagreement, by changing neighbors successively. On fixed or changed boundary sites allow disagreement one. Averaging this update relation for $N$ steps and taking a convergent subsequence of the finite vector of Cesàro means gives $d_i\le\sum_j M_{ij}d_j$ on the unchanged sites, with the update endpoint errors vanishing as $N\to\infty$. Consequently for a boundary set $J$ the mean disagreement vector is bounded by $R\mathbf 1_J$. Differences of observable expectations are bounded by the sum of these probabilities times coordinate oscillations. This proof allows a changed specification on $J$, including deletion of faces touching only the boundary region.

Two slices separated by $n$ on a time circle of length $T\ge2n$ have link graph distance at least $n$, since one graph step changes the base time by at most one. For a bounded real slice function, changing the entire initial slice thus changes its conditional mean at the later time by at most $2\|f\|_\infty 3L^3\rho^n/(1-\rho)$. Take $T\to\infty$ at fixed $L,n$, then apply the covariance bound to a nonconstant transfer eigenfunction. Each eigenfunction with nonzero eigenvalue is continuous by the continuous kernel and positive ground eigenfunction. Taking $n$th roots eliminates the fixed $L$ prefactor. Compact self-adjointness gives the first half of (6).

For a bounded function $G$ of one or two independent histories with coordinate oscillations $a_i$, expose links in any order. Given the earlier links, changing the next revealed link $i$ changes the conditional mean by at most $(R^\top a)_i$ by the same comparison, using the block diagonal matrix for two copies. The conditional centered martingale increment with range length $b_i$ has log moment at most $s^2b_i^2/8$. Indeed its log moment vanishes to first order at zero, and its second derivative is a tilted variance at most $b_i^2/4$. Iterate and use $\|R\|_{2\to2}\le1/(1-\rho)$ to obtain
$$
 \log\mathbb E e^{s(G-\mathbb EG)}
   \le \frac{s^2}{8(1-\rho)^2}\sum_i a_i^2.                          \tag{7}
$$
All bounds first hold for periodic histories and pass to fixed finite time windows in the vacuum.

### The adjacent face covariance is positive uniformly in volume

Use $A,B$ for the normalized traces of parallel 12-plaquettes one time step apart at the same spatial site. Then
$$
                 \operatorname{Cov}(A,B)=\beta^4/1024+O(\beta^5).      \tag{8}
$$
To justify the uniform remainder, keep only the finite link neighborhood within graph distance six of both supports taken together and the faces wholly inside it. The specification is unchanged within distance five. The comparison above then changes each of $\mathbb EA,\mathbb EB,\mathbb E AB$ by $O(\rho^6)$, since paths to the changed region have length at least six. For sides larger than the fixed neighborhood this truncated model is identical in every box. Its Taylor expansion at zero has a uniform remainder.

Expand the normalized expectations in this finite model using $e^{\beta\sum\tau_p}$, with constant factors canceled. Through order four the numerator of $\mathbb E AB$ contains at most six face occurrences including $A,B$. Haar invariance under minus identity on each individual link requires the faces occurring an odd number of times to form a mod-two cycle. Any nonempty such cycle here has at least six faces. In fact each of the four edges of one face needs a different neighboring face, and the total is even. For the latter point, project the cycle onto each coordinate plane modulo two. Its image is a finite two-cycle on the infinite square grid, hence zero, so each orientation has even size.

When the odd set is empty there are at most three distinct faces. Their traces are independent under product Haar, since each has a private link shared with neither other face. These terms agree with the auxiliary model of independent Haar plaquettes and cancel in the covariance through order four, including normalization and the two means. A nonempty cycle can occur only in the numerator with both marked faces and four new distinct faces. The four must each touch both marked faces, so they are exactly the walls of the unit cube. Their permutations cancel the Taylor factorial. Orient the six faces coherently, possible because $SU(2)$ has real trace. Integrating a matrix entry and its conjugate on each edge gives $1/2$ and the endpoint index identifications. There is one free index per vertex. The resulting factor is $2^{8-12-6}=1/1024$. The finite check below also evaluates the Haar integral without using this contraction formula.

### From the adjacent pair to every fixed number of steps

The vacuum transition is positive semidefinite. Before temporal gauge averaging, a single link kernel is proportional to $e^{\beta\langle u,v\rangle}$ on unit quaternions, positive by the tensor power series. The product commutes with the common vertex gauge action. Integrating the relative gauges composes it with the invariant orthogonal projection. Sandwiching with spatial weights and conjugating with the ground eigenfunction preserves positivity.

Put $f=A-\mu A$, $v=\mu f^2\le1$. By (8) we can choose $\beta$ sufficiently small that $\langle f,P f\rangle\ge k>0$ uniformly in $L$. The spectral theorem and Jensen give $\langle f,P^n f\rangle\ge v(k/v)^n\ge k^n$. Now score two times separated by $n$ using **raw normalized traces** in place of $u_r$. The score has mean at least $2k^n L^3$. At most $12L^3$ links enter and each coordinate oscillation is at most 8, since a link affects at most two terms. By (7), with $s=-k^n/C$,
$$
                       \mathbb E e^{sS}\le e^{-k^{2n}L^3/C}.
$$
Applying section 2 proves the second half of (6). In particular even the difference-weighted test in (1) can become ineffective in a genuine gapped Wilson transfer system.

## 8. What survives falsification

* The weak-coupling result applies to adjacent microscopic times on the Wilson trajectory. It does not estimate the overlap after a fixed positive **physical** time on that trajectory.
* The [thermal counterexample](../holonomy.md#two-ways-of-mistaking-a-vacuum-effect-for-mass) involves an extra discrete factor. No such factor was used here. The shifted seam compares a translated copy at half a period. Neither this seam nor the [stress drop](../status.md#one-physical-measurement) is an exchange of the immediate successors of two independent starts.
* A counterexample to [the actual existential target](../../../ym/lean/wightman/physical_decay_obstruction.lean#L10), assuming existence, would require one simple group with positive spectral weight in every open strip $0<E<m$ on **every** realizing run and refinement. The overlap calculation supplies no such spectral weight. It also supplies no lower bound excluding it.

### Verification

Run the following from the repository root with its pinned Lean toolchain and dependencies built.

```sh
lake env lean --root=ym/lean -DwarningAsError=true ym/lean/ym_mass_gap/slice_swap.lean
OPENBLAS_NUM_THREADS=1 uv run python -B ym/experiments/slice_swap.py
CHECK_SHIFT=falsify sh checks/openai_continuum.sh
```

The five probability results listed in section 2 were checked with only `propext`, `Classical.choice`, and `Quot.sound`. Sections 3–7 are mathematical arguments on paper. In particular the Wilson exponential moment is **not** an axiom added to the physical target.

The [finite checks](../../../ym/experiments/slice_swap.py) find exactly one mod-two completion through degree four and give the cube integral $1/1024$ by a second exact method. A spanning tree leaves five Haar quaternions, each used twice, so their second moments are integrated exactly by four equally weighted orthogonal basis units. The additional Fourier, open cube and independent sign checks use double precision. They do not prove any asymptotic estimate.
