# What a slow Wilson state must remember after deleting spatial links

[Quantum rigidity](entropy.md) · [Conditional strands](../quantum/slab-interior.md) · [Lean modules](../../ym/lean/ym_mass_gap/strand.lean)

## 1. Statement and scope

Take the four-dimensional isotropic fundamental SU(2) Wilson theory on a finite even spatial torus of side $L\ge6$, in infinite Euclidean time at inverse coupling $b$. Use unit quaternions, half trace, temporal gauge and the normalized positive ground-state transfer $T$. A real gauge-invariant slice function $f$ need only be square integrable in the vacuum marginal. Denote the slice at time $j$ by $X_j$ and write $f_j=f(X_j)$.

Select a set $I$ of $M$ spatial links such that each spatial plaquette contains at most one. For example, take $x$-links with $y,z$ even, $y$-links with $x$ even and $z$ odd, and $z$-links with $x,y$ odd. This [packing](../quantum/slab-interior.md#2-a-spatial-packing-that-hits-every-plaquette) selects one quarter of all spatial links and hits **every spatial plaquette exactly once**. Use the same selection at all times. Let $S_r$ consist of the remaining spatial links at times $-r,\ldots,r$ in the common temporal frame. Set $\Pi_r f=\mathbb E[f_0\mid S_r]$. The conditional expectation of an invariant function admits an invariant version by gauge averaging.

**Paper result.** For sufficiently large $b$ and $r\ge C\log b$, the following estimate holds with absolute constants, using the Wilson spatial reflection comparison in §5.
$$
 \boxed{\quad\|f_0-\Pi_r f\|_2^2
 \le 6\langle f,(I-T^r)f\rangle +
 C M e^{-cr}\|f\|_2^2.\quad} \tag{1}
$$
In particular on the whole band $T\ge1-\epsilon$ the relative squared error is at most $6r\epsilon+CM e^{-cr}$. The comparison includes arbitrary superpositions and requires no bound on $\|f\|_\infty$. The constant in the exponential is independent of the bare coupling. It concerns a **conditional** channel. The ordinary transfer can still be slow.

For example, at spacing $a$ with $M$ and $b$ at most polynomial in $1/a$, $b\to\infty$, choose $r=A\log(1/a)$ rounded up with $A$ sufficiently large. Every normalized state with bounded physical transfer energy has squared error $O(a\log(1/a))$. The time thickness $2ar$ goes to zero. A state whose energy tends to zero obeys the corresponding little-oh bound. The surviving data can include large closed loops in the remaining graph and all temporal correlations in that short window. This does not construct a limit or imply a mass gap.

## 2. A pinned interval in an aligned field

Condition on the spectators and the two boundary slices. The selected columns are independent because no spatial face contains two selected links. Each is a chain on $S^3$ with bond weight $\exp(b q_i\cdot q_{i+1})$ and site weight $\exp(b H_i\cdot q_i)$. Here $H_i$ is the sum of the four spatial staples, oriented to agree with the selected link. This disintegration follows by multiplying Wilson factors on the interval. The ground-state factors at the two ends disappear from the conditional density.

Consider $n\ge2$ interior sites with pins at $0,n+1$. Call the interval good when
$$
 |H_i|\ge3.99,\qquad |u_i-u_{i+1}|\le1/25,\qquad u_i=H_i/|H_i|
$$
for all interior sites and successive interior pairs. The test only uses spectators. If it fails there is a face with $B_p=1-\operatorname{Re}U_p\ge d=1/320000$ among the $4n$ spatial faces touching these sites and the $n-1$ selected temporal bonds between them. Indeed if all chords are less than $1/400$, then $|H_i/4-q_i|<1/400$, so $|u_i-q_i|<2/400$ and successive $u_i$ differ by less than $5/400$. A witness can depend on the deleted variables.

At site $i$ the field divided by $b$ is $F=H_i+q_{i-1}+q_{i+1}$. Even with arbitrary pins, $|F|\ge1.99$ and $v=F/|F|$ has $v\cdot u_i>17/20$ by the tangent cone to the radius-two ball about $H_i$. Hence
$$
 \Pr(q_i\cdot u_i<3/4)\le \eta=C_0 e^{-c_0 b}.
$$
Indeed failure implies $|q_i-v|>1/10$. Compare the integrand outside this ball with its integral on the ball of radius $1/20$ about $v$. This is uniform in both neighbors.

Here is the quantitative one-site comparison. For density proportional to $e^{kv\cdot q}$ let $U=1-v\cdot q$. Haar measure gives the tilted density proportional to $e^{-ku}\sqrt{u(2-u)}$ on $(0,2)$. Integration of the derivative of $u^{j+3/2}(2-u)^{1/2}e^{-ku}$ gives
$$
 k\mathbb E U^{j+1}\le(j+3/2)\mathbb E U^j\quad(j=0,1).
$$
For any function $h$ of chord Lipschitz constant one, the radial derivative of its mean is a covariance with $v\cdot q$. Its square is bounded by $2\mathbb E U\,\mathbb E U^2\le45/(4k^3)$, using $h(v)$ as comparison constant. This derivative has magnitude at most $1/(5k)$ for $k\ge300$. Changing the unit axis at speed $s$ costs at most $s$ in the mean by rigidly rotating the sample in the plane of motion.

If one specified interior neighbor is in its usual cap in both configurations, interpolate both neighbors linearly in the ambient unit ball. The projection of the field along $u_i$ stays at least $3.99+3/4-1/25-1\ge18/5$. With $k=b|F|$, integrating the preceding bounds costs at most $(6/5)/(18/5)=1/3$ times the sum of the two neighboring chord changes. This bounds the minimum expected chord of a coupling by the Lipschitz dual formula. One can use finite nets here. On a finite net, linear programming duality gives potentials $a_i+b_j\le d_{ij}$. Replacing $a_i$ by $\min_j(d_{ij}-b_j)$ and $b_j$ by $-a_j$ improves the objective and gives a single Lipschitz test. Projection to a net and lifting by the conditional laws on its cells cost at most twice the mesh in each comparison.

Compare chains with the same left pin and arbitrary right pins. Minimize the sum of expected interior chord distances over couplings of the two chains, which is possible by compactness. Write $d_i$ for the individual expectations. At each site replace the coupled pair by an optimal coupling of its two one-site conditionals given the other coordinates. Both chain marginals are preserved, so the cost cannot decrease. Approximate replacements suffice. On finite nets one can choose transportation plans measurably by choosing the first minimizing feasible basic solution in a fixed finite list, then lifting. For each site choose one interior neighbor, possible since $n\ge2$. The probability that it is outside its cap in either copy is at most $2\eta$. On that event the chord is at most two. Thus
$$
 d_0=0,\qquad d_{n+1}\le2,\qquad
 3d_i\le d_{i-1}+d_{i+1}+12\eta.
$$
Induction gives $d_i\le d_{i+1}/2+12\eta$, whence $d_1\le2^{1-n}+24\eta$.

Let $K$ denote the interval kernel with endpoint fields stripped. Differentiating $\log K(x,y)-\log K(x,y')$ in the left pin gives the tangential projection of $b$ times the difference of the first-site means. A great-circle path of length at most $\pi$ therefore bounds every absolute log cross ratio by $\pi b(2^{1-n}+24\eta)$.

## 3. Compose the signed difference

For a positive kernel let $R(K)$ be the supremum of
$$
 \frac{|A-B|}{A+B},\qquad A=K(x,y)K(x',y'),\quad B=K(x,y')K(x',y).
$$
It is at most one and at most half the absolute log diameter. In composing two kernels, symmetrize the two intermediate variables. The numerator before the absolute value becomes the integral of $(A-B)(C-D)/2$, and the denominator the integral of $(A+B)(C+D)/2$ for the corresponding second pair $C,D$. Consequently
$$
 R(KH)\le R(K)R(H).
$$
Intermediate site weights enter the integrating measure. Endpoint weights have no effect. This is a cancellation between two histories with interchanged ends. Applying absolute values to the two histories separately would lose the product.

Take $n=\lceil 8\log_2 b\rceil$. On a good interval $R\le g=2^{-n/2}$ for sufficiently large $b$. For $r\ge2(n+1)$ fit $k=\lfloor r/(n+1)\rfloor$ intervals of $n+1$ bonds on each side of zero. They may share pins. For each column $e$ and side $\pm$ define
$$
 D_{ej}=\mathbf1_{\{\text{interval }j\text{ fails}\}},\qquad
 W_\pm=\min\left(1,2\sum_{e\in I}\prod_{j=1}^k\min(1,g+D_{ej})\right).
$$
Both $W$'s are spectator functions on their respective sides.

At fixed spectators the law of the selected middle links given both endpoint slices varies with the pins. Each law dominates $1-W_+-W_-$ times their conditional mixture. To see this for one column and one side, a cross bound $p$ implies that any normalized row dominates $(1-p)/(1+p)\ge1-2p$ times any other row, by integrating the other column variable. The opposite-side kernel can be absorbed as a common weight. Change sides one at a time and take products over columns. Use $\prod(1-t_i)\ge1-\sum t_i$ for $0\le t_i\le1$ and clip negative lower bounds at zero. Finally average over the comparison pins. No independence of the two endpoint slices is used.

## 4. A window with two arbitrary boundary amplitudes

Write $V=\mathbb E\operatorname{Var}(f_0\mid S_r)$ and $D=\mathbb E(f_0-f_r)^2=2\langle f,(I-T^r)f\rangle$. At fixed spectators and pins apply the domination from §3 to $(f_0-f_r)^2$, where $f_r$ is then a constant. Under the mixture this second moment is at least the conditional variance. After clipping and integrating, the variance lost to the two weights is at most their contribution to the conditional second moment. Therefore
$$
 V\le D+\mathbb E[(W_++W_-)f_0^2].
$$
The pointwise inequality
$$
 W_\pm f_0^2\le(f_0-f_{\pm r})^2+2W_\pm|f_0f_{\pm r}|
$$
follows by expanding the square. In particular
$$
 V\le3D+2\sum_\pm\mathbb E[W_\pm |f_0 f_{\pm r}|]. \tag{2}
$$
This step allows each exceptional event to be tested **between two amplitudes**. Small vacuum probability alone would fail for a state concentrated on those events. Stationarity gives the same squared time loss on either side. The argument works first for bounded tests and passes to $L^2$ by contraction and Cauchy–Schwarz.

## 5. Paying for the defects in the Wilson measure

Here are details of the spatial reflection input. Keep the Wilson factor $e^{-bB_p}$, so that each original factor is at most one. For a fixed spatial location and orientation, multiply the weight by $e^{b B_p/2}$ at every time. On a time circle of even length $N$, the [spatial chessboard comparison](../quantum/plaquettes.md#1-upper-bound-for-the-full-spacetime-covariance) bounds the ratio of this partition integral to the unmarked one by
$$
 \left(\frac{Z_{\rm all}}{Z}\right)^{1/L^3}\le \exp(C N(1+\log b)). \tag{3}
$$
Here $Z_{\rm all}$ has that orientation halved everywhere. Its integrand is at most one. In $Z$ restrict every link to a chord ball of radius $b^{-1/2}$ about identity. Haar mass is at least $c b^{-3/2}$ per link and each face then costs at most eight in the exponent. The rough logarithmic estimate suffices.

For clarity, reflect **only in space**. A time column of marks is a single label. In an axis of the face use site cuts and condition on tangential links on the two cut planes. The two halves are then joined by an ordinary inner product. In a spatial axis perpendicular to the face use link cuts. No marked face crosses such a cut. The seam kernel before the crossing links are integrated is the product of dot exponentials up to a change of gauge on one side. This product is positive semidefinite by its tensor series. Integration averages the common boundary gauge action, an orthogonal projection commuting with the kernel. The two seams therefore give reflection Cauchy–Schwarz. This works also for a temporal face, with one spatial axis along the face. In each axis divide the array integral by the product of the $L$-th roots of the fully repeated layer integrals. A maximizing array of this finite set of labels remains maximizing after either reflection. A run of identical layers doubles by reflection until it covers a half, then repeating that half gives a constant array of normalized value one. Iterate the axes. This gives (3) for the indicated even spatial periods.

To convert (3) into an operator bound use the physical transfer with its vacuum eigenvalue divided out. A temporal mark gives one modified step $T_p$ with that bond coefficient halved. This is a positive self-adjoint operator by the same tensor series and gauge projection. A spatial mark gives the positive operator $T^{1/2}M_pT^{1/2}$ with $M_p$ multiplication by $e^{b B_p/2}$. The normalized periodic traces of their $N$-th powers relative to $\operatorname{Tr}T^N$ are precisely the ratios in (3), by reinstating the temporal links and cycling factors in the trace. All kernels at this fixed cutoff are continuous on a compact space and the half steps in the spatial expression can equivalently be moved to form $M_p^{1/2}T M_p^{1/2}$. Taking $N$-th roots and sending $N$ to infinity bounds each marked norm by $A_b=\exp(C(1+\log b))$. Conjugation by the positive ground state gives the same bounds in the stationary representation.

For a fixed column and a subset $J$ of the intervals on one side, choose one witness per failure. Each witness costs at most $e^{-bd/2}e^{bB_p/2}$ on the event. There are fewer than $5n$ choices per interval. Spatial witnesses are at interior times with room for a half step on each side. Temporal witnesses are internal bonds. Distinct intervals leave a common pin between their interiors. Thus all marks can be bounded by the above norms in chronological order with contractive steps left over. In particular
$$
 \mathbb E\left[|f_0 f_r|\prod_{j\in J} D_{ej}\right]
 \le p^{|J|}\|f\|_2^2,\qquad p=5n A_b e^{-bd/2}.
$$
The endpoints $|f|$ are gauge invariant, and the witness weights are gauge invariant even when a witness contains a deleted link. This comparison uses positivity of the original path measure to majorize the events and the operator norm only after the replacement. Expanding $\prod_j(g+D_{ej})$ now gives
$$
 \mathbb E[W_+ |f_0 f_r|]\le2M(g+p)^k\|f\|_2^2 .
$$
The other side obeys the same bound. For sufficiently large $b$, $p\le g$, $g+p\le2^{-n/3}$ and $nk\ge r/3$ for $r\ge2(n+1)$ and $n\ge2$. Equation (2) proves (1), for example with $8M 2^{-r/9}$ as the last coefficient. The elementary constants make the threshold on $b$ large. This is an asymptotic estimate.

## 6. Which part can carry a physical mass?

There is an exact signed consequence. Warm up a centered state, or take an arbitrary normalized low-band vector. Denote by $P$ the orthogonal projection onto functions of the spectators in the window, in the path Hilbert space. For any two slice states $f,h$,
$$
 \langle f_0,h_0\rangle-\langle Pf_0,Ph_0\rangle
 =\langle (1-P)f_0,(1-P)h_0\rangle.
$$
Thus the Gram error on a band is positive semidefinite and bounded in operator norm by (1). For separated times use the corresponding translated windows. Cauchy–Schwarz bounds the change in a mixed correlation of unit states by the sum of the two error norms. The projections preserve constants and centering. The conditional part can be removed at vanishing physical thickness without changing limiting separated correlations of normalized low-band states.

For an exact transfer eigenfunction of eigenvalue $\lambda$, take a window of width $r$ on each side and a lag $s\ge r$. By the Markov property
$$
 \langle (1-P)f_0,f_s\rangle
 =\lambda^{s-r}\langle(1-P)f_0,f_r\rangle.
$$
At $r$, the last pairing differs from $V$ by at most $\sqrt{VD}$. Consequently the error from replacing **both** insertions by their spectator projections at lag $s\ge r$ is at most $3V+2\sqrt{VD}$ by time reversal and Cauchy–Schwarz. This is of order $r(1-\lambda)+M e^{-cr}$, uniform in lag. The gain over the square-root error matters for comparing transfer differences. At lag of order $r$ the error can still be as large as the signal.

There is also a direct thermal consequence at finite spatial volume. On any finite-dimensional band of slice states the projected Gram matrix is within (1) of the identity in operator norm. When the bound is less than one this gives an injective map of the entire band into the spectator window space. Even the number of near-vacuum states can in principle be carried there. Successive deletions would change the action. In particular each integrated column generates the logarithm of a chain partition function of the remaining staples. The proof of (1) uses the linear conditional field of the original Wilson action and does not justify applying the same estimate to this new interaction. A mass bound requires controlling the **remaining collective response**. This argument excludes a slow state whose information is lost on deleting this packing.

## 7. One thermal action for both periods

The same cancellation gives a separate **paper bound on the actual finite-volume partition functions**. Use an even time period $N>2r+1$, even spatial side $L\ge6$ and the same packing. Keep all temporal links in the spectators, including the holonomy around the periodic direction. The selected columns are conditionally independent circles. On any proper interval use temporal transport to write the bond deficit as $B_j=1-q_j\cdot q_{j+1}$. On the circle one must include the final transport. All tests below are independent of frame.

Fix a column and the spectators. Multiply its temporal couplings by $t\in[0,1]$ while keeping the four spatial faces per site at full strength. Let $Z_e(t)$ be the resulting one-column integral including all its constant factors. At zero this is the product of the one-site integrals of $\exp[b(H_i\cdot q_i-4)]$. At one the exact identity is
$$
 \log Z_e(1)=\log Z_e(0)-b\sum_j\int_0^1\mathbb E_t[B_j]\,dt .
$$
For each bond take the interval from $j-r$ to $j+1+r$. Define $U_{j,t}$ as the **maximum** conditional expectation of $B_j$ over the two boundary pins, using only this interval. Substitute $U_{j,t}$ for the circle mean in the formula to obtain $\log \widehat Z_e$. All integrals are of strictly positive continuous weights on compact spaces. The maximum exists and varies continuously with the local parameters. Enlarging the interval can only decrease this maximum, by conditioning on the former pins.

Unlike a rule that uses a preferred temporal seam, this prescription applies identically at every bond of either period. The log weight consists of local terms of temporal range $2r+1$ bonds and fixed spatial range, and is gauge invariant. It uses no global endpoint optimization. The sign of the derivative ensures $\widehat Z_e\le Z_e(1)$ for **every** spectator history.

The proof of §§2–3 works simultaneously for the interpolating couplings. Replace each neighboring contribution to $F$ by $tq$, whose norm is at most one. A usual neighbor contributes at least zero along the axis even at $t=0$. For the $18/5$ estimate keep the common factor on **both** neighbors, giving $3.99+t(3/4-1/25-1)\ge18/5$. The field derivative costs at most its former value. The spectator test and the witness list are unchanged.

Let $P_{ej}^\pm$ be the products of the clipped factors $\min(1,g+D)$ on the left and right $r$-bond intervals adjoining bond $j$. For any two pin choices, the law of the pair at the central bond under the first dominates $1-2P_{ej}^--2P_{ej}^+$ times its law under the second. This uses the row argument of §3 with the two central spins treated jointly. The same holds for the mixture over the circle pins. Since $0\le B_j\le2$, it follows that
$$
 0\le \log Z_e(1)-\log\widehat Z_e
 \le 4b\sum_j(P_{ej}^-+P_{ej}^+). \tag{4}
$$
In particular the exceptional histories are charged only under the original Wilson measure. There is no assumption on defects after the interpolation has changed their law.

Write $Z,\widehat Z$ for the full integrals including the unchanged spectator factors. The log of the ratio of exact to approximate spectator densities before normalization is a nonnegative function $E$ bounded by the sum of (4). Since $\widehat Z/Z=\mathbb E_{\rm Wilson} e^{-E}$, convexity gives $\log Z-\log\widehat Z\le\mathbb E_{\rm Wilson} E$.

For a fixed column and collar take any $m$ failed subintervals. Choose one witness per failure. These witnesses are distinct. At least $m/6$ share one orientation. Disseminate those marks by the [four-axis version](../quantum/plaquettes.md#1-upper-bound-for-the-full-spacetime-covariance) of §5, now using individual plaquette centers on the even rectangular torus. The same small-ball bound gives $A_b$ per mark. Summing the witness choices bounds the probability by $p_*^m$ where $p_*=5n(A_b e^{-bd/2})^{1/6}$ at sufficiently large $b$. There is no extra orientation factor, since the most frequent orientation can be chosen deterministically for each list. Again $p_*\le g$ eventually. The mixed expansion therefore gives
$$
 \boxed{\quad 0\le\log Z(L,N)-\log\widehat Z(L,N)
 \le 8bMN(g+p_*)^k\le E_N:=8bMN\,2^{-r/9}.\quad} \tag{5}
$$
The normalized spectator laws differ in total variation by at most $1-\widehat Z/Z\le E_N$, by pointwise domination before normalization.

For the [thermal test](thermal.md) let $D_N=2\log Z(L,N)-\log Z(L,2N)$ with the spatial size fixed, and use the same $b,r$ for both approximate integrals. Then
$$
 \widehat D_N-E_{2N}\le D_N\le\widehat D_N+2E_N .
$$
If $L=3N$ and $b\to\infty$ grows at most polynomially in $N$, any prescribed inverse power error follows by choosing $r=A\log N$ with sufficiently large fixed $A$. The proof uses no continuum identification. No reflection positivity of the approximate action is needed to transfer a bound back to the original Wilson integrals. The magnitude of $\widehat D_N$ remains uncontrolled. In particular removing all original spatial plaquettes from the spectator action leaves interactions involving differences of the four staples and their histories.

[Finite-spin checks](../../ym/experiments/strand.py) compare the integral of the exact derivative, the pinned maximum rule, and the directly multiplied trace on periodic chains with a nontrivial seam rotation. Run `uv run python ym/experiments/strand.py`. The [18 cases](../../ym/data/strand.txt) use eight spin directions and three field patterns. They check the signs and the cost of the local replacement. They do not sample the four-dimensional Wilson measure.

## 8. Verification boundary

Run `./verify.sh ym-strand`. The [35 audited roots](../../ym/lean/ym_mass_gap/strand/audit.lean) include the [pin geometry and distance recurrence](../../ym/lean/ym_mass_gap/strand/collar.lean), [signed composition under integration and row domination](../../ym/lean/ym_mass_gap/strand/cross.lean), [mixed defect expansion](../../ym/lean/ym_mass_gap/strand/defects.lean), [exceptional-event and band comparisons](../../ym/lean/ym_mass_gap/strand/band.lean), [thermal oscillation, partition and doubling bounds](../../ym/lean/ym_mass_gap/strand/thermal.lean), [radial arithmetic and the vanishing-error limit](../../ym/lean/ym_mass_gap/strand.lean). The additional [column cost calculation](strand-cost.md) identifies the steps for the signed response. The disintegration, tilted sphere moments, coupling construction, reflection argument, transfer interpretation, and assembly into (1) are paper derivations. The Lean theorem about a band takes the intermediate comparisons as hypotheses. No continuum theory, uniform physical mass, or priority claim follows from the kernel audit.
