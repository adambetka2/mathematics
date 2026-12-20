# Uniform local correction at weak coupling for a restricted source space

[Three-slice currents](currents.md) · [Pressure comparison](polarization.md) · [Lean transfer estimates](../../quantum/lean/gromov/quantum/susceptibility.lean) · [Stress tests](../../quantum/experiments/currents.py)

**Lean coverage.** [Spatial plaquettes](../../quantum/lean/gromov/quantum/plaquettes.lean) proves the opposite-link exclusion for periodic spatial sides of length at least three, the block counts and constants in §2, the coupling selection from the curvature budget, the current estimates, and the finite-window passage to (1) and (2). Run `./verify.sh plaquettes`. [Pressure selection](../../quantum/lean/gromov/quantum/plaquette_pressure.lean) derives the curvature budget from convexity, monotonicity and the logarithmic estimate (6). Its `correction` theorem uses these assumptions and the two covariance comparisons. Run `./verify.sh plaquette-pressure`. [Dissemination](../../quantum/lean/gromov/quantum/chessboard.lean) proves the cyclic copy argument. The Wilson reflection estimates, derivation of (6), conditional quaternion integration and differential identities giving the local gradient and divergence estimates still require proofs.

**Paper argument for review.** On the four-dimensional isotropic $SU(2)$ Wilson lattice, consider **all finite real linear combinations of centered elementary spatial plaquettes on a single time slice**. The spatial support and coefficients can change with the cutoff. The following result supplies corrections in this space along selected sequences of arbitrarily weak coupling. It also shows why the result alone cannot solve the mass gap problem.

Take half trace, Haar probability and action $\beta\sum_{x,d}F_d(x)$ where $d$ runs over six unoriented coordinate planes and $F_d(x)=1-\operatorname{Re}U_{x,d}$. Write $p(\beta)$ for log partition function per site in the thermodynamic limit. At each fixed $\beta$ take a local subsequential limit of periodic dyadic hypercubes. The bounds below hold for **every** such limit. No common limit or uniqueness as $\beta$ changes is assumed.

For every $B\ge2$ and $0<\delta\le1$ there is a set of couplings of measure at least $\delta B/2$ in $[B,(1+\delta)B]$ at which, simultaneously for the above sources $f$,
$$
\boxed{\quad\sum_{k\ge0}\langle f,T^k f\rangle
             \le (K/\delta)\|f\|^2.\quad} \tag{1}
$$
Here $T$ is the physical one-step OS transfer, and $K$ is an absolute constant. In particular for $b\ge1$ use the **unchanged local label** $y=f$ as an approximate solution of $(I-T^b)y=f$. The relative cost is one and
$$
\|f-(I-T^b)y\|^2=\|T^b f\|^2\le\frac{K}{\delta(2b+1)}\,\|f\|^2. \tag{2}
$$
This is uniform in the size and shape of the spatial sum. The exact elementary estimate uses monotonicity of the first $2b+1$ moments. The [Lean development](../../quantum/lean/gromov/quantum/susceptibility.lean) also gives the stronger factor $(M-1)/(M-1+2b)$ for an integrated bound $M\ge1$. It checks the implications once the moment bound and transfer are supplied. The Wilson measure estimates are on paper.

For $b=\lfloor\tau/a\rfloor$ at fixed $\tau>0$ the residual tends to zero if $a=o(\delta)$. The same statement forces **all these sources with bounded equal-time norm to lose their positive-time signal**. A state formed from a time-smeared word, or by normalizing **after** propagation for a positive time, is a different test. No bound here controls the ratio of two positive-time norms for such a state. In particular (1) is compatible with a massless infrared sector.

## 1. Upper bound for the full spacetime covariance

We first show that for almost every $\beta>0$ and all finitely supported real coefficients,
$$
 \operatorname{Var}\Big(\sum_{x,d} c_{xd} F_d(x)\Big)
 \le p''(\beta)\sum_{x,d} c_{xd}^2. \tag{3}
$$
The second derivative here is the ordinary almost-everywhere second-order expansion of the convex scalar pressure. There is no interchange of its derivatives with a finite-volume limit.

Fix one orientation $d$ and take $c_x$ supported on finitely many plaquettes of that orientation. On a large dyadic torus of volume $V$, tile the lattice of **plaquette centers** by individual centers. A cut halfway between successive center layers is through sites in the two directions of $d$ and through links in the other two. Thus no marked plaquette is split. Reflection preserves the energy upon reversing the orientation. With $p_V$ the finite-volume pressure as a function of six couplings, the coordinate chessboard inequality gives
$$
 \log \mathbb E_{\beta,V}\exp\left(t\sum_x c_x F_d(x)\right)
 \le\sum_{x:c_x\ne0}
     [p_V(\beta\mathbf1-tc_x e_d)-p_V(\beta\mathbf1)]. \tag{4}
$$
It suffices to take $t$ small. The factor $1/V$ in the logarithmic chessboard average is included in $p_V$.

Here are the reflection details. At a site cut, condition on tangential links in the two separating planes. The two sides are reflected copies and Cauchy–Schwarz applies. At a link cut, integrate the crossing links. For clarity, write the crossing weight between boundary link configurations $U,V$ as an average over independent Haar vertex variables $g$ of
$\exp(\beta\sum_e U_e\cdot(gV)_e)$ up to positive constants. The unaveraged dot kernel is positive semidefinite by its tensor series. Averaging one argument projects onto spatial gauge invariants and commutes with the kernel. The two seams give a product of positive kernels. Our insertions are wholly on one side or the other. The resulting Cauchy–Schwarz bound replaces any array by the geometric mean of its two reflected half arrays. To get dissemination, for each possible layer label divide by the per-layer root of its completely disseminated partition function. Maximize the normalized integral over arrays using these finitely many labels. A maximizer remains maximal after either reflection. Consecutive identical layers can be doubled up to the period by reflecting at their boundary, starting at one layer. This proves the inequality along a coordinate. Apply it in each direction. The same argument works for signed coefficients in the exponent, since the base kernel is unchanged.

Take the local limit on the left of (4), and the pressure limit on the right. [Diagonal polarization](polarization.md) gives
$$
 \log \mathbb E_\beta \exp\left(t\sum_x c_x F_d(x)\right)
 \le \frac16\sum_{x:c_x\ne0}[p(\beta-tc_x)-p(\beta)].
$$
Add this inequality at $t$ and $-t$, divide by $t^2$ and take $t\to0$. Boundedness for each fixed test suffices. This gives (3) with $p''/6$ in a single orientation. Cauchy–Schwarz for the sum of the six centered variables proves (3). For purely spatial orientations the constant can be halved.

## 2. A lower bound that survives cancellations

Write $f=\sum_p c_p(F_p-\mathbb E F_p)$ over spatial faces at time zero. We claim, for $\beta\ge1$,
$$
 \|f\|^2\ \ge\ \frac{2\sum_p c_p^2}{(6\beta+4)(594\beta+386)}. \tag{5}
$$
We can work on every sufficiently large periodic lattice before passing to the local limit.

First consider a single link $q\in S^3$ conditioned on all others. The conditional density is proportional to $e^{s u\cdot q}$ with $0\le s\le6\beta$ and $u$ a unit vector. Set $X=u\cdot q$. Haar integration of the divergence of $X\nabla X$ with this weight gives
$$
 4\mathbb E X^2-1=s\mathbb E[X(1-X^2)]\le s\mathbb E(1-X^2).
$$
Hence every transverse coordinate has variance $\mathbb E(1-X^2)/3\ge 1/(s+4)$.

For a spatial edge $e$ choose a face $p$ incident on $e$ maximizing $c_p^2$. Condition on all links except the edge opposite $e$ in $p$. No other spatial face through $e$ uses this link. Its contribution to $\nabla_e f$ is, up to sign, $c_p$ times an orthogonal transform of the free quaternion followed by the tangent projection at $U_e$. At least two transverse directions remain in that rank-three projection. Using conditional variance, then averaging the maximum over the four incident faces, gives
$$
 Q=\mathbb E|\nabla f|^2\ge\sum_e\frac{2\max_{p\ni e}c_p^2}{6\beta+4}
        \ge\frac{2}{6\beta+4}\sum_p c_p^2.
$$
This step is why no spatial cancellation can destroy the lower bound.

Use the slice divergence $Z$ from [the current calculation](currents.md#the-wilson-test-without-a-vacuum-wavefunction) for $b=\nabla f$. The integration by parts and the cost bound (7) there hold on a periodic lattice too, by conditioning on the complement of the slice, with temporal links transporting the neighbors. Each plaquette Hessian has sixteen ordered link blocks. The diagonal blocks are scalar multiples of the metric, and each mixed block has operator norm at most one by the quaternion product rule. Each has squared Hilbert–Schmidt norm at most three. At most four faces contribute at a given block. Therefore
$$
 \mathbb E Z^2\le192\sum_p c_p^2+(2+18\beta)Q
       \le (594\beta+386)Q.
$$
Since $\mathbb E Z f=Q$, Cauchy–Schwarz proves (5), including the zero test.

## 3. Selecting the couplings

We include a direct pressure estimate to make the scale in (1) explicit. In four dimensions
$$
 p(\beta)=-\tfrac92\log\beta+O(1)\qquad(\beta\ge1). \tag{6}
$$
On a periodic box of volume $V$, fix a maximal tree to the identity. This is just the Haar change of variables to the tree transports from the root and transformed remaining links. The latter have product Haar measure. There are $3V+1$ free links. Restrict each to geodesic distance $\beta^{-1/2}$ from the identity. The probability per link is at least $c\beta^{-3/2}$ by the spherical volume element, and each face action is at most eight. This gives the lower bound.

For the upper bound use coordinates $0\le x_i<L_i$. Take tree links in direction $i$ with $x_j=0$ for every $j<i$ and $x_i<L_i-1$. Each nonzero vertex has one parent, obtained by decreasing its first nonzero coordinate. Process nonwrapping nontree links first, by increasing direction $i$, then increasing coordinate sum. For each such link choose $j<i$ with $x_j>0$ and the $(i,j)$ face based at $x-e_j$. Its other three links are already known. Process the wrapping links next, leaving one unrestricted reference link for each direction at zero transverse coordinates. For every other wrapping link use the same face rule with any positive transverse coordinate $x_j$. Its parallel predecessor is earlier by transverse sum and its two $j$ links are nonwrapping. These selected faces are distinct because each introduces exactly one new link. Drop unselected nonnegative action terms. Integrating in reverse order gives one factor
$\int_{S^3} e^{-\beta(1-q_0)}dq\le C\beta^{-3/2}$
for each of $3V-3$ links, by $\sin^2\theta\le\theta^2$ and $1-\cos\theta\ge2\theta^2/\pi^2$ on $[0,\pi]$. This proves (6) in the limit.

Convexity, monotonicity and the chord from $B/2$ to $B$ give $0\le-p'_+(B)\le C_0/B$. The absolutely continuous part of the second derivative measure thus has integral at most $C_0/B$ on $[B,(1+\delta)B]$. Outside a subset of length at most $\delta B/2$ we have the second-order expansion and
$$
 p''(\beta)\le \frac{2 C_0}{\delta B^2}.
$$
The selection is simultaneous for every finite source and spatial size of its support. It does **not** locate these couplings relative to any prescribed continuum renormalization condition.

## 3a. A local infinitesimal correction at every weak coupling

[Lean response](../../quantum/lean/gromov/quantum/plaquette_response.lean) derives the single-face variance from the exponential moment and computes an explicit common gain for the two corrections. For an exponential moment at most D the gain is 1/(25184 D s). The divergence bounds, current identification and exponential moment still have to be established for the Wilson source. Run `./verify.sh plaquette-response`.

For a fixed number $s\ge1$ of nonzero coefficients we can remove the coupling selection entirely. The gain below is independent of the positions, separations, lattice spacing and $\beta\ge2$.

Indeed (4) and diagonal polarization for a **single** face at $t=\beta/2$ give
$$
 \log\mathbb E e^{\beta F_p/2}\le [p(\beta/2)-p(\beta)]/6=O(1).
$$
Use (6), and $x^2\le2e^x$ for $x\ge0$. This gives $\operatorname{Var}F_p\le C_1/\beta^2$ and $\|f\|^2\le C_1 s\sum c_p^2/\beta^2$. No pressure derivative is involved.

Now take the actual **one-slice deformation** $b=\nabla f$, its local divergence $Z$, and the physical response $j=[Z-W]$ from [the odd-observable proof](odd.md#prescribing-a-response-without-a-conditional-wavefunction). For nonzero $f$ put $A=\mathbb E Z^2$ and use the same $Q$ as in §2. We have $\langle j,f\rangle=Q>0$, $\|j\|^2\le A$, and the current price of $j$ is at most $A$. The proof of (5) gives an absolute $c_0>0$ with
$$
 \frac{Q^2}{A}\ \ge\ c_0\beta^{-2}\sum_p c_p^2
       \ \ge\ \frac{c_0}{C_1 s}\|f\|^2 .
$$
Let $\eta=c_0/(C_1s)$, decreasing $c_0$ if needed so $0<\eta<1$. This gives two concrete corrections.

* **Infinitesimal response.** Rescale the field by $Q/A$. The physical response $h=(Q/A)j$ satisfies $\|f-h\|^2\le\|f\|^2-Q^2/A\le(1-\eta)\|f\|^2$. Its squared current price is at most $Q^2/A\le\|f\|^2$. The supports stay inside the moved faces and their one-face collar.
* **Transfer correction.** Apply the current bound for $j$ to $g=f$. It gives $Q^2\le A(\|f\|^2-\|Tf\|^2)$. Hence $y=f$ corrects $I-T^b$ to relative error at most $\sqrt{1-\eta}$ for **every** $b\ge1$.

At the selected couplings of §3, (3) replaces $C_1s$ by $C_2/\delta$ in this argument. The same infinitesimal prescription then gives gain at least $c_0\delta/C_2$ for arbitrary finite spatial sums, uniformly in support size.

It would be invalid to apply the improved factor repeatedly. After one time step $Tf$ need not be a bare spatial plaquette sum. The estimates for $f$ say nothing about the shape of the lowest part of its spectral measure.

## 4. Converting spacetime variance into local corrections

The infinite-volume limits used here retain both site and link reflection positivity by passage of local moments. For clarity, take the site-reflection form on future gauge-invariant labels, quotient and complete. Positive time translation is symmetric by reflection and stationarity, and positive by link reflection. Its norm is at most one. For a fixed label $G$, the squared OS norms $d_j$ of its translates are bounded by its ordinary second moment and satisfy $d_{j+1}^2\le d_j d_{j+2}$ by reflection Cauchy–Schwarz. This kills null labels under translation and forces $d_1\le d_0$. Thus the resulting $T$ has exactly the properties used in the transfer proof. For a time-zero slice $f$ its OS norm and ordinary norm coincide.

Apply (3) to $N$ translates of $f$ and divide by $N$. The left side becomes
$$
 \|f\|^2+2\sum_{k=1}^{N-1}(1-k/N)\langle f,T^k f\rangle .
$$
All summands are nonnegative. Let $N$ increase and use (5) and the pressure selection to obtain (1). We take the thermodynamic limit **before** the unbounded sum in time. Periodic return terms would invalidate that sum at fixed volume.

There is also a local current realization on the two-sided path for any integer $J>0$,
$$
 Y_J=\sum_{j=0}^{J-1}\big(f(X_{-2j})-f(X_{2j+2})\big).
$$
Reflection about time one kills its pairing with every slice-one test. At slice zero its pairing against a slice test $g$ is $\langle f-T^{2J} f,g\rangle$ by telescoping. Its squared path norm is at most $4JM\|f\|^2$ for $M=K/\delta$, by the integrated correlation bound on each half and positivity of the cross terms. This identity concerns slice tests. Extending an edge-current argument to a full OS space requires the appropriate Markov realization or tests on the full relevant sector. The polynomial corrections in (2) do not require such an identification.

## 5. The remaining infrared test

If $x=T^w f$ with $w$ of order $1/a$, the relevant quantity for $b$ of the same order is
$$
 \frac{\sum_{k=0}^{2bN}\langle f,T^{2w+k} f\rangle}
      {b\,\langle f,T^{2w} f\rangle}.
$$
A bound $C<2N$ uniform on a dense family of such normalized sources would give a strictly improving finite correction by [`finite_block`](../../quantum/lean/gromov/quantum/susceptibility.lean). Equation (1) only estimates the numerator in terms of **zero-time** variance. A light mode of arbitrarily small weight can evade this test and dominate after propagation. [The two-mode calculation](../../quantum/experiments/currents.py) gives an explicit example. The uniform estimate for surviving states, the continuum construction and nontriviality remain separate obligations.
