# Can balanced deformations be cheap in the full SU(2) lattice theory?

16 December 2026 · [Patch estimate](patch-cost.md) · [Color obstruction](color-cost.md) · [Checks](color-cost.md)

**Yes, along sufficiently fast removal of the bare coupling.** The following paper construction uses the interacting Hamiltonian on every link and the small-cube vacuum estimate. It shows why the running of the coupling in physical units matters. It is not a counterexample to a gap in an interacting Yang–Mills continuum theory. The trajectory below deliberately leaves the usual logarithmic regime. The limiting statements here concern specified vacuum correlations. No identification of the limit with a four-dimensional interacting relativistic theory is claimed.

## 1. A low-cost gauge singlet in one cube

Continue with $s=b^{-1/4}$, $r\to\infty$ in the range of [Patch cost](patch-cost.md#1-statement). There are smooth gauge-invariant, center-neutral readings $0<F_r\le1$ of a cube of side $r$ with
$$
 \operatorname{Var}_\rho F_r\longrightarrow
 v_*=3^{-3/2}-1/8>1/16,\qquad
 \mathcal Q(F_r)\le C\frac{\kappa\sqrt b}{r}.                     \tag{1}
$$
This gives both sides of the $1/r$ dependence within the controlled range. The lower bound follows from the [local observability estimate](patch-cost.md) applied to the centered reading and the bounded test $F_r$.

**A smooth current.** Use one real copy of the flat complex of links and faces. There is a unit divergence-free current $v$ supported inside the cube with $\|J_0v\|\le C/r$ and zero harmonic component. For example take a smooth nonzero compactly supported scalar in $(1/4,3/4)^3$ that varies along axis 1, sample it at $x/r$ on faces 12 and put zero on the other faces. Apply the transpose curl and normalize. Before normalization the first differences have squared sum bounded below by $cr$ by the Riemann sum for the squared derivative. The next differences have squared sum at most $C/r$. Extension by zero creates no boundary contribution. Divergence of a curl vanishes and the construction is orthogonal to constant currents.

Let $T$ be the chord-cycle matrix. There is a coefficient vector $l$ with $T^\top l=v$, $\|l\|\le1$. Take the chord entries of $v$. The remaining divergence-free difference is supported on the tree and vanishes by successively removing leaves. Use these same coefficients in each of the three colors.

**A normalization that grows with the wavelength.** In one color put $\sigma_r^2=l^\top\Sigma l$ with $\Sigma=L(J_0J_0^\top)^{1/2}L^\top/2$ from the patch proof. Since $J_0^\top L^\top l=v/\sqrt8$, singular decomposition gives
$$
 \sigma_r^2=\tfrac1{16}\langle v,|J_0|^\dagger v\rangle
              \ \ge\ \frac{1}{16\|J_0v\|}\ \ge\ c r .            \tag{2}
$$
The dagger means inversion on the nonzero singular space. Cauchy–Schwarz bounds the inverse moment below by the reciprocal of the first moment, and that moment is at most the root mean square. These are deterministic flat matrices used to choose the reading.

**Use the actual noncommuting holonomies.** In terms of the three-component chord variables $Y_c=\operatorname{Im}H_c/(\sqrt2 s)$ set
$$
 X_r=\sigma_r^{-1}\sum_c l_c Y_c,\qquad F_r=\exp(-|X_r|^2/2).
$$
All $H_c$ have the same basepoint. A gauge transformation rotates all vectors together. Their scalar combination $F_r$ is invariant under gauge transformations and seam flips. The Gaussian approximation at the end of [Patch cost](patch-cost.md#6-remove-derivatives-of-the-test) gives convergence of $X_r$ in total variation to a standard three-dimensional normal, because the standardized three rows are orthonormal. Integrating the first two powers of $F_r$ gives $2^{-3/2}$ and $3^{-3/2}$.

For the energy use the **unstandardized** derivative estimate before (7) of that note. In $L^2(\rho;{\rm HS})$, $s D Y$ differs from $(T/\sqrt8)\mathcal U$ by at most $C r^4 s$. Thus the squared norm of $s D X_r$ in expectation is at most $C(1+r^4s)^2/\sigma_r^2\le C/r$. The nonlinear exponential has bounded gradient. This proves (1). The calculation uses no free replacement for the kinetic form of the state.

## 2. Impose all three translation constraints exactly

Take even $N$ and the eight translates of the same cube by $(N/2)\epsilon$ sites for $\epsilon\in\{0,1\}^3$. Their positions can be chosen periodically. Write $F_\epsilon$ for the translates of $F_r$. Use
$$
 W_r=\sum_{\epsilon}(-1)^{|\epsilon|}F_\epsilon,\qquad
 u_r=W_r/\|W_r\|_2 .
$$
Translation by half a period on **any** axis negates $W_r$ identically. Thus $\mathbb E W_r=0$ and all three directional averages vanish. The elementary bounds $|W_r|\le4$ and $\mathcal Q(W_r)\le64\mathcal Q(F_r)$ hold.

**Why normalization is safe.** The eight $X_r$ vectors jointly converge to independent standard normals. This needs a joint estimate since separation can also grow with the volume. Here are the details extending the patch argument.

* Stack the eight standardized observations and use block-diagonal copies of the flat matrices $\Sigma$ and $L$. Use disjoint rooted trees on the eight enlarged cubes. For the score and divergence bounds the sums in [§5](patch-cost.md#5-a-right-inverse-with-controlled-divergence) cost at most an absolute factor, since the number of copies is fixed. The same is true of the cutoff using the sum over all chords.
* The only new blocks in the derivative comparison are between different cubes. After the local linearization they contain the compression between disjoint face sets of $\mathcal R J S\mathcal R^\top$. With $k=\lceil s^{-2/9}\rceil$, the approximating polynomial in [§4](patch-cost.md#4-controlling-the-actual-derivatives-of-the-observations) has zero such block by finite range. Hence the cross-block norm is at most $C(\delta+1/k)$ with $\delta=\sqrt s$, precisely within the existing error budget. The exact chord inverse remains block diagonal before multiplying the error. This gives the same joint normal comparison with the block-diagonal target, with no cluster assumption.
* The $F_\epsilon$ are bounded. Hence $\|W_r\|^2\to 8v_*>1/2$. In particular $\|u_r\|_\infty\le8$ eventually.

Consequently
$$
 \boxed{\quad \|u_r\|_2=1,\quad \|u_r\|_\infty\le8,\quad
      A_i u_r=0\ (i=1,2,3),\quad
      \mathcal Q(u_r)\le C\kappa\sqrt b/r .\quad}                 \tag{3}
$$
Here $A_i$ denotes the translation average of [Balanced signs](balanced-signs.md). Each deformation is neutral and changes throughout the box. It does not need the electric-flux wells or an exceptionally small normalizing denominator.

## 3. Two ways to take a limit

Choose fixed length units, $a_n=1/n$, $s_n=n^{-120}$, $b_n=s_n^{-4}$, $\kappa_n=s_n^2/(2a_n)$, $N_n=200n^{27}$. These satisfy the patch hypotheses, including $N_n\ge100\lceil s_n^{-2/9}\rceil$ and $\kappa_n\sqrt{b_n}=1/(2a_n)$. Equivalently, in the convention $b=B/g_0^4$ the fixed factor $B$ has been set to 1. Other fixed $B>0$ only rescale the displayed time unit. The coupling tends to zero as a power of the spacing.

**Balanced states at the cutoffs.** Put $r_n=n^2=s_n^{-1/60}$. Then $a_n r_n=n$ and (3) gives $\mathcal Q(u_{r_n})\le C/n$. The infimum of normalized costs over precisely this bounded, spatially balanced class tends to zero. This disproves a positive physical lower bound uniform over arbitrary such tuning sequences. The eight-cube construction is spatially extended. By itself it would not diagnose a gap of a local limiting theory.

One can also take $\operatorname{sign}W_{r_n}$. The zero set has measure zero at sufficiently large $n$ since $W$ is a nonconstant real analytic function and the vacuum has a smooth density. Its sign has zero translation average on every axis almost surely. For any fixed physical time $\tau$,
$$
 \Pr[\operatorname{sign}u(X_0)\ne\operatorname{sign}u(X_\tau)]
 \le \Pr[|u(X_0)|\le\epsilon]+2\tau\mathcal Q(u)/\epsilon^2 .
$$
This uses the stationary squared increment and the spectral theorem. In the limit the normalized alternating sum has a continuous distribution with no atom at zero by the independent normal comparison. First take $n\to\infty$ and then $\epsilon\to0$. Thus the balanced signs really do become persistent on this trajectory.

**Fixed physical local readings.** For each integer $R\ge1$ use instead a single cube with $r_n=\lfloor nR\rfloor$ at large $n$. Center and normalize $F_{r_n}$. The resulting bounded vectors $f_{n,R}$ have energy expectation at most $C/R$, uniformly for all sufficiently large $n$ depending on $R$. Their connected normalized correlations satisfy
$$
 \langle f_{n,R},e^{-t\kappa_n A_n}f_{n,R}\rangle
       \ge \exp(-Ct/R),\qquad t\ge0.                             \tag{4}
$$
This follows by Jensen. The probability laws of energy are tight by their first moments. Along a common subsequence for the countable $R$ they have weak limits with the same bound. Any candidate limiting vacuum theory that represents these specific centered local correlations, with a unique zero-energy vacuum, must be gapless. Indeed a gap $m$ would give the upper bound $e^{-mt}$ for every one of them, contradicting (4) for large $R$. If a limiting measure acquires a zero-energy atom it cannot describe a centered vector in such a unique-vacuum theory. Convergence of this list of scalar correlations alone does not construct the required theory.

## 4. Why this is relevant to the interacting limit

The vacuum really can be stiff on each increasingly large lattice patch and still allow cheaper and cheaper collective shapes when measured in physical units. On a logarithmically tuned asymptotically free trajectory the needed $r\sim R/a$ exceeds the range of the Gaussian comparison by a large factor. That is exactly where the derivation of the cheap packet ceases to apply. The present argument does not imply that the packet remains cheap there. It also does not prove that interactions make it expensive.

One diagnostic is the difference between the two quantities in (2) and (1). The deterministic variance scale $\sigma_r^2$ of the quadratic approximation grows at least linearly in $r$. To make the same trial state expensive, the actual variance of its bounded reading must shrink, the derivative of the parallel transports must cease to add as the signed current, or both. Excluding this one family alone would still leave arbitrary spatially varying balanced shapes to be controlled.
