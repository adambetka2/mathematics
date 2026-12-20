# Can we discard all rare events in a physical gap test?

16 December 2026 · [Exact flux selection](local-flux.md) · [Earlier conductance test](escape.md#1-what-a-successful-escape-must-remember) · [Numerical checks](local-flux.md) · [Interaction and physical tuning](color-bridge.md)

**A conditional reduction on paper.** If the physical local vacuum sector is gapless, there must be neutral yes-or-no questions that are almost perfectly remembered after a fixed physical time and are almost exactly half true when the *same field* is translated through the box, along each axis separately. This rules out attributing physical gaplessness solely to rare sets or to any collection of stationary global well labels. It does not rule out a rare **boundary** between two macroscopic regions. Proving that such balanced moving patterns lose memory in Yang–Mills is still open.

## 1. Statement

Use the stationary ground-state process $X_t$ on finite periodic spatial lattices, with probability $\rho_a$, Markov semigroup $T_{a,t}$ and translations $U_a$. Use physical time and a fixed $\tau>0$ (rounded to $\tau_a\to\tau$ on a time lattice). Let
$$
 A_{a,i}=\frac1N\sum_{n=0}^{N-1} U_a(na e_i)
$$
be the orthogonal average along one axis. Test real signs $s(X)=\pm1$ invariant under vertex gauge transformations and all seam flips. Define
$$
 b_a(s)=\sum_{i=1}^3\|A_{a,i}s\|_2^2,\qquad
 q_a(s)=\Pr[s(X_0)\ne s(X_{\tau_a})]
     =\tfrac12(1-\langle s,T_{a,\tau_a}s\rangle).
$$
A sign depending only on the eight orbit distances has $b_a=3$. Any sign made only from unmarked parallel straight winding traces has $b_a\ge1$. A sign of an event of probability $p$ has $b_a\ge3(2p-1)^2$. More generally the conditional mean of $s$ given any data invariant along axis $i$ has norm at most $\|A_{a,i}s\|_2$. In particular, even after specifying the well, the two answers must be nearly equally probable on average if $b_a$ is small.

For fixed $\eta>0$ set $h_a(\eta)=\inf_{b_a(s)\le\eta}q_a(s)$ in this neutral class, with value one if empty. Under §2, if the limiting nontrivial local sector has energy threshold $m$,
$$
 \boxed{\quad \limsup_a h_a(\eta)
          \le \frac{\arccos(e^{-\tau m})}{\pi}\qquad(\eta>0).\quad} \tag{1}
$$
In particular a lower bound $h_a(\eta)\ge c>0$ along even one subsequence, for one fixed tolerance and duration, implies $m\ge-\log(\cos(\pi c))/\tau$ for $0<c<1/2$. This sufficient test allows arbitrarily slow unbalanced events, even in the neutral sector. It tests a smaller class than a uniform finite-lattice gap. It is not asserted to be necessary for a gap.

## 2. Inputs and order of limits

Take $a\to0$, $L=Na\to\infty$ as in [the local flux argument](local-flux.md). Use a nontrivial positive-energy Poincaré vacuum representation with unique vacuum. In addition to convergence of local inner products and their spatial and temporal translates, use the following specific inputs.

* Real centered future labels $F_a$ on the stationary process, gauge and seam invariant, represent the slice functions $f_a(X_0)=\mathbb E[F_a\mid X_0]$, normalized so $\|f_a\|_2=1$. The time-reflected past label gives the same function by reversibility. Linear combinations before normalization and an initial positive time buffer are allowed. The limiting real probes must suffice to approach the norm $e^{-\tau m}$ of the time transfer on the centered space. This follows from density of the complex span of a real linear family with real transfer pairings, by separating real and imaginary parts. No individual field need attain the threshold.
* There is a spatial averaging property for pairs of path labels. Write $F_a^-$ for the past copy and $F^+_{a;t,z}$ for the future copy displaced by time $t$ and space $z$. Set $Z_{a;t,z}=F_a^- F^+_{a;t,z}$. For $t=0$ and each fixed spatial displacement used below, and for $t=\tau_a,z=0$, assume
  $$
  \lim_{J\to\infty}\limsup_a
  \mathbb E\left|
   \frac1J\sum_{j=1}^J U_a(jw_a)Z_{a;t,z}-\mathbb E Z_{a;t,z}
  \right|=0,                                                     \tag{2}
  $$
  with a fixed nonzero physical translation step $w_a\to w$ along one axis. The operators in (2) translate both labels together. All fixed physical displacements are rounded consistently. One can pick the step separately for each probe.

This input concerns separated local words. For example, it follows if the labels have a uniform sup bound for each fixed probe, the pair-product correlations converge at fixed sufficiently large separations, and those limiting correlations cluster along the axis. Indeed in the variance of the average, the finitely many close diagonals contribute $O(1/J)$, and the remaining covariances have vanishing Cesàro mean in the ordered limits. With Euclidean covariance, clustering for bounded local words also follows by using the separation axis as Euclidean time, a unique vacuum and the spectral theorem at large time. No rate or gap is required. Another sufficient setting takes the spatial thermodynamic limit **first** at every fixed spacing with spatial clustering of bounded path labels, and only then takes the continuum limit. There the bound on each label may depend on the spacing. The conclusion in that setting concerns the corresponding iterated upper limits, using the large physical translation average in §4 after passing to the continuum.

Condition (2) is extra information if one knows only convergence of two-point functions. A divergent path variance of a renormalized label can invalidate the diagonal estimate. One may use bounded functions of locally smeared fields if they generate a dense limiting sector and have the stated convergence. Neither the general construction of that sector nor (2) for arbitrary cutoff-dependent probes is inferred from formal continuum covariance.

## 3. Recover the local correlations inside one configuration

Let $f_j=U_a(jw_a)f_a$ and write $v(X)=J^{-1/2}(f_1(X),\ldots,f_J(X))$. The useful facts in the order of (2) are
$$
 \begin{aligned}
 |v(X_0)|^2&\longrightarrow1,\\
 v(X_0)\cdot v(X_{\tau_a})&\longrightarrow c_\tau
       =\langle x,e^{-\tau H}x\rangle,\\
 v(X_0)\cdot v(\tau_z X_0)&\longrightarrow c_z
       =\langle x,U(z)x\rangle .
 \end{aligned}                                                    \tag{3}
$$
Here $x$ is the limiting unit vector, and $\tau_z X$ denotes the translation with the convention $(U(z)f)(X)=f(\tau_z X)$. The convergence is in mean absolute error.

**Proof.** The product at two different times is the conditional expectation of the translated average of $Z_{a;\tau_a,0}$ given $(X_0,X_{\tau_a})$. The past before the first endpoint and future after the last are conditionally independent and have the stated conditional means. With just one endpoint the same argument gives the two equal-time products using $Z_{a;0,z}$, including $z=0$. Conditional expectation contracts the mean absolute error. The expectations themselves converge to the indicated Hilbert-space correlations. This proves (3). In particular no locality or mixing of the conditional functions $f_a$ on the slice was assumed. They can depend on the entire field.

## 4. Turn the packet into a balanced sign

Draw a standard real Gaussian vector $g$ of dimension $J$, independent of the field. Set $s_g(X)=\operatorname{sign}(g\cdot v(X))$, choosing $+1$ at zero. Each realization is a neutral sign. For two fixed nonzero vectors the probability of opposite answers is the angle between them divided by $\pi$. The projection of $g$ to their plane has uniform direction and the disagreement wedges have twice that angle. This is [Sheppard's formula](https://www.cs.dartmouth.edu/~deepc/LecNotes/Appx/11b.%20SDP%20-%20Goemans-Williamson.pdf#page=7). By (3) and stationarity the probability that a denominator is near zero vanishes. Bounded continuity at unit norms gives, with errors tending to zero in the same ordered limits,
$$
 \mathbb E_g q_a(s_g)\longrightarrow \arccos(c_\tau)/\pi,\qquad
 \mathbb E_g\langle s_g,U_a(z_a)s_g\rangle
             \longrightarrow (2/\pi)\arcsin(c_z).                \tag{4}
$$
These are assertions about the average over the auxiliary Gaussian. The final observable is deterministic.

For a separate integer $K$ take $B_{a,i}=K^{-1}\sum_{l=0}^{K-1}U_a(l\ell_a e_i)$ where $\ell_a\to\ell>0$. Since $A_{a,i}B_{a,i}=A_{a,i}$ we can bound $\|A_{a,i}s_g\|^2$ by $\|B_{a,i}s_g\|^2$. Expanding the latter and using (4) at finitely many shifts yields
$$
 \limsup_{J\to\infty}\limsup_a \mathbb E_g\|A_{a,i}s_g\|^2
 \le K^{-2}\sum_{l,r=0}^{K-1}|c_{(l-r)\ell e_i}|
 \le \left(K^{-2}\sum_{l,r=0}^{K-1}|c_{(l-r)\ell e_i}|^2\right)^{1/2}.
$$
We used $|(2/\pi)\arcsin u|\le |u|$. The last squared expression inside the root equals the integral of $|K^{-1}\sum_{l<K} e^{il(\phi-\psi)}|^2$ against two independent copies of the spectral phase distribution of $U(\ell e_i)$ in $x$. This distribution has no atoms by [the boost proof](local-flux.md#3-a-proof-in-infinite-space). The integrand tends to zero off the diagonal and is bounded by one. Therefore the expected total balance error tends to zero. No joint convergence in a growing list of separations is required. First fix $K$, next take the cutoff upper limit and then $J\to\infty$, finally send $K\to\infty$.

By Markov's inequality the fraction of $g$ with $b_a(s_g)>\eta$ is at most $\mathbb E_g b_a/\eta$. On the good set the smallest disagreement is at most the unconditional mean divided by the probability of that set. Thus $\limsup_a h_a(\eta)\le\arccos(c_\tau)/\pi$. Take the supremum of $c_\tau$ by approximating the spectral bottom with the fixed probes of §2. This proves (1).

## 5. A bounded deformation in the original energy identity

For continuous time project off the three translation-invariant subspaces with the commuting orthogonal projections
$$
 P_a=\prod_{i=1}^3 (I-A_{a,i}),\qquad u=T_{a,\tau/2}P_as .
$$
Each factor has sup norm at most two on bounded functions. The result is a real gauge-invariant, neutral, centered deformation with $A_{a,i}u=0$ for all axes. Because $I-P_a\le\sum_i A_{a,i}$ and $E e^{-\tau E}\le(1-e^{-\tau E})/\tau$,
$$
 \|u\|_\infty\le8,\qquad
 \|u\|_2^2\ge 1-2q_a(s)-b_a(s),\qquad
 \kappa_a\int|\nabla u|^2d\rho_a\le 2q_a(s)/\tau .                 \tag{5}
$$
Consequently a gapless local limit forces **bounded**, nearly unit-variance deformations with arbitrarily small physical cost and zero longitudinal average in every direction. For a Wilson transfer the same spectral statement holds with a whole number of steps to each side. This deduction does not require the sign to have finite differential energy.

For example, a uniform physical lower bound $Q_a(u)\ge d\|u\|_2^2$ for just these bounded deformations with $\|u\|_2^2\ge1/2$ and $d>0$ would suffice. For $b_a(s)\le1/4$, either $q_a(s)>1/8$ or (5) forces $q_a(s)\ge \tau d/4$. Use (1) with $c=\min(1/8,\tau d/4)$. An estimate for just the functions of the eight well labels cannot supply this bound. A truly new dynamical input is needed for spatially varying neutral signs.
