# Removing center twists from local correlations

[Periodic thermal test](thermal.md) · [Local observables](plaquettes.md) · [Quantum framework](../../quantum/README.md)

**Paper argument for review.** On four-dimensional $SU(2)$ Wilson tori at zero theta angle, suppose the average over the eight temporal twists clusters in Euclidean time on separated local products. Then the ordinary periodic measure has the **same limiting local correlations**, provided the separated moments specified below stay bounded. The averaging projects to zero electric flux. The comparison needs no lower bound on any single twisted partition function. It also works starting from the positive sum over all 64 twists. It cannot change a small-defect assumption on one ensemble into a small-defect assumption on another.

A spatial reflection supplies a positive square whose two copies stay a fixed distance apart even at equal Euclidean time. This allows the comparison for cutoff-dependent operators whose ordinary coincident second moments diverge. The proof uses two different spatial reflections for the eight-twist case.

## 1. Local insertions and normalization

Use the Wilson weight with nonnegative coupling, normalized Haar measure and half trace. Write $0$ for time and $1,2,3$ for the spatial axes. A twist is a subset $b$ of the six coordinate pairs. For $ij\in b$, reverse the plaquette sign on a stack of $ij$ faces at fixed $i,j$ coordinates, extending over the other two directions. Write $I_b(F)$ for the unnormalized integral of a test and $Z_b=I_b(1)$. For a set $E$ of allowed pairs put

$$
 \mathcal I_E=2^{-|E|}\sum_{b\subseteq E} I_b,\qquad
 \mathcal Z_E=\mathcal I_E(1),\qquad \mu_E=\mathcal I_E/\mathcal Z_E.
$$

Thus $\mu_\varnothing$ is periodic and $\mu_A$ with $A=\{01,02,03\}$ is the temporal neutral ensemble. These are averages of **unnormalized** integrals before division. The distinction matters. For the electric-flux Fourier transform see [de Forcrand and von Smekal, Eq. (5)](https://arxiv.org/pdf/hep-lat/0107018#page=2).

Use gauge-invariant tests in bounded contractible boxes. Products may have several separated components. Move every stack off the boxes by center changes of the links. Equivalently, on each box trivialize the background plaquette signs by a link sign field before evaluating the test. Two trivializations differ by a closed sign field, which on the box is a vertex gauge transformation. This prescription gives translation covariance and makes the result independent of seam position. For a contractible fundamental loop it includes the sign of a local spanning surface in a background crossing the box. Winding loops and observables measuring the global twist are excluded. At fixed physical placements and sufficiently large periods a common choice away from the finite collection of boxes is available.

## 2. A comparison in a transverse mirror

Let $\theta_j$ reflect in a coordinate plane normal to $j$ and conjugate the test. Use a plane with positive separation between the support of $F$ and its image, with both inside their respective halves. Define

$$
 Q_{E,j}(F)=\mu_E((\theta_j F)F).
$$

The following bounds hold at the cutoff. For $E\subseteq E'$,

$$
 2^{-|E|}Z_\varnothing\le\mathcal Z_E\le Z_\varnothing,\qquad
 \mathcal Z_{E'}\le\mathcal Z_E .
 \tag{1}
$$

If **none of the added pairs** in $E'\setminus E$ contains $j$, then

$$
 \boxed{|\mu_E(F)|^2\le Q_{E,j}(F)
 \le 2^{|E'\setminus E|}\frac{\mathcal Z_{E'}}{\mathcal Z_E}\, Q_{E',j}(F).}
 \tag{2}
$$

To see this, treat $j$ as transfer time. At each fixed set $c$ of twists away from $j$, the transfer $T_c$ is positive. The changed signs only enter the two equal positive multiplication factors from the slice action. Between them the usual Wilson kinetic operator is positive. In temporal gauge each link kernel is proportional to $\exp(\beta\,q\cdot y)$ on unit quaternions, positive by the tensor power series. Haar gauge projection commutes with the kinetic operator and the slice factors. A twist $ji$ is a seam insertion of the unitary involution $U_i$ flipping the $i$-links through a fixed transverse cut. These transformations commute and preserve every spatial plaquette, even in the background $c$. They commute with $T_c$. Averaging over the allowed $ji$ gives the orthogonal projection

$$
 P=\prod_{i:\,ji\in E}(1+U_i)/2 .
$$

Local insertions are neutral. The cuts can be chosen off their spatial support, so their slab kernels commute with these center transformations. For a slab $K$ with free intervals $r,s$ between it and its reflection, the resulting unnormalized reflected pairing is

$$
 \operatorname{Tr}(P T_c^r K^* T_c^s K)
 =\|T_c^{s/2}K T_c^{r/2}P\|_{\rm HS}^2\ge0 .
$$

The periodic lengths can always be taken large enough for positive padding. This gives reflection positivity after summing $c$, and Cauchy–Schwarz against the constant gives the first inequality in (2). For the second, the projection is unchanged when adding twists away from $j$. Retain the old terms in the larger sum of nonnegative reflected pairings. A single temporal twist by itself need not have this positivity.

Adding one pair at a time and choosing one of its axes as transfer time makes each new average a smaller commuting projection at every fixed spatial background. This proves monotonicity in (1). The periodic term alone gives the lower bound by positivity of the original path integrals. In particular $0\le \log Z_\varnothing-\log\mathcal Z_A\le\log 8$ at every coupling. This order-one estimate alone is too coarse for a small thermal defect.

## 3. Comparing the prescribed local limits

Use any prescribed sequence of tori with all physical periods tending to infinity. The argument also allows a mesh limit at each fixed physical period followed by a period limit. Write $\limsup_*$ for the corresponding upper limit, using iterated upper limits in the latter case. Placements below are fixed in physical units before taking these limits, with compatible rounding at the cutoff.

Use a family closed under translations, reflections, conjugation, and finite products of copies in mutually separated boxes. Assume for the larger ensemble $E'$ that these products have bounded expectations in $\limsup_*$, and that for all such $F,G$ we have

$$
 \lim_{u\to\infty}\limsup_*
 \left|\mu_{E'}(F\,\tau_0^u G)-\mu_{E'}(F)\mu_{E'}(G)\right|=0 .
 \tag{3}
$$

Here $\tau_0$ acts by time translation. It suffices to have (3) along arbitrarily long arithmetic progressions with fixed positive spacing larger than the support width. No convergence of the separate means is needed.

Suppose (2) is available in some **spatial** direction $j$. Place $F$ at a fixed positive distance from that mirror. Set $X=F-\mu_{E'}(F)$ and $H_M=M^{-1}\sum_{k=0}^{M-1}\tau_0^{ku}X$. Take $u$ large enough that different time copies are separated. Translation invariance gives $\mu_E(H_M)=\mu_E(F)-\mu_{E'}(F)$. Since $\theta_j$ commutes with time translation, (2) gives the finite estimate

$$
 \begin{aligned}
 |\mu_E(F)-\mu_{E'}(F)|^2
 &\le 2^{|E'\setminus E|} Q_{E',j}(H_M)\\
 &\le 2^{|E'\setminus E|}
 \left[\frac{Q_{E',j}(X)}{M}
 +\frac{2}{M^2}\sum_{\ell=1}^{M-1}(M-\ell)
 \left|\mu_{E'}((\theta_j X)\tau_0^{\ell u} X)\right|\right].
 \end{aligned}
 \tag{4}
$$

The diagonal is spatially separated, hence bounded in $\limsup_*$. Reflection symmetry gives $\mu_{E'}(\theta_j X)=0$. Take $\limsup_*$ at fixed $u,M$, then $u\to\infty$ at fixed $M$, then $M\to\infty$. Equivalently, if (3) holds on a fixed progression, take the Cesàro limit in $M$ after $\limsup_*$. For an envelope $C e^{-m\ell u}$ on the limiting off-diagonal terms and a diagonal bound $D$, the right side after $\limsup_*$ is at most $2^{|E'\setminus E|}(D+2C/(e^{mu}-1))/M$.

It follows that $\mu_E(F)-\mu_{E'}(F)\to0$ for every test in the family. Apply this also to $F\,\tau_0^u G$ for each fixed sufficiently large $u$. Bounded means then give (3) for $E$. So the argument iterates without any spectral hypothesis on the smaller ensemble.

* For temporal twists descend from $A$ to $\{01\}$ through the mirror normal to $1$, then to $\varnothing$ through the mirror normal to $2$. The two comparison factors are at most four and two.
* For all six pairs one can first remove the spatial twists individually, each time choosing a spatial axis outside the removed pair. The same rule allows descent to **any** coordinate subset.

Consequently any prescribed periodic subsequential limit of these correlations agrees with the corresponding neutral limit. The converse identification of limits follows from the same vanishing difference, still assuming clustering of the larger ensemble. No change of the subsequence or choice of thermodynamic phase occurs in (4).

For a single twist $b\subseteq E'$ one also gets a weighted comparison. Inclusion-exclusion gives

$$
 \frac{I_b(F)-Z_b\mu_\varnothing(F)}{Z_\varnothing}
 =\sum_{E\subseteq b}(-1)^{|b|-|E|}2^{|E|}
 \frac{\mathcal Z_E}{Z_\varnothing}
 \left(\mu_E(F)-\mu_\varnothing(F)\right)\longrightarrow0 .
$$

This implies agreement for the normalized individual twist if $Z_b/Z_\varnothing$ stays bounded below. It leaves open a normalized state of vanishing weight.

For tests with bounded ordinary second moments, a shorter argument uses $\mu_\varnothing\le 2^{|E'|}\mu_{E'}$ on nonnegative path tests. Apply this to $|H_M|^2$ and use (3). Formula (4) avoids that coincident product.

## 4. Where the separated bounds come from

For temporal twists alone the zero-flux projector commutes with the untwisted time transfer. Thus for each positive time separation

$$
  Q_{A,0}(F)\le (Z_\varnothing/\mathcal Z_A)\, Q_{\varnothing,0}(F)
  \le 8Q_{\varnothing,0}(F).
  \tag{5}
$$

The numerator comparison follows by dropping the projector in a Hilbert–Schmidt norm. In particular $|\mu_A(F)|^2\le 8Q_{\varnothing,0}(F)$ after a translation away from the time mirror. Apply this also to the spatially separated product $(\theta_j F)F$. Its time reflection uses four separated copies, even if the two original copies have the same time coordinates.

More generally, any twist $b$ can be reduced to the background $c$ obtained by dropping **all** pairs incident to $j$. With $U$ their product of commuting involutions, $n$ the $j$-period, and a slab $K$ of width $w$, use Hilbert–Schmidt Cauchy–Schwarz at $r+s=n-2w$, $r,s>0$,

$$
 \begin{aligned}
 |I_b(F)|^2
 &=|\operatorname{Tr}(U T_c^{n-w}K)|^2\\
 &\le Z_c\,\operatorname{Tr}(T_c^r K^*T_c^s K)
 = Z_c I_c((\theta_j F)F).
 \end{aligned}
 \tag{6}
$$

The two factors in the trace pairing are $T_c^{n/2}U$ and $T_c^{s/2}K T_c^{r/2}$. Choose $s$ fixed in physical units and the other interval long. Taking $F=1$ gives $Z_b\le Z_c$. Repeating in at most three axes removes all twists. Divide (6) by $Z_\varnothing^2$ at each step. The final periodic product contains at most eight separated reflected copies of the input word. Each new copy can be placed a fixed positive distance from the entire previous product. Thus bounds on the periodic separated family suffice even for the positive sum over magnetic twists. No division by a small $Z_b$ occurs in this argument.

For the temporal ensemble, a uniform physical gap on the neutral transfer and a vanishing neutral thermal trace excess on the target tori imply (3) under these separated moment bounds. Indeed apply the [padded thermal comparison](thermal.md#comparing-a-finite-temperature-insertion-to-the-vacuum) in the projected subspace to the two words separately and to their product at each fixed separation. Equation (5) controls the needed reflected moments. In the vacuum connected matrix element reserve a fixed positive free time $\delta$ for Cauchy–Schwarz at both endpoints. With free interval $s>\delta$ and gap $m$, the remaining transfer contributes at most $e^{-m(s-\delta)}$. The endpoint squared norms are bounded by the vacuum reflected two-word moments at separation $\delta$, bounded by the same thermal comparison or by retaining the vacuum row in the positive thermal trace. This gives the required order of limits. A finite gap alone need not suppress thermal multiplicities.

Therefore the periodic OS correlations inherit the neutral vacuum decay at every fixed physical separation if the projected thermal estimates and the moment hypotheses hold. To conclude a statement about a specific continuum Hilbert space, the chosen family must realize its dense OS domain with the stated convergence. Phase selection by additional conditioning, nonlocal dressings or changes of the bare coupling require separate checks.

### Four copies suffice for one prescribed word

For the comparison from $A$ to periodic one can avoid repeatedly doubling the moment order. Fix a word $F$. Assume (3) only for pairs of translates and reflected versions of this word, with bounded separated pairings in $A$. Put $B=\{01\}$, $X=F-\mu_A(F)$ and form $H_M$ as in §3. Also average in direction $1$, setting $L_i=\tau_1^{iv}H_M$ and $G=K^{-1}\sum_{i=0}^{K-1} L_i$, with fixed $v$ larger than the width in that direction. Place everything on one side of the mirror normal to $2$. By (2),
$$
 |\mu_\varnothing(F)-\mu_A(F)|^2\le 2Q_{B,2}(G).
$$
The diagonal terms on the right cost at most $2Q_{B,2}(X)/K$. Indeed each translation in directions $0,1$ preserves the reflected norm in direction $2$, and the triangle inequality applies to the time average.

For $i<j$ choose a mirror $\theta_1$ between the two spatial supports. Reflection Cauchy–Schwarz and (2) give
$$
 |\mu_B((\theta_2 L_i)L_j)|
 \le 4\sqrt{Q_{A,1}(\theta_1\theta_2 L_i)\,Q_{A,1}(L_j)}.
$$
Both factors under the square root are reflected squares of centered time averages in $A$. Reflection symmetry gives the required centering. Each tends to zero by the expansion in (4), first taking $\limsup_*$, then $u\to\infty$ and $M\to\infty$ at fixed $K$. Finally take $K\to\infty$. The diagonal bound is uniform in $K$ because the direction-$2$ mirror stays fixed.

The analog of (5) for $B$ has constant two. Thus $Q_{B,2}(X)$ and all the separated pairings used here are controlled by periodic moments of at most **four separated copies of $F$**. With the neutral gap and trace tail, the padded comparison for (3) uses this same order. Copies can be translated, conjugated and reflected. If $F$ is itself a product, the count is in copies of the whole product.

## 5. What reflection positivity alone misses

Here is a local reflection-positive model where the limiting means differ. Give the vertices a two-valued spin with nearest-neighbor equality constraints, and give links independent normalized $\mathbb Z_2$ Haar measure before weighting. In the first constant spin sector every plaquette weight is one. In the second it is $\sqrt2\,\mathbf1_{\{U_p=1\}}$, with the indicated sign reversed on twisted stacks. One can implement the sector dependence locally using the spin at a corner of each plaquette. On allowed configurations the corner choice is immaterial. Each homogeneous branch has a positive transfer by the nonnegative Fourier coefficients of its plaquette weight. The spin makes the transfer a direct sum.

On a four-torus of $V$ vertices the flat branch has $2^{V-1+4}$ periodic configurations, accounting for vertex gauges modulo constants and the four holonomies. Its normalized contribution is $2^{-4V}2^{3V}2^{V-1+4}=8$. Every nonzero twist kills this branch by the product constraint on the corresponding coordinate torus. The first branch contributes one for every twist. Thus the local probability of the flat branch is $8/9$ periodically and $1/2$ in the temporal neutral average. Neither mixture clusters on the spin. This example uses hard constraints and is only a check on the logical need for additional state information.

The vortex free energy is a different target. [Kanazawa, Theorem 1 and §2](https://arxiv.org/pdf/0808.3442#page=5) explains the strength of the decay needed by the Tomboulis–Yaffe area-law criterion. [Morikawa and Suzuki](https://arxiv.org/abs/2501.07042) study the flux weights numerically. The argument above supplies no such weak-coupling decay estimate and uses none. Its conclusion concerns separated local insertions under an explicit clustering hypothesis.
