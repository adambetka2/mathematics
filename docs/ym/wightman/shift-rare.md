# Simultaneous rare events with arbitrary cylinder lengths

[Physical pressure bound](shift-calendar-pressure.md#2-boundedness-at-fixed-lengths) · [Positive covering](shift-positive-covers.md) · [Ancestry](shift-ancestry.md)

Use an original ordinary rectangular torus of periods at least $cD_N$, $c>0$ fixed, on the selected bare coupling at $(N,p)$. Its original volume divided by $D_N^4$ is denoted by $V_{\rm phys}$. Use the actual kernels through any sufficiently fine level $i$ with the required integer periods after division by $n_i=D_N/D_i$. Write $b=b_i$, $D=D_i$, so that the resulting torus has volume $D^4 V_{\rm phys}$. All statements are about the normalized joint law obtained by first sampling the **original** Wilson field and then the normalized kernels. The constants are uniform in $p,N$ and the aspect ratios. In particular the time axis may be arbitrarily long.

## 1. Statement

Let $\epsilon_b=b^{-1/2+1/200}$. At any specified $h$ distinct sites at level $i$, demand a plaquette chord at least $\epsilon_b$ based at each site. Then, for sufficiently large $i$,
$$
     \Pr(\text{all the demands})\le
                      \exp(C_c V_{\rm phys}-b^{\,0.008} h).          \tag{1}
$$
The axes can be unspecified, and the same statement holds if the large chord is in a specified neighborhood of radius any fixed power of $\log b$ of each site. Increase the starting index for such a power. A fixed positive multiple of $\epsilon_b$ or its division by a fixed power of $\log b$ is allowed. The global positive term in (1) is charged only **once**, not once per demanded site. It will be used only in estimating a large number of obstructions. At a fixed physical cross section it is small per current time step.

Similarly, put a mark at any of the distinguished centers of [section 2 of the varying integration](shift-calendar-push.md#2-marked-groups-and-summation), indexing centers by sites at its output level $i$. For a specified set of $h$ such sites the probability of at least one mark at every site is at most
$$
                         \exp(C_c V_{\rm phys}- b^{\,0.006} h).      \tag{2}
$$
The estimate also holds for a list of distinct specific incidences rather than sites, including the potential multiplicities per site. Covering labels of the previous level are kept separate from these centers. At the initial bare stage we use (1) directly for flags.

## 2. A dense set of tests

For a moment require at least $w/F$ specified distinct faces on a level-$i$ torus of $w$ sites to have chords at least $\epsilon_b/F$, with $F$ denoting fixed powers of $1+\log b$ as in [the integration proof](shift-calendar-push.md). The representation gives the probability bound
$$
                \exp\left(F w-\frac{b^{1/100}}{F} h\right)
                     \le\exp(-b^{0.009} h)                           \tag{3}
$$
for $h$ such faces. Indeed take out the common vacuum. The first row of the cost with its discount is bounded below by $F^{-1}\sum\min(f^2,t f)$ with $t=b^{-1/2+1/100}$. All other short costs, except the remaining nonnegative rows, have absolute log bound $F$ per site on unrestricted fields. The covering sum and small log costs are bounded by the exponential of $2w b^{-M}$. On restricting all links to balls of radius a small multiple of $b^{-1/2}$ about identity the integral is at least $\exp(-F w)$ by the local bounds and the volume of those balls. This proves (3). It also applies on all the shortened tori used below, since they have side at least $cD/2$ at this level. Only at **high density** of tests can the extensive loss be paid this way.

## 3. Disseminating without a divisibility assumption

The dependence cone of one marked face at level $i$ is contained in an original box of radius $n_i F$, including every random choice at intermediate levels. In fact one step has radius at most $C(s_j+4)m_j$ at the finer mesh from level $j$ to $j+1$, by [the exact patch](shift-calendar.md#1-parameters-and-hypotheses-read-from-the-construction). In units of level $i$ the accumulated radii are bounded by
$$
                C\sum_{j\ge i}(s_i+4+j-i)3^{-(j-i)}
$$
using the step bound on $J$. The extra fixed stencil is harmless. One may realize each use of the kernel with independent random variables at sites and bonds, integrating them out to get a nonnegative function on a closed original box. For disjoint cones the marks multiply under this conditional integration. After reflection in an original coordinate plane at a multiple of $n_i$ the mark is the corresponding reflected mark of the same law. This follows from reversal and permutation of paths and tags, the centered offset law, uniqueness of the minimizing choices on their branches and invariance of the Haar noise. One can equivalently reflect the conditional integrations, changing variables on all intermediate patches. These are local identities and apply on the shortened tori too. The position of a reflected base face may move one site relative to the center of the test.

Fix an even integer width $W$ at the current level larger than four times the cone radius in these units, still $\le F$. From the original list keep a fixed-direction sublist on a grid of cells of width $W$ in each direction, retaining at least $h/F$ tests. Indeed reduce neighborhood demands to specified faces by the union bound over at most $F^h$ choices, losing at most another factor $F$ in the number of distinct faces. Use a single direction by pigeonhole. These polynomial factors are harmless in the final exponent. In each axis remove within $W$ of a chosen cut by translating the cut to keep at least half the tests, since the current side is much larger than $W$. Choose centers in a common residue class modulo $W$ along that axis. Retain the cells centered at those sites. They have disjoint interiors in that direction, with possibly unused gaps. Center and boundary coordinates are integral in the current mesh. The cones are strictly inside the cells. This produces the stated product grid, not necessarily tiling a whole period.

For the dissemination estimate work with the **unnormalized marked integral divided by $\exp(V f_\infty)$**, where $V$ is the actual original volume of the current rectangle in the argument. Its log for no marks is between zero and $C_{c/2} V_{\rm phys}$ by [(3) of the physical bound](shift-calendar-pressure.md#1-statements), also on rectangles with each side shortened to at least one half. In the first chosen direction write the integral as the trace of the product of successive marked slab kernels and unmarked gap kernels. Use the usual Wilson transfer with spatial magnetic half factors at each end, dividing out $\exp((\text{transverse volume}) f_\infty)$ at each unit advance. The marks in a slab are the functions just obtained, strictly away from its boundary. The kernels are bounded on compact slice spaces and Hilbert–Schmidt. Reflection reverses a kernel into its adjoint by Haar invariance.

Write $l$ for the current side in level-$i$ units. For each occupied slab take the Schatten exponent $p_*=l/W$. For the gaps use the exponent $l/d$ for total gap length $d$, omitting that factor if there are no gaps. More precisely apply the exponents individually for the separate gap lengths. Their contributions are the corresponding fractions of the unmarked log integral on the same rectangle, by the nonnegative spectrum of the unmarked transfer. The exponents have reciprocal sum one. For each marked kernel $A$ use
$$
          \|A\|_{p_*}\le\|A\|_q,\qquad
             q=2\lfloor p_*/2\rfloor,\qquad
          \|A\|_q^q=\operatorname{Tr}(AA^*)^{q/2}.                 \tag{4}
$$
By the trace Hölder inequality the log integral is bounded above by the sum of those gap prices and $1/q$ times the log integrals on the corresponding new tori, each of new length $qW$ in this axis. They contain $q$ copies of the marks of that slab, alternately reflected. The normalization is exactly the one for the shorter length by its multiplicative definition. We have $l/2\le qW\le l$. The transverse grid and gaps are unchanged, and the copied marks have disjoint cones. No change in the bare coupling has occurred.

Repeat on each of the other three axes for each marked term. In a split the sum of the weighted new mark counts equals the old count. The sum of the weighted new volumes plus the gap fractions times the old volume equals the old volume, because each occupied slab has effective volume fraction $(qW/l)/q=W/l$. Thus all unmarked prices and the final marked bulk prices together are at most $C_{c/2} V_{\rm phys}$, even when the aspect ratios are large. At a leaf the marks are copies of one original cell in a full grid, and their number equals its current volume divided by $W^4$ in level-$i$ units. Their probability is bounded by (3). Summation gives a log bound $C_{c/2}V_{\rm phys}-b^{0.009}h/F$ before restoring the harmless direction and position counts. The unmarked integral in the original normalization is at least one. This proves (1).

## 4. Other marks

Every chart exception and every complementary tag of [the actual choice calculation](shift-calendar-choices.md) forces a fine or noise chord at least $m_i^{-C}$ nearby. A flag forces its specified chord lower bound. If a regular Gaussian partition selects its large part at a group, then some coarse, fine or noise chord in the patch is at least $\epsilon_b$ for all sufficiently late indices. To see the last assertion directly, if all these chords are below $\epsilon_b$, the chart representatives and the ordinary crossing logs are bounded by $F\epsilon_b$ on the patch by the path comparisons. The center $a_c$ has the same bound there by the transported-curvature construction. Inverting the positive $A$ in the coordinate change gives $|\chi|\le F\epsilon_b$ on a smaller patch. Here the tail outside the larger patch costs an arbitrary inverse power of $b$, by the radius $(\log b)^{3/2}$ and the global bound on the dummy variables. But $F\epsilon_b=o(\kappa_m t)$, contradicting selection of the large part. The ordinary chart assertion includes the fact that chart exceptions are then impossible.

For a prescribed list of such incidences therefore choose one of three types of chord witness and a nearby site, with $F$ possible choices per demand. Keep a single type and distinct sites losing at most a factor $F$. For either field use (1), including at $i+1$ since $b_{i+1}\sim b_i$. The noise array has independent entries with tail at most $F b^C e^{-c b \epsilon_b^2}$ by the normalization on a ball and the positive fixed noise coefficient. Use that bound for the third type. Summing the choices proves (2). There is no conditioning of a chord probability on the values of an entire surrounding rough region.


## 5. Even physical periods

On rectangles with sides even integer multiples of $D_N$ the positive volume term in (1) and (2) may be omitted. This also removes it in the [size estimates](shift-ancestry.md) on those rectangles. To see this, first choose the distinct individual faces as in section 3. At level $i$ take $W=m_{i-1}$, the **preceding** block width. It is at most a fixed power of $1+\log b_i$, and it dominates the cone radius $C(s_i+4)$ by [the schedule](shift-calendar.md#1-parameters-and-hypotheses-read-from-the-construction), since $s_{i-1}\ge s_i-1$ and $\log m_{i-1}\ge s_{i-1}^2\log 2$. For odd width place the center at offset $\lfloor W/2\rfloor$ from the left boundary. Reflected copies still have the required clearance. The current period divided by $W$ is an even integer multiple of $D_{i-1}$. Hence $q=p_*$ in every use of (4), and every integral is on the very same torus. Divide throughout by its unmarked integral. Its log cancels exactly because the Hölder reciprocal exponents sum to one. The dense probability bound (3) and the position counts are unchanged. Apply this at each stage, including the bare stage. This observation concerns the probability of obstacles. It supplies no lower bound for opening a long clean interface.

