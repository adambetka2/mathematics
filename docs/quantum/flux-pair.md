# Can an almost degenerate flux multiplet hide a local gap?

[Quantum framework](../../quantum/README.md) · [Thermal recursion](thermal.md) · [Flux alternatives](flux-phases.md) · [Twist removal](twist-limit.md) · [Lean](../../quantum/lean/gromov/quantum/flux_pair.lean) · [Checks](../../quantum/experiments/flux_pair.py)

**Conditional result for the four-dimensional periodic $SU(2)$ Wilson theory.** At one fixed spatial size measure the purity in the vacuum sector and one overlap between electric and magnetic sectors. A small sum of these two defects gives a gap in the vacuum sector on **every larger cube**. The test allows seven other sectors to have energies approaching zero. A second estimate isolates exactly one nearly stationary state in each of eight sectors across the full collection of twisted theories. Only one of the eight occurs in the local vacuum sector.

The estimate starting this recursion is open along weak-coupling refinement. The group and the boundary conditions matter. This is a finite-volume transfer result with a conditional application to a supplied continuum limit.

## 1. Two copies restore axis symmetry

On a rectangular four-torus write $Z(m,k)$ for the Wilson integral with the six twist bits
$$
 (m,k)=(b_{23},b_{31},b_{12},b_{01},b_{02},b_{03})\in\mathbb F_2^3\times\mathbb F_2^3 .
$$
Each bit reverses the plaquette sign on a stack. Use the same probability Haar normalization in all integrals. For the zero-theta Fourier convention see [de Forcrand and von Smekal, Eq. (5)](https://arxiv.org/pdf/hep-lat/0107018#page=2) and their [discussion of magnetic backgrounds](https://arxiv.org/abs/hep-lat/0209149). In time direction zero define
$$
 Z_m^e=\tfrac18\sum_k(-1)^{k\cdot e}Z(m,k)
       =\operatorname{Tr}_{e}T_m^l,
 \qquad Z(m,k)=\sum_e(-1)^{k\cdot e} Z_m^e ,
$$
where $l$ is the time period. The [transfer argument](twist-limit.md#2-a-comparison-in-a-transverse-mirror) gives a positive compact operator with spatial twist $m$. The three temporal twists insert commuting unitary involutions. The Fourier sum is the orthogonal projection to their simultaneous signs $(-1)^{e_i}$. Both arrays are nonnegative. Contractible observables preserve the electric sectors and do not change the spatial background.

All twists have $Z(m,k)\le Z(0,0)$. Indeed, using any incident axis as time removes all twists touching that axis by dropping the signs in the inverse Fourier formula. Repeat on the remaining graph. The strictly positive periodic kernel has a unique positive top eigenfunction, hence the vacuum is in $m=e=0$. Let its eigenvalue for the specified spatial rectangle be $\lambda$. Taking arbitrarily large $l$ with these spatial lengths shows that every sector eigenvalue is at most $\lambda$, by $Z_m^e\le Z(m,0)\le Z(0,0)$. This comparison does not require the other sectors to have a uniform gap.

The neutral trace $Z_0^0$ alone need not be invariant under exchanging time and space. Instead take
$$
 \mathcal S=\sum_{m,e} Z_m^e Z_e^m
 =\tfrac1{64}\sum_{m,k,m',k'}(-1)^{k\cdot m'+k'\cdot m} Z(m,k)Z(m',k').
 \tag{1}
$$
In the second expression the exponent pairs each edge of the first four-vertex graph with its opposite edge in the second. Every permutation preserves that pairing. The signs in (1) are essential. In the first expression every coefficient of a transfer trace is nonnegative. It is the trace on a direct sum of tensor products with the two flux labels interchanged between copies. No electric-magnetic duality of the dynamics is assumed. The formal identities are `transform`, `exchange` and `Binary.paired_exchange` for one choice of time-space swap. Spatial relabeling gives the other two.

For $F_{me}(l)=Z_m^e(l)/\lambda^l$ at any fixed spatial size put
$$
 N(l)=F_{00}(l),\qquad R(l)=\sum_{(m,e)\ne(0,0)}F_{me}(l)F_{em}(l),
 \qquad X(l)=\log(N(l)^2+R(l)).
$$
Both $N-1$ and $R$ decrease with $l$ and satisfy $f(2l)\le f(l)^2$ by summing powers of ratios in $[0,1]$. Also $X(l)+2l\log\lambda=\log\mathcal S(l)$. These are the inputs `Law`. The [Lean proof](../../quantum/lean/gromov/quantum/flux_pair.lean) derives `Thermal.Box` from them, including the squaring inequality after removing exactly one paired vacuum. The construction of the Wilson transfer from the integral is on paper.

## 2. A finite test for physical energies

Fix one integer $t\ge3$ and spatial side $3t$. Write
$$
 \Psi_0=2\log Z_0^0(t)-\log Z_0^0(2t),\qquad
 \epsilon=\frac{\mathcal S(t)}{Z_0^0(t)^2}-1 .
$$
The second measurement uses the 64 twist integrals at time $t$. At $2t$ only the eight temporal twists are needed. Neither measurement needs $\lambda$. The first is minus the log purity of the neutral thermal state. Since $N(2t)\le N(t)$, it majorizes $\log N(t)$. The second is $R(t)/N(t)^2$. Hence
$$
 X(t)=2\log N(t)+\log(1+\epsilon)\le 2\Psi_0+\epsilon .
$$

Suppose, at this coupling and lattice spacing $a$, that
$$
 \boxed{2\Psi_0+\epsilon\le10^{-3},\qquad at\le\tau.} \tag{2}
$$
Write $\kappa=\log(125/98)$. On every spatial cube $n\ge3t$,
$$
 E\ge\kappa/\tau
 \quad\text{for every excited neutral eigenvalue } \lambda e^{-aE}.
 \tag{3}
$$
The same lower bound applies to the **sum** of the energies of any two states with labels $(m,e)$ and $(e,m)$ outside the neutral sector. Each relevant exponential to power $l$ is bounded by $N(l)-1+R(l)$, so `Law.physical` applies. The gap (3) includes zero spatial momentum. For the [time-block correction](refinement.md), a physical block of length $u$ then has reduced inverse norm at most $(1-e^{-u\kappa/\tau})^{-1}$ on that neutral space. The Neumann sum defining this inverse does not by itself have compact support.

On the same spatial cube there is an integer $s$ with $3s\le n<6s$ such that
$$
 N(s)^2+R(s)-1\le\delta,\qquad
 \delta=\exp[-\kappa n/(6t)]. \tag{4}
$$
This is `samples`, obtained by doubling until the spatial side is in the indicated window. In particular $2(N(l)-1)+R(l)\le\delta$ at every $l\ge s$. This controls the total neutral thermal tail at the prescribed time $n$ including multiplicities. Every auxiliary rectangle in this argument must use the same action and coupling.

## 3. Counting the nearly stationary states

The following combines the [finite graph argument](flux-phases.md) with the earlier sample (4). It uses the direct sum of the **eight magnetic backgrounds** with all electric sectors, counting each once. Its top scale is the untwisted $\lambda$. It is a diagnostic of topology. A periodic local vacuum is constructed in only one background.

Put $L=\kappa n/(12t)$ and $\eta=e^{-L}=\sqrt\delta$. Assume $L\ge 2\log 24$. At time $n$ the normalized overlap $R(n)/N(n)^2$ is at most $\delta$. By the graph argument, one of the following families has all eight entries $F_{me}(n)\ge 1-8\eta$.

* On the **magnetic branch** these entries are $(m,0)$ for all $m$. In the graph notation $A_{m0}\ge1-48\delta-2\sqrt{3\delta}$, and $N(n)\ge1$.
* On the **electric branch** they are $(0,e)$ for all $e$. Here $A_{0e}\ge1-8\delta/3$.

The lower bound exceeds $1/2$. For any selected nonzero label its reverse therefore costs at most $2\delta$ **already at time $s$**, by monotonicity and the corresponding product in $R(s)$. This use of the earlier sample removes a possible multiplicity problem. A trace of one at time $n$ alone could have come from many small eigenvalues.

On the magnetic branch, for every $m$ the entire background has budget
$$
 y_m=\sum_e F_{me}(s)\le\sum_e F_{0e}(s)\le 1+15\delta\le1+8\eta .
$$
Here $N(s)\le1+\delta$ and each of the seven other entries in row zero is at most $2\delta$. On the electric branch give each selected sector its own budget $y_e=F_{0e}(s)\le N(s)$ by the positive twist Fourier formula. For $m\ne0$, $F_{me}(s)\le F_{m0}(s)\le 2\delta$ for every $e$.

In each selected sector take its largest eigenratio $r$ and let $z=F_{me}(n)$. With the corresponding budget $y$,
$$
 1-8\eta\le z\le r^{n-s}y,\qquad y\le1+8\eta .
$$
Thus $1-r^{n-s}\le16\eta$. Since $s\le n-s$ and $n\le2(n-s)$,
$$
 \boxed{1-r^n\le32\eta,\qquad y-r^s\le24\eta .} \tag{5}
$$
See `isolate` and its [expanded statement](../../quantum/lean/gromov/quantum/flux_pair/statement_audit.lean). The second inequality rules out a second such eigenvalue in the same budget. All other eigenratios $r'$ anywhere in the direct sum have $(r')^s\le24e^{-L}$. For a nonzero ratio this means
$$
 E'=\frac{-\log r'}a\ge\frac{L}{2as}\ge\frac{\kappa}{8at}\ge\frac{\kappa}{8\tau}.
$$
The first inequality is `remainder_energy`. The eight distinguished energies are at most $-\log(1-32\eta)/(an)$. On the magnetic branch only one is present in the ordinary periodic transfer. On the electric branch all eight are present there, but the other seven cannot be created by contractible local words from the neutral vacuum. Simultaneous suppression of both kinds of normalized pure-flux traces would contradict axis exchange. A statement about energies alone would need control of multiplicities. See `obstruction` and the checks below.

## 4. What this leaves to prove

At $\beta=0$ all twist integrals equal one, (2) has zero cost and the eight states are exactly the eight magnetic vacua. The local theory there has no surviving excitation. At the opposite algebraic endpoint give each of the eight electric sectors in row zero one eigenvalue $\lambda$, with no other positive eigenvalues anywhere. Both pass the paired test. The untwisted thermal defect at the electric endpoint is $\log 8$.

At a fixed coupling the [interpolation between cubes](flux-phases.md#2-interpolating-between-cubes) prevents a late change of branch. There is also a continuation statement that does not involve the mesh or physical duration. On any interval of couplings where each point has $2\Psi_0+\epsilon<10^{-3}$ at some finite $t$, the eventual branch is constant. Indeed at each point one $t$ works in a neighborhood by continuity of finitely many strictly positive integrals. At all sufficiently large $n$ the one-face ratio is then confined to two disjoint intervals uniformly on that neighborhood. Its continuity at each fixed $n$ forces the same branch throughout a connected neighborhood. Eventual constancy in $n$ now gives local constancy in coupling. Such an interval containing zero must have the magnetic pattern. We do not know that the tests cover an interval reaching arbitrarily weak coupling.

For a prescribed continuum trajectory one needs (2) at bounded physical duration uniformly at the couplings **actually used**. To pass to local observables requires separated reflected moment bounds and a dense family of limiting states. With those bounds the [padded slab comparison](thermal.md#comparing-a-finite-temperature-insertion-to-the-vacuum) applies to the positive neutral trace. The [two transverse comparisons](twist-limit.md) transfer its clustering to periodic local correlations. Construction of a nontrivial interacting continuum theory and identification of that local Hilbert space remain separate. The [official problem](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6) also requires every compact simple group.

The standard-axiom Lean replay checks the finite Fourier identity and swap, recursion, conditional energy and trace bounds, the core phase inequalities, the scalar transition estimate and the spectral isolation inequalities. The Wilson realization, full graph case analysis, eight-sector assembly and limiting arguments are paper proofs for review. Run `./verify.sh flux-pair` and `uv run python -B quantum/experiments/flux_pair.py` from `math`.

## Independent finite checks

[The check script](../../quantum/experiments/flux_pair.py) exhausts all 24 permutations and all pairs of six-bit backgrounds. It compares an independent integral and a transfer calculation for the nonabelian quaternion subgroup $Q_8$ on a one-vertex torus at four couplings. Each commutator is central. After the sign transform, a triple of link classes in $Q_8/\{\pm1\}$ survives Gauss projection precisely when the classes on odd links sum to zero. This follows from the nondegenerate commutator pairing on the four classes. The script diagonalizes the resulting matrices, checks the powers of the transfer and tests the constants in (5). These small cells check the conventions. They are outside the box-size assumptions in (2) and do not estimate the continuum seed.
