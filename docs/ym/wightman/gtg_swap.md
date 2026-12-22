# Two-copy gauge tensors and winding around a Wilson torus

[Search registry](gtg_search.md) · [Directional purity](physical_purity.md) · [Gauge tensor geometry](../rigidity/gauge_tensor_geometry.md)

**Paper results.** A positive decomposition of the paired tensors bounds a thermal defect by the probability of a winding loop. For *every* such decomposition at the individual plaquette level, with the original Haar links as legs, the proposed upper bound tends to its worst value on the four-dimensional physical refinement. This failure can be proved using independent gauge frames. I give an exact contraction in which grouping the same tensors before comparing replicas removes the failure. Extending that contraction to the isotropic measure is open.

The ideas of active hyperbonds and replica swapping appear in [Gandolfi on random-cluster correlation inequalities](https://arxiv.org/abs/1804.04247) and [Shen on anisotropic Wilson theory](https://arxiv.org/abs/2611.39042). The observable here is a partition ratio on a double cover. The cancellation is between sectors of two copies of the *same* Wilson integral. There is no average over independent random tensors.

## 1. The target as an exact tensor identity

On a periodic rectangular lattice use normalized Haar measure and $s(P)=1-\operatorname{ReTr}(P)/d$ in a faithful unitary representation of a compact matrix group of positive dimension $r$. Write $Z(T;L_1,L_2,L_3)$ for the Wilson integral with weight $\prod_p e^{-\beta s(P_p)}$. The letter $T$ counts links in time. Keep all couplings identical when gluing. A time cut swapping the two copies produces one time circle of length $2T$. Thus
$$
 \mathcal P=\frac{Z(2T)}{Z(T)^2},\qquad
 1-\mathcal P=\frac{2\operatorname{Tr}_{\wedge^2\mathcal H}
                 ((K^T\otimes K^T)|_{\wedge^2\mathcal H})}
                  {(\operatorname{Tr} K^T)^2}.                             \tag{1}
$$
Here $K$ is the physical one-link transfer with half spatial weights. The identity follows from the trace of the swap and the antisymmetric projection $(I-\mathrm{swap})/2$. For even $T$ one could equivalently use the two-link transfer. In particular $0\le 1-\mathcal P\le1$. The [physical seed](physical_purity.md#1-statement-and-normalization) is $1-\mathcal P\le100/2601$ for $T=2A D_N$, $L_i=2T$, some **fixed** integer $A\ge1$ and the specified nested period and mesh indices. This comparison preserves normalization and all multiplicities.

For each link $e$ let $u_e=(u_e^0,u_e^1)$ and write $S_e$ for exchanging its two components. The paired plaquette tensor is
$$
 W_p=\exp[-\beta(s(P_p^0)+s(P_p^1))].
$$
Its simultaneous exchange of all four legs changes nothing. Consider an arbitrary nonnegative measurable decomposition
$$
 W_p=\sum_{\pi} W_{p,\pi},\qquad
 W_{p,\pi}\circ\prod_{e\in B}S_e=W_{p,\pi}\quad(B\in\pi),               \tag{2}
$$
where $\pi$ runs over partitions of the four incident links. Multiple terms on the same partition can be combined. Conditional on the two ordinary configurations, draw independent partitions with probabilities $W_{p,\pi}/W_p$. Join each block of each partition to its member links in a bipartite graph.

Give each incidence edge the bit indicating whether the corresponding argument of the plaquette crosses the time seam. This uses lifts of faces and links to the infinite temporal cover. Changing a lift flips all incidences at that node, preserving the parity on cycles. Let $\mathcal W$ mean a cycle of odd time winding. Then
$$
                   \boxed{1-\mathcal P\le\Pr(\mathcal W).}               \tag{3}
$$
Indeed expand both integrals by the same partitions, evaluating each summand in the swapped integral on the correspondingly permuted inputs. On a graph with no odd cycle the seam bits are a coboundary. Starting with bit zero on one node in each component and adding edge bits along paths defines consistent node bits. Swap the variables with link bit one, which preserves Haar. Remove the remaining swaps by (2) at the block nodes. Hence the two integrated weights coincide off $\mathcal W$. Positivity of the swapped terms on $\mathcal W$ proves (3). The proof applies to grouped factors if their double-cover tensors really are lifts given by the leg permutations used here. A block wrapping the time circle need not have this property.

## 2. A raw local split is forced to lock the two copies

Call a face *split* if its partition has more than one block. Let $J$ be a set of $k$ vertex-disjoint faces of a single orientation. All four side lengths are even, sufficiently large, and $T\ge\log(2+\beta)$. Then, uniformly in the choice (2) and the volume,
$$
             \Pr(\text{every face in }J\text{ is split})
                 \ \le\ (C_G\beta^{-r/2})^k,\qquad \beta\ge1.          \tag{4}
$$
The reason is a hidden relative gauge rotation. Each split permits at least one nonconstant exchange mask $b$ on the four links. There are seven masks modulo complement. For each mask the sum of all terms permitting it is bounded by both $W_p$ and $W_p\circ S_b$. Consequently
$$
 \Pr(p\text{ split}\mid u)\le
 \sum_b \min(1,W_p(S_bu)/W_p(u))
 \le\sum_b \sqrt{W_p(S_bu)/W_p(u)} .
$$
Multiply over $J$ and fix a choice of masks. For each face choose a vertex where the incoming and outgoing mask bits differ. Apply an independent uniform vertex gauge to the first configuration at that vertex. The original costs are invariant, and the first hybrid product contains precisely one occurrence of that vertex rotation or its inverse. Hence it becomes Haar. No other chosen face sees this rotation. Drop the second hybrid cost and integrate. The numerator costs give a factor
$$
       \left(\int e^{-\beta s(g)/2}\,dg\right)^k
                     \le (C_G \beta^{-r/2})^k.
$$
This follows by the nondegenerate quadratic minimum at identity and compactness. For the denominators it suffices to show in a single copy
$$
                 \mathbb E e^{\frac\beta2\sum_{p\in J}s(P_p)}
                    \le C_G^k.                                      \tag{5}
$$
The [chessboard proof for one orientation](shift_walls.md#3-periodic-fields-at-the-given-couplings) applies on even rectangles. For clarity, changing a marked coupling to $\beta/2$ gives the left side as a partition ratio. In an axis of the face use site reflections and in a perpendicular axis use link reflections. In the latter case the crossing plaquettes remain unchanged and the kernel for crossing parallel links is positive by the tensor power series of the exponential of their real matrix inner product, after absorbing crossing transports by vertex gauges. Reflection Cauchy gives the geometric-mean bound on repeating either half. Normalize by the geometric mean of the repeated-layer integrals. Both mirrored halves of any maximizing pattern must maximize. Reflecting at the start of a longest run of identical layers extends it until a constant pattern occurs. Applying this in each axis bounds (5) by $(Z_{\rm half}/Z)^{k/V}$ with $V=T L_1 L_2 L_3$, where all faces of that orientation have halved coupling. The argument needs no power-of-two assumption.

In temporal gauge let $B=V/T$ count the seam links. Dropping every cost except the temporal faces off that seam and successively integrating Haar gives $Z_{\rm half}\le e^{C_G V}\beta^{-3(V-B)r/2}$. Restricting the $3V+B$ remaining links to identity balls of radius $c/\sqrt\beta$ gives $Z\ge e^{-C_G V}\beta^{-(3V+B)r/2}$. The leftover $2Br\log\beta$ is $O_G(V)$ by the size assumption. This proves (5). Use it in both copies and absorb the seven choices to prove (4). The decomposition itself need not be gauge invariant.

## 3. Winding is then overwhelmingly probable

Take just one time–space plane of faces of dimensions $T$ and $L=L_1$. Call an unsplit face open. Nearest-neighbor open faces share a link. A circuit of these faces around time with odd winding therefore gives an odd closed walk in the incidence graph, which contains an odd cycle. On the absence of such a circuit the seam cocycle on the graph of face centers is exact on open-open edges. Extend the vertex bits arbitrarily to the other sites. Subtract their coboundary from the seam on the full square grid. The remaining cocycle is supported on edges incident to a split face and still evaluates to one on a time cycle.

Its dual is an even edge set, decomposable into simple cycles, at least one winding oddly in space by the mod-two intersection number with a time circle. Its length $l$ is at least $L$. For a fixed such cycle choose a split endpoint for each crossed edge, at most $2^l$ choices. There must be at least $l/4$ distinct split faces, since each has four grid edges. Color face centers by their two coordinate parities. The largest color gives at least $l/16$ vertex-disjoint faces. Use (4) and at most $4TL\,3^{l-1}$ choices of the directed cycle. In particular, for $\beta$ large enough,
$$
 1-\Pr(\mathcal W)\le
       4TL\,\frac{\zeta^L}{1-\zeta},\qquad
       \zeta=6(C_G\beta^{-r/2})^{1/16}<1.                              \tag{6}
$$
At the required aspect ratio $L=2T$ this tends to zero on the physical trajectory. Thus **every raw positive partition split of type (2) fails the seed test (3)**. This is a lower bound on a proposed upper bound. It gives no lower bound on the actual thermal defect. In particular a genuine gap is perfectly compatible with (6).

## 4. An exact separation of the two effects

Keep just orientations $01$ and $23$ at coupling $\beta$ and set all others to zero. This is a four-dimensional control with decoupled two-dimensional sheets. For $SU(2)$ and half trace write $c_j=I_j(\beta)/I_1(\beta)$ for representation dimension $j\ge1$. With the extensive one-face scalar removed, the periodic two-dimensional integral of area $H$ is
$$
                 Q_H=\sum_{j\ge1}c_j^H.
$$
Indeed expand each normalized face in $j c_j\chi_j$. Haar orthogonality locks adjacent representations and supplies $1/j$ per edge, while color summation contributes $j$ per vertex. The net dimension power is the Euler characteristic zero. This is the exact GTG contraction of the entire sheet. The $23$ sheets cancel from the ratio. Hence
$$
 1-\mathcal P=1-\left(\frac{Q_{2H}}{Q_H^2}\right)^{L_2L_3}
      \le\frac{2L_2L_3}{e^{H u}-1},\qquad
 H=T L_1,\qquad u=\operatorname{arsinh}(3/(2\beta)).
$$
The [Bessel ratio estimate](shift_anisotropic.md) gives $c_j\le e^{-(j-1)u}$, and $1-x^{-2}\le2(x-1)$ for $x\ge1$. For the same sizes and $\beta$ growing logarithmically this defect vanishes. Yet the plane argument above still forces $\Pr(\mathcal W)\to1$. To check (5) for this control on a single $01$ sheet, fix temporal gauge on that sheet. The numerator and denominator use $H-L_1$ and $H+L_1$ factors of $\beta^{-r/2}$ respectively, with the same restriction on $T$. Chessboard on the sheet proves the bound, and other sheets cancel.

Thus even in a model admitting an explicit contracting representation, taking a positive local exchange bound before Haar integration can lose the entire signal. For the isotropic case one must deal with the singlet multiplicities when the other four orientations join these sheets. The single-sheet computation does not justify replacing the neighboring plaquettes by a heat kernel or ignoring coincident color channels.
