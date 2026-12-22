# A local comparison on unrestricted compact-group fields

[Two-form contraction](shift_face_lift.md) · [Earlier small-tube argument](shift_block_energy.md) · [Thermal problem](shift_edge.md)

We give the nonlinear counterpart of (3) in the two-form calculation. It works at arbitrary plaquette angles. This is a deterministic action estimate, before integrating the fields. In particular it deals with a rare large fine plaquette in the presence of a much larger number of small ones. The error away from it has a local cubic bound. The error on the large fields consumes a small fraction of a **linear** cost there.

This construction uses ideas from the [published block frames](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Patch.lean) and [clipped two-form action](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/PathActions.lean). The prediction, extension of the metric, costs, and estimates below are specified separately. This is an auxiliary integral for the original Wilson weight.

## 1. A local rule for all fine fields

Use the $m$-blocks of [the Fourier calculation](shift_block_fourier.md). Write $f(P)=\|I-P\|$ for the chord in the normalized representation metric. Inside $B_y$ choose a frame $h(x)$ from the center to $x$ with $h(my)=1$. Write $D(h)$ for the mean chord of
$$
          h(x)\, U[x\to z;\pi]\, h(z)^{-1}
$$
over two independent uniform vertices $x,z$ and all coordinate orders $\pi$ for the path. One can choose local frames with
$$
           D(h)\le C m^{-2}\sum_{p\subset B_y} f(U_p) .              \tag{1}
$$
Here and in the coarse prediction estimate $C$ is independent of $m$.

For an axial frame from a uniformly random pivot $a$ with fixed coordinate order, normalize by a common left rotation to get the required value at the center. The loop in $D$ is the product along a triangle of coordinate paths with endpoints $a,x,z$, up to conjugation. Reorder the coordinate runs in this loop, then cancel runs along each axis. There are a bounded number of rectangles swept in the interchanges. Their transverse positions in the two remaining directions are coordinates of $a,x,z$ with independent uniform distributions. Consequently each fixed face has probability at most $C/m^2$ of occurring, proving (1) on average over pivots. To keep this argument literal one can group runs in axis order by adjacent interchanges without interchanging runs of the same axis. In each coordinate the three runs stay in their original order, so all intermediate coordinate values lie in the block.

For use near the flat field take the unique frame minimizing the mean of the **squared** chords. This branch is analytic. At flat field the minimum is zero with the center pinned, and the Hessian is positive by the complete-graph sum of squares. Compactness at fixed $m$ and the implicit function theorem give the claim near every flat field. We include the $L^1$ estimate for this choice. Gauge transform by an axial frame satisfying (1), so that the mean chord of the connectors themselves is bounded by the right side. When all the plaquettes are sufficiently small depending on $m$, every connector in these coordinates is uniformly close to identity. The minimizing frame is close to a constant and we can rotate it on the left so that its logs $X_x$ have mean zero, by the implicit function theorem at a constant frame. All vertex variations are stationary even though we started with a pin, by the common left symmetry. Differentiating the squared chord objective at site $x$ now gives
$$
 \left|X_x-\operatorname{avg}_z X_z\right|
   \le C\operatorname{avg}_{z,\pi} f(U[x\to z;\pi])
       + C\epsilon\big(|X_x|+\operatorname{avg}_z |X_z|\big)
$$
when the logs and connector distances are below $\epsilon$. Indeed replace each connector in a differentiated summand by identity at the cost of its chord, then take the linear part with the uniform quadratic remainder of the two-link function. Reversal pairs the incoming and outgoing terms. Average in $x$ and absorb the last term. The triangle inequality proves (1).

Off that branch take an axial frame with (1), allowing a larger $C$. Use a smooth probability mixture, with one independent tag per block. In detail the minimum branch can be cut off smoothly using the sum of the squared internal chords, within the neighborhood just proved, with weight one on a smaller neighborhood. On the compact complement of the smaller neighborhood the finitely many strict score tests with twice the axial constant form an open cover. Use a smooth partition of unity subordinate to them. To preserve the gauge and signed-axis symmetries average the weights over vertex gauges and the corresponding finite permutations of the tags. The score conditions are invariant. All positive-probability choices obey (1). Near flat field no fallback is used.

For neighboring blocks form the list
$$
             Y(x)=h_y(x) U[x,x+m e_\mu] h_{y+e_\mu}(x+m e_\mu)^{-1}.
$$
Use as $Q$ the nearest point of the group to the mean of this list when the list is close to constant. It satisfies
$$
    \operatorname{avg}_x\|Q-Y(x)\|
        \le C\operatorname{avg}_{x,z}\|Y(x)-Y(z)\|,
$$
by the minimizing property and the triangle inequality. Off this branch use a member of the list satisfying the inequality, possible by averaging. A smooth finite mixture is obtained just as above, this time using the mean squared pair distance for the two neighborhoods. The choices use independent link tags conditional on the block tags. Under reversal take the corresponding inverse choices. This gives gauge covariance, signed axes and the required locality. The mean pair distance is bounded by the sum of (1) in the two blocks and $C m^{-2}$ times the sum of chords in their union. Indeed compare the two lists by coordinate paths between $x,z$ and their translates. Sweeping a path by $m e_\mu$ gives the same transverse-coordinate count as above. Finally compare the four sides of a coarse plaquette to the four straight lines at a common uniform offset. The lines bound an $m$ by $m$ square. We obtain for **each** allowed prediction
$$
           f(Q_p)\le C m^{-2}\sum_{q\text{ in the four blocks}} f(U_q),             \tag{2}
$$
where the fine squares include crossings between the blocks.

The linearization changes only the endpoint gradient in $\mathcal Q=\mathcal B-d_0 P$. Its potential still has absolute row sums $O(m)$. For clarity, write $a_{xz}$ for the average linear path sum over orders. In the linear least squares equations an unpinned minimizing frame log is $-\operatorname{avg}_z a_{xz}$, up to a common constant. Pinning at the center costs another such average. The [smooth lift](shift_block_fourier.md#4-a-periodic-smoothing-of-the-representative) and the [two-form calculation](shift_face_lift.md) therefore apply unchanged. On the constant Abelian flux of [the determinant calculation](shift_block_loop.md#3-reading-the-coefficient-on-a-magnetic-background), the frames commute with that flux by centralizer invariance and uniqueness near identity. Translation changes them by the linear translation gauge. In the formula for $Y$ the two offset frame factors cancel after this gauge, leaving the center flux and the straight line phase odd in the transverse offset. The same nearest projection thus gives the constant coarse flux.

Use **full** Wilson noise $V_E Q_E^{-1}$ of density proportional to $\exp(-b f^2/2)$ per coarse link, with $b$ the current kinetic coefficient. There is no cutoff of the noise in this argument. All random kernels have total mass one. Write $n_E=f(V_E Q_E^{-1})$ and $w_E=X(V_EQ_E^{-1})$ with $X$ the orthogonal projection of $P-I$ onto the represented Lie algebra. Thus $|X(P)|\le f(P)$ with first derivative identity, and $f(P)^2-|X(P)|^2=O(f(P)^4)$ by orthogonality and Taylor at identity.

## 2. A cost and its dual tests

Choose a fixed $a>0$ strictly below the two lower metric bounds in (1) of the two-form note. Put
$$
       R=\binom{\sqrt a I}{(G-aI)^{1/2}},\qquad R^\dagger=G^{-1}R^* ,
$$
and similarly for $G'$. These rectangular factors replace the square factors there. The needed coisometry now has four blocks
$$
     D_1=R' S R^\dagger,\quad D_2=R'd_c,\quad D_3=R'J,\quad
                       D_4=I-R'(R')^\dagger.
$$
Indeed $R^*R=G$ and $D_4$ is the projection onto the unused row space, giving $\sum D_iD_i^*=I$. The pointwise bound on $D_1$ is still $C m^{-2}$ times an exponential in block distance. All bounds below use a fixed input class as in the two-form note. The spatial decay exponents in block units can be taken fixed as $m$ grows.

For all matrix kernels between different bases use the adjoint transport along fixed short coordinate paths with a signed-axis compatible average. Coarse-to-coarse transport uses $V$, fine-to-fine uses $U$. For $D_1$ one may go from the fine site to its block center with $U$ then to the coarse output with $V$. Use the actual adjoint matrix for reverse actions. Truncate the kernels at range $r$ in their own units with weighted discarded row and column tails $O_m(\delta)$, for instance $r=C_m(1+|\log\delta|)$. Use the identity coefficient without truncation. Denote the transported truncated matrices in these formulas by the same letters. Products such as $D_1$ are formed **before** transporting. Identities at the flat field are thus valid with an $O_m(\delta)$ error. One may also work with the full kernels, $\delta=0$, with the estimates below read in weighted form.

For small $t>0$ take $h(z)=h^{\rm sm}_{At}(z)$ a smooth convex radial cost, quadratic $|z|^2/2$ through $|z|=At$, linear beyond $2At$, with $|h'|\le 2At$. For example take a smooth radial second derivative between zero and one with the corresponding plateaus and integrate twice from zero. It obeys
$$
   h(z)\ge \langle p,z\rangle-|p|^2/2\quad(|p|\le At),\qquad
   h(z)\le\langle h'(z),z\rangle-|h'(z)|^2/2 .
$$
The second inequality follows by evaluating the convex conjugate at the test point $h'(z)$ in the primal variables, since $h(v)\le |v|^2/2$. Choose $A$ sufficiently large and fixed relative to the row bounds, so that the cost below is quadratic on fields with chords at most $4t$. For a field $U$ put
$$
 \begin{split}
 u&=R X(U),\\
 E_G(U)&=\sum_q h(\sqrt a f(U_q))+\sum_q h(u_{2,q}),\\
 E_G^\Lambda(U)&=E_G(U)-\gamma t\sum_{q\in\Lambda} f(U_q).
 \end{split}                                                         \tag{3}
$$
Here $X(U)$ is the array on faces and $\Lambda$ is **any** subset of faces of chord at least $t$. Use a small fixed $\gamma>0$. We have $E_G^\Lambda\ge c\sum\min(f^2,t f)$ just from the first row. No Lie logarithm at a distant group element is required.

Let $u'=R' X(V)$, $z=h'(u')$ separately on each color vector, and put $p_i=D_i^* z$. We have
$$
                |p_{1,q}|\le C t/m^2,\qquad
                |p_{i,x}|\le C t\quad(i=2,3,4).
$$
Use large $m$ so that $|p_1|\le At$ and $|p_1|\le\sqrt a\,t/8$. The following slacks are nonnegative:
$$
 \begin{array}{ll}
 L_{1,q}=h(\sqrt a f(U_q))-\langle p_{1,1,q},u_{1,q}\rangle+|p_{1,1,q}|^2/2,
       & L_{2,q}=h(u_{2,q})-\langle p_{1,2,q},u_{2,q}\rangle+|p_{1,2,q}|^2/2,\\
 L_{3,E}=n_E^2/2-\langle p_{2,E},w_E\rangle+|p_{2,E}|^2/2,
       & L_4=(\|p_3\|^2+\|p_4\|^2)/2,\\
 L_{5,y}=\langle z_y,u'_y\rangle-|z_y|^2/2-h(u'_y) .
 \end{array}                                                       \tag{4}
$$
The entries making up $L_4$ may be kept separately. We write $L$ for their total together with all the other slacks. Uniformly,
$$
 L_{1,q}\ge c_0 t f(U_q)\quad(f(U_q)\ge t),\qquad
 L_{3,E}\ge n_E^2/4\quad(n_E\ge C_0 t).
                                                                    \tag{5}
$$
For the first use the tangent to the scalar cost at $\sqrt a\,t$, for the second take $C_0$ sufficiently large.


## 3. Exact residual and all-field bound

For any two flag sets as in (3) there is the **identity**
$$
 \begin{split}
 E_G^\Lambda(U)+\tfrac12\sum n_E^2-E_{G'}^{\Lambda'}(V)
 = L-\gamma t\sum_{\Lambda} f(U_q)+\gamma t\sum_{\Lambda'} f(V_p)
                                      +\sum_y e_y,\\
 e_y= \langle z_y,(D_1u+D_2w-u')_y\rangle
          +\tfrac12\langle z_y,((I-\sum_i D_iD_i^*)z)_y\rangle
          -\Delta_y,\\
 \Delta_{1,p}=h(\sqrt a f(V_p))-h(\sqrt a|X(V_p)|),\qquad \Delta_{2,p}=0 .
 \end{split}                                                       \tag{6}
$$
This follows by expanding the squares. Use a single $y$ for a coarse row and absorb the fixed number of rows per site in estimates.

For every set $Y$ of these rows the errors satisfy, after increasing $m$ and taking $t$ small,
$$
 \sum_{y\in Y}|e_y|
   \le \tfrac14\sum_{\substack{q\in Y^+\\ f(U_q)\ge t}} L_{1,q}
       +\tfrac14\sum_{\substack{E\in Y^+\\ n_E\ge C_0 t}} L_{3,E}
       + C_m |Y|(t^3+\delta t^2).                                   \tag{7}
$$
Here $Y^+$ only needs to include terms within $C(r+1)$ coarse steps when using the truncations. The estimate is valid on tori of injectivity radius larger than this multiple of the range in the respective units. With infinitely many displacements on a quotient one must also include the exponentially small errors from patch comparisons, or use (7) on the cover.

We give details, since a bound with $C_m$ in place of the first fraction in (7) would not suffice. Use the local positive average
$$
     \xi_y=m^{-2}\sum_q e^{-\nu\,{\rm dist}(y,q/m)} f(U_q)
                  +\sum_E e^{-\nu\,{\rm dist}(y,E)} n_E
$$
with fixed sufficiently small $\nu>0$, summing only within the indicated range. We claim the two estimates
$$
  |e_y|\le C t\,\xi_y+C_m\delta t^2,\qquad
  |e_y|\le C_m(t\xi_y^2+t^2\xi_y+\delta t\xi_y+\delta t^2).           \tag{8}
$$

For the first, the chord of each coarse face is bounded by (2) plus the four noise chords. The fine and coarse row factors are uniformly exponentially summable, and the lift from a fine face costs $C/m^2$ even after the fine convolution, in units of the coarse exponential. The term in $\Delta$ is bounded by $C t f(V_p)$. The defect $I-\sum D_iD_i^*$ at flat fields costs $C_m\delta$. In an arbitrary field it also costs $C_m\xi_y$ in row sum. To see the latter, transport the terms with the same endpoints into common frames. Every path discrepancy of length $k$ in block units is $O_m((1+k)^C e^{C\nu k}\xi_y)$ by comparing the links in a coordinate tree gauge on a ball containing the paths. This estimate follows from the same argument as the small-field comparison below. Summing with the exponential weights gives the asserted row sum. Thus that term contributes $C_m t^2(\xi_y+\delta)$, with the extra $t$ allowing the first constant in (8) to be independent of $m$.

For the second, the untruncated first-order term of $D_1u+D_2 w-u'$ vanishes by (1) of the two-form calculation. The nonlinear remainder is bounded by $C_m\xi_y^2$ and the truncation in this comparison costs $C_m\delta\xi_y$. Here is an explicit justification of the use of a common linear term. In a coordinate tree gauge based at the fine center for $y$, each fine link at distance $k$ blocks from the center differs from identity by at most $C_m(1+k)^2 e^{C\nu k}\xi_y$, by elementary square interchanges. When this bound on a block enlarged by a fixed number of neighbors is below a fixed small number depending on $m$, the smooth branches are used and the coarse links are within a fixed multiple, depending on $m$, of this same bound by the frame formulas and the noise. At larger values the chord bound 2 suffices. Use bounded logarithms in this gauge for linearization, agreeing with the small logs near identity. Each local prediction, chord projection or change of transporting frame differs from its affine Taylor polynomial by $C_m(1+k)^C e^{2C\nu k}\xi_y^2$, even at larger values by boundedness there. A path product costs only additional powers of the length by expanding to first order with a telescoped remainder. Thus every summand of the linear comparison uses the same link arrays. For the untruncated linear identity one may set the linear inputs to zero outside the enlarged patch. Increase the patch by the fixed stencils of the link differentials. The weighted discarded tails pay for the truncation, choosing $\nu$ small relative to the row exponents. The same argument gives the asserted bound on the defect in the preceding paragraph. Finally $0\le\Delta_{1,p}\le C t f(V_p)^3$ by the chord comparison and the uniform derivative bound. This proves (8).

Choose a fixed $K\ge C_0$ large and split $\xi_y$ at $f=t$ on fine faces and $n=Kt$ on the noise. The low part is bounded by $C_{m,K}t$. Where the high part is at most that bound use the second estimate of (8). Else use the first with twice the high part. Summing in $y$, the two high contributions are at most
$$
    (C/m^2)\sum_{q\in Y^+,\, f\ge t} t f(U_q)
        +(C/K)\sum_{E\in Y^+,\, n\ge Kt} n_E^2 .
$$
The exponential has bounded sum **over coarse sites** at each fine face. Choose $K,m$ large using (5), which proves (7). The order of these choices is possible because the constants $c_0,C_0$ are uniform in $m$.

Take $\gamma<c_0/4$. For example, on a periodic box of coarse volume $v$, (6) gives
$$
 \boxed{\quad E_G^\Lambda(U)+\tfrac12\sum n^2-E_{G'}^{\Lambda'}(V)
       \ge \tfrac12 L+\gamma t\sum_{\Lambda'} f(V_p)
                          -C_m v (t^3+\delta t^2).\quad}              \tag{9}
$$
The **local** form (7) avoids charging the last term over an entire box when only a neighborhood of a defect is compared. It also permits a smaller cap $t$ on the input than on the output, within a factor two. In that case choose $A$ the same, use the output cap in bounding $z$, double the constants for $p_i$ in advance, and take the splitting levels in units of the input cap. The lower bound (9) then uses the actual output discount. In particular $t=b^{-1/2+\epsilon}$ is allowed with $0<\epsilon<1/6$ and a bounded additive change of $b$. For $\delta\le t$ the good error per site in the exponent is $O_m(b t^3)=o(1)$ while the reserve per flag is at least $c b t^2$, which grows by a positive power. The extensive good error cannot be neglected in a quotient of partition functions.

## 4. What the slacks measure at a regular point

In tree coordinates write $U=\exp(a)L(V)$ as in [the chart note](shift_block_chart.md#3-exact-coordinates-and-the-center-of-the-extension). Ignore truncation for the following flat jets. At identity with small $a,v$ for the fine and coarse variations, (4) has as its quadratic part half the sum of squares of the linearized differences $u-p_1$, $w-p_2$, $p_3$ and $p_4$. The scalar replacements in (4) have no quadratic error. For the linearized prediction the sum equals
$$
       \tfrac12\langle a-Zv,M_0(a-Zv)\rangle
$$
where $Z$ is the minimizing lift relative to $L$ and $M_0$ is the tree conditional Hessian. This follows by completion of the square in (6), or by applying (1) to the lifted field. In particular the linearized difference array at $a=Zv$ vanishes entrywise. With $a=Zv+M_0^{-1/2}\chi$ it is an isometry of $\chi$ into the full array. Every coefficient in these maps is exponentially localized in block units with constants depending on $m$. These conclusions use only derivatives at flat field. They do not assert pointwise nonnegativity of the difference of the nonlinear actions without the error in (6).

