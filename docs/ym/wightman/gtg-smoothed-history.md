# A smoothed non-Abelian signal shared with the original Wilson field

20 December 2026 · [Direct approach](../rigidity/gtg-direct.md) · [Direct action bounds](../rigidity/gtg-wilson-interaction.md) · [Running response](shift-running.md) · [Signed link rotations](stress-link-rotations.md) · [Physical target](../status.md)

**Paper argument for review.** On the selected history, a particular smoothed commutator has mean of order $b^{-2}$ and a genuinely mixed part of standard deviation of order $b^{-2}$ at every sufficiently fine scale with effective inverse coupling $b$. After averaging over **all** the random steps down from the original Wilson field, the mixed part retains asymptotically all its variance. Its reflected covariance drops by a fixed fraction over a time comparable to the measurement radius. This proves a short-distance estimate for this family of marks. A gap requires an estimate at arbitrarily late separations for a fixed physical test.

The calculation uses the interior of the pinned construction, including its local integration theorem. It does not follow from the external `Realizes` interface alone. The observable uses smeared curvature in a common frame. It differs from both thin boundary loops and deterministic gradient flow. The [Lean module](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_projected_scale.lean) checks the finite color calculation, projection identities and numerical comparison. Sections 2–4 and the use of the history to obtain (10)–(14) are on paper.

## 1. The input and the measurement

Take a fixed compact matrix group with [simple non-Abelian Lie algebra](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Gauge/Lie.lean#L178-L183). Use the inner product induced by normalized real trace. Use the same history, parameters, period and bare Wilson law throughout. At a level $m\le N$ write
$$
 B=\widehat\beta_m=\bar b+\sigma\log D_m,\qquad
 b=\beta_m^{N,p},\qquad \ell=\log B,\qquad
 \delta=B^{-1/2}\ell^{12}.
$$
Here $D_m$ is the inverse spacing. All limits below are uniform in $N\ge m$ and the period index $p$, as $m\to\infty$. The [selected history](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L194-L232) has $b/B\to1$ and $B/2\le b\le2B$. The physical side is at least one. In particular any fixed power of $\ell$ in current links fits well inside the lattice eventually.

Use [the history hypotheses in the running calculation](shift-running.md#2-inputs-from-the-constructed-history), including [`Therm.Poetry`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Therm/Request.lean#L13-L24), and the [gentle block-size bound](shift-calendar.md#1-parameters-and-hypotheses-read-from-the-construction) for the interpolation in section 7. We use two extra pieces of the analysis explicitly.

1. By [`Therm.rare`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Therm/Rite.lean#L63-L71) any given face has chord greater than $\delta$ with probability at most $\exp(-\ell^2)$. The mask threshold exceeds $4\delta$ eventually. The bound also applies at $m=N$.
2. [`Therm.homes`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Therm/Caprice.lean#L58-L66) gives a small expectation for a bounded, locally centered test anywhere on the actual torus. The precise centering conditions are [`Portolan.Attempt`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Therm/CorePatch.lean#L19-L36). Section 3 constructs such a test. In particular there is no assumption about a lower bound for a signed sum of rare activities in a rough exterior.

Let $h$ be a large length in level-$m$ links. For $m<N$ use
$$
                         \ell^{100}\le h\le 2\ell^{102}.              \tag{1}
$$
At the original level $m=N$ allow any $h\to\infty$ up to the upper bound. These powers give room in the estimates and are not intended for numerics.

Choose a nonzero real radial smooth bump $w$ supported in the unit ball of $\mathbb R^3$, with integral one. Choose a smooth nonnegative $v$ supported in $(1,2)$ with integral one. Put $\epsilon=1/\log h$. Use a spatial finite difference of order four in direction 1, with $\nabla_1 f(x)=f(x+e_1)-f(x)$. The discrete weights on space-time are
$$
 \phi_h(x,t)=h^{-2}(h\nabla_1)^4 w(x/h)\ \epsilon^{-1}v(t/(\epsilon h)).
                                                                    \tag{2}
$$
The fourth difference kills slowly varying backgrounds and permits a compactly supported approximation to the inverse Laplacian. This is a signed test. One can translate the positive window by any $\lfloor r h\rfloor$ with $r\ge0$ fixed. The negative window is the time reflection of a positive one.

At every face of type $12$ or $13$ use the [projected curvature](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Gauge/Colors.lean#L169-L176) transported to a common site by coordinate paths inside the spatial and temporal bounding box of that window. Choose paths by translation for different centers and by reflection for the opposite window. Write $F_{ij}$ for this color multiplied by $\sqrt b$. Define
$$
                P=\sum \phi_h F_{12},\qquad Q=\sum \phi_h F_{13}.
$$
Only adjoint-invariant functions of the pair are used as physical readings. One such reading, before normalizing, is
$$
 C_h=\operatorname{price}\big(e^{P/\sqrt b} e^{Q/\sqrt b}
                          e^{-P/\sqrt b} e^{-Q/\sqrt b}\big),\qquad
 \operatorname{price}(g)=1-\operatorname{ReTr}(g)/d_{\rm rep}.
$$
The exponents in this formula do not need $b$. We will also use a subtraction which removes the two separate quadratic responses.

## 2. A local weak-field calculation

Here is the Gaussian claim needed below. For any fixed finite list of windows at times $t_i h+o(h)$ as in (2), express all colors in a common frame along paths of length polynomial in $\ell$ in a box of such size. Then the joint moments of the $P_i,Q_i$ through degree eight converge to Gaussian moments. The two families are independent and each color coordinate has covariance
$$
 K(t_i-t_j)=
 \int_{\mathbb R^3} |\widehat w(k)|^2 k_1^8
       \frac{k_1^2+k_2^2}{2|k|}\,e^{-|k|\,|t_i-t_j|}
                  \frac{d^3k}{(2\pi)^3}.                           \tag{3}
$$
The Fourier convention is $\widehat w(k)=\int e^{-ikx}w(x)\,dx$. In particular $0<K(t)<K(0)$ for $0<|t|<\infty$. At each reflected window pair with zero macroscopic offset in units of $h$, the two copies have the same limit. This last assertion uses **spatial** face indices. A curvature component with a time index can have a contact term in this limit.

We give details of the claim since a weak-field expansion at a fixed number of sites, or the bare coupling asymptotic alone, would not justify (3). Use a coordinate tree on a box of side a fixed power of $\ell$. On the event all its incident plaquettes have chord at most $2\delta$, the links in tree gauge have chord at most $\delta\,\ell^{O(1)}$. Indeed each omitted edge closes a tree loop filled by polynomially many elementary faces, and bi-invariance bounds the chord of the product by the sum of their chords. The same estimate relates any two polynomial-length transports to the root, with the paths chosen here inside the box. In that gauge let $A$ be $\sqrt b$ times the link logarithms. Write $d$ for the forward cubical exterior derivative, $\delta_c$ for its counting-measure adjoint. Taylor expansion in the fixed compact group gives
$$
   \|F\|_\infty\le C\ell^{12},\qquad F=dA+O(B^{-1/2+o(1)}),\qquad
   dF=O(B^{-1/2+o(1)}).                                             \tag{4}
$$
The errors here and below absorb arbitrary fixed powers of $\ell$. They hold on the indicated box, away from its outer layer. The linear coefficient of curvature is the identity by the [color normalization](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Gauge/Colors.lean#L53-L84). Frame changes between transports with the same root change $F$ by $O(B^{-1/2+o(1)})$. Moving the root conjugates all colors and has no effect on a reading. We may transport different windows to a single root for calculating invariant moments. Off the good event, fixed products of these variables are bounded by a fixed power of $B$ and their contributions are smaller than every inverse power by the face tail.


## 3. Integration by parts with a local test

For real 1-forms $a$ and real color-valued 2-form tests $\phi_j$ of support, amplitude and distance from the root at most fixed powers of $\ell$, let $X_j=\langle\phi_j,F\rangle$. Consider a polynomial $g(X)$ of fixed degree and fixed coefficients. Color is included in $a$ and in the inner products. There is a translation-invariant, self-adjoint finite-range operator $M$ on the six face components, acting as the identity on the color factor, such that
$$
 \mathbb E[\langle M d a,F\rangle g(X)]
  =\sum_j\langle d a,\phi_j\rangle\,\mathbb E[\partial_j g(X)]
       +O(B^{-1/2+o(1)}).                                           \tag{5}
$$
This is local. The displayed expectations are taken in the actual level-$m$ law. We may choose $M=I$ at $m=N$.

**Making a legal test.** By linearity take $a$ supported in one link direction. Choose the tree by traversing this direction first from a corner outside the test support, then the others. All tree links of that direction are outside the support. Rotate the selected links on the left by $\exp(sa_e/\sqrt b)$ in this gauge. At fixed tree this is Haar translation of the selected links. At $s=0$ write $\partial_a$ for its derivative. In the tree frame $\partial_a F=d a+O(B^{-1/2+o(1)})$ in the good region. This holds also for the designated transports, since differentiating a transport costs $B^{-1/2+o(1)}$ before multiplying by the scaled curvature. For a common root inside the box one uses the tree frame based there, translating the corner frame by the tree path. This extra change is fixed under the rotation. On summing the four directional identities, the replacement of the different trees by the designated frame is justified by (4).

Take $q$ much larger than the box and all the following collars, still a fixed power of $\ell$. It is eventually below $B^{10}$. In [the local energy](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Therm/Kiln.lean#L23-L29) the truncation radius $r_0$ is [the square of the cover size](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Therm/Touched.lean#L12), of order $\ell^4$, and the [support radius](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Therm/Kiln.lean#L97-L105) is $O(\ell^6)$. Take the selected edges $X_{\rm act}$ inside the ball of radius $q/8$. Use the indicator threshold $\tau=2\delta$ in `Attempt`. Put a smooth cutoff $\chi$ on all elementary faces in the ball of radius $3q/4$, equal to one for chords up to $\delta$, zero for any chord at least $3\delta/2$. For example take a product of cutoffs on squared chord divided by $\delta^2$. Its derivative in the scaled directions has size at most a fixed power of $\ell$ and is supported on the rare transition event.

Split the local energy used by `essence` into the terms anchored within $q/2$ and the remaining terms, all of which are unchanged by the selected rotations. On the cutoff support every inner term sees only healthy faces. The [kept predicate](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/PathActions.lean#L197-L214) there is one because the distant right-hand side already exceeds two. Indeed the relaxation is at most a fixed power of $\ell$ by the calendar, and $q$ dominates this power times $\log B$. All inner masks are one. Write this inner energy as $A_0+E_0$, separating the truncated path action from the remaining truncated regular activities. By [the absolute activity bound](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Activities.lean#L96-L116) and the [calendar allowance](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L65-L77),
$$
                              |E_0|\le B^{-11/10+o(1)} .
$$
For $A_0$ one may use the smooth unmasked path formulas on this support. The sums and their first derivatives converge absolutely by the length budgets. No derivative of $E_0$ is needed.

Use the following test, divided by a fixed power of $\ell$ large enough to give a unit bound,
$$
        e^{E_0}\left(\partial_a(\chi g)-(\chi g)\partial_a A_0\right),
                                                                    \tag{6}
$$
with value zero outside the cutoff region. It is measurable and uses only edges with both endpoints in the $q$-box. Multiplying by `essence` cancels $E_0$. At fixed exterior, every threshold indicator that could change is one on the support of the differentiated expression. All other indicators and the outer energy are constant in the selected variables. Thus the active Haar integral is a constant times the integral of $\partial_a(\chi g e^{-A_0})$, equal to zero. This also covers a zero exterior factor. In particular the test satisfies the pointwise `lands` requirement, including atypical exteriors. The polynomial bound on (6) follows from the estimate on $\partial_a A_0$ below.

Apply `Therm.homes` with its integer exponent 10, remove the harmless $e^{E_0}$ factor and discard the cutoff errors by `Therm.rare`. For the leading terms on the right and left of (5), using full expectations costs less than any inverse power of $B$. At $m=N$ one can instead integrate the ordinary Wilson density by parts on the entire torus. This uses the same tree change and just the face tail for the expansion.

**The quadratic form.** In the healthy region expand [the path energy](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/PathActions.lean#L130-L179) with $F$ as in (4). In the derivative of the direct term one obtains $c_0\langle d a,F\rangle$, since squared chord agrees with squared normalized Lie length to second order. In each row replace the transport by the identity and keep the translated face of the specified type. This gives a linear convolution $R$ with the coefficients and offsets of the truncated row. The derivative of the square term gives $\langle R d a,R F\rangle$. A differentiated transport gives an error $B^{-1/2+o(1)}$ as above. Summing the signed coordinate channels of the action averages the operators $c_0 I+R^*R$ in their respective face conventions, with the corresponding lattice translations for reversed orientations. This defines $M$ on the infinite lattice. Only anchors lying well inside the inner region occur in the derivative. The cubic and quartic terms have at least three powers of the small field, counting a scaled derivative as one, with coefficient $b$ times a subpower budget. The remaining bilinear atoms have coefficient $B^{o(1)}$ without the factor $b$. Their derivatives cost $O(B^{-1+o(1)})$. These estimates give
$$
                       \partial_a A_0=\langle M d a,F\rangle
                                          +O(B^{-1/2+o(1)}).
$$
They justify the size claim in (6) and prove (5).

By the zero-momentum normalization `metric_zero` the *untruncated* matrix symbol satisfies $M(0)=I$. The omission in a truncated row is smaller than every inverse power of $B$ by its exponential weight. Here the width is at least $c/\ell$ and the row budget is $O(\ell)$, by the [stage estimates](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Therm/Request.lean#L13-L24) and [calendar cost](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L80-L111). Replace the symbol at all frequencies by $M(k)+I-M(0)$ to normalize it exactly, an admissible negligible change in (5). Keep the notation $M$. Its range is $O(\ell^4)$ and its coefficient sum in absolute value is $O(\ell^2)$. In particular, with $L=C\ell^6$,
$$
   \|I-M(k)\|\le L|k|,\qquad
   \|\partial^\gamma M(k)\|\le C_\gamma L^{|\gamma|}
                              \quad(1\le|\gamma|\le6).               \tag{7}
$$
No uniform lower bound on $M$ at large momentum is used.


## 4. Extracting the covariance without a boundary assumption

On the infinite unit lattice the symbol of the forward exterior derivative is wedging with $\zeta=(e^{ik_j}-1)_j$. Put $\Delta=d\delta_c+\delta_c d$, with symbol $|\zeta|^2$, and let $\Pi=d\delta_c\Delta^{-1}$ on 2-forms, the projection onto exact forms. There is no zero mode in the tests used for the construction below. Take one of the translated single-component weights in (2), including its chosen color coordinate, as $\phi_0$. Iterate 32 times,
$$
 a_j=\delta_c\Delta^{-1}\phi_j,\qquad
 b_j=d\Delta^{-1}\phi_j,\qquad
 \phi_{j+1}=(I-M)\Pi\phi_j.
$$
Thus $\phi_0=M d\sum_{j<32} a_j+\delta_c\sum_{j<32} b_j+\phi_{32}$. At $m=N$ one step suffices. We truncate $a_j,b_j$ at max-distance
$R=(h+\ell)^{24}$ from the origin of the windows. The following bounds explain why this still works for the moment calculation.

For $j\le32$ write $u_j=(L/h)^j$ at a blocked level. At the bare level take $u_0=1$, $u_j=0$ for $j>0$. There is a fixed $C$ such that
$$
 \begin{split}
 |\phi_j(x)| &\le C(1+\log h)^C h^{-2} u_j(1+|x|/h)^{-6},\\
 |a_j(x)|+|b_j(x)| &\le C(1+\log h)^C h^{-1} u_j(1+|x|/h)^{-6}.       \tag{8}
 \end{split}
$$
Indeed, in coordinates $\xi=h k$ the smooth spatial and time sums in the transform of $h^{-2}\phi_0$ and their first six derivatives in $\xi$ have arbitrary fixed power decay in $\xi$ up to powers of $1+\log h$. This follows by discrete summation by parts in a coordinate of maximum frequency, using $|e^{ik_j}-1|\ge 2|k_j|/\pi$ on the Fourier cube. Differentiating first puts powers of $x/h$ on the weights. The temporal derivatives of the bump cost powers of $\epsilon^{-1}=\log h$. The fourth spatial difference supplies $(h\zeta_1)^4$, so near zero the derivative of order $p$ is bounded by $C(1+\log h)^C|\xi|^{4-p}$ for $p\le6$. Translation by $O(h)$ preserves these bounds. The projector derivatives are bounded by $C_p|\xi|^{-p}$, and the two inverse derivative symbols by $C_p h|\xi|^{-1-p}$. Each additional factor $(I-M)\Pi$ costs $C L/h$ times $|\xi|^{1-p}$ near zero and at most polynomial growth away from zero by (7). The worst singularity after six derivatives is $|\xi|^{-3}$, locally integrable in four dimensions. Integration by parts through order six is legitimate by excising a ball and sending its radius to zero. The surface terms vanish even at derivative order five. Fourier inversion gives (8).

Consequently $\|\phi_{32}\|_1\le C(1+\log h)^C h^2(L/h)^{32}$ at a blocked level. The discarded tails in the second line of (8) cost $O((1+\log h)^C h^3(h/R)^2)$ in $\ell^1$, before applying the difference operators and $M$. The coefficient sum of $M$ costs at most $O(\ell^2)$ at a blocked level and one at the bare level. At most eight factors of $\ell^{12}$ and seven further factors of $O(h^2)$ are needed to bound the moment error against the fields on the good event. All the indicated products tend to zero by (1). At the bare level, to permit $h$ growing arbitrarily slowly compared with $\ell$, increase $R$ there to $(h+\ell)^{100}$. All radii remain fixed powers of $\ell$ and fit into the `homes` calculation. Off the good event use the preceding rare estimate. The error after dropping the coexact part follows by summation by parts from (4) and $\sum\|b_j\|_1\le B^{o(1)}$.

With $a$ the sum of the truncated $a_j$, the $\ell^2$ norm of $d a-\Pi\phi_0$ is $o(1)$ even after multiplication by any fixed power of $\log h$. For $j>0$ use (8) for $\phi_j$ and $\|d a_j\|_2\le\|\phi_j\|_2$. For the tails use the $\ell^1$ estimate. The case $m=N$ has no correction terms. It follows from (5) for any monomial $g$ of degree at most seven that
$$
 \mathbb E[X_0 g(X)] =
       \sum_j \langle d a,\phi^{(j)}\rangle
                  \mathbb E[\partial_j g(X)] + o(1),                 \tag{9}
$$
where $\phi^{(j)}$ denotes the weight defining $X_j$, as distinct from the recursion index. The coefficients on the right tend to the limits of $\langle\Pi\phi_0,\phi^{(j)}\rangle$. In (9) the coefficients themselves can be kept until the lower moments are bounded by induction.

For completeness, to pass to the integral for the latter inner products change variables to $(k,\omega)=h$ times the lattice frequencies. On bounded sets off zero the symbols converge to the continuous projection and the rescaled Fourier weights to $(ik_1)^4\widehat w(k)$ times a time phase. Uniformly the spatial weights have arbitrary power decay and the time factors are bounded. For the two spatial face types the entries of the projector are bounded by $C|k|^2/(|k|^2+\omega^2)$, so there is an integrable majorant independent of the shrinking window width. The $12,12$ multiplier is $(k_1^2+k_2^2)/(|k|^2+\omega^2)$. The $13,13$ integral is the same by symmetry. The $12,13$ integral is zero by oddness of the product $k_2 k_3$. Integrating the time frequency gives (3). Equation (9), starting with $g=1$, now gives the Gaussian recursion through degree eight. This proves the claim of section 2.


## 5. Isolating the interaction and averaging the entire history

Set $v_0=K(0)$ and $r(t)=K(t)/v_0$. Let $Z,Z'$ be independent centered Gaussian colors of covariance $v_0 I$. Define a polynomial of two colors and its one-variable averages,
$$
 J(p,q)=\tfrac12\|[p,q]\|^2,\qquad
 J_1(p)=\mathbb E J(p,Z'),\qquad
 J_2(q)=\mathbb E J(Z,q),\qquad \bar J=\mathbb E J(Z,Z').
$$
Use $H=J-J_1-J_2+\bar J$. It has zero conditional mean in either slot for these Gaussians. Both $\bar J>0$ and $V=\mathbb E H(Z,Z')^2>0$. For the latter, a zero polynomial in Gaussian $L^2$ would vanish everywhere. Taking the two-slot difference at $(p,q),(p,0),(0,q),(0,0)$ would then give $J(p,q)=0$ for every $p,q$. Simplicity includes the existence of a noncommuting pair. In an Abelian algebra both constants vanish.

For the measured variables put
$$
          Y_h=C_h-b^{-2}\big(J_1(P)+J_2(Q)-\bar J\big).
$$
All these readings are invariant under a common change of frame. In $L^2$ one has $b^2 C_h=J(P,Q)+o(1)$ and $b^2Y_h=H(P,Q)+o(1)$. Indeed on the good event the logarithm of the group commutator is $[P,Q]/b+O(B^{-3/2+o(1)})$ and the price is half the squared chord. Off the event use compactness, the polynomial bound and the face tail. The same results hold using $B$ in the subtraction and in the scaling of the two colors there, since $b/B\to1$ and the required moments are bounded.

Take two copies at time difference $th+o(h)$ as in section 2. For the limiting Gaussian pair, conditioning the second window on the first gives each color as $r(t)$ times its first value plus an independent centered innovation of covariance $(1-r(t)^2)v_0 I$. The two innovations are independent of each other. Each centered quadratic is therefore multiplied by $r(t)^2$. As $H$ is a linear combination of products of two such quadratics,
$$
 \begin{split}
 b^2\mathbb E C_h &\to\bar J,\qquad b^2\mathbb E Y_h\to0,\\
 b^4\operatorname{Cov}(Y_h^{(1)},Y_h^{(2)})&\to V r(t)^4 .
 \end{split}                                                       \tag{10}
$$
This is where subtracting the marginal terms matters. For the raw commutator the connected limit adds the two marginal variances times $r(t)^2$.

**Normalization check.** Let $d$ be the real color dimension and $c_A$ the scalar in $\sum_{ij} f_{ija} f_{ijb}=c_A\delta_{ab}$ in the given orthonormal metric. Here $f_{ija}=\langle[e_i,e_j],e_a\rangle$. The scalar form follows from simplicity since the Gram operator is self-adjoint and its eigenspaces are invariant ideals. We obtain
$$
          \bar J=\tfrac12 d c_A v_0^2,\qquad
          V=\tfrac34 d c_A^2 v_0^4=\frac3d\,\bar J^2.
$$
Indeed $R_{ijkl}=\langle[e_i,e_j],[e_k,e_l]\rangle$ has squared coefficient norm $d c_A^2$. The mixed polynomial uses $S_{ijkl}=(R_{ijkl}+R_{ilkj})/2$ against products of centered second moments in indices $i,k$ and $j,l$. The difference $R_{ijkl}-R_{ilkj}=R_{ikjl}$ by Jacobi and invariance. Thus $\|S\|^2=3\|R\|^2/4$. The four equal Wick contractions cancel the squared factor $1/2$ from $J$. Lean checks the [color identity](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_projected_scale.lean#L150) and [contraction given these pairings](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_projected_scale.lean#L192). In the fundamental unit-quaternion convention $d=3$, $c_A=8$, so $\bar J=12v_0^2$ and $V=144 v_0^4$.

Let $\mathcal U$ be the entire original Wilson configuration $U_N$, and write $\widehat Y=\mathbb E[Y\mid\mathcal U]$. Use the actual [tag and noise law](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Block.lean#L23-L67), with its [separate normalization](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Block.lean#L124-L153) and [patch radius](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Patch.lean#L37-L47). At each step generate site tags independently conditional on the input. Then generate bond tags independently given those tags and the input, then the separate link noises. The variables needed for a measurement grow in radius by at most $C(J_{i+1}+5)$ in level-$i$ units on passing one level up toward the original lattice. The total additional radius in level-$m$ units is therefore at most
$$
 C\sum_{i=m}^{N-1}(J_{i+1}+5)\,D_m/D_i\ \le\ C'(J_{m+1}+6).           \tag{11}
$$
Use $J_{i+1}\le J_i+1$ and block factors at least three. In particular this is $O(\ell)$ by the schedule. The sum is empty at $m=N$.

For the two windows directly above and below zero, the distance of each from the plane is at least $\epsilon h-O(1)$. All transport paths for an individual reading stay in its own window. Equation (11) gives disjoint sets of random choices, including the frame tags at shared ends within each window. Thus the two readings are conditionally independent given $\mathcal U$. The artificial common frame used to compute moments in section 2 is absent from both invariant readings. The projected observables are ordinary functions of the original Wilson links on their own sides of the plane. They are reflections of each other by [the exact kernel symmetry](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L111-L123).

At zero macroscopic offset (10) gives $b^4\mathbb E|Y_+-Y_-|^2\to0$. Conditional independence gives the [orthogonal projection identity](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_projected_scale.lean#L230)
$$
 \begin{aligned}
 \mathbb E|Y_+-Y_-|^2={}&
  \mathbb E\operatorname{Var}(Y_+\mid\mathcal U)
 +\mathbb E\operatorname{Var}(Y_-\mid\mathcal U)
 +\mathbb E|\widehat Y_+-\widehat Y_-|^2 .
 \end{aligned}
$$
Consequently
$$
 \boxed{\quad b^4\mathbb E|Y_+-\widehat Y_+|^2\to0,\qquad
               b^4\operatorname{Var}(\widehat Y_+)\to V>0.\quad}      \tag{12}
$$
The same argument applies to the raw $C_h$ with its own positive limiting variance. There is no sum of errors over the depth of the history. In particular no derivative of a frame minimizer on a distant bad branch and no assumption of uniform regularity of all earlier fields is needed.

## 6. The actual gain and its time scale

The [finite resampling argument](gtg-window-resampling.md) treats all bounded gauge-invariant functions of the two colors, including discontinuous angular cuts, with an error term measured in ordinary variance. The explicit polynomial below has a sharper limit. The [signed-filter estimate](gtg-projected-filters.md) quantifies the loss for a number of time translates growing with the resolution.

Center the two projected marks by subtracting their common mean. Translate them outwards by $\lfloor t h/2\rfloor$ at the current level, equivalently by $(D_N/D_m)\lfloor t h/2\rfloor$ original links after projection. Denote their original Wilson pairing by $G_{N,p,m,h}(t)$. The cones are again disjoint, so the covariance of the conditional means equals the full covariance. By (10),
$$
 b^4 G_{N,p,m,h}(0)\to V,\qquad
 \frac{G_{N,p,m,h}(t)}{G_{N,p,m,h}(0)}\to r(t)^4 .                    \tag{13}
$$
For each fixed $t>0$ this is strictly less than one. The separation increase is asymptotic to $t h/D_m$ in physical units. At any sufficiently high **fixed** $m$, the uniform bounds for, say, $t=1$ hold for every $N\ge m$ and every admitted period. Thus they also give a positive test at a fixed small physical radius. No limit in $N$ of the individual marks is required to state this.

This argument does not bound the decay for large $t$ at fixed $m$. In fact if one takes the short-distance limit first, (3) and $\widehat w(0)=1$ give $K(t)\sim c t^{-12}$ as $t\to\infty$ by rescaling $k$. The resulting limiting profile is compatible with a zero spectral edge. A proof using (13) as if it held with the same fractional decrease at each successive late placement would use log-convexity in the wrong direction.


## 7. A lower comparison sequence for the GTG step

The [projection argument for Wilson flow](gtg-flow-projection.md) gives another realization of the same size estimate. The [local action response](../rigidity/gtg-mixed-action.md) also resolves the sign between successive weak levels for a different mark.

Let $a=1/D_N$. For any sufficiently small physical radius $R\ge a$ construct the observable above at the following resolution. Write $s_i=(\log\widehat\beta_i)^{100}/D_i$. Eventually $s_i$ decreases to zero, since the mesh ratios are at least three, with successive log couplings asymptotically equal. In the interval $s_m\le R<s_{m-1}$ take $h=RD_m$. The upper bound in (1) follows from the gentle schedule. Below $s_N$ use $m=N$ and $h=\max(h_0,RD_N)$ for a fixed sufficiently large $h_0$. This last convention compares the first few sizes to a common microscopic detector. Its support is within a fixed factor of $R$. Uniform constants for all $h\ge h_0$ in the bare range follow from the joint limit along every sequence with $h\to\infty$ and $m=N\to\infty$. Otherwise there would be failures with both indices arbitrarily large.

Define the measured strength
$$
          \mathcal A(R)=\sqrt{G_{N,p,m,h}(0)} .
$$
By (13), the band for $b$ and $\log h=o(\log D_m)$ there are constants $0<c\le C$ and $0<R_0<1/2$ with
$$
 \frac{c}{(1+\log(1/R))^2}\le\mathcal A(R)
              \le\frac{C}{(1+\log(1/R))^2}
                      \qquad(a\le R\le 2R_0).                       \tag{14}
$$
This holds on the realizing history with its given mesh and periods, whenever $a$ is sufficiently small. The radius in (13) is comparable to $R$ in this statement. The raw mean has the same two-sided order by (10). The mixed reflected amplitude in (14) has the advantage that it survives marginal subtraction and integration back to the original Wilson configuration.

At $R_k=2^k a$, let $k_0$ be the first index with $R_{k_0}\ge R_0$. Use the following certified lower comparison through that index and hold it constant thereafter,
$$
 C_k=\frac{c}{(1+\log(1/R_{\min(k,k_0)}))^2},\qquad
 C_*=\frac{c}{(1+\log(1/R_0))^2}.
$$
Then $C_k\le\mathcal A(R_k)$ up to and including $k_0$, and $R_0\le R_{k_0}<2R_0$. With the spacing coordinate $\beta_{\rm mesh}=\log D_N/c_N$, $c_N>0$, set $\alpha=c_N/\sqrt c$ and $B_0=1/\sqrt c$. We obtain
$$
 \frac1{\sqrt{C_0}}=\alpha\beta_{\rm mesh}+ B_0,\qquad
 C_k<C_*\quad\Longrightarrow\quad
 \frac1{\sqrt{C_{k+1}}}=\frac1{\sqrt{C_k}}-\frac{\alpha\log 2}{c_N}.    \tag{15}
$$
The [comparison proof](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_projected_scale.lean#L323) checks (15) from the lower side of (14). This is a way to use (14) in [the literal existential GTG bridge](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_convexity_bridge.lean#L545). The decrease in (15) is that of a **lower comparison**. We have no adjacent-step sign for the measured amplitude itself. The parameter $\beta_{\rm mesh}$ here records the actual lattice spacing. Equating it to the selected bare coupling would require more than the leading running asymptotic. The comparison can be stopped at any smaller fixed weak radius. It gives no strong-coupling theorem.

The [direct comparison with the late stress state](gtg-smoothed-stress.md) bounds the normalized squared overlap of one such weak-scale vector **from above** by $C B^{-1/6}$. The state can retain its own variance and still detect only a small fraction of a long-time prediction.

The remaining inequality at the first crossing is
$$
 \frac{B_n(t)+(C_A/4)\kappa_n M_n(t)+V_n(t)}{M_n(t)}
                            \ \ge\ \frac{\mu_*}{R_{k_0}} .           \tag{16}
$$
The [numerical implication](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_projected_scale.lean#L378) checks that the same inequality then holds with the larger $R_k$ for every $k\ge k_0$. It must hold along the specified late-time and cutoff choices for every centered nonzero probe in a total family, with a common $\mu_*>0$. One must identify the cutoff indices with the realizing refinement when using the local formulation. On the [single stress route](../status.md#one-physical-measurement), the corresponding goal is a recurring positive fractional drop of the fixed stress pair. Equation (13) concerns a different detector at a time of order its own radius. It supplies neither the comparison in (16) with a late filtered state nor that recurring stress estimate.
