# Local Gaussian coordinates and integration near large fields

[Density to integrate](shift-volume-step.md) · [Unrestricted comparison](shift-face-group.md) · [Stability of the jets](shift-face-stability.md)

Use the notation of the representation. All radii in this note are in coarse block units unless otherwise specified. Fix a large integer $P$, for example $10^3 M$, and take
$$
             r=\lceil C_m\log b\rceil,\qquad
             R=C_*(r+1+\mathcal L_b/m).
$$
Here $C_*$ is a fixed sufficiently large number depending on the finite orders, dimension and $P$. It can be fixed before taking $m$ large. Constants $C_m$ and $A_m$ in $\mathcal L_b$ can then be enlarged successively so that $R/\mathcal L_b$ is as small as required in the summation argument. We may enlarge $R$ by fixed factors in this note, reserved in advance. Errors in jet calculations from truncation can be made $O_m(b^{-P})$ through all the finitely many required lower moments by starting with larger powers. All changes of variables and splitting of the integrand below are exact.

## 1. Coordinates not requiring a global gauge

First integrate gauges independently in each fine block, with the center pinned. It is convenient that the **choice of variables** respect the signed axes, including on an ordinary torus which has those symmetries. Here is an explicit version.

For internal links in a block let $\mathscr H$ be the orthogonal complement to the gradients with zero vertex value at the center. On the quotient by the pinned gauges, $\exp(a)$ with $a\in\mathscr H$ is a chart about the trivial field. Indeed fixing a tree first gives probability Haar on each remaining link by successive Haar changes. The derivative of the map from $\mathscr H$ to these tree coordinates is invertible because it is the quotient by the same gradients. Use the inverse function theorem. The chart and its smooth positive Haar density are invariant under the point group of the block and the common color conjugation. This follows by the uniqueness of the representative in the chart and the invariant inner product on $\mathscr H$. On a small ball use a smooth radial cutoff equal to one on a smaller ball. Outside the inner ball the complementary term can be integrated using actual internal links with product Haar, with weight one minus the chart cutoff evaluated on the quotient and extended by zero for the **chart** term outside its domain. In this alternative give $a\in\mathscr H$ a dummy smooth invariant density of bounded compact support and mass one. Thus the sum of the two integrations is exactly the original quotient integration. The second version is called a chart exception. On a field with all internal plaquettes sufficiently small depending on $m$ it is impossible, by comparing in tree gauge.

Pinned rotations do not change the measure on crossing links or the predicted coarse law. For each crossing in the coarse direction $E$ use $U_e=\exp(a_e)V_E$ in its own chart, with the same two choices (actual Haar and a dummy variable for the exception). Under reversal the new variable of a crossing is $-\operatorname{Ad}_{V_E^{-1}}a_e$ in the reversed frame. Write $a$ for all these variables. Group them into the internal space for each site and the bundle of crossings for each unoriented coarse edge. The spaces, norms and formulas thus transform by orthogonal maps under signed axes. At the base field these maps are fixed permutations with signs and the corresponding linear internal changes. All chart densities have bounded derivatives at fixed $m$ on the supports where they are used. Denote the normal density for the $a$ variables near zero by its constant at zero times $\exp(-j(a))$, where $j$ is a sum of local terms, $j(0)=0$, $j'(0)=0$ by color conjugation. Keep the constant outside all integrals, adjusting the chart-exception densities by the same constant.

Here is a useful implication for the exceptional choices. If all fine chords in two adjacent blocks and their crossings and the corresponding noise chord are small, and the internal representatives are in the chart, every crossing log is bounded by $C_m$ times the maximum of these chords. To see it, the internal links have that bound about identity by the tree comparison and the smooth change to $\mathscr H$. Moving a crossing along internal paths changes it by at most $C_m$ times the largest chord. In these gauges the smooth prediction differs from any one crossing by this same bound by the frame and connector formulas. Include the noise for the estimate against $V_E$. Consequently a crossing exception forces a fixed-size fine chord, a fixed-size noise chord or an internal chart exception. The statement concerns the actual crossing, irrespective of its dummy variable.

## 2. Finite-range centering and the determinant

At the flat field let $M_0$ be the **reference** conditional matrix in the above slice, with noise coefficient one. It has uniform upper and positive lower bounds and exponential inverse rows at fixed $m$. The linear change from the rooted tree used in [the Fourier proof](shift-block-fourier.md#5-the-conditional-inverse) and its inverse are of bounded range. Also bounded positive powers and inverse square roots have exponential rows by holomorphic functional calculus at fixed $m$. We only need an exponent depending on $m$ here. The linear lift on fine links is still the smooth $T^0$ after a pinned gauge correction.

Let $F(a,V)$ be (3) of the representation on the fine field plus the noise cost, in the ordinary small-field branches and **without** the Haar term. In using Taylor coefficients one omits the cutoffs, including the curvature-vector cutoffs. The implicit critical lift has jets based at $(0,I)$ by invertibility of $M=F_{aa}(0,I)$. We take a local center $a_c(V)$ with these jets through order $q+2$ up to $O_m(b^{-P})$. It has support radius at most $R$, uniform derivatives in the lower moment bounds on the good region and value $O_m(t)$ everywhere.

For the construction, $(M-M_0)$ costs $O_m(b^{-3/4})$ in sufficiently many polynomial moments by the flat jet hypothesis and the truncations of the reference. In the inverse expansion about $M_0$ keep a fixed number of terms, larger than $2P+10$, and truncate the reference inverse and each occurrence of the reference Hessian at range $r$ with the requisite accuracy. The error follows by the moment algebra and the Neumann series. Implicit differentiation up to the prescribed order now uses only finitely many contractions, with support radius bounded by a fixed multiple of $r+1+\mathcal L_b/m$. The true jets are equivariant at the base vertices, including adjoint transformation at the tail of a crossing. They can be realized by transported curvature polynomials: for each component subtract the already realized lower jets, then the first remaining homogeneous tensor kills link gradients by differentiating equivariance (the right side is a rotation of lower terms). Fill each link slot at the fixed anchor as in [the local division argument](shift-face-jets.md#3-link-functions-in-place-of-formal-tensors). Apply these linear filling operations to the approximate tensors as well. Since they are applied to an error with sufficient moments, the jets change by at most the stated error. All coefficients can be averaged over constant colors. For signed axes, average the functions including the crossing-frame change, which costs only a bounded extension of the support. Use a smooth cutoff on the curvature vectors beyond $10t$. The displacement and derivative claims follow by the path moments.

Choose $A(V)$ positive definite of finite range, with
$$
       A(I)=M_0^{-1/2}+O_m(b^{-P})
$$
in the required polynomial moments, and uniform positive lower and upper bounds on **all** $V$. For example write $M_0^{-1/2}=c I+D^*D$ with $c>0$ small and $D$ the positive square root of the difference. Transport and truncate $D$ at range $r$, respecting the internal and tail frames. Average the resulting $cI+D(V)^*D(V)$ over signed axes with the orthogonal frame changes on both sides. The coefficients and their fixed derivatives have exponential rows with constants depending on $m$, also when the differentiation sites are included in the diameter. Do the global linear change
$$
                  a=a_c(V)+A(V)\chi .                              \tag{1}
$$
This is used even on the dummy variables. On the support of the integrand $\|\chi\|_\infty\le C_m$. Indeed $a$ has bounded support and $A(V)^{-1}$ has uniform exponential rows by conjugating by small exponential weights, using the positive lower bound. We may include a product of smooth cutoffs in the $\chi$ variables equal to one through this bound and zero from twice the bound. This also legitimizes calculations with absolute weights and partially expanded factors on the enlarged integration domain.

The log Jacobian has a useful exact local expansion. Put $A_s=1+s(A-1)$ and write
$$
              \log\det A=\int_0^1\operatorname{Tr} A_s^{-1}(A-I)\,ds .
$$
For each column of $A_s^{-1}$ solve instead on a ball of radius $r$ about that column using the principal compression, extending by zero. Write $B_s$ for this collection of columns. Both exact and compressed matrices have the same uniform lower bound before inversion. By exponential conjugation the entries of their inverses decay exponentially uniformly. In $W_s=1-A_s B_s$ only rows beyond the ball contribute, and the entries have exponentially small row and column sums. The same holds for any fixed derivatives: insert factors by differentiating $D^{-1}$ as $-D^{-1}(\partial D)D^{-1}$, and use the connected indices between the center and the exterior. Thus $W_s$ costs $O_m(b^{-P})$ in the required weighted rows and derivatives. Use
$$
                   A_s^{-1}=B_s\sum_{n\ge0} W_s^n .                \tag{2}
$$
The zeroth term of the trace has an anchored expression of radius $O(r)$, with uniform lower moments of its derivatives. Every further term is a sum of products along closed chains, each factor reading a ball of radius $O(r)$. The absolute row bounds give total cost at a fixed site at most $C_m (1+\log b)^C(C_m b^{-P})^n(1+n)^{C}$ through the fixed derivatives. This supplies an exact list of extra small interactions to the summation proof. No volume-dependent determinant is replaced by the determinant on the cover.

## 3. Regular regions

Fix a small $\kappa_m>0$. Use a smooth radial partition at each $\chi$ group with regular weight one through $\kappa_m t$ and zero beyond $2\kappa_m t$. First consider the regular chart, $|\chi|\le 2\kappa_m t$ per group and all coarse chords at most $8t$ on the required neighborhoods. Then the fine chords are at most $t/2$ and the chart and prediction branches are the ordinary ones. This holds for sufficiently large $m$ and $b$. Indeed the first derivative of the center gives the reference minimizing lift with an $O_m(b^{-3/4})$ perturbation in fixed lower moments. Its curl costs $C/m^2$ by the smoothing bound, using a local coarse coordinate tree in which logs grow at most quadratically times the maximum chord. All nonlinear errors cost $C_m(1+\log b)^C t^2$ on the patch. The added fluctuation costs at most $C_m\kappa_m t$ by (1). Choose $m$ for the first bound and then $\kappa_m$ and $b$ for the others. Tree gauges may be extended in any way outside the neighborhood when testing a local expression. The internal chart density and the prediction mixture are now exactly their smooth near-identity versions.

Use the slacks $L_i$ in (4) of [the group proof](shift-face-group.md#2-a-cost-and-its-dual-tests), with $i$ running through the rows at sites, faces and bonds in all channels. On these regular neighborhoods,
$$
       L_i=\tfrac12|(P(V)\chi)_i|^2+O_m((1+\log b)^C t^3) .          \tag{3}
$$
Here $P(V)$ is obtained by transporting the linear isometry in section 4 there, in the current slice with the reference matrices, and truncating its exponential tails at $r$. In the slacks arising from a scalar chord correction or identically zero at quadratic order use a zero row. The range is $O(r)$, and
$$
      P(V)^* P(V)-I=O_m((1+\log b)^C t)
$$
in absolute row sum on patches of regular $V$. Compare the transports in coordinate tree gauge, or by the loops of the products as in (8) of the group proof. Formula (3) follows by Taylor expansion of the differences before squaring. In the linearization at the actual center the discrepancy from the reference costs $O_m(b^{-3/4}(1+\log b)^C t)$, smaller than $t^2$. The scalar chord excesses start at degree four. These estimates apply per patch. They do not require any restriction outside the patch.

## 4. Paying for each exceptional group

The distinguished centers are as follows, in coarse units:
* a flag on the output or input, including each member of an inventory,
* a chart exception or a nonsmooth-branch tag (meaning a tag outside the ordinary branch),
* a nonregular choice at a $\chi$ group.

In the tag convention the nonordinary branch has support separated from the flat neighborhood. It can only occur at a fixed-size fine chord in the patch. The smooth choices may be combined on the regular branch. An incidence is counted once per group, tag or face. At most $C_m$ incidences occur at any block.

Every such center has, within $R$ after a fixed enlargement, one of
$$
 \begin{array}{ll}
 \text{an output flag}, & L_i\ge c_m t^2 .
 \end{array}                                                       \tag{4}
$$
The only case needing proof after (5) of the group note and section 1 above is $|\chi_y|\ge\kappa_m t$. Suppose on the neighborhood there are no output flags and every slack is less than $c_m t^2$. Then $f(U)<t$ and $n<C_0t$ there, by (5), and the coarse chords are at most $2t$ by the flag support. All the ordinary chart and tag conditions hold, and $a=O_m(t)$ by the crossing comparison and the internal chart. The inverse of $A(V)$ in (1), with the uniform global bound outside, now gives $|\chi|\le C_m t$ on a slightly smaller ball by exponential decay. Take $C_m$ in $r$ sufficiently large. On that ball the linearized differences in (3) cost at most $C_m\sqrt{c_m}t+O_m((1+\log b)^C t^2)$: use the individual squares in the slacks where the input costs are quadratic. Their thresholds $A t$ were chosen to include all such inputs. The output costs are quadratic as well. Apply $P(V)^*$ at $y$, using the row comparison following (3), to contradict $|\chi_y|\ge\kappa_m t$ by taking $c_m$ small. The comparison only uses a ball of radius a fixed multiple of $R$.

## 5. Removing the exterior Gaussian without a surface cost

Let $D_0$ be the marked centers, $D$ the $\chi$ groups within $4R$ of them, $Y$ the remaining groups. Use $G_{\rm reg}$ for the slack rows at distance greater than $2R$ from the centers. Here increase the common $R$ so the neighborhoods in (4), the cost estimates and regular chart tests fit within $R/4$. For each $y\in Y$ the column of $P(V)$ lies in $G_{\rm reg}$. Consequently
$$
 \begin{split}
 \sum_{i\in G_{\rm reg}} |(P\chi)_i|^2-\sum_{y\in Y}|\chi_y|^2
  ={}&\sum_{i\in G_{\rm reg}} |(P\chi_D)_i|^2\\
   &+\langle\chi_Y,(P^*P-I)\chi_Y\rangle
         +2\langle\chi_Y,(P^*P-I)\chi_D\rangle.                      \tag{5}
 \end{split}
$$
Every variable on the last line lies in a regular neighborhood wherever the coefficient is used. Thus the last line has local bounds $C_m(1+\log b)^C t^3$ per anchor, by (3). The first term is nonnegative, supported near the marked region. Merely deleting interactions across its boundary could have cost order $t^2$ per boundary row.

Apply (6) of the group proof. Use (7) there on error rows **within distance $3R/2$** of the centers. Its quarter-cost terms all lie within $2R$. In the other rows all the inputs are regular and the errors have their local cubic bound. The input discount is absorbed by (5) of the group proof at the input flags. We are left with at least half the slacks outside $G_{\rm reg}$, the output discount, and the first term of (5) with coefficient one half. In bounding integrals we may keep this last nonnegative term or drop it. By (4) and bounded overlap the first two pay at least
$$
                   c_m t^2 |D_0|/(1+R)^4 .                          \tag{6}
$$
The other terms of order $t^3$ or smaller have absolute cost at most $C_m(1+\log b)^C t^3$ per site in the action. This applies also to the fine $C,E$ in the representation by their global bounds. In the $6R$ neighborhood of the marked centers these errors, after multiplication by $b$, cost at most $o(1)|D_0|$. At more distant sites they are retained as local terms for expansion.

Remove the full factor $\exp(-b\|\chi_Y\|^2/2)$ from the weight using (5). Use the normalized independent regular Gaussian measures on $Y$, including their smooth regular cutoffs. Allow in $D$ the bounded domain with Lebesgue measure and any dummy or Haar integrations. Divide by the same regular Gaussian normalizer per group there, at polynomial cost in $b$ per group. The normalizer and the Haar constants over the whole torus then contribute ordinary common vacuum constants. Keep all status weights on $D$, the remaining chart factors, and the tag probabilities near the centers. Bounds on them cost at most $\exp[C_m(1+\log b)^C |D_0|]$ including the dummy regions. The comparison used $D_0$ only through its local neighborhoods. The same proof applies to each separated connected component using the corresponding local terms, with a fixed further enlargement to include all their reads. Incoming forced factors with extended supports are kept separately when determining these components.

It follows that each region of $h$ marked centers, including all of its local boundary terms, has integrated absolute weight bounded by
$$
                   \exp[-c_m b t^2 h/(1+\log b)^4]                   \tag{7}
$$
times the absolute prices of its incoming forced terms. This bound holds conditionally on the regular exterior variables in their supports. Its use includes derivatives through order $q$ of the integrated local factors with respect to the coarse links. For clarity, differentiate at fixed $\chi$ and fixed Haar variables in the exception charts. Each differentiated bounded cutoff or density can be estimated without division by it, with a polynomial loss in $b$ and in the number of participating variables. A nonzero derivative is supported on the closure of the same allowed regions, so (4)–(6) still apply. The factors in (6) of the group proof are smooth where used, and flagged chords can be extended smoothly below their threshold for these differentiations. The same polynomial bound holds for derivatives of the exponent times its original exponential. For incoming forced terms use their derivative bounds instead of their values. The absolute constants are absorbed by decreasing $c_m$ in (7). Status representatives can be extended by cutoffs on the neighboring coarse faces not in the inventory, equal to one through $2t$ and zero from $3t$ onwards. For those transitions use $3t$ in place of $2t$ in the proof of (4), and keep a cutoff through $t$ on inventory members with transition down to $3t/4$, decreasing the flag price by a fixed factor. These cutoffs do not change the actual weight when multiplied by the corresponding statuses. All coefficients can be bounded on compact sets when differentiating, even for the dummy integral, by the product cutoffs after (1).

The regular measure on $Y$ in this argument is independent of the exterior choices, though local factors near a boundary may involve some of its variables. This is the reason the normalization in (7) uses the **same** scalar on both sides of the boundary. The log determinant of (1) is a function of $V$ alone and stays in the exact separate expansion (2).

