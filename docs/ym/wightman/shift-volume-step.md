# A volume-independent weak step for the thermal integrals

[Earlier estimate with a volume restriction](shift-exponential.md) · [Unrestricted fields](shift-face-group.md) · [Local derivatives](shift-face-jets.md)

This note specifies the induction and the order of its constants. The component proofs use a second auxiliary blocking for the thermal problem. It is important to distinguish a claim about a partition integral from one about the conditional law given that every plaquette at every preceding level was small. Here the representation at each step is an identity of **densities**, with terms accounting for the large fields. The aim is to run while the current inverse coupling is sufficiently large, without tying the number of sites to the one-plaquette tail probability.

## 1. Parameters

We use the group and Wilson normalization of [the thermal calculation](shift-thermal.md). Fix
$$
      q=8,\qquad t=b^{-1/2+1/100},\qquad \mathcal L_b=\lceil A_m\log b\rceil .
$$
Here $b$ is the **current** inverse coupling. At startup $b=\beta$. Use a fixed sufficiently large odd block factor $m$. Multiple choices of large constants below are for estimates, and $b$ is required to exceed a fixed threshold after all these choices. During one step the new $b'$ will differ by $O_m(1)$. Thus the ratio of successive $\mathcal L$'s is between $1/2$ and $2$ and $t'/t\to1$. Use a fixed large exponent $M$, for instance $10^4$, for summing the small interactions. Numerical choices can all be enlarged in the order given below. Distances use the maximum norm, or its quotient by a period lattice.

Start with ordinary tori or tori with a shear as in the earlier estimate. Require divisibility by $m$ in the periods at a step, including the shear displacement. Measure size by the length $l$ of a shortest nonzero period. Include all signed-axis images. At every mesh require $l\ge(\log b)^2$ and require this also at the proposed output. A fixed sufficiently large multiple of $\mathcal L_b$ in place of that square would work for the local estimates. Polynomials in $\log b$, with fixed exponents, are denoted below by $(1+\log b)^C$.

## 2. The reference forms

Use the exact **classical quadratic** iteration of [the Fourier calculation](shift-block-fourier.md), with coefficient one, starting at $K^0_0=d^* d$. At step $j$ write the input as $K^0=d^*G d$ and the output as $(K^0)'=d^*G' d$, using the [two-form extension](shift-face-lift.md) at every step. The superscript distinguishes these forms from the actual quadratic terms. Choose the fixed bounds and then $m$ as in those calculations. The coupling in the noise at this step is $b$. There are no $b$ factors in the reference matrices. All their weighted row bounds and the smoothing constants are uniform in the step index.

Use $E_G^\Lambda$ of [(3) of the compact-group estimate](shift-face-group.md#2-a-cost-and-its-dual-tests). The convention from now on is to **average the costs** over the finite group of signed axes, including the reversal and reanchoring of squares and the corresponding flag pattern. Thus a particular choice of paths between positive face bases is immaterial for symmetry. Use the same signed channel throughout each instance of (6) there, and take their average, with the noise cost counted once. All subsequent slack arrays are direct sums over channels with the normalized counting norm. This convention avoids requiring a flat transport between the four bases of a curved square. Truncate the kernels in this cost at $r_b=\lceil C_m\log b\rceil$, with $C_m$ large enough for errors $b^{-P}$ in all fixed polynomial moments used below, $P$ a fixed large power. References to its formal jets can equivalently use the full kernels with that error, **except** that actual coefficients at the end of the step are read from the exact representation. All finite-range truncations in this proof keep the omitted part either in exact identities or explicitly in the error bounds on the jets. We do not replace an integral of volume $v$ by one with an unaccounted error $O(v b^{-P})$.

## 3. Representation of the exact density

Let $v$ denote the number of sites. Apart from a common scalar $\exp(v d_{\rm vac})$, take the following form, with all actions evaluated on the current group links:
$$
 \begin{split}
 \exp\left[-b(C+E)-\sum_\alpha T_\alpha\right]\!
 \sum_{\Lambda\subset\text{faces}}
       \prod_{p\notin\Lambda} g(f_p)\prod_{p\in\Lambda}(1-g(f_p))\,
          \exp[-b E_G^\Lambda] \!
       \sum_{\mathcal D\ {\rm covers}\ \Lambda}
                                 \prod_{\pi\in\mathcal D} B_\pi .       \tag{1}
 \end{split}
$$
Take $g$ smooth, between zero and one, one through $t$ and zero from $2t$ onwards, scaled from a fixed profile. The empty covering is allowed just for the empty pattern. The discount in $E_G^\Lambda$ is charged only on the stated support of the flag weights. We give the precise bookkeeping conventions.

* $C$ is a sum of gauge-invariant local expressions in transported curvatures of degrees two to $q-1$, supported within a ball of radius $\mathcal L_b$ per anchor. Use a smooth cutoff of the curvature vector at each occurrence, equal to $X$ through $10t$ and zero from $12t$ onwards. Uncut expressions will be used at small fields. The quadratic-in-curvature coefficients have size $O_m(1/b)$, the higher ones size $O_m(1)$, with many fixed polynomial moments in path length. Accordingly $bC$ costs at most $C_m(t^2+b t^3)$ per anchor even on unrestricted fields. All uncut derivatives up to any of the fixed orders used in the proof have uniform summable rows with the required lower moments.
* $E$ is a sum of short gauge-invariant remainders, each supported in one ball of radius $\mathcal L_b$ with all jets of orders zero to $q-1$ vanishing at identity. On chords through $3t$ the order $q$ norm of [the local calculation](shift-face-jets.md#1-local-functions-and-costs) summed per anchor is bounded by $M_E$ fixed. Through $2t$ the order $i<q$ norms are at most $C_m(1+\log b)^C t^{q-i}$, by using a margin in the patch argument there. Use global smooth extensions with these last bounds through order $q$ with the polynomial loss also at order $q$. In constructing them we will have bounds beyond the required domain and can cut off by a product of chord masks on the ball. The bound without polynomial loss on the smaller tube is the one needed at the next integration.
* Each $T_\alpha$ is a gauge-invariant term in the **logarithm**. Each $B_\pi$ is a gauge-invariant weight with a nonempty specified inventory of flagged faces. It may read the other statuses in its support. A covering means a family with disjoint supports, each seeing exactly its inventory there, whose inventories together give the entire flag set. We include all tested faces and variables in supports, enlarging the nominal support when necessary. In particular disjointness can be imposed on the sets of sites containing all vertices needed to read the data. A label with no admissible status may be assigned zero. Derivative estimates on these weights refer to smooth representatives before multiplication by the displayed status factors.
* Each of the last two sorts of terms has a size $k\ge1$ certifying containment in a connected union of at most $k$ balls of radius $\mathcal L_b$. Balls touching at nearest neighbors count as connected. One can retain a padded size or footprint as part of the label. With $\|\cdot\|_{q}$ the sum of the suprema of derivatives through order $q$ in the maximum-norm convention, require at every site $x$
$$
    \sum_{\alpha:\,x\in P_\alpha} b^{M k_\alpha}\|T_\alpha\|_{q}
          +\sum_{\pi:\,x\in P_\pi} b^{M k_\pi}\|B_\pi\|_{q}\le 1 .   \tag{2}
$$
  A sup over an already specified finite flag set suffices, with a sum over distinct inventories. $P$ denotes the actual support enlarged as needed, and can include all the balls. These two lists are sometimes called regular and forced activities respectively. They need no sign. Data are the same in common lifted patches, through labels with $100 k\mathcal L_b<l$. This means a common translation-equivariant list on the cover for those labels, evaluated by periodic projection with their stated supports and compatibility tests. Larger labels can depend on the torus. Labels on the cover have the same absolutely summable bounds. The common prescription can be used also for all placements with injective supports obtained from short diagrams below.
* All the short densities, and $d_{\rm vac}$, are common on the cover and its quotients. The lists are translation equivariant. Signed symmetries can be imposed on the whole prescription with an action on the labels. For short log terms it suffices to average their sums. Scalars in (1) may be functions of the stage and the bare coefficient but are independent of the quotient geometry.

The Taylor tensors of the **short** action
$$
                          H=E_G^\varnothing+C                         \tag{3}
$$
are taken on the cover. Use the uncut Taylor expressions, retaining the actual finite truncation of the rows. The remainder $E$ gives zero through order $q-1$. The symmetric flat link tensors $K_i=\partial^i H(I)$ have absolute row bounds $M_i$ in the weight $(1+\operatorname{diam})^p$ for $2\le i<q$. Use the sufficiently large exponents $p_i$ in [(3) of the stability estimate](shift-face-stability.md#2-higher-orders-of-the-classical-minimum) for the corresponding orders. We require
$$
    K=K_2,\qquad K(p')=d(p')^*d(p')+O(|p'|^3)
       \quad\text{at zero momentum},\qquad
                   \|K-K^0\|_{p_*}\le C_2/b,\quad\|K-K^0\|_{p_2}\le b^{-3/4}.                         \tag{4}
$$
In (4) $d$ is the curl. The [lower exponent](shift-face-stability.md#4-a-moment-refinement-for-the-quadratic-update) $p_*$ suffices for the stated $O(1/b)$ cost of the quadratic representative in the lower moments. The small interactions (2) do not enter the definition of $b$. A normalization by the total log Hessian at finite side could introduce an unwanted side dependence. The polynomial moments of $C$ above are obtained by [the representative construction](shift-face-jets.md#3-link-functions-in-place-of-formal-tensors) applied to (3) after removing $E_G^\varnothing$. The representative need only have enough lower moments for a fixed number of further differentiations. The large exponent $p_i$ is required of the **summed jets themselves**, before doing this local division.

At the Wilson start one can take $a$ in the first row of (3) of the compact-group estimate smaller than one, with second row $\sqrt{1-a}I$. At small fields this contributes $\tfrac12(a f^2+(1-a)|X|^2)$ per face. Restore the difference to the Wilson cost, which starts at degree four, by the local representative through degree $q-1$ and an $E$ remainder. This can be done **per face** by Taylor expansion of $\log U_p$ as an analytic function of $X(U_p)$ near zero. For large fields we specify the exact startup below.

## 4. Initial flags

Use $C+E$ per face equal to $\tfrac12(1-a)(f^2-|X|^2)$ for $f\le 4t$, with smooth truncation of the higher Taylor remainder beyond that aperture. At small fields all factors match as just calculated. At $f\ge t$ the scalar cost in the Wilson weight is at least the two Huber costs in $E_G^\varnothing$ since $|X|\le f$. The truncated corrections are $O(t^4)$ everywhere. Hence each flagged face has a ratio of actual bare density to the corresponding discounted factor bounded by $\exp(-\gamma b t^2/2)$, with up to any fixed number of derivatives costing a polynomial in $b$. Use this ratio in the covering, multiplying by a smooth cutoff equal to one for $f\ge t$ and zero through $3t/4$, with the estimates on its transition obtained by the same comparison. On an unflagged face the ratio is one. Group the flagged faces into connected components under overlap of their vertex sets. Use the products of the ratios as weights of precisely these components. For the covering rule, a test of absence of other flagged faces in the support can be made on face labels themselves, with their vertices included for disjointness. Overlapping labeled faces necessarily belong to the same component. This gives one covering, including the empty case, and the sum over statuses is one after restoring the bare factors. The number of connected sets of $h$ faces meeting a given vertex is at most $C^h$ by the bounded degree and a depth-first traversal of a spanning tree. Use size at most $4h$ and the exponential flag price to obtain (2). The disk around flat identity has (4) exactly. This proves the claimed representation at startup.


## 5. Iteration

Here is the resulting assertion. Write $H_j$ for (3) at step $j$ and $\sigma=11 C_A/(24\pi^2)$ in the normalized representation metric. There are fixed $m,b_{\min}$ and a common sequence starting from $b_0=\beta$, defined as long as $b_j\ge b_{\min}$, with
$$
 \begin{split}
 \tilde b_j&=b_j+\mathcal B(H_j),\qquad |\mathcal B(H_j)|\le C_m,\\
 \tilde b_{j+1}-\tilde b_j&=-\sigma\log m+O_m(1/b_j).
 \end{split}                                                        \tag{5}
$$
With the size and divisibility conditions of section 1 through step $j$, the **original** Wilson integral equals the integral of (1) at that step times $\exp(v d_{\rm vac})$, exactly. Here $v$ is the number of sites at that step, and $d_{\rm vac}$ is common for the same $\beta,j$. The bounds (2)–(4) hold simultaneously. In particular there is no bound on $v$ from above.

For the proof assume the representation at one step. Insert the normalized mixture and link kernels of [the group comparison](shift-face-group.md#1-a-local-rule-for-all-fine-fields), and an outgoing partition of unity in the statuses. The adjoint estimate on the [two-form extension](shift-face-lift.md#3-extending-the-adjoint-of-the-prediction) and the [localized error bound](shift-face-group.md#3-exact-residual-and-all-field-bound) apply to the **reference** form, including its range truncations. The Haar and Gaussian changes of variables, with a chart complement each time a chart is used, are given in [the integration proof](shift-face-coordinates.md). Its (7) pays for all exceptional integrations with the same exterior Gaussian normalizer as on the empty pattern. Integrate and group the local terms by [sections 2–4 of the summation proof](shift-face-sum.md#2-what-is-integrated-outside-the-marked-neighborhoods). The ordinary short negative log $B$ of that proof needs only the zero-output-inventory calculation and can be formed **before** choosing the new statuses. The [stability bounds](shift-face-stability.md) and [derivatives of the log](shift-face-update.md) give the new $b'$, the new short terms and (5). In particular $b'=b+O_m(1)$, justifying the choices of status widths. Apply [the final adjustment](shift-face-sum.md#5-final-local-adjustments-to-the-covering) at those widths. This proves the claimed representation. The old vacuum density is multiplied by $m^4$ and the new normalizing and short constant terms per coarse site are added with their actual signs. Terms sensitive to winding stay in (2), even their constant parts. This gives the common vacuum assertion. The same operations on the cover define the short coefficients even when no particular period has been selected.

For precision about constants, one can choose them in this order.

1. Fix the finite orders, powers $M,P$ in the representation and integration proof, and the moment exponents as in [sections 3–4 of stability](shift-face-stability.md#3-enough-moments-for-the-lower-estimates). Include any fixed number of further moments needed for shape estimates. Fix the length cutoff $J$ and then $\epsilon$ as in [section 1 of summation](shift-face-sum.md#1-choice-of-support-sizes), including the extra fixed factors from the final local subtractions. All the radius enlargement factors here count a finite number of path constructions, inversions truncated at a fixed Neumann order, substitutions and groupings. They can be taken independently of the block factor. Internal operations on a single block have bounded radius in block units.
2. Fix the class of reference metrics from [sections 4–5 of the linear argument](shift-face-lift.md#4-uniformity-in-the-input-metric). Choose $a$, the multiple $A$ in the quadratic aperture and the small $\gamma$ in (3) of the group comparison. One can require the quadratic branches through $10t$ on the actual chord tests by increasing $A$ first. Choose $m$ large enough for that comparison, for [stability](shift-face-stability.md#1-polynomial-norms), for the fine-field aperture and order-$q$ contraction, and for the support inequalities including the common-lift test. Now choose the regular Gaussian radius constant $\kappa_m$, the truncation constants $C_m$ and then the radius multiple $A_m$. Truncations in an inverse expansion or a differentiated expression can use a larger starting power than $P$. There are a fixed number of algebraic operations with at most fixed polynomial losses. Exponential estimates for the reference matrices and for the positive coordinate change hold already at this stage.
3. Choose the bounds on the higher jets in increasing order with slack for (2) of stability, using a fixed bound on the quadratic form, for example its reference bound plus one. Fix the lower-weight quadratic constant $C_2$ using the resulting fluctuation bound, and then the remainder bound $M_E$ using section 3 of the derivative calculation. The high quadratic error tends to zero, and the leading lower-weight fluctuation bound only needs the fixed bound on the whole action's jets. Terms involving $C_2$ in estimates of extra small factors, and all terms involving $M_E$ except its direct contraction, can be made smaller than the chosen slack.
4. Finally take $b_{\min}$ sufficiently large. In particular every fixed power of $\log b$ in the exponent per marked center is absorbed by the reserve from (7) of the integration proof, because $b t^2=b^{1/50}$. Take $b_{\min}$ large also for the specified minimum side to dominate all the fixed support requirements. All these conditions hold uniformly for larger $b$.

The choice of cutoffs on the boundaries of adjacent steps is harmless but must be consistent. For instance in the local extension after (7) of the integration proof take the inactive interval through $2.1t$ on unflagged output chords and down to $0.9t$ on flagged ones, with support through $3t$ or down to $3t/4$, respectively. These extensions are one on the actual outgoing status supports for all sufficiently large $b$. They are only used on the marked reads. They have no effect on a common promoted contribution with empty inventory on the ordinary small-field domain. This verifies the induction from section 4.

## 6. Stopping at a fixed weak coupling

Take $b_\circ$ large enough that $\tilde b>b_\circ$ permits a further step, and the first step to $\tilde b\le b_\circ$ still has $b\ge b_{\min}$. Increase the constants so that the decrements in (5) are between $\sigma\log m/2$ and $2\sigma\log m$. For sufficiently large $\beta$ let
$$
    J_\circ=\min\{j:\tilde b_j\le b_\circ\},\qquad
                   D_\circ(\beta)=m^{J_\circ}.
$$
This symbol denotes a length in the bare Wilson lattice. It is defined by a different calculation from the published inverse spacing $D_N$. The stopping choice can change $D_\circ$ by a fixed factor. For $0\le i\le j\le J_\circ$,
$$
     b_i-b_j=\sigma(j-i)\log m+
                 O_m\left(1+\log\frac{\tilde b_i}{\tilde b_j}\right).
                                                                    \tag{6}
$$
Indeed use the bounded endpoints of the finite part and sum the errors as a harmonic sum by the lower decrement bound. In particular
$$
   \log D_\circ=\beta/\sigma+O_m(\log\beta),\qquad
   b_j=\sigma\log(D_\circ/m^j)+
          O_{m,b_\circ}\big(1+\log(1+\log(D_\circ/m^j))\big).          \tag{7}
$$
The second estimate is useful much nearer the end of the run than substitution of the first estimate in it. The [pressure and transfer calculation](shift-scale.md) uses it at such lengths. These are paper estimates. The integration step and (5) have not been verified by the Lean kernels.

