# Wilson flow on the selected history and removal of the blocking randomness

20 December 2026 · [Direct approach](../rigidity/gtg-direct.md) · [Direct estimate on the bare law](../rigidity/gtg-dynamical-wilson-flow.md) · [Local integration formula](gtg-smoothed-history.md) · [The physical test](../status.md)

**Paper argument for review.** On a sufficiently high weak level of the selected history, use the actual four-dimensional Wilson flow on that level. Take two complementary flowed plaquettes and measure their commutator. Its leading variance survives projection onto the **original** Wilson configuration, even when arbitrarily many random transitions intervened. This text uses the internal history, the local integration estimate and the rare-face estimates of the pinned construction. No such input is part of the proof for the bare law linked above.

There are two difficulties. One must control a smearing with nonzero average. Also two copies of a four-dimensional heat kernel cannot be made disjoint by reflecting about a nearby plane. Sections 2 and 4 address these points.

## 1. Statement

Use $m\le N$, $B=\widehat\beta_m$, $\ell=\log B$, $b=\beta_m^{N,p}$ and $D_m$ as in [the smoothed history calculation](gtg-smoothed-history.md#1-the-input-and-the-measurement), with the same hypotheses. At level $m$ run the negative gradient flow of the unit-coefficient Wilson plaquette action for time $s=h^2$ in current link units, with
$$
                          \ell^{100}\le h\le2\ell^{102}.
$$
This is a chosen measurement on the current field. The represented action generating the current law need not be the bare action. Put $X,Y$ equal to $s\sqrt b$ times the projected colors of the flowed $12,34$ plaquettes at a common site. Let $D,C$ be the price of the first and the price of their group commutator. Define
$$
 v=\frac1{128\pi^2},\qquad \bar J=d c_A v^2/2,\qquad
 Z=s^4 C-b^{-2}\left[\tfrac12 c_A v\big(|X|^2+|Y|^2\big)-\bar J\right].
$$
Here $d$ is the color dimension and $c_A$ uses the normalized trace metric. Write $\widehat Z=\mathbb E[Z\mid U_N]$ where $U_N$ is the entire original Wilson configuration. Uniformly in the allowed $p,N,h$ as $m\to\infty$,
$$
 \boxed{\quad b s^2\mathbb E D\to d v/2,\qquad
        b^2 s^4\mathbb E C\to\bar J,\qquad
        b^4\mathbb E|Z-\widehat Z|^2\to0,\qquad
        b^4\operatorname{Var}\widehat Z\to\tfrac34 d c_A^2 v^4. \quad}  \tag{1}
$$
The projection error also tends to zero with the same scaling for $s^4 C$ itself. This is a fixed physical size comparison if one stops at a sufficiently high fixed $m$ and uses the resulting inequalities on all finer cutoffs. The projection in (1) integrates the random kernels, leaving a gauge-invariant function of $U_N$. It need not agree with evolving $U_N$ for the much longer time $s(D_N/D_m)^2$. No reflection positivity for a four-dimensional flowed field is asserted.

## 2. A bound for the slowly varying part of curvature

Let $F_{ij}$ be $\sqrt b$ times the unflowed curvature at level $m$, with the colors transported to one root along short paths. We work on boxes of any fixed polynomial size in $\ell$, in a coordinate tree gauge, with the errors from changing transports as in [the weak-field estimate](gtg-smoothed-history.md#2-a-local-weak-field-calculation). For any fixed $K>0$ take the first coarser index $l$, descending from $m$, for which $A=D_m/D_l\ge\ell^K$. Then
$$
               \ell^K\le A\le C\ell^{K+1},\qquad m-l=O_K(\log\ell).
$$
Indeed the block factors are at least three, and [the stage size bounds](shift-calendar.md#1-parameters-and-hypotheses-read-from-the-construction) apply uniformly. In this interval $\widehat\beta_i=B+O_K(\log\ell)$, and all input couplings are comparable to $B$. In particular $l\to\infty$.

For each orientation $ij$ there is a deterministic nonnegative translated averaging kernel $K_{ij}$ of mass one and support radius $O(A(\ell+1))$ in level-$m$ links such that, for every fixed finite $p_0\ge1$ and any base in the box,
$$
             \|(K_{ij}F_{ij})(x)\|_{L^{p_0}}
                     \le C_{p_0}\ell^{12}/A^2+B^{-1/2+o(1)} .         \tag{2}
$$
Here the same fine frame is used in each sum. Matrix norms are invariant under a common change at the root.

**Proof.** Continue the actual random history from $m$ to $l$. Fix the frame of the fine input on a box containing the required branches. One may first gauge-transform $U_m$ and then sample all the coarser fields in the gauge inherited at coarse sites by [gauge covariance of the conditional density](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L111-L123). At each step generate the local tags and then multiply the prediction on the left by independent central link noises with [density proportional to the exponential of minus the penalty times the price](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Block.lean#L43-L67). The projected color of each such noise has mean zero by inversion, even conditional on the input and tags.

Use unscaled colors for the iteration. At a given step of factor $a$ the coarse color at $ij$ is obtained by the following three operations up to error $B^{-1+o(1)}$.
* Sum the input $ij$ colors over an $a$ by $a$ square in the same orientation.
* Average that sum over the translated squares with the [nonnegative patch weights](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Patch.lean#L76-L94), whose sum is one. This describes the single linear input term, with coefficient mass $a^2$.
* Add the ordinary oriented curl of the four link noises, using their projected colors.

To verify the linearization, on the fine good event all links in tree gauge are $B^{-1/2+o(1)}$ from identity. Require also that each of the polynomially many noises in the relevant branches has chord at most $B^{-1/2}\ell^{12}$. This fails with probability smaller than every inverse power of $B$ by the penalty density, the chart lower bound on its normalizer and a union bound. If the current link bound is $u$, the patch routes have chord $O(\ell^{O(1)} u)$ by their length. The minimizing frame is selected by the axial test. Comparison of its nonnegative score with the constant frame, followed by using a single score entry with one endpoint at the anchor, bounds each frame value by $O(\ell^{O(1)}u)$ from identity. The number of score entries is polynomial. The best prediction passes its cutoff by comparison with identity. It lies within $O(\ell^{O(1)}u)$ of identity by the triangle inequality in mean square. All these estimates use the [two fixed cutoffs and minimizations](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Patch.lean#L103-L178). The product of the polynomial factors over $O_K(\log\ell)$ levels is $\exp(O_K((\log\ell)^2))=B^{o(1)}$, so the bound remains $B^{-1/2+o(1)}$ throughout.

For a general matrix group differentiate the minimizing bond cost in a left translation of the minimizer. This forces the weighted mean of the projected colors of connector times inverse prediction to vanish. To first order the predicted link color is therefore the weighted mean of connector colors. Each connector consists of a straight path plus two endpoint frame terms with opposite signs in the linearization. Those terms telescope on taking the curl. Discrete Stokes then gives exactly the translated square sum above, with the stated error. No derivative of the choice of a frame is needed. The power of $B$ in the error follows from two small factors in each remainder, multiplied by subpower bounds on all patch sizes.

Iteration gives total linear coefficient mass $A^2$ on the input. Divide by $A^2$ to define $K_{ij}$. The support estimate follows by summing the patch radii with the cumulative block factors, a geometric sum times at most $C\ell$. The propagated noise terms still have **deterministic** linear coefficients. On the exceptional event all unscaled colors are bounded, so the resulting expansion with the noise terms retained has error $O(B^{-1+o(1)})$ in each fixed $L^{p_0}$ on the full law. Conditional expectation given the input at $m$ kills the noise terms. The final unscaled face has norm $O(B^{-1/2}\ell^{12})$ in $L^{p_0}$ by the [rare-face estimate](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Therm/Rite.lean#L63-L71) at level $l$, unchanged by gauge fixing. Divide by $A^2$ and restore the initial factor $\sqrt b$. This proves (2) for the chosen anchor. Translation invariance of the level-$m$ law allows starting the continuation after translating the input by any number of its links. The support, tree and anchor move together, then the transport estimate permits returning to the common frame. This gives (2) at every required translate.


## 3. Gaussian moments without a zero-mean restriction

There is a useful extra feature of $K_{ij}$. It is a convolution of the uniform law on an $A$ by $A$ square with a probability law of offsets. At each step the offset is independent in the linear averaging formula of the position on the square, and the successive scaled positions are precisely the mixed radix description of that large square. Thus $\|K_{ij}\|_2\le 1/A$.

Let $\phi$ be any color test on faces with support radius, coefficients and $\ell^1$ norm bounded by fixed powers of $\ell$. In this section $K$ in the choice of $A$ can be taken as large as needed after the tests, degrees and desired precision are fixed. Put $K_{\rm av}$ equal to the direct sum of the above averaging operators and take
$$
             \psi=(I-K_{\rm av}^*)^4\phi .
$$
For each fixed $p_0$, (2) and the probability weights give
$$
 \|\langle\phi-\psi,F\rangle\|_{p_0}
    \le 15\|\phi\|_1\big(C_{p_0}\ell^{12}/A^2+B^{-1/2+o(1)}\big),
 \qquad
 \|\phi-\psi\|_2\le15\|\phi\|_1/A.                                   \tag{3}
$$
In the second estimate one may sum componentwise. The transformed test has $\ell^1$ norm at most $16\|\phi\|_1$, independent of the large exponent in $A$. Its Fourier symbol vanishes to order at least four at the origin.

Use the [local integration identity (5)](gtg-smoothed-history.md#3-integration-by-parts-with-a-local-test) with matrix symbol $M$ and the [inverse on exact forms](gtg-smoothed-stress.md#2-a-local-inverse-with-a-polynomially-small-error)
$$
       T=\Pi(\Pi M\Pi+I-\Pi)^{-1}\Pi .
$$
These are additional inputs from the local analysis. In particular $\|T\|\le C\ell$ and $\|I-M(k)\|\le C\ell^6 |k|$ in that calculation. The inverse decomposition gives
$$
  \psi=M d_{\rm lat} a+\delta_c c,\qquad
  a=\delta_c\Delta^{-1}T\psi,\quad
  c=d_{\rm lat}\Delta^{-1}(I-MT)\psi.
$$
The first six derivatives in Fourier variables of these two arrays are integrable with cost at most $\ell^{O(1)}$, now allowing the exponent to depend on $K$. At zero the worst singularity is $|k|^{-3}$, by the four vanishing orders. Away from zero all supports and symbol bounds cost polynomial powers of $\ell$. Thus truncating to a sufficiently large fixed power of $\ell$ incurs arbitrarily small inverse-power errors in $\ell^1$ by Fourier integration by parts. The support still lies in the permitted range of the local test, and the coexact term pairs against $d_{\rm lat}F=O(B^{-1/2+o(1)})$ in each fixed $L^{p_0}$ on that box. These steps allow taking a larger truncation exponent after $K$.

For a fixed list $\phi_i$, apply the local identity to monomials in $X_i=\langle\phi_i,F\rangle$ and use (3). For any fixed degree and desired $P>0$ the resulting recursion is
$$
       \mathbb E X_i g(X)=
          \sum_j\langle T\phi_i,\phi_j\rangle
                       \mathbb E\partial_j g(X)+O(\ell^{-P}).          \tag{4}
$$
Indeed, the pairing with the original $\phi_i$ instead of $\psi_i$ on the left costs the first error in (3) times moments bounded by a fixed polynomial in $\ell$ by the face tail. The change on the right costs the second error times $C\ell$ and polynomially bounded norms. These exponents for the original tests are fixed before choosing $K$. The remaining $B^{-1/2+o(1)}$ errors absorb all subsequent polynomial costs. Induction therefore gives the Gaussian moments with that covariance to arbitrary inverse powers of $\ell$, since the covariance entries themselves are polynomially bounded. The proof uses the auxiliary coarser levels just to control the low frequencies. They do not appear in the final reading.

**Flow and smooth tests.** For $\phi(x)=h^{-2}f(x/h)$ with smooth compact $f$ in four dimensions, or the lattice heat weight $h^2 e^{-h^2\Delta}$ at one site, $\|\phi\|_2=O(1)$ and the first finite differences have $\ell^2$ norm $O(1/h)$. For the heat weight these follow from its multiplier $h^2 e^{-h^2|\zeta|^2}$, with $\zeta_j=e^{ik_j}-1$. It can be truncated at a sufficiently large polynomial radius in $\ell$ with negligible error by the heat tail bound. The identity $T-\Pi=-T(M-I)\Pi$ now gives covariance error $O(\ell^7/h)$ from replacing $T$ by $\Pi$. After rescaling Fourier variables by $h$, the smooth and heat tests, including their cross terms, consequently have limiting covariance
$$
         \langle f,g\rangle_{\rm cov}=
   \int_{\mathbb R^4}
       \langle\widehat f(k),\,\Pi_{\rm cont}(k)\widehat g(k)\rangle
                                            \frac{d^4k}{(2\pi)^4}.    \tag{5}
$$
Here $\Pi_{\rm cont}$ projects onto the two-forms in $k\wedge\mathbb C^4$, with color untouched, and the limiting heat profile has transform $e^{-|k|^2}$. The integrable bounds follow by summation by parts for smooth compact tests and $|\zeta|\gtrsim|k|$ on the lattice Fourier cube for the heat tests.

The [locality and nonlinear estimate for the actual flow](../rigidity/gtg-dynamical-wilson-flow.md#4-controlling-the-actual-flow-on-the-coupled-cube) up to the comparison with the Gaussian now applies on a box of sufficiently large polynomial side in $\ell$. All times, radii and chart losses there are fixed powers of $\ell$ and the face tail gives the required good event. It gives a $B^{-1/2+o(1)}$ error in each fixed moment norm from replacing the scaled flowed color by the heat smearing of $F$. Thus the two flowed colors have the same joint moments in the limit as independent normal colors of variance $v$. The price expansion gives the first two limits of (1). By [the mixed color identity](gtg-smoothed-history.md#5-isolating-the-interaction-and-averaging-the-entire-history), $b^4\operatorname{Var}Z\to3d c_A^2 v^4/4$ before projection.


## 4. Disjoint representatives of all the colors

We show that projection onto the original fine configuration keeps the leading variance. It suffices to do this for a fixed invariant polynomial in a finite list of the fields of section 3, since $b^2 Z$ and $b^2s^4 C$ have polynomial approximations with $o(1)$ error in $L^2$. The supports of the heat profiles may first be cut to a compact set in the limiting covariance norm because (5) is bounded by the ordinary $L^2$ norm squared. In what follows errors in that norm concern the continuum Gaussian limit, and all choices are then held fixed as $m$ grows.

For one polarization $ij$ choose an axis $a$ outside $\{i,j\}$. For a compact smooth scalar $f$ let $w$ be a smooth one-periodic function of mean one supported modulo one on an interval of length $\eta>0$. Then
$$
 \boxed{\quad
     \left\|\big(w(M x_a)-1\big)f(x)\,e_{ij}\right\|_{\rm cov}
                       \longrightarrow0\quad(M\to\infty).
 \quad}                                                               \tag{6}
$$
Indeed, for each nonzero Fourier mode $j'$ of the multiplier, the shifted test sees the diagonal of the limiting projection at $k+2\pi M j'e_a$. That diagonal equals
$$
                  \frac{k_i^2+k_j^2}{|k+2\pi M j'e_a|^2}\le1
$$
almost everywhere and tends to zero pointwise. Dominated convergence applies against $|\widehat f|^2$. The Fourier coefficients are absolutely summable for each fixed $\eta$, so the triangle inequality gives (6). The support of the new test can be made arbitrarily small in four-dimensional volume, by choosing $\eta$ first and then $M$. Its ordinary $L^2$ norm need not be small.

This gives two disjoint copies of **any finite list** to arbitrary covariance accuracy. Here is a construction to handle even orthogonal choices of the missing axis.

1. Process the finitely many original scalar profiles, repeated twice, one at a time. Truncate smoothly first if needed. Fix an error tolerance and an upper bound on all the original suprema. Choose a volume allowance so small that cutting any original profile off on the union of the previous enlarged supports costs less than the tolerance in ordinary $L^2$.
2. Before concentrating a new profile, make this smooth cut, leaving a positive margin from earlier supports. Use (6) on the cut profile and concentrate it on sufficiently small volume to stay within its assigned allowance. One can take a closed neighborhood of its support with nearly the same small volume, still disjoint from the earlier ones. No uniformity of (6) over the growing derivatives of these finitely many tests is needed.
3. Finally cut each resulting smooth test into a finite union of disjoint compact boxes with small gaps, losing arbitrarily little additional $L^2$ norm. For example take a fine grid inside its neighborhood and remove very thin strips along the grid walls. Each test is now fixed and bounded so the losses can be prescribed separately. Use the same scalar test in every color of a given slot.

For each copy connect its boxes by polygonal paths to a common root, avoiding all boxes of the other copy and the other copy's paths. The complement of disjoint compact boxes in four-space is path connected. Finitely many polygonal arcs can also be avoided by a small perturbation of a path in that complement, since segments have codimension three. Connect first one copy and then the other. The resulting two compact sets have a strictly positive separation. Use lattice paths approximating them after scaling by $h$, and transport the colors within each box to its designated root. These paths have length $O(h)$ with constants depending on the approximations. The [tree transport estimate](gtg-smoothed-history.md#2-a-local-weak-field-calculation) means that for computing moments of the two invariant polynomials we can move their roots into a common frame with vanishing error. The actual polynomials use just their own paths.

Let $T$ denote the target invariant polynomial and $T_1,T_2$ these two lattice approximations. By (4) and (5) the limit superior of $\|T_i-T\|_2$ can be made arbitrarily small. For a fixed Gaussian degree this follows also by telescoping the products and using the Gaussian moment bounds on each difference and on the remaining factors. In contrast with the heat kernel itself, the two approximations are **conditionally independent given $U_N$** for large $m$. The random choices in all the intervening kernels enlarge their supports by at most $O(\ell)$ in current links by [the geometric sum over patch radii](gtg-smoothed-history.md#5-isolating-the-interaction-and-averaging-the-entire-history), whereas the two sets have separation at least $c h$.

Write $\mathcal P$ for conditional expectation onto $U_N$. Then
$$
    \|(I-\mathcal P)T_1\|_2^2+\|(I-\mathcal P)T_2\|_2^2
       \le\|T_1-T_2\|_2^2,\qquad
    \|(I-\mathcal P)T\|_2
       \le2\|T_1-T\|_2+\|T_2-T\|_2.
$$
The first estimate is [the orthogonal projection identity](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_projected_scale.lean#L230). Take the high-level limit first and then let the tolerance decrease. This proves the last two limits of (1). Invariance of the readings and equivariance of every kernel make the conditional means gauge invariant on the original fine lattice.

## 5. Which GTG hypotheses does this address?

In [the physical-radius selection of the earlier calculation](gtg-smoothed-history.md#7-a-lower-comparison-sequence-for-the-gtg-step) use the measured amplitude $\sqrt{\operatorname{Var}\widehat Z}$ through the weak scales. Equation (1) gives the same two-sided order $(1+\log(1/R))^{-2}$ when $R=h/D_m$. In the initial bare range use $h=\max(h_0,RD_N)$ for a fixed sufficiently large $h_0$. There is no auxiliary randomness at $m=N$, and the [coupling estimate on the bare law](../rigidity/gtg-dynamical-wilson-flow.md#3-coupling-curvature-with-an-infinite-gaussian-lattice-field) gives convergence of moments through degree eight for $h\to\infty$ up to $2\ell^{102}$. Indeed the degree-eight replacement error is $O(s^8\sqrt{\log b/L})$ with $L=\lfloor b^{1/32}\rfloor$, which tends to zero on that range. The same compactness-by-sequences argument gives uniform lower and upper constants after fixing $h_0$ large.

This supplies a comparison sequence for a measurement built out of genuine Wilson flows on the history. The comparison can decrease in inverse coordinates even where the *measured* raw value goes the opposite way under a doubling, as [the lattice calculation](../rigidity/gtg-dynamical-wilson-flow.md#6-a-uniform-sign-test-for-the-heat-factor) shows. The mixed reading is a projected ordinary random variable. There is no lower estimate here on its matrix element with a late, normalized physical state. The [crossing inequality](gtg-smoothed-history.md#7-a-lower-comparison-sequence-for-the-gtg-step) is still open. All the extensions in this note are on paper.
