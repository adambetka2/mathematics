# Which published questions are within reach?

Research screen, 20 December 2026. The numbering G refers to [Gromov, *Geometric, Algebraic and Analytic Descendants of Nash Isometric Embedding Theorems*](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf). Gromov uses 42 and 77 twice. The page links distinguish the statements. Write $s=n(n+1)/2$ and $S_p=\binom{n+p-1}{p}$.

**Read the scope column first.** A question in a survey may have many answers. The shortlist includes proposed special cases and bounds. No matching public Lean proof was located for the listed targets in a targeted search of GitHub, the project and the OpenAI catalogue. This is a search result, not a guarantee of absence. Paper results are eligible. “Direct” means a paper argument is available below or follows immediately from a cited result. “Near” identifies a proof task with an existing mechanism. The new deductions have not been formalized. The last table separates harder conjectures.

## Shortlist

| # | Published question | Scope and route |
|---|---|---|
| 1 | [G45, entire differential powers](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=43) | **Direct, full existence.** Polynomial functions already suffice over the complex numbers, for every integer degree at least two. See A. |
| 2 | [G60, entire Nash twist](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=51) | **Direct, displayed cubic system and higher diagonal analogues.** A polynomial curve cancels every mixed term. See B. |
| 3 | [G59, polynomial and entire weighted powers](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=50) | **Direct classification** over the complex numbers, and real polynomials for odd degree. Constant weights suffice. Real even degree has a positivity obstruction. See A. |
| 4 | [G46, Stein sources](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=43) | **Direct special case.** Every holomorphic symmetric tensor on a finite-dimensional Stein manifold is induced from a finite diagonal target. Use a proper holomorphic embedding and Cartan B, then A. |
| 5 | [G78, equal metrics](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69) | **Direct for arbitrary finite tuples on closed orientable surfaces in seven coordinates.** Extend from an embedded surface to three-space, apply the [public Euclidean tuple theorem](../../results/gromov-78-equal-metrics/lean/gromov/equal_metrics/gromov78_tuples.lean#L1711), and restrict. The torus case itself is already public in Lean and is excluded. |
| 6 | [G77, global multiplicity](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69) | **Near.** Upgrade [arbitrary finite cubes](../../results/gromov-77-multiplicity/README.md) to a Hilbert cube of inequivalent realizations in any prescribed patch. See G. The critical dimension is separate. |
| 7 | [G13, differential Waring](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=9) | **Near, global bound.** For odd $p$ on compact smooth sources target $(p+2)(S_p+n)$ functions. The unrestricted minimum remains open in this screen. See D. |
| 8 | [G28, exact cubes](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=35) | **Near, exact one-forms.** Target $5(S_3+n)$ for smooth compact sources and $6(S_3+n)$ for general smooth sources. This specializes 6 and does not settle the low-regularity optimum. |
| 9 | [G15, topology of power representations](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=11) | **Direct stable result.** Adding $S_p$ empty slots makes inclusion of the real odd-degree fibre null-homotopic. A regular auxiliary representation gives a version on the regular locus. See E. |
| 10 | [G24, formal realizations](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=34) | **Direct special case.** For the odd diagonal target, continuous tensors admit continuous fibrewise solutions with $S_p+n$ entries by the spanning frame in D and signed roots. These formal maps need not be injective. |
| 11 | [G25, topology of formal solutions](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=34) | **Direct stable result.** Apply E to whole section spaces with $S_p+n$ extra trivial slots. No fixed-width classification is implied. |
| 12 | [G38, universal split-signature formulas](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=38) | **Direct obstruction and near construction.** Order-zero rules for positive metrics need $q_-\ge s$, $q_+\ge s+n$. Separately, the project gives a finite-derivative smooth construction at $(s+1,s+1)$. The algebraic endpoint is separate. See F. |
| 13 | [G39, other algebraic targets](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=39) | **Direct example.** Compose a split-space polynomial solution with the horosphere inclusion into a nonflat quadric. See F. Determine which targets work without containing such a flat slice. |
| 14 | [G81A, automatic analyticity](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=70) | **Direct negative range.** A regular analytic immersion with a nontrivial supported bending gives a smooth nonanalytic isometric immersion. Use an analytic approximation to a generic immersion of a sphere, with the metric it induces. See G. |
| 15 | [G33, ambient diffeomorphisms](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=36) | **Direct local answer.** For a compact regular embedded source in Euclidean space, all sufficiently small smooth metric changes are realized by ambient diffeomorphisms. Use [openness](../../results/de-leo-smooth-openness/lean/gromov/joint.lean), stability of embeddings and isotopy extension. Restricted pseudogroups remain separate. |
| 16 | [G73, higher metric maps](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=67) | **Near.** Transfer the [all-points result](../geometry/pde/axis.md) to periodic maps and data. Flat torus translations preserve the Hessian. Prove periodic jet avoidance and glue local corrections with buffers. |
| 17 | [G74, minimum target dimension](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=67) | **Direct lower bound for full-dimensional data classes.** Count $k$-jets of the two tensors against $(k+2)$-jets of maps. This forces $q\ge s+S_4$ for universal realization of an open jet class. [Differential inversion](../../results/gromov-higher-order-pde/README.md) needs strict inequality. Equality for existence is undecided. |
| 18 | [G58, mixed Nash decomposition](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=50) | **Near obstruction.** With $a$ weighted and $b$ ordinary summands, $2a+b<s$ fails by jet counting. At equality the [Spencer argument](../../results/gromov-higher-order-pde/lean/higher_order_pde/engine/spencer_bound.lean) should exclude differential inversion via translation of a potential. This does not exclude existence at equality. |
| 19 | [G75, weighted pullbacks](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=68) | **Direct lower bound.** For variable scalar weights, $\sum_i(q_i+1)\ge s$ is necessary for arbitrary metrics by the same count. Use [the existing upper bounds](../../results/gromov-local-embeddings/README.md) for comparison. The conformally flat positive-summand question is stronger. |
| 20 | [G42, curved metric conjecture](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=42) | **Near extension.** Replace compactness of the analytic target by cocompactness under analytic isometries. Transport finitely many local tests along the action and check the atlas and order bounds. [Compact theorem](../geometry/curved/analytic.md). The arbitrary smooth case is below. |
| 21 | [G44, minimum number of powers](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=43) | **Direct bounds.** For odd $p$ on the whole real plane, $p+2\le l\le2p$. The strip minimum is $p+2$ and the global affine-in-$y$ minimum is $2p$. Close the first gap $5\le l\le6$ at $p=3$. See C. |
| 22 | [G42, smooth targets](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=42) | **Hard.** At 11 to 67 the [moving obstruction is excluded](../geometry/nonlinear/eleven.md). Eliminate the persistent branch. |
| 23 | [G53, higher-degree local realization](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=48) | **Direct special case.** Odd diagonal forms allow exact local realization with an injective differential, including tensors vanishing to arbitrary order. Append cancelling coordinate pairs if needed. General curved tensors still require a new argument. |
| 24 | [G54, globalization of bending and scaling](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=48) | **Near, compact odd-degree case.** Globalize by the frame construction D. This answers a realization question by a different method. A full scaling argument remains separate. |
| 25 | [G22, De Leo on all tori](https://arxiv.org/abs/2609.23172) | **Paper.** Formalize the cross-free product, quaternionic seeds and induction for critical-dimensional free maps. |
| 26 | [De Leo, Conjecture 1](https://arxiv.org/pdf/2605.24610) | **Conjecture.** Critical-dimensional k-free maps on the two-torus for every k. First check the next order after six. |
| 27 | [De Leo, formal homotopy classes](https://arxiv.org/pdf/2605.24610) | **Question.** Which components of the formal free-map relation on tori contain genuine free maps? Start with the unresolved invariants beyond the low-dimensional examples. |
| 28 | [G2, real analytic parallelizable manifolds](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=4) | **Hard.** Seek real analytic isometric immersions at s+1 for real analytic metrics and frames. Exclude the [public smooth closed parallelizable result](https://github.com/yang-wc25/global-embedding-lean/blob/main/MainTheorem.lean). |
| 29 | [G21, smooth fibration](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=16) | **Hard.** Upgrade short lifts to full parametric continuation on the free locus at the conjectured dimension. |
| 30 | [G55, elliptic surface immersions](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=48) | **Hard.** Require a normal direction with positive definite second fundamental form. Ordinary immersion alone is already formalized. |

## Additional targets outside Gromov's survey

“Paper” includes preprints whose proof was not independently audited. “Extension” denotes our proposed question inspired by the cited work. The names refer to the paper authors.

| # | Target | Status and first step |
|---|---|---|
| 31 | [De Leo, partial immersions to partially free maps](https://arxiv.org/abs/1010.5362) | **Paper. Strong fit.** Formalize composition with a free map using first and second derivatives along the distribution. |
| 32 | [De Leo, free embeddings of closed surfaces in five-space](https://arxiv.org/abs/2605.24610) | **Paper.** Start with preservation of freeness under the connected-sum construction. The topology of surfaces is an additional dependency. |
| 33 | [De Leo, cross-free maps with two odd factors](https://arxiv.org/abs/2609.23172) | **Extension.** Test an everywhere nonsingular mixed Hessian on the product of two three-tori. The product theorem for ordinary free maps does not require this case. |
| 34 | [Chatterjee 4.1, scope of the area law](https://arxiv.org/pdf/1803.01950#page=8) | **Direct formulation check.** Embed SU(2) as diag(U,1,1,1) in U(5). Every loop trace is at least one, contradicting exponential decay in area. This only tests the unrestricted representation quantifier. |
| 35 | [Chatterjee 5.2, scope of the continuum ansatz](https://arxiv.org/pdf/1803.01950#page=10) | **Direct formulation check.** The same representation bounds the log expectation between zero and log five while the proposed perimeter subtraction diverges. It is the same counterexample as 34. |
| 36 | [Lewicka, Monge–Ampère and von Kármán flexibility](https://arxiv.org/abs/2210.04363) | **Extension.** Seek simultaneous smooth correction on an entire compact region for compatible small strains above the project threshold. The [existing result](../../results/gromov-higher-order-pde/README.md) fixes a point. Lewicka studies weak solutions. |
| 37 | [Beig–Chruściel–Schoen, nongeneric Killing initial data](https://arxiv.org/abs/gr-qc/0403042) | **Paper.** Start with an open dense finite-jet exclusion in the vacuum data class. Passing to genuine constrained data requires a perturbation theorem. |
| 38 | [Oh–Tataru, Yang–Mills excision and extension](https://arxiv.org/pdf/1709.08604) | **Paper.** Formalize the annular Gauss correction under the paper's smallness and support assumptions. [Our ball calculation](../../constraints/README.md) supplies a model, with the charge obstruction explicit. |
| 39 | [Chatterjee, unbroken center symmetry implies confinement](https://arxiv.org/abs/2006.16229) | **Paper.** Target the implication for fundamental SU(2) Wilson loops. Check how slab boundary conditions compare to [our periodic flux estimate](../ym/reports/confinement.md). |
| 40 | [Long, smooth local isometric embedding in dimension four](https://arxiv.org/abs/2611.10598) | **Paper. Hard.** Formalize the algebraic Gram certificate first. The real-principal-type analysis for ten coordinates requires a separate solver. |
| 41 | [Yang–Wang, global smooth embedding in s+28](https://hexagonmath.org/2611.00153v1) | **Paper. Hard.** Track global errors against the correction radius and injectivity margin. See [the project comparison](../geometry/embedding/overview.md). |
| 42 | [Hong et al., scalar glueball Casimir scaling](https://arxiv.org/abs/1705.00286) | **Conjecture. Hard.** The dynamical link between the scalar mass and sharp string tension is missing. Our public countermodels concern weaker assumptions. |
| 43 | [Touati, reverse Burnett for null dusts](https://arxiv.org/abs/2402.17530) | **Paper. Hard.** Start with the constraint repair for finitely many beams. Evolution estimates are a major separate task. |
| 44 | [Reverse Burnett beyond symmetry](https://arxiv.org/abs/2506.21779) | **Research target. Hard.** Extend the continuum-of-directions result beyond U(1) symmetry. Seek bounds uniform in beam count and separation. |
| 45 | [Wilson confinement for fundamental SU(2)](https://arxiv.org/pdf/1803.01950#page=8) | **Research target. Hard.** Prove the area law at every positive coupling for the defining two-dimensional representation. The periodic vortex estimate is conditional on decay of a ratio. Item 34 gives no shortcut. |

The [public forward Burnett proof project](https://github.com/Oho1e/Burnett-Conjecture-Lean) concerns the opposite direction from 43–44. The [public global critical-dimension project](https://github.com/yang-wc25/global-isometric-embedding-lean) describes a blueprint at the time checked. The [local JanetCartan result](https://github.com/ivwumupy/JanetCartan/blob/bfbed1e1b5b191c0932f05b597406dc6e9374db1/JanetCartan/Geometry/IsometricEmbedding/Main.lean) starts at dimension five.

## Proof notes

### A. A polynomial identity for G45, G59 and G46

In the symmetric algebra, for every $p\ge2$,
$$
y(dz)^p=d(yz)(dz)^{p-1}-\tfrac12\,dy\,d(z^2)(dz)^{p-2}.
$$
Expand by the product rule. Polarization expresses a product of $p$ exact one-forms as a constant linear combination of $p$th powers of exact one-forms. Absorb the constants into complex $p$th roots, or real roots for odd $p$. All functions remain polynomial. This addresses the polynomial doubt just above G44 as well.

For a tensor on coordinate space, expand it in a fixed basis $(d\ell_j)^p$ of powers of linear forms. Substitute each coefficient for $y$ and $\ell_j$ for $z$. This preserves polynomial or entire dependence. Conversely, sums with polynomial or entire data have coefficients in the same class. For even real $p$, evaluating on a repeated real vector rules out negative values.

For a Stein source embedded holomorphically in $\mathbb C^N$, restrictions of ambient coordinate differentials generate its cotangent bundle. Their symmetric powers give a surjection of holomorphic bundles. Cartan theorem B applied to its kernel gives global holomorphic coefficients. Use A with $z$ a restricted linear form. The target dimension is finite. This argument makes no assertion about optimality or arbitrary Oka targets.

### B. An entire twist for G60

Put $E(x)=(1,x,x^2,x^3)$ and $X=uE(x)+vE'(x)$. Direct expansion gives
$$
X_1^2-X_0X_2=v^2,\qquad
(2X_1^3-3X_0X_1X_2+X_0^2X_3)/2=v^3.
$$
Write $p=2a+3b$ with $a,b\ge0$. Add $X_0^p$ to the product of those two polynomials raised respectively to $a,b$. The resulting homogeneous polynomial takes value $u^p+v^p$ on $X$. Polarize over the complex numbers into linear powers $\sum L_j^p$. Then $e_j=L_j\circ E$ are polynomials with
$$
\sum_j (u e_j+v e_j')^p=u^p+v^p.
$$
This gives both normalizations and all mixed cancellations, including the displayed cubic ODE. It works over the reals for odd degree as well. Unlike the [small-width cone construction](../geometry/pde/cone.md), it does not optimize the number of coordinates.

### C. The width question

G44 prints a square where the surrounding display and G45 indicate a $p$th power. We use the latter interpretation. The [strip theorem](../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/cone/fields.lean) applies to any global formula by restriction. The [affine packet](../geometry/pde/exact.md) uses $2p$ real analytic functions, with a matching [affine lower bound](../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/exact_result/rank.lean). A bounded-strip construction cannot be extended by a change of the coefficient alone without checking the differential identity.

### D. From Euclidean space to a manifold

Choose $m=S_p+n$ scalar functions $z_j$ so their differential powers span at each point. To justify this, a bad tuple of covectors lies in the zero set of one common nonzero homogeneous polynomial of degree $p$. Projectivizing that polynomial costs $S_p-1$ parameters and each covector loses at least one dimension. The bad set is semialgebraic of codimension at least $m-S_p+1=n+1$. Apply stratified first-jet transversality. A smooth right inverse of the resulting surjective bundle map gives smooth coefficients $a_j$.

On a compact source each coefficient is bounded. Normalize it by a constant and apply the [strip formula](../geometry/pde/cone.md) with arguments $(z_j,a_j/C)$, then restore the scale. On any smooth source substitute into the [global affine line formula](../geometry/pde/exact.md) using $2p$ coordinates per term. The remaining verification concerns the transversality and bundle argument. No lossless regularity claim is made for prescribed merely continuous coefficients.

### E. Stable topology for odd powers

For two representations $A,B$ of the same tensor, concatenate $((1-t)^{1/p}A,t^{1/p}B)$. This homotopes the padded inclusion to the fixed second block for $0\le t\le1$. For the regular locus choose $B$ regular. At least one scaled regular block survives at each time. Such a $B$ exists with $2S_p$ entries by writing each coefficient in a power basis as a sum of two nonzero odd powers, using a sufficiently large shift. The differential is onto by varying each linear form along itself. Use continuous pointwise shifts for section spaces. The construction proves nothing about removing the padding.

### F. Split signature

For a smooth order-zero rule $H(x,g(x))$, vary the first jet of $g$ arbitrarily. Comparing quadratic and linear terms shows the vertical image of $H_g$ is totally null and orthogonal to the horizontal image of $H_x$. The latter has metric $g$. Somewhere $H_g$ must have full rank $s$. Otherwise a maximal-rank patch has a nonzero smooth vertical kernel field, whose local flow changes the input metric pointwise while keeping the output map fixed, a contradiction. Thus for positive metrics $q_-\ge s$ and $q_+\ge s+n$. For a rule smooth across the zero metric, repeat the rank argument with care before asserting any stronger bound at zero.

For a fixed regular immersion $f$ in $s+1$ dimensions put $v=R_f(g)/2$, where $D\Phi_f R_f=I$. Then $(f+v,f-v)$ induces $g$ for the split form by cancellation. Its differential is injective since $f$ is immersive. This uses derivatives of $g$. For G39 embed a flat split space with form $Q$ into the quadric $Q(x)+2uv=1$ via $(x,1,(1-Q(x))/2)$. The induced metric is unchanged.

### G. Multiplicity and analyticity

Reserve an open anchor whose image spans the ambient affine space, a finite-point genericity condition. Pick disjoint tiny regions in another patch. In each, take a nonconstant injective parameter arc of supported solutions starting at the base map. Shrink the $j$th arc to have displacement below $2^{-j}$ in norms through order $j$ on a common compact chart. The series converges in every smooth norm. Disjoint supports preserve the metric and the anchor rules out congruences. Check the starting point, support and topology against [the family construction](../../results/gromov-77-multiplicity/lean/gromov/freedom/multiplicity.lean) before formalization.

On $S^n$, $n\ge2$, approximate a regular immersion in the relevant finite jet window by an analytic map, for instance by spherical harmonics. Its induced metric is analytic. A nontrivial smooth realization identical on a nonempty open patch cannot be analytic by the identity theorem. This gives examples for $q>s$. It leaves G81B and C untouched.

