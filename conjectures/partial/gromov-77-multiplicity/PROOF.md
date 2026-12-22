# Localized bendings and multiplicity of isometric maps

[Gromov, question 77](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69) asks about uniqueness and multiplicity of maps inducing a given metric. Here the question is how much the derivatives of a map at a point can change while its metric stays fixed and the map stays fixed outside a small neighbourhood.

Write $s=n(n+1)/2$ and $\Phi_h(f)=f^*h$. All manifolds are smooth, without boundary, Hausdorff and second countable. "Typically" means on a set of immersions $M\to\mathbb R^q$ that is open and dense among immersions in the strong Whitney topology.

Localized bendings. Fix charts, a point $p$ and a closed set $D$ with $p$ in its interior. Let $L=d\Phi_h(f)$. For $k\ge1$ let $m_k$ be the dimension of the span of the arrays $(\partial^\alpha V(p))_{0\le\alpha_i<k}$ over all smooth fields $V$ along $f$ with $LV=0$ and $V=0$ outside $D$. The truncation is rectangular, $k^n$ entries per component.

**Theorem 1 (dimension law).** Suppose a set $\mathcal U$ of maps admits a finite-order differential right inverse of $L$ as in [item 42](../gromov-42-curved-targets/), for a smooth target metric $h$ of any signature, and $f\in\mathcal U$. There is $b$, independent of $k$ and $D$, with
```math
qk^n\le m_k+s(k+b)^n,\qquad s\,k^n+m_{k+1}\le q(k+1)^n,\qquad \lim_{k\to\infty}\frac{m_k}{k^n}=q-s .
```
In particular this law holds on the generic family of item 42 whenever case $(n,q)$ of item 42 holds. For $4\to11$ the limit is one per derivative index. This counts realizable derivatives; it gives no parametrization by free functions.

**Theorem 2 (Euclidean dichotomy).** Let $n\ge1$, $q\ne s$, and let $M$ be connected, with more than one point, admitting an immersion into $\mathbb R^q$.

1. If $q<s$, typically every smooth $Y$ inducing the same metric as $X$ on a connected open set is a rigid motion of $X$ there, every infinitesimal bending is an infinitesimal motion, and $m_k=0$ for every closed $D$ with nonempty complement.
2. If $q>s$, typically $m_k>0$ for some $k$ at every point and every $D$, and the derivatives at $p$ of initial velocities of actual isometric paths supported in $D$ span exactly the bending arrays at every order. Hence they obey the law of Theorem 1.
3. Typically $m_k$ vanishes if and only if $q<s$, and is typically positive if and only if $q>s$.

**Theorem 3 (multiplicity).** Under the hypotheses of Theorem 2, typically $X$ is the only realization of its metric up to rigid motion if and only if $q<s$. Typically the following holds if and only if $q>s$: for every nonempty open $O\ne M$ and every $l$, there is a family $u\in[0,1]^l\mapsto Y_u$ with all derivatives jointly continuous in position and parameter, $Y_0=X$, every $Y_u$ in the generic class, $`Y_u^*\delta=X^*\delta`$, all $Y_u$ equal to $X$ outside a common compact subset of $O$, and $Y_v=BY_u+c$ with $B^{\mathsf T}B=I$ only if $u=v$.

**Theorem 4 (equivalences).** Let $n,q>0$, $q\ne s$, and $M$ as in Theorem 2. Generic differential inversion for all targets in the [background class](../../../frameworks/methods/lean/Gromov/Unification/Background.lean) holds if and only if localized bendings are typically abundant, if and only if some generic class realizes every localized bending germ by isometric paths, if and only if generic immersions typically slide (every local translation velocity is realized by a compactly supported isometric path), if and only if the cubes of Theorem 3 typically exist. Its negation is equivalent to typical vanishing of localized bendings, to typical kernel rigidity, to typical anchoring (a realization agreeing with $X$ near one point equals $X$) and to typical uniqueness up to rigid motion. The same equivalences hold with case $(n,q)$ of item 42 in place of the background class when $n\le9$, or $n\le3(q-s)+5$, or $n\le4(q-s)+3$ and $n<3(q-s+3)$, or $q\le s$.

All the conditions in Theorem 4 are decided by $q$ versus $s$, so the equivalences do not infer the open curved cases of item 42 from the Euclidean ones. The comparison does not cover congruence modulo reparametrization, arbitrary prescribed metrics, analytic maps or infinitely many parameters.

## Proof

**Step 1. Counting arrays.** If an operator $A$ of loss $b$ maps arrays of size $k+b$ in $T$ components to arrays of size $k$ in $S$ components, and every coordinate spike is, up to the image of $A$, in a subspace $B$, then $`|S|\,k^n\le\dim B+|T|(k+b)^n`$. (`truncate`, `reads`, `basis`, `count`)

**Step 2. Lower bound.** Localize a polynomial test field $V$ with a cutoff equal to $1$ near $p$ and supported in $D$. Split $V=(V-RLV)+RLV$, where $R$ is the right inverse. The first term is a localized bending. The second has arrays read by the finite-order rule of $R$ from at most $s(k+b)^n$ tensor entries. Polynomial tests span all $qk^n$ arrays, and Step 1 gives the lower bound. (`localize`, `rule`, `realize`, `split`, `remainder`, `lower`)

**Step 3. Upper bound.** The operator $L$, including the target metric term, uses one derivative, so it maps arrays of size $k+1$ to arrays of size $k$. Every output array is the array of a smooth symmetric tensor, which $R$ realizes, so the induced map is onto, and the bending arrays lie in its kernel. Rank–nullity gives the upper bound. (`differential`, `Differentiates.act`, `tensor`, `prescribe`, `onto`, `inside`, `full`, `upper`)

**Step 4. The limit.** The two bounds squeeze $m_{k+1}/(k+1)^n$ to $q-s$. Applied to the generic family of item 42 this gives Theorem 1. (`squeeze`, `density`, `curved`)

**Step 5. Above the threshold.** On the regular class of [microflexibility](../gromov-77-microflexibility/), with parametric lifting and integration of velocities, initial velocities of isometric paths supported in the interior of $D$ realize every localized bending germ. So the spans of path velocities and of bendings agree at every order, and Step 4 applies to the Euclidean metric. (`same_jets`, `abundant_of_law`, `flexible`)

**Step 6. Below the threshold.** By the strong form of [Cartan rigidity](../gromov-76-cartan-rigidity/), generic immersions are globally rigid and kernel rigid on every connected open set. A bending vanishing on the open complement of $D$ is then an infinitesimal motion that vanishes on an open set, and the affine span of the image forces it to vanish. (`zero_on_support`, `rigid`)

**Step 7. The dichotomy.** Two typical properties hold together on some immersion, since generic sets meet. Vanishing and abundance are incompatible on a connected source with two points. This gives the equivalences in Theorem 2. (`opposite`, `dichotomy`)

**Step 8. Cubes of realizations.** Choose $a\notin O$ and distinct $p_1,\dots,p_l\in O$. Put $d_i=X(p_i)-X(a)$, and $w_i=d_i$ if $d_i\ne0$, else the all-ones vector. A single lift prescribes the translations $\varepsilon u_iw_i$ on disjoint patches around the $p_i$, for the whole compact cube and a common $\varepsilon>0$. Then
```math
\|Y_u(p_i)-Y_u(a)\|^2=\begin{cases}(1+\varepsilon u_i)^2\|d_i\|^2,& d_i\ne0,\\ q\,\varepsilon^2u_i^2,& d_i=0,\end{cases}
```
and a rigid motion preserves these chords, so each determines $u_i\in[0,1]$. This works even at a self-intersection. (`moves`, `Motion.chord`, `recover`, `distinguish`, `many`)

**Step 9. Multiplicity.** Global rigidity gives uniqueness up to rigid motion below the threshold. Uniqueness and a cube with $l=1$ are incompatible on a source with two points. This gives Theorem 3. (`one`, `clash_many`, `multiplicity`)

**Step 10. Equivalences.** The background class of item 42 holds exactly when $q>s$, and so does case $(n,q)$ in the stated range. Combined with Theorems 2 and 3 and the path and motion criteria, this gives Theorem 4. $\qquad\blacksquare$ (`sharp_background`, `unified_background`, `geometric_tests`, `unified_layer`, `unified_reorder`)

## The critical dimension $q=s$

These theorems do not classify the metric fibres at $q=s$. Two cases are checked.

* $n=q=1$. Every immersion into $\mathbb R$ is kernel rigid, globally rigid, unique, anchored, and has vanishing localized bendings. No nonempty set of immersions $\mathbb R\to\mathbb R$ admits a finite differential inverse or is locally open, although every immersion can be approximated on compact sets by realizations of nearby positive metrics. No compact $1$-manifold immerses into $\mathbb R$. (`critical_one_one_typically`, `not_infinitesimal_one_one_real`, `not_locallyOpen_one_one_real`, `compact_open_one_one_real`, `not_exists_immersion_compact_one`)
* $n=2$, $q=3$. Convex surfaces with positive curvature have no compactly supported bendings. All maps in a strong Whitney window around the paraboloid have none, so abundance, local extension and generic path germs all fail typically. The paraboloid has vanishing localized bendings but is not kernel rigid. The saddle has no compactly supported bendings and is neither abundant, extendable, vanishing nor kernel rigid. (`darboux_convex_bending_zero`, `paraboloid_window_no_compact_bending`, `not_typically_abundant_two_three`, `not_typically_extends_two_three`, `not_generic_paths_germs_two_three`, `vanishes_not_implies_kernelRigid_two_three`, `saddle_phase_separation`)

## Lean

| File | Content |
|---|---|
| [Freedom.lean](lean/Gromov/Freedom.lean) | The library root |
| [Germ.lean](lean/Gromov/Freedom/Germ.lean) | Reading jets of fields at a point |
| [Count.lean](lean/Gromov/Freedom/Count.lean) | Truncated arrays and the counting inequality |
| [Rule.lean](lean/Gromov/Freedom/Rule.lean) | The finite-order rule of a right inverse on arrays |
| [SectionResult.lean](lean/Gromov/Freedom/SectionResult.lean) | Localizing test fields with a cutoff |
| [Splitting.lean](lean/Gromov/Freedom/Splitting.lean) | Bending arrays and the splitting $V=(V-RLV)+RLV$ |
| [Lower.lean](lean/Gromov/Freedom/Lower.lean) | The lower bound |
| [Operator.lean](lean/Gromov/Freedom/Operator.lean) | The linearized operator on arrays, with the target metric term |
| [Tensor.lean](lean/Gromov/Freedom/Tensor.lean) | Smooth tensors with prescribed arrays |
| [Upper.lean](lean/Gromov/Freedom/Upper.lean) | The upper bound |
| [Density.lean](lean/Gromov/Freedom/Density.lean) | The limit $q-s$ |
| [Paths.lean](lean/Gromov/Freedom/Paths.lean) | Path velocities have the same arrays as bendings |
| [Threshold.lean](lean/Gromov/Freedom/Threshold.lean) | Curved law, flexible and rigid sides, dichotomy, equivalences |
| [Cubes.lean](lean/Gromov/Freedom/Cubes.lean) | One lift for a cube of translations |
| [Chords.lean](lean/Gromov/Freedom/Chords.lean) | Chords separate the parameters |
| [Multiplicity.lean](lean/Gromov/Freedom/Multiplicity.lean) | Uniqueness, cubes of realizations, geometric equivalences |
| [Critical.lean](lean/Gromov/Freedom/Critical.lean) | The cases $1\to1$ and $2\to3$ |
| [Audit.lean](lean/Gromov/Freedom/Audit.lean) | Definitions and axiom reports |
