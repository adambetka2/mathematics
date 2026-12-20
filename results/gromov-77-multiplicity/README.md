# How many local changes preserve the metric?

[Lean statements](lean/gromov/freedom/threshold.lean) · [Nonlinear multiplicity](lean/gromov/freedom/multiplicity.lean) · [Audit](lean/gromov/freedom/audit.lean) · [Scope and earlier work](../../docs/plan/frontiers.md) · [The anchored test](../../docs/geometry/methods/unification.md)

Write $s=n(n+1)/2$ and $\Phi_h(f)=f^*h$. Take a point $p$ and a closed neighborhood $D$, as small as desired. Keep $f$ fixed outside $D$. How much can the derivatives of $f$ at $p$ change while leaving its metric unchanged?

| Dimension | For a generic Euclidean immersion on a nontrivial connected source |
| --- | --- |
| $q<s$ | Every other smooth realization is a rigid motion of it. A bending vanishing on a nonempty open patch vanishes everywhere. |
| $q=s$ | Finite differential inversion fails in Euclidean space. These theorems do not classify the metric fibres. |
| $q>s$ | Localized bending derivatives have asymptotic dimension $(q-s)k^n+o(k^n)$. Actual isometric paths yield the same spans. Every nonempty proper open region supports families of pairwise noncongruent realizations with arbitrarily many independent continuous parameters. |

The generic comparison assumes the source admits an immersion. It uses the strong Whitney topology relative to immersions. All maps and manifolds are smooth, without boundary, Hausdorff and second countable as in the [statements](../../docs/geometry/micro/statement.md). The pointwise counts below allow disconnected sources on the flexible side.

## The common calculation

Let $L=d\Phi_h(f)$. In any fixed source and target charts, take all smooth fields $V$ along $f$ with $LV=0$ and $V=0$ outside $D$. For $k\ge1$ let $m_k$ be the dimension of the linear span of their arrays
$$
(\partial^\alpha V(p))_{0\le \alpha_i<k}.
$$
Each of the $n$ indices ranges independently, giving $k^n$ entries per component. This is a rectangular truncation. No invariance of an individual finite array under a change of coordinates is needed.

[Density](lean/gromov/freedom/density.lean) applies whenever a simultaneous finite differential right inverse $R$ exists as in [item 42](../gromov-42-curved-targets/lean/gromov/curved/statement.lean), even for a curved metric. For a finite $b$ independent of $k$ and $D$ it gives
$$
qk^n-s(k+b)^n\le m_k,\qquad
m_{k+1}+sk^n\le q(k+1)^n,\qquad
\lim_{k\to\infty}\frac{m_k}{k^n}=q-s .
$$

* For the [lower bound](lean/gromov/freedom/lower.lean), [localize](lean/gromov/freedom/section_result.lean) a polynomial test field using a cutoff. Split it as $V=(V-RLV)+RLV$. The first term is a bending. Locality keeps both terms supported in $D$. The [finite order](lean/gromov/freedom/rule.lean) of $R$ bounds the dimension of all correction arrays by $s(k+b)^n$. The [polynomial tests](lean/gromov/freedom/count.lean) span the full $qk^n$-dimensional array space.
* For the [upper bound](lean/gromov/freedom/upper.lean), $L$ uses one derivative, including the [target metric term](lean/gromov/freedom/operator.lean). It sends the box of size $k+1$ to the box of size $k$. Every output array is realized by a [smooth tensor](lean/gromov/freedom/tensor.lean) followed by a solution of $LV=g$. The bending arrays belong to the kernel. Surjectivity suffices for this estimate.

For instance the limiting dimension per derivative index is one for $4\to11$ in every ambient metric covered by [the curved theorem](../gromov-42-curved-targets/lean/gromov/curved/reorder/range.lean). This counts the span of realizable derivatives. It gives no canonical parametrization by free functions.

## Where the three questions meet

1. **Item 42** supplies the inverse in the curved ranges proved here. [Freedom.curved](lean/gromov/freedom/threshold.lean) gives this dimension law and local extension of infinitesimal solutions on the same generic family. The calculation applies conditionally to every remaining dimension pair.
2. **Item 77** supplies generic inversion in the Euclidean case. On the regular class with [parametric lifting](../../docs/geometry/micro/lifting.md) and [integration of velocities](../../docs/geometry/methods/bendings.md), [same_jets](lean/gromov/freedom/paths.lean) identifies the span of derivatives of actual initial velocities with the bending span at **every** finite order. Localizing to the interior of $D$ suffices for equality. This step uses separate integration results for Euclidean space.
3. **Item 76** and [infinitesimal rigidity](../../methods/lean/gromov/bendings/below.lean) below the threshold force $m_k=0$ for every proper closed $D$ on a connected source. An ambient infinitesimal motion vanishing on the open exterior vanishes by local affine span. [Freedom.unified_reorder](lean/gromov/freedom/threshold.lean) links the tests by equivalences away from equality in the range where the truth of `Case42` is decided. The equivalences use the dimension theorem and do not infer the missing curved cases from the flat ones.

## Distinct maps in the same fibre

The second question numbered [77 in the survey](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69) asks about uniqueness and multiplicity. [Freedom.multiplicity](lean/gromov/freedom/multiplicity.lean) treats the smooth fibre through a generic **map**. Fix any nonempty proper open $O\subset M$ and $l\in\mathbb N$. Above the threshold, for a generic $X$ there is a family
$$
u\in[0,1]^l\longmapsto Y_u,\qquad
Y_0=X,\qquad Y_u^*\delta=X^*\delta
$$
fixed outside a common compact subset of $O$. All spatial derivatives are jointly continuous in position and parameter. [Freedom.many](lean/gromov/freedom/multiplicity.lean) keeps every member in the regular class. If $Y_v=B Y_u+c$ on $M$ with $B^\top B=I$, then $u=v$.

Choose $a\notin O$ and distinct $p_i\in O$. Put $d_i=X(p_i)-X(a)$ and $w_i=d_i$ if $d_i\ne0$, or the all-ones vector otherwise. On disjoint patches prescribe translations $t u_i w_i$. [One lift](lean/gromov/freedom/cubes.lean) works for the whole compact cube at a common $\varepsilon>0$. The squared chord to $a$ is
$$
\|Y_u(p_i)-Y_u(a)\|^2 =
\begin{cases}
(1+\varepsilon u_i)^2\|d_i\|^2 & d_i\ne0,\\
q\varepsilon^2u_i^2 & d_i=0.
\end{cases}
$$
[Chords](lean/gromov/freedom/chords.lean) proves that each determines $u_i$ uniquely. This works even at a self-intersection. Congruence here keeps the parametrization fixed and includes reflections. The theorem makes no claim modulo source reparametrizations, for arbitrary prescribed metrics, for analytic maps or for a single infinite product of parameters.

## Comparing all three questions

For connected nontrivial sources admitting an immersion, $n,q>0$ and $q\ne s$, [unified_background](lean/gromov/freedom/threshold.lean) and [geometric_tests](lean/gromov/freedom/multiplicity.lean) give the following equivalences. The assertion of generic differential inversion for **all** targets in the [specified class](../../docs/geometry/curved/background.md) holds exactly when localized bendings are abundant for generic Euclidean immersions, equivalently when they admit the local paths or the cubes above. Its negation is equivalent to generic Euclidean kernel rigidity and to generic uniqueness up to rigid motion. The common proof goes through the dimension inequality. These results do not convert flat motions to nonlinear paths on an arbitrary curved manifold.
