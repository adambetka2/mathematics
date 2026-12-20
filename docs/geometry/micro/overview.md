# Generic inversion of the Euclidean metric operator

[Exact statements](statement.md) · [Lean targets](../../../results/gromov-77-microflexibility/lean/gromov/targets.lean) · [Proof audit](../../../results/gromov-77-microflexibility/lean/audit.lean) · [Manifold argument](proof.md) · [Rigidity, lifting and curved targets](../../plan/extensions.md) · [The anchored motion test](../methods/unification.md) · [Counting local bendings](../../../results/gromov-77-multiplicity/README.md) · [Conjectures and prior work](../../plan/frontiers.md)

**[Theorem `Gromov.Targets.sharp_joint`](../../../results/gromov-77-microflexibility/lean/gromov/threshold.lean)** proves the following equivalence in Lean for $n>0$.

$$
\mathcal{P}(n,q)
\quad\Longleftrightarrow\quad q>\frac{n(n+1)}2.
$$

Here $\mathcal{P}(n,q)$ requires both generic differential inversion and local openness for every source of dimension $n$. For $n=4$ the least target dimension is **11**. The target is Euclidean. The source is any nonempty Hausdorff second-countable smooth manifold without boundary. The open dense family uses the strong Whitney topology, with a common finite derivative order in each neighborhood and locally varying tolerances.

* **Infinitesimal inversion.** There is a common right inverse of the linearized metric operator on this family. The inverse is smooth in a finite jet of the map and linear in a finite jet of the tensor.
* **Nonlinear openness.** Every sufficiently small smooth change of the induced metric is attained exactly by a nearby map in the same family. The [convergence proof](proof.md#5-correct-the-metric-exactly-on-a-compact-patch) is formalized, including derivative loss and the noncompact case.
* **Sharpness.** At or below the bound even one smooth map on a nonempty open coordinate domain cannot have a finite differential right inverse. The argument leaves nonlinear openness alone at equality undecided.

This is a formalization of the infinitesimal assertion in [Gromov's item 77](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69) and the associated [local openness question](https://arxiv.org/pdf/1711.01709#page=2). See [the precise statements](statement.md) for all quantifiers. The [extensions](../../plan/extensions.md) prove [local Cartan rigidity](../../../results/gromov-76-cartan-rigidity/README.md) below the threshold, parametric short lifting for regular sections with common representatives and several curved-target cases. The full curved-target question remains open in this project. The translation from the published question to these definitions warrants independent mathematical review. No priority claim is made.

## Why one extra dimension matters

At each point a metric has $s=n(n+1)/2$ independent components. Why should $s$ coordinates fail when there are exactly $s$ equations? The linearized operator $D=L_X$ kills constant translations. If $DR=1$, then $1-RD$ fixes every translation. A nonzero entry of this differential operator lets us prescribe an additional scalar jet independently of all $s$ metric jets. Counting their derivatives forces $q\ge s+1$.

For sufficiency we work with the formal adjoint. Above the threshold, a maximal-rank argument recovers the value of a symmetric density from finitely many derivatives of the adjoint equations at a generic jet. A single such calculation can fail somewhere along an immersion. The key step is to show that **simultaneous failure has codimension greater than $n$** by producing more equations at successive jet orders. A generic map then avoids the failure set everywhere. Transposing gives a differential right inverse. To solve the nonlinear problem, the exact identity $\Phi(X+Y)=\Phi(X)+L_XY+\Phi(Y)$ leaves a quadratic error, and smoothing the corrections controls the loss of derivatives.

## Checked results

| Result | Lean entry point | Scope |
| --- | --- | --- |
| Local rigidity below the threshold | [`Rigidity.cartan`](../../../results/gromov-76-cartan-rigidity/lean/gromov/rigidity/manifold.lean) | Local uniqueness up to rigid motion against every smooth competitor for a relatively open dense family of immersions. |
| Fixed patch versus local deformation | [`Unification.dichotomy`](../../../methods/lean/gromov/unification/threshold.lean) | On a nontrivial connected source admitting an immersion, generic behavior is characterized on both strict sides. |
| Sharp joint threshold | [`sharp_joint` and `sharp_joint_four`](../../../results/gromov-77-microflexibility/lean/gromov/threshold.lean) | The same definitions on both sides. [Flat](../../../results/gromov-77-microflexibility/lean/gromov/flat.lean) specializes the universal assertion to Euclidean space. |
| Nonlinear local openness | [`joint` and `locally_open`](../../../results/de-leo-smooth-openness/lean/gromov/joint.lean) | The original joint target for every allowed manifold. |
| Uniform patch theorem | [`localized`](../../../results/de-leo-smooth-openness/lean/gromov/localized.lean) | Compactly supported smooth metric increments, with a moving base and an explicit finite order of smallness. |
| Global infinitesimal inversion | [`microflexibility`](../../../results/gromov-77-microflexibility/lean/gromov/micro.lean) | The exact target A for arbitrary smooth manifolds as specified above. |
| Whitney-open dense family | [`goodSet`](../../../results/gromov-77-microflexibility/lean/gromov/density.lean) | Locally finite compact sets and individual strict tolerances. |
| Global formula | [`global_linear`](../../../results/gromov-77-microflexibility/lean/gromov/glue.lean), [`globalRule_eq`](../../../results/gromov-77-microflexibility/lean/gromov/micro.lean) | The local inverses combine into a single smooth variation, computed in every atlas chart. |
| Sharp threshold | [`sharp_domain` and `sharp_four`](../../../results/gromov-77-microflexibility/lean/gromov/local_result.lean) | Both directions for existence on an entire nonempty real open domain. |
| Uniform formula | [`Targets.patch`](../../../results/gromov-77-microflexibility/lean/gromov/patch.lean) | Open jet domain, simultaneous smooth rule linear in the tensor jet, inversion and immersion. |
| Smooth perturbations | [`avoid`](../../../results/gromov-77-microflexibility/lean/gromov/local_result.lean), [`chart_dense`](../../../results/gromov-77-microflexibility/lean/gromov/patch.lean) | Fixed finite family per chart, dense parameters for every map. |
| Necessary bound $q>n(n+1)/2$ | [`RealChart.necessary_dimension`](../../../results/gromov-77-microflexibility/lean/gromov/lower.lean) | Every smooth map on every nonempty real open coordinate patch of positive dimension. Tests use actual smooth fields and Fréchet derivatives. |
| Square case | [`extra_copy`](../../../results/gromov-77-microflexibility/lean/gromov/obstruction.lean) | An assumed differential splitting and a constant translation supply an extra independently prescribable scalar jet. |
| Ordinary coefficients | [`system_prolonged`](../../../results/gromov-77-microflexibility/lean/gromov/formula.lean), [`lift_holonomic`](../../../results/gromov-77-microflexibility/lean/gromov/partial_result.lean) | Derives the necessary compatibility from finite sums of smooth coefficients times partial derivatives. |
| Seed for all $q>s$ | [`adjoint_seed`](../../../results/gromov-77-microflexibility/lean/gromov/seed.lean), [`generic_jet`](../../../results/gromov-77-microflexibility/lean/gromov/generic_jet.lean) | A single finite formula recovers the value of a symmetric density from prolonged adjoint equations on a dense open set of jets. |
| Rank perturbation | [`Pencil.tangent` and `Pencil.seed`](../../../methods/lean/gromov/pencil.lean) | A general real linear-algebra argument giving a determinant certificate. |
| Reverse equation | [`reverse_onto`](../../../results/gromov-77-microflexibility/lean/gromov/reverse.lean) | A triangular argument works for every nonzero density value, including singular matrices. |
| Multiplier descent | [`minor_power`](../../../methods/lean/gromov/multiplier.lean), [`stacked_divergence`](../../../results/gromov-77-microflexibility/lean/gromov/normal.lean) | Normal rows and gradient rows yield the power $2m$ without dividing by the original multiplier. |
| Components | [`component_obstruction`](../../../results/gromov-77-microflexibility/lean/gromov/component.lean) | A component equation can be used after contraction to a coefficient subring. Applies under the stated differential-module and evaluation hypotheses. |
| Counts | [`counts.lean`](../../../results/gromov-77-microflexibility/lean/gromov/counts.lean) | Checks numerical inequalities, not the geometric dimension estimates to which they would apply. |

See [audit.lean](../../../results/gromov-77-microflexibility/lean/audit.lean) for the fully qualified theorem names.

### How the lower bound works

Assume $DR=1$ and put $P=1-RD$. Then $DP=0$. Since $D$ kills translations, $P$ fixes each constant translation. A scalar entry of $P$ is nonzero. Select its largest derivative index in lexicographic order over the whole patch. At a point where its coefficient is nonzero, every differentiated row has that same leading coefficient with a shifted index.

For a box of $k^n$ derivatives per component, we can independently inject the $s$ equation slots via $R$ and one additional scalar slot via $P$. Truncation to a box of side $k+1$ on the input side suffices because $D$ is first order. This would give

$$
 (s+1)k^n \le q(k+1)^n.
$$

For $q\le s$, already $k=(s+1)n+1$ contradicts this inequality. The proof does not assume the derivative symbol of $D$ is invertible. It allows arbitrary finite order for $R$, including order zero.

### How the first multiplier works

Write $A(X)e$ for the derivatives of the symmetric divergence expression and $v(e)$ for its input density at the center. Each unordered slot occurs once. The off-diagonal slots are shared equally between the two orderings in the divergence. The adjoint of the linearization for the resulting slot pairing is $-2A$ at order zero.

The normalization in the code can be checked at one mixed component. For an unordered dual input $e$ put $E^{ii}=e_{ii}$ and $E^{ij}=e_{\{i,j\}}/2$ for $i\ne j$. Thus the full contraction against a symmetric tensor counts each independent slot once. [Symbol](../../../results/gromov-77-microflexibility/lean/gromov/symbol.lean) and the `observed` rows of [Prolong](../../../results/gromov-77-microflexibility/lean/gromov/prolong.lean) use $A=\operatorname{div}(E\,dX)$ before prolongation. The universal equation `F` uses $2A$, with diagonal weights doubled and mixed weights unchanged. Hence the adjoint of the linearization is $-2A=-F$ in that code. Multiplying an equation by $2$ leaves its generated module unchanged over the reals.

With $k=(s+1)n+1$, the formal density has $s(k+1)^n$ entries and the output has $qk^n$. The latter is larger when $q>s$. For fixed $v(e)\ne0$ the map $Y\mapsto A(Y)e$ is onto. Take a maximal-rank $A(X)$. If $e$ is in its kernel, $A(Y)e$ must lie in its image for every $Y$. Otherwise the columns at $X+tY$, with one extra column obtained from $e/t$, stay independent for sufficiently small nonzero $t$. This contradicts maximality. Hence $v(e)=0$.

A fixed compression $M(X)$ is the identity somewhere. The adjugate formula gives a certificate valid at every jet after multiplication by $\det(M)^2$. The determinant is nonzero on an open dense set, proved by restricting it to a line. `adjoint_finite` shows that all coefficients read only positive derivative indices with each entry at most $k+1$. This box bound differs from the total-order estimate in the draft.

### Universal equations and finite order

The ring in [universal.lean](../../../results/gromov-77-microflexibility/lean/gromov/universal.lean) contains variables for all derivative indices. A subalgebra $A_a$ uses just the positive orders through $a$. The formal rows form a free module on the derivatives of the symmetric density. Define $I$ using the submodule generated by all differentiated equations and $I_a=I\cap A_a$. This allows a certificate for a multiplier of order $a$ to use equations of higher order.

[universal_seed.lean](../../../results/gromov-77-microflexibility/lean/gromov/universal_seed.lean) identifies the squared determinant as an element of $I$. [truncation.lean](../../../results/gromov-77-microflexibility/lean/gromov/truncation.lean) proves that each $A_a$ is Noetherian and $I_{n(k+1)}\ne0$ for $q>s$. For $n=4$ the verified bound starts at $184$. This is an upper bound on the order of the first nonzero multiplier. It gives no order bound for an inverse along a generic map. [universal_component.lean](../../../results/gromov-77-microflexibility/lean/gromov/universal_component.lean) checks the ordered and unordered slot conventions and proves that all the specified stacked determinants must vanish over a bad extension of a generic component.

### Why differentiating a singular equation helps

Here $E$ denotes the symmetric density in matrix coordinates. For the $a$th Euclidean component put $v_a^i=\sum_j(\partial_jX^a)E^{ij}$. Work modulo the differential module of the divergences $\sum_i D_i v_a^i$, with $D_i$ the total derivative. If $w$ clears every value of $E$, then every $wv_a^i$ vanishes modulo this module. Subtract $w$ times the original divergence from the divergence of $wv_a$. This gives

$$
 \sum_i D_i w\, v_a^i \equiv 0.
$$

There are also rows involving only the Hessian of $X$ and the values of $E$. Take a linear combination of the divergences whose coefficients annihilate every column of $dX$. This cancels all derivatives of $E$. Form a square matrix $A_f$ of linear combinations of these normal rows and the rows $\sum_i D_i f\,v_a^i$. Write $\Delta=\det A_f$.

Suppose $w=\Delta^a f^{r+1}$ clears $E$. Multiply the displayed identity by $\Delta$ before expanding. The terms involving $D_i\Delta$ are multiples of $wv_a^i$ and vanish. Divide by the nonzero integer $r+1$. The result is that $\Delta^{a+1}f^r$ clears $A_f E$. Multiplying by the adjugate gives

$$
 \Delta^a f^{r+1}\in I\quad\Longrightarrow\quad
 \Delta^{a+2} f^r\in I.
$$

Consequently $f^m\in I$ implies $\Delta^{2m}\in I$, even where the determinant vanishes. See [Multiplier](../../../methods/lean/gromov/multiplier.lean) and [Normal](../../../results/gromov-77-microflexibility/lean/gromov/normal.lean).

A generic point of a component of the order-$k$ bad locus has kernel a minimal prime $P$ of $I_k$. For $f\in P$, [Prime](../../../methods/lean/gromov/prime.lean) gives $h\notin P$ with $(fh)^m\in I_k$. Use $fh$ in the derivative rows and scale the normal rows by $h$. At the point in question the whole matrix becomes $h A_f$, since $f=0$. Its determinant uses coefficients only through $k+1$. If an extension is still bad, the determinant must vanish there by the power implication. Since $h\ne0$ there, every such $A_f$ is singular. This is the [component obstruction](../../../results/gromov-77-microflexibility/lean/gromov/component.lean). It avoids assuming that $I_k$ is radical or that one can differentiate an arbitrary equation after taking the quotient.

### A different proof for the exceptional two-jets

Write $Z(E,v)=H(E)+Uv$ for the second and first derivatives taken together. Over a field $K$ extending a base field $k$, define the space of relations by

$$
 T_Z = \{t : K^q\to\operatorname{Sym}_n(K)\oplus K^n
            \mid \operatorname{tr}((\delta Z)t)=0
            \text{ for every }k\text{-derivation }\delta:K\to K\}.
$$

The theorem [good_direction](../../../results/gromov-77-microflexibility/lean/gromov/differential.lean) says that when $k$ is infinite and $\dim_K T_Z\le n$, the map $U$ is injective and for some $x\ne0$ over $k$,

$$
 Z(E,v)=0,\quad Ex=0\quad\Longrightarrow\quad (E,v)=0.
$$

Here is the key idea. If the stack fails in every base direction and $\dim\ker Z\le n$, pick a nonzero kernel vector $u=(E,v)$ and a nonzero functional $b$ annihilating the evaluation of $\ker Z$ at $x$. Then $b(E'x)=c(Z(E',v'))$ for some $c$. Differentiate the two kernel equations at fixed $x$. It follows that $u\otimes c$ belongs to $T_Z$. The large-kernel and rank-deficient cases follow from rank-nullity.

Test such relations on the finite list of matrices $ww^\top$ for $w=e_i$ and $w=e_i+e_j$. For each $w$ the test gives a matrix $A_w(t)$, which on the chosen relation is $b(w)(w^\top x)E$. At least one test is nonzero, every test vanishes for $w^\top x=0$, and each matrix kills $x$. Imposing one scalar condition on $x$ therefore removes at least one dimension of the possible relations, giving $\dim T_Z\ge n$. For the extra dimension, choose $x$ outside the kernels of one nonzero matrix from each active test. Some test then has two independent outputs, one killing $x$ and one moving it. Its kernel still needs dimension at least $n-1$. See [conormal.lean](../../../methods/lean/gromov/conormal.lean), [exceptional.lean](../../../results/gromov-77-microflexibility/lean/gromov/exceptional.lean) and [two_jet.lean](../../../results/gromov-77-microflexibility/lean/gromov/two_jet.lean).

### Differentiating a putative kernel

For a polynomial $f$ of order $a\ge2$ suppose a partial derivative in an order-$a$ variable is nonzero at the point. Assume the variables of order $a+1$ can be varied independently by field derivations fixing the lower orders. [motion.lean](../../../results/gromov-77-microflexibility/lean/gromov/motion.lean) proves that given any constant direction $x$, some such derivation has $\delta g=x$ for $g=d_H f$. A lexicographic pivot in [shift.lean](../../../results/gromov-77-microflexibility/lean/gromov/shift.lean) deals with the symmetry of repeated derivatives.

Now take a good direction $x$. If $u=(E,v)$ is in the kernel at $g$, all iterates $u_j=\delta^j u$ lie in $\ker Z$ and their matrix parts satisfy

$$
 E_{j+1}g=-(j+1) E_j x .
$$

On the finite-dimensional span of the $u_j$, evaluation at $x$ is injective and its image lies inside the image of evaluation at $g$. Thus evaluation at $g$ is injective there as well, forcing $u=0$. This characteristic-zero argument is checked in [chain.lean](../../../results/gromov-77-microflexibility/lean/gromov/chain.lean). It avoids choosing a second generic point. The next step establishes the required hypotheses in the case where the codimension fails to grow.

### Why the bad locus must shrink

The argument is algebraic over extension fields of the reals. Say a point has defect at most $d$ through order $a$ if one can discard at most $d$ coordinates among the positive derivatives through $a$ and leave an algebraically independent list. A bad point annihilates the contracted multiplier ideal $I_a$.

1. [Defect](../../../results/gromov-77-microflexibility/lean/gromov/defect.lean) bounds the dimension of $T_Z$ by that defect. [Extension](../../../methods/lean/gromov/extension.lean) extends prescribed consistent derivations to the ambient field in characteristic zero.
2. [Bridge](../../../results/gromov-77-microflexibility/lean/gromov/bridge.lean) produces a polynomial normal minor from an injective stack. This contradicts the component obstruction if an equation of a generic component has a nonzero highest-order partial and the next layer is free. [Orbit](../../../results/gromov-77-microflexibility/lean/gromov/orbit.lean) treats first derivatives by infinitesimal target transformations. [Propagation](../../../results/gromov-77-microflexibility/lean/gromov/propagation.lean) handles intervening layers which carry no new equations.
3. [Strict](../../../results/gromov-77-microflexibility/lean/gromov/strict.lean) proves that passing to a strictly smaller prime gains at least one independent coordinate. Thus if defect fails to increase, one has a minimal prime at the old order and a free next layer. [Growth](../../../results/gromov-77-microflexibility/lean/gromov/growth.lean) rules this out until defect exceeds $n$. The final order bound for the contracted ideal is $L=n(k+1)+n$, hence $188$ for $n=4$.
4. [Eliminate](../../../results/gromov-77-microflexibility/lean/gromov/eliminate.lean) provides a nonzero multiplier avoiding any specified $n$ coordinates. [Frame](../../../results/gromov-77-microflexibility/lean/gromov/frame.lean) differentiates polynomials to find regular equations through each bad point and repeats while excluding previous pivots. A finite pool suffices and the selected Jacobian minor is triangular. [Denominator](../../../results/gromov-77-microflexibility/lean/gromov/denominator.lean) takes the sum of squares of generators of $I_L$ to obtain a single real denominator $b$ with exactly that bad set. The order $L$ bounds the derivatives entering $b$ only.

### Back to the linearized metric

[Transpose](../../../results/gromov-77-microflexibility/lean/gromov/transpose.lean) transposes identities in the free differential module. Every derivative transferred across the pairing contributes a minus sign. [Plan](../../../results/gromov-77-microflexibility/lean/gromov/plan.lean) selects finite expressions once, before choosing a chart, a map or an input tensor. It applies the transposed formula to $h/b$, keeping the divisions inside the derivatives. [SmoothModel](../../../results/gromov-77-microflexibility/lean/gromov/smooth_model.lean) interprets these expressions in actual smooth functions. [Ordinary](../../../results/gromov-77-microflexibility/lean/gromov/ordinary.lean) expands them as finite sums of smooth coefficients times partial derivatives, precisely the class used in the obstruction theorem.

### Passage to an entire domain

[Monomials](../../../results/gromov-77-microflexibility/lean/gromov/monomials.lean) and [Family](../../../results/gromov-77-microflexibility/lean/gromov/family.lean) construct a single finite list of smooth perturbations. At every center the top-order entries are constant. All additional lower entries are triangular, so the family spans the necessary jets at every point. [Submersion](../../../results/gromov-77-microflexibility/lean/gromov/submersion.lean) identifies the formal Jacobian with columns of the ordinary derivative along parameter lines.

Write $N$ for the number of parameters. In the $N+n$ dimensional joint space of parameters and positions, the bad set lies in a finite union of regular zero loci of $n+1$ equations. [Avoid](../../../methods/lean/gromov/avoid.lean) uses local Lipschitz parametrizations by derivative kernels to bound their Hausdorff dimension by $N-1$. Projection to the parameters preserves the bound. The complement is dense. This rules out even a single exceptional point for the chosen parameters.

[Rational](../../../results/gromov-77-microflexibility/lean/gromov/rational.lean) moves the differentiations through the polynomial coefficients and the reciprocal symbolically. [Rule](../../../results/gromov-77-microflexibility/lean/gromov/rule.lean) extracts a uniform finite order and proves the compiled expression agrees with the differential solution. [ReadTower](../../../results/gromov-77-microflexibility/lean/gromov/read_tower.lean) reads each partial from the iterated Fréchet derivatives of the original statement. [JetRule](../../../results/gromov-77-microflexibility/lean/gromov/jet_rule.lean) and [Immersion](../../../results/gromov-77-microflexibility/lean/gromov/immersion.lean) prove smoothness of the common formula, its right-inverse identity and the rank of the map.

### Passage to an arbitrary manifold

[Cover](../../../results/gromov-77-microflexibility/lean/gromov/cover.lean) constructs nested compact chart sets. On the inner sets the good condition is open by compactness, with independent tolerances and one uniform order. [Atlas](../../../results/gromov-77-microflexibility/lean/gromov/atlas.lean) transfers immersion between coordinate systems. [Spread](../../../results/gromov-77-microflexibility/lean/gromov/spread.lean) cuts off each perturbation on the larger sets. [Tolerances](../../../results/gromov-77-microflexibility/lean/gromov/tolerances.lean) and [Density](../../../results/gromov-77-microflexibility/lean/gromov/density.lean) show that each correction can preserve the entire prescribed window and the earlier good conditions. The larger sets are locally finite, so the sequence eventually stops changing in a neighborhood of each point. [Stationary](../../../results/gromov-77-microflexibility/lean/gromov/stationary.lean) proves that the strict inequalities survive.

[Transport](../../../results/gromov-77-microflexibility/lean/gromov/transport.lean) checks the covariance law. [Partition](../../../results/gromov-77-microflexibility/lean/gromov/partition.lean), [Piece](../../../results/gromov-77-microflexibility/lean/gromov/piece.lean) and [Glue](../../../results/gromov-77-microflexibility/lean/gromov/glue.lean) prove that the local solution applied to $\chi_i h$ contributes exactly $\chi_i h$ in every chart, and hence the sum solves the global linearization.

[Rate](../../../results/gromov-77-microflexibility/lean/gromov/rate.lean) and [ReadAlong](../../../results/gromov-77-microflexibility/lean/gromov/read_along.lean) implement repeated differentiation of a weighted pullback by a chart transition. [Rebase](../../../results/gromov-77-microflexibility/lean/gromov/rebase.lean) applies this to maps and tensors. [PieceRule](../../../results/gromov-77-microflexibility/lean/gromov/piece_rule.lean) checks smoothness and vanishing off the support even on arbitrary jet arrays. [Micro](../../../results/gromov-77-microflexibility/lean/gromov/micro.lean) assembles the smooth rule in each chart and verifies the open domain, the uniform order and the agreement with the same global solution.

### Nonlinear local openness

The metric changes by exactly a linear term plus the metric of the displacement. [Machine](../../../results/de-leo-smooth-openness/lean/gromov/machine.lean) applies the differential inverse to the residual. [Smoothing](../../../results/de-leo-smooth-openness/lean/gromov/smoothing.lean) smooths that correction with finite propagation. [Rapid](../../../results/de-leo-smooth-openness/lean/gromov/rapid.lean) proves rapid decay from finite smallness and [Exact](../../../results/de-leo-smooth-openness/lean/gromov/exact_result.lean) proves the limit equation. [Colors](../../../results/de-leo-smooth-openness/lean/gromov/colors.lean) refines the chart cover into at most $n+1$ nonempty rounds of disjoint compact sets. [Rounds](../../../results/de-leo-smooth-openness/lean/gromov/rounds.lean) controls the derivative loss uniformly and realizes the full increment on the original manifold.

### Scope of the review

Read [Targets](../../../results/gromov-77-microflexibility/lean/gromov/targets.lean) first. It fixes the manifold class, the overlap law, the jet topology and the quantifiers. [Threshold](../../../results/gromov-77-microflexibility/lean/gromov/threshold.lean) packages the same joint assertion at fixed dimensions. [proof.md](proof.md) explains the analytic and geometric argument. The earlier handwritten draft is historical. In particular its tentative order counts differ from the rectangular truncations proved here.

## Reproduce

Use the single toolchain in [`lean-toolchain`](../../../lean-toolchain). From `math` run the verification script, which includes the bootstrap and build.

```sh
./verify.sh
```

The bootstrap script (`checks/bootstrap.sh`) fetches the pinned [Lean downstream snapshot](https://github.com/leanprover/downstream-lean4/tree/50675b4f6bbce9b2c9e91d8d1f5ab4499a5bced8) into the ignored `.lake` directory. [Two compatibility changes](../../../checks/nightly.patch) select the second component returned by the pretty-printer and remove an inapplicable `Fintype` instance for a proof-valued dependent pair. Neither changes the Lean kernel or adds an axiom. Once bootstrapped, `lake build` suffices for incremental builds.

The verification script prints the axiom dependencies of the roots in `results/gromov-77-microflexibility/lean/audit.lean`, exports those roots and their transitive dependencies, and runs `lake check --from-export … --paranoid`. This checks the selected proofs with the default kernel, the paranoid kernel, con-leche and con-ron. The only logical dependencies reported for the main results are `propext`, `Classical.choice` and `Quot.sound`. See [docs/index.md](../../index.md#fast-lookup-commands) for verification commands. Kernel checking does not assess novelty or the fidelity of a mathematical formalization.
