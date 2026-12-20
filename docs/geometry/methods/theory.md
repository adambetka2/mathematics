# Three tools for differential equations

[Lean imports](../../../methods/lean/gromov/theory_result.lean) · [Audited roots](../../../methods/lean/gromov/theory_result/audit.lean) · [Worked example](../../../results/gromov-76-cartan-rigidity/README.md) · [Nonlinear applications](../../plan/pde.md)

The starting question is whether two unknown maps satisfying a differential relation can carry as many independently variable derivatives as one arbitrary map. The tools below apply to differential identities over fields of characteristic zero. The passage to ordinary smooth maps is a separate step.

## 1. Count independent relations, including derivatives

Work over a field $K$ with commuting derivations $D_i$. Let $T_i$ act on a $K$-vector space by the connection rule $T_i(av)=D_i(a)v+aT_i v$. For a finite list $u_s$, assign weights $w_s$ and give $T^\alpha u_s$ weight $|\alpha|+w_s$. The [system](../../../methods/lean/gromov/theory_result/filtered.lean) records the jets and the required shift rule. The [symbol rules](../../../methods/lean/gromov/theory_result/rules.lean) keep the highest weighted layer in each identity, so a differentiated weight-zero term and an undifferentiated weight-one term can appear together.

Suppose $m$ entries are present, $j$ chains of derivatives are linearly independent in every finite box, and the symbols of the relations have rank at least $r$ at one covector. For the first-order bounds in [Rank](../../../methods/lean/gromov/theory_result/rank.lean),

$$
(r+j)k^n\le m(k+1)^n,\qquad r+j\le m.
$$

Indeed, the nonzero minor at that covector gives independent polynomial symbol rows. Multiplying them by all monomials with exponents below $k$ keeps them independent. The leading weighted layer of a putative dependence among the actual prolonged rows would give a dependence among those polynomial rows. The independent chains survive in the quotient by the relations. See [Independent](../../../methods/lean/gromov/theory_result/independent.lean) and [Box](../../../methods/lean/gromov/theory_result/box.lean).

[System.compare](../../../methods/lean/gromov/theory_result/comparison.lean) gives the useful equality case. If $m-j$ chosen symbol columns are independent, every other column lies in their span. **The chosen columns may include entries from the independent chains.** This freedom matters in the first rigidity comparison.

To obtain actual independent chains, use [Forms](../../../methods/lean/gromov/theory_result/forms.lean). Write $da(\delta)=\delta a$ for any field derivation $\delta$ and set

$$
(T_i\omega)(\delta)=D_i(\omega(\delta))-\omega([D_i,\delta]).
$$

Then $T_i(da)=d(D_i a)$. The assumption [Mobile](../../../methods/lean/gromov/theory_result/generic.lean) means that for each individual map coordinate and derivative there is a derivation varying that coordinate alone among the original jets. Such derivations need not commute with the horizontal derivatives. [Constants](../../../methods/lean/gromov/theory_result/constants.lean) also proves independence of the first derivatives in a fixed direction modulo differentials of any finite list of constants in that direction.

## 2. Compare many covectors by a finite spectrum

Suppose $y=Mz_t+P_tw_t$, where $M$ has independently movable columns, each $P_t$ is constant under variations, and the combined matrix has fewer columns than rows. For column $j$ choose a linear family of derivations $\delta_v$ changing that column by $v$ and fixing the others. Then

$$
\delta_v y-(z_t)_j v\in\operatorname{im}[M,P_t].
$$

The map $v\mapsto\delta_v y$ is fixed. Subtracting $(z_t)_j$ times the identity makes it nonsurjective, so $(z_t)_j$ is an eigenvalue. Each coordinate has only finitely many choices. Thus for infinitely many $t$ one vector $z_t$ repeats infinitely often. [Columns](../../../methods/lean/gromov/theory_result/columns.lean) and [Repeat](../../../methods/lean/gromov/theory_result/repeat_result.lean) give the full argument. The remaining intersection of the images of $P_t$ is specific to the equation.

## 3. Turn a formal implication into finite tests

Let $I$ be an ideal stable under commuting horizontal derivatives, and let $z$ vanish at every differential-field solution of $I$ with a mobile original map $X$. Assume one horizontal derivative shifts the original jet variables. For **any finite list** $B$ of those variables, [clear](../../../methods/lean/gromov/theory_result/clear_result.lean) produces a nonzero polynomial $f$ in the remaining original jets and some $k\ge0$ such that

$$
f(X)z^k\in I.
$$

Otherwise choose a prime disjoint from all such products and then a minimal prime over $I$ inside it. The derivations descend to its fraction field by [Fraction](../../../methods/lean/gromov/theory_result/fraction.lean). Algebraic independence outside $B$ and horizontal stability force full independence by [Omission](../../../methods/lean/gromov/theory_result/omission.lean), contradicting the original vanishing implication.

[Certificates](../../../methods/lean/gromov/theory_result/certificates.lean) converts a plentiful collection of such polynomial tests into one polynomial defining an open relation with a finite cover of the failures by regular equations of codimension at least $n+1$. The smooth transversality and manifold arguments use [Transverse](../../../results/gromov-42-curved-targets/lean/gromov/curved/transverse.lean) and [Source](../../../results/gromov-42-curved-targets/lean/gromov/curved/source.lean).

There is an important limitation for item 42. The ideal of consequences of an equality between two metrics is stable under every total derivative. The ideal of value multipliers for an adjoint system has no such automatic stability. Differentiating $fE=0$ gives $(D_i f)E=-fD_i E$. Dropping the term on the right would invalidate the argument.

[The curved background construction](../curved/background.md) uses this distinction. Place the stable ideal of identities of the chart family inside the equation module first. Then form the multiplier ideal. A failure would give independent polynomials in the connection derivatives even as functions on the original family. This rules out the failure for the class in [Background.manifold](../../../results/gromov-42-curved-targets/lean/gromov/curved/background/manifold.lean).
