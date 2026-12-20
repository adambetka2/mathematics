# The higher isometric operator at every point

In coordinates let $X:\mathbb R^n\to\mathbb R^q$, $s_j=\binom{n+j-1}j$ and

$$
\Psi_2(X)=\left(\langle X_i,X_j\rangle,\frac{\langle X_{ij},X_{kl}\rangle+
\langle X_{ik},X_{jl}\rangle+\langle X_{il},X_{jk}\rangle}{3}\right).
$$

For **every** $n\ge1$ and $q>s_2+s_4$ there is one strong Whitney open dense family of smooth maps, one finite jet order and one smooth inverse machine working at every point. Fix a member $Y$ and compact sets $K\subset\operatorname{int}L$. For $X$ sufficiently close to $Y$ on $L$, small smooth changes $e$ in the two symmetric tensors supported in $K$ can be realized exactly,

$$
\Psi_2(X+u)=\Psi_2(X)+e,\qquad \operatorname{supp}u\subset L.
$$

One can require $u$ to be small up to any prescribed finite derivative order. The input order and tolerance can depend on that request, $Y,K,L$. Examples start at $3\to22$ and $4\to46$. See [all_points](../../../results/gromov-higher-order-pde/lean/higher_order_pde/higher_isometric/axis/conclusion.lean) and [the expanded quantifiers](../../../results/gromov-higher-order-pde/lean/higher_order_pde/higher_isometric/axis/statement_audit.lean).

A [second route](../../../results/gromov-higher-order-pde/lean/higher_order_pde/higher_isometric/all_dimensions/theorem_result.lean) uses a moving normal frame, a polynomial grid and weighted descent. [Lean checks both statements together](../../../checks/integration.lean). Run `./verify.sh axis` and `./verify.sh alldimensions` to replay them.

This closes the all-points target defined in [PR 7](https://github.com/adambetka2/gromov-conjectures/pull/7) for this operator. [Gromov's questions 73–74](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=67) ask about prescribing higher forms and the least dimension for existence. This result is local openness for perturbations near a generic map. Arbitrary prescribed forms, general manifolds, all regularities and the minimum dimension for universal existence are separate questions. The earlier [lower bound](../../../results/gromov-higher-order-pde/lean/higher_order_pde/higher_isometric/lower.lean) concerns differential inversion.

## Four tensors instead of a large prolonged matrix

Use dual coordinates to the monomial basis on symmetric tensors. Write $E,F$ for the degree two and four adjoint unknowns. Contraction counts multiplicities,

$$
(Du)_\alpha=\sum_i(\alpha_i+1)\partial_i u_{\alpha+e_i}.
$$

With $Z_j$ the matrix of order $j$ derivatives of $X$, six times the original formal adjoint row has the following exact form,

$$
\sum_{j=1}^4 Z_j U_j,\qquad
(U_1,U_2,U_3,U_4)=(6DE,\ 12E-D^2F,\ -6DF,\ -12F).
$$

The [calculation](../../../results/gromov-higher-order-pde/lean/higher_order_pde/higher_isometric/axis/group.lean) expands all six pairings, including repeated indices. These four tensors satisfy two extra identities [by construction](../../../results/gromov-higher-order-pde/lean/higher_order_pde/higher_isometric/axis/divergence.lean),

$$
DU_4=2U_3,\qquad D^2U_3=6DU_2-12U_1.
$$

At the leading order in a conormal $\xi$ this leaves $D_\xi U_4=0$ and $D_\xi^2 U_3=0$, where $D_\xi$ substitutes $\xi_i$ for $\partial_i$. At $\xi=e_i$ remove the quartic columns containing $i$ and cubic columns containing $i$ twice. Exactly $s_2+s_4$ columns survive. For distinct $i,j$, the cubic $jjj$ and quartics $jjjk$ for $k\ne i$ give $n$ columns retained at $i$ and discarded at $j$.

## Why some direction works

The [rank alternative](../../../results/gromov-higher-order-pde/lean/higher_order_pde/higher_isometric/axis/rank.lean) applies to any matrix whose entries can be varied arbitrarily by field derivations up to a space of $b$ errors. Take more than $b$ column sets, each of size at most the row count, with each directed set difference larger than $b$. Some restriction is injective.

Suppose each set has a nonzero kernel vector. Choose an independent subfamily $v_i$. Arbitrary matrix variations on those vectors are possible by linear independence. Differentiating $Zv_i=0$ shows that variations of $v_i$ on their allowed supports, together with the $b$ errors, must account for all those row data. Since each support has at most as many coordinates as rows, at most $b$ further independent conditions can be imposed on the variations.

* If all vectors are independent, fix a nonzero coordinate of each by rescaling. This supplies more than $b$ conditions.
* Otherwise write a remaining vector as $\sum c_i v_i$ and take $c_a\ne0$. On the directed difference between the support allowed for $v_a$ and that of the remaining vector, the combination vanishes. The differentiated coefficients can be absorbed by rescaling the $v_i$. The projection onto that difference is surjective using the $a$ block alone. Again there are more than $b$ conditions.

See [the dimension count](../../../results/gromov-higher-order-pde/lean/higher_order_pde/higher_isometric/axis/variation.lean) and [the two cases](../../../results/gromov-higher-order-pde/lean/higher_order_pde/higher_isometric/axis/dependence.lean). At a hypothetical bad prime at most $n$ entries are exceptional. Set aside a target row containing one exception if any. This leaves $b<n$ and at least $s_2+s_4$ frozen rows. The [motion theorem](../../../results/gromov-higher-order-pde/lean/higher_order_pde/higher_isometric/all_points/general_n.lean) from PR 7 moves the conormal in the good axis direction while fixing these rows. Differentiating a minor with row degrees zero, one and two transfers its nonvanishing from the axis to the [actual conormal](../../../results/gromov-higher-order-pde/lean/higher_order_pde/higher_isometric/axis/moving.lean).

## Why the symbol calculation suffices

Work modulo the prolonged rows after saturation at the prime. A power of a defining polynomial $f$ kills the four blocks. If $f^m u=0$ for $m>0$, the product rule twice gives

$$
f^m\partial_i u=-m f^{m-1} f_i u,\qquad
f^{m+1}\partial_i\partial_j u=m(m+1)f^{m-1} f_i f_j u .
$$

The right sides of the two extra differential identities vanish after multiplying by $f^m$ and $f^{m+1}$ respectively. Thus the enlarged matrix kills $f^{m-1}U$. Its minor is invertible in the localization. Descend to zero, recover $E,F$, and contradict minimality. [Reduction](../../../results/gromov-higher-order-pde/lean/higher_order_pde/higher_isometric/axis/reduce.lean) and [exclusion](../../../results/gromov-higher-order-pde/lean/higher_order_pde/higher_isometric/axis/exclusion.lean) implement this in the original row module.

The local dependency is [PR 7 at abc22c6](https://github.com/adambetka2/gromov-conjectures/tree/abc22c63c82c99276c3cf622252cd1d452897a3a/higher-order-pde/HigherOrderPDE/HigherIsometric/AllPoints). The proof uses its general symmetry, motion and openness bridges. It bypasses the proposed weighted symbol isolation step and the special two-dimensional matrix. Run `./verify.sh axis` from the math directory.
