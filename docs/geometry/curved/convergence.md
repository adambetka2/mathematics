# Finite generation for real analytic germs

The [checked statement](../../../results/gromov-42-curved-targets/lean/gromov/curved/convergence/statement_audit.lean) gives a Noetherian subring of real function germs at any point of $\mathbb R^n$. Membership of the germ of $f$ is equivalent to Mathlib's `AnalyticAt ℝ f x`. This is a proof of a classical fact needed in the [analytic target argument](analytic.md).

Choose distinct primes $p_i$ and put

$$
w(\alpha)=\prod_i p_i^{\alpha_i},\qquad
\lVert f\rVert_k=\sum_\alpha |f_\alpha|w(\alpha)^{-k}.
$$

We work with series of finite norm for some natural $k$. Finite partial sums suffice throughout [the estimates](../../../results/gromov-42-curved-targets/lean/gromov/curved/convergence/norm.lean). By unique factorization [the weight](../../../results/gromov-42-curved-targets/lean/gromov/curved/convergence/weight.lean) gives every nonzero series a unique leading monomial, ordered by increasing positive integer weight. Multiplication by a monomial preserves the order. The weights also describe polydiscs with radii $p_i^{-k}$.

For an ideal, choose finitely many elements $g_i$ whose initial exponents $\mu_i$ dominate the initial terms by divisibility. This uses Dickson's lemma. Write $a_i$ for the leading coefficient. Increase $k$ so that for every chosen generator

$$
\lVert g_i-a_i X^{\mu_i}\rVert_k\le
\frac12 |a_i| w(\mu_i)^{-k}.
$$

Indeed every other term has integer weight at least $w(\mu_i)+1$. Increasing $k$ by $\ell$ gains a factor of at most $(w(\mu_i)/(w(\mu_i)+1))^\ell$ relative to the leading term. See [Lead](../../../results/gromov-42-curved-targets/lean/gromov/curved/convergence/lead.lean).

To divide $f$ in the ideal, cancel the current leading term with a monomial multiple of a suitable $g_i$. Each finite remainder stays in the ideal. If $R$ is the remainder and $Q_i$ the partial quotients, for each $i$ we maintain

$$
\lVert R\rVert_k+\tfrac12|a_i|w(\mu_i)^{-k}\lVert Q_i\rVert_k
\le \lVert f\rVert_k.
$$

The [cancellation](../../../results/gromov-42-curved-targets/lean/gromov/curved/convergence/cancel.lean) increases the lower bound on the leading weight. Every coefficient of each quotient eventually stabilizes, and the partial sum estimates pass to its limit. Hence the [limit identity](../../../results/gromov-42-curved-targets/lean/gromov/curved/convergence/limit.lean) $f=\sum_i g_i Q_i$ holds with convergent quotients. The [Noetherianity proof](../../../results/gromov-42-curved-targets/lean/gromov/curved/convergence/noetherian.lean) needs no assertion that the starting ideal is closed under infinite sums.

[Evaluation](../../../results/gromov-42-curved-targets/lean/gromov/curved/convergence/value.lean) is a ring homomorphism to actual germs by absolute convergence. To pass to Mathlib's multilinear series, pick one ordering of each monomial and bound the corresponding multilinear map by one. Conversely a degree-$d$ multilinear map has $n^d$ ordered coordinate entries. The [entry estimate](../../../results/gromov-42-curved-targets/lean/gromov/curved/convergence/entries.lean) absorbs this factor by shrinking the radius, and grouping the ordered tuples recovers the original function. [Germs](../../../results/gromov-42-curved-targets/lean/gromov/curved/convergence/germs.lean) identifies the image. Surjectivity onto the analytic subring suffices, so no uniqueness theorem for Taylor coefficients is required.

Run `./verify.sh convergence` from the math directory.
