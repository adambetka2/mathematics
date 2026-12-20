# Global isometric embedding in one extra dimension

**Proposed conjecture.** Let $s=n(n+1)/2$. We ask whether every closed smooth Riemannian manifold $(M^n,g)$, $n\ge3$, admits a smooth embedding $F:M\hookrightarrow\mathbb R^{s+1}$ with $F^*\delta=g$.

We found no general solution in our [14 December 2026 review](../../plan/frontiers.md). Several preprints by Yang and Wang narrow the question. They report the bound $s+1$ for [parallelizable manifolds](https://hexagonmath.org/2610.00690v1), $s+28$ for [all closed manifolds](https://hexagonmath.org/2611.00153v1), and even $s$ for [dimensions at least $2^{256}$](https://hexagonmath.org/2612.01106v1). We have no Lean proof of the general conjecture. We make no claim of optimality for $s+1$.

## What our methods could contribute

[Local openness](../../../results/de-leo-smooth-openness/README.md) lets us correct a small error near a regular map. The missing step is to reach an arbitrary prescribed metric with enough control to preserve injectivity.

We would start with approximate embeddings and compare three quantities at each scale. How large is the metric error in the derivatives used by the correction theorem? How large a correction does the inverse produce in $C^1$? How large a $C^1$ change can the embedding tolerate? An improvement in metric error alone gives no control over the other two. Our first target would be a uniform estimate on a compact source without a global frame.
