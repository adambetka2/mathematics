# Smooth local openness

We follow [De Leo (`arXiv:1711.01709`, *Asian J. Math.* 2019)](https://arxiv.org/pdf/1711.01709#page=2), who proved Gromov's conjecture on infinitesimal invertibility and openness of the metric-inducing operator for $q>s$. Write $\Phi(X)=(dX)^\top dX$, $s=n(n+1)/2$, and take $n>0$, $q>s$. For the [same generic family](../../docs/geometry/micro/statement.md) of Euclidean immersions on which we invert the linearization, we formalize in Lean 4:

$$
\forall X\in\mathcal U,\ \forall V\ni X,\ \exists W\ni\Phi(X),\qquad
W\subseteq \Phi(V\cap\mathcal U).
$$

We use the strong Whitney smooth topology. Given a small enough change of the metric, we obtain an exact solution in the requested neighborhood of $X$.

## Lean proof

We begin with $\Phi(X+Y)=\Phi(X)+L_XY+\Phi(Y)$. We [smooth the corrections](lean/gromov/smoothing.lean) to control the derivative loss, [prove convergence](lean/gromov/exact_result.lean), then [combine the local changes](lean/gromov/rounds.lean) over the manifold. [`Gromov.Targets.joint`](lean/gromov/joint.lean#L40) gives inversion and openness together. [The statement audit](../gromov-77-microflexibility/lean/statement_audit.lean#L316-L367) relates the neighborhood formulation to openness of the map.

At $q=s$ the [differential inverse fails](../gromov-77-microflexibility/lean/gromov/lower.lean#L59). Openness by itself remains undecided here. This local result also leaves the question of global realization of a prescribed metric open.
