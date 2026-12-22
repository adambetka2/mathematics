# Two lemmas on the sample compression conjecture

Littlestone and Warmuth asked whether every concept class of VC dimension $d$ has a sample compression scheme of size $O(d)$. This folder proves two finite statements that bear on schemes built from weighted pools of concepts. The conjecture itself is open and is not touched here.

**Proved.**
1. A multiplicative-weights bound in which the weights depend only on the unordered multiset of chosen points.
2. An explicit class of VC dimension at most 3 in which a constant error rate $\delta$ becomes $1/2$ after conditioning on a single point.

**Open.** Whether either fact gives a compression scheme of size $O(d)$.

## Lemma 1. Weights on unordered multisets

Let $\mathcal P$ be a finite pool of concepts containing the target $`c^*`$, let $`0\le\beta\le1`$, and for a multiset $`U`$ of points let $`E_U(c)`$ be the number of points of $`U`$ where $`c`$ disagrees with $`c^*`$, $w_U(c)=\beta^{E_U(c)}$ and $Z(U)=\sum_{c\in\mathcal P}w_U(c)$. Call a sequence $x_0,\dots,x_{T-1}$ greedy at rate $\delta$ if, with $`U_t=\{x_0,\dots,x_{t-1}\}`$, the weight of the concepts that err at $x_t$ is at least $`\delta\,Z(U_t)`$ (`GreedyErrorSequence`).

**Theorem.** For a greedy sequence with $0\le 1-(1-\beta)\delta$,
```math
1\le\bigl(1-(1-\beta)\delta\bigr)^T|\mathcal P| ,
```
and if $\beta<1$, $\delta>0$ and $(1-\beta)\delta<1$ then $`T\le \log|\mathcal P|\,/\,\bigl(-\log(1-(1-\beta)\delta)\bigr)`$ (`unordered_multiset_hedge_potential`, `unordered_multiset_hedge_log_bound`). The weights do not depend on the order of the points (`weight_perm_invariant`). If the weight erring at $x$ is less than half of $Z(U)$, the weighted majority vote agrees with $c^*$ at $x$ (`weightedMajority_eq_target`).

**Proof.** The target never errs, so $`w_U(c^*)=1`$ and $`Z(U)\ge1`$ (`one_le_partFn`), while $`Z(\emptyset)=|\mathcal P|`$. Adding $`x_t`$ multiplies the weight of each erring concept by $`\beta`$, so $`Z(U_{t+1})=Z(U_t)-(1-\beta)\cdot(\text{erring weight})\le(1-(1-\beta)\delta)Z(U_t)`$ (`partFn_cons_eq`, `partFn_cons_le`). Induction gives the first bound, and taking logarithms gives the second. If the erring weight is below $`Z/2`$, the weight agreeing with $`c^*(x)`$ exceeds the rest, so the vote returns $c^*(x)$. $\qquad\blacksquare$

## Lemma 2. A single split moves the error rate from δ to 1/2

Let $`X=\{0,1,2\}\times\{0,1\}`$ and let $\mathcal C$ consist of the empty concept and the 8 concepts indexed by $`(a,b,c)\in\{0,1\}^3`$, true exactly at $(0,a)$, $(1,b)$ and $(2,c)$.

**Theorem.**
1. No set of 4 points is shattered (`product_vc_dim_le_three`).
2. For every $\delta$, the measure with mass $1-2\delta$ on the empty concept and $\delta/4$ on each other concept has total mass 1 (`prodDist_sum_one`), is nonnegative for $0\le\delta\le1/2$ (`prodDist_nonneg`), and every point is true with probability exactly $\delta$ (`product_global_error_eq_delta`).
3. For $\delta\ne0$ and points $w,x$ in different blocks, the probability that $x$ is true given that $w$ is true equals $1/2$ (`product_cell_conditional_error_jump`).

**Proof.** A concept is true at most once in each block (`prodEval_at_most_one_per_block`), and four points put two in the same block, so the all-true labelling is impossible. The total mass is $(1-2\delta)+8\cdot\delta/4=1$. Exactly 4 of the 8 concepts are true at a given point, giving probability $\delta$ (`product_cell_mass`). Exactly 2 are true at two points in different blocks, giving $(\delta/2)/\delta=1/2$. $\qquad\blacksquare$

## Lean

| File | Content |
|---|---|
| [SampleCompression.lean](lean/SampleCompression.lean) | Imports both lemmas |
| [Hedge.lean](lean/SampleCompression/Hedge.lean) | Lemma 1 |
| [ProductObstruction.lean](lean/SampleCompression/ProductObstruction.lean) | Lemma 2 |
| [Audit.lean](lean/SampleCompression/Audit.lean) | The statements in full, with axiom reports |

Run [verify.sh](verify.sh) to rebuild the library and check the axioms.
