# 25. G22, De Leo on all tori

Source — [G22, De Leo on all tori](https://arxiv.org/abs/2609.23172)

## Target from the shortlist

**Paper.** Formalize the cross-free product, quaternionic seeds and induction for critical-dimensional free maps.

## Statement check

Gromov [question 22](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf)
asks for free immersions of all tori of dimension at least two into
dimension $n(n+3)/2$. De Leo [Theorem 1 and Lemmas 4–5](https://arxiv.org/pdf/2609.23172)
also include dimension one. A search for public Lean proofs of the
cross-free product theorem and the all-tori result found no match.

The [statement](statement.lean) works in flat coordinates of the
$2\pi$-periodic universal cover. The domain and codomain use arbitrary
finite labels with the exact required cardinalities. Freeness is stated
by prescribing arbitrary values of a linear functional on the first
and symmetric second derivative vectors. This is the dual full-rank
criterion. Cross-freeness prescribes arbitrary values on all mixed
derivative vectors. No injectivity of the global map is required.

## Cross-free maps on all products of positive-dimensional tori

[De Leo, Remark 6](https://arxiv.org/pdf/2609.23172#page=3) leaves
the $2$-by-$3$ case undecided. The proof here gives a positive answer.
A search for subsequent work on cross-free torus maps found no other
resolution of this case. Priority remains unverified.

[The classification](classification.lean) is the following equivalence
for all $m,n\geq1$.

$$
P_{m,n}\ne\varnothing \quad\Longleftrightarrow\quad m,n\geq2.
$$

The proof of necessity is elementary. If $n=1$, choose one output
component and maximize its derivative in the circle direction over the
compact torus. The corresponding row of the mixed Hessian vanishes.
The case $m=1$ follows by interchanging the factors.

For sufficiency, [additivity](add.lean) in the two factors and
[symmetry](all_pairs.lean) reduce the construction to $(2,2)$, $(2,3)$
and $(3,3)$. The last case uses the
[separate proof for problem 33](../mixed_hessian/proof.lean).
Here is the common construction for $(2,n)$ with $n=2,3$.

Use coordinates $x_0,x_1$ on the first torus, $y_1,\ldots,y_n$ on
the second. Set $t=x_1+\sum_j y_j$. Take the real and imaginary parts
of the $n$ functions

$$
W_i=e^{\mathrm i(x_0+y_i)}(N+U_i(t)+\mathrm i V_i(t)).
$$

[Rotation](cross.lean) by $e^{-\mathrm i(x_0+y_i)}$ on each output
pair and division of the $x_0$ mixed columns by $N$ produce a matrix
depending only on $t$ and $N^{-1}$. Its limit as $N\to\infty$ is

$$
\begin{pmatrix}
-I & (-V_i'\delta_{ij}+U_i'')_{ij} \\
0 & (U_i'\delta_{ij}+V_i'')_{ij}
\end{pmatrix}.
$$

With $s=\sin t$ and $c=\cos t$, the following
[trigonometric loops](seeds.lean) make the lower-right determinant
identically one.

| $n$ | $U$ | $V$ |
| --- | --- | --- |
| 2 | $(s-c,s+c)$ | $(s,-s)$ |
| 3 | $(s,-c,s-c)$ | $(\cos(2t)/4,-\cos(2t)/4,c+s-\sin(2t)/2)$ |

[Compactness](limit.lean) of $0\leq t\leq 2\pi$ gives a single
sufficiently large $N$ for every point. These Fourier formulas give
the required seeds independently of the paper's quaternionic formulas.

## Passage to free maps

The [product theorem](product.lean) first fits all mixed second
derivatives with a linear combination of the cross-free rows. The
two free factors then supply the residual first derivatives and the two
diagonal blocks of second derivatives. Their target dimensions add to
the critical dimension because $q_m+q_n+mn=q_{m+n}$.

[Induction](induction.lean) needs only $P_{2,n}$ for $n\geq2$.
The plane circle supplies $n=1$. The [two-dimensional seed](two.lean)
comes from the order-two certificate in [problem 26](../higher_freeness/low.lean).
The positive answer for $P_{2,3}$ allows the step from $3$ to $5$
directly, eliminating the need for a separate five-dimensional seed.
The all-tori induction is independent of the $3$-by-$3$ construction.

For the [three-dimensional seed](three.lean), write $s=\sin z$ and
$c=\cos z$. Use the four coordinates of the two plane circles in $x,y$,
the real and imaginary parts of

$$
e^{\mathrm i(x+y)}(8+s+c+\mathrm i(-1+2s-2c)),\qquad
e^{\mathrm i(x-y)}(-2+c+\mathrm i s),
$$

and the final coordinate $c$. The first four rows remove four
unknowns in any dependence relation. The remaining five equations
[force all coefficients to vanish](three_rank.lean).

## Verification

[The conclusion](proof.lean) includes a version on standard finite
coordinate labels. The [audit](audit.lean) expands the periodicity and
derivative requirements and lists the axioms of the main results.

```sh
lake build +free_tori.proof +free_tori.classification
lake env lean --root=conjectures -DwarningAsError=true conjectures/free_tori/audit.lean
```

Both builds and the strict audit passed. The four audited theorems
depend only on `propext`, `Classical.choice`, and `Quot.sound`.
