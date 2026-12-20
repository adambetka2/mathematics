# An odd local observable tests a surviving state

[Current theorem](currents.md) · [Even sums](../../quantum/lean/gromov/quantum/even_sum.lean) · [Odd observables](../../quantum/lean/gromov/quantum/odd.lean) · [Status](refinement.md)

Work in a stationary reflection-positive Euclidean path law with a positive symmetric contraction $T$ on its physical Osterwalder–Schrader space. Denote reflection about time zero by $\theta$. Write $F_t$ for translation and $f=[F]$ for the physical class of a future observable. The ordinary path norm and physical norm differ,
$$
 \|W\|_{\rm path}^2=\mathbb E W^2,\qquad
 \|f\|^2=\mathbb E[(\theta F)F].
$$
All labels below are real. Use the connected physical norm for a centered source.

## One correlation and one ordinary variance

Take any gauge-invariant local $W$ supported between $-r$ and $r$, $r\ge1$ lattice steps, with $\theta W=-W$. Put $h=-[W_r]$. Then
$$
 \boxed{2\,|\mathbb E[W_{-r}F]|^2
       \le \mathbb E[W^2]\big(\|f\|^2-\|T^r f\|^2\big).} \tag{1}
$$
This includes future words of arbitrary length, even when their slice representatives are unknown. Neither a Markov realization of the infinite-volume OS space nor differentiation of a continuum field is needed.

**Proof.** Write $U=T^r$ and $W_i'=W_{2ri}$. For $i<j$, the ordinary covariance has the opposite sign to the physical one,
$$
 \mathbb E W_i' W_j'=-\langle h,U^{2(j-i-1)}h\rangle .
$$
This is just translation and reflection. In particular every separated cross term is nonpositive, including the first lag when the slabs meet at the boundary. With $V_n=\mathbb E(\sum_{i<n}W_i')^2$,
$$
 V_{n+1}-V_n=\mathbb E W^2-2\sum_{k<n}\langle h,U^{2k}h\rangle .
$$
These increments decrease. If one were strictly negative then eventually $V_n<0$. Hence every partial sum on the right is bounded by $\mathbb E W^2/2$.

For any positive symmetric contraction $U$ and $P\ge0$, [`current_iff_even_sum`](../../quantum/lean/gromov/quantum/even_sum.lean) proves
$$
 \forall n,\quad \sum_{k<n}\langle h,U^{2k}h\rangle\le P
 \quad\Longleftrightarrow\quad
 \forall g,\quad |\langle h,g\rangle|^2\le P(\|g\|^2-\|Ug\|^2). \tag{2}
$$
Indeed $y_n=\sum_{k<n}U^{2k}h$ satisfies $(I-U^2)y_n=h-U^{2n}h$. Its energy is at most $\langle h,y_n\rangle$, and bounded partial sums give $\|U^{2n}h\|\to0$. Cauchy–Schwarz in the energy form proves the forward direction. Testing against $y_n$ proves the reverse. Finally $\langle h,f\rangle=\mathbb E W_{-r}F$. This proves (1).

**What must be shown for a gap?** For each centered generating source in the continuum, including their finite linear combinations, find cutoff representatives whose squared norms and correlations at $2r$ steps converge to the physical values at zero and a common time $\tau>0$. In the usual scaling $2ar\to\tau$. A single $\kappa\in(0,1)$ must work for all of them. On arbitrarily fine cutoffs, for each nonzero representative we need a local odd $W$ with $\mathbb E W^2>0$ and
$$
 \frac{2|\mathbb E W_{-r}F|^2}{\mathbb E W^2\,\|f\|^2}\ge\kappa . \tag{3}
$$
Then the physical correlation at $\tau$ is at most $(1-\kappa)\|f\|^2$. The [formal theorem](../../quantum/lean/gromov/quantum/odd.lean) `continuous_of_odd` gives rate $-\log(1-\kappa)/\tau$ on the supplied continuum space. It uses two scalar comparisons, so it need not assume any particular rule for choosing $r$. A formula with exponent $-m\tau$ uses the **full** separation $2ar$.

This lower bound on overlap for surviving states is **open**. The quantity in (3) can be tested using finite supports. Restrict the trial words in advance to make the estimate informative.

## Prescribing a response without a conditional wavefunction

For the specific Wilson divergence of [equation (5)](currents.md#the-wilson-test-without-a-vacuum-wavefunction), $Z$ is even and $W$ is odd. The label $J=Z-W$ depends only on slices zero and one and their connecting links, since the past terms cancel. Let $j=[J]$, $A=\mathbb E Z^2$, $B=\mathbb E W^2$. The response to a word $F$ supported strictly in the future, independent of the moved links at zero, is
$$
 \|j\|^2=A-B,\qquad
 \langle j,f\rangle=\mathbb E[(Z+W)F]=\mathbb E[WF].
$$
The second equality follows by integration by parts. It resolves the apparent problem that the full local divergence pairs to zero with every such $F$. For a label reaching the central slice keep the $Z$ term as well. In particular for a slice test $g$ we recover $\langle j,[g]\rangle=\mathbb E\,dg(b)$.

At separation $k\ge2$,
$$
 \langle j,T^k j\rangle
 =\mathbb E[(Z_0+W_0)(Z_k-W_k)]=-\mathbb E[W_0 W_k] .
$$
Integrate first on slice zero, then on slice $k$. At $k=1$ the second differentiation can hit a moved link, so this identity is only used for $k\ge2$. The positivity argument for the translates $W_{2i}$ now bounds the even sum **starting at lag two** by $B/2$. Add the contact $\|j\|^2=A-B$ and apply (2) to get
$$
 |\langle j,g\rangle|^2\le (A-B/2)(\|g\|^2-\|Tg\|^2).
$$
This is [`Block.divergence`](../../quantum/lean/gromov/quantum/odd.lean). It gives the same constants as the edge calculation and applies to the entire physical space. Thus (2) in [Currents](currents.md) works for a positive-time word with $D=\mathbb E[WF]$, using ordinary measurements on the **same path**. The proof uses local integration by parts and reflection only. For an infinite-volume limit the needed identities pass from finite bounded smooth local insertions at fixed cutoff. One must still select the physical state and match the continuum.

## Which freedom actually helps?

For a reflection-stable local collection of readings generating a sigma algebra $\mathcal A$, write
$$
 D_\mathcal A=\tfrac12\mathbb E[F_r-\theta F_r\mid\mathcal A].
$$
This is odd by reflection symmetry. On the allowed odd subspace the functional $W\mapsto\mathbb E W_{-r}F$ has representative $D_\mathcal A$. Its optimal squared pairing divided by ordinary price is $\|D_\mathcal A\|_{\rm path}^2$. A finite linear dictionary uses the corresponding orthogonal projection. For a finite source list with physical Gram $G$, odd trials with ordinary Gram $B$ and mixed pairings $D_{ij}=\mathbb E[(W_i)_{-r}F_j]$, the condition is precisely
$$
 2 D^\top B^\dagger D\succeq \kappa G .
$$
The nullspace of $B$ kills the pairings by ordinary Cauchy–Schwarz. This test permits a different trial for each source. It must include all linear combinations.

**An exact local reduction of cost.** Pick a finite reflection-stable set of links $I$ strictly inside the slab. Require their incident faces to stay in the slab. Replace $W$ by its conditional mean $W'$ given the other links. For Wilson this integrates only $I$ in the finite conditional density, leaving the original outside dependencies and a one-face collar. It preserves oddness. The translated difference $W_r-W'_r$ is orthogonal to every reflected future label because the integrated links are now strictly in positive time. Thus the physical response is unchanged for every source, and the ordinary price drops by exactly
$$
 \mathbb E W^2-\mathbb E(W')^2=\mathbb E\,\operatorname{Var}(W\mid I^c).
$$
This gives a family of physically invisible changes of the same infinitesimal probe. Nested integrations can only reduce the price. It gives no universal strict improvement. If all boundary links are available, the conditional mean can already be the optimum.

**Where the test becomes circular.** For a single-slice $F$, choosing $W=F_r-F_{-r}$ saturates (1). In that case (3) asks directly for the original loss. The gain must come from an independent estimate on a restricted family. There is also a scale constraint. If $W$ of microscopic radius $r$ achieves $\|f-h\|\le\varepsilon\|f\|$, then (1) gives
$$
 2(1-\varepsilon)^2\|f\|^4\le
 \mathbb E W^2(\|f\|^2-\|T^r f\|^2).
$$
For $ar\to0$, a nonzero source continuous at time zero with converging norms and vanishing loss cannot have such a probe at bounded relative path cost. In particular the cheap [bare plaquette corrections](plaquettes.md) cannot be carried over by just rescaling the label. This explains why the remaining issue is the cost **after** propagation or smearing.
