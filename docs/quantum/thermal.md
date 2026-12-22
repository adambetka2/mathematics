# A thermal test on two periodic boxes

[Lean proof](../../quantum/lean/Gromov/Quantum/Thermal.lean) · [Quantum framework](../../quantum/README.md) · [Transfer bounds](../../quantum/lean/Gromov/Quantum/Transfer.lean)

Fix the action, all its couplings and the lattice spacing $a$. Let $Z(s,t)$ be the partition function on a four-torus with spatial sides $s=(b,c,d)$ and time period $t$, all counted in lattice steps. Write $n^3$ for the triple $(n,n,n)$. **The open estimate** is to find an integer $t\ge3$ of bounded physical duration for which

$$
\boxed{\Psi(t)=2\log Z((3t)^3,t)-\log Z((3t)^3,2t)\le 10^{-3}.}
$$

With positive transfer spectra and permutation symmetry as specified below, one such pair of boxes controls every spatial cube of side $n\ge3t$. Write $R_n$ for its transfer operator divided by its largest eigenvalue, and remove one copy of the largest eigenvalue. For every remaining eigenvalue $r$ the [formal criterion](../../quantum/lean/Gromov/Quantum/Thermal.lean) gives

$$
r^t\le \frac{98}{125},\qquad
\operatorname{Tr} R_n^n-1\le
\exp\!\left(-\frac{n}{6t}\log\frac{125}{98}\right).
$$

If $r=e^{-a E}$ and $at\le\tau$, then $E\ge\log(125/98)/\tau\simeq 0.24335/\tau$. The second estimate bounds the total excited weight on the symmetric torus, including multiplicity. There is no estimate of $\Psi$ for the weak-coupling Wilson trajectory in this result.

## Inputs and provenance

The small-defect approach and time doubling have precedents. [Bhattacharjee et al., v1, §§7.10–7.11](https://www.preprints.org/manuscript/202611.1282/v1) use a window of spatial aspect ratios, positivity and exchange of axes. Their [v4 abstract](https://www.preprints.org/manuscript/202611.1282) already reports a two-torus criterion and identifies the open weak-coupling step. [Francescato, §§1–3](https://hexagonmath.org/pdf/2612.00919v2) describes a related three-dimensional doubling argument, credits Sussman and Alpöge and lists a four-dimensional criterion by Rémondière in reference 38. We make no priority claim. Our proof below uses a direct estimate for extending a single side and supplies explicit Lean statements independent of those manuscripts.

Use one periodic theory for **all** rectangular tori with integer sides at least three. Assume at each spatial size $s$ a positive top eigenvalue $\lambda_s$ and a finite or countable list $0\le r_{s,i}\le1$ of the remaining eigenvalue ratios, counted with multiplicity. Define

$$
c_s=\log\lambda_s,\quad X(s,t)=\log Z(s,t)-t c_s,\qquad
e^{X(s,t)}=1+\sum_i r_{s,i}^t .
$$

Assume this convergent expansion for all $t\ge3$ and invariance of $Z$ under interchange of time and each spatial axis. Extra top eigenvalues are allowed in the input. The Lean structure `Tori` takes the **log** partition function as its parameter `Z`. `Tori.box` derives the facts needed for iteration. The positive transfer construction for Wilson theory has a classical reference in [Lüscher, Proposition 1](https://bib-pubdb1.desy.de/record/396349/files/7611148.pdf). The [November continuum manuscript, §23.3](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/main/continuum-yang-mills-theory.pdf) also describes the gauge-invariant slice representation. Our Lean file begins at the spectral expansion. Instantiating it from the Wilson integral is separate.

The test is the negative log purity of the thermal state $R_{3t}^t/\operatorname{Tr}R_{3t}^t$. It cancels any additive term in $\log Z$ proportional to four-volume. With $x(t)=X((3t)^3,t)$, monotonicity of $X$ in its last argument gives

$$
x(t)\le\Psi(t)=2x(t)-X((3t)^3,2t)\le2x(t).
$$

## Extending one side

Keep two spatial sides fixed and abbreviate the other spatial side by $A$, writing $X(A,t)$ and $c(A)$. For $A\ge P>t\ge3$, [`Slice.grow`](../../quantum/lean/Gromov/Quantum/Thermal.lean) proves

$$
(P-t)X(A,t)\le A X(P,t).
$$

Here is the cancellation that controls the unknown vacuum energy. For any auxiliary integer $S\ge3$, monotonicity and nonnegativity give

$$
0\le A[X(S,t)-X(S,P)]+(P-t)X(S,A).
$$

Exchange $S$ with the other side in each term using $X(S,u)+u c(S)=X(u,S)+S c(u)$. All occurrences of $c(S)$ cancel. The result is bounded above by

$$
S D + A X(t,3)+(P-t)X(A,3),\qquad
D=A[c(t)-c(P)]+(P-t)c(A).
$$

The last two terms are independent of $S$. Thus $D\ge0$. This limit only needs arbitrarily long auxiliary tori at the fixed initial coupling. It assumes no thermodynamic limit of local correlation functions. Exchanging axes once more yields

$$
A X(P,t)-(P-t)X(A,t)
=tD+A X(t,P)-(P-t)X(t,A)\ge0.
$$

## Doubling and controlling all larger cubes

Take $P=3t$. On $3t\le n\le6t$ each of the three spatial extensions costs at most a factor three. Thus $X(n^3,t)\le27x(t)$. For $0\le x\le10^{-3}$, $e^{27x}-1\le28x$ by $e^{-27x}\ge1-27x$. At $n=6t$, positivity gives

$$
x(2t)\le e^{x(2t)}-1
=\sum_i (r_{n^3,i}^t)^2
\le\left(\sum_i r_{n^3,i}^t\right)^2
\le784x(t)^2 .
$$

This stays below $10^{-3}$. For $t_j=2^jt$ it follows that $784x(t_j)\le[784x(t)]^{2^j}$. Choose $j$ so $3t_j\le n<6t_j$. Then

$$
r^{t_j}\le \operatorname{Tr} R_n^{t_j}-1
\le28x(t_j)\le[784x(t)]^{2^j}.
$$

Taking the $2^j$-th root proves the ratio bound. Increasing the time period to $n$ only decreases the trace, and $2^j>n/(6t)$ proves the symmetric estimate. Lean proves these steps as `Box.window`, `Box.doubling`, `Box.iterate`, `Box.thermal_tail`, `Box.gap`, `Box.symmetric` and `Box.physical`. The two finite input values enter `Tori.criterion` directly.

## Stress tests

* **Degenerate vacuum.** An extra top eigenvalue on the initial cube forces $x(t)\ge\log 2$. The conclusion also excludes an extra top eigenvalue on any larger spatial cube. Discarding all but one sector before taking the trace can invalidate the permutation identity.
* **Why the axis condition matters.** A transfer family with all excited ratios zero on the initial cube and a second unit eigenvalue on a larger cube has $\Psi=0$ at the test size. Such independent assignments need no common permutation-symmetric partition function. The spatial extension step rules them out.
* **A positive gap can fail the test.** Put independent two-state periodic chains along every coordinate line in each of the four directions with eigenvalues $1,r$ for $0<r<1$. For side lengths $l_i$ and four-volume $V$, $\log Z=\sum_i(V/l_i)\log(1+r^{l_i})$. Axis exchange is exact and $X(n^3,t)=n^3\log(1+r^t)$. At $t=3,r=0.005$, $\Psi\simeq0.00018225$ and $x(6)\simeq9.11\times10^{-11}$. At $r=0.01$ the same test gives $\Psi\simeq0.001458$, even though $x(3)\simeq0.000729$ already suffices for `Box.gap`. Along refinement with $r=e^{-a m}$ and $at\to\tau>0$, the excitation energy stays $m$ but the log trace grows as $a^{-3}$. This example has unbounded thermal multiplicity per physical volume. The test is sufficient, and its converse requires more input.
* **Boundary conditions and tuning.** A finite-size result with free or twisted boundaries cannot be substituted without comparison. If a trajectory only controls cubic periods divisible by four, its auxiliary rectangles must still have the required spectral and symmetry identities. One may work in units of four steps if all the needed tori exist on that sublattice and the energy conversion uses $4a$. At every assigned coupling, all boxes in a proof must use that exact coupling, even when the tuning rule depends on the final period.

## The remaining physical estimate

Along the trajectory of [the November manuscript, Theorem 4.2](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/main/continuum-yang-mills-theory.pdf), the mesh limit is taken at fixed physical period, followed by a common subsequence of increasing periods and phase selection. For each sufficiently large physical period $L$ one would need a common $\tau$ and the small two-box defect for every sufficiently fine cutoff at that period's prescribed bare coupling, with $at\le\tau$. On the target symmetric torus $n=L/a$, the trace excess would then be bounded by $\exp[-L\log(125/98)/(6\tau)]$ uniformly in those cutoffs.

## Comparing a finite-temperature insertion to the vacuum

A cutoff-dependent operator norm can diverge. One can instead use a reflected second moment with a positive time separation. This is a padded version of [Bhattacharjee et al., v1, Lemma 14](https://www.preprints.org/manuscript/202611.1282/v1). In a fixed box write $R=R_n$, $\mathcal Z=\operatorname{Tr}R^n=1+\epsilon$ and let $K$ be a bounded slab insertion of width $w$ with its transfer normalization included. Let $v=K_{00}$ be its vacuum mean. Choose $\delta$ so that both $\delta$ and $n-2w-\delta$ are at least three. Define

$$
\mu=\mathcal Z^{-1}\operatorname{Tr}(R^{n-w}K),\qquad
C=\mathcal Z^{-1}\operatorname{Tr}(R^{n-2w-\delta}K^*R^\delta K).
$$

The latter trace is a sum of nonnegative terms in the eigenbasis. Keeping its diagonal gives $\mathcal Z C\ge |v|^2+\sum_{i>0}r_i^{n-2w}|K_{ii}|^2$. The [`slab` theorem](../../quantum/lean/Gromov/Quantum/Thermal.lean) starts at this inequality and the convergent diagonal series for $\mu$ and $\epsilon$. Cauchy–Schwarz on the excited indices gives

$$
|\mathcal Z\mu-v|^2
=\left|\sum_{i>0}r_i^{n-w}K_{ii}\right|^2
\le\epsilon(\mathcal Z C-|v|^2),\qquad
\boxed{|\mu-v|^2\le\epsilon(C-|\mu|^2).}
$$

The last step is an algebraic rearrangement. The diagonal sum has no dependence on $\delta$, so the padding may be chosen at a fixed positive physical distance. The conversion of the insertion traces to spectral sums is on paper.

For a word $B$ of width $h$ apply the estimate first to $K=B$, then to $K=B^*R^s B$ of width $2h+s$. The corresponding $C$ values use two and four separated copies of the word. At fixed physical separations, uniform control of those moments in the prescribed order of limits would make the thermal and vacuum means agree. No control of the moments uniformly in arbitrarily late time is needed for this comparison. At each cutoff the centered vacuum correlator satisfies

$$
D(s)=\sum_{i>0}r_i^s |B_{i0}|^2,\qquad
D(s)\le e^{-a(s-s_0)\log(125/98)/\tau} D(s_0)\quad(s\ge s_0>0).
$$

Using positive $s_0$ avoids coincident copies. Passing this comparison at fixed physical times to a dense family of centered OS vectors in a single limiting theory would give the gap by the spectral theorem. In fact any positive spectral weight strictly below the proposed rate contradicts the inequality at large time. The physical application must identify the insertions, their reflected products and that dense domain, keeping the order of limits and any phase selection consistent. The formal theorem does not establish those identifications or the small initial defect.

A useful next calculation is to carry the two log partition functions through the same blocking steps and bound the terms sensitive to wrapping around the time circle, retaining the field-independent normalizations until their cancellation is proved.
