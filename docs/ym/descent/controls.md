# Can we accidentally assume the gap?

[Overview](../descent.md) · [Derivation](derivation.md) · [Finite controls](../../../ym/experiments/descent/checks.py) · [Output](../../../ym/data/descent/checks.txt)

## Two converse tests

**The unrestricted witness fails.** The [parallel assessment](../../../ym/lean/ym_mass_gap/descent/diagnostic.lean) supplied during this investigation proves the old abstract short-block criterion equivalent to $\rho^2\le K\Gamma$ for $\rho,K>0$. A single vector in $\mathbb R$ realizes an admissible scalar inequality. We preserved that proof in a separate namespace for the module audit. Constructing a current chosen after the spectral threshold is known has no predictive value.

**The new asymptotic condition also has a converse.** Let $P$ project onto the unique vacuum, $D=e^{-H/s}$ and $Y=JD$. For a centered Hermitian current, $PYP=0$, $PD=P$ and $DY$ is Hermitian. Then

$$
DY=(D-P)Y + ((D-P)YP)^*,\qquad
\|DY\|\le2\|D-P\|\,\|Y\|\le2e^{-m/s}\|Y\|.
$$

The final inequality is the spectral theorem. In Lean we assume the heat estimate with the **actual** infimum $m$, which permits $m=0$. If $\Gamma_{00}>0$ the packet theorem gives $m>0$. For $k s_k\to0$, eventually $e^{-m/s_k}\le 2^{-k}$. Thus the one-sided growth hypothesis already implies the two-sided target once there is a gap.

Under the common spectral, vacuum, translation, one-sided and packet hypotheses, [`Infrared.iff_decay`](../../../ym/lean/ym_mass_gap/descent/converse.lean) proves

$$
\Gamma_{00}>0
\quad\Longleftrightarrow\quad
\forall i,\ (k+20)^5 \|D_k J_{i,k}D_k\|\to0 .
$$

One direction uses the iteration. The other uses the vacuum subtraction above. Consequently an independent estimate must come from the dynamics. We should never insert exponential mixing, uniform rank-one convergence of the full transfer operator, or short blocks as unexplained inputs. A converse for the **fixed-basis signed row test** has not been proved. A single finite matrix already shows where that test loses information.

## An estimate that can fail in a fixed basis

For an actual regulated insertion $R_n$ use $G_n=R_n^\top R_n$ in a prescribed real basis. A complex operator can be represented on the underlying real space. Require a positive vector $h$ with

$$
\sum_b |G_n(a,b)|\,h_b\le c^2 h_a .
$$

The [weighted Schur estimate](../../../ym/lean/ym_mass_gap/descent/schur.lean) bounds the operator norm by $c$. The [kernel interface](../../../ym/lean/ym_mass_gap/descent/test.lean) requires linear approximating coordinates with convergence of input and output squared norms for each vector. The estimate must hold eventually along that **fixed** regulator sequence. Use $c=M/3$ for $Y$ and $c=B/9$ for $Z$. Merely producing admissible coordinates or switching to singular-vector bases at will would lose the proposed computational content.

Take $G=3I-\mathbf1\mathbf1^\top$ in dimension three. Its quadratic form is $3\|x\|^2-(\sum x_i)^2$, yet $|G|$ has every row sum equal to four. No positive reweighting can get it down to three. [Lean checks this obstruction](../../../ym/lean/ym_mass_gap/descent/control.lean). A failed row test cannot disprove a gap.

## Signs and the soft spectator

A candidate on a time-reversal invariant regulator is a time-even smearing of the time-reversal odd momentum density. If the antiunitary symmetry squares to one and admits a real basis, the Hermitian insertion in that basis is purely imaginary. Removing the phase gives a real skew matrix $A$. For identical real transfer factors $F$, put $K=FAF^\top$. Then

$$
2K_{ac}=\sum_{b,d}A_{bd}
  (F_{ab}F_{cd}-F_{ad}F_{cb}).
$$

The [minor identity](../../../ym/lean/ym_mass_gap/descent/wedge.lean) eliminates a purely rank-one $F$. For a sum of rank-one terms, mixed terms survive. A weighted row bound on $|K|$ implies the Gram bound since $K$ is skew. [`Signed`](../../../ym/lean/ym_mass_gap/descent/signed.lean) requires actual equality of the resulting Gram matrix with the one used for $Z$. Existence of a suitable regulator insertion for smeared Minkowski stress is open. An equal-time Euclidean insertion cannot simply be substituted.

The following exact rational calculation tests the size of the cancellation. Take

$$
T_r=\frac12\begin{pmatrix}1+r&1-r\\1-r&1+r\end{pmatrix},\qquad
L=\begin{pmatrix}0&1\\-1&0\end{pmatrix},
$$
$$
F=T_{\lambda^n}\otimes T_{\mu^n},\qquad
A=L\otimes I+\epsilon I\otimes L,
\quad \lambda=\tfrac12,\quad\mu=1-2^{-20},\quad n=100 .
$$

Using $T_r L T_r=r L$ gives

$$
FAF^\top=\lambda^n L\otimes T_{\mu^{2n}}
     +\epsilon \mu^n T_{\lambda^{2n}}\otimes L.
$$

At $\epsilon=10^{-30}$ the largest absolute row sum is about $1.79\cdot10^{-30}$. Taking absolute values before the contraction instead costs $1+\epsilon$. Both the one-sided Gram and two-sided signed tests pass for $N=192$, $M=4$, $B=10^{-27}$. Yet the matrix element from the vacuum to the soft mode is exactly $\epsilon$ and that mode has energy $-n\log\mu\simeq9.54\cdot10^{-5}$ in units of $s=1/n$. At unit coupling the signed estimate fails.

This is a finite probe with no spacetime translation Ward identity. It disproves an inference from small row sums alone to a gap for arbitrary probes. It does not instantiate the hypotheses of the conditional theorem. A total translation charge must act with its correct normalization on every sector, however small its vacuum overlap.

## Why bounding all minors is dangerous

For a finite real transfer matrix $F$ with at least two singular values, the exact worst case is

$$
\sup_{A^\top=-A,\ \|A\|\le1}\|FAF^\top\|=\sigma_1(F)\sigma_2(F).
$$

To see this, test $x^\top FAF^\top y$ on unit vectors. Skewness kills the component of $F^\top y$ parallel to $F^\top x$, so the absolute value is bounded by the area of their parallelogram. By singular value decomposition that area is at most $\sigma_1\sigma_2$. A quarter-turn on the leading two right singular vectors attains it. With $F=e^{-H/s}$ and a unique normalized vacuum this is $e^{-m/s}$ in finite dimension. A uniform contraction at one physical scale for **every** skew insertion would already exclude a light mode. In our example the worst-case value is $\mu^n$, close to one, even when the chosen current costs about $10^{-30}$.

This is why the sign, locality and normalization of the specific stress insertion have to do real work. The universal norm identity is a paper calculation.

## A free massless field rejects the bound

Use the canonical normal-ordered free scalar $T_{01}=:\partial_t\phi\,\partial_1\phi:$ in three space dimensions with $[a(p),a^\dagger(q)]=\delta^3(p-q)$ and plane-wave coefficient $1/((2\pi)^{3/2}\sqrt{2E_p})$. The two number-preserving terms give the one-particle kernel, up to an overall sign,

$$
\frac{E_p q_1+E_q p_1}{2(2\pi)^3\sqrt{E_pE_q}}\,
\widehat f(E_p-E_q,p-q).
$$

Work in scale-one variables with $E_p=|p|$. Use a normalized constant wave packet on the cube of half-side $1/16$ about $(1/2,0,0)$. It fits strictly below energy one. Both longitudinal momenta are at least $7/16$. The arithmetic-geometric mean gives the same lower bound for the kinematic factor before $(2\pi)^{-3}$. Throughout the support of $f$ the phase difference is at most $2\|p-q\|_1\le3/4$. Thus $\operatorname{Re}\widehat f\ge1/2$. Integrating over the cube of volume $1/512$ yields

$$
B\ \ge\ \|P_1JP_1\|\ \ge\ \frac{7/32}{512(2\pi)^3}
\simeq 1.72\cdot10^{-6}.
$$

The maximum allowed $B$ even at $N=0$ is about $1.73\cdot10^{-23}$. The control misses by a factor of about $9.93\cdot10^{16}$. The field calculation is on paper. [Lean verifies the incompatibility](../../../ym/lean/ym_mass_gap/descent/control.lean) from the packet lower bound for every $N$. The scalar is a control for the method. It supplies no estimate for Yang–Mills.

## What to try in Yang–Mills

1. **Fix the observable.** Construct the real time-odd current on a gauge-invariant finite-volume transfer space, with the normalization fixed independently by its action on local operators. Check contact terms, common domains and the continuum Ward identity. At finite spacing continuous spatial translations need separate justification. Time-reflection parity alone is insufficient.
2. **Keep the signed sum local.** Calculate the weighted row sum after summing the skew insertion against the two transfer histories. Use the positive vacuum wavefunction for the weight where available. Seek an estimate on this contracted current that is uniform in volume and survives regulator removal. Bounding every minor separately would discard the cancellations and could require the full mixing result.
3. **Separate the two estimates.** Polynomial energy bounds on the stress distribution would help with $Y$. For instance a continuous Schwartz seminorm bound on $\|T_{0i}(f)(1+H)^{-r}\|$ grows at most polynomially under dilation, while $(1+H)^r e^{-H/s}$ stays bounded for $s\le1$. This still leaves the decay of $Z$. Control the actual insertion, its renormalization and convergence of the quadratic forms. One lattice, one smearing, or a few vacuum two-point values cannot verify the limit.

These are proposed research tasks. No interacting Yang–Mills row estimate or continuum construction was obtained here.
