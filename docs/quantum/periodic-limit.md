# How much thermal contamination can a vacuum measurement tolerate?

[Single target](../../ym/lean/ym_mass_gap/final.lean) · [Lean estimate](../../ym/lean/ym_mass_gap/periodic.lean) · [Statement checks](../../ym/lean/ym_mass_gap/periodic/statement_audit.lean) · [Finite Wilson boxes](compact-gauge.md)

The result is conditional. At each fixed physical separation, a bounded
**fourth** moment lets a periodic measurement recover the vacuum decay
bound even if the insertion norms diverge as the mesh shrinks.

## Why the second moment alone can miss a term

Let $R$ be a positive compact transfer operator divided by its top
eigenvalue. Reserve one top vector $e_0$. Write the other eigenvalues
as $r_i\in[0,1]$ and $Z_*=\operatorname{Tr} R^n=1+\epsilon$.
Assume the same permutation-symmetric partition table at all rectangular
sizes as in [Thermal](thermal.md). With $Z$ denoting the unnormalized
partition function, suppose that $n\ge3t$, $t\ge3$ and
$$
2\log Z(3t,3t,3t,t)-\log Z(3t,3t,3t,2t)\le 10^{-3}.
$$
The [trace theorem](../../quantum/lean/gromov/quantum/thermal.lean) gives
$$
r_i^t\le q=\frac{98}{125},\qquad
\epsilon\le \exp\left[-\log(1/q)\frac n{6t}\right].
$$

Let $B$ be the normalized insertion across a slab of $w$ steps, centered
in the periodic state by subtracting a scalar times $R^w$. For $k\ge jt$
set $A=B^*R^kB$, $h=2w+k$ and require $2h\le n$. Consider
$$
F(k)=Z_*^{-1}\operatorname{Tr}(R^{n-h}A).
$$
A term with two excited indices carries the factor
$r_i^{n-2w-k}r_\ell^k$. For $r_i=r_\ell$ the factor is independent of
$k$. Comparing it to the same term at $k=0$ cannot produce $q^j$.

## Control the two sides separately

Use bounds
$$
Z_*^{-1}\operatorname{Tr}(R^{n-2w}B^*B)\le C,\qquad
Z_*^{-1}\operatorname{Tr}(R^{n-2h}A^*A)\le G_k .
$$
For an insertion $D$ of width $u$ let $v=D_{00}$ and
$\mu=Z_*^{-1}\operatorname{Tr}(R^{n-u}D)$. A trace Cauchy–Schwarz
estimate, [`Thermal.slab`](../../quantum/lean/gromov/quantum/thermal.lean), gives
$$
|\mu-v|^2\le\epsilon\left[
 Z_*^{-1}\operatorname{Tr}(R^{n-2u}D^*D)-|\mu|^2\right].
$$
Indeed, the excited diagonal sum is $Z_*\mu-v$. Split its weights into
$r_i^{n/2}$ and $r_i^{(n-2u)/2}$ and retain the ground term when
subtracting the two bounds. In Lean `Row` only requires the finite
diagonal inequalities, which follow by dropping nonnegative terms.

Apply this once to $D=B$ with $\mu=0$ and once to $D=A$. Then
$|B_{00}|^2\le\epsilon C$ and $|F(k)-A_{00}|\le\sqrt{\epsilon G_k}$.
The remaining ground diagonal has the expansion
$$
 A_{00}=|B_{00}|^2+\sum_{i>0} r_i^k |B_{i0}|^2,\qquad
 \sum_{i>0}|B_{i0}|^2\le Z_* C .
$$
This proves the checked bound `Periodic.Pair.estimate`
$$
\boxed{\operatorname{Re}F(k)\le
   [\epsilon+(1+\epsilon)q^j]C+\sqrt{\epsilon G_k}.}
$$
Positive padding inside the ends of the first slab lets the reflected
products use separated insertions. The padding must persist in physical
units if one uses separated continuum convergence.

## What must actually converge

For every centered smeared word state $x$ use one common $\tau>0$.
For each fixed $j$, let $n/(6t)\to\infty$ and match the periodic
two-point number to
$\operatorname{Re}\langle x,T(\tau(1+j))x\rangle$.
A second-moment bound $C_x$ must work at all $j$. A finite fourth-moment
bound $G_{x,j}$ is needed only for that word and that fixed $j$.
The sequence may depend on both. Taking the limit **first** gives
$$
\operatorname{Re}\langle x,T(\tau(1+j))x\rangle \le C_x q^j.
$$
Now send $j$ to infinity. Positivity of the spectral measures and cyclicity
yield the common excluded interval of width $\log(125/98)/\tau$.
[`Periodic.gap`](../../ym/lean/ym_mass_gap/periodic.lean) proves this and
`Periodic.lower_scale` proves that in one nontrivial theory all successful
$\tau$ have a strictly positive lower bound. Otherwise the finite sharp
edge would have to be infinite.

`Periodic.Words` is a mathematical sufficient condition. Its abstract
trace tables and matrix elements must be realized for the actual Wilson
law and related to the actual continuum sector. The definition does not
enforce a particular group, action, field dictionary or order of limits.
In a physical application keep the same bare coefficient on all auxiliary
boxes at each cutoff, take the mesh limit within each physical volume
before the volume limit, and identify the selected vacuum. Convergence of
an unselected mixture alone does not establish that identification.

## Three separations on the same square torus

[`thermal/periods.lean`](../../ym/lean/ym_mass_gap/thermal/periods.lean)
and [`periodic_square.lean`](../../ym/lean/ym_mass_gap/periodic_square.lean)
allow an alternative that does not require the individual two-point
values to converge. Keep the insertion $B$ fixed. The observation
increment $\ell$ can be any integer at least as large as the period $t$
of the thermal test, since $r_i^\ell\le r_i^t\le q$. For $s=0,1,2$ put
$$
 H_s=B^* R^{k+s\ell}B,\quad L_s=n-2w-k-s\ell,\quad
 F_s=\frac{\operatorname{Tr}(R^{L_s}H_s)}{Z_*},\quad
 A_s=\operatorname{Tr}(R^{L_s+s\ell}H_s).
$$
All $F_s$ are measured on the **same** symmetric torus. The $A_s$ extend
only the interior propagation, holding the exterior length fixed. Their
only normalization is division by the appropriate power of the top
eigenvalue through the definition of $R$.

Expanding the interior propagation gives $A_s=b+\sum_i c_i(r_i^\ell)^s$
with $c_i\ge0$. For $s=0$ use the convention $0^0=1$.
Thus $A_1-A_2\le q(A_0-A_1)$ term by term. The ground term $b$ cancels.
The comparison with the original torus is one-sided,
$$
 0\le Z_* F_s-A_s
 =\sum_{i>0} r_i^{L_s}(1-r_i^{s\ell})(H_s)_{ii}.
$$
There are two checked ways to make the right-hand side vanish.

* If $2L_s\ge n$, Cauchy–Schwarz bounds the error by
  $\sqrt{\epsilon G}$ with $G$ bounding
  $\sum_{i>0}r_i^{2L_s-n}(H_s)_{ii}^2$.
  The reflected trace $\operatorname{Tr}(R^{2L_s-n}H_s^*H_s)$
  dominates this sum. It lives on the original square and uses top
  normalization. A bound after division by $Z_*$ works as well since
  $Z_*$ stays bounded.
* If $3L_s\ge n$ and $(H_s)_{ii}\le M$ uniformly, the trace estimate
  at an intermediate period between $n/6$ and $n/3$ bounds the error
  by $M\exp[-\log(1/q)n/(6t)]$. For example, an insertion with
  uniformly bounded operator norm allows $M=\sup\|B\|^2$.

Let $n/(6t)\to\infty$. Since $Z_*\to1$, if
$F_0-F_1\to a$ and $F_1-F_2\to b'$, `Square.linked` yields
$b'\le q a$. An additive contribution common to all three $F_s$ may
diverge. At each starting separation the bound on $G$ or $M$ can change.

To apply this to the vacuum one must match those **differences** to
successive time differences in the continuum autocorrelations on a
total family. A common time step must work for that whole family.
`Periods.gap` uses arbitrarily late starting separations. It does not
require convergence of the raw three measurements at those separations.
A time-independent contribution from a mixture cancels in the
differences. Identifying the remaining response with the selected
sector is still a separate issue.

## Passing from a mixture to a selected phase

[`periodic_phase.lean`](../../ym/lean/ym_mass_gap/periodic_phase.lean)
resolves the phase-selection step under explicit hypotheses on the
measured differences. There is no assumption of a unique phase.

Take a full-support measure $\nu$ on the characters $\alpha$.
At fixed starting separation $s\ge0$ and step $h>0$, write
$$
 f_n(\alpha)=D_\alpha(s+nh)-D_\alpha(s+(n+1)h),\qquad
 V_n(\alpha)=q^{-n}f_n(\alpha).
$$
Suppose each $f_n$ is continuous in the phase and integrable. If
$D_\alpha(t)$ is a positive spectral autocorrelation with energy law
$\rho_\alpha$ then
$$
 V_n(\alpha)=\int e^{-sE}(1-e^{-hE})(e^{-hE}/q)^n\,d\rho_\alpha(E).
$$
In particular $V_n\ge0$ and the second forward difference is nonnegative,
since its integrand gains a factor $(e^{-hE}/q-1)^2$. This is
`loss_convex`. The statement only uses the two inequalities and does
not need joint measurability of the phase spectral measures.

Suppose that at arbitrarily late integers $n$, the **mixture** of the
two successive losses is obtained by the three-period test, so
$\int f_{n+1}\,d\nu\le q\int f_n\,d\nu$. The first differences of
$\int V_n\,d\nu$ are nondecreasing by convexity and nonpositive
arbitrarily late. Hence all the means are bounded above by the initial
one. Fix any $m$ and put $d=(V_{m+1}-V_m)_+$. Convexity and
nonnegativity imply $V_{m+n}\ge n d$. Integrating and letting $n$
grow gives $\int d\,d\nu=0$. Continuity and full support imply $d=0$
everywhere, even at a selected phase of measure zero. Thus
$$
 f_{m+1}(\alpha)\le q f_m(\alpha)\qquad\text{for every }m,\alpha .
$$

`Mixed.drop` proves this conclusion. `selected_gap` then uses the
selected phase at a total family of centered vectors to exclude the
open energy interval $(0,\log(125/98)/h)$. The starting time may
depend on the probe. The physical step $h$ must be common.

The [November hierarchy](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean)
contains full support, continuity and a mixture formula for its
separated point words. Applying the lemma requires identifying the
particular positive-time autocorrelations and their periodic limits
with these words, proving totality in the selected phase, and finding
a common scale satisfying the partition test. Those identifications
are not supplied by the convexity argument. The
[positive-time derivation](../ym/wightman/positive-time.md) tackles
the field identification on paper using complex-centered Gaussian tests.

From the math directory, `./verify.sh ym-periodic` checks the
statements, axioms and exported proofs. The [external comparison](../ym/wightman.md)
explains how the local mass definition relates to the November spectrum.
