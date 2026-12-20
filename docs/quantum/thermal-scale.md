# Can a Wilson box set its own rigidity scale?

16 December 2026 · [Proofs](../../quantum/lean/gromov/quantum/thermal_scale.lean) · [Main statements](../../quantum/lean/gromov/quantum/thermal_scale/statement_audit.lean) · [Thermal comparison](thermal.md) · [Earlier question](response-comparison.md)

**Finite result.** At every even temporal period $t=2(r+1)$ with spatial side $n=3t$, one can choose a positive coupling of the four-dimensional periodic $SU(2)$ Wilson action such that
$$
\Psi(t)=2\log Z_n(t)-\log Z_n(2t)=10^{-3}.
$$
Here $Z_n$ uses the finite Haar integrals specified below. All occurrences of the coupling in that equation are identical. This is a choice of length standard. It gives no estimate of the defect along an independently prescribed bare coupling trajectory.

At that coupling a one-dimensional direction carries at least $p=\exp(-10^{-3})$ of the integrated quadratic weight. On its orthogonal complement **an arbitrary orthogonal readjustment can release at most $1/1997^2$ of the time-block cost**. This number depends on the chosen defect. It is not a prediction for the glueball mass or for the percentage change in energy between boxes.

## 1. Derivation from the action

[center.lean](../../quantum/lean/gromov/quantum/thermal_scale/center.lean) uses unit quaternions on periodic spatial links. The cost of a face with parallel transports $a,b$ along its two paths is $1-\operatorname{Re}(ab^{-1})$. A time step includes every temporal face once and the spatial faces of its two boundary slices with half weight each. In [wilson.lean](../../quantum/lean/gromov/quantum/thermal_scale/wilson.lean), $E(x,z,u)$ sums these costs over $t/2$ steps with boundary slices $x,z$ and all interior spatial and temporal links $u$. All measures are product Haar probability. Define
$$
H(x,z)=\int e^{-\beta E(x,z,u)}\,du,\qquad
K(x,y)=\int H(x,z)H(y,z)\,dz .
$$
The two partition integrals in Lean are $Z_n(t)=\int K(x,x)\,dx$ and $Z_n(2t)=\iint K(x,y)^2\,dx\,dy$. The time slabs are glued with alternating orientation. A common shift of the plaquette energy cancels in $\Psi$.

At zero coupling both integrals equal one. For the other endpoint, flip all spatial links crossing a fixed seam by the central element $-1$ in either of the first two spatial directions. Write $F,G$ for these transformations. Haar measure and the diagonal $K(x,x)$ are unchanged.

If all three pairs $(x,y),(Fx,y),(Gx,y)$ admitted zero-cost joins, the first two winding holonomies $A,B$ of $x$ would commute by spatial flatness. The temporal faces would imply that both flips were gauge equivalent to $x$. This would force the three half traces of $A,B,AB$ to vanish. Two traceless unit quaternions whose product is traceless anticommute. This contradicts commutation.

[crossing.lean](../../quantum/lean/gromov/quantum/thermal_scale/crossing.lean) uses compactness to obtain a positive lower bound $\delta$ on the cost of at least one of the three joins for each $x,y$. The other two squared kernels are bounded by $K(x,x)K(y,y)$ by Cauchy–Schwarz. Integrating gives
$$
3 Z_n(2t)\le 2Z_n(t)^2+e^{-2\beta\delta}.
$$
Full support near the identity gives $Z_n(t)\ge C e^{-\beta\delta/2}$ with $C>0$. Both constants may depend on the mesh. Continuity now gives a crossing for every prescribed purity $Z_n(2t)/Z_n(t)^2$ strictly between $2/3$ and $1$. No monotonicity, uniqueness or growth law for $\beta$ is assumed.

## 2. How much readjustment is possible?

Write $Q(u)=\int|\langle H(x,\cdot),u\rangle|^2\,dx$ for real continuous tests with Haar inner product. The ratio $Q(f)/\|f\|^2$ reaches at least $pZ_n(t)$ on some row $f$ of $H$, by averaging. [Bessel's inequality](../../quantum/lean/gromov/quantum/thermal_scale/band.lean) then bounds $Q(g)$ by $(1-p)Z_n(t)\|g\|^2$ on $f^\perp$. The same argument applies to any direction meeting the first quotient bound, including a maximizing direction if supplied. The chosen row need not be the exact vacuum.

For $\lambda\ge pZ_n(t)$ put $C(u)=\lambda\|u\|^2-Q(u)$. This is a bounded time-block form. For $u,v\perp f$ and $u\perp v$ we have $999Q(g)\le\lambda\|g\|^2$ on their span. Put $\rho=1/1997$. The [signed identity](../../quantum/lean/gromov/quantum/thermal_scale/retention.lean) gives
$$
C(u+v)-(1-\rho^2)C(u)
=\lambda\|v+\rho u\|^2-999Q(v+\rho u)+998Q(v-\rho u)\ge0 .
$$
The theorem `wilson_retention` includes the choice of coupling from the action. It concerns a fixed volume. The cumulative derivative bound for the continuum Hamiltonian in [softening.md](softening.md) is a separate question.

## 3. What survives a change of volume or a change of cutoff?

For $t\ge4$ the [earlier positive transfer expansion with axis symmetry](../../quantum/lean/gromov/quantum/thermal.lean) and agreement with these two integrals imply $r_i^t\le98/125$ for every excited transfer ratio on every spatial cube of side at least $3t$ at this same coupling. In physical units $at=\tau$ this means $E_i\ge\log(125/98)/\tau$. The theorems `all_larger` and `physical_floor` require that representation and matching. Their construction for the Wilson integrals is outside the formal proof.

**A genuine failure test.** [multiplicity.lean](../../quantum/lean/gromov/quantum/thermal_scale/multiplicity.lean) builds an axis-symmetric family of independent two-level chains satisfying the identical defect at each resolution. All its excited ratios satisfy $r_i^t\le 1/[500(3t)^3]$. Every excited energy goes to infinity in the selected units. This example rules out deducing nontriviality from tuning and the trace axioms alone. It makes no claim that Wilson theory exhibits this behavior.

**One more measurement distinguishes finite-box survival.** Use the same coupling and spatial box once more, with time period $4t$. For $u_i=r_i^t$ and $D=2\log Z_n(2t)-\log Z_n(4t)$, the checked implications are
$$
 D\ge\log(1+u_i^2)\quad\text{for every }i,\qquad
 D\ge d>0\ \Longrightarrow\ \exists i,\quad u_i>499d .
$$
Indeed the tuned input bounds $\sum_i u_i\le1/999$, while $D\le2\sum_i u_i^2$. A uniform positive lower bound on $D$ would keep at least one excited level at bounded energy in this finite box. A winding excitation can still be invisible to local observables.

**Continuum status.** There is no lower bound here on $D$ uniform in refinement for the Wilson theory, no proof of surviving local correlations, and no construction of the interacting continuum theory. The tuned scale need not agree with an independently renormalized length. These results leave the [four-dimensional Yang–Mills problem](https://www.claymath.org/millennium/yang-mills-the-maths-gap/) unresolved. No unverified preprint is used in the proofs.

## Reproduction

Run from `math`.

```sh
./verify.sh thermal-scale
```
