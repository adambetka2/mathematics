# The Wilson lattice and the dynamics

[Overview](../crossing.md) · [Global construction](global.md) · [Rotor](rotor.md)

## A response interval that does not shrink with volume

Use the [Hamiltonian convention](../bending/hamiltonian.md) on the periodic cubic spatial lattice of side $n\ge5$ with $L=3n^3$ links and as many elementary squares. For radius-two $SU(2)$ links write

$$
H_b/\kappa=-\Delta+b U,\qquad
U=\sum_p(1-\operatorname{Tr}(U_p)/2),\qquad 0\le U\le2L .
$$

Write $E_0$ for the ground energy in units of $\kappa$ before subtraction. Use the smooth normalized positive ground state $\psi$ on the full product. Simplicity and symmetry make it invariant. With $\ell=\log\psi$ we have

$$
\Delta\ell+|\nabla\ell|^2=bU-E_0 .
$$

Assume $b\ge16$. This is a sufficient range for the explicit constants below. A smaller positive window exists for any nonconstant vacuum by [the maximum argument](global.md).

**Trial bound.** Take the product over links of $1+u$, where $u$ is the scalar quaternion coordinate. The full ground state is a singlet, so an unrestricted trial is enough. Under normalized Haar measure $\int u^2=1/4$, odd moments vanish, and $-\Delta u=3u/4$. The per-link norm squared is $5/4$, kinetic mean $3/20$ and mean link matrix $(2/5)I$ under its normalized squared weight. Independence on four distinct links gives mean half-trace $(2/5)^4$. Integrating the log equation against **Haar** rather than the vacuum measure gives

$$
E_0\le L\left(\frac3{20}+b[1-(2/5)^4]\right),\qquad
M^2:=\max|\nabla\ell|^2\ge bL-E_0\ge Lb/64 .
$$

The product diameter is $2\pi\sqrt L$, so $\omega=\operatorname{osc}\ell\le2\pi\sqrt L\,M$. Therefore the operator on invariant gradients defined in [Global](global.md) satisfies

$$
\boxed{\left[-\frac{\sqrt b}{16\pi},\frac{\sqrt b}{16\pi}\right]\subseteq\sigma_{\rm ess}(A).}
$$

The ratio $B(f)/J(f)$ is dimensionless. In physical units $\mathcal V[f]/\langle f\psi,H f\psi\rangle=\kappa B(f)/J(f)$ with the ground energy subtracted from $H$. This is an interval for the normalized vacuum response, separate from the energy spectrum. [Lean checks the constants and tilted maximum](../../../ym/lean/ym_mass_gap/crossing/wilson.lean#L60) from the geometric and trial inequalities.

## What it costs to make an exact zero

Here is a deliberately conservative comparison with explicit volume dependence. Put $W=L-U$ and take a unit left-invariant field $X$ on the link product. Since its flow acts by isometries, differentiating the log equation twice gives

$$
-(\Delta+2\nabla\ell\cdot\nabla)X^2\ell
=bX^2W+2|\nabla X\ell|^2 .
$$

Writing $x_e$ for the link component lengths, $\sum_e x_e^2=1$, the insertion into a half-trace has operator norm $x_e/2$. Therefore $|X^2W|\le\frac14\sum_p(\sum_{e\in p}x_e)^2\le4$ by Cauchy–Schwarz and four plaquettes through each link. At a minimum of $X^2\ell$ the left side is nonpositive. As $|\nabla X\ell|^2\ge(X^2\ell)^2$, each eigenvalue of $\nabla^2\ell$ is at least $-\sqrt{2b}$. The trace is at most $2bL$ by the vacuum equation and $E_0\ge0$. There are $3L$ eigenvalues, hence

$$
T=-2\nabla^2\ell \ \ge\ -2[2bL+(3L-1)\sqrt{2b}]I\ \ge\ -7bL I.
$$

For a centered unit reading $x$ with $B(x)<0$, apply the [orthogonal correction](global.md) with $r=\sqrt b/(32\pi)$. It gives a centered unit reading $z$ after normalization with

$$
\boxed{B(z)=0,\qquad J(z)\le(1+224\pi L\sqrt b)J(x).}
$$

The correction can be made arbitrarily small in state norm. The [Lean algebra](../../../ym/lean/ym_mass_gap/crossing/wilson.lean#L76) takes four disjoint positive readings as input. The packet construction supplies these even with invariance under the three center transformations, since the functions of the vacuum and their cutoffs are invariant. If $x$ transforms in a nontrivial electric-flux sector one may use the correction in the full singlet space. We make no sector-preservation claim in that case.

For instance, take any singlet eigenmode with dimensionless excitation energy $0<\lambda<8/9$. The next section forces $B(x)<0$. If one accepts the [separate proposed fixed-box estimate](../bending/weak-box.md) $\lambda\le C_n e^{-c_n b^{1/4}}$ in a nonzero flux sector, the comparison produces exact-zero readings in the full singlet space whose energies in units of $\kappa$ still tend to zero. This last application is conditional. It gives no soft mode in the vacuum flux sector. The [rotor example](rotor.md) independently tests softness with center-even readings.

## How long can a cancellation survive?

Return to physical units and let $H=H_b-\kappa E_0$. Fix one centered state. From now on use its **unnormalized** filtered vector $x_t=e^{-tH/2}x=f_t\psi$. Write $V(t)=\mathcal V[f_t]$ and let $d\mu$ be the state's energy measure with support edge $\Gamma$ and no vacuum atom. With a nonzero signal and finite positive-time Laplace transforms,

$$
D=\int e^{-tE}d\mu,\qquad N=-D'=\int E e^{-tE}d\mu,\qquad
P=D''=\int E^2 e^{-tE}d\mu,\qquad M=N/D .
$$

Here $N(t)$ and $M(t)$ refer to spectral quantities. The preceding $M$ was a maximum of a spatial gradient.

**Insert Gauss's law.** Put $Q=J(f_t)$, $D_0$ the integrated squared diagonal link Hessian, $A_1$ the part on distinct incident links, and $F$ the part on disjoint links. The [two-layer gauge estimate](../bending/gauss-cost.md) gives $A_1\ge Q/3+2D_0/5$ and $A_1\le6F$. With link Ricci tensor $g/2$ and $N=\kappa Q$, the [weighted Bochner split](../response/vacuum.md) yields

$$
P=\kappa^2(D_0+A_1+F+Q/2)+V
\ \ge\ \frac{8\kappa}{9} N+\frac{22}{15}\kappa^2 D_0+V .
$$

[Lean composes the inequalities](../../../ym/lean/ym_mass_gap/crossing/dynamics.lean#L81). In what follows write $a=8\kappa/9$. The same deductions work with $a=\kappa/2$ using just link Ricci and nonnegativity of the squared Hessian. The single rotor only uses this latter threshold.

**At one time.** Differentiation gives $-M'=P/D-M^2=\mathrm{Var}_t(H)$ in the normalized state. Consequently

$$
V(t)\ge-\delta N(t)\quad\Longrightarrow\quad
-M'(t)\ge (a-\delta-M(t)) M(t) .
$$

In particular a cancellation with $0<M<a$ forces nonzero spectral variance. An eigenstate with $V=0$ must have energy at least $a$. A state wholly supported below $a$ has strictly negative $V$, since then $P<aN$. The [flow proof](../../../ym/lean/ym_mass_gap/crossing/flow.lean) also works at continuous edges.

**At arbitrarily late times.** The law $E\,d\mu(E)$ has the same lower edge as $d\mu$, including at zero because the original law has no vacuum atom. Its tilted mean $P/N$ decreases to $\Gamma$. [Lean constructs this law and proves the limit](../../../ym/lean/ym_mass_gap/crossing/dynamics.lean#L57). Thus

$$
\frac{V(t)}{N(t)}\le \frac{P(t)}{N(t)}-a,\qquad
\boxed{\limsup_{t\to\infty}\frac{V(t)}{N(t)}\le\Gamma-a .}
$$

Once $P/N<a$, the sign stays strictly negative forever. If $V(t)\ge-\delta N(t)$ at arbitrarily late times for this same state, then $\Gamma\ge a-\delta$. This applies to every centered detector under the split assumptions. A single detector need not see the whole spectrum. The optional [sector implication](../../../ym/lean/ym_mass_gap/crossing/flow.lean#L52) additionally requires the analytic-completion packet hypothesis for that exact edge. We do not assume relativistic packet properties on a spatial lattice.

## Why this does not prove a continuum gap

Take a sequence of matched detectors in physical units with the [separated convergence assumptions](../response/four-dimensions.md#the-cancellation-required-by-refinement). For each fixed separation $t$ with limiting $M(t)>0$, $P_n(t)/N_n(t)$ converges to a finite number. If $\kappa_n\to\infty$, [Lean verifies](../../../ym/lean/ym_mass_gap/crossing/wilson.lean#L98) that for every $c<8/9$ eventually

$$
V_n(t)<-c\kappa_n N_n(t).
$$

Thus looking for recurring zeros of the **bare** vacuum contribution at fixed physical times is incompatible with these refinement assumptions, even for a gapped limit.

The quantity to study instead is the cancellation with all positive geometric costs included. One way to separate the known cost from the unknown dynamics is to measure the excess Hessian energy $R=D_0+A_1+F-7Q/18\ge0$. Then

$$
\frac{P}{N}=\frac{8\kappa}{9}+\frac{V}{N}+\frac{\kappa^2 R}{N}.
$$

The right side as a whole tends to the detector edge at large time. Assuming a positive lower bound for that sum would restate the target. An independent estimate must control how the signed curvature couples to the excess bending along the *same* evolving, gauge-invariant state. Testing the terms separately at multiple cutoffs is a concrete next diagnostic. The [stress measurement](../response/four-dimensions.md) supplies a second check if its continuum hypotheses hold.
