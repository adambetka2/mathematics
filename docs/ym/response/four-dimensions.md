# Can a trace anomaly force rigidity?

[Overview](../response.md) · [Vacuum equation](vacuum.md) · [Controls](controls.md) · [Lean statements](../../../ym/lean/ym_mass_gap/response/statement_audit.lean)

## Which theory and which detector?

Suppose a four-dimensional continuum theory has been constructed with a positive physical Hilbert space, a unique vacuum, Euclidean covariance, and a renormalized symmetric conserved stress tensor generating **total** translations. At strictly separated points $t e_4$ and $0$ use the connected correlators

$$
D(t)=\langle T_{44}(t e_4)T_{44}(0)\rangle_c
=\int e^{-tE}d\rho(E)>0,\qquad
X(t)=\langle\Theta(t e_4)\Theta(0)\rangle_c,
\quad \Theta=T_{aa}.
$$

Assume a positive energy measure supported in $[0,\infty)$ with lower edge $\Gamma$, finite Laplace transform for $t>t_0\ge0$, and the spectral and conservation inputs below. The spatial separation is zero. Integrating a density over the entire spatial slice would give a conserved charge annihilating the vacuum after centering. We use a local density. All equations avoid contact terms.

In the Euclidean pure gauge convention of [Suzuki, equation 2.15](https://arxiv.org/pdf/1304.0533#page=5), write the action with $1/(4g^2)$ outside $F^a_{\rho\sigma}F^a_{\rho\sigma}$. At a fixed scale and in a common scheme, after identity subtraction, the anomaly input is

$$
\Theta=-\frac{\beta_g(g)}{2g^3}[F^a_{\rho\sigma}F^a_{\rho\sigma}]_R,\qquad
X(t)=\left(\frac{\beta_g(g)}{2g^3}\right)^2 G(t),
$$

where $G$ is the connected correlator of the renormalized composite on the right. The sign convention drops out here. Running can supply an intrinsic scale. A nonzero beta function supplies no lower bound for $G(t)/D(t)$ at long distance.

## What conservation buys us

Let $N=-D'$, $M=N/D$, $P=D''$ and $\mathcal D=t\partial_t$. Use the [radial conservation calculation](../bending/quantum-rigidity.md) and the [positive stress spectral decomposition](https://arxiv.org/abs/2012.08538). On a shell of mass $\mu$ put $E=\sqrt{|\mathbf p|^2+\mu^2}$ and $I_j(t,\mu)=\int |\mathbf p|^j e^{-tE}\,d^3p/(2E)$. For the scalar and traceless spin-two measures in the linked normalization,

$$
D=\int I_4\,d(\nu_0+\nu_2),\qquad
X=9\int\mu^4 I_0\,d\nu_0,\qquad
Y=15\int\mu^4 I_0\,d\nu_2.
$$

Here $Y$ denotes the spin-two term, which has its own normalization in this note. In particular $X\ge0$ is nonincreasing and $Y\ge0$. At positive separation the radial identity is

$$
(\mathcal D+4)(\mathcal D+6)D=K,\qquad K=\tfrac53 X+Y.
$$

This also follows by applying the differential operator to $I_4$ and integrating by parts in momentum to get $15\mu^4 I_0$. An allowed massless shell contributes a multiple of $t^{-6}$ to $D$ and disappears from $K$. These identities and signs are [explicit inputs in Lean](../../../ym/lean/ym_mass_gap/response/ward.lean). They need proof for any proposed physical realization.

## A test at three separations

Let $F(z)=z^3D(\sqrt z)$, $z=t^2$, $u=2ht$ for fixed $h>0$. Differentiation gives

$$
F'(z)=\frac{z^2}{2}\big[(\mathcal D+6)D\big]\,(\sqrt z),
\qquad F''(z)=\frac z4 K(\sqrt z).
$$

Take the three readings at $t,\sqrt{t^2+2ht},\sqrt{t^2+4ht}$ and form

$$
\mathscr S_h(t)=\frac{F(z)-2F(z+u)+F(z+2u)}{F(z)}.
$$

Two applications of the mean value theorem give a numerator $u^2 F''(\xi)$ for some $z<\xi<z+2u$. Since $X$ is nonincreasing,

$$
\boxed{\displaystyle
0\le p_h(t):=\frac{5h^2 X(\sqrt{t^2+4ht})}{3t^2D(t)}
\le \mathscr S_h(t)
\longrightarrow (1-e^{-h\Gamma})^2.}
$$

For the limit, the two nonzero shifts approach $h$ and $2h$, the polynomial prefactors approach one in ratio and the positive Laplace measure concentrates at its edge after exponential tilting. No isolated one-particle state is needed.

This test also calibrates the [quantum measurement](quantum.md). For $x_t$ the normalized detector propagated for $t/2$ and $\phi(r)=(1-r^2)/(1+r^2)$, [Lean verifies](../../../ym/lean/ym_mass_gap/response/trace_result.lean#L55)

$$
q_h(x_t)-\phi(1-\sqrt{\mathscr S_h(t)})\longrightarrow0 .
$$

Both converge to $\tanh(h\Gamma)$. The equality is asymptotic. For a fixed finite $t$ the test gives a lower bound on the weighted difference.

**A sufficient dynamical estimate.** Find one $h>0$ and $0<p<1$ for which $p_h(t)\ge p$ at arbitrarily large physical times. Then $\Gamma\ge-\log(1-\sqrt p)/h>0$. Equivalently, a zero edge forces the trace signal $p_h$ to vanish. The converse fails for a lighter spin-two sector. This is a proposed test of the renormalized field-strength correlator. Its persistence has not been derived.

**From the detector to all excitations.** The additional [packet hypotheses](../../../ym/lean/ym_mass_gap/descent/transfer.lean) for the same edge imply $\Gamma\le2m$, where $m$ is the lower edge above the vacuum in the physical sector. Their [proposed physical justification](../bending/prior-art.md) uses locality, spectral support in the forward cone, density of local states, a total translation commutator and [analytic completion](https://doi.org/10.1063/1.1703750). One must check that the stress detector and the local smeared operator in that argument have the required common threshold. These properties are extra work. With those hypotheses and the preceding estimate, the [conditional sector bound](../../../ym/lean/ym_mass_gap/response/trace_result.lean#L118) is

$$
m\ge \frac{-\log(1-\sqrt p)}{2h}>0 .
$$

## How strong could the trace signal be?

There is a sharper constraint specific to the last of the three separations. Set $r=\sqrt{t^2+4ht}$ and include both spin channels there. Since $r-t\to 2h$, the [endpoint theorem](../../../ym/lean/ym_mass_gap/response/envelope.lean) gives

$$
p_h(t)\le \frac{h^2 K(r)}{t^2D(t)}
=h^2\frac{K(r)}{r^2D(r)}\frac{r^2}{t^2}\frac{D(r)}{D(t)}
\longrightarrow (h\Gamma e^{-h\Gamma})^2.
$$

Here the first ratio tends to $\Gamma^2$ by the radial identity and the moment limits below. A trace signal of size $p$ recurring arbitrarily late therefore requires

$$
p\le (h\Gamma e^{-h\Gamma})^2\le e^{-2}.
$$

The upper limit is attained asymptotically by a single massive scalar shell at $h\Gamma=1$. It is a cap on persistent signals, with no assertion at an arbitrary finite separation. Since $e^x\ge1+x$, we get the stronger explicit bounds

$$
\Gamma\ge\frac{\sqrt p}{h(1-\sqrt p)},\qquad
m\ge\frac{\sqrt p}{2h(1-\sqrt p)}
$$

where the second still uses the packet hypotheses. The first also shows exactly why the trace strategy is demanding. For $\Gamma>0$ the signal is the product of a factor tending to a positive constant and the scalar fraction $5X(r)/(3K(r))$. A trace signal that stays appreciable along a sequence requires both a positive detector edge and a scalar fraction that does not vanish. This conditional test cannot supply its own dynamical input.

## The cancellation required by refinement

Now connect the compact Hamiltonian experiment to this continuum observable. Take regulated positive spectral detectors $D_n$ with matched normalization, couplings along a specified trajectory and times in the same physical units. Assume $D_n(t)\to D(t)$ at every $t>t_0$ and that all regulated cuts are at most $t_0$. There is no assumption of uniform convergence of derivatives. The positive Laplace transforms $D_n$ are convex, so their derivatives are squeezed between neighboring secant slopes. Pass to the limit at fixed secant width and then shrink the width. Apply this argument again to the convex functions $-D_n'$. Hence [at each fixed time](../../../ym/lean/ym_mass_gap/response/refinement.lean)

$$
M_n(t)\to M(t),\qquad P_n(t)/D_n(t)\to P(t)/D(t).
$$

For the limiting measure $M(t)\to\Gamma$ and $P(t)/D(t)\to\Gamma^2$. For the second assertion use one fixed time unit and $0\le E-\Gamma\le e^{E-\Gamma}-1$. This gives the [squeeze](../../../ym/lean/ym_mass_gap/response/moments.lean)

$$
\Gamma N(t)\le P(t)\le\Gamma N(t)+e^{-\Gamma}N(t-1)-N(t)
$$

for $t>t_0+1$. Divide by $D(t)$ and use the shifted ratio and mean limits.

Assume that each normalized heat-filtered detector is represented by a smooth real invariant $f_{n,t}\psi_n$ in the [regulated $SU(2)$ Hamiltonian](vacuum.md). Its second moment splits as

$$
P_n/D_n=\mathcal B_n+\tfrac{\kappa_n}{2}M_n+\mathcal V_n.
$$

Expansion of the continuum radial identity gives $K/(t^2D)=P/D-11M/t+24/t^2$. Thus [the iterated limit](../../../ym/lean/ym_mass_gap/response/bridge.lean#L88) takes the form

$$
\boxed{\displaystyle
\lim_{n\to\infty}
\left[\mathcal B_n+\mathcal V_n+
\left(\frac{\kappa_n}{2}-\frac{11}{t}\right)M_n+\frac{24}{t^2}\right]
=\frac{5X/3+Y}{t^2D}
\xrightarrow[t\to\infty]{}\Gamma^2.}
$$

No continuum Ward identity was assumed at finite spacing. Taking $n$ first matters, as the [controls](controls.md) show.

Suppose further $\kappa_n\to\infty$, for example $\kappa_n=g_{0,n}^2/(2a_n)$ with $a_n/g_{0,n}^2\to0$. Then at each fixed $t>t_0$

$$
\lim_n\frac{\mathcal B_n+\mathcal V_n}{\kappa_n}=-\frac{M(t)}2 .
$$

Because $\mathcal B_n\ge0$, for $M(t)>0$ we eventually have $\mathcal V_n<-\kappa_n M(t)/4$. **The vacuum must cancel a growing positive group curvature term even if the limiting theory is gapped.** This statement concerns the specified decomposition and detector, with no universal claim about every vacuum direction.

The key quantity is the finite sum left after cancellation. Showing that it stays above a positive constant arbitrarily far out in time requires new dynamics. Bounding that full sum directly is equivalent here to bounding the detector edge. A useful next calculation must control a separate input such as the relative scalar contribution through $G$, or the spin-two response if it dominates. Continuum existence, stress renormalization and the packet hypotheses are independent requirements.
