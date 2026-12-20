# Two rates for the same deformation

[Summary](../feedback.md) · [Local exchanges](blocks.md) · [Controls](controls.md)

The compact-group heat kernel, the physical realization of the probability law and the smoothness estimates in `1 and `3 are paper inputs. The linked Lean theorems check the projection, group, integral, limiting and spectral arguments with their hypotheses exposed.

## 1. A fixed Hamiltonian

Use a finite spatial lattice, a compact connected Lie group $G$ and the product $Q=G^{E}$ over the oriented links chosen once each. Take normalized Haar measure and a product bi-invariant metric. On the full configuration space take the [Kogut–Susskind type Hamiltonian](https://journals.aps.org/prd/abstract/10.1103/PhysRevD.11.395)

$$
H=-\kappa\Delta+V-E_0,\qquad \kappa>0.
$$

Here $\Delta$ is nonpositive, $V$ is a real smooth gauge-invariant multiplication potential and $E_0$ is the ground energy before subtraction. Use the full heat kernel, then restrict readings to gauge-invariant functions. Positivity improvement on the connected compact manifold gives a simple positive smooth ground state $\psi$ of norm one. Gauge symmetry fixes it. Write $K_h$ for the kernel of $e^{-hH}$.

The stationary ground-state process has one-slice law $\psi^2 dx$ and transition kernel $K_h(x,y)\psi(y)/\psi(x)$. The three-slice density relative to product Haar is therefore

$$
W(x,y,z)=\psi(x)K_h(x,y)K_h(y,z)\psi(z).
$$

For a smooth real $f$, let $\chi=f\psi$, $d=\|\chi\|^2$, $c(h)=\langle\chi,e^{-hH}\chi\rangle$. Integration by parts with $H\psi=0$ gives

$$
\mathcal E(f)=\lim_{h\downarrow0}\frac{d-c(h)}h
=\langle\chi,H\chi\rangle
=\kappa\int_Q|\nabla f|^2\psi^2\,dx .
$$

Indeed the remaining terms in the expanded form are $\langle f^2\psi,H\psi\rangle=0$. The potential has disappeared from the formula explicitly. Its influence remains in the vacuum weight. This is one precise configuration-space meaning of feedback.

## 2. Two predictors

Put $L=f(x),Y=f(y),R=f(z)$ and $A=(L+R)/2$. Let $P$ denote the orthogonal projection onto all square-integrable functions of $(x,z)$. Define $F_h=\|(I-P)Y\|^2$. The semigroup gives $\mathbb E[LY]=\mathbb E[RY]=c(h)$ and $\mathbb E[LR]=c(2h)$. Since $PA=A$, Pythagoras gives the [exact correction](../../../ym/lean/ym_mass_gap/feedback/infinitesimal.lean)

$$
F_h+\|PY-A\|^2
=\|Y-A\|^2=:B_h
=\tfrac32d-2c(h)+\tfrac12c(2h).
$$

Thus $B_h/h\to\mathcal E(f)$ using only a first derivative. The correction could in principle consume the whole first-order term. We need an estimate on real paths.

## 3. Exchange with fixed endpoints

Write $u=x^{-1}y$, $v=y^{-1}z$. The map

$$
\tau(x,y,z)=(x,xy^{-1}z,z)=(x,xv,z)
$$

has new increments $(v,v^{-1}uv)$. It is a Haar-preserving bijection and can fail to be an involution. Since the free [heat kernel](https://mathweb.ucsd.edu/~williams/diaconis/saloffcostesurv.pdf#page=6) $p_h$ is central, the product $p_h(u)p_h(v)$ is unchanged. This calculation works componentwise, including for noncommuting increments. See [exchange.lean](../../../ym/lean/ym_mass_gap/feedback/exchange.lean).

The [Feynman–Kac comparison](https://link.springer.com/article/10.1007/s40072-022-00269-3) bounds $K_h(x,y)$ between $p_h(x^{-1}y)$ times the two constants $e^{-h\sup(V-E_0)}$ and $e^{-h\inf(V-E_0)}$. The endpoint factors agree. Consequently, writing $W'=W\circ\tau$, $D=\min(W,W')$, we have

$$
D\ge\alpha_h\max(W,W'),\qquad \alpha_h=e^{-2h\operatorname{osc}V}.
$$

Let $Y'=f(xv)$, and define two ordinary integrals over product Haar measure,

$$
J_h=\int D(Y'-Y)^2,\qquad R_h=\int W(Y'+Y-2A)^2.
$$

For every endpoint predictor $g$, the integrand of $J_h$ is at most $2W(Y-g)^2+2W'(Y'-g)^2$. Integrate and choose $g=PY$. In the other direction, the parallelogram identity gives

$$
J_h+R_h\ge 2\int D\big[(Y-A)^2+(Y'-A)^2\big]\ge4\alpha_h B_h.
$$

We obtain the [two inequalities](../../../ym/lean/ym_mass_gap/feedback/overlap.lean) and [squeeze](../../../ym/lean/ym_mass_gap/feedback/saturation.lean)

$$
\alpha_h B_h - R_h/4\ \le\ J_h/4\ \le\ F_h\ \le\ B_h.
$$

It remains to show $R_h=o(h)$. The integrand before squaring contains

$$
f(xu)+f(xv)-f(x)-f(xuv).
$$

Choose minimizing paths $u_s,v_r$ from the identity to $u,v$ with constant speed on the unit interval. Integrate the mixed derivative of $f(xu_sv_r)$ over that square. Smoothness and compactness bound its absolute value by $C_f\,d(1,u)d(1,v)$. The three-slice density in $(x,u,v)$ is bounded above for $0<h\le1$ by a constant times $p_h(u)p_h(v)$. Each increment has second distance moment $O(h)$. To see this, majorize squared distance by a smooth nonnegative function vanishing quadratically at the identity, using a constant outside a normal neighborhood and a cutoff in between. Applying the heat semigroup at the identity gives $O(h)$ from the bounded Laplacian. The product gives $R_h=O(h^2)$.

It follows that

$$
\boxed{\displaystyle
\lim_{h\downarrow0}\frac{J_h}{4h}=\lim_{h\downarrow0}\frac{F_h}{h}
=\mathcal E(f).}
$$

There is a second check. Comparing the conditional densities before and after the change of variables gives $\|P(Y'-Y)\|_2\le\|f\|_\infty(\alpha_h^{-1}-1)=O(h)$. Also $\|Y'+Y-2A\|_2=O(h)$. The triangle inequality gives $\|PY-A\|^2=O(h^2)$. The constants may depend on the observable, volume and regulator. No common bound on them is being used.

For a centered unit reading, let $\Psi_s=\psi\cos s+\chi\sin s$. Then $\|\Psi_s\|=1$ and $\langle\Psi_s,H\Psi_s\rangle=\sin^2s\,\mathcal E(f)$. This proves the claimed half-curvature identity. A normalized state need not have definite energy or be at rest.

## 4. All separations at once

Fix a centered detector with positive spectral measure $d\rho$. Assume $D(t)=\int e^{-tE}d\rho(E)$ finite and positive for $t>t_0\ge0$, with nonnegative lower support edge $\Gamma$. For the normalized heat-filtered state $\chi_t$ the correlation and mean energy are

$$
c_t(h)=D(t+h)/D(t),\qquad M(t)=-D'(t)/D(t)\downarrow\Gamma .
$$

In the compact model $\chi_t=e^{-tH/2}\chi/\sqrt{D(t)}$ and $f_t=\chi_t/\psi$ is smooth for $t>0$. More generally a detector must have a physical three-slice representation with these correlations. No arbitrary choice of a Gram representation licenses a physical reading.

For $u\ge0$ put $z=e^{-u}$. Convexity of the exponential yields $2(1-z)\le u(1+z)$. Since $(1-z)(3-z)(1+z)=4(1-z)-(1-z)^3$,

$$
\tfrac32-2e^{-u}+\tfrac12e^{-2u}\le u.
$$

Integrate at $u=hE$ in the tilted probability law. From [edge.lean](../../../ym/lean/ym_mass_gap/feedback/edge.lean), for **every** $h>0$,

$$
0\le J_h(f_t)/(4h)\le F_h(f_t)/h\le B_h(f_t)/h\le M(t).
$$

The upper bound is uniform in the separation. For each fixed $t$, the short-time identity recovers $M(t)$ as the supremum of either of the first two rates. Taking the infimum over $t$ yields the [spectral formula](../../../ym/lean/ym_mass_gap/feedback/formula.lean). No exchange of limits, isolated particle or uniform estimate on second derivatives enters. This also exposes the circular version of the argument. Assuming a positive infimum of those optimized rates already assumes a positive detector edge under these hypotheses. A useful proof must produce a lower bound from a separate feature of the action, such as a [specific collection of local exchanges](blocks.md).
