# Can light make the geometry that holds it?

Paper calculation · 16 December 2026
[Rigidity and flexibility](../../plan/program.md) · [Stress measurement](prior_art.md) · Induced geometry (companion project `spacelab/output/projected-gravity/foundations/Action.md`)

**Hypothesis.** Radiation changes the embedding. The induced metric guides the radiation back on itself. Could this feedback explain a strictly positive minimum excitation energy?

I tested the most economical version first, with no energy assigned to geometry independently of the light. It has an exact expanding solution and a general obstruction to permanent trapping. A second version supports a closed object against radial collapse, at the price of an extra stress. There is an explicit shape deformation that the radial calculation misses.

These are exploratory analytic results. Units are $\hbar=c=1$ and the signature is $(-,+,\ldots,+)$. A closed spatial three-sphere is a deliberately favorable test of trapping. It represents the whole spatial sheet in that example. Making such an object inside ordinary noncompact space would require an additional construction.

## 1. Give the field control of the embedding

Let $X^A(x)$ immerse a four-dimensional world into flat space with one time direction. Write $e_\mu^A=\partial_\mu X^A$ and $g_{\mu\nu}=e_\mu\cdot e_\nu$. First use only the gauge action

$$
S[X,A]=-\frac{1}{4g_c^2}\int \sqrt{-g}\,
   F^a_{\mu\nu}F^{a\mu\nu}\,d^4x,\qquad F=dA+A\wedge A .
$$

For literal light take Maxwell theory. For the strong interaction let the gauge field itself play the role of the radiation. Adding a separate electromagnetic field would change the pure Yang–Mills problem. In the projected four-plane description the argument requires a regular lift allowing arbitrary local connection variations at fixed embedding. Once the gauge equation holds, the chain-rule term from varying the connection through $X$ vanishes. No assertion about singular lifts is needed.

With $\delta S=\tfrac12\int\sqrt{-g}\,T^{\mu\nu}\delta g_{\mu\nu}$ for the metric variation, the two equations are

$$
D_\mu(\sqrt{-g}F^{\mu\nu})=0,\qquad
\partial_\mu(\sqrt{-g}\,T^{\mu\nu}e_\nu^A)=0 .
$$

The normal equation is $K^I_{\mu\nu}T^{\mu\nu}=0$. The classical four-dimensional stress is traceless and has positive causal energy flux.

**Where flexibility matters.** If the metric differential $L$ admits a local, support-preserving right inverse, then $L^*T=0$ forces $T=0$ by testing against arbitrary metric variations. With a positive color inner product this forces $F=0$. On that branch unrestricted flexibility actually obstructs light as the sole source of its own geometry. Nonzero solutions need a restricted metric variation or an additional term in the action. This argument uses the stated inverse hypothesis and makes no generic Lorentzian rank claim.

For a single null beam $T=\rho\, k\otimes k$, the normal equation reads $K^I(k,k)=0$. Stress conservation makes the rays intrinsic null geodesics up to parametrization. The ambient acceleration has no normal component either. Each ray is straight after reparametrization. The next test allows arbitrarily many directions and nonlinear gauge interactions.

## 2. A bound on how much radiation can stay behind

Push the energy and momentum into the ambient space as a distribution

$$
\mathcal T^{AB}(Y)=\int\sqrt{-g}\,T^{\mu\nu}e_\mu^A e_\nu^B\,
                    \delta^{(D)}(Y-X(x))\,d^4x .
$$

Testing against a smooth compactly supported function and integrating by parts gives $\partial_A\mathcal T^{AB}=0$ by the embedding equation. Contraction with the ambient metric gives the pushforward of $g_{\mu\nu}T^{\mu\nu}=0$. The energy current remains causal because tangent causal vectors map to ambient causal vectors. This uses a time-oriented timelike immersion.

Take ambient time $t=Y^0$, $r=|\mathbf Y|$, finite initial energy and finite second energy moment. Assume a regular evolution with no missing boundary flux. All spatial integrals below use the ambient time slice. Set

$$
Q(t)=\int\big[(t^2+r^2)\mathcal T^{00}-2tY_i\mathcal T^{0i}\big]\,d^{D-1}Y.
$$

Conservation gives $\frac{d}{dt}\int r^2\mathcal T^{00}=2\int Y_i\mathcal T^{0i}$ and $\frac{d}{dt}\int Y_i\mathcal T^{0i}=\int\sum_i\mathcal T^{ii}$. Hence

$$
Q'(t)=-2t\int\mathcal T^A{}_A=0,\qquad
Q(t)\ge\int(t-r)^2\mathcal T^{00}\quad(t>0).
$$

In particular, for every $0<v<1$,

$$
\boxed{\displaystyle E(r\le vt,t)\le \frac{Q(0)}{(1-v)^2t^2}.}
$$

Even a remnant surrounded by escaping light cannot retain positive energy inside a region moving strictly slower than light in this ambient frame. No spherical symmetry, weak-field expansion or linearization was used. This is a classical localization test. An intrinsically measured excitation on a moving sheet and an ambient localized object are distinct notions.

For a general *total* conserved localized stress, the second moment $I=\int r^2\mathcal T^{00}$ obeys $I''=2(E+\int\mathcal T^A{}_A)$. A periodic bounded object at rest therefore requires

$$
\boxed{\displaystyle \left\langle\int\mathcal T^A{}_A\right\rangle=-E.}
$$

This identifies the missing integrated stress with our signature. It is a necessary balance condition. It alone says nothing about a spectral lower bound.

## 3. Close every escape route and let the radius move

Take $X=(t,R(t)z)$ with $z\in S^3\subset\mathbb R^4$. The metric and conformal time are

$$
ds^2=-(1-\dot R^2)dt^2+R^2d\Omega_3^2,\qquad
d\eta=\sqrt{1-\dot R^2}\,dt/R.
$$

There are exact classical fields for this experiment. For $SU(2)$ use a unit-sphere coframe $de^a=-\epsilon_{abc}e^b\wedge e^c$ and $[T_a,T_b]=\epsilon_{abc}T_c$. In conformal time set $A=f(\eta)e^aT_a$. The electric and magnetic coefficients on the physical sphere are $f'/R^2$ and $f(f-2)/R^2$ in each color direction. The gauge equation and comoving energy reduce to

$$
f''+2f(f-1)(f-2)=0,\qquad
U_{\rm rad}=\frac{C}{R},\qquad
C=\frac{3\pi^2}{g_c^2}\big[f'^2+f^2(f-2)^2\big].
$$

Here primes differentiate with respect to $\eta$. The bracket is conserved by the displayed equation. This is the familiar [homogeneous Yang–Mills reduction](https://arxiv.org/abs/1704.07456) with a shifted field coordinate. The same $1/R$ law holds for the Maxwell wave below by conformal invariance. The stress is uniform in energy density and its spatial trace equals that density.

The normal equation for the round sheet gives $R\ddot R=1-\dot R^2$. Equivalently, the ambient energy $E=C/(R\sqrt{1-\dot R^2})$ is conserved, with the acceleration equation fixing the evolution at a turning point. Starting at rest at $R_0>0$ with $C>0$ gives

$$
\boxed{R(t)^2=R_0^2+t^2.}
$$

The radiation never leaves the sheet. The sheet itself expands towards the light cone. In proper time $\tau$ this is $R_0\cosh(\tau/R_0)$, a de Sitter hyperboloid. Its second form is proportional to the metric, so it admits any on-shell traceless field under the pure radiation embedding equation. The equation leaves $R_0$ free. It cannot predict a curvature scale from the amount of light.

There is a direct way to see the motion. Regard $S^3$ as the unit sphere in $\mathbb C^2$. A ray starting at $R_0z$ and moving in the direction $iz$ follows

$$
\mathbf Y(t)=(R_0+it)z .
$$

It has unit speed and zero acceleration. Its distance from the origin is $R(t)$ and its phase on the expanding sphere advances by $\arctan(t/R_0)$. A ray aimed along a closed circle on the initial slice never completes even a quarter turn in finite future time. The entire sphere of these rays also saturates $Q(t)=E R_0^2$.

### Even a quantized circulating wave can lower its energy

Freeze a conformal level $C>0$ and keep the radius as a dynamical coordinate. At fixed level the reduced action is $-\int(C/R)\sqrt{1-\dot R^2}\,dt$. One simple quantization on $L^2(\mathbb R_+,dR)$ takes

$$
H_C=\sqrt{-\partial_R^2+C^2/R^2}
$$

with the nonnegative Friedrichs choice at the origin. For background on the possible boundary conditions see [Dereziński and Richard](https://arxiv.org/abs/1604.03340). For a normalized smooth packet supported on $1<R<2$ in fixed units, put $\psi_s(R)=s^{-1/2}\psi(R/s)$. Then

$$
\langle H_C^2\rangle_{\psi_s}=s^{-2}\langle H_C^2\rangle_\psi,\qquad
\langle H_C\rangle_{\psi_s}\le s^{-1}\sqrt{\langle H_C^2\rangle_\psi}.
$$

The spectral bottom is zero even if a quantum rule keeps $C$ strictly positive. The radius can carry the packet to arbitrarily large scales. This is a collective-coordinate quantization with a chosen ordering, separate from the quantum gauge theory.

## 4. Supply a restoring stress and try to break the trap

Add the first term of our bending action (companion project `spacelab/output/projected-gravity/normals/Geometry.md`), $-\sigma\int\sqrt{-g}$ with $\sigma>0$. The embedding equation becomes $(T^{\mu\nu}-\sigma g^{\mu\nu})K^I_{\mu\nu}=0$. We have supplied a dimensionful parameter and a closed topology. For the round sheet

$$
U(R)=2\pi^2\sigma R^3+\frac C R,\qquad
R_*^4=\frac C{6\pi^2\sigma},\qquad
M_*=8\pi^2\sigma R_*^3,\qquad
\omega_{\rm radial}^2=\frac{U''(R_*)}{U(R_*)}=\frac{3}{R_*^2}.
$$

Radiation now selects a radius at fixed $C$. Its density is $3\sigma$. Its energy is three quarters of the total and the tensile contribution is one quarter. The trace integral is $-4\sigma\,{\rm Vol}(S^3)=-M_*$, precisely the balance in §2. For classical fields $C$ can approach zero. With $C$ fixed, this does give a positive minimum within the round family.

### A shape variation invisible to the radius

Use an exact Maxwell field. On the fixed round sphere choose an oriented orthonormal invariant frame $u_i$ with $\operatorname{curl}u_i=2u_i/R_*$, $\operatorname{div}u_i=0$ and $u_3$ tangent to the Hopf circles. Set $\theta=2t/R_*$ and

$$
\mathbf E=\sqrt{3\sigma}(\cos\theta\,u_1+\sin\theta\,u_2),\qquad
\mathbf B=\sqrt{3\sigma}(-\sin\theta\,u_1+\cos\theta\,u_2).
$$

The curl equations give $\dot{\mathbf E}=\operatorname{curl}\mathbf B$, $\dot{\mathbf B}=-\operatorname{curl}\mathbf E$. The field is null and its stress is $3\sigma\, k\otimes k$ with $k=\partial_t+u_3$. The spatial second form is proportional to the spatial metric. Its contraction vanishes against the total stress since the spatial trace is $3\sigma-3\sigma=0$. This solves the full static shape equation, even though the radiation has a preferred direction. For background on related waves see [Kumar and Lechtenfeld](https://arxiv.org/abs/2002.01005).

Move the sphere by a scalar $y$ in an unused, constant ambient normal direction. The metric changes only at second order. The linear shape equation is

$$
(\sigma g^{\mu\nu}-3\sigma k^\mu k^\nu)\nabla_\mu\nabla_\nu y=0.
$$

Use complex coordinates $(z_1,z_2)$ on the unit sphere, orienting the Hopf flow as common phase rotation. Write $y=e^{-i\omega t}Y$, $u_3Y=iqY/R_*$ and $-\Delta Y=\ell(\ell+2)Y/R_*^2$. The Hopf curves are geodesics. Direct substitution gives

$$
4(\omega R_*)^2-6q\omega R_*+3q^2-\ell(\ell+2)=0.
$$

Take $Y=z_1^5\overline{z_2}$. It is a homogeneous harmonic polynomial of degree six restricted to the sphere and has phase charge four. Since $6\cdot8=3\cdot4^2$, its real part is a **static linearized deformation**. A rigid tilt would have degree one. The radial minimum therefore coexists with a direction of zero linear restoring force. The intrinsic detector is blind at first order, exactly the issue raised by rigidity and flexibility.

There is no exponential instability in this normal equation. The discriminant $16\ell(\ell+2)-12q^2$ is positive for $\ell>0$ since $|q|\le\ell$. The circulating field carries angular momentum. A constrained energy test at fixed angular momentum would require a separate calculation. A static linearized solution gives no guarantee of a nonlinear family or a physical zero-energy particle.

For the isotropic $SU(2)$ field at the same pressure balance, $T^{ij}=\sigma g^{ij}$ and $T^{0i}=0$. The spatial stiffness of *every* such unused normal vanishes in this tension-only linearization.

## 5. What the stress test would see

The [one-density argument](prior_art.md) concerns a relativistic vacuum and a density generating **all** translations of the system under test. The expanding sheet and the finite sphere do not meet that setting. For a flat-space control use an ordinary free Maxwell field, with the same stress derivative $B=\partial_1T_{11}$ as in the [bend experiment](../bending.md).

At separated Euclidean points the [conformal stress correlator](https://arxiv.org/abs/hep-th/9307010) has the component

$$
\langle T_{11}(t,x)T_{11}(0,0)\rangle
=\frac{C_T}{(t^2+x^2)^4}
 \left[\left(1-\frac{2x^2}{t^2+x^2}\right)^2-\frac14\right]
$$

for displacement along direction one. Applying $-\partial_x^2$ at zero yields $D(t)=14C_T/t^{10}$. Thus $D(t+L)/D(t)=(t/(t+L))^{10}\to1$. A signal can drop by a factor of 1,024 on doubling time and still have zero spectral threshold. Use an initial positive Euclidean time shift to obtain a finite-norm vector, replacing $t$ by $s=t+t_0$.

In the notation of [the moving trial space test](prior_art.md#an-exact-test-for-moving-spaces), $F_L(E)^2\le L^2E$ and $\langle H\rangle_{y_t}=-D'(s)/D(s)=10/s$. Even after optimizing over **all** orthogonal projections $P_t$,

$$
0\le S_t(P_t)\le\frac{10}{s}\left(1+\frac Ls\right)^{20}\longrightarrow0 .
$$

Any theory with physical photons of arbitrarily small positive energy has zero full gap. Under the hypotheses of the one-density argument its total stress threshold must also vanish. This leaves open a separate pure gauge sector in a decoupled model. A selected sector's stress need not translate a coupled system.

## 6. Can the gauge field pay for the restoring stress?

The most direct next test is to let the energy of a physical gauge excitation depend on its scale. As a conditional model, take a fixed renormalized level above vacuum with $U(R)=C(g_R)/R$, where $g_R=g(1/R)$ and $\beta(g)=dg/d\log\mu$. Assume other curvature terms and external scales are absent or accounted for. Then

$$
-R^2U'(R)=C+\beta C'=:B(g_R),\qquad
U''(R_*)=\frac{\beta(g_*) B'(g_*)}{R_*^3}\quad\text{if }B(g_*)=0 .
$$

Here primes on $C,B$ mean coupling derivatives. A local radial minimum requires a zero of $B$ with positive $\beta B'$ for a nondegenerate minimum. The classical $C=\mathrm{constant}>0$ fails. Even a trial $C=c/g_R^2$ with $c>0$ and $\beta<0$ gives $B>0$. The sign of the running alone supplies no balance.

For an isotropic adiabatic level, let $V=2\pi^2R^3$ and $p=-dU/dV$. The integrated trace is $-U+3pV=\beta C'/R$. Thus the condition $B=0$ exactly reproduces the integrated trace test of §2 on a stationary round sheet. To see the extra demand from radial escape, suppose $C(g_R)\sim c(\Lambda R)^\alpha$ at large radius with $c,\Lambda>0$. For $\alpha<1$ the same dilated packets still give arbitrarily small energy in the reduced quantization. At $\alpha=1$ the asymptotic cost is $c\Lambda$, while for $\alpha>1$ it grows. Preventing escape at large radius requires a sufficiently strong change in scaling, even if a small object already sits at a local minimum.

The question is whether quantum Yang–Mills dynamics generate the compensating stress **and** prevent escape along other physical directions. A positive local minimum can coexist with a lower, delocalized branch. To reach the [four-dimensional mass gap](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6) we would still need a genuine continuum theory, control of the low-energy spectrum in infinite volume, and the stress and charge identifications if using the detector route.
