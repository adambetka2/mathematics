# Can quantum rigidity hold a gauge field together?

16 December 2026 · [Hypothesis](../rigidity.md) · [Rigidity and flexibility](../../plan/program.md) · [Quantum framework](../../../quantum/readme.md) · [Classical test](light-trap.md) · [Stress threshold](prior-art.md) · [Tests and counterexamples](quantum-tests.md)

**Paper derivation.** The variation of a metric couples to stress. Follow the state made by one such variation as Euclidean time suppresses high energies. The part of its velocity invisible to the original measurement accounts *exactly* for the energy it loses. Stress conservation then gives a second description of that loss in terms of the response to a change of scale and to shear.

The result is a conditional route to a mass gap. We derive the identities, a sufficient inequality and its perturbative short-distance starting value. The [successive measurement calculation](quantum-threshold.md) connects this same deformation to the quantum framework's bounded inverse and gives an exact limiting threshold. We have no derivation of the required large-distance inequality for pure Yang–Mills. We also assume a continuum theory with the properties below. Nothing here quantizes an extra embedding field.

## 1. Which geometry are we testing?

The [normal deformation](normal.md) gives a localized metric source $w(dx^1)^2$ by setting the normal displacement to $-wn/(2\kappa)$. Rotating Euclidean axes gives the $44$ source. Adding diagonal responses gives the trace. Polarization gives mixed components. These are first variations, possibly on different isometric embeddings of flat space. At disjoint supports the connected second response measures the stress two-point function, up to the fixed factors from $\delta S=\frac12\int T^{ab}\delta g_{ab}$. We assume a normalized metric coupling when using this interpretation.

Now use **only** the gauge theory in flat four-dimensional space. “Light” here means the gauge field's own propagating degrees of freedom. Adding ordinary photons would change the theory. The geometry we can compute is the metric on states reached by deforming the source. Its energy cost can be compared with the response to bending. Identifying this metric with a dynamical spacetime geometry would require a further argument.

Assume one relativistic vacuum sector with a unique vacuum $\Omega$, $H\ge0$, $H\Omega=0$, a positive physical Hilbert space, and a symmetric conserved total stress tensor. Use its centered Euclidean two-point function with rotation covariance, reflection positivity and the usual positive relativistic spectral representation. Assume tempered growth and finite separated correlators. All point vectors below are defined after positive Euclidean time evolution, or by limits of smooth smearings there. There are no coincident insertions. Units are $\hbar=c=1$.

Write $m=\inf\operatorname{spec}(H|_{\Omega^\perp})$ and let $\Gamma$ be the lower edge seen by the centered energy density at a spatial point. Every conclusion about **all** states uses the additional [total translation charge and analytic completion argument](prior-art.md), including locality, the forward cone, word density and the local charge identity (W). Specifically we use

$$
m\le \Gamma\le \Gamma_f\le 2m. \tag{1}
$$

Here $\Gamma_f$ is for a nonzero compactly smeared density satisfying those hypotheses. Smearing multiplies its positive momentum measure by $|\widehat f|^2$ and can only raise the infimum. The point correlation integrates all spatial momenta. The last inequality is the conditional paper result from that note. Without it the estimates below concern the detector alone.

## 2. A quantum direction that preserves one reading

For a unit physical $h\perp\Omega$ in the form domain use the genuine pure states
$\psi(s)=\cos s\,\Omega+\sin s\,h$. Their energy is $\sin^2s\,\langle h,Hh\rangle$. Thus the least possible half-curvature of energy at the vacuum is $m$, with an infimum over directions. This formulation respects positivity even at the boundary of the state space.

For $t>0$ define the centered vectors and their Gram entries by

$$
v_t=e^{-tH/2}T^E_{44}(0)\Omega,\qquad
w_t=e^{-tH/2}\Theta(0)\Omega,\qquad \Theta=\sum_a T^E_{aa},
$$
$$
D=\|v_t\|^2>0,\quad C=\operatorname{Re}\langle w_t,v_t\rangle,\quad X=\|w_t\|^2.
$$

In these conventions $T^E_{44}$ continues to minus the Minkowski energy density. Work on the realification of $\Omega^\perp$. The first reading is $\ell_t h=\operatorname{Re}\langle v_t,h\rangle$. It is half the first variation of an expectation of a Hermitian observable mapping the vacuum to $v_t$, for example $|v_t\rangle\langle\Omega|+|\Omega\rangle\langle v_t|$. The second reading uses $w_t$. These auxiliary finite-rank observables simply represent the two differentials.

Apply our right inverse and kernel projection literally,

$$
R_t u=u\,v_t/D,\qquad P_t=I-R_t\ell_t,\qquad
\ell_t R_t=1,\quad \operatorname{im}P_t=\ker\ell_t .
$$

Prescribing one unit costs $D^{-1/2}$ in tangent norm. Define

$$
A=-C/D,\qquad
\mathcal Q=\frac{\|P_tw_t\|^2}{D}
 =\frac{DX-C^2}{D^2}
 =\frac1D\sup_{\|h\|\le1,\ \ell_t h=0}
             (\operatorname{Re}\langle w_t,h\rangle)^2. \tag{2}
$$

$A$ measures the trace response along the energy reading. $\mathcal Q$ measures the largest squared trace response that can hide from it, in the same normalization. The supremum over physical directions is exact by orthogonal projection.

### The cost of changing direction

Normalize $y_t=v_t/\sqrt D$ and write $M=-D'/D$. Differentiation gives

$$
M=\langle y_t,Hy_t\rangle,\qquad
y_t'=-\tfrac12 P_tHy_t,\qquad
-M'=\operatorname{Var}_{y_t}H=4\|y_t'\|^2.
$$

Indeed $D(t)=\int e^{-tE}d\rho(E)$ for a positive measure. Under the normalized tilt $e^{-tE}d\rho/D$, the first two moments tend to $\Gamma,\Gamma^2$. To see this, compare the tail above $\Gamma+\epsilon$ to the nonzero mass below $\Gamma+\epsilon/2$, reserving a fixed amount of time for integrability. This works at a continuous edge and at zero. Therefore

$$
\boxed{\displaystyle
\Gamma=M(T)-4\int_T^\infty\|P_t y_t'\|^2\,dt.} \tag{3}
$$

The velocity already lies in the invisible subspace. Equation (3) says exactly how far a field configuration can lower its energy by changing the *direction* of its normalized response. Replacing it by a fixed one-dimensional ansatz would discard the entire integral.

## 3. Conservation gives an evolution equation for the trace

Put $G_{ab,cd}(x)=\langle T^E_{ab}(x)T^E_{cd}(0)\rangle_c$, evaluate at $x=t e_4$ and sum repeated indices. Then $D=G_{44,44}$, $C=G_{aa,44}$, $X=G_{aa,bb}$. Define

$$
J=-\sum_{i=1}^3 G_{i4,i4}\ge0,\quad B=2J/D,\qquad
K=X+2\sum_{a,b}G_{ab,ab},\qquad \dot f=t f'.
$$

The sign of $J$ comes from one time index under reflection. $K$ uses ordinary Euclidean contraction, retaining the signed mixed entries.

Fully symmetrize $S_{abcd}=G_{(abcd)}$. Away from zero, conservation in both insertions makes it divergence-free in every index. By rotations, with $r=|x|$,

$$
S_{abcd}x_bx_cx_d=x_a r^2D(r),\qquad
S_{aa cd}x_d=x_c S_{aa44}(r e_4),\qquad
G_{aa,cd}x_d=x_c C(r).
$$

Take the divergence of each equation in its free index, evaluating on the time axis. This gives

$$
\begin{aligned}
(\mathcal D+6)D &=3 S_{aa44}=C+2D-2J,\\
(\mathcal D+4)(\mathcal D+6)D &=3 S_{aabb}=K,\\
(\mathcal D+4)C &=X .
\end{aligned} \tag{4}
$$

Here $(\mathcal D+b)f$ means $tf'+bf$. Substitute $C=-AD$ and $X/D=A^2+\mathcal Q$. The result is

$$
\boxed{Y:=tM=4+A+B,\qquad \dot A=AB-\mathcal Q.} \tag{5}
$$

This is the feedback equation. At fixed $A$, the momentum response $B$ favors growth. The projected trace fluctuation $\mathcal Q$ subtracts from it. Positivity supplies $\mathcal Q\ge0$, while sustaining growth requires an **upper** bound.

For the total response set $x=Y-6$ and $V=t^2\operatorname{Var}_{y_t}H$. Expanding (4) gives

$$
\frac KD=t^2\frac{D''}{D}+11t\frac{D'}D+24
       =x(x+1)+V-6,\qquad \dot x=x+6-V .
$$

Hence $\lim_{t\to\infty}K/(t^2D)=\Gamma^2$. This identity includes shear even if the lightest visible states have zero trace.

## 4. What part of the freedom is forced by relativity?

Use the [stress spectral decomposition](https://arxiv.org/abs/2012.08538). On a timelike shell of invariant mass $\mu$ the rest stress is spatial by conservation. Split it into the scalar and traceless spin-two parts. Normalize the two positive measures $d\nu_i(\mu)$ by the rest longitudinal squared amplitude $\|T_{33}\|^2$ in each part divided by $\mu^4$, absorbing common measure constants. Allow a massless term proportional to $p_a p_b p_c p_d$ as an atom at zero in $d\nu=d\nu_0+d\nu_2$ with no trace. These spectral forms are hypotheses here.

Write $E=(|\mathbf p|^2+\mu^2)^{1/2}$ and $I_j=\int |\mathbf p|^j e^{-tE}\,d^3p/(2E)$. Boost along the third axis. The energy amplitude has factor $|\mathbf p|^2/\mu^2$ times $T_{33}$ and the scalar trace is $3T_{33}$. For the invariant contraction use the spherical average
$15\,\operatorname{Av}_{n}\|n_i n_j T_{ij}\|^2
=\|\operatorname{tr}T\|^2+2\sum_{ij}\|T_{ij}\|^2$.
Thus

$$
D=\int I_4 d\nu,\quad -C=3\int \mu^2 I_2 d\nu_0,\quad
X=9\int\mu^4 I_0 d\nu_0,\quad K=15\int\mu^4 I_0 d\nu. \tag{6}
$$

The following change of variables makes all four readings moments of one probability law. Insert

$$
\frac{e^{-tE}}{2E}=\frac1{2\sqrt\pi}\int_0^\infty
\lambda^{-1/2}e^{-\lambda E^2-t^2/(4\lambda)}d\lambda.
$$

The three-dimensional Gaussian averages of $|\mathbf p|^2,|\mathbf p|^4$ are $3/(2\lambda),15/(4\lambda^2)$. Normalize the integrand of $D$ after momentum integration,

$$
d\pi_t(\lambda,\mu,i)\ \propto\
\lambda^{-4}e^{-\lambda\mu^2-t^2/(4\lambda)}d\lambda\,d\nu_i(\mu),
\qquad U=2\lambda\mu^2,\quad U_0=U\mathbf1_{i=0}.
$$

With expectations under $\pi_t$, rescale $\lambda=t^2 s$ in $D$ to obtain $Y=6+\mathbb E U$. The other ratios follow directly from (6),

$$
x=\mathbb E U,\qquad A=\tfrac35\mathbb E U_0,\qquad
X/D=\tfrac35\mathbb E U_0^2,\qquad K/D=\mathbb E U^2.
$$

In particular

$$
\boxed{\displaystyle
0\le\tfrac53 A\le x,\qquad
\mathcal Q=\tfrac23 A^2+\tfrac35\operatorname{Var}(U_0),\qquad
V-6=\operatorname{Var}(U)-x .} \tag{7}
$$

A large part of the apparently invisible trace response is unavoidable even on one massive shell. Attempting to bound $\mathcal Q$ by a constant would exclude the behavior we want. Instead use the cancellation in (5),

$$
L=\mathcal Q-A(B-1)
 =\tfrac35\big[\operatorname{Cov}(U_0,U)-\mathbb E U_0\big],
\qquad
\boxed{\displaystyle (A/t)'=-L/t^2,\quad (x/t)'=-(V-6)/t^2.} \tag{8}
$$

Since $x/t\to\Gamma$, (1) gives $m\ge\frac56\limsup A/t$. Also $K\ge5X/3$ gives $m\ge\frac12\sqrt{\frac53\limsup X/(t^2D)}$. Both are one-sided trace tests. Neither requires scalar dominance.

## 5. A sufficient rigidity estimate

Fix constants $a_*>c\ge0$. Suppose at a physical time $T>0$ the trace reaches $A(T)\ge a_*$. Ask for the following inequality only on the part of the evolution where $t\ge T$ and $A(t)\ge a_*$,

$$
\boxed{DX-C^2+C(2J-D)\le cD^2.} \tag{9}
$$

Every entry is a separated stress measurement. This is $L\le c$. Equation (8) yields $\dot A\ge A-c>0$ there, so $A$ cannot fall back through $a_*$. Integrating gives $A(t)\ge c+(t/T)(A(T)-c)$ for all later times. Consequently

$$
\boxed{\displaystyle \Gamma\ge \frac{5[A(T)-c]}{3T},\qquad
m\ge \frac{5[A(T)-c]}{6T}.} \tag{10}
$$

The same proof with $x$ and $V-6$ gives $m\ge[x(T)-c]/(2T)$ if $x(T)\ge a_*$ and $K/D-x(x+1)\le c$ while $x\ge a_*$. This version includes both spin channels.

These sufficient conditions are stronger than positivity and need independent dynamical estimates. Even a gapped spectrum can switch between two widely separated masses at a late time, violating a proposed bound starting too early. The [companion calculations](quantum-tests.md) give an alternative involving only a shape bound on the low-energy density, a version using overlaps at discrete times, and a reason finite readings can be exactly misleading.

### Remove the freedom within each mass shell

There is a sharper geometric way to isolate what needs control. Let $q_t(d\mu)=I_4(t,\mu)d\nu(\mu)/D(t)$, the probability of invariant mass in $y_t$. Let $\mathsf P_{\mu,t}$ project onto the closed space of vectors $f(\sqrt{H^2-\mathbf P^2})y_t$ with square-integrable $f$ of **zero** $q_t$ mean, using spatial momentum $\mathbf P$. This space lies in $\ker\ell_t$.

For a fixed mass put $x_\mu=-t\partial_t\log I_4(t,\mu)-6$. Then $x=\mathbb E_{q_t} x_\mu$. Conditional expectation of the energy at fixed mass equals $(6+x_\mu)/t$. Projection of $t y_t'$ therefore gives

$$
4\|\mathsf P_{\mu,t}\, t y_t'\|^2
=\operatorname{Var}_{q_t}(x_\mu)
=\int \left|\partial_{\log t}\log\frac{dq_t}{d\nu}\right|^2dq_t. \tag{11}
$$

The last expression is the Fisher information of the changing mass distribution in logarithmic time. The law of total variance gives

$$
V-6=\operatorname{Var}_{q_t}(x_\mu)
       -\mathbb E_{q_t}(\dot x_\mu-x_\mu).
$$

On one mass shell $x_\mu=z K_2(z)/K_3(z)$ with $z=\mu t$ and modified Bessel functions $K_j$. The ratio increases with $z$ by the [one-shell calculation](quantum-tests.md). Thus $\dot x_\mu-x_\mu\ge0$, also at zero by continuity.

**Consequence.** It suffices to bound the squared speed in (11) by $c<x(T)$ from time $T$ onward. More generally, dropping the nonnegative one-shell term and integrating (8) gives

$$
\boxed{\displaystyle
2m\ \ge\ \Gamma\ \ge\
\frac{x(T)}T-4\int_T^\infty\|\mathsf P_{\mu,t} y_t'\|^2\,dt.} \tag{12}
$$

The argument discards all the motion that only redistributes momenta within the same invariant mass. It retains the possibility of shifting weight into lighter states. That is the part of quantum flexibility that could defeat the mechanism. In (12) one may replace $x(T)$ by $5A(T)/3$ to obtain a weaker bound using only the trace for the initial measurement.

## 6. What pure Yang–Mills supplies at short distance

Here we use perturbation theory, separately from the implications above. With canonical field strength $F$ and action density $F^2/4$, the flat-space trace anomaly is proportional to $\beta(g)[F^2]_R/(2g)$ up to the overall stress sign and terms immaterial at separated gauge-invariant insertions. The [renormalized Yang–Mills stress construction](https://arxiv.org/abs/1304.0533) uses a convention with the coupling outside the action. We need the squared coefficient. Centering removes any multiple of the identity.

At leading order take $d_G$ free gauge colors. On the Euclidean time axis the six field-strength components per color have diagonal contractions of magnitudes $h=1/(\pi^2t^4)$, with opposite signs for electric and magnetic components. This follows by differentiating $\delta_{ab}/(4\pi^2|x|^2)$ twice. In $T_{44}$ each square has coefficient $\pm1/2$ and in $F^2$ each has coefficient $2$. Wick contraction gives

$$
D\sim 3d_G h^2,\qquad
\langle F^2(t)F^2(0)\rangle_c\sim48 d_G h^2,\qquad
X/D\sim4(\beta(g)/g)^2,\quad g=g(1/t).
$$

Integrating $(t^4 C)'=t^3 X$ up to any fixed positive time gives $C\sim-X/4$ at short distances since the coupling runs logarithmically and $X$ scales as $t^{-8}$ times that slow factor. For $\beta=-b_0 g^3+O(g^5)$, differentiating the regular renormalization group expansion term by term gives the perturbative prediction

$$
A\sim b_0^2 g^4,\qquad \dot A/A\sim 4b_0 g^2,\qquad
L/A=1-\dot A/A\longrightarrow 1 .
$$

So the anomaly starts a positive response and initially makes it grow. The growth is far too slow in this regime to infer $A\propto t$. At a very early $T$, $L$ itself grows past a fixed $c<A(T)$ as the coupling increases. Starting (9) in the ultraviolet is therefore a poor strategy. The interesting question is what happens through the crossover.

## 7. What would count as a derivation of the mechanism?

The classical calculation required a compensating stress. In the quantum theory a change of scale produces a trace response, and (5) measures how much of that response remains correlated with the energy deformation. Equation (12) identifies a more specific obstruction than a generic count of invisible directions. A very small overlap with light states can become decisive at late Euclidean time.

A useful target for the quantum rigidity framework is a bound on the changing **relative weights of invariant masses**, for the particular total stress source, uniform in physical units. A fixed finite-rank reconstruction or a bound on the number of unmeasured directions alone cannot give it. The [matched examples in §7](quantum-tests.md) exhibit different detector edges despite agreement on any prescribed finite list of readings and the leading short-distance anomaly. A second route is to construct [bounded corrections for a prescribed sequence from this one stress source](quantum-threshold.md).

The calculation supplies neither a continuum Yang–Mills construction nor a proof of (9) or the bound in (12) for its dynamics. It also leaves open whether the observed state geometry has a literal spacetime realization. The [four-dimensional existence and mass gap problem](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6) requires a nontrivial theory for each compact simple group and a strictly positive physical gap.
