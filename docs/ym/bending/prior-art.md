# What does one stress measurement tell us?

**Literature check, 16 December 2026** · [Research map](results.md) · [Existing Lean argument](orderings.md) · [Original continuum argument](../recovery/ward.md)

We found no explicit earlier statement of the exact one-density inequality in the sources below. We did find a short deduction from a 1961 theorem. We should describe the factor of two as a corollary of classical analytic completion and a local translation identity. A claim of priority for the inequality would be premature. The deduction and the observation about trial vectors below are paper arguments.

## The statement to compare

Work in one nontrivial vacuum representation in four spacetime dimensions. Write $H$ for energy, $\Omega$ for the unique vacuum, and $P$ for spatial momentum. Take a centered, Hermitian, compactly smeared density $A$ for **total** time translations. Define

$$
m=\inf(\operatorname{spec}H\cap(0,\infty)),\qquad
\Gamma=\inf\operatorname{supp}\langle A\Omega,E_H(dE)A\Omega\rangle .
$$

Assume a nonzero signal, positive Hilbert metric, the forward spectral cone, local commutativity, and the usual tempered Wightman word distributions with compact smearing. Allow Schwartz averaging of word translates. Assume the local word vectors $B\Omega$ are dense and that for all such words

$$
\int d^3x\,[A(t,x),B]\Omega=HB\Omega . \tag{W}
$$

The equality is distributional in time, with the convention $U(t,x)=\exp(iHt-iP\cdot x)$. A fixed nonzero normalization works as well. This assumption matters. A density translating just the massive half of a product theory can miss a massless spectator completely.

The spectral theorem gives $m\le\Gamma$. The interesting direction is $\Gamma\le 2m$, including when $m=0$ or the edge is continuous. In [our formal result](../../../ym/lean/ym_mass_gap/bending/bridge.lean#L22), $m\le\Gamma$ is an input. Passing from the geometric measurement $\partial_1T_{11}$ to $T_{00}$ also needs the [boost and spectral support assumptions](normal.md). A field threshold defined using all tests need not survive an arbitrary fixed smearing. Check the actual test.

## A short proof using analytic completion

The relevant result is [Bros, Messiah and Stora (1961), Theorem IV and §IV](https://doi.org/10.1063/1.1703750), following [Dyson (1958)](https://doi.org/10.1103/PhysRev.110.1460). A useful modern statement is [Armbrüster, Theorems 4.7 and 4.11](https://arxiv.org/pdf/2309.06346#page=7). We use the theorem for analytic functions of one momentum four-vector. It accommodates compact smearing because the causal cones can be translated before taking Fourier–Laplace transforms.

**Choose a packet.** Suppose $2m<\Gamma$. Pick a joint spectral point with $0<E_*<\Gamma/2$ and spatial momentum $p_*$. Take a nonnegative smooth compact joint cutoff $h$ positive at that point, supported in $0<E<E_*+\epsilon$ and $|p-p_*|<\epsilon$, with $\alpha=E_*+2\epsilon<\Gamma/2$. By density we can take $B$ such that

$$
\psi=h(H,P)B\Omega,\qquad c=\langle\psi,HB\Omega\rangle>0 .
$$

**Locate the two orderings.** Use the reconstruction convention $e^{i\omega t-ik\cdot x}$, with the inner product linear in the second slot. In $C=F-G$ we have

$$
\begin{aligned}
F(t,x)&=\langle\psi,A(t,x)B\Omega\rangle,
&\operatorname{supp}\widehat F&\subset\{\omega\le\alpha-|k-p_*|\},\\
G(t,x)&=\langle\psi,B A(t,x)\Omega\rangle,
&\operatorname{supp}\widehat G&\subset\{\omega\ge\Gamma\}.
\end{aligned}
$$

For $F$, subtract the intermediate four-momentum from the packet four-momentum. The intermediate energy is at least $|p-k|$. The compact packet cutoff makes this subtraction proper on compact transfer sets in the smeared word distribution. For $G$, the translated vector is just $U(t,x)A\Omega$.

By locality $C$ vanishes for $|x|>|t|+r$ with fixed $r$. Split it by a smooth time switch into the difference of retarded and advanced parts supported in translates of opposite closed cones. Their Fourier–Laplace transforms are holomorphic in opposite tubes. Their boundary values agree in

$$
R=\{(\omega,k):\alpha-|k-p_*|<\omega<\Gamma\}.
$$

Edge-of-the-wedge glues them there. Both bounding graphs are 1-Lipschitz. The analytic completion theorem extends agreement to real points lying strictly between the sheets of every hyperboloid containing $R$ between its sheets, provided we are in the interior of that common region.

**The factor two.** For any such hyperboloid write the sheets as

$$
h_\pm(k)=u\pm\sqrt{\lambda^2+|k-v|^2}.
$$

The family is nonempty, for example $u=0$, $v=p_*$, $\lambda=\Gamma$. Since $h_-(k)\le\alpha-|k-p_*|$, sending $k=v+Re$ to infinity in the direction of $v-p_*$ gives $u\le\alpha-|v-p_*|\le\alpha$ (any unit direction if the centers coincide). At $k=v$, the upper sheet gives $u+\lambda\ge\Gamma$. Consequently

$$
 h_-(k)\le u-\lambda\le 2\alpha-\Gamma,\qquad
 h_+(k)\ge\Gamma .
$$

Thus $\widehat C$ vanishes throughout the open strip $2\alpha-\Gamma<\omega<\Gamma$ at **every** $k$. It contains zero. Pair in time with a Schwartz function of integral one whose frequency support is in a small symmetric subinterval around zero. The result vanishes as a spatial distribution. Its spatial integral is $c>0$ by (W), a contradiction. The time pairing and spatial integral commute because of the finite propagation region and polynomial growth after smearing. This proves $\Gamma\le2m$.

![A hyperbola through zero transfer meets the original region on both branches.](../fig/ward-hyperbola.svg)

For $p_*=0$ there is an even shorter picture. Pick $\alpha<b<\Gamma/2$. On one momentum line, the hyperbola $\omega=b\pm\sqrt{b^2+k^2}$ meets $R$ near the upper vertex and on both distant tails of its lower branch. In the lifted coordinates of Theorem IV it lies in the plane $Q^2=2b\omega$ with transverse momenta zero. The theorem fills the lower arc between those tails, including a neighborhood of the origin. The drawing uses $\alpha=1$, $b=1.55$, $\Gamma=3.7$ in arbitrary units.

Only the final contradiction used the charge. The enlarged strip applies to any local insertion with the stated vacuum support and any such external packet. The strip argument does not require an isolated particle, crossing, scattering completeness or a Lorentz boost to rest.

The factor is sharp. In the full free real scalar field theory of mass $m>0$ the elementary field creates one particle. The normal-ordered quadratic energy density creates a pair from the vacuum. Its coefficient can vanish at precisely zero total spatial momentum while still having spectral weight arbitrarily near $2m$. See the [explicit check](../recovery/ward.md#5-checks-and-limits-of-the-claim).

## Why this changes the novelty assessment

| Source | What overlaps | What the comparison leaves open |
|---|---|---|
| [Bros, Messiah and Stora, 1961](https://doi.org/10.1063/1.1703750) | The analytic theorem yields the enlarged strip above. | We did not find the stress threshold stated there. |
| [Bros, Buchholz and Glaser, 1975, Lemma 1](https://cds.cern.ch/record/980056/files/CM-P00061592.pdf#page=4) | They use analyticity of three-point functions to constrain the spatial integral of a local commutator. | Their target is polynomial time dependence of charges. Their argument explicitly sets the mass thresholds aside. |
| [Fredenhagen, 1985](https://doi.org/10.1007/BF01213409) | The slit-plane cluster estimate underlies our [one-variable proof](../recovery/ward.md). | The estimate alone supplies no translation charge. |
| [Karateev, §6, equations (6.11), (6.16) and Appendix G](https://arxiv.org/pdf/2012.08538#page=32) | For a stable lightest scalar, translation normalization, crossing and adequate form-factor analyticity give the familiar two-particle route. If a nonzero form factor has support arbitrarily near $s=4m^2$, positivity gives a stress threshold at most $2m$. | This reasoning requires particle and analyticity inputs. The continuum edge and $m=0$ need separate treatment. |
| [Meyer, 2008](https://arxiv.org/abs/0808.3151) | Vacuum-to-glueball matrix elements of the stress tensor are established lattice observables. | Measuring specific overlaps does not exclude unseen lower states. |
| [Xu, 13 December 2026, §6](https://arxiv.org/pdf/2612.20720#page=8) | A stress derivative recovers translations in a conditional supersymmetric model. The iteration leads to $P_{\le e/2}D_I P_{\le e/2}=0$ in (6.6). | The two-sided estimate controls all low-to-low matrix elements. Our starting point concerns one vacuum vector. Xu's $e$ is a small scale chosen for an iteration, not the measured stress threshold. The chiral-ring input is specific to supersymmetry. |

### OpenAI releases checked

We searched the [public gauge-theory index](https://github.com/yang-mills-group/submissions), the [OpenAI mathematics catalogue](https://github.com/openai/math/blob/main/CONTENTS.md), the [October assessment checks](https://github.com/yang-mills-group/YM/blob/main/submissions/openai-20261028/docs/checks.md) and the [November theorem description](https://github.com/yang-mills-group/OpenAI-YM-20261104). We screened text across the [October Lean tree](https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e75cf8d4cd558955a5c7638fba2d68f464) (9,477 files) and the [November Lean tree](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317) (37,657 files). Counts include shared material. Each scanned file matched its Git blob identifier. Searches included spectral edge, threshold, low energy, stress, mass gap, Ward, commutator and combinations with factor two. Opaque identifiers, equivalent formulations and work outside the public releases can escape this check. We did not rebuild the releases or classify all declarations semantically.

The [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/main/continuum-yang-mills-theory.pdf) contains related estimates. See the shell identity (3.9), low-energy stress estimates in Lemma 38.1 and the argument for vacuum uniqueness in §46.4. Equation (46.4) bounds positive spectral weight of a fixed compact word by $C_A u^2$ below small energy $u$. This permits a continuum starting at zero. For example, the scalar measure $2E\,dE$ on $(0,1)$ saturates that power and has zero edge. This example tests the inequality in isolation. It is not a proposed field theory. The existence of a normalized Euclidean stress tensor is useful input. Check [the real-time charge step](../recovery/flux.md) for the same fields and phase before applying (W).

### What is distinctive in our work?

The [normal displacement](../../../ym/lean/ym_mass_gap/bending/helix.lean) and [constraint operator](../../../ym/lean/ym_mass_gap/bending/correction.lean) use our earlier geometric library directly. We can prescribe one component, identify its lost directions, recover the energy threshold through [four boosts](../../../ym/lean/ym_mass_gap/bending/boost.lean), then calibrate a [transverse measurement](returns.md#four-corners). Neither the general Gromov conjectures nor eleven-dimensional gravity enters the analytic completion theorem.

The [finite rational barrier](../../../ym/lean/ym_mass_gap/bending/barrier.lean) and [two-axis estimate](../../../ym/lean/ym_mass_gap/bending/two_axes.lean) give a separate one-complex-variable route to the conditional inequality. We found no matching implementation in the two releases. The most defensible description is a particular proof and combination of measurements. We have no priority conclusion for any of the individual techniques. The existing Lean proof assumes the [ordering data](orderings.md). The shorter argument here has not been formalized.

## A consequence for the next experiment

There is a trap in the [restricted current test](returns.md#one-averaged-current). In its natural continuum realization **a fixed finite-dimensional space of trial vectors fails at late time whenever the observed edge has no atom**, even if the theory is massive.

Take $H\ge0$, a fixed nonzero vector $v$ orthogonal to the vacuum and $D(t)=\langle v,e^{-tH}v\rangle$. Write $y_t=e^{-tH/2}v/\sqrt{D(t)}$. If the spectral measure of $v$ has no atom at its edge $\Gamma$, then $y_t$ converges weakly to zero. For each $\delta>0$ the squared norm above $\Gamma+\delta$ decays exponentially relative to the weight below $\Gamma+\delta/2$. Against any fixed test vector, the remaining interval $(\Gamma,\Gamma+\delta]$ gives arbitrarily small pairing as $\delta\downarrow0$. This proves the claim without any assumed rate of approach to the edge.

For clarity fix $L>0$, $a=L/n$, $T=e^{-aH}$ and

$$
G_{a,t}=\sum_{i=0}^{n-1}(I-T)^{1/2}T^i e^{-tH/2}v,\qquad
F_L(E)=\frac{1-e^{-LE}}{\sqrt E},\quad F_L(0)=0 .
$$

At fixed $t$, $\sqrt a\,G_{a,t}/\sqrt{D(t)}\to F_L(H)y_t$ in norm. Sum the geometric series and use dominated convergence. The multiplier $\sqrt a(1-e^{-LE})/\sqrt{1-e^{-aE}}$ is at most $\sqrt L$ since $1-x^n\le\min(1,n(1-x))$ for $0\le x\le1$. For a fixed finite-rank orthogonal projector $P$ the best score is therefore

$$
\lim_{n\to\infty}
\frac{D(t)\|PG_{a,t}\|^2}{a n^2 D(t+L)^2}
=\frac{\|P F_L(H)y_t\|^2}{L^2[D(t+L)/D(t)]^2}
\ \longrightarrow\ 0\quad(t\to\infty).
$$

The denominator tends to $L^2e^{-2L\Gamma}>0$. The numerator vanishes by compactness. The same obstruction applies to any norm-precompact set of unit trial vectors. It says nothing about a sequence of cutoff spaces without a common limiting realization.

In infinite volume with strongly continuous boosts there is a simple reason to expect no positive **energy** atom. If a unit vector were supported at $H=E>0$, its overlap with its boost by rapidity $\eta\ne0$ could come only from the intersection of two energy hyperplanes. On the original shell this fixes $P_1=\pm E\tanh(\eta/2)$, with the sign set by convention. Along distinct positive rapidities tending to zero those slices are disjoint, so the projections of the original vector onto them tend to zero in norm. Strong continuity forces the overlap to tend to one. This contradiction allows an isolated invariant **mass** shell, since wave packets on it still have a range of energies.

### An exact test for moving spaces

Write $S_t(P_t)$ for the continuum score above with any orthogonal projector $P_t$ chosen at time $t$. Edge concentration and bounded continuity give $\|(F_L(H)-F_L(\Gamma))y_t\|\to0$. Every projector has norm at most one, so the error below is uniform over the choice of space.

$$
\boxed{\displaystyle
S_t(P_t)=\frac{(e^{L\Gamma}-1)^2}{L^2\Gamma}\,\|P_t y_t\|^2+o(1)}
$$

The coefficient has continuous value zero at $\Gamma=0$. Even perfect capture of the moving vector is insufficient by itself. A proof must bound the **score** from the dynamics. The formula diagnoses which part may be failing.

As a check, let $H$ multiply by $E$ on $L^2([g,\infty),dE)$, $v(E)=e^{-(E-g)/2}$ and $L=1$. Then $D(t)=e^{-gt}/(1+t)$. Taking $P_t$ onto $y_t$ gives limiting score $(e^g-1)^2/g$ for $g>0$. Taking $P$ onto $v$ gives $4(e^g-1)^2/(gt)+o(1/t)$ by substitution $z=(1+t/2)(E-g)$ in the overlap integral. Direct quadrature at $g=1$, $t=10^4$ gives $2.95313$ and $0.00118092$ respectively. The score is a cost ratio and may exceed one. The moving choice here is a control with full spectral knowledge.

### What survives

Fix an explicit family of gauge-invariant local operators before doing the fit. Let the physical test vectors move with time, for example by cooling those operators by $t/2$ and using transverse profiles of radius $\sqrt{bt}$. Require a bound on the cost in the actual Wilson measure after removing gauge and affine obstructions. Compare first to massive and massless controls. A constant positive lower bound on the **normalized restricted score** at unbounded physical times, after the correct limits for one renormalized label, would activate [the current estimate](../../../ym/lean/ym_mass_gap/bending/current.lean). A fixed list of operator formulas can generate a moving space of vectors. The obstruction only rules out a fixed or precompact choice of vectors.

The dynamics still have to explain why that bound should hold for pure Yang–Mills. A useful negative control is the free massless scalar. It has a local translation density and the same boost algebra. A positive estimate that survives unchanged in that control cannot be correct.
