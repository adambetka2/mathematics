# An invariant mass reading from two temporal plaquette rotations

20 December 2026 · [Direct approach](../rigidity/gtg-direct.md) · [Direct action estimates](../rigidity/gtg-wilson-interaction.md) · [Tensor calculation](stress-invariant.md) · [Stress implication](../status.md) · [Lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_temporal_plaquettes.lean) · [Controls](../../../ym/experiments/gtg_temporal_plaquettes.py)

**Result on paper.** Use the actual stress lift on the positive half of the Wilson torus. Advance it by rotating spatial links with the temporal plaquettes at those links. Do this twice, and project the three readings onto the two reflection slices. One signed combination of the three resulting scalar products cancels every null stress shell, including a possible pole. On each positive mass shell it integrates a positive multiple of the fourth power of the invariant mass. It is strictly positive in the ordered limit at every fixed separation by the published trace test.

The mass question is whether the normalized signal stays bounded away from zero at arbitrarily late separations. Below we derive its limit, a positive lower bound at fixed times, a recurring polynomial lower estimate and explicit gapless controls. Uniform positivity remains open.

## 1. The finite measurement

Use $H=D_N$ links per physical unit and a period $2T$ in links, on the pinned realizing refinement. Fix $t>0$. Place the **undifferenced** energy insertion $O$ at spatial zero and height tending to $t/2$ in the positive half. Use the same lift and adjoint as in [the stress test](../../../ym/lean/wightman/shift_stress.lean#L153). At fixed $t$ all the stencils below eventually fit with a strictly positive physical margin. At the end we recover the edge of the unit spatial difference.

Let $U_i(x)$ be a link in direction $i$ and use index $0$ for time. On every link define
$$
 E_{0i}(x)=U_0(x)U_i(x+\hat0)U_0(x+\hat i)^{-1}U_i(x)^{-1},\qquad
 (\mathcal R U)_i(x)=E_{0i}(x)U_i(x).
$$
Temporal links stay fixed. All the plaquettes use the field before the step. The new field is precisely the forward translate in gauge $g(x)=U_0(x)$. Thus $O(\mathcal R U)$ is the insertion one link later. Recompute the plaquettes at the second step. In evaluating these marks one needs the rotations only on their finite stencils. The [group identity and the repository's four-dimensional version](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_temporal_plaquettes.lean#L68) use no equations of motion. In the latter the time direction is numbered 3.

We can take the mark gauge invariant here. If needed, average the raw lift over the gauge transformations on the vertices of its support. None touches the two pin slices, so the conditional expectation is unchanged by invariance of the Wilson action and Haar measure. This works at each of the shifted positions by [translation covariance of the raw lifts](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/LatticeFields.lean#L50-L66). No choice of a particular formula for the renormalized energy is required.

Pin all spatial links at times $0,T$ and use the actual probability law of those pins. Denote real parts of complex inner products by brackets. Set
$$
 F_i=\mathbb E[O(\mathcal R^i U)\mid X_0,X_T],\quad i=0,1,2,\qquad
 W=H(F_0-F_1),\qquad Z=H^2(F_0-2F_1+F_2).
$$
The three numbers for this measurement are
$$
 L_N=[F_0,W],\qquad U_N=\|W\|^2,\qquad V_N=[W,Z].
$$
The subscript $N$ here also includes the period choice. Define, whenever $L_N>0$,
$$
 \boxed{\quad Q_N(t)=\frac{t^2 V_N-13tU_N+35L_N}{t^2 L_N} .\quad}     \tag{1}
$$
This has dimensions of mass squared. The sign of its numerator on an arbitrary coarse torus is unrestricted. A constant added to the insertion drops out by translation invariance.

No conditional sampling is needed to specify (1). If $p_j$ is the real reflected correlation with the positive insertion advanced by $j$ links, then $[F_i,F_j]=p_{i+j}$ by conditional independence, reflection and translation. The [Gram calculation](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_temporal_plaquettes.lean#L201) is
$$
 \begin{split}
 L_N&=H(p_0-p_1),\\
 U_N&=H^2(p_0-2p_1+p_2),\\
 V_N&=H^3(p_0-3p_1+3p_2-p_3).
 \end{split}                                                         \tag{2}
$$
In a numerical experiment these subtractions are ill-conditioned for large $H$. Equations (1) and (2) are identities of exact expectations.

## 2. Why microscopic differences converge on the selected run

Write $P(t)$ for the connected continuum time-axis energy reading in [section 6 of the tensor calculation](stress-invariant.md#6-the-high-energy-normalization-and-the-two-coefficients), subtracting the vacuum within each phase before averaging. We claim in the ordered limit, fine mesh and then large period,
$$
       (L_N,U_N,V_N)\longrightarrow(L,U,V)=(-P',P'',-P''')(t).         \tag{3}
$$
The [fixed-position theorem](../../../ym/lean/wightman/shift_hierarchy.lean#L95) by itself would not justify multiplying an error by $H^3$. Positivity of the transfer supplies the extra estimate.

Use the [finite transfer expansion](stress-odd-finite.md#tiling-and-two-eigenvalues) for a single orientation. Throughout a smaller interior interval $|j|/H<c<t/2$, the reflected moments have the form $p_j=\sum w q^j$ with $w\ge0$, $q>0$. Indeed on the two sides of the marked slab the unmarked powers of the positive symmetric transfer give squared matrix entries at the original placement. An extra link multiplies by a ratio of eigenvalues. Terms with zero eigenvalue vanish throughout the smaller interval by the margins. Both growing and decreasing ratios are allowed. The sums are absolutely convergent at each indicated placement.

Fix $k=1,2,3$ and an integer step $s>0$. For a single mode let $a=(H/s)(1-q^s)$. The following [finite comparison](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_temporal_plaquettes.lean#L156) works at **every** $q>0$,
$$
 \left|(H(1-q))^k-a^k\right|\le
       (s/H) k(1+q^{-sk})(1+a^{2k+2}).                              \tag{4}
$$
The ratio between the coarse and fine differences is the average of $1,q,\ldots,q^{s-1}$. It lies between $1$ and $q^s$. Bound the change of its inverse $k$th power by $k|1-q^s|(1+q^{-sk})$ using the geometric sum. Use $|a|^{k+1}\le1+a^{2k+2}$. The case $q=1$ is immediate.

Sum (4) with the weights $w$. The right side after the factor $(s/H)k$ is the sum of two readings and two even differences of order $2k+2$, at starts $0,-sk$ with step $s$. These all fit for $s/H$ sufficiently small. Take $s/H\to d>0$ by rounding at each fixed $d$. Every term on the right, and the coarse $k$th difference on the left, now uses a **fixed** finite list of separated continuum points. Apply the fixed-position theorem, retaining the uncentered readings. As $d\downarrow0$, the even differences stay bounded by smoothness at positive separation and the coarse $k$th difference tends to $(-1)^k P^{(k)}(t)$. The vacuum constants cancel in the differences. The prefactor on the right tends to zero. This proves (3). The [mixture and two-limit bounds](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_temporal_plaquettes.lean#L216) are checked separately.

For the smoothness assertion one can use the positive energy measure of [the stress calculation](stress-boost-bound.md#positive-spectral-measure-in-each-phase). Polynomial powers of energy times the exponential are bounded by a constant times the exponential at half the height. The latter has a finite average by the separated-point theorem and positivity. This also justifies differentiation after averaging.


## 3. What is generated by the dynamics?

Use the [positive stress shell measures](stress-invariant.md#2-positive-shell-measures) in each phase, denoted by $d\nu(m)$, and average positive integrals before dividing. Write $E=\sqrt{m^2+r^2}$, $r=|p|$, and $I_j(t,m)=\int r^j e^{-tE}\,d^3p/(2E)$. The angular measure can be written as $2\pi r\,dE$. The energy component and the connected Lorentz contraction of [equation (4)](stress-invariant.md#2-positive-shell-measures) give
$$
      P=\int I_4\,d\nu,\qquad K=15\int m^4 I_0\,d\nu .
$$
Here $K$ combines the trace squared and twice the full tensor contraction, with the appropriate metric signs. In particular $K$ includes both spin channels. If $X$ denotes the connected trace reading, then on **positive measures** $K\ge(5/3)X$.

Set $L_m=-I_4'(t,m)$. The moments $L,U,V$ have integrands $E^j r^5 e^{-tE}$, $j=1,2,3$, against $2\pi\,dE\,d\nu$. In particular $L>0$. Integrate by parts once for $tU$ and twice for $t^2 V$. At $E=m$ the functions $E^2r^5,E^3r^5$ and the derivative of the latter vanish, including when $m=0$. Exponential damping eliminates the other endpoints. At each shell the resulting [polynomial identity](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_temporal_plaquettes.lean#L290) is
$$
\begin{aligned}
 &(E^3r^5)''-13(E^2r^5)'+35Er^5\\
 &\quad=(6Er^5+35E^3r^3+15E^5r)-13(2Er^5+5E^3r^3)+35Er^5\\
 &\quad=15Er(E^2-r^2)^2=15Er\,m^4 .
\end{aligned}
$$
The primes in this display are energy derivatives. Consequently
$$
 \boxed{\quad t^2V-13tU+35L=-K'(t)\ge \tfrac53(-X'(t))>0,\qquad
       Q(t):=\lim Q_N(t)=\frac{-K'(t)}{t^2 L(t)} .\quad}              \tag{5}
$$
Strictness uses the nonzero positive trace spectrum proved by the [short-distance trace input and phase bound](stress-invariant.md#5-where-the-non-abelian-wilson-input-enters). In particular $L_N$ and the numerator in (1) are eventually positive for each fixed $t$. If desired replace $-X'$ on the right by $[X(t)-X(t+h)]/h$ at any fixed $h>0$. These two ordinary trace measurements require no vacuum subtraction.

There is also a first-order separation of the two effects. Integrating the derivatives of $r^7$ and $Er^7$ against $e^{-tE}$ gives the [relations](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_temporal_plaquettes.lean#L268)
$$
 \begin{aligned}
   A(t)&=\frac UL-\frac7t=\frac{\int m^2 I_4\,d\nu}{L}
         =\frac{J(t)}{t^2 L}>0,\\
   Q(t)&=\frac{\int m^2 L_m\,d\nu}{L}-\frac6t A(t).
 \end{aligned}                                                         \tag{6}
$$
$J$ is the [signed single-position tensor reading](stress-invariant.md#7-a-local-wilson-reading-for-both-spin-channels), with the same coefficients as there. $A$ here weights the undifferenced energy axis by one power of $E$. The unit-spatial-difference reading uses other weights. The term $7/t$ is present on a purely null stress shell. A positive contribution beyond $7/t$ is thus established for the **predicted** rotation, without using the ordinary variance of the raw rotation. The normalized quantity in (5) eliminates the null shell exactly. A timelike continuum arbitrarily close to zero is still possible.

As a normalization check the short-distance laws $P(t)\sim C t^{-8}$ and $X(t)\sim C t^{-8}/\log^2(1/t)$ from [the same hierarchy](stress-invariant.md#6-the-high-energy-normalization-and-the-two-coefficients) give
$$
 A(t)\sim 2/t,\qquad Q(t)\sim 8/t^2,\qquad
 Q_{\rm scalar}(t)=\frac{-5X'(t)}{3t^2L(t)}
                  \sim\frac5{3t^2\log^2(1/t)} .
$$
Use the monotone derivative squeeze on each positive Laplace transform, taking two secants at fixed relative displacements and then sending the relative displacement to zero. Repeat for subsequent derivatives of alternating sign. The leading total response includes the free short-distance contribution. The trace contribution detects the breaking of scale invariance.


## 4. Positive representation and the late limit

The scale-dependent quantity $R(t)=t^7 L(t)$ has the representation
$$
 R(t)=240\pi\int d\nu(m)\int_0^\infty z^3 e^{-z}e^{-t^2 m^2/(4z)}\,dz.    \tag{7}
$$
Indeed $L_m=2\pi\int r^6 e^{-t\sqrt{m^2+r^2}}dr$. Substitute the Gaussian representation of the exponential with weight $t e^{-t^2/(4s)}/(2\sqrt\pi\,s^{3/2})$, integrate $r^6 e^{-s r^2}$ and set $z=t^2/(4s)$. Thus $R$ decreases to $1440\pi\nu(\{0\})$. Normalize the measure on the right of (7) and denote $\lambda=m^2/(4z)$. Differentiation gives
$$
 A=-R'/R=2t\mathbb E_t\lambda,\qquad
 Q=\frac{R''-R'/t}{R}=4t^2\mathbb E_t\lambda^2,\qquad
 Q-A^2=4t^2\operatorname{Var}_t\lambda .                             \tag{8}
$$
The second equality also follows by differentiating $t^7 L$ directly and using (5). In particular $0<A^2\le Q$. Equations (5) and (8) use a single original-field insertion for the entire left side. These are comparison identities for the actual stress readings. No independence of different rotated links has been used.

Let $g$ be the lower edge of the energy measure for $L$ after phase averaging. It equals the energy edge of the original spatially differenced stress reading. Indeed the factors $E$ and $2(1-\sin r/r)$ are both positive away from $E=0$ and $r=0$ on these shells. The latter sets have zero connected shell measure for this component. Equivalently, on each nonempty energy interval the two positive measures vanish together, first phasewise and then after averaging. There is no assumption of a particle at $g$. We obtain
$$
 \boxed{\quad \lim_{t\to\infty} A(t)=g,\qquad
                 \lim_{t\to\infty} Q(t)=g^2 .\quad}                  \tag{9}
$$
For any fixed reference time $t_0>0$ absorb $E e^{-t_0E}$ in the stress measure. This finite measure has all moments. The ratios $U/L,V/L$ are the first two energy moments after the further tilt $e^{-(t-t_0)E}$. The [concentration lemma](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_temporal_plaquettes.lean#L468) proves convergence to $g,g^2$. For any $g<a<b$ bound the numerator on $E\ge b$ by its reference moment times $e^{-(t-t_0)b}$ and bound the denominator below by the nonzero reference weight of $E<a$ times $e^{-(t-t_0)a}$. Let $b\downarrow g$. Now use (5) and (6).

In consequence, if $Q_N(t)\ge c>0$ on arbitrarily late even physical separations, then arbitrarily large refined periods and then arbitrarily fine meshes, the original differenced reading has energy edge at least $\sqrt c$. Its one-unit ratios are at most $e^{-\sqrt c}$. The [pinned stress implication](../../../ym/lean/wightman/shift_stress.lean#L153) yields a selected mass of at least $\sqrt c/2$, using arbitrary strict slack if required. The argument does not identify a particular finite-cutoff split of bending and vacuum terms for every probe of the separate [GTG bridge](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_convexity_bridge.lean#L545).

## 5. How far the lower bound goes

The [curl of momentum density](gtg-curl-competition.md) uses the same link shifts with a different mark. It isolates a positive spin-two mass reading by comparing temporal and spatial responses.

If there is no null atom in the stress measure, (7) gives $R(\infty)=0$. Write $f(x)=R(\sqrt{x})$ for $x>0$. This is a Laplace transform with no atom at zero. By positive integration
$$
 f(x)=\int_x^\infty (u-x)f''(u)\,du .
$$
Since $f(u)\le f(x)$ there, (8) gives $\int_{\sqrt x}^\infty t Q(t)\,dt\ge 2$ for every $x>0$. Hence this integral diverges. In particular for every $\epsilon>0$,
$$
            \limsup_{t\to\infty} t^2(\log t)^{1+\epsilon} Q(t)=\infty .
$$
For the case of a null atom use the additional [two-probe charge estimate](gtg-energy.md#5-a-physical-bound-on-timelike-weight) on paper. It implies $\limsup_{x\downarrow0}\int_{(0,x]} m^2\,d\nu_2(m)/x^4>0$ for the spin-two part. Consequently $\limsup_{x\downarrow0}\int_{(0,x]}m^4\,d\nu_2(m)/x^6>0$. Otherwise integration by parts of the latter cumulative integral against $m^{-2}$ would contradict the former estimate. At $t=1/x$ on this sequence, $-I_0'(t,m)\gtrsim t^{-3}$ for $0<m\le x$ by restricting $1\le tr\le2$. Thus $-K'(t)\gtrsim t^{-9}$, whereas $L(t)\lesssim t^{-7}$ by (7). Together the cases give
$$
                        \limsup_{t\to\infty} t^4 Q(t)>0 .             \tag{10}
$$
The bounds hold on even times too. The positive Laplace transforms $-K'$ and $L$ have bounded ratios over fixed late displacements by log-convexity. In the case with a null atom (10) holds for the spin-two part alone.

There are sharp controls. In the normalization $P=t^{-6}$ of a single null shell one gets $Q=0$. A continuous weight proportional to $m\,dm$ with $P=t^{-8}$ gives $Q=8/t^2$. The sum $P=t^{-6}+t^{-8}$ gives $Q=64/(6t^4+8t^2)$. These last two readings are positive at every time. The power four agrees with the [free scalar plus conserved improvement](gtg-energy.md#6-what-power-three-can-mean). They test the use of moment inequalities, with no claim that these are Yang–Mills spectra. A unit mass shell gives $Q(t)\to1$. [The control script](../../../ym/experiments/gtg_temporal_plaquettes.py) independently integrates the positive and signed shell expressions, evaluates the shift stencil on growing and decreasing transfer modes and checks the two temporal rotations at individual $SU(2),SU(3),SU(4)$ inputs.

**What is missing.** A positive lower bound independent of late separation is still required. One has to control the signed combination in (1) **after** conditioning on the two slices. The large raw fluctuations of temporal plaquettes alone give no such control. Even eliminating the null atom would still allow the continuous example above as far as the estimates here go.

**Lean scope.** The [source file](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_temporal_plaquettes.lean) checks the finite group, Hilbert space, comparison, limit and shell statements described above. The finite transfer expansion, passage to the particular realized hierarchy, shell decomposition, integration by parts, transform (7), applications of the charge law and identification of the physical edge remain on paper. Run `sh checks/gtg_direct.sh` for the kernel checks and `uv run python -B ym/experiments/gtg_temporal_plaquettes.py` for the numerical controls.
