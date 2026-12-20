# From the bent source to the energy edge

[Overview](../descent.md) · [Failure tests](controls.md)

The physical derivations of the Ward identity, spectral readout and analytic continuation below specify what a model must supply. Lean proves the estimates from the stated interfaces. All energies in this note are divided by a fixed $s>0$. Distances and times are multiplied by $s$.

## The accessible direction

The helical right inverse produces $\delta g=w\,dx_i^2$ with the support of $w$. Contract the corresponding tilted rank-one sources with the stress tensor, absorbing the known normalization of the tilt. With the **same spacetime test** in the two contractions,

$$
R_i(u)=T_{ii}+2uT_{0i}+u^2T_{00},\qquad
R_i(1/4)-R_i(-1/4)=T_{0i}.
$$

Apply a right heat factor to both terms when forming $Y_i$. This is an algebraic contraction in a fixed frame. For measurements in moving frames one would have to transform the test as well. The physical stress coupling is a separate input.

The flat Hamiltonian constraint inverse removes the affine moment obstructions. If the moment vectors of three successive sources form an arithmetic progression, their second difference is in the range of the weak constraint operator [with the existing norm bound](../../../ym/lean/ym_mass_gap/descent/geometry.lean). This suggested using exactly that stencil on the current. The constraint solve is a geometric motivation and is not required in the spectral proof.

## A generator made from its own second difference

Fix $i$ and use $J=J_i$ from the [overview](../descent.md). Let $\tau_u$ translate by $u$ along $i$, $\Delta=\tau_1-1$, $A=\Delta^2J$. The key observation is that the adjoint stencil sends $w(x)=x_i^2/2$ to one,

$$
w(x-2e_i)-2w(x-e_i)+w(x)=1.
$$

Put a smooth cutoff on $w$ that is one on the cube of radius $R+9$ and zero beyond $R+10$. On the cube of radius $R+7$ the identity is exact. For $R\ge10$, $\int |w_R|\le4(R+10)^5\le128R^5$. Let $\chi$ be a probability average supported in $[-R,R]$. Define the weighted charge and segment average as forms,

$$
Q=\int dt\,\chi(t)\int d^3x\,w_R(x)\tau_{t,x} A,\qquad
\bar A=\int_0^1\tau_u A\,du .
$$

Assume spacelike locality, energy bounds on the smeared operators, and the local identity that the spatial integral of the normalized $J$ generates translations **on this field**, including its translates. The smearing of the current has integral one. Moving the stencil onto $w_R$ recovers the unit charge wherever the commutator with $\tau_u A$ can be nonzero. Its two unit-sized spacetime supports, the shifts up to three units, and $|t|\le R$ fit inside the plateau. Integrate the spatial derivative from $u=0$ to $1$. Up to a convention-dependent sign,

$$
\Delta^3 J=i[Q,\bar A].
$$

This is the crucial field identity. Its proof in a concrete theory requires common domains or an equivalent form construction, regularization of the box averages and passage of the local charge identity through the smearings. The bounded-operator version is [`Channel.Translation`](../../../ym/lean/ym_mass_gap/descent/channel.lean). Lean takes this identity as input.

## Keeping the higher energies

Write $P_a=1_{[0,a]}(H/s)$ with $H$ here in physical units. Set $X=\exp(H/s)P_1$, $D=\exp(-H/s)$. Then $XD=P_1$, $XP_1=X$ and $\|X\|\le e<3$. Consequently

$$
JP_1=YX,\qquad P_1JP_1=XZX,\qquad
\|JP_1\|\le 3\|Y\|\le M,\qquad \|P_1JP_1\|\le9\|Z\|\le B.
$$

Use the following schedule, with an integer $N\ge1$ for the physical construction.

$$
e_j=\frac{1+(3/4)^j}{2},\quad T_j=16(4/3)^j,\quad
n_j=N+20j,\quad R_j=16(N+40)2^j .
$$

Take $\chi_j$ to be the convolution of $n_j$ normalized boxes of half-width $T_j$. Then $n_j T_j\le R_j$ and $T_j(e_j-e_{j+1})=2$. A fixed $j$ uses $P=P_{e_j}$ and $P'=P_{e_{j+1}}$. Split each product in the compressed commutator at $P+(1-P)$. For instance

$$
P'Q\bar A P'=(PQ P')^*(P\bar A P')+((1-P)Q P')^*((1-P)\bar A P').
$$

For the high block $x$ from $P'$ to $1-P$, a single box average gives $y$. Integrating the conjugation on the spectral domain gives
$H_{\rm high}y-y H_{\rm low}=z$, $\|z\|\le\|x\|/T_j$, using dimensionless Hamiltonians. Multiply by $H_{\rm high}^{-1}$, whose norm is at most $1/e_j$. Since $\|H_{\rm low}\|\le e_{j+1}$, this gives $2\|y\|\le\|x\|$. One can first truncate the high spectrum and then pass to matrix elements. The [Lean filter](../../../ym/lean/ym_mass_gap/descent/filter.lean) starts with the bounded identity. [`Maps`](../../../ym/lean/ym_mass_gap/descent/average.lean) requires it for all inputs of the given averaging map.

Put $d_j=\|P A P\|$, $r_j=32^j$, $C_N=128[16(N+40)]^5$. The low blocks have norms bounded by $C_N r_j d_j$ and $d_j$. The high blocks have bounds $C_N r_j(4M)2^{-n_j}$ and $4M$. The second ordering is the adjoint. This gives

$$
\|P'\Delta^3J P'\|\le
  2 C_N r_j\left(d_j^2+\frac{16M^2}{2^N r_j^4}\right)=G_j .
$$

Only one factor needs high-energy suppression. The remaining estimate uses $\|A P_1\|\le4M$. The [projection split](../../../ym/lean/ym_mass_gap/descent/cut.lean) uses the same $Q$ and $\bar A$ in both orderings. [`Channel.run`](../../../ym/lean/ym_mass_gap/descent/channel.lean) constructs the algebraic witnesses from these maps. The lower-level existential `Ward` record alone would be a weaker interface.

## The iteration

For a bounded sequence $f$ in a normed vector space, summing $\Delta^2f(a+b)$ over $0\le a,b<n$ leaves $f(2n)-2f(n)+f(0)$. Replacing each summand by $\Delta^2f(0)$ costs at most $2n^3\sup\|\Delta^3 f\|$. Thus

$$
n^2 d_{j+1}\le 4B+2n^3G_j .
$$

Here $f(a)=P'\tau_a J P'$. Spatial covariance gives uniform norms. Balancing the two terms heuristically gives the exponent $4/3$ on $d_j$ when leakage is negligible. The exact proof uses $n=64r_j$. If

$$
B,M\ge0,\quad M^2\le2^N B^2,\quad 2^{21}(2 C_N)B\le1,
$$

then [induction](../../../ym/lean/ym_mass_gap/descent/iteration.lean) gives $r_j^2 d_j\le4B$. Any fixed compression below $1/2$ has norm bounded by every $d_j$ and vanishes. No limit in operator norm of the projections is needed.

For $N=2k$ take $B=2^{-54}(k+20)^{-5}$ and $M=2^k B$. In particular, if the detector sees positive energy below $s/2$, for some $i$ at least one of the following must hold under the translation and readout hypotheses.

$$
\frac{(k+20)^5}{2^k}\|Y_i\|>\frac1{3\cdot2^{54}},
\qquad
(k+20)^5\|Z_i\|>\frac1{9\cdot2^{54}}.
$$

This [obstruction](../../../ym/lean/ym_mass_gap/descent/infrared.lean) requires no analytic continuation. The small constants make a direct numerical success demanding.

## The vacuum readout

In a joint spectral representation take a single measure dominating all four positive vacuum spectral measures. Let $\rho$ be the density of the centered $T_{00}(f_s)$ signal and $\rho_i$ those of $J_i$, with the same dimensionless normalization. For $0<E\le1/2$, the projection of $A\Omega$ has multiplier $(e^{\pm ip_i}-1)^2$. Thus the integral of $\sin^4(p_i)\rho_i$ over that band is bounded by every $d_j^2$. The [readout proof](../../../ym/lean/ym_mass_gap/descent/readout.lean) starts with this spectral comparison. Since $|p_i|\le E\le1/2$, no nonzero zero of the sine occurs. Conservation gives

$$
E^2 \rho\le 3\sum_i p_i^2\rho_i=0.
$$

Hence $\Gamma_{00}\ge s/2$. This uses the nonzero signal and its actual spectral edge. A general test could hide a threshold. With the normalized nonnegative test above, $|\omega t-\mathbf p\cdot\mathbf x|\le(1+\sqrt3)/2$ on the dimensionless low cone. The bound $\cos u\ge1-u^2/2$ makes the real part of its Fourier transform strictly positive there. Under the usual multiplication of spectral measures by $|\widehat f|^2$, the whole low band survives smearing. In particular a zero edge stays zero at every scale. The full-field link, boosts and conservation are physical inputs. Our older normal probe also requires [the boost argument](../bending/normal.md).

## What the 1961 theorem adds

Use the two packet orderings and Fourier convention in [the earlier packet derivation](../bending/prior-art.md). For packet center $p$ and energy cap $a$ including the momentum uncertainty, the two supports obey $\omega\le a-|k-p|$ and $\omega\ge g$ where $g=\Gamma_{00}/s$. A nonzero total time-translation charge detects the origin in the commutator support. For example, a small Fourier test at zero would otherwise remove the spatial integral of the commutator. Compact smearing and causal support justify the spatial integral with that time test.

If $a<g$, the [Bros–Messiah–Stora analytic completion theorem](https://doi.org/10.1063/1.1703750) applies to the two tube functions under the stated assumptions. See [Armbrüster, Theorem 4.11](https://arxiv.org/pdf/2309.06346#page=7). Lean assumes the corresponding support extension [`Completes`](../../../ym/lean/ym_mass_gap/descent/transfer.lean). We proved the full real envelope for this region. A pair of hyperboloid sheets $u\pm\sqrt{\ell^2+|k-v|^2}$ contains the region between the two graphs exactly when

$$
\ell\ge0,\qquad u+|v-p|\le a,\qquad u+\ell\ge g .
$$

The far cone enforces the middle condition and $k=v$ enforces the last one. Intersecting the open inter-sheet regions [gives precisely](../../../ym/lean/ym_mass_gap/descent/completion.lean)

$$
a-\sqrt{(g-a)^2+|k-p|^2}<\omega<g .
$$

The lower envelope is attained at $(u,\ell,v)=(a,g-a,p)$. For the upper envelope choose $v=k$, $u=a-|k-p|$ and $\ell=g-u$. The origin must stay outside the open set, so for $0<a<g$,

$$
(g-a)^2+|p|^2\le a^2 .
$$

This improves $g\le2a$ for a moving packet. The mass-like term uses the enlarged packet cap and becomes an invariant mass only in the sharp packet limit. At rest the factor two remains. Packets arbitrarily near $m/s$ give $\Gamma_{00}\le 2m$, hence $m\ge s/4$. The construction of such packets from a cyclic vacuum sector and the analytic theorem are still outside Lean. No mass scale is generated by the envelope itself.
