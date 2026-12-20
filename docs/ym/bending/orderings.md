# Can a single stress component see the lightest excitation?

[Research map](results.md) · [Earlier physical argument](../recovery/ward.md) · [Lean composition](../../../ym/lean/ym_mass_gap/bending/bridge.lean)

This note describes the exact scope of the factor of two. In the intended application $m$ is the bottom of the excited energy spectrum in a vacuum phase, and $\Gamma$ is the bottom visible to a nonzero centered stress response. Neither infimum has to be an eigenvalue.

## 1. Where the old geometry enters

Use the [helical map](../../../ym/lean/ym_mass_gap/bending/helix.lean) into eleven coordinates, of which six suffice. A normal displacement produces a first variation $w(dx^1)^2$ of the induced metric by a pointwise right inverse whenever the radius and frequency are nonzero. The proof uses the earlier `Gromov` metric variation. It makes no claim that an arbitrary variation of all ten metric components can be produced on this helix.

On the spatial slice the [flat linearized constraint](../../../ym/lean/ym_mass_gap/bending/correction.lean) sends this source to $-(\partial_2^2+\partial_3^2)w$ in the admitted weak derivative formulation. The full scalar constraint has image exactly the sources with four vanishing affine moments on the ball. We use its existing solver for finite families. This explains the choice of a second difference in two transverse directions. These facts alone say nothing about the energy spectrum.

The physics input is that metric variation couples to a **renormalized** stress tensor. A derivative on the spatial test then probes $B=\partial_1T_{11}$. Suppress known boost factors and form the cubic

$$
P(u)=(\partial_1+u\partial_0)(T_{11}+2uT_{01}+u^2T_{00}).
$$

Then

$$
P(r)-2P(r/2)+2P(-r/2)-P(-r)=\tfrac32r^3\partial_0 T_{00}.
$$

Error amplification for the leading coefficient is $4/r^3$, sharp by the cubic Chebyshev polynomial. [Boost](../../../ym/lean/ym_mass_gap/bending/boost.lean) proves this and the support equivalence `normal_iff_energy`. Its `BandLaw` asks for stability of a quiet band under sufficiently small boosts after shrinking the band, preservation by the indicated spatial derivative, and removal of the time derivative on a strictly positive energy band. The algebra of jets is formalized. These support properties of a particular quantum field are inputs.

## 2. What the charge argument assumes

Let $M$ be a candidate quiet threshold for $T_{00}$. In [Orders](../../../ym/lean/ym_mass_gap/bending/orders.lean) we start with two spatially indexed orderings $f_x(z),g_x(z)$, on the closed lower and upper time half-planes, for a small localization parameter $\sigma>0$ and $\gamma=(M-3\sigma)/2$. The inputs include the following.

- Half-plane differentiability up to the boundary, and agreement on the real spacelike interval $|z|<R(x)+1$ where $R(x)\ge1$. The remaining sites use $R=0$.
- Spatial coordinate $|\ell(x)|\le d+R(x)$, measurable slices and integrable exponential weights for the polynomial bounds and one moment. The growth rates in time are $e^{-2\sigma\operatorname{Im}z}$ below and $e^{-(2\sigma+2\gamma)\operatorname{Im}z}$ above, with polynomial prefactors.
- The spatial integrals $F,G$ obey the normalized translation charge law $F-G=1$ on real times, and the explicit analyticity and growth assumptions of `Fields.ChargeLaw`.
- For real momentum $p$ on a **fixed** small interval, the Fourier slice at time $-is$ satisfies
  $$
  |\widehat f_s(p)|\le C(1+s)^N
  \exp\left[s(3\sigma+m-\sqrt{m^2+p^2})\right],\qquad s\ge1.
  $$

[Orders.Germ](../../../ym/lean/ym_mass_gap/bending/sharp.lean) requires such data for each radius $0<\rho<M/2$ and arbitrarily small positive $\sigma$ after fixing $\rho$. The fields and constants may depend on the radius and on $\sigma$. Deriving these conditions for actual stress distributions from locality, smearing, the charged matrix element and real energy-momentum support is an outstanding physics step. The growth assumptions are significant, particularly for the integrated orderings.

## 3. What we prove from them

**Zero momentum.** Glue $F-1$ below the real axis to $G$ above it. [Glue](../../../ym/lean/ym_mass_gap/bending/glue.lean) uses equality of real tangential derivatives at the seam. After centering its two exponential rates, the entire function has decay in the imaginary direction up to arbitrarily small exponential type. Multiplying its translates along $z$ and $iz$ gives decay in every direction. Boundedness and Liouville force the product to vanish, including at the center. [Charge.constant](../../../ym/lean/ym_mass_gap/bending/charge.lean) obtains $F=1$ below and $G=0$ above. In particular the normalized zero-momentum signal survives.

**Complex momentum.** Center each spatial pair using the midpoint of the two rates. [Locality](../../../ym/lean/ym_mass_gap/bending/locality.lean) and [Slit](../../../ym/lean/ym_mass_gap/bending/slit.lean) glue on the spacelike interval and use the explicit disk parametrization

$$
Z(u)=\frac{2iRu}{1-u^2},\qquad W(u)=R\frac{1+u^2}{1-u^2}.
$$

The ray for $Z=-is$ gives $W=\sqrt{R^2+s^2}$. The resulting exponential decay pays for the complex Fourier weight using

$$
yR+s\sqrt{\gamma^2-y^2}\le\gamma\sqrt{R^2+s^2}.
$$

[Fourier](../../../ym/lean/ym_mass_gap/bending/fourier.lean) leaves a small margin of spatial decay to differentiate under the integral. Absorb the remaining polynomial at large $s$. For $\tau$ slightly larger than $\sigma$, $a=(M-3\tau)/2$, and any $\eta>0$, the normalized packet on $|z|\le\rho<a$ obeys

$$
\begin{aligned}
|f(z)|&\le \exp\{s[\eta+2\tau+a-\sqrt{a^2-(\operatorname{Im}z)^2}]\},\\
|f(x)|&\le \exp\{s[\eta+3\tau+m-\sqrt{m^2+x^2}]\}\qquad(x\ \text{real}),\\
|f(0)|&\ge1.
\end{aligned}
$$

**The incompatible curvatures.** Suppose $M>2m$. Fix $\rho=(M-2m)/16$ before shrinking $\tau$. The real-axis decay has quadratic coefficient at least $1/(2m+\rho)$ and the imaginary-axis growth has coefficient at most $1/(M-4\rho)$. Their strict separation also holds at $m=0$. Multiplying by $e^{sqz^2}$ with $q$ between the coefficients forces decay on both axes up to the small loss.

A maximum principle on the axes alone would miss the diagonal directions. [Barrier](../../../ym/lean/ym_mass_gap/bending/barrier.lean) supplies a finite rational construction. Put $w=\pm iz^2$ in the right half-plane, $L=\rho^2$, and

$$
T_n(w)=\sum_{j=0}^{n}\frac{(L/2^j)w}{L/2^j+w}.
$$

Its real part is at most $2L$ everywhere there, at most $4|w|$ on the axis, and at least $n\operatorname{Re}w/4+|w|/2$ on $|w|=L/2^n$. Thus the real part of $4qw-2qw^2/L-\delta T_n(w)$ controls the outer boundary and becomes uniformly negative on a smaller circle for a suitable $n$. [TwoAxes](../../../ym/lean/ym_mass_gap/bending/two_axes.lean) and [Ward.threshold](../../../ym/lean/ym_mass_gap/bending/ward.lean) turn that into a center loss chosen before $\tau,\eta$. This contradicts the charge normalization.

## 4. A check for circularity

We proved the converse as well. For $m\ge0$,

$$
\texttt{Ward.Packets}(m,M)\ \Longleftrightarrow\ M\le 2m .
$$

For $m>0$ a Gaussian $e^{-z^2/(2m)}$ realizes the allowed packet range. At $m=0$ the converse for $M\le0$ has no admissible positive radii. Thus **assuming arbitrary packets alone already encodes the desired threshold**. The meaningful implication begins with the two orderings and their independent physical interpretation.

[Probe.interval](../../../ym/lean/ym_mass_gap/bending/bridge.lean) combines the inputs. It assumes $0\le m\le\Gamma$, a nonzero signal with no zero atom, the band properties, quiet normal response below $\Gamma$, and the ordering data whenever $T_{00}$ is quiet below some $M>m$. If $m=\Gamma$ the conclusion is immediate. Otherwise take $M=\Gamma$ to get $\Gamma\le2m$. This theorem cannot supply $\Gamma>0$. That is the [dynamical problem](returns.md).
