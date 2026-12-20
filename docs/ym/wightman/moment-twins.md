# The same short-distance stress expansion with and without a gap

[Moment proof](../../../ym/lean/ym_mass_gap/moment_twins.lean) · [Required third stress moment](../../../ym/lean/wightman/stress_three.lean) · [Finite checks](../../../ym/experiments/moment_twins.py) · [Earlier finite-order examples](decay-countermodels.md) · [Wilson slice test](slice-swap.md)

**What fails.** Even knowing a conserved stress two-point function to every asymptotic order at short distance, its leading Maxwell tensor, the leading logarithmic trace coefficient and any finite set of exact separated two-point readings need not settle the gap. This statement concerns two-point data. The examples below fail a local translation identity for three stress insertions. Lean proves that identity has a strictly positive right side on every realizing refinement in the problem.

We distinguish three results. Lean checks the positive scalar spectra in section 1 and the obstruction on the actual field types in section 5. The relativistic extension and long-time estimates are paper arguments. Neither example satisfies the full Wilson hypothesis.

## Where each attempted counterexample stops

| Attempt | What survives | What prevents a disproof |
|---|---|---|
| A winding sign survives a large box | The [discrete gauge factor](../holonomy.md#two-ways-of-mistaking-a-vacuum-effect-for-mass) spoils an absolute thermal test | It can leave every original-field moment unchanged. Stationary weight is excluded from the target. |
| Neighboring Wilson slices retain information | The [exchange test](slice-swap.md) defeats a one-step common-overlap argument even with vacuum weighting | At small fixed inverse coupling, the same model can retain that information and have a uniform lattice gap. |
| A positive spectral tail reaches down to zero | Sections 1–4 preserve the entire short-distance expansion of a gapped two-point comparison and any chosen finite prefix of the stress test | A Gaussian completion fails the exact local charge identity in section 5. |
| Attack the formal implication backwards | [The negation](../../../ym/lean/wightman/physical_decay_obstruction.lean) and [the joint obstruction](../../../ym/lean/wightman/physical_decay_joint.lean) check in Lean | No example here meets all realization, refinement and low-energy quantifiers. |

## 1. Two positive laws

Put
$$
 x_j=2^j,\quad a_0=1,\quad a_{j+1}=-\frac{2a_j}{2^{j+1}-1},\quad
 E_{j\ell}=2^j-1+\frac{1}{\ell+1},\qquad j,\ell\ge0.
$$
Use $a_j^+=\max(a_j,0)$ and $a_j^-=\max(-a_j,0)$. Define
$$
 H_\pm(r)=\frac1M\sum_{\ell,j\ge0}2^{-\ell}a_j^\pm e^{-r E_{j\ell}}.
$$
Here $M$ is their common unnormalized mass. There is no zero-energy atom. The lower edges are zero for $+$ and one for $-$. In particular $H_-(r)\le e^{-r}$, whereas $H_+$ violates every bound $A e^{-m r}$ with $m>0$. To see this last assertion take $j=0$ and choose $\ell$ with $1/(\ell+1)<m$. Just that one positive term eventually exceeds the proposed bound.

The absolute moments of every integer order converge by the ratio test. For $-1\le z\le0$ write $M_k(z)=\sum_j a_j(2^j+z)^k$. The identity $\sum_{j=0}^N a_j=2^{-N}a_N$ gives $M_0=0$. The coefficient recurrence gives
$$
 M_{k+1}(z)=(1+z)M_k(z)-2^{k+1}M_k(z/2),
$$
hence $M_k(z)=0$ for every $k$. Taking $z=1/(\ell+1)-1$ and mixing proves equality of all raw moments, including the total weight. The zero-th moment on either side is positive. Division by $M$ is optional.

This is [`MomentTwins.separation`](../../../ym/lean/ym_mass_gap/moment_twins.lean) together with `finite_moment` and `finite_corr`. In Lean `true` denotes $+$, and `false` denotes $-$. The sums are **unnormalized** there. On paper, differentiation under the sum from the right and Taylor's formula give, for every $N,k$,
$$
                   H_+^{(k)}(r)-H_-^{(k)}(r)=O_{N,k}(r^N)
                   \qquad(r\downarrow0).
$$
Consequently equality of an infinite asymptotic expansion does not imply equality on an open interval. No convergent Taylor series at the boundary is assumed. The shifted laws used to build the stress correlations have finite moments. The unsmeared stress spectra themselves have ultraviolet growth.

### Matching an arbitrary finite set of measurements

For prescribed radii $r_i>0$ and multiplicities $b_i$, split the coefficients of $P(z)=\prod_i(1-e^{r_i}z)^{b_i}$ into their positive and negative parts, $P=P_+-P_-$. Replace the pair by
$$
 \widetilde H_\pm(r)=
 \frac{P_+(e^{-r})H_\pm(r)+P_-(e^{-r})H_\mp(r)}{P_+(1)+P_-(1)} .
$$
Each term shifts a positive measure by a nonnegative integer. The constant term belongs to $P_+$ and all terms of $P_-$ shift by at least one. Both thresholds persist. The difference is multiplied by $P(e^{-r})$ divided by a positive constant. Flatness at zero survives and derivatives through order $b_i-1$ now agree at $r_i$. Include the four differentiations below when choosing multiplicities. In particular any finite prefix of the spatially differenced stress readings, including all their nonzero displacement radii, can agree exactly. This constructs a pair of possible readings, with no assertion that they interpolate arbitrary preassigned measured values.

## 2. A four-dimensional positive spectral representation

Write $H$ for either choice above and $r=|x|>0$. Let $d$ denote the target color dimension. Use scalar building blocks
$$
 F_2(r)=\frac{d}{80\pi^4}\,H(r)r^{-4},\qquad
 F_0(r)=\frac{3d}{192\pi^4}\,H(r)\int_0^1 u r^{-4+u}\,du .
$$
We check relativistic positivity before acting with tensor derivatives. Every summand is a positive multiple or mixture of $r^{-q}e^{-h r}$ with $3\le q\le4$, $h>0$. In the convention $d^3p/((2\pi)^3 2E)$ the scalar time-axis density at squared mass $s$ is $(E^2-s)_+^{1/2}/(4\pi^2)$. Put
$$
 f(y)=\frac{(\sqrt y-h)_+^{q-1}}{\Gamma(q)},\qquad
 \rho(s)=8\pi\int_0^s\frac{f''(v)}{\sqrt{s-v}}\,dv .
$$
The first derivative is continuous across $h^2$. Above threshold $f''$ has the sign of $(q-3)\sqrt y+h$, so the density is nonnegative, vanishing below $h^2$ and positive above. The identity
$$
 \int_v^y \frac{\sqrt{y-s}}{\sqrt{s-v}}\,ds=\frac\pi2(y-v)
$$
recovers $f(E^2)$ after integrating the mass shells. Its time Laplace transform is the desired summand. The same shell identity bounds the mass measure of $[0,E^2/2]$ by $4\pi^2\sqrt2 f(E^2)/E$ for $E>0$. This gives local finiteness and polynomial growth after positive mixing. The two thresholds persist as invariant mass thresholds. Rotation invariance gives the equal radial functions off the Euclidean diagonal.

## 3. Conservation, nonzero spin two and the trace coefficient

For Euclidean $P_{ab}=\partial_a\partial_b-\delta_{ab}\Delta$ take
$$
 C_{ab,cd}=
 \left[\tfrac12(P_{ac}P_{bd}+P_{ad}P_{bc})-\tfrac13P_{ab}P_{cd}\right]F_2
             +\tfrac19 P_{ab}P_{cd}F_0.                                 \tag{1}
$$
This has both spin two and spin zero. To define the corresponding positive-energy distribution, use the mass shells of section 2 with the continued tensor polynomials and the usual Wick factors on the indices. In the rest frame of a timelike momentum of mass $m$, each $P$ becomes, up to a common sign, $m^2$ times the spatial identity with a zero time row and column. The first bracket is $m^4$ times the orthogonal projector onto spatial traceless symmetric tensors. The second term is a positive multiple of a trace square. Lorentz transformation preserves positive semidefiniteness by congruence. Locality follows at the two-point level from the scalar commutators and local derivatives. The mass-shell weights are tempered by the growth bound above. This gives a positive Gaussian completion by the symmetric Fock construction, with the displayed tensor as a field. Whether this field can act as the generator of translations is a further requirement.

Each divergence vanishes. Since $\sum_aP_{ac}P_{ad}=-\Delta P_{cd}$ and $\sum_aP_{aa}=-3\Delta$, the first bracket has zero trace and the double trace of (1) is $\Delta^2 F_0$. For $r^{-q}$ the radial multiplier of $\Delta^2$ is $q^2(q-2)(q+2)$ times $r^{-q-4}$, giving 192 at $q=4$. Derivatives falling on $H$ are lower order at zero. With $v=u\log(1/r)$, dominated convergence gives
$$
 \lim_{r\downarrow0} r^8 \log^2(1/r)\, C_{aa,bb}(r)=\frac{3d}{\pi^4}
$$
with repeated indices summed. This is the numerical leading coefficient in the selected trace test. It is not a derivation of the Yang–Mills trace operator.

At leading order only the spin-two term contributes to $r^8 C$. Its angular tensor is the free Maxwell stress pair with $d$ colors. For example $C_{44,44}$ on the time axis has coefficient $240d/(80\pi^4)=3d/\pi^4$. For a direct check, strip the factor $1/\pi^4$, differentiate $|x|^{-4}$ four times at $x=e_4$ and compare with the two Wick pairings of double curls of $1/(4|x|^2)$ in the reference stress. The [exact rational test](../../../ym/experiments/moment_twins.py) checks all 256 components, with rotation covariance fixing all other directions. This checks only the marked stress two-point limit. In particular it says nothing about the three-marked limit or the full operator product expansion.

The difference of the two tensors and each fixed derivative is $O(r^N)$ for every $N$ at short distance, because the factors multiplying $H$ and their derivatives have at most polynomial singularities. The different thresholds are visible, for example, in the trace. There its mass density is multiplied by $s^2$, which removes no open interval of strictly positive masses. A smooth test with Fourier transform nonzero near zero sees the low-energy tail in the gapless case. Smearing, when needed, is done before asking for a finite vector norm. No contact terms were used to distinguish the pair.

### The stress reading used in this repository

Use $C_{44,44}$ at temporal distance $n+2$ with the unit spatial difference from [the stress test](../status.md#one-physical-measurement). The resulting $D_n$ is a positive Laplace transform. On a mass shell the spatial multiplier of the energy-density pair is $|\mathbf p|^4$ times $2/3$ in the spin-two part and $1/9$ in the scalar part. The difference adds $2(1-\cos p_1)$. Their zeros do not remove an open interval of threshold energies, since every ball about zero spatial momentum contains an open set with nonzero multiplier. Thus the support edges remain 0 and 1.

For any finite positive damped energy law with edge $a$, the ratio of successive Laplace readings tends to $e^{-a}$. The normalized weight above $a+\epsilon$ goes to zero by comparison with the positive mass below $a+\epsilon/2$. Apply this to $e^{-E}$ and send $\epsilon$ to zero. Consequently these two $D_n$ sequences can match through any prescribed finite prefix and still have limiting consecutive ratios **1 and $e^{-1}$**. The different decay conclusions occur within the same two-point diagnostic. We have not matched the actual Wilson readings.

## 4. Even increasing rigidity can occur on the gapless side

For the unmodified normalized scalar law $H_+$ let $M(r)=-(\log H_+)'$ and let $V(r)=(\log H_+)''$ be the variance after the exponential tilt. The $j$ and $\ell$ terms separate. Contributions from $j>0$ to these two quantities are exponentially small. With $u=\log 2$ and $n=\ell+1$, the remaining law has weights proportional to $e^{-un-r/n}$. Put $n_*=\sqrt{r/u}$. The exact identity
$$
                  un+r/n-2u n_*=u(n-n_*)^2/n
$$
shows that $(n-n_*)/\sqrt{n_*}$ tends to a centered Gaussian of variance $1/(2u)$. On $n_*/2\le n\le2n_*$ this is a Gaussian-dominated Riemann sum. For $n<n_*/2$ the excess is at least $u n_*/2$ and for $n>2n_*$ it is at least $un/4$. The tails stay negligible for the first two moments of $n_*^{3/2}(1/n-1/n_*)$. On the central interval this scaled difference is $-(n-n_*)\sqrt{n_*}/n$, so
$$
 M(r)\sim\sqrt{u/r},\qquad V(r)\sim\frac{\sqrt u}{2r^{3/2}},\qquad
 \frac{V(r)}{M(r)^2}\sim\frac1{2\sqrt{ur}} .
$$
Thus the relative flexibility tends to zero and the angular rigidity $M/(2\sqrt V)$ diverges. The cumulative relative flexibility still diverges. This example concerns the scalar law in section 1. It is consistent with the [reciprocal identity](../rigidity/reciprocal-rigidity.md). It refutes the stronger inference from pointwise stiffening alone.

## 5. Where both Gaussian completions fail

Let $B$ be the actual [fixed compact energy-density sensor](../../../ym/lean/wightman/shift_sensor.lean), $Q_n$ the corresponding energy charge with a spatial plateau and $d_B=T_{00}(-\partial_t f)\Omega$ for the sensor test $f$. On every realizing refinement, Lean proves
$$
 \langle\Omega,d_B\rangle=0,\qquad
 \boxed{\langle d_B,\ i[Q_n,B]\Omega\rangle=\|d_B\|^2>0}
 \quad\text{for all sufficiently large }n.                           \tag{2}
$$

The [proof](../../../ym/lean/wightman/stress_three.lean) uses the local implementation law and the compact-word derivative. If $d_B=0$, time evolution fixes $B\Omega$. Its energy law is concentrated at zero. The forward cone and vacuum uniqueness then make $B\Omega$ proportional to $\Omega$, contradicting the nonzero centered sensor already proved from the reconstruction and trace condition. The charge radius can then be taken large enough to implement the derivative on the support of $f$. No infrared estimate enters.

Subtracting scalar means from $Q_n$ and $B$ leaves the commutator unchanged. The bra already has zero mean. Consequently (2) is a difference of centered **three-field** readings, multiplied by $i$. At least one of their magnitudes is at least $\|d_B\|^2/2$ for every sufficiently large charge radius. In both Gaussian completions every such reading is zero. This falsifies their proposed identification as the physical stress tensor independently of whether either spectrum is gapped. The free Maxwell stress itself is quadratic in the Gaussian curvature. Treating the stress as a Gaussian field would erase this distinction.

The obstruction is specific to these completions. It does not show that every possible non-Gaussian theory with one of these two-point functions is inconsistent. Nor does a nonzero third moment force a gap. A disproof assuming existence would require [nonzero projections in every low positive energy strip](../../../ym/lean/wightman/physical_decay_obstruction.lean) for one simple group, on every realizing Wilson run and every refinement. A single gapless realization would still leave the existential choices open.

## Verification

Run from the root of this repository. The final command stages the pinned comparison modules and audits the new proofs alongside the existing physical-decay and obstruction results. It also checks the probability calculation for [slice exchange](slice-swap.md).

```sh
lake env lean --root=ym/lean -DwarningAsError=true ym/lean/ym_mass_gap/moment_twins.lean
uv run python -B ym/experiments/moment_twins.py
CHECK_SHIFT=falsify sh checks/openai_continuum.sh
```

The audited roots `MomentTwins.separation`, `finite_moment`, `finite_corr` and `Ward.realized_third` use only `propext`, `Classical.choice`, and `Quot.sound`. The latter takes a realization as a hypothesis. The comparison build does not prove upstream existence anew.
