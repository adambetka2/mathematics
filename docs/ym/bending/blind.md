# What exact measurements cannot determine

[Map](results.md) · [Lean statement checks](../../../ym/lean/ym_mass_gap/identifiability/statement_audit.lean) · [Exact arithmetic example](../../../ym/experiments/bending/bench.py)

A positive signal can hide an arbitrarily light sector even if the measuring instrument has no rounding error. Here the reference signal is fixed **before** the experimenter chooses any measurements.

## Statement

Fix $g>0$ and use the Laplace transform of unit Lebesgue density above $g$,

$$
D_g(t)=\frac{e^{-gt}}t,\qquad t>0 .
$$

Given any finite set of positive times, any finite derivative order $k$ and any $\delta>0$, there is a second positive spectral measure with edge **zero**, with no atom at zero, such that its transform $U$ satisfies

$$
0\le U(t)-D_g(t)\le\delta\quad(t>0),\qquad
U^{(j)}(s)=D_g^{(j)}(s)\quad(s\text{ sampled},\ 0\le j\le k).
$$

The reference has no atoms either. Both measures can have infinite total mass and are integrable against every positive-time exponential. [Layers](../../../ym/lean/ym_mass_gap/identifiability/layers.lean) constructs such measures directly on the real energy line. [Jets](../../../ym/lean/ym_mass_gap/identifiability/jets.lean) proves the simultaneous statement.

## Construction

Set $x=e^{-gt}$ and form the polynomial

$$
P(x)=\prod_{s\in T}(1-e^{gs}x)^{2(k+1)}=\sum_{j=0}^d c_j x^j.
$$

It is nonnegative, with $c_0=1$. The transform of the indicator of the band $(jg,(j+1)g]$ is $x^j(1-x)/t$. Modify the density of $D_g$ on each band through $j=d$ by $\epsilon c_j$, retaining the tail. The first band acquires density $\epsilon>0$. The finitely many others stay positive when $\epsilon$ is small enough. Precisely,

$$
U(t)-D_g(t)=\epsilon\,\frac{1-x}{t}\,P(x).
$$

Every sampled time is a zero of high order. Since $(1-e^{-gt})/t\le g$, the uniform error is at most $\epsilon g\prod_{s\in T}(1+e^{gs})^{2(k+1)}$. This proves both properties with one choice of $\epsilon$. For large $t$, $U(t)\sim\epsilon/t$. An arbitrarily small absolute difference hides an unbounded relative difference.

## The measurement rule can adapt

[Plan.blind](../../../ym/lean/ym_mass_gap/identifiability/adaptive.lean) models a well-founded deterministic tree. Each node may request an arbitrary positive real time and derivative order, and branch on the exact real answer. The depth need not have a uniform bound. Run it on $D_g$ and record only the finite branch it takes. Choose the gapless measure to match all jets used on that branch. It follows the very same branch and returns the very same answer, in any output type.

This excludes a universal finite decision procedure on the stated class. A special signal can still be rigid, for example through equality in a positivity inequality. The result also leaves open algorithms with structural information about the Hamiltonian, infinite observations, or bounds on arbitrary states. The constructed spectra have no asserted Yang–Mills realization.

## Concrete check

[bench.py](../../../ym/experiments/bending/bench.py) uses $g=1$, the times $\{1,2,4,8\}\log 2$ and fourth powers of the factors, sufficient for derivatives through order three. The coefficients are integers. All 16 exact equalities reduce to rational arithmetic. The first band carries density about $2.71\times10^{-32}$ and the global absolute error is at most $5\times10^{-13}$.

| $t/\log 2$ | $U(t)/D_g(t)$ | $D_g(t+\log 2)/D_g(t)$ | $U(t+\log 2)/U(t)$ |
|---:|---:|---:|---:|
| 8 | 1 exactly | 0.4444 | 0.4444 |
| 64 | 1 to displayed precision | 0.4923 | 0.4923 |
| 128 | $9.22\times10^6$ | 0.4961 | 0.9922 |
| 256 | $3.14\times10^{45}$ | 0.4981 | 0.9961 |

The additional ratios are diagnostics. They were not prescribed by the interpolation. The gapped ratio tends to $1/2$, the gapless ratio to one. This is why the [box and current estimates](returns.md) insist on a uniform inequality or arbitrarily late times.
