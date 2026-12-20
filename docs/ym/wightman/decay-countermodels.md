# What a counterexample to physical decay must pass

[Lean negation](../../../ym/lean/wightman/physical_decay_obstruction.lean) · [Joint Wilson consequence](../../../ym/lean/wightman/physical_decay_joint.lean) · [Numerical controls](../../../ym/experiments/decay_countermodels.py)

Assume the existence input. Failure requires one simple group for which **every** realizing run and every prescribed refinement has positive spectrum arbitrarily close to zero. A single gapless construction would still leave the existential choice open. Without existence, absence of any realizing run for a group is a separate logical possibility.

## One set of boxes

The Lean theorem `joint_failure` fixes the refinement, Wilson data and stress token first. For any positive rate $γ$, finite $A$ and fixed positive integer $L$, it forces all three inequalities together for all sufficiently late separations $n$, then sufficiently late refined periods $R$, then sufficiently fine meshes $D$.

1. The ordinary [stress quartet](../status.md) has $B_n>0$ and $e^{-γ}<B_{n+1}/B_n<e^γ$.
2. The shifted cost satisfies $2e^{γR}(1-Z_{shift}/Z)>A$.
3. At the same bare coupling, $81\log Z_{2LD}-\log Z_{6LD}>151/100000$ on the two auxiliary cubes, with subscripts in links.

All thresholds can depend on preceding choices. There is no uniformity for $L$ growing with $D$. These consequences are necessary. Their conjunction has no proved converse.

## A finite transfer system passes all three numerical tests

This paper construction tests compatibility of the inequalities. Take physical circumference $R$, mesh denominator $D$, $h=2π/R$, and one vacuum. For $1≤k≤RD$, take states with energy $kh$ and momentum $±lh$, $1≤l≤k$. Time evolution for one link is $e^{-H/D}$. Spatial translation by one physical unit has eigenvalues $e^{±ilh}$. The finite gap $h$ closes in the volume limit. With $q=e^{-2π}$,

$$
Z(R,D)=1+2\sum_{k=1}^{RD} kq^k \longrightarrow Z_*=1+2q/(1-q)^2.
$$

At fixed $L$ the pressure tends to $80\log Z_*=0.299349\ldots$. The seam cost is
$4\sum_k q^k\sum_{l=1}^k(1-\cos(lh))/Z$. Multiplying by $R^2$ gives a strictly positive finite limit by domination by a constant times $k^3 q^k$. Thus the cost decays like $R^{-2}$ and violates every exponential upper bound.

Choose a Hermitian observable with only vacuum to excited matrix elements and their adjoints, each of squared modulus $h(kh)^7 e^{-kh}/(2k)$. Take its unit spatial difference. In the thermal trace the two orientations at time $n+2$ contribute $e^{-(n+2)kh}+e^{-(R-n-2)kh}$. In the ordered limits the second term vanishes by a geometric sum of order $R^{-8}$ or smaller. The first is a Riemann sum over energy and $u=l/k$. For $t=n+3$ it gives

$$
D_n=\frac{2}{Z_*}\int_0^1\int_0^∞ E^7 e^{-tE}(1-\cos(uE))\,dE\,du
\sim \frac{9!}{3Z_* t^{10}}.
$$

Thus $D_{n+1}/D_n\to1$. Even $t^8 D_n$ decreases for $t≥3$. The integrand after energy integration and rescaling is proportional to $1-\operatorname{Re}(1-iu/t)^{-8}$, increasing in $u/t$ because $9\arctan(1/3)<π$. The invariant-mass average of $(E^2-p^2)/E$ with the same contrast weights is asymptotic to $4/t$, by the ratio of the two gamma integrals and $\int_0^1u^2(1-u^2)du/\int_0^1u^2du=2/5$.

**Failure point.** This is a diagonal transfer system with one momentum coordinate. There is no four-dimensional rotation law or Wilson plaquette measure. The chosen observable has no excited-to-excited matrix elements, hence it cannot generate translations as an integrated energy density. The numerical tests alone cannot supply those missing identities.

## Exact agreement at finitely many times, even with a logarithmic ultraviolet law

Here is a separate construction. Choose any finite list of positive times $t_i$, desired gap $a>0$, and integer $b≥1$. Split the polynomial

$$
(1-z)^b\prod_i(1-e^{a t_i}z)=P_+(z)-P_-(z)
$$

by positive and negative coefficients, so both parts have nonnegative coefficients. They have the same value $M>0$ at one. Only $P_+$ has a constant term, and $P_-$ starts in degree one. Set

$$
F_±(r)=\frac{C}{M}P_±(e^{-ar})(1+r)^{-3}\int_0^1 αr^{-8+α}\,dα,\qquad C>0.
$$

* The two functions agree at every listed time. Repeating a time matches successive derivatives. With radial extension to Euclidean space, choosing the list of distances and sufficient multiplicities therefore also matches any finite list of two-point derivatives at separated points. Their relative difference at zero is $O(r^b)$.
* Both have $r^8\log^2(1/r)F_±(r)\to C$, by substituting $v=α\log(1/r)$. One can set $C=3\dim\mathfrak g/π^4$.
* They are positive Laplace transforms. The factor $(1+r)^{-3}$ averages shifts by the density $s^2 e^{-s}/2$. Each power $r^{-d}$ has density $E^{d-1}/Γ(d)$. Consequently the lower edges are zero and $a$, with no atom at zero. Damping at any positive time gives finite measures.

### Four-dimensional scalar positivity check

In fact every building block $r^{-d}e^{-mr}$ above, $7≤d≤8$, $m≥0$, has a positive relativistic scalar mass representation. With the convention $d^3p/((2π)^3 2E)$ the time-axis kernel at squared mass $s$ has energy density $\sqrt{E^2-s}_+/(4π^2)$. Put $f(y)=(\sqrt y-m)_+^{d-1}/Γ(d)$. This is convex since its second derivative above threshold has sign $(d-3)\sqrt y+m$. Both $f(0)$ and $f'(0)$ vanish. Use the nonnegative squared-mass density

$$
ρ(s)=8π\int_0^s\frac{f''(v)}{\sqrt{s-v}}\,dv .
$$

Indeed $\int_v^y\sqrt{y-s}/\sqrt{s-v}\,ds=π(y-v)/2$, so substituting $ρ$ recovers $f(E^2)$ exactly. Positive mixtures preserve this representation. This goes beyond positivity on the time axis.

### Where a conserved tensor attempt fails

In four Euclidean dimensions try $T_{μν}=(∂_μ∂_ν-δ_{μν}Δ)φ$ for a generalized free scalar with mass density $ρ(s)/(9s^2)$, using the mixed density above. This is locally integrable at zero since the unshifted building block has $ρ(s)=O(s^{(d-4)/2})$ and $d≥7$. Shifts only reduce the small-energy bound up to a uniform constant, directly from $f''$. Away from contact the trace has precisely the constructed two-point function, since the trace is $-3Δφ$. Conservation follows by commuting derivatives.

But $T_{00}=-\sum_{i=1}^3∂_i^2φ$ is a spatial divergence. Its spatial integral cannot generate the nonzero Hamiltonian. More locally, its commutator with a compactly supported observable integrated against a spatial cutoff constant on the causal support vanishes by integration by parts. The translation Ward identity requires the time derivative instead. This rules out the pure improvement attempt even though conservation, scalar positivity and the leading trace asymptotic pass. Adding a genuine stress tensor changes the problem and requires verification of all mixed correlations and the Wilson origin.

These are paper arguments. Neither construction verifies the full hierarchy, the full trace test or the Wilson realization. The finite-prefix experiment in the script uses a separate rational variant with $x=e^{-E}=(k+U)/(K+1)$, $U$ uniform on $(0,1)$, $k$ binomial with parameters $K,1/2$ conditioned on parity. The alternating binomial sum kills polynomials of degree below $K$, so the first $K$ integer moments match. Only one parity reaches $x=1$ in its support. Multiplying both by $(n+3)^{-8}$ preserves that distinction.

## Two more attempts to falsify the construction

**Could the logarithmic profiles secretly be finite Wick profiles?** Use the exact `Mode.kernel` in the pinned CorrelationHierarchy interface. Angular integration and $E=\sqrt{|p|^2+m^2}$ turn each factor into a constant times

$$
\int_m^∞ E^j(E^2-m^2)^{(k+1)/2} e^{-rE}\,dE
$$

for nonnegative integers $j,k$. The large-energy expansion consists of descending integer powers. Split off a compact interval and truncate the binomial expansion sufficiently far that the remainder has any requested finite number of integrable moments. It therefore has a Taylor expansion through that order. The nonnegative powers in the tail integrate to Laurent terms plus analytic terms. The $E^{-1}$ tail has a single logarithm (differentiate once), and further negative powers follow by integrating in $r$. Each finite sum of finite products consequently has, through order $r^{-7}$, only integer powers times polynomials in $\log r$, with remainder $o(r^{-7})$. For products take each factor's expansion far enough to absorb the other factors' finite pole orders. None can have a nonzero finite limit after multiplication by $r^8\log^2(1/r)$. This addresses the Wick exclusion for these profiles on paper. It does not construct the required label algebra.

**Could an independent sector repair the charge?** On a tensor product, adding $T^{other}⊗1$ to $1⊗T^{improvement}$ leaves the commutator with $1⊗φ$ unchanged, hence still zero for a local translation plateau. The failure survives even when tested on the trace field itself, whose nonconstant two-point function detects time translation. Conversely, adjoining a free conformal scalar to an already matched Wilson theory and including its stress in the total charge preserves the leading trace but changes the ultraviolet stress pair. In a product vacuum the centered stress two-point functions add. The extra free stress has a nonzero $r^{-8}$ coefficient for an appropriate component, which survives the $r^8$ rescaling. With the original reference fixed this violates `ShortDistance.MaxwellLimit.mixed` with both slots marked. These arguments exclude these two independent additions. They leave interacting infrared modes in the original theory open.
