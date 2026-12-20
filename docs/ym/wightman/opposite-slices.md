# Thermal calibration from the joint law of two opposite slices

Paper argument, 19 December 2026. **The Wilson estimate remains open.** This makes the test quantitative using normalized probabilities in a single auxiliary box. It builds on the [opposite-slice kernel and mutual information calculation](../../quantum/wrapping.md) and [thermal propagation](../../../ym/lean/ym_mass_gap/bending/thermal_steps.lean#L232). See [pressure calibration](thermal-calibration.md) for the action and order of limits, and [the conditional spectral argument](calibration-to-spectrum.md) for the consequences.

[Lean results and force estimates](opposite-bounds.md) give the finite measurement criterion, a sharper microscopic bound for product observations and a separate calculation of the remaining force prediction integral.

## 1. A normalized test equivalent to existence of a physical calibration

For the fixed Wilson run use $t=A D_N$ with $A$ a positive multiple of six. Use the actual bare coupling $b_{N,p}$ in the auxiliary torus $(6t)^3\times 2t$ measured in links. This is a fixed physical spatial side $6A$ and time circumference $2A$. Let $X,Y$ be the two complete spatial link configurations half a period apart. Write $P$ for their joint probability, $Q=P_X\otimes P_Y$, and

$$
h_t(b)=1-\int\sqrt{dP\,dQ}.
$$

This is squared Hellinger distance with values in $[0,1]$. It measures statistical dependence of entire slices in Euclidean time. It is not a real-time communication rate or a measurement of quantum entanglement. All quantities below refer to the unmodified Wilson law.

The following condition is equivalent to existence of the [pressure calibration (C)](calibration-to-spectrum.md), allowing a fixed multiple of the physical size in either direction.

$$
\boxed{\exists A\in6\mathbb N_{>0},\quad
\liminf_{p\to\infty}\liminf_{N\to\infty} h_{AD_N}(b_{N,p})\le10^{-3}.} \tag{H}
$$

The thresholds are sufficient constants from the argument. They have no universal physical significance.

### Proof of the comparison

Use probability Haar on each slice. Let $K$ be the symmetric one-link transfer operator and $\lambda_0$ its largest eigenvalue. By [gluing equal half circles](../../../ym/lean/ym_mass_gap/torus/box.lean#L101) the density is $p(x,y)=W(x,y)^2$, where

$$
 W=\frac{K^t}{\sqrt{\operatorname{Tr} K^{2t}}},\qquad
 s=\|W\|_{\rm op}=(1+Y_t)^{-1/2},\qquad
 Y_t=\frac{\operatorname{Tr}K^{2t}}{\lambda_0^{2t}}-1 .
$$

Write $g(x)=(\int W(x,y)^2\,dy)^{1/2}$, so $\|g\|_2=1$. The kernel is pointwise nonnegative and $W$ is positive semidefinite because $t$ is even. For a normalized nonnegative top eigenfunction $\phi$, Cauchy–Schwarz gives $g(x)\ge s\phi(x)$. Therefore

$$
s^3\le s|\langle\phi,g\rangle|^2
\le\langle g,Wg\rangle=1-h_t\le s .
$$

In particular
$$
\boxed{(1-h_t)^{-2/3}-1\le Y_t\le(1-h_t)^{-2}-1.} \tag{1}
$$

No estimate on the number of excited modes enters (1).

* Suppose (H) holds. Choose any $h_*>0.001$ sufficiently close to $0.001$ and take an increasing period sequence with arbitrarily fine meshes in each period satisfying $h_t\le h_*$. Then $q=96[(1-h_*)^{-2}-1]<1$ and $Y_t\le q/96$. For $t\ge2000$, [propagate and all_larger](../../../ym/lean/ym_mass_gap/bending/thermal_steps.lean#L232) give $Y_{2t}\le q^2/96<1/1900$ for such a choice, and every excited two-link ratio on larger cubes is at most $q^{1/t}$. The [symmetric pressure estimate](../../../ym/lean/ym_mass_gap/thermal_bridge/pressure.lean#L102) gives $P_{6t}\le1/2000$. Thus the pressure calibration holds at $6A$. For a direct spectral bound one can use the original $A$ and $\delta=-\log(q)/(2A)$. For example $h_*=0.00101$ works. No limit over possibly different refinements is needed.
* Conversely, (C) gives cofinal meshes within suitable periods with $P_t\le0.00151$, hence $Y_t\le1/1900$ by the [inverse-purity calculation](thermal-calibration.md). If necessary increase the size to $6t$ at the same coupling using propagation, so the new half length is even and the same bound holds. At that size (1) gives $h\le 1-(1+1/1900)^{-3/2}<0.00079$. This proves (H).

The calibration can be lost when the mesh is changed, even though (1) holds at each mesh. A proof must bound the left side in (H) at one fixed physical $A$.

## 2. A finite test that can rule out a candidate length

Any separate coarse observations of $X,Y$ decrease $h$, by Cauchy–Schwarz on each cell. For balanced binary observations taking values $\pm1$ with correlation $\rho$, the four joint probabilities are $(1\pm\rho)/4$. Thus

$$
 h\ge1-\frac{\sqrt{1+\rho}+\sqrt{1-\rho}}2 .
$$

At an even $t$ with $P_t\le0.00151$ the right side must be below $1-(1+1/1900)^{-3/2}$. Solving gives

$$
 |\rho|\le 2z\sqrt{1-z^2}<0.07937,\qquad z=(1+1/1900)^{-3/2}.
$$

Use median signs of a continuous gauge-invariant observable on the two slices, for example a spatially blocked loop sum, with quantiles computed in the same box. Handle atoms by independent randomized tie breaking. One exact violation excludes that cutoff at that size. For the ordered lower limits one would need a uniform obstruction on all sufficiently fine cutoffs in all sufficiently large periods. Small correlations for a few observables never certify (H).

### Control calculation for a free wave

Take just one nonzero real Fourier mode of a free field. This avoids the zero mode of a massless scalar. The periodic Gaussian mode has inverse covariance $-\partial_u^2+\omega^2$ on the circle of length $2A$. The Green function away from zero is proportional to $\cosh(\omega(A-|u|))$ for $|u|\le A$, by periodicity and the homogeneous equation. The correlation at opposite times is therefore $r=\operatorname{sech}(\omega A)$. The sign correlation is $(2/\pi)\arcsin r$, since a rotationally symmetric Gaussian in the plane has opposite signs along two unit directions with probability equal to their angle divided by $\pi$.

At the lowest nonzero spatial momentum on side $6A$ with mass zero, $\omega=2\pi/(6A)$, so $r=\operatorname{sech}(\pi/3)$ and the sign correlation is $0.42971\ldots$ at **every** $A$. The sign alone gives $h\ge0.02455$, failing the proposed test. For a massive free mode, $\omega A=\sqrt{(mA)^2+(\pi/3)^2}$ and the sign correlation tends to zero as the box grows. This tests the criterion on a known soft mode. It neither models the interacting Wilson law nor shows that suppression of any single mode proves calibration.

## 3. What to try to prove

Take nested finite partitions of each slice, starting with the trivial partition. Denote the joint and product masses on a pair of cells $C$ by $p_C,q_C$. At level $j$ put $h_j=1-\sum_C\sqrt{p_Cq_C}$, suppressing the argument $t$. For children $D$ of $C$,

$$
h_{j+1}-h_j=
\sum_C\sqrt{p_Cq_C}
\left[1-\sum_{D\subset C}\sqrt{\frac{p_D}{p_C}\frac{q_D}{q_C}}\right]\ge0 . \tag{2}
$$

Terms with zero mass contribute zero. This follows by subtraction. For partitions generating the two full slice sigma algebras their limit is $h_t$ by convergence of conditional densities and the square-root inequality. One may use the gauge quotient if the partitions resolve all orbits, since independent gauge transformations at the two slices leave both densities invariant. Include global winding information. Do not equate the plaquette traces alone with the full orbit.

The analytical target is a bound on the **new** dependence uncovered by finer observations after coarser ones have been fixed. One possible sufficient pair, on the same good meshes, is

$$
 h_{j_0}\le 5\cdot10^{-4},\qquad
 h_{j+1}-h_j\le 5\cdot10^{-4}(1-2^{-\gamma})2^{-\gamma(j-j_0)},\quad j\ge j_0
$$

for some $\gamma>0$. These numbers simply split the total budget. An upper bound on the entire tail also suffices.

For a concrete route split one cell on one slice at a time into children of equal **marginal** probability. The product prediction for the next sign is fair. If the true conditional mean given the current cells of both slices is $m_C$, the bracket in (2) is

$$
 1-\tfrac12(\sqrt{1+m_C}+\sqrt{1-m_C})
 =\frac{m_C^2}{2(1+\sqrt{1-m_C^2})(1+\sqrt{(1+\sqrt{1-m_C^2})/2})}
 \le \frac{m_C^2}{2}.
$$

In particular the costs are quadratic. For a resolution band with $O(2^{3j})$ binary questions per branch, an affinity-weighted mean-square prediction bound $O(2^{-(3+\gamma)j})$ per question would make the tail summable. Precision bits and global variables must be counted separately if they exceed that number. This estimate has **not** been derived from non-Abelian dynamics. The old local orientation lower bounds do not give an upper bound on this conditional prediction error reduction.

### A rigorous stopping rule at a fixed mesh

Use the normalized Frobenius distance $\|U-V\|_F/\sqrt d$ on a represented link. If the sum of these distances over both slices between any two points in one product cell is at most $r$, then $\operatorname{osc}_C\log(p/q)\le12 b r$. Indeed changing one link affects six Wilson plaquettes and the normalized trace changes by at most that link distance. The corresponding bounds survive integration of unobserved links for $p$ and each marginal. For $q$ add the two marginal bounds, each involving just its own slice.

On a cell, the conditional likelihood ratio $L=dP_C/dQ_C$ has mean one and lies between $a$ and $b'$ with $b'/a\le e^{12br}$. Integrate $(\sqrt L-\sqrt a)(\sqrt{b'}-\sqrt L)\ge0$ to get

$$
\mathbb E_{Q_C}\sqrt L\ge\frac{1+\sqrt{ab'}}{\sqrt a+\sqrt{b'}}\ge\operatorname{sech}(3br).
$$

The second inequality follows by minimizing at $ab'=1$ for fixed ratio. Hence the exact unresolved tail at that partition satisfies

$$
0\le h_t-h_j\le1-\operatorname{sech}(3br)\le \tfrac92 b^2r^2.
$$

This bound is useful only at very fine resolution. It deteriorates with the number of links for a fixed per-link precision. It supplies no mesh-uniform middle-scale estimate. The main question is whether the conditional prediction gains in (2) can be bounded there by exploiting the Wilson dynamics. Merely rewriting the partition functions as this sum does not answer that question.
