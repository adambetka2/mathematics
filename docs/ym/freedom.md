# What lets a disturbance of the vacuum be cheap?

20 December 2026 · [Price and anomaly](../quantum/anomaly.md) · [Electric and magnetic parts](compensation.md) · [Color cost](bending/color-cost.md) · [Lean](../../ym/lean/ym_mass_gap/freedom.lean) · [Experiments](../../ym/experiments/freedom) · [Data](../../ym/data/freedom)

**Answer proposed here.** A disturbance can be spread over a large region at vanishing cost only if the vacuum offers it a *freedom*: a continuous change that nothing local resists. Pure gauge theory has two candidates. Electromagnetism offers the **shift** of its electric flux. A scale-invariant theory offers **rescaling**. The commutator removes the first at the level of the equations and drives the running that removes the second. The mass gap says that neither comes back at long distance. That last sentence is open.

Three things are established below, with different status. Two exact laws and their finite-dimensional core are in Lean. A solvable model and lattice runs test the laws. The classification of freedoms is an explanation, not a theorem.

## 1. Definitions

Work in a spatial box of side $R$ with a regulator. Let $H$ be the Hamiltonian on gauge-invariant states with vacuum $\Omega$.

* **Disturbance.** An eigenstate orthogonal to $\Omega$ that local gauge-invariant readings can create. This excludes the [center flux sectors](bending/local-flux.md).
* **Cost.** $E(R)$ is the lowest energy of a disturbance above the vacuum. Put $z(R)=R\,E(R)$. This is a pure number. Dimensional analysis makes it constant when nothing sets a length.
* **Gap.** $\liminf_{R\to\infty}E(R)>0$. Equivalently $z$ eventually grows at least linearly. Passing from boxes to infinite volume needs its own argument.
* **Price of size.** $\mathcal P(R)=dz/d\log R$. Zero price means a disturbance can be enlarged for free.
* **Running.** $r(R)=d\log g/d\log R$, where $g(R)$ is the dimensionless coupling at the scale of the box.
* **Commutator work.** Use the canonical field $Y=A/g$. Its magnetic field is $B=B_1+gB_2$ with $B_1=dY$ linear and $B_2=Y\wedge Y$ quadratic. Set $W=R\int\langle B,gB_2\rangle$. For an Abelian group $W=0$ as an operator.
* **Excess.** $\Delta X=\langle X\rangle_{\rm disturbance}-\langle X\rangle_\Omega$. Both expectations use the same regulator, so the vacuum part cancels exactly.
* **Axis meter.** On a region of side $R$,
$$
 w(R)=R^2\min_{n\ne0}\frac{\sum|\nabla n|^2}{\sum|n|^2},\qquad
 \nabla_i n(x)=\operatorname{Ad}_{U_{x,i}}n(x+\hat i)-n(x),
$$
over all color fields $n$, with free ends. The minimizer may depend on the whole configuration. The number is gauge invariant. It is zero exactly when the region carries a covariantly constant color axis. For an Abelian group it is always zero.

## 2. Exact laws

**Balance.** In every eigenstate, and hence for every excess,
$$
 \boxed{\;2(\Delta K-\Delta U)=\Delta W\;}                                  \tag{1}
$$
where $K$ and $U$ are the electric and magnetic energies in units of $1/R$.

*Proof.* Let $D=Y\cdot\partial_Y$ rescale the field. Then $[K,D]=2K$ and $[U,D]=-Y\cdot\partial_Y U=-(2U+W)$, because $U$ is the square of $B_1+gB_2$ and the second term has one extra power of $Y$. An eigenstate gives $[H,D]$ mean zero. ∎ [excess_balance](../../ym/lean/ym_mass_gap/freedom.lean#L68) checks this for operators on an invariant core. The commutator with $D$ is an input there. It is the calculation just given, valid for finitely many field modes. On group-valued links $B$ is not a polynomial and [the electric and magnetic split](compensation.md#1-two-exact-identities) replaces $W$ by $2(K-U)$.

**Price.** At a fixed number of modes, $z$ depends on size only through $g$, and Feynman–Hellmann gives $dz/d\log g=\Delta W$. Therefore
$$
 \boxed{\;\mathcal P=\frac{dz}{d\log R}=r(R)\,\Delta W\;}                    \tag{2}
$$
**The price of size is the running times the excess work of the commutator.** See [price](../../ym/lean/ym_mass_gap/freedom.lean#L91). In the continuum the left side divided by $R$ is the [integrated trace anomaly](../quantum/anomaly.md#1-where-the-anomaly-enters). Equation (2) says what the anomaly is made of. Changing $R$ at a fixed number of modes also changes the resolution, so the continuum form needs the renormalized trace as discussed there.

**Leak.** Let $E$ obey Gauss's law and let $n$ be any color field. The flux of $E$ along $n$ out of a region $S$ is
$$
 \boxed{\;\Phi_n(\partial S)=\sum_{e\subset S}\langle\nabla n,E\rangle_e,\qquad
 |\Phi_n|^2\le\Big(\sum_{e\subset S}|\nabla n|^2\Big)\Big(\sum_{e\subset S}|E|^2\Big).\;} \tag{3}
$$
See [leak](../../ym/lean/ym_mass_gap/freedom.lean#L166) and [leak_bound](../../ym/lean/ym_mass_gap/freedom.lean#L193). Flux along an axis is conserved where the axis is covariantly constant. Where it turns, the gauge field itself absorbs or supplies flux. With the best axis the first factor is $wR^{-2}\sum|n|^2$. So $\sqrt w$ bounds the share of the flux that can be lost across a region of its own size. Equation (3) concerns an axis and a field in the same configuration. Using it with a smoothed axis is an interpretation.

## 3. Tests where the answer is known

**The sign is not automatic.** Keep the fields on a three-sphere that are constant in the left-invariant frame. For $SU(2)$ the field is a $3\times3$ matrix $Y$ with $B=2Y-g\operatorname{cof}Y$. We solve for the gauge-invariant states of spin zero.

| $g$ | $z$ | $\Delta K$ | $\Delta U$ | $\Delta W$ |
|---:|---:|---:|---:|---:|
| commutator off | 4.0000 | 2.0000 | 2.0000 | 0 |
| 0.1 | 3.9700 | 1.9700 | 2.0000 | −0.0599 |
| 0.3 | 3.7307 | 1.7305 | 2.0001 | −0.5392 |
| 1 | 1.4478 | 0.8688 | 0.5790 | 0.5796 |
| 2 | 3.1159 | 2.4750 | 0.6409 | 3.6683 |
| 5 | 7.3180 | 4.9455 | 2.3725 | 5.1461 |

Law (1) holds to $5\cdot10^{-6}$ of $z$ or better. The commutator **lowers** the cost at weak coupling and raises it at strong coupling. The rows at $g\le0.3$ follow the state near $Y=0$. This truncation has a second well at $Y=2/g$, a gauge copy whose zero-point energy the truncation gets wrong, so the range between 0.3 and 1 is not used.

**A classically free direction has a quantum price.** On $|x|,|y|<L$ compare three Hamiltonians with the same flat directions.

| $L$ | $-\Delta$ | $-\Delta+x^2y^2$ | the same with its zero-point energy cancelled |
|---:|---:|---:|---:|
| 4 | 0.308 | 1.109 | 0.205 |
| 8 | 0.077 | 1.108 | 0.044 |
| 12 | 0.034 | 1.108 | 0.019 |

The third adds $x\sigma_1+y\sigma_3$, a supersymmetric partner term. The same cancellation gives the supersymmetric matrix model a [continuous spectrum](https://arxiv.org/pdf/hep-th/0101126) (de Wit, Lüscher and Nicolai, 1989). Moving along $x$ tightens the partner $y$, whose zero-point energy grows like $|x|$. That energy is the price. The classical potential is the same in the last two columns.

**Axis meter on the lattice.** Wilson $SU(2)$ fields smoothed by gradient flow to width $R/4$ per axis, boxes of $R$ sites per side. Lattices $16^4$ and $10^5$, 8 to 12 configurations. Errors are statistical, without an autocorrelation analysis.

| | $R=3$ | 4 | 5 | 6 | 8 |
|---|---:|---:|---:|---:|---:|
| 4D, $\beta=2.3$ | 1.85(5) | 2.56(6) | | 4.56(4) | 7.20(14) |
| 4D, $\beta=2.4$ | 1.38(3) | 1.78(6) | | 2.89(7) | 4.31(9) |
| 4D, $\beta=2.5$ | 1.09(3) | 1.24(4) | | 1.73(6) | 2.46(6) |
| 4D, $\beta=10$ | 0.093(2) | 0.080(2) | | 0.077(2) | 0.078(3) |
| 5D, $\beta=3$ | 0.245(2) | 0.149(2) | 0.102(1) | | |
| 5D, $\beta=2$ | 0.603(9) | 0.365(6) | 0.256(2) | | |
| Electromagnetism | 0 | 0 | 0 | 0 | 0 |

The commutator is the same in four and five dimensions. The axis is lost with distance in one and recovered in the other. At $\beta=10$ the running is almost switched off on these lattices and $w$ stays flat. Its fall from $R=3$ to 4 measures the lattice artifact.

The length where $w=2$ is 3.23(6), 4.44(10) and 6.82(11) sites at $\beta=2.3,2.4,2.5$. Multiplied by the [published](https://arxiv.org/pdf/hep-th/9812187) $a\sqrt\sigma=0.369,0.266,0.188$ this is 1.19, 1.18 and 1.28. A single physical length fits to about 8%. The last value is high by more than its statistical error. The threshold 2 is a convention.

The ratio of $w$ to the flow coupling $t^2\langle E\rangle$ stays between 15 and 21 in all runs. So $w$ is a geometric reading of the usual running coupling. It is not independent evidence for a gap. Earlier work studied [the lowest modes of the adjoint covariant Laplacian](https://arxiv.org/abs/hep-lat/0504008) on whole lattices and found them strongly localized.

## 4. Does the theory explain the two requirements?

### Why the price grows with size in four dimensions

By (2) a price needs two factors. Both come from the commutator.

1. **The gluon carries the charge it responds to.** Charge alone screens, as in electromagnetism with charged matter. The gluon also has spin, and its spin response has the opposite sign. The two contributions to the running are $-\tfrac13$ and $+4$, total $\tfrac{11}3$. The coupling therefore grows with size.
2. **The disturbance must do work against the commutator.** It cannot move one color without tightening the others.

Dimension decides which way the first factor points. In five dimensions the coupling has units of length and its dimensionless strength falls like $1/R$. The same commutator then fades with distance. Four dimensions is where the classical theory has no length and the quantum response alone sets the direction.

**Raw links.** Asking how unlikely a flat region is counts every mode down to the cutoff. That number is about $(R/a)^4$ in any theory, so electromagnetism looks expensive. It measures resolution. The excess in (1) subtracts the vacuum exactly, and for free electromagnetism it is zero at every cutoff with no smoothing. This replaces the smoothed probability suggested earlier.

**What this does not give.** The model shows $\Delta W<0$ at weak coupling. Growth of the price is not a consequence of noncommutation alone. Its sign at large $R$ in the full theory is the dynamical question.

### Does every cheap disturbance need an almost Abelian region?

**No. The requirement was misstated.** Maximally supersymmetric Yang–Mills in four dimensions has no running and no gap in its scale-invariant vacuum, with a full commutator. Its disturbances are cheap because enlarging them is free, with no Abelian region. The correct requirement is weaker.

> Every arbitrarily cheap disturbance uses a freedom of the vacuum.

The reason is local. Spread a fixed disturbance over a region of size $R$ and let $R$ grow. Each small part of the region is then changed less and less. If the total change stays real while each part looks like the vacuum, the parts must differ by something the vacuum does not resist.

| Vacuum | Electric flux shift | Rescaling | Other continuous freedom | Gap |
|---|---|---|---|---|
| Electromagnetism | free | free | | no |
| $SU(2)$, 5D, weak coupling | returns at long distance | returns | | none expected |
| Maximally supersymmetric, 4D | removed | free | | no |
| Seiberg–Witten, 4D | returns, carried by the scalar's color axis | returns | | no |
| Yang–Mills with massless quarks | removed | removed | chiral rotation, hence pions | no |
| Compact $U(1)$, strong coupling | removed by monopoles | removed | | yes |
| $SU(2)$, 4D, strong coupling | removed | removed | | [yes](../../ym/README.md) |
| Pure $SU(2)$, 4D, continuum | removed at short distance | removed at short distance | none | **open** |

Two rows guard against shortcuts. Massless quarks keep the commutator, the running and confinement, and the vacuum is still gapless. Compact $U(1)$ has $w=0$ everywhere and is gapped, because a photon needs the magnetic flux to be conserved as well.

**Why pure Yang–Mills has no shift freedom to begin with.** In electromagnetism one can add a constant to the flux, by any amount. That is a [continuous symmetry](https://arxiv.org/abs/1412.5148) acting on lines, and the photon is its wave. For $SU(N)$ the commutator leaves only the center. A shift by one of $N$ values cannot be spread gradually. Equation (3) shows the mechanism. The field carries color, so flux along any axis leaks into the field itself. The lattice table shows how soon. With the usual $\sqrt\sigma\approx440$ MeV, $w=2$ is reached near half a fermi. There the leak allowed by (3) is of order the flux.

**Status of the classification.** It covers the known mechanisms. No theorem says that a gapless relativistic vacuum must have one of them. The entries for supersymmetric theories, massless quarks and five dimensions are standard results or simulations, not proofs in this repository.

## 5. What remains to prove

1. **No axis returns.** There are $w_0>0$ and $R_1$ with $w(R)\ge w_0$ in the smoothed vacuum for all $R\ge R_1$, uniformly in the cutoff. This excludes the five-dimensional row. It must use four dimensions. A composite field of the vacuum could in principle supply the axis that the scalar supplies in Seiberg–Witten theory.
2. **No scale freedom returns.** $w$ has no plateau as $R$ grows. This excludes a fixed point.
3. **The bridge.** Statements 1 and 2 imply $\liminf_{R\to\infty}E(R)>0$. This is the hard part. The massless-quark row shows that it must use the absence of any other continuous symmetry. Nothing here proves it.

Bounding $z$ from below by a multiple of $R$ is the gap itself, so it is not listed as progress. Boundedness of the return length $b_*$ of the stress pair has the same status, since $b_*\to10/\Gamma$ with $\Gamma$ the stress threshold.

The first statement is the natural next target. The [color uncertainty bound](bending/color-cost.md) already forbids a cheap axis at the lattice scale. Its proof uses two plaquettes and does not see the dimension, so it cannot be the argument at scale $R$.

## Reproduce

```sh
uv run python -B ym/experiments/freedom/laws.py
(cd ym/experiments/freedom && xargs -P 5 -L 1 uv run python -B axis.py < jobs.txt)
./verify.sh ym-freedom
```

The lattice runs take about ten minutes on eight cores. Rerunning the five-dimensional $\beta=2$ job from the saved script reproduced the stored values.
