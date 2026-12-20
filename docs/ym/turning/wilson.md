# Can a color disturbance follow fluctuating links for free?

[Exact rotor](../turning.md) · [Vacuum equation](../bending/hamiltonian.md) · [Conditional rotations](../bending/thin-loops.md) · [Signed curvature](../crossing/wilson.md)

## A bound with the actual lattice vacuum

Work at fixed spacing with the continuous-time cubic $SU(2)$ Hamiltonian on a periodic spatial box of side at least five. Use radius-two links and the earlier convention $H/\kappa=-\Delta-bW$ with $W$ the sum of plaquette half-traces, $b\ge0$. Let $\psi>0$ be the smooth ground state, $\rho=\psi^2$ its normalized Haar density, and $\xi_i=X_i\log\rho$ the logarithmic derivatives on an individual link. We use $X_i U=T_i U$ in a unit frame, so $X_i R=J_iR$ for $R=\mathrm{Ad}(U)$, with $J_i$ the generator of the three-dimensional vector product.

One ingredient from [the one-link vacuum calculation](../bending/gauss-cost.md) is

$$
X_i^2\log\rho\ge-A,\qquad A=\sqrt{2b}.
$$

Indeed $|X_i^2 W|\le1$ because exactly four faces meet the link. Twice differentiating the log-vacuum equation along the isometric flow and evaluating at a minimum of $X_i^2\log\psi$ gives $2(X_i^2\log\psi)^2\le b$ there.

Let $h_x(U)$ be an adjoint vector at site $x$. It may depend on **every link**, including the ones it is transported along. Multiple copies are permitted. With expectations against $\rho$ and one orientation per edge define

$$
Q=\mathbb E\sum_x |h_x|^2,\quad
D=\mathbb E\sum_{e=(x,y)}|h_x-R_e h_y|^2,\quad
E=\mathbb E\sum_{e,i,x}|X_{e,i}h_x|^2,\quad
M=6Q .
$$

Write $d=D/M$, $e_*=E/M$ for $Q>0$. We obtain

$$
\boxed{1-d\ \le\ \sqrt{2e_*}+
\sqrt{d/2}\left(2\sqrt{e_*}+\sqrt{3A}\right).}
$$

In particular either $e_*>1/4$ or $d>1/[100(1+A)]$. The constants here are conservative. There is no spatial-volume factor. This is a comparison of two positive costs measured in the same quantum vacuum.

## Differentiate the mismatch

For one oriented edge abbreviate $v=h_x$, $y=R_e h_y$, $r=v-y$, $p_i=X_i h_x$ and $q_i=R_e X_i h_y$. Then $X_i r=p_i-q_i-J_i y$. Skew symmetry gives

$$
\langle J_i v,J_i y\rangle+X_i\langle J_i v,r\rangle
=\langle J_i y,p_i\rangle-\langle J_i v,q_i\rangle .
$$

Integrate by parts in Haar measure with weight $\rho$. Sum over links and directions, using $\sum_i J_i^\top J_i=2I$. The exact identity is

$$
M-D=\mathbb E\sum_{e,i}
\left[\langle J_i y,p_i\rangle-\langle J_i v,q_i\rangle
+\xi_i\langle J_i v,r\rangle\right].
$$

For complex disturbances use real parts throughout. The first two terms together are at most $\sqrt{2ME}$ by Cauchy–Schwarz. For the last term $J_i v$ may be replaced by $J_i(v+y)/2$ since $\langle J_i r,r\rangle=0$. The norm of the cross product by $\xi$ is $|\xi|$, and $|v+y|^2/4\le(|v|^2+|y|^2)/2$. Thus the last term is at most $Z\sqrt{D/2}$ with

$$
Z^2=\mathbb E\sum_{e,i}\xi_i^2 (|v|^2+|y|^2).
$$

Write $F=|h_x|^2+|h_y|^2$ on the edge. Integrating the derivative of $\xi_i F\rho$ gives $\mathbb E(\xi_i^2 F)=-\mathbb E[(X_i\xi_i)F+\xi_i X_i F]$. The curvature inequality bounds the first sum by $3AM$. The second is bounded by $2Z\sqrt E$ by Cauchy–Schwarz. Therefore $Z^2\le3AM+2Z\sqrt E$. With $z=Z/\sqrt M$ we have $z\le 2\sqrt{e_*}+\sqrt{3A}$, proving the displayed inequality. The [Lean module](../../../ym/lean/ym_mass_gap/turning/link.lean) checks the skew algebra and consequences of the normalized bounds. Integration by parts and the geometric estimates here are paper arguments.

## Two different applications

**An additional adjoint probe.** Give a mobile color vector hopping coefficient $\tau>0$. The ground-state transform of the gauge Hamiltonian plus the covariant graph Laplacian gives the form $\kappa E+\tau D$ on $h\psi$. The preceding alternatives give the [bound](../../../ym/lean/ym_mass_gap/turning/link.lean#L83)

$$
\frac{\kappa E+\tau D}{Q}\ge
6\min\left(\frac{\kappa}{4},\frac{\tau}{100(1+\sqrt{2b})}\right)>0.
$$

This is a fixed-cutoff probe energy relative to the vacuum without the probe. It includes a possible short-distance energy cost associated with adding color. No statement about a physical continuum particle follows.

**A fluctuation of the pure gauge field.** Instead take a smooth invariant scalar reading $f$ and use three adjoint copies at every site, one for each outgoing link. The color components of each copy are the three $X_i f$ on that link. They transform in the adjoint at its source. In the product frame,

$$
Q=\mathbb E|\nabla f|^2,\qquad
E=\mathbb E\left(\|\nabla^2 f\|^2+\tfrac12|\nabla f|^2\right).
$$

To see the second equation, split the ordered derivatives $X_iX_jf$ into symmetric Hessian and antisymmetric half-bracket. Mixed links commute, and the same-link antisymmetric squares sum to $|\nabla f|^2/2$. Consequently the first and second unnormalized moments of the vacuum-subtracted Hamiltonian satisfy

$$
N=\kappa Q,\qquad P=\kappa^2 E+\mathcal V[f]=6\kappa N e_*+\mathcal V[f].
$$

There is no hopping term in this identity. The [result for the pure gauge field](../../../ym/lean/ym_mass_gap/turning/link.lean#L98) is therefore

$$
d\le \frac{1}{100(1+\sqrt{2b})}
\quad\Longrightarrow\quad
\frac{\mathcal V[f]}{N}<\frac{P}{N}-\frac32\kappa .
$$

For a fixed $b$, if $d$ tends to zero then the full trade-off forces $\liminf e_*\ge1/2$. The positive part of $P/N$ then costs at least $3\kappa$ asymptotically. The same conclusion holds when $b$ varies if $(1+\sqrt{2b})d\to0$. This improves on [the earlier $8\kappa/9$ cost](../crossing/wilson.md) specifically for nearly transported gradients.

A useful falsification test is now concrete. For the same filtered scalar reading measure $d$, $P/N$ and the signed curvature contribution. A soft mode with a nearly transported gradient must pay for that alignment through a large negative vacuum contribution. A soft mode with large $d$ requires a different argument. Preventing both escapes uniformly in physical units is open.

## Check

Run `uv run python ym/experiments/turning/rotor.py` from `math` with NumPy. The second test uses one nonuniform link with weight proportional to $\exp(\beta a\cdot Rw)$, fixed unit $a,w$ and $v=a+lRw$. Haar gives a uniform cosine in $[-1,1]$. The score term integrates to $\beta\mathbb E[1-(a\cdot Rw)^2]$. It is essential for the identity. This checks signs and factors on an analytic family, independently of any simulation of the Wilson vacuum.
