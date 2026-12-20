# How much Euclidean time does a mass measurement need?

[Lean proof](../../ym/lean/ym_mass_gap/windows.lean) · [Unfolded checks and example](../../ym/lean/ym_mass_gap/windows/statement_audit.lean) · [Wilson calculation](angular.md) · [Full target](../../ym/lean/wightman/physical_decay.lean#L23)

**Two positive spectra give exactly the same first 100 measurements at spacing $10^{-4}$. At time 14 the gapless reading is at least 1,024 times the gapped one.** Both have the same $t^{-8}$ leading singularity and both obey the radial monotonicity bound. Neither has a vacuum atom. This [example](../../ym/lean/ym_mass_gap/windows/statement_audit.lean#L43) uses exact real numbers.

The question this answers is how much information early measurements contain under spectral positivity and a short-distance growth bound. We deliberately allow the spectra to change with the grid. This models what could be inferred from each finite set of observations alone. The following are scalar spectral results. They omit the Yang–Mills dynamics, locality of the fields and translation Ward identities.

## The scale that separates two outcomes

Take the candidate threshold to be one in the chosen energy units. At spacing $h=1/D$, a state of energy $E$ has one-step factor $z=e^{-hE}$. We compare exact, consecutive measurements at $h,2h,\ldots,Kh$.

| Number of samples | What the equations allow |
| --- | --- |
| $K^2h\to0$ | There are pairs agreeing on the whole grid and converging at every fixed $t>0$ to $e^{-t}/t^8$ and $1/t^8$. |
| $K^2h$ bounded | The agreement can still hide a fixed positive fraction of the $1/t^8$ signal. The fraction can depend on the bound. |
| $K^2h\to\infty$ | If one law has a gap of at least one and a uniform $t^{-8}$ growth bound up to time one, agreement forces the other law's weight below energy $1/2$ to vanish. |

Here weight means spectral mass damped at the first positive time, with no division by the total mass. On $0\le E\le1/2$ the damping is between $e^{-h/2}$ and one. The last line concerns a **fixed amount** of hidden weight below a separated threshold. No finite grid rules out an arbitrarily small extra component. The result gives the order $\sqrt D$ in the number of exact samples. It gives no numerical stability at that order.

## Constructing the misleading data

Use $K\ge1$, the Chebyshev extrema $u_i=\cos(i\pi/K)$ for $0\le i\le K$, and

$$
 x=4e^h-3,\qquad z_i=\frac{3+u_i}{3+x},\qquad E_i=-\frac{\log z_i}{h}.
$$

Every $E_i\ge1$ and $E_0=1$. Evaluate the Lagrange basis at $x>1$ and call the resulting weights $w_i$. For every $0\le j\le K$, extrapolating the polynomial $((3+u)/(3+x))^j$ gives $\sum_i w_i z_i^j=1$. The [alternating signs](../../ym/lean/ym_mass_gap/windows/weights.lean) imply $\sum_i|w_i|=T_K(x)$. Write $p_i=\max(w_i,0)$, $q_i=\max(-w_i,0)$ and

$$
 c=\sum_i q_i=\frac{\cosh(K\operatorname{arcosh} x)-1}{2},\qquad
 \sum_i p_i=1+c.
$$

Move the negative terms to the other side. The [two readings](../../ym/lean/ym_mass_gap/windows/radial.lean) are

$$
 H(t)=\frac{\sum_i p_i e^{-E_i t}}{(1+c)t^8},\qquad
 L(t)=\frac{1+\sum_i q_i e^{-E_i t}}{(1+c)t^8}.
$$

The term $e^{-Et}/t^8$ is the Laplace transform of the density $(s-E)^7/7!$ on $s>E$. Thus even the constant in the numerator of $L$ yields a continuous spectrum extending to zero. There is no stationary atom. Both $t^8 H(t)$ and $t^8 L(t)$ decrease weakly from one. The [bounds](../../ym/lean/ym_mass_gap/windows/resolution.lean#L18) are

$$
 \frac{e^{-t}}{1+c}\le t^8 H(t)\le e^{-t},\qquad
 \frac1{1+c}\le t^8 L(t)\le1,\qquad
 (K\operatorname{arcosh} x)^2\le16K^2h\quad (h\le1/2).
$$

They prove the first two rows. At $K=100$ and $h=10^{-4}$ we have $K^2h=1$. At $t=14$ the ratio is at least $2e^{14}/(1+\cosh 4)\ge 1024$.

There is also a [finite-norm construction](../../ym/lean/ym_mass_gap/windows/spectra.lean) with common profile $(1+t)^{-2}$ in place of $t^{-8}$. Mix both with the same line at energy $1/h$ of weight $w=1/(1+\log D)$. They agree at zero as well. The common one-step loss is at least $w(1-e^{-1})$. It dominates $D^{-\epsilon}$ for **every** fixed $\epsilon>0$, even though the added weight vanishes. The two macroscopic [limits](../../ym/lean/ym_mass_gap/windows/resolution.lean#L50) are still different if $K^2h\to0$. This is precisely why a large one-step loss of a raw signal can coexist with a zero threshold. It makes no claim that these examples satisfy the Wilson link inequalities for all observables.

## Resolving the other side of the scale

For a positive Laplace correlation $C(t)$ write $\mu$ for the image of $e^{-hE}d\sigma(E)$ under $E\mapsto e^{-hE}$. The finite measure has moments $m_j=C((j+1)h)$. The proof works directly for finite positive measures on $[0,1]$. A raw periodic thermal trace may have transfer eigenvalue **ratios above one**. One must justify passing to the one-sided representation before using this argument. The [periodic square test](twoway.md) treats both directions explicitly under its trace hypotheses.

The local research note on the reflected Chebyshev walk already suggested $T_n(2e^h z-1)$ as an amplifier. For $E\ge1$ its absolute value is at most one. For $E\le1/2$ it is at least $\cosh(n\sqrt h)$. A direct estimate against total spectral mass can cost $O(h^{-8})$. We can remove this factor using a divided difference. Define

$$
 B_n(z)=T_n(2z-1),\qquad
 Q(z)=\frac{h}{e^h-z}\left(1-\frac{B_n(z)}{B_n(e^h)}\right),\qquad
 P(z)=(6Q(z))^9\left(1+T_n(2e^h z-1)\right).
$$

The apparent pole cancels exactly. For $\cosh(n\sqrt h)\ge2$ and $0<h\le1/2$, the [damping proof](../../ym/lean/ym_mass_gap/windows/damping.lean) gives $0\le Q(z)\le2h/(e^h-z)$ on $[0,1]$ and $Q(z)\ge1/6$ on $[e^{-h/2},1]$. Hence $P$ is nonnegative, has degree at most $10n$, and keeps the amplification at low energies.

The ninth power is chosen for a summable bound. On $[0,1]$,

$$
 \left(\frac{2h}{e^h-z}\right)^9
 \le 2\cdot 8^9 h^9\sum_{j=0}^{D-1}(j+1)^8 z^j.
$$

To see it, put $m=\lfloor1/(4(e^h-z))\rfloor$. On $m\le j\le2m<D$, Bernoulli's inequality gives $z^j\ge1/2$. This supplies $m+1$ terms of sufficient size. Integrating the right side costs at most $2\cdot 8^9 B$ if $((j+1)h)^8 m_j\le B$ up to time one. This ordinary growth estimate is an additional input for the reference law. Only the signed measurement uses the early grid alone.

Write $P(z)=\sum_{j=0}^{10n}p_j z^j$ and $S=\sum_j p_j m_j$. The same coefficients satisfy the following [two bounds](../../ym/lean/ym_mass_gap/windows/stress.lean#L18).

$$
 \begin{aligned}
 (1+\cosh(n\sqrt h))\,\mu([e^{-h/2},1])&\le S &&\text{for every positive law on }[0,1],\\
 S&\le 4\cdot48^9 B &&\text{for a gapped law with the stated growth.}
 \end{aligned}
$$

The large numerical constant is a proof bound. If $10n+1\le K$ and the readings agree, use the lower estimate for one spectrum and the upper estimate for the other. Taking $n=\lfloor(K-1)/10\rfloor$ yields the last row of the table. No accuracy estimate for rounded data follows. Independent errors in a signed sum can be amplified enormously.

## What would actually advance the mass-gap proof?

For the same test, the [finite inequality](../../ym/lean/ym_mass_gap/windows.lean#L28) at integer physical times is

$$
 C(1+j)\le \frac{S}{1+\cosh(n\sqrt h)} + e^{-j/2} C(1),\qquad j\ge0.
$$

This suggests testing a concrete signed observable. Choose, for example, $n$ of order $\sqrt D\log\log D$ at large $D$. The measured interval then shrinks to zero. A uniform bound on $S$, or even $S=o(1+\cosh(n\sqrt h))$, would give exponential decay of the selected scalar correlation after taking compatible limits. The [sequence theorem](../../ym/lean/ym_mass_gap/windows.lean#L68) makes the choices before the measures. It assumes the estimate and convergence of the fixed physical readings.

The outstanding dynamical work is to control this signed combination of the correctly identified, reflected stress data. Positivity supplies the lower estimate. Using the gapped comparison law's upper estimate for Yang–Mills would assume the desired threshold. The [angular estimate](angular.md) deals with changes of the links in a raw observable. It does not bound the signed measurement after propagation. No identification of these scalar examples with a quantum gauge theory, or derivation of the [common rate for all field words](../../ym/lean/wightman/physical_decay.lean#L23), has been made.

~~~sh
checks/run.sh ym_mass_gap.windows ym/lean/ym_mass_gap/windows
~~~
