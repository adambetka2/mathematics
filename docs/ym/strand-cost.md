# A signed cost that survives integrating a Wilson column

[Conditional screening](strand.md) · [Vacuum question](vacuum.md) · [Formalized steps](../../ym/lean/ym_mass_gap/strand/cost.lean)

## 1. The nonlinear estimate

This is a **paper derivation** at finite cutoff. Select the packing of one quarter of the spatial links in [the window calculation](strand.md#1-statement-and-scope). Keep all remaining links, including temporal links, fixed. For one deleted column of even time length $N\ge4$, write $q_i\in S^3$ for the selected SU(2) link, $v_{ia}\in S^3$ for its four oriented staples, $H_i=\sum_{a=1}^4 v_{ia}$ and $R_i$ for the real orthogonal transport from the next time to the current one. Indices are cyclic. Drop constants independent of the spectator history and use probability Haar. Define
$$
 Z(H,R)=\int\exp\left[b\sum_i(H_i\cdot q_i+q_i\cdot R_i q_{i+1})\right]\,dq,
 \qquad \Delta=\log Z(4e,I)-\log Z(H,R)
$$
where $e$ is any fixed unit vector. The bare coupling is $b>0$. Let
$$
 r_i=|H_i|,\quad A_i=16-r_i^2,\quad
 B_i=r_i r_{i+1}-H_i\cdot R_i H_{i+1},\quad D=4+6b .
$$
Each $A_i$ is the sum of the six squared staple differences. The $B_i$ measure failure of the resultant to follow the temporal transport. Neither uses the deleted link.

For **every** spectator history, including rough fields and arbitrary temporal holonomy,
$$
 \boxed{\displaystyle
 \Delta\ \ge\ \frac{b^2}{2D}\sum_i A_i+\frac{b^3}{D^2}\sum_i B_i .} \tag{1}
$$
In particular compare with the least possible classical cost of filling the column,
$$
 E_* = \min_{p_i\in S^3}\sum_i [4-H_i\cdot p_i+1-p_i\cdot R_i p_{i+1}].
$$
For $b\ge1$ the lower bound is $\Delta\ge(2b/15)E_*$. For sufficiently large $b$ and $N\ge C\log b$ the complementary bound is
$$
 \frac{2b}{15}E_*\le \Delta\le b E_*+C e^{-cN}. \tag{2}
$$
The lower bound has no volume error, no large-$b$ restriction in (1), and no assumed bulk gap. The upper error accounts for rotations in the stabilizer of a unit vector around the circle. All constants are independent of the spectator history.

For the full packing, conditional integrations multiply exactly. Thus the effective negative log density on the remaining links, relative to the all-identity history, is the unchanged temporal plaquette cost of the spectators plus $\sum_{e\in I}\Delta_e$. The classical minimum over the missing variables decomposes in precisely the same way. This gives (2) for the full cost with the upper error multiplied by the number of columns. It compares energies at fixed histories. Integrating a loose comparison of two extensive energies cannot resolve a small difference of free energies.

## 2. Why only two external directions are needed

Give each bond the kernel
$$
 K_i(q,q')=\exp b\left[\tfrac12H_i\cdot q+q\cdot R_i q'+\tfrac12 H_{i+1}\cdot q'\right].
$$
The circular integral is the trace of their product. Bound it by
$$
 Z(H,R)\le\prod_i \left[\operatorname{Tr}(K_i K_i^*)^{N/2}\right]^{1/N}, \tag{3}
$$
where the trace is of the indicated operator power. Here is a direct proof. Normalize each kernel and its transpose by the corresponding factor on the right. Maximize the circular integral over length-$N$ words in this finite alphabet. Splitting any word into equal halves, Cauchy–Schwarz on the two endpoint variables bounds it by the geometric mean of the integrals obtained by adjoining to either half its reversed transpose. For a maximizer both new words are maximizers. Choose a maximizing word with the longest run alternating a letter and its transpose, allowing cyclic shifts. Reflect a half ending with the run if its length is below $N/2$. This doubles it. Once the length reaches $N/2$, reflect an alternating half to get a completely alternating maximizer. Its integral is one.

In each alternating integral change the odd variables by $R_i$. The resulting column has identity bonds and just two alternating fields $r u,s v$, with $r=r_i$, $s=r_{i+1}$ and $rs\,u\cdot v=H_i\cdot R_i H_{i+1}$. When a length is zero choose any direction. Call its log integral per site $F(r,s,x)$ where $x=u\cdot v$. Thus it suffices to bound $F(4,4,1)-F(r,s,x)$ from below. This step keeps the seam holonomy in the correct local dot product.

## 3. A positive signed derivative

Two elementary identities suffice. First, for an untwisted ferromagnetic spin graph, suppose all external fields have nonnegative component along a unit vector $w$. The mean spin at every site has nonnegative component along $w$. Condition on the components perpendicular to $w$. The signs of the remaining components have one-body and two-body Ising couplings that are all nonnegative. Expanding $e^{J\sigma}=\cosh J+\sigma\sinh J$ for each sign character leaves only nonnegative terms after summation. The claim continues to hold if any couplings or fields are scaled down by nonnegative factors.

Second, for $a\in\mathbb R^4$ the divergence theorem on the unit ball gives
$$
 \int_{S^3} q\,e^{a\cdot q}\,dq
 = a\int_0^1 t^3\int_{S^3} e^{t a\cdot q}\,dq\,dt .
$$
The same surface area divides both sides. Write $Z_{i,t}$ for the integral with the external field and incident bonds at $i$ multiplied by $t$. The local exponent has absolute value at most $6b$, so
$$
 \frac{Z_{i,t}}{Z}\ge e^{-6b(1-t)},\qquad
 \int_0^1 t^3 e^{-6b(1-t)}\,dt\ge\frac1D.
$$
The last inequality follows by differentiating $t^4e^{-6b(1-t)}$. The bound remains true after any previous attenuations. Consequently, in any such graph with nonnegative field projections, a site with external exponent vector $h$ obeys
$$
 \mathbb E(q_i\cdot w)\ge (h\cdot w)/D .
$$
Indeed the ball identity expresses its numerator using $h$ and the neighboring spins under the attenuated law. Their projected means are nonnegative by the first identity.

At an even site take $u$ as the field direction and $w=(v-xu)/\sqrt{1-x^2}$ for $-1<x<1$. The even fields have zero projection. The odd ones have projection $bs\sqrt{1-x^2}$. The first ball integration gives exactly
$$
 \mathbb E(q_i\cdot w)= b\int_0^1 t^3\frac{Z_{i,t}}{Z}
 \mathbb E_{i,t}[(q_{i-1}+q_{i+1})\cdot w]\,dt .
$$
The neighboring external fields have not changed. The preceding one-site estimate at each neighbor yields $\mathbb E(q_i\cdot w)\ge 2 b^2s\sqrt{1-x^2}/D^2$. Vary $u$ in its plane while keeping $v$ fixed. Then $du/dx=w/\sqrt{1-x^2}$. Only half the sites vary. It follows that
$$
 \partial_x F(r,s,x)\ge b^3rs/D^2.
$$
Continuity includes both parallel and antiparallel endpoints after integration. At $x=1$ the same one-site estimate gives $\partial_r F\ge b^2r/(2D)$ and $\partial_s F\ge b^2s/(2D)$. Integrating proves
$$
 F(4,4,1)-F(r,s,x)\ge
 \frac{b^2}{4D}(32-r^2-s^2)+\frac{b^3}{D^2}rs(1-x).
$$
Sum this over (3) to obtain (1). In particular the calculation compares two actual partition integrals and retains the sign of the vacuum adjustment.

## 4. Comparison with the best classical filling

Choose $p_i$ independently and uniformly from its four staples. The mean spatial cost is $A_i/4$ and the mean temporal cost is $(16-r_ir_{i+1}+B_i)/16$. Since $0\le r,s\le4$, $16-rs\le(16-r^2)+(16-s^2)$, as follows by maximizing $r^2+s^2-rs$ on the square. Hence
$$
 E_*\le \tfrac38\sum_i A_i+\tfrac1{16}\sum_i B_i.
$$
For $b\ge1$, the two coefficients in (1) are at least $b/20$ and $b/100$. This gives the lower side of (2).

For the upper side fix a minimizing $p$. Replace the fields by $4p_i$ and replace $R_i$ by $R'_i=S_i R_i$, where $S_i$ is a rotation in the plane of $p_i$ and $R_i p_{i+1}$ carrying the latter to the former. Use identity for equal vectors and any containing two-plane for opposites. The reference law is invariant under simultaneously reversing the transverse components at every site, because $R'_i p_{i+1}=p_i$. Thus the mean change in the site exponent divided by $b$ is at most $4-H_i\cdot p_i$. For the temporal term write $R_i=S_i^{-1}R'_i$. The skew sine term in $I-S_i^{-1}$ pairs a longitudinal with a transverse component and has zero mean. The symmetric part has operator norm $1-p_i\cdot R_i p_{i+1}$. Hence Jensen applied to the ratio of the two integrals gives
$$
 \log Z(4p,R')-\log Z(H,R)\le b E_* .
$$

In frames carrying $p_i$ to $e$, the reference is an aligned column with one seam transport $O$ fixing $e$. Let $K$ be the uniform aligned kernel and $P=K^N$. Its cross bound from [the good intervals](strand.md#3-compose-the-signed-difference) is $p\le2^{-N/9}$ for sufficiently large $b$ and $N\ge2(\lceil8\log_2 b\rceil+1)$. Since $P(e,Ox)=P(e,x)$, the cross inequality gives $P(x,Ox)\ge(1-p)P(x,x)/(1+p)$. Integrate over $x$. The log difference from the untwisted reference costs at most $4p$ for $p\le1/2$. This proves (2). The bound on this last seam uses only a perfectly aligned column.

## 5. The full aligned Hessian and a relative estimate down to zero frequency

There is a sharper test of the mechanism at the aligned history. Fix $R=I$ and turn the four staples independently in a plane through $e$. Write $v_{ia}(t)=e\cos(t z_{ia})+w\sin(t z_{ia})$ with $w$ a perpendicular unit vector. Use $z$ for the scalar array of velocities. Define
$$
 Q_b(z)=\left.\frac{d^2}{dt^2}\Delta\right|_{t=0},\qquad
 Q_*(z)=\min_{p\in\mathbb R^N}
 \left[\sum_{ia}(z_{ia}-p_i)^2+\sum_i(p_i-p_{i+1})^2\right].
$$
Then, for every period under consideration and $b>0$,
$$
 \boxed{\qquad e^{-9/(2b)} Q_*(z)\le b^{-1}Q_b(z)\le Q_*(z).\qquad} \tag{4}
$$
This is a relative estimate even for frequencies approaching zero. The same calculation acts independently on the three tangent directions by orthogonal symmetry. It describes the Hessian at the aligned background. Backgrounds sampled from the fluctuating vacuum are a different problem.

**Upper bound.** In §4 take reference vectors with angles $tp_i$ in the same plane. Their reference temporal transports are plane rotations by the successive differences. They telescope to identity. There is no seam error. Differentiate the resulting inequality at the common minimum and minimize in $p$.

**Signed lower bound.** In the aligned chain put $m=\mathbb E(e\cdot q_i)$ and $C_{ij}=\mathbb E[(w\cdot q_i)(w\cdot q_j)]$. Differentiation gives
$$
 Q_b=b m\sum_{ia}z_{ia}^2-b^2\sum_{ia,jd} C_{ij}z_{ia}z_{jd}.
$$
A common rotation of every staple leaves the integral unchanged. By translation invariance $4b\sum_j C_{ij}=m$. Thus
$$
 b^{-1}Q_b=\tfrac12\sum_{ia,jd} b C_{ij}(z_{ia}-z_{jd})^2. \tag{5}
$$
The sign proof in §3 gives $C_{ij}\ge0$. At an aligned history there is an alternative check. Condition on all projections perpendicular to $w$. The transverse signs have zero field and nonnegative bond coefficients. Their correlation is $(u+v)/(1+uv)$ where $u,v$ are the products of the hyperbolic tangents of the couplings on the two paths around the cycle. This follows by the sign expansion with even degree at unmarked sites. In particular neither path detracts from the other.

Write $A$ for the adjacency matrix of the time circle and $G=(6I-A)^{-1}$. Completing the square in the definition of $Q_*$ gives (5) with $b C$ replaced by $G$, since $G\mathbf1=\mathbf1/4$. We will bound $b C$ from below by a positive path sum. For each $n$ put
$$
 L_n=\left(\frac{6b}{6b+4+2n}\right)^{n+1}.
$$
Entrywise,
$$
 b C_{ij}\ge\sum_{n\ge0} L_n\frac{(A^n)_{ij}}{6^{n+1}}. \tag{6}
$$

To prove this, add $h w$ to the exponent field at $j$, $h>0$. Compute the unnormalized mean of $q_i\cdot w$ by the ball identity. At each visit to a vertex take either its transverse source, terminating the path, or a bond times the mean at a neighbor, continuing the path. The current vertex attenuates all incident factors by a new $t\in[0,1]$ in the remaining integral. The chosen outgoing coefficient is evaluated **before** this attenuation. Every discarded remainder at finite depth is nonnegative by the sign argument. A walk of length $n$ terminating at $j$ contributes the bare factor $b^n h$. Each previous attenuation contributes beyond its volume factor $t^3$ at most $2n$ additional powers of $t$, from subsequent incident steps and the terminal field. This bound allows repeated visits. The final partition integral divided by the original tilted one is at least
$$
 \prod_{\ell=0}^n e^{-(6b+h)(1-t_\ell)}
$$
by successive scaling. Each integral therefore pays at least $1/(4+2n+6b+h)$ by differentiating $t^{4+2n}e^{-(6b+h)(1-t)}$. Divide by $h$, let $h$ decrease to zero for a finite depth, then increase that depth. The normalized derivative at zero is $C_{ij}$ by transverse symmetry. This proves (6).

**Uniform absolute error.** Each row of $A^n$ sums to $2^n$. The deficit of the right side of (6) from $G$ in row sum is at most
$$
 \sum_{n\ge0}\frac{3^{-n}}6(1-L_n)
 \le \sum_{n\ge0}\frac{3^{-n}}6\frac{(n+1)(n+2)}{3b}
 =\frac{3}{8b}.
$$
As the row mass of $bC$ is at most $1/4$, this gives $\sum_j|b C_{ij}-G_{ij}|\le3/(4b)$, independently of $N$. An absolute error alone would swamp the softest modes.

**Relative error.** Let $H_n$ denote the form (5) with $bC$ replaced by $A^n/6^{n+1}$. Its summands are nonnegative, $Q_*=\sum H_n$, and (6) gives $Q_b/b\ge\sum L_n H_n$. For $Q_*>0$ regard $H_n/Q_*$ as probabilities. Their mean of $(n+1)(n+2)$ is at most $27/2$. Here is the full frequency calculation.

* On the part of $z$ with zero sum over the four staples at each time, the weights are proportional to $3^{-n}$. The indicated mean is $2(3/2)^2$.
* On the means of the four staples take a real orthonormal eigenbasis of $A/2$. At eigenvalue $\rho\in[-1,1)$ the weights are proportional to $3^{-n}(1-\rho^n)$. The mode $\rho=1$ contributes nothing. Write $a=3/2$ and $d=(1-\rho/3)^{-1}$. Differentiating the geometric series twice gives mean $2(a^3-d^3)/(a-d)=2(a^2+ad+d^2)\le27/2$.

These subspaces are orthogonal for every $H_n$, so the bound holds for their mixture. Since $L_n\ge\exp[-(n+1)(n+2)/(3b)]$, Jensen proves (4). The zero form case follows from (5) and the upper bound.

**Physical interpretation.** For a common angle at time $i$ with Fourier frequency $k$, the coefficient of $Q_*$ per squared common angle is $4(1-\cos k)/(3-\cos k)$. In particular it vanishes quadratically. The column has a real restoring force for relative motion but its aligned response cannot supply a frequency-independent cost for coherent motion. The example is a Hessian of a conditional action. It is not a construction of a massless physical state. A proof of a mass gap still needs the interaction of those motions on the fluctuating remaining field.

## 6. Coherent motions in the actual four-dimensional packing

The staple velocities in §5 have a realization on the lattice. Set all temporal links to identity. At time $i$ set all retained spatial links in direction 1 to $\exp(t z_i w)$, with $w$ a unit imaginary quaternion. Set the other retained directions to identity. The four staples at each deleted link in direction 1 are exactly $\exp(t z_i w)$. At every other deleted link they are identity. This uses the property that none of the other three edges in those faces is deleted.

Let $\mathcal H$ denote the Hessian of the full effective negative log density along this curve. With $L^3$ spatial sites, exactly $L^3/4$ links in each direction per time are integrated. Thus
$$
 \frac{\mathcal H}{b L^3}
 =\frac34\sum_i(z_i-z_{i+1})^2 +\frac{Q_b(z)}{4b},
$$
where $Q_b$ repeats $z_i$ on all four staples. Using $p_i=z_i$ in (4), the right side is between $3/4$ and one times the first difference energy. A time-independent angle has exactly zero cost, including at finite amplitude. In fact an entire retained straight spatial cycle has trace $2\cos(L t z)$, so generic such histories are gauge inequivalent to identity. For a normalized first Fourier mode the quadratic cost in this normalization is of order $N^{-2}$.

Now choose two perpendicular imaginary units $w_1,w_2$ and set the first two spatial directions to the time-independent values $U=\exp(x w_1)$ and $V=\exp(y w_2)$. Keep the other links as above. Write $\delta=1-\operatorname{Re}(UVU^{-1}V^{-1})=2\sin^2 x\sin^2 y$. At a deleted link of direction 1 the staple sum is
$$
 2U+VUV^{-1}+V^{-1}UV=4(\cos x+w_1\sin x\cos^2 y).
$$
Hence $16-r_1^2=8\delta(1+\cos^2 y)$, with the exchanged formula for direction 2. Direction 3 contributes nothing. There is no temporal misalignment. If $f_b(r)=N^{-1}\log Z(re,I)$, the full effective cost per spacetime site is exactly
$$
 \mathcal V(x,y)=\tfrac14[2f_b(4)-f_b(r_1)-f_b(r_2)]\ge \frac{2b^2}{4+6b}\delta .
$$
As $x,y\to0$ at fixed cutoff, $4-r_1=2\delta+O(\delta(x^2+y^2))$ and likewise for $r_2$. Differentiation gives $f_b'(4)=bm$. Therefore
$$
 \mathcal V(x,y)=2bm\,x^2 y^2+O_{b,N}(x^2 y^2(x^2+y^2)).
$$
The row estimate in §5 gives $0\le1-m\le3/(2b)$ uniformly in $N$ by using the one-sided deficit before taking absolute values. This exhibits a non-Abelian quartic interaction with its vacuum correction included. There is no quadratic static term on this family after this integration. A dynamical spectral cost might still result from quantizing the coupled motions and integrating the remaining fluctuations. The pointwise family has zero Haar measure, so it supplies no variational upper bound on the physical gap.

### A scale check on quantizing the two angles alone

Treating the two coherent angles as the only degrees of freedom would miss a scale. For a diagnostic, freeze the kinetic coefficient at $B=b L^3$ in lattice units and retain just the quartic potential. On the tangent plane the Hamiltonian would be
$$
 H_{\rm test}=-\frac{1}{2B}(\partial_x^2+\partial_y^2)+2Bm x^2y^2 .
$$
This is a trial model. The exact action after integration can also be nonlocal in time. Dilation by $x=B^{-1/3}m^{-1/6}X$ and likewise for $y$ makes every energy difference a fixed number times $m^{1/3} B^{-1/3}$. The dimensionless Hamiltonian has a confining quadratic form despite the axes of zero potential. Indeed reserve one half of its kinetic energy and use the two oscillators $-\partial_X^2/4+Y^2X^2$ and $-\partial_Y^2/4+X^2Y^2$ on the remainder. Completing squares gives a lower bound $-(\partial_X^2+\partial_Y^2)/4+(|X|+|Y|)/2$. Bounded form energy then controls both the spatial tails and the local gradient, yielding compactness.

Even a positive fixed oscillator gap would therefore be proportional in physical units to $m^{1/3}/(b^{1/3}aL)$. It vanishes when $b\to\infty$ at fixed physical size $aL$. This rejects the proposed two-angle truncation as a source of a uniform mass. No variational comparison with the full Wilson spectrum has been used. To change the scaling, the other spatial modes must affect propagation or the effective interaction beyond the constants in this truncation.

## 7. What has been checked

The [quadrature](../../ym/experiments/strand_cost.py) integrates the two coordinates in a plane by the uniform disk law of the projection of Haar on $S^3$. It handles the remaining circular direction by Fourier modes of the bond exponential, with a rotation of that direction allowed on the seam. The [eight comparisons](../../ym/data/strand-cost.txt) use a six-step circle, two resolutions, and fields that lie in a common plane. They also check the Ward sum, absolute row error and relative form bounds by inserting transverse coordinates in the trace. For $b=2.5$ the nonzero ratios of forms in (4) ranged from 0.822561 to 0.893409. The static test at $x=y=0.015$ gave $\mathcal V/(2b x^4)=0.893175$ against $m=0.893409$ at the same coupling. No Monte Carlo inputs enter the bounds.

Run `./verify.sh ym-strand`. The [sign expansion](../../ym/lean/ym_mass_gap/strand/polarity.lean), [ball integral inequality, angular comparison and final constant](../../ym/lean/ym_mass_gap/strand/cost.lean), [signed Hessian identity](../../ym/lean/ym_mass_gap/strand/hessian.lean), [uniform summation estimates](../../ym/lean/ym_mass_gap/strand/walk.lean), and [frequency moments and relative bound](../../ym/lean/ym_mass_gap/strand/frequency.lean) are formalized under their stated inputs. The column disintegration, ball identity, trace reflection, walk expansion, identification of the Fourier weights, and assembly of (1)–(6) are paper proofs. The audit does not certify the full nonlinear bound or the full Hessian theorem.
