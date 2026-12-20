# Oscillating sources, coordinate symmetry and the slab angle

[Opposite slabs](wrapping.md) · [Lattice cone](cone.md) · [Diagonal reflection](polarization.md) · [Checks](../../quantum/experiments/slab_angle.py)

**Paper arguments for review.** Consider the four-dimensional isotropic $SU(2)$ Wilson action with probability Haar measure, half trace and $0<\beta<\infty$. A periodic source of zero average along each line in one coordinate direction has zero first-order pressure response, even for an arbitrary bounded continuous local gauge-invariant word. This gives a way to transfer the diagonal reflection of the [selected state](cone.md) to all spatial axes in that same state. At a fixed coupling no uniqueness of Gibbs states or differentiability of the ordinary pressure is required.

The second application is a finite-volume bound on an interval of the interpolation in [Wrapping](wrapping.md). The path changes the spatial couplings in five bands with opposite signs. The free central band still supplies the starting rank estimate. At the homogeneous end four temporal differences cancel the low-frequency part of the linear response. The nonlinear estimate below controls a shrinking interval next to that end. The integral between the two ends remains open.

## 1. Removing a periodic source to first order

Let $\Phi$ be a real continuous local gauge-invariant word. Write $\Phi_z$ for its translate. Suppose $d_z$ is a real periodic array of fixed periods and, for one chosen coordinate called time, $\sum_{j=0}^{p-1} d_{j,x}=0$ at every transverse $x$, where $p$ is its time period. Denote the pressure per vertex with added exponent $\lambda\sum_z d_z\Phi_z$ by $p_d(\lambda)$. Then
$$
 \boxed{\quad p_d(\lambda)-p_d(0)=o(|\lambda|)\quad(\lambda\to0).\quad} \tag{1}
$$
The period and word are fixed before taking this derivative. Constants in this argument can depend on both.

### Reduction to a chain of spatial link configurations

In an open rectangular box set the temporal links to the identity by transport from its bottom slice. Conditional on the original temporal links, the change in the spatial links preserves product Haar. The action and gauge-invariant readings become functions of the transformed spatial links. Thus one may compute the pressure in the spin model with spatial variables $X_j=(X_{j,e})$ and weights
$$
 K(x,y)=\prod_e k(x_e,y_e),\qquad k(u,v)=e^{\beta u\cdot v},
 \qquad D(x)=\exp\!\left[\frac\beta2\sum_{p\ \rm spatial}P_p(x)\right].
$$
Here $P_p$ is the half trace. The product of bond weights $K(X_j,X_{j+1})$ and site weights $D(X_j)^2$ gives the transformed model. A word becomes a local function of a finite interval of these spins. Closing the spin box periodically now changes only a boundary layer of bounded interactions. This gives the same pressure. We have **not** identified the unprojected finite spin trace with the physical periodic Wilson trace.

All pressures in this section can be computed on ordinary or tilted tori with periods compatible with the source. For each fixed $\lambda$, dropping faces and words that meet a box boundary costs at most a constant times the boundary size in log partition function. Tiling by boxes of side a common multiple of the periods, then letting that side tend to infinity, gives the common limit as in [the pressure argument](polarization.md#1-why-the-shape-may-change).

### Two consecutive slices suffice for the first variation

The following approximation concerns **expectations** in the spin model. A DLR state is a probability law with the prescribed finite-region conditional Gibbs densities. Given a continuous local word $F$ and $\epsilon>0$, there is a continuous local two-slice word $G$ at a fixed time offset such that
$$
 |\nu(F_z)-\nu(G_z)|\le\epsilon \tag{2}
$$
for every translate and **every unperturbed DLR state** $\nu$. One may use the same approximation on sufficiently large unperturbed periodic boxes.

To prove this, suppose the first three slices are $x,y,z'$ and keep all later arguments implicit. Let $I$ be the finite set of links of the first slice on which $F$ depends. Condition on everything except the links $v=y_I$ in the second slice. The conditional density is proportional to
$$
 K_I(x_I,v)\, R(v;\xi) .
$$
Here $K_I$ is the corresponding product of $k$'s and $R$ contains the touching spatial factors at $y$ and the links from $v$ to $z'_I$. The finite remaining arguments $\xi$ include any other variables of $F$ after the first slice. They include no $x$. All weights and the conditional normalizer are bounded above and bounded away from zero at this fixed size.

The numerator $\int K_I(u,v)R(v;\xi)F(u,v,\xi)\,dv$ is continuous in $(u,\xi)$. Approximate it uniformly by $\int K_I(u,v)H(v,\xi)\,dv$. Indeed finite sums of products of spherical harmonics in $u$ with continuous coefficients in $\xi$ are uniformly dense, and each such sum lies in the range by division by the finitely many strictly positive convolution eigenvalues. On a single link these are $2 I_{n+1}(\beta)/\beta$ in degree $n$, by [the strand calculation](wilson-slabs.md#a-bound-by-changing-one-whole-temporal-strand). The new word $H(v,\xi)/R(v;\xi)$ has no first-slice variables. Division by the conditional normalizer gives the claimed expectation error for this elimination. Iterate finitely many times, budgeting the errors to sum to $\epsilon$. No bound uniform in word size is used.

### Two-slice estimate by local operator insertions

For a two-slice $G$ depending on the link patch $I$ on both slices, approximate $K_I(x,y)G(x,y)$ uniformly by the kernel of $K_I^{1/2} H K_I^{1/2}$ for a real matrix $H$ supported on finitely many spherical harmonics on both sides. The same density and nonzero eigenvalues justify this. Since $K_I$ has a positive minimum, the readings
$$
 G_H(x,y)=\frac{(K_I^{1/2} H K_I^{1/2})(x,y)}{K_I(x,y)}
$$
approximate $G$ uniformly. Split $H$ into its symmetric and skew parts. Split transverse translations into finitely many periodic colors so the patches in each color are disjoint even after adjoining their incident spatial plaquettes. Each split source still has zero temporal sum at every transverse position.

Fix one color and one part of $H$. Work in a periodic spin box of time length $n$ and spatial volume $V$. At a marked bond $(j,x)$ replace its patch factor by the kernel
$$
 K_I^{1/2}\exp(\lambda d_{j,x}H)K_I^{1/2}.
$$
The kernel is pointwise positive for sufficiently small $|\lambda|$ and its log ratio to $K_I$ is $\lambda d_{j,x} G_H+O(\lambda^2)$ uniformly. The perturbation of the kernel is finite rank with continuous coefficients and $K_I$ has a positive minimum. Thus these replacements cost at most $O(nV\lambda^2)$ error in log partition function. The modified integral is
$$
 \operatorname{Tr}\prod_{j=0}^{n-1}\big[\exp(\lambda\textstyle\sum_x d_{j,x}H_x) B\big],
 \qquad B=LL^*,\qquad L=K^{1/2}D .
$$
All sums over $x$ here are restricted to the chosen color. The unperturbed trace is $\operatorname{Tr}B^n$. If $H$ is skew, each exponential is orthogonal and Schatten Hölder bounds the modified trace by the unperturbed one.

For symmetric $H$, take bounded periodic primitives $h_{j,x}-h_{j-1,x}=d_{j,x}$, and write $J_j=\sum_x h_{j,x}H_x$. Since these operators commute, cyclicity rewrites the trace as
$$
 \operatorname{Tr}\prod_j [e^{\lambda J_j} B e^{-\lambda J_j}] .
$$
Set $Y_j=D^{-1}(K^{-1/2}J_j K^{1/2})D$. Each summand of the inner conjugation is a bounded finite-spin matrix on its patch, with identity on the complement. In particular no inverse is applied to an unrestricted input. In the outer conjugation only the spatial plaquettes meeting that patch survive. The resulting summands have bounded norms independent of the box and disjoint supports. From $J_jL=LY_j$ and self-adjointness of $J_j$,
$$
 e^{\lambda J_j} B e^{-\lambda J_j}
       =L e^{\lambda Y_j}e^{-\lambda Y_j^*} L^* .
$$
For one bounded summand $Y$, $e^{\lambda Y}e^{-\lambda Y^*}=I+\lambda(Y-Y^*)+O(\lambda^2)$. The first derivative is skew, so the operator norm is at most $e^{C\lambda^2}$. Multiplying over disjoint supports gives $e^{CV\lambda^2}$ for the whole middle factor. Move all outside $L,L^*$ together cyclically. Schatten Hölder with the $n$ factors $L^*L$ in Schatten class $n$ bounds the trace by
$$
 e^{CnV\lambda^2}\operatorname{Tr}(L^*L)^n
       =e^{CnV\lambda^2}\operatorname{Tr}B^n .
$$
Ordinary Hölder combines the finitely many colors and the two matrix parts, increasing the constant. This proves an upper pressure increment $O(\lambda^2)$ for every fixed finite-spin approximation.

### Passing back to the original word

For any periodic DLR state of the unperturbed spin system the period average of $d_z\nu((G_H)_z)$ vanishes. Indeed its expectation against the added source gives a lower bound on the pressure increment by Jensen, for either sign of $\lambda$. To justify this bound, condition on the exterior of a large box. The conditional density differs from the free-box density by at most $\exp(C|\partial\Lambda|)$ in either direction, and one omits only a boundary layer of source terms. Divide by the volume before taking $\lambda\to0$. Apply (2) and the uniform approximation to obtain the same vanishing for $F$. A fixed time offset merely shifts the periodic weights.

For clarity, this suffices for (1) without a differentiability assumption. If the upper increment divided by $|\lambda|$ stayed positive along $\lambda\to0$, choose compatible periodic spin boxes tending to infinity so their pressure increments approximate these increments to $o(|\lambda|)$. Convexity at the **perturbed** endpoint bounds the increment above by $\lambda$ times the perturbed mean source per vertex. A local subsequential limit of those perturbed laws is periodic under the fixed source periods and is DLR for the unperturbed interaction. This follows by testing the finite conditional density identities against local continuous functions, using bounded finite-range interactions and $\lambda\to0$. Its mean source vanishes, a contradiction. The lower increment is nonnegative by Jensen in the unperturbed periodic spin box. This proves (1).

## 2. Consequence for all spatial axes

Take a translation-invariant Wilson Gibbs state $\mu$. We show that it is invariant on local gauge-invariant readings under any swap $\theta$ of two coordinates $a,b$. Write $m=x_a-x_b$ and $F=\Phi-\theta\Phi$, so $\theta F=-F$. Choose an even strip width $B$ large enough that the support of $F$ translated to $m=B/2$ lies strictly inside $0<m<B$. Use the three periodic masks
$$
 d_+(m)=\mathbf{1}_{m=B/2\bmod 2B},\qquad
 d_-(m)=d_+(m-B),\qquad d=d_+-d_- .
$$
The signed mask has zero temporal sum at every transverse position when $a$ is time. Thus (1) applies to $d_z F_z$.

Use the [tilted tori and diagonal Cauchy–Schwarz argument](polarization.md#3-cauchyschwarz-across-a-diagonal), with the cycle of $m$ a multiple of $2B$. At the strip boundaries a reflection takes $F$ to $-F$ and flips the parity of the strip. So a strip labeled active carries the sign of its parity and copies to an active strip with the reflected sign. A blank strip copies to a blank one. The [cyclic-word chessboard inequality](polarization.md#4-disseminating-the-rows) applied to alternating active and blank strips gives, after passing to pressure,
$$
 p_{d_+}(\lambda)-p_{d_+}(0)
 \le \tfrac12\big[p_d(\lambda)-p_d(0)\big]=o(|\lambda|) .
$$
The pressures here use $F$. Jensen with the Wilson DLR condition as above bounds the left side below by $\lambda\mu(F)/(2B)$. Taking both signs yields $\mu(F)=0$.

Using ordinary site mirrors instead, with $m=x_a$, proves invariance under reversal of an individual axis by the same reasoning. Also, a Wilson Gibbs state periodic under a finite-index sublattice must already be translation invariant on the gauge-invariant labels. Indeed Jensen and (1) kill its period-average pairing with any mask of zero line sum. Taking the difference of two point indicators on the period cell on the same coordinate line forces equality of the two means. Move one coordinate at a time.

In particular, conjugating the single diagonal reflection in [the selected state](cone.md) by spatial permutations supplies all three time-space diagonal reflections for that **same** state. The [cone argument](cone.md) then applies to each momentum coordinate. With its stated one-axis constant $c$, the joint support satisfies $E\ge c\max_i|p_i|\ge c|p|_2/\sqrt3$. This deduction only needs permutation invariance on the gauge-invariant label algebra. It does not infer a diagonal positive form for an arbitrary state solely from reflection symmetry.

The qualitative argument in §§1–2 also works for a compact matrix group with the Wilson weight from a faithful unitary representation and its normalized real trace. The single-link convolution then has strictly positive eigenvalues on every irreducible block. Indeed the exponential of the real character has positive coefficients for tensor products of the representation and its conjugate, and every irreducible occurs in some such product. Otherwise the coefficient algebra would miss its orthogonal block, contradicting uniform density by Stone–Weierstrass. Real and imaginary parts of matrix coefficients replace the spherical harmonics. The diagonal crossing remains a dot-product kernel in the real space of matrices. The numerical estimates below use the specific $SU(2)$ multipliers.

## 3. Five bands with vanishing time moments

Return to the **physical periodic Wilson trace** on $(3t)^3\times t$, $t=2b$, with $m=81t^3$ spatial links per slice. Pick an integer $\ell\ge2$ with $5\ell<b$ and $b-5\ell$ odd. In the first half of the torus put five consecutive bands of $\ell$ slices each, centered as a group around $b/2$. In order, use weights
$$
 (1,-4,6,-4,1)/6 .
$$
Let $d_j$ be these weights, zero elsewhere, $V_j$ the sum of spatial plaquette half traces in slice $j$, $W_1=\sum_j d_j V_j$, and $W_2$ its translate by $b$. Add $-r(W_1+W_2)$ to the exponent, $0\le r\le\beta$. The temporal coupling stays $\beta$. All spatial couplings lie in $[0,5\beta/3]$.

Let $C_r=\operatorname{Cov}_r(W_1,W_2)$. Each half-period operator $B_r$ is self-adjoint by the palindrome of weights. The [angle argument](wrapping.md#1-why-the-sign-holds-on-the-diagonal) applies unchanged to $B_r/\|B_r\|_{\rm HS}$. The speed is $\sqrt{C_r}$. At $r=\beta$ the central $\ell$ slices have zero spatial interaction, exposing $\ell-1$ free steps. Hence [the initial angular error](wrapping.md#2-a-uniform-estimate-when-only-spatial-interactions-are-switched-off) applies with $w=\ell-1$ when the quantities there satisfy $36u<1$ and $H<\log 2$. Indeed the remaining factors have the form $R$ and $R^*$ on opposite sides, with $R$ a nonnegative kernel. A free kernel between $1-\eta$ and $1+\eta$ after normalization gives $R K_0 R^*$ within relative Hilbert–Schmidt error $\eta$ of $|R1\rangle\langle R1|$ by pointwise comparison.

At the homogeneous end $r=0$ we have the following unconditional estimate at **every** $\beta$,
$$
 \boxed{\quad \sqrt{C_0}\le
 \frac{\sqrt2\,m\ell}{6}
     \max_{0\le u\le1} u^{(b-5\ell+1)/2}(1-u^\ell)^4
 \le\frac{\sqrt2\,m\ell}{6}
       \left(\frac{8\ell}{b+3\ell+1}\right)^4 .\quad} \tag{3}
$$
To see this, write $\lambda_i$ for the physical transfer eigenvalues, and $V$ for slice multiplication. The one-band polynomial after dropping the time offset is
$$
 P(u)=(1+u+\cdots+u^{\ell-1})(1-u^\ell)^4/6 .
$$
It is reciprocal of degree $5\ell-1$ and $P(1)=0$. Thus the means vanish. In the two-slice spectral sum for $C_0$, the weight of $|V_{ij}|^2$ for $\lambda_i\ge\lambda_j>0$, $u=\lambda_j/\lambda_i$, is
$$
 \frac{\lambda_i^{2b}}{\operatorname{Tr}T^{2b}}
   u^{b-5\ell+1} P(u)^2 .
$$
Zero eigenvalues contribute zero because the bands are separated. Exchange the two eigenvalues for the other half of the sum and use $\sum_j|V_{ij}|^2\le m^2$. The last bound in (3) follows by maximizing in $u^\ell$. In particular $\sqrt{C_0}=O(\ell^5/t)$.

## 4. A quantitative bound on the integrated angle near the homogeneous end

Use the following explicit parameters,
$$
 \begin{aligned}
 n_*&=\lceil 16(\beta+\log(4tm))\rceil,\quad
 R_*=\max(2,1+2(n_*+1)/\beta),\quad A=16R_*^2,\\
 B_*&=(25\ell^3+35\ell)/108,\qquad
 \sigma=8 A\sqrt{mB_*}.
 \end{aligned}
$$
Then for $0\le\varepsilon\le\min(\beta,1/(4\sigma))$,
$$
 \boxed{\quad\int_0^\varepsilon \sqrt{C_r}\,dr
 \le \varepsilon\sqrt{C_0}+9\varepsilon^2\sigma^2 .\quad} \tag{4}
$$
The gain over the elementary estimate $O(\varepsilon m\ell)$ uses the zero-sum profile and a quadratic bound in the area-normalized amplitude. Constants here are deliberately conservative.

### An exponential moment without a thermodynamic limit

We prove $\mathbb E_0 \exp(\pm W_1/\sigma)\le2$. The unbounded inverse of the one-link convolution requires care. Its eigenvalues $k_n=2I_{n+1}(\beta)/\beta$ are positive and decreasing. The Bessel recurrence gives
$$
 \frac{2(n+2)}{\beta}\le k_n/k_{n+1}
   =\frac{2(n+2)}{\beta}+\frac{k_{n+2}}{k_{n+1}}
   \le 1+\frac{2(n+2)}{\beta}.
$$
Replace the tail above $n_*$ by $\widetilde k_{n_*+j}=k_{n_*}2^{-j}$. Adjacent ratios are at most $R_*$. The relative pointwise error of the one-link kernel is at most $\eta_*=(4tm)^{-4}$. Indeed $k_0\le e^\beta$ and ratios are at least two from $\lceil\beta\rceil$ onwards. The new tail dominates the old in coefficient size. Using the degree-$n$ projection kernel bound $(n+1)^2$ gives the relative error bound
$$
 e^{2\beta} 2^{-n_*+\lceil\beta\rceil}
    \sum_{j\ge1}2^{-j}(n_*+j+1)^2
 \le e^{2\beta} 2^{-n_*+\lceil\beta\rceil} e^{n_*/4}
 \le\eta_* .
$$
Here the sum is $(n_*+3)^2+2$ and $n_*\ge 40$. Consequently changing to this positive kernel costs at most $3tm\eta_*$ in log normalized moments, even after gauge averaging.

Write $\widetilde K$ for its product over the slice. For each spatial plaquette $p$, multiplication by $P_p$ changes the harmonic degree on each of its four links by $+1$ or $-1$, by harmonic decomposition of a linear coordinate times a harmonic. Hence
$$
 Y_p=\widetilde K^{-1/2}P_p\widetilde K^{1/2},
 \qquad \|Y_p\|\le16R_*^2=A .
$$
For each fixed choice of four shifts the input degree blocks are mutually orthogonal and so are the output blocks. Each ratio of square roots contributes at most $\sqrt{R_*}$ and $\|P_p\|\le1$. This proves boundedness first on finite harmonics and then by extension. The $Y_p$ commute by similarity on that dense subspace. Each acts only on its four links. All operators used in this estimate preserve the gauge-invariant space.

Put $Y=\sum_pY_p$. For real $|z|\le1/(32A)$,
$$
 \|e^{zY}e^{-zY^*}\|\le\exp(16 e\, m A^2 z^2).
$$
Indeed the right logarithmic derivative, obtained by multiplying the derivative by the inverse on the right, is $Y-e^{zY}Y^*e^{-zY}$. Its value at zero is skew. In conjugating $Y_p^*$ only the at most sixteen plaquettes sharing links with $p$ matter, since the $Y_q$ commute. The deviation from $Y_p^*$ has norm at most $A(e^{32A|z|}-1)$. Sum and integrate this bound on the symmetric part, using the norm differential inequality on each vector.

Let $h_j-h_{j-1}=d_j$ with $h$ zero outside the five bands. Summing the squares of the piecewise linear primitive gives $\sum h_j^2=B_*$. The product of conjugates $e^{\lambda h_j V}\widetilde T e^{-\lambda h_j V}$ under cyclic trace inserts exactly the weight $e^{\lambda W_1}$. Here $\widetilde T=D\widetilde K D$ on the gauge-invariant space. Factor with $L=D\widetilde K^{1/2}$ and use $V L=L Y$. The same Schatten Hölder argument as in §1 gives
$$
 \log\mathbb E_0 e^{\lambda W_1}
 \le 3tm\eta_*+16 e\,m A^2 B_*\lambda^2
 \qquad (32A|\lambda|\max_j|h_j|\le1).
$$
At $\lambda=\pm1/\sigma$ the condition follows from $4/\sqrt m\le1$ and the right side is below $\log2$. This proves the moment estimate.

### Converting the moment to length

Normalize $u_r=B_r/\|B_0\|_{\rm HS}$ by the **fixed** homogeneous denominator. Its squared norm is $\mathbb E_0 e^{-r(W_1+W_2)}\ge1$ by Jensen, and $\|u_0'\|^2=C_0$. Bilinearity of the two-slab trace and Cauchy–Schwarz on the original path give
$$
 \|u_r'-u_0'\|^2
 \le\mathbb E_0[W_1^2(e^{-rW_1}-1)^2]
 \le r^2\mathbb E_0[W_1^4 e^{2r|W_1|}]
 \le 18^2 r^2\sigma^4 .
$$
For the last step use $\mathbb E_0 e^{|W_1|/\sigma}\le4$ and $\sup_{x\ge0}x^4 e^{-x/2}=(8/e)^4$. Differentiating $u_r/\|u_r\|$ costs at most $\|u_r'\|$ since $\|u_r\|\ge1$. Integration proves (4).

### Scaling and obstruction

For illustration take $at$ fixed, $\beta$ comparable to $\log t$, and $\ell$ a sufficiently large constant times $\beta\log t$, adjusted for parity. The initial error from the free band and even $\beta\sqrt{C_0}$ tend to zero. The estimate (4) controls an interval of width comparable to $t^{-3/2}\ell^{-3/2}$ at fixed angular tolerance. A bound on the full integral would need control of much larger deviations. No continuum normalization of $P_p$ was assumed.

The missing nonlinear contribution is real even in small positive transfer models. Let a spin have states $0,+,-$, with observable $V=0,1,-1$. Use the symmetric stochastic transfer $T_\epsilon=(1-\epsilon)P+\epsilon J$ where $P$ averages inside the two sets $\{0\},\{+,-\}$ and $J$ averages over all three states. For $0<\epsilon<1$ all entries are positive and the operator is positive semidefinite. Since $T_\epsilon V=0$ as a vector, $C_0=0$ for separated bands. At $\epsilon=0$ the two sectors have equal weight in the periodic trace. Conditioned on the second, the signs are independent. In the basis of the two normalized sector constants the half operator with the insertion has diagonal $(1,\prod_j\cosh(r d_j))$. Its angle from the starting ray approaches $\pi/4$ at large $r$. At fixed finite size and fixed $r$ the endpoint angle varies continuously with $\epsilon$. Thus positivity and the exact vanishing of the first speed can coexist with a large integrated angle. Estimating the middle of the Wilson path remains essential.
