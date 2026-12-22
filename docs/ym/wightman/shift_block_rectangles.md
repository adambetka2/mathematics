# Arbitrary spatial sides and the top eigenvalue

[Exponentially large boxes](shift_exponential.md) · [Running coefficient](shift_block_flux.md) · [Last integral](shift_block_shape.md)

On an ordinary rectangular torus write $Z(L,k)$ for the Wilson partition integral on $L^3\times kL$, with $k$ a positive integer unless otherwise specified. We need an upper bound even when $k$ grows faster than $\log\beta$. The long rectangle is used only to locate the largest eigenvalue. No uniform asymptotic expansion in $k$ of the whole nonlinear integral is assumed.

## 1. Statement

Use $d$, $\iota$ and $C_0$ of [the thermal calculation](shift_thermal.md#2-assembly-from-the-gauge-charts). Write
$$
 \gamma_*=\frac{1}{\pi^2}\sum_{z\in\mathbb Z^3\setminus\{0\}} |z|^{-4},\qquad
 D(k)=k^{3/2} e^{-k\gamma_*}
                \prod_{n\in\mathbb Z^3\setminus\{0\}}(1-e^{-2\pi k|n|})^2 .
$$
For all $\beta\to\infty$ and all integer $L\to\infty$ with $\log L\le c\beta$ for sufficiently small $c>0$, set
$$
      B_L=\beta-\sigma\log L,\qquad
                   N_L=C_0 B_L^{d/2}(\log B_L)^\iota.
$$
There is a common bulk log density $f$ for sides $L,3L$ and all the $k$ used below. It can depend on $\beta$ and on the number of blocking steps chosen for the pair of spatial sides. Then, for fixed $k$,
$$
       \log Z(L,k)=k L^4 f+\log N_L-d\log D(k)+o(1).                   \tag{1}
$$
This holds also for $k$ in a compact subinterval of $(0,\infty)$ when $kL$ is an integer. In particular with the same $f$ use side $3L$ and $k=1/3,2/3,1$. For the largest eigenvalue of the unnormalized physical one-link transfer on the spatial $L^3$ lattice,
$$
                     L\log\lambda_0-L^4 f=d\gamma_*+o(1).             \tag{2}
$$
In (1)–(2) there is **no divisibility restriction on $L$**. Rectangular side ratios make the estimates sensitive also to the power of $k$ contributed by the flat modes.

## 2. Aligned rectangles

First take a spatial side $L=m^J r$, $r$ divisible by the tile periods of [the reflection proof](shift_repair.md). Use a last time side $k r$ also divisible by those periods. Assume $(\log\beta)^2\le r\le C(\log\beta)^B$ and initially $k$ in a fixed compact subinterval of $(0,\infty)$. We also need the large integer $k=\lceil(\log\beta)^2\rceil$ for the upper bound. The [block induction](shift_block_derivatives.md#6-order-of-choices) and [energy argument](shift_block_energy.md#3-iteration-and-constants) apply directly with the minimum side in the exponential errors. Indeed the only uses of the side in the local estimates are a buffer to avoid wrapping and a polynomial upper count for balls on the quotient. Both are uniform. In the sums of extensive errors use $k r^4 m^{4j}$ for the current number of sites. The extra polynomial in $\log\beta$ is harmless. The [tilted reflection argument](shift_repair.md#4-induction-on-the-tilted-measures) uses even tilings in each axis separately. In its integral bound (10) the time-axis triangular integration misses one spatial slice and the longest axis can always be used. The lower bound there uses a spanning tree and is independent of aspect. The one-link repair alternative still has arbitrarily large common patches along a putative countersequence. The sums over all sites cost at most $C k L^4$. Thus these steps work in both ranges after reducing $c$.

Keep the common vacuum term at each step from [the energy proof](shift_block_energy.md#1-fluctuation-pressure), choosing for its reference the infinite-side limit. Such a limit exists by (3) there. Add the final intensive term $\log A_{\beta,K}$ of [the last integral](shift_block_shape.md#5-last-integral-and-shape-difference) per final site. Divide each contribution by the number of original sites per contributing site. This defines $f$, common to the rectangles with the same $J$. Their omitted vacuum log errors are $o(1)$.

For bounded aspect repeat the [normal and harmonic calculation](shift_block_shape.md#3-normal-determinant-on-the-last-lattice) using $A/r$ for the four constant links. All gauge and determinant bounds there are uniform on compact sets of positive aspect ratios. In the gauge cover use period vectors with lengths comparable to $r$, and in the character estimates the nonzero momenta have length at least $c_H/r$ and the rescaled bases have bounded inverses. The changes to the factors in the central integral are as follows.

* Before the scalar determinants, the volume correction is $(\sqrt{k r^4}/r)^{4d}/(k r^4)^{d/2}=r^{2d} k^{3d/2}$. The denominator here is the volume change on the constant gauge subgroup.
* The quartic term is $k\eta Q(A)$ by the count of sites. The harmonic integral thus contributes $(k b)^{-d}$, and a logarithm of $k b$ instead of $b$ when $d=3$, where $b=\beta\eta$. The change inside that logarithm is bounded. Noncentral estimates keep the same relative orders.
* The primed scalar determinant with the volume integral removed, divided by $r^2\sqrt k$, tends to $D(k)$. Indeed by the temporal product it equals
$$
   k^{3/2}\exp\left(k r\left[\sum_n w_n-r^3\int w\right]\right)
                                 \prod_{n\ne0}(1-e^{-kr w_n})^2 ,
$$
where $w_n=w(2\pi n/r)$ is [the lattice dispersion](shift_thermal.md#1-direct-results), and the sum and product are over the finite spatial grid. The exponent is $-k\gamma_*+O(k/r^2)$ by the [Fourier tail](shift_twisted.md#1-scalar-determinant-and-the-shape-factor). For fixed ratios the product converges by $r w_n\ge c|n|$ with centered representatives. The determinant for the additional $h_K$ has only $O(r^{-2})$ log error after removal of its volume term.

Thus $k^{3d/2} k^{-d}$ is paired with $k^{-d/2}$ from the scalar determinant, giving (1) on aligned rectangles. The [drift calculation](shift_block_flux.md#1-magnetic-products-of-kernels) gives $b=B_L+O(1+\log r)$, sufficient in every factor in (1). When $J=0$ the direct Wilson calculation gives the same conclusion for $r=L\to\infty$ even below $(\log\beta)^2$, with no tiling requirements. In that case the gauge estimates at flat tuples and the constant energy use the literal local Wilson formula, without the exponentially small errors multiplied by $\beta$ that required the lower bound on $r$.

## 3. Long-time upper bound by a rooted tree

On aligned rectangles take $k=\lceil(\log\beta)^2\rceil$. We claim
$$
       \log Z(L,k)\le k L^4 f + d k\gamma_*+
                        O(\log\beta+\log k+k/r^2)+o(1).              \tag{3}
$$
We use a different estimate on the final integral. Its dimensions and lengths are at most fixed powers of $\log\beta$. This includes $J=0$ when $L$ itself is at most a fixed power of $\log\beta$. Let $v=k r^4$ and let $P$ denote an unspecified fixed polynomial bound in the lengths. The upper bound on the final integral suffices by the reflection proof, which already bounds the relative mass lost from the initial integral.

By coercivity remove configurations with $\max f_p>\beta^{-1/4}$, at cost $e^{-c'\sqrt\beta}$ in absolute final-integral units. This is negligible relative to all the Gaussian powers and determinant factors below. For $J=0$ use the same estimate with the literal Wilson action. Fix a global coordinate spanning tree, leaving $3v+1$ independent Haar links. Every such field is within link distance $P\beta^{-1/8}$ in this gauge of a flat connection. To see it compare its links with the piecewise flat array having nontrivial links only at the four cuts, equal to the four period transports based at the root. Reorder the coordinate runs in each tree loop at cost at most $P\max f$. The commutators of period transports have the same bound. These four transports are within $C(P\max f)^{1/2}$ of a commuting tuple. For the latter assertion put the four transports on the cuts of a **fixed** small four-torus. Its total action is $O((P\max f)^2)$. The [finite chart cover](shift_torus.md#2-a-finite-cover-with-uniform-size-in-the-action) and $S\ge c_H(Q(A)+\|d_1u\|_2^2)$ there put it within $C(P\max f)^{1/2}$ of a flat field by the [commuting-tuple estimate](shift_zero.md#1-commuting-tuples-in-a-lie-algebra). Read its four period transports at one site and undo the common conjugation. This proves the claimed approximation with no growing-aspect gauge theorem.

Use a $\beta^{-1/8}$ net of commuting quadruples in the compact group, with at most $\beta^{C}$ elements by packing on $G^4$. Work in translated log coordinates on the remaining tree-independent links about each flat net point. Use a convex product of balls of radius $P\beta^{-1/8}$. The Haar factors are bounded above by $v_G^{-d_0}$ times Lebesgue measure, $d_0=3v+1$. The Jacobian normalized at zero is at most one. For large $\beta$ the balls stay in the small-field tube. The Hessian there differs by at most $P\beta^{-1/8}+C e^{-b r}$ in operator norm from the compression $K_{\rm tr}$ of the periodized flat kernel $K_U$ at that holonomy tuple. Use the exponential agreement with flat derivatives, the bounded row estimates on third derivatives and the local coordinate change. At $J=0$ there is no periodization error.

Here is a determinant lower bound valid even very close to a change in flat centralizer. Let $\Delta_U=D^*D$ for the flat covariant vertex map $D$, and let $D_{\rm pin}$ omit the root parameters. Denote the inclusion of link coordinates off the tree by $P_{\rm tr}$. The matrix $[D_{\rm pin},P_{\rm tr}]$ has determinant of modulus one by ordering the tree. The flat kernel kills the gradients. For $\xi=\beta^{-2}$ a Schur complement gives
$$
 \det(K_{\rm tr}+\xi I)
      \ge \frac{\det(K_U+\xi I)}
                  {\xi^{d(v-1)}\det (D_{\rm pin}^*D_{\rm pin})},
 \qquad
 \xi^d\det (D_{\rm pin}^*D_{\rm pin})\le\det(\Delta_U+\xi I).         \tag{4}
$$
In the second inequality use the nonnegative principal-minor expansion. On each momentum and color the gradient eigenvalue of $K_U$ is zero and the other three eigenvalues for $p\ne0$ are comparable with $\lambda(p)$ with product $\lambda(p)^3 e^{2\mathcal L_K(p)}$. Replacing them by their sums with $\xi$ therefore gives
$$
      \det(K_U+\xi I)
        \ge c\,\xi^{dv}\det(\Delta_U+\xi I)^3
                                    \exp\left(2d v\int\mathcal L_K-o(1)\right).
$$
Indeed at most a bounded number of frequencies per character can have $|p|<c/(kr)$, and each costs at most a fixed factor even if $p=0$. All others have total relative log error $O(v\xi(kr)^2)$. The shifted-grid error for $h_K$ is $O(k/r^2)$ by ring summation since the minimum side is $r$, and is zero if $J=0$. For $J>0$ the error here is $o(1)$. Finally
$$
         \det(\Delta_U+\xi I)\ge\det(\Delta_0+\xi I)^d
                         \ge \big(\xi\,\det'\Delta_0\big)^d
$$
where $\Delta_0$ is scalar. Expand the log determinant in powers of the covariant adjacency divided by $8+\xi$. Every closed walk has real color trace at most $d$. Together these estimates give
$$
          \det(K_{\rm tr}+\xi I)\ge
                     c\,\xi^{4d}(\det'\Delta_0)^{2d}
                                      e^{2d v\int\mathcal L_K-o(1)} . \tag{5}
$$


At most $4d$ eigenvalues of $K_{\rm tr}$ are below $c/(P(kr)^2)$ for a fixed choice of polynomial $P$. Indeed a link array zero on the tree obeys
$$
          \|a\|\le P_1\operatorname{dist}(a,\operatorname{ran}D_{\rm pin})
$$
because a pinned vertex potential is controlled by its differences on the tree, by summing along tree paths with isometric transports. After projection off $\operatorname{ran}D_{\rm pin}$, the remaining gradient space has dimension at most $d$. For each of the $d$ color modes at most one momentum can be within a sufficiently small $c'/(kr)$ of zero, with at most three additional transverse directions. At genuine zero one can count all four there and subtract the missing gradient dimension. More explicitly the full link space below the spectral threshold of the uncompressed kernel has dimension at most $dv+3d$, including all gradients. Removing the $d(v-1)$ pinned gradients and applying the distance bound proves the assertion.

On the complementary high eigenspace the action Hessian is bounded below by the high compression of $K_{\rm tr}+\xi I$ times $1-o(1/v)$, using $r\ge(\log\beta)^2$ for the image error when $J>0$. For fixed low coordinates the section of the integration region is convex. Bound the integral there by the value at a minimum times the full high Gaussian volume. This holds also for a boundary minimum by the nonnegative inward first derivative. Coercivity bounds the density maximum by $e^{o(1)}$ for $J>0$ and by one for $J=0$. The integration over the bounded number of low variables, the missing Gaussian powers, the tree and net costs, and the factor $\xi^{4d}$ in (5) together cost at most $\beta^{C}$ apart from the explicit $v_G^{-3v}$ and $(2\pi/\beta)^{3dv/2}$. The determinant of the high compression is bounded below by (5) up to a fixed factor since the omitted eigenvalues are bounded above. Hence the final integral has upper bound
$$
    \beta^C v_G^{-3v}(2\pi/\beta)^{3dv/2}
                     e^{-d v\int\mathcal L_K}(\det'\Delta_0)^{-d}.
$$
The temporal product of section 2 now proves (3). For $J=0$ the $k/r^2$ term need only be $o(k)$ as $r\to\infty$.

## 4. Removing mesh divisibility

At fixed values of the other three sides the function
$$
                \frac{\log Z}{\text{number of vertices}}
$$
is nonincreasing in the remaining side length. Indeed the transfer in that direction is positive, and $(\sum_i \lambda_i^n)^{1/n}$ is nonincreasing. The usual one-link transfer here is a product of the two magnetic half-factors with the positive electric convolution and the commuting gauge projection between them. The real trace exponential is positive definite by its tensor expansion. This works also for odd periods and is needed only for lengths at least four.

When $L\ge 2(\log\beta)^2$ take $J$ so that $2(\log\beta)^2\le L/m^J<2m(\log\beta)^2$. Otherwise use the direct calculation. For fixed $k$ choose lower and upper aligned rectangles by separately rounding spatial and temporal sizes in units of $n_* m^J$. The error in the sizes is relatively $O(1/r)$, with $r=L/m^J$ here. The full log density is bracketed after subtracting the **same** $f$. On multiplying back by the actual volume, the error from this relative change times $O(\log\beta)$ is $o(1)$. The function $D(k)$ is continuous for positive $k$ by uniform convergence on compact sets. This proves (1), including for a side $3L$ taken with the same $J$. The statement for fixed $k$ also applies with a finite collection of spatial multiples or ratios bounded away from zero, by the same reasoning. For (3) take $k$ integral and round just $r$ downward, keeping $k$ unchanged. The additional relative error on the right after subtracting $k L^4 f$ is $O(1/r)$. This is $o(k)$ in absolute log units for the stated growing $k$.

## 5. Locating the top

Write $x_i=e^{-L^4 f}\lambda_i^L$. The unnormalized transfer convention gives $\sum_i x_i^k=e^{-kL^4 f} Z(L,k)$. Formula (3) with growing $k$ gives $\limsup\log x_0\le d\gamma_*$. Conversely $\sum_i x_i^{k+1}\le x_0\sum_i x_i^k$ and (1) at fixed successive $k$ give
$$
       \liminf x_0\ \ge\ \big(D(k)/D(k+1)\big)^d .
$$
Let $k\to\infty$ to obtain (2). The bound on a long box is important in the first direction because $N_L$ itself diverges.

