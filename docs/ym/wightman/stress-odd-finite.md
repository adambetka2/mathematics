# Finite time-odd estimate with no distant stress reading

20 December 2026 · [Odd trials](stress-innovation.md) · [Moving test](shift-bits.md#3-one-comparison-per-good-box) · [Lean](../../../ym/lean/wightman/shift_odd.lean)

The previous [finite test](stress-block.md#a-finite-variant-with-a-moving-separation) assumed control of a second stress reading $B_{n+2q}$. A comparison with the OS adjoint removes that assumption. The result below leaves the lower bound on the signed Wilson response open.

## Statement

Let the time circumference be $2T=2Jh$ links with $h$ links per physical unit. Normalize the positive symmetric Wilson transfer $P$ by its Perron eigenvalue and put $Z=\operatorname{Tr}P^{2T}$. Use the ordinary nonnegative Wilson coupling. Positivity as an operator follows by expanding the temporal single-link factor $\exp(\beta\operatorname{Re}\operatorname{Tr}(U)/d)$ as a sum of characters of tensor products with nonnegative coefficients. Convolution on the slice is positive, commutes with the vertex gauge action and is projected by the Haar gauge integral. The two spatial half weights multiply on opposite sides by the same real function.

Take the complex stress difference $M$ at even reading $2m$ and the same placement of the star token $M^*$. Place both in a common slab $[a,b]$ symmetric about the insertion, with $0<a<b<T$. The kernels with the two insertions are $A$ and $A^*$, including spatial half weights and the same normalization as powers of $P$. This is the shifted OS reflection law, with the spatial difference unchanged. The insertion center is $(m+1)h+1$ links by the [rounding rule](../../../ym/lean/wightman/shift_track.lean). For the stress lift the adjoint projects to the same physical label by `AdjointOn.respects`, `commonAdjoint` and `stressAdjoint`. No microscopic self-adjointness is assumed.

Write $U_m=B_{2m}(M)+B_{2m}(M^*)$, where the argument indicates the orientation of the source token, and $U_{m+1}$ translates both marks forward by $h$. For each mark $L$ choose any square-integrable trial $W_L$ on $[-2h,0]$ odd about $-h$. Define
$$
 Q=\sum_{L=M,M^*} \frac{2|\mathbb E[\overline{W_L} L]|^2}{\mathbb E|W_L|^2}
$$
with a null trial contributing zero. For any positive integer $k\le (T-a-b)/h-1$,
$$
 \boxed{ Q\le U_m-U_{m+1}+\frac{2}{k}U_m . } \tag{1}
$$
Here $k$ counts physical units. At $m=\lfloor R/8\rfloor$ with $R=2J$, it can grow proportionally to $R$ uniformly at fine mesh. There is no assertion of a uniform positive lower bound for $Q/U_m$.

## Tiling and two eigenvalues

Use a real orthonormal eigenbasis of the compact self-adjoint transfer, with eigenvalues in $[0,1]$. Let $B$ be the slab kernel with a trial $W$ inserted. Oddness makes $B$ skew under transpose, even for complex $W$. Translation by $2h$ tiles the time circle by $J$ copies $W_l$. Nonnegativity of the variance of the sum gives
$$
 \|W\|^2 \ge -\sum_{l=1}^{J-1}\mathbb E[\bar W_0 W_l]
 =\frac{2}{Z}\sum_{i<j}|B_{ij}|^2 x^{2T-4h} S,
 \quad S=\sum_{l=0}^{J-2} r^{2l},
$$
where in each pair $x=\lambda_i\ge y=\lambda_j$, $r=(y/x)^h$. Indeed the two unmarked intervals have lengths $2h(l-1)$ and $2h(J-l-1)$. Their powers in the trace give the geometric sum. Pairs with $x=0$ make no contribution. All slab kernels here are Hilbert–Schmidt. At fixed cutoff this follows by conditional Cauchy and the strictly positive continuous empty kernels on the compact slice. For the trial use the strictly positive complementary kernel to compare its ordinary second moment with the integral on its slab. The expansions also follow by finite spectral projections and Hilbert–Schmidt convergence.

In each pair put
$$
 n=J-1,\quad s=(y/x)^{T-a-b-h},\qquad
 (u,v)=Z^{-1/2}x^{T-b}y^a(A_{ji},A_{ij}),\quad c=|u|^2+|v|^2 .
$$
Then $r^n\le s\le r^k$. For the two orientations together the contribution to $U_m$ is $c(1+r^2s^2)$ and to $U_{m+1}$ it is $c(r^2+s^2)$. This follows by squaring the entries of $P^a A P^{T-b}$ and its counterpart with $A^*$, then shifting $a,b$ by $h$. For diagonal entries use $r=s=1$ and half the stated $c$, since they occur once.

The mixed expectation is the trace of $\bar B P^a A P^{2T-2h-b}$ divided by $Z$, with entrywise conjugation in the real basis. Its pair term is
$$
 Z^{-1/2}\overline{B_{ij}}x^{T-2h}(u-r^n s v).
$$
For the adjoint orientation exchange and conjugate $u,v$. Weighted Cauchy with the tiled variance bound, separately for the two trials, gives
$$
 Q\le\sum_{i<j}\frac{|u-r^n s v|^2+|v-r^n s u|^2}{S}
 \le q:=\sum_{i\le j} c\frac{(1+r^n s)^2}{S}.
$$
The second step uses the norm of the matrix with diagonal one and off-diagonal $-r^n s$. The diagonal entries add only nonnegative slack. $S\ge1$ ensures summability. The orientation pairing is important because a single insertion can give different weights to the two directions of the same eigenvalue pair.

## Finite error

Since $S(1-r^2)=1-r^{2n}$, the exact excess of the last scalar coefficient over the drop is
$$
 \frac{(1+r^n s)^2}{S}-(1-r^2)(1-s^2)=\frac{(r^n+s)^2}{S}
 \le\frac{4s^2}{S}.
$$
For $0\le l<k$, pair $r^{2l}$ with $r^{2(k-1-l)}(rs)^2$. Their sum is at least $2r^k s\ge2s^2$. Thus $S(1+r^2s^2)\ge2ks^2$, proving (1) including degenerate eigenvalues. The estimate uses no division by an eigenvalue difference.

## Consequence for the sharp edge

If $Q\ge\eta U_m>0$ for fixed $0<\eta<1$ on successful boxes with $k\to\infty$, then $U_{m+1}\le(1-\eta+2/k)U_m$. Take any $0<\gamma<-\log(1-\eta)/2$. For sufficiently large $k$ this yields $e^{2\gamma}U_{m+1}\le U_m$. The reflected squares in [the register proof](shift-bits.md#3-one-comparison-per-good-box) add for the two orientations, so the drop propagates backwards. The quantifiers require for every lower cutoff on both $m$ and $k$ arbitrarily large refined periods and, there, arbitrarily fine successful meshes. All earlier stencils through $m+1$ must fit. The selected edge is at least $\gamma/2$. Only the continuum limits of fixed readings enter.

[Lean](../../../ym/lean/wightman/shift_odd.lean) checks the scalar error, its sum over modes, the reversed lift, and the passage to the selected edge. The `Modes` data, preceding finite reflection squares and lower bound on $q$ are explicit inputs to `odd_edge`. The spectral expansion and $Q\le q$ above are paper arguments. A lower bound on $Q$ would give the required lower bound on $q$, but an upper bound on $Q$ cannot do so.

Run `uv run python ym/experiments/stress_odd_check.py` for direct finite-matrix checks of the optimized response and the two bounds. The checks use synthetic positive symmetric matrices and complex nonsymmetric marks. For the conditional kernel replays run `CHECK_SHIFT=odd sh checks/openai_continuum.sh` and `CHECK_SHIFT=radial sh checks/openai_continuum.sh`.
