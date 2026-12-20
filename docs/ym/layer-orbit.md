# A global cost for a Wilson layer opposite the flat orbit

[Layer integral and notation](layer.md) · [Lean comparison lemmas](../../ym/lean/ym_mass_gap/layer/orbit.lean)

## 1. Statement

Here is a **paper bound** uniform over the spatial torus and the entire SU(2) boundary field $A$. Use the electric part of the one-step physical Wilson transfer on an even cubic torus in three spatial dimensions. The other boundary is flat with trivial holonomy. Define
$$
 s(A)=\min_{p_x\in S^3}\frac12\sum_{e=xy}|p_x-A_ep_y|^2,
 \qquad \Delta(A)=-\log\frac{Z_b(A,I)}{Z_b(I,I)}.
$$
This compares the exact layer integral to the best gauge alignment. Neither field strength nor support is restricted. For $b\ge1$ put $D=2\log b+2$. Then for all sufficiently large $b$,
$$
 \boxed{\qquad
 \left(\frac b2-10000D^2(1+\log b)\right)s(A)
 \le \Delta(A)\le b s(A).\qquad} \tag{1}
$$
In particular there is **no additive error** on arbitrarily small displacements. The explicit constants give a very late threshold. At small $s\le 1/(2048D^2)$ the stronger lower coefficient is $b-1600D^2$. A second case with asymptotic coefficient $b$ is in §5. This is a fixed-boundary integral. It is not the diagonal-normalized kernel, and the factor $Z_b(A,A)$ cannot be discarded in applying it to physical correlations.

At a minimizing gauge write $A_e=c_e+a_e$ with $c_e$ real and $a_e$ imaginary. Then $s=\sum_e d_e$ with $d_e=1-c_e\ge0$, and $\|a\|^2\le2s$. The first variation at each vertex gives $\operatorname{div}a=0$. Indeed under $A_{xy}\mapsto e^{-t h_x}A_{xy}e^{t h_y}$ the derivative of its real part is $(h_x-h_y)\cdot a_{xy}$. In the flat spin law,
$$
 e^{-\Delta}= e^{-bs}\mathbb E_0\exp\left[bJ_a + b\sum_e d_e (1-q_x\cdot q_y)\right]. \tag{2}
$$
Since $\mathbb E_0 J_a=0$, Jensen gives $\Delta\le bm s\le bs$, where $m$ is the nearest-neighbor dot mean.

## 2. Arbitrary size by affine Gaussian domination

First allow any orthogonal transports $R_e$ on $\mathbb R^4$, including $q\mapsto A_e q C_e^{-1}$. Write $L_R=D_R^*D_R$ for the covariant graph Laplacian with $(D_R q)_e=q_x-R_eq_y$. Optimize over nonnegative numbers $w_x$ such that $W=\operatorname{diag}(w_x I_4)\le L_R$. Put $\tau=\max\sum_x w_x$. This maximum exists because each $w_x$ is bounded by the degree. If $L_R$ has a kernel, a nonzero parallel vector has constant positive length on the connected graph. Hence $\tau=0$ and the estimate below follows from reflection alone.

Assume $L_R>0$. Use [the Gaussian shift argument](layer.md#3-how-much-can-the-integrated-spins-cancel) with this $W$. Write $P=L_R^{-1/2} W L_R^{-1/2}\le I$. Unit spin length gives $(q,Wq)=\tau$, so
$$
 \Delta_R\ge\frac{b-1}{2}\tau+\tfrac12\log\det(I-(1-b^{-1})P)
 \ge\frac{b-1}{2}\tau-\tfrac12\log b\operatorname{Tr} P.
$$
The second step is the chord bound for the logarithm on $[b^{-1},1]$.

With $V$ the number of sites and $\mu=1/V$, each scalar diagonal entry of $(L_R+\mu)^{-1}$ is at most two. To see it expand the resolvent in powers of the twisted adjacency divided by $6+\mu$. A closed walk gives an orthogonal matrix with diagonal entries at most one. Replacing every transport by identity bounds the series by the untwisted diagonal. Its constant mode contributes one, and §2 of the layer calculation bounds the remaining modes by one. In an eigenbasis of $L_R$ let $l_i>0$ denote its eigenvalues and $v_i$ the diagonal of $W$. Since $0\le v_i\le l_i$,
$$
 \operatorname{Tr}P=\sum_i\frac{v_i}{l_i}
 \le\sum_i\frac{v_i}{l_i+\mu}+\sum_i\frac{\mu}{l_i+\mu}
 \le8\tau+8.
$$
In the first sum evaluate the trace in the original site basis. Thus
$$
 \boxed{\quad\Delta_R\ge[(b-1)/2-4\log b]\tau-4\log b.\quad} \tag{3}
$$
This part holds for both fluctuating boundaries. Its comparison parameter can vanish on the diagonal even when the integral has a substantial free energy.

## 3. Recovering a single quaternion at each site

Equivalently $\tau$ is the infimum of $\operatorname{Tr}(L_R X)$ over real positive semidefinite $X$ whose four-component diagonal blocks have trace at least one. For clarity, weak duality follows by taking the trace against $L_R-W$. For the reverse inequality when $L_R>0$, the cone of pairs
$$
 (d,t),\qquad d_x\le\operatorname{Tr}X_{xx},\quad t\ge\operatorname{Tr}(L_R X),\quad X\ge0
$$
is closed by the trace bound on $X$ for bounded $t$. Separate $(\mathbf1,t_0)$ below the infimum by a linear functional nonnegative on the cone. Its coefficients have the form $(-w,\alpha)$ with $w\ge0$, $\alpha\ge0$. Since $X$ can have arbitrarily large diagonal blocks, $\alpha=0$ would force $w=0$. Normalize $\alpha=1$ to get $W\le L_R$ and $\sum w_x>t_0$. With a parallel vector both values vanish.

Now specialize to $R_e q=A_e q$. A rank-one matrix from a minimizing spin array gives $\tau\le2s$. We claim $s\le\tau$. Realize a feasible $X$ as the second moments of random quaternions $p_x$. Divide each by its root mean squared length, at least one. No expected edge energy increases, since $2-2u\le r^2+t^2-2rtu$ for $r,t\ge1$ and correlation $u\le1$. Multiply the whole vector on the right by a single independent Haar quaternion. The edge energies are unchanged, since the transports act on the left. The new marginal covariance is $I_4/4$ and the cross blocks commute with every right multiplication.

Take a centered real Gaussian with these same second moments. On any transported edge, after multiplying both endpoints by two, the pair has law
$$
 U,\quad Y=\rho U+\sqrt{1-|\rho|^2}\,G,
$$
where $U,G$ are independent standard four-dimensional Gaussians and $\rho$ acts by quaternion left multiplication. Indeed the cross block commutes with every right multiplication, so it is multiplication on the left by its value at one. Norm at most one follows by covariance positivity. Project each Gaussian to its unit direction. Almost surely
$$
 |\widehat U-\widehat Y|^2\le \frac{|U-Y|^2}{|U||Y|}
 \le\tfrac12|U-Y|^2(|U|^{-2}+|Y|^{-2}).
$$
The two terms have the same expectation by the reverse regression with $\bar\rho$. Using $\mathbb E |U|^{-2}=1/2$ by radial integration gives
$$
 \mathbb E|\widehat U-\widehat Y|^2
 \le |1-\rho|^2+2(1-|\rho|^2)\le2(2-2\operatorname{Re}\rho).
$$
The last parenthesis is the expected chord square before projection in the original unit-variance normalization. Therefore $2s\le2\tau$ by averaging the admissible unit arrays and taking the infimum. This rounding is precisely where a flat boundary is used. Right multiplication need not commute with the transports of a general pair. For $b\ge1+8\log b$, (3) yields the large-displacement bound
$$
 \Delta\ge[(b-1)/2-4\log b]s-4\log b.
$$

## 4. Remove the additive cost

Use (2) when $2048D^2s\le1$. For $a\ne0$ take $T=bJ_{a/\|a\|}/(8D)$. By [the transverse exponential bound](layer.md#3-how-much-can-the-integrated-spins-cancel) and concavity of the $1/D$ power, $\mathbb E e^{|T|}\le(2e b^2)^{1/D}\le e$. Let $\lambda=16D\|a\|\le1/2$. Centering and $x^2 e^{-|x|/2}\le4$ show
$$
 \mathbb E e^{2bJ_a}=\mathbb E e^{\lambda T}\le1+2e\lambda^2.
$$
For $a=0$ the left side is one. For each bond $B_e=1-q_x\cdot q_y$, the shift inequality on that bond averaged over a standard four-dimensional Gaussian gives $\mathbb E e^{t b B_e}\le(1-t)^{-2}$ for $0\le t<1$. Convex averaging with weights $d_e/s$ gives $\mathbb E e^{2b\sum d_e B_e}\le(1-2s)^{-2}$ for $s>0$. Apply Cauchy–Schwarz to (2) and use $-\log(1-2s)\le4s$. The log correction is at most $512eD^2s+4s\le1600D^2s$. The case $s=0$ is exact by gauge invariance. Together the two ranges imply (1).

## 5. A growing displacement with the sharp coefficient

Take constant links in each direction $A_j=\exp(u_j\theta_j/L)$, $|\theta_j|\le\pi$, with arbitrary unit imaginary axes $u_j$. They need not commute. On a line in direction $j$, the twisted difference Laplacian has bottom $2(1-\cos(\theta_j/L))$ by the scalar Fourier frequencies shifted by $\pm\theta_j/L$. Constant quaternions attain this in each direction. Therefore
$$
 s=V\sum_j(1-\cos(\theta_j/L)),\qquad \tau=2s.
$$
The constant diagonal potential equal to the sum of those bottom eigenvalues proves the second equality. Thus $\Delta/(bs)\to1$ uniformly over all such fields with $s>0$ and all $L$, by (3) and §4. In particular for fixed nonzero angles $s$ grows linearly with $L$. This regime lies outside the bounded rescaled profiles of the local limit.

[The layer experiment](../../ym/experiments/layer.py) uses perpendicular color axes with $\theta_1=\pi/3$, $\theta_2=\pi/4$, $\theta_3=0$. It factors out $e^{-bs}$ before averaging. In [the run](../../ym/data/layer.txt) at $b=48$, $bs$ was 163.70 and 328.59 at $L=4,8$, respectively. The estimated cost fractions were 0.98761 and 0.98680. They are finite-spin-layer Monte Carlo checks, with no control of rare-event bias by the reported batch errors.

The [Lean comparison](../../ym/lean/ym_mass_gap/layer/orbit.lean) checks the regularized trace inequality, scalar Gaussian rounding estimates, determinant cost and joining the two ranges. The reduction from the Wilson integral, matrix arguments, convex duality and Gaussian representation are on paper. This leaves the cost in a **moving background** and its cumulative effect on physical transfer times unresolved.
