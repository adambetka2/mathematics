# A pressure test for calibrating the two weak lengths

[Weak thermal scale](shift-scale.md) · [Running of the selected history](shift-running.md) · [Wilson torus calculation](shift-thermal.md)

**Status.** The paper calculations below reduce two-sided length comparison to a change of period at fixed bare coupling. Section 2 evaluates the final integral under the existing type of interaction bounds, allowing the bounds to deteriorate with the smoothing index. This draft ends with the residual integral. The replay of the selected history is a separate input. See [the calendar pressure argument](shift-calendar-pressure.md) for the existing route and its dependencies. This argument also uses the weak-volume results in the linked research notes, with their stated proof status.

## 1. Only a leading pressure coefficient is needed

Write $s_j=\log D_j$, $B_j=\bar\beta+\sigma s_j$, $L_j=D_{j+1}/D_j$. Let $\beta=\beta_{N,p}$ be the **actual bare coupling** selected at the physical period $R_p$. For a fixed sufficiently large exponent $A$ put
$$
 q_m=4\left\lceil(\log B_m)^A/4\right\rceil,
 \qquad \ell_{N,m}=q_m D_N/D_m.
$$
The pressure $P_\beta(\ell)=81\log Z_\beta(\ell)-\log Z_\beta(3\ell)$ uses symmetric four-tori at the same coupling in both terms. The two physical periods in this test tend to zero in the published units.

**Criterion.** Assume the [weak pressure formula (2)](shift-scale.md#1-statements). Suppose that whenever $m\to\infty$ and $s_m=o(s_N)$, uniformly along sequences of $p$,
$$
 P_{\beta_{N,p}}(\ell_{N,m})=(40d+o(1))\log B_m,
 \qquad d=\dim\mathfrak g .                                      \tag{1}
$$
Then $|\log D_\circ(\beta_{N,p})-s_N|=O(1)$ as $N\to\infty$, uniformly in $p$. For just the upper bound $D_\circ/D_N=O(1)$ it suffices to have **any finite uniform upper bound** on $P/\log B_m$. For just the lower bound a **strictly positive uniform lower bound** suffices.

Indeed $h=\log D_\circ-s_N=o(s_N)$ by [the selected running](shift-running.md#2-inputs-from-the-constructed-history) and $\log D_\circ=\beta/\sigma+O(\log\beta)$. Suppose $H=|h|\to\infty$ along a subsequence of one sign. The [thermodynamic delay](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Therm/Request.lean#L12-L26) gives $L_j\le\log B_j$. Thus the first $m$ with $s_m\ge x$ overshoots $x$ by $O(\log\log(3+x))$. Put $w=\exp\sqrt{\log H}$.

* If $h=H$, take $x=w$. Then $u=\sigma(h+s_m-\log q_m)\sim\sigma H$ and $\log B_m\sim\sqrt{\log H}$.
* If $h=-H$, take $x=H+w$. Then $u\sim\sigma w$ and $\log B_m\sim\log H$.

Both choices have $s_m=o(s_N)$ and $\ell_{N,m}=o(D_\circ)$. Thus $P=(40d+o(1))\log u$. The quotient $P/\log B_m$ tends to infinity or zero, respectively, proving the claims. This avoids matching the finite parts of two different renormalization prescriptions. Taking $w=\sqrt H$ instead gives the limiting quotients $80d$ and $20d$, which already contradict (1).

A simpler one-sided test is a cutoff-uniform bound on $P_\beta(R_*D_N)$ at **one fixed** positive integer $R_*$, independent of $p$. If $D_\circ/D_N$ diverged along a subsequence the weak formula would force this pressure to diverge. Using $R_p$ in this argument gives a bound for fixed $p$ with a constant allowed to depend on $p$.

## 2. A small torus with the final represented density

Here is the part of (1) that can be calculated from local bounds. Assume the Wilson integrals at $\ell_{N,m}$ and $3\ell_{N,m}$ admit exact representations on sides $r=q_m,3q_m$ with the level-$m$ budgets of [the selected history](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L153-L230). Use a common path array and clip, allowing different regular and forced activities, inverse couplings $b_r\in[B/2,2B]$ and vacuum scalars $v_r$, where $B=B_m$. Write $v_r$ per residual site, so that it contributes $r^4v_r$ to $\log Z$. This is a hypothesis on a new pair of tori.

With $q=q_m$ and $A$ sufficiently large and fixed, the result is
$$
 P_\beta(\ell_{N,m})=40d\log B+
 81q^4\left(v_q-v_{3q}-\frac{3d}{2}\log\frac{b_q}{b_{3q}}\right)
 +O(1+\log\log B).                                              \tag{2}
$$
In particular the bracket can be charged together. An error $o(q^{-4}\log B)$ in this combination suffices. The power $3d/2$ comes from the transverse Gaussian dimension per site.

### Removing the flags

Let $t=B^{-1/2}M$ and $M=\exp((\log\log B)^2)$. The [path budgets and placement masks](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/PathActions.lean#L133-L245) and the thermodynamic delay give a direct coefficient $c_0>16c_{\rm lin}$ with $c_{\rm lin}\ge10/\log B$, row weight at most $C\log B$ and exponential path width at least $10/\log B$. All fixed path moments of these rows are bounded by fixed powers of $\log B$. The bilinear, cubic and quartic terms together have absolute cost bounded by
$$
 Cr^4\left(B^{o(1)}t^2+B\log B\,(t^3+t^4)\right)=o(1)
$$
even off the good set, since a surviving atom requires each of its curvature slots healthy. Regular terms cost at most $r^4 B^{-11/10}$. Summing absolute forced coverings costs at most $\exp(r^4 e^{-M^{1/5}})$ by the exponential series, and on the good set the gas equals one.

Remove the scalar. A single chord above $t$ costs at least $c M^2/\log B$ from the clipped direct term. All row squares are nonnegative. This error is negligible relative to the integral on links within $B^{-1}$ of identity, which is at least $\exp(-C r^4\log B)$. On the good set only the uncut direct and row squares matter. Extending those squares to the entire group costs the same negligible error by the direct lower bound. Thus, to relative $1+o(1)$, the remaining integral is $\int e^{-b_r H}$ with
$$
 H=\tfrac12\operatorname{av}_{s}\sum_f
 \big(c_0\operatorname{chord}^2((sU)_f)+|R^{sU}k(sU)_f|^2\big),
$$
using the transported rows, curvature and signed-axis conventions of [the running calculation](shift-running.md#2-inputs-from-the-constructed-history). Here and below $S$ denotes the ordinary Wilson cost. The direct bound and the row triangle inequality in $\ell^2$ give
$$
 c(\log B)^{-1} S\le H\le C(\log B)^2 S .                      \tag{3}
$$

### The transverse determinant

A comparison of all Gaussian integrals using (3) alone would lose an extensive term. Instead use the [torus charts](shift-torus.md#3-volume-and-normal-integration) and compute the change of determinant at a flat field. Let $D(p)$ be the lattice curl symbol and $\lambda(p)=\sum_j|e^{ip_j}-1|^2$. Write $K(p)$ for the per-color Hessian of $H$ at identity on the cover, and $P_\parallel(p)$ for the orthogonal projection onto the gradient. For $p\ne0$ define
$$
 F(p)=\tfrac12\log\det\big(P_\parallel(p)+K(p)/\lambda(p)\big),
 \qquad F(0)=0.
$$
The determinant uses all four link directions. At zero momentum the face metric is exactly $c_0 I+R(0)^*R(0)=I$ in each signed channel. The matrix inside the logarithm is therefore $I+O((\log B)^C|p|)$ near zero and its inverse is bounded by $C\log B$ everywhere away from zero. On rescaled rings $|p|\sim\rho\le 1$ all derivatives through order six of its difference from $I$ in the rescaled coordinates cost $O((\log B)^C\rho)$. This follows by factoring $K=D^*\mathcal M D$ in each channel, using $D^*D/\lambda=I-P_\parallel$ and the path moment estimates on $\mathcal M-I$. The same bounds hold for $F$, using the integral of the derivative of log determinant on the segment from $I$ for order zero. The smooth region away from zero has the corresponding bound at $\rho=1$. The exponent $C$ only uses finitely many row moments and is independent of $A$.

A smooth dyadic partition and six integrations by parts give
$$
 |\widehat F(n)|\le C(\log B)^C
 \sum_{\rho\le1}\rho^5(1+\rho|n|)^{-6}
 \le C'(\log B)^C(1+|n|)^{-5}.
$$
Thus the sum over any translated mesh of side $r$ differs from $r^4\int F$ by $O((\log B)^C/r)=o(1)$, using normalized momentum measure. Omitting a mesh point at distance $O(1/r)$ from zero costs the same. Take $A>C$.

To apply this fact, write $a/r$ for the parallel constant coordinate in a chart and $u$ for the transverse coordinate. At commuting $a$ the background is flat. Simultaneously diagonalize the adjoint twists and $\operatorname{ad}a_i$ on complexified color. In the corresponding flat frames the modes have translated momenta $p'=p+O(|a|/r)$. Every transported row sees precisely the phase of its lifted path displacement. Derivatives on its transport drop out since the background curvature vanishes. The differential of the link exponential and the projection of the original transverse slice to the new quotient are common changes of coordinates for both Hessians. For $p\ne0$ this projection is invertible by the fixed small chart radius and the lower bound $|p|\ge c_H/r$ in that chart. Hence the half log determinant ratio is exactly the sum of $F(p')$ over the original nonzero modes with color multiplicities. In particular it is $d r^4\int F+o(1)$. The complementary zero-frequency directions are excluded in both normal determinants.

For $Q(a)=\tfrac12\sum_{i<j}|[a_i,a_j]|^2\le B^{-1/4}$, [the commuting approximation](shift-zero.md#1-commuting-tuples-in-a-lie-algebra) gives a commuting tuple within $O(B^{-1/16})$. Enlarge the small charts slightly for this comparison. All fixed derivatives of the normal Hessians and the change to the curl metric cost at most fixed powers of $\log B$, including the dimension factor. This follows from the path moments and the inverse nonzero momentum bound. At the commuting tuple (3) compares Hessians, since both costs vanish there, and the Wilson normal Hessian is uniformly positive. The variation to $a$ therefore preserves a lower bound $c/\log B$ and changes the log determinant ratio by $o(1)$. The gauge Jacobian is common.

### Integrating constant modes

By (3) it suffices in each fixed chart to keep $Q(a)\le B^{-1/4}$ and $\|D u\|_2\le B^{-1/4}$. The [Wilson coercivity on the charts](shift-block-shape.md#4-normal-integration) makes the discarded integral exponentially small even compared with $\exp(-C r^4\log B)$. Translation in the twisted frames fixes the constant tuple, and there is no translation-invariant normal direction. Thus the linear normal term vanishes. The Gaussian integration argument of that section applies with inverse Hessian and all fixed Taylor costs polynomial in $\log B$. Explicitly, in standardized normal coordinates $Y$ the cubic error on $|Y|\le B^{1/16}$ is bounded by $(\log B)^C B^{-1/2}(1+|Y|^3)=o(1)$. The Hessian varies by $O((\log B)^C B^{-1/4})$ on the retained tube, so the remaining tail is negligible by Gaussian domination. The Jacobian has the same Taylor control.

After extracting $\exp(-d r^4\int F)$, the [Wilson chart formula](shift-torus.md#3-volume-and-normal-integration) consequently applies to relative $1+o(1)$ with $b_rH(a/r)$ in the constant exponential. The [Wilson determinant correction](shift-twisted.md#2-turning-on-the-constants) is bounded on this tube. By (3) and [the quartic bound](shift-zero.md#2-consequences-for-lattice-chart-integrals), the constant integral has the same upper power of $B$ as for Wilson with a loss of at most powers of $\log B$. In detail a centralizer of dimension $k$ with center of dimension $z$ contributes at most $B^{k/2+z}(\log B)^C$ after the extensive factor, and $k/2+z\le d/2$. For the matching lower power use just the identity chart and $|a|\le B^{-1/4}(\log B)^{-1}$, whose measure is $c B^{-d}(\log B)^{-4d}$. The remaining zero-mode prefactor there is proportional to $b_r^{3d/2}$ up to bounded shape factors.

Writing $a_b$ for [the Wilson extensive factor](shift-thermal.md#2-assembly-from-the-gauge-charts), we have proved
$$
 \log Z_\beta(rD_N/D_m)=
 r^4(v_r+\log a_{b_r}-d\!\int F)+\tfrac d2\log B+O(1+\log\log B).
$$
The two path arrays are common, and $\log a_b=\mathrm{const}-(3d/2)\log b$. This gives (2).
