# Bounds that persist under the nonlinear integration

[Real integral and coordinates](shift_block_chart.md) · [Linear calculation](shift_block_fourier.md)

We prove the derivative bounds used in the block step. Three features are useful. A change of coordinates at the minimum makes the first variation quadratic in the fluctuations. Gauge invariance controls the unsuppressed parts of the third and fourth derivatives. The fifth derivative already contracts by scaling in four dimensions. We do not Taylor expand the action by the **total size** of the fluctuations.

## 1. Statement

Use $V,\alpha,\Phi,H,H^+$ of the [chart calculation](shift_block_chart.md). Denote by $O_m$ a constant allowed to depend on the fixed induction bounds, and when necessary on the tube radius. There are a fixed $\rho>0$, a fixed sufficiently large odd $m$, and bounds $M_k$ in [(1)](shift_block_chart.md#1-uniform-bounds-used-in-a-step) there with the following properties. Starting at the Wilson action, the current and derivative estimates and the bounds (1) of the [Fourier calculation](shift_block_fourier.md#2-hessian-and-output-bounds) hold through $J\le c_m\beta$ steps, provided the minimum side at the output is sufficiently large, and $\beta$ sufficiently large. Constants can depend on the group. With $K_j$ the infinite flat Hessian at step $j$ and $\mathcal R$ the transformation (4) of the Fourier note,
$$
        \|K_{j+1}-\mathcal R K_j\|_\rho\le C_m/\beta,\qquad
                   |\eta_{j+1}-\eta_j|\le C_m/\beta.                 \tag{1}
$$
The norm in (1) is the exponential row sum. No sign of the running coefficient is assumed.

## 2. Localization of cumulants

We give details about the exponents because using the weakest real eigenvalue of a tree-coordinate conditional matrix as the spatial decay exponent could invalidate scale contraction. Let $Y=\sqrt\beta(\alpha-\alpha_*)$. The Hessian of its negative log density $W(Y)$ is $\Phi_{\alpha\alpha}$. Use the positive mobility $P=M(V)^{-1}$ and the diffusion
$$
          dY=-P\nabla W(Y)\,dt+\sqrt{2P}\,dB_t.
$$
This has the required stationary law by integration by parts. Its differential in initial data solves the equation with coefficient $-I+P(M-\Phi_{\alpha\alpha})$. By (8) of the chart note the evolution has row norm with a fixed exponential weight $b$ at most $e^{-3t/4}$, by Duhamel and Gronwall. Take $b$ a small fixed fraction of the Fourier strip from that note. Thus for functions of polynomial growth, including their first derivatives,
$$
 |\operatorname{Cov}(f,g)|\le C_m\sum_{x,y}
   e^{-b|x-y|}\|\partial_{Y_x} f\|_2\,\|\partial_{Y_y} g\|_2 .         \tag{2}
$$
A block subscript can include all its variable indices. For the proof integrate in time the derivative of $\mathbb E[(P_t f)g]$, using the derivative flow, invariance, Cauchy–Schwarz and the exponential row sum of $P$. The limit is the product of means by strong convexity, or synchronous coupling and polynomial moments. Cutoff approximation removes boundedness restrictions. Reducing $b$ by an absolute factor in this argument is harmless.

Let a list $I$ of at most five external directions stand for unit perturbations in the one exponential chart at $V$. Put $B=D_V\alpha_*$ at this base point. In differentiating the integral at the point, translate $\alpha$ in the integral by the **linear** change $B v$ for the chart variation $v$. Lebesgue measure is unchanged. Write $G_I$ for the corresponding derivative of $\Phi$ at the base point, as a random function of $Y$. We need
$$
             \partial_\alpha G_{\{i\}}(\alpha_*)=0,                 \tag{3}
$$
which follows by differentiating the minimum equation. For $r=|I|\le4$, the quantities $G_I-G_I(0)$ in the $Y$ notation and their $Y$-gradients have every fixed moment norm bounded respectively by
$$
 \begin{split}
    C_m b_r e^{-b\operatorname{diam} I},\qquad
    C_m b_r e^{-b\operatorname{diam}(I\cup\{x\})}
       \quad\text{for the gradient at }x,\\
     b_1=\beta^{-1},\qquad b_r=\beta^{-1/2}\quad(2\le r\le4).
 \end{split}                                                       \tag{4}
$$
Use the implicit formula $B=-\Phi_{\alpha\alpha}^{-1}\Phi_{\alpha V}$ at the minimum. Its row and column sums have a fixed exponential weight. Differentiate the chart and (7) of the chart note, and integrate along the segment from zero to $Y$, twice for the first bound at $r=1$ by (3). All factors have the exponential estimates there. Products with a contracted index have connected supports. For example, the diameter of a union of lists meeting at an index is bounded by the sum of their diameters, so one can sum the unobserved index with the row bounds. Explicit powers of $Y$ in this argument have uniform moment bounds at each participating coordinate. Formula (4) uses derivatives up through $\max(3,r+1)$ only. For the first-order moment bound on $G_I$ itself with $r=5$ use the same coefficient sums without differentiating it.

For clarity on dependence of (4), a cutoff derivative of order $k$ can cost $C_k r_*^{1-k}$. In the terms involving derivatives of $\chi$ beyond its identity region there is at least one participating coordinate larger than $r_*$ in the unscaled variables along the segment. Since $|\alpha_*|\le r_*/4$ componentwise, this costs $C_m e^{-c_m\beta r_*^2}$ by Hölder and the coordinate tail bound. This also pays for any fixed power of $\beta$ at fixed $r_*$. All remaining estimates use the uncut chart, with constants independent of $\epsilon$. In particular the nonsmall constants in (4) for $r=1,2$ depend on $M_2,M_3$ and the chart, and for $r=3$ also on $M_4$. The translation uses just $B$, bounded in terms of the second-order estimates. The exponential bounds for the mixed derivatives are available with a common fixed $b$ independent of $m$ by taking the input fine exponent times $m$ sufficiently large. Finite support of (5) in the chart note costs an $m$-dependent prefactor.

For a partition $\pi$ of $I$ into $q\ge2$ nonempty parts, the joint cumulant has bound
$$
      |\operatorname{cum}(G_D:D\in\pi)|
           \le C_m e^{-b'\operatorname{diam} I}
                                     \prod_{D\in\pi} b_{|D|}.        \tag{5}
$$
Here $b'>0$ is fixed independently of $m$. To prove it, subtract the constants in (4) and expand the cumulant as the sum over partitions with factors $(-1)^{k-1}(k-1)!$ for $k$ moment factors. If a part already spans at least one tenth of the diameter use (4) directly. Otherwise join the at most five external labels at distances below one tenth of the diameter. For positive diameter this graph is disconnected, and each part is in one component. Replace mixed moments across a nontrivial split by products of moments. The resulting cumulant vanishes by independence, as follows also by taking the mixed coefficient of the logarithm of the product of two formal moment series. Each replacement costs a covariance of products. Use (2), the product rule and (4) with Hölder. The sums over the derivative sites have a fixed exponential gain in the separation of the two collections. Diameter zero needs only the moment bound. This proves (5). By summing the remaining at most four external indices we can use these estimates in a row norm at exponent $2\rho$, choosing $2\rho$ strictly below $b'$. Bounded geometry gives a polynomial count of sites within each distance, also on the translated quotients.

## 3. What enters the first five derivatives

Differentiating a log integral at finite volume gives exactly
$$
     \partial_I H^+=\sum_{\pi}(-\beta)^{|\pi|-1}
                                     \operatorname{cum}(G_D:D\in\pi),              \tag{6}
$$
with expectation for a single part, before the final symmetry average. This follows by extracting the multilinear coefficient from the logarithm of the integral ratio. Gaussian domination of the tails from (8) of the chart note justifies differentiation for each finite volume. If $s$ parts have size at least two, the bound in (5) after multiplication by the power of $\beta$ is $O_m(\beta^{s/2-1})$. Thus all terms with $q\ge2$ tend to zero in the row norm for $|I|\le3$. At orders four and five only $s=2$ can cost order one. At order four this means sizes $2,2$, using only $M_3$ beyond the lower bounds. At order five the sizes are $2,3$ or $1,2,2$, using at most $M_4$ beyond the second-order estimate. At order two the sole multi-part term is $O_m(1/\beta)$.

For the expectation term, at orders through four, replace $G_I$ by its value at the minimum at cost $O_m(\beta^{-1/2})$ in the same row norm. At order two this improves to $O_m(1/\beta)$. Indeed expanding the force at the minimum and using $\mathbb E\Phi_\alpha=0$ gives
$$
                   \|\mathbb E(\alpha-\alpha_*)\|_\infty\le C_m/\beta
$$
by the inverse Hessian row bound, the third derivatives and the coordinate second moments. Use this estimate and Taylor through the linear term in $G_I$ with the fourth derivative bound for its remainder. Each contraction has the same exponential row estimates.

The order two at the minimum is the Schur complement. At identity $a_*=0$ exactly by diagonal conjugation. In tree coordinates the only departure of the input Hessian there from the form of the Fourier note is the finite-torus comparison error and the $O(1/\beta)$ Haar Hessian on $a$. The change $a=\bar a+\alpha$ has no effect on a minimized Schur complement. Taking the local limit proves the first part of (1). For rigor in passing to the limit one can first take each fixed entry. The inverse row estimate and the identity for the difference of two inverses identify the limiting Schur complement. Fatou on finite row sums gives the claimed norm. Gauge invariance kills all gradients. Simultaneous conjugation gives a scalar in color because the complexified adjoint representation is irreducible. At zero momentum the kernel vanishes by applying it to $d(p)$ and taking limits from each direction. In midpoint phases coordinate reflections give even powers in every direction for a diagonal entry. For an off-diagonal entry the two corresponding momenta must occur to odd powers and all other powers must be even. Signed permutations and the gradient identity force the quadratic part to be exactly $\eta' D$. Thus the second estimate of (1) follows from the second moments of the row bound. The same argument applies to the error matrix, whose real symbol is bounded by $(C_m/\beta)D$ in absolute form order. Therefore ellipticity with fixed slack follows from the Fourier bounds. Include the symmetry average in this argument.


## 4. Using the small lift in all color directions

We explain how to estimate the leading tensor in the expectation in (6). In the uncut chart the fine links have first derivative, in independent link frames, given by the derivative of
$$
     \exp\big(\bar a(V(v))+\alpha+Bv\big)L(V(v))
$$
at $v=0$. Tree variables are excluded from the exponential. At flat identity and at the minimum with no Haar correction the result is the **tree** minimizing lift. It differs from $T$ of the Fourier note by a gradient with potential zero at the block centers. That potential is given by summing $T$ along each block tree, hence has exponentially summable rows and columns in coarse units. Use the corresponding linear-in-$v$ vertex rotations, exponentiated at the fine vertices, on the fine field **inside the old $H$ only**. This changes no value of $H$, by gauge invariance for all $v$. The signs are chosen so that the corrected first derivative is $T$ at flat identity. In a curved background transport the coefficients of the potential from the tail frames of the coarse directions by shortest coarse paths to the block frame at the vertex. Periodize all paths with their displacements. The coefficients are frozen at the differentiation point in this operation.

Let $T^\natural$ be the corrected first derivative at the minimum. For flat fields on infinite space without Haar the bounds are (3) of the Fourier note. At flat identity on the torus the corrections from the finite side and Haar tend to zero in a smaller fixed exponential norm as the side and $\beta$ increase. At arbitrary fields in the allowed tube the corrected derivative in any fixed local tree gauge converges, uniformly on fixed tuples, to the same flat formula as $\epsilon\downarrow0$, minimum side and $\beta$ large. In detail the Hessian and mixed derivative in $B$ have this property by the interior comparisons in section 2 of the chart note and (9) there. For their inverses apply the inverse difference formula first on a fixed patch with tails controlled by exponential row and column sums. The transport paths of bounded length converge to identity in the common gauge, and the long ones have exponential tails. This argument also shows that the comparison of norms of entries uses no common global frame. With the supremum over backgrounds inside the sums, the first derivative satisfies
$$
  \sup_x\sum_E e^{b'' |x/m-y_E|}|T^\natural_{x,E}|\le C/m,\quad
  \sup_E\sum_x e^{b'' |x/m-y_E|}|T^\natural_{x,E}|\le C m^3 .          \tag{7}
$$
Here $b''$ is a fixed smaller exponent. The constants can be twice the constants of the flat bound after summing the exponential weights, for fixed $m$ and sufficiently small $\epsilon$. The second bound uses at most $C m^4$ fine links per block. The same holds for the first derivative at other $\alpha$ in the uncut chart with a participating link inside the cutoff, since the change is $O_m(r_*)$ in the stronger weighted bounds. All higher derivatives of the parameterized fine links have uniformly summable rows with fixed exponent and $m$-dependent constants, using the local change of charts, $B$ and the fixed rotations. These bounds require no derivative of $B$.

By the chain rule, the order $k$ contribution containing $\partial^k H$ differentiates once on each of $k$ fine links and pairs each index with such a first derivative. Other terms use at most $M_{k-1}$, or differentiate the penalty, Jacobian or extension. In the case $k=5$ use (7) for this direct contraction. When one of the at most five participating variables is outside the identity region of its cutoff the corresponding expected term is $o(1)$ in the row norm, using the fixed cutoff bounds, (1) of the chart note, the coordinate tail and a union bound on those indices only. For the other terms, for the row of a fixed first external label, the first lift costs $C m^3$ by the second bound of (7). Each of the four other lifts costs $C/m$ by the first, the old tensor costs $M_5$. Diameters in the output are bounded by the fine diameter divided by $m$ plus the sum of the displacement lengths of the lifts and a bounded constant. This gives
$$
   N_5(H^+;\rho)\le (C/m)M_5+C_m(M_2,M_3,M_4)+o(1).                  \tag{8}
$$
The last error for fixed induction constants tends to zero as $\beta$ tends to infinity after choosing $\epsilon$. The displayed lower-order constant is independent of $M_5$ and inverse powers of $\epsilon$. The terms from (6) requiring $M_5$ beyond the direct contraction are all small, as verified in section 3.

## 5. Third and fourth order at flat identity

For these orders one can evaluate the single-part term at the minimum. In estimating the direct contraction one may further replace the old tensor and the corrected lift there by their flat infinite versions, up to arbitrary small error in the output row norm. Indeed use the interior comparison to order four, the comparison of $B$ just given, and the uniform stronger exponential tails, first for tuples within a fixed large distance in coarse units. In those tuples all link frames can use the same local gauge. Sum over the finitely many variables of the fixed neighborhood before sending the error to zero. This argument holds with a supremum over backgrounds in each summand. It also proves the corresponding replacement at order two with **all** terms of the one-part derivative, so the full $N_2(H^+;\rho)$ is bounded by the absolute row sum bound on $\mathcal R K$ with arbitrarily small error. On the quotient, tuples near the anchor lift uniquely until a fixed fraction of the side, and larger diameters have the stronger exponential tail.

Let $C_k$ denote the flat infinite tensor. We need the following Ward identity in a quantitative form. Contract one slot with a **constant** link field, a given Lie algebra vector in one orientation, at all sites. With the other slots kept at specified links the resulting array is determined by $C_j$ for $j<k$. Its exponentially weighted anchored row sums at half the input exponent are bounded by a constant times $\sum_{2\le j<k}M_j$, for unit vector input. To prove this take an infinitesimal gauge function $\phi(x)$ affine in that coordinate, zero at the anchor. Its differential is the constant input. In exponential coordinates gauge variation is the derivative at $t=0$ of
$$
         \log\big(\exp(-t\phi(x))\,\exp A_e\,\exp(t\phi(x+\mu))\big).
$$
Differentiate the zero first variation $k-1$ times at $A=0$. The term with no derivatives on the gauge vector is the stated contraction. All other terms have a nonempty collection of specified indices on the same link, differentiation of the displayed vector bounded by $C(1+\text{distance to anchor})$, and a tensor of lower order. The first derivative is zero. This proves the bound, with polynomial weights absorbed by half the exponential. The affine gauge computation is justified by truncating the gauge away from the anchor before taking the infinite-volume limit and finally removing the truncation by the exponential row bounds.

For $k=3$ keep fine index 1 fixed. In slots 2 and 3 write the lifted field as its value for the same orientation based at the vertex of index 1 plus the difference from that value. Expand the two sums. A constant slot is handled by the preceding Ward identity and costs at most $C_m(M_2)$ after the other sums. The value in that slot can depend on index 1, which remains fixed when the Ward identity is applied. The term with two differences costs
$$
                   C m^3 m^{-2} m^{-2} M_3=(C/m)M_3.
$$
Here (3) of the Fourier note gives a factor $C/m^2$ per difference times the fine distance, by summing along the coordinate path. With output exponential weights a path of length $s$ additionally costs at most $e^{C\rho s/m}$. The powers of $s$ and these exponentials are absorbed by the old row weight, with constants depending on the fixed $\rho$ and independent of $m$. For $k=4$ perform this subtraction in just slot 2. The constant term uses the lower tensors, and the difference term costs $C m^3 m^{-2}m^{-1}m^{-1} M_4$. Consequently
$$
 \begin{split}
      N_3(H^+;\rho)&\le (C/m) M_3+C_m(M_2)+o(1),\\
      N_4(H^+;\rho)&\le (C/m) M_4+C_m(M_2,M_3)+o(1).                 \tag{9}
 \end{split}
$$
Here the errors can be made arbitrarily small in the order of choices just described. In the fourth-order estimate the two-part term of sizes $2,2$ has been included in the lower-order constant.

## 6. Order of choices

Take the strip, ellipticity limits and real row bounds with slack as in section 3 of the Fourier note. The strips available from the lifted map, conditional inverse and transported matrix can all be decreased by fixed absolute factors. Products in (2)–(7) involve at most five external derivatives. Choose a fixed $\rho$ smaller than all the resulting output exponents by a fixed factor, then $M_2$ with slack at this exponent. Increasing $m$ makes $m\rho$ exceed every exponent needed from the input. Take $m$ also large enough that the three coefficients $C/m$ in (8)–(9) are below $1/4$, for the curvature contraction of (6) of the chart note and for the counting requirement in the repair proof. All these conditions on $m$ use constants independent of $M_3,M_4,M_5$. One may choose the bound $t_*$ for (8) of the chart note, the relative cutoff radius $c_*$ and the truncation radius $r_1$ using the flat kernels at this point. Only the smallness **eventually** required of the tube uses the higher bounds. Take $M_3$, then $M_4$, then $M_5$ sufficiently large in that order, including the original Wilson norms. The agreement constants are chosen as in the chart note. Take the tube sufficiently small depending on these fixed bounds, then the minimum side and $\beta$ large. With these choices the estimates reproduce themselves. Gauge invariance and signed permutations hold by the chart and the symmetry average. At the start $\eta=1$, and the second estimate of (1) keeps $\eta$ in $[1/2,2]$ through the stated number of steps by reducing $c_m$. This completes the induction.

