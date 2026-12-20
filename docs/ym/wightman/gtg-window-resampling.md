# A uniform Wilson estimate for bounded angular measurements

20 December 2026 · [Direct approach](../rigidity/gtg-direct.md) · [Setup and weak-field calculation](gtg-smoothed-history.md) · [Physical stress target](../status.md)

**Paper argument for review.** This strengthens the short-distance result to allow discontinuous angular cuts and functions that change with the cutoff. The estimate distinguishes an ordinary variance from a reflected norm. It leaves out probes concentrated on events of superpolynomially small probability and does not give a mass gap.

## 1. Statement

Keep all the assumptions and notation of [the smoothed history calculation](gtg-smoothed-history.md#1-the-input-and-the-measurement), including its use of [`Therm.homes`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Therm/Caprice.lean#L58-L66) in the interior of the construction. Use a fixed finite collection of windows of the form (2) there, in a common frame, with **distinct fixed limiting times** in units of $h$. A single window is also allowed. Write $X\in\mathbb R^D$ for the list of the two scaled colors in each window. Here $D$ only counts components.

There are centered Gaussian laws $\gamma_\Sigma$ with explicit covariance matrices $\Sigma=\Sigma_{N,p,m,h}$, given below, for which
$$
 \boxed{\quad
   \big|\mathbb E_\mu g(X)-\mathbb E_{\gamma_\Sigma}g\big|
       \le o(1)\,\mathbb E_{\gamma_\Sigma}|g|
            +O_M(B^{-M})\|g\|_\infty .
       \quad}                                                     \tag{1}
$$
This holds simultaneously for **all bounded real Borel functions** $g$ and each fixed $M>0$. The constants may depend on the fixed windows and $M$. The law $\mu$ is the actual level-$m$ marginal of the selected history. The covariance tends to [the kernel (3)](gtg-smoothed-history.md#2-a-local-weak-field-calculation) times the identity in the two slots and color. The finite covariance inside (1) is important for rare-value tests.

As a result a single positive advance at this measurement scale contracts all centered, gauge-invariant functions of the two colors, up to a small additive error measured against their **ordinary** variance. Section 5 gives the precise uniform statement for the projected measurements on $U_N$.

## 2. A right inverse for changing the measured colors

Work in the local box of [sections 3 and 4](gtg-smoothed-history.md#3-integration-by-parts-with-a-local-test) of the moment proof. Enlarge the truncation radius of the inverse derivative arrays to $R=(h+\ell)^{1000}$. Take $q$ much larger than $R$ and all energy collars, still a fixed power of $\ell$. Thus $q\le B^{10}$ eventually. All paths and tree sizes used below have size at most fixed powers of $\ell$. Let
$$
        L_0=\ell^{240},\qquad \delta_1=B^{-1/2}\ell^{300},
        \qquad \tau=2\delta_1 .
$$
The [calendar mask threshold](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L67-L76) exceeds $4\delta_1$ eventually, since $\exp((\log\log B)^2)$ dominates each fixed power of $\ell$. Use the indicator threshold $\tau$ in `Attempt`. The wider cutoff permits the whole resampling path to stay in the local chart. Call the local field good to size $u$ if all face chords based within $3q/4$ of the box center are at most $u$.

For each coordinate $j$ of $X$ let $a^j$ be the sum of the truncated inverse derivative arrays for its test $\phi^{(j)}$ in the moment proof. Write $\tilde a^j$ for the same sum before spatial truncation. Define
$$
                  \Sigma_{ij}=\langle\phi^{(i)},d\tilde a^j\rangle .
$$
Indeed $d\tilde a^j=\Pi\sum_{n=0}^{31}[(I-M_{\rm op})\Pi]^n\phi^{(j)}$, with $M_{\rm op}$ the operator denoted by $M$ in that proof. Use just the first term for $m=N$. Each alternating product starting and ending in $\Pi$ is self-adjoint. The formula is translation invariant, invariant under time reflection in the face convention and identical in each color. The last two assertions use the whole signed-axis average and the same row truncation in all channels. The limiting covariance in (3) there is positive definite at distinct times. For each nonzero spatial frequency the scalar kernel $e^{-|k||t-s|}$ on a list of times is strictly positive definite, as seen by successive independent Gaussian increments with variances $1-e^{-2|k|(t_{i+1}-t_i)}$ on an increasing list. The frequency weight is positive on a set of positive measure. Thus both $\Sigma$ and $\Sigma^{-1}$ are bounded uniformly for large $m,h$.

Let $V_j$ be the sum of the four scaled rotation fields from the moment proof for $a^j$. Each direction uses its own tree, rooted at the **same site**. Components at edges $e$ act by left rotations with velocity given by the array in the tree frame, divided by $\sqrt b$. Each direction's tree is unchanged by that direction, so the divergence of $V_j$ for product Haar in the active links is zero. This statement concerns the sum of four vector fields. Their flows need not commute. The active links are the union of their supports. Terms with different trees may depend on other active links.

Let $A_0$ be the unmasked truncated path action anchored within $q/2$, and $E_0$ the regular activity sum there. Define $J_{ij}(U)=V_j X_i(U)$. On fields good to size $\delta_1$ we have
$$
 \begin{split}
 \sup_e |(V_j)_e|&\le C/\sqrt b,\\
 \|J-\Sigma\|+\max_k\|V_k J\|&=o(L_0^{-2}),\\
 |V_j A_0-X_j|&=o(L_0^{-1}),\qquad
 |E_0|\le B^{-11/10+o(1)} .                                        \tag{2}
 \end{split}
$$

To check the first line use the second line of [the Fourier bounds (8)](gtg-smoothed-history.md#4-extracting-the-covariance-without-a-boundary-assumption). The factor $h^{-1}(1+\log h)^C$ is bounded even when $h$ grows slowly. For the second, the first variation in each tree is the deterministic tested curl up to $O(B^{-1/2+o(1)})$ and the discarded tails. For the second variation, every derivative of a transported word costs at most its length times $C/\sqrt b$. A derivative of the tree frame in a different field has the same bound with the tree path length. Each term of the second variation of the measured color thus has two factors $b^{-1/2}$ and just one factor $\sqrt b$, with all counts polynomial in $\ell$. The use of a common root avoids a varying global rotation of order one.

For the third line use the deterministic derivative calculation for $A_0$ in [section 3](gtg-smoothed-history.md#3-integration-by-parts-with-a-local-test), followed by the decomposition
$\phi^{(j)}=M_{\rm op}\,d a^j+\delta_c b^j+\mathrm{error}$.
The coexact term pairs against $dF=O(B^{-1/2+o(1)})$. For clarity, $|F|\le C\ell^{300}$ here. The $\ell^1$ error before multiplying by this bound is at most
$$
 C(1+\log h)^C\left[
     h^2(C\ell^6/h)^{32} + (1+\ell^2)h^5/R^2\right].
$$
Omit the first term for $m=N$. Multiplication by $\ell^{300}L_0$ still gives $o(1)$ in the stated ranges. The tails with the larger radius also satisfy the second line of (2). All errors from the nonlinear expansion remain $O(B^{-1/2+o(1)})$ on the wider chart.


## 3. Exact change followed by a weighted reverse change

Inside the chart form the vector fields
$$
                         W_i=\sum_j (J^{-1})_{ji}V_j .
$$
They satisfy $W_iX_j=\mathbf 1_{i=j}$. Their Haar divergences are $o(L_0^{-2})$ by (2), using the derivative of an inverse matrix and the zero divergence of each $V_j$. Extend them by a smooth cutoff equal to one for good fields of size $\delta_1/2$ and supported inside the chart of size $\delta_1$. This can be done with functions of squared chords and does not change the active set. Denote by $T_z$ the unit-time flow of $\sum_i z_i W_i$ for fixed $z\in\mathbb R^D$. The maps are smooth diffeomorphisms of the compact active fibers, with $T_{-z}=T_z^{-1}$. They use only the links of the $q$-box.

Take an initial field good to size $\delta_1/4$ and $|z|\le 2L_0$. Every edge travels a distance at most $CL_0/\sqrt b$, so by the four-edge bound no face reaches $\delta_1/2$ along that path. This follows by stopping at the first possible exit and applying the bound up to the stopping point. It gives
$$
    X(T_{s z}U)=X(U)+s z,\quad 0\le s\le1,\qquad
    |\log\operatorname{Jac}(T_z)(U)|=o(1),                           \tag{3}
$$
where the Jacobian is for probability Haar on the active links. The second statement follows by integrating the divergence. Put $D_0(U)=A_0(U)+E_0(U)$. For $|X(U)|\le L_0$ it also gives
$$
 D_0(T_zU)-D_0(U)
       =\tfrac12\left(|X(U)+z|_{\Sigma^{-1}}^2-|X(U)|_{\Sigma^{-1}}^2\right)+o(1).
                                                                    \tag{4}
$$
Indeed, the derivative of $A_0$ along the path is
$(X+s z+o(L_0^{-1}))^\top (\Sigma^{-1}+o(L_0^{-2})) z$.
Use the absolute bound for the regular term at the endpoints. All errors are uniform in this domain. No approximation to the very small probability of an individual field appears.

Let $D_*$ be the event of goodness to size $\delta_1/4$ and $|X|\le L_0$. Write $\varphi$ for the Lebesgue density of $\gamma_\Sigma$. First take $0\le g\le1$. Consider the test
$$
 \begin{split}
 f(U)=\mathbf 1_{D_*}(U)\int_{|z|\le2L_0}\!\mathbf 1_{D_*}(T_z U)
    \big[&\varphi(X+z)g(X+z)\\
       &- \operatorname{Jac}(T_z)(U)\,
           e^{D_0(U)-D_0(T_z U)}\varphi(X)g(X)\big]\,dz .
 \end{split}                                                       \tag{5}
$$
Set the integrand to zero outside the two indicators. By (3) and (4) the factor in front of $g(X)$ is $\varphi(X+z)(1+o(1))$. In particular $|f|\le3$ eventually. The two large density factors need to be combined **before** bounding this test.

For any values of the other links, multiply (5) by `essence` and integrate first in the active fibers with Haar. All outer energy terms and all indicators that can fail on the support of (5) are constant under the change. Every touched threshold indicator is one there, and all inner masks are one. Making the substitution $(U,z)\mapsto(T_z U,-z)$ in the first term gives exactly the second term with the same active Haar Jacobian. Equation (3) gives its argument $X$. The extra variable introduces no determinant factor in absolute value, since the lower block of the derivative matrix is $(0,-I)$. This proves the zero integral even when an exterior indicator vanishes. The function $f/3$ is measurable and uses only edges with both endpoints in the $q$-box. Thus it meets [all five requirements of `Attempt`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Therm/CorePatch.lean#L29-L36).

## 4. Returning to the selected law

The [local integration theorem](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Therm/Caprice.lean#L58-L66) yields $|\mathbb E_\mu f|\le 3 B^{-m'}$ for any fixed integer $m'\ge10$ eventually. This is the only use of this theorem in the finite resampling proof. On a field good to size $\delta$ one has $|X|\le C h^2 \ell^{12}(1+\log h)^C<L_0/2$ and every move with $|X+z|\le L_0$ keeps all chords below $\delta_1/4$ in the required patch. Hence the first term of (5) integrates to the truncated Gaussian expectation of $g$, and the second to $(1+o(1))g(X)$ times the Gaussian mass of that ball. The missing Gaussian tail is smaller than every inverse power of $B$. Fields failing the smaller good condition have probability at most $\ell^{O(1)}\exp(-\ell^2)$, by the face tail. This controls their contribution to the test and to the desired bounded reading. We obtain
$$
 \big|\mathbb E_{\gamma_\Sigma}g-\mathbb E_\mu g(X)\big|
                 \le o(1)\mathbb E_\mu g(X)+O_{m'}(B^{-m'}).
$$
Absorb the first error, rescale and apply to the positive and negative parts. This proves (1).

The argument also gives another way of recovering the moments for distinct times, by cutting the polynomial off at $|X|=L_0$. The equal-time limiting covariance of reflected copies in [the projection result](gtg-smoothed-history.md#5-isolating-the-interaction-and-averaging-the-entire-history) uses the separate moment argument, since the limiting joint covariance there is singular.


## 5. Contraction of an angular probe at its own scale

Let $f$ be any bounded real function of a window's two colors, invariant under simultaneous adjoint action. Center with respect to the actual law. Let $B_f(t)$ be the centered pairing in the original Wilson measure of the projected readings with centers at $\pm t h/2$ in current links, using the outward windows in (2) of the moment proof. By (11) there, for each fixed $t>0$ the two noise cones are disjoint. Thus this equals the centered level-$m$ pairing. Write $\sigma_f^2$ for the **ordinary** variance at level $m$, before projection or reflection. Use a single choice of $f$ for both measurements and all placements in a comparison. It may vary with $N,p,m,h$.

Take any fixed $0<t_1<t_2$ in these units. Define $\rho_i=K(t_i)/K(0)$ with $K$ from (3) of the moment calculation. Then for every fixed $M>0$,
$$
\boxed{\begin{split}
 B_f(t_i)&\le \rho_i^2\,\sigma_f^2+
                o(1)\sigma_f^2+O_M(B^{-M})\|f\|_\infty^2,\\
 B_f(t_2)&\le(\rho_2/\rho_1)^2 B_f(t_1)
                +o(1)\sigma_f^2+O_M(B^{-M})\|f\|_\infty^2 .
\end{split}}                                                       \tag{6}
$$
Neither the small relative coefficient nor the constants in the additive error depend on the angular variation of $f$. If its Hermite expansion after whitening with the finite one-window covariance has no components of degrees one through three, both powers two in (6) may be replaced by four.

To see this, the two identical marginal covariance blocks $S_0$ of $\Sigma$ agree across the two comparisons by translation and reflection. In whitened variables the cross matrices $T_i$ are symmetric and tend to $\rho_i I$. Thus eventually
$$
     0<T_i<I,\qquad
     T_i\le(\rho_i+o(1))I,\qquad T_2\le(\rho_2/\rho_1+o(1))T_1 .
$$
The coefficient in the last bound can be taken below one. For the Gaussian law expand $f$ in the orthogonal Hermite degrees of a single whitened window. The contribution at degree $n$ to the cross expectation is the quadratic form of $T_i^{\otimes n}$ on the degree-$n$ component with its usual Gaussian Hilbert norm. For a direct verification pair the Wick exponentials $e^{u\cdot x-|u|^2/2}$ and $e^{v\cdot y-|v|^2/2}$. The result is $e^{u^\top T_i v}$, so comparison of coefficients gives the formula for polynomials. Density follows, for example, by integrating these exponentials against an orthogonal function, continuing the resulting zero entire transform to imaginary arguments, and using uniqueness of the Fourier transform. Conditional expectation is a contraction, so the formula extends in $L^2$. The scalar color structure of $S_0$ preserves simultaneous adjoint invariance, and there is no invariant linear term because the simple Lie algebra has zero center. Centering in the Gaussian law removes degree zero. Tensor powers preserve the indicated positive order by telescoping in the individual factors. This proves (6) for the Gaussian covariances.

To transfer the inequalities, center first under the one-window Gaussian law. For $g=f^2$, (1) compares the second moments with relative error $o(1)$ and the displayed additive error. For $g=f$, it bounds the square of the change in mean by $o(1)$ times the Gaussian variance plus the same type of additive error. Hence these variance comparisons hold in either direction. For $g=f(x)f(y)$ use (1) on the paired law, with $\mathbb E_\gamma|g|$ at most the one-window second moment by Cauchy. Centering costs at most a factor two in the supremum norm. This proves (6) in the actual law.

In particular, when $B_f(t_1)\ge c\,\sigma_f^2>0$ with fixed $c>0$ and $\|f\|_\infty/\sigma_f\le B^a$ for any fixed $a$, (6) gives a uniform fractional drop at times of order the radius. The explicit two-slot subtraction in (10) of the moment proof has an exact fourth-power limit there without any degree assumption on the finite group observable.

## 6. Consequence for the energy comparison

The second estimate in (6) is useful only while the reflected norm is visible relative to the ordinary variance. The test spans infinitely many angular functions but only two colors in one chosen window. A late-time probe can involve an unbounded number of windows and nearly cancel in the reflected norm. Also, the allowed size of the box in the centering theorem is polynomial in $B$. Even a *single* physical unit eventually contains $D_m$ current links, exponential in $B$. The estimate cannot be iterated by applying it to the same cooled state one physical unit later. This is the obstruction to using (6) for [the energy comparison at a crossing](gtg-smoothed-history.md#7-a-lower-comparison-sequence-for-the-gtg-step).
