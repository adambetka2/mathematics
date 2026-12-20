# Can a single weak-scale commutator see the cooled stress state?

20 December 2026 · [Direct approach](../rigidity/gtg-direct.md) · [The projected measurement](gtg-smoothed-history.md) · [Local resampling](gtg-window-resampling.md) · [The stress pair](../status.md#one-physical-measurement)

**Paper argument for review.** On the selected history the projected mixed commutator retains nearly all its ordinary variance and has a positive reflected norm at its own scale. Nevertheless the fraction of the actual cooled stress state that can be detected by that single vector goes to zero at weak scales. This also applies to a uniformly conditioned list of sufficiently few such vectors. The bound is uniform in the late placement, so taking the time limit first does not repair the loss. It concerns a family of shrinking patches. It does not exclude a positive overlap at one fixed radius or a positive mass.

## 1. Statement

Use [the history assumptions, windows and notation](gtg-smoothed-history.md#1-the-input-and-the-measurement) of the moment calculation. As there, $B=\widehat\beta_m$, $\ell=\log B$, $m\le N$ and $h$ obeys (1) at a blocked level or the indicated bare-level range. Let $f$ be a bounded real gauge-invariant function of the two scaled colors in a positive window. It may depend on the cutoff. Write $\sigma_f^2$ for its ordinary variance in the level-$m$ law. Denote the centered conditional mean given the original Wilson field by $Y_f$. Let $A$ be the [actual microscopic spatial difference](../../../ym/lean/wightman/shift_read.lean#L75) of the fixed stress token, in one of the two orientations, placed at height at least two physical units with the stencil strictly in the positive half. Use the same placement sequence for this mark as for the even stress readings. Write
$$
      (X,Y)_+=\mathbb E[\overline{X\circ\theta}\,Y],\qquad
                      B_A=(A,A)_+ .
$$
For each fixed $a>0$, when $\|f\|_\infty\le B^a\sigma_f$,
$$
       \boxed{\quad |(Y_f,A)_+|^2\le
                        C B^{-1/6}\,\sigma_f^2 B_A .\quad}              \tag{1}
$$
This holds on the tail of the realizing refinement on which the first two even stress readings are comparable to their positive limits. The constant may depend on the stress token and group, and the threshold on $a$. The successful placements may go right up to the far plane subject to fitting the stencil. The denominator for general $f$ uses ordinary variance. For the specific mixed and raw commutators it can be replaced by $(Y_f,Y_f)_+$ up to a change in $C$, by [the projection calculation](gtg-smoothed-history.md#5-isolating-the-interaction-and-averaging-the-entire-history). Both satisfy the supremum condition with, for example, $a=4$ by compactness, the form of the subtraction and the variance asymptotic. The same proof works for a spatial translate of the window.

We give a quantitative refinement of the [resampling proof](gtg-window-resampling.md) first. It permits an arbitrary remote bounded factor at a distance polynomial in the inverse coupling. A shift of the reflection plane will then reach the actual stress readings at macroscopic separations, with no bound on the size of the stress token.

## 2. A local inverse with a polynomially small error

Put $R=\lfloor B^{1/10}\rfloor$ in **current links**. The window and its paths have diameter at most a fixed power of $\ell$, hence are inside a cube of radius $o(R)$. Let $M(k)$ denote the full normalized matrix symbol defined in [section 3 of the moment proof](gtg-smoothed-history.md#3-integration-by-parts-with-a-local-test), including the truncation and the negligible correction at zero. Its smallest eigenvalue is at least $c/\ell$. Indeed every channel contributes the direct term $c_0 I$ in addition to the nonnegative square of a row operator. The [stage bound `strain`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Therm/Request.lean#L13-L24) gives $10/\mathrm{linear}\le\ell$, and [the clipping parameters](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/PathActions.lean#L126-L133) satisfy $\mathrm{linear}<c_0/16$. At the bare level take $M=I$.

At nonzero momentum on the infinite unit lattice let $\Pi$ be the exact-form projector from [section 4 there](gtg-smoothed-history.md#4-extracting-the-covariance-without-a-boundary-assumption). Use the exact inverse on its range,
$$
       T=\Pi\,(\Pi M\Pi+I-\Pi)^{-1}\Pi .
$$
For any one component test $\phi$ of a single window set
$$
       u=\delta_c\Delta^{-1} T\phi,\qquad
       v=d\Delta^{-1}(I-MT)\phi .
$$
Then $du=T\phi$, and $\Pi(I-MT)=0$, giving
$$
                            \phi=Mdu+\delta_c v.                       \tag{2}
$$
There is no zero mode in the test. The inverse matrix and its derivatives through order six cost at most $C\ell^C |k|^{-j}$ for derivative order $j$. For $j=0$ use the lower eigenvalue just proved. For the derivatives differentiate the inverse identity and use the smooth symbol bounds on $M$ and the derivative bounds for $\Pi$. The fourth spatial difference in the test again makes six derivatives of both inverse arrays integrable at momentum zero, with worst singularity $|k|^{-3}$. Thus after centering the array about the window, the same Fourier integration by parts gives
$$
 |u(x)|+|v(x)|\le C\ell^C(1+|x|)^{-6}.
$$
In particular their $\ell^1$ norms are bounded by a fixed power of $\ell$. Cutting the arrays off at radius $R$ incurs an $\ell^1$ error at most $R^{-2}\ell^{O(1)}$, also after applying any of the operators in (2). Denote the cut arrays by $u_R,v_R$.

Let $\Sigma_{ij}=\langle\phi_i,T\phi_j\rangle$ for the single window. This positive matrix again tends to $K(0)I$. For $m=N$ this was the original projection. For $m<N$ use $T-\Pi=-T(M-I)\Pi$ and (7) of the moment proof. The difference in the tested matrix is $O(\ell^7(1+\log h)^C/h)$ by summation by parts for the smooth rescaled weight, which tends to zero by the range of $h$. In particular the inverse of the finite matrix $\Sigma$ is bounded independently of resolution.


## 3. Uniform control of the finite resampling map

Repeat [the construction of the vector fields and the finite change](gtg-window-resampling.md#2-a-right-inverse-for-changing-the-measured-colors) for this window with arrays $u_R$. Take the box for the tree to have radius $2R$, the inner energy to have anchors within $3R$, and the good condition on all faces within $4R$ of the window center. Increase these radii by at most fixed constants to include endpoints. Let $\delta_1=B^{-1/2}\ell^P$ with a sufficiently large fixed $P$. The constant $P$ can be chosen after the inverse array bounds. All those estimates concern deterministic convolution kernels. Keep $L_0=\ell^{240}$ for the size of the resampling move in color coordinates. The [indicator threshold](gtg-window-resampling.md#2-a-right-inverse-for-changing-the-measured-colors) $2\delta_1$ is still admissible. Use a much larger $q$-box, with $q$ at most any fixed power of $B$ and at least $10R$. All unvaried outer factors of `essence` will cancel.

The following error accounting for the larger chart is important. All factors denoted by $\ell^{O(1)}$ below can have different fixed exponents. There is no factor equal to the spatial volume in an estimate on a single measured face.

* On the good condition every tree-gauge link differs from one by $O(R^2\delta_1)$. The tree loop filling takes at most $C R^2$ squares. Frames reached along different coordinate paths of length $O(R)$ differ by $O(R^3\delta_1)$, by multiplying tree-gauge links. Use the same root for each frame. The scaled curvature in any chosen common frame is bounded by $\ell^{O(1)}$. In the tree gauge, the error in replacing it by a linear curl is $O(\sqrt B R^4\delta_1^2)$. For the estimate on $dF$ one should use the sharper link bound $O(R\delta_1)$. Indeed the coordinate tree paths from the low corner to neighboring vertices differ by inserting a single step and commuting it through at most $C R$ other steps. Each swap uses one square. Paths from the measurement root in the same tree are changed by a common initial segment, which does not affect the bound. Thus the curl approximation and its exterior derivative cost at most $B^{-1/2}R^3\ell^{O(1)}$ in any of the indicated frames.
* For every array component $V_j$, the total of its absolute scaled velocities before the factor $1/\sqrt b$ is $\ell^{O(1)}$ by the $\ell^1$ estimate on $u_R$. The derivative of the inner path action can be taken separately in each direction's tree gauge, which is unchanged for that direction. Replacing a first variation of a scaled face by its linear curl costs at most $C R^2\delta_1$ times the sum of the incident scaled velocities. Summing over faces still costs just $R^2\delta_1\ell^{O(1)}$. Differentiating a short transport in the action costs a sum of the absolute velocities along that path divided by $\sqrt b$. Summing over all translates of each path counts each velocity at most the path length times. Summing the coefficients with these length factors costs powers of $\ell$ for the rows, cubic and quartic terms. For the unscaled bilinear atoms one can also have the factor $B^{o(1)}$ from the loop budget, but those terms carry the extra $1/B$. Converting the remaining undifferentiated faces to a common frame costs $O(R^3\delta_1)$ times their scaled size and the same summable velocity factors. This proves the claimed first derivative estimate with total error $B^{-1/2+o(1)}R^3$ before cutting the inverse arrays.
* A first derivative of a tree transport in any of the other directions costs at most $R B^{-1/2}\ell^{O(1)}$. A second derivative of an individual transported measurement has at most two path-length factors and two powers of $B^{-1/2}$ before the $\sqrt b$ scaling. This includes the derivative of the tree defining the velocity of the second field. Only a fixed power of $\ell$ measured faces occurs. The regular activities over the inner anchors have absolute sum at most $C R^4 B^{-11/10}$.

Combining these estimates with (2) gives, with the notation of [the finite change](gtg-window-resampling.md#3-exact-change-followed-by-a-weighted-reverse-change),
$$
 \|J-\Sigma\|+\max_k\|V_k J\|+
       \max_j|V_j A_0-X_j|+|E_0|
 \le B^{o(1)}(R^{-2}+B^{-1/2}R^3+R^4 B^{-11/10})
       = B^{-1/5+o(1)}.                                             \tag{3}
$$
In the coexact term use the bound for $dF$ just proved and the $\ell^1$ norm of $v_R$. The same error suffices for the log Jacobian and the quadratic difference after allowing all moves $|z|\le 2L_0$, since the extra factors are powers of $\ell$. Each link moves at most $B^{-1/2}$ times $L_0$ and a fixed power of $\ell$ independent of $P$. Choose $P$ so that this is $o(\delta_1)$. In particular the active flow does not encounter the boundary of the chart from a typical initial field.

## 4. A quantitative remote-factor estimate

Take any bounded real Borel $H$ of links inside the $q$-box, unchanged under the flow, for instance an arbitrary reading outside the $4R$ box and inside the $q$-box. Multiply [the forward-minus-reverse test (5)](gtg-window-resampling.md#3-exact-change-followed-by-a-weighted-reverse-change) by $H$. It remains centered for every exterior, since $H$ is unchanged. For $0\le H,g\le1$ it is bounded by three as before. The [`homes` estimate](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Therm/Caprice.lean#L58-L66) allows an integer exponent larger than both the power used for $q$ and any desired fixed $M$. The probability of a bad field in the inner region is still at most $R^4\ell^{O(1)}e^{-\ell^2}$ times a fixed constant. By (3), the resulting relative comparison for a general real $H,g$ is
$$
 \big|\mathbb E_\mu[H g(X)]-\mathbb E_\mu H\ \gamma_\Sigma(g)\big|
   \le B^{-1/5+o(1)} \mathbb E_\mu|H|\ \gamma_\Sigma(|g|)
         +O_M(B^{-M})\|H\|_\infty\|g\|_\infty .                    \tag{4}
$$
For nonnegative inputs absorb the relative error against $\mathbb E_\mu[H g]$ exactly as in the one-window proof. Then split into positive and negative parts. The zero integrals for `Attempt` are checked on actual active fibers. No estimate conditional on the values of an entire rough exterior is asserted.

Take $g=f-\mathbb E_\mu f$. With $H=1$ and test $g^2$, (4) gives $\gamma_\Sigma(g^2)\le(1+o(1))\sigma_f^2$ under the supremum hypothesis, taking $M>2a+2$. With $H$ the centered reflected copy at distance $40R$ in current links, use a $q$-box of radius $100R$ and $\mathbb E_\mu H=0$. Since $\mathbb E_\mu|H|\le\sigma_f$,
$$
               \big|\mathbb E_\mu[H g]\big|
                                 \le C B^{-1/6}\sigma_f^2 .          \tag{5}
$$
Taking integer displacements to the nearest larger link does not change the estimate. The two backward cones are disjoint by [the radius bound (11)](gtg-smoothed-history.md#5-isolating-the-interaction-and-averaging-the-entire-history), so this is also a bound on the reflected norm squared of the translated original-field measurement.


## 5. Move the reflection plane toward the stress

Let $q_*=20 R D_N/D_m$ original links, increasing the integer factor 20 by an immaterial single step if necessary. Eventually $0<q_*<D_N$. Translation invariance and $\theta\tau_q=\tau_{-q}\theta$ give
$$
   |(Y_f,A)_+|^2
       =|(\tau_{q_*}Y_f,\tau_{-q_*}A)_+|^2
       \le (\tau_{q_*}Y_f,\tau_{q_*}Y_f)_+
                  (\tau_{-q_*}A,\tau_{-q_*}A)_+ .                   \tag{6}
$$
This is ordinary reflection positivity on the original lattice. Both translated marks still fit in the positive half. The first factor is bounded by (5), even though the stress mark itself is generally much farther away than the largest box permitted in (4).

For the second factor write $B(j)$ for the reflected square of the same microscopic stress orientation translated forward by $j$ original links from its height-one placement. These squares are log-convex as long as the stencils fit. One proof is Cauchy applied to the two translates around the intermediate placement. Another is the nonnegative [transfer expansion](stress-odd-finite.md#tiling-and-two-eigenvalues) of the reflected norm. If $B(0),B(D_N)>0$ this gives, throughout the interior for $j\ge D_N$,
$$
            B(j-q_*)\le
               \max\{1,B(0)/B(D_N)\}\,B(j).
$$
Indeed $B(j-D_N)/B(j)$ is nonincreasing by log-convexity, and the intermediate reading is at most the larger endpoint. Positivity propagates forward by the same adjacent inequalities. Each of the two orientation ratios at the first two even placements tends to $D_0/D_2<\infty$ on the realizing refinement by [the stress comparison](../../../ym/lean/wightman/shift_stress.lean#L153) and the equal limits of the two lifts. In particular one constant works for **all** the indicated late placements at every sufficiently advanced successful cutoff. This proves (1).

For a sum $W=\sum_{i=1}^k u_iY_{f_i}$ at the same weak level with the individual estimates (1),
$$
          \frac{|(W,A)_+|^2}{(W,W)_+ B_A}
            \le C B^{-1/6}\,
                  \frac{k\sum_i |u_i|^2\sigma_{f_i}^2}{(W,W)_+}.     \tag{7}
$$
Use the zero convention for a null $W$. In particular, if the ratio of the diagonal sum to the reflected norm stays bounded, a nonvanishing captured fraction requires at least order $B^{1/6}$ vectors by this estimate. A large coherent sum or an unusually small reflected norm relative to the diagonal sum is allowed. At one fixed weak radius $B$ is a fixed number. Even a very small positive fraction independent of late time could still suffice for an appropriate odd trial. There is no lower estimate of that kind in (7).
