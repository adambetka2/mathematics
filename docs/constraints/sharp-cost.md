# The price of repairing a shrinking ball

[Research question](../plan/program.md) · [Vacuum family](vacuum.md) · [Lean module](../../constraints/lean/gromov/physics/einstein/sharp_cost.lean)

We want to change the constraint data of one spatial slice inside a ball of radius $r$. How much must we change the metric and the second fundamental form? Our proposed answer for this particular family depends on how closely the ball can imitate a symmetry.

**Status.** The [sharp linear estimate](shrinking.md) is proved in Lean for the actual rescaled weak operator on the unit ball, including a common smooth lower witness and a bounded right inverse on all sources. The [nonlinear weak equation and sharp cost](nonlinear.md) are now proved for the rescaled unit ball by smooth geometric approximation. The change back to physical norms is explained below. We claim no priority.

## Proposed result on the vacuum family

Take $|t|\le1$, $0<r\le r_0$ and the Euclidean metric on $x>-1$. Put $a=\sqrt{(1+x)^2+y^2}$ and

$$
K_t(X)=
\begin{pmatrix}
tz&z&-y/a\\
z&-2-tz&(1+x)/a\\
-y/a&(1+x)/a&-((1+tz)^2+z^2)/2
\end{pmatrix},\qquad X=(x,y,z).
$$

Write $\Phi=(R+\tau^2-|K|^2,2(\operatorname{div}K-d\tau))$ with $\tau=\operatorname{tr}_g K$. We use the [repository conventions](../../constraints/lean/gromov/physics/einstein/defs.lean#L26-L85). This family satisfies $\Phi(I,K_t)=0$. Write $\mathcal L_t=D\Phi_{(I,K_t)}$ and set

$$
d=r^3(|t|+r),\qquad s=\sqrt r,\qquad
\|(h,k)\|_*=\|D^2h\|_2+\|Dk\|_2.
$$

Use symmetric tensors in $H^2_0(B_r)\times H^1_0(B_r)$, extended by zero. Equations are distributional on the patch. Constants below are independent of $r,t$.

* **Linear cost.** For $\mathcal L_t(h,k)=f$, the supremum of the infimal cost for unit $L^2$ sources smooth and compactly supported in $B_{r/2}$ is comparable to $1/d$. The upper bound works on all of $L^2(B_r)$.
* **Nonlinear cost.** For $0<\varepsilon\le c d^2/s$, every source of norm at most $\varepsilon$ has a solution of $\Phi(I+h,K_t+k)=f$ of cost at most $C\|f\|_2/d$. A fixed smooth source profile after rescaling, with norm $\varepsilon$, forces cost at least $c'\varepsilon/d$ for every solution. We require an admissible positive definite metric.
* **Limit.** The source radius $c r^{11/2}(|t|+r)^2$ is sufficient. Its optimality for Einstein remains open here. The argument gives weak repairs on one slice. Smooth repair, evolution and high-frequency backgrounds require further estimates.

For fixed $t\ne0$ the linear cost has order $r^{-3}$. At $t=0$ it has order $r^{-4}$. The comparison constants leave the exact leading coefficient undetermined.

## 1. Put the problem on the unit ball

Define $\widehat f(\xi)=r^{3/2}f(r\xi)$, $h(r\xi)=sH(\xi)$, $k(r\xi)=sP(\xi)/r$. This preserves the source and homogeneous solution norms by change of variables. For $u=(H,P)$,

$$
\mathcal F_{t,r}(u)=s^{-1}
\left[\Phi(I+sH,rK_t(r\,\cdot)+sP)-\Phi(I,rK_t(r\,\cdot))\right].
$$

Indeed $s^{-1}r^2=r^{3/2}$. Write $\mathcal F_{t,r}=L+Q$, where $L=D\mathcal F_{t,r}(0)$. Take $\mathcal X=H^2_0\times H^1_0$ on $\mathbb B=B_1$ and $\mathcal Y=L^2(\mathbb B;\mathbb R^4)$. On this fixed ball the Poincaré inequalities make the homogeneous norm equivalent to the full norm. We use a fixed multiple of it if needed below.

The flat operator is $L_0(H,P)=(\operatorname{div}\operatorname{div}\mathcal T H,2\operatorname{div}\mathcal T P)$, where $\mathcal T D=D-(\operatorname{tr}D)I$. In [the linearization](../../constraints/lean/gromov/physics/einstein/defs.lean#L43-L65) the additional Hamiltonian terms are bounded combinations of $r^2 H$ and $rP$. The momentum terms involve $r\,DH$ and $r^2 H$. Here $\|rK_t(r\,\cdot)\|_\infty=O(r)$ and $\|D_\xi(rK_t(r\,\cdot))\|_\infty=O(r^2)$. Thus $\|L-L_0\|_{\mathcal X\to\mathcal Y}\le C r$.

## 2. Differentiate only ten smooth modes

In dimension three $\mathcal T^{-1} D=D-\tfrac12(\operatorname{tr}D)I$. After this constant change of variables and the factor two, the adjoint kernel on the ball consists of affine lapses and Euclidean Killing shifts. Vanishing Hessian gives four affine coefficients. Differentiating the Killing equation and cyclically adding and subtracting gives zero second derivatives of the shift, leaving three translations and three rotations. These arguments also hold for distributions.

Let $Z_i$ be a basis of those ten fields. Choose a nonnegative smooth bump $\chi$ supported well inside $\mathbb B$ and positive on a smaller ball. The Gram matrix $G_{ij}=\int\chi Z_i\cdot Z_j$ is positive definite since a nonzero affine field cannot vanish on that smaller ball. Let $B_j=\chi\sum_i Z_i(G^{-1})_{ij}$, $Bz=\sum_j z_j B_j$, and $Mf=(\int Z_i\cdot f)_i$. We have $MB=I$, so $BM$ is a projection.

For this fixed ball use [Isett, Mao, Oh and Tao, Theorem 1.2(2)](https://arxiv.org/pdf/2509.04617#page=5) with $p=2$, Sobolev index zero, and [Theorem 1.14(6) and its proof](https://arxiv.org/pdf/2509.04617#page=10). The ball is star-shaped with respect to the smaller ball. The two orders in the constant coefficient system are two and one. Taking the real part on real inputs gives a bounded $S:\mathcal Y\to\mathcal X$ with $L_0S=I-BM$. At these integer orders the supported whole-space Sobolev class equals the zero-extension image of $H^m_0(\mathbb B)$. Dilate slightly inward, mollify within the boundary gap, then use strong continuity of dilation and approximation by mollifiers. The converse follows by completion.

Let $E=(L-L_0)S$. Choose $r_0$ so that $\|E\|\le1/2$. Then $U=(I+E)^{-1}$ has norm at most two and $LSU=I-BMU$. Only the ten modes $B_j$ remain. This absorption involves the fixed flat inverse even when the final inverse becomes very expensive.

## 3. Recover four values before taking the transpose

For a smooth lapse and shift, let $W=(N,\nabla N,Y,\Omega)$ with $\Omega$ the skew part of the shift derivative, and let $\mathcal P W=(N,Y)$. Write $(\alpha,\beta)=\mathcal L_t^*(N,Y)$. The [connection identity](../../constraints/lean/gromov/physics/einstein/inverse.lean#L971-L981) gives $\partial_i W=M_iW+S_i$. With the repository sign convention the curvature source $b$ equals **minus** [`kidCurvOp` applied to the adjoint output](../../constraints/lean/gromov/physics/einstein/inverse.lean#L1369-L1376). Thus

$$
FW=b,\qquad (\partial_xF+FM_x)W=\partial_x b-FS_x .
$$

The [mixed order proof](../../constraints/lean/gromov/physics/einstein/sharp_cost/order.lean) uses the actual `kidSourceOp`. Its first derivative term hits only $\beta$. The orders of $b$ in $(\alpha,\beta)$ are at most $(1,2)$, those of the extra rows at most $(2,3)$. Zero-order matrix weights and finite sums preserve the missing top metric term.

Let $A_t(X)W=b_0$ select the ten original rows and $C_t(X)W=b_+$ the ten augmented rows in [the row calculation](vacuum.md). Lean [proves injectivity](../../constraints/lean/gromov/physics/einstein/sharp_cost/pencil.lean#L93-L147) of the explicit square $C_t(0)$ for every real $t$. The pivots are $t^4+9t^2+12$ and $3t^2+11$. Compactness of $[-1,1]$ and continuity give a common ball where $V_t=C_t^{-1}$ exists with all the finitely many needed derivatives uniformly bounded.

The useful identity at the centre is $D_t A_t(0)=t\mathcal P$. For the vector of observations $a$ indexed from zero, put

$$
n=\frac{a_3/4+2t a_6+3a_7-3a_8+2t a_9}{7t^2+6},\qquad
D_t a=(tn,\ t(a_2+8n),\ ta_9+a_3/8-3a_8/2,\ -a_3/2).
$$

[Lean proves](../../constraints/lean/gromov/physics/einstein/sharp_cost/pencil.lean#L165-L203) $\|D_t\|_\infty\le17$ for $|t|\le1$ and shows that any constant in $\|\mathcal P W\|_\infty\le C\|A_t(0)W\|_\infty$ must satisfy $2|t|C\ge1$. One direction with signal of order $t^2$ disappears entirely under $\mathcal P$.

Set $\Delta=(A_t(0)-A_t(r\xi))/r$. By the integral formula for the first difference, all fixed-order derivatives of $\Delta$ in $\xi$ are uniformly bounded. We obtain two exact identities valid through $t=0$,

$$
t\mathcal P W=D_t b_0+rD_t\Delta V_t b_+,\qquad
\mathcal P W=\mathcal P V_t b_+.
$$

## 4. Count every derivative of the coefficients

Pair these identities at $X=r\xi$ with $Bz(\xi)$ against $d\xi$. Use arbitrary smooth test fields on the physical patch. A typical term is $a(\xi)\partial_X^\gamma \alpha(r\xi)$. In the transpose it contributes

$$
(-1)^{|\gamma|} r^{-2-|\gamma|}\partial_\xi^\gamma(a^\top Bz)
$$

to $H$. For $\beta$ the factor is $(-1)^{|\gamma|}r^{-1-|\gamma|}$ in $P$. Indeed the pairing with $L(H,P)$ uses $r^2\alpha(r\xi):H+r\beta(r\xi):P$, from the change of variables in section 1. Take the symmetric part of the tensor coefficients. The modes have fixed compact support inside $\mathbb B$, so integration by parts introduces no boundary term. The derivatives land on the whole product, including the inverse matrices. All coefficients in this display have uniformly bounded derivatives in $\xi$ through order four, apart from the explicit powers of $r$ already extracted.

Taking two more unit-coordinate derivatives of $H$ and one of $P$ therefore costs a constant. For the first identity above the original rows cost at most $Cr^{-3}$, and the extra rows cost at most $Cr\,r^{-4}$. The second identity costs at most $Cr^{-4}$. Multiply the two transposes by $r^3$ and $r^4$ respectively to get uniformly bounded $T,J:\mathbb R^{10}\to\mathcal X$ satisfying

$$
LT=r^3 t B,\qquad LJ=r^4 B.
$$

This calculation is the interface to Neon 4. It needs the local inverse only on the ten smooth modes.

**Combining the lifts.** A single formula works on both sides of the transition,

$$
V=\frac{tT+rJ}{r^3(t^2+r^2)},\qquad R=(S+VM)U .
$$

Indeed $LV=B$ and $LR=I$. If $\|T\|,\|J\|\le K$, then $(|t|+r)^2\le2(t^2+r^2)$ gives $d\|V\|\le2K$ and $d\|R\|\le4(\|S\|+K\|M\|)$. The coefficients in the blend are smooth in $t$ at any fixed $r>0$. [`repair` in Lean](../../constraints/lean/gromov/physics/einstein/sharp_cost/repair.lean#L99-L133) proves this directly for bounded linear maps.

## 5. The obstruction and the nonlinear radius

Use the [explicit polynomial test](../../constraints/lean/gromov/physics/obstruction/polynomial.lean) and [its Taylor check](../../constraints/experiments/constraint_cost.py). On $B_r$ it has $\|\alpha\|_\infty\le C r(|t|+r)$ and $\|\beta\|_\infty\le C r^2(|t|+r)$. Taylor remainders are uniform because the background is smooth on a common compact patch. Pair the rescaled test with a smooth unit source $f_*$ supported in the half-ball, a nonnegative scalar bump times the unit shift direction $Y(0)/|Y(0)|$ in the momentum slot. As $Y(0)\ne0$, one fixed multiplicative constant makes the pairing at least one for all small $r$. The resulting test functional $\ell$ on $\mathcal Y$ has bounded norm. The pairing in section 4 and Poincaré now give

$$
|\ell(Lu)|\le 2A d\|u\|_{\mathcal X}.
$$

In particular every solution of $Lu=f_*$ costs at least $1/(2Ad)$. This lower bound concerns the PDE and uses the test field throughout the ball. A bad matrix condition number at one point alone would be insufficient.

For the nonlinear remainder, multiply the $\mathcal X$ norm by a fixed constant so $s\|u\|\le1$ implies $\|sH\|_\infty\le1/2$ in matrix operator norm. On the unit ball $H^2$ embeds in $L^\infty$ and $W^{1,4}$, and $H^1$ embeds in $L^4$. In coordinates the only highest derivative term has form $g^{-1}g^{-1}D^2g$ or $g^{-1}DK$. The remaining terms are contractions of $Dg\,Dg$, $K K$ and $Dg\,K$ with inverse metrics. Differentiating twice in the input fields leaves at most one $L^2$ factor times bounded factors, or two $L^4$ factors times bounded factors. The derivatives of matrix inversion are bounded on this range. Thus the unscaled second derivative into $L^2$ is uniformly bounded there. In $\mathcal F_{t,r}$ two factors of $s$ and the prefactor $1/s$ give

$$
\|Q(u)-Q(v)\|\le As(\|u\|+\|v\|)\|u-v\|,
\qquad s\|u\|,s\|v\|\le1 .
$$

The zero-extension statement follows by approximation with compactly supported smooth tensors in the indicated spaces. For Lean's total map one can assign arbitrary values outside the admissible ball. No estimate there is used in the upper bound.

Choose $D\ge1$ bounding $d\|R\|$, and take $A\ge1$ large enough to dominate the preceding test and remainder bounds. For $8AsD^2\|f\|\le d^2$, $u\mapsto R(f-Q(u))$ maps the closed ball of radius $d/(4AsD)$ to itself with contraction factor at most $1/2$. Its fixed point has $d\|u\|\le2D\|f\|$.

Conversely, if $Lu+Q(u)=\varepsilon f_*$ and $s\|u\|\le d/2$, test against $\ell$ and absorb the quadratic size into the bound. If $s\|u\|>d/2$, the size of $u$ already suffices since $s\varepsilon\le d^2$. Both cases yield

$$
\varepsilon\le (2A+A^2)d\|u\|.
$$

[`cost_of_modes`](../../constraints/lean/gromov/physics/einstein/sharp_cost/cost.lean#L77-L111) combines these implications. The [statement checks](../../constraints/lean/gromov/physics/einstein/sharp_cost/statement_audit.lean) include existence on the ray used for the lower bound.

## How much can these assumptions alone prove?

The two-variable family $F(a,b)=r^3 ta+r^4 b-s(a^2+b^2)$ satisfies the abstract hypotheses with $A=2$ and $D=4$. Completing the squares gives

$$
\max_{a,b} F(a,b)=\frac{r^6(t^2+r^2)}{4\sqrt r}.
$$

[Lean checks the application and exact maximum](../../constraints/lean/gromov/physics/einstein/sharp_cost/example_result.lean#L64-L95). This rules out a uniformly larger order of source radius from the abstract assumptions alone. Einstein could do better. A concrete next experiment is to project the second variation of the constraints onto $\ell$ along the expensive modes. Cancellation or an indefinite quadratic form could change the threshold.

## Reproduce

From the math checkout with the pinned toolchain and SymPy installed, run

```sh
./verify.sh sharp-cost
uv run python -B constraints/experiments/vacuum_witness.py
uv run python -B constraints/experiments/constraint_cost.py
uv run python -B constraints/experiments/check_sharp_rows.py
```

The last script makes Lean compare all twenty selected row polynomials with the output of the external geometric calculation. It tests transcription. It does not derive the geometry in Lean.

The two original assignments now supply [augmented recovery](../../constraints/lean/gromov/physics/einstein/augmented.lean) and the [flat Sobolev solver](../../constraints/lean/gromov/physics/einstein/flat_correction.lean). The [linear calculation](shrinking.md) uses both. The [source-dependent calculation](cost-law.md) and [nonlinear estimates](nonlinear.md) have separate replay commands.
