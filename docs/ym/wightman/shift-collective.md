# A collective SU(2) estimate for binary prediction

[Computer science comparison](shift-computer-science.md) · [Local geometry](shift-curvature-local.md) · [Binary test](shift-resolvent.md#3-direct-binary-version-and-a-wilson-bound) · [Exact calculation](../../../ym/experiments/collective_curvature.py) · [Output](../../../ym/data/collective-curvature.txt) · [Lean algebra](../../../ym/lean/ym_mass_gap/shift/collective.lean)

## Statement and scope

Take the ordinary periodic four-dimensional Wilson lattice with sides at least 12, unit round metric on the fundamental SU(2), and weight $\exp(\beta\sum_p\operatorname{Re}\operatorname{Tr}(U_p)/2)$. This is a paper argument using [Leake and Li, Theorem 3 and Lemmas 13 and 23](https://arxiv.org/pdf/2611.05228) and the [earlier signed calculation](shift-curvature.md), including the work attributed there to Rajabu. The rational polynomial test and four algebraic implications have separate computational checks.

For $0\le\beta\le0.51$, the gauge-invariant scalar Poincaré gap in configuration space is at least $0.013$. For any two sets of spatial time slices at circular separation at least $r\ge1$ in lattice steps, and gauge-invariant events $A,B$ on the respective sets,
$$
 \boxed{\operatorname{avg}_j\mu(A\triangle S^j A)
 \le \left(2+\frac{3\beta}{0.013r^2}\right)\mu(A\triangle B).}       \tag{1}
$$
Here $S$ is any fixed cyclic spatial translation. The constant is less than 120 even for adjacent slices. This extends the [individual-link comparison](shift-computer-science.md) for this test and moves the earlier signed estimate from $0.50$ to $0.51$, with a smaller certified scalar gap. The running inverse coupling of the continuum construction is unbounded.

## 1. Where to use the computer science bound

The full 18-neighbor comparison fails. Instead freeze everything except the **two spare links** of a face, or the **four links** used for two staples in [the local proof, §§2–4](shift-curvature-local.md). A conditional interacting pair has density proportional to $\exp(a\cdot k+c\cdot l+b k\cdot l)$ after orthogonal transformations. Set $b_*=0.51$, $s=b_*/4=0.1275$. Leake and Li's sphere lemma bounds its maximal correlation by $s$ for all external fields. On the four-link path take $s$ times the path adjacency matrix. The two middle variables have correlation at most $s/(1-s^2)<0.13$ by the two-block theorem: eliminating the end sites leaves diagonal $1-s^2$ and off-diagonal $-s$ in the Schur complement. If the middle edge is absent the pairs are independent. In both applications the measure is connected by strictly positive density. No simultaneous worst-case summation over the full lattice occurs here.

## 2. Revised local comparison

Use (5)–(7) of [the original proof](shift-curvature.md#2-local-estimates-used-in-4) with these changes. Keep the vertex subtraction $0.26 b A_{ij}$ and $\chi=2(|a|^2+|c|^2)$. In (6) use $\lambda=\ell+0.0148\chi$ and pay $1/(2b_*)$ times the two derivative costs. In the following table $a_0$ bounds the subtracted matrix norm.

| pair | $a_0$ | $\ell$ | $m_0$ | $L_0$ |
|---|---:|---:|---:|---:|
| adjacent | 1.1326 | 0.191 | 0.115 | 2.7 |
| opposite | 1 | 0.192 | 0.125 | 3 |

The tilted-sphere continued fractions up to tilt $6b_*=3.06$ give $v\ge0.1876$, $m\le0.575$ and $m^2\le w/(16+1.29w)$ with $w$ the squared tilt. The same calculation as (10) of the local proof gives $V,P_0$ with $1.30,0.0049,0.0067$ replaced respectively by $1.29,0.0048,0.0065$. All three scalar checks are included in the script.

Put $d=3/(2b_*)$, $A=\lambda+d(1-s)-a_0$, $B=\lambda+2d-a_0$. These are positive. As before, $K$ denotes the subtracted matrix, $e$ a constant unit vector, $M=\langle e,\mathbb E K e\rangle$. Define
$$
 Y=AV+2(B-A)P_0/(1-s),\qquad J=A+2(B-A)/(1-s).
$$
For adjacent links set $J=0$ **after** computing $Y$. On opposite links $K=H$ and centering saves $\|\mathbb E H e\|^2\ge M^2$ in the total second moment and in each of the two conditional projection moments. Thus in both cases the centered inverse quadratic form of the local proof is at most $(Y-JM^2)/(AB)$. The operator there is now $d\mathcal D+(\lambda-a_0)I$. In particular the single-link scalar bound 3 gives exactly the announced derivative cost.

Set $Q=AB+(a_0-\lambda)J>0$ and $I=(a_0+\lambda)AB-2m_0 Q>0$. The cone calculation checks
$$
 I\|\mathbb E K\|\le a_0\lambda AB-Qm_0^2-(a_0-\lambda)Y .
$$
For example $A>1.6$, $B>4.9$, $J<11$, and on opposite links $a_0-\lambda\le0.808$, which give the required positivity of $I$. Adding $Q(M-m_0)^2$ gives
$$
 (a_0-\lambda)(Y-JM^2)\le(\lambda-M)(a_0-M)AB.
$$
Here $M<a_0$ since a fixed extremal direction cannot saturate the mixed block bound for almost every pair of unit quaternions under a strictly positive density. Thus $M\le\lambda$. The two Cauchy inequalities following (10) in the local proof give (6) with the new constants.

### Rational check

Use the [same Taylor series and angular Bernstein conversion](shift-curvature-local.md#5-rational-verification-of-the-pair-moments), now with $X\le(5b_*)^2$, $b\le b_*$. Both the monomials and the implicit $\sqrt{XY-Z^2}$ in the last cone coordinate are rescaled. The mean product bound is $0.365$. The basic Taylor remainder is below $1/14000000$ with external and internal arguments bounded by 5.1 and 0.51. In the units of this remainder the error on $D_L$ is below 10, since $(5b_*)^2+b_*^2+10b_*^2<10$. Errors on $V_D,P_D$ are below 1.2 and 0.6 by their affine formulas. Using $\lambda<0.58$, $A<2.2$, $B<5.5$, $2(B-A)/(1-s)<8$, $Q<25$, $I<21$, the combined error is below 100 units, absorbed by $10^{-5}$. The check on the two derivative signs is for the polynomial only, exactly as in the original calculation.

## 3. Paying for the exterior staples

Normalize the five staples at each neighbor by using coefficients $b_p/b_*$. For $W=u_m\cdot u_n$ in the local calculation, the two inner conditional means have lengths at most $0.575$ and their unconditional means in the four-link law have lengths at most $0.365$. Using §1 gives
$$
 z=\mathbb E W\le0.87(0.365)^2+0.13(0.575)^2<0.159,
 \qquad \mathbb E W^2\le [1+3(1-4\cdot0.1876)^2]/4<0.297.
$$
The path scalar gap is at least $g=3-1.62b_*$ by the one-link estimate and the adjacency eigenvalue of the four-site path. Write the test vector as its mean plus a centered part. The mixed term costs $2\sqrt{0.297-z^2}$ times the product of their norms. For every $z\le0.159$,
$$
 0.297-z^2\le(0.185-z)(5.3g-1+0.185).
$$
This gives the scalar cost $0.185$ and derivative price $5.3$ per ordered cross term. In particular the derivative budget is $24\cdot5.3(2b_*)^2\cdot0.0148 b_*<1$. The factor $(2b_*)^2$ converts the earlier staple normalization. The neighboring derivative budget is $2b_* /(2b_*)=1$.

The vertex sum is unchanged, with penalty $0.26 b_*^2\sum_v\|B_v(h)\|^2$. If individual couplings are smaller, the replacement cost is covered since $4\cdot0.26 b_*<2\ell_{adj}+\ell_{opp}$. For gauge-invariant gradients the vertex term vanishes. The signed lower coefficient is
$$
 3-6b_*[2(0.191)+0.192+3(0.0148)(2b_*)^2(5+20\cdot0.185)]
 =0.01378972128 .
$$
Applying this to gradients of gauge-invariant eigenfunctions gives the stated scalar bound.

## 4. A derivative-free estimate on the measurements

For this step only, take common coupling and let $P$ average the finite group generated by $S$. It suffices that the scalar gap of $L=d_\mu^*d$ on the gauge-invariant complement of $P$ is $\lambda_*>0$. For a smooth real source $F$ on the old pins in this complement, take $h=dL^{-1}F$. Translation and gauge invariance of the measure and metric preserve this subspace. Thus
$$
 \|h\|^2\le\|F\|^2/\lambda_*,\qquad W(h,k)=\langle dF,k\rangle .
$$
Let $\chi$ be one at the old pin times, fall off linearly with circular distance at slope $1/r$ and stop at zero, evaluated at link time midpoints. Then $Z=d_\mu^*(\chi h)$ satisfies $\langle F,Z\rangle=\|F\|^2$, $\langle G,Z\rangle=0$ for every smooth new-pin test $G$. In [the cutoff identity](shift-simon.md#2-only-the-transition-layers-are-charged) the uncut term is now $W(h,\chi^2 h)=\|F\|^2$. The sum of squared midpoint differences to neighbors is at most 3 per link: for a spatial link it is $2+4/4$, for a temporal link $12/4$. Mixed blocks have norm at most $\beta$. The unordered-pair inequality gives
$$
 \|Z\|^2\le W(\chi h)\le
 \left(1+\frac{3\beta}{2r^2\lambda_*}\right)\|F\|^2 .
$$
Apply Schwarz to $\langle F-G,Z\rangle$ and then pass by density to pin events projected by $1-P$. Smooth averaging on the pin group followed by gauge averaging preserves support. Using $\|(1-P)1_A\|^2=D(A)/2$ and orthogonal contraction on $1_A-1_B$ proves (1).

In particular, at one physical unit $r=D$ the sufficient configuration-space scale is $\lambda_*\ge c\beta/D^2$. A fixed positive configuration-space gap at all cutoffs is unnecessary. The constant in (1) is for orbit disagreement, not a physical mass.

## 5. A limitation of this local proof at large inverse coupling

Suppose one keeps the same budget: for opposite links use an all-test-vector conditional estimate with price $t$ on the two spare derivatives, no opposite vertex subtraction, and scalar charge $\ell$ at zero external fields. Pay the mixed terms separately with nonnegative prices. Necessarily $\beta t\le1$ if paid from (5) with no extra source of derivative energy. In the zero-field spare-pair law use $g=(e,H_{ji}e)$ with fixed unit tangent $e$. Here $H_{ji}$ is the mixed block before multiplication by $\beta$. The links outside the spare pair can be pinned so that its two external fields vanish as in [the individual comparison](shift-computer-science.md#why-increasing-the-coupling-breaks-the-individual-link-comparison).

The squared norm of $H_{ji}e$ equals one minus the squared missing normal component $(k^\top J l)^2$ of the local proof. Given $l$, this scalar has second moment $v(\beta)\le1/4$ since $J$ is skew orthogonal. Each of the six unit coordinate derivatives of the output has norm at most one by quaternion multiplication and tangent projection in fixed frames. Therefore
$$
 3/2\le\mathbb E\langle g,Hg\rangle\le 2\ell+6/\beta
$$
for nonnegative charges. Already at $\beta\ge5$ this forces $6\beta\ell\ge 4.5$, beyond the full diagonal budget 3, even before paying for adjacent pairs. This only rules out this particular proof strategy with a constant opposite charge, nonnegative additional scalar costs and the original derivative budget. The conditional test need not be a global horizontal gradient. A method retaining that constraint could behave differently.

## Checks

Run `uv run python -B ym/experiments/collective_curvature.py` and `lake env lean -DwarningAsError=true ym/lean/ym_mass_gap/shift/collective.lean`. The latter checks centering, the staple discriminant, the signed arithmetic and the Hilbert-space event implication. The local geometric estimates and their use on the full Wilson measure are paper mathematics.
