# Conditional SU(2) estimates on two and four links

[Main argument](shift-curvature.md) · [Rational certificate](../../../ym/experiments/shifted_curvature.py) · [Output](../../../ym/data/shifted-curvature.txt)

The conventions and equation numbers (4)–(7) are those of the main argument. All decimals below denote exact rationals. The single-link estimate and the two-link conditional variance method follow [Rajabu, §§3–5](https://www.academia.edu/183925145/A_uniform_transfer_gap_and_a_pressure_bound_for_periodic_four_dimensional_SU_2_Wilson_theory). The constants and subtracted matrix for (6) use the full four-dimensional frame.

## 1. The tilted three-sphere

Let $h(x)=x_1$ on the unit three-sphere, $a=\nabla h$. Conjugate the one-form Laplacian for density proportional to $e^{sh}$ to round volume by multiplying by $e^{sh/2}$. The conjugate operator is
$$
\nabla^*\nabla+2+\tfrac14s^2 |a|^2-\tfrac12 sh .
$$
Here $\Delta h=-3h$ and $\nabla^2 h=-h g$. For a real one-form $Y$ write $\nabla Y=S+A+(\operatorname{div}Y)g/3$, using the derivative index first, with $S$ symmetric trace free and $A$ skew. All integrals until the end of this paragraph are unweighted. Integration by parts in $\int\nabla_iY_j\nabla_jY_i$ gives $\int((\operatorname{div}Y)^2-2|Y|^2)$. Substituting the decomposition gives
$$
\int(|\nabla Y|^2-|Y|^2)=\tfrac12\int(3|S|^2+|A|^2).
$$
Set $I=\int h|Y|^2$, $J=\int Y(h)\operatorname{div}Y$, $P=\int S(a,Y)$, $R=\int A(a,Y)$. Integrating $-\Delta h$ and then integrating the divergence in $J$ yields
$$
3 I=2P+2R+2J/3,\quad 4J/3=I-P+R,\quad I=0.6 P+R .
$$
The two squares in the preceding display absorb $s I/2$ at cost $(0.3^2/6+0.5^2/2)s^2\int |a|^2|Y|^2$. The coefficient is $0.14<1/4$. Thus the one-form lower bound is 3. Applying this bound to the differential of an eigenfunction gives the same scalar gap.

Write $m(s)=\mathbb E_s h$, $v(s)=m(s)/s$, $v(0)=1/4$. Integration on the sphere gives $m=I_2/I_1$ for modified Bessel functions. Equivalently, expanding the exponential and integrating the monomials gives $v(s)=1/(4+s^2/(6+s^2/(8+\cdots)))$ by the Bessel recurrence. For unit $e$ and tilt $se$, the raw second moment is
$$
\mathbb E_s[xx^\top]=v(s)\mathbf 1+(1-4v(s))ee^\top .
$$
Indeed $3v=1-\mathbb E_s h^2$ by integration by parts. The distribution of $|h|$ is reweighted by $\cosh(s|h|)$, so $\mathbb E_s h^2$ increases for $s\ge0$. This makes $v$ decreasing. The axial variance $m'=v+sv'$ is at most $v$, and the transverse variance is $v$. In particular the covariance operator is at most $\mathbf1/4$ at every tilt.

For $w=s^2\le9$ use
$$
v(s)\ge (4+w/6)^{-1},\quad v(s)\ge0.189,\quad m(s)\le0.568,\quad
m(s)^2\le \frac{w}{16+1.30w}.
\tag{8}
$$
The middle two bounds follow from the continued fraction at 3 terminated at denominators 10 and 12 respectively. For the last bound, truncate at 8 and square. It is enough that $8(6+w/8)+w-1.30(6+w/8)^2\ge0$, true at the endpoints and hence throughout by concavity. We also use $(1-4v)/s^2\ge0.189/(6+9/8)$, directly from the same recurrence.

## 2. Two conditional links

In (6) let $X=|a|^2$, $Y=|c|^2$, $Z=a\cdot c$, $\chi=2(X+Y)$, and
$$
L=\tfrac12\mathbb E(|a+b l|^2+|c+b k|^2).
$$
Here $k,l$ are the unit quaternion variables and $X,Y\le25/4$. The joint density is proportional to $e^{a\cdot k+c\cdot l+b\,k\cdot l}$. If the differentiated links are adjacent, orient both from their shared vertex and absorb fixed rotations and inversions in $k,l$. The plaquette trace under the two link variations becomes
$$
(\exp(su)k)\cdot(\exp(tv)l).
$$
For opposite links it becomes $(\exp(su)k\exp(tv))\cdot l$ up to fixed isometries of the tangent frames. Thus the mixed block between unit tangents is $k^\top M l$ for orthogonal $M$. In the first case $M$ is multiplication by a unit quaternion with real part $u\cdot v$. In the second it is a product of left and right multiplications by unit imaginary quaternions, hence symmetric and traceless. A single derivative in either case has a skew orthogonal matrix $J$.

Write $H=H_{ij}$, $A_0=A_{ij}$, $K=H-0.26 b A_0$ and use the following table.
$$
\begin{array}{c|ccccc}
& a_0 &\lambda & m_0 & L_0 & \|K\|\text{ pointwise}\\ \hline
\text{adjacent}&1.13 &0.190+0.015\chi &0.115&2.7 &\le1.13\\
\text{opposite}&1 &0.201+0.015\chi &0.14&3 &\le1
\end{array}
$$
Set $\rho_0=0.145$, $A=\lambda+3(1-\rho_0)-a_0$, $B=\lambda+6-a_0$. With $u=4+L_0/6$ and $v=16+1.30 L_0$ put
$$
V=1-1/u+(L-L_0)/(6u^2)-0.0049\,\chi/4,\qquad
P_0=L_0/v+16(L-L_0)/v^2-0.0067\,\chi/4 .
$$
The finite calculation in §5 proves
$$
(a_0+\lambda-2m_0)AB \|\mathbb E K\|
\ \le\
(a_0\lambda-m_0^2)AB-(a_0-\lambda)
\left[A V+\frac{2(B-A)}{1-\rho_0}P_0\right].
\tag{9}
$$
It also proves that the norm of the **mean quaternion product** $\mathbb E(k\bar l)$ is at most $0.36$. We will use this last bound on a different pair.

### Variance estimates

For a fixed unit vector $e$ in the direct sum of the two tangent spaces we have
$$
\mathbb E|H e|^2\le V,\qquad
\|\mathbb E[H e\mid k]\|_2^2+\|\mathbb E[H e\mid l]\|_2^2\le2P_0 .
\tag{10}
$$
To see this take a unit input in one tangent space. Before projection at the other link the output has length one by quaternion multiplication. The missing normal component is $k^\top Jl$. Condition on $l$. With $s=|a+bl|$, the second moment of this component is
$$
v(s)+\frac{1-4v(s)}{s^2}(a^\top Jl)^2
$$
because $l^\top Jl=0$. Reversing the conditioning shows $\mathbb E(a^\top J l)^2\ge0.189 X$. Use (8), do the same with $k$ fixed, and average. Convexity of $w\mapsto(4+w/6)^{-1}$ and $0.189^2/(6+9/8)>0.0049$ give the first inequality after taking the tangent at $L_0$.

For the conditional **mean** output at fixed $l$ the squared length before projection is $m(s)^2$ and the squared normal component is $v(s)^2(a^\top Jl)^2$. Apply the concave upper bound from (8), average both orders, and use $0.189^3>0.0067$ before taking its tangent at $L_0$. This gives the second inequality. The two directions of input contribute in orthogonal output spaces, proving (10) for every $e$.

### Conditional projections

The maximal correlation of the variables $k,l$ is at most $b/\sqrt{12}<\rho_0$. Here and below a maximal correlation is the operator norm of conditional expectation restricted to centered $L^2$. For the proof let $f(l)$ be a centered unit singular vector and $g(k)=\mathbb E[f\mid k]$, with singular value $\rho>0$. Compactness follows from a smooth kernel on a compact probability space, and $\rho<1$ by strict positivity. Differentiating $g$ gives the tangential projection of $b\,\operatorname{Cov}(l,f\mid k)$. By (8) and the covariance bound,
$$
\rho^2(1-\rho^2)=\mathbb E\operatorname{Var}(g\mid l)
 \le\tfrac13\mathbb E|\nabla_k g|^2\le b^2(1-\rho^2)/12 .
$$
The same argument works component by component.

On centered functions write $\Pi_k,\Pi_l$ for the projections onto functions of the indicated variable. The range $\mathcal A$ of their sum is closed, and on it $\Pi_k+\Pi_l$ lies between $1-\rho_0$ and $1+\rho_0$. Indeed the addition operator on the direct sum of their ranges has Gram matrix with identity diagonal and off-diagonal norms at most $\rho_0$. Write $\mathcal D=2-\Pi_k-\Pi_l$ on centered functions, and zero on constants. This is the operator with form $\mathbb E\operatorname{Var}(g\mid l)+\mathbb E\operatorname{Var}(g\mid k)$.

### The quadratic comparison

Write $g=re+w$, with constant unit $e$, $r\ge0$, $\mathbb E w=0$. Put $M=\mathbb E\langle e,K e\rangle$, $f=K e-\mathbb E K e=H e-\mathbb E H e$. The operator $\mathcal B=3\mathcal D+(\lambda-a_0)\mathbf1$ on centered functions is at least $A>0$ on $\mathcal A$ and equals $B$ on its orthogonal complement. Thus by (10)
$$
\langle f,\mathcal B^{-1}f\rangle\le
Y_0:=V/B+(1/A-1/B)\,2P_0/(1-\rho_0).
$$
Indeed $\|\Pi_{\mathcal A} f\|^2\le(\|\Pi_k f\|^2+\|\Pi_l f\|^2)/(1-\rho_0)$.

Since $(M-m_0)^2\ge0$, (9) gives
$$
(\lambda-M)(a_0-M)\ge (a_0-\lambda)Y_0,\qquad M\le\lambda<a_0 .
$$
For the second assertion one can use (9) directly, since $(a_0\lambda-m_0^2)/(a_0+\lambda-2m_0)\le\lambda$. Set $t=\langle f,w\rangle$. Cauchy–Schwarz in the positive forms $\mathcal B$ and $a_0-K$ gives
$$
t^2\le Y_0\langle w,\mathcal B w\rangle,\qquad
t^2\le(a_0-M)\langle w,(a_0-K)w\rangle .
$$
Consequently the excess of $\mathbb E\langle g,K g\rangle$ over $\lambda\mathbb E |g|^2+3\langle g,\mathcal D g\rangle$ is at most
$$
(M-\lambda)r^2+2rt-t^2\left(1/Y_0+1/(a_0-M)\right)\le0 ,
$$
by the preceding product inequality. If $Y_0=0$, then $t=0$ and the conclusion is immediate. The one-link scalar gap bounds $3\mathcal D$ in form by the two derivative costs in (6).

## 3. Two staples on four links

Fix a link $i$ and neighbor $k$. Orient $k$ from $x$ to $x+d$. If perpendicular to $i$, start at their common endpoint. If parallel orient it like $i$. Each of its five remaining staples is indexed by a signed unit vector $m$ perpendicular to $d$. In each such staple select the link $r_m$ parallel to $k$ starting at $x+m$ and the link $q_m$ from $x+d$ to $x+d+m$. For two distinct staples $m,n$ the four selected links are distinct nonneighbors of $i$. Among them the only interactions are
$$
r_m \ \text{with}\ q_m,\qquad
q_m \ \text{possibly with}\ q_n,\qquad
q_n \ \text{with}\ r_n .
$$
Each such pair shares one face. The two outer interactions are precisely the two faces defining the staples. These elementary incidence facts are also checked in §4.

Condition on every other link. Each edge of this graph gives a bilinear interaction of norm at most $1/2$ between the two unit quaternions. The remaining fields at the four sites are linear. For either outer pair conditioned on the other, the linear tilts have lengths at most $5/2$. Let $u_m,u_n$ be the two **unit** three-link products entering the sum at $k$, using the common frame needed for the dot products. The pair formula in §2 bounds the norm of the mean of either product by $0.36$. Indeed the fixed third factor and the rotations and inversions can be absorbed into the two variables so the scalar part is the face trace, and the product in the original frame differs by a fixed isometry. The bound holds given the other pair and therefore also after averaging it out.

We record the details of the dependence between the pairs. The Poincaré lower bounds for the whole four-variable chain and for either pair given the other are at least 2 and $5/2$ respectively. Apply (5) with the actual interaction graph, bounding each off-diagonal block by $1/2$ and using maximum degrees two and one. The covariance operator of $q_m$ given the other pair has norm at most
$$
\frac{1/4}{1-1/48}.
$$
Indeed, condition further on $r_m$. The conditional variance of a unit linear form is at most $1/4$. The variance of its conditional mean is at most $1/48$ times its total variance by the two-variable correlation bound of §2. The same holds for $q_n$.

Apply the singular vector argument of §2 to the two **pairs**. Only the middle coupling appears in the differentiated conditional expectation, and the two constants just obtained replace the one-link bounds. The maximal correlation $\rho$ of the pairs thus satisfies
$$
\rho^2\le\frac{(1/2)^2}{5/2}\cdot\frac{1/4}{1-1/48}\le0.16^2.
$$
Now $r_m,r_n$ are independent given $q_m,q_n$, with each conditional expectation depending only on its own central link. The means of $u_m,u_n$ at this inner conditioning have lengths at most $m(3)\le0.568$. For $W=u_m\cdot u_n$, apply the correlation bound to those two conditional means. Using $2xy\le x^2+y^2$ both for the scalar product of means and for the product of standard deviations yields
$$
\mathbb E W\le (1-0.16)0.36^2+0.16\cdot0.568^2<0.161 .
$$
Still conditioning on the central links, each second moment matrix is $v\mathbf1+(1-4v)ee^\top$ after a fixed orthogonal change of coordinates, $0.189\le v\le1/4$. The trace of the product of two such matrices is at most $1/4+(3/4)(1-4\cdot0.189)^2<0.3$. Thus $\mathbb E W^2<0.3$.

For a vector $g$ in the fixed tangent space of $i$, with $g_0=\mathbb E g$ and $w=g-g_0$, it follows that
$$
\mathbb E[W|g|^2]\le 0.161|g_0|^2+2\sqrt{0.3}|g_0|\|w\|_2+\|w\|_2^2
\le0.2\mathbb E|g|^2+5\sum_{r\ {\rm selected}}\mathbb E\|\nabla_r g\|^2 .
$$
The second step uses $0.3\le(0.2-0.161)(10-0.8)$ and the four-variable scalar gap. Multiply by the two staple weights, each in $[0,1]$, before using the nonnegative right side.

## 4. Counting the costs

For fixed $i,k$ the five square terms in $|S_k^{(i)}|^2$ are bounded by 5. The twenty ordered cross terms have scalar cost $20\cdot0.2$. Each selected link in a given staple appears in eight ordered cross terms. For fixed $i$ there are 18 choices of $k$, and a link can be selected in at most three of the $18\cdot5$ staples. This gives a derivative coefficient of $5\cdot8\cdot3=120$ and proves (7).

For an explicit incidence check take $i=(0,e_1)$. For each of the six signed transverse vectors $v$ take $(x,d)$ in
$$
(v,e_1),\qquad (0,v),\qquad(e_1,v).
$$
Omit the signed staple direction $-v,e_1,-e_1$ respectively. Count the two unoriented links $(x+m,d)$ and $(x+d,m)$ for each remaining signed $m\perp d$. Multiplicities one, two, three occur 36, 36, 24 times respectively, with no others. The `incidence` routine in the [check](../../../ym/experiments/shifted_curvature.py) implements this enumeration by forming the six faces of each link. It tests all pairs of distinct staples and verifies the four-site graph used in §3. Every comparison uses a neighborhood injecting into the torus under the size assumption, including next to a shifted seam.

## 5. Rational verification of the pair moments

Let $D$ denote the integral over the two independent uniform spheres of $e^{a\cdot k+c\cdot l+b\,k\cdot l}$. Regard it as a function of $X,Y,Z,b$. Its series is
$$
\sum_{i,j,h,d\ge0}
\frac{(1+i+j+h+d)!\ X^iY^j Z^h b^{h+2d}}
{(1+i+j+h)!\ 4^{i+j+h+d} i!j!h!d!(1+i+h+d)!(1+j+h+d)!}.
$$
To derive it, take the same expectation on two independent standard four-dimensional Gaussians. The Gaussian integral is $(1-b^2)^{-2}\exp((X+Y+2bZ)/(2(1-b^2)))$ for $|b|<1$. In each homogeneous term divide by the two radial moments $\mathbb E R^{2n}=2^n(n+1)!$. This gives the series above, also directly convergent by the bounded sphere variables.

Use the polynomial obtained by keeping $i+j+h\le13$, $h+2d\le9$. Use the letter $D$ for this polynomial in the next formulas. Write
$$
P=4D_{XY},\quad S=D_{ZZ},\quad C=2D_{XZ},\quad E=2D_{YZ},\quad
T=CX+EY+(P+S)Z,\quad R=T+4D_Z .
$$
The truncated mixed derivative matrix in $a,c$ is
$$
D_Z\mathbf1 + P ac^\top + S ca^\top + C aa^\top + E cc^\top .
$$
For the full series this derivative is the unnormalized expectation of $kl^\top$. Also use the polynomial
$$
D_L=((X+Y)/2+b^2)D+b\{2Z(D_X+D_Y)+(X+Y)D_Z\}.
$$
For the full series it equals the normalizing integral times $L$.

The following cone inequalities are checked below, with $\mathcal C(B,U,W)$ meaning
$$
 B\ge\sqrt{U^2+(XY-Z^2) W^2}.
$$

* Contracting the derivative with an isoclinic multiplication (multiplication by a unit quaternion on one side) gives supremum at most $\sqrt{R^2+(XY-Z^2)(P-S)^2}$. Indeed the real part reads the trace, while a unit imaginary multiplication is skew orthogonal and its pairing between $a,c$ has modulus at most $\sqrt{XY-Z^2}$. Subtracting $0.26 b$ times the common endpoint pairing changes $R$ to $R-0.26 b D$. The unsubtracted bound also controls the norm of the mean product since every real linear form of unit length on $k\bar l$ is of this type.
* For a symmetric traceless $M$ the identity part vanishes. The symmetric part left on the span of $a,c$ has trace $T$ and determinant $(CE-(P+S)^2/4)(XY-Z^2)$ in dimension two. In the collinear case use a containing two-plane. The nuclear norm squared is the larger of $T^2$ and $T^2-4\det$. Once $C,E\ge0$ this is at most $T^2+(P+S)^2(XY-Z^2)$.

For (9), write $V_D,P_D$ for $V,P_0$ with all constant terms multiplied by $D$ and $L$ replaced by $D_L$. In each row of the table set
$$
H=(a_0\lambda-m_0^2)AB D -(a_0-\lambda)
       (A V_D+2(B-A)P_D/(1-\rho_0)),\qquad
I=(a_0+\lambda-2m_0)AB .
$$
With $\epsilon=10^{-5}$, the [integer checks](../../../ym/experiments/shifted_curvature.py) are
$$
\begin{array}{ll}
\mathcal C(C+E,C-E,0),&
\mathcal C(0.36 D-\epsilon,R,P-S),\\
\mathcal C(H-\epsilon,I(R-0.26bD),I(P-S))&\text{adjacent},\\
\mathcal C(H-\epsilon,I T,I(P+S))&\text{opposite}.
\end{array}
$$

The truncation error for the normalizing integral, either first derivative tested on a unit vector, and the mixed matrix contracted with any orthogonal matrix is less than $1/19000000$. Indeed each insertion has modulus at most one. After differentiating at most twice, the first omitted external degree is at least 26 in $a,c$ combined, and the first omitted internal degree is 10 in $b$. Odd total external degrees integrate to zero before differentiating. Taylor's majorant gives
$$
\frac{1.65\cdot 5^{26}}{26!(1-5/27)}+
\frac{149\cdot (1/2)^{10}}{10!(1-1/22)}<\frac1{19000000}.
$$
For $D_L$ the factor is at most $6.5+2.5=9$ by the formula for $L$ in §2. For $H$ a factor 20 suffices. The two linear expressions $V_D,P_D$ each cost less than one unit for the coefficient of $D$ and respectively at most $0.011,0.047$ for the coefficient of $D_L$. For the latter expression the coefficient of $D$ even has modulus below $0.1$. Use $A\le2.14$, $B\le5.58$, $\lambda\le0.576$, $2(B-A)/(1-\rho_0)<8.04$. Also $0<I<20$. Thus the total error in either inequality with $H$ is less than $\epsilon$, including the subtraction and normalization. For the uncorrected product inequality the factor is at most $1.36$. The check on $C,E$ is needed only for the polynomial. Dividing by the exact positive normalizing integral proves (9) and the separate mean bound.

### How to check the cone on a continuum of parameters

By symmetry take $X\ge Y$ and substitute, with $x,r,h,u\in[0,1]$,
$$
 X=25x/4,\quad Y=Xr^2,\quad b=h/2,\quad
 Z=Xr t,\quad t=\pm(1-u^2)/(1+u^2).
$$
The third entry is multiplied by $Xr\,2u/(1+u^2)$ so the target becomes the ordinary cone in three real coordinates. Clear a common power of $1+u^2$. Convert each variable to the Bernstein basis at a common degree $n$ along that axis. For $0\le k\le n$, the power $x^k$ has coefficients $\binom{i}{k}/\binom{n}{k}$ at index $i$. This follows by the binomial theorem. The code clears positive common denominators and uses Python integers for the tensor products. Every coefficient triple $(B_i,U_i,V_i)$ satisfies $B_i\ge0$ and $B_i^2\ge U_i^2+V_i^2$. The full triple at any point is a convex combination of these triples. This proves the inequalities including the ends and the degenerate cases. No parameter sampling is used in this verification.

```sh
uv run python -B ym/experiments/shifted_curvature.py
```
