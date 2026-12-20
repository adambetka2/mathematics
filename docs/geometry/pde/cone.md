# How many coordinates does a pointwise formula need?

[Sharp line theorem](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/cone/fields.lean) · [Global embeddings](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/cone/embedding.lean) · [Lower bounds](bounds.md) · [Unpacked statements](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/cone/statement_audit.lean)

Let $p\ge3$ be odd. We want one smooth formula $F_c(x)=H(x,c(x))$ satisfying

$$
\Phi_p(F_c)=\sum_i(dF_c^i)^{\otimes p}=c
$$

for every symmetric tensor field on the coordinate space. Even if two fields agree in value and have wildly different derivatives, the prescription gives the same tensor there. This is the sense in which some directions are invisible.

* **One variable, bounded data.** The exact minimum is $p+2$ for a common smooth formula on $\mathbb R\times(-1,1)$ for all smooth scalar fields taking values in that interval. The cubic needs five coordinates. The [affine minimum](exact.md) was six.
* **Every dimension, unbounded data.** Put $s_p=\binom{n+p-1}{p}$. We give a common smooth formula with $(p+1)(s_p+1)$ coordinates. It takes every smooth symmetric field to a topological embedding with injective differential. There are common readouts for $x$ and $c(x)$ smooth at each image point. For a cubic in four variables the width is 84. Choose the [affine formula](exact.md) when it is smaller or its linear dependence is useful.

## One moving ray

Choose $p+1$ distinct numbers $r_i=2i-p$, $0\le i\le p$. Solve the Vandermonde system $\sum_i c_i^p r_i^k=[k=p]$ for $0\le k\le p$. Real signed roots exist because $p$ is odd. Write

$$
z_i=p+2+e^x-r_i,\qquad
B_i(x)=c_i z_i^{(p-1)/p},\qquad
\kappa=(1-1/p)e^x .
$$

For $Y_i=u B_i(x)$, the differential is $B_i(du+u\kappa\, dx/z_i)$. A product of $p$ such factors with $j<p$ occurrences of $dx$ has coefficient proportional to $\sum_i c_i^p z_i^{p-1-j}=0$. This cancellation works on [every ordered tuple of tangent vectors](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/cone/product.lean). The only surviving term is

$$
\sum_i(dY_i)^{\otimes p}=D(x) u^p (dx)^{\otimes p},\qquad
D(x)=\kappa^p\sum_i c_i^p/z_i\ne0 .
$$

If the last sum were zero, the recurrence obtained by multiplying by $r_i=(p+2+e^x)-z_i$ would force all moments through order $p$ of $c_i^p/z_i$ to vanish. [Vandermonde invertibility gives a contradiction.](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/cone/knots.lean)

For nonzero data $a$ take the signed root $u=(a/D(x))^{1/p}$. To cross zero smoothly for $|a|<1$, use $1+a$ in this prescription and [append $-x$](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/cone/sharp.lean). This subtracts one from the answer and gives exactly $p+2$ coordinates.

## Why one fewer cannot work on the strip

At $(x,0)$ put $A=H_x$, $B=H_a$ and $P(y)=\sum y_i^p$. Every slope $b$ can occur at a point of a globally bounded smooth field. Consequently

$$
P(A+bB)=0,\qquad DP(A)B'=1 .
$$

The second identity follows by differentiating $P(H_x(x,a))=a$ and commuting the mixed derivatives. If $q\le p+1$, distinct projective binary forms have independent $p$th powers. Thus [each proportionality class cancels separately](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/cone/binary.lean).

Choose an interval where the pattern of zero $B_i$ and zero determinants $A_iB_j-A_jB_i$ is fixed, by maximizing the finite support. On a class with $B_i\ne0$ the ratio $A_i/B_i$ is common. Differentiating the zero sum of $B_i^p$ within that class shows its contribution to $DP(A)B'$ is zero. Entries with $B_i=0$ vanish locally in $B$ and contribute zero as well. This [contradiction](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/cone/line.lean) proves sharpness.

## One extra direction handles every tensor value

Choose a basis of powers $\ell_j^{\otimes p}$. One more linear form $w$ can be chosen with every coefficient $b_j$ in $w^{\otimes p}=\sum b_j\ell_j^{\otimes p}$ nonzero, by [finite polynomial avoidance](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/cone/direction.lean). For data $\sum a_j\ell_j^{\otimes p}$ put $T=1+\sum_j(a_j/b_j)^2$. All coefficients in

$$
\sum_j(a_j+T b_j)\ell_j^{\otimes p}-T w^{\otimes p}
$$

are nonzero. Apply the moving ray construction to each term, using its linear coordinate and shifted coefficient. The derivatives of $T$ disappear with the other amplitude derivatives. [The resulting formula works at every differentiability point of the input with symmetric value.](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/cone/global.lean)

For each block, $M_k=\sum_i Y_i^p r_i^k$ satisfies $M_1=u^p$ and $M_2/M_1=\sum_i c_i^p r_i^{p+1}-(p-1)(p+2+e^x)$. These [two moments](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/cone/moments.lean) give the line coordinate and its coefficient. Linear recombination [recovers the original point and tensor](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/cone/decode.lean). Differentiating the formula in its data slot yields the [support-preserving right inverse](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/cone/lift.lean) $V_h(x)=D_2H(x,c(x))h(x)$ of the linearization.

The minimum on the whole line for nonlinear pointwise rules and unbounded data remains unsettled here. Fields chosen one at a time, integral formulas and general manifolds have different quantifiers. Run `./verify.sh cone-waring` from the math checkout for the independent statement and axiom checks and four kernel replays.
