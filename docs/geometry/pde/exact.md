# Exact differential Waring realization on coordinate space

[Lean entry point](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/exact_result.lean) · [Unpacked statements](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/exact_result/statement_audit.lean) · [Original operators](../../../results/gromov-higher-order-pde/lean/higher_order_pde/defs/waring.lean) · [Gromov, problem 13](https://courant.nyu.edu/~gromov/probability%202022-23/NY2023/nash-Dec-2015.pdf#page=9)

Can a single formula take a symmetric tensor field to an immersion that realizes it? On $\mathbb R^n$ we can do this in every odd degree $p\ge3$. The formula uses only the source point and the value of the tensor there. All derivatives of the prescribed field cancel.

## Result

Let $n\ge1$, $s_d=\binom{n+d-1}{d}$ and $q=p(s_p+s_{p-1})$. For odd $p\ge3$ there is a smooth $H(x,a)$, affine in the tensor argument, and a fixed linear map $B:\mathbb R^q\to\mathbb R^n$ such that $BH(x,a)=x$. For $F_c(x)=H(x,c(x))$,

$$
\Phi_p(F_c)=\sum_{j=1}^q (dF_c^j)^{\otimes p}=c .
$$

This holds at every point where $c$ is differentiable and its value is symmetric. The identity is on every ordered tuple of indices. A smooth input gives a smooth injective immersion. The projection $B$ recovers the source and is also a left inverse on tangent vectors. See [the universal formula](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/exact_result/universal.lean).

For an increment $h$, set $V_h(x)=H(x,h(x))-H(x,0)$. For all smooth symmetric fields $c,h$ and every $\lambda\in\mathbb R$,

$$
\Phi_p(F_c+\lambda V_h)=c+\lambda h,\qquad
D\Phi_p(F_c)V_h=h.
$$

The [same correction](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/exact_result/lift.lean) works at every constructed base. It vanishes wherever $h$ vanishes. It has order zero in $h$, with no smallness condition. This assertion concerns the constructed family of maps. Local openness at a general nearby map is a different question.

For every degree $p\ge2$ the proof gives a signed diagonal target with a fixed pattern of coefficients in $\{-1,1\}$. In even degree the version with only positive signs cannot represent a tensor negative on some repeated vector.

| Source dimension | Degree | Tensor components | Lower bound for smooth pointwise rules | Coordinates used |
|---:|---:|---:|---:|---:|
| 1 | 3 | 1 | 4 (6 for affine rules) | 6 |
| 3 | 3 | 10 | 26 | 48 |
| 4 | 3 | 20 | 48 | 90 |
| 2 | 5 | 6 | 16 | 55 |
| 4 | 5 | 56 | 120 | 455 |

## Construction

The idea came from reading [PR 6](https://github.com/adambetka2/gromov-conjectures/pull/6). Its cubic construction cancels the derivative of each variable coefficient by a Leibniz identity, then polarizes. It uses $28n^3+2n$ coordinates. We can make many terms share one correction and keep the number of powers per term linear in the degree.

**Choose two bases.** The [Veronese spanning theorem](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/algebra.lean) gives linear functions $\ell_j$ whose $p$-th differential powers form a basis, and linear functions $m_i$ for degree $p-1$. There are exactly $s_p$ and $s_{p-1}$ of them. Write

$$
c=\sum_j a_j(d\ell_j)^p,\qquad
(d\ell_j)^{p-1}=\sum_i b_{ij}(dm_i)^{p-1}.
$$

The coefficients $a_j(x)$ depend linearly on $c(x)$ and the $b_{ij}$ are constants. Products in the next two displays are symmetric products evaluated on a repeated vector. The Lean proof keeps all slots distinct.

**Cancel the derivatives.** Put $k=p-1$. The product rule gives

$$
-\mathrm d(a_j e^{-k\ell_j})\,(\mathrm d e^{\ell_j})^{p-1}
= k\,a_j(\mathrm d\ell_j)^p-(\mathrm d a_j)(\mathrm d\ell_j)^{p-1}.
$$

Summing the unwanted terms gives $-\sum_i \mathrm d(\sum_j b_{ij}a_j)(\mathrm d m_i)^{p-1}$. Thus $s_{p-1}$ extra terms cancel all $s_p$ errors. [Lean checks the single term and the shared correction.](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/exact_result/cancellation.lean)

**Turn each mixed product into $p$ powers.** For centred nodes $t_j=2j+1-p$, $0\le j<p$, Vandermonde interpolation gives weights with $\sum_j w_j t_j^k=\mathbf 1_{k=p-1}$ for $0\le k<p$. Reflection kills the moment of degree $p$ too. Consequently

$$
\sum_j w_j\prod_{k=1}^p (X_k+t_jY_k)
=\sum_{k=1}^p X_k\prod_{l\ne k}Y_l .
$$

Take $X,Y$ to be differentials of the two scalar functions in each mixed product. Scale the first function by $1/(p(p-1))$ to account for the $p$ slots and the scalar factor $p-1$. Absorb $w_j$ into a real $p$-th root when $p$ is odd. The [interpolation proof](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/exact_result/packet.lean) also recovers the second function by a fixed linear combination. Applied to the $m_i$ this recovers every source coordinate [without extra target coordinates](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/exact_result/frame.lean).

## The cost of using only the tensor value

Write $P(y)=\sum_i y_i^p$. Let $H$ be any smooth pointwise rule as above, restricted to symmetric inputs. No affinity or left inverse is assumed. The identity on every differentiable field forces a [pullback identity on the whole tensor bundle](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/exact_result/tautological.lean). For $z=(x,a)$ and $u=(v,b)$,

$$
P(DH_z u)=a(v,\ldots,v).
$$

For $v\ne0$, one can choose an affine field with prescribed value $a$ and derivative $b$ along $v$. Continuity gives the remaining directions.

**Invisible in the pullback still has a dimension cost.** Suppose $DH_z w=0$. Differentiating the identity at velocity $w$ in the point $z$ shows the base component of $w$ is zero, since $DP(0)=0$ and all variations of $a$ are allowed. For any vertical $w$ we have $DP(DH_z u)DH_z w=0$ identically. Differentiate this in $z$ along $u$ at the kernel point. The term containing $DH_z w$ drops out. By symmetry of the second derivative, the remaining term equals $w_{\rm fiber}(v,\ldots,v)$. Hence $w=0$. [The differential is injective on the entire bundle.](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/exact_result/injective.lean)

At $a=0$ its range is an $(n+s_p)$-plane on which $P$ vanishes. Take a point of that plane with every active coordinate nonzero. The Hessian of $P$ there is diagonal with nonzero entries on these coordinates. The plane projects injectively onto each of its positive and negative coordinate spaces, since the quadratic form vanishes on the plane. Thus [every smooth pointwise rule satisfies](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/exact_result/isotropic.lean)

$$
q\ge 2(n+s_p).
$$

### Sharp result for affine rules in one dimension

For odd $p\ge3$ the [minimum is precisely $2p$](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/exact_result/affine_line.lean) among smooth rules $F(x)=B(x)+a(x)A(x)$ on the real line. The upper bound above attains this. The lower bound also applies to the restriction of any affine rule in higher dimensions to a line.

Fix $x$ with the largest possible number of nonzero entries of $A$. Its zero entries vanish locally. Let $a(x)=t$ and $a'(x)=b$, independently. On active entries put $w_i=A_i^p$, $u_i=A'_i/A_i$, $c_i=B'_i/A_i$. Inactive entries contribute a constant. For every $b,t$,

$$
\sum_i w_i(c_i+t u_i+b)^p=t+K .
$$

Write $[f]=\sum_i w_i f_i$. [Differentiation](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/exact_result/weighted.lean) gives $[c^k]=0$ for $0\le k<p$, $[u c^k]=[u^2 c^k]=0$ for $0\le k<p-1$ and $[u c^{p-1}]=1/p$. Pair the $2p$ vectors $c^j,u c^j$ for $0\le j<p$ by $(f,g)\mapsto[fg]$. Every block with $j+k<p-1$ is zero, and each block with $j+k=p-1$ is

$$
\begin{pmatrix}0&1/p\\1/p&[u^2 c^{p-1}]\end{pmatrix}.
$$

Reversing the column blocks gives an invertible block triangular matrix. Thus [all $2p$ vectors are independent](../../../results/gromov-higher-order-pde/lean/higher_order_pde/waring/exact_result/rank.lean). For [nonlinear rules on the strip](cone.md) the exact minimum is $p+2$. The least width for unrestricted values on a line remains unsettled here. See also the [general lower bound and sharp leading term](bounds.md).

## Scope

Gromov asks for the least possible number of functions and considers several regularities and classes of manifolds. His [discussion of existing upper bounds](https://courant.nyu.edu/~gromov/probability%202022-23/NY2023/nash-Dec-2015.pdf#page=9) includes smooth realizations on general manifolds. This construction gives an explicit upper bound on coordinate space and an affine right inverse around its own realizations. It does not determine the minimum for all realizations. We make no priority claim.

Run `./verify.sh exact-waring` from the math checkout. The script builds the module, checks the independent statement audit and axioms, then replays the exported roots with `lake check --from-export … --paranoid`.
