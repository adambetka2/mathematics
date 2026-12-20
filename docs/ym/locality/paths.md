# A square-root estimate for transported sums of plaquettes

19 December 2026 · [Two vacuum errors](dynamics.md) · [Cube estimate](cube.md) · [Lean identities](../../../ym/lean/ym_mass_gap/locality/motion.lean)

**Paper proof for review.** This estimate is for the same continuous-time SU(2) link Hamiltonian as in [the energy comparison](polar.md). It controls the accumulation of plaquette errors even when the transporting paths and the plaquettes are correlated. We use $m=\min(\lfloor N/3\rfloor,\lfloor h^{-1/4}\rfloor)$, $s=\sqrt h\le m^{-2}$. The symbols s and $s(k)$ for lattice frequencies are distinct.

## 1. A weighted directional score

For any **constant** link field u with $|u|=1$, let $X=\sum_i u_i X_i$. There is an absolute one-sided bound on the ordered log Hessian,
$$
 X^2\ell\ge -C/h . \tag{1}
$$
In fact X is Killing, commutes with the Laplacian and differentiates the gradient pairing by the product rule. Differentiating the log ground equation twice yields
$$
 H(X^2\ell)=-X^2 V/h^2+2|D X\ell|^2 .
$$
At a minimum of the left argument its H image is nonpositive, and $|D X\ell|^2\ge(X^2\ell)^2$. Uniformly $|X^2 V|\le C$ by summing $C\sum_{e\in p}|u_e|^2$ over faces. This extends the [one-link argument](../bending/gauss-cost.md) to all unit directions, so the resulting quadratic inequality holds pointwise even on a direction subsequently selected using the configuration. The second derivative of that selected field is not included in (1).

In particular $\|s g_i\|_{L^4}\le C$ uniformly. Integrate first the derivative of $g_i$ and then that of $g_i^3$ under the true law, using $-X_i g_i\le C/h$. For any link set B of at most $C m^3$ links,
$$
 \|s g_B\|_{L^4(\ell^2)}\le C m^{3/2}. \tag{2}
$$

Now let v be a smooth, possibly configuration-dependent field supported in B, with the pointwise bounds
$$
 |v|\le C,\quad \|Dv\|_{\rm op}\le C\sqrt m,\quad s|\operatorname{div}v|\le C.
$$
Then $G=s\,v\cdot g$ has uniformly bounded fourth moment. Indeed, integrating the divergence of $v G^3$,
$$
 2\langle G^4\rangle
 =-s\langle G^3\operatorname{div}v\rangle
 -3h\langle G^2(v^*Dg\,v+g\cdot D_v v)\rangle .
$$
Use (1) on the first quadratic term and (2) to get $\|h g\cdot D_v v\|_2\le C s m^2\le C$. Thus the fourth moment is bounded by $C(\|G\|_4^3+\|G\|_4^2)$. The second-moment version, including the derivative of v, is [adaptive_second](../../../ym/lean/ym_mass_gap/locality/motion.lean).

## 2. A sum in a common window

Take $1\le k\le C m^2$ distinct faces in a cube of radius $m/20$ about a given center. For each face let $M_p(U)$ be an orthogonal quaternion map made from left and right multiplication by path products, optionally including quaternion conjugation. Each word has length at most $C m$ and bounded edge multiplicity. The words can use links outside the cube. For each selected translation r let $S_p$ be its long-path conjugation as in [the comparison](dynamics.md). Define
$$
 B=\sum_p M_p W_p/s.
$$
We claim a decomposition, on the joint space of the auxiliary translation and the true law,
$$
 B=B_0+B_1,\qquad \|B_0\|_4\le C\sqrt k,\qquad
 \|B_1\|_2\le Ck/m . \tag{3}
$$
In particular $\langle|B|^2\rangle\le Ck$. Constants can depend on the fixed path and multiplicity bounds.

Test a fixed real coordinate by a unit quaternion vector b. Set $c_p=k^{-1/2}S_p M_p^* b$ on the chosen faces and zero elsewhere. Then $|c|=1$, and $\|D c\|_{\rm HS}\le C\sqrt m$ by word lengths. With P the free polar factor and $R_r$ the long-path link rotations, put $v=R_r^* a P^* c$. This v is supported in the window, of norm at most one. For a unit direction u, each rotated link block has derivative along u of operator norm at most $C\sqrt m$ by Cauchy–Schwarz on the path. The derivative of c has the same bound in total. Thus $\|Dv\|_{\rm op}\le C\sqrt m$. In its divergence, differentiating $R_r$ gives zero. The remaining derivative of each $c_p$ pairs with rows of $P a R_r$, of Euclidean norm at most one. This costs $C\sqrt{km}$ in total, so $s|\operatorname{div}v|\le C$. These are exactly the bounds just proved sufficient.

Since $a=1$ on the given faces and $e=X+P a R_r s g$,
$$
 b\cdot B=\sqrt k\,c\cdot e-\sqrt k\,s v\cdot g .
$$
The second term has fourth norm $O(\sqrt k)$. The first has second norm $O(k/m)$ by (4) of the time comparison and the uniform bound on the coefficients. Take the four coordinates to prove (3). There is no independence assumption. B itself is independent of the auxiliary translation when the original maps are fixed. The same proof allows any bounded deterministic scalar coefficients and a fixed bounded number of repetitions of a face, by splitting into a fixed number of lists.

## 3. Application to the axial paths

A transformed internal link at distance O(r) from the root of a coordinate-ordered box is the holonomy of a loop filled by at most $C r$ distinct elementary faces. During the sorting of the one extra step, the difference between successive words is a left and right translate of $U_p-1$ or $U_p^{-1}-1$. The prefixes and suffixes have length $O(r)$, with bounded multiplicity, since the current path to the endpoint is monotone and the fixed return path is monotone in reverse. For $r\le m/50$ the faces fit a central window. Apply (3) and multiply by $\sqrt2 s$ to obtain
$$
 \langle|U'_e-I|^2\rangle\le C r h,\qquad
 U'_e-I=L_e+D_e,\quad
 \|L_e\|_4\le C s\sqrt r,\quad \|D_e\|_2\le C s r/m.
 \tag{4}
$$
The decomposition is allowed to use the auxiliary translation. The square bound concerns the original law. For $r\le C m$, divide the strip into a bounded number of segments, choosing a fresh central window for each. Prefixes and suffixes still have bounded multiplicity and length $O(m)$. The triangle inequality gives the same square bound. This includes the transformed links in the long windows used in (3) themselves. We are applying the already proved crude-window estimates to improve them, with no logical dependence of the initial energy bound on (4).

A rectangular area with sides at most $c m$ gives the same squared estimate $C h$ times the **area** by removing rows and then individual plaquettes, keeping a partial rectangle with one step and perimeter $O(m)$. This is an upper bound on the deviation from identity in a small-field range. It gives no large-loop string tension.
