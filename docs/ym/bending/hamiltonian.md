# A volume-independent gap from the curvature of the lattice vacuum

16 December 2026 · [Vacuum geometry](vacuum-geometry.md) · [Local and collective response](plaquette-motion.md) · [Wilson time limit](wilson-time-limit.md) · [Quantum inverse](../../../quantum/readme.md)

**Paper result for continuous time and fixed spatial spacing.** On every periodic three-dimensional cubic lattice of side $N\ge5$, consider
$H=\kappa(-\Delta-bW)$ with $\kappa>0$, $W=\sum_p\operatorname{Tr}(U_p)/2$ and the link metric for which $i\sigma_j/2$ are orthonormal. The sum uses each unoriented elementary face once. Put

$$
r=\sqrt{1+\sqrt7/2},\qquad b_*=\frac{3}{16(1+r)^2}=0.02942989\ldots,\qquad
k_*=\frac{r}{2(1+r)}=0.30190945\ldots .
$$

Then the spectral gap above the vacuum obeys

$$
\boxed{\displaystyle |b|\le b_*\quad\Longrightarrow\quad
\Delta_{\rm phys}\ge\kappa k_* .} \tag{1}
$$

The first estimate bounds even the unrestricted link-space gap. Using Gauss law in §4 strengthens the physical result to **$\Delta_{\rm phys}>8\kappa/5$ on this same interval**, with the bound tending to the exact $3\kappa$ as $b\to0$. This is a sufficient strong-coupling interval, with no assertion of an optimal endpoint. We also obtain a nonzero local excitation at positive Euclidean time, uniformly in volume. The spatial continuum problem lies outside this interval.

The use of vacuum-weighted Ricci curvature in Yang–Mills has prior work, for example [Mondal, JHEP 2023](https://doi.org/10.1007/JHEP12(2023)191). The calculation here is finite dimensional. We derive a curvature bound from the Schrödinger equation for the unknown vacuum. The probability law throughout is the square of the Hamiltonian ground state. Replacing it by a Gibbs measure with density proportional to $e^{bW}$ would give a different operator.

## 1. Differentiate the vacuum equation

Let $\Psi>0$ be the normalized ground state, $\ell=\log\Psi$ and $d\rho=e^{2\ell}dU$. The [ground-state calculation](vacuum-geometry.md) transforms $(H-E_0)/\kappa$ into $-\mathcal L$ where

$$
-\Delta\ell-|\nabla\ell|^2=bW+E_0/\kappa,\qquad
\mathcal L=\Delta+2\nabla\ell\cdot\nabla .
$$

A unit left-invariant vector field $X$ on the product group is Killing and satisfies $\nabla_X X=0$. Differentiation therefore gives an exact linear equation with the interacting drift,

$$
\boxed{-\mathcal L(X\ell)=bXW.} \tag{2}
$$

Each SU(2) factor is a round three-sphere of radius two and Ricci tensor $g/2$. For smooth real $f$ the weighted Bochner identity is

$$
\tfrac12\mathcal L|\nabla f|^2
=\|\nabla^2 f\|^2+\langle\nabla f,\nabla\mathcal L f\rangle
 +(\tfrac12g-2\nabla^2\ell)(\nabla f,\nabla f).
$$

If $\|\nabla^2\ell\|_{\infty,\mathrm{op}}\le U<1/4$, put $K=1/2-2U$. Evaluating at a maximum of $|\nabla f|^2$ yields

$$
K\|\nabla f\|_\infty\le\|\nabla\mathcal L f\|_\infty. \tag{3}
$$

Integrating the same identity against $\rho$ gives
$\int(\mathcal L f)^2d\rho\ge K\int|\nabla f|^2d\rho$. Applied to a nonconstant eigenfunction, this gives the gap $\kappa K$. The task is to get $U$ independently of volume.

## 2. Bound the force locally before summing

For a left-invariant unit $X$ let $x_e$ be the length of its component on link $e$. Define $S_p(X)=\sum_{e\in p}x_e$. A derivative of a half-trace in any one link inserts a Lie algebra matrix of operator norm $x_e/2$. For an inverse link the norm is the same. Raw ordered derivatives satisfy

$$
|YXW|\le\tfrac14\sum_p S_p(Y)S_p(X),\qquad
|ZYXW|\le\tfrac18\sum_p S_p(Z)S_p(Y)S_p(X).
$$

Repeated derivatives on one link obey the same bounds because each ordered insertion only adds one matrix. There are four edges per face and four faces per link, so $\sum_p S_p(X)^2\le16\sum_e x_e^2$. For unit $X,Y$ this gives $|YXW|\le4$. If $X$ lives on one link, the coefficients of $y_e$ are at most one on that link and $1/4$ on its twelve separate neighbors. The Euclidean length is $\alpha=\sqrt7/2$.

Let $A_X=4$ generally and $A_X=\alpha$ for the single-link class. Since $\nabla^2(XW)(Y,Z)$ is the symmetrization of $YZ(XW)$ and $ZY(XW)$ for left-invariant extensions in this metric, we have

$$
\|\nabla XW\|_\infty\le A_X,\qquad
|\nabla^2(XW)(Y,Z)|\le 2 A_X \max_e |Z_e| \quad (|Y|=1). \tag{4}
$$

No estimate on the total size of $W$ appears.

## 3. Close the derivative estimate

Define $B=\sup_X\|\nabla X\ell\|_\infty$ over all unit left-invariant fields, and $B_1$ over the single-link subclass. Now take

$$
U=\max(B,4B_1/\alpha).
$$

Every unit tangent vector extends to such an $X$ with $\nabla_X X=0$, so $|\nabla^2\ell(X,X)|\le B$. The Hessian operator norm is therefore at most $U$. On any one link, each unit generator is the bracket of two orthogonal unit generators. Consequently

$$
G:=\max_e\|\nabla_e\ell\|_\infty\le2 B_1\le\alpha U/2. \tag{5}
$$

For orientation, applying (3) directly to (2) gives $U(1/2-2U)\le4|b|$ as long as $U<1/4$. Continuity from zero would already prove $\Delta_{\rm phys}\ge\kappa/4$ for $|b|\le1/128$.

Improve the interval by removing the first response explicitly. Since $-\Delta W=3W$, put $v=\ell-bW/3$. Subtract the equation for $b XW/3$ from (2),

$$
-\mathcal L(Xv)=\tfrac{2b}{3}\langle\nabla\ell,\nabla XW\rangle .
$$

The gradient of the inner product has norm at most
$A_X(U+2G)\le A_X(1+\alpha)U$, by (4) and (5). Under the temporary hypothesis $U<1/4$, (3) gives

$$
\|\nabla X\ell\|_\infty
\le \frac{|b|A_X}{3}\left[1+\frac{2(1+\alpha)U}{K}\right].
$$

Taking both suprema and substituting $K=1/2-2U$ yields

$$
U\le\frac{4|b|}{3}\left[1+\frac{(2+\sqrt7)U}{K}\right],
\qquad
|b|\ge\frac{3U(1/2-2U)}{2+4\sqrt7\,U}. \tag{6}
$$

At every fixed $N$, the simple positive ground state varies continuously in $C^2$ with $b$ by isolated-eigenvalue perturbation and elliptic regularity. Its minimum is positive on the compact group. Thus $U$ is continuous and starts at zero. The right side in (6) attains its maximum $b_*$ at $U_*=1/[4(1+r)]<1/4$. For $|b|<b_*$, the first point $U=U_*$ is forbidden. Continuity also gives $U\le U_*$ at the endpoint. This closes the temporary hypothesis, and $K\ge1/2-2U_*=k_*$ proves (1).

## 4. Recover the cost of a physical loop from the Hessian

The positive term $\|\nabla^2 f\|^2$ discarded in §1 contains the Gauss constraint. For a smooth real gauge-invariant $f$ put $Q=\int|\nabla f|^2d\rho>0$. We estimate separately the Hessian entries on different links and on the same link.

**Different links.** Take any link $e=(u,v)$ and let $h=X_e f$ for one unit left-invariant derivative on that link. In every finite spin-network expansion the derivative kills terms trivial on $e$ and preserves the representation labels of the other terms. A surviving support must contain a nontrivial link in each of three disjoint sets,

* the five other links incident at $u$,
* the five other links incident at $v$,
* the 25 links leaving the five neighbors of $u$ other than $v$, excluding their links back to $u$.

Indeed invariant contraction requires a second occupied link at each endpoint, and the occupied link chosen at $u$ must continue at its far endpoint. There are no triangles or parallel edges for these sizes. Consequently $h$ has zero **Haar** conditional mean in each of these blocks separately, with every other link held fixed. This remains true by approximation for smooth invariant functions.

For a block of $m$ links, let $q=3/4$ be the Haar gap of its product of radius-two spheres. Write $w=e^\ell$ on this block with other links fixed. Then $\eta=hw$ is Haar-orthogonal to $w^{-1}$. Its squared constant projection is bounded by

$$
\frac{\operatorname{Var}_{\rm Haar}(w^{-1})}{\|w^{-1}\|^2}\|\eta\|^2
\le \frac{mG^2}{q}\|\eta\|^2 .
$$

The first inequality projects the constant onto the orthogonal complement of $w^{-1}$. The second is Haar Poincaré and $|\nabla_{\rm block}\ell|\le\sqrt m G$. Apply the same Poincaré inequality to $\eta$ and use the product rule. With $x_+=\max(x,0)$ this gives

$$
\int|\nabla_{\rm block}h|^2d\rho\ge d_m\int|h|^2d\rho,\qquad
d_m=\left(\sqrt{(q-mG^2)_+}-\sqrt m G\right)_+^2 .
$$

For each fixed $e$ the three sets are disjoint. Sum over components and links. Mixed covariant derivatives on different factors are the ordinary iterated link derivatives. The squared Hessian sums **ordered** pairs, so the part on different links contributes at least $(2d_5+d_{25})Q$.

**Same link.** Define $\mathcal L_e=\Delta_e+2\nabla_e\ell\cdot\nabla_e$ and $z^2=\sum_e\int|\Delta_e f|^2d\rho/Q$. Conditional integrated Bochner on each single link has curvature at least $h_0=1/2-2B_1$. Its three-dimensional Hessian has squared norm at least one third of the squared trace. Hence

$$
(h_0+z^2/3)Q\le\sum_e\int|\mathcal L_e f|^2d\rho
\le(z+2G)^2 Q,\qquad
z\ge z_0=\left(\sqrt{3h_0/2+3G^2}-3G\right)_+ .
$$

The right inequality follows from the triangle inequality. The same-link contribution to the full squared Hessian is therefore at least $z_0^2 Q/3$.

Using both contributions in the integrated identity of §1 yields

$$
\boxed{\displaystyle
\Delta_{\rm phys}/\kappa\ge K+2d_5+d_{25}+z_0^2/3>8/5
\qquad(|b|\le b_*).} \tag{7}
$$

For the last inequality, $U\le U_*<1/10$ and $\alpha<4/3$ give $K>0.30$, $B_1<1/30$, $G<1/15$, $h_0>13/30$. Thus $d_5>0.49$, $d_{25}>0.45^2$, $z_0>0.6$. Their sum in (7) exceeds $1.6025$. At zero coupling parameter $b=0$ the expression gives $1/2+3(3/4)+1/4=3$, exactly the energy of a plaquette. Equation (6) on the small branch forces $U\to0$ uniformly as $b\to0$.

## 5. Check that the fluctuation survives

Let $F=P_p-\langle P_p\rangle_\rho$. Condition on all but one link of $p$. On that link the oscillation of $2\ell$ is at most $4\pi G$ since its diameter is $2\pi$. The normalized conditional density relative to Haar is at least $e^{-4\pi G}$. Haar variance of the half-trace is $1/4$ for every fixed choice of the other links. By the variational characterization of variance and then total variance,

$$
\|F\Psi\|^2\ge\tfrac14e^{-4\pi G},\qquad
\langle F\Psi,(H-E_0)F\Psi\rangle
=\kappa\int (1-P_p^2)\,d\rho\le\kappa.
$$

Put $C_N(t)=\langle F\Psi,e^{-t(H-E_0)}F\Psi\rangle$. Jensen's inequality for the tilted spectral integral and (7) imply, for $t\ge0$,

$$
\boxed{\displaystyle
\tfrac14e^{-4\pi G_*}\le C_N(0),\qquad
e^{-4\kappa e^{4\pi G_*}t}\le\frac{C_N(t)}{C_N(0)}
\le e^{-8\kappa t/5},\qquad G_*=\alpha U_*/2.} \tag{8}
$$

This gives both a genuine positive-time signal and a lower bound on the gap at fixed spatial spacing. It also bounds the physical [vacuum inverse](../../../quantum/readme.md) at time $\tau$ by $(1-e^{-8\tau\kappa/5})^{-1}$. See [the time limit](wilson-time-limit.md) for its interpretation in terms of actual transfer kernels.

## 6. A configuration that breaks the pointwise argument

Can the same curvature bound persist to arbitrarily large magnetic coefficient $b$? On even tori take the central configuration

$$
U_i(x)=(-1)^{\sum_{j<i} x_j}I .
$$

Periodicity holds and each plaquette is $-I$. Thus $W=-3N^3$. The vacuum is invariant under global conjugation, which fixes the configuration and has no invariant tangent vector on any link. Hence $\nabla\ell=0$ at this point. The constant trial function gives $E_0\le0$. The vacuum equation for $b\ge0$ forces

$$
\operatorname{tr}\nabla^2\ell=-E_0/\kappa+3N^3b\ge3N^3 b .
$$

The Hessian at this critical point kills the whole gauge orbit tangent, of dimension $3(N^3-1)$ because only the diagonal SU(2) stabilizes all links. The ambient dimension is $9N^3$. Thus at the indicated configuration,

$$
\lambda_{\min}(\tfrac12 g-2\nabla^2\ell)
\le \tfrac12-\frac{6N^3 b}{6N^3+3}.
$$

The everywhere-positive weighted Ricci test must fail for $b>1/2+1/(4N^3)$. This is an upper obstruction to that proof method. It gives no upper bound on the physical gap. At the special configuration every invariant scalar has zero gradient by the same conjugation argument. The difference between control of all tangents and control of accessible physical gradients matters.

## 7. A weaker curvature target selected by the field

Retain the complete integrated identity for the evolved direction $u_t$ from [Vacuum geometry, equation (2)](vacuum-geometry.md). If $\Gamma_v$ is the energy threshold of its original centered source $v$, then

$$
\boxed{\displaystyle
\Gamma_v=\kappa\lim_{t\to\infty}
\frac{\int\big[\|\nabla^2u_t\|^2+
(\tfrac12g-2\nabla^2\ell)(\nabla u_t,\nabla u_t)\big]\,d\rho}
{\int|\nabla u_t|^2\,d\rho}.} \tag{9}
$$

Indeed the quotient times $\kappa$ equals
$\langle y_t,(H-E_0)^2 y_t\rangle/\langle y_t,(H-E_0)y_t\rangle$.
This is the tilted mean with an additional factor of energy in its positive spectral measure. It converges to the same edge. The formula includes both the vacuum curvature and the bending of the disturbance itself.

For a continuum application one would first need convergent energy moments at each positive physical time for a properly normalized stress source. Only then take the large-time limit, or prove suitable uniform estimates. The [total-stress argument](prior-art.md) is a further input to pass from that source to the full continuum gap. A useful next bound would control the negative part of the vacuum curvature against the positive Hessian cost for those particular disturbances. The central example shows why bounding the pointwise worst case everywhere loses information.
