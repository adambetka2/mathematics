# What the vacuum contributes

[Overview](../response.md) · [Prediction](quantum.md) · [Numerical test](controls.md) · [Four dimensions](four-dimensions.md)

## A regulated quantum problem

Use a finite spatial lattice with a compact connected Lie group $G$. Give $G^{\mathcal E}$ the product bi-invariant metric, write $dx$ for normalized Haar measure and take $\Delta=\operatorname{div}\nabla$. In the [Hamiltonian formulation](https://journals.aps.org/prd/abstract/10.1103/PhysRevD.11.395) consider

$$
H=-\kappa\Delta+V-E_0,\qquad H\psi=0,\qquad
\ell=\log\psi,\qquad d\rho=\psi^2 dx .
$$

Assume $\kappa>0$, a smooth real gauge-invariant potential and a smooth strictly positive normalized invariant ground state. The physical states here are the gauge singlets. Dividing the vacuum equation by $\psi$ and then subtracting it from the equation for $f\psi$ gives

$$
-\kappa(\Delta\ell+|\nabla\ell|^2)+V=E_0,\qquad
\psi^{-1}H(f\psi)=-\kappa\mathcal L f,\qquad
\mathcal L f=\Delta f+2\langle\nabla\ell,\nabla f\rangle .
$$

A left-invariant vector field $X$ generates isometries, so it commutes with the Laplacian and differentiates the squared gradient by $2\langle\nabla\ell,\nabla X\ell\rangle$. Therefore $\kappa\mathcal L(X\ell)=XV$. This is an equation for the response of the vacuum to the potential. Solving it uniformly as the number of links grows remains a dynamical problem.

Take a smooth real invariant reading $f$ with zero mean under $\rho$. Set $c(h)=\langle f\psi,e^{-hH}f\psi\rangle$. Unless otherwise stated normalize $c(0)=1$. Integration by parts with $\mathcal L=\psi^{-2}\operatorname{div}(\psi^2\nabla)$ gives

$$
M_1=-c'(0)=\kappa\int|\nabla f|^2d\rho,\qquad
M_2=c''(0)=\|H(f\psi)\|^2=\kappa^2\int(\mathcal L f)^2d\rho.
$$

Apply the [weighted Bochner identity](https://etheses.durham.ac.uk/id/eprint/14124/1/Kamtue_thesis.pdf#page=63) to $\mathcal L|\nabla f|^2/2-\langle\nabla f,\nabla\mathcal L f\rangle$. The integral of the first term vanishes and the second integrates to $M_2/\kappa^2$. Thus

$$
\begin{aligned}
M_2&=\mathcal B+\mathcal R+\mathcal V,\\
\mathcal B&=\kappa^2\int\|\nabla^2 f\|^2\,d\rho,\\
\mathcal R&=\kappa^2\int\operatorname{Ric}(\nabla f,\nabla f)\,d\rho,\\
\mathcal V&=-2\kappa^2\int\nabla^2\ell(\nabla f,\nabla f)\,d\rho .
\end{aligned}
$$

The first term measures bending of the reading, the second curvature of the link space, the third the explicit log-vacuum Hessian. All three depend on the vacuum through $\rho$. For $SU(2)$ with $i\sigma_j/2$ orthonormal each link is a round three-sphere of radius two. Its Ricci tensor equals half the metric, giving $\mathcal R=\kappa M_1/2$. This uses the full product metric with invariant readings. Changing to an orbit-space metric changes the split. Compare the [earlier derivation](../bending/hamiltonian.md) and [geometric ground-state approaches](https://arxiv.org/abs/1809.06318).

## Exchange the two increments in both orders

Let $K_h$ be the kernel of $e^{-hH}$ on the full product before imposing the singlet restriction. The stationary three-slice law has density

$$
\psi(x)K_h(x,y)K_h(y,z)\psi(z)
$$

against $dx\,dy\,dz$. We use temporal gauge with the same residual spatial gauge transformation on all three slices. The following two middle configurations transform correctly under that action. Independently averaging the gauge on each slice would discard information used here.

Write $y=xu,\ z=xuv$. Holding the two ends fixed, exchange increments by the mutually inverse, Haar-preserving maps

$$
y_+=xy^{-1}z=xv,\qquad y_-=zy^{-1}x=xuvu^{-1}.
$$

Put $r_\pm=f(y)+f(y_\pm)-f(x)-f(z)$ and measure

$$
S_h=\mathbb E\left[\left(\frac{r_++r_-}{2}\right)^2\right],
\qquad A_h=\mathbb E\left[\left(\frac{r_+-r_-}{2}\right)^2\right].
$$

Then $S_h/(4h^2)\to\mathcal B$ and $A_h/(4h^2)\to\mathcal R$. This gives a way to isolate the third term without differentiating $\psi$,

$$
\boxed{\displaystyle
\mathcal V=\lim_{h\downarrow0}
\frac{c(0)-2c(h)+c(2h)-(S_h+A_h)/4}{h^2}.}
$$

**Proof of the two short-time limits.** For either nonnegative square, boundedness of $V$ and the heat-kernel comparison for a bounded potential squeeze its expectation between the free-increment integral times $e^{-2h\sup(V-E_0)}$ and the same integral times $e^{-2h\inf(V-E_0)}$. The free integral uses $\psi(x)\psi(xuv)\,dx\,p_h(u)\,du\,p_h(v)\,dv$ with heat generator $\kappa\Delta$. Both multipliers tend to one.

Both residuals vanish identically if either increment is the identity. Write $X_i$ for an orthonormal left-invariant frame. The mixed derivatives in $u_i,v_j$ at the identities are $-X_iX_jf$ for $r_+$ and $-X_jX_if$ for $r_-$. Indeed the extra derivative of $f(xuvu^{-1})$ in the second expression contributes $[X_i,X_j]f$. Since $\nabla_{X_i}X_j=[X_i,X_j]/2$, the symmetric derivative is minus the Hessian entry. The alternating derivative is $-[X_i,X_j]f/2$. The sum of its squares is $\operatorname{Ric}(\nabla f,\nabla f)$ by bi-invariance.

For either half-sum or half-difference $r$, apply $e^{\kappa h(\Delta_u+\Delta_v)}$ to $\psi(xuv)r^2$ at the identities. All pure terms through second order vanish. The product rule leaves

$$
\Delta_u\Delta_v(\psi(xuv)r^2)\big|_{e,e}
=4\psi(x)\sum_{ij}|X_i^u X_j^v r|_{e,e}^2 .
$$

The mixed Taylor coefficient is $\kappa^2h^2$. Smoothness and compactness make the remainder uniform in $x$ at this fixed regulator. Integration against $\psi(x)\,dx$ and the squeeze give both limits. No uniformity in lattice size is assumed.

For constant $V$ the subtraction already vanishes at every $h$. Under free central increments the four neighboring pairings of $x,y,y_+,z$ equal $c(h)$ and both opposite pairings equal $c(2h)$. Expand $\mathbb E r_+^2/4$ and reverse time to get the same expression for $r_-$. This checks the factors of four.

## The vacuum term takes both signs

This part extends to any compact connected boundaryless Riemannian configuration manifold with isometric gauge action. Suppose $\psi$ is smooth, positive, invariant and nonconstant. Set

$$
g=|\nabla\ell|^2,\qquad q=\nabla^2\ell(\nabla\ell,\nabla\ell).
$$

For $s=1$ or $-1$ maximize $g e^{-s\ell}$. Its maximum is positive. Differentiating there along $\nabla\ell$ gives $2q=sg^2$. Consequently $q$ achieves each sign. To obtain genuine invariant readings with signed integrals, set $\eta=(\max(0,sq))^4$ and use

$$
f_c=\eta\cos(k\ell),\qquad f_s=\eta\sin(k\ell).
$$

The sum of their quadratic integrals for the tensor $s\nabla^2\ell$ is

$$
\int s\nabla^2\ell(\nabla\eta,\nabla\eta)\,d\rho
+k^2\int\eta^2 s q\,d\rho .
$$

The second coefficient is strictly positive by full support. For large $k$ at least one reading has positive signed integral. Centering and normalizing preserve its sign. The cutoff is $C^3$ and can be approximated in $C^1$ by smooth scalar cutoffs, preserving a strict inequality and gauge invariance. Choosing both values of $s$ proves the claim about $\mathcal V$. These readings may oscillate rapidly. The argument does not say which sign occurs in a low-energy mode.

[Lean checks the extremum and integral arguments](../../../ym/lean/ym_mass_gap/response/signs.lean) with the two path derivatives and continuous tensor entries as inputs. [The exchange module](../../../ym/lean/ym_mass_gap/response/vacuum.lean) checks the group identities, scalar derivative algebra, free cancellation and limiting subtraction. The geometric identifications, weighted Bochner formula and compact heat expansion above are paper arguments.
