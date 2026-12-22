# A constructive test in a relativistic field with a known answer

[Overview](../recovery.md) · [Width](width.md) · [Slab witnesses](slabs.md)

Consider one free real scalar field in four dimensions, with mass $m\ge0$. Use the canonical normal-ordered Euclidean stress
$$
T_{\mu\nu}^E=:\!\partial_\mu\phi\,\partial_\nu\phi
-\tfrac12\delta_{\mu\nu}((\partial\phi)^2+m^2\phi^2)\!: .
$$
Here we work at separated points. The expressions for a local insertion predicted on a distant plane are limits of regularized expressions. No ordinary finite variance of the unsmeared Euclidean stress at one point is needed.

## 1. Predict the distant tensor from one plane

The time-zero field has independent real Fourier degrees of freedom subject to the reality condition, with spatial covariance measure $d^3p/[(2\pi)^3 2E_p]$, $E_p=\sqrt{m^2+|p|^2}$. Fourier inversion of $(p_0^2+E_p^2)^{-1}$ gives covariance $e^{-s E_p}/(2E_p)$ to time $s>0$. Thus the conditional mean of a Fourier component is $e^{-sE_p}\phi_0(p)$. Conditional expectation of a Wick product is the Wick product of the predicted fields, with the subtracted covariance that of those predictions. This follows by conditioning the Wick exponential of a Gaussian and matching powers.

Write $r_p=(-E_p,ip)$, and
$$
A_{\mu\nu}(p,q)=\tfrac12
\left(r_{p,\mu}r_{q,\nu}+r_{q,\mu}r_{p,\nu}
-\delta_{\mu\nu}(r_p\cdot r_q+m^2)\right)
$$
using a bilinear dot product inside this formula. With $s=t/2$ the predicted gradient of the stress at spatial position zero has second-order Wick kernel
$$
X_{\alpha\mu\nu}(p,q)
=(r_p+r_q)_\alpha A_{\mu\nu}(p,q)e^{-s(E_p+E_q)}.
$$
For the radial smearing of [the width test](width.md), multiply by $F(E_p+E_q,p+q)$. A spatial shift produces a phase $e^{i(p+q)\cdot x}$. These identities follow by differentiating the separated conditional means and symmetrizing the two momenta. For fixed $s$ larger than the support radius the kernels are square integrable for the product covariance measures. Their squared norm times two is the variance by Wick's rule. This also justifies taking the separated point limit.

## 2. A trial function whose relative error goes to zero

For $m>0$ the dominant range is $p,q=O(t^{-1/2})$. At zero momenta the only nonzero coefficients $(r_p+r_q)_\alpha A_{\mu\nu}$ are $2m^3\delta_{ij}$ for $\alpha=0$ and spatial $i,j$. The expansion $E_p=m+|p|^2/(2m)+O(|p|^4)$ then selects a trial vector
$$
v_{0ij}=2m^3 F(2m,0)e^{-mt}\delta_{ij}
:\!\big(e^{(t/4m)\Delta}\phi_0(0)\big)^2\!: ,
\qquad v_{\rm others}=0 . \tag{1}
$$
For point insertions take $F=1$. The trial observable is the square of a heat-smoothed field, with smoothing radius proportional to $\sqrt{t/m}$, centered **after** smoothing.

We claim
$$
\frac{\|X-v\|}{\|v\|}\longrightarrow0,\qquad
\frac{\|\tau_{\sqrt t\,y}v-v\|^2}{2\|v\|^2}\longrightarrow1-e^{-m|y|^2}.
$$
For the first limit set $p=u/\sqrt t$, $q=w/\sqrt t$. Divide the kernels by $e^{-mt}$. Both tend to the same constant tensor times $\exp[-(|u|^2+|w|^2)/(4m)]$. The factors $t(E_{u/\sqrt t}-m)$ equal $|u|^2/(E_{u/\sqrt t}+m)$, bounded below for $t\ge1$ by a constant times $\min(|u|^2,|u|)$. Polynomial factors and the fixed smearing are absorbed by the resulting tails at large $t$. The product covariance divided by $t^{-3}$ has bounded densities tending to a positive constant. Dominated convergence proves the first limit and yields a nonzero limiting trial norm after this rescaling. For the second, the two squared-kernel momenta in the scaled variables are independent Gaussian vectors of covariance $m I$. Their sum has covariance $2m I$.

Consequently this trial passes the sufficient test in [Width](width.md). Its common amplitude can be fitted by orthogonal projection. It is the **shape** that explains the nonzero relative displacement. The measured threshold is $2m$, saturating the factor of two in [the Ward argument](ward.md). For $m=0$ the rescaling is instead $p=u/t$, $q=w/t$. For point insertions the total norm squared is a constant times $t^{-10}$ by homogeneity. The shift phase at $\sqrt t\,y$ tends to one, and no uniformly positive fraction is lost. A fixed radial smearing leaves the same leading limit by dominated convergence.

## 3. Recover the conditional projection by a differential operator

Here is a finite-dimensional check of the approach in [Slabs](slabs.md). Condition a nonsingular Gaussian on its boundary variables. Write $x$ for the remaining variables minus their conditional mean, $Q>0$ for the conditional precision matrix. A quadratic observable minus its conditional expectation is
$$
c^\top x+x^\top A x-\operatorname{tr}(A Q^{-1}),\qquad A=A^\top .
$$
The vector $c$ may depend on the boundary. An exact current is
$$
u=Q^{-1}(c+A x),\qquad
\mathcal D^*u=x^\top Q u-\operatorname{div}u .
$$
Direct substitution gives the residual above. For a lattice free field $Q^{-1}$ is the Dirichlet Green operator on the slab. The space in which we let the current move matters. In a single time layer, conditioning a mode with energy $E$ on its two neighbors at time distance $a$ leaves a variance fraction $\tanh(aE)$. For endpoints at fixed physical distance $b$ the fraction is $\tanh(bE)$. This follows by inverting the two by two covariance of the neighbors. Shrinking a one-layer trial with the mesh can therefore destroy a valid lower bound even for a massive field.

This gives a concrete test for an interacting calculation. Choose trial functions with a spatial radius of order $\sqrt{tb}$, include one-field and two-field gauge-invariant contributions, and let the adjoint correction extend through a slab of fixed physical thickness or larger. Estimate the relative residual separately. Equation (1) assumes the known free dispersion. Importing its mass parameter or asymptotic shape into the interacting proof without the residual estimate would assume the central issue.

## 4. Numerical cross-check

[The check script](../../../ym/experiments/wilson_recovery.py) integrates the point-insertion pair measure using Gauss–Laguerre quadrature in $t(E_p-m),t(E_q-m)$ and Gauss–Legendre in the relative angle. The common rotation average gives $\sin(|p+q|\sqrt t)/(|p+q|\sqrt t)$ for $|y|=1$. It checks the contracted expression against the component tensor and refines the quadrature. The best-fit trial uses a scalar multiple of (1). All numbers are illustrative quadratures.

| $t$ | Ratio for $m=0$ | Ratio for $m=1$ | Relative trial error for $m=1$ |
|---:|---:|---:|---:|
| 8 | 0.20934 | 0.16752 | 0.85218 |
| 32 | 0.68568 | 0.31492 | 0.31737 |
| 128 | 0.91034 | 0.35478 | 0.14465 |
| 512 | 0.97681 | 0.36469 | 0.07049 |
| 2048 | 0.99415 | 0.36717 | 0.03501 |
| Limit | 1 | $e^{-1}$ | 0 |

At $t=8$ both models would look strongly contracting. Inferring either limiting threshold from a single such observation would be unreliable.
