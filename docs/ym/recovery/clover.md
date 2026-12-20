# What the sideways test gives on actual bare Wilson fields

[Overview](../recovery.md) · [Uniform comparison](comparison.md) · [Continuum width formula](width.md)

We can calculate the test in a growing microscopic range for the four-dimensional $SU(2)$ Wilson measure. It fails to give a fixed contraction in that range. This provides a baseline for deciding which scales to investigate.

## 1. Statement

Use the thermodynamic limits of periodic even tori at each fixed $\beta$ as in [Packets](packets.md). For $\mu\ne\nu$ let $U_{a\mu,b\nu}(z)$ be the based plaquette with ordered first two signed steps $a e_\mu,b e_\nu$. Use the clover average and the quadratic, traceless stress observable
$$
\begin{aligned}
F_{\mu\nu}(z)&=\frac{\sqrt\beta}{4}
 \sum_{a,b=\pm1}ab\,\operatorname{Im} U_{a\mu,b\nu}(z),\qquad F_{\mu\mu}=0,\\
S_{\mu\nu}(z)&=\sum_\rho F_{\mu\rho}(z)\cdot F_{\nu\rho}(z)
-\tfrac14\delta_{\mu\nu}\sum_{\rho,\sigma}|F_{\rho\sigma}(z)|^2 .
\end{aligned}
$$
The dot is the Euclidean scalar product of imaginary quaternions. Every face in a clover transforms at its common base. Let $\delta_\alpha$ be the centered lattice difference with divisor two, $s=(-1,1,1,1)$, $z=(t,x)$, $d=|x|$, and
$$
C_\beta(t,x)=\sum_{\alpha,\mu,\nu}s_\alpha s_\mu s_\nu\,
 \mathbb E[(\delta_\alpha S_{\mu\nu})(0)(\delta_\alpha S_{\mu\nu})(z)] .
$$
These are reflection signs. The clover is important for covariance under reversals about a site. Every difference is centered by translation invariance.

Write $\epsilon_\beta=\beta^{-1/12}(\log\beta)^{1/3}$. For $|z|$ large we obtain the following estimate with uniform absolute errors,
$$
\boxed{C_\beta(t,x)=
\frac{192}{\pi^4}\frac{63t^6-191d^2t^4+77d^4t^2-5d^6}{(t^2+d^2)^8}
+O(|z|^{-12})+O(\epsilon_\beta).} \tag{1}
$$
These are **bare** lattice measurements. No matching to a renormalized continuum stress label is asserted.

## 2. Transfer from the gauge comparison

Let $G$ be the three-color projected Gaussian curl of [Comparison](comparison.md). Replace a clover by the linear average of the four adjacent positively oriented Gaussian faces. In a common tile gauge each loop in the clover is a reversal or cyclic rebasing of a standard face. A rebasing conjugates by at most two edge links. Away from the cut, the $L^4$ norm of the distance of each such link from identity is $O(L_0/\sqrt\beta)$ by (3) and (2) there. The scaled face chords have bounded moments of each fixed order. Thus each additional conjugation costs $O(L_0/\sqrt\beta)$ in $L^2$. The reversal sign is exactly canceled by the clover orientation convention.

Average over common translations of both fixed-size patterns. On translations off the seams the root-mean-square replacement error is $O(\epsilon_\beta)$ by the coupling. The seam fraction is $O(1/L_0)$ and bounded local moments suffice on it. Expand a product of four field factors by telescoping one replacement at a time. Apply Cauchy–Schwarz to the replaced factor and Hölder with sixth moments to the three remaining factors. Taking the thermodynamic limit gives an absolute $O(\epsilon_\beta)$ error uniformly in the displacement. All these observables have finite support and are bounded at each fixed coupling, so the passage to the weak limit is valid.

## 3. Long-distance Gaussian tensor

For positive coordinate indices use the usual antisymmetric extension of the Gaussian face array. The infinite-lattice Fourier multiplier of a centered clover curl against an edge potential in link-midpoint coordinates is
$$
i\cos(k_\mu/2)\cos(k_\nu/2)
  (\widehat k_\mu A_\nu-\widehat k_\nu A_\mu),\qquad
\widehat k_\mu=2\sin(k_\mu/2).
$$
This follows by averaging the four translated faces. Give the potential diagonal covariance $1/\sum\widehat k_j^2$ per component, which projects the curl as required. The resulting covariance multiplier is periodic and smooth away from zero. At zero its leading homogeneous degree-zero term uses $k$ in place of $\widehat k$ and no cosines. The remainder and its derivatives of order $l$ are $O(|k|^{2-l})$, by Taylor expansion and the quadratic lower bound on the denominator.

The leading covariance in position space is consequently
$$
K_{\mu\nu,\rho\sigma}(z)=
\frac{I_{\mu\rho}I_{\nu\sigma}-I_{\mu\sigma}I_{\nu\rho}}
{\pi^2 |z|^4},\qquad I=1-2 zz^\top/|z|^2.
$$
This follows by differentiating $1/(4\pi^2|z|^2)$ twice for the curls at opposite ends. The normalization is obtained by the unit flux of its negative gradient on a three-sphere. The error in the lattice covariance is $O(|z|^{-6})$, and applying $j$ fixed lattice differences to the error improves this to $O(|z|^{-6-j})$ for $j=1,2$. Indeed, localize the multiplier near zero. On a dyadic shell of radius $s$ the contribution is bounded by $C_Ns^{6+j}(1+s|z|)^{-N}$ by integration by parts. Sum for $N>6+j$. The torus remainder away from zero is smooth. Removing the cutoff from the leading homogeneous term in the continuum contributes rapid decay away from the origin, by the same integration by parts on shells above unit frequency.

## 4. Wick contraction

The two cross contractions for one color act on traceless symmetric tensors by conjugation with $I$, times $4/(\pi^4 |z|^8)$. To check the coefficient, remove $I$ by rotating or reflecting the second set of field indices. For an ordinary independent standard normal array on the six antisymmetric components, the off-diagonal entry $S_{12}$ then has variance two, since it is a sum of two independent products. The diagonal variance is three, from half the difference of two sums of three squared normals. The distinct diagonal covariance is $-1$ by tracelessness and symmetry. Reflections force all other unpaired cross terms to vanish. This gives four times the traceless symmetric projector. Independence multiplies the covariance by three for the three colors.

After contracting the reflection signs on the two stress indices, use the induced action of $A=R I$ on that subspace with $R=\operatorname{diag}(s)$. For $u=t^2/|z|^2$ the trace of the induced action is
$$
\frac{(\operatorname{tr} A)^2+\operatorname{tr}(A^2)}{2}-1=(4u-1)^2 .
$$
Indeed $A$ rotates by twice the angle with the time axis and fixes the orthogonal two-plane. The resulting leading reflected stress correlation is
$$
\frac{12}{\pi^4}\,\frac{(3t^2-d^2)^2}{(t^2+d^2)^6}.
$$
The two centered differences at opposite ends, with the remaining reflection sign, act to leading order by $\partial_t^2-\Delta_x$. Applying this operator gives (1). The centered-difference truncation error is $O(|z|^{-12})$ by homogeneity. Products with a covariance remainder obey the same bound after two differences by the preceding estimates and the discrete product rule. Disconnected terms disappear under differencing.

## 5. Consequences

Let $t\to\infty$ in lattice units with $t^{10}\epsilon_\beta\to0$. Then $C_\beta(t,0)\sim12096/(\pi^4 t^{10})$. In particular the following ratios are well defined for large parameters,
$$
\frac{C_\beta(t,\lfloor\sqrt t\,y\rfloor)}{C_\beta(t,0)}\to1,
\qquad
\frac{C_\beta(t,t e_1)}{C_\beta(t,0)}\to-\frac1{288}.
$$
At the smaller displacement, if $t^{11}\epsilon_\beta\to0$, then
$$
t\left(1-\frac{C_\beta(t,\lfloor\sqrt t\,y\rfloor)}{C_\beta(t,0)}\right)
\to \frac{695}{63}|y|^2 .
$$
Indeed the normalized continuum expression in $v=d^2/t^2$ is $(1-191v/63+77v^2/63-5v^3/63)/(1+v)^8$. The extra power of $t$ in the error condition is essential.

The window is small. For a spacing exponentially small in $\beta$, its entire physical extent shrinks to zero. The first limit uses a displacement measured in **lattice units**, and does not apply the physical long-time criterion. The nonzero profile at displacement proportional to $t$ instead records the massless Gaussian behavior of these microscopic correlations. [The independent computation](../../../ym/experiments/clover_check.py) evaluates the infinite-lattice Gaussian reference by the lattice Green function and Wick contraction, with no simulation of interacting links.
