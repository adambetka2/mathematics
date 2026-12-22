# The exceptional rank-one correction to the thermal shape

[Main thermal result](shift_thermal.md) · [Gauge charts](shift_torus.md) · [Determinants](shift_twisted.md) · [Matrix integral](shift_zero.md) · [Exact calculation](../../../ym/experiments/shifted_toron_sign.py)

This covers $SU(2)$ and $SO(3)$ in any fixed faithful unitary realization. Use $\beta\to\infty$, $L\to\infty$, $L^4\log\beta=o(\beta)$ and $s/L\to\theta\in[-1/2,1/2]$. For $q=(x,t)\in[-\pi,\pi]^3\times[-\pi,\pi]$ put
$$
   R_\theta(q)=
       \exp\{2(\mathcal B_\theta(0)-
                   \mathcal B_\theta(x,t-\theta x_1))\},\qquad q\ne0,
$$
where $\mathcal B_\theta$ is the [scalar finite part](shift_twisted.md#1-scalar-determinant-and-the-shape-factor). In $\mathcal B_\theta(0)$ the zero eigenvalue is **omitted**. In the second term the twist is nonzero and no eigenvalue is omitted.

The result is
$$
 \boxed{\quad
   \log\frac{Z_{L,0}}{Z_{L,s}}
        =3\Xi_{L,s}-\frac{\mathcal I(\theta)+o(1)}{\log\beta},
 \qquad
   \mathcal I(\theta)=\frac{2}{\pi^2}
                   \int_{[-\pi,\pi]^4}(R_\theta-R_0)\,d^4q.
 \quad}                                                       \tag{1}
$$
In particular $\mathcal I(\theta)>0$ for $\theta\ne0$. Section 3 proves the sign using a finite integer calculation. The separate integrals in (1) diverge. The shear in the time argument of the second determinant is essential to matching the two singularities.

## 1. The regular flat density

Write $c$ for the bracket constant of the three-dimensional Lie algebra in an orthonormal basis. The length of a maximal torus is $v_T=4\pi/c$ in the simply connected case and $2\pi/c$ in its quotient. The ratio $v_G/v_T$ is $4\pi/c^2$, by the round three-sphere of radius $2/c$ and the degree-two quotient. Let $B_\vartheta u=(u_1,u_2,u_3,u_4-\vartheta u_1)$, $\vartheta=s/L$. Use $a_\beta,D_{L,s},C_0$ of [the main calculation](shift_thermal.md#2-assembly-from-the-gauge-charts) and normalize the whole integral by dividing by
$$
                   a_\beta^V D_{L,s}^{-3}\beta^{3/2} .
$$
Only commuting tuples with a common axis or with zero-dimensional centralizer need consideration. Indeed in $SO(3)$ the centralizer of a rotation other than identity or a half turn is its circle. If all nontrivial rotations are half turns, distinct commuting axes must be perpendicular, giving only the finite exceptional tuples up to conjugation. In $SU(2)$ any noncentral element has circle centralizer. The exceptional $k=0$ charts disappear in this normalization by [the chart estimates](shift_zero.md#2-consequences-for-lattice-chart-integrals).

First restrict to a compact part of the common-axis tuples away from the central tuples and the finite Weyl fixed points. In a chart centered on such a tuple, the Lie algebra $\mathfrak k$ is one-dimensional and the increments $A$ commute exactly. The change of the four holonomies in torus length coordinates is $B_\vartheta A$. For the two nontrivial adjoint colors the phase increments are $\pm c B_\vartheta A$. The trivial color is unchanged. The harmonic exponential Jacobian in the one-dimensional centralizer is one. Hence [(7) in the determinant calculation](shift_twisted.md#proof-of-3) replaces the two nontrivial determinants by those at the **actual displaced** phases $\pm\alpha$. The resulting normalized density, up to $1+O_H(V/\beta)$, is
$$
      \frac{1}{v_T(2\pi)^{3/2}}
           \left(\frac{\det'\Delta_{L,s,0}}
                       {L^2\det\Delta_{L,s,\alpha}}\right)^2 d^4A.
                                                               \tag{2}
$$
For example this follows directly from the product of the three determinants of the modes in the chart integral. The neutral contribution is $(\det'\Delta_{L,s,0})^{-1}$ and the conjugate determinants coincide by momentum reversal.

The determinant of $B_\vartheta$ is one. Passing from the torus of holonomies to the four adjoint phases has degree $|Z(G)|^4$ and differential volume factor $c^4$. Divide by two for the Weyl reflection when integrating an invariant test on the full torus. Thus the prefactor in front of $R_\theta(q)\,d^4q$ is
$$
           C_T=\frac{|Z(G)|^4}{2c^4 v_T(2\pi)^{3/2}},
           \qquad \frac{C_T}{C_0}=\frac2{\pi^2}.              \tag{3}
$$
The ratio uses the coefficient $I_*=8\pi^6 c^{-6}$ of the divergent matrix integral. As a check the leading logarithm from $C_T|q|^{-4}$ down to radial scale $\beta^{-1/4}$ is $C_0\log\beta$.

### Using the density on the moduli space

For precision one may localize with bounded continuous functions of the following actual gauge-invariant measurements. For the four periods and their pair sums take the holonomy of a fixed coordinate path realizing each period or sum, averaged in normalized character over **all** starting points. Use the character giving $\cos u_i$ for angular coordinates on the maximal torus, namely half trace for $SU(2)$ and $(\operatorname{Tr}-1)/2$ for the real rotation in $SO(3)$. On flat tuples the four cosines and the six cosines of sums separate the angles up to simultaneous sign. They give the pairwise products of the sines. The nontoral commuting cases in $SO(3)$ are distinguished as well, since two distinct perpendicular half turns multiply to a half turn. These arguments identify the flat conjugacy space with a compact subset of a fixed Euclidean space.

A perturbation $u$ in the slice changes each of these readings by at most $CL V^{-1/2}\|u\|_2\le C_H\|d_1u\|_2$. This follows by telescoping the products and averaging the translates at each step. For constant $A/L$ the readings are continuous functions of $A$ and $\vartheta$ alone, using the ordered straight coordinate segments. Moreover the proof of [the finite cover](shift_torus.md#2-a-finite-cover-with-uniform-size-in-the-action) shows that as $S\to0$, uniformly in the size, frames can be chosen arbitrarily close in the preliminary $\ell^4$ and curl norms to a commuting tuple. The readings are then close to its flat readings by the same telescoping bound. Thus a test supported sufficiently close to one regular flat tuple and restricted to sufficiently small $S$ can be integrated in its chart. Indeed the four nearly constant transitions of the cover proof must then be close to that tuple up to one conjugation, which can be absorbed in the choice of frame.

Use a finite partition of unity on the measured flat set and a neighborhood, with supports chosen as above. Elsewhere the exterior estimate in [the gauge proof](shift_torus.md#4-exterior-of-all-charts) is negligible, also after replacing its fixed action threshold by any smaller positive constant since $V=o(\beta)$. Inside the charts $\|d_1u\|_2$ tends to zero in the normal integral. Any fixed positive tail has relative bound $e^{C_H V-c_H\beta}$ with $c_H$ depending on the tail, by strict convexity. This justifies using the continuous tests at $u=0$ in (2). Around a noncentral Weyl fixed point, the centralizer has the same one-dimensional Lie algebra and only the component count changes. The rank-one density is bounded there. An arbitrarily small fixed neighborhood is bounded by the chart with arbitrarily small harmonic radius, with the same determinant bound. These finite exceptional points therefore cost zero in the limit. This proves integration of (2) against continuous tests away from the center with no double counting of chart overlaps.

## 2. Matching the two central singularities

At fixed $\vartheta$ use $q=(\alpha_{\rm sp},\alpha_4+\vartheta\alpha_1)$ in the phase integral, reducing each component to $[-\pi,\pi)$ after choosing the spatial representatives. Translation of the time circle preserves volume. For small fixed $\rho$ take an even radial cutoff equal to one for $|q|\le\rho$ and zero for $|q|\ge2\rho$. On flat readings this is continuous including at the central tuples. Extend continuously with the shear parameter to the measurement space, keeping the values in $[0,1]$, identically one in a neighborhood of the central readings and supported inside the central charts for small action. This can be done by extension on disjoint closed neighborhoods and a further cutoff. Use its complement for the regular integral just evaluated.

In the central charts the four-link constant coordinates are the same in both shapes. For **commuting** $A$ in such a chart the angular cutoff is a function of $c|A|$ independent of shear, by the choice of $q$. On an annulus bounded away from $A=0$ the measures with density $\beta^3 e^{-\beta Q(A)/2}$ have bounded mass by the shell estimate and concentrate on commuting tuples. Replacing the cutoff by the same function of $c|A|$ thus costs $o_\rho(1)$ in normalized integrals on each fixed annulus, by (5) of the matrix calculation and by the normal concentration just proved. In a sufficiently small fixed ball about zero both functions are one, apart from an exponentially small normal tail, so there is no logarithmic amplification of the error. The $O(V/\beta)$ normal integration error times $\log\beta$ tends to zero by the assumed range.

The classical actions at the same constant $A$ are identical. In the normalized central integrals the only remaining difference is through $\Gamma_H$. Use [(4) of the determinant estimate](shift_twisted.md#2-turning-on-the-constants) and the absence of the linear term in these charts. On $|A|\le2\rho/c$ the change from replacing the determinant factor by one has normalized integral $O(\rho^2)+o(1)$ for either shear. Indeed the $|A|^2$ term sums over dyadic shells up to this radius as a geometric series. The term $|A|^3 Q(A)^{1/4}(1+\log L)$ has the extra bounded factor $O(\beta^{-1/4}(1+\log L))$ after charging part of the exponential. This proves cancellation of the central contribution to the difference as $\rho\downarrow0$.

Finally $R_\theta(q)=|q|^{-4}(1+O(|q|^2))$ uniformly at the matched origin. For instance separate the $n=0$ spatial term of the temporal product. Its logarithm is $\log(2(\cosh|x|-\cos t))-|x|$. In the first sum of $\mathcal B$ the change from zero is $|x|+O(|x|^2)$. This follows by periodizing a smooth cutoff times $|x|$, whose nonzero Fourier coefficients differ from $-1/(\pi^2|\ell|^4)$ by a rapidly decreasing sequence, by the radial calculation used in the determinant proof. All other terms are smooth and paired under $(x,t)\mapsto(-x,-t)$. The limiting difference is therefore absolutely integrable. The difference of the two normalized partition functions (shifted minus unshifted) tends to $C_T\int(R_\theta-R_0)$. Their leading size is $C_0\log\beta$. Taking the logarithm gives (1).

## 3. Proving the sign

There is a useful sufficient inequality which avoids numerical quadrature of the singular integral. All sums below have exponential tails. Write
$$
     r=|x|,\quad q_n(x)=e^{-|2\pi n+x|},\quad
     K(x)=4\sum_{n\in\mathbb Z^3\setminus\{0\}}
                     \frac{q_n(x)}{(1-q_n(x))^2}.
$$
At $x\ne0$ take the probability in $t$ with density proportional to $R_0(x,t)$. Put $m_j(x)=\mathbb E_x\cos jt$, $m=m_1$. This density is increasing as a function of $C=\cos t$. Hence $m\ge0$ and $|m_j|\le m$ for all $j\ge1$ by integration by parts on $[0,\pi]$ with $|\sin jt|\le j\sin t$.

**Time estimate.** The density is proportional to
$(\cosh r-C)^{-2}\exp H_x(C)$,
where $0\le H'_x\le K(x)$ by differentiating the factors with $n\ne0$. Let $b=1/\cosh r$. Integrating the derivative of $\sin t/(\cosh r-\cos t)$ against the second factor proves
$$
      m=b+\mathbb E_x(1-C^2)(1-b C) H'_x(C).
$$
Since $\mathbb E_x C(1-C^2)=(m-m_3)/4\ge0$, the second term is bounded by $K\mathbb E_x(1-C^2)$. Also $m_2\ge0$, for instance by expanding each time factor $(1-qe^{it})^{-2}(1-qe^{-it})^{-2}$ in its absolutely convergent series with nonnegative Fourier coefficients. Thus
$$
        m\le \min\left(b+K/2,\ 1-\frac{1-b}{1+2K}\right).      \tag{4}
$$
The second bound uses $1-C^2\le2(1-C)$.

**Spatial estimate.** By $e^v-1\ge v$ a lower bound for the integrand in (1) is $R_0\log(R_\theta/R_0)$. At fixed $x$, the average of this log ratio in the probability just defined is
$$
   4\sum_{n_1\ne0,\ j\ge1}
      \frac{1-\cos(2\pi jn_1\theta)}{j}
       \big(q_n(0)^j-m_j(x)\,q_n(x)^j\big).                    \tag{5}
$$
This is the Fourier series of the nonzero spatial factors, with sine terms integrating to zero. No singular zero factor was expanded. The sum after pairing opposite $n$ and averaging is $O(|x|^2)$ at zero, using $m\ge b$ and $1-m_j\le j^2(1-m)$. The sign argument also works by first omitting a small spatial ball.

Set
$$
       g_{a,j}=\sum_{v\in\mathbb Z^2}e^{-2\pi j\sqrt{a^2+|v|^2}}
       \quad(a,j\ge1).
$$
The average over $n_1=\pm a$ of the transverse sum of $q_n(x)^j$ is at most $g_{a,j}\cosh(j x_1)$. Indeed at fixed first coordinate, the periodized transverse sum is maximized at zero. This follows by the positive Gaussian mixture
$$
 e^{-j\sqrt w}=\frac{j}{2\sqrt\pi}\int_0^\infty
        z^{-3/2}\exp(-j^2/(4z)-z w)\,dz
$$
and Fourier expansion of the periodized Gaussian. At zero transverse offset bound each of the two vector lengths below by the tangent of the norm at its unshifted vector. Averaging the two exponentials then costs at most $\cosh(j x_1)$ times the unshifted summand.

The marginal of $R_0$ in $x$ and $m_j(x)$ are invariant under spatial coordinate permutations and sign changes. Thus average (5) over spatial permutations. Divide by $8$. The result is bounded below by
$$
 \sum_{a,j\ge1}\frac{1-\cos(2\pi ja\theta)}{j}g_{a,j}
         \left(1-m-\frac m3\sum_i(\cosh(jx_i)-1)\right).
$$
Keep only $(a,j)=(1,1)$ for the nonnegative $1-m$ term. Use $1-\cos(2\pi ja\theta)\le (ja)^2(1-\cos(2\pi\theta))$ for the subtracted terms. We get
$$
    (1-\cos(2\pi\theta))g_{1,1}
          \left[1-m\left(1+\tfrac13\sum_i H(x_i)\right)\right],
 \qquad
 H(y)=g_{1,1}^{-1}\sum_{a,j\ge1}a^2 j g_{a,j}(\cosh(jy)-1).
                                                               \tag{6}
$$
The following two numerical inequalities are verified below on their full domains,
$$
  H(y)\le\tfrac{11}{10}(\cosh y-1),\qquad
  m(x)\left(1+\tfrac{11}{30}\sum_i(\cosh x_i-1)\right)<1
       \quad(0<|x|,\ |x_i|,|y|\le\pi).                        \tag{7}
$$
This proves strict positivity in (1) and even a lower bound $c_1(1-\cos(2\pi\theta))$ for some $c_1>0$. There is no sign claim at individual holonomies.

## 4. Integer certificate for (7)

The [script](../../../ym/experiments/shifted_toron_sign.py) checks strict rational inequalities. It uses no floating-point functions. Run with assertions enabled.

* $(\cosh(jy)-1)/(\cosh y-1)$ increases with $|y|$ by the finite geometric series for $\sinh(jy/2)/\sinh(y/2)$. It suffices to check $H(\pi)$. Write $A(q)=q/(1-q)^2$. For length $r=\sqrt{a^2+|v|^2}$ the sum over $j$, before multiplying by $a^2$, is
$$
      \tfrac12\big(A(e^{-(2r-1)\pi})+A(e^{-(2r+1)\pi})\big)
                          -A(e^{-2r\pi}).
$$
  The denominator $g_{1,1}$ uses just the lower estimate from the cube of max radius three. The omitted numerator at max radius $l\ge4$ costs at most $13 l^4 A(e^{-(2l-1)\pi})$. Indeed there are at most $(24l^2+2)/2$ terms with positive first coordinate. These bounds decrease by a ratio at most $(5/4)^4 e^{-2\pi}<1/200$.
* For $K(x)$ use the cube of max radius two. The rest costs at most $1/6000$ since the $l$th shell bound for $l\ge3$ is $4(24l^2+2) A(e^{-(2l-1)\pi})$ with ratio at most $(4/3)^2 e^{-2\pi}$. On each box use the minimum distance to $-2\pi n$ in each coordinate for the included terms. Bound $b$ using the minimum radius, and the sum of hyperbolic cosines by its value at the upper corner in the positive octant. Both bounds in (4) increase with these respective upper estimates of $b,K$.
* Boxes lying in $r\le1$ with $K\le1/5$ can include the origin. There $1-b\ge r^2/(2+r^2)\ge r^2/3$, so $1-m\ge5r^2/21$. The added cost in (7) is at most $11r^2/50$, by $\cosh y-1\le 3y^2/5$ on this interval. This last elementary bound follows by summing the even series at one, with ratio at most $1/30$ after the fourth-power term. All other boxes require a strict upper bound below one using (4) directly. Unverified boxes are bisected on all axes. Permuting coordinates preserves the full test. The [certificate output](../../../ym/data/shifted-toron-sign.txt) ends with no boxes left at side $\pi/64$.
* The elementary arithmetic brackets $\pi$ by Machin's identity with alternating sums. Distances use integer square roots rounded out. For $0\le y<2^{24}$ the bounds for $e^{-y}$ are $(1-y/2^{24})^{2^{24}}$ and $(1+y/2^{24})^{-2^{24}}$, with directed integer rounding in each squaring. For the upper bound on $\cosh y-1$ use $(1-q)^2/(2q)$ at a lower bound on $q=e^{-y}$. An upper bound on $b$ uses $2q/(1+q^2)$ at an upper bound on the same $q$. All inequalities are rounded in the unfavorable direction.

This is a finite rational check within a paper proof. It does not by itself certify the passage from the Wilson integral or imply exponential decay at a fixed physical scale.

