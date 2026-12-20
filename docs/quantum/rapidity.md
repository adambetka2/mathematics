# Measuring vacuum rigidity with spacelike displacements

[Time blocks](refinement.md) · [Local spatial averages](spatial-average.md) · [Transverse stress test](../ym/bending/radius.md) · [Lean](../../quantum/lean/gromov/quantum/rapidity.lean) · [Checks](../../quantum/experiments/rapidity.py)

**Continuum theorem conditional on the representation.** In a positive-energy relativistic theory, the quadratic loss in a Euclidean time block equals the average squared change under a family of spacelike translations of one fixed invariant length. We also obtain a test on **one ensemble of preparations**, at displacements of order the square root of the propagation time. It covers arbitrary spin and arbitrarily small spectral weights. The test does not require that a particular scalar operator couple to every low state.

This is a way to ask for a uniform local response. The dynamical bound for Yang–Mills remains open. In particular boosts are assumptions about a reconstructed continuum theory. A finite Euclidean lattice has no such boost symmetry.

## 1. An exact identity at one time block

Let $H,P$ generate time and one spatial translation in the vacuum Hilbert space, with joint support $E\ge |p|$. Use units with light speed one. Define
$$
 E_u=E\cosh u+p\sinh u,\qquad P_u=p\cosh u+E\sinh u,
 \qquad w(u)=\frac{1}{\pi\cosh u}.
$$
We use the same subscript on operators for the corresponding joint functions of $H,P$. The displacement with generator $P_u$ and parameter $h>0$ has spatial length $h\cosh u$ and signed time component $h\sinh u$. Its invariant spacelike length is $h$.

For **every** Hilbert vector $x$,
$$
 \boxed{\quad \langle x,(I-e^{-hH})x\rangle
   =\tfrac12\int_{\mathbb R} w(u)
       \|(e^{ihP_u}-I)x\|^2\,du .\quad} \tag{1}
$$
This part only uses the forward spectrum. Under a unitary boost representation, $P_u=B_u^*P B_u$ in our convention. One can equivalently translate each boosted state $B_u x$ in space at equal time.

**Proof.** The weight $w$ is a probability density. At a fixed $(E,p)$ with $E>|p|$, write $E=M\cosh a$, $p=M\sinh a$, $M=\sqrt{E^2-p^2}$. Then $P_u=M\sinh(u+a)$. At $y=M\sinh v$ the density of $P_u$ is $1/[\pi M\cosh v\cosh(v-a)]$. Average this density at $y$ and $-y$. With $c=\cosh v$, $d=\sinh v$ the result is
$$
 \frac{1}{2\pi c}\left(\frac1{Ec-pd}+\frac1{Ec+pd}\right)
   =\frac{E}{\pi(E^2+y^2)} .
$$
This rational identity is `density` in Lean. On $p=\pm E\ne0$, $P_u$ equals $E e^u$ or $-E e^{-u}$, giving the same symmetrization by change of variables. At the origin it is identically zero. The cosine integral against the Cauchy density is $e^{-hE}$, obtained by closing the $e^{ihy}$ integral above the real axis at the pole $iE$. The joint spectral theorem now gives (1).

In the language of the [vacuum calculation](vacuum-jet.md), the linear map $A_h x(u)=(e^{ihP_u}-I)x/\sqrt2$ into the weighted space of responses satisfies $A_h^*A_h=I-e^{-hH}$. On a unit tangent to the vacuum ray, half the averaged squared displacement is the coefficient of quadratic loss. For a state tangent orthogonal to the vacuum the displacement vanishes at the vacuum itself, while the tangent can move. A positive gap means the tangent response has a positive lower bound over **all** unit tangents. The [repair equivalence](../../quantum/lean/gromov/quantum/transfer.lean) then gives a bounded reduced inverse.

At a fixed $h$ the omitted right side of (1) beyond $|u|\le U$ is at most $8e^{-U}\|x\|^2/\pi$. Thus a positive lower bound on the full response is equivalent to some positive lower bound on a finite rapidity interval. For a bounded local preparation, the two translated insertions then stay in a bounded spacetime region. At $h\downarrow0$, however, a fixed finite interval contributes only $O_U(h^2)$ for $x$ in the domain of $H$. A nonzero limit after division by $h$ uses rapidities escaping to infinity. For example even a mode with $p=0$ has the Cauchy displacement law if $E>0$. This explains why replacing the integral by the single unboosted spatial derivative would lose the zero-momentum information.

## 2. A single ensemble that cannot miss a low spectral band

Now assume strongly continuous unitary boosts, a unique vacuum, and a nonzero separable centered sector. Choose normalized centered vectors $x_j$ of dense linear span in it and strictly positive weights $b_j$ summing to one. Local vectors can be used if their span is dense. Put $\rho=\sum_j b_j|x_j\rangle\langle x_j|$ and
$$
 \sigma=\int_{\mathbb R} w(u)B_u\rho B_u^*\,du .
$$
This is a trace-one preparation on the centered space. Each nonzero centered spectral projection has strictly positive weight. Indeed $\rho$ is faithful there by density, and boosts preserve the vacuum line. This preparation is auxiliary and need not be a local operator or a thermal state.

For $t>0$ define
$$
 D(t)=\operatorname{Tr}\sigma e^{-tH},\qquad
 C(t,y)=\operatorname{Tr}\sigma e^{-tH}\cos(yP).
$$
Then $1-C(t,y)/D(t)$ is half the mean squared change under a spatial translation by $y$ on the ensemble after propagation by $t/2$ and **one common normalization**. Normalizing each component separately would change the test.

For $R=\sqrt{t^2+y^2}$ there is a two-sided comparison
$$
 \boxed{\quad \frac tR D(R)\le C(t,y)\le\frac Rt D(R).\quad} \tag{2}
$$

To see it, work at one spectral point for $\rho$. Set $\theta=\arctan(y/t)$, so $|\theta|<\pi/2$. The integrand for the complex displacement has exponential
$$
 \exp(-tE_u+iyP_u)=\exp(-R E_{u-i\theta}).
$$
Move the line of integration in $v=u-i\theta$ to the real axis. The weight $w(v+i\theta)$ has no pole in the strip traversed. The vertical ends vanish since the weight decays exponentially and $\operatorname{Re}E_{v+is}=E_v\cos s\ge0$ for real $v$. This works on a light ray as well. After taking the real part the new weight divided by the original is
$$
 \frac{\cos\theta}{\cos^2\theta+\tanh^2 v\sin^2\theta}
 \ \in\ [\cos\theta,1/\cos\theta].
$$
Apply positivity and integrate over the joint spectral measure of $\rho$. The kernel bounds are [formalized](../../quantum/lean/gromov/quantum/rapidity.lean). This proof shifts a scalar integral. It assumes no analytic continuation of the vector $B_u x_j$.

## 3. A square-root displacement gives the bottom of the full spectrum

Fix one physical length $h>0$. Set $D_n=D(nh)$ and $C_n=C(nh,h\sqrt{2n+1})$, so that $R=(n+1)h$. Write $m=\inf\operatorname{spec}(H|_{\Omega^\perp})$, allowing $m=0$. Then
$$
 \boxed{\qquad \lim_{n\to\infty}\left(1-\frac{C_n}{D_n}\right)=1-e^{-hm}.\qquad} \tag{3}
$$
In particular, for any $0<\delta<1$,
$$
 D_n-C_n\ge\delta D_n\ \text{at arbitrarily large integers }n
 \quad\Longrightarrow\quad m\ge-\log(1-\delta)/h .
$$
A positive gap conversely gives this response eventually for every $\delta<1-e^{-hm}$. There is no prescribed spacing between the successful observations.

Indeed (2) puts $C_n/D_n$ between $n/(n+1)$ and $(n+1)/n$ times $D_{n+1}/D_n$. The latter ratio increases by log convexity of positive moments and is at most $e^{-hm}$. If its limit were $q<e^{-hm}$ then $D_j\le q^j D_0$. Choose $q<r<e^{-hm}$. The projection onto $e^{-hH}\ge r$ in the centered sector has weight $b>0$. This gives $b r^j\le D_j$ for every $j$, a contradiction. [`Comparison.band`](../../quantum/lean/gromov/quantum/rapidity.lean) proves the subsequence conclusion directly for any such $b$, however small. The [expanded audit](../../quantum/lean/gromov/quantum/rapidity/statement_audit.lean) spells out the hypotheses.

The factor $\sqrt{2n+1}$ serves a specific purpose. It increases the radial Euclidean separation from $nh$ to $(n+1)h$ **exactly**. For a spatial displacement fixed as $n$ grows, that increase would tend to zero. The earlier [transverse test](../ym/bending/radius.md) exploits the covariance of a particular stress component. Here the boost average supplies a comparable radial estimate for general Hilbert vectors. The price is the need to control a faithful ensemble. A measurement on one fixed noncyclic channel would give only that channel's threshold.

## 4. What a cutoff proof would need

At fixed $n$, truncating the preparation to $j\le J$ and $|u|\le U$ changes either unnormalized reading by at most
$$
 \sum_{j>J}b_j+4e^{-U}/\pi .
$$
On a compact interval strong continuity gives a finite quadrature at any prescribed absolute accuracy. The readings are bounded operators, so replacing any normalized preparation vector by another at distance $\eta$ changes a component by at most $2\eta$. In a supplied continuum theory with a dense local OS domain one can therefore approximate the finite lists in physical norm. To compare a ratio, the total error must be small **relative to $D_n$**. Fixed absolute accuracy is insufficient. None of these approximations supplies a lattice boost operation, a rate for reconstructing the vectors, or a lower bound for the spatial response. A sufficient lattice input would bound the response on these increasing lists at arbitrarily late fixed physical times, passing to the cutoff limit for each time before sending it to infinity.

The [numerical check](../../quantum/experiments/rapidity.py) integrates the original and shifted formulas independently. Adding a lightlike spectral weight of $10^{-30}$ to the example changes the normalized response at $n=8$ by less than $10^{-12}$. At $n=512$ it drops from $0.63176$ to $0.00389$. These are spectral illustrations. The Yang–Mills estimate on this response remains open.

Run `./verify.sh rapidity` and `uv run python -B quantum/experiments/rapidity.py` from `math`. The Lean scope is the rational density, scalar kernel and passage from positive moments to exclusion of spectral bands. The changes of variables, contour argument, spectral representation and cutoff discussion are on paper.
