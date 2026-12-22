# The shifted Wilson trace on growing weak-coupling tori

[Mass-gap target](shift_edge.md) · [Gauge and integration](shift_torus.md) · [Determinants](shift_twisted.md) · [Zero modes](shift_zero.md) · [Sharper errors and signed action](shift_heat.md) · [Exponentially large boxes](shift_exponential.md)

## 1. Direct results

Let $G$ be compact connected with simple non-Abelian Lie algebra of real dimension $d$. Use any fixed faithful unitary matrix realization with the normalized trace metric, and the Wilson factor $\exp[-\beta(1-\operatorname{Re}\operatorname{Tr}U_p/\dim)]$ on each square. Write $Z_{L,s}$ for the probability-Haar integral on the $L^4$ torus with the last slice identified after an integer spatial shift $s$. Take $|s|\le L/2$, $\theta=s/L$. Both signs of the shift give the same answer. Let $V=L^4$.

Here is a paper calculation on the full integral, with no restriction on the holonomies. Its uniform range is $\beta\ge C_G V$. In particular the asymptotics apply as $\beta\to\infty$ with $L^4=o(\beta)$. The continuum mass problem uses much larger boxes at comparable bare coupling.

Define the nonnegative free shape cost
$$
 \Xi_{L,s}=\sum_{\substack{n\in(\mathbb Z/L)^3\\ n\ne 0}}
  \log\left(1+\frac{1-\cos(2\pi n_1\theta)}
                        {\cosh(Lw_n)-1}\right),
 \quad \cosh w_n=1+\sum_{j=1}^3(1-\cos(2\pi n_j/L)).
$$
Its limit function $\Xi(\theta)$ sums over nonzero integer triples with $Lw_n$ replaced by $2\pi|n|$. Set $\iota=1$ for $d=3$ and zero otherwise. Then
$$
 \boxed{\quad \log\frac{Z_{L,0}}{Z_{L,s}}
      =d\,\Xi_{L,s}+O_G(V/\beta+\eta_d(\beta)),\qquad
       \eta_3=\frac1{\log\beta},\quad
       \eta_{d>3}=\frac1{\sqrt\beta}.\quad}                    \tag{1}
$$
In particular at a fixed nonzero limiting fraction $\theta_0$ of a period the shifted difference $2(1-Z_{L,s}/Z_{L,0})$ tends to the strictly positive $2(1-e^{-d\Xi(\theta_0)})$ as $L\to\infty$, $V/\beta\to0$. For fixed $s$ the error in (1) is only absolute.

For every simple algebra of dimension **larger than three** we also obtain a sign at the first order after the free answer. Use $m_2>0$ from [the matrix integral](shift_zero.md#1-commuting-tuples-in-a-lie-algebra) and $C_A>0$ from the adjoint Casimir. For $u=2\pi|n|$, let
$$
 \mathcal J(\theta)=\sum_{n\in\mathbb Z^3\setminus\{0\}}
       \frac{2\sinh u}{u}
          \left(\frac1{\cosh u-1}
                     -\frac1{\cosh u-\cos(2\pi n_1\theta)}\right).
$$
Then
$$
 \boxed{\quad
 \log\frac{Z_{L,0}}{Z_{L,s}}
  =d\,\Xi_{L,s}
     -\frac{C_A m_2}{8\sqrt\beta}\mathcal J(\theta)
     +O_G\left(\frac{V+(1+\log\beta)^C}{\beta}
                       +\frac1{L^2\sqrt\beta}\right) .
 \quad}                                                        \tag{2}
$$
Thus the interaction **reduces** the shape cost to this order. For $L\to\infty$, $L^8=o(\beta)$ and $\theta\to\theta_0\ne0$, its difference from the free lattice answer, times $\sqrt\beta$, tends to a strictly negative number. In particular at the *same* $L,s$, replacing $\beta$ by $\beta/2$ strictly decreases the cost on this tail. Keeping the exact free lattice term in (2) matters, since its error on replacement by the continuum shape can be larger than the correction.

For the other thermal test, take $L=2t$ and the same coupling on both cubes. Then
$$
 \boxed{\quad
    81\log Z_{L,0}-\log Z_{3L,0}
       =40 d\log\beta+80\iota\log\log\beta+C_G'
                      +O_G(V/\beta+\eta_d(\beta)+L^{-2}).
 \quad}                                                        \tag{3}
$$
Here require $\beta\ge C_G (3L)^4$. In this regime the small-pressure test fails for all sufficiently large $\beta$. The logarithm of the logarithm in (3) comes from an actual integration over the flat directions. That term cancels in (1).

For $d=3$ there is a [separate sign theorem](shift_toron_sign.md). If $L^4\log\beta=o(\beta)$, $L\to\infty$ and $s/L\to\theta_0\ne0$, then
$$
     \log\frac{Z_{L,0}}{Z_{L,s}}
          =3\Xi_{L,s}-\frac{\mathcal I(\theta_0)+o(1)}{\log\beta},
          \qquad \mathcal I(\theta_0)>0.
$$
Here the coefficient integrates regular flat connections of the torus. Thus the first correction reduces the free answer for every compact simple Lie algebra in the indicated ranges. The rank-one result is an asymptotic comparison with the free answer. The remainder as stated is too large to infer the sign of a factor-two change in $\beta$ for rank one.

## 2. Assembly from the gauge charts

Use $c_*=\int\log\lambda$ with probability measure on the Brillouin torus, $v_G$ the Riemannian volume of $G$, and set
$$
   a_\beta=v_G^{-3}(2\pi/\beta)^{3d/2}e^{-dc_*},\qquad
   D_{L,s}=\frac{\det'\Delta_{L,s,0}}{L^2 e^{c_* V}},\qquad
   C_0=\frac{|Z(G)|^4}{v_G(2\pi)^{3d/2}}
        \begin{cases} I_*,&d=3,\\ I,&d>3 .\end{cases}
$$
$\Delta_{L,s,0}$ is the scalar nearest-neighbor Laplacian with the given seam and no color twist. $I_*,I$ are the positive [quartic constants](shift_zero.md). We prove
$$
 Z_{L,s}
  =a_\beta^V C_0 \beta^{d/2}(\log\beta)^\iota D_{L,s}^{-d}
          (1+O_G(V/\beta+\eta_d(\beta))).                      \tag{4}
$$
For $d>3$ the factor in parentheses has the more precise form
$$
  1-\frac{\langle P_{2,L,s}(X)\rangle_Q}{\sqrt\beta}
      +O_G\left(\frac{V+(1+\log\beta)^C}{\beta}
                         +\frac1{L^2\sqrt\beta}\right).          \tag{5}
$$
The constants in all big-O terms are independent of $L,s,\beta$ throughout the specified ranges.

1. The [small-energy charts](shift_torus.md) are centered on commuting quadruples in $G$. No assumption that a commuting quadruple lies in a single maximal torus is made. Compactness gives a finite list independent of $L,s$. The central charts are disjoint, and the complementary high-action integral costs at most $a_\beta^V e^{-c\beta+C V}$. It is enough to sum the central integrals for a lower bound and to add the other charts and this error for an upper bound.
2. In [the chart integral](shift_torus.md#3-volume-and-normal-integration) every nonzero spatial-temporal momentum gives three transverse Gaussian directions per color and a compensating gauge Jacobian. For $k$ parallel colors, the power $L^{2k}$ in the numerator cancels exactly the size factor in [the primed determinant](shift_twisted.md#1-scalar-determinant-and-the-shape-factor). For every noncentral tuple, [the dimension count and shell bound](shift_zero.md#2-consequences-for-lattice-chart-integrals) bound this chart divided by $a_\beta^V$ by $C\beta^{d/2-1}(1+\log\beta)^C$ when $d>3$, and by $C\beta^{3/2}$ when $d=3$.
3. At a central tuple all $d$ colors are parallel. The scalar determinant factor is $D_{L,s}^{-d}$. The orbit volume supplies $1/v_G$. The power left from Gaussian directions is $(\beta/(2\pi))^{3d/2}$. The [quartic integral](shift_zero.md#3-leading-integral-and-first-correction-at-the-centers) supplies $\beta^{-d}$ times $I_*\log\beta+O(1)$ or $I$ times (5). The normal error costs $O_G(V/\beta)$ in both cases. There are exactly $|Z(G)|^4$ choices. This proves (4) and (5).
4. The logarithm of the quotient of the two scalar determinants is $\Xi_{L,s}$ by the [temporal product](shift_twisted.md#1-scalar-determinant-and-the-shape-factor). This proves (1). For (2) the quadratic terms in [the determinant expansion](shift_twisted.md#2-turning-on-the-constants) give
$$
 \langle P_{2,L,s}-P_{2,L,0}\rangle_Q
       =C_A m_2 J_{L,s}/8
       =-C_A m_2\,\mathcal J(\theta)/8+O_G(L^{-2}),
$$
by rotational invariance of $Q$ and [the reciprocal sum](shift_twisted.md#3-sign-of-the-first-shape-correction). Applying (4) to both cubes instead gives (3), since the extensive terms cancel and $\log D_{L,0}=\mathcal B_0(0)+O(L^{-2})$. Explicitly $C_G'=80(\log C_0-d\mathcal B_0(0))$.

## 3. Where the range ends

At the physical cutoff of the [seam theorem](shift_edge.md) the bare inverse coupling is of order $\log D_N$ and the side is $R_p D_N$, with the physical shift $D_N$. The physical side of a box covered by (1) is at most $O((\log D_N)^{1/4}/D_N)$ there. Thus neither the failure in (3) nor the strictly negative correction in (2) decides the physical question. In particular iterating the first correction as a recursion on boxes of arbitrary side would require an additional argument. The estimate on the total nonconstant energy in the gauge charts is a real restriction.

