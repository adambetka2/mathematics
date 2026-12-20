# Sign of the action difference for the actual shifted Wilson integral

[Leading thermal result](shift-thermal.md) · [Bulk cancellation](shift-bulk.md) · [Exceptional sign](shift-toron-sign.md)

There is a signed dynamical conclusion in a growing range of sizes. Let $S$ denote the Wilson action **without** its coefficient $\beta$. Write $\mathbb E_s$ and $\mathbb E_0$ for the probabilities on the same $L^4$ torus with and without the translated last slice. As throughout these notes the group is compact connected with non-Abelian simple Lie algebra of dimension $d$. Take
$$
      L\to\infty,\qquad L^4=o(\beta),\qquad
             s/L\to\theta,\quad 0<|\theta|\le\tfrac12 .
$$
For each finite box the coupling derivative is at fixed $L,s$. Then
$$
 \boxed{\quad
   \beta(\mathbb E_s S-\mathbb E_0 S)
     =\beta\partial_\beta\log(Z_{L,0}/Z_{L,s})
     =
  \begin{cases}
     \displaystyle\frac{\mathcal I(\theta)+o(1)}{(\log\beta)^2},&d=3,\\[4pt]
     \displaystyle\frac{C_A m_2\,\mathcal J(\theta)+o(1)}{16\sqrt\beta},
                      &d>3 .
  \end{cases}
 \quad}                                                        \tag{1}
$$
All leading constants are **positive**. The corrections to the free shape in [(2) and the rank-one formula](shift-thermal.md#1-direct-results) also hold here, with errors $o(\beta^{-1/2})$ and $o(1/\log\beta)$ respectively. In particular at the same size, decreasing $\beta$ by any fixed positive amount eventually reduces the shifted cost, even for the three-dimensional algebra. This last assertion follows by integrating (1), which applies to every sequence of intermediate couplings in the stated regime.

For the pressure comparison $P=81\log Z_{L,0}-\log Z_{3L,0}$ we likewise have
$$
        \beta\partial_\beta P =
        \begin{cases}
           120+80/\log\beta+o(1/\log\beta), &d=3,\\
           40d+O_G(\beta^{-1/2}), &d>3 .
        \end{cases}                                           \tag{2}
$$
These are statements about the **integrated full action** on two geometries. No pointwise sign on the random plaquettes was used. The result is a paper proof. In particular differentiating an uncontrolled little-oh error in a free energy expansion would not prove it.

## 1. Normalization and differentiable estimates

Use the constants $a_\beta,D_{L,s},C_0$ in [the thermal calculation](shift-thermal.md#2-assembly-from-the-gauge-charts) and $c_{\rm b}$ in [the common volume term](shift-bulk.md). Put
$$
    \mathcal D=\beta\partial_\beta,\qquad
    Y_s=Z_{L,s}/(a_\beta^V e^{c_{\rm b} V/\beta}\beta^{d/2}D_{L,s}^{-d}).
$$
The only term among the removed logarithms that depends on shear is independent of $\beta$.

We may use a smooth partition on the actual configuration space when comparing derivatives in the charts. Here are details valid also beyond rank one. On $G^4$ smooth functions of quadruples invariant by simultaneous conjugation separate compact conjugacy orbits, by taking a smooth bump on disjoint invariant neighborhoods and averaging over conjugations. Use the four period holonomies based at the same vertex and then average each test over all starting vertices. On flat connections this gives the original invariant test. For a finite small chart cover choose bumps equal to one on a smaller cover of the commuting tuples and supported inside the respective larger neighborhoods. Choose only the central charts active near the central tuples. The transition and telescoping argument in [the rank-one density calculation](shift-toron-sign.md#using-the-density-on-the-moduli-space) works with the smooth bumps too. For sufficiently small fixed total action at least one of the averages exceeds $3/4$, and each exceeding $1/4$ puts the configuration in its assigned chart. Use a smooth cutoff between these levels on each average and divide by their sum where this sum is near or above one, extending with a bounded smooth normalization globally. The resulting smooth weights have sum one on the small-action set and can be integrated in their assigned charts. Errors away from this set, including any weights counted in a wrong chart there, are exponentially small even after $\mathcal D$ by the exterior estimate of [the gauge proof](shift-torus.md#4-exterior-of-all-charts), since $\mathcal D$ of the original density only inserts $-\beta S$ with $S\le C V$.

In the normal integral the derivative estimate [(9) for smooth weights](shift-bulk.md#6-noncentral-charts-and-weights-for-the-chart-cover) applies. In a sufficiently small fixed harmonic ball of a central chart the corresponding weight equals one up to errors $O_p((L/\sqrt\beta)^p)$ for any fixed $p$. Use $p\ge4$. For the rest, the original estimates on the harmonic integrals and their tails also apply with a factor $1+\beta S(A/L)$ by charging part of the exponential. This handles the derivative on the harmonic action and any normal approximation errors. For terms where $\mathcal D$ differentiates a normalization power $\beta^c$ in the remaining harmonic formulas the exponent $c$ depends only on the group. The extensive powers have already been cancelled exactly in the normal integration. All cutoff choices in this derivative calculation are independent of $\beta$.

## 2. Dimension larger than three

In a central chart the [normal comparison](shift-bulk.md) has error $\le C L^2(1+\ell |A|^2)/\beta$, $\ell=1+\log L$, after removing the common bulk term. This is also the error for one $\mathcal D$ derivative. Against the rescaled quartic law, even with the wider exponential rate, $|A|^2$ has integral $O(\beta^{-1/2})$ by the matrix moment. Thus the integrated error costs $O(L^2/\beta)=o(\beta^{-1/2})$. Outside a fixed smaller central ball the shell bound and [the other chart bounds](shift-zero.md#2-consequences-for-lattice-chart-integrals) cost $O(\beta^{-1}(1+\log\beta)^C)$ including a derivative.

This leaves [(7) of the matrix computation](shift-zero.md#3-leading-integral-and-first-correction-at-the-centers). The same error bounds apply to its first scaled derivative. One direct way to check is to differentiate before rescaling, introducing $d-\beta S(A/L)$ into the normalized harmonic integral. Replace the latter action by $Q(X)$ by the same moment estimates. For a homogeneous polynomial $P_j$ of degree $j$, the change $X\mapsto t^{-1/4}X$ gives
$$
   \langle (d-Q(X))P_j(X)\rangle_Q
                         =-\tfrac j4\langle P_j(X)\rangle_Q
$$
for $j=0,2$. Hence for $j=0,1$
$$
  \mathcal D^j\left(Y_s/C_0-1+
                  \frac{\langle P_{2,L,s}\rangle_Q}{\sqrt\beta}\right)
                        =o(\beta^{-1/2}).
$$
The subtraction of the two shears now gives (1) by [the reciprocal sum](shift-twisted.md#3-sign-of-the-first-shape-correction). The factor $1/16$ is half the coefficient $1/8$ in the logarithm.

## 3. Dimension three

The normalized finite-part calculation in [the rank-one note](shift-toron-sign.md) used the coarser normal estimate on each chart. After the common bulk subtraction we have, in the present range,
$$
  Y_s=C_0\log\beta+O(1),\qquad
  Y_s-Y_0=C_0 \mathcal I(\theta)+o(1).
                                                               \tag{3}
$$
Indeed in central charts the improved normal error, times the full logarithmic mass, is bounded by $C L^2(1+\ell)\log\beta/\beta$. In noncentral charts it is $O(L^3/\beta)$ times bounded mass. These errors tend to zero. At each fixed central cutoff radius used in matching the shears the normal concentration argument there applies since $V=o(\beta)$. Thus (3) follows with exactly the same finite part. The errors just stated, and the smooth-weight approximation with its scaled derivative, are in fact $o(1/\log\beta)$. For the latter one may even use $O(L\log\beta/\sqrt\beta)$ throughout.

We prove
$$
                  \mathcal D Y_s=C_0+o(1/\log\beta).            \tag{4}
$$
The noncentral charts with one-dimensional centralizer have identically zero harmonic action. After the powers in $Y_s$ their leading terms are independent of $\beta$. The charts with finite centralizer cost $O(\beta^{-3/2})$. Thus it remains to differentiate a central harmonic integral including a smooth weight evaluated on the constant array.

Use polar coordinates $A=r X$ with $X\in S^{11}$. Up to the constant factor of that chart the normalized integral is
$$
      \int_0^\rho \Phi_r(\beta r^4)\,\frac{dr}{r},\qquad
      \Phi_r(z)=z^3\int_{S^{11}} e^{-z Q_r(X)}
                  W_r(X)e^{-\Gamma_H(r X)}\,dS(X),\qquad
      Q_r(X)=S(r X/L)/r^4 .
$$
$W_r$ is the fixed test weight. It equals one at all sufficiently small $r$ and has bounded angular derivatives uniformly in $L,s$ by the fixed coordinate paths on constant arrays. $Q_r$ extends smoothly to $Q_0=Q$. It has the same zero manifold and the same uniform normal nondegeneracy by [(4) on the classical action](shift-zero.md#2-consequences-for-lattice-chart-integrals). All fixed angular derivatives are uniformly bounded by the exponential commutator formula. $\mathcal D$ under the integral acts by $z\partial_z$ at fixed $r$. This differentiation is justified at each finite lattice, with the integrand $O(z^3)$ near zero.

* For $r\le\beta^{-1/8}$ the difference from using $\Phi_0$ in the differentiated integral costs $O(\beta^{-1/4}(1+\log\beta))$. Indeed $|\Gamma_H(r X)|\le C(1+\log L) r^2$ and $|Q_r-Q|\le C r^2 Q$. The spherical estimate of [the matrix calculation](shift-zero.md#1-commuting-tuples-in-a-lie-algebra) bounds $z^3$ times the integrals of $(1+zQ)^2 e^{-zQ/2}$ uniformly. Integrate the extra $r^2$ against $dr/r$.
* For $r\ge\beta^{-1/8}$ we have $z\ge\sqrt\beta$. In a fixed normal tube about the commuting manifold, rescale the six normal coordinates by $\sqrt z$. The factor from $z\partial_z$ is $3-zQ_r$. Its leading Gaussian integral vanishes in dimension six, for every positive normal Hessian. The error is at most $C(1+\log\beta)z^{-1/2}$. To check the uniform bound, at the commuting manifold $\Gamma_H$ is bounded independently of $L$, and its angular derivatives on the entire ball are bounded by $C(1+\log L)$ by the ring estimates and the convergent order-five remainder in [the determinant proof](shift-twisted.md#proof-of-3). Thus variation of the amplitude at scaled normal coordinate $y$ costs at most $C(1+\log L)|y|e^{C(1+\log L)|y|/\sqrt z}/\sqrt z$. This is integrable against the wider Gaussian uniformly. The metric and exponent errors have bounded cubic Taylor remainders after the same rescaling. Outside the tube exponential decay in $z$ beats the polynomial in $L$ from the amplitude. Integrating the bound costs $O(\beta^{-1/4}(1+\log\beta))$.
* The same large-$z$ bound holds with $r=0$ in the subscript of $\Phi$. Hence we can use $\Phi_0$ throughout the differentiated integral. The change $z=\beta r^4$ gives $\tfrac14(\Phi_0(\beta\rho^4)-\Phi_0(0))= I_*+O(\beta^{-1/2})$ by the spherical calculation.

Summing the central coefficients proves (4). Finally
$$
 \mathcal D\log(Y_0/Y_s)=
 \frac{\mathcal D Y_0-\mathcal D Y_s}{Y_0}
       +\frac{\mathcal D Y_s\,(Y_s-Y_0)}{Y_0 Y_s}.
$$
By (3)–(4) the first term is $o((\log\beta)^{-2})$ and the second gives (1). The pressure derivative (2) follows in both cases since the extensive terms, including $c_{\rm b}V/\beta$, cancel between the boxes.

## 4. Numerical cross-checks

[The script](../../../ym/experiments/shifted_thermal.py) compares the direct finite eigenvalue sums to the temporal product up to $64^4$. For the integral in (1) it independently evaluates the first spatial Fourier series by splitting the heat integral for $|n|^{-4}$ at $\pi$, applying Poisson summation on the short interval. It integrates the time zero spatial factor exactly against each retained Fourier mode. The other modes use a discrete Fourier transform and the space integral uses a graded decomposition into pyramids with Gaussian quadrature. These numerical values are not needed in the sign proof.

At a half-period shift the [recorded values](../../../ym/data/shifted-thermal.txt) are $\Xi(1/2)\simeq0.02000656$, $\mathcal J(1/2)\simeq0.00586766$ and $\mathcal I(1/2)\simeq0.341534$. The sign for the last number follows independently from [the integer certificate](shift-toron-sign.md#4-integer-certificate-for-7).

The estimate controls an actual finite-volume action difference in the small-total-action regime. It provides no positive lower bound at $L$ exponential in $\beta$ or in the infrared of the published continuum construction.

