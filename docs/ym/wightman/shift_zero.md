# Integrating the flat directions of a periodic Wilson lattice

[Gauge slice](shift_torus.md) · [Determinants](shift_twisted.md) · [Pressure and shifted trace](shift_thermal.md)

Zero modes in four dimensions distinguish a three-dimensional simple Lie algebra from all larger simple algebras. For the physics of this distinction see [Asano and Nishimura](https://arxiv.org/abs/2303.01008). For convergence of the bosonic reduced integrals see [Austing and Wheater](https://arxiv.org/abs/hep-th/0103159). We give a shell proof with the uniform estimates needed here, including on the Lie algebras of the centralizers of flat holonomies.

## 1. Commuting tuples in a Lie algebra

On four copies of a compact Lie algebra with an invariant positive inner product put
$$
      Q(X)=\tfrac12\sum_{i<j}\|[X_i,X_j]\|^2,\qquad
      \mathcal C=\{Q=0\}.
$$
For a simple algebra of dimension $d>3$,
$$
  I=\int_{\mathfrak g^4}e^{-Q(X)}\,dX<\infty,\qquad
  m_2=I^{-1}\int |X|^2 e^{-Q(X)}\,dX<\infty .
$$
For dyadic shells $R\le |X|\le2R$, $R\ge2$, the integral without $|X|^2$ is at most $C R^{-4}(1+\log R)^C$. For any compact Lie algebra we have
$$
         \operatorname{dist}(X,\mathcal C)\le C Q(X)^{1/4}.     \tag{1}
$$

We use a dimension count twice. Let $\mathfrak k$ be a proper centralizer in a compact simple algebra of either a tuple of group elements or a tuple of Lie algebra elements. Put $k=\dim\mathfrak k$, $z=\dim Z(\mathfrak k)$. Then
$$
                    d-k\ge 2z .                               \tag{2}
$$
In fact the weights of the abelian center on the orthogonal complement span its dual by simplicity. Each nonzero weight pair requires a real plane. Equality for a proper centralizer can hold only for $d=3$. For equality the complement consists just of $z$ rotation planes with independent weights. The semisimple part of $\mathfrak k$ must act trivially on them all, hence would be an ideal of the simple algebra. It is zero. Different planes commute by weight addition. The bracket of either orthonormal pair in a plane gives a nonzero multiple of the metric dual of its weight, by invariance. This element commutes with the other planes by Jacobi. Each plane and its bracket therefore form an ideal, so there is just one. In addition, for a centralizer of Lie algebra elements the nonzero weights for the generated torus show $d-k$ is even.

For the shell estimate use induction on the dimension of a simple algebra, applying the lower-dimensional results separately to the simple factors of any proper centralizer. Abelian factors are unrestricted. Work first on $1\le |X|\le2$. At any commuting point $X^0$ its centralizer $\mathfrak k$ is proper. Split off simultaneous rotations by the complement of $\mathfrak k$ and use a local slice
$$
            X=X^0+U+W,\qquad U\in\mathfrak k^4 ,
$$
where $W$ lies in the perpendicular complement of the orbit directions in $(\mathfrak k^\perp)^4$. Its dimension is $3(d-k)$. This is an ordinary local change of variables, with bounded volume density by the inverse function theorem. The derivative of the commutators on the $W$ space is injective. On each nontrivial simultaneous weight space it is exterior multiplication by a nonzero four-vector with kernel exactly the orbit direction. It takes values in $\mathfrak k^\perp$. The $\mathfrak k$ component of the commutators is the commutator array of $U$ up to $O(|W|^2)$. Thus on a sufficiently small chart
$$
             Q(X)\ \ge\ c(|W|^2+Q_{\mathfrak k}(U)).
$$
The distance estimate follows on these charts by induction since $X^0$ commutes with $\mathfrak k$. Away from a finite cover of the commuting set on this annulus, $Q$ is bounded below. Homogeneity and orthogonal splitting off any abelian part prove (1) on the full spaces.

For a simple three-dimensional algebra take an orthonormal identification with bracket $c$ times the vector product, $c>0$. On $S^{11}$ the zero set is the simultaneous sign quotient of $S^3\times S^2$ via $(x,v)\mapsto x\otimes v$. It has the product metric. The normal space is $x^\perp\otimes v^\perp$, dimension six. The quadratic part of $Q$ there is $c^2 |W|^2/2$, by expanding the brackets after rotating $x,v$ to coordinate vectors. Thus
$$
       \int_{S^{11}} e^{-b Q}\,dS
         = 32\pi^6 c^{-6}\,b^{-3}(1+O(b^{-1/2})).
$$
For example use a fixed tubular neighborhood and the Euclidean normal Gaussian there. The cubic error after rescaling is integrable against a slightly wider Gaussian, and the smooth volume density changes by $O(|W|)$. Outside the tube there is exponential suppression. Integrating with $b=r^4$ gives
$$
       \int_{|X|<\rho\beta^{1/4}} e^{-Q(X)}\,dX
              = I_* \log\beta + O_\rho(1),
        \qquad I_*=8\pi^6 c^{-6}.                             \tag{3}
$$
The shell integrals are bounded, and $c=2$ for the unit quaternion convention.

In general the integral on a fixed ball in a proper centralizer with exponent $-bQ$ is at most
$C b^{-(k-z)}(1+\log b)^C$
for $b\ge2$, by rescaling the nonabelian factors and applying the induction hypothesis or (3). The unit-annulus integral in $\mathfrak g^4$ therefore costs at most
$$
      C b^{-3(d-k)/2-(k-z)}(1+\log b)^C
        =C b^{-d-(d-k-2z)/2}(1+\log b)^C
$$
on the chart. For $d>3$ the excess in this exponent over $d$ is at least one, by evenness for a Lie centralizer and strictness in (2). Take $b=R^4$ and multiply by $R^{4d}$. The finite cover gives the claimed shell estimate and closes the induction. In particular the fourth moment up to radius $R$ costs at most a fixed power of $1+\log R$. Multiplying all these estimates by a fixed power of $Q$ inside the integrals is allowed if the exponential rate is decreased by a fixed factor.

## 2. Consequences for lattice chart integrals

For the lattice chart with constants $A/L$ the classical action satisfies
$$
        S(A/L)=Q(A)\big(1+O(|A|^2/L^2)\big).                   \tag{4}
$$
Indeed $I-U_{\mu\nu}$ has the same norm as the matrix commutator of the two exponential links. The latter is the double integral of the Lie bracket sandwiched by the unitary factors, by differentiating each exponential. Each integrand is an isometric image of the bracket, and any two images differ by at most $C|A|/L$ times its norm. Use the variance identity for the squared norm of the average. This gives (4) including arbitrarily close to commuting tuples.

Use $L^4\le c_0\beta$ with $c_0$ small. The bound [(4) on the determinant](shift_twisted.md#2-turning-on-the-constants) and the elementary maximum of $C(1+\log L)y^{1/4}-\beta y/4$ give, after decreasing the fixed radii,
$$
         e^{-\beta S(A/L)+|\Gamma_H(A)|}
                   \le C_H e^{-\beta Q(A)/2}.                 \tag{5}
$$
Thus the chart integral over $A$ in [(5) of the gauge calculation](shift_torus.md#3-volume-and-normal-integration) is at most $C_H\beta^{-(k-z)}(1+\log\beta)^C$, or just $O_H(1)$ for an abelian centralizer. This includes the bound on the normal remainder. After factoring out
$$
       v_G^{-3V}(2\pi/\beta)^{3dV/2}\exp(-d c_*V)
$$
the chart contributes at most $C_H\beta^{k/2+z}(1+\log\beta)^C$. For $d=3$ a proper centralizer is abelian of dimension at most one, so one may remove the logarithm in this last bound. For $d>3$ any noncentral chart has exponent at most $d/2-1/2$ by (2). In fact the deficit is at least one. If $z>0$, the nonzero weight spaces of $Z(\mathfrak k)$ already use at least $2z$ dimensions. In the case $d-k=2z+1$ they either use more, impossible by parity, or consist of $z$ planes with independent weights, leaving a single real complement line of weight zero. This last line commutes with all of $\mathfrak k$ since it is $\mathfrak k$-invariant. The semisimple part acts trivially on the planes as in (2), hence vanishes. The extra line acts by plane rotations, so subtracting an element of $Z(\mathfrak k)$ kills this action on all planes. This would give a nonzero central element of $\mathfrak g$. For $z=0$, a one-dimensional complement also gives a proper ideal. This rules out the missing case, even without torality of the flat holonomies.

## 3. Leading integral and first correction at the centers

At a central tuple $k=d$. In dimension three (3) and (5) imply
$$
  \int_{|A|<\rho} \exp(-\beta S(A/L)-\Gamma_H(A))\,dA
           =\beta^{-d}\big(I_*\log\beta+O(1)\big).             \tag{6}
$$
To check the error, substitute $X=\beta^{1/4} A$. Each positive power of $|A|$ has bounded integral against the rescaled exponential by the shell bound. In the logarithmic term of (4) in the determinant note the factor $Q(A)^{1/4}$ gives the additional $\beta^{-1/4}$, which controls $\log L$. The action error costs at most $C|A|^2Q(X)/L^2$. The mean value bound with (5) proves (6).

In dimension $d>3$, with $P_2$ as in [(5) of the determinant calculation](shift_twisted.md#2-turning-on-the-constants), write $\langle\cdot\rangle_Q$ for normalized expectation in $e^{-Q}$. Then
$$
  \begin{split}
  &\int_{|A|<\rho} \exp(-\beta S(A/L)-\Gamma_H(A))\,dA\\
  &\qquad=\beta^{-d}I\left[
       1-\beta^{-1/2}\langle P_2(X)\rangle_Q
       +O\left(\frac{(1+\log\beta)^C}{\beta}
                      +\frac1{L^2\sqrt\beta}\right)\right].    \tag{7}
  \end{split}
$$
Indeed in these charts the determinant has no odd terms through degree three and $|\Gamma_H-P_2|\le C(1+\log L)|A|^4$. Taylor's inequality using (5) therefore charges at most $C(1+\log L)^2|A|^4$ against the wider exponential. After the same rescaling the truncated fourth moment proves the first error. The discarded leading and quadratic tails have this cost as well. The error of (4) gives the second term using the finite second moment. By orthogonal symmetry among the four coordinates,
$$
       \langle\langle X_i,X_j\rangle\rangle_Q
                           =\delta_{ij}m_2/4 .
$$
The bounds (6) and (7) are for the indicated integrals before multiplying by the normal factor $1+O(V/\beta)$.

