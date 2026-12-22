# A signed response for compact simple groups at all couplings

[Explicit SU(2) constants](shift_information.md) · [Continuum target](shift_edge.md)

Fix a compact connected non-Abelian simple matrix group $G$ with a faithful unitary realization, allowing a reducible realization. Use $\tau=\operatorname{Re}\operatorname{Tr}/d$, the normalized Hilbert–Schmidt metric and Haar probability. Constants below can depend on this realization. They are independent of $\beta$, volume and twists.

### Two claims

On an even cubic spatial torus of side at least four let $P$ be the spin law with exponent $H=\beta\sum_{ij}\tau(q_i^{-1}q_j)$. Use the same oriented bonds for
$$
H'=\beta\sum_{ij}\tau(q_i^{-1}A_{ij} q_j C_{ij}^{-1}).
$$
With $P'$ the new law and $Z,Z'$ the normalizing integrals, define
$$
d(A,C)=\min_{z\in Z(G)}(\|A-z\|^2+\|C-z\|^2).
$$
Then for some $c>0$,
$$
\boxed{\quad
\log(Z'/Z)-\mathbb E_P(H'-H)
=\mathcal H(P\mid P')\ \ge\
 c\left(\frac{\beta}{1+\beta}\right)^2\sum_{ij} d(A_{ij},C_{ij}).
\quad}
\tag{1}
$$
In particular for infinitesimal twists $A_{ij}=e^{s a_{ij}}, C_{ij}=e^{s c_{ij}}$ the subtracted covariance in the free energy Hessian is at least $2c(\beta/(1+\beta))^2 \sum_{ij}(|a_{ij}|^2+|c_{ij}|^2)$. The estimate allows arbitrary velocity patterns.

On the even **symmetric four-torus** of side at least four let $P$ be the uniform-coupling Wilson law with exponent $H=\beta\sum_p\tau(U_p)$. Fix a base point and orientation for each face. Replace $H$ by $H'=\beta\sum_p\tau(W_p U_p)$ with arbitrary $W_p\in G$. Then for some $c'>0$,
$$
\boxed{\quad
-\log(Z'/Z)\le
\left(\beta-c'\left(\frac{\beta}{1+\beta}\right)^2\right)
                    \sum_p(1-\tau(W_p)).
\quad}
\tag{2}
$$
The strict subtraction holds for the full bare Wilson law at the large running couplings. It is an upper bound on the cost of face insertions. The time gluing in the continuum test is a permutation of ends of links. Its cost is a different observable.

## 1. A weighted derivative estimate on one group

Let $\mathcal V$ be the finite-dimensional real space spanned by constants, real and imaginary parts of matrix entries and their conjugates. It is stable under translation, inversion and invariant differentiation. If $|D^2 h|\le K\beta$ in operator norm for the covariant Hessian, then for any fixed Lie generator $X$ and $\phi\in\mathcal V$,
$$
\int |X\phi|^2 e^h\le C(1+\beta)\int|\phi|^2 e^h.
\tag{3}
$$
To prove it, the restrictions $s\mapsto \phi(x\exp(sX))$ belong to a fixed finite span of exponentials with distinct imaginary frequencies. In a span of dimension $m$, the derivatives at zero through order $m-1$ are coordinates by the Vandermonde determinant. In a basis with Taylor polynomials $1,s,\dots,s^{m-1}$, the matrix of values at $0,\epsilon,\dots,(m-1)\epsilon$ after dividing column $j$ by $\epsilon^j$ tends to an invertible Vandermonde matrix. Thus the first derivative at zero has magnitude at most $C|\epsilon|^{-1}$ times the sum of those absolute values. This holds for either sign of sufficiently small $\epsilon$.

Take $|\epsilon|=c_0/\sqrt{1+\beta}$ and choose the sign in which the initial derivative of $h$ is nonnegative. At all sample points $h$ is at least $h(x)-C$ by the second derivative bound. Square, bound the selected sum by the two unsigned sums and change variables by each fixed translation. This proves (3). It also applies componentwise when $\phi$ depends on other variables fixed by conditioning.

## 2. Relative entropy controls the local derivatives

For two one-variable laws $\nu_h,\nu_k$ with exponents in $\mathcal V$ and first and second derivatives bounded by $K\beta$, set $f=k-h$. Then
$$
\mathcal H(\nu_h\mid\nu_k)\ \ge\ \frac{c_1}{1+\beta}
                 \mathbb E_{\nu_h}|df|^2 .
\tag{4}
$$
Indeed, for $t=\epsilon_0/(1+\beta)$ put $T(x)=\exp_x(t\nabla f(x))$. For small enough fixed $\epsilon_0$ this is a diffeomorphism. It is a local diffeomorphism throughout the homotopy from zero by the small uniform first derivative perturbation in translated frames. It has degree one by that homotopy. The log Jacobian satisfies
$$
\log J_T\ge t\Delta f-C t^2(|\nabla f|^2+\|\nabla^2 f\|^2).
$$
For example in a left frame write $T=x\exp(tu)$ with $u$ the left coordinates. Its derivative in translated frames on a vector $a$ is $\operatorname{Ad}_{\exp(-tu)}a+\int_0^1\operatorname{Ad}_{\exp(-stu)}t\,du(a)\,ds$. Expand at $t=0$ and use $\operatorname{tr}\operatorname{ad}_u=0$. The linear trace is the divergence, and the second order bound follows from bounded structure constants and the expansion of log determinant near identity.

Changing variables in the integral of $e^k$ and using Jensen gives
$$
\mathcal H(\nu_h\mid\nu_k)\ge
 \mathbb E_{\nu_h}( k(Tx)-k(x)+\log J_T).
$$
Integration by parts makes the linear term $t\mathbb E|df|^2$. The geodesic Taylor remainder of $k$ costs at most $K\beta t^2\mathbb E|df|^2/2$. Apply (3) to the components of $df$, including the bounded connection coefficients, to bound the Hessian term by $C(1+\beta)t^2\mathbb E|df|^2$. A sufficiently small fixed $\epsilon_0$ proves (4).

In either model, consider $f=H'-H$ on all the variables. Color variables so each local interaction meets each color at most once. Two colors suffice for the spin model, eight for the Wilson model, using link direction and transverse parity. Given its complement each color has independent one-site conditionals. Apply (4) and the chain rule for relative entropy, averaging over colors. Next apply (3) with the other variables fixed to the components of each first derivative. The number of neighbors is bounded. We obtain
$$
\mathcal H(P\mid P')\ge
\frac{c_2}{1+\beta}\sum_i\mathbb E_P|d_i f|^2
\ge \frac{c_3}{(1+\beta)^2}
     \sum_{i,j\ {\rm neighbors}}\mathbb E_P\|d_i d_j f\|^2 .
\tag{5}
$$
Every mixed derivative here selects just one interaction. In particular there is no cancellation between different faces in this last sum.

## 3. Uniform control of one reference bond or face

Use $V$ for $q_i^{-1}q_j$ or $U_p$ in the reference system. Uniformly in volume,
$$
\mathbb E_P (1-\tau(V))\le C \log(2+\beta)/(1+\beta).
\tag{6}
$$
Indeed, for $\beta\ge1$ put every variable in a ball of radius $c/\sqrt\beta$ around identity. The measure per variable is at least $c'\beta^{-\dim G/2}$ and every deficit is at most $C/\beta$. Thus the negative log of the reference integral using nonnegative deficits is at most $C N\log(2+\beta)$, where $N$ counts interactions. Its derivative, the expected total deficit, is decreasing. Its value at zero is zero for the negative log itself. Bond or face transitivity gives (6) by dividing the integral bound by $\beta N$. On bounded coupling intervals one also has a volume-independent positive lower probability for $V$ to lie in any fixed identity neighborhood, by conditioning on just one variable and using the bounded tilt there.

## 4. Non-Abelian directions on a spin bond

Let $\{X_i\}$ be an orthonormal Lie basis. The mixed derivative of a bond difference, divided by $\beta$, at $q_i=q_j=q$ has entries up to an overall sign
$$
B_{rt}(A,C;q)=\tau\big(X_r A X_t q C^{-1} q^{-1}-X_r X_t\big).
$$
We claim
$$
\int_G\sum_{rt}|B_{rt}|^2 dq\ge c_4 d(A,C).
\tag{7}
$$
If the left side vanishes, all entries vanish for all $q$. Pair a general Lie vector $X$ with itself. Multiplication $X\mapsto A X qC^{-1}q^{-1}$ is an isometry of matrix space. Equality in the scalar product with $X$ gives $A X q C^{-1} q^{-1}=X$. Thus $X(q C q^{-1}-C)=0$ for all $X,q$. The common kernel of the Lie algebra is the trivial part of the representation by connectedness. The difference maps into the orthogonal complement of this part and vanishes on the trivial part, so $q C q^{-1}=C$. Then $(A-C)X=0$ for every $X$. The images of the Lie algebra span the orthogonal complement of the trivial part by skew symmetry. Thus $A=C$ is central.

Near such a pair write $A=z e^a,C=z e^c$. The first variation is $\tau(X_r X_t(a+\operatorname{Ad}_q c))$. For skew-Hermitian matrices only the commutator part of $X_r X_t$ contributes to the real trace against a skew-Hermitian matrix. With $C_A>0$ the adjoint Casimir in the chosen metric, the integrated squared norm of this linear term is exactly
$$
\tfrac14 C_A\int_G |a+\operatorname{Ad}_q c|^2dq
    =\tfrac14 C_A(|a|^2+|c|^2).
$$
Simplicity gives the scalar Casimir and the absence of an invariant vector. Taylor's theorem near the finite center and compactness away from it prove (7).

The reference law on a bond conditioned on its relative element $V$ has $(q_i,q_j)=(q,qV)$ with $q$ Haar, by simultaneous left translation. The mixed tensor difference from its value at $V=I$ is bounded by $C\|V-I\|\sqrt{d(A,C)}$ by multilinearity, since it vanishes at every common central pair. Therefore (7) persists with a smaller constant for $V$ in a fixed identity neighborhood. By §3 this event has probability bounded below uniformly in $\beta$ and volume. Substitution in (5) proves (1).

## 5. All plaquette twists on the four-torus

For an ordered plaquette word, vary the first two links by left multiplications of their oriented occurrences. Transport the second basis to the initial vertex by the first link, an orthogonal change of frame when evaluating the mixed tensor. With $V=U_p$, the mixed derivative of its contribution to $f$, divided by $\beta$, has entries
$$
T_{rt}=\tau((W_p-I)X_r X_t V).
$$
Freeze the two input directions at the evaluation point. This formula uses two distinct link variables and does not differentiate the frame choice. At $V=I$,
$$
\sum_{rt}|T_{rt}|^2\ge c_5\|W_p-I\|^2 .
$$
For $W_p=e^w$ near identity the linear term has squared norm $C_A|w|^2/4$ as above. Elsewhere contract the diagonal with the positive matrix $K=-\sum_r X_r^2$ in the sense that $\sum_r T_{rr}=\tau((I-W_p)K)$. This equals $\|(I-W_p)K^{1/2}\|^2/2>0$ for $W_p\ne I$, by faithfulness and the description of the trivial part. Compactness gives the bound away from identity. By multilinearity this estimate also persists for $V$ close to identity.

Equations (5) and (6) now give $\mathcal H(P\mid P')\ge c_6(\beta/(1+\beta))^2 \sum_p\|W_p-I\|^2$. The reference mean $\mathbb E V$ is Hermitian since exchanging the two axes of the plaquette sends it to its inverse, and it is bounded above by identity. Hence
$$
 \tau((I-W_p)\mathbb E V)\le1-\tau(W_p).
$$
Use the Hermitian part of $I-W_p$, which is positive semidefinite. The log partition identity proves (2).

The proof uses the Lie bracket to retain a uniform order-one correction for weak coupling. For a circle the linear tensor in §§4–5 vanishes. The argument does not bound the cost of a macroscopic exchange of time endpoints, nor does it assert that the integrated action remains a Wilson action.
