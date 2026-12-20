# The cost of a detectable disturbance up to the packet scale

19 December 2026 · [Earlier patch bound](../bending/patch-cost.md) · [Path estimate](paths.md) · [Matching packets](packets.md)

**Paper proof for review.** This strengthens the earlier cube argument for the continuous-time spatial SU(2) Hamiltonian. Two changes matter. The long polar windows give a score approximation for all the observed faces together. A short Gaussian smoothing interval lets us reserve the costly exact right inverse for only that interval. We keep the original information criterion, allowing the disturbance to depend on the entire configuration.

## 1. Statement

Let $h=b^{-1/2}$, $s=\sqrt h$, $m=\min(\lfloor N/3\rfloor,\lfloor h^{-1/4}\rfloor)$, and $1\le r\le\sqrt m$. Let $\mathcal B$ be the links in any cube of side r edges. Assume m is sufficiently large, by an absolute constant. Under the true ground law $\rho$ let u be centered, bounded, gauge invariant and in the form domain. Then
$$
 \boxed{\displaystyle
 \|\mathbb E_\rho[u\mid\mathcal B]\|_1
 \le C\sqrt{r h\langle|Du|^2\rangle}
       +C\frac{r^2}{m}\|u\|_\infty .}
 \tag{1}
$$
In particular the cost in h times electric units for bounded observables with signal bounded below is at least $c/r$ through $r\le c_0\sqrt m$ with $c_0$ sufficiently small for that signal. [The packet construction](packets.md) gives examples with the same order of cost on this range for large r. In the large-volume regime the earlier proof took $r\le s^{-1/60}$ while this one allows a sufficiently small multiple of $s^{-1/4}$. The allowed physical radius still goes to zero on the usual logarithmic trajectories. Constants here are estimates independent of N, r and h, without a numerical certification.

## 2. Cube coordinates and their flat covariance

Use the positive coordinate-ordered tree in the cube, rooted at its lower corner. Put $Y_c=\operatorname{Im}H_c/(\sqrt2 s)$ for every non-tree link c, where $H_c$ is that link after tree fixing. Put T for the signed cycle matrix, including all three colors. It has identity chord columns. Use $A_0$ for the free curl divided by $\sqrt8$ including the zero real quaternion rows, $K=(A_0 A_0^*)^{1/2}$. The following deterministic matrices are as in [the earlier construction, §3](../bending/patch-cost.md):
$$
 L A_0=T/\sqrt8,\qquad \Sigma=L K L^*/2,\qquad
 L_*=\Sigma^{-1/2}L,\qquad z=\Sigma^{-1/2}Y .
$$
Each row of L is the minimum norm face solution supported in the cube. We need
$$
 \Sigma\ge c I,\qquad \|\Sigma^{1/2}\|\le Cr^3,
 \qquad \|L_*\|\le C\sqrt r . \tag{2}
$$
Here are the ingredients. A cycle kills a vertex gradient, which is exactly a curl-free field on the cube by elementary path integration. The nonzero singular values of the box curl are bounded below by $c/r$ using the tensor product of the path difference singular bases. In each frequency block the curl is exterior multiplication by the vector of the path singular values, with zero directions omitted from the edge slots. Those singular values in one dimension are $2\sin(k\pi/(2r+2))$, $1\le k\le r$. Thus $\|L\|_{\rm HS}\le Cr\|T\|_{\rm HS}\le Cr^3$. The chord columns and $K\ge c A_0A_0^*$ give the first bound of (2).

For $y=L^*v$ solve the cube equation $A_{\rm box}d=y$ with $\|d\|\le Cr\|y\|$. Extend d by folding in each coordinate with signs on reversed edges, followed by a cutoff changing by at most $C/r$ per step. On an enlarged cube of fixed multiple side, each link and face has bounded multiplicity, and the face product rule gives $\|\tilde d\|\le Cr\|y\|$, $\|A_0\tilde d\|\le C\|y\|$. This enlarged cube fits for all large m. By singular decomposition,
$$
 \|y\|^4=|\langle y,A_0\tilde d\rangle|^2
 \le \langle y,K y\rangle \|\tilde d\|\,\|A_0\tilde d\|
 \le C r\langle y,K y\rangle\|y\|^2.
$$
This proves the last assertion of (2).

## 3. Linearizing the cube only

Let $S_0,U_0$ denote the short tree rotations on faces and on link tangent frames. They rotate by the gauge element at the face base or link start. Extend them by identity where unused. Write $W_p=(U_p-1)/\sqrt2$, and $B_z=sDz$. The path estimate gives
$$
 \langle |H_c-I|^2\rangle\le C r s^2,\quad
 \langle |z-L_* S_0 W/s|\rangle\le C r^3 s,\quad
 \|B_z-L_* A_0 U_0\|_{L^2({\rm HS})}\le C r^{5/2}s. \tag{3}
$$
For the middle estimate, the error on a face between $S_0 W$ and $A_0(2\operatorname{Im}H)$ is bounded by $C\sum_{e\in p}|H_e-I|^2$, with tree-link values identity. This follows by multiplication of four unit factors and $1-\mathrm{Re}\,H=|H-I|^2/2$. Apply the decomposition (4) of [the path estimate](paths.md) simultaneously to the links, with one common window. For the fourth-moment part, the expected Euclidean norm of the array of squares is bounded by $C r^{3/2}r s^2$. For the remaining part bound the Euclidean norm by the sum of squares, of expectation at most $Cr^3s^2r^2/m^2$. Cross products are covered by twice the sum of squares. Multiply by $C\sqrt r/s$ and use $r\le\sqrt m$. The chord columns of T give the exact linear term. In particular this argument has not assumed an unproved fourth moment of the full plaquette variable.

For the last estimate, differentiate the entire based loop word. At the fixed tree gauge every factor except the chord is identity. The error per occurrence in the derivative compared with the identity configuration is at most $C|H_c-I|$. Each row has $O(r)$ occurrences with multiplicity at most two. Sum squared errors and apply (2) to $\Sigma^{-1/2}$. Covariance of the based word under a fixed gauge transformation is enough here because the tree transformation is the identity at its root. The derivatives of the original path factors are included.

## 4. A trial inverse with small divergence and covariance error

Use the auxiliary flat-top windows of [the time comparison](dynamics.md), central about the cube. Denote the long rotations by R and S, their unnormalized weights by a, and the polar factor by P. Set
$$
 \Lambda=S_0 S^*,\qquad
 t_0= R^* a P^*\Lambda^* L_*^*/2 .
$$
The matrix $t_0$ maps standardized chord coordinates to link directions. We claim, averaging also in the auxiliary translation,
$$
 \begin{split}
 \|t_0\|&\le C\sqrt r,\qquad
 \mathbb E|z+2s t_0^* g|\le C r^2/m,\\
 s|\operatorname{div}t_0|&\le C r^2/m^{3/2},\\
 \|I-B_z t_0\|_{L^2({\rm HS})}
 &\le C\big(r^3/m^2+r^{5/2}/m^{3/2}\big).
 \end{split}\tag{4}
$$
The first line uses contraction, (3), and the residual $e=a S W/s+P a R s g$ on the cube. The latter costs $Cr^{3/2}/m$ in second norm before multiplication by $L_*$. In the divergence, the path to the start of a link avoids the link. The derivatives of $\Lambda_p$ pair against the rows of $P a R$, of norm at most one. They cost $C\sqrt m$ per face. Sum squares over the cube, apply the norm of $L_*$, and use $s\le m^{-2}$.

For the last line, (3) first costs $C r^3 s$. On the active incidences a equals one. Put $D_e=(U_0 R^*)_e$, the relative rotation at the link start. For a face p and incident e, $D_e$ and $\Lambda_p$ are relative rotations at the same or neighboring vertices. For neighboring vertices their difference is bounded by a constant times the sum of the two transformed-link deviations from identity. This follows by inserting the original link and its inverse between the two site gauge rotations. By (4) of [the path estimate](paths.md) their difference has second norm at most $C\sqrt m\, s\le C m^{-3/2}$. Therefore on the cube rows
$$
 \|A_0 U_0 R^* a-\Lambda A_0\|_{L^2({\rm HS})}\le C r^{3/2}/m^{3/2}.
$$
Only fixed-degree incidences enter. The remaining difference after multiplication by $P^*\Lambda^*$ is the compression of $\Lambda K\Lambda^*-K$ to cube faces. The blocks of K are scalar in color, zero on real components. For sites at distance d in the cube, the second norm of the difference of the two relative rotations is at most $C d/m^{3/2}$ by telescoping. The squared kernel of K has a uniformly bounded second spatial moment per row by Parseval and the Lipschitz bound on its symbol $A_0 A_0^*/u_k$, extended by zero at zero. Indeed its numerator vanishes quadratically with bounded first derivatives of order $u_k$ near zero. As in (11) of the time comparison, one-step frequency differences times N suffice. Summing gives the same $Cr^{3/2}/m^{3/2}$ bound for this compression. Multiplying by $L_*$ and its transpose costs only $Cr$, proving (4) since $L_* K L_*^*/2=I$.

## 5. Smooth the reading briefly

Let $G$ be a bounded smooth scalar test of the standardized chord variables of sup norm at most one. Let $G_v$ be its standard Gaussian Ornstein–Uhlenbeck evolution at time v. Gaussian integration by parts in $e^{-v}z+\sqrt{1-e^{-2v}}\,Z$, Z a standard normal, gives
$$
 \|\nabla G_v\|_\infty\le C\frac{e^{-v}}{\sqrt{1-e^{-2v}}},\qquad
 \sup_z\|D^2 G_v(z)\|_{\rm HS}\le C\frac{e^{-2v}}{1-e^{-2v}} .
$$
For the second inequality pair with a matrix of unit Hilbert–Schmidt norm. The centered Gaussian quadratic $Z^*M Z-\operatorname{tr}M$ has second moment at most two. This avoids a dimension factor.

Set $\delta=m^{-20}$. The vector $V=-\int_\delta^\infty\nabla G_v\,dv$ satisfies
$$
 \operatorname{div} V-z\cdot V=G_\delta-\mathbb E G(Z),\qquad
 \sup |V|\le C,\quad \sup\|DV\|_{\rm HS}\le C\log m.
$$
Apply ground integration by parts to the field $u\,t_0 V(z)$. The exact identity, with the auxiliary translation averaged, is
$$
 \mathbb E[u(G_\delta(z)-\mathbb E G(Z))]
 =-\mathbb E[(s t_0^*Du+u(z+2s t_0^*g+s\operatorname{div}t_0))\cdot V(z)]
  +\mathbb E[u\,\operatorname{tr}((I-B_z t_0)DV(z))].
$$
The first term is bounded as in (1). The second is bounded by
$$
 C\log m\, (r^3/m^2+r^{5/2}/m^{3/2})\|u\|_\infty
 \le C'(r^2/m)\|u\|_\infty
$$
because $r\le\sqrt m$. This is where the better path estimate is used. It gives room for the logarithm.

## 6. The exact inverse only for times less than δ

Choose a smooth cutoff $\chi$ of the sum of $1-\operatorname{Re}H_c$ equal to one below $1/8$ and zero above $1/4$. The failure probability is at most $Cr^4s^2$ by (3). On the support, the chord columns $B_c=s(DY)I_c$ are block diagonal, with minimum singular value at least $c>0$. Indeed the imaginary projection of a tangent unit quaternion at $H_c$ has minimum singular value $|\operatorname{Re}H_c|$, up to the factor $1/\sqrt8$ here. A chord belongs only to its own loop. The short tree factors are unchanged when it varies. Thus
$$
 T_1=\chi I_c B_c^{-1}\Sigma^{1/2},\qquad B_z T_1=\chi I .
$$
Extend by zero off the cutoff. We need only crude bounds. By (2), $\|T_1\|\le Cr^3$, $\left|\operatorname{div} T_1\right|\le Cr^6$, and $\mathbb E|z|\le Cr^2$ by (3) and the chord bound. For divergence there are $O(r^3)$ chord directions, and in any one the derivative of the cutoff and of $B_c^{-1}$ are bounded. Also $s\mathbb E|T_1^*g|\le C r^{9/2}$ by the one-link estimate in [paths](paths.md).

Use $\partial_vG_v=\operatorname{div}\nabla G_v-z\cdot\nabla G_v$ and integrate by parts with $u T_1\nabla G_v(z)$ on $0<v<\delta$. The second-derivative terms cancel exactly because $B_zT_1=\chi I$. Only the integrable gradient bound is used. This gives
$$
 |\langle\chi u (G(z)-G_\delta(z))\rangle|
 \le C\sqrt\delta\left[s r^3\|Du\|_2+r^6\|u\|_\infty\right].
$$
The discarded part costs at most $C r^4s^2\|u\|_\infty$. Both bounds fit (1). Approximation extends the statement to bounded Borel tests and bounded form-domain u. For example approximate the test by bounded smooth functions in the finite sum of the two relevant measures, the z law and the standard Gaussian law. The integration by parts for u is the form-domain identity with smooth vector fields.

For a cube test, average its gauge transforms first. This leaves its correlation with u unchanged. On the good set its value in short tree gauge is a bounded function of z because the real parts are positive. Extend that function measurably and use the cutoff failure bound. Centering u removes the Gaussian mean. The supremum over cube tests now proves (1).

The same argument before this last centering, with $u=1$, gives a total variation bound $Cr^2/m$ between the law of z and a standard normal vector in its actual growing dimension. All estimates up to and including this one are under the true finite-volume measure. None assumes a neutral gap.

## 7. A spectral consequence for bounded cube detectors

For a gauge-invariant centered cube function f with $|f|\le1$ let $D(t)=\langle f P_t f\rangle$ in the units of [the time estimate](dynamics.md). Take $u=P_t f$ in (1). Then
$$
 D(t)\le C\sqrt{r(-D'(2t))}+C r^2/m .
$$
Since $-D'(2t)\le-D'(t)$, above twice the additive error this gives $-D'(t)\ge cD(t)^2/r$. Integrate until the first time the error level is reached and use monotonicity thereafter. For every $t>0$ the spectral law of f under $\mathcal H=hH$ therefore satisfies
$$
 D(t)\le C\left(\frac r{r+t}+\frac{r^2}{m}\right),
 \qquad
 \mu_f([0,\omega])\le C\left(r\omega+\frac{r^2}{m}\right)\quad(\omega>0).
$$
For the second estimate take $t=1/\omega$. An arbitrarily small spectral component below the observed scale is still allowed. Neither estimate supplies a hard lower edge.
