# A uniform signed response with two changing boundaries

[Layer notation](../layer.md) · [One-sided calculation](../wilson_filling.md#8-a-strict-sign-for-the-interacting-part-of-an-su2-cell) · [General compact simple groups](shift_information_groups.md) · [Independent checks](../../../ym/experiments/shifted_information.py) · [Output](../../../ym/data/shifted-information.txt) · [Continuum target](shift_edge.md)

This note treats **all Wilson couplings**. The first estimate allows both transports in $q\mapsto A q C^{-1}$ to change at once. The second keeps the diagonal normalization for every number of time steps. The third applies to the actual isotropic four-dimensional measure, with arbitrary changes of the coefficient of each plaquette. They are local stiffness and entropy estimates. In particular changing a plaquette coefficient leaves the plaquette's four links in place. Translating the final time seam changes that incidence relation.

Use unit quaternions, the unit round metric and Haar probability. For $\beta\ge0$ put
$$
D=4+6\beta,\qquad c_\beta=\frac{4\beta^2}{9D^2}.
$$
For $\beta\ge1$ this gives $c_\beta\ge1/225$. For two normalized laws use $\mathcal H(P\mid Q)=\int\log(dP/dQ)\,dP$.

## 1. Two boundaries on a full Wilson layer

On an even cubic torus of spatial side at least four, orient the bonds and take
$$
Z(R)=\int \exp\left(\beta\sum_{e=ij}q_i\cdot R_e q_j\right)dq,\qquad
R_e\in SO(4).
$$
Every two-sided Wilson transport $q\mapsto A_e q C_e^{-1}$ is allowed. Write $P_R$ for the spin law and $M_e=R'_e-R_e$. The following three lower bounds use the Hilbert–Schmidt norm.
$$
\boxed{\quad \mathcal H(P_R\mid P_{R'})
 \ge \frac{\beta^2}{9D^2} \sum_e \alpha_e\|M_e\|_{\rm HS}^2 .\quad}
\tag{1}
$$
One can take

* $\alpha_e=1/D$ for all choices of the two backgrounds,
* $\alpha_e=1/4$ if the reference spin marginals are uniform, in particular if all $R_e=I$,
* $\alpha_e=1/2$ at any bond where just the left or just the right transport changes, with arbitrary reference field.

In particular let $m=\mathbb E_I(q_i\cdot q_j)$ and $d_e=1-\operatorname{tr}(R'_e)/4$. For a Wilson transport this gives $d_e=1-\tau(A_e)\tau(C_e)$. Then
$$
\boxed{\quad
-\log[Z(R')/Z(I)]
\le (\beta m-c_\beta/2)\sum_e d_e .
\quad}
\tag{2}
$$
For a one-sided change one can use $\beta m-c_\beta$. Indeed $\|R'-I\|_{\rm HS}^2=8d_e$ and the mean of $q_jq_i^\top$ in the reference law is $(m/4)I$ by simultaneous orthogonal symmetry. Insert (1) into the exact identity
$$
\log Z(R')-\log Z(R)=\beta\sum_e\mathbb E_R(q_i\cdot M_e q_j)
    +\mathcal H(P_R\mid P_{R'}).
$$
Changing the two vertex frames independently on the two boundary fields does not change $Z$, so (2) also holds after minimizing its right side over those frames.

### Proof of (1)

For a tilt $\nu_h(dx)\propto e^{h\cdot x}dx$ on $S^3$, with $s=|h|$, its transverse variance $v$ is at least $1/(4+s)$. To see this take $u$ the component along $h$. The two integrations by parts of $\nabla u$ and $u\nabla u$ give $3v=1-\mathbb E u^2$, $sv=\mathbb E u$, and $4\mathbb E u^2-1=s\mathbb E[u(1-u^2)]\le 3s v$. Also $\mathbb E u^2\ge1/4$ since $\cosh(s|u|)$ is increasing in $|u|$. Hence the raw moment matrix is $vI+(1-4v)\hat h\hat h^\top$ and
$$
\mathbb E_{\nu_h}|P_x a|^2\ge3|a|^2/(4+s),\qquad P_x=I-xx^\top.
$$

We use the single-spin inequality, for $|h|,|k|\le B$,
$$
\mathcal H(\nu_h\mid\nu_k)\ge
 \frac{\mathbb E_{\nu_h}|P_x(k-h)|^2}{9(4+B)} .
\tag{3}
$$
Here are details. Put $a=k-h$, $t=1/(5(4+B))$, $q=t|a|\le2/5$. The case $a=0$ is immediate. Measured from the axis $a$, change the polar angle $\theta$ to $\theta-q\sin\theta$. This is a diffeomorphism and the geodesic starting velocity with parameter $t$ is $P_x a$. The log Jacobian is
$$
\log(1-q\cos\theta)+2\log\frac{\sin(\theta-q\sin\theta)}{\sin\theta}
 \ge -3q\cos\theta-\frac{25}{6}q^2 .
$$
Each of the three summands has second derivative in $q$ at least $-(1-q)^{-2}$. This follows for the sine term by concavity of sine and $\sin\theta\le\theta$. The change in $k\cdot x$ is at least $t k\cdot P_x a-Bt^2 |P_x a|^2/2$. Apply this change of variables to the second normalizing integral and then apply Jensen in the first law. Subtract the unshifted mean of $a\cdot x$. The first-order contribution is $t\mathbb E |P_x a|^2$ by integration of $\operatorname{div}(P_x a)=-3x\cdot a$. The remainder costs at most $t^2(B/2+25(4+B)/18)\mathbb E|P_x a|^2$. The remaining coefficient is at least $1/(9(4+B))$, proving (3).

Use the two parity classes. Given one class, the spins in the other are independent under either law. Discarding the relative entropy of the conditioning variables and averaging the two conditional estimates (3) gives
$$
\mathcal H(P_R\mid P_{R'})\ge
\frac{\beta^2}{18D}\sum_i\mathbb E_R\left|P_{q_i}\sum_{j\sim i} M_{ij}q_j\right|^2 ,
$$
where reverse incidences use the transpose. Conditional on the class of $i$, the neighbors of $i$ are independent. Retain their separate variances. The covariance of $q_j$ dominates $P_{\hat h_j}/D$ where $h_j$ is its conditional tilt. Any unit direction works at zero. Thus each ordered incidence contributes at least
$$
D^{-1}\mathbb E_R\|P_{q_i} M_{ij} P_{\hat h_j}\|_{\rm HS}^2 .
$$
The squared norm is at least $\|M\|_{\rm HS}^2-|M^\top q_i|^2-\|M\|_{\rm op}^2$. For the difference of two special orthogonal four-dimensional matrices the squared singular values occur in pairs, so $\|M\|_{\rm op}^2\le\|M\|_{\rm HS}^2/2$. For a one-sided change they are all equal. If $q_i$ is uniform the middle loss averages to $\|M\|_{\rm HS}^2/4$. For arbitrary backgrounds use the raw moment bound above to get
$$
\mathbb E |M^\top q_i|^2
\le \|M\|_{\rm HS}^2/D+(1-4/D)\|M\|_{\rm op}^2 .
$$
These are exactly the three stated choices of $\alpha_e$. Each bond contributes twice.

On a simple graph of maximum degree $\Delta$ and chromatic number at most $k$, the same argument gives the coefficient $2\beta^2/(9 k\Delta (4+\Delta\beta)^2)$ in place of $\beta^2/(9D^2)$. In the second conditioning keep one neighbor at a time and average over $\Delta$ slots padded by zeros. This version applies, for example, to the eight-spin cell with the opposite pairs deleted.

## 2. Diagonal normalization at every temporal length

Let $K_n(A,B)$ be the physical $n$-link transfer kernel including the two spatial half-weights. Put $S(A)=\sum_{p\ \rm spatial}\tau(A_p)$ and
$$
R_n(A,B)=K_n(A,B)e^{-\beta(S(A)+S(B))/2},\qquad
f_n(A)=R_n(A,A),\qquad
\Delta_n(A,B)=\log\frac{\sqrt{f_n(A)f_n(B)}}{R_n(A,B)} .
$$
Positive definiteness gives $\Delta_n\ge0$. This is precisely the diagonal normalization for $K_n$. It is unchanged by removing the half-weights. Write $T A=(U_e A_e)_e$ for a fixed array of left multiplications and $d_e=1-\tau(U_e)$. For a density $\rho$, $T^*\rho$ means the density $\rho(TA)$ with respect to the same product Haar.

Take $p_n^\circ=f_n/\int f_n$. This is the circle with the spatial potential omitted at the exposed slice. For every $n\ge1$ and every $T$,
$$
\boxed{\quad
\mathbb E_{p_n^\circ}\Delta_n(A,TA)
    +\tfrac12\mathcal H(p_n^\circ\mid T^*p_n^\circ)
 \le (\beta m(6\beta)-c_\beta)\sum_e d_e ,
\quad}
\tag{4}
$$
where $m(s)=\mathbb E_{\nu_{s e_1}} x_1$ is the single-spin mean. In particular $m(s)\le1-3/[2(4+s)]$, since $1-x_1\ge(1-x_1^2)/2$.

For the actual periodic slice density $p_n=f_n e^{\beta S}/\int f_n e^{\beta S}$ the estimate is
$$
\mathbb E_{p_n}\Delta_n(A,TA)
 +\tfrac12\mathcal H(p_n\mid T^*p_n)
 \le(\beta m(6\beta)-c_\beta)\sum_e d_e
      +\tfrac\beta2\mathbb E_{p_n}(S(A)-S(TA)).
\tag{5}
$$
For an array supported on a single link, the final term is exactly $\tfrac\beta2 d_e$ times the sum of the mean traces of its four spatial faces. In particular it is at most $2\beta d_e$. For a central sheet preserving every spatial face it vanishes. Keeping this contribution is necessary when changing the diagonal law.

**Derivation.** Start at the cylinder with both endpoints $A$. Change only its terminal endpoint to $TA$. Condition on all internal variables except the time links on the last step. Their conditional integral is the layer of §1, with a one-sided change. The relative entropy of the complete interior laws dominates the mean of these conditional entropies, hence is at least $c_\beta\sum d_e$. The change of exponent in the initial law has mean
$$
-\beta\sum_e d_e\,m_e(A)
  +\tfrac12 \sum_e D_{e,\operatorname{Im}U_e}\log f_n(A) ,
$$
where $m_e(A)$ is the conditional circle mean of the corresponding last vertical face and $D_{e,X}$ uses $A_e\mapsto e^{tX}A_e$. This follows by splitting $U_e-I$ into its real and imaginary parts and using symmetry of $R_n$ at the diagonal. The trace of the affected face is a linear form of norm one in either of its incident time links. The conditional tilt length is at most $6\beta$, hence $m_e(A)\le m(6\beta)$ by monotonicity of the tilt mean. The bound also holds when the two endpoints are the same fixed field at $n=1$.

It follows pointwise that
$$
\log\frac{f_n(A)}{R_n(A,TA)}
 \le (\beta m(6\beta)-c_\beta)\sum d_e
       -\tfrac12\sum_e D_{e,\operatorname{Im}U_e}\log f_n(A).
\tag{6}
$$
Under either diagonal law each derivative on the right averages to zero. A gauge rotation at the starting vertex rotates its coefficient by the adjoint representation and preserves both the law and $f_n$. There is no nonzero invariant vector. The left side equals $\Delta_n(A,TA)+\frac12\log[f_n(A)/f_n(TA)]$. Integrating gives (4) and (5), including the sign of the spatial term. The single-link formula follows by the same rotation on the four incident faces.

## 3. Arbitrary coefficients in four dimensions

Use an even four-torus with sides at least four. Fix the base vertex and orientation of each face. Allow any quaternion coefficients $a_p$, with exponent
$$
H_a(U)=\sum_p\operatorname{Re}(a_p U_p),\qquad |a_p|\le\beta .
$$
This includes the Wilson coupling and arbitrary plaquette twists in the same normalization. Let $F(a)=\log\int e^{H_a}$ and $P_a$ be the corresponding probability. Then for two arrays in this ball,
$$
\boxed{\quad
F(b)-F(a)-D F(a)[b-a]
=\mathcal H(P_a\mid P_b)
\ \ge\ \frac{1}{9(4+6\beta)^2}\sum_p |b_p-a_p|^2 .
\quad}
\tag{7}
$$
This includes noncentral twists in the given frame. A change of gauge acts on the coefficients at their base vertices. One can regard the noncentral coefficients as external fields.

**Proof.** Color each positive link by its direction and the parity of the sum of its three transverse coordinates. No two links on a face have the same color. Condition on the complements of the eight classes and apply (3). Writing $Q_i=\mathbb E_a|\nabla_i(H_b-H_a)|^2$ gives the lower bound $\sum_i Q_i/(72D)$.

For fixed $i$, the six opposite links $j(p)$ of its incident faces have no shared face with one another. Given all remaining links they are independent. In the derivative at $i$, each enters only through its own face. Before tangent projection the linear map on $j(p)$ multiplies lengths by $|b_p-a_p|$, by the quaternion norm identity. Conditioning and adding the six variances gives
$$
 Q_i\ge\frac{2}{D}\sum_{p\ni i}|b_p-a_p|^2.
$$
Indeed the projection onto the transverse input space and the projection onto the output tangent space leave at least two directions at full length. Sum over the four links of each plaquette to get (7).

At uniform real $a_p=\beta$ let $\bar m_p=\mathbb E_a\tau(U_p)$. The one-point quaternion mean is real by gauge invariance. Thus, for any twists $V_p\in SU(2)$, with $b_p=\beta V_p$,
$$
-\log\frac{Z(b)}{Z(a)}
\le\sum_p\left(\beta\bar m_p-\frac{2\beta^2}{9D^2}\right)
              (1-\tau(V_p)).
\tag{8}
$$
The Hessian at any interior coefficient array satisfies
$$
\operatorname{Var}_{P_a}\!\left(\sum_p\operatorname{Re}(u_p U_p)\right)
 \ge \frac{2}{9D^2}\sum_p |u_p|^2 .
$$
Continuity extends this to the closed ball. In particular the covariance loss in (8) remains of order one per unit defect as $\beta\to\infty$.

The same counting gives a bound for boundary faces of a Wilson box. Keep only the faces with **two or more** integrated links, with one consecutive arc of fixed boundary factors changed on each of them. The coefficient is the product of those factors, after cyclic relabeling. A variable link on a changed face has at least one other variable on that face. Keep one at a time for the conditional variance, average over the six possible faces through that link, and use that two links share at most one face. The coefficient in (7) becomes $1/(108D^2)$, using at least two links per changed face. Unchanged interactions and arbitrary fixed exterior fields are allowed provided every one-link tilt still has norm at most $6\beta$. The estimate compares changes in the prescribed boundary products. Their squared norm is not the minimized filling energy in the [second integration](../wilson_second.md).

## 4. What is still needed

The inequality for $\Delta_n$ is uniform in $n$. An exponential decay in $n$ would require a further argument. For instance, as $n$ grows the diagonal law approaches the ground-state density at fixed spatial volume, and its own relative entropy in (5) need not go to zero. The local positive correction does not by itself estimate the difference between the excited and vacuum responses at the running coupling.

### Numerical checks

The [independent calculation](../../../ym/experiments/shifted_information.py) checks (3) against the Bessel formula, the two-sided mixed tensor at the flat bond for $SU(2)$ through $SU(6)$, and (4)–(5) on one spatial ring of four links. On that ring the time step in the character basis has diagonal entries $(I_j(\beta)/I_1(\beta))^4$, $j\ge1$. Interior spatial weights have matrix $e^{-\beta}(I_{|j-k|}(\beta)-I_{j+k}(\beta))$. These follow from convolution around the ring and the sine formula for characters. The output shows directly how the diagonal relative entropy stays positive when the normalized contrast becomes small. The two character truncations and Haar quadratures are diagnostics. Tiny negative outputs below $10^{-15}$ are roundoff.
