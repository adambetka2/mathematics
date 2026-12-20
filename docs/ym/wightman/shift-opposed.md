# Summing the electric derivatives at a single time

[One-slice prediction](../../quantum/zero-response.md) · [Conditional stars](../../quantum/star-response.md) · [Gaussian bridge](../../quantum/gaussian-bridge.md) · [Signed Hessian](shift-signed.md) · [Lean](../../../ym/lean/ym_mass_gap/shift/opposed.lean)

Let $Y,X,Z$ be three slices in that order, in the stationary, finite spatial volume, infinite time Wilson chain in temporal gauge. Use the actual vacuum transform $P$ of the bare transfer and its stationary marginal $\nu$. For a real square integrable $f$ put
$$
      g=P f,\qquad
      \Delta(f)=\|f\|_\nu^2-\|P f\|_\nu^2,\qquad
      Q(g)=\inf_{u=u(Y,Z)}\|g(X)-u\|^2 .
$$
Here $Q$ permits an arbitrary predictor of the middle value. It is at most $\Delta(g)\le\Delta(f)$ by using just one neighbor. Write $n$ for the number of spatial links. Count every axis of every link, without dividing by the volume.

**Bounds.** At spatial couplings between $0$ and $s$ and temporal coupling $t$ the quaternion realization gives, with $M=16s+2t$,
$$
 \boxed{\quad
   \sum_e \big(\mathbb E_\nu |D_e g|^2\big)^2
     \le 18t^2\max(1,M)\Delta(f)\,Q(g).
 \quad}                                                        \tag{1}
$$
In particular on any $r$ links the sum of squared derivatives is at most $3t\sqrt{2r\max(1,M)}\,\Delta(f)$. This estimates **all** the angular and collective modes of the derivative *after* propagation on the original slice. The same assertions hold with fixed group-dependent constants for any of the compact matrix groups here. There is no spatial invariance or gauge invariance requirement.

For the isotropic fundamental $SU(2)$ theory at $\beta\ge1$ there is an improvement for $f=P u$ with $\Delta(f)>0$,
$$
 \boxed{\quad
   \|D P f\|_\nu^2\le C\beta
      \sqrt{n+\log(\|u\|_\nu^2/\Delta(f))}
      \sqrt{\Delta(f)\,Q(P f)} .
 \quad}                                                        \tag{2}
$$
It uses the actual Wilson transfer on neighboring slices, including the spatial potential. In particular for a unit eigenstate with eigenratio $\lambda\ge1/2$ and $\lambda<1$,
$$
 \|D f\|_\nu^2 \le C\beta(1-\lambda^2)
      \sqrt{n+\log(1/(1-\lambda^2))}.
$$
For $n=O(a^{-3})$ and $1-\lambda=O(a)$ this still allows $O(\beta a^{-1/2})$. The square root of the number of links in (1) is sharp for an arbitrary law on the two outside slices coupled to the middle by Wilson factors, even at fixed $t$. Section 5 gives an example and its limitation.

## 1. Conditional difference of two forces

Use normalized Haar and write the conditional density of $X$ given $Y,Z$ as proportional to
$$
        e^{-S},\qquad S=V(X)-B(X,Y)-B(X,Z),\qquad
        B(X,Y)=t\sum_e X_e\cdot Y_e .
$$
Here $V$ is the spatial Wilson action including the couplings. Conversely given $X$ the variables $Y,Z$ are independent with the same transition law, whose dependence on the input is through $B$ and a normalizing denominator. These are exact conditional identities at every finite volume. Fix **one** unit angular velocity per link, let $D_i$ be its derivative, and set
$$
    b_i=\tfrac12(f(Y)-f(Z))D_i(B(X,Y)-B(X,Z)).
$$
The angular velocity is fixed in a left multiplication frame. In particular different derivatives commute. The two facts used together are
$$
       \mathbb E[b_i\mid X]=D_i g,\qquad
       D_j b_i=0\quad(j\ne i).                              \tag{3}
$$
The first follows by expanding the two independent draws in the covariance formula for the derivative. The second uses the locality of the temporal bonds. The predicted mean $g$ no longer occurs in $b_i$. Subtracting $g(X)$ in place of $f(Z)$ would spoil the second fact.

In the full path inner product the adjoint is $D_i^*=-D_i+D_i S$. For real weights $w_i$ put $A=\sum_i D_i^*(w_i b_i)$. A second integration by parts gives
$$
 \begin{aligned}
 \|A\|^2
 &=\sum_i w_i^2\|D_i b_i\|^2+
       \mathbb E\sum_{ij}w_i w_j b_i b_j D_iD_j S\\
 &\le \sum_i w_i^2(\|D_i b_i\|^2+M\|b_i\|^2).
 \end{aligned}                                                \tag{4}
$$
Indeed $[D_i,D_j^*]=D_iD_j S$ as a multiplication operator, and the term with $D_j^*D_i b_j$ vanishes for distinct links. The upper Hessian bound follows from the four unit factors of each spatial plaquette and four incidences at a spatial link, plus two single bonds. Every $u(Y,Z)$ is orthogonal to $A$. Thus
$$
 \left(\sum_i w_i\|D_i g\|^2\right)^2
  \le Q(g)\sum_i w_i^2(\|D_i b_i\|^2+M\|b_i\|^2).               \tag{5}
$$
Indeed the pairing on the left before squaring equals $\langle g(X)-u,A\rangle$. These identities hold first for smooth tests, then by approximation, since at a fixed cutoff the density and its derivatives are bounded and the density is strictly positive. More generally the outside variables can have an arbitrary reference probability law, with derivatives only in the middle variables.

In a quaternion circle the first and second velocities are orthogonal unit vectors. Their squared pairings with $Y_i-Z_i$ sum to at most four. Also $\mathbb E(f(Y)-f(Z))^2=2\Delta(f)$. It follows that
$$
        \|D_i b_i\|^2+M\|b_i\|^2\le 2t^2\max(1,M)\Delta(f).
$$
Take $w_i=\|D_i g\|^2$, cancel the sum of fourth powers if positive, then apply the triangle inequality in $\ell^2$ to the three choices of axis. This proves (1). In a fixed unitary representation with inner product $\operatorname{Re}\operatorname{Tr}/d$, the first and second velocities are uniformly bounded. The proof therefore gives $C t^2(1+s+t)$ as the coefficient in (1).

The Lean proof [`Opposed.simultaneous`](../../../ym/lean/ym_mass_gap/shift/opposed.lean) checks the general pre-Hilbert calculation from the adjoint law and upper commutator bound, vanishing cross derivatives, projected pairings and individual costs. The application to these smooth densities and the rest of this note are paper proofs.


## 2. Inserting a layer bounds the temporal force

We now specialize to the isotropic theory. Write
$$
      H(x,y)=\beta\sum_e(1-x_e\cdot y_e),\qquad
      A(x,y)=\beta\sum_e(1-(x_e\cdot y_e)^2).
$$
Thus the full squared gradient of $H$ in either argument is $\beta A$. The actual transfer, before its ground state transform, is
$$
       K(x,y)=e^{-V(x)/2-H(x,y)-V(y)/2}.
$$
Put $\chi=\int e^{-\beta(1-q_0)}dq$ for a unit quaternion with real coordinate $q_0$. The largest eigenvalue $\rho$ and normalized positive eigenvector $\psi$ obey
$$
 e^{-C n}\chi^n\le\rho\le\chi^n,\qquad
 P(x,dy)=\frac{K(x,y)\psi(y)}{\rho\psi(x)}\,dy,\qquad d\nu=\psi^2 dx .
$$
For the upper bound drop the potentials and use the exact row sum. For the lower bound test the normalized indicator of the product of balls of radius $\beta^{-1/2}$ at identity. Its squared integration factor divided by its squared norm is the volume of that product. Each ball has volume at least $c\chi$ by radial integration, $\chi\asymp\beta^{-3/2}$, and the total exponent costs at most $C n$ there. In particular for $f=P u$,
$$
      \int f^2 e^V\,d\nu\le e^{C n}\|u\|_\nu^2 .                \tag{6}
$$
This follows by canceling the output half weight in $K$ and using the same convolution upper bound.

For all $x,y$ there are absolute positive constants such that
$$
        P(x,dy) \le e^{C n+2 V(x)-c A(x,y)} P^2(x,dy).          \tag{7}
$$
To prove it use an intermediate $z$ starting at $x$ and moving a small fixed distance parameter $\epsilon$ along $-\nabla_x H(x,y)/\beta$ by the product exponential. Taylor's inequality along this geodesic gives
$$
 \begin{split}
 H(x,z)&\le \epsilon^2 A(x,y)/2,\\
 H(z,y)&\le H(x,y)-\epsilon A(x,y)+\epsilon^2 A(x,y)/2,\\
 V(z)&\le 2V(x)+C\epsilon^2 A(x,y).
 \end{split}
$$
The last estimate follows from the telescoping difference of each plaquette product, the triangle inequality and $1-\operatorname{Re}q=|1-q|^2/2$. Choose $\epsilon$ so the linear gain dominates all quadratic terms. Integrate the middle links over product balls of radius $\beta^{-1/2}$ about $z$. In the uniform law on those balls the linear Taylor term of the total action in normal coordinates averages to zero. The upper Hessian bound costs at most $C n$ in the remainder. Jensen's inequality gives a lower bound for $K^2(x,y)/K(x,y)$ of $\chi^n\exp(c A-2V(x)-C n)$. Dividing by $\rho$ yields (7). In particular
$$
        \mathbb E[e^{c A(X,Y)}\mid Y]\le e^{C n+2V(Y)} .       \tag{8}
$$
The insertion argument works also in a fixed compact group with the squared temporal derivative divided by $\beta$ as $A$, using its own ball volumes and uniform derivative bounds.

## 3. Passing the estimate across the middle slice

It would be insufficient to use (8) on the first bond alone. In (4) the factor $f(Y)^2$ can weight the force on the **opposite** bond $(X,Z)$. The following sign changes give an estimate with this weighting.

At fixed $Y,Z$ replace $X_i$ by $X_i'=-X_i$ wherever $X_i\cdot Y_i<0$, leaving the other links unchanged. Then
$$
 \begin{aligned}
 V(X')&\le 2V(Y)+C A(X,Y),\\
 H(Y,X')+H(X',Z)&\le H(Y,X)+H(X,Z)+2 A(X,Y).
 \end{aligned}
$$
Indeed, the sum of $\beta |X'_i-Y_i|^2$ is at most $2A(X,Y)$. The change in temporal cost on a flipped link is $2\beta X_i\cdot(Y_i+Z_i)\le 2\beta(1-|X_i\cdot Y_i|)$. For any fixed sign mask the map preserves Haar. Split into the masks and drop their restrictions after the change of variables. In the conditional law of $X$ this proves
$$
 \mathbb E[\exp(V(X)-2V(Y)-C A(X,Y))\mid Y,Z]\le 2^n .         \tag{9}
$$
It is important here that the output of the map is costed by its full conditional density. No differentiation of a chosen mask is needed.

Normalize $\|u\|_\nu=1$. In the measure weighted by $f(Y)^2$ of total mass at most one, each of
$$
 V(Y),\quad c A(X,Y)-2 V(Y),\quad V(X)-2 V(Y)-C A(X,Y),
 \quad c A(X,Z)-2 V(X)
$$
has exponential integral at most $e^{C' n}$ by (6), (8), (9) and the Markov property for the last term. The letters $c,C,C'$ can be fixed common constants by decreasing $c$ and increasing the others. Some positive multiple of $A(X,Y)+A(X,Z)$ is a nonnegative linear combination of these four variables with sum of coefficients at most one, by successive substitution. Hölder now bounds its exponential integral by $e^{C' n}$. By reversal and the elementary square inequality we have for $d=(f(Y)-f(Z))^2$
$$
       \mathbb E\, d\, \exp[c'(A(X,Y)+A(X,Z))]\le e^{C'' n}.
$$
Since $\mathbb E d=2\Delta(f)$, Jensen in the probability law weighted by $d/\mathbb E d$ gives
$$
 \mathbb E\, d\, (A(X,Y)+A(X,Z))
       \le C\big(n+\log(1/\Delta(f))\big)\Delta(f).          \tag{10}
$$

## 4. The improved derivative estimate

For the common weights $w_i=1$ the cost in (5) satisfies
$$
 \begin{aligned}
   \sum_i\|D_i b_i\|^2&\le 2\beta^2 n\Delta(f),\\
   \sum_i\|b_i\|^2&\le \tfrac{\beta}{2}
        \mathbb E\,d\,(A(X,Y)+A(X,Z)).
 \end{aligned}
$$
Use (10), $M=18\beta$, then add the three choices of axis and undo the normalization. This proves (2). The bound remains true with $\Delta$ in place of $Q(P f)$ on the right, using $\Delta(P f)\le\Delta(f)$. A zero loss gives a constant $f$ by strict positivity.


## 5. A sharpness test for the argument using only the middle action

Take $n$ middle quaternion links, no spatial action and two outside signs $y,z=\pm1$ replicated on all $n$ links. Use joint density proportional to $\exp(t(y+z)S_n)$ relative to product Haar and independent fair signs, where $h_i=\operatorname{Re}X_i$ and $S_n=\sum h_i$. The signs are independent given $X$, and the law of $X$ given both signs is the product of the usual tilted spheres. With $f(y)=y$ one has
$$
     g=\tanh(t S_n),\qquad \Delta=\mathbb E[(y-g)^2]
       =1/\mathbb E_0 \cosh^2(t S_n),
$$
where $\mathbb E_0$ is product Haar. The middle density is proportional to $\cosh^2(t S_n)$. Hence
$$
 \frac{\mathbb E |Dg|^2}{\Delta}
     = n t^2\mathbb E_0\big[(1-h_1^2)\operatorname{sech}^2(t S_n)\big]
     \sim \frac32\sqrt{\frac{2}{\pi}}\,t\,\sqrt n
       \quad(t>0\ \text{fixed}).                             \tag{11}
$$
For the limit use the Fourier inversion convention with $1/(2\pi)$ on the inverse. The expectation is the integral with that factor of the product of three terms. They are the transform of $\operatorname{sech}^2(t x)$, $\mathbb E_0(1-h^2)e^{ikh}$, and $(\mathbb E_0 e^{ikh})^{n-1}$. At $k=0$ the first two are $2/t$ and $3/4$. The last factor uses $1-k^2/8+O(k^4)$ since $\mathbb E_0 h^2=1/4$. Scale $k=u/\sqrt n$ in a small fixed neighborhood, using a Gaussian majorant. Off that neighborhood the characteristic function has modulus uniformly below one, since $h$ has density $2\sqrt{1-h^2}/\pi$ on $[-1,1]$. The first factor is integrable by integrating twice by parts. The limiting Gaussian is $\exp(-u^2/8)$, giving (11). The loss here is exponentially small in $n$.

The [quadrature](../../../ym/experiments/shifted_opposed.py) uses the characteristic function $2J_1(k)/k$, weighted transform $6J_2(k)/k^2$ and transform $\pi k/(t^2\sinh(\pi k/(2t)))$. It also checks the one-link calculation directly by summing both signs and integrating the link. At $t=1$ the [recorded ratio](../../../ym/data/shifted-opposed.txt) after dividing also by $\sqrt n$ is $1.196797564$ for $n=65536$ against limit $1.196826841$.

The outside law in this example is artificial. It shows what one loses by using only the two conditional identities in (3) and the upper middle curvature. It says nothing against a stronger estimate in the stationary Wilson vacuum. In particular (6)–(10) used further temporal layers of precisely that vacuum.

