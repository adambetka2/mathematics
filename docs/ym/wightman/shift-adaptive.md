# Variations that depend on the whole Wilson field

[The covariant curl](shift-hodge.md) · [Zero energy at infinity](shift-threshold.md) · [Thermal test](shift-edge.md)

For scalar gradients and for low Witten one-forms the [two-plaquette argument](shift-bracket.md) now gives a shorter proof with explicit constants and **no concentration assumption**. The result here allows arbitrary configuration-space vorticity at the price of a moment budget.

The local inverse of the curl can be arbitrarily large on rare configurations. A low eigenvector of the weighted Laplacian is itself a function of the configuration. This note gives a uniform coercive estimate on the positive part of the Wilson second variation even with that dependence. The main ingredients are a change of **one** link, an elimination of the time equations, and an exclusion of sparse zero modes on stationary fields.

## 1. Statement

Use the isotropic Wilson torus, the faithful real trace metric and the left frames of [the one-form calculation](shift-hodge.md). The group is compact connected simple. In the rank argument only zero Lie algebra center is needed. Write $\mu=Z^{-1}e^{-\beta S}dU$, $B=1+\beta$ and
$$
 A_U h=(d_1 h,d_0^*h),\qquad
 N=\mathbb E\sum_x |h(x)|^2,\quad
 K=\mathbb E\|\nabla_U h\|_2^2,\quad
 D=\mathbb E\|A_U h\|_2^2.
$$
Here $h$ is a real one-form on the configuration manifold, recorded in four Lie algebra components per site. The connection in $K$ is Levi-Civita for the product of the fixed bi-invariant metrics. Differentiating just the left-frame coefficients gives an equivalent bound up to $C(K+N)$ in either direction. All derivatives can first be taken smooth and the estimates extended by approximation. Let $L$ be the even side in links, $L\ge\log(2+\beta)$.

**Claim with proof on paper.** For every finite $C_0,C_1>0$, there are $c>0$ and $\beta_0<\infty$ independent of volume so that for $\beta\ge\beta_0$,
$$
 \boxed{\quad K\le C_0 B N,\qquad
       L^4\sum_x\mathbb E |h(x)|^4\le e^{C_1 B}N^2
       \quad\Longrightarrow\quad \beta D\ge c N .\quad}              \tag{1}
$$
Neither translation invariance of $h$ nor independence from any links is assumed. The fourth-moment condition can be replaced by a specific local tightness condition given below. It excludes concentration of all the norm on clusters with unbounded total action. It is not asserted automatically for every low eigenform.

For a **gauge-invariant scalar** $f$ with $h=df$, $d_0^*h=0$ identically. Thus $\beta D$ in (1) is precisely the squared-differential contribution to the Wilson Hessian on $df$, averaged in the actual Gibbs measure.

One can also dispense with both hypotheses at the cost of explicit terms. For any $\epsilon>0$ and $a>0$ there is $C_{\epsilon,a}$ such that for sufficiently large $\beta$
$$
 N\le C_{\epsilon,a}\,\beta D+\frac{\epsilon}{B}K
        +e^{-aB}\left(L^4\sum_x\mathbb E |h(x)|^4\right)^{1/2}. \tag{2}
$$
Use (1) with $C_0=1/\epsilon,\ C_1=2a$ whenever neither of the last two terms already dominates $N$.

## 2. A limit seen from a large component

Suppose (1) fails. Take $\beta\to\infty$, normalize $N=1$ and assume $\beta D\to0$. Sample a configuration and a root $x$ with the probability
$$
                    |h(U,x)|^2\,d\mu(U)
$$
summed over $x$. Translate the root to zero and put $v(y)=h(U,x+y)/|h(U,x)|$. Its norm at zero is one. At any fixed offset $\mathbb E_{\rm root}|v(y)|^2\le1$. On every fixed box the second moment of $A_Uv$ is at most the number of sites times $D$. Take a subsequential law on the full lattice using tightness in the countable product of finite-dimensional spaces, with compact link values. Equivalently one can take finite-box limits by diagonal extraction. Almost surely the limit satisfies
$$
   |v(0)|=1,\qquad A_Uv=0,\qquad
   \sum_y (1+|y|)^{-6}|v(y)|^2<\infty .                    \tag{3}
$$
The last assertion follows by the second moment bound and monotone convergence. In particular growth is polynomial.

The limiting connection is stationary for the **unweighted** action. For any fixed root-relative link and one left generator $X$ on that link, integration by parts gives
$$
 \beta\sum_x\mathbb E|h(x)|^2(XS)^2
   =\sum_x\mathbb E\big[|h(x)|^2 X^2 S + 2(XS)\langle h(x),Xh(x)\rangle\big].
$$
The operator $X$ here depends on $x$, but $X^2S$ is bounded independently of it by the local stencil. The coefficient derivative cost in the sum is $O(B)$. Cauchy–Schwarz and absorption give $\sum_x\mathbb E|h(x)|^2(XS)^2=O(B^{-1})$. This holds also with $h(x+y)$ in place of $h(x)$ for any fixed offset $y$. The stationary equations are local continuous equalities, hence pass to the limit at every link.

Finally the limiting connection has **finite total action**. For any fixed box $Q$ the [chessboard estimate (6)](shift-walls.md#3-periodic-fields-at-the-given-couplings) gives
$$
 \Pr(S_{x+Q}>M)\le \exp\big(C_Q-\beta M/12\big).
$$
Cauchy–Schwarz on the joint site and field space bounds the probability seen from the root by $\exp((C_1 B+C_Q-\beta M/12)/2)$. Choose the same $M>12C_1$ for every fixed box. Pass to the limit on the open event $S_Q>M$, then increase the boxes. This is the only use of the fourth-moment condition. It suffices that total action on all fixed boxes in a rooted limit be almost surely finite. For example, it suffices that the supremum over fixed boxes of the limiting upper tails under the rooted laws tend to zero as $M$ tends to infinity.

## 3. Perturbing one link forces a rank bound

On **any** fixed translated box $Q=y+[-R,R]^4$ of lattice points let $A$ denote all seven equations per color on the box, taking inputs on the enlarged box $Q^+=y+[-R-1,R+1]^4$. Write $P$ for orthogonal projection onto their image in the equation space. The projection can be chosen measurably, for example by the limit of $AA^*(AA^*+\lambda I)^{-1}$ as $\lambda\downarrow0$. Its continuity in the connection is not required.

We first show for a single left derivative $\partial$ at any fixed link relative to the root that
$$
     \mathbb E_{\rm root}\|(I-P)(\partial A)v\|^2\longrightarrow0.       \tag{4}
$$
In this formula $A,P,v$ are on the approximating sequence. Write $H=h\sqrt{d\mu/dU}$ in the coefficient frame with respect to probability Haar. Use an $\ell^2$ sum over roots and an integral with respect to Haar, restricting $H$ to $x+Q^+$ for each root $x$. In this norm
$$
         \|H\|\le C_Q,\quad \|\partial H\|\le C_Q\sqrt B,\quad
         \|A H\|\le C_Q\sqrt D .
$$
The second bound uses the preceding integration by parts for the derivative of the square root of the density. Bounds on sums of derivatives of the coefficients follow directly from $K$. Translating the designated link by $e^{tX}$ for each root separately is an isometry for this norm. Write $A_t,H_t$ for the translates. Since $(I-P)A=0$,
$$
 \left\|(I-P)\frac{A_t-A}{t}H_t\right\|
             \le C_Q\sqrt D/|t|.
$$
The difference quotient of the finite matrix has a uniform $O(|t|)$ Taylor error. Also $\|H_t-H\|\le C_Q |t|\sqrt B$. Set $t=\delta/\sqrt B$. The upper limit of $\|(I-P)(\partial A) H\|$ is at most $C_Q\delta$ for every $\delta>0$. This proves (4). In particular even large derivatives of $h$ at the thermal scale are allowed.

Extract limits jointly for all the projections, which live in compact spaces. For $r_G=\dim G$ write $n=|Q|$, $n_+=|Q^+|$. The limiting subspace $W=\operatorname{ran}P_{\rm lim}$ satisfies almost surely
$$
  \operatorname{ran} A\subset W,\quad
  (\partial A)v\in W\quad\text{for every single-link derivative},\qquad
  \dim W\le 4r_G n_+ .                                         \tag{5}
$$
Indeed $(I-P)A=0$ passes to the limit and the rank bound on projections is closed. Use (4) and take a countable intersection for all translated boxes and all generators of a fixed basis. Linear combinations are free. The limiting image can be strictly larger than $\operatorname{ran} A$.


## 4. Time elimination and sparsity

Choose any coordinate as time. Write the equations as $A=(A_T,A_S)$ with the divergence and the three time curls in $T$, and the three purely spatial curls in $S$. Use the following $4r_G n$ columns for $A_T$.

* The outgoing time component at every site of $Q$.
* The three spatial components at every site of $Q+\hat t$.

This square submatrix is invertible. Setting all other inputs to zero, march in time from the first layer of $Q$. At each time the spatial components and entering time components are known. The equation $\sum_i(T_i^*-I)h_i$ determines the outgoing time component at every spatial position. Then $(T_t-I)h_j-(T_j-I)h_t$ determines the spatial components one layer later. Values in the spatial guard layer are zero. No periodic identification occurs in a fixed limiting box. Let $J$ be this solution operator. A forcing starting at time $s$ cannot change the spatial data at times $\le s$.

For $w=(w_T,w_S)$ put $Cw=w_S-A_S Jw_T$. By (5), projection onto the $T$ equations maps $W$ onto their full space and $W$ contains all $A Jw_T$. Thus
$$
      \dim C W = \dim W-4r_G n\le4r_G(n_+-n).                    \tag{6}
$$
In the last expression $C W$ denotes the image subspace.

Fix a spatial component $j$ and another spatial direction $i$. For each $y'\in Q$ with $y'-\hat i=x'\in Q$ and $v_j(y')\ne0$, vary the spatial link $(x',i)$ by $X$. The derivative of the spatial curl $ij$ at $x'$ is, up to sign,
$$
             [X,\operatorname{Ad}_{U_i(x')} v_j(y')].
$$
One can choose $X$ making this nonzero because the Lie algebra center is zero. All derivative contributions to the spatial curls are at $x'$. Its contributions to the other equations, including the divergence at $x'+\hat i$, have the same time as $x'$. The correction $A_S Jw_T$ has **zero** spatial curl up through that time. The resulting vectors in $C W$ are linearly independent. In any relation take the earliest time appearing, where the indicated nonzero entries occupy distinct sites. Remove that layer and proceed.

By (6) there are at most $4r_G(n_+-n)$ such sites. The missing boundary has size $O(R^3)$. Repeat with each choice of $j$, choosing a different time direction when necessary. We have proved on **every** translated box
$$
             \#\{y'\in Q:v(y')\ne0\}\le C(1+R)^3.              \tag{7}
$$
The argument uses the full set of seven equations. A rank count for an isolated determinant would miss the time elimination.

## 5. A stationary finite-action connection at infinity

We include the needed regularity estimate to cover arbitrary concentrations on a finite set and to avoid assuming uniform flatness of the original samples. Let $P_{ij}(x)$ be the elementary oriented plaquette based at $x$, running $i$ then $j$. Write $F_{ij}(x)$ for the orthogonal projection of $P_{ij}-I$ to the Lie algebra in the real trace metric. Thus $F_{ji}=-F_{ij}$. At infinity $|P_{ij}-I|$ is comparable to $|F_{ij}|$ since the chord tends to zero by finite action and the derivative of the projection at identity is the identity on the tangent space. Put $f(x)=(\sum_{i<j}|F_{ij}(x)|^2)^{1/2}$, so $f\in\ell^2$.

Stationarity gives $d_1^*F=0$ exactly. Indeed for paths $P,Q$ from the base to the tip running $ij$ and $ji$, the differential of $1-\operatorname{Re}\tau(P Q^{-1})$ in the left frame is $\langle F_{ij},(\dot P P^{-1}-\dot Q Q^{-1})\rangle=\langle F_{ij},(d_1 h)_{ij}\rangle$. Cyclicity of the trace gives the same projection for left and right derivatives.

On an elementary cube far enough out, compare the two reorderings $ijk\to jik\to jki\to kji$ and $ijk\to ikj\to kij\to kji$. Ratios of successive path products telescope, giving
$$
 P_{ij}(x)\,{}^{U_j(x)}P_{ik}(x+\hat j)\,P_{jk}(x)
 =
 {}^{U_i(x)}P_{jk}(x+\hat i)\,P_{ik}(x)\,{}^{U_k(x)}P_{ij}(x+\hat k)
$$
where the superscript means conjugation. Project the degree-one terms in the chords. All remaining terms are bounded by the sum of the squared nearby chords times a constant. This gives
$$
          |d_2 F(x)|\le C\sum_{|y-x|\le m} f(y)^2
$$
for a fixed stencil. In $d_2^*d_2+d_1d_1^*$ each diagonal two-form component is the covariant scalar Laplacian. This follows by expanding with alternating insertion and contraction of indices, using $(T_i-I)(T_i^*-I)=(T_i^*-I)(T_i-I)$. Mixed terms are signed commutators $[T_i,T_j^*]$, bounded as stencils by nearby square deviations. Acting on $F$ these too are bounded by a constant times the sum of nearby $f^2$. Apply the operator to $F$ using both equations, then use the triangle inequality for the norm of the eight transported neighbors. With positive scalar Laplacian $\Delta$ we get
$$
             \Delta f(x)\le C\sum_{|y-x|\le m'} f(y)^2.          \tag{8}
$$

Here is a short proof of $f(x)=O(|x|^{-2})$ from (8). Take a ball far out of radius $R$ equal to a quarter of the distance of its center to zero. Maximize $\ell(x)^2 f(x)$ there, where $\ell$ is distance to the boundary. At the maximum write $M=f(x)$ and $\ell=\ell(x)$. The case $M=0$ needs no estimate. Within radius $\ell/2$ of $x$ we have $f\le4M$. If $\ell^2 M$ is large, use a simple walk started at $x$, stopped at exit from radius $\ell/4$ or after $k=\lfloor\delta/M\rfloor$ steps, whichever is earlier. We are far enough out that $M$ is small, $k\ge\delta/(2M)$ and the entire stencil until stopping stays within radius $\ell/2$. For the walk, (8) gives
$$
  M\le C k^{-1}\|f\|_{2,\mathrm{ball}}
           +4M\,C k/\ell^2+C k M^2 .
$$
Indeed the no-exit terminal term is bounded by the $\ell^2$ norm of the unrestricted $k$-step kernel times the local $\ell^2$ norm. That kernel norm is $\le C/k$ in four dimensions by integrating the $2k$-th power of $|\tfrac14\sum_j\cos p_j|$, Gaussian near its two maxima on the frequency torus and exponentially small off them. The exit probability is at most $Ck/\ell^2$ by the second moment maximal inequality. The last term sums (8) before stopping. Take $\delta$ small, the putative $\ell^2 M$ large, and then the original ball far enough out for its $\ell^2$ norm of $f$ to be small. The right side becomes strictly less than $M$. Hence $\ell^2 M$ is bounded, proving the claimed estimate at the center.

## 6. Conclusion and the signed term

Use (3) in $A_U^* A_U v=0$ and express the one-form in incoming coordinates $u_i(y)=v_i(y-\hat i)$. The support bound (7) persists with a slightly enlarged box. As in [the one-form computation](shift-hodge.md#5-exponential-propagation-bound), the diagonal is the scalar covariant Laplacian with a separate shifted transport on each component, and the off-diagonal entries are on site in these coordinates. Their norms are bounded by nearby square deviations, hence $O(|y|^{-2})$ by section 5. The same rate holds for the curvature of the diagonal transports. The [zero-energy theorem](shift-threshold.md) excludes this nonzero polynomially bounded solution satisfying (7). This contradiction proves (1).

To see the content for the signed action, let $\mathcal W$ be the weighted Hodge Laplacian on configuration one-forms and $\kappa>0$ the Ricci constant of each group factor in the chosen metric. For a horizontal one-form, the [exact Wilson Hessian identity](shift-hodge.md#7-which-part-of-the-wilson-action-is-covered) and the weighted Bochner formula give
$$
 \langle h,\mathcal W h\rangle
   = K+\kappa N+\beta D+\beta\,\mathbb E\sum_p
                        \langle V_p-I,\ddot V_p\rangle .
$$
The entire Hessian has norm $O(B)$ by bounded incidence, so $\langle h,\mathcal W h\rangle\le N$ already gives $K\le C_0 B N$. For such forms satisfying the fourth-moment hypothesis, even if the Rayleigh quotient tends to zero, the $\beta D$ contribution is bounded below by $cN$. In particular the averaged signed term on any such sequence of nonzero near-zero modes must satisfy
$$
 \frac{\beta}{N}\mathbb E\sum_p\langle V_p-I,\ddot V_p\rangle
       \le -\kappa - K/N - c + o(1).
$$
This is a constraint on the cancellation required of the true interacting Hessian. It does not bound that negative contribution in the opposite direction. A uniform lower bound for the full weighted Laplacian or the physical transfer mass has not been obtained here.


## 7. An unconditional estimate on physical scalar gradients

The moment and derivative hypotheses on $h$ can both be removed for gradients, with errors involving only the scalar. Write $L_\mu=d_\mu^*d$ on functions, take $h=df$ for any real smooth gauge-invariant $f$, and put $J=\mathbb E|L_\mu f|^2$. For any fixed $a,C_L>0$ there is $c>0$ so that for all large $\beta$ and $\log(2+\beta)\le L\le e^{C_L B}$,
$$
  \boxed{\quad
   \beta\mathbb E\|d_1(df)\|_2^2+B^{-1}J
       \ \ge\ c\left(\mathbb E\|df\|_2^2-e^{-aB}\|f\|_\infty^2\right).
  \quad}                                                     \tag{9}
$$
This volume range includes the large-cutoff tail at each fixed period of the physical trajectory, with the same $C_L$ on all the tails. The torus can be arbitrarily large subject to the displayed relation. One may center $f$ by any constant.

In fact the weighted Bochner identity and the bounded stencil imply $K\le J+C B N$. If $J>BN$ or $N\le e^{-aB}\|f\|_\infty^2$, (9) holds with any $c\le1$. In the remaining case use integration by parts on the configuration manifold. For $Y=\mathbb E\|df\|_2^4$,
$$
   Y=\mathbb E f\, d_\mu^*(\|df\|_2^2df)
      \le \|f\|_\infty\,Y^{1/2}\big(J^{1/2}+2K^{1/2}\big).
$$
Hence $L^4\sum_x\mathbb E|h(x)|^4\le L^4 Y\le C L^4 B e^{aB}N^2$. This supplies the remaining hypothesis of (1). Gauge invariance kills the divergence in $D$ and proves (9).

There is also an $L^p$ version for any fixed $p>2$ with the same form of (9) and new constants. To verify tightness directly, fix a box $Q$ and use a smooth cutoff $\chi_x$ of $S_{x+Q}$ which is one above $M+1$, zero below $M$, takes values in $[0,1]$ and has $\|d\chi_x\|_2\le C_Q$. Then
$$
 \mathbb E |h(x)|^2\,1_{\{S_{x+Q}>M+1\}}
 \le \mathbb E\chi_x\|df\|_2^2
 =\mathbb E f(\chi_x L_\mu f-\langle d\chi_x,df\rangle)
 \le \|f\|_p (J^{1/2}+C_Q N^{1/2})
       e^{(1/2-1/p)(C'_Q-\beta M/12)}.
$$
After summing over $x$ and dividing by $N$, take $M$ large enough depending on $a,p,C_L$ only. Under $J\le BN$ and $N>e^{-aB}\|f\|_p^2$ the result tends to zero for every fixed $Q$. Section 2 then applies without any fourth moment of $h$. This extension avoids a supremum bound on the normalization of a lattice observable.

