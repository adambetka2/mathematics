# How much interaction survives when the other means stay fixed?

[Physical interpretation](interactions.md) · [Uniform estimates and mirrors](vacuum-control.md) · [Lean kernel algebra](../../quantum/lean/gromov/quantum/interactions/strip.lean) · [Lean decay bound](../../quantum/lean/gromov/quantum/interactions/decay.lean) · [Exact calculation](../../quantum/experiments/interactions.py)

**Paper proof for review.** Use the [same continuous-time $SU(2)$ Hamiltonian](vacuum-control.md), in electric units, with uniform background $b$. Let $p_j$ be the $xy$ face based at $(j,0,0)$. Take $1\le d<N/2$ so that the shorter path from $p_0$ to $p_d$ is unique. In the free experiment all other **sources** stay fixed. In the constrained experiment all other **means** stay fixed. We ask how the mean at $p_d$ changes per unit extra source at $p_0$.

At each fixed $d$ as $b\to0$, uniformly in the allowed even volumes,
$$
 6\chi_{0d}=c_d b^{2d}+O_d(b^{2d+2}),\qquad
 6 S_{0d}=h_d b^{2d}+O_d(b^{2d+2}).
$$
We derive $c_1=h_1=1/351$, $0<h_d<c_d$ for $d>1$ and
$$
 \boxed{\quad h_2/c_2=2349/4909,\qquad
 0<h_d/c_d\le\tfrac13(7/10)^{d-3}\quad (d\ge3).\quad} \tag{1}
$$
This compares the leading coefficients and keeps the order of limits explicit.

## 1. Which virtual processes can reach the second face?

Use independent variables $b_p$ before taking the uniform background. A nonzero Taylor monomial of the vacuum energy has connected support and every link is used an even number of times, counting multiplicity. These facts and absolute convergence are proved in [the source estimate](vacuum-control.md#locality-of-an-exact-correction). For related methods see the [linked-cluster vacuum construction](https://arxiv.org/abs/hep-lat/9212025).

Call a face containing the $x$ direction longitudinal. A cut at $x=j+1/2$ meets longitudinal faces in a multigraph of transverse edges. The degree at each transverse vertex counts uses of the corresponding $x$ link and is even. Each occupied cut therefore consumes at least two faces. At equality the two transverse edges coincide, so the same longitudinal face occurs twice.

A connected support touching $p_0,p_d$ occupies at least $d+1$ cuts, including both endpoint cuts. The route around the other side needs $N-d+1$. Thus the energy degree is at least $2d+2$. At equality no transverse-only face remains, and successive doubled faces must share a link. Their transverse edges must agree. The **only** minimal monomial is
$$
 -C_{d+1}\prod_{j=0}^d b_{p_j}^2 .
$$
Taking two derivatives at the endpoints gives $c_d=24 C_{d+1}$. The sign and nonvanishing of $C_{d+1}$ are established below.

**Which intermediate controls can enter at this order?** In $6\chi=I+R$ every entry of $R$ starts at degree at least two. The Neumann expansion of the constrained response contains products of $R$ along chains of marked faces. The following count prevents unmeasured detours from contaminating the calculation.

For two distinct marked faces $p,q$, let $\delta$ be the circular distance in $x$ of their centers, which can be a half integer. Let $l$ of the two marks be longitudinal. A connected monomial touching them occupies at least $\delta+l/2$ cuts. Indeed a connected proper interval of occupied cuts must include both half widths for longitudinal endpoints and reach the vertex layers of the transverse endpoints. A full winding also satisfies the inequality. There are additionally at least $2-l$ transverse occurrences. The degree after differentiation is therefore at least $2\delta$. Equality spends exactly two faces on every occupied cut. Any remaining transverse occurrences would have to be a closed mod-two surface on their own, impossible for one or two distinct faces. Hence equality requires two longitudinal marks on a straight doubled strip. For identical marks the residual entry of $R$ has strictly positive degree and the displacement is zero.

In a product along a chain the sum of circular distances is at least $d$. Equality at total degree $2d$ therefore means strictly advancing along the unique shorter row. In particular adjusting *every other face on the lattice* and adjusting just the $d-1$ internal row faces give identical leading coefficients. Higher orders can distinguish the experiments.

## 2. Integrate the fluctuations of a single shared link

For $n$ consecutive faces set all other controls to zero. On a time interval of length $T_0$ start each spatial link at Haar and evolve it independently by the heat generator $\Delta_e$. The positive boundary amplitude is
$$
 Z_{T_0}=\langle1,\exp[-T_0 L(\mathbf b)]1\rangle
 =\mathbb E\exp\left(\sum_i b_i\int_0^{T_0}P_i(t)\,dt\right),\qquad
 -e(\mathbf b)=\lim_{T_0\to\infty}\frac{\log Z_{T_0}}{T_0}.
$$
The path formula follows directly by time slicing and bounded convergence. Taking a fixed Taylor coefficient commutes with the limit at this finite graph. For example, the unit-time semigroup is operator analytic under bounded complex perturbations. At zero its top eigenvalue one is simple and the rest lies in a strictly smaller disk. On a small complex polydisk a Riesz projection separates the continued eigenvalue. For integer $T_0$ the rest of the power is exponentially smaller by a fixed contour, and the overlap with $1$ stays near one. The analytic logarithm per unit time converges locally uniformly there. This argument needs no volume-independent complex neighborhood.

Each face has an unshared edge parallel to the row, so odd multiplicities vanish by a link sign. For the coefficient of $\prod_i b_i^2$ put its two insertion times in increasing order and denote their interval by $I_i$ of length $a_i$. The ordering cancels $2!$.

Each of the two opposite horizontal edges is private. For one face write the trace as $P(A B C^{-1} D^{-1})$ with $A,C$ private and $B,D$ transverse. Conditional expectation on the two private links at the earlier time replaces the two later matrices by the earlier ones times $e^{-3a_i/4}$ each. Haar integration at the earlier time gives
$$
 \tfrac14 e^{-3a_i/2}
 P(B_{\rm early}^{-1} B_{\rm late})\,
 P(D_{\rm early}^{-1} D_{\rm late}) .
$$
For instance, for Haar $A$ the integral of $P(AU)P(AV)$ is $P(U^{-1}V)/4$. Averaging conjugation by $C$ replaces a matrix by its half trace times the identity. This explains why the two remaining transverse factors separate even at an interior face.

On an unshared transverse link the expectation is $e^{-3a_i/4}$. On a common link with two intervals $I,J$ of overlap length $u$, divide by the product of those two individual expectations. The result is
$$
 f(u)=\tfrac14e^{3u/2}+\tfrac34e^{-u/2},\qquad g(u)=f(u)-1 .
$$
To see this, integrate the increments outside the overlap first. Independent heat increments contribute their scalar means, including for nested intervals. The common increment $U$ contributes $\mathbb E P(U)^2=(1+3e^{-2u})/4$ since the tensor square splits into singlet and adjoint. Dividing by $e^{-3u/2}$ gives $f$. Thus $g(0)=g'(0)=0$ and $g''(u)>0$.

## 3. Take the connected part exactly

The weight of a set of intervals is the product of $e^{-3a_i}/4$ per face and $1+g(u)$ on each shared edge of the row. Expand the edge factors. Every graph weight factors over its connected components, including the integrations over times. In the coefficient under consideration one may work with $z_i=b_i^2$ and $z_i^2=0$. Exponentiating the sum of connected weights gives the full series in this algebra, since the factorial cancels the orderings of the components. Taking the logarithm selects exactly connected graphs. On the row every single bond must be present.

Divide by $T_0$ and retain the interval lengths and the successive differences of start times. For fixed relative positions the allowed global translation length divided by $T_0$ tends to one and is at most one. Since the chain is a tree, the relative time integrals factor. With $a,b'$ two lengths, one bond gives
$$
 \begin{aligned}
 K(a,b')&=\int_{\mathbb R}
      g\big(|[0,a]\cap[x,x+b']|\big)\,dx\\
 &= |a-b'|g(m)+2\int_0^m g(u)\,du\\
 &=\int_0^\infty(a-u)_+(b'-u)_+g''(u)\,du,\qquad m=\min(a,b').
 \end{aligned}
$$
The final identity follows by integration by parts twice. The bound $K(a,b')\le(a+b')e^{3m/2}$ and $m\le(a+b')/2$ leave integrable polynomial times exponential decay after multiplying all $e^{-3a_i}$. This justifies dominated convergence. Consequently
$$
 C_n=\int\prod_{i=1}^n\frac{e^{-3a_i}da_i}{4}
                     \prod_{i=1}^{n-1}K(a_i,a_{i+1})>0 .
 \tag{2}
$$
The measures in (2) are on positive lengths. In particular $C_1=1/12$ and $C_2=1/8424$. As an independent check, two shared spins give energies $9/2$ and $13/2$ with weights $1/4,3/4$. The connected fourth-order energy magnitude for that pair is
$$
 \frac1{36}\left(\frac{1/4}{9/2}+\frac{3/4}{13/2}-\frac16\right)=\frac1{8424}.
$$
The subtracted term is propagation on disjoint links. To obtain the complete fourth order, take $W=\sum b_pP_p$, $R_0=T^{-1}\Pi$ on the complement of the Haar constant. Expanding the normalized-by-overlap eigenvector gives
$$
 e_4=\langle W,R_0 W\rangle\|R_0 W\|^2
       -\langle \Pi(W R_0 W),R_0\Pi(W R_0 W)\rangle .
$$
Here products inside $\Pi$ are pointwise. $R_0 W=W/3$. For one face $P_p^2-1/4$ has squared norm $1/16$ and energy eight. Its coefficient is $1/432-1/1152=5/3456$. Four distinct faces cannot close. Hence
$$
 e_2+e_4=-\sum_p b_p^2/12 +\frac5{3456}\sum_p b_p^4
              -\frac1{8424}\sum_{\{p,q\}:\ p\sim q}b_p^2 b_q^2 .
$$
The last sum is over unordered pairs. The negative sign agrees with the [arbitrary-strength pair argument](interactions.md#3-two-faces-sharing-one-link-at-arbitrary-strength).

## 4. Remove the response of the intermediate means

Normalize the length law to $\mu(da)=3e^{-3a}da$. Introduce
$$
 \nu(du)=g''(u)\,du/12
 =\left(\tfrac3{64}e^{3u/2}+\tfrac1{64}e^{-u/2}\right)du .
$$
With $a$ drawn from $\mu$, let $m(u)=\mathbb E(a-u)_+$ and $F(u,v)=\mathbb E[(a-u)_+(a-v)_+]$. Direct integration gives
$$
 m(u)=e^{-3u}/3,\qquad F(u,v)=e^{-3\max(u,v)}(2/9+|u-v|/3).
$$
Use $A$ for the integral operator with kernel $F$ on $L^2(\nu)$. Each endpoint in (2) contributes $m$, each internal face contributes $F$, and each bond has measure $\nu$. Since $c_d=24 C_{d+1}$,
$$
 c_d=2\langle m,A^{d-1}m\rangle_\nu .
$$
The Gram representation by the functions $(a-u)_+$ gives $A\ge0$. The integral of the diagonal is $1/126$, so $A$ is trace class. Explicitly the operator mapping a function of $u$ to its integral against $(a-u)_+$ is Hilbert–Schmidt with squared norm $1/126$.

Now expand the Schur complement from [the prescription experiment](interactions.md#what-is-the-price-of-keeping-a-reading-fixed). By §1 only ordered cuts of the straight strip contribute to its leading mixed term. Each extra cut introduces a minus sign. Grouping by the first cut, or equivalently the last one, gives
$$
 h_d=c_d-\sum_{i=1}^{d-1}h_i c_{d-i}.
$$
Each cut replaces one interior factor $F(u,v)$ by $2m(u)m(v)$. The two arises because the normalization is $6\chi=I+R$, with each uncut segment carrying the factor two. Hence for $B=A-2|m\rangle\langle m|$,
$$
 h_d=2\langle m,B^{d-1}m\rangle_\nu .
$$
If only some intermediate means are fixed one makes this replacement by $F-2mm$ at those sites alone, leaving $F$ elsewhere. Off-row constraints cannot alter the lowest order.

The decisive sign is pointwise. For $u,v>0$,
$$
 0< F(u,v)-2m(u)m(v)< F(u,v)
$$
since $\max(u,v)<u+v$. This proves strict positivity at every distance and strict attenuation whenever an interior reading is held fixed. It does **not** require $B$ to be positive semidefinite. [Lean](../../quantum/lean/gromov/quantum/interactions/strip.lean) checks the first-cut product identity and strict integrand comparison.

## 5. Bound the ratio at all distances

The [exact rational calculation](../../quantum/experiments/interactions.py) gives
$$
 c_1=1/351,\qquad c_2=4909/315394560,\qquad
 c_3=41237423/430021558886400 .
$$
In the length representation these numbers can be computed by starting with $f=1$, repeatedly integrating $K(a,b')f(b')e^{-3b'}db'/4$ and taking twice the $\mu$ mean after each iteration. For example after one iteration the function is
$$
 a/84-13/1764+e^{-3a/2}/144+e^{-7a/2}/2352 .
$$
Every step preserves finite sums of linear polynomials times exponentials of half-integer rates. Subtracting twice the mean after each iteration gives the constrained sequence. It agrees with the recurrence, including $h_2=29/3893760$ and $h_3=117397127/3870194029977600$.

For the free kernel square integrate over $v=u+x$, $u,x\ge0$ and double. With $(\lambda_i,r_i)=(3/2,3/64),(-1/2,1/64)$ and $s_j=6-\lambda_j$ this gives
$$
 \|A\|_{\rm HS}^2=\sum_{i,j}
 \frac{2 r_i r_j}{6-\lambda_i-\lambda_j}
 \left(\frac4{81s_j}+\frac4{27s_j^2}+\frac2{9s_j^3}\right)
 =\frac{703}{17248140}.
$$
Expanding the square of $B$ gives
$$
 \|B\|^2\le\|B\|_{\rm HS}^2
  =\|A\|_{\rm HS}^2-2c_2+c_1^2=\frac{19589}{1103880960}.
$$
Set $a=61/10000$. We have $\|B\|<(7/10)a$, $c_3/c_2>a$ and $h_3/c_3<1/3$. The positive operator $A$ has log-convex moments by Cauchy–Schwarz. Therefore $c_{3+n}\ge a^n c_3$. On the other hand
$$
 |h_{3+n}|=2|\langle Bm,B^n Bm\rangle|\le\|B\|^n h_3 .
$$
This proves (1). [Lean proves this implication](../../quantum/lean/gromov/quantum/interactions/decay.lean) for arbitrary operators with the listed hypotheses.

## Verification

Run from `math` with Lean, NumPy and SciPy installed.

```sh
lake build +gromov.quantum
./verify.sh interactions
uv run python -B quantum/experiments/interactions.py
```

* [The audit](../../quantum/lean/gromov/quantum/interactions/audit.lean) lists 26 theorem roots. The [statement checks](../../quantum/lean/gromov/quantum/interactions/statement_audit.lean) expose the hypotheses.
* [The calculation](../../quantum/experiments/interactions.py) uses fractions for the coefficients through separation 12. An independent algorithm integrates the ordered time endpoints before integrating lengths. For each bond expand $g$ as three exponentials, including the constant. Reject orders with nonoverlapping neighbors. Integrating each gap between successive endpoints gives the reciprocal of three times the active count minus the sum of active bond exponents. Summing all orders and channel assignments agrees through six faces. This checks evaluation of the interval integral. Both algorithms use the heat-flow reduction.
* The [two-face numerical test](../../quantum/data/interactions.txt) instead uses the variational principle. Orient both loops from the shared edge and use $x=P(X),y=P(Y),z=P(XY^{-1})$. Under Haar $X,Y$ are independent. In the polynomial basis use $\Gamma_{ii}=(1,1,3/2)_i(1-x_i^2)$, $\Gamma_{xy}=(z-xy)/4$, $\Gamma_{xz}=3(y-xz)/4$, $\Gamma_{yz}=3(x-yz)/4$ where $x_i$ ranges over $x,y,z$. These follow from the common left rotation and the three private edges per face. Integrate the monomials by the Haar quaternion moments, then solve the generalized eigenvalue problem at degrees six and eight. The isolated faces use 32 characters. The change with degree is a convergence check, not a certified error estimate.
* The weak response equation, variational gap equivalence, quadratic comparisons, contraction implication, mirror algebra and moment comparisons are formal results. Heat flow, the lattice Fourier and graph arguments, analytic inversion, the realization of the integral kernels and the passage to their moments are on paper. There is no priority claim or continuum construction.
