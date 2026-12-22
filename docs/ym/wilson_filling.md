# The cost of integrating a four-dimensional Wilson box

Paper proof for review. The calculation estimates the **signed** response after integrating interacting links. In particular it controls the covariance subtracted from the second derivative of the Wilson action. It extends the [single column calculation](strand_cost.md) in a different geometry. All four dimensions of the region integrated here can grow. Boundary data may fluctuate in all four directions.

## Result

Let the box be the integer points of $[0,R]^4$, $R\ge2$. Fix a compact connected simple matrix group with a faithful unitary representation of dimension $d$. Use the metric induced by normalized Hilbert–Schmidt norm. Take one copy of each elementary square, with $1/4\le c_p\le 1$, and write

$$
 S(U)=\tfrac12\sum_p c_p\|I-U_p\|^2,\qquad
 E(Y)=\min_{U|_{\partial}=Y}S(U),\qquad
 F(Y)=-\frac1\beta\log\frac{\int e^{-\beta S(Y,X)}dX}
                                    {\int e^{-\beta S(I,X)}dX}.
$$

The boundary consists of all links lying in a boundary hyperplane. Integrate every other link with probability Haar measure. Constants below can depend on the fixed group and representation. For $\beta\ge C R^{12}$, **every** boundary field satisfies

$$
 \boxed{\displaystyle |F(Y)-E(Y)|\le \frac{C R^{12}}{\beta}\big(1+\log(\beta/R^{12})\big) E(Y).} \tag{1}
$$

There is no additive error, including for fields arbitrarily close to flat. In a tree gauge described below write $y=\log Y$ and
$q(h)=\min_{z|_{\partial}=h}\sum_p c_p|(dz)_p|^2$ for the linear filling energy. Here $dz$ is the oriented plaquette sum. On $q(y)^{1/2}\le c R^{-4}$ one has

$$
 \boxed{\displaystyle |D^2(F-E)_y[h,h]|\le \frac{C R^{12}}{\beta}q(h),
 \qquad \tfrac12 q(h)\le D^2 E_y[h,h]\le 2q(h).} \tag{2}
$$

Derivatives use boundary logarithms, with tree entries held at zero. The inequality includes all linear combinations of boundary variations, with no count of active links. The small constant $c$ and large constant $C$ can be chosen uniformly.

For an exact tiling of the periodic Wilson lattice by these boxes give a face contained in $j$ boxes weight $1/j$ in each, with $j\in\{1,2,4\}$. Every plaquette with a free link belongs to just one box. Conditional on the walls the integrals factor. Thus (1) holds for the **entire** marginal negative log density divided by $\beta$, relative to identity, with $E$ the minimum total action given the walls. The error coefficient is unchanged even on arbitrarily large tori. No smoothness assumption on the actual wall sample enters this comparison.

## 1. Tree estimate

Fix the origin. On the boundary use the following paths. A vertex with a zero coordinate uses increasing coordinate order. At a vertex with no zeros choose the largest index $j$ such that another coordinate is $R$. Run first to the vertex with coordinate $j$ reset to zero in increasing order, then along $j$. Prefixes are consistent because the other coordinates stay fixed on this last run. This gives a boundary spanning tree. Attach each interior point along coordinate four from the lower wall. Gauge the tree to identity. Boundary gauge changes preserve the integral by changing variables on interior links. With fixed boundary, the interior attachments can be gauged to identity by interior transformations alone. Successive Haar translations from the roots remove the tree variables with unit mass.

Each path is a concatenation of at most four coordinate runs, with no direction repeated. For a positive edge, append it to the path to its tail. Sort this extended path and the path to its head into increasing order by interchanging adjacent runs. Each interchange sweeps a coordinate rectangle. There are boundedly many rectangles, each using at most $R^2$ distinct plaquettes. Telescoping products and unitarity, then Cauchy–Schwarz on each rectangle, give

$$
 \max_e\|I-U_e\|\le CR\sqrt{S(U)} .
$$

The linear argument gives, for tree-zero link arrays and $|z|_D^2=\sum_p c_p|(dz)_p|^2$,

$$
 \|z\|_\infty\le CR |z|_D,\qquad \|z\|_2\le CR^3 |z|_D. \tag{3}
$$

In particular $|\cdot|_D$ is a norm, including on the space of free variations. If $S(U)\le c R^{-8}$ the principal local logs $a_e$ exist. The group estimate gives the same two bounds for $a$ with $\sqrt S$ on the right. Expanding each face to first order gives
$\|da\|_{2,c}\le\sqrt{2S}+C\|a\|_\infty\|a\|_2$, hence $|a|_D\le C\sqrt S$.
Conversely for $|a|_D\le c R^{-4}$, $S(\exp a)\asymp |a|_D^2$.

## 2. Integrating the large fields

Let $m$ be the number of free links after tree fixing, $D_0=m\dim G\le C R^4$, and $Z_Y(t)=\int e^{-tS(Y,X)}dX$. For $t\ge1$,

$$
 e^{-tE(Y)-C R^4} t^{-D_0/2}\le Z_Y(t)
 \le e^{C R^4} t^{-D_0/2}. \tag{3a}
$$

For the lower bound vary each free link about a minimizer by a ball of radius $t^{-1/2}$ times a small constant. The linear term vanishes. Bounded second derivatives per face and bounded incidence bound the action increase by $C m/t$.

For the upper bound select exactly $m$ faces in triangular order. First determine the free links parallel to axes 1–3 in increasing fourth coordinate up to $R-1$, using the corresponding vertical face from the previous layer. Earlier vertical links are fixed by the tree or the wall. The only remaining free links run from level $R-1$ to $R$ in direction four. Traverse their bases in increasing first coordinate from the side wall, using a $(1,4)$ face at each step. Each selected face contains one new variable exactly once, with all others already known. Discard the remaining nonnegative costs. Reverse integration costs at most $C t^{-\dim G/2}$ per link, by Haar invariance and quadratic growth of $\|I-U\|^2$ near its unique minimum. Faithfulness is used here.

Writing $\mathbb P_Y$ for the conditional law at $\beta$, (3a) gives

$$
 \mathbb P_Y(S\ge u)\le \exp(CR^4+\beta E(Y)-\beta u/2).
 \tag{4}
$$

For $E(Y)\ge c_0 R^{-8}$ put $\eta=R^4/(\beta E(Y))$. The maximum action is $O(R^4)$, so take $\eta$ up to a fixed factor larger if necessary to ensure $\eta\beta\ge1$. Increasing the threshold constant on $\beta/R^{12}$ ensures $\eta\le1/2$. Factor out $\exp(-(1-\eta)\beta E)$ and use (3a) at $\eta\beta$. The result and the two estimates at identity give
$$
 |F(Y)-E(Y)|\le C\frac{R^4}{\beta}
 \big(1+\log(\beta E(Y)/R^4)\big).
$$
Divide by $E(Y)$ and use that $(1+\log u)/u$ decreases for $u\ge1$. This proves (1) throughout this region without assuming an isolated or nondegenerate minimizer. The small fixed $c_0$ is chosen at the end.

## 3. Curvature of the conditional integral

Put $K=R^4$ and write $s(a)=S(\exp a)$. All derivative norms in this section use $|\cdot|_D$. In a ball $|a|_D\le c_1/K$ one has

$$
 \tfrac12 I\le s''\le 2I,\qquad
 \|s'''\|\le CK,\qquad \|s^{(4)}\|\le CK^2. \tag{5}
$$

To see the powers, put $P_p=\sqrt{c_p}(I-U_p)$, so $s=\|P\|_2^2/2$. For derivatives of order $j=2,3,4$ the norm into the face $\ell^2$ space is at most $C R^{j+2}$ by (3), taking one input in $\ell^2$ and the others in $\ell^\infty$. Each face has four factors and each link occurs boundedly often. Since $P'(0)$ is isometric, $\|P'\|\le C$ and $\|P\|_2\le C|a|_D$ in the ball. The product rule proves (5) after shrinking $c_1$.

Let $q(y)^{1/2}\le c_2/K$ with $c_2$ much smaller than $c_1$. Exponentiating the least linear extension gives $E\le C q(y)$. By §1 *every* minimizer lies within $C c_2/K$ of zero. Strict convexity on this ball gives uniqueness in the chosen tree gauge. Invertibility of the free Hessian gives smooth dependence of the minimizing array $a_*(y)$ by the implicit function theorem. For boundary direction $h$, let $z=Da_*[h]$. Differentiating stationarity gives

$$
 s''(a_*)[z,v]=0\quad(v|_{\partial}=0),\qquad
 D^2E_y[h,h]=s''(a_*)[z,z]=\min_{u|_{\partial}=h}s''(a_*)[u,u]. \tag{6}
$$

This proves the classical part of (2) and $|z|_D\le 2\sqrt{q(h)}$. The following calculations use $q(h)=1$ by homogeneity.

In the free links use logarithms $x$ and denote by $w$ the array $x-x_*$ extended by zero on the boundary. Choose $\rho=c_3/K$ small compared with $c_1/K$ and large compared with $c_2/K$. On $B=\{|w|_D\le\rho\}$ let $J$ be the log density of product Haar in the free exponential coordinates, up to a constant. These coordinates can also be measured in orthonormal coordinates for the free $D$ metric, with a constant volume factor. By smoothness and inversion symmetry, each single-link log density has zero derivative at zero and bounded second derivative here. In particular
$$
 |DJ[u_I]|\le C R^6 |a|_D |u|_D,\qquad
 |D^2J[u_I,v_I]|\le C R^6 |u|_D|v|_D . \tag{7}
$$
The subscript $I$ restricts to free links. For (7) apply (3) **before** restricting. There is no assumption that zero extension of $u_I$ preserves its norm.

Outside $B/2$ the action is at least $c_4/K^2$, by §1, also outside the coordinate chart. Choose $c_2$ small and $\beta/R^{12}$ large. Equation (4) makes the probability at most $e^{-c_5\beta/K^2}$. Any fixed polynomial in $R,\beta$ times this probability is $O(\beta^{-2})$ after increasing constants, since $\beta/K^2\gtrsim\beta^{1/3}$.

Write $\mathbb E_B$ for conditioning on $B$. Two estimates locate the center of this distribution,
$$
 \mathbb E_B |w|_D^2\le C R^4/\beta,\qquad
 |\mathbb E_B w|_D\le C R^8/\beta . \tag{8}
$$
Take a smooth radial cutoff $\chi$ equal to one on $B/2$, supported in the interior of $B$, with derivative $O(K)$. Integrate the divergence of $\chi w$ against $e^{-\beta s+J}$. In free orthonormal coordinates,
$$
 \beta\mathbb E_B[\chi\,Ds[w]]
 =\mathbb E_B[D_0\chi+D\chi[w]+\chi DJ[w_I]].
$$
Stationarity and (5) bound $Ds[w]$ below by $|w|_D^2/2$. The right side is at most $C R^4$ by (7) and the radius. The missing shell costs exponentially little. Integrating instead the divergence of $\chi v$ for any constant free unit vector gives $|\mathbb E_B Ds[v]|\le C R^2/\beta$ by (7) and the shell bound. Expand this derivative at $a_*$, using (5) to bound the remainder by $CK|w|_D^2$, and invert the free Hessian to obtain the second estimate of (8).

## 4. Bounding the actual force covariance

Move the wall to $y+t h$. In the interior integral change variables by
$x\mapsto x+t\chi(x) z_I$, using the cutoff based at the original $x_*$. Extend by the identity off its support. For small $t$ this is a diffeomorphism. Denote the negative log integrand divided by $\beta$, including the change of measure relative to original Haar, by $U_t$. Put $G=\dot U_0$ and $H=\ddot U_0$. Differentiation on the compact group gives
$$
 D^2 F_y[h,h]=\mathbb E_Y H-\beta\operatorname{Var}_Y G .
$$
On $B/2$ the coordinate translation has unit Lebesgue Jacobian. Thus $G,H$ there equal the following functions defined throughout $B$,
$$
 G_0=Ds[z]-\beta^{-1}DJ[z_I],\qquad
 H_0=D^2s[z,z]-\beta^{-1}D^2J[z_I,z_I].
$$
Off $B/2$ the first two integrand derivatives $G,H$ grow at most polynomially in $R,\beta$ uniformly in direction. Indeed the action is a sum of $O(R^4)$ smooth plaquettes, the directions have bounded polynomial coordinate norms by (3), and the cutoff Jacobian in logs is $1+tD\chi[z_I]$ in free coordinates. Outside the chart only the wall moves. Hence replacing these moments by the corresponding moments of $G_0,H_0$ under $\mathbb E_B$ costs exponentially little, even after the factor $\beta$.

For the first term, Taylor expand $D^2s[z,z]$ at the minimizer and use (5), (7), (8). This gives
$$
 |\mathbb E_B H_0-D^2E_y[h,h]|
 \le C(K|\mathbb E_B w|_D+K^2\mathbb E_B|w|_D^2+R^6/\beta)
 \le C R^{12}/\beta .
$$
For the second, the crucial cancellation is $D^2s(a_*)[v,z]=0$ for every free variation. Equations (5)–(7) yield
$$
 \|\nabla_{\rm free}G_0\|_D\le C(K |w|_D+R^6/\beta).
$$
The conditional density on the Euclidean $D$ ball has negative log Hessian at least $\beta I/4$ by (5) and (7). Apply the [Neumann Brascamp–Lieb inequality on a convex domain, Kolesnikov and Milman, Theorem 1.2(1)](https://arxiv.org/pdf/1310.2526#page=5) with dimension parameter infinity. Using (8),
$$
 0\le \beta\operatorname{Var}_B G_0
 \le 4\mathbb E_B\|\nabla_{\rm free}G_0\|_D^2
 \le C R^{12}/\beta . \tag{9}
$$
This proves (2). If one held the interior integration coordinates fixed during the wall variation, the leading force gradient could survive at the minimizer. The resulting covariance could then consume an order-one share of the stiffness.

## 5. All boundary fields

At $y=0$ both costs vanish. Their first derivatives vanish by simultaneous conjugation, since a compact simple Lie algebra has no invariant linear functional. Throughout the small ball the segment from zero to $y$ stays in that ball. Integrating (2) twice therefore gives $|F-E|\le C R^{12} E/\beta$ there. When $E(Y)<c_0 R^{-8}$, §1 applied to a minimizing field implies $\sqrt{q(y)}\le C\sqrt{E(Y)}$ in the fixed gauge. Choosing $c_0$ small enough puts this case in the ball. Section 2 covers every other field.

In particular the comparison error in (1) goes to zero for $R=o(\beta^{1/12})$. The statement addresses a loss in integrating many interacting links at once. It does not bound the decay rate of the marginal dynamics on the shared walls. In particular, if two extensive free energies are subtracted, relative control of their integrands need not control the small difference. Also (2) is in a fixed local gauge and is not a claim of global convexity on the orbit space.

## 6. The signed response on fluctuating Wilson fields

Here is a transfer estimate using the actual four-dimensional Wilson measure. Take an even spatial torus of side $L\ge 2R+4$, infinite Euclidean time, isotropic inverse coupling $\beta$, and the physical transfer $T$ in its stationary representation, normalized to top eigenvalue one. Use the same group and weights as above for a cell of a tiling, with the **full** Wilson law for the expectation. Denote by $X_j$ the spatial slice at time $j$. For any finite collection of cells in the slab $[-R,R]$, work in their individual boundary tree frames. Define a symmetric bilinear form by polarization of
$$
 A_B(Y)[h,h]=\left.\frac{d^2}{dt^2}F_B((\exp(t h_e)Y_e)_e)\right|_{t=0}.
$$
This prescription makes sense also outside the log chart. Conjugate the tree representative by the root gauge action when changing the root frame. Use ordinary gauge integration in the slab, so root rotations are integrated.

For each cell take a boundary array $h_B(X_0)$ whose real components are gauge-invariant square-integrable slice functions. The components can depend on the whole slice and indices can be coupled arbitrarily. Put
$$
 Q=\sum_B\mathbb E q_B(h_B),\qquad
 D=\sum_B\langle h_B,(I-T)h_B\rangle_{q_B},\qquad
 \delta=R^{12}/\beta.
$$
The inner product uses the bilinear version of $q_B$ and stationary slice expectation. For $\beta\ge C R^{12}$,
$$
 \boxed{\displaystyle
 \left|\sum_B\mathbb E A_B(Y)[h_B(X_0),h_B(X_0)]-Q\right|
 \le C\big(\delta Q+\beta R^{11} D\big).} \tag{10}
$$
In particular on the whole band $T\ge1-\epsilon$ the relative error is at most $C(R^{12}/\beta+\beta R^{11}\epsilon)$. There is no spatial volume factor or fourth moment of the amplitudes. For $\beta\asymp\log(1/a)$, $R=o(\beta^{1/12})$ and $\epsilon=O(a)$ this goes to zero. This statement concerns the cell action on the actual random walls. It does not assert that physical probe gradients lie in the same slow band as the probes.

### 6.1. A uniform estimate between two arbitrary amplitudes

Write $s_p=\|I-U_p\|^2/2$ and $S_B=\sum_{p\subset B} c_p s_p$ on the actual links. For gauge-invariant nonnegative amplitudes $u,v$ at times $-r,r$ with $r=R+2$,
$$
 \mathbb E\left[u(X_{-r}) v(X_r) \exp(\beta S_B/12)\right]
 \le e^{C R^4}\|u\|_2\|v\|_2. \tag{11}
$$
We give the details because an extra $\log \beta$ in the exponent would restrict the box sizes.

First mark a set of $k$ distinct faces in one spatial or temporal orientation at one layer by $e^{\beta s_p/2}$ per face. The transfer insertion has operator norm at most $e^{C k}$. For a temporal mark use the one-step transfer with those couplings halved. For a spatial mark use $T^{1/2} M T^{1/2}$ with $M$ the product multiplication. Both are positive self-adjoint. For temporal faces the kernel is a product of exponentials of real matrix inner products up to constants, positive by the tensor power series. The temporal link integrals project onto invariants and commute with that kernel.

To bound their norms repeat the layer on a time circle of even length $N$. The ratio of the traces of the $N$th powers equals the partition ratio. Apply the [spatial chessboard estimate](strand.md#5-paying-for-the-defects-in-the-wilson-measure) to the pattern of marked columns. In a spatial axis along the face reflect through sites. In a perpendicular axis reflect through links, where the marked faces do not cross the cut and the same positive matrix kernel applies to the seam. Reflection Cauchy–Schwarz bounds the partition ratio by $(Z_{\rm all}/Z)^{k/L^3}$ with all couplings of that orientation halved in the numerator. The layer argument applies to a whole pattern since a column is labeled marked or unmarked. Equivalently, normalize each array by the product of its fully repeated layer integrals to the power $1/L$ along one axis. Reflecting a maximizing array preserves maximality on each doubled half. A longest constant run can be doubled until a constant array is reached. Iterate in all three spatial axes.

Set $V=L^3N$ and $d_G=\dim G$. In temporal gauge set the first $N-1$ temporal layers of links to identity, retaining the seam. This uses a forest and leaves product Haar. For the upper bound drop all but the temporal plaquettes between successive spatial slices away from the seam. For the lower bound on $Z$ restrict the remaining $3V+L^3$ links to balls of radius $c/\sqrt\beta$. Thus
$$
 Z_{\rm all}\le e^{CV}\beta^{-3(V-L^3)d_G/2},
 \qquad Z\ge e^{-CV}\beta^{-(3V+L^3)d_G/2}.
$$
Taking $N$th roots **at fixed spatial size and coupling** removes the seam powers. The traces give the norms by compactness, proving the claimed bound for the marked layer. Within one orientation, concatenate the layer bounds in time, splitting $T$ in half between adjacent spatial marks. The two exterior slices leave enough room for both end half steps. Finally use Hölder with six factors on the measure weighted by $uv$, one for each orientation. This proves (11).

For $E_B=E(Y)$ the minimum is bounded by the actual $S_B$. The tail after multiplying by $uv$ is therefore bounded by
$$
 \min(1,e^{CR^4-\beta t/12})\|u\|_2\|v\|_2\quad\text{on }E_B\ge t. \tag{12}
$$
The first moment costs $C R^4/\beta$, and the cost above $c_0 R^{-8}$ is exponentially small in $\beta/R^8$.

### 6.2. The cancellation at the root and return to the central slice

On $E_B<c_0 R^{-8}$ let $y$ be the log representative, so $q(y)\le C E_B$. In the boundary $q$ norm write $I$ for the form $q$. Equations (2), (5), (6) imply
$$
 A_B= I+L_B(y)+O(K^2 E_B+\delta),\qquad
 \|L_B(y)\|\le CK\sqrt{E_B}, \tag{13}
$$
where $L_B$ is linear in $y$. Here and below the error is in operator norm. To verify the expansion, differentiate (6) once. All terms with second derivatives of $a_*$ vanish by stationarity against free variations, giving $D^3 E$ as $s'''$ on three lifted directions. Differentiating the free stationarity equation twice bounds $D^2a_*$ by $CK$ in $D$ norm on two unit inputs. One further derivative of the cubic formula gives $\|D^4 E\|\le CK^2$. At zero $E''=I$. Integrating (2) along segments also gives $\|D(F-E)\|\le C\delta\sqrt{q(y)}$.

For the coordinate change $y_e(t)=\log(\exp(t h_e)\exp y_e)$, the velocity is $h_e$ plus a bilinear term and $O(|y_e|^2|h_e|)$. The acceleration is $O(|y_e||h_e|^2)$ by smoothness and its vanishing at $y_e=0$. On a unit direction $q(h)=1$, (3) on the minimizing extensions bounds the boundary sup and Euclidean norms by $CR$ and $CR^3$. Also the $q$ norm is bounded by a constant times Euclidean norm by zero filling. Thus the velocity correction has norm $O(K\sqrt{E_B})$, its quadratic remainder $O(R^5 E_B)$, and acceleration $O(R^5\sqrt{E_B})$. This proves (13) with the linear velocity correction included. Globally, differentiating the original integral with only the boundary moving gives $\|A_B-I\|\le C\beta R^{10}$, since the first action derivative is at most $C R^2\|h\|_2$ and the second at most $C\|h\|_2^2$.

Put $M=A_B-I$ and $h_j=h_B(X_j)$. Under conjugation at the root the good event is invariant and $y$ transforms in copies of the adjoint representation. Its group average vanishes. The two exterior amplitudes are unaffected. Hence the linear term in (13) contributes **zero** between them. From (12)–(13), taking $u=|h_{-r}|_q$, $v=|h_r|_q$,
$$
 |\mathbb E M[h_{-r},h_r]|\le C\delta\mathbb E q(h_0),\qquad
 \mathbb E[\|M\|^2 |h_{-r}|_q |h_r|_q]\le C\delta\mathbb E q(h_0). \tag{14}
$$

To return to the center put $x=h_0$, $y_-=h_{-r}$, $y_+=h_r$ and $d=|x-y_-|_q+|x-y_+|_q$. The minimum of the two exterior norms is at most their geometric mean $g$. Expansion gives
$$
 |M[x,x]-M[y_-,y_+]|\le C\|M\|(g d+d^2)
 \le C(\|M\|^2g^2+(1+\|M\|)d^2).
$$
Stationarity and $1-\lambda^r\le r(1-\lambda)$ on $[0,1]$ give $\mathbb E d^2\le8r\langle h_B,(I-T)h_B\rangle_{q_B}$. Apply (14), the global bound and sum over boxes to obtain (10). No independence among the amplitudes was used.

## 7. Numerical check and limits

The [check](../../ym/experiments/wilson_filling.py) enumerates the triangular ordering for sides 2, 3, 4, 5 and 8. For the side-two SU(2) box it samples all seven independent interior links left after fixing the one interior vertex. It selects the boundary direction with largest ratio of fixed to relaxed quadratic cost, normalizing the latter to one. Each active face then reads $\operatorname{Re}(q_i\exp(t h_p e_1)q_j^{-1})$. Translating the two interior factors on the right in that same axis adds their signed velocity difference to $h_p$. This Haar-preserving motion agrees to first order at identity with the minimizing lift. It differs away from identity from the cutoff translation in §4. The total Hessian must agree in the fixed and moving calculations. The [output](../../ym/data/wilson-filling.txt) includes the paired sampling error. This finite check tests signs, normalization and the leading cancellation only.

The estimate in (10) is for variations of the **conditional** action. It bounds how much stiffness the integrated interior can remove in a moving environment. It gives no lower bound for the remaining covariance from integrating the walls themselves. The cells grow in lattice units and still shrink in physical units under logarithmic tuning.

## 8. A strict sign for the interacting part of an SU(2) cell

For side two the entire interior is a star of eight links. Take unit weights on the 24 faces incident on that star, as in the tiling. Other faces contribute a deterministic wall term $S_{\rm wall}$. Write $E_{\rm in}=E-S_{\rm wall}$. For **all** SU(2) boundary fields and $\beta\ge1$,
$$
 \boxed{\displaystyle
 \beta(F-S_{\rm wall})
 \le (\beta m_\beta-1/9660) E_{\rm in},\qquad
 m_\beta\le1-\frac{3}{2(6\beta+4)}.} \tag{15}
$$
Here $m_\beta$ is the nearest-neighbor dot mean at flat boundary on the eight-spin graph. In particular there is a strictly negative correction beyond replacing the interaction by its mean. No large-field exclusion or determinant sign assumption is used. Section 5 supplies the complementary relative lower estimate for sufficiently large $\beta$. A face on the wall can carry action even when $E_{\rm in}=0$, so (15) keeps its exact coefficient.

Orient all eight links outward from the center. For each non-opposite pair the corresponding plaquette has trace $q_i W_{ij}\cdot q_j$ in unit quaternion notation. The fixed $W_{ij}$ is the path through the other two links. Keep all eight Haar spins, since the common left rotation has unit mass. The graph is simple, regular of degree six. At a minimizing configuration $q_i^*$ set $q_i=p_i q_i^*$. The residual edge is $B_e=q_i^* W_{ij}(q_j^*)^{-1}$ and $D=\sum_e d_e=E_{\rm in}$ with $d_e=1-\operatorname{Re} B_e$.

Define $M_e$ by $p_i^\top M_e p_j=p_i(B_e-1)\cdot p_j$. This is a real matrix with $M_e^\top M_e=2d_e I_4$. For $0\le t\le1$ let $\mu_t$ have density proportional to
$$
 \exp\left(\beta\sum_{e=ij}p_i^\top (I+tM_e)p_j\right),\qquad
 U=\sum_{e=ij}p_i^\top M_e p_j .
$$
Each interpolated matrix has norm at most one by convexity. At zero, simultaneous orthogonal invariance and graph symmetry give $\mathbb E_0 U=-m_\beta D$. We will prove the **uniform** fluctuation bound
$$
 \boxed{\displaystyle \beta^2\operatorname{Var}_{\mu_t} U\ge D/4830.} \tag{16}
$$
The second derivative of the log integral is precisely the left side. Integration with weight $1-t$ proves (15).

To see (16), condition on all but spin $j$. Its law is proportional to $e^{s u\cdot p_j}$ with $0\le s\le6\beta$. The three transverse variances are at least $1/(s+4)$. Indeed for $x=u\cdot p_j$, integrating the divergence of $\nabla x$ gives $s\mathbb E(1-x^2)=3\mathbb E x$, while integrating that of $x\nabla x$ gives $4\mathbb E x^2-1=s\mathbb E[x(1-x^2)]\le s\mathbb E(1-x^2)$. Isotropy gives the variance claim. Since $1-|\mathbb E p_j|^2\ge3/(6\beta+4)$ under that conditioning, pairing with a fixed neighbor also gives the stated upper bound on $m_\beta$.

Fix $i$ and any neighbor $j$. In $\nabla_i U$ only their shared edge depends on $p_j$. The corresponding linear map is $M_e$ or its transpose followed by projection onto $p_i^\perp$. On the three transverse input directions this projection leaves at least two dimensions at full scale $\sqrt{2d_e}$. Hence
$$
 \mathbb E_t |\nabla_i U|^2\ge 4d_e/(6\beta+4).
$$
Average over neighbors and sum over vertices. With $Q=\mathbb E_t |\nabla U|^2$ this gives
$Q\ge 4D/[3(6\beta+4)]\ge2D/(15\beta)$.
This two-dimensional remainder is the specific geometric step. The corresponding two tangent projections on the unit circle need not have any common direction.

For the weighted Laplacian $\mathcal L_t$ of $\mu_t$, integration by parts and the integrated Bochner formula on the product of unit three-spheres give
$$
 Q^2\le\operatorname{Var}_t(U)\,\mathbb E_t(\mathcal L_t U)^2,\qquad
 \mathbb E_t(\mathcal L_t U)^2\le84D+(2+12\beta) Q .
$$
For the second inequality, each diagonal Hessian block of $U$ is scalar, with squared Hilbert–Schmidt norm at most $3\cdot6\sum_{e\ni i}2d_e$. Each mixed block costs at most $6d_e$ in each order. These give $72D+12D$. The negative log density has Hessian norm at most $12\beta$ by six diagonal and six mixed contractions per vertex. Ricci contributes two. The function $Q^2/(84D+14\beta Q)$ increases in $Q$ for $D>0$, so the stated lower bound on $Q$ gives (16). At $D=0$ it is immediate.

The same proof applies to any simple graph of degree at most six with one-sided quaternion twists. Replace $m_\beta D$ by $\sum_e m_e d_e$ when the graph lacks edge symmetry, averaging over six slots padded by zeros. In particular it sharpens the [flat versus arbitrary layer estimate](layer_orbit.md) for all spatial volumes. It does not apply unchanged when both boundaries supply twists on opposite sides of each spin. Nor does the marginal after one integration retain the single-edge Wilson form.

The [second integration](wilson_second.md) retains the full star actions and proves a further strict decrease for shared internal walls in a side-four cell at sufficiently weak coupling near flat data.

### A second check of the coefficient at flat boundary

Use the common-axis direction from §7. Let $a_{ij}$ be its 24 oriented velocities after lifting, $A$ the skew matrix with these entries and $Q_{\rm in}=\sum_{i<j}a_{ij}^2$. The minimizing linear equations give $A\mathbf1=0$. Let $C$ be the inverse graph Laplacian on the orthogonal complement of constants, extended by zero. At fixed side two the part of the Hessian on these faces has the expansion
$$
 \frac{F''_{\rm in}}{Q_{\rm in}}=
 1-\frac1\beta\left(\frac7{16}+
 \frac{\operatorname{tr}(C A C A^\top)}{Q_{\rm in}}\right)+o(1/\beta).
$$
Indeed, pin one spin and rescale the seven logarithms by $\sqrt\beta$. The limiting three independent real coordinate arrays have covariance given by the inverse pinned Laplacian. This follows by Taylor expansion and dominated convergence with any fixed polynomial weight. In the fixed chart the pinned flat minimum has a positive quadratic lower bound, and the compact complement costs exponentially little. The expected total deficit times $\beta$ tends to $21/2$ by the Gaussian integral, giving $\beta(1-m_\beta)\to7/16$ by edge symmetry. In the first derivative of the action the linear spin difference cancels by $A\mathbf1=0$. The surviving term times $\beta$ is up to sign $X_2^\top A X_3$ on the two transverse coordinate arrays. The pinned inverse can be replaced by $C$ in this bilinear form since subtracting a common coordinate leaves it unchanged. Its variance is the stated trace. All positive Laplacian eigenvalues of the eight-vertex graph are 6 or 8, since the graph is the complete graph minus four opposite pairs. Thus the trace contribution lies between $1/32$ and $1/18$ after normalization. The simulation computes it from the pinned matrix independently of the sampled covariance.

## 9. Simultaneous rough cells

The same proof of (11) applies to any finite collection $\mathcal J$ of cells of a common tiling strictly between two exterior times with one spare step on both sides. Each marked plaquette has total weight at most one. For each orientation use the marked sets at each layer in chronological order. Thus for arbitrary unit nonnegative exterior amplitudes $u,v$ and positive thresholds $t_B$,
$$
 \mathbb E\left[u v\prod_{B\in\mathcal J}\mathbf 1_{E_B\ge t_B}\right]
 \le \exp\left(C |\mathcal J| R^4-\frac{\beta}{12}\sum_{B\in\mathcal J}t_B\right).
$$
This is a normalized probability bound when both amplitudes are one. In particular, declaring cells rough at $c_0/R^8$ gives a bound $e^{-c\beta n/R^8}$ for **some** connected set of $n$ rough cells containing a specified cell between those times, for $\beta/R^{12}$ sufficiently large. On the face adjacency graph at most $8^{2(n-1)}$ rooted walks of length $2(n-1)$ are needed to enumerate the sets by depth-first traversal. The estimate does not charge the size of the surrounding lattice. It controls simultaneous defects of the actual marginal, without positing a polymer expansion for its smooth part.
