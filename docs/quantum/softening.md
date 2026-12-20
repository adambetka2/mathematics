# Can the Yang–Mills vacuum keep getting softer?

16 December 2026 · [Hypothesis](../ym/rigidity.md) · [Dilation and the anomaly](anomaly.md) · [Vacuum expansion](anomaly-bound.md) · [Lean](../../quantum/lean/gromov/quantum/softening.lean) · [Checks](../../quantum/data/softening.txt) · [Literature](softening-refs.md) · [Two-box comparison in Lean](response-comparison.md)

**What can a bigger box make cheaper?** The field can rearrange itself through longer connected sequences of interactions. It can also choose a momentum that the smaller box did not allow. In a strong-coupling interval of the spatial lattice theory one can bound the sum of both effects, starting with the plaquette interaction. The calculation below is a paper argument for review. It leaves the four-dimensional continuum inequality open.

## 1. The target is a variation

Fix the physical vacuum sector. In a periodic cube let $m(L)>0$ be the lowest energy above the vacuum, and let $\mathcal A(L)$ be the spatially integrated trace in the minimizing state with the vacuum expectation subtracted. For normalized states the [finite-volume dilation identity, eq. (2.6)](https://arxiv.org/pdf/0905.1663#page=4) gives $\partial_{\log L}m=\mathcal A-m$. Follow the actual minimum through crossings and assume local absolute continuity in $\log L$. Write $[x]_+=\max(x,0)$. Then

$$
\boxed{\displaystyle
\int_{L_0}^{\infty}\left[1-\frac{\mathcal A(L)}{m(L)}\right]_+d\log L
=\sup_{L_0=t_0<\cdots<t_s<\infty}
\sum_{j=0}^{s-1}[\log m(t_j)-\log m(t_{j+1})]_+.} \tag{1}
$$

This is the downward variation of $\log m$. On a compact interval it equals half the total variation minus half the net increase. The fundamental theorem for absolutely continuous functions gives (1), followed by an increasing limit of intervals. This version lets us use changing spatial boxes with a fixed cutoff. No lattice definition of a pointwise trace operator is needed.

This condition is **stronger** than a positive lower bound. For $u=\log(L/L_0)$ the example $m(L)=m_0\exp[\sin u/(4(1+u))]$ tends to $m_0>0$ and has $\mathcal A/m\to1$. Yet the drops from $u=\pi/2+2\pi k$ to $3\pi/2+2\pi k$ sum to infinity. Any derivation must control repeated losses, including losses later recovered.

### The spatial lattice result

Use [the same continuous-time Hamiltonian](anomaly-bound.md) on even periodic cubic boxes of side $N\ge6$ at one fixed lattice spacing. For $SU(2)$, with Casimir $j(j+1)$ and each unoriented elementary face counted once, take

$$
H/\kappa=T-bW,\qquad T=-\sum_e\Delta_e,\qquad W=\sum_p \tfrac12\operatorname{Tr}U_p.
$$

Put $\lambda_N=m_N/\kappa$ for the lowest excitation in the full Gauss-invariant space. Adjacent steps give the supremum over all finite partitions of this discrete sequence, by the triangle inequality for the positive part. Define
$$
\mathcal V_{N_0}=\sum_{N=N_0,N_0+2,\ldots}[\log\lambda_N-\log\lambda_{N+2}]_+ .
$$

Since $\kappa$ is fixed, the same result holds in physical energy units. The two estimates below come from the interaction expansion.

* **An explicit bound for $0\le b\le1/800$.** For $b>0$ the cheapest state has zero momentum and is invariant under the spatial cubic group. With $q=16b$,
$$
\boxed{\displaystyle
|\lambda_N-\lambda_{N+2}|\le2q^{2N-2},\qquad
\mathcal V_{N_0}\le\frac{q^{2N_0-2}}{1-q^4}.} \tag{2}
$$
  At the upper endpoint and $N_0=6$ this is less than $1.025\cdot10^{-17}$. It bounds the **remaining change with volume**. The interaction itself already shifts the gap at order $b^2$.
* **A wider interval $0\le b\le1/25$.** The minimizing momentum may change in this argument. For some finite $C_b$ independent of $N_0$, with $r=20b$,
$$
\boxed{\displaystyle
\mathcal V_{N_0}\le\frac{C_b}{2(N_0-2)}
 +\frac{19r^{(2N_0-2)/3}}{1-r^{4/3}}.} \tag{3}
$$

The result uses the compact electric energy and Gauss law. It describes how a nonzero starting cost survives further collective changes. Small $b$ is strong bare coupling. Extending (1) through removal of the spatial cutoff needs separate estimates in physical units.

## 2. Which interactions can tell the boxes apart?

Here are the inputs from [the Fourier calculation, sections 1–4](anomaly-bound.md). In the Haar-centered invariant space let $P$ keep the first electric band, the face characters $\phi_p=\operatorname{Tr}U_p$, and $Q=1-P$. These free energies are $3$ on $P$ and at least $9/2$ on $Q$. Denote Haar centering by $\Pi$, set $\Gamma(f,h)=\nabla f\cdot\nabla h$ and write $u=\log\psi_b$ modulo constants for the logarithm of the positive ground state. Then
$$
u=bT^{-1}W+T^{-1}\Pi\Gamma(u,u),\qquad
By=2\Pi\Gamma(u,T^{-1}y).
$$

The first equation follows directly from the vacuum Schrödinger equation. The second follows by dividing the excited state by $\psi_b$, centering the quotient and applying $T$ to obtain $y$. At spectral parameter $z$ one gets $y=zT^{-1}y+By$. Eliminating the high part gives
$$
(1-z/3)v=Z_N(b,z)v,\quad v=Py,\quad
Z_N=PBP+PBQ(I_Q-z T_Q^{-1}-QBQ)^{-1}QBP. \tag{4}
$$
The inverse exists throughout each region used below by a convergent geometric series. A nonzero solution lifts to an excitation by solving the high equation and subtracting the vacuum mean of $T^{-1}y$. This works for complex $z$ as well, so every root in the regions of inversion is real by self-adjointness of the physical Hamiltonian.

Use $U=1-\sqrt{1-16b/3}$. The Fourier nuclear norm bound gives $\|[b^k]B\|\le [b^k]U$. In the face basis the induced norm is the maximum absolute column sum. If $|z|\le z_{\max}$ and $a=1-2 z_{\max}/9>U$ then
$$
Z_N(b,z)=\sum_{k\ge2} b^k Z_{N,k}(z),\qquad
\|Z_{N,k}(z)\|_1\le [b^k]h_a(b),\qquad
h_a(b)=\frac{U^2}{2}+\frac{U^2}{a-U}. \tag{5}
$$
The $U^2/2$ term uses the vanishing linear term of $PBP$. The central sign changing every plaquette to its negative ensures the whole matrix is even in $b$ on these tori. All coefficients of $h_a$ are nonnegative.

### Locality of an individual summand

Expand both the vacuum equation and the high inverse before summing over face positions. A term of order $k$ has one input face, $k$ inserted faces counted with multiplicity, and a test against one output face.

1. The first $k+1$ faces have a connected union in the graph of faces sharing an edge. A nonzero $\Gamma$ requires a common link. The free spectral multipliers, $P,Q$ and $\Pi$ only retain or reweight Fourier labels. None can introduce dependence on a new link. This proves the assertion inductively, even if a contraction subsequently removes a label.
2. On each individual link the total number of occurrences among the $k+2$ faces must be **even**. Multiplying that link by the center element $-I$ commutes with the free projections and contractions. Every fundamental face using it contributes one sign. An odd product vanishes under the final Haar pairing.
3. For any direction, a cut between consecutive coordinate layers is crossed by two distinct longitudinal links of each face straddling that cut. If any face crosses, at least two such links occur. By step 2 there must be at least four link occurrences on the cut. Only two can come from each face across it.

Consequently, a term meeting $N$ different cuts perpendicular to one axis satisfies
$$
4N\le 2(k+2),\qquad \boxed{k\ge2N-2.} \tag{6}
$$
This is a parity rule for the Haar expansion. A single-link sign flip preserves the electric operator and Haar measure, while changing the sign of the individual plaquette terms that touch the link. We use no hypothesis about correlation decay. A periodic row of $N$ faces used twice saturates the incidence count. Cancellation of its actual amplitude is possible.

### Why the coefficients agree

Fix one input face and lift its connected union to the infinite cubic lattice by attaching successive faces along a spanning tree of shared edges. A conflicting identification would require a lifted coordinate span at least $N$. The connected union would cross every cut in that direction. More explicitly, on a torus of side $M\ge N$, the number of distinct cuts met in a direction is at most $(k+2)/2$. For $k<2N-2$ at least one cut is unused in each direction. Cutting there gives a consistent lift, unique up to translation once rooted. The occupied layers in a direction are consecutive by connectedness, so the lifted width is strictly below $N$.

Conversely every nonzero rooted infinite-lattice summand of that order has the same width bound by the cut count. Projection onto any side $M\ge N$ is injective on its vertices with all shared links preserved. Thus every contraction and electric energy is identical, and a projected four-link cycle of energy three lifts to a face as well. This also preserves the intermediate projections in (4). Haar factors outside the finite support integrate to one. The output face uses only edges already present, by the parity test. The rooted lift gives a bijection of contributing summands, with repeated insertions and their combinatorial factors preserved.

In particular the sum of a column of $Z_{N,k}(z)$ is the same in all boxes of side at least $N$ if $k<2N-2$. The full translation kernel is the periodic projection of the infinite kernel to those orders. The argument concerns connected terms for a marked excitation after the vacuum conjugation. A direct estimate on the extensive vacuum energy would carry an unwanted volume factor.

For context, [Irving, Preece and Hamer](https://doi.org/10.1016/0550-3213(86)90567-5) developed strong-coupling cluster expansions for the gauge Hamiltonian. [Lüscher's finite-volume mass-shift analysis](https://doi.org/10.1007/BF01211589) concerns stable particles in massive theories. Here the small-coupling-parameter estimates are obtained from (4) and (5), without inserting a massive propagator. No novelty claim is intended.

## 3. Prove which motion wins for $0<b\le1/800$

Cubic symmetry and translations act transitively on the faces. The real matrix $Z=Z_N(b,z)$ for real $z$ has one common row sum and column sum $j_N(b,z)$. It need not be symmetric. For any real vector $v$ on faces, write $p\sim q$ for sharing one link and let $\mathcal E(v)=\tfrac12\sum_p\sum_{q\sim p}(v_p-v_q)^2$. Then
$$
v^\top(j_N I-Z)v=\frac12\sum_{p,q} Z_{pq}(v_p-v_q)^2. \tag{7}
$$
This identity retains the cost of spatial disagreement even for almost constant modes in arbitrarily large boxes.

**A graph comparison.** If a spatially invariant matrix $K$ has graph range $d$, the absolute value of the right side of (7) with $K$ in place of $Z$ is at most
$$
\frac{d^2}{4}\|K\|_1\,\mathcal E(v). \tag{8}
$$
For each ordered pair expand the difference along a shortest path and apply Cauchy–Schwarz. Average the path choices over the spatial symmetry group. For $M=3N^3$ faces, the total directed edge weight before the factor $1/2$ is at most $M d^2\|K\|_1$. Each directed edge belongs to an orbit of size at least $4M$. The stabilizer of a face permutes its four coplanar neighbors transitively and likewise its eight perpendicular neighbors. Thus the weight per directed edge is at most $d^2\|K\|_1/4$.

The order-$k$ matrix has range at most $k$. The input and insertions are a connected set of at most $k+1$ distinct faces. If the output is outside this set, all four edges of the output must be represented by four distinct neighbors in the set. At most one vertex of a connected set of $k+1$ faces can be at distance $k$ from the input. Thus one of these neighbors has distance at most $k-1$.

At order four the range improves to two. Among the six face factors, any repeated pair leaves four satisfying the parity test. Those four must consist of pairs, because each edge of a single remaining face would require a distinct other face. There are then at most three distinct faces. If all six are distinct, each has at least four neighbors among the other five, so their diameter is at most two.

**Sign of the form.** Take $z=\lambda_N$. The [earlier fourth-order estimate](anomaly-bound.md#4-certify-the-sign-of-the-collective-shift) gives $0<3-z\le b^2$ in this interval. That estimate used an upper trial branch and a lower bound for all states, without assuming the minimizing symmetry. At order two the same calculation gives
$$
Z_{N,2}(3)=\frac{11}{1260}I+\frac1{252}\operatorname{Adj},\qquad
\|Z_{N,2}(z)-Z_{N,2}(3)\|_1\le\frac{128}{9}(3-z).
$$
Hence (7) starts with $(b^2/252)\mathcal E(v)$. To bound the errors use (8), (5) with $a=1/3$, $h_{1/3}(1/16)<1/4$ and $[b^4]h_{1/3}=183808/81$. For $q=16b\le1/50$, $(k^2/4)q^k\le9q^6$ for $k\ge6$. The aggregate error in the coefficient of $\mathcal E$ is at most
$$
\left(\frac{128}{9}+\frac{183808}{81}\right)b^4+\frac94(16b)^6
<\frac{b^2}{252}. \tag{9}
$$

Now $v=Py\ne0$ for an actual lowest state. Equations (4), (7) and (9) imply $1-z/3\le j_N(b,z)$. Put $F_N(t)=1-t/3-j_N(b,t)$. We have $F_N(0)>0$ from (5). If $F_N(z)<0$, a smaller positive root would give a physical state with a constant face component by (4), a contradiction. Therefore $F_N(z)=0$ and $\mathcal E(v)=0$. The face graph is connected, so $v$ is constant. The remaining component is uniquely determined by the high equation. The actual lowest excitation has the spatial symmetry of its first-band component.

**Sum the remaining changes.** Differentiating the inverse in (4), for $0\le t\le3$,
$$
|\partial_t j_N|\le\frac29\left(\frac{U}{1/3-U}\right)^2
\le\frac2{81}<\frac1{12},
$$
where $U\le 1/12$ here. Thus $F_N'\le-1/4$. The common coefficients below order $2N-2$ and the majorant at $1/16$ give
$$
|F_{N+2}(t)-F_N(t)|\le 2h_{1/3}(1/16)\,q^{2N-2}\le\frac12 q^{2N-2}.
$$
Apply this at the old root and use the slope of the new equation. This proves the first inequality of (2). Both energies exceed two in electric units, so the absolute log difference is at most half the absolute difference. Each increment $N\mapsto N+2$ adds four to the exponent. The geometric series proves (2), including the trivial $b=0$ case where the band remains degenerate.

## 4. Allow the minimizing momentum to change

For $0\le b\le1/25$ we can avoid the sign comparison (9). The proof uses all three face orientations and does not assume simplicity or normality of the reduced matrix.

**Three roots per momentum.** Fourier transform the face translations, using the lower corner and normal axis to index each face. At momentum $p\in(2\pi/N)\mathbb Z^3$ modulo $2\pi$, (4) becomes a three-by-three matrix equation. Write $Z_N(p,z)$ for this symbol at the chosen $b$, and
$$
M_N(p,z)=(1-z/3)I-Z_N(p,z),\qquad D_N(p,z)=\det M_N(p,z).
$$
On $|z-3|\le1/2$, (5) applies with $a=2/9$. Summing spatial displacements with phases cannot increase the column bound. Direct substitution yields
$$
h_{2/9}(1/25)<13/100,\qquad h_{2/9}(1/20)<1/3.
$$
On the circle $|1-z/3|=1/6$. The homotopy multiplying $Z_N$ by a number in $[0,1]$ is invertible there by the geometric series. The argument principle therefore counts exactly three determinant zeros inside, including multiplicity. They are real by (4). The basic electric bound $3(1-U)>5/2$ excludes any lower state outside this disk.

**A common momentum function.** At each Taylor order take the infinite rooted kernel from section 2. At sufficiently large $N$ relative to that order even its different output displacements remain distinct after projection. Thus its absolute column sums are bounded by the same coefficient of $h_{2/9}$. The symbol is a trigonometric polynomial at each order with displacement at most linear in that order. The series therefore converges with two continuous momentum derivatives for real $p$, uniformly on the spectral disk, using $r=20b\le4/5$. It defines $Z_\infty(p,z)$ for every momentum. At any allowed grid point
$$
\|Z_N(p,z)-Z_\infty(p,z)\|_1\le \frac23 r^{2N-2}. \tag{10}
$$
Indeed, distinct translations differing by a period acquire the same Fourier phase, so the coefficients agree through the orders in section 2.

The infinite symbol has the same root count. All three roots are real since every real momentum is a limit of finite-box momenta, with uniform determinant convergence on the disk. If a nonreal root existed, the argument principle on a small circle around it would force nonreal finite-box roots.

**Control at a degeneracy.** Both matrix norms are below $1/3$ on the disk. On its boundary the inverse norms are at most $30$ since $1/6-13/100>1/30$. By the determinant bound on the inverse the modulus of either determinant is at least $30^{-3}$ there. Divide the determinant by the monic product of its three root factors. Each factor has modulus at most one on the boundary. The quotient is holomorphic and nonzero throughout the disk. By the minimum modulus principle,
$$
|D(p,z)|\ge30^{-3}\prod_{i=1}^3|z-z_i(p)|.
$$
Expanding the determinant difference one column at a time and using (10) gives
$|D_N-D_\infty|\le3(1/3)^2(2/3)r^{2N-2}$. Consequently each root of either determinant is within $19r^{(2N-2)/3}$ of some root of the other at the same grid point. This applies in both directions and bounds the difference of the smallest roots.

**Cost of a discrete momentum grid.** Let $\lambda_*$ be the smallest of all infinite-symbol roots over the continuous momentum torus. Choose a minimizing $p_*$. The minimum exists by compactness and continuity of the set of roots. Draw a small spectral circle enclosing just the copies of $\lambda_*$ at $p_*$. In a neighborhood the average $g(p)$ of the enclosed roots is twice continuously differentiable by the contour formula for the sum of roots,
$$
g(p)=\frac1{2\pi i d}\oint z\,\frac{\partial_z D_\infty(p,z)}{D_\infty(p,z)}\,dz ,
$$
where $d$ counts roots inside. Every root is real and at least $\lambda_*$, so $g(p_*)=\lambda_*$ and $\nabla g(p_*)=0$. Some root at the nearest grid point is at most that average. Its excess above $\lambda_*$ is therefore at most $C_b/N^2$. Enlarge $C_b$ to include finitely many coarse grids. This handles crossings without differentiating a particular lowest eigenvalue.

Combining the two errors yields
$$
\boxed{|\lambda_N-\lambda_*|\le C_b/N^2+19r^{(2N-2)/3}.} \tag{11}
$$
As $\lambda_N>2$, the log variation is bounded by the sum of these errors, counting each at most twice with a factor $1/2$. The inequality $N^{-2}\le[(N-2)^{-1}-N^{-1}]/2$ and the geometric sum give (3). The constant $C_b$ depends on the local spectral cluster. We have no bound on it uniform in the coupling.

## 5. A target for the continuum theory in physical units

The regulated result suggests looking for **the remaining energy that can be released**. An absolutely convergent expansion of all vacuum observables would be much stronger than needed.

### One estimate for the actual variation

Suppose one has a finite-box lower bound $m(L_0)\ge E_*>0$ and, for $L\ge L_0$, an independent bound
$$
[-m'(L)]_+\le R(L),\qquad R\ge0,\qquad
D=\int_{L_0}^{\infty}R(L)\,dL<E_* . \tag{12}
$$
This has units of energy after integration. The strict inequality matters. Define $s(L)=E_*-\int_{L_0}^L R(t)\,dt$. Then $m(L)\ge s(L)\ge E_*-D>0$. By (1),
$$
\boxed{\displaystyle
\int_{L_0}^{\infty}
\left[1-\frac{\mathcal A(L)}{m(L)}\right]_+ d\log L
\le\int_{L_0}^{\infty}\frac{R(L)}{s(L)}\,dL
=\log\frac{E_*}{E_*-D}.} \tag{13}
$$
Here $m'$ denotes a derivative in $L$, whereas the trace identity uses a derivative in $\log L$. No monotonicity of the excitation is required.

The same comparison holds for successive boxes with losses bounded by $d_i\ge0$ and $\sum d_i\le D$. Put $s_i=E_*-\sum_{j<i}d_j$. Then $m_i\ge s_i$ and $[\log(m_i/m_{i+1})]_+\le\log(s_i/s_{i+1})$. This gives a route to a continuum statement even if cutoff derivatives fail to converge. One needs the same $E_*,D$ in physical units as the cutoff is removed, with convergence of the levels at the finitely many lengths in any chosen partition, approached by ordered grid points. Pass to the limit for that partition and then take the supremum in (1). A fixed dyadic subsequence alone can miss oscillations.

### How to estimate the released energy from the interaction

The [Lean comparison](response-comparison.md) checks the conditional block reduction, the changes of the quadratic self-energy and a discrete alternative to the size derivative. It includes an example where the self-energy changes by one unit while the two physical levels stay fixed. Estimates on the full signed energy change avoid that ambiguity.

Here is a conditional calculation with a concrete operator to estimate. Work in the vacuum complement and measure energy relative to the true vacuum. In each momentum sector split candidate low directions from their orthogonal complement. Suppose a block description is available with
$$
H_L(p)-E_0(L)=
\begin{pmatrix}D_L(p)&V_L(p)^*\\ V_L(p)&K_L(p)\end{pmatrix}.
$$
For an energy window containing the lowest excitation, assume the complementary block $K$ lies strictly above the window. All candidates that could be softer must be retained. Use a finite-dimensional retained space for clarity. Set
$$
\begin{aligned}
F_L(p,z)&=D_L(p)-zI-\Sigma_L(p,z),\\
\Sigma_L(p,z)&=V_L(p)^*(K_L(p)-zI)^{-1}V_L(p).
\end{aligned} \tag{14}
$$

The subtracted term is the exact energy reduction from allowing the other directions to adjust. Indeed for a fixed retained vector $v$ minimize the form of $H-E_0-z$ over the hidden component. The minimizer is $-(K-zI)^{-1}Vv$. In particular
$$
-\partial_z F=I+V^*(K-zI)^{-2}V\ \ge I .
$$
We use a Hermitian reduction here. Equation (4) instead uses the Haar Fourier norm after a change of variables, so its slope required a separate estimate.

The following hypotheses specify a possible field estimate. They have **not** been proved for continuum Yang–Mills. At physical momenta $p=2\pi n/L$ assume an identification of neighboring retained spaces with a common smooth interpolation in $p,L$ and a fixed allowed set of labels locally in $L$. Include the six momentum neighbors of any active minimum, with comparisons on the same retained vectors. Assume the minimizing momenta have $|p|\le P_*$ and for unit retained $v$ write $f=\langle v,F_L(p,z)v\rangle$. Suppose we can bound
$$
\left.\partial_L f\right|_{p,z}\ge -w(L),\qquad
\partial_{p_i}^2 f\le H_*\quad (i=1,2,3) \tag{15}
$$
with nonnegative $w,H_*$. The second bound is needed along the neighboring grid intervals. For an independent test impose these estimates throughout the trial window, before finding the minimizing state. An arbitrary interpolation could move a large term between the two bounds. A spatial kernel with controlled derivatives would specify a useful one.

At $z=m(L)$, $F$ is nonnegative at every allowed momentum by minimization of the full form. Choose any minimizing grid point and a normalized null vector $v$ there. For $h=2\pi/L$, comparing $p\pm h e_i$ with $p$ gives $0\le \pm h\partial_{p_i} f+H_* h^2/2$. Consequently
$$
|\nabla_p f|\le \sqrt3\,\pi H_*/L.
$$

Hold the integer $n$ and vector $v$ fixed in the interpolation. The value $f(L',2\pi n/L',m(L'))$ is nonnegative nearby and zero at $L$. At every differentiability point of $m$ its derivative is zero there. This is valid even if the minimizing label changes. With $Z=-\partial_z f\ge1$ it gives
$$
\boxed{\displaystyle
Z\,\frac{\mathcal A-m}{L}
=\left.\partial_L f\right|_{p,z}-\frac{p\cdot\nabla_p f}{L},\qquad
[-m'(L)]_+\le w(L)+\frac{\sqrt3\pi H_*P_*}{L^2}.} \tag{16}
$$
The second contribution is integrable. If the constant mode minimizes, it vanishes. The first contribution concerns the response of the field at fixed physical momentum. A sufficient condition for (13) is therefore
$$
\boxed{\displaystyle
\int_{L_0}^{\infty} w(L)\,dL+
\frac{\sqrt3\pi H_*P_*}{L_0}<E_* .} \tag{17}
$$

To see what to calculate in the field theory, put $G=(K-zI)^{-1}$ and differentiate (14) at fixed $p,z$. Then
$$
-\partial_L F=
-\partial_L D+(\partial_L V)^*GV+V^*G(\partial_L V)
-V^*G(\partial_L K)GV. \tag{18}
$$
The largest positive eigenvalue, clipped below at zero and maximized over the trial window, gives a choice of $w(L)$. Keep the **signed combination**. Terms coming from the changing vacuum and the allowed readjustments can cancel. One can also work with the ratio to $Z$ in the first equality of (16) when this improves bounds.

For example, a connected expansion of the size-dependent part of $F$ into kernels $J_\gamma$ would suffice if
$$
\sum_\gamma \int_{L_0}^{\infty}
 \sup_{p,z}\|\partial_L J_\gamma(L,p,z)\|\,dL
< E_*-\sqrt3\pi H_*P_*/L_0 ,
$$
under termwise differentiation or the corresponding absolute-continuity bound. This asks for summable **changes**. Even an algebraic $w(L)\le C/L^{1+\epsilon}$ would suffice if its integral fits (17). Exponential decay of a preselected propagator would be an unnecessarily strong input and could presume a mass scale. In the lattice proof the linked expansion supplies an explicit tail directly. No such estimate has been obtained here for the renormalized theory.

For comparisons between discrete boxes one can avoid momentum interpolation entirely. On the retained spaces suppose that for each trial energy the next reduced form is bounded below by a positive unital image of the previous form minus $d_i I$. A positive unital map sends nonnegative matrices to nonnegative matrices and preserves $I$. If the new minimum is smaller than the old one, evaluate at the old energy. The new form is at least $-d_i I$. On its new minimizing vector, the negative slope of magnitude at least one bounds it above by minus the energy drop. Hence the drop is at most $d_i$. This is an operator version of the discrete estimate immediately after (13).

## 6. What could defeat the mechanism?

**A missing momentum.** Take a periodic acoustic chain with the constant mode removed. Every local coupling stays fixed as the box grows, but its lowest frequency is $2\sin(\pi/N)$. Its cumulative log loss diverges. A local interaction alone cannot rule this out. The zero-momentum comparison in section 3 and the full set of physical roots in section 4 are essential. In (15) the absent zero mode prevents the two-sided neighboring comparison at the minimum.

**All the initial energy is released.** For a second test take two coupled directions in the excitation space and an independent zero-energy vacuum. Set $u=\log(L/L_0)$,
$$
H_{\rm exc}(u)=\begin{pmatrix}M&v(u)\\v(u)&B\end{pmatrix},
\quad 0<M<B,\qquad v(u)^2=\gamma MB\,\frac{u}{1+u},
\quad 0\le\gamma\le1 .
$$
The smaller eigenvalue is
$$
m(u)=\tfrac12\left(M+B-\sqrt{(B-M)^2+4v(u)^2}\right).
$$
It decreases monotonically. For $\gamma<1$ the released energy is strictly less than $M$. For $\gamma=1$, the product of the two eigenvalues is $MB/(1+u)$, hence $m(u)\sim MB/[(M+B)(1+u)]$. The total energy released is **finite and equal to $M$**. With the dilation reading $\mathcal A=m+dm/du$ the ratio $\mathcal A/m$ still tends to one, but (1) diverges. This is a linear algebra test of the criterion, independent of any proposed Yang–Mills spectrum.

**Cutoff removal.** Both (2) and (3) use small magnetic coefficient $b$. With $b=8/g_0^4$ in the [specified convention](anomaly.md#5-turn-the-coupling-derivative-into-a-scale-derivative), the asymptotically free trajectory goes to $b=\infty$. The electric starting energy is in cutoff units. Even a small relative variation cannot establish a nonzero continuum mass without a lower bound at one physical scale. The full construction, the sector and momentum control, and a field estimate such as (17) uniform through refinement remain open.

## Verification

* The [Lean development](../../quantum/lean/gromov/quantum/softening.lean) checks seventeen implications. They include the cut count from even link incidences, the row and column identity, coefficient and stiffness comparisons, the log variation from matching one-variable series, summability of the momentum and size errors, the decreasing comparison in (12)–(13) on discrete boxes, and the scalar inequalities in (16). [Expanded hypotheses](../../quantum/lean/gromov/quantum/softening/statement_audit.lean) and [axiom audit](../../quantum/lean/gromov/quantum/softening/audit.lean).
* The field realization, lifting argument, graph estimate, spectral reduction, analytic momentum argument and passage to the integral remain paper arguments. A successful replay of the Lean implications does not verify those inputs.
* [Deterministic checks](../../quantum/experiments/softening.py) use rational arithmetic for constants, enumerate connected insertion multisets with a marked input through order four on sides six and eight, and check a double row at the cut-count threshold. They compare the second-order momentum branches and the counterexamples. These are combinatorial and numerical checks, separate from the proof for arbitrary order and volume. [Output](../../quantum/data/softening.txt).

Reproduce from `math` with

```sh
./verify.sh softening
uv run python -B quantum/experiments/softening.py
```
