# A lower bound for the signed Wilson form with a local representation cutoff

[The missing-link argument](shift-link-groups.md) · [Derivative estimates](shift-propagation.md) · [Seam](shift-edge.md) · [Lean algebra](../../../ym/lean/ym_mass_gap/shift/band.lean)

## 1. Statement

Use the actual Wilson measure $\mu=Z^{-1}e^{-V}dU$, $V=\beta\sum_p(1-\tau_p)$ on any periodic four-dimensional lattice of sides at least four, $\beta>0$, $B=1+\beta$. Here $\tau_p$ is the normalized real character of the holonomy in any fixed faithful unitary representation of a compact connected group with simple non-Abelian Lie algebra. Use a fixed bi-invariant metric. Set $L=d_\mu^*d$ on functions and
$$
 W(h)=\|dh\|_2^2+\|d_\mu^*h\|_2^2
      =\|\nabla h\|_2^2+\kappa\|h\|_2^2+\mathbb E_\mu V''[h,h]
$$
on one-forms. All norms without further indication use $\mu$. The last term retains **both signs**. Here and below $C$ depends only on the group, representation and metric.

Let $F$ be any polynomial of degree at most $d\ge1$ **on each link separately** in the matrix entries and their conjugates. Its total degree may grow linearly in the four-volume. For example one can sum arbitrary products of Wilson loops with at most $d$ traversals per link in each product. No bound on the number, lengths or coefficients of the loops is used. Then
$$
 \boxed{\quad
  \|LF\|_2^2=W(dF)\ \ge\
     B [C d (1+\beta+\beta^{-1})]^{-C d}\|dF\|_2^2 .
 \quad}                                                        \tag{1}
$$
This holds at **every** coupling. In particular at logarithmic bare tuning, when $d=o(\beta/\log\beta)$ the price on the right is larger than every fixed negative power of the mesh denominator on the fine tail.

There is an observation estimate for *arbitrary* one-forms behind (1). Choose any collection $\mathcal P$ of plaquettes. For each of these independently choose a function $F_p$ of the whole configuration, smooth and of degree at most $d$ per link **on $p$ alone**. Its coefficients as a polynomial on these four links can depend freely on the other links. Put
$$
 b^2=\sum_{p\in\mathcal P}\sum_{e\in p}
       \mathbb E_\mu|h_e-(d F_p)_e|^2,
 \quad
 \epsilon=\sqrt{W(h)/B},
 \quad K_D=[C D(1+\beta+\beta^{-1})]^{C D}.
$$
If the union of the observed links is $k$-dense in the [perpendicular incidence graph](shift-link.md#1-statement), allowing $k=0$ for a cover, then
$$
                    \boxed{\ \|h\|_2\le K_{d+k}(b+\epsilon).\ }        \tag{2}
$$
There is **no compatibility condition** between the $F_p$. For a gradient $h=dF$ of a function using every representation one may, for instance, take on each face the best local approximation to the four derivatives by such a gradient. Thus for an eigenfunction of $L$ of eigenvalue $\lambda>0$ with $\lambda/B\le(2K_{d+k})^{-2}$, at least $(2K_{d+k})^{-2}$ of the squared gradient norm is required in these errors, counted with the displayed multiplicities.

The estimates are on the weighted Laplacian on configuration space. (1) is a bound on a second moment relative to a first moment. It does **not** give a first moment relative to the variance of $F$. The polynomial space is not invariant under $L$. A small-eigenvalue part can coexist with a large-eigenvalue part. Even a single physical-time propagation can generate unbounded representation degrees. These distinctions matter for the mass gap.

## 2. A plaquette raises four weights simultaneously

Fix $p$, writing its four links in the orientations along its boundary so $\tau_p=\operatorname{Re}\operatorname{Tr}(U_1U_2U_3U_4)/\dim$. Reversing any link is an isometry preserving Haar. Work over the complex numbers. On the four variables use the orthogonal Haar decomposition into matrix coefficients. Choose an integral regular dominant coweight $\omega$ in the coroot lattice, generic on the **finite** set of distinct highest weights occurring in the character and its conjugate. For a highest weight $\lambda$ put $l(\lambda)=\lambda(\omega)$. This is a positive integer for every nonzero dominant weight. Write $a$ for the largest height in the real character, attained at just one weight $\sigma$. In particular $a>0$. Use the sum of the four heights as grade, and $P_j$ for Haar projection to grade $j$ in these four variables. Products of grades $i,j$ have grade at most $i+j$. Link derivatives preserve the individual coefficient spaces.

We use the usual highest-weight facts, Schur orthogonality and the Casimir formula, for example [Etingof's lecture notes](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf). For a nonsimply connected group restrict to representations that descend. Regularity makes the top weight in a tensor product the sum of the weights. This summand occurs once since its highest line is the tensor product of the highest lines. Strict positivity of the scalar product between any two nonzero dominant weights follows from positivity of the inverse symmetrized Cartan matrix in an irreducible root system. Indeed a positive definite matrix with nonpositive off-diagonal entries and connected graph has strictly positive inverse, by the geometric series after scaling and subtracting from identity.

Let $A=4a$ and $t=P_A\tau_p$, a nonzero multiple of the character of the product in representation $\sigma$. On the summand with four highest weights $\lambda=(\lambda_1,\ldots,\lambda_4)$ of total grade $r>0$,
$$
  P_{r+A}\left(-\sum_{i\text{ on }p}D_i \tau_p\,D_i u\right)
     =\Big(\sum_j(\sigma,\lambda_j)\Big)P_{r+A}(t u).             \tag{3}
$$
Here $D_i$ ranges over orthonormal link rotations. In fact apply the nonnegative Haar Laplacian to $t u$ and subtract the two individual Laplacians. The product term is twice the displayed differential. The difference of the Casimirs $c(\lambda)=(\lambda,\lambda+2\rho)$ is $2(\sigma,\lambda_j)$ on link $j$. For $SU(2)$ on the unit three-sphere in its defining representation the grades can be taken to be the ordinary harmonic degrees, $a=1$, and the multiplier in (3) is exactly $r$. Different inputs at grade $r$ land in different summands $\lambda+(\sigma,\sigma,\sigma,\sigma)$.

**Quantitative injectivity.** The map in (3) on the whole grade $r$ has a left inverse of Haar operator norm at most $(C(r+1))^C$. To see this, for an irreducible of $G^4$ of dimension $n$ write a coefficient as $\operatorname{Tr}(M\pi(g))$. Replace $\pi(g)$ here by
$\pi(x)vv^*\pi(y)^*$ with $v$ a unit highest vector. The resulting function on $G^4\times G^4$ has squared Haar norm $\|M\|_{\rm HS}^2/n^2$ by two applications of Schur orthogonality. The original has squared norm $\|M\|_{\rm HS}^2/n$. Top multiplication becomes ordinary multiplication of the new functions, since the rank-one projector in the tensor product is already in the top summand on both sides. The symbol of $t$ is fixed, nonzero and real analytic. On the connected compact product its sublevel sets of modulus below $\delta$ have volume at most $C\delta^c$. Indeed use a finite cover on each member of which a real or imaginary part has a fixed directional derivative of finite order bounded away from zero, and apply the one-variable divided-difference bound on short segments. Analyticity and connectedness give such a derivative or a nonvanishing value at every point. A unit symbol has supremum at most $n$, bounded by $(C(r+1))^C$ by the dimension formula. Choose $\delta=(C(r+1))^{-C}$ small enough that the omitted squared norm is at most $1/2$. This gives the polynomial lower bound after multiplication and after returning to Haar norms. The positive factor in (3) has a uniform positive lower bound for $r>0$, by the finite set of fundamental weights. This proves the assertion.

Only $p$ itself can raise the grade by $A$. Every different elementary square shares at most one unoriented link with $p$ and can raise it by at most $a$. This remains true for a derivative of its coefficient in an arbitrary link direction. In particular applying $P_{r+A}L$ to a function polynomial in the four links gives the injective diagonal block in (3) times $\beta$, plus terms from grades **strictly above** $r$. The derivatives outside $p$ have not been integrated out.

## 3. Reading coefficients without changing the measure

A difficulty with (3) is that Haar projection on a square can cost exponentially in $\beta$ under the actual measure. A second difficulty is that projecting the same scalar error at every square separately might introduce a volume factor. Here is a local differential replacement that handles both.

The $F_p$ use grade $\le R=A d$ since each matrix factor costs at most $a$. The argument in fact allows any $F_p$ with this grade bound. $LF_p$ has grade $\le R+A$. For each $1\le j\le R+A$ there is an array-valued operator $J_j$ on the four links that reads the Haar coefficients of grade $j$ exactly on this band. In an orthonormal basis it has the form
$$
                 J_j=\sum_{1\le|\alpha|\le C d}
                       b_{j\alpha}(U_p)D_p^\alpha.              \tag{4}
$$
There is **no term of order zero**. The number of terms is at most $(C d)^{C d}$. For $m\ge Cd$ all coefficient derivatives of order $l\le m$ are bounded by $(C m)^{C d}(C d)^l$.

To construct it choose a basis of periodic one-parameter subgroups of the Lie algebra, with period $2\pi$. For example the conjugates of any nonzero integral circle span a nonzero invariant subspace and hence the whole simple Lie algebra. Use products for the four factors. The image of the ordered exponential coordinates contains a neighborhood of the identity. Repeat this fixed list a fixed number of times to cover the compact connected group $G^4$ by products. A coefficient on the band translated from the current point along this list is a trigonometric polynomial with individual frequencies at most $C d$. Indeed each circle is conjugate into a maximal torus and all weights of any one representation lie in the convex hull of its Weyl orbit. Recover its value anywhere from derivatives at zero through twice this frequency bound in each variable. Interpolation at the distinct integer frequencies gives these coefficients with sum of absolute values at most $(C d)^{C d}$ by the ordinary Lagrange formula. The derivatives are ordered invariant derivatives. One can choose the exponential coordinates measurably using finitely many local sections. For this use one extra final list, near identity and of full rank. Integrate the recovered value at $YU_p$ against the conjugate of each Haar basis function there, over $Y$. Only the basis function in this integral depends on $U_p$ in the coefficients of the differential operator. Its derivative bounds follow from the frequency and dimension bounds. The coefficient of the undifferentiated value vanishes, by applying the formula to a constant. This proves (4).

Use the [test norms and dual norms](shift-propagation.md#2-norms-for-differentiating-a-small-error) $|v|_l,n_l$ formed with derivative scale $M=C_0 m\sqrt B$ through order $m=C_1(d+k)$, with $C_1$ sufficiently large. The arrays here include the plaquette index. All entries use the **same full** law $\mu$. In particular a coefficient that depends only on the exterior is paired against tests allowed to depend on the *whole* configuration. We spell out the bookkeeping needed below.

* A chosen local derivative or adjoint derivative costs $CM$ and one order on the dual side. The scalar $L$ costs $CM^2$ and two orders. The sum of adjoint derivatives on an entire free array index costs $M$ into order one from $L^2$. The full gradient of a scalar, or of an array with the old indices retained, costs $CM$ from $L^2$ into order one, using $\|d_\mu^*v\|_2^2\le\|\nabla v\|_2^2+CB\|v\|_2^2$. Restrictions to an exterior in a row obey the same bounds by zero padding or by subtracting the finitely many local indices.
* Multiplication by a matrix on a fixed stencil of bandwidth $O(d)$ and norm $(C d)^C$ costs at most $(C m)^C$ at any of the orders. In fact its derivatives of order $l$ cost at most $(C d)^C(C d)^l$ by the circle argument and change of basis. Leibniz after normalization costs an additional $(1+C d/M)^m$ if $M=C_0 m\sqrt B$. To avoid paying this last factor at every step, for such growing-band multipliers one may **increase the test scale throughout to $M=C_0 m^2\sqrt B$**. We use this increased value from now on. The derivative, commutator and low-spectrum test bounds continue to hold with this larger scale, by the same proofs. Fixed stencil sizes and matrix dimensions polynomial in $d$ are absorbed. For (4) the cost is at most $(C m)^{C d}$ for the multipliers before charging the derivatives.
* Every positive-length derivative word on a square applied simultaneously to a single scalar is first a restriction of the full gradient, with bounded multiplicity on the first derivative, then chosen local derivatives. Thus its cost into order $l$ for a word of length $l$ is at most $(CM)^l$ from the scalar $L^2$ norm. This is the reason zero order in (4) would have been a problem.

## 4. The equation and its errors

Write $z=d_\mu^* h$, $\eta=dh$ and for each row $u_i=h_i-D_i F_p$, $w_i=u_i$ on $p$. Thus the row array of the $w_i$ has norm $b$. We never bound the array of exterior $u_i$ by repeating $h$ at all the squares. For $a'$ on $p$ and $i$ outside, the exact identity is
$$
         D_{a'}u_i=D_i w_{a'}+\eta_{a'i}.                     \tag{5}
$$
The indices commute since the links are distinct. We have
$$
        LF_p=z-\sum_{i\text{ on }p}D_i^* w_i
                -\sum_{i\text{ off }p}D_i^* u_i.              \tag{6}
$$
Apply $J_j$ for $j=r+A$, $1\le r\le R$. On the left this reads the exact coefficients. On the right it is just a differential operator, with **no** band assumption on $h$. For $s=C_2 d$ with a large enough fixed $C_2$, we get
$$
     n_s\big((P_{r+A}LF_p)_{p\in\mathcal P}\big)
          \le (C m B)^{C d} (b+\epsilon).                     \tag{7}
$$
Here projections in norms always mean the finite coefficient arrays. For $z$ and the middle sum this follows immediately from (4) and $\|z\|_2\le\sqrt B\,\epsilon$. For the last sum write $D_i^*=-D_i+D_iV$. Commute each $D_p^\alpha$ past $D_i^*$ first. In the commuted term use the rightmost derivative in the word in (5). The $w$ part contains just the exterior scalar operator $\sum_{i\text{ off }p}D_i^*D_i$ on $D_p^{\alpha'}w_{a'}$, since $D_i$ commutes with the word on $p$. The $\eta$ part is the exterior divergence of $D_p^{\alpha'}\eta_{a'i}$. For clarity, moving that divergence to a test gives the exterior gradient of the test with at most $|\alpha'|$ chosen adjoint derivatives. The gradient here retains a free index, so the normalized test norm bounds the whole array. And $\eta_{a'i}$ uses each original entry only a bounded number of times at fixed word, since $a'$ is on $p$.

The commutator terms contain derivatives of $D_i V$ on $p$. Only boundedly many $i$ contribute. Terms with **all** derivatives on the coefficient sum to $(J_j D_i V)u_i=0$ since this coefficient has grade at most $a$. Every remaining term differentiates $u_i$ at least once on $p$. Apply (5) again. The differentiated action coefficients are fixed-stencil functions of cost at most $B(C m)^{C d}$ including Leibniz multiplicities. This proves (7) with at most the order in (4) plus two. In particular no error in the hypotheses of (2) needs to be differentiated in the strong norm.

## 5. Descent and recovery

Write $c_r=(P_r F_p)_p$ in the same coefficient convention, omitting $c_0$. Let $s_r=s+2(R-r+1)$ for $1\le r\le R$. On projecting the scalar equation to grade $r+A$, the block from grade $r$ is $\beta$ times (3). Every block from grade $l>r$ costs at most $(C m B)^C$ from $n_j$ to $n_{j+2}$.

Indeed on each exterior coefficient the full scalar $L$ acts without any correction for links on $p$, since the coefficient is independent of them. The drift on exterior links in faces meeting $p$ can be subtracted once before projection and then put back by multiplying by the corresponding small matrices of Haar integrals. These are first derivatives on a bounded stencil. Faces disjoint from $p$ commute with projection. The Haar Laplacian and the other drift terms on $p$ are matrices with norm polynomial in $d,B$. This accounts for every term, including all derivatives of the freely varying exterior coefficients. The inverse in (3) uses a constant matrix.

Putting $x_r=n_{s_r}(c_r)$, (7) therefore gives
$$
         x_r\le E+Q\sum_{l>r}x_l,\qquad
 E=(C m (B+\beta^{-1}))^{C d}(b+\epsilon),\quad
 Q=(C m (B+\beta^{-1}))^C .
$$
The sum of the $x_r$ is at most $R(1+Q)^R E$. The large cost for reading coefficients in (7) is paid **once**, not at every descent. Reconstruct the four derivatives on $p$ by multiplying these coefficients by the differentiated basis functions. Grade zero drops out. Add $w$ and select one square per observed link. We have obtained
$$
            n_{s_1}(h_{\cup\mathcal P})
                    \le K_{d+k}(b+\epsilon).                   \tag{8}
$$

For a cover, test against the normalized projection of $h$ to the Witten spectrum below $B$, as in [strong norm recovery](shift-propagation.md#3-recovering-a-strong-norm-at-the-end). The remainder costs at most $\epsilon$. For a $k$-dense family, one can either start the [single-link propagation](shift-link-groups.md) at the higher dual order or use the following simple bound. Pair the observed components of $h$ with that same low projection. The squared norm of the observed restriction is at most
$$
                \|h\|_2\big(n_{s_1}(h_{\cup\mathcal P})+\epsilon\big).
$$
The strong single-link inequality gives $\|h\|_2\le K_k(\|h_{\cup\mathcal P}\|_2+\epsilon)$ for $k\ge1$. Squaring and using (8) proves (2), after enlarging $C$. Taking $h=dF$ with $F_p=F$ and a cover proves (1).

In the reverse direction, for any nonconstant $F$ of per-link degree at most $d$, the cyclic space of $F$ under $L$ cannot stay in finite local grades. In fact for a square on which the maximal grade $r$ of $F$ is positive, (3) shows that the maximal grade of $L^nF$ there is exactly $r+nA$. This is an exact statement about the interaction and holds even at fixed finite volume.

## 6. Exact singular values in the defining quaternion case

For $SU(2)$ one can make the conditioning of (3) explicit. Let $n_i$ be the four individual degrees in cyclic order and $r=\sum_i n_i$. On this summand the least **squared** singular value in Haar norm is
$$
          \frac{r^2}{4}\prod_{i=1}^4
            \frac{n_i+n_{i+1}+2}{(n_i+1)(n_i+2)}.               \tag{9}
$$
In particular for positive $r$ the inverse costs at most $2(1+r)^2/r$, without using sublevel bounds.

Use the symbol proof of (3) with the highest vector in $\mathrm{Sym}^{n_i}\mathbb C^2$. The coherent vectors are unit spinors raised to the $n_i$th tensor power. In the corresponding holomorphic variables (conjugate the second set of variables) multiplication by the symbol of $t$ is multiplication by one half times four factors $z_1w_1+z_2w_2$, each on a **disjoint pair** of spinors of degrees $n_i,n_{i+1}$. In the Fischer metric, monomials have squared norm equal to the multi-index factorial. The adjoint of the multiplication $M$ by one such factor is $M^*=\partial_{z_1}\partial_{w_1}+\partial_{z_2}\partial_{w_2}$. Direct commutation gives
$$
             \|M f\|^2=\|M^* f\|^2+(n+m+2)\|f\|^2
$$
on bidegree $(n,m)$. Equality at the minimum is attained by $z_1^n w_2^m$. To convert the Fischer norm to the matrix Hilbert–Schmidt norm divide the squared norm by $n!$ for each spinor of degree $n$, by the normalized monomial basis of the symmetric power. Then divide by $\prod_i(n_i+1)$ for Haar. Taking the ratio for degrees raised by one and multiplying by $r^2/4$ proves (9). For the stated bound use $n_i+n_{i+1}+2\ge n_i+2$.

## 7. Checks and scope

[Lean](../../../ym/lean/ym_mass_gap/shift/band.lean) checks the finite positive-order frequency extraction, the force identity from the product rule and Casimirs, the strict increase under iteration from injectivity of the top block, the summed descent, and the two-spinor norm calculation from the creation and annihilation identities. The group theory, differential estimates and their assembly in (1)–(2) are a paper proof.

The [independent calculation](../../../ym/experiments/shifted_band.py) uses the four-dimensional Wilson drift of all 38 faces incident to two parallel squares one unit apart. It applies the operator to a power of one trace times the second trace, differentiating all eight links, then reads the leading Fourier mode along a circle on the first square. The circle has diagonal weights $(N-1,-1,\ldots,-1)$ in the four face orientations. For the normalized trace metric the top Casimir cross term of two defining weights is $N-1$ on a link. With a power $k$ this predicts the coefficient of $\beta\,4k(N-1)$ times the product of the two leading modes. [Results](../../../ym/data/shifted-band.txt) for $SU(2)$ through $SU(6)$ at three couplings and three powers have maximum relative error below $4\times10^{-11}$. The script also tests the Fischer identity and the least singular value separately on 100 pairs of degrees. These tests concern the coefficients, without estimating the size of the constants in (2).

