# One missing link and the six paths around it

[All compact simple groups](shift-link-groups.md) · [Time cuts and the analytic estimates](shift-propagation.md) · [Signed energy](shift-signed.md) · [Continuum question](shift-edge.md)

In the quaternion realization of $SU(2)$ one can start propagation at **one edge**. The mechanism uses Lie brackets of the six three-link paths with common endpoints. The action first couples them through their sum. The brackets recover independent rotations inside each path. The Wilson action couples those rotations to each other on a different face.

## 1. Statement

Use the full four-dimensional Wilson torus of sides at least four, $\beta>0$, $B=1+\beta$ and the Witten form $W$ of [the time-cut calculation](shift-propagation.md#1-statement). Join two unoriented lattice links in a graph if they meet at a vertex and are perpendicular. A set $C$ of observed links is $k$-dense if every link is at graph distance at most $k$ from $C$. For every smooth one-form $h$ and integer $k\ge1$ there is an estimate
$$
 \boxed{\quad
   \|h\|_2 \ \le\
    \big[K k (1+\beta+\beta^{-1})\big]^{K k}
             \left(\|h_C\|_2+\sqrt{W(h)/B}\right)
   \quad}                                                   \tag{1}
$$
with an absolute constant $K$. No gauge invariance is needed. The coefficients of $h$ may use every link. A single link in each cube of a grid of side $l$ suffices for $k=O(l)$. Indeed one can follow nearest vertex paths, inserting an auxiliary incident perpendicular link at each collinear turn.

This proves a lower bound for the full signed energy of the compression to forms vanishing on just that set of components. A mode much below this bound necessarily responds on **every** $k$-dense set. The bound decays rapidly with $k$ and permits a spatially distributed mode of arbitrarily low energy.

## 2. Two rules for propagating information

We spell out the local algebra first. Statements that a scalar pairing $h(X)$ is controlled mean that it is obtained from the initially observed $h_i$ and from $z=d_\mu^*h,\ \eta=dh$ by finitely many local operations and the two identities below. The dual norm estimates, including what happens when two paths have close holonomies, are in sections 5–6. The vectors in a pairing are vector fields on the product of groups. We use $h$ also for the metric dual vector in differentials of functions.

If $h(X)$ and $h(Y)$ are controlled, then so is
$$
         h([X,Y])=Xh(Y)-Yh(X)-\eta(X,Y).
 \tag{2}
$$
Multiplication by smooth functions and addition are allowed. A second rule applies when $X$ is a Killing field for the product metric, such as a fixed left or right rotation of some links. In this case
$$
       \beta\, h(\nabla X S)
          = X z-L_\mu(h(X))-d_\mu^*(\iota_X\eta).
 \tag{3}
$$
In fact the Lie derivative along $X$ commutes with the ordinary codifferential. Its commutator with contraction by $\nabla V$ is contraction by $\nabla XV$ since $X$ preserves the metric. Now use Cartan's identity $\mathcal L_X h=d(h(X))+\iota_X\eta$.

In (3) we can apply further controlled Killing fields $Y$ to the **function** $XS$. This follows also from (2) and $[Y,\nabla XS]=\nabla (YXS)$. Thus the differential on $h$ of any iterated such derivative of $S$ is controlled. The first field in (3) need not itself preserve $S$. A full gauge rotation preserves $S$ and alone would give nothing from this rule.

## 3. Separating six paths

Write the observed link as $U$ oriented from $o$ to $o+d$. For each of the six signed transverse unit directions $m$ the path around a face has product
$$
     z_m=A_m R_m C_m^{-1}
$$
with $A_m$ from $o$ to $o+m$, $R_m$ parallel to $U$ at $o+m$, and $C_m$ from $o+d$ to $o+d+m$. The eighteen path links are distinct. Using either orientation on any link is an isometry.

The part of the exponent divided by $\beta$ involving $U$ is $U\cdot\sum_m z_m$ up to a constant. Start with all three components of $h$ at $U$. Apply (3) for left rotations of $U$, and take also a repeated derivative along one unit generator. The coefficients of $\sum z_m$ are then the three vectors $E_i U$ and $-U$ in $\mathbb R^4$. Differentiation of those coefficients on $h$ uses only the known link. Thus we control $h(Z_v)$ for all constant quaternions $v$, where
$$
              Z_v=\nabla\sum_m v\cdot z_m .
$$
The sum cannot yet be separated by linear combinations of $v$.

For one path use coordinates $x=A,\ y=AR,\ z=ARC^{-1}$. These are only coordinates. Take the gradient in the original metric on independent links. Its three **left velocities** in the new coordinates are
$$
        (a_v(z),2a_v(z),3a_v(z)),\qquad
        s_v+a_v=v\bar z,\quad s_v\in\mathbb R,\ a_v\in\operatorname{Im}\mathbb H .
$$
Indeed each original factor contributes the same left velocity to the final product when differentiated along the gradient. The calculation applies simultaneously on all paths.

Here is the key bracket. At coordinate number $r=1,2,3$ the left velocity of $[Z_v,Z_w]$ is
$$
 \begin{split}
  3r(s_v a_w-s_w a_v)+(3r-r^2)[a_v,a_w]
   &=r(9/2-r)\operatorname{Im}(w\bar v)\\
   &\quad +r(r-3/2)\operatorname{Ad}_z\operatorname{Im}(\bar v w).
 \end{split}                                                    \tag{4}
$$
To check the first line differentiate $w\bar z$ using $Z_v\bar z=-3\bar z a_v$ and subtract the reverse derivative. The bracket of fixed left multiplication velocities contributes $-r^2[a_v,a_w]$. For the second equality expand $w\bar v$ and $z\bar v w\bar z$.

Take the sum of the pairs $(v,w)=(1,i),(j,k)$ for the usual quaternion units. The second term cancels, leaving constant velocities with weights $(7,10,9)$ in color $i$. Use cyclic permutations for the other colors. Bracketing constant fields multiplies their weights and takes a signed color bracket. Thus the first three positive powers of these weights are available in every color. The Vandermonde determinant is nonzero. We have recovered a field acting on $x$ only, by the **same** left velocity on each path.

Write $L_c$ for such a simultaneous $x$ field, allowing the velocity $c(z)$ to be a function evaluated separately at each path's $z$. The bracket $[L_c,Z_v]$ for **constant** $c$ gives $L_{-[c,a_v]}$. Further constant brackets give $L_{T a_v}$ for every real three-by-three matrix $T$. Indeed
$$
 \operatorname{ad}_{e_i}\operatorname{ad}_{e_j}
       =4(e_j e_i^\top-\delta_{ij}I)
$$
span the matrix space. As $v$ varies, one component of $a_v$ already spans all real linear functions of $z$. Bracketing two $x$ fields multiplies their scalar weights since they do not move $z$. It follows that $L_{c P(z)}$ is available for any fixed polynomial $P$ of degree at most five and any fixed color $c$.

On the set where the six $z_m$ are distinct use the degree-five polynomial
$$
            P_m(w)=\prod_{\ell\ne m}
                       \frac{1-w\cdot z_\ell}{1-z_m\cdot z_\ell}.
 \tag{5}
$$
Expand it in fixed monomials, multiplying the already constructed fields by its coefficients **after** taking brackets. This recovers separate rotations of $x_m$ with $y_m,z_m$ fixed. Choosing the left velocity $\operatorname{Ad}_{A_m}c$ at $x_m$ gives the field
$$
              K_{m,c}:\quad A_m\mapsto A_m e^{tc},
                    \qquad R_m\mapsto e^{-tc}R_m .             \tag{6}
$$
All its other links are fixed. This is a genuine Killing field in the original product metric. It is the gauge rotation on just two of the links at $o+m$.


## 4. A different face recovers a single neighboring link

Take $m,n$ perpendicular to each other as well as to $d$. Among the links moved in (6) by the two respective fields, only $A_m,A_n$ lie together in any plaquette. They lie together in exactly one. Indeed $R_m,R_n$ are parallel with offset $m-n$ of length $\sqrt2$, and the crossed pairs $R_m,A_n$ and $R_n,A_m$ share no vertex. The unique face can be written $\operatorname{Re}(P Q)$ with $P=A_m^{-1} A_n$ and $Q$ the other two-link path back. The two rotations replace $P$ by $e^{-tc}P e^{sd}$ and do not touch $Q$.

Apply (3) and (2) to take derivatives of $S$ in both rotations, of positive orders one or two in each. Only this one face survives. For either rotation, the first derivatives span the imaginary quaternions and a second derivative gives the real direction. We thus control the differential on $h$ of
$$
                  \operatorname{Re}(a P b Q)
                  \qquad(a,b\in\mathbb H).
$$
These span the sixteen entries of $P\otimes Q$. Indeed the maps of $\mathbb H$ given by left and right multiplication by basis quaternions form an orthogonal matrix basis in Hilbert–Schmidt norm. To verify this, $\operatorname{tr}_{\mathbb R}(L_a R_b)=4\operatorname{Re}(a)\operatorname{Re}(b)$ by evaluation on $1,i,j,k$. Conjugating one of the tested variables for the scalar product is an isometry.

Contract $\delta(P\otimes Q)$ with $Q$ on the second factor. Since $|Q|=1$, the result is $\delta P$. In left coordinates $u_m=\delta A_m A_m^{-1}$ this gives
$$
                \delta P\,P^{-1}=\operatorname{Ad}_{A_m^{-1}}(u_n-u_m).
$$
So $h$ is controlled on differences of constant left multiplication fields on $A_m,A_n$. For fixed $m$ choose two distinct allowed partners $n,l$. The two differences share only $A_m$, and their Lie bracket is a pure rotation of $A_m$. By (2) and the span of color brackets we control all components on $A_m$. Reverse the observed edge to do the same at its other endpoint. This proves the claimed propagation to every neighbor in the link graph.

## 5. Quantitative bounds away from coincidences

Here are details ensuring that the above algebra gives a volume-independent estimate. Use the [derivative and dual norms](shift-propagation.md#2-norms-for-differentiating-a-small-error) there, now allowing a larger $R$. Fix a path of at most $k$ graph steps from an observed link to a target link. Use on each step the orientation starting at the common endpoint. Require all pairs of distinct staple indices at that step to satisfy $|z_m-z_n|>\delta$. Denote this intersection by $G$. On a translated family of paths allow a different $G$ on each row. Define $n^G_r$ by restricting tests in that row to be supported inside $G$. All differential operations in the estimates preserve support.

Take $M=a k$ with a fixed sufficiently large integer $a$. Choose, for example,
$$
            R=C_0 M^4 (k+1)^2\sqrt B/\delta^2,\qquad 0<\delta<1.
$$
This suffices for the uniform norm bounds through order $M$ in the time-cut proof. On $G$ the coefficients in (5) are bounded by $C\delta^{-10}$. Their derivatives of order $p$ are bounded by $C^{p+1}p!\delta^{-10-2p}$, by taking a complex neighborhood of radius $c\delta^2$ in the bounded stencil and using $1-z_m\cdot z_n=|z_m-z_n|^2/2$ at real points. Thus multiplication costs $C\delta^{-10}$ in the restricted dual norm by Leibniz. There is no need to estimate derivatives of a reciprocal outside $G$.

More explicitly, on a family of translates of one fixed path, suppose $n^G_r(h_{\rm start})\le b$ and $\epsilon=\sqrt{W(h)/B}\le b$. Every instance of (2) on fixed smooth local fields costs at most one extra order and a factor $C R$ on the sum of the preceding bounds and $\epsilon$. In (3) the cost is two orders and $C R^2/\beta$ on that sum. For the latter, $d_\mu^*(\iota_X\eta)$ is estimated in duality with the array of all first derivatives. Each link belongs to only boundedly many translates of the **current step's** fixed stencil. For $X z$, duality gives a single divergence applied to $\sum_{\rm rows} v_{\rm row} X_{\rm row}$, up to the weights for the selected fields. Its norm is at most $C R$ by the upper Weitzenböck bound, using the bounded overlap and first derivatives of these fields. This is the same summation as in [the mixed equations](shift-propagation.md#4-the-mixed-equations-on-an-observed-set). In particular $z$ is not copied with a factor growing like the number of sites. The $L_\mu$ term uses the dimension-free second-order estimate there. Local field combinations have bounded multiplicity in these arrays. Use the original smooth fields in brackets and (6) itself in (3) after obtaining the bound from (5). These operations involve only finitely many basis choices in a fixed stencil.

Increasing the fixed $a$ if needed therefore gives
$$
 n^G_{r+a}(h_{\rm next})\le
            [C R(1+\beta^{-1})/\delta]^a b
$$
whenever the final order is at most $M$. The same $G$ is used for every step and no intermediate cutoff is differentiated. Iteration starts with $b=\|h_C\|_2+\epsilon$ on any such family of translates starting in $C$. Families with fewer steps use monotonicity of the dual norm. A trivial path needs no separation restrictions.

## 6. Removing the exceptional configurations

For a fixed link, with all other links conditioned on, and a scalar $u$, one has for every round ball of radius $\rho\le1$ in that link
$$
 \int_{\rm ball} |u|^2\,d\mu_e
        \le C\rho^2\int (|D_e u|^2+B|u|^2)\,d\mu_e .
 \tag{7}
$$
In fact apply Hölder and the ordinary $H^1(S^3)\to L^6(S^3)$ inequality to the product of $u$ with the square root of the conditional density. The derivative cost of the product is the weighted integral of $|D_e u|^2+(\tfrac12\Delta_e V-\tfrac14|D_e V|^2)|u|^2$, with $\Delta_e$ the divergence Laplacian. This follows by integration by parts. The upper bound on the single-link second derivatives is uniform. The ball center can depend on all other links. For a bad pair $|z_m-z_n|\le 2\delta$ condition on all but $A_m$. The other path is disjoint and multiplications and inversion are isometries, so (7) applies with $\rho=C\delta$.

Choose a path for every target. They can be grouped into at most $C(k+1)^4$ families of translates by choosing one shortest graph path for each pair of directions and each relative offset. A path of length at most $k$ has endpoint offset of coordinate size at most $2k+2$ in a lift. For a fixed offset and directions, both sources and targets have no repetitions. This permits even small periodic boxes. Define a diagonal multiplier $\chi$ on target components by multiplying smooth cutoffs over the at most $15k$ pairs in that target's path. Use factors in $[0,1]$ which vanish when $|z_m-z_n|\le 5\delta/4$ and are one when $|z_m-z_n|\ge 2\delta$. Take
$$
                       \delta=c/(k\sqrt B)
$$
for sufficiently small absolute $c$. The componentwise union bound in (7) gives
$$
        \|(1-\chi)v\|_2^2\le C k\delta^2
                      (\|D v\|_2^2+B\|v\|_2^2)
                       \le \tfrac1{16}\|v\|_2^2                 \tag{8}
$$
for every $v$ on the spectral subspace $H\le B$ of the Witten operator. The last inequality uses the lower bound on $V''$ of order $-C B$ in operator norm and the bounded connection coefficients. Each target has its own union of exceptional events. We did not take the probability of a simultaneous good event over the torus.

For clarity, the cutoffs can be chosen with $|\chi v|_M\le C$ for unit $v$ on this subspace. Use a scalar cutoff in $|z_m-z_n|^2/\delta^2$ whose $p$-th derivative is bounded by $C^{p+1}(p!)^2$. Such a cutoff is obtained by integrating a normalized translate and rescale of $e^{-1/s}e^{-1/(1-s)}$ on $(0,1)$, extended by zero. The derivative bound follows by Cauchy on circles of radius a small fraction of the distance to the closer endpoint and maximizing $r^{-p}e^{-c/r}$. Composition with the local squared distance gives an ordered derivative bound $(C p^3/\delta^2)^p$ in the derivative array norm, by the partition rule and the analytic bounds of section 2 of the time-cut proof. In detail the products of factorials of the inner derivative orders times the factorial of the number of blocks are at most $p!$, and there are at most $p^p$ partitions. Products of at most $15k$ such cutoffs cost at most an additional $(15k)^p$ by distributing the derivatives. The chosen $R$ absorbs these factors and the binomial choices in the product with $v$. Now use [the low subspace estimate](shift-propagation.md#3-recovering-a-strong-norm-at-the-end).

Take $v$ to be the normalized projection of $h$ onto $H\le B$, unless that projection is zero and the claimed bound is immediate. Its pairing with $h$ differs from $\langle h,\chi v\rangle$ by at most $\|h\|_2/4$ by (8). Bound the latter pairing one family at a time by the restricted dual norm at order $M$ from section 5. The complementary high subspace costs $\epsilon$ by the spectral theorem. Absorb the quarter and the polynomial number of families. Substituting $\delta$ and $R$ gives (1).

In particular, at logarithmic tuning (1) excludes energy below any given inverse power of the mesh denominator on forms vanishing on a $k$-dense family for $k=o(\beta/\log\beta)$ and large cutoffs. The result uses one fixed set of components per estimate. It does not impose their vanishing for the response to a physical insertion. Deriving an infrared lower bound for arbitrary signed modes remains a separate problem.

