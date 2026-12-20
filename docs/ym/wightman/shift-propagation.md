# A small signed energy forces a response on every family of time cuts

[Single-link version](shift-link.md) · [The signed variation](shift-signed.md) · [Two plaquettes](shift-bracket.md) · [Continuum question](shift-edge.md)

Here is a quantitative propagation result for the **full Wilson Witten operator**, including the term in the Wilson Hessian that can have either sign. No independence of the test field from any of the links is required. The argument uses the differential of a three-link path as well as that of a face. It works for the four-dimensional periodic Wilson law at arbitrary positive coupling.

## 1. Statement

Use a compact connected simple matrix group with any fixed faithful unitary representation. Take sides at least four and keep the [metric and action](shift-bracket.md#1-the-estimate), $V=\beta S$, $\mu=Z^{-1}e^{-V}dU$. Denote by $X_t$ the spatial links at time $t$ and by $q_t$ the outgoing time links. Select a nonempty collection of temporal indices with successive cyclic gaps at most $k$, counting a full period for a singleton. Let $C$ contain the links $q_t$ at these indices. These cuts can have any spatial area.

Write $B=1+\beta$ and
$$
 W(h)=\|dh\|_2^2+\|d_\mu^*h\|_2^2
      =\|\nabla h\|_2^2+\kappa\|h\|_2^2
           +\mathbb E_\mu V''[h,h].
$$
The second equality is the weighted Weitzenböck formula. Norms include the integral over **all** links, and $h_C$ denotes restriction of the components alone. There is a fixed integer $a$ and a constant $K$, depending only on the group and realization, such that for every smooth one-form $h$,
$$
 \boxed{\quad
 \|h\|_2 \le
 \left(\frac{K k^a B^{a/2}}{\beta}\right)^k
       \left(\|h_C\|_2+\sqrt{W(h)/B}\right).
 \quad}                                                     \tag{1}
$$
In the fundamental quaternion realization of $SU(2)$ one may take $a=4$. Thus the compression of the Witten operator to forms with **zero components on $C$** has a volume-independent lower bound
$$
               B\left(\frac{\beta}{K k^4 B^2}\right)^{2k}.
 \tag{2}
$$
In particular at $k=1$ all spatial one-forms, including fields that use all time links, have signed energy at least $c/\beta$ times their norm squared for $\beta\ge1$. Any fixed number of consecutive time layers can be left fully active by using the corresponding larger $k$. Interchanging coordinates gives the result in any normal direction.

For a scalar eigenfunction $L_\mu f=\lambda f$ with $L_\mu=d_\mu^*d$, apply (1) to $h=df$. Then $W(h)=\lambda\|h\|_2^2$. If $\lambda$ is below one quarter of (2), a fixed fraction of this derivative must appear at the observed time cuts, even for an eigenfunction using the full lattice. This does not exclude fields whose derivative is distributed over all directions and times.

## 2. Norms for differentiating a small error

Let $D_i$ run over left multiplication velocities $E U_e$, with an orthonormal Lie basis on each link. Use these coordinates for all arrays, so $D_i$ on components is ordinary differentiation. Write $D^j$ for the array of all ordered derivatives of length $j$. For an integer $m\ge1$ put $R=C_0 m\sqrt B$ with a sufficiently large fixed $C_0$. Use the following test and dual norms through order $m$:
$$
 |v|_r=\max_{0\le j\le r} R^{-j}\|D^j v\|_2,\qquad
 n_r(u)=\sup_{|v|_r\le1}|\langle u,v\rangle_\mu|.
$$
Tests can be smooth. In particular $n_0=\|\cdot\|_2$ and $n_r$ decreases in $r$. Arrays have the ordinary sum of squares. A restriction to components costs one. In estimating a finite number of concatenated arrays one can use the triangle inequality. Constants below are independent of $m$, the sides, the cuts and the number of array components.

Here are the norm facts needed in the proof. A local coefficient matrix below has bounded row and column multiplicities, each entry given by one of a fixed finite collection of real analytic functions of a bounded stencil of group elements. Frames, trace derivatives, and their fixed finite matrix products are examples. A left inverse of a full-column-rank local matrix over its compact stencil space is also allowed, using $(A^\top A)^{-1}A^\top$ on that stencil.

* Multiplication by these matrices costs at most a constant at order $r$, on either norm. Indeed derivatives of order $p$ have entrywise bound $C^{p+1}p!$ by compact analytic charts, also for ordered invariant derivatives. One can use the holomorphic extension along $p$ successive complex exponential parameters of radius $c/p$ and the Cauchy estimate, absorbing $p^p/p!$ exponentially. The derivative indices for a fixed entry have only a bounded number of choices per derivative. By the multiplicity bound the same estimate, with increased $C$, works in operator norm into arrays carrying the derivative indices. Leibniz gives a sum bounded by $C\sum_{p\le r}(C r/R)^p$.
* A selected derivative $u_\ell\mapsto D_{i(\ell)}u_\ell$ costs $C R$ from $n_r$ to $n_{r+1}$. A bounded number of duplications and reindexings is harmless. To see the dual assertion use $D_i^*=-D_i+D_i V$. At order zero
$$
       \|D_i^*v\|_2^2=\|D_i v\|_2^2+\mathbb E(D_i^2 V)|v|^2
          \le\|D_i v\|_2^2+C B\|v\|_2^2 .
$$
  In higher derivatives commute $D_i^*$ to the left. The commutator with $D_j$ has a constant first-order part on a common link and the multiplication $D_j D_i V$ of size $O(B)$. Summing over the positions of the commutator costs $C r(R+B)$ at order $r$, which would lose a factor. For the first-order part use the missing derivative in that commutator: for $j$ derivatives on $D_i^*$ the resulting words have length $j$, not $j+1$. The normalized bound is $C j(1+B/R)$, at most $C R$. For the multiplication terms distribute all preceding derivatives by the preceding analytic estimate. The same proof applies to $D_i$ in place of its adjoint. A weighted divergence summed over a free index acting on an error measured only in $L^2$ costs $R$ into $n_1$, by duality with the array of all first derivatives.
* The componentwise scalar operator $L=\sum_i D_i^*D_i$ costs $C R^2$ from $n_r$ to $n_{r+2}$. At order zero the Bochner identity for scalar tests bounds $\|Lv\|_2^2$ by $C(\|D^2v\|_2^2+B\|Dv\|_2^2)$, since the connection has bounded link coefficients and $V''$ has bounded row and column sums of order $B$. For the higher orders,
$$
                [D_i,L]=\sum_j A_{ij} D_j .
$$
  The unweighted Laplacian commutes with the rotations. Differentiating the drift gives a local matrix $A/B$ of the above type. For $D^j L$, each of $j$ commutator positions contributes at most $C B R^j |v|_{j+2}$, by distributing the preceding derivatives on $A$ as above. Thus $|Lv|_r\le C R^2|v|_{r+2}$. Duality proves the assertion. This argument avoids tracing an array of second derivatives at a cost proportional to the dimension.

Only a fixed finite list of local matrices is used below. Increase $C_0$ once for that list.

## 3. Recovering a strong norm at the end

Let $H=dd_\mu^*+d_\mu^*d$ on one-forms. On its spectral subspace $H\le B$,
$$
                         |v|_m\le\|v\|_2 .
 \tag{3}
$$
Indeed in the chosen coordinates $H=L+T D+U$. The first-order operator $TD$ is a fixed sum of derivatives along the component's own link with bounded constant matrix coefficients, from the Levi-Civita connection. The zero-order term $U/B$ is local analytic with the bounds of section 2, including the connection applied to the drift. This follows by expanding the covariant derivative as the derivative in the invariant frame plus the constant half-bracket.

Induct on $j$, with the estimates through order $j$ for every vector in the subspace. Pair $D^j v$ with $L D^j v$. The result is $\|D^{j+1}v\|_2^2$. Substitute $Lv=Hv-TDv-Uv$. The term involving $Hv$ uses the induction hypothesis on $Hv$ and the spectral bound. The commutators and $U$ use section 2. Thus for $x=\|D^{j+1}v\|_2$,
$$
       x^2\le C(j+1) B R^{2j}\|v\|_2^2+C R^j\|v\|_2 x.
$$
This gives $x\le R^{j+1}\|v\|_2$ with the same sufficiently large $C_0$. The induction starts with the norm itself. All these low spectral vectors are smooth by ellipticity at finite volume. Testing against the normalized low projection, and using the spectral theorem above $B$, gives
$$
                  \|h\|_2\le n_m(h)+\sqrt{W(h)/B}.
 \tag{4}
$$
No regularity beyond the quadratic form bound is needed of the high-frequency part.


## 4. The mixed equations on an observed set

Put $z=d_\mu^*h$, $\eta=dh$ and $\epsilon=\sqrt{W(h)/B}$. Both error arrays have norm at most $C\sqrt B\,\epsilon$. Suppose $E$ is a set of links with $n_r(h_E)\le b$, where $b\ge\epsilon$. In indices denoting distinct links,
$$
      D_i h_j-D_j h_i=\eta_{ij},\qquad \sum_j D_j^* h_j=z .
$$
For each $i$ on $E$ define a row
$$
      F_i=\sum_{j\ \mathrm{off}\ E} (D_iD_j S) h_j .
$$
We claim the simultaneous estimate
$$
                    n_{r+2}(F)\le C R^2 b/\beta .               \tag{5}
$$
In $D_i z$ commute $D_i$ past $D_j^*$ on distinct links. The commutator is $\beta D_iD_j S$. Replace $D_i h_j$ by $D_j h_i+\eta_{ij}$. The result, writing $j\sim_0 i$ for the same underlying link, is
$$
 \begin{split}
 \beta F_i={}&D_i z-\sum_{j\not\sim_0 i}D_j^*\eta_{ij}
 -\sum_{j\sim_0 i} D_i D_j^* h_j
 -\Big(L-\sum_{j\sim_0 i}D_j^*D_j\Big)h_i\\
 &-\beta\sum_{j\ \mathrm{on}\ E,\ j\not\sim_0 i}(D_iD_j S)h_j .
 \end{split}
$$
The second term uses the full divergence bound of section 2. For the first term, where $z$ is a single scalar, the dual operator is $\sum_i D_i^*v_i=d_\mu^*v$ with zero padding to all indices. Its norm is at most $C R |v|_1$ by the **upper** Weitzenböck bound on $W(v)$ and $\|d_\mu^*v\|^2\le W(v)$. The other terms use only selected derivatives, $L$ and local multiplication. This proves (5).

Further differentiate the **coefficients alone** of a row in (5) along links on $E$. Each such differentiation increases the dual order by one and the upper bound by a factor $C R$, for any fixed maximum number of derivatives. The derivatives can use any prescribed bounded stencil at each row. Indeed differentiating the whole row has this cost. The difference involves $D_\ell h_j=D_j h_\ell+\eta_{\ell j}$ for $\ell$ on $E$ and $j$ off it. Here $j$ is local, so the difference costs at most $C R b$ in $n_{r+1}$. This fits the claimed allowance since $R^2\ge\beta$. The same observation applies at each subsequent differentiation. All statements apply when the indicated order is at most $m$.

## 5. From normal links to both banks of a cut

Begin with $E$ consisting of $q_t$ for the selected times. At each spatial bond $e=ij$ in such a layer differentiate the row for $q_{t,i}$ along $q_{t,j}$, taking all colors. The result selects just the temporal face on this bond. Further coefficient differentiations along these same two time links give the mixed derivatives in [the bond calculation](shift-signed.md#1-extracting-the-positive-difference), with the two unknown variations $h_{X_t,e},h_{X_{t+1},e}$. Terms from components already on $E$ have been removed. The mixed tensors of orders two through $p$ have a uniformly bounded analytic left inverse for a fixed $p$, by the compactness argument there. The tensors use invariant derivatives at the actual links. Frame changes or inversion cause no difficulty since these words include all lower mixed orders. Applying the left inverse gives
$$
       n_{r+p+1}(h_{X_t},h_{X_{t+1}}) \le C R^{p+1} b/\beta
 \tag{6}
$$
simultaneously for all the cuts. Duplicated components can be discarded. The loss of two orders in (5) already accounts for the first differentiation in $q_{t,i}$.

For quaternions one can take $p=3$. The mixed tensor on the two tangent spaces is the restriction of the real four-by-four matrix $M$ in [the one-spin argument](shift-signed.md#2-a-sharper-estimate-for-unit-quaternions). Two derivatives along a unit tangent on one sphere give the negative radial vector, so the third derivatives include the radial-tangent and tangent-radial entries. The only omitted entry is radial-radial, of squared modulus at most $\|M\|_{\rm op}^2\le\|M\|_{\rm HS}^2/2$. This gives a uniform lower bound before any integration.

## 6. Advancing one layer

Suppose now that $E$ contains $X_{t-1},q_{t-1},X_t$, and we want $q_t,X_{t+1}$. In the row for a spatial link $X=X_{t,e}$, all terms from spatial faces and the preceding time face have disappeared. The new face uses the path
$$
             Q=q_i Y_e q_j^{-1},\qquad q=q_t,\quad Y=X_{t+1}.
$$
With the already observed components set to zero, the row is, up to sign, an $X$ derivative of $\tau(X^{-1}\delta Q)$. Here $\delta Q$ is the differential of this product in the remaining components of $h$. Further coefficient differentiations along $X$ recover $\delta Q$ with a bounded analytic left inverse using orders one through a fixed $p'$. Indeed if all positive order derivatives vanish at one $X$, this function of $X$ is constant by analyticity. Its mean is zero, and at $X=Q$ its first derivatives detect the entire tangent vector at $Q$. Compactness of the unit tangent bundle gives the finite order. For quaternions the three tangents and one radial second derivative suffice, so $p'=2$.

Consequently $n_{r+p'+1}(\delta Q)\le C R^{p'+1} b/\beta$. Adding back already observed components costs at most $C b$. This gives the estimate for the actual differential on $h$ even if neighboring fronts have met. To separate the three links, use right multiplication coordinates $u_i=q_i^{-1}\delta q_i$ and left multiplication coordinates $w_e=\delta Y_e\,Y_e^{-1}$. The bounded quantity in the frame at the upper end of $q_i$ is
$$
           q_i^{-1}(\delta Q\,Q^{-1})q_i
              = u_i+w_e-\operatorname{Ad}_{Y_e}u_j .          \tag{7}
$$
A bound only for this sum would leave an arbitrary upper vertex rotation.

For a fixed color $c$ the pairing of (7) with $c$ is $h(Z_{e,c})$. The vector field $Z_{e,c}$ has right multiplication velocities $c,-\operatorname{Ad}_{Y_e^{-1}}c$ on $q_i,q_j$ and left multiplication velocity $c$ on $Y_e$. Use two different spatial bonds $e,f$ outgoing at $i$. They share just $q_i$. The coefficients on the other links are independent of $q_i$ and the private links of the other field. Thus
$$
                 [Z_{e,c},Z_{f,d}]=D^{\rm right}_{q_i,[c,d]},
$$
where $D^{\rm right}$ denotes right multiplication velocity. By the definition of exterior derivative,
$$
 h([Z_{e,c},Z_{f,d}])=
     Z_{e,c}h(Z_{f,d})-Z_{f,d}h(Z_{e,c})-\eta(Z_{e,c},Z_{f,d}).
$$
Each field uses a bounded stencil and has analytic coefficients. The cost in the dual norm is one more order and a factor $C R$. Brackets span the simple Lie algebra, so we obtain $u_i$ at every vertex, then $w_e$ by (7). The bound is
$$
          n_{r+p'+2}(h_{q_t},h_{X_{t+1}})\le C R^{p'+2} b/\beta .
 \tag{8}
$$
The choice of two outgoing edges can be made the same way at every site. Every error component has bounded multiplicity. This step uses noncommutativity a second time, independently of the local inverse in section 5.

## 7. Iteration and scale

Set $a=\max(p+1,p'+2)$ and $m=ak$. Use (6) at the initial cuts and apply (8) in each of the next $k-1$ steps, simultaneously at the translates of the cuts. At each step adjoin the new components to $E$ and keep the old ones, using the larger dual order. Overlapping sets can be partitioned. Each step multiplies the bound by at most $C R^a/\beta$ including the old terms. Starting with $b=\|h_C\|_2+\epsilon$ we have covered every link at order $m$. Now apply (4). Since $R=C_0 ak\sqrt B$, this proves (1).

In particular, for $\beta\to\infty$ the lower bound (2) is still $\exp(-o(\beta))$ when $k=o(\beta/\log\beta)$. At logarithmic bare tuning this excludes a Witten mode of energy polynomially small in the mesh denominator confined between cuts at such spacings. The result uses the full Wilson density in the derivative norms. It is not a conditional spectral-gap estimate after freezing the observed links. The compression retains derivatives with respect to those links. Also, the absence of an observed component on $h$ cannot be inferred merely from its source being supported on one slice when solving a Witten equation.

