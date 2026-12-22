# Summing the kinetic drift without adding a fixed error at each step

[One-step expansion](shift_block_loop.md) · [Thermal calculation](shift_exponential.md) · [Constant flux on a cube](shift_logarithm.md)

Let $\eta_j$ be the zero-momentum kinetic coefficient in [the derivative induction](shift_block_derivatives.md). In the range of that induction the effective coefficient satisfies
$$
      \boxed{\quad \beta\eta_J
                   =\beta-\sigma J\log m+O_m(1+J/\beta),\qquad
                   \sigma=\frac{11 C_A}{24\pi^2}.\quad}              \tag{1}
$$
This is for the auxiliary blocking of the actual Wilson integral defined here. It does not import the drift of the published history. We use a background field calculation, a method in lattice gauge theory going back to work including [Lüscher and Weisz](https://arxiv.org/abs/hep-lat/9504006). For context on magnetic products see [Măntoiu and Purice](https://arxiv.org/abs/math-ph/0401043). The needed lattice product is derived below. The important choice in this proof is to regulate only the **two momenta perpendicular to the flux plane**. This leaves an exactly cyclic trace on every retained fiber of the Gaussian calculation.

## 1. Magnetic products of kernels

Use a unit color $Y$ and the constant flux in (2) of the [one-step calculation](shift_block_loop.md#3-reading-the-coefficient-on-a-magnetic-background), in symmetric gauge
$$
       U_\mu(x)=\exp\left(t\,Y(x_1\delta_{\mu2}-x_2\delta_{\mu1})/2\right).
$$
All operations in this background are jets through order two in $t$, meaning modulo $t^3$. The derivatives required of an action $H$ are its exponentially localized flat derivatives through order four. Let $K_t$ be its Hessian in translated link coordinates there and $D_t$ the covariant vertex difference, with sign chosen as in the block average. At this background $K_t D_t=0$ by gauge invariance and stationarity. On a complex eigenspace of $\operatorname{ad}Y$ of eigenvalue $i q$, use
$$
     (U_z f)(x)=e^{i q t (x_1 z_2-x_2 z_1)/2} f(x+z).
$$
An equivariant kernel has form $\sum k_z(t)U_z$ with matrices on internal indices. Indeed translating the background is a gauge change with exponent affine in the vertex, so the coefficient at $(x,x+z)$ is that at $(0,z)$ times exactly the displayed phase. The scalar response of a vertex gauge in this character applies to each link variation in the frame of its tail. Fields on the same charge can mix. Use $\operatorname{tr}$ including any multiplicities. At the end sum all charges, with the original factor $1/2$ in a real Gaussian log determinant. Complexification has not doubled the real dimension.

The symbols $k(p)=\sum_z k_z e^{ipz}$ multiply by
$$
 k\star l=
   \left.\exp\left[-\frac{i q t}{2}
        (\partial_{p_1}\partial_{p'_2}-\partial_{p_2}\partial_{p'_1})\right]
                     k(p)l(p')\right|_{p'=p}\pmod{t^3},              \tag{2}
$$
by $U_z U_w=e^{i q t(z_1 w_2-z_2 w_1)/2}U_{z+w}$. Adjoint is ordinary conjugate transpose of the symbol on real momentum. In particular $D_t$ has unchanged symbol $d_\mu=e^{ip_\mu}-1$, and $D_t^*D_t$ has symbol $\lambda=\sum|d_\mu|^2$ since only one direction occurs in each summand. The flat Taylor coefficients of the kernels after removing the phases have exponential tails with fixed constants. When taking the origin row, insert the polynomially growing background on at most two slots of the old derivatives and use exponential summability. Changes between log and translated coordinates use only polynomials of that growth. This proves the assertion and its Lipschitz version in the old tensor norms.

Fix $p_\perp=(p_3,p_4)$ away from zero modulo $2\pi$. Use the trace $\mathcal T$ integrating over $p_1,p_2$ with probability normalization and taking the matrix trace. It is cyclic since (2) differentiates in just these directions. This holds for rectangular products as well. If the constant term of $A$ is a positive invertible symbol on this fiber, define $\log_\star A$ by the resolvent integral as in the one-step note, inverting in (2). For this fixed fiber all inverses at zero order have positive gaps, and all integrals in the second-order construction converge at infinity by the differentiated resolvent estimates. In particular
$$
       \partial_s \mathcal T\log_\star A
              =\mathcal T(A^{-1}\star\partial_s A)
$$
for any extra parameter $s$ not in the product law, by cyclicity and integration in the resolvent parameter. Inverses and products in a fiber below use (2).

For invertible $R$, the trace log of $R^* A R$ equals that of $A$ plus that of $R^*R$. Vary $A$ from identity on the straight segment and use the derivative identity. Block unit triangular changes have zero log cost by varying the off-diagonal entries from zero. These facts prove the usual Schur complement and triangular determinant identities without requiring trace cyclicity on a momentum region with a cut in the flux plane.

## 2. A regulated quotient determinant

For a gauge Hessian $K$ with gauge map $D$ define
$$
  \Lambda(K,D)=
      \tfrac12\mathcal T\log_\star(K+D D^*)-\mathcal T\log_\star(D^*D).
$$
At zero field the first matrix is required positive and the columns of $D$ independent, as they are here. For any complement $W$ making $R=[D,W]$ invertible,
$$
       \Lambda(K,D)=\tfrac12\mathcal T\log_\star(W^* K W)
                          -\tfrac12\mathcal T\log_\star(R^*R).        \tag{3}
$$
Multiply $K+D D^*$ on the two sides by $R^*,R$ and eliminate its upper block $(D^*D)^2$. In particular replacing $K$ by $K/\eta$ changes only a constant independent of $t$. Complements on each retained fiber can be chosen by excluding the gradient direction in coordinate three or four, whichever has nonzero difference. For a fine matrix with internal block indices at fixed coarse $p_\perp\ne0$, the same axis works since shifting $m$ times in that direction has nontrivial phase.

Let $\mathscr B_\epsilon(H)$ be the second $t$ derivative of $\Lambda(K_t/\eta,D_t)$, summed over characters and integrated in $p_\perp$ outside the disk $|p_\perp|\le\epsilon$ with the remaining probability normalization. We claim
$$
       \mathscr B_\epsilon(H)=-\sigma\log(1/\epsilon)+\mathcal B(H)+o(1).
                                                                        \tag{4}
$$
The finite term $\mathcal B$ is uniformly bounded and Lipschitz in the flat derivatives through order four in the classes under consideration.

Here is the small-momentum calculation. Give $p$ weight one and $t$ weight two. Write $M=K_t/\eta+D_tD_t^*$. At $t=0$ it has symbol $|p|^2 I+O(|p|^3)$, and the term of weight two is
$$
               M_{\rm lead}=|p|^2 I+t R,\qquad
                R p=2i q\,(-p_2,p_1,0,0)^T
$$
with identity in the remaining color space. Indeed $M\star d=d\star\lambda$, and the terms of degree one in $p$ in its coefficient of $t$ give this equation by (2). Since $p$ is arbitrary that coefficient determines the whole constant matrix. In particular $\operatorname{tr}R^2=8q^2$ per color. A change of sign convention for charge has no effect on the square.

Only these leading symbols matter to the singular degree $-4$ of the second log derivative. More explicitly take a momentum ring of radius $\rho$ and rescale $p=\rho x$, the resolvent parameter $u=\rho^2 v$ and $t=\rho^2 t'$. In $(M+u I)/\rho^2$ the error at each coefficient through $t'^2$ relative to the leading model, with any fixed number of $x$ derivatives, is $O(\rho)$. This uses analytic symbols at each coefficient. Formula (2) is unchanged in the new variables. The recursive inverse uses the bounded inverse at degree zero with norm $O((1+v)^{-1})$. At degree two the difference of the two inverses is $O(\rho(1+v)^{-2})$, since each nonconstant coefficient either inserts a matrix between two resolvents or differentiates a resolvent. This bound is integrable. Undoing the scaling gives error $O(|p|^{-3})$ in the second log derivative, also with a Lipschitz constant of that size in the input jets. For the latter, divide the kinetic term by its own coefficient before comparing, so the two leading symbols are identical. The bound away from zero follows from ellipticity. This proves the required uniform integrability of the remainder.

For the scalar leading resolvent use $z=|p|^2+u$, $a=p_1^2+p_2^2$. Its inverse in (2) is
$$
       z^{-1}+t^2 q^2(-z^{-3}+2a z^{-4}).
$$
In fact the first Poisson bracket vanishes and the correction is $(q^2/(4z))(\partial_1^2+\partial_2^2)z^{-1}$. Thus the second derivative of the scalar log is $q^2(|p|^{-4}-4a/(3|p|^6))$. In the quotient determinant the four scalar contributions with weight one half and the negative scalar ghost leave one such copy. The constant $R$ commutes with the scalar symbol. Its additional contribution to the second derivative is $-\operatorname{tr}R^2/(2|p|^4)$. On a unit three-sphere the average of $a$ is $1/2$, so the angular mean of the coefficient at degree $-4$ is
$$
                  (1-2/3-4)q^2=-11q^2/3 .
$$
The cylindrical exclusion gives the same log coefficient as a radial exclusion. On each direction $\omega$ it sets the lower radius to $\epsilon/|\omega_\perp|$, with $|\log|\omega_\perp||$ integrable on the sphere. The upper endpoint can be a fixed small sphere. Dominated convergence gives the finite term after subtracting the log. With $\operatorname{area}(S^3)/(2\pi)^4=1/(8\pi^2)$ and $\sum q^2=C_A$ this proves (4), including the assertions on $\mathcal B$.

## 3. Comparing two neighboring meshes

Use a **coarse** flux $t$ and fine flux $t/m^2$. At the stationary pair from section 3 of the one-step note the joint translated quadratic form on fine links $a$ and coarse links $v$ is
$$
             \langle a,K_{t/m^2} a\rangle+\|\mathcal Q_t a-v\|^2,      \tag{5}
$$
where $\mathcal Q_t$ denotes the translated differential of $Q$. Translated frames may be chosen so the differential of the matching penalty has exactly this norm. The gauge map sends a fine vertex function to its fine gradient and the coarse gradient of its restriction to the centers. Indeed the coarse prediction intertwines these two gauge transformations. The matrices are equivariant under translations by blocks with the compensating gauge in the background. Use internal frames parallel transported from each block center. The fine operators then have (2) with the **coarse** phase because the area of a block square is $m^2$. This change of frames is unitary. Concretely, the phase along any fine displacement becomes the phase between the two block centers times the exponential of $iqt/m^2$ times the oriented area between the two lifted paths. That area depends on the internal sites, path choices and block displacement only.

Compute (3) for (5) in two ways on each retained coarse fiber. First replace $v$ by $v-\mathcal Q_t a$. Its form is identity and it has zero gauge variation. This triangular change leaves the quotient log equal to that of the fine theory. Alternatively use the tree links as coordinates along internal gauge orbits, plus a coarse vertex parameter. The choice of fine vertex parameters as root values and internal covariant tree differences is triangular along each tree, with unitary diagonal changes, hence no log cost. For the complement take the independent fine links at zero tree variation, with arbitrary $v$ in a complement to the coarse gradient. In (3) the frame determinant then reduces to the one for the coarse vertex and its complement. Indeed taking the tree rows first and eliminating the independent fine rows leaves exactly that matrix, up to permutations and unitary factors. Eliminating the remaining fine variables in the energy gives the positive conditional tree matrix $M_{\rm cond}(t)$ and the Hessian of $H^{\rm cl}$ at coarse flux by classical minimization. Thus the fine quotient equals
$$
                 \tfrac12 \mathcal T\log_\star M_{\rm cond}(t)
                         +\Lambda(K^{\rm cl}_t,D_t) .                \tag{6}
$$
This calculation uses unscaled $K$ throughout (5). Scaling either external quotient by its own positive constant has no effect on its second derivative by (3). The tree description of $H^{\rm cl}$ is independent of the tree at the level of these jets. Near the chosen field, changing tree applies a gauge rotation equal to identity at the centers. The critical pair is unique in the tree slice as a jet by invertibility. It follows that $H^{\rm cl}$ has all gauge and signed lattice symmetries in (4), including the same $\eta$ as its input by [the free calculation](shift_block_fourier.md). This also justifies taking the same classical jets before the signed average.

The trace per coarse cell of a fine log alone equals the sum over its internal sites of fine diagonal entries. The partial Fourier transform in the two spectator axes folds them by $p_\perp^{\rm coarse}=m p_\perp^{\rm fine}$ modulo $2\pi$. Thus, integrated over the retained fibers, the fine trace is $m^4$ times the fine trace with the pullback of that cutoff. This follows for products directly by writing the diagonal with all displacements in the flux plane summing to zero and transforming only the spectator axes. Resolvents obey the same identification because grouping the fine sites is an exact algebra map taking identity to identity, and inverses at each coefficient are unique. The factor $m^4$ cancels $(m^{-2})^2$ from the two flux derivatives. The pullback excludes a disk of radius $\epsilon/m$ at zero and the same disks at the other aliases. At fixed $m$ the latter have vanishing integral since the logarithmic singularity requires all four momenta to vanish. The conditional determinant has a massive inverse, so it admits removal of the cutoff directly. By the Haar cancellation in [the one-step calculation](shift_block_loop.md#3-reading-the-coefficient-on-a-magnetic-background), its half log gives exactly the kinetic coefficient $u(H)$ of $\mathcal U$. All the trace identities apply at the fixed positive exclusion before taking the limit.

Consequently
$$
        \mathscr B_{\epsilon/m}(H)=u(H)+\mathscr B_\epsilon(H^{\rm cl})+o(1),
    \qquad
        u(H)=-\sigma\log m+\mathcal B(H)-\mathcal B(H^{\rm cl}).       \tag{7}
$$
The flux plane could be any pair by symmetry. The correction after the signed average is therefore the same.

## 4. Summing the actual recursion

By [(1) of the one-step note](shift_block_loop.md#2-a-local-expansion), $\beta(\eta_{j+1}-\eta_j)=u(H_j)+O_m(1/\beta)$. The weighted row bound controls the two momentum derivatives in computing $\eta$. The same estimates through fourth order and the Lipschitz property in (4) allow $\mathcal B(H_j^{\rm cl})$ to be replaced by $\mathcal B(H_{j+1})$ in (7) at cost $O_m(1/\beta)$. The two finite parts are from the same cutoff convention. Thus
$$
      \beta\eta_J=\beta-\sigma J\log m+
                  \mathcal B(H_0)-\mathcal B(H_J)+O_m(J/\beta).
$$
This proves (1). In particular $O_m(1)$ errors in the one-step finite parts have not been added $J$ times.


## 5. Independent checks of the local coefficient

The [finite calculation](../../../ym/experiments/shifted_flux.py) uses a nearest-neighbor scalar symbol. At fixed spectator value $M$ it computes the coefficient by two methods. For the closed-walk method the second flux derivative of $\log_\star(M+4-\mathrm{adjacency})$ is
$$
      \sum_{n\ge1}\frac{1}{n(M+4)^n}
       \sum_{\omega:0\to0,\,|\omega|=n}{\rm area}(\omega)^2 .
$$
Each time a step from $(x,y)$ adds $x\,dy-y\,dx$ to twice the signed area, propagate the count and its first two moments by integer arithmetic. For $n\le128$ compare this partial sum to integration of the scalar resolvent coefficient in the flux plane. At small $M$ integrate on dyadically refined panels and add the leading spin term $-4/(M+\lambda_{12})^2$. Multiplying the two integrals by $4\pi M$ should give $1/3$ and $-4$ in the limit. The [output](../../../ym/data/shifted-flux.txt) checks these signs and factors. This test is specific to the singular symbol and does not check the nonlinear recursion.

