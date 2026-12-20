# A block average with a smooth lift and a massive conditional Gaussian

[Large field estimate](shift-repair.md) · [Wilson tori](shift-torus.md)

We use a new auxiliary blocking for the thermal integrals. It can start at any Wilson coefficient. It does not change the Wilson integral and does not identify this blocking with the published construction. Constants depending on a large **fixed** block factor $m$ are denoted by $C_m$. Other constants in the smoothing and contraction estimates are independent of $m$.

## 1. Coarse prediction

Take odd $m$ and put $B_y=my+[-(m-1)/2,(m-1)/2]^4$. For each $x\in B_y$, transport from $my$ to $x$ by a shortest coordinate path, averaging the products over coordinate orders and projecting the ambient matrix average to the nearest point of the group. Denote the result by $P_y(x)$. For one coarse link $(y,\mu)$ average
$$
          P_y(x)\, U[x,x+m e_\mu]\,P_{y+e_\mu}(x+m e_\mu)^{-1}
                  \quad (x\in B_y)
$$
over $B_y$ and project in the same way. Call this $Q_\mu(U;y)$. At sufficiently small fine plaquettes these operations all take place inside fixed tubular neighborhoods, by comparison of paths using $O_m(1)$ plaquettes. They commute with left and right translations, inversion, and hence with gauge rotations of the fine field, with the rotations at the centers acting on the coarse links. The rule respects signed coordinate permutations. Take the coarse link $V=Q\exp(\xi)$, independently per link given $U$, with the group noise of density
$$
            c_\beta^{-1} {\bf1}_{\|1-W\|\le r_0}\exp(-\beta s(W)),
       \qquad s(W)=\tfrac12\|I-W\|^2,\quad W=\exp(\xi).
$$
Here $r_0$ is fixed and sufficiently small. Extend the kernel away from small fields by using an independent Haar link when any of its required projections is outside the chosen neighborhoods. The validity checks can be taken invariant under reversal. The law of each application is equivariant, including at the extension, and the kernels use independent local random variables. The dependence cone has an absolute radius in the units of the final mesh. A coarse plaquette defect above $\delta$ requires either one of four noises above $\delta/8$ or $\sum f_p^2\ge d_0\delta^2$ in a fixed fine window, $d_0>0$ depending on $m$. To see this compare all paths in the window in its coordinate tree gauge. The probability bound for the noise follows from $c_\beta\ge c\beta^{-d/2}$ and the displayed density. Thus the geometric and noise assumptions of [the reflection argument](shift-repair.md) hold.

Use Lie algebra coordinates with the invariant trace metric. The linearization of $Q$ is
$$
 \mathcal Q A=\mathcal B A-dP A,\qquad
  (\mathcal B A)_\mu(y)=m^{-4}\sum_{x\in B_y}\sum_{j=0}^{m-1} A_\mu(x+j e_\mu),
$$
where $P A$ is the block average of the line sums to $x$, also averaged over the path orders. Use $d\phi(x,\mu)=\phi(x+e_\mu)-\phi(x)$ and use $d_1$ for curl. With $\bar P$ the simple block average on vertices,
$$
 \mathcal B d=d\bar P,\qquad P d\phi=\bar P\phi-\phi(m\,\cdot),\qquad
                  \mathcal Qd\phi=d(\phi(m\,\cdot)).
$$

## 2. Hessian and output bounds

Work first on $\mathbb Z^4$. The fine quadratic form has symbol $K(p)$ on links, scalar in color. It is translation invariant, has the full signed coordinate symmetries and
$$
 \begin{split}
  c\,D(p)\le K(p)&\le C\,D(p),\qquad D=\lambda I-d d^*,\\
             d_\mu(p)&=e^{ip_\mu}-1,\qquad \lambda=d^*d,\\
      K(p)&=\eta D(p)+O(|p|^3),\quad 1/2\le\eta\le2 .
 \end{split}                                                       \tag{1}
$$
The inequalities are on the real torus. Require also a fixed exponential row bound $\sum_x e^{\rho|x|}\|K(x)\|\le M$, $\rho>0$. In holomorphic formulas a star uses the transpose at negative argument for real lattice kernels. The stars on inverses and products have the corresponding meaning.

The output form $K'$ is the minimum over $A$ of the quadratic form
$$
         \langle A,KA\rangle+\|\mathcal Q A-v\|^2                     \tag{2}
$$
at fixed $v$. The minimizer is defined up to gradients with potential zero at block centers. One may fix any tree in each $B_y$ rooted at $my$ and set the corresponding links of $A$ to zero. On these independent coordinates the conditional Hessian is denoted by $M_0$, using the half quadratic form convention.

For all sufficiently large $m$ depending on the input constants in (1) and the row bound, the following estimates hold.

* $K'$ has (1) with the **same $\eta$** and with lower and upper constants and a positive strip of bounded holomorphy independent of the input constants. This means the constants can be fixed first with slack for both $D$ and the outputs, then $m$ taken sufficiently large. Uniformity here uses the range of $\eta$.
* There is a translation equivariant linear minimizing lift $T v$, without tree constraint, satisfying
$$
 \sup_x\sum_E e^{b|x/m-y_E|}
        \big(m|T_{x,E}|+m^2|\nabla T_{x,E}|\big)\le C .               \tag{3}
$$
Here $x$ includes a fine link direction, $E=(y_E,\mu)$ is a coarse link, $\nabla$ is any unit forward difference retaining the fine direction, and $b>0,C$ are absolute for the stated range of $\eta$. The curl of this lift is also that of the tree solution.
* $M_0$ has lower and upper bounds $c_m I,C_m I$ and $M_0^{-1}$ has absolutely summable rows with weight $e^{b|y-y'|}$ on block indices, now with constant $C_m$. The exponent can be fixed independently of $m$.

## 3. Minimization in momentum space

Write
$$
 q_l=(p+2\pi l)/m,\quad l\in[-(m-1)/2,(m-1)/2]^4\cap\mathbb Z^4,\qquad
 \varphi_l=m^{-4}\sum_{x\in B_0} e^{iq_l x}.
$$
The symbol $B_l$ of $\mathcal B$ on this frequency is diagonal, with entries $\varphi_l\sum_{j=0}^{m-1}e^{ij(q_l)_\mu}$. In particular $B_l d(q_l)=\varphi_l d(p)$. In each coarse frequency fiber write $A=\sum_l a_l e^{iq_l x}$. The fine energy per block is $m^4\sum_l a_l^* K(q_l)a_l$. For $l\ne0$ let $C_l=(K(q_l)+d(q_l)d(q_l)^*)^{-1}$. Define
$$
  H=m^4 B_0^{-*}K(q_0)B_0^{-1},\qquad
  D_h=I+m^{-4}\sum_{l\ne0}B_l C_l B_l^*,\qquad
  K'=(I+H D_h)^{-1}H .                                            \tag{4}
$$
A solution for the averaged map $\mathcal B$, prior to the endpoint correction, is
$$
    a_0=B_0^{-1}(I-D_h K')v,\qquad
    a_l=m^{-4} C_l B_l^* K'v\quad(l\ne0).                           \tag{5}
$$
Indeed $H$ and $K'$ kill $d(p)$ and have range transverse to it. Thus the high sources $B_l^* K'v$ are transverse, the residual $v-\sum B_l a_l$ is $K'v$, and $m^4K(q_l)a_l=B_l^*K'v$ for every $l$. This proves stationarity and the value. The maps $\mathcal B,\mathcal Q$ differ by a coarse gradient, freely adjustable at zero fine cost. In section 4 we implement that adjustment smoothly.

We include estimates near the edges of momentum space. Work on $|\operatorname{Re} p_\nu|\le \pi+c'$ in a fixed thin complex strip. With $w_l=\prod_\nu(1+|l_\nu|)^{-1}$, the geometric sum gives
$$
   |\varphi_l|+m^{-1}\|B_l\|\le C w_l,\qquad
                   \|B_0^{-1}\|\le C/m .
$$
For $l\ne0$, $\|C_l\|\le C m^2/|l|^2$ with absolute constant when $|\operatorname{Re} q_l|$ is sufficiently small depending on the input. This follows by perturbation of the quadratic leading term, since the imaginary shift is $O(c'/m)$ and the real momentum is at least $c|l|/m$. On the rest of the torus use the same estimate with an input-dependent constant, by ellipticity and the input row bound, for $m$ large. This second part contributes a tail tending to zero in all sums below, uniformly in the input class. In particular $D_h$ is uniformly bounded in a fixed strip and $I\le D_h\le C I$ on real frequencies. The central $H$ is bounded in this strip, and comparable with $D(p)$ for real $p$, since $B_0$ has singular values comparable with $m$ and carries the gradient line to the gradient line. At zero its leading term is $\eta D(p)$. For real $p$ use
$$
              K'=H^{1/2}(I+H^{1/2}D_h H^{1/2})^{-1}H^{1/2}
$$
to get the claimed ellipticity. The inverse of $I+H D_h$ is uniformly bounded on the real torus by similarity using $D_h^{1/2}$. Cauchy's estimate, then a smaller fixed strip, give the complex bound as well. Periodicity of $K'$ on overlaps follows by the variational characterization. Fourier summation in a smaller strip gives the uniform row bound. This proves the first assertion.

## 4. A periodic smoothing of the representative

Formulas (5) give
$$
       \sum_l(1+|l|)\|a_l\|\le C m^{-1}\|v\|                         \tag{6}
$$
in the fixed strip. For the high part use $\sum_{l\ne0}w_l/|l|<\infty$ by dyadic shells, whose contributions are $O((1+j)^4 2^{-j})$. The initial representative need not be periodic in $p$ when moving the alias chosen as zero. Remove this ambiguity by imposing
$$
      d(q_l)^* a'_l=\varphi_l^* u,\quad a'_l=a_l+d(q_l)\psi_l,
                       \qquad \sum_l \varphi_l\psi_l=0 .
$$
The average map is unchanged. Before the adjustment the high divergences vanish. Write $\lambda_l=\lambda(q_l)$, $R=\sum_{l\ne0}\varphi_l\varphi_l^*/\lambda_l$. Then
$$
 u=\frac{\varphi_0 d(q_0)^* a_0}{\varphi_0\varphi_0^*+\lambda_0 R},\qquad
 \psi_l=\varphi_l^*u/\lambda_l\ (l\ne0),\qquad
 \psi_0=-R u/\varphi_0 .
$$
The denominator is bounded below for real $p$ since $|\varphi_0|\ge c$, and is nonzero on a smaller fixed strip as $|R|\le C m^2$. Thus $|u|\le C m^{-2}\|v\|$, and (6) still holds with $a'$. The representative for $\mathcal B$ is unique under this divergence condition. For real nonzero $p$ two solutions differ by a fine gradient with zero block average potential. Pairing their difference with itself and using the divergence condition makes it zero. At $p=0$ the residual fixes the constant links and one can subtract the constant potential. This proves periodicity of the resulting block response, including the fine phases within a block.

Finally add $d\phi$ with $\phi(my)=P A'(y)$. For example extend these samples by a cardinal tensor product of compactly supported smooth bumps of width less than one in the rescaled coordinates $x/m$, equal to one at their centers. The samples have norm at most $C\|v\|$ by (6) and path length. This adds $O(1/m)$ to links and $O(1/m^2)$ to first differences in the strip. Since $\mathcal Qd\phi=d(\phi(m\,\cdot))$, the lift now solves (2). In obtaining derivative estimates for (6) across block boundaries use $|e^{i(q_l)_\mu}-1|\le C(1+|l|)/m$ on the unbroken exponential waves. Fourier inversion on the coarse torus proves (3).

## 5. The conditional inverse

In tree coordinates the real form has no kernel. A curl-free field at nonzero coarse frequency is a gradient, and $\mathcal Q A=0$ forces its potential to vanish at the centers. At zero coarse frequency the coarse average first rules out nonzero constant fine links, and one can subtract a constant from the potential. Tree fixing then kills the gradient. Compactness at fixed $m$ of the input family in a smaller strip yields the asserted uniform-in-input real bounds.

For complex frequencies in a fixed strip, a null vector of the tree form solves the equations on all links. Indeed variations missing from the tree variables are made up by gradients vanishing at the centers, symmetries of the form. Testing all gradients gives $d(p)^* \mathcal Q A=0$. Thus the full equations are
$$
           m^4 K(q_l) a_l=-B_l^*\mathcal Q A .
$$
Subtract a fine gradient to replace $\mathcal Q A$ by $\mathcal B$ of the new representative. In detail the block averages of the subtracted potential can be prescribed as $P A$, and a gradient changes $\mathcal B$ by $d$ of that average. For every high $l$ remove any remaining free gradient so $a_l=-m^{-4} C_l B_l^*\mathcal Q A$, compensating the change in $\mathcal B$ by a gradient at $q_0$ using $\varphi_0\ne0$. Then $B_0 a_0=D_h\mathcal Q A$ and $(I+H D_h)\mathcal Q A=0$. Hence $\mathcal Q A=0$, the adjusted representative vanishes and the original was a gradient. Tree fixing and the center condition again give zero. This argument never divides by $\lambda_0$ on a complex light cone. Invertibility on a closed smaller strip and compactness give the final exponential row estimate.

All real-space linear estimates periodize to ordinary and translated tori whose shifts are multiples of the block factor. Weighted sums use shortest distances on the quotient.

