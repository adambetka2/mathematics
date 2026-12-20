# Which Wilson erasures can be repaired locally?

20 December 2026 · [Fixed-patch calculation](gtg-decoupling.md) · [Search](gtg-search.md) · [Physical target](../status.md)

**Paper results for review.** On the physical $K=DCD$ side of the Wilson transfer, every fixed finite patch can be recovered in a collar whose width tends to infinity arbitrarily slowly in links. This works uniformly on the whole relative band $[\eta,1]$ as $\eta\to1$, including a reference entangled with the band. It allows a growing number of erasures by a diagonal argument. In the opposite direction, no fixed collar width suffices to repair a diverging family of widely spaced plaquette erasures, even for the vacuum alone. The fixed-width obstruction comes from the actual Wilson law. Neither result controls a ball of nonzero physical radius.

The distinction between small reduced-state differences and recovery by an operation near the erased links is essential in the [approximate code union and expansion lemmas of Flammia, Haah, Kastoryano and Kim](https://arxiv.org/pdf/1610.06169#page=11). Here we prove local decoupling by identifying a pure limiting state on a countable family of gauge-fixed spatial coordinates. This proof uses neither commuting projectors nor a gap assumption.

## 1. Local decoupling, including a reference

Use the group, square-root spatial weight $D$, electric convolution $C$, normalized costs, even spatial side $L$ and limits of [the preceding note, §1](gtg-decoupling.md#1-statement). In particular $\beta\to\infty$, $L/(\log\beta)^4\to\infty$. Write $K$ for the operator called $A$ there and $P_\eta$ for its physical projection above $\eta\lambda_0$. All reduced densities use the ambient product of link Hilbert spaces, even though the input state is physical. The polar identification of the two transfers need not preserve supports. We address $K$ directly.

Fix any finite set $A$ of spatial links. Denote the rest of its $b$-neighborhood by $B$ and all more distant links by $C'$ to distinguish them from the operator $C$. Let $R$ be an arbitrary reference. With $\psi$ the normalized positive vacuum and $\sigma_A$ its reduced density at the same cutoff, define
$$
 d(A,b)=\sup_\rho
   \|\rho_{A C' R}-\sigma_A\otimes\rho_{C' R}\|_1 .
$$
The supremum includes all reference spaces and states supported on $P_\eta\otimes I_R$. For every $b\to\infty$,
$$
                     \boxed{d(A,b)\longrightarrow0.}               \tag{1}
$$
This is uniform in the translate of the patch. There is no factor multiplying the error by the band dimension. Section 5 converts this into a common recovery channel. The band can include all fixed physical energies by taking $\eta=e^{-E/D_N}$, with the original mesh denominator $D_N$.

## 2. Scaled positions and translations on a tree

Fix an infinite spanning tree $\mathcal T$ of $\mathbb Z^3$ consisting of the full first coordinate axis, the second-coordinate lines through that axis and all third-coordinate lines. Its only square-summable divergence-free flow is zero. Indeed on a third-coordinate line the flow is constant on each of the two rays away from its attachment and hence zero. Repeat for the second and first directions. A finite modification preserving the tree also has this property. Outside a finite box the same argument kills the infinite tails, leaving at most a finite supported divergence-free flow on a tree.

On any finite rooted connected prefix of this tree set the tree links to identity by successive vertex gauges. Under product Haar the original tree links and all remaining transformed links are independent Haar. A gauge-invariant wavefunction becomes independent of the tree variables. Any fixed set $S$ of off-tree links is included once the prefix contains its endpoints. Enlarging the prefix leaves their joint reduced density unchanged, because the further coordinate transformation acts only on the other variables. The same is true with an extra operator supported outside the enlarged prefix and its incident links. Prefixes are first fixed and then embedded in the large spatial torus.

For an off-tree edge $e$ its transformed value is a finite loop based at the root. Let $q_e=\sqrt\beta\log X_e$ in these frames near identity. For precision, use an isometry of each one-link space to
$$
    \mathcal H_* = L^2(\mathfrak g,dq)\oplus\mathcal H_{\rm out}
$$
by the scaled exponential chart on a fixed identity ball, including the square root of the Haar Jacobian, extending by zero in the first component and retaining the rest in the second. This works for disconnected groups as well. Throughout this note $q$ is a spatial coordinate and $\mathfrak g$ has the real trace metric.

For any sequence of physical unit vectors $a$ in the band, the joint reduced densities on each fixed $S$ in these coordinates converge in trace norm to the same state $\Gamma_S$, supported in the first components. We derive the limits and purity of the consistent family.

**The input on ordinary histories.** For $u=a/\psi$, $v=|u|$, use the two stationary laws $\nu P$ and $\nu_v P_v$ and $r=\langle v,Pv\rangle\ge\eta$ from [§§2–4 of the preceding note](gtg-decoupling.md#2-a-stationary-law-for-the-modulus-of-a-low-vector). Under the latter, every fixed set of rooted scaled space-time curvatures tends to the Gaussian with covariance the projection onto exact two-forms on $\mathbb Z^4$. Each $w_p$ has uniformly bounded exponential moment at parameter $1/4$. The same weak limit for bounded one-slice measurements holds under $|a|^2 dX$ because
$$
     \|v^2-v Pv/r\|_{L^1(\nu)}
        \le\|v-Pv\|_2+(1-r)\le\sqrt{2(1-r)}+1-r .
$$
Every fixed loop is a product of finitely many transported faces. This gives tightness of each $q_e$ and vanishing mass outside the chart, including under $|a|^2 dX$.

**The local translation test.** Let $h$ be a fixed finite Lie algebra array on off-tree links and $X^h$ be left multiplication of those coordinates by $\exp(h_e/\sqrt\beta)$. In the original links these rotations are transported by the initial tree, which is not changed. The operation preserves Haar. For real linear coordinates $p_e$ on a finite set of off-tree links, use $F(X)=\exp(i\sum p_e\cdot q_e)$ in the chart, defined boundedly elsewhere. Replacing the ket by $Ka/\lambda_0$ costs at most $1-\eta$ by spectral calculus, so
$$
  \langle a,F a(\cdot^{h})\rangle
       =\mathbb E_{\nu P}\bar u(X)u(Y) F(X)
                   \frac{K(X^h,Y)}{K(X,Y)}+o(1).                   \tag{2}
$$
Use the **unprojected** temporal-gauge kernel in the ratio. Its restriction acts correctly on $a$. The ratio depends only on the changed temporal faces and the spatial faces touching the changed links. The log ratio has absolute value bounded by $C_h(1+\sum_{p\text{ affected}}\sqrt{w_p})$, using the chord triangle inequality on each face. Hence it is uniformly integrable under $\nu_v P_v$ by the exponential moments. For bounded truncations the phase error of replacing $\bar u(X)u(Y)$ by $v(X)v(Y)$ is bounded by the truncation level times $\sqrt{2r(r-\langle u,Pu\rangle)}$. This tends to zero and the tails are controlled by the modulus law. The resulting pair expectation uses $r\nu_v P_v$.

In the limiting Gaussian write $\sigma$ for the initial spatial curvature and $\tau$ for the temporal curvature oriented as next link times inverse initial link in temporal gauge. Write $d_s$ for spatial curl. Changing $X$ shifts the two curvatures by $d_s h$ and $-h$. To see this, enlarge the finite tree prefix to include all vertices of the affected faces. All finitely many initial links in that frame are identity or fixed loops tending to identity. The next links are obtained by multiplying by the transported temporal plaquettes. Products therefore differentiate to signed sums, with vanishing errors in probability. The limiting log ratio is
$$
         Z_h-\tfrac12\|h\|^2-\tfrac14\|d_s h\|^2,\qquad
         Z_h=\langle\tau,h\rangle-\tfrac12\langle\sigma,d_s h\rangle.
                                                                    \tag{3}
$$
The half in the spatial linear term is from $D$. Restoring temporal links and bringing the next slice back to the initial frame has precisely the same effect.

## 3. The limiting canonical state is pure

A finite coordinate array $p$ determines a finitely supported divergence-free spatial chain $c$ by taking the sum of its fundamental tree cycles with coefficients $p_e$ in each color. Its pairing with any off-tree array $h$ is $\langle c,h\rangle=\sum p_e\cdot h_e$. The $q$ test tends to the line integral of a Gaussian potential along $c$ by filling each cycle with a fixed set of spatial faces.

In spatial lattice Fourier variables let $k_j=e^{i\theta_j}-1$, $\cosh\omega=1+|k|^2/2$, and write $h_T$ for the orthogonal projection of $h$ perpendicular to $k$. On transverse fields set $S_0=(2\sinh\omega)^{-1}$. All Fourier inner products use probability Lebesgue measure. The limiting value of (2) is
$$
 \boxed{\quad
  \exp\left(-\tfrac12\langle c,S_0 c\rangle
             -\tfrac i2\langle c,h\rangle
             -\tfrac18\langle h_T,S_0^{-1} h_T\rangle\right).
 \quad}                                                            \tag{4}
$$
Indeed, the projection onto exact two-forms is the covariance of the curl of four independent Gaussian vector components per color with Fourier covariance $(|k|^2+|e^{i\theta_0}-1|^2)^{-1}$. This follows by composing exterior multiplication and its adjoint. The transverse spatial potential $Q_t$ has time covariance $S_0 e^{-\omega|t-s|}$ by the one-dimensional Green function. The longitudinal part of $\tau$ is white of unit covariance on the longitudinal space, independent of $Q_t$, since its numerator in the spectral variance is the whole denominator. Thus the transverse contribution to $Z_h$ pairs $Q_1-\cosh(\omega)Q_0$ with $h_T$. Consequently
$$
 \operatorname{Cov}(\langle c,Q_0\rangle,Z_h)=-\langle c,h\rangle/2,
 \quad
 \operatorname{Var} Z_h=\|h\|^2+\tfrac12\|d_s h\|^2
                  -\tfrac14\langle h_T,S_0^{-1} h_T\rangle .
$$
Inserting these into (3) gives (4).

**Trace compactness.** In the chart, translation by $\exp(h/\sqrt\beta)$ acts on compactly supported smooth wavefunctions as $g(q)\mapsto g(q+h)+o(1)$ in $L^2$, by smoothness of the product and Haar Jacobian. This strong convergence on fixed test functions alone would not justify (4) for a moving sequence of vectors. Here is a compactness argument. On the fixed set of coordinates average the actual group translations against a smooth probability bump in $h$ supported on $|h|\le\delta$. Its mean squared change of $a$ tends by (2)–(4) with $p=0$ to at most $C_S\delta^2$. Localize the averaged output to $|q|\le M$ by a continuous compact cutoff, using position tightness for the original vector and the same error bound. On this output support the averaging operator uses only bounded input $q$ and no outside component for all large $\beta$. Its kernel in the scaled charts converges in Hilbert–Schmidt norm to the cutoff times the Euclidean averaging kernel. Indeed the change from $h$ to $q'=\sqrt\beta\log(\exp(h/\sqrt\beta)\exp(q/\sqrt\beta))$ and its Jacobian converge uniformly on compact sets to $q+h$ and one. The support remains inside a common compact set. Approximation by a finite-rank operator shows that arbitrarily little of the vector's squared norm lies outside a fixed finite-dimensional local space, uniformly on the tail. This estimate tensors with the identity on the other links. By Cauchy, compressing a reduced density to such a space costs at most twice the square root of its discarded mass in trace norm. Hence the reduced densities are precompact in trace norm. Strong convergence on fixed smooth tests now suffices to identify every subsequential limit by (4). The Euclidean translations and multiplications determine a normal state by Fourier inversion. This proves the claimed finite-coordinate convergence.

**Purity on all off-tree coordinates.** The state (4) is the vacuum characteristic function on the real transverse Hilbert space with position arguments $S_0^{1/2}c$ and momentum arguments $S_0^{-1/2}h_T/2$. Both real argument sets are dense. For positions it is enough to use elementary plaquette cycles, since every finite cycle is a finite linear combination of fundamental cycles. Orthogonality to all the weighted elementary cycles says the Fourier curl of $S_0^{1/2}f$ vanishes for a transverse $f$. This product is integrable since $S_0$ is integrable. Vanishing curl and transversality force $f=0$ almost everywhere. For momenta, orthogonality says the square-summable divergence-free flow $S_0^{-1/2}f$ is supported on the tree. It vanishes by §2.

For clarity, the standard bosonic Fock realization of (4) has Weyl parameters $i S_0^{1/2}c$ and $-S_0^{-1/2}h_T/2$ with the sign chosen for $g(q+h)$. Their Weyl product has the stated phase under the convention $W(z)W(w)=e^{-i\operatorname{Im}\langle z,w\rangle} W(z+w)$ and inner product linear in the second slot. Strong continuity and density give all Weyl operators in the strong closure. They act irreducibly. A bounded commuting operator takes the vacuum to a vector killed by every annihilation operator by differentiation along the two real lines of each mode. That vector is a vacuum multiple, and the coherent vectors are total. This proves purity on the algebra generated by the finite-coordinate Weyl operators. Only the finite-dimensional marginals are represented by density matrices in the original coordinate spaces. No global Lebesgue measure on infinitely many loop coordinates is used.

## 4. Decoupling from all distant links

**Effects on distant links.** Take any sequence of joint states as in (1). The marginals on fixed off-tree coordinates $S$ converge in trace norm to $\Gamma_S$ by §3 and convexity, since the argument there works for every sequence of pure band vectors. Let $0\le E\le I$ be any effect on $C'R$, allowed to vary with the cutoff. Every fixed tree prefix and its incident links are disjoint from $C'$ eventually. Inserting $E$ before taking the marginal gives a positive subnormalized density on $S$ dominated by the unconditioned one. These densities are precompact by the same finite-rank tightness. After a diagonal subsequence their limits are consistent for all $S$ by the prefix property. They define a positive functional on the finite-coordinate Weyl algebra dominated by the pure state of §3. Hence the functional is $t$ times that state, with $t=\lim\operatorname{Tr}(\rho E)$. Indeed for $0<t<1$ normalize the functional and its positive remainder to get a convex decomposition of a pure state. The endpoint cases follow by positivity. Uniqueness of the normal finite-coordinate marginals then gives
$$
 \left\|\operatorname{Tr}_{C'R}[(I\otimes E)\rho_{S C'R}]
                 -\operatorname{Tr}(\rho E)\Gamma_S\right\|_1\longrightarrow0
$$
uniformly in $E$ and $\rho$. Here and below $S$ denotes the coordinates after the local change of variables, including their chart isometries.

This also gives the full trace norm estimate
$$
      \|\rho_{S C'R}-\Gamma_S\otimes\rho_{C'R}\|_1\longrightarrow0.       \tag{5}
$$
Compress $S$ to a fixed rank $r$ capturing all but $\epsilon$ of $\Gamma_S$. Each of the two states incurs an error of at most $2\sqrt{\epsilon+o(1)}$. Expand any contraction on the compressed space against the $r^2$ matrix units. Each coefficient on $C'R$ is a contraction, a linear combination of four effects with coefficients of modulus one. The preceding uniform estimate suffices at fixed $r$. Then send $\epsilon$ to zero. This argument allows arbitrary reference dimensions.

**Returning to the physical patch.** Enlarge the patch temporarily to all links in a fixed rectangular cube. Call a vertex a boundary vertex if it meets an exterior link. Within the cube choose a forest joining each strictly interior vertex to exactly one boundary root, for example along negative first-coordinate rays until reaching the boundary. Connect all boundary vertices by a finite tree using only exterior links, possible by connectivity of the exterior with its attached boundary vertices in $\mathbb Z^3$. Include this tree and the forest in $\mathcal T$ by finite modifications. For each missing prescribed edge add it and remove an unprescribed edge of the resulting unique cycle. Root the tree on the exterior part. Now $S$ consists of all cube links except the interior forest.

The physical wavefunction is invariant under gauge transformations of the strictly interior vertices, which act on the cube alone. The invariant cube space identifies unitarily with the link space on $S$ by setting the forest to identity relative to its boundary roots and dropping the independent Haar forest variables. In these **boundary-relative** coordinates the joint density with $C'R$ is invariant under independent gauge rotations at the boundary vertices. Each rotation is induced on $S$ by left and right multiplication at the assigned roots of the two endpoints. This follows by full gauge invariance and partial trace, since no boundary vertex meets $C'$.

The tree coordinates used in (5) additionally orient these boundary roots by the exterior tree. The boundary-relative joint density is the independent boundary gauge average of this oriented joint density, before applying chart isometries. Indeed average any bounded joint test in boundary-relative coordinates under the boundary rotations. Its expectation is unchanged by the preceding invariance. The averaged operator also commutes with the rotations controlled by the exterior tree variables, since these are pointwise boundary rotations and the test leaves the exterior controls fixed. The rest of the coordinate change is exterior only. Thus its expectation can equally be evaluated in the oriented coordinates. This proves the averaging statement for all joint tests, including non-diagonal ones.

Apply (5) to both the given state and the actual vacuum to replace $\Gamma_S$ by the oriented vacuum density. Undo the chart isometries, average over the boundary rotations and undo the interior identification. These steps contract the trace distance. A partial trace returns to the original smaller patch, and enlarging to the cube changed the available collar by at most a fixed distance. This proves (1).

## 5. A common local recovery and separated unions

For each cutoff one channel on $B$ alone recovers $A$ after erasure, with worst-case output trace norm error at most $2\sqrt{d(A,b)}$ even with a reference. Here is a proof allowing infinite link Hilbert spaces. Purify any band density as $\Psi_{A B C' R}$ and fix a purification $\Phi_{A E}$ of $\sigma_A$. Write $A',B'$ for new copies of $A,B$. Maximize the real overlap of
$$
 (I_{A C' R}\otimes V_B)\Psi
       \quad\text{and}\quad
 \Phi_{A E}\otimes\Psi_{A'B'C'R}
$$
over contractions $V:B\to A'B'E$, with tensor slots put in matching order. By Schmidt decomposition and trace duality this supremum is the root fidelity of $\rho_{A C' R}$ and $\sigma_A\otimes\rho_{C' R}$, at least $1-d(A,b)/2$. The real overlap is affine in the band density, because the reference is untouched and the same purification occurs on both sides. The contraction ball is weak-operator compact and the overlap is continuous there by approximation by finite sums of matrix elements. The band is finite dimensional at each cutoff by compactness of the transfer and the positive threshold. Bilinear minimax therefore gives one $V$ attaining this lower bound for all input densities. Complete it to an isometry using $(I-V^*V)^{1/2}$ in an orthogonal extra environment, preserving the overlap. Tracing the original $A$ and the environments now gives the claimed channel and error by the pure-state trace distance formula. The estimate holds in the ambient space, so the output is allowed a small component outside the physical subspace.

If the $b$-neighborhoods of $A_i$ are disjoint, the channels on their respective collars repair the whole union with error at most
$$
                         2\sum_i\sqrt{d(A_i,b)}.                    \tag{6}
$$
Compose each erasure with its recovery, commute the disjoint operations, and telescope against the original state by contractivity. No estimate on an intermediate disturbed input is needed. A similar telescoping of (1) gives direct decoupling of the union from its distant exterior and $R$ with error $\sum_i d(A_i,b)$ using the tensor product of its vacuum marginals as the comparison state.

In fact for each fixed $j$, **any $j$ erased links** admit recovery with vanishing error in their $b$-neighborhood, for any $b\to\infty$. Otherwise pass to a subsequence along which each pair distance either stays bounded or diverges. The bounded-distance classes lie in fixed-size cubes up to translation. Erase the additional links in each cube and recover the cubes in disjoint collars of diverging widths contained in the original neighborhood. This contradicts (1) and (6). A diagonal choice therefore permits some $j=j_L\to\infty$, uniformly in the placement of these erasures. No polynomial rate or positive physical radius follows.

## 6. Fixed-width collars fail even for the vacuum

Fix a width $b$ and take $k_L\to\infty$ elementary spatial $12$-plaquettes $A_i$ with minimum mutual distance tending to infinity. For example take a sparse grid with spacing of order $\sqrt L$. Write $A$ for the union of their edges. Translate each plaquette in the third spatial direction by a fixed integer $s>b+3$ to obtain $H_i$ in $C'$. For every fixed $k$, the vacuum measurements of the first $k$ pairs of scaled curvatures tend, in separate local frames, to $k$ independent copies of one Gaussian pair. This follows by the argument of [§4 of the preceding note](gtg-decoupling.md#4-every-local-curvature-limit-is-the-same-gaussian) on $k$ disjoint copies of $\mathbb Z^4$. Each fixed family of boxes and their incident faces is eventually disjoint. In the integration by parts on one copy the bounded characteristic tests on the others are spectators. The moment equality eliminates the orthogonal residual on each copy. Thus the characteristic identities extend by density on the direct sum of the $k$ curl spaces and give the product Gaussian. One may use the stationary vacuum histories directly with $r=1$.

For each color the two curvatures have variance $1/2$ each. Their covariance is strictly positive,
$$
 K_s=\int_{[-\pi,\pi]^3}
       (|k_1|^2+|k_2|^2)\frac{e^{-s\omega}}{2\sinh\omega}
                         \frac{d^3\theta}{(2\pi)^3}
           \sim\frac1{\pi^2s^4}.
$$
Here the three Fourier coordinates correspond to axes $1,2,0$ and the propagation direction is $3$. The formula follows by integrating the exact-form projection in direction $3$ as in §3. Scaling $\theta=u/s$ gives the asymptotic by dominated convergence using $\omega\ge c|\theta|$ on the Fourier cube. For the bounded gauge-invariant measurement $e^{-w_p}$ write $m=\dim G$ and set
$$
 \mu=(3/2)^{-m/2},\qquad
 c_s=(9/4-K_s^2)^{-m/2}-(9/4)^{-m/2}>0 .
$$
These are the limiting mean and the covariance of the two measurements by the Gaussian determinant formula, since $w_p$ tends to half the squared curvature norm.

Use $X_i=e^{-w_{A_i}}-\mu$, $Y_i=e^{-w_{H_i}}-\mu$ and the statistic $T_k=k^{-1}\sum_{i=1}^k X_i Y_i$. Under the vacuum its mean tends to $c_s$ and its variance is at most $1/k+o(1)$. Under **any** product $\xi_A\otimes\rho^{\rm vac}_{C'}$ its second moment is at most $1/k+o(1)$ uniformly in $\xi_A$. Indeed the $Y_i$ become independent centered variables and $|X_i|\le1$. The event $T_k>c_s/2$ therefore separates the two states with each testing error at most $4/(k c_s^2)+o(1)$. First take $L\to\infty$ at fixed $k$, then $k\to\infty$. It follows that
$$
   \inf_{\xi_A}\|\rho^{\rm vac}_{A C'}-
                       \xi_A\otimes\rho^{\rm vac}_{C'}\|_1\longrightarrow2.       \tag{7}
$$

Even the best possible joint recovery on the union of these fixed-width collars has root fidelity tending to **zero** with the vacuum. Dilate a proposed recovery by an isometry on $B$, keeping the original $A$ as an inaccessible purifying system. The root fidelity with the target pure vacuum equals the supremum of overlaps with the vacuum tensored with a unit vector on the original $A$ and the environment. By tracing to $A C'$ each such overlap is bounded by the root fidelity between the states in (7) for some $\xi_A$. This tends uniformly to zero by the trace distance bound.

This rules out a fixed-width union argument even if the recovery maps on all the collars cooperate. It leaves open recovery with growing collars. The obstruction uses the ultraviolet Wilson limit, which is also present in a massless Gaussian theory. To prove a physical gap one would still need quantitative control of interacting observables over growing distances and suppression of the remaining extended logical degrees of freedom. Neither the fixed-coordinate limit nor the qualitative choice of $j_L$ supplies that information.
