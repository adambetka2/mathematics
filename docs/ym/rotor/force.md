# Can Yang–Mills supply its own rotating direction?

[Overview](../self-rotor.md) · [Earlier auxiliary rotor](../turning.md) · [Signed curvature](../bending/color-cost.md) · [Continuum target](../continuum-target.md)

**Paper derivation.** Work in the continuous-time spatial lattice Hamiltonian before taking any limit. The configurations are the links themselves. The intermediate rotation will come from a derivative of their magnetic energy. The main distinction is between a color excitation and the gauge-invariant signal left by two color insertions.

### 1. The color direction has its own cost

Take the periodic cubic $SU(2)$ Hamiltonian on radius-two links. Write

$$
w_p=\tfrac12\operatorname{Tr}U_p,\qquad
V=b\sum_p(1-w_p),\quad K=-\Delta+V-E_0,\quad S(s)=e^{-sK}.
$$

$E_0$ is the ground energy in these units. The physical transfer over time $t$ is $S(\kappa t)$. Use the positive normalized vacuum $\Psi$ and $d\rho=\Psi^2dU$. For any smooth amplitude $u$, including each component of a colored vector, the ground-state transformation gives

$$
\langle \Psi u,K\Psi u\rangle=\int\sum_{e,a}|X_{e,a}u|^2\,d\rho.
$$

Here $X_{e,a}U_e=T_aU_e$. For an adjoint vector based at one vertex, orient its six incident links outward. The sum of the six derivatives in direction $a$ is the infinitesimal adjoint action. Cauchy–Schwarz and the Casimir identity give

$$
C_A |u|^2=\sum_a\Big|\sum_{j=1}^6 X_{j,a}u\Big|^2
\le6\sum_{j,a}|X_{j,a}u|^2.
$$

The corresponding amplitude decays at least as fast as $e^{-sC_A/6}$. The [Lie algebra calculation](../../../ym/lean/ym_mass_gap/self_rotor/lie.lean) connects the precise site identity to the same Casimir as the [existing curvature operators](../../../ym/lean/ym_mass_gap/defs.lean). This gives $1/3$ for $SU(2)$ and $1/2$ for $SU(3)$ in the chosen bases. The decay also follows directly by differentiating the squared norm. There is no assumption of a singlet gap. The intermediate states are in the extended link Hilbert space, before projection onto singlets.

### 2. A local derivative becomes a short history of the magnetic force

Fix one link. Let $X$ denote its three derivatives stacked into an adjoint vector and $F=-XV=bX\sum_{p\ni e}w_p$ act by multiplication. Each derivative is a Killing field, so $[K,X]=F$. Between gauge singlet states put

$$
Y_u=XS(u),\qquad Z_u=FS(u),\qquad
Y_{u,R}=\int_0^R S(s)F S(u-s)\,ds .
$$

On the vector output $S$ acts on each component. Differentiating $S(s)X S(u-s)$ gives $-S(s)F S(u-s)$ and hence

$$
Y_u-Y_{u,R}=S(R)X S(u-R).
$$

For $u\ge R+1$, $\|X S(u-R)\|\le\sqrt{1+4b}$. To check the local bound, drop the four incident plaquettes and detach the link. The ground energy of the remaining links is at least $E_0-4b$ by testing with the Haar constant on the detached link. Thus $X^*X\le K+4b$ as forms. In these units $\|F\|_\infty\le2b$. The smoothing time margin avoids unbounded operators at the endpoints. All identities follow first on smooth vectors on the finite compact group and then by the indicated norm bounds. The same bound works on a vacuum leg, since $S(s)\Psi=\Psi$.

With $M\ge\max(\sqrt{1+4b},2b)$, the [truncation error](../../../ym/lean/ym_mass_gap/self_rotor/charge.lean) is at most $Me^{-R/3}$. Taking $R=\sqrt\kappa$ gives both $R/\kappa\to0$ and an error smaller than any inverse power of $\kappa$ when $b$ grows at most polynomially. The electric smoothing step has duration $1/\kappa$.

A warning about the numerical value of the color cost follows immediately. Adding a local Gauss Casimir to the extended Hamiltonian can shift the intermediate energy by $\gamma$ without changing **any singlet evolution**. Then the commutator on singlets acquires $\gamma X$. Multiplying the transported derivative by $e^{\gamma s}$ compensates the shift exactly. One cannot read a physical mass from that intermediate energy.

### 3. Energy and exchange

Use real parts of matrix elements, or polarize with $ix$ to recover the imaginary parts. For $W_e=\tfrac14\sum_{p\ni e}w_p$, $T_e=X^*X$ and $h_e=T_e-bW_e$, the local magnetic share obeys

$$
\sum_i X_i F_i=-3bW_e,\qquad
S(u) h_e S(v)
=(Y_u-Z_u/3)^*(Y_v-Z_v/3)-Z_u^* Z_v/9.
$$

The first equality differentiates a half-trace twice on one link. The mixed terms in the second use integration by parts. The omitted additive constant disappears upon centering. Replacing both $Y$ by their force integrals costs at most $5M^2 e^{-R/3}$ in operator norm by [the pair calculation](../../../ym/lean/ym_mass_gap/self_rotor/pair.lean). In particular there is a signed cancellation even though each separate Gram form at equal times is positive.

There is also a time-odd combination. Put $V_p=b(1-w_p)$ and $F_{ep}=-X_e V_p$. The exchange current $I_{ep}=i[T_e,V_p]$ satisfies, with $Z_{ep,u}=F_{ep}S(u)$,

$$
S(u)I_{ep}S(v)/i=Z_{ep,u}^*Y_v-Y_u^*Z_{ep,v}.
$$

The derivative of the weighted sum of link and face energies under electric-time Heisenberg evolution is $\sum_{e,p}(\alpha_p-\beta_e)I_{ep}$ for face weights $\alpha_p$ and link weights $\beta_e$. The sign follows from the two opposite commutators. Replacing the derivatives costs at most $2M^2 e^{-R/3}$ per exchange. This gives a prescription for testing the [one-axis shear bound](../axis.md). Identifying the normalized total shear in the selected continuum phase, including all terms required by matching, is still an input.

### 4. Every bounded singlet reading has a related formula

For a gauge-invariant function $f$ of $m$ links, telescope by Haar averaging the links successively. On the link at a given step write $g$ for the current function and $\Pi_e$ for that link average. For Haar $h\in SU(2)$ use a shortest logarithm $a(h)$, choosing the conjugation-equivariant branch off the null cut locus. Write

$$
A_e(U)=\int dh\int_0^1 a(h)\,g(\ldots,e^{t a(h)}U_e,\ldots)\,dt .
$$

Then $\|A_e\|_\infty\le2\pi\|f\|_\infty$ and $\sum_i X_{e,i} A_{e,i}=\Pi_e g-g$. Indeed the contracted derivative commutes with the one-parameter group it generates. Conjugate the integration variable at the source vertex to check that $A_e$ transforms in the adjoint. Haar averaging any previous link preserves gauge invariance. Consequently, with $c=\int f\,dU$ and $Z_{e,u}^{A}=A_e S(u)$,

$$
S(u)(f-c)S(v)=\sum_e\left(Y_{e,u}^* Z_{e,v}^{A}+
                   (Z_{e,u}^{A})^*Y_{e,v}\right)
$$

for real $f$. Treat real and imaginary parts separately. Integration by parts proves the formula on smooth functions. Convolving on the product group with central approximate identities preserves the uniform bound and gauge invariance. Bounded measurable $f$ follow by Haar $L^2$ convergence in matrix elements against smooth states, then density. Each $A_e$ can depend on all the original links. This is a bounded divergence inverse, with no derivative of a discontinuous reading left in the formula. Its cost still depends on the number of links. For a face half-trace $w_p$ one can instead use $A_e=4X_e w_p/3$ on any one of its links.

### 5. What can survive spatial refinement?

For either scalar or energy insertions the truncated observable is a real signed integral of two time-ordered adjoint multipliers. In temporal gauge they are contracted at the same vertex. Equivalently the two colors are joined by temporal parallel transport. No Gauss projection is inserted **between** the two factors. Gauge projection at the two ends of the pair is automatic. In the energy case the two multipliers are both $F$. For one color contraction at offsets $+s,-r$ the weight is

$$
\mathbf1_{[0,R]^2}\,ds\,dr-\tfrac13\big(ds\,\delta_0(dr)+\delta_0(ds)\,dr\big),
$$

where each ordinary integral runs from $0$ to $R$. This follows by expanding the previous Gram identity. For a general reading the pair consists of $F$ and $A_e$.

Take the centered two-point function at a fixed physical separation $t>0$. Pad both insertions with electric times at least $R+1$, for example use equal half gaps and pad the two vacuum ends by the same amount. The resulting signal is the squared norm of a centered vector. Replacing the two derivatives as above incurs only a polynomial times $e^{-R/3}$ error provided the total coefficients, number of links used, multiplier norms and all external normalizations are polynomially bounded in $\kappa$. This includes the logarithmic coupling trajectory for fixed physical support with polynomial normalization. Passing from energy-density insertions to continuum total stress requires a separate identification.

Every individual adjoint has mean zero. Centering the pair removes the contraction within each time window. The two remaining products of two-point functions each have two legs crossing the separation. Each leg is bounded by the product of the multiplier norms times $e^{-(\kappa t-2R)/3}$ by the color estimate. If the vertices differ the corresponding two-point functions vanish by independent vertex rotations. Thus only the **integrated connected four-point function** is left in the limit. Here connected means subtracting all three pairings of four specified components **before** summation, in the same temporal-gauge extension. Its value need not be positive before taking the limit.

Concretely, let $x$ and $y$ be the exact and truncated centered vectors and $K_4$ the integrated fourth cumulant. If $\|x\|\le P$, $\|x-y\|\le P e^{-r}$ and each of the two crossed pairings is at most $P^2e^{-r}$ in absolute value, [Lean verifies](../../../ym/lean/ym_mass_gap/self_rotor/cumulant.lean)

$$
\big|\|x\|^2-K_4\big|\le 5P^2 e^{-r}.
$$

With $R=\sqrt\kappa$, take $r=R/3$ at every sufficiently fine cutoff and enlarge the polynomial $P$ to absorb the prefactors. If the prescribed physical signal converges, its limit equals the limit of this fourth cumulant. This conclusion needs neither a singlet gap nor Wick factorization. It does not assert non-Gaussianity of some other, gauge-fixed gluon variable.

### 6. The test which remains

Write $K_{z,n}(t)$ for the resulting term for a probe $z$ and mesh index $n$. Suppose it matches a continuum signal $D_z(t)=\int e^{-tE}\,d\mu_z(E)$ of the centered state at each fixed $t>0$. For fixed $h,\delta>0$ the inequality

$$
K_{z,n}(t+h)\le e^{-\delta h}K_{z,n}(t)
$$

at arbitrarily large physical $t$, each on arbitrarily fine meshes, implies the same drop for $D_z$ at **every** $s\ge0$. The reason is pointwise. $e^{-hE}-e^{-h\delta}$ has the same sign as $e^{-(t-s)E}-e^{-(t-s)\delta}$ when $s\le t$. Multiply them, weight by $e^{-sE}$ and integrate. Iteration then excludes spectral weight below $\delta$. The [force estimate](../../../ym/lean/ym_mass_gap/self_rotor/diagonal.lean) uses the [shared spectral argument](../../../ym/lean/ym_mass_gap/shared/diagonal.lean) in that order of limits.

A common rate on a total family suffices. The [Baire argument](../../../ym/lean/ym_mass_gap/continuum_target/category.lean) permits variable rates on a nonmeagre set if every nonempty open patch of the continuous family spans densely. A single observed glueball does not satisfy those hypotheses. The [common target](../../../ym/lean/ym_mass_gap/final.lean) also accepts the independently normalized signed shear route.

What did the field supply by itself? A color derivative, a restoring cost for it and an exact way for the color to disappear in a pair. The long-distance behavior of that neutral pair is still a dynamical question. The [control](control.md) shows that the individual restoring cost cannot answer it.
