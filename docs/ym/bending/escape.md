# Can the field reconcile the two freedoms at arbitrarily low energy?

16 December 2026 · [Competition](competition.md) · [Vacuum current](inertia.md) · [Long paths](thin-loops.md) · [Continuum stress test](soft-stress.md)

**Falsification attempt on paper.** A frozen polarization can be stiff even when the degrees of freedom producing the stiffness are unstable. In a quantum vacuum an even subtler escape is possible. A wavefunction can change its relative sign between two large regions, putting nearly all of its gradient where the vacuum probability is tiny. Does the field have enough independent ways to do this to make a local excitation?

At the classical level the answer is yes. Scale a finite-energy source-free solution to $A_\lambda(t,x)=\lambda A(\lambda t,\lambda x)$. Its field strength scales as $\lambda^2$ and the Yang–Mills equation as $\lambda^3$, so the energy in three space dimensions scales as $\lambda$. An explicit family uses any finite-energy Maxwell wave in one fixed color direction, where all commutators vanish. This rescaling alone supplies no normalized excitation orthogonal to the quantum vacuum.

Here are two tests that allow the entire quantum field to move. The first turns *any* soft direction into a yes-or-no question. The second turns *two* independently soft directions of the same electric flux into a neutral one. Both concern an untruncated regulated field. The continuum test at the end uses different hypotheses.

## 1. What a successful escape must remember

Use the finite cubic SU(2) Hamiltonian and positive ground state of [Vacuum geometry](vacuum-geometry.md). Include the energy unit $\kappa$ in the generator. Work either with all vertex-gauge-invariant functions or also impose invariance under the three center seam flips of [Weak box](weak-box.md). Denote the latter sector by $+$. The ground-state transform is
$$
 A=\Psi^{-1}(H-E_0)\Psi,\qquad d\rho=\Psi^2\,dU,\qquad
 Q(f)=\langle f,Af\rangle_\rho=\kappa\int|\nabla f|^2\,d\rho .
$$
A deformation of unit variance pays $Q(f)$. For the same centered deformation the optimal current costs $I(f)=\langle f,A^{-1}f\rangle$. Both $\inf Q$ at variance one and $\inf\sqrt{Q/I}$ over centered nonzero shapes equal the sector gap $\Delta$ by the [spectral calculation](inertia.md). Restricting the shapes can raise either infimum.

Fix a **physical Euclidean duration** $t>0$. The ground-state kernel $T_t=e^{-tA}$ is a stationary reversible Markov transition. For an invariant event $B$ of one spatial slice put
$$
 h_t=\inf_{0<\rho(B)\le1/2}
 \Pr[X_t\notin B\mid X_0\in B].
$$
Then the [reversible Cheeger inequality](https://www.ams.org/journals/tran/1988-309-02/S0002-9947-1988-0930082-9/S0002-9947-1988-0930082-9.pdf) gives
$$
 \boxed{h_t^2/2\ \le\ 1-e^{-t\Delta}\ \le\ 2h_t.} \tag{1}
$$
This applies also to the [Wilson transfer matrix](../../quantum/wilson-slabs.md) at a whole number of steps with its own energy convention.

For clarity, let $J(dx,dy)=\rho(dx)T_t(x,dy)$ and $D_t(f)=\tfrac12\int(f(x)-f(y))^2dJ$. The Rayleigh quotient on an indicator after centering proves the upper bound. For the other direction subtract a median of a real trial function and take its positive and negative parts. The sum of their squared norms is at least the original variance. Their two costs sum to at most the original cost. For either part $u\ge0$, integrate the crossing probabilities of its level sets to get
$$
 2 h_t\|u\|^2\le\int |u(x)^2-u(y)^2|\,dJ
 \le 2\|u\|\sqrt{2D_t(u)} .
$$
The level sets inherit the required symmetries. This proves (1).

In particular a sequence of gaps tends to zero **if and only if** there are invariant questions whose smaller answer class becomes almost impossible to leave in a fixed time. Even events of vanishing probability count. Equivalently for $p_B(x)=\Pr[X_{t/2}\in B\mid X_0=x]$ the escape probability is
$$
 \frac{\mathbb E_\rho[p_B(1-p_B)]}{\rho(B)} .
$$
Indeed, the two ends of the interval are independent given its middle, with identical conditional laws. For the discrete transfer take an even number of steps for this midpoint formula. This is a test of the freedom left in two independent completions of the same field. It includes all nonlinear readings. It concerns Euclidean evolution, with no assertion of real-time jumps.

Conversely, an indicator with small escape gives an actual small-energy state, even if the sharp indicator has infinite gradient cost. Center and normalize it to $u$. Put $d=D_t(u)$ and prepare $v=e^{-tA/2}u$. Then $\|v\|^2=1-d$ and
$$
 Q(v)/\|v\|^2\le d/[t(1-d)]
$$
by $x e^{-x}\le1-e^{-x}$. A vanishing sequence in shrinking or growing boxes still needs a nonzero physical limit before it diagnoses a continuum sector.

## 2. Can two winding changes hide their flux?

Each seam flip multiplies all links through a periodic cut by the central element $-I$. A real function of character $\chi$ changes by the sign $\chi$ under these operations. The product of two functions of the same character is neutral. Squaring a sign, however, leaves the constant function. Centering and normalizing can destroy the apparent saving.

Here is an estimate without a boundedness, factorization or clustering assumption. Write $\Delta_+$ for the neutral gap. Take $d\ge2$ real orthonormal, gauge-invariant form-domain functions $f_i$ of a common character. Then
$$
 \boxed{\Delta_+\le\frac{2}{d-1}\sum_{i=1}^d Q(f_i).} \tag{2}
$$
For two trials of cost at most $\varepsilon$ this gives $4\varepsilon$ in the same energy units.

**Construction.** Put $F=(f_1,\ldots,f_d)^T$, $M(F)=FF^T/|F|$ with $M(0)=0$, and $B=\mathbb E_\rho M$. Every entry is neutral. For $F=r u$, $|u|=1$,
$$
 |dM|_{\rm HS}^2=dr^2+2r^2|du|^2\le2|dF|^2.
$$
The map is globally $\sqrt2$-Lipschitz by integrating along line segments, including those through zero. The Sobolev chain rule applies. Also $\mathbb E|M|_{\rm HS}^2=d$ and
$$
 \|B\|_{\rm HS}^2=\mathbb E[F^TBF/|F|]\le
 (\mathbb E|BF|^2)^{1/2}=\|B\|_{\rm HS}.
$$
The last equality uses $\mathbb E FF^T=I_d$. Thus centering the entries leaves total variance at least $d-1$. Their total cost is at most twice the input cost. Some entry proves (2). The same proof with $D_t$ uses the global Lipschitz bound in the two-slice integral.

There is a useful exact form for normalized translated copies $f,g$ of overlap $r=\langle f,g\rangle$ and cost at most $\varepsilon$ each. Orthogonalize by the inverse square root of the two-by-two Gram matrix. Its smallest eigenvalue is $1-|r|$, so
$$
 \boxed{\Delta_+(1-|r|)\le4\varepsilon.} \tag{3}
$$
The statement includes $|r|=1$ trivially. For one real normalized flux function we also have
$$
 \Delta_+\big(1-(\mathbb E|f|)^2\big)\le Q(|f|)\le Q(f).
$$
Hence if the neutral gap stays positive, every sufficiently cheap flux function must approach a sign in $L^2$, and all cheap normalized realizations of one character must agree up to an overall sign. In particular there can be **at most one level per nontrivial character below $\Delta_+/4$**, counting multiplicities. There are seven such characters. This argument makes no small-coupling assumption.

**An example checking the constant.** On a circle with uniform probability take $A=-\partial_\theta^2$ and the flip $\theta\mapsto\theta+\pi$. The normalized sine and cosine are odd with energy 1. The first nonconstant neutral modes have energy 4. The matrix construction doubles the angular frequency. Thus the factor 4 cannot be lowered for general reversible diffusions with a sign symmetry.

**Several disjoint tubes.** Suppose $n$ normalized translated copies of nontrivial character, each of cost $\varepsilon$, depend on pairwise disjoint sets of links. Their gradient Gram matrix is exactly $\varepsilon I$. Their ordinary Gram matrix $G$ can be highly correlated. If $\lambda_\chi$ is the lowest excitation energy in this character, the variational principle gives $\lambda_\chi G\preceq\varepsilon I$. The same proof for $M$ now gives $\|B\|_{\rm HS}^2\le\|G\|_{\rm op}$. Consequently
$$
 \Delta_+(n-\|G\|_{\rm op})\le2n\varepsilon,\qquad
 \Delta_+\le\frac{2\varepsilon}{1-\varepsilon/(n\lambda_\chi)}
 \quad(n\lambda_\chi>\varepsilon).
$$
Many disjoint soft realizations within a fixed factor of optimal would force neutral soft states. A single global sign could be parametrically cheaper than any such tube.

### Ordinary products of energy eigenfunctions

For orthonormal eigenfunctions of $A$ in one character with eigenvalues $\lambda_i$, division by $|F|$ is unnecessary. Put $S=\sum_i f_i^2$. The eigenfunctions are smooth at finite volume. Testing their equations against $S f_i$ and expanding the gradients gives
$$
 \sum_{ij}Q(f_i f_j)=2\sum_i\lambda_i\mathbb E[S f_i^2]-\tfrac12 Q(S)
 \le 2\max_i\lambda_i\,\mathbb E S^2 .
$$
The total centered variance is $\mathbb E S^2-d\ge(1-1/d)\mathbb E S^2$. Thus some actual centered product has energy at most $2d\max_i\lambda_i/(d-1)$ after normalization. For one normalized eigenfunction $f$ the same identity gives $Q(f^2)=4\lambda\,\mathbb E f^4/3$. Its centered square is cheap only if centering leaves enough variance.

### Can different signs evade the count?

For real normalized trials $f,g$ of characters $\chi,\psi$, take $u=(|f+g|-|f-g|)/2$. This equals $\operatorname{sign}(fg)\min(|f|,|g|)$ and has character $\chi\psi$. The pointwise gradient estimate gives $Q(u)\le Q(f)+Q(g)$. Moreover,
$$
 \|u\|^2=1-\tfrac12\mathbb E|f^2-g^2|
 \ge1-\sqrt{Q(f)/\Delta_+}-\sqrt{Q(g)/\Delta_+}.
$$
Indeed $\tfrac12\mathbb E|f^2-1|\le\tfrac12\||f|-1\|_2\||f|+1\|_2=\sqrt{\operatorname{Var}|f|}$. If $\Delta_+$ stays bounded below, the characters with lowest energies tending to zero form a subgroup including the vacuum. On a cubic torus the subgroup is permutation invariant. Its only possibilities in binary notation are the trivial one, the span of $111$, the even-parity plane, or the whole group. A vector of weight one generates the whole group under permutations, and one of weight two generates the even plane. Thus the number of additional asymptotically soft levels can only be 0, 1, 3 or 7 under these conditions, along a subsequence on which the low-level limits exist.

## 3. What happened when we tried to build them?

* **Nearly flat fields.** The [fixed-box calculation](weak-box.md) proposes seven exponentially cheap sign changes in units of $\kappa$ and a much larger neutral gap. This is precisely the one-sign-per-character possibility. Its [growing-box extension](growing-box.md) assumes $N^{84}/\sqrt b$ small. The bound does not reach logarithmic tuning of the coupling. Those asymptotic papers require independent review. Equations (1)–(3) above are independent of them.
* **Arbitrary thin tubes at fixed coupling.** Let $f$ change sign across a seam, and let $g$ of the same character have disjoint support in the links of that seam. For each of the $N$ parallel seams let $S_i$ be the links there used by $f$, assuming $g$ uses none of those links. Moving the seam is a vertex gauge transformation. Thus $fg$ is odd under flipping precisely $S_i$ with the other variables fixed. Its conditional Haar mean on those links is zero. By [the one-link oscillation bound](gauss-cost.md) the conditional density ratio on $S_i$ is at most $\exp(4\pi^2\sqrt{b/2}\,|S_i|)$ by varying one link at a time. Product Haar has gap $3/4$. Summing over the disjoint cuts gives
$$
 Q(fg)\ge\frac{3\kappa}{4}\sum_i
 e^{-4\pi^2\sqrt{b/2}\,|S_i|}\,\|fg\|_\rho^2 .
$$
  Assume the product is in the form domain. Centering can only decrease its squared norm. This excludes arbitrary internal dressing of disjoint tubes of width $|S_i|=o(\log N)$ at fixed $b,\kappa$. The exponential comparison deteriorates at weak coupling.
* **Long bare transporters at weak coupling.** The [conditional holonomy estimate](thin-loops.md) treats arbitrary functions of all straight parallel windings, including sign products, and of entire coarse grids of thin transporters. For the stated refinements they lose their normalized overlap with every bounded-energy interval. This uses all the links of the interacting vacuum. It leaves broad dressings and normalized states prepared over positive physical time open.

These exclusions do not guarantee that *all* invariant events fail the persistence test. A possible escape is a collective neutral event depending on a broad distribution of paths at many scales, with no separately visible color string. A second is a rare region of configuration space with an even rarer boundary. Excluding either by an average over typical configurations would need a further argument.

### Control experiment in an exactly gapless field

The disappearance of a thin line signal could be a feature of the measurement. Check this directly with free noncompact Maxwell theory on the same spatial lattice. Use transverse real link coordinates $q$, removing the three constant modes, and
$$
 H_{\rm M}=\frac1{2a}\big(-\Delta_q+\|dq\|^2\big),\qquad
 \omega(k)=2\left(\sum_i\sin^2(k_i/2)\right)^{1/2}.
$$
Here $dq$ is the lattice curl. On each nonconstant transverse Fourier coordinate the oscillator energy spacing is $\omega(k)/a$, the vacuum variance is $1/(2\omega(k))$ and the Euclidean correlation coefficient is $e^{-\omega(k)t/a}$. Take $k=(2\pi/N,0,0)$ and a real transverse polarization. Its normalized coordinate $X$ can also be measured by the corresponding sine or cosine coefficient of the curl, divided by a nonzero constant. The event $X>0$ has probability $1/2$ and
$$
 \Pr[X_t\le0\mid X_0>0]
 =\frac{1}{\pi}\arccos\!\left(e^{-2t\sin(\pi/N)/a}\right)
 \longrightarrow0\quad (Na\to\infty)
$$
for fixed $t$. To see the formula, represent the two standardized Gaussian readings as projections of the same isotropic planar Gaussian onto axes at angle $\arccos(\mathrm{corr})$. The opposite-sign wedges have that fraction of the full angle. This is a working escape for (1). Even the centered square $X^2-\mathbb E X^2$ has energy just twice the mode spacing, so forbidding odd functions would not suffice to open a gap.

Now let $C$ be the oriented difference of two distinct parallel straight winding lines. It is transverse, has zero constant part, and $\|C\|^2=2N$. The product of their opposite Wilson phases is $F=\exp(i\langle C,q\rangle)$. Denote the variance of $\langle C,q\rangle$ by $V$ and its time covariance by $V(t)$. The exact normalized connected correlation at $2a$ is
$$
 \frac{e^{-V+V(2a)}-e^{-V}}{1-e^{-V}},\qquad
 V-V(2a)=\sum_k |C_k|^2\frac{1-e^{-2\omega(k)}}{2\omega(k)}
 \ge 2N\,\frac{1-e^{-4\sqrt3}}{4\sqrt3}.
$$
Use an orthonormal Fourier basis and $\omega\le2\sqrt3$. The variance itself is at least $2N/(4\sqrt3)$. Thus the normalized thin pair loses all bounded-energy overlap for $N\to\infty$ at fixed or decreasing $a$, **in the same field that has the explicit soft wave**. The numerator is computed from a Gaussian characteristic function. The overlap conclusion follows by bounding the spectral integral below by $e^{-2aE}$ times the squared projection below $E$.

What breaks in SU(2)? A linear Fourier component of an adjoint magnetic field is not gauge invariant. Averaging at its base vertex annihilates each linear contribution by the Haar average of a rotation. In a squared component the terms at distinct vertices also vanish under independent local rotations unless their color frames are related by field-dependent data. Terms at the same vertex survive but fix only the total momentum of the pair. A specified thin transporter is one way of relating distant frames, precisely the case tested above. A spatially distributed choice of frames or a time-dependent preparation remains the important alternative. The Maxwell example shows why eliminating thin paths alone cannot explain a non-Abelian mass gap.

## 4. A test independent of the lattice coordinates

[Soft stress](soft-stress.md) derives a decreasing sequence of upper bounds on the **squared** stress threshold from a single positive Euclidean time at nonzero spatial momentum. Under the [total translation and locality assumptions](prior-art.md), it tends to zero exactly when the physical sector is gapless. This removes the need to guess which field shape exploits the competing freedoms. The missing input is a bound on the sequence from the actual Yang–Mills dynamics.

## 5. Does solving this give quantum gravity?

There is a direct independence test in the projected-gravity model (companion project `spacelab/output/projected-gravity/foundations/Action.md`). For an external metric, replace the Euclidean generating functional by
$$
 \mathcal W_c[g]=-\log Z_{\rm YM}[g]+\frac c2\int\sqrt g\,R[g]\,d^4x .
$$
For every $c$ the additional term vanishes in flat space. Its first variation there vanishes for compact variations and higher variations are contact distributions. Thus all the separated stress tests, flat-space dynamics and mass gaps agree. Yet the Gauss identity on an induced metric gives $R=K^I K_I-K_{\mu\nu}^I K_I^{\mu\nu}$. Varying $c$ changes exactly the coefficient of the surviving curvature term if the geometry becomes dynamical. A microscopic condition fixing that choice would be additional information. See also [Donoghue and Menezes on induced gravity](https://doi.org/10.1103/PhysRevD.97.056022).

Moreover a positive gap in one flat-space vacuum sector rules out massless graviton packets in that same sector. Even formally applying $\Box^{-1}$ to a stress excitation supported on invariant masses $\mu\ge m>0$ only multiplies its timelike spectral components by a factor bounded by $m^{-2}$. Homogeneous light-cone solutions would require extra input. A dynamical metric or a different dual description remains a separate possibility. The mass-gap argument by itself supplies neither its physical states nor their universal coupling.
