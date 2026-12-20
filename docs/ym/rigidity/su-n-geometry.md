# General-$SU(N)$ Lie Geometry, Vacuum Balance, and Exact Orientation Rearrangement

[Quantum rigidity](../quantum-rigidity.md) · [Group comparison](measurements.md) · [Closed Bianchi surfaces](bianchi-frustration-and-convexity.md)

The [Lie algebra](../../../ym/lean/ym_mass_gap/quantum_rigidity/su_n_algebra.lean) fixes the coefficients in the [regulated balance](../../../ym/lean/ym_mass_gap/quantum_rigidity/general_vacuum.lean). A separate [quadratic model](../../../ym/lean/ym_mass_gap/quantum_rigidity/vacuum_rearrangement_su_n.lean) quantifies the possible savings from relative color orientation.

1. First-principles orthonormal construction of $\mathfrak{su}(N)$ for all $N \ge 2$ (specializing to $SU(2)$, $SU(3)$, and $SU(4)$) contrasted with Abelian $\mathfrak{u}(1)$ ([su_n_algebra.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/su_n_algebra.lean)).
2. General-$C_A$ Bakry–Émery–Bochner vacuum balance, 4D two-layer Gauss-law bending, forced-skew cancellation, the 4D continuum–lattice Rosetta Stone, all-$SU(N)$ Wilson virial bounds, and the Abelian $U(1)$ Gaussian contrast ([general_vacuum.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/general_vacuum.lean)).
3. The exact all-$SU(N)$ two-plaquette orientation-rearrangement theorem generalizing the $39/40$ result of $SU(2)$ to closed-form rational laws $r_{\mathrm{real}}(N)$ and $r_{\mathrm{full}}(N)$ for all $N \ge 2$, together with their $O(1/N^2)$ planar limit and $U(1)$ orientation-fiber collapse ([vacuum_rearrangement_su_n.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/vacuum_rearrangement_su_n.lean)).

---

## 1. First-Principles $\mathfrak{su}(N)$ Metric Lie Algebra vs. $\mathfrak{u}(1)$

### 1.1 Orthonormal Basis and Completeness Identity

Fix $N \ge 2$ and equip the real space of skew-Hermitian $N \times N$ matrices $\mathfrak{u}(N) = \{X \in M_N(\mathbb{C}) : X^\dagger = -X\}$ with the positive-definite trace inner product

$$\langle X, Y \rangle := -2\,\operatorname{Re}\operatorname{Tr}(X Y) = 2\,\operatorname{Re}\operatorname{Tr}(X^\dagger Y).$$

We construct an explicit $N^2$-element basis $\{B_{j,k}\}_{0 \le j,k < N}$ of $\mathfrak{u}(N)$:

- **Symmetric imaginary roots ($j < k$)**: $B_{j,k} = -\frac{i}{2}(E_{jk} + E_{kj})$;
- **Antisymmetric real roots ($j > k$)**: $B_{j,k} = \frac{1}{2}(E_{kj} - E_{jk})$;
- **Cartan diagonal generators ($j = k = m$)**: $B_{m,m} = -\frac{i}{\sqrt{2}}\operatorname{diag}(c_m)$, where $c_0(r) = N^{-1/2}$ gives the central generator $B_{0,0} = -\frac{i}{\sqrt{2N}} I_N$, and for $1 \le m < N$,

$$c_m(r) = \begin{cases} \dfrac{1}{\sqrt{m(m+1)}}, & r < m, \\[6pt] -\dfrac{m}{\sqrt{m(m+1)}}, & r = m, \\[6pt] 0, & r > m. \end{cases}$$

Removing the central generator $B_{0,0}$ leaves the $d = N^2 - 1$ traceless skew-Hermitian generators $\{T_a\}_{a=1}^{N^2 - 1}$ of $\mathfrak{su}(N)$.

**Theorem 1.1 (Orthonormality and Completeness — `suNGen_orthonormal`, `suN_completeness`).**
*For every integer $N \ge 2$, the basis $\{T_a\}_{a=1}^{N^2-1}$ satisfies $\langle T_a, T_b \rangle = \delta_{ab}$ (i.e., $\operatorname{Tr}(T_a T_b) = -\frac{1}{2}\delta_{ab}$) and the exact Fierz completeness identity*

$$\sum_{a=1}^{N^2 - 1} (T_a)_{ij} (T_a)_{kl} = -\frac{1}{2}\left(\delta_{il}\delta_{jk} - \frac{1}{N}\delta_{ij}\delta_{kl}\right).$$

*Proof idea.* Writing $U_{(i,j), p} := \sqrt{2}\,(B_p)_{ij}$ as an $N^2 \times N^2$ complex matrix, direct entrywise summation of the root and Cartan blocks gives $(U U^\dagger)_{(i,j),(k,l)} = \delta_{ik}\delta_{jl}$, i.e., $U U^\dagger = I_{N^2}$. On finite-dimensional square matrices, $U U^\dagger = I$ implies $U^\dagger U = I$ (`mul_eq_one_comm.mp`), which yields $\langle B_p, B_q \rangle = \delta_{pq}$ immediately. Subtracting the $B_{0,0}$ term $(B_{0,0})_{ij}(B_{0,0})_{kl} = -\frac{1}{2N}\delta_{ij}\delta_{kl}$ from the $\mathfrak{u}(N)$ completeness identity gives the $\mathfrak{su}(N)$ formula. $\square$

### 1.2 Fundamental Casimir, Adjoint Casimir, and Simplicity

Contracting indices in Theorem 1.1 yields the two exact Casimir identities directly on $N \times N$ matrices (`suN_fundCasimir`, `suN_adjoint_sandwich`, `suN_hasAdjointCasimir`):

$$\sum_{a=1}^{N^2 - 1} T_a^2 = -C_F(N)\,I_N, \qquad C_F(N) = \frac{N^2 - 1}{2N},$$

$$\sum_{a=1}^{N^2 - 1} T_a Y T_a = \frac{1}{2N}\,Y \quad (\forall\,Y \in M_N(\mathbb{C}) \text{ with } \operatorname{Tr} Y = 0).$$

For any $X, Y \in \mathfrak{su}(N)$, expanding the double commutator sum gives

$$\sum_{a=1}^{N^2 - 1} \langle [T_a, X], [T_a, Y] \rangle = -2\,\operatorname{Re}\operatorname{Tr}\!\left(\sum_{a=1}^{N^2 - 1} \big(2\,T_a^2 X Y - 2\,T_a X T_a Y\big)\right) = \left(2 C_F(N) + \frac{1}{N}\right)\langle X, Y \rangle = N\,\langle X, Y \rangle.$$

Thus **every $\mathfrak{su}(N)$ ($N \ge 2$) has exact adjoint Casimir $C_A = N$** (in particular $C_A = 2$ for $SU(2)$, $C_A = 3$ for $SU(3)$, $C_A = 4$ for $SU(4)$), whereas Abelian $\mathfrak{u}(1)$ (`u1Alg`, $d = 1$) has trivial bracket and **$C_A = 0$**.

**Theorem 1.2 (Simplicity of $\mathfrak{su}(N)$ — `suN_simple`, `su4Alg_simple`).**
*For every $N \ge 2$, the real Lie algebra $\mathfrak{su}(N)$ is simple: every Lie ideal $I \subseteq \mathfrak{su}(N)$ satisfies $I = \{0\}$ or $I = \mathfrak{su}(N)$.*

*Proof mechanism.* For any pair of distinct indices $a \neq b$ and $D_{ab} := i(E_{aa} - E_{bb}) \in \mathfrak{su}(N)$, the polynomial root-block projector

$$\mathcal{P}_{ab}(X) := \operatorname{ad}(D_{ab})^2\big(\operatorname{ad}(D_{ab})^2 X + X\big)$$

preserves any ideal $I$ and annihilates every matrix entry except $(a,b)$ and $(b,a)$, which it scales by $+12$ (`root_block_projection`). From any nonzero $X \in I$, projecting onto a nonzero off-diagonal root (after rotating a nonzero diagonal element into an off-diagonal entry by one commutator) generates the entire root space and Cartan subalgebra, so $I = \mathfrak{su}(N)$. $\square$

### 1.3 Four-Dimensional Asymptotic Freedom Separation

In 4D pure Yang–Mills, the one-loop $\beta$-function coefficient and complex-coupling strip width are

$$\beta_0^{(4\mathrm{D})}(C_A) = \frac{11 C_A}{48\pi^2}, \qquad w_{\mathrm{strip}}^{(4\mathrm{D})}(C_A) = \pi \cdot 48\pi^2 \beta_0^{(4\mathrm{D})}(C_A) \cdot \frac{1}{48\pi^2} = \frac{11 C_A}{48\pi}.$$

Formally (`beta04D_pos_iff`, `stripWidth4D_su4`, `stripWidth4D_u1_zero`):

$$\beta_0^{(4\mathrm{D})}(C_A) > 0 \iff C_A > 0, \qquad w_{\mathrm{strip}}^{(4\mathrm{D})}(SU(4)) = \frac{11}{12\pi}, \qquad w_{\mathrm{strip}}^{(4\mathrm{D})}(U(1)) = 0.$$

---

## 2. General-$C_A$ Vacuum Geometry, 4D Gauss Law, and Abelian Contrast

### 2.1 Universal Lie-Frame Bakry–Émery–Bochner Balance

Consider a gauge configuration space on a finite link set $\mathcal{L}$ acted upon by a compact metric Lie algebra $(\mathfrak{g}, d, C_A)$ via derivations $\{X_{e,a}\}_{e \in \mathcal{L},\, 1 \le a \le d}$ obeying $[X_{e,a}, X_{e',b}] = \delta_{e,e'} \sum_c f_{ab}^c X_{e,c}$. With symmetric link-Laplacian Hamiltonian $H = -\sum_{e,a} X_{e,a}^2 + V_{\mathrm{drift}}$ and quadratic bending functional $B(f) := \frac{1}{2}\sum_{i,j} \langle (X_i X_j f + X_j X_i f)^2 \rangle \ge 0$, ordering the second derivatives extracts the exact group Ricci curvature (`LieFrame.casimir`, `LieFrame.ordered`, `LieFrame.balance`):

$$\sum_{i,j} \langle ([X_i, X_j] f)^2 \rangle = C_A\,\langle |\nabla f|^2 \rangle,$$

$$\langle (H f)^2 \rangle = B(f) + \frac{C_A}{4}\,\langle |\nabla f|^2 \rangle - 2\sum_i \operatorname{mixed}(f, i).$$

Evaluating the link Ricci coefficient $\frac{C_A}{4}$ across gauge groups gives:

- **$U(1)$**: $0$ (`LieFrame.u1_balance` — zero intrinsic link curvature);
- **$SU(2)$**: $\frac{1}{2}$;
- **$SU(3)$**: $\frac{3}{4}$;
- **$SU(4)$**: $1$ (`LieFrame.su4_balance` — exact unit Ricci coefficient);
- **$SU(N)$**: $\frac{N}{4}$ (`LieFrame.suN_balance`).

### 2.2 4D Gauss-Law Two-Layer Bending and Exact Forced-Skew Cancellation

On a 3D spatial cubic time-slice ($z = 6$ incident links per vertex $x$), gauge invariance enforces Gauss's law $\sum_{i=1}^6 h_{x,i} = 0$ at every vertex $x$ on the gradient $h_{x,i} = X_{e_i} f$. The off-diagonal commutator at vertex $x$ forces a nonzero antisymmetric star row sum $J_{x,i}$ whose total norm across all vertices and links is fixed by the adjoint Casimir:

$$\sum_{x} \sum_{i=1}^6 \|J_{x,i}\|^2 = \frac{C_A}{2}\,Q, \qquad Q := \langle |\nabla f|^2 \rangle.$$

Applying the sharp two-layer star/disjoint incidence inequality (`general_gauss_incidence`) gives

$$\frac{7 C_A}{36}\,Q + \frac{7}{15}\,D_0 \le A_1 + F,$$

where $D_0$ is the diagonal Hessian energy, $A_1$ is the adjacent-link off-diagonal Hessian energy, and $F$ is the next-layer disjoint-link Hessian energy. Combining the intrinsic link Ricci term $\frac{C_A}{4} Q$ with the Gauss-forced two-layer bending $\frac{7 C_A}{36} Q$ yields the exact **general-$G$ total geometric floor** (`general_gauss_total`):

$$\frac{4 C_A}{9}\,\kappa^2 Q + \frac{22}{15}\,\kappa^2 D_0 + V \le R,$$

since $\frac{1}{4} + \frac{7}{36} = \frac{16}{36} = \frac{4}{9}$. The universal coefficient $\frac{4 C_A}{9}$ evaluates to:

| Group | $C_A$ | Link Ricci $\frac{C_A}{4}$ | 4D Gauss off-diagonal $\frac{7C_A}{36}$ | Total geometric floor $\frac{4C_A}{9}$ |
|---:|---:|---:|---:|---:|
| $U(1)$ | $0$ | $0$ | $0$ | $0$ |
| $SU(2)$ | $2$ | $1/2$ | $7/18$ | $8/9$ |
| $SU(3)$ | $3$ | $3/4$ | $7/12$ | $4/3$ |
| $SU(4)$ | $4$ | $1$ | $7/9$ | $16/9$ |
| $SU(N)$ | $N$ | $N/4$ | $7N/36$ | $4N/9$ |

Crucially, the analogous skew term in the vacuum Hessian **cancels identically** under Gauss's law (`gauss_forced_skew_cancellation`): for any gauge-invariant star gradient $\sum_i h_i = 0$ and any skew-adjoint operators $J_i$,

$$\sum_{i,j} \langle h_i,\, (J_i - J_j) h_j \rangle = \sum_i \left\langle h_i,\, J_i\!\left(\sum_j h_j\right) \right\rangle - \sum_j \left\langle \sum_i h_i,\, J_j h_j \right\rangle = 0.$$

Under the stated incidence and energy identities, the bending floor gains $7C_A\kappa M/36$ while the forced skew contraction vanishes. The signed vacuum term remains. For cubic $SU(2)$ data, the [stronger incidence bound](../../../ym/lean/ym_mass_gap/vacuum/assembly/cubic_gauss.lean) even obstructs the reduced Gauss test in the divergent kinetic limit. See [the distinction between the reduced and full balances](measurements.md).

### 2.3 General-$C_A$ Continuum–Lattice Rosetta Stone, Refinement Cancellation, and $U(1)$ Contrast

In physical units along a regulator sequence $\kappa_n \to \infty$ refining a continuum spectrum $S$, the regulated balance reads

$$\frac{D_n''(t)}{D_n(t)} = B_n(t) + \frac{C_A}{4}\,\kappa_n M_n(t) + V_n(t), \qquad B_n(t) \ge 0.$$

The refinement conclusions in `GeneralSplit.rosetta_bridge`, `GeneralSplit.compensation` and `GeneralSplit.vacuum_negative` use the balance above. The prediction test and its spacing penalty are separate results in the same file.

1. **4D Continuum–Lattice Rosetta Stone**: for any 4D stress tensor correlator satisfying the conservation-law identity $\frac{5}{3} X + Y = t^2 D'' + 11 t D' + 24 D$,

$$\lim_{n \to \infty} \left[ B_n(t) + V_n(t) + \left(\frac{C_A}{4}\kappa_n - \frac{11}{t}\right) M_n(t) + \frac{24}{t^2} \right] = \frac{\frac{5}{3} X(t) + Y(t)}{t^2 D(t)} \xrightarrow{t \to \infty} \Gamma^2.$$

2. **Forced Negative Vacuum Cancellation ($C_A > 0$)**: dividing the regulated balance by $\kappa_n \to \infty$ forces

$$\lim_{n \to \infty} \frac{B_n(t) + V_n(t)}{\kappa_n} = -\frac{C_A}{4}\,M(t),$$

so whenever $C_A > 0$ and $M(t) > 0$, the vacuum Hessian must diverge negatively at least as fast as $V_n(t) < -\frac{C_A}{8}\kappa_n M(t)$.

3. **Abelian $U(1)$ Gaussian Contrast (`u1_gaussian_massless_contrast`)**: at $C_A = 0$, every monochromatic photon mode $D(t) = e^{-k t}$ ($k > 0$) realizes `GeneralSplit 0` identically with $B_n(t) = 0$, zero Ricci term, and **strictly nonnegative** vacuum Hessian $V_n(t) = k^2 \ge 0$ for arbitrary $k \downarrow 0$ and arbitrary $\kappa_n \to \infty$. Thus $C_A = 0$ permits gapless excitations without any diverging negative vacuum compensation.

4. **Spatial Wilson bound.** The scalar inequality `suN_virial_bound` uses $b\ge0$, nonnegative Hessian cost, $\bar w_p\le1$ and the virial equality $\operatorname{hess}_e+\operatorname{grad}_e/2=(C_F/2)b\sum_{p=1}^4\bar w_p$. With this normalization it gives

$$\operatorname{hess}_e + \frac{1}{2}\operatorname{grad}_e \le 2 C_F(N)\,b = \frac{N^2 - 1}{N}\,b, \qquad \operatorname{grad}_e \le \frac{2(N^2 - 1)}{N}\,b,$$

specializing the first upper bound to $\frac32 b$ ($SU(2)$), $\frac83 b$ ($SU(3)$), and $\frac{15}{4} b$ ($SU(4)$).

### 2.4 Deriving the link identity

[`WilsonInsertion.ofHolonomy`](../../../ym/lean/ym_mass_gap/infrared/wilson_virial.lean) realizes the insertion rule from a unitary plaquette, the right-rotation product rule, differentiation along that rotation and a separating evaluation of observables. The fundamental Casimir gives $-\Delta_e w_p=C_F w_p$. No individual generator needs to act by a scalar.

Let $G_e=\sum_a\mathbb E[(X_{e,a}\ell)^2]$. In a regulated core with an $\mathfrak{su}(N)$ Lie frame, let $B_e$ sum the squared symmetric Hessian terms on the link and the cross-link terms. Assume four Wilson insertions at $e$, $V=\mathrm{rest}-b\sum_pw_p$, $X_{e,a}\mathrm{rest}=0$ and $b\ge0$. [`link_hessian_split` and `wilson_hessian_bounds`](../../../ym/lean/ym_mass_gap/infrared/wilson_hessian.lean) derive

$$
B_e+\frac N4 G_e=\frac{C_F}2 b\sum_p\bar w_p\le 2C_F b,\qquad
G_e\le\frac{8C_F}{N}b=4(1-N^{-2})b.
$$

Thus $\operatorname{grad}_e$ in the earlier scalar normalization corresponds to $(N/2)G_e$. The coefficient of the unscaled $G_e$ equals $1/2$ only at $N=2$. Constructing the core and its Lie frame for a refining family is separate.

---

## 3. Exact All-$SU(N)$ Two-Plaquette Orientation-Rearrangement Theorem

The [two-plaquette calculation](../../quantum/vacuum-balance.md) asks how much of a second-order saving remains when the single-plaquette data are held fixed. The $SU(2)$ ratio is $39/40=97.5\%$. The following four-coordinate model gives a comparison across $N$.

### 3.1 The four-coordinate model

Consider two adjacent plaquettes $X = U_e A \in SU(N)$ and $Y = U_e B \in SU(N)$ sharing a common link $e$ (7 links in total: $e$ plus 3 independent links in $A$ and 3 in $B$). Write the normalized complex plaquette traces as

$$\frac{1}{N}\operatorname{Tr}(X) = x_R + i x_I, \qquad \frac{1}{N}\operatorname{Tr}(Y) = y_R + i y_I.$$

For $N \ge 3$, $x_I$ and $y_I$ can be nonzero (unlike $SU(2)$, where $\operatorname{Tr}(U) \in \mathbb{R}$ makes $x_I \equiv y_I \equiv 0$). Define the four gauge-invariant observables:

$$w_- := \frac{1}{N}\operatorname{Re}\operatorname{Tr}(X Y^\dagger), \qquad w_+ := \frac{1}{N}\operatorname{Re}\operatorname{Tr}(X Y), \qquad p := x_R y_R, \qquad q_I := x_I y_I.$$

For $N\ge3$ the model uses the Haar moments and the seven-link operator $-\sum_{\ell=1}^7\Delta_\ell$ suggested by the Weingarten and Fierz calculations. Lean starts from the explicit matrices below and proves the finite-dimensional variational statements. Identifying them with Haar integrals on a given lattice is an additional step.

At $N=2$ the trace is real and the Cayley–Hamilton identity gives $Y+Y^\dagger=\operatorname{Tr}(Y)I$, hence $q_I=0$ and $w_-+w_+=2p$. The actual four observables have singular Gram matrix. Evaluating the positive-definite model at $N=2$ recovers the ratio $39/40$, but its four coordinates cannot be an independent basis of these $SU(2)$ observables.

In the coordinate order $(w_-,w_+,p,q_I)$ the model matrices are

$$G(N) = \begin{pmatrix} \dfrac{1}{2N^2} & 0 & \dfrac{1}{4N^4} & \dfrac{1}{4N^4} \\[8pt] 0 & \dfrac{1}{2N^2} & \dfrac{1}{4N^4} & -\dfrac{1}{4N^4} \\[8pt] \dfrac{1}{4N^4} & \dfrac{1}{4N^4} & \dfrac{1}{4N^4} & 0 \\[8pt] \dfrac{1}{4N^4} & -\dfrac{1}{4N^4} & 0 & \dfrac{1}{4N^4} \end{pmatrix}, \qquad T(N) = \begin{pmatrix} 6 C_F & 0 & -\dfrac{1}{2N} & -\dfrac{1}{2N} \\[8pt] 0 & 8 C_F - \dfrac{1}{N} & \dfrac{1}{2N} & -\dfrac{1}{2N} \\[8pt] 0 & N & 8 C_F & \dfrac{1}{N} \\[8pt] 0 & -N & \dfrac{1}{N} & 8 C_F \end{pmatrix},$$

where $C_F = \frac{N^2 - 1}{2N}$.

### 3.2 Exact Positive Definiteness via Sum-of-Squares and 4-Pivot $L D L^\top$

**Theorem 3.1 (Exact Gram and Energy Positivity — `gramSU_pos_def`, `energySU_symm`, `energySU_quad_ldl`, `energySU_pos_def`).**
*For every real $N \ge 2$:*
1. *$G(N)$ is symmetric positive definite with exact sum-of-squares form*

$$u^\top G(N) u = \frac{1}{2N^2}\!\left(u_0 + \frac{u_2 + u_3}{2N^2}\right)^2 + \frac{1}{2N^2}\!\left(u_1 + \frac{u_2 - u_3}{2N^2}\right)^2 + \frac{N^2 - 1}{4N^6}(u_2^2 + u_3^2).$$

2. *The energy matrix $M(N) := G(N) T(N)$ is symmetric ($M(N)^\top = M(N)$) and strictly positive definite with exact 4-pivot $L D L^\top$ decomposition*

$$u^\top M(N) u = d_0(N)\!\left(u_0 + \frac{u_2 + u_3}{2N^2}\right)^2 + d_1(N)\!\left(u_1 + \frac{5(u_2 - u_3)}{8N^2}\right)^2 + d_2(N)\!\left(u_2 + \frac{13 u_3}{32N^2 - 37}\right)^2 + d_3(N)\,u_3^2,$$

*with strictly positive pivots for all $N \ge 2$:*

$$d_0 = \frac{3(N^2-1)}{2N^3}, \quad d_1 = \frac{2(N^2-1)}{N^3}, \quad d_2 = \frac{(N^2-1)(32N^2 - 37)}{32N^7}, \quad d_3 = \frac{(N^2-1)(16N^2 - 25)(4N^2 - 3)}{2N^7(32N^2 - 37)}.$$

### 3.3 Exact Variational Optima and Universal Orientation Ratios

The second-order variance source generated by the two plaquettes is

$$j(N) = \frac{1}{2N c_0^2}\,(1, -1, 0, -2)^\top, \qquad c_0 := 4 C_F = \frac{2(N^2 - 1)}{N}.$$

Direct multiplication confirms that **$j(N)$ is $G(N)$-orthogonal to both $e_p = (0,0,1,0)^\top$ and $e_q = (0,0,0,1)^\top$** (`source_orth_p`, `source_orth_qI`). This tests the two trace coordinates. Identifying the projection with conditional expectation on the full trace algebra requires a further argument.

Maximizing the quadratic energy-saving functional $S(u) := 2\langle j, u \rangle_G - u^\top M(N) u$ over three nested subspaces—unconstrained ($u \in \mathbb{R}^4$), fixed real single-plaquette traces ($u \perp_G e_p$), and fixed full complex single-plaquette traces ($u \perp_G e_p, e_q$)—gives the exact unique global maximizers and exact optimal savings (`saving_le_BFree`, `saving_vFree`, `saving_le_BJointReal`, `saving_vJointReal`, `saving_le_BJointFull`, `saving_vJointFull`):

$$B_{\mathrm{free}}(N) = \frac{14 N^2 - 17}{48 N (N^2 - 1)^3 (16 N^2 - 25)(4 N^2 - 3)},$$

$$B_{\mathrm{joint}}^{\mathbb{R}}(N) = \frac{14 N^2 - 17}{32 N (N^2 - 1)^3 (96 N^4 - 215 N^2 + 104)},$$

$$B_{\mathrm{joint}}^{\mathbb{C}}(N) = \frac{7 N^2 - 8}{256 N (N^2 - 1)^3 (2 N^2 - 3)(3 N^2 - 2)}.$$

Taking ratios yields the flagship closed-form theorem of Pillar IV:

**Theorem 3.2 (Exact All-$SU(N)$ Orientation-Rearrangement Theorem — `BJointReal_div_BFree`, `BJointFull_div_BFree`, `universal_rearrangement_hierarchy`, `ratioFull_lt_ratioReal`, `ratioFull_tendsto_one`, `ratioReal_tendsto_one`).**
*For every $N \ge 2$, the fraction of the total two-plaquette vacuum-energy saving achieved purely by relative color-orientation rearrangement at fixed real traces ($r_{\mathrm{real}}$) and at fixed full complex traces ($r_{\mathrm{full}}$) is*

$$r_{\mathrm{real}}(N) = \frac{B_{\mathrm{joint}}^{\mathbb{R}}(N)}{B_{\mathrm{free}}(N)} = \frac{3(16N^2 - 25)(4N^2 - 3)}{2(96N^4 - 215N^2 + 104)},$$

$$r_{\mathrm{full}}(N) = \frac{B_{\mathrm{joint}}^{\mathbb{C}}(N)}{B_{\mathrm{free}}(N)} = \frac{3(16N^2 - 25)(4N^2 - 3)(7N^2 - 8)}{16(2N^2 - 3)(3N^2 - 2)(14N^2 - 17)}.$$

*Moreover, for every $N \ge 2$:*
1. **Universal Dominance Hierarchy**: $\dfrac{39}{40} \le r_{\mathrm{full}}(N) \le r_{\mathrm{real}}(N) < 1$.
2. **Exact Imaginary-Trace Separation**:
   $$r_{\mathrm{real}}(N) - r_{\mathrm{full}}(N) = \frac{3(16N^2 - 25)(4N^2 - 3)(N^2 - 4)^2}{16(2N^2 - 3)(3N^2 - 2)(14N^2 - 17)(96N^4 - 215N^2 + 104)},$$
   *which has a double zero at $N = 2$ (where $q_I \equiv 0$ so $r_{\mathrm{real}}(2) = r_{\mathrm{full}}(2) = 39/40$) and is strictly positive for every $N > 2$ (including $SU(3)$ and $SU(4)$).*
3. **Exact Deficits and Planar Large-$N$ Limit**:
   $$1 - r_{\mathrm{real}}(N) = \frac{14N^2 - 17}{2(96N^4 - 215N^2 + 104)} \sim \frac{7}{96 N^2}, \qquad 1 - r_{\mathrm{full}}(N) = \frac{100N^4 - 247N^2 + 168}{16(2N^2 - 3)(3N^2 - 2)(14N^2 - 17)} \sim \frac{25}{336 N^2},$$
   *obeying $0 \le 1 - r_{\mathrm{full}}(N) \le N^{-2}$ and $\lim_{N \to \infty} r_{\mathrm{full}}(N) = \lim_{N \to \infty} r_{\mathrm{real}}(N) = 1$.*
4. **Abelian $U(1)$ Fiber Collapse (`u1_relative_holonomy_rigid`)**: *on commutative $U(1)$, fixing $(X, Y)$ fixes $XY^*$ and $XY$ uniquely, leaving a zero-dimensional orientation fiber and constrained saving ratio $0$.*

| Group | $r_{\mathrm{real}}(N)$ (exact) | Decimal | $r_{\mathrm{full}}(N)$ (exact) | Decimal |
|---:|---:|---:|---:|---:|
| $U(1)$ | $0$ | $0.00000000$ | $0$ | $0.00000000$ |
| $SU(2)$ | $39/40$ | $0.97500000$ | $39/40$ | $0.97500000$ |
| $SU(3)$ | $11781/11890$ | $0.99083263$ | $43197/43600$ | $0.99075688$ |
| $SU(4)$ | $4697/4720$ | $0.99512712$ | $61061/61364$ | $0.99506225$ |
| $SU(5)$ | $12125/12162$ | $0.99695774$ | $2024875/2031152$ | $0.99690964$ |
| $SU(10)$ | $625275/625736$ | $0.99926327$ | $108172575/108253864$ | $0.99924909$ |
| $SU(\infty)$ | $1$ | $1.00000000$ | $1$ | $1.00000000$ |

The fixed-complex-trace ratio in this model is $97.5\%$ at $N=2$, about $99.08\%$ at $N=3$ and $99.51\%$ at $N=4$. Its limit is one. An interacting lattice has [additional closed-surface constraints](bianchi-frustration-and-convexity.md). Neither the two-plaquette optimum nor its large-$N$ limit bounds the full vacuum cancellation on that lattice.
