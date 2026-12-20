# All-$SU(N)$ $\mathbb{Z}_N$ Paired-Flux Thermal Rigidity, 4D Schwinger–Dyson Non-Freezing, and the Unified Bridge

This companion note presents the complete derivations for **Pillar V** of the quantum rigidity–flexibility framework ([master monograph](../quantum-rigidity.md)), verified in [zn_flux_thermal.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/zn_flux_thermal.lean) and [thermal_vacuum_bridge.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/thermal_vacuum_bridge.lean).

---

## 1. General $\mathbb{Z}_N$ Paired-Flux Partition Function and Exact $S_4$ Invariance

For $SU(N)$ ($N \ge 2$) on a 4-torus $T^4$, twisted boundary conditions on the 6 coordinate planes are parametrized by magnetic and electric center twists $(m, k) \in (\mathbb{Z}_N)^3 \times (\mathbb{Z}_N)^3$, corresponding to the antisymmetric 2-form $b_{\mu\nu} \in \mathbb{Z}_N$ with $b_{0i} = k_i$ and $(b_{23}, b_{31}, b_{12}) = (m_1, m_2, m_3)$.

Let $\omega_N := e^{2\pi i / N}$ be the primitive $N$-th root of unity (`omega N`), and define the 3D discrete Fourier transform from twisted partition functions $Z(m, k) \in \mathbb{R}$ to electric–magnetic flux sectors (`znSector`, `znPaired`):

$$Z_m^e := \frac{1}{N^3}\sum_{k \in \mathbb{Z}_N^3} \omega_N^{e \cdot k}\,Z(m, k), \qquad \mathcal{S}_N[Z] := \sum_{m, e \in \mathbb{Z}_N^3} Z_m^e\,Z_e^m.$$

Here the number of electric (or magnetic) sectors is $N^3$ and the number of paired channels is $N^6$ (`zn_sector_card`, `zn_pair_card`, `su2_su3_su4_sector_counts`):

| Group | Center | Sectors $N^3$ | Paired channels $N^6$ | Non-neutral pairs $N^6 - 1$ |
|---:|---|---:|---:|---:|
| $SU(2)$ | $\mathbb{Z}_2$ | $8$ | $64$ | $63$ |
| $SU(3)$ | $\mathbb{Z}_3$ | $27$ | $729$ | $728$ |
| $SU(4)$ | $\mathbb{Z}_4$ | $64$ | $4096$ | $4095$ |
| $SU(N)$ | $\mathbb{Z}_N$ | $N^3$ | $N^6$ | $N^6 - 1$ |

### 1.1 Exact Dual-Twist Expansion and Reality Symmetries

Expanding $Z_m^e Z_e^m$ directly in terms of the original twisted partition functions (`znPaired_eq_twist_sum`) gives

$$\mathcal{S}_N[Z] = \frac{1}{N^6}\sum_{m, k, m', k' \in \mathbb{Z}_N^3} \omega_N^{k \cdot m' + k' \cdot m}\,Z(m, k)\,Z(m', k').$$

Observe the exact 4D topological wedge pairing in the exponent:

$$b \wedge b' := \frac{1}{8}\varepsilon_{\mu\nu\rho\sigma} b_{\mu\nu} b'_{\rho\sigma} = k \cdot m' + k' \cdot m \in \mathbb{Z}_N.$$

Two distinct physical symmetries govern reality for $N \ge 3$ (a subtlety absent for $\mathbb{Z}_2$, where $-x = x$):

1. **Time-reflection reality of individual sectors (`znSector_real_of_time_refl`)**: If $Z(m, -k) = Z(m, k)$ for all $m, k$, then every individual sector $Z_m^e$ is purely real ($\operatorname{Im} Z_m^e = 0$).
2. **Charge-conjugation reality of the paired sum (`znPaired_real_of_charge_conj`)**: Under charge conjugation $Z(-m, -k) = Z(m, k)$ alone—even if individual sectors $Z_m^e$ were complex—flipping $(m, k) \mapsto (-m, -k)$ on the first copy sends $b \wedge b' \mapsto -(b \wedge b')$, conjugating $\omega_N^{b \wedge b'}$ while preserving $Z(m, k) Z(m', k')$, so $\mathcal{S}_N[Z]$ is purely real ($\operatorname{Im}\mathcal{S}_N[Z] = 0$).

Exact Fourier inversion (`znSector_fourier_inversion`) recovers $Z(m, k) = \sum_e \omega_N^{-e \cdot k} Z_m^e$.

### 1.2 Exact Full $S_4$ Covariance and Invariance for All $N \ge 2$

For every permutation $\sigma \in S_4 = \operatorname{Perm}(\{0,1,2,3\})$, let $\sigma^* b$ denote the 2-form pullback $(\sigma^* b)_{ij} = b_{\sigma(i)\sigma(j)}$ (`s4Act`).

**Theorem 1.1 (Exact 4D Wedge Covariance and Full $S_4$ Invariance — `ringWedge_s4Act`, `zn_paired_s4_invariance`).**
1. *Over any commutative ring $R$ (in particular $R = \mathbb{Z}_N$ for every $N \ge 2$) and for all 24 permutations $\sigma \in S_4$,*
   $$(\sigma^* b) \wedge (\sigma^* b') = \operatorname{sgn}(\sigma)\,(b \wedge b').$$
2. *Consequently, for every $N \ge 2$, every twist array $Z$ obeying charge conjugation $Z(-m, -k) = Z(m, k)$, and every $\sigma \in S_4$,*
   $$\mathcal{S}_N[Z \circ \sigma^*] = \mathcal{S}_N[Z].$$

*Proof idea.* Every adjacent/elementary transposition $\tau = (a\ b)$ flips the sign of the 4D Levi-Civita pairing, $(\tau^* b) \wedge (\tau^* b') = -(b \wedge b')$, verified as a polynomial identity across all 6 pairs $a < b$ in $\{0,1,2,3\}$. Induction on transpositions gives $\operatorname{sgn}(\sigma)$ for all 24 elements of $S_4$. In $\mathcal{S}_N[Z \circ \sigma^*]$, changing variables $(p, p') \mapsto ((\sigma^{-1})^* p, (\sigma^{-1})^* p')$ leaves the exponent invariant when $\operatorname{sgn}(\sigma) = +1$, and flips its sign when $\operatorname{sgn}(\sigma) = -1$; in the odd case, applying the charge-conjugation involution $p \mapsto -p$ on the **first copy only** flips the exponent back while leaving $Z(p) Z(p')$ unchanged. $\square$

### 1.3 Upgrade to `FluxPairSharp.ConvexLaw` for Every $SU(N)$

Splitting $\mathcal{S}_N = (Z_0^0)^2 + \sum_{(m,e) \neq (0,0)} Z_m^e Z_e^m$ (`znPaired_real_decomp`) separates the neutral sector $N_{\mathrm{box}}$ from the $N^6 - 1$ non-neutral complementary pairs $R_{\mathrm{box}}$. Whenever each sector trace arises as a nonnegative transfer-matrix eigenvalue sum (`zn_convex_law_of_spectral`), weighted AM–GM log-convexity upgrades `FluxPair.Law` automatically to `FluxPairSharp.ConvexLaw` for **every $N \ge 2$** ($SU(2)$, $SU(3)$, $SU(4)$, and all $SU(N)$), unlocking the **5.6× sharper** thermal mass-gap bound

$$E \ge \frac{\log(125/32)}{\tau}$$

on every cubic box $n \ge 3t$ from the single defect seed $\operatorname{cost}(N_{\mathrm{box}}, R_{\mathrm{box}}, t) \le 1/1000$.

---

## 2. Exact Unitary Defect Identity & All-$SU(N)$ 4D Schwinger–Dyson Non-Freezing Floor

To connect lattice Wilson dynamics to thermal response for arbitrary $SU(N)$, we establish a purely algebraic matrix identity that requires **no eigenvalue decomposition, no Weyl integration, and no coordinate charts**.

### 2.1 Exact Unitary Defect Identity and $\mathfrak{su}(N)$ Transverse Bound

For any unitary matrix $U \in U(N)$ ($U^\dagger U = U U^\dagger = I_N$), decompose $U = I_N - A + U_{\mathrm{ah}}$ into its Hermitian defect and anti-Hermitian part:

$$A := I_N - \frac{1}{2}(U + U^\dagger), \qquad U_{\mathrm{ah}} := \frac{1}{2}(U - U^\dagger).$$

**Theorem 2.1 (Unitary Defect Identity & $\mathfrak{su}(N)$ Transverse Bound — `unitary_defect_identity`, `unitary_hs_defect_eq`, `suN_transverse_sq_le_defect`, `suN_six_plaquette_transverse_bound`).**
1. *For every $N \ge 1$ and every $U \in U(N)$,*
   $$2 A - U_{\mathrm{ah}}^\dagger U_{\mathrm{ah}} = A^2, \qquad \|U_{\mathrm{ah}}\|_{\mathrm{HS}}^2 + \|A\|_{\mathrm{HS}}^2 = 2\big(N - \operatorname{Re}\operatorname{Tr} U\big).$$
2. *For every $N \ge 2$ and every $U \in U(N)$, contracting with the orthonormal $\mathfrak{su}(N)$ basis $\{T_a\}_{a=1}^{N^2 - 1}$ via `suN_completeness` gives*
   $$\sum_{a=1}^{N^2 - 1} \big(\operatorname{Re}\operatorname{Tr}(T_a U)\big)^2 = \frac{1}{2}\!\left(\|U_{\mathrm{ah}}\|_{\mathrm{HS}}^2 - \frac{1}{N}(\operatorname{Im}\operatorname{Tr} U_{\mathrm{ah}})^2\right) \le \frac{1}{2}\|U_{\mathrm{ah}}\|_{\mathrm{HS}}^2 \le N - \operatorname{Re}\operatorname{Tr} U.$$
3. *For any 6 unitary plaquette matrices $U_1, \dots, U_6 \in U(N)$ incident on a link in 4D, Cauchy–Schwarz yields the pointwise bound*
   $$\sum_{a=1}^{N^2 - 1} \left(\sum_{j=1}^6 \frac{1}{N}\operatorname{Re}\operatorname{Tr}(T_a U_j)\right)^2 \le \frac{6}{N}\sum_{j=1}^6 \left(1 - \frac{1}{N}\operatorname{Re}\operatorname{Tr} U_j\right).$$

### 2.2 All-$SU(N)$ Non-Freezing Floor, 't Hooft Planar Limit, and 4D Corridor Response

In the 4D $SU(N)$ Wilson lattice action $S(U) = \beta \sum_p w_p$ with $w_p = \frac{1}{N}\operatorname{Re}\operatorname{Tr}(U_p)$, left-Haar invariance under the Casimir Laplacian $-\sum_a L_{e,a}^2$ on one link $e$ (touching 6 plaquettes) produces the exact Schwinger–Dyson identity

$$6 C_F(N)\,\bar{w} = \beta\,\Delta^{(N)}, \qquad C_F(N) = \frac{N^2 - 1}{2N}, \qquad \Delta^{(N)} := \left\langle \sum_{a=1}^{N^2 - 1} \left(\sum_{j=1}^6 L_{e,a} w_j\right)^2 \right\rangle.$$

By Theorem 2.1(3), $\Delta^{(N)} \le \frac{36}{N}(1 - \bar{w})$ in every volume and at every coupling $\beta \ge 0$. Combining these yields two exact laws (`suN_4d_nonfreezing`, `su2_su3_su4_nonfreezing_floors`, `thooft_large_N_nonfreezing`, `suN_4d_corridor_response`):

1. **All-$SU(N)$, All-$\beta$, All-Volume Non-Freezing Floor**:
   $$1 - \bar{w} \ge \frac{N^2 - 1}{12\beta + N^2 - 1},$$
   specializing to:
   - $SU(2)$: $\dfrac{1}{4\beta + 1}$ (exact match with `su2_4d_plaquette_nonfreezing`),
   - $SU(3)$: $\dfrac{2}{3\beta + 2}$,
   - $SU(4)$: $\dfrac{5}{4\beta + 5}$,
   - **'t Hooft large-$N$ limit** ($\beta = N^2 / \lambda$, fixed $\lambda > 0$):
     $$\lim_{N \to \infty} \frac{N^2 - 1}{12(N^2 / \lambda) + N^2 - 1} = \frac{\lambda}{12 + \lambda} > 0.$$
   *(Honest scope note: compact $U(1)$ also obeys an $O(1/\beta)$ finite-$\beta$ plaquette defect because it has $1$ compact link degree of freedom; the continuum distinction between $SU(N)$ and $U(1)$ enters via $\beta_0 = \frac{11 C_A}{48\pi^2}$, link Ricci $\frac{C_A}{4}$, orientation rearrangement $\ge 39/40$ vs. $0$, and the non-Abelian center $\mathbb{Z}_N$.)*

2. **Exact 4D $SU(N)$ Thermal Corridor Response**:
   On periodic $M^4$ and $(3M)^4$ lattices, the two-volume coupling derivative obeys
   $$486 M^4 (\bar{w}_M - \bar{w}_{3M}) = \frac{162 N \beta M^4}{N^2 - 1}\big(\Delta_M^{(N)}(\beta) - \Delta_{3M}^{(N)}(\beta)\big),$$
   generalizing the $SU(2)$ formula $27\beta M^4(\Delta_M - \Delta_{3M})$ (where quaternion generators satisfy $\Delta^{\mathrm{quat}} = 4\Delta^{(2)}$) to every $N \ge 2$.

---

## 3. Joint Vacuum–Thermal–Reciprocal & Unified Four-Route Master Theorems

All five pillars assemble into two culminating bridge theorems in [thermal_vacuum_bridge.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/thermal_vacuum_bridge.lean):

**Theorem 3.1 (Joint Vacuum–Thermal–Reciprocal Rigidity — `joint_thermal_vacuum_rigidity`).**
*For any gauge Casimir $C_A$, any excited continuum probe $E : \mathrm{GeneralExperiment}\,C_A\,S$, and any $\mathbb{Z}_N$ sharp convex thermal law (`ConvexLaw`) passing $\mathrm{cost}(N_{\mathrm{box}}, R_{\mathrm{box}}, t_0) \le 1/1000$ at physical duration $t_0 a \le \tau$ controlling $S.\mathrm{edge}$, ALL FOUR consequences hold simultaneously with $\delta := \log(125/32)/\tau$:*
1. *Quantitative spectral gap: $\delta \le S.\mathrm{edge}$;*
2. *General-$C_A$ vacuum balance survival: $E.\mathrm{Survives}\,\delta$;*
3. *Finite reciprocal flexibility integral on every $[T, \infty)$ ($T > S.\mathrm{cut}$):*
   $$\forall u \ge T,\quad \int_T^u \Phi(t)\,dt \le \frac{1}{\delta} - \frac{1}{M(T)}, \qquad \lim_{u \to \infty}\int_T^u \Phi(t)\,dt = \frac{1}{S.\mathrm{edge}} - \frac{1}{M(T)};$$
4. *For every non-Abelian group ($C_A > 0$) with $\kappa_n \to \infty$, strictly negative vacuum Hessian divergence: eventually $V_n(T) < -\frac{C_A}{8}\kappa_n M(T)$.*

**Theorem 3.2 (Unified Four-Route Continuum Mass-Gap Certification — `unified_four_route_mass_gap`).**
*On any continuum theory $Q$ with a total probe family $F : \mathrm{GeneralFamily}\,C_A\,Q.\mathrm{sector}$, if every nontrivial centered probe passes **at least one** of the four criteria at a uniform positive scale $\delta > 0$—(1) general-$C_A$ vacuum balance survival, (2) reciprocal flexibility $L^1$ integrability, (3) 4D reciprocal trace-anomaly rigidity, or (4) all-$SU(N)$ $\mathbb{Z}_N$ paired-flux sharp convex thermal rigidity—then `YMMassGap.Final.AtMass Q m` holds with $m \ge \delta > 0$.*
