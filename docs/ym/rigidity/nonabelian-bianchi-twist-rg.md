# Non-Abelian 3D Bianchi Telescoping Defect, All-$SU(N)$ 't Hooft $\mathbb{Z}_N$ Twisted-Torus Toron Spectral Gap, Electric–Magnetic Reciprocal Duality, and Transfer-Eigenvalue Softening RG Induction

> **Companion to:** [quantum-rigidity.md](../quantum-rigidity.md), [stripped-openai-continuum.md](stripped-openai-continuum.md), [complex-flow-shield.md](complex-flow-shield.md)
> **Lean 4 formalization:** [nonabelian_bianchi_twist_rg.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/nonabelian_bianchi_twist_rg.lean) (**18 audited theorem roots**, zero warnings, zero escapes)
> **Numerical & 4D lattice MC probe:** [nonabelian_ir_leap_probe.py](../../../ym/experiments/nonabelian_ir_leap_probe.py) ([nonabelian-ir-leap.txt](../../../ym/data/nonabelian-ir-leap.txt))

---

## 1. Universal All-$SU(N)$ Non-Abelian 3D Bianchi Telescoping Defect & Adjoint Color-Coherence Law

In Abelian 4D $U(1)$, the 3D Bianchi identity on a cube is linear and scalar; summing over a macroscopic $R \times R$ surface cancels every interior shared face identically, yielding a conserved magnetic flux and massless photons at weak coupling ($\beta > \beta_c \approx 1.01$).

In non-Abelian 4D $SU(N)$ ($N \ge 2$), adjacent cubes parallel-transport a shared face plaquette $P \in U(N)$ along two distinct paths $W_1, W_2 \in U(N)$ whose loop difference $U = W_2^\dagger W_1$ encloses an intervening plaquette. Setting $C_{\mathrm{GTG}}^{(d)}(U, P) := 1 - \frac{1}{d}\operatorname{Re}\operatorname{Tr}(U P U^\dagger P^\dagger)$, we prove:

1. **Exact Non-Abelian Bianchi Telescoping Defect (`bianchi_telescoping_eq_gtg`, `bianchi_telescoping_two_paths`, `abelian_bianchi_telescoping_zero`):**
   For every $d \ge 1$ and every unitary $U, W_1, W_2, P \in U(d)$,
   $$\|U P U^\dagger - P\|_{\mathrm{HS}}^2 = 2 d\,C_{\mathrm{GTG}}^{(d)}(U, P), \qquad \|W_1 P W_1^\dagger - W_2 P W_2^\dagger\|_{\mathrm{HS}}^2 = 2 d\,C_{\mathrm{GTG}}^{(d)}(W_2^\dagger W_1, P),$$
   vanishing identically whenever $U P = P U$ (exact linear flux conservation on $U(1)$).

2. **Exact Adjoint Color-Coherence Scrambling Law (`adjoint_coherence_eq_one_sub_gtg`, `hsNormSq_traceless_split`, `adjoint_traceless_coherence_eq_sub_gtg`):**
   Averaging a unitary plaquette $P$ (or its traceless color-orientation component $P_\perp = P - \frac{\operatorname{Tr} P}{d} I_d$) over *any* weighted family of unitary parallel-transport holonomies $W_s \in U(d)$ ($\sum_s w_s = 1$) obeys the exact identities
   $$\left\|\sum_s w_s\, W_s P W_s^\dagger\right\|_{\mathrm{HS}}^2 = d - d \sum_{s,t} w_s w_t\, C_{\mathrm{GTG}}^{(d)}(W_t^\dagger W_s, P),$$
   $$\left\|\sum_s w_s\, W_s P_\perp W_s^\dagger\right\|_{\mathrm{HS}}^2 = \|P_\perp\|_{\mathrm{HS}}^2 - d \sum_{s,t} w_s w_t\, C_{\mathrm{GTG}}^{(d)}(W_t^\dagger W_s, P).$$
   Every bit of non-Abelian GTG noncommutation along parallel-transport paths directly erodes coherent color orientation—whereas on Abelian $U(1)$, $C_{\mathrm{GTG}} \equiv 0$ and coherence is preserved with zero loss.

---

## 2. All-$SU(N)$ 't Hooft $\mathbb{Z}_N$ Twisted-Torus Zero-Action GTG Flat Connection & Sharp $4\sin^2(\pi/N)$ Toron Spectral Gap vs. $U(1)$ Classical Twist Barrier

Using the explicit $d \times d$ Weyl clock–shift matrices $P_d = \mathrm{diag}(1, \omega_d, \dots, \omega_d^{d-1})$ and $(Q_d)_{ij} = \delta_{(i+1)\bmod d,\, j}$ ($\omega_d = e^{2\pi i/d}$) for every $d \ge 2$:

1. **Zero-Action $\mathbb{Z}_d$-Twisted GTG Flat Connection (`weyl_clock_shift_unitary`, `weyl_clock_shift_commutator`):**
   Both $P_d, Q_d$ are unitary and satisfy
   $$P_d Q_d P_d^\dagger Q_d^\dagger = \omega_d^{-1} I_d, \qquad \omega_d\,(P_d Q_d P_d^\dagger Q_d^\dagger) = I_d, \qquad C_{\mathrm{GTG}}^{(d)}(P_d, Q_d) = 1 - \cos\!\left(\frac{2\pi}{d}\right) > 0.$$
   Hence a $\mathbb{Z}_N$ 't Hooft twist on $T^4$ admits an **exact zero-action** flat connection in $SU(N)$ ($S_{\min}^{\mathrm{twist}} = 0$) powered directly by non-Abelian GTG noncommutation (`2.0` for $SU(2)$, `1.5` for $SU(3)$, `1.0` for $SU(4)$).

2. **Exact Sharp Toron Spectral Gap — Zero Continuous Toron Moduli (`discrete_cycle_poincare`, `suN_twisted_toron_spectral_gap`):**
   Via the 1D discrete Poincaré/Wirtinger inequality on $\mathbb{Z}/d\mathbb{Z}$ (controlling diagonal entries via $Q_d$) combined with entrywise phase separation (controlling off-diagonal entries via $P_d$), for **every** $d \ge 2$ and **every** traceless matrix $X \in M_d(\mathbb{C})$ ($\operatorname{Tr} X = 0$):
   $$\|P_d X P_d^\dagger - X\|_{\mathrm{HS}}^2 + \|Q_d X Q_d^\dagger - X\|_{\mathrm{HS}}^2 \ge 4\sin^2\!\left(\frac{\pi}{d}\right) \|X\|_{\mathrm{HS}}^2.$$
   The exact minimum eigenvalue is `4` for $SU(2)$, `3` for $SU(3)$, and `2` for $SU(4)$, proving that the twisted flat connection is completely isolated (zero continuous toron zero modes).

3. **Finite-Group Weyl Color Annihilation (`weyl_group_annihilates_traceless`):**
   Averaging $\operatorname{Ad}(P_d^a Q_d^b)$ uniformly over the $d^2$ discrete Weyl holonomies projects *every* matrix $X \in M_d(\mathbb{C})$ onto $(\operatorname{Tr} X / d) I_d$, annihilating every traceless color mode identically.

4. **Universal Abelian $U(1)$ $\mathbb{Z}_N$ Classical Twist Barrier (`u1_zn_twist_classical_barrier`):**
   In stark contrast, on Abelian $U(1)$ for every $N \ge 2$, every $M = L^2 \ge 1$, and every unconstrained angle configuration $\theta : \mathrm{Fin}\,M \to \mathbb{R}$ summing to $\frac{2\pi}{N} + 2\pi m$ ($m \in \mathbb{Z}$):
   $$M \sum_{k=1}^M (1 - \cos\theta_k) \ge \frac{8}{N^2} > 0$$
   uniformly in $L$ (asymptotically $\frac{2\pi^2}{N^2}$), proving that $\mathbb{Z}_N$ magnetic twists carry a strictly positive $L$-independent classical energy barrier $\ge 8\beta/N^2$ on 4D $U(1)$!

---

## 3. Exact All-$SU(N)$ Electric–Magnetic Reciprocal Rigidity–Flexibility Duality

Putting magnetic flexibility (cheap $\mathbb{Z}_N$ magnetic twists, $F_{\mathrm{mag}} = \log(Z_0 / Z_1) \to 0$) side by side with electric rigidity (suppressed electric flux / spatial Polyakov-loop correlation, $F_{\mathrm{elec}} = \log(Z_{\mathrm{elec}}^{(0)} / Z_{\mathrm{elec}}^{(q)}) \to \infty$):

1. **Exact Conservation Law for $SU(2)$, $SU(3)$, and Equal-Twist $SU(N)$ (`electric_magnetic_reciprocal_exact`):**
   $$\big(e^{F_{\mathrm{mag}}} - 1\big)\big(e^{F_{\mathrm{elec}}} - 1\big) = N.$$
2. **Universal All-$SU(N)$ Reciprocal Inequality (`suN_electric_magnetic_reciprocal_bound`):**
   For every $N \ge 2$, arbitrary twist partition functions $0 < Z_{\min} \le Z_k \le Z_0$, and every nonzero electric flux $q \in \{1, \dots, N-1\}$ with $Z_{\mathrm{elec}}^{(q)} > 0$:
   $$\left(\frac{Z_0}{Z_{\min}} - 1\right)\left(\frac{Z_{\mathrm{elec}}^{(0)}}{Z_{\mathrm{elec}}^{(q)}} - 1\right) \ge \frac{N}{N - 1}.$$

In our 4D $6^3 \times 6$ Monte Carlo probe ([nonabelian-ir-leap.txt](../../../ym/data/nonabelian-ir-leap.txt)), once $\beta$ enters the finite-volume deconfined regime ($\beta = 2.35, 2.60$ on $6^3 \times 6$), all local opposite-slice observables (`w_sp`, `tr_k`, `GTG`, `W2x2`) stay near zero correlation while the **spatial Polyakov loop** (`r(Poly)`) jumps from `0.0016` ($\beta = 2.15$) to `0.3803` ($\beta = 2.35$) and `0.6214` ($\beta = 2.60$)—directly confirming that the electric-flux ($\mathbb{Z}_2$ center) channel dominates opposite-slice memory when the box is smaller than the confinement scale $\xi(\beta)$.

---

## 4. Exact Transfer-Eigenvalue Softening RG Induction & Relativistic Dispersion Scale Invariance

Bridging our coupling-flow strain / compensation rate (`-E_i'(b) ≤ K E_i(b)`) directly into the `ThermalBridge` pressure corridor and stripped OpenAI continuum:

1. **Grönwall Eigenvalue Softening (`eigenvalue_softening_of_log_deriv`):**
   Whenever $-E'(x) \le K E(x)$ on $[a, b]$ with $b - a \le \log 3 / K$, we get $E(b) \ge E(a)/3$ and $(e^{-E(b)})^3 \le e^{-E(a)}$.
2. **Exact Thermal Seed RG Step & Induction (`thermal_seed_rg_step`, `thermal_seed_rg_induction`):**
   From `seed Ha.thermal t ≤ 1/1900` ($t \ge 2000$) and `Hb.r (27*t)^3 ≤ Ha.r (27*t)`, propagating at coupling $a$ to $3t$ and tripling all three spatial axes via `Slice.grow` yields `Ha.thermal (27*t, 27*t, 27*t, 3*t) ≤ 1.225 × 10⁻⁴ < 1/1900` (a **4.30× margin**!), unconditionally proving
   $$\mathrm{seed}\,H_b.\mathrm{thermal}(9t) \le \frac{1}{1900} \qquad \text{and} \qquad P_{27t}(b) \le \frac{1}{2000},$$
   iterating along any sequence $b_k \to +\infty$ starting from a calibrated strong-coupling seed.
3. **Relativistic Dispersion Scale Invariance (`relativistic_dispersion_rg_invariance`):**
   While the mode-blind step $t \mapsto 9t$ at $\Lambda = 3$ widens the physical ratio $t/\xi$ by $3\times$ per step, under the relativistic dispersion softening law $E_1(x) E_1'(x) \le E(x) E'(x)$ the momentum gap $E^2 - E_1^2$ is monotonically non-decreasing, and rescaling $t \mapsto L t$ at $E_1(b) = E_1(a)/L$ preserves the single-particle relativistic spectrum **identically** at fixed physical box size $A$.
