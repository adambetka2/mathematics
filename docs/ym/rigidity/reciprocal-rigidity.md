# The Exact Reciprocal Rigidity–Flexibility Law & 4D Mass-Shell / Trace-Anomaly Rigidity

[Quantum rigidity](../quantum-rigidity.md) · [Detector definitions](measurements.md) · [Single detector](../../../ym/lean/ym_mass_gap/quantum_rigidity/reciprocal_rigidity.lean) · [Individual budgets](../../../ym/lean/ym_mass_gap/quantum_rigidity/individual_budgets.lean) · [Deformation feedback](deformation-feedback.md)

---

## 1. First-Order Coexistence and Second-Order Duality Along the Cooling Ray

Let $S = (\mu, \Gamma, t_{\mathrm{cut}})$ be a spectral detector law with support $\operatorname{supp}(\mu) \subseteq [\Gamma, \infty)$, $\Gamma \ge 0$, and excited condition $S.\mathrm{Excited}$ ($\mu$-a.e. $E > 0$). Along the Euclidean cooling ray $y_t = e^{-t H / 2} x / \sqrt{D(t)}$ ($t > t_{\mathrm{cut}}$), the first three Laplace moments are

$$D(t) = \int e^{-t E}\,d\mu(E), \qquad N(t) = \int E e^{-t E}\,d\mu(E), \qquad D_2(t) = \int E^2 e^{-t E}\,d\mu(E),$$

with mean energy $M(t) = N(t) / D(t) = -D'(t) / D(t)$ and spectral energy variance

$$\operatorname{Var}_t(H) := \frac{D_2(t)}{D(t)} - M(t)^2 = \frac{1}{D(t)}\int (E - M(t))^2 e^{-t E}\,d\mu(E) \ge 0.$$

Applying the `weightedLaw` measure tilt $d\mu_1(E) = E\,d\mu(E)$ twice (`N_hasDerivAt`, `second_continuousOn`, `spectralVar_nonneg`, `M_hasDerivAt`) proves automatically, with no pole assumption and no extra integrability hypotheses, that on $(t_{\mathrm{cut}}, \infty)$:

1. $D(t) > 0$, $N(t) > 0$, $M(t) > 0$, and $D_2(t)$ is continuous;
2. $D'(t) = -N(t)$, $N'(t) = -D_2(t)$, and $M'(t) = -\operatorname{Var}_t(H) \le 0$;
3. $\lim_{t \to \infty} M(t) = \Gamma = S.\mathrm{edge}$.

The [first-order prediction slope](../../../ym/lean/ym_mass_gap/vacuum/balance.lean) $\lim_{h\downarrow0}q_h(y_t)/h$ equals $M(t)$. A configuration-space realization by a Dirichlet form gives $\kappa\int|\nabla u_t|^2\,d\rho=M(t)$. The projective speed of the cooling ray involves the variance.

At **second order**, the instantaneous rate of energy loss $-M'(t) = \operatorname{Var}_t(H) = 4\|P_t y_t'\|^2$ separates flexibility from rigidity. Recall from [vacuum-jet.md](../../quantum/vacuum-jet.md) the **infinitesimal angular rigidity**

$$c_{\inf}(y_t) := \frac{M(t)}{2\sqrt{\operatorname{Var}_t(H)}},$$

and define the **dimensionless relative flexibility**

$$\Phi(t) := \frac{\operatorname{Var}_t(H)}{M(t)^2}.$$

Whenever $\operatorname{Var}_t(H) > 0$, these two quantities are **exact reciprocals** (`relFlex_eq_inv_four_sq_infAngularRigidity`):

$$\Phi(t) = \frac{1}{4\,c_{\inf}(y_t)^2}.$$

---

## 2. The Exact Reciprocal Conservation Law and Sharp $L^1$ Dichotomy

Dividing $-M'(t) = \operatorname{Var}_t(H)$ by $M(t)^2 > 0$ yields the exact identity (`inv_M_hasDerivAt`, `reciprocal_conservation_law`):

$$\frac{d}{dt}\!\left(\frac{1}{M(t)}\right) = \frac{\operatorname{Var}_t(H)}{M(t)^2} = \Phi(t) = \frac{1}{4\,c_{\inf}(y_t)^2} \ge 0.$$

Integrating from any $T > t_{\mathrm{cut}}$ to $u \ge T$ gives the **Exact Reciprocal Rigidity–Flexibility Conservation Law**:

$$\frac{1}{M(u)} - \frac{1}{M(T)} = \int_T^u \Phi(t)\,dt = \int_T^u \frac{\operatorname{Var}_t(H)}{M(t)^2}\,dt.$$

**Theorem 2.1 (Exact Reciprocal Integrability Dichotomy — `reciprocal_gap_lower`, `reciprocal_integral_tendsto`, `reciprocal_gap_iff`).**
*Let $S$ be any excited spectral law (`S.Excited`) and $T > S.\mathrm{cut}$. Then:*
1. *If $\int_T^u \Phi(t)\,dt \le I$ for all $u \ge T$ (with $I \ge 0$), then*
   $$0 < \left(\frac{1}{M(T)} + I\right)^{-1} \le \Gamma.$$
2. *Conversely, if $\Gamma > 0$, then*
   $$\lim_{u \to \infty} \int_T^u \Phi(t)\,dt = \frac{1}{\Gamma} - \frac{1}{M(T)} < \infty, \qquad \Gamma = \left(\frac{1}{M(T)} + \int_T^\infty \Phi(t)\,dt\right)^{-1}.$$
3. *Therefore, a spectral gap exists if and only if the reciprocal angular rigidity squared is integrable on $[T, \infty)$:*
   $$\Gamma > 0 \iff \exists\,I \in \mathbb{R},\;\forall u \ge T,\; \int_T^u \Phi(t)\,dt \le I \iff c_{\inf}(y_t)^{-2} \in L^1([T, \infty)).$$

*Consequence (`reciprocal_implies_general_survives`, `reciprocal_family_mass_gap`).* A finite reciprocal integral bound on a detector immediately implies general-$C_A$ vacuum balance survival $E.\mathrm{Survives}\!\big((1/M(T) + I)^{-1}\big)$; holding uniformly across a total family of probes certifies `YMMassGap.Final.AtMass Q m` with $\delta \le m$.

### 2.1 Resolution of the `vacuum-jet.md` Puzzle and Sharpness Counterexamples

Why can a massless theory have strictly positive angular rigidity $c_{\inf}(y_t) > 0$—or even diverging angular rigidity $c_{\inf}(y_t) \to \infty$—and still fail to have a mass gap? Theorem 2.1 gives the exact answer: **only $L^1$ integrability of $\Phi(t) = 1/(4 c_{\inf}(y_t)^2)$ protects a gap.**

1. **4D Maxwell Counterexample (`maxwell_reciprocal_diverges`)**: For free 4D Maxwell fields, $D(t) \propto t^{-8}$, so $M(t) = 8/t$ and $\operatorname{Var}_t(H) = 8/t^2$. Here the angular rigidity is strictly positive and constant,
   $$c_{\inf}(y_t) = \frac{8/t}{2\sqrt{8/t^2}} = \sqrt{2} > 0,$$
   yet $\Phi(t) = \frac{1}{8}$ is non-integrable: $\int_T^u \Phi(t)\,dt = \frac{u - T}{8} \to +\infty$, forcing $M(t) \to 0$.
2. **Gapless Unbounded-Trace Counterexample (`gapless_sqrt_reciprocal_diverges`)**: Consider $M(t) = \sqrt{a / t}$ ($a > 0$), realizing the saddle-point asymptotics of the gapless spectral density $d\nu_0(\mu) = \mu e^{-a/\mu}\,d\mu$. Then $\operatorname{Var}_t(H) = -M'(t) = \frac{1}{2t}\sqrt{a/t}$, so
   $$\Phi(t) = \frac{1}{2\sqrt{a t}} \xrightarrow{t \to \infty} 0, \qquad c_{\inf}(y_t) = \frac{(a t)^{1/4}}{\sqrt{2}} \xrightarrow{t \to \infty} +\infty.$$
   Even though pointwise flexibility vanishes and angular rigidity diverges to $+\infty$, its integral diverges:
   $$\int_T^u \Phi(t)\,dt = \frac{\sqrt{u} - \sqrt{T}}{\sqrt{a}} \xrightarrow{u \to \infty} +\infty, \qquad M(t) \to 0.$$
   Thus neither $c_{\inf}(y_t) \ge c_0 > 0$ nor $c_{\inf}(y_t) \to \infty$ suffices for a mass gap; **$L^1$ integrability of $c_{\inf}^{-2}$ is sharp**.

---

### 2.2 Individual bounds on a nonmeagre set

[`reciprocal_gap_iff_sparse`](../../../ym/lean/ym_mass_gap/quantum_rigidity/individual_budgets.lean) weakens “for every $u\ge T$” to “for every $R$ there exists $u\ge R$”. The integral is increasing because the variance is nonnegative. Every fixed earlier value is bounded by an observed later value.

For a fixed continuum theory $Q$, let $B$ be the set of states whose nonzero centered detector has a finite sparse bound. A state whose centered part vanishes belongs to $B$ automatically. Both $T$ and the bound can depend on the state, as can the sequence of observation times. `mass_iff_individual_budgets` proves

$
(\exists!\,m,\ \mathrm{Final.AtMass}(Q,m))\quad\Longleftrightarrow\quad B\text{ is nonmeagre in }Q.H.
$

Indeed `generic_detector` says that on a residual set the detector sees the infimum of all centered detector edges. This infimum can be zero. A nonmeagre set of successes meets that residual set. For continuous parametrized probes, `mass_of_individual_budgets` requires each nonempty open patch to span densely and the successful parameters to form a nonmeagre set. Dense span by itself allows a countable family of bounds shrinking to zero. The [weighted halving test](../derived.md) handles countable lists by comparing their growing finite prefixes at one common time step.

`problem_iff_individual_budgets` still requires a theory for each prescribed reference and a proof of nonmeagreness for that theory.

## 3. Positivity-Trapping Reciprocal ODE and 4D Conservation-Law Rigidity

In 4D relativistic QFT, stress-tensor conservation ($\partial_\mu T_{\mu\nu} = 0$) couples the separated two-point correlators $(D, C, X, J)$ through two exact ODEs of the common form (`TraceFeedbackODE`):

$$t f'(t) = f(t) - R(t), \qquad \frac{d}{dt}\!\left(\frac{f(t)}{t}\right) = -\frac{R(t)}{t^2},$$

specifically:
- **Total-stress system (`TotalStressData`)**: $f(t) = x(t) := t M(t) - 6$, $R(t) = V(t) - 6$ where $V(t) = t^2 \operatorname{Var}_t(H)$;
- **Trace-anomaly system (`TraceFeedbackData`)**: $f(t) = A(t) := -C(t) / D(t)$, $R(t) = L(t) := Q(t) - A(t)(B(t) - 1)$.

Previous bounds (`ode_trapping_and_linear_escape` in `trace_feedback_ode.lean` and the additive Fisher bound in `quantum-rigidity.md`) either required a uniform pointwise ceiling $R(t) \le c < f(T)$ or integrated $-R(t)/t^2$ additively:

$$\Gamma \ge \frac{f(T)}{T} - \int_T^\infty \frac{R(t)}{t^2}\,dt.$$

Both methods can fail at a crossover, where a heavy state $\mu_2$ hands over to a lighter state $\mu_1 < \mu_2$ at a late time $T_*$: the transient variance spike $R(T_*) \sim \frac{1}{4}(\mu_2 - \mu_1)^2 T_*^2$ dwarfs $f(T)$ and drives the additive Fisher bound **strictly negative**!

The reciprocal variable $t/f(t)$ changes the weight of the residual.

$$\frac{d}{dt}\!\left(\frac{t}{f(t)}\right) = \frac{f(t) - t f'(t)}{f(t)^2} = \frac{R(t)}{f(t)^2}.$$

**Theorem 3.1 (Positivity-Trapping Reciprocal ODE — `reciprocal_ode_trapping`).**
*Let $T > 0$, $f(T) > 0$, $I \ge 0$, and suppose $f'(t) = (f(t) - R(t))/t$ for all $t \ge T$. If on every interval $[T, u]$ where $f > 0$ we have $\int_T^u \frac{R(t)}{f(t)^2}\,dt \le I$, then:*
1. **$f$ is automatically trapped strictly positive forever**: $f(t) > 0$ for all $t \ge T$;
2. **Exact linear growth persists through arbitrary transient peaks of $R(t)$**:
   $$f(t) \ge \frac{t}{T / f(T) + I} \qquad (\forall\, t \ge T).$$

*Proof idea.* On any interval $[T, u]$ where $f > 0$, FTC gives $u/f(u) - T/f(T) = \int_T^u R/f^2 \le I$, hence $f(u) \ge u/(T/f(T) + I) \ge T/(T/f(T) + I) =: c_0 > 0$. If $f$ ever reached $\le 0$ at some $t_1 > T$, let $t_* = \sup\{s \in [T, t_1] : f > 0 \text{ on } [T, s]\}$. On $[T, t_*)$, $f \ge c_0 > 0$, so by continuity $f(t_*) \ge c_0 > 0$, allowing $f > 0$ to extend strictly past $t_*$, contradiction. $\square$

The following applications assume $T>T_0\ge0$ and nonnegative budgets. They require interval integrability of both $R/f^2$ and $F/f^2$ on the tested positive intervals. Specializing Theorem 3.1 to `TotalStressData` and `TraceFeedbackData` gives our two 4D conservation-law theorems:

**Theorem 3.2 (4D Reciprocal Mass-Shell Fisher Rigidity — `total_stress_reciprocal_rigidity`).**
*On `TotalStressData`, let $x(T) > 0$ and let $F(t) \ge V(t) - 6$ be any upper majorant (such as $[V(t) - 6]_+$ or the 4D mass-shell variance $\operatorname{Var}_{q_t}(x_\mu)$) with $\int_T^u F(t)/x(t)^2\,dt \le I$ on positive intervals. Then $x(t) > 0$ for all $t \ge T$ and, whenever $x(t)/t \to \Gamma$,*

$$0 < \frac{x(T)/T}{1 + \dfrac{x(T)}{T}\,I} \le \Gamma.$$

**Theorem 3.3 (4D Reciprocal Trace-Anomaly Rigidity — `trace_feedback_reciprocal_rigidity`, `trace_reciprocal_implies_general_survives`).**
*On `TraceFeedbackData`, let $A(T) > 0$ and let $F(t) \ge L(t)$ (such as $[L(t)]_+$ or $Q(t)$) obey $\int_T^u F(t)/A(t)^2\,dt \le I_A$ on positive intervals. Then $A(t) > 0$ for all $t \ge T$, and under the 4D relativistic trace inequality $\frac{5}{3} A(t) \le Y(t) - 6$,*

$$0 < \frac{\frac{5}{3}\,A(T)/T}{1 + \dfrac{A(T)}{T}\,I_A} \le \Gamma,$$

*which directly implies general-$C_A$ vacuum balance survival `E.Survives`.*

---

## 4. Two-Mass Crossover Dominance: Formal Witness & 4D Glueball Benchmark

### 4.1 Formal Analytic Witness (`two_mass_crossover_witness`)

For any two-level correlator $D(t) = e^{-\mu_1 t} + w e^{-\mu_2 t}$ with $0 < \mu_1 < \mu_2$ and $w > 0$:
- At the exact crossover time $T_* = \frac{\log w}{\mu_2 - \mu_1}$, the energy variance peaks at
  $$\operatorname{Var}_{T_*}(H) = \frac{(\mu_2 - \mu_1)^2}{4},$$
  which can be made arbitrarily larger than any fixed linear-escape ceiling $c$;
- Yet the reciprocal flexibility integral converges for **any** starting time $T$ to the exact finite value
  $$\lim_{u \to \infty} \int_T^u \frac{\operatorname{Var}_t(H)}{M(t)^2}\,dt = \frac{1}{\mu_1} - \frac{1}{M(T)} < \infty,$$
  recovering the exact ground-state mass gap $\mu_1$.

### 4.2 Quantitative 4D Two-Shell Glueball Stress Benchmark (`quantum_rigidity_verify.py`)

In 4D, each scalar glueball shell of mass $\mu$ contributes $I_4(t, \mu) = 30\pi (\mu^3 / t^3) K_3(\mu t)$ to the separated stress-tensor correlator, with shell response $x_\mu(t) = (\mu t) K_2(\mu t) / K_3(\mu t)$. Placing two glueball shells with crossover well past the initial time $T_0$ yields the recorded benchmark in [quantum-rigidity.txt](../../../ym/data/quantum-rigidity.txt):

| Benchmark | Linear escape ($V - 6 \le c < x(T_0)$) | Additive Fisher ($x(T_0)/T_0 - \int \mathrm{Var}/t^2$) | Reciprocal Fisher ($\frac{x(T_0)/T_0}{1 + (x(T_0)/T_0)\int \mathrm{Var}/x^2}$) | Reciprocal $[V-6]_+/x^2$ | True edge $\mu_1$ |
|---|---:|---:|---:|---:|---:|
| $\mu_1 = 1.0, \mu_2 = 5.0$, $T_* = 12.0, T_0 = 2.0$ | **FAILS** ($\max(V-6) = 568.7 \gg x(T_0)=7.89$) | **$-0.0317$ (FAILS)** | **$+0.7970$ (SUCCEEDS)** | **$+0.8134$ (SUCCEEDS)** | $1.0000$ |
| $\mu_1 = 0.2, \mu_2 = 5.0$, $T_* = 5.0, T_0 = 0.5$ | **FAILS** | **$-2.2209$ (FAILS)** | **$+0.0538$ (SUCCEEDS)** | — | $0.2000$ |

Notice that whenever $I < \infty$, the reciprocal bound is **strictly positive by construction** regardless of how large the intermediate crossover variance becomes.
