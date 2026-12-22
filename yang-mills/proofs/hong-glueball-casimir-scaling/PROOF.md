# Casimir scaling of the scalar glueball as a common limit

[Hong et al., Eqs. (2) to (4)](https://arxiv.org/abs/1705.00286) predict that in four dimensions the ratio
```math
\eta_N=\frac{m_N^2}{\sigma_N}\cdot\frac{C_2(F)}{C_2(A)},\qquad C_2(F)=\frac{N^2-1}{2N},\quad C_2(A)=N,
```
of the scalar glueball mass $m_N$ and the fundamental string tension $\sigma_N$ of $SU(N)$ is the same for all $N\ge2$. This folder rewrites the prediction as a statement about large-distance limits of two observables. The prediction itself is open.

**Result.** For each $N\ge2$ let $W_N(R,T)$ be a Wilson loop function with sharp string tension $\sigma_N>0$: $W_N>0$ for large $R,T$ and
```math
-\frac{\log|W_N(R,T)|}{RT}\to\sigma_N\qquad(R,T\to\infty).
```
Let $\rho_N$ be a positive measure on $\mathbb R$ in the mass variable, with $`\int e^{-s}\,d\rho_N(s)<\infty`$ and an isolated lowest atom at $m_N>0$: $`\rho_N(\{m_N\})>0`$, $\rho_N(-\infty,m_N)=0$ and $\rho_N(m_N,m_N+\varepsilon)=0$ for some $\varepsilon>0$. Put $`C_N(t)=\int e^{-ts}\,d\rho_N(s)`$. Then for every $N$
```math
\frac{(\log C_N(t))^2}{-\log|W_N(t,t)|}\cdot\frac{C_2(F)}{C_2(A)}\ \longrightarrow\ \eta_N\qquad(t\to\infty).
```
Hence the prediction holds for the family if and only if these limits are equal for all $N$.

**Open.** The family is an abstract structure that records the observables and their limiting properties; it is not derived from Yang–Mills theory. Whether the interacting $SU(N)$ theories give such a family, and whether the limits agree across $N$, is not addressed.

## Proof

**Step 1. The lowest atom.** For $t\ge1$ and $s\ge m$ we have $e^{t(m-s)}\le e^me^{-s}$, which is integrable. As $t\to\infty$, $e^{t(m-s)}$ tends to $1$ at $s=m$ and to $0$ for $s>m$. By dominated convergence
```math
e^{tm}C(t)=\int e^{t(m-s)}\,d\rho(s)\to\rho(\{m\})>0,
```
so $-\log C(t)/t\to m$. (`pole_limit`)

**Step 2. The diagonal loop.** Restricting the sharp tension to $R=T=t$ gives $-\log|W(t,t)|/t^2\to\sigma$.

**Step 3. The quotient.** For $t>0$,
```math
\frac{(\log C(t))^2}{-\log|W(t,t)|}=\frac{(-\log C(t)/t)^2}{-\log|W(t,t)|/t^2}\to\frac{m^2}{\sigma}.
```
Multiplying by $C_2(F)/C_2(A)$ gives $\eta_N$. (`measured_limit`)

**Step 4. Conclusion.** Limits are unique, so $\eta_N$ is independent of $N$ exactly when the limits of Step 3 coincide. $\qquad\blacksquare$ (`criterion`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/CasimirScaling/Statement.lean) | The correlator, the measured ratio and the common-limit statement |
| [Proof.lean](lean/CasimirScaling/Proof.lean) | The pole limit, the ratio limit and the equivalence |
| [Audit.lean](lean/CasimirScaling/Audit.lean) | The equivalence in full, with axiom reports |

The structure of the family, `ScalarGlueballCasimirConjecture` and `eta` are in [Casimir.lean](../../lean/MassGap/Strings/Casimir.lean).
