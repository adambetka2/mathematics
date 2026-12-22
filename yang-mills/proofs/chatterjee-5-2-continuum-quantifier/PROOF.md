# Perimeter subtraction for a padded SU(2) Wilson loop

[Chatterjee, equation (5.2)](https://arxiv.org/pdf/1803.01950#page=10) asks that the logarithm of a Wilson loop of fixed physical size, after subtracting a perimeter term, converge to an area term as the coupling grows.

Represent SU(2) in U(5) by $\rho(g)=\mathop{\mathrm{diag}}(g,1,1,1)$. For a probability measure $\mu$ on SU(2) link configurations of $\mathbb Z^4$ and $r,t\in\mathbb N$ put
```math
W_\mu(r,t)=\int \mathop{\mathrm{Re}}\mathop{\mathrm{tr}}\rho\big(U(\gamma_{r,t})\big)\,d\mu(U),
```
where $\gamma_{r,t}$ is the $r\times t$ rectangular loop at the origin.

**Theorem.** The following statement is false. For every family $`(\mu_\beta)_{\beta>0}`$ in which $`\mu_\beta`$ is a periodic infinite-volume limit of the Wilson measure at coupling $2\beta$, there are $\varepsilon(\beta)>0$ with $\varepsilon\to0$, $c(\beta)\to\infty$, a number $d\ne0$ and a rounding map $\mathrm{round}\colon\mathbb R\to\mathbb N$ such that for all $R,T>0$
```math
\log W_{\mu_\beta}\big(\mathrm{round}(R/\varepsilon),\mathrm{round}(T/\varepsilon)\big)+c(\beta)(R+T)+dRT\longrightarrow0\qquad(\beta\to\infty).
```
More strongly, for every family of probability measures, every choice of lattice lengths, every $c\to\infty$ along any filter, every $d$ and all $R,T>0$, the left side tends to $+\infty$.

The coupling $2\beta$ refers to the project's normalized-trace Wilson action. It equals the Wilson law at coupling $\beta$ for the full trace of $\rho$, because the three trivial summands cancel plaquette by plaquette (`same_law` in the [area-law folder](../chatterjee-4-1-area-quantifier/lean/AreaQuantifier/Proof.lean)).

## Proof

**Step 1. The loop is bounded.** For $g\in\mathrm{SU}(2)$ the trace $\mathop{\mathrm{Re}}\mathop{\mathrm{tr}}g$ lies in $[-2,2]$, so $\mathop{\mathrm{Re}}\mathop{\mathrm{tr}}\rho(g)=\mathop{\mathrm{Re}}\mathop{\mathrm{tr}}g+3\in[1,5]$. Hence $1\le W_\mu(r,t)\le5$ for every probability measure and every rectangle (`bounds` in the area-law folder), and
```math
0\le\log W_\mu(r,t)\le\log5 .
```
(`log_bounds`)

**Step 2. The residual diverges.** Fix $R,T>0$. By Step 1,
```math
\log W+c(R+T)+dRT\ \ge\ c(R+T)+dRT .
```
The right side tends to $+\infty$ when $c\to\infty$. This holds for arbitrary measures, lattice lengths and filters. (`residual_diverges`)

**Step 3. Conclusion.** Periodic limits exist at every coupling (`exists_wilson4D_periodic_subseq_limit`), so the hypothesis is not vacuous. Take $R=T=1$. The expression tends to $+\infty$, so it cannot tend to $0$. $\qquad\blacksquare$ (`chatterjee52_false`)

**Remark.** This tests only the quantifier over representations. The trivial summands keep every loop expectation at least one. Nothing follows for the fundamental representation, which is treated in [SU(2) fundamental confinement](../wilson-su2-fundamental-confinement/). The same representation gives the counterexample to the area law in [Chatterjee 4.1](../chatterjee-4-1-area-quantifier/).

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/ContinuumQuantifier/Statement.lean) | The formula `PaddedContinuum` for the padded representation |
| [Proof.lean](lean/ContinuumQuantifier/Proof.lean) | Logarithm bounds, divergence of the residual, `chatterjee52_false` |
| [Audit.lean](lean/ContinuumQuantifier/Audit.lean) | Divergence for an arbitrary family, with axiom reports |
