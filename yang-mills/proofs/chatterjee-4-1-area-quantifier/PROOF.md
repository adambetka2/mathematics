# Area law and the representation quantifier

[Chatterjee, question 4.1](https://arxiv.org/pdf/1803.01950#page=8) asks for which compact nonabelian groups $G\subset U(N)$ the Wilson loop expectations of four-dimensional lattice gauge theory decay exponentially in the area; the observable is the full matrix trace, and the representation is not required to be irreducible.

**Theorem.** Let $\rho\colon SU(2)\to U(5)$ be the block embedding
```math
\rho(g)=\begin{pmatrix} g & 0\\ 0 & I_3\end{pmatrix}.
```
Then $\rho$ is a faithful continuous unitary representation with compact nonabelian image, and for every probability measure $\mu$ on lattice gauge fields on $\mathbb Z^4$ and every rectangular loop of size $R\times T$,
```math
1\le \mathbb E_\mu\big[\mathop{\mathrm{Re}}\mathop{\mathrm{tr}}\rho(U_{R\times T})\big]\le 5 .
```
Hence the area law fails for this group: for every $\beta$ there is a periodic infinite-volume limit $\mu$ of Wilson measures at coupling $2\beta$ such that no constants $c,C>0$ give
```math
\big|\mathbb E_\mu[\mathop{\mathrm{Re}}\mathop{\mathrm{tr}}\rho(U_{R\times T})]\big|\le C e^{-cRT}\quad\text{for all } R,T\ge1 .
```
The Wilson measure at coupling $2\beta$ in the normalized trace is the Wilson measure of $\rho$ at coupling $\beta$ in the full trace. This only tests the representation quantifier. The question for the fundamental representation is treated separately in [SU(2) fundamental confinement](../wilson-su2-fundamental-confinement/).

## Proof

**Step 1. The representation.** $\rho(1)=1$, $\rho(gh)=\rho(g)\rho(h)$ and $`\rho(g)^*\rho(g)=\rho(g)\rho(g)^*=1`$. The map is injective and continuous, so its image is compact, and the images of the quaternion units $i$ and $j$ do not commute. (`unit`, `multiply`, `unitary`, `faithful`, `continuous_representation`, `compact_image`, `noncommuting`)

**Step 2. The trace.** The three trivial summands add $3$ to the trace:
```math
\mathop{\mathrm{Re}}\mathop{\mathrm{tr}}\rho(g)=2\,\tau(g)+3,
```
where $\tau(g)=\tfrac12\mathop{\mathrm{Re}}\mathop{\mathrm{tr}} g\in[-1,1]$ is the normalized trace. (`full_trace`, `trace_formula`)

**Step 3. Same Gibbs measure.** By Step 2, on any finite periodic lattice
```math
\beta\sum_{x,p}\big(\mathop{\mathrm{Re}}\mathop{\mathrm{tr}}\rho(U_p)-5\big)
=S_{2\beta}(U)-\text{const},
```
where $S_{2\beta}$ is the Wilson action at coupling $2\beta$ in the normalized trace. A constant shift of the action does not change the Gibbs measure, so the two finite-volume laws agree for every observable. (`action`, `shift`, `same_law`)

**Step 4. The loop is bounded below.** Since $\tau\in[-1,1]$, the observable $\mathop{\mathrm{Re}}\mathop{\mathrm{tr}}\rho(U_{R\times T})$ takes values in $[1,5]$ pointwise. It is measurable, so its expectation under any probability measure lies in $[1,5]$. (`bounds`)

**Step 5. Conclusion.** Given $c>0$ and $C$, choose an integer $N>C/c$ and take $R=N$, $T=1$. Then $Ce^{-cN}<1\le|\mathbb E_\mu[\cdot]|$, so no area law holds. Periodic infinite-volume limits at coupling $2\beta$ exist, so the area law statement is false. $\qquad\blacksquare$ (`no_area`, `chatterjee41_false`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/AreaQuantifier/Statement.lean) | The representation, the loop observable and the area law statement |
| [Proof.lean](lean/AreaQuantifier/Proof.lean) | Representation properties, equality of Gibbs measures, the lower bound and the counterexample |
| [Audit.lean](lean/AreaQuantifier/Audit.lean) | The counterexample in full for every $\beta$, with axiom reports |
