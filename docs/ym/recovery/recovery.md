# Approximate right inverses and a physical gap

[Overview](../recovery.md) · [Existing survival test](../../../ym/lean/MassGap/Lattice/Survival.lean) · [Wider research program](../../plan/program.md)

## 1. Which inverse?

Take Hilbert spaces after the reflection-null quotient, a positive self-adjoint contraction $T_a$ for a physical step $a>0$, and any bounded $D_a$ with $D_a^*D_a=I-T_a$. The square root is one choice. A Markov realization can give another as a difference on two successive states. The decomposition is abstract and makes no identification with a spacetime derivative, the Gauss constraint or the link derivative in [the slab test](slabs.md).

For $C_a(n)=\langle f_a,T_a^n f_a\rangle$, spectral calculus gives
$$
\inf_{D_a^*j=f_a}\|j\|^2
=\int\frac{d\nu_{f_a}(\lambda)}{1-\lambda}=\sum_{n\ge0}C_a(n),
$$
with an infinite value allowed. Indeed polar decomposition reduces the least-norm equation to division by $\sqrt{1-\lambda}$. An atom at one prevents exact recovery, and a continuous tail can make the same cost diverge.

## 2. A criterion that survives a limit

Suppose $a\to0$, a strongly continuous continuum semigroup $e^{-tH}$ with $H\ge0$ is given, and the observable approximations are fixed independently of the desired rate. For a dense linear set of vectors $f$ in $(\ker H)^\perp$ assume
$$
C_a(\lfloor t/a\rfloor)\to\langle f,e^{-tH}f\rangle
\qquad (t\ge0).
$$
This includes convergence of the norms. Strong continuity and a nonzero excited space must be obtained independently.

For $\mu>0$, completing the square gives
$$
\begin{aligned}
J_a(\mu)&=\inf_j\{a\|j\|^2+\mu^{-1}\|f_a-D_a^*j\|^2\}\\
&=\langle f_a,((I-T_a)/a+\mu I)^{-1}f_a\rangle\\
&=a\sum_{n\ge0}(1+\mu a)^{-n-1} C_a(n).
\end{aligned}
$$
The optimizer is $D_a(I-T_a+\mu aI)^{-1}f_a$. For each fixed $\mu$, read the sum as an integral over intervals of length $a$. The factor converges to $e^{-\mu t}$ and is bounded by $e^{-\mu t/2}$ for sufficiently small $a$. Since $0\le C_a(n)\le\|f_a\|^2$, dominated convergence gives
$$
J_a(\mu)\longrightarrow\langle f,(H+\mu I)^{-1}f\rangle .
$$

For $0<K<\infty$ the following are equivalent.

* The positive spectrum of $H$ lies in $[1/K,\infty)$.
* For every $f$ in the given dense set there exist $j_a$ with
  $$
  \|f_a-D_a^*j_a\|\to0,\qquad
  \limsup_{a\to0}a\|j_a\|^2\le K\|f\|^2 .
  $$

In the second-to-first direction use these trials at every fixed $\mu$. The limiting bounded resolvent inequality extends by density and implies the spectral lower bound on taking $\mu\downarrow0$. Conversely, for $\mu_l=1/l$ choose successively smaller cutoff thresholds for which $J_a(\mu_l)\le K\|f\|^2+1/l$. Use the minimizer at $\mu_l$ between successive thresholds. The residual squared is at most $\mu_l J_a(\mu_l)$, which proves the assertion. This argument demands no uniform estimate on arbitrary cutoff states that disappear before reaching the continuum.

To generate a dense family on the positive subspace from a dense set in the full space one may apply $I-e^{-\tau H}$ at any fixed $\tau>0$. Its range has orthogonal complement $\ker H$. Use the corresponding time differences of approximants when their time correlations converge. If the step rounding changes by a bounded number of steps, the assumed continuity and monotonicity of the autocorrelations give the same limit by squeezing.

## 3. Two ways to fool ourselves

**Exact inversion can be too expensive.** Take $T_a=\operatorname{diag}(e^{-a},e^{-a^2})$ and $f_a=(\sqrt{1-\sqrt a},a^{1/4})$. Its continuum correlation is $e^{-t}$, yet the scaled exact cost of the second coordinate is $a^{3/2}/(1-e^{-a^2})\sim a^{-1/2}$. Dropping that coordinate costs only $a^{1/4}$ in residual norm. This is why the order of the resolvent limits matters.

**A few good observations can miss a slow direction.** The matrices
$$
T_1=\begin{pmatrix}1/2&1/4\\1/4&1/2\end{pmatrix},\qquad
T_2=\begin{pmatrix}1/2&1/4\\1/4&7/8\end{pmatrix}
$$
are positive contractions with identical correlations of the first basis vector at steps zero, one and two. Their top eigenvalues are $3/4$ and $1$. Lowering the last entry of $T_2$ slightly produces arbitrarily slow strictly positive energy without changing those measurements. In a separate three-energy example [the checks](../../../ym/experiments/wilson_recovery.py) put weight $10^{-30}$ at $E=0.001$ beside unit weight at $E=1$. The ratio of consecutive difference norms looks like $e^{-2}$ at step four and like $e^{-0.002}$ at step one hundred.

## 4. A comparison requiring no current

Let $C_f(t)=\langle f,e^{-tH}f\rangle$. For fixed $\tau>0$ and $0<q<1$, the inequality
$$
C_f(\tau)-C_f(2\tau)\le q(C_f(0)-C_f(\tau))
$$
on a dense linear set is equivalent to a positive energy bound $-\log(q)/\tau$. Indeed the multiplier $(1-e^{-\tau E})(e^{-\tau E}-q)$ is positive exactly in the forbidden interval. For one arbitrary vector the inequality only bounds a weighted mean. Imposing it on all its late time translates bounds the edge of that vector's spectral measure by the monotone moment-ratio argument in [Test](test.md). The [Ward argument](ward.md) is what lets us pass from a special local vector to a statement about the whole positive spectrum.
