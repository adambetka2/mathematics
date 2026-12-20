# What the crossover assumption says

We test the definitions in the [Yang–Mills module](../../ym/README.md). Its Wilson lattice result for $0<\beta<1/72$ and its continuum transfer implication are separate theorems.

For positive $b,\mu,g,c$, put $\Delta=c\Lambda(b,\mu,g)$. For **any** `ContinuousOSSystem` $S$, the exact proposition in [crossover.lean](../../ym/lean/crossover/crossover.lean) is

$$
\operatorname{Nonempty}(\mathrm{UniformRGCrossover4D}(S,b,\mu,g,c))
\iff
\mathrm{HasContinuousGap}(T_S,\Omega_S,\Delta).
$$

The forward implication is valid. The converse tells us how much geometry the assumption encodes. Its discrete systems may be copies of the given system sampled in time. No Wilson measure, lattice dimension, gauge group, running lattice coupling or construction of a continuum field enters the converse.

## Proof

Take **any** positive $a_k\to0$, keep the same observables, form and vacuum and set the one-step map to $T(a_k)$. Its $n$-th power is $T(na_k)$. The continuum gap inequality supplies the required discrete estimate at rate $\Delta a_k$. It remains to justify the floor in $\lfloor t/a_k\rfloor a_k$, since time continuity is absent from the definition.

Write $f(s)=\langle F,T(s)F\rangle$. The drops $f(s)-f(s+h)$ are nonnegative by applying contractivity to $T(s/2)F$. They decrease along steps of size $h$ by positivity of $T(s)$ on $F-T(h)F$. Add the drops going backwards from $s$ through $\lfloor s/h\rfloor$ steps. For $0\le s\le t$ this yields

$$
t|f(s)-f(t)|\le 2(t-s)\langle F,F\rangle.
$$

This proves convergence for $t>0$. At zero the samples are exact. Polarization gives the mixed correlations. See `time_bound`, `correlation_limit`, `of_gap` and `crossover_iff`.

## A diagnostic example

Let $H=\mathbb R^2$, $\Omega=(1,0)$, $T(0)=I$ and $T(t)(x,y)=(x,0)$ for $t>0$. This system meets the crossover definition for **every** positive choice of the parameters. A unit vector perpendicular to the vacuum disappears at every positive time. Its orbit is discontinuous at zero. See `abrupt_gap`, `abrupt_crossover` and `abrupt_excitation`.

For a physical application we would first fix the lattice systems and observable maps independently, prove convergence of their renormalized correlations and establish continuity at zero and nontriviality of the limiting dynamics. The Wilson estimate in this regime alone supplies no such passage.

## A test on actual Wilson approximations

The [survival theorem](../../ym/lean/ym_mass_gap/lattice/survival.lean) takes the approximations $D_k$, time steps $a_k>0$ tending to zero and vacuum-preserving observable maps as data. We require convergence of their two-point forms at $\lfloor t/a_k\rfloor$ to the prescribed limiting forms for all observable pairs and $t\ge0$. This includes the equal-time norms. Let $m_k$ be any certified one-step transfer rates.

Suppose some $v\perp\Omega$ has $\langle v,T(t)v\rangle>0$ at a fixed $t>0$. Right continuity of the orbit at zero and $v\ne0$ suffice. For any $\delta>0$ with

$$
e^{-\delta t}\lVert v\rVert^2 < \langle v,T(t)v\rangle,
$$

we must have $m_k<\delta a_k$ eventually. Otherwise pass to a subsequence where $m_k\ge\delta a_k$. The correlation limit stays the same, and the [scaling theorem](../../ym/lean/ym_mass_gap/quantum/osreconstruction.lean#L1644) forces the opposite inequality. Choosing $\delta$ large gives $m_k=O(a_k)$.

For the [Wilson system](../../ym/lean/ym_mass_gap/lattice/wilson4_d.lean#L6638), assume $0<\beta_k<1/72$ throughout. We can take $m_k=-\log(72\beta_k)$. Thus survival forces

$$
0<1-72\beta_k\le -\log(72\beta_k)<\delta a_k
\quad\text{eventually},\qquad \beta_k\to 1/72.
$$

In particular no fixed coupling in this interval can retain a positive-time excited correlation in such a limit. This necessary condition arises solely from the decay estimate. It neither singles out a physical critical point nor shows that a surviving limit exists at the edge. It says nothing about sequences with $\beta_k\to\infty$.

The [statement audit](../../ym/lean/ym_mass_gap/lattice/survival/statement_audit.lean) spells out the observable maps and convergence assumptions and checks the constant-coupling case. Run `./verify.sh survival` to replay all six roots.

## Reproduction

[statement_audit.lean](../../ym/lean/crossover/statement_audit.lean) spells out the propositions. Run `./verify.sh crossover` from `math/` to build the dependency, or set `YM_LEAN_PATH` to its compiled library directory. The script runs both audits, screens [all 18 declarations](../../ym/lean/crossover/audit.lean) for extra axioms and replays the export with four kernels.
