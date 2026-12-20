# Can vacuum flexibility and excitation rigidity be the same infinitesimal measurement?

16 December 2026 · [Adam's hypothesis](rigidity.md) · [Derivation](feedback/infinitesimal.md) · [Wilson bound](feedback/lattice.md) · [Counterexamples](feedback/controls.md) · [Lean](../../ym/lean/ym_mass_gap/feedback.lean)

> Perhaps there is no particular moment at which flexibility becomes rigidity. Perhaps they coexist at every infinitesimal deformation of the vacuum.
>
> — Adam

**Hypothesis.** Quantum self-interaction generates its own geometry, and that geometry generates its own rigidity.

Here is a version we can try to falsify. Observe a vacuum history at three Euclidean times $-h,0,h$. Give an observer the complete field on the two outer slices. How much freedom does a fixed physical reading in the middle still have?

For a centered, gauge-invariant real reading $f$ of unit variance, define

$$
F_h(f)=\mathbb E\!\left[\operatorname{Var}\big(f(X_0)\mid X_{-h},X_h\big)\right].
$$

For two independent middles drawn with the **same** outer slices, this is half their mean squared difference in $f$. A gauge transformation that leaves $f$ unchanged contributes zero. The normalization matters. Increasing the amplitude of a field alone buys nothing.

## The same coefficient twice

In a finite spatial lattice Hamiltonian with a compact connected gauge group, continuous time and smooth bounded magnetic potential, write $\psi$ for the positive normalized vacuum wavefunction, $H\psi=0$. For a smooth reading put $\chi=f\psi$. The [short-time calculation](feedback/infinitesimal.md) gives

$$
\boxed{\displaystyle
\lim_{h\downarrow0}\frac{F_h(f)}h
=\langle\chi,H\chi\rangle
=\frac12\left.\frac{d^2}{ds^2}
\langle\psi\cos s+\chi\sin s,H(\psi\cos s+\chi\sin s)\rangle\right|_{s=0}.}
$$

The two small parameters have different meanings. $h$ is a time separation and $s$ is a rotation of the quantum state. The rate at which the middle acquires freedom as the boundaries move apart equals the energy curvature in **that same direction**. There is no conversion time in this identity. The coefficient is an energy expectation. The gap requires a positive floor across all physical directions orthogonal to the vacuum.

The bridge is a probability law on field configurations. Its projection uses the same construction as [the stress calculation](bending/quantum-rigidity.md). If $U$ includes boundary functions in the full space of histories, $U^*U=I$ and $I-UU^*$ extracts changes invisible to the boundary. This carries over the right-inverse idea from the geometry work. Identifying a spacetime metric with a metric on configurations would need another argument.

## What would make it a mechanism?

The identity holds even for a free rotor. The interacting vacuum selects the weight with which gradients are measured. We must show why that weight prevents a sequence of normalized physical readings from becoming arbitrarily cheap. Merely postulating a Poincaré inequality for the vacuum would put the gap into the hypothesis.

Instead we can exchange the two increments of a history, with a conjugation to preserve the endpoints. Count the squared change in the reading **only with the probability weight common to both paths**. Call the resulting integral $J_h$. No conditional mean needs to be fitted. We get

$$
0\le \frac{J_h(f)}{4h}\le\frac{F_h(f)}h\le\langle\chi,H\chi\rangle .
$$

At short times the three rates coincide in the regulated calculation. At finite times the first rate is a directly testable lower bound. A choice of exchange with tiny overlap can fail even in a gapped theory.

To isolate a low-energy question, fix one total energy-density detector and filter its state for Euclidean time $t/2$, renormalizing after filtering. Call the reading $f_t$ when a slice representation exists. For its spectral edge $\Gamma$, the [Lean formula](../../ym/lean/ym_mass_gap/feedback/formula.lean#L62) under the stated bridge and short-time hypotheses is

$$
\Gamma=\inf_{t>t_0}\sup_{h>0}\frac{F_h(f_t)}h
      =\inf_{t>t_0}\sup_{h>0}\frac{J_h(f_t)}{4h}.
$$

This equality is a diagnostic. In particular, if $\Gamma=0$, both rates must collapse **uniformly in $h$** at late $t$. No short-time expansion uniform in $t$ is needed for this implication.

**The open estimate.** At arbitrarily late $t$, can we exhibit endpoint-preserving field changes at some $h=h(t)$ for which $J_h(f_t)\ge4\delta h$, with one $\delta>0$ in physical units? It suffices to find a subset of histories of probability $p$ on which the exchanged density is at least $e^{-L}$ times the original and the squared change is at least $d^2$, with $p e^{-L} d^2\ge4\delta h$. This is a question about the action and a particular detector. Searching over all possible currents would encounter our [earlier circularity test](descent.md).

This would give $\Gamma\ge\delta$. The [local version](feedback/blocks.md) replaces the cost of changing the entire field by a sum of contributions from blocks of links. It can detect a spread-out signal even if every individual contribution is tiny. Reaching the **whole** physical sector with $m\ge\delta/2$ additionally requires the [total translation and analytic continuation inputs](bending/prior-art.md). The continuum theory, the required physical estimates and those field-theoretic inputs have not been constructed here. The [Clay problem](https://www.claymath.org/millennium/yang-mills-the-maths-gap/) remains open in this work.

The [trace anomaly](feedback/controls.md#what-becomes-of-the-trace-anomaly) captures the loss of exact scale symmetry. Dimensional transmutation gives a unit of energy $\Lambda$. The missing physical statement is that the ratio $m/\Lambda$ stays strictly positive.

## What we have checked

| Result | Scope |
|---|---|
| [Short-time equality](feedback/infinitesimal.md) | Paper argument for the compact, finite Hamiltonian model. Lean checks the group exchange, integral comparisons, projections, limits and spectral formula under explicit inputs. |
| [Many local exchanges](feedback/blocks.md) | Lean checks the local comparison and the sum of orthogonal contributions. Conditional independence given the exterior path is derived on paper. |
| [Sharper Wilson decay](feedback/lattice.md) | Separate Lean theorem. At fixed lattice spacing in the existing infinite-volume four-dimensional $SU(2)$ strong-coupling interval, the one-step norm bound improves from $18\beta$ to below $2\beta$. |
| [Two-boundary criterion](feedback/lattice.md#what-must-survive-refinement) | Conditional result on the entire physical transfer space. Includes the scaling requirement for the continuum limit. |
| [Finite controls](feedback/controls.md) | A noncommuting rotor, Gaussian modes and a family where a large transfer gap coexists with nearly predictable middles. |
| [Verification targets](../../checks/targets.tsv) | Run `./verify.sh feedback` from the math directory and `uv run python ym/experiments/feedback/checks.py` with NumPy. |

We make no priority claim. Geometric approaches to vacuum measures and mass have a substantial history, including [Moncrief, Marini and Maitra](https://arxiv.org/abs/1809.06318). Here the quantity under test is the residual variance of a specified reading given both boundaries.
