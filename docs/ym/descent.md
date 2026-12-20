# Can a small stress response force a silent energy band?

16 December 2026 · [Derivation](descent/derivation.md) · [Controls and open steps](descent/controls.md) · [Lean](../../ym/lean/ym_mass_gap/descent.lean)

**Conditional result.** We found an implication from a bound on a particular momentum insertion to a gap. We have no proof of the required bound in four-dimensional pure Yang–Mills. We assume a positive-metric quantum theory with specified translation, spectrum and locality properties. This work does not construct that theory.

The [parallel diagnostic](../../ym/lean/ym_mass_gap/descent/diagnostic.lean) changes what counts as progress. With $K,\rho>0$, our earlier unrestricted short-block test is equivalent to $\rho^2\le K\Gamma$. Its converse can manufacture a one-dimensional current. We therefore fix the insertion, time evolution, spatial shifts and energy cuts before testing their sizes.

## One target for the dynamics

Let $s$ be an energy scale. Use a fixed smooth real spacetime test $f$, nonnegative, of integral one, supported in $|t|,\|\mathbf x\|_\infty\le1$. Write $f_s(x)=s^4 f(sx)$ and take the **total**, canonically normalized stress tensor. In units of $s$ define

$$
J_i=s^{-4}T_{0i}(f_s),\qquad D=e^{-H/s},\qquad
Y_i=J_i D,\qquad Z_i=D J_i D.
$$

These are operator norms on the physical Hilbert space. A vacuum correlator cannot supply them by itself. The [geometric calculation](../../ym/lean/ym_mass_gap/descent/geometry.lean) isolates $J_i$ from two tilted versions of the same rank-one metric source. The metric inverse suggests which response to measure. It gives no infrared bound on it.

Here is a useful sufficient target. Along geometrically decreasing scales $s_k=s_0 e^{-\alpha k}$, it suffices that, in each of three directions,

$$
(k+20)^5\,2^{-k}\|Y_i(s_k)\|\longrightarrow0,\qquad
(k+20)^5\|Z_i(s_k)\|\longrightarrow0 .
$$

For polynomial growth $\|Y_i(s)\|=O((s_0/s)^p)$ we can choose $\alpha>0$ with $\alpha p<\log 2$. The remaining target is $\|Z_i(s)\|=o(\log^{-5}(s_0/s))$ along such a sequence. A single scale satisfying the [numerical bounds](descent/derivation.md#the-iteration) already suffices. The power five is a cost of this proof. We have no evidence it is optimal.

* [`Infrared.obstruction`](../../ym/lean/ym_mass_gap/descent/infrared.lean) gives an explicit lower bound on at least one of the two norms if there is light spectral weight.
* [`Infrared.positive` and `both`](../../ym/lean/ym_mass_gap/descent/infrared.lean) prove the implication to $\Gamma_{00}>0$ and, with the packet hypothesis, $m>0$. The stated scale theorem identifies the same edge after rescaling. For a proof by contradiction at edge zero, preservation of zero by the smearings suffices.
* [`fixed_scale`](../../ym/lean/ym_mass_gap/descent/test.lean) and [`signed_scale`](../../ym/lean/ym_mass_gap/descent/signed.lean) give sufficient finite-matrix estimates with limits. They imply $\Gamma_{00}\ge s/2$ and $m\ge s/4$. Here $\Gamma_{00}$ is the positive-energy edge of the specified centered energy density and $m$ the infimum of all positive energies in its vacuum sector. [`normal`](../../ym/lean/ym_mass_gap/descent/test.lean) links silence to the earlier normal derivative $\partial_1T_{11}$ with explicit spectral faithfulness and boost laws.

**The converse matters.** Under the additional centered-vacuum and heat-spectrum hypotheses, [`Infrared.iff_decay`](../../ym/lean/ym_mass_gap/descent/converse.lean) proves that the two-sided limit is equivalent to a positive detector edge when the one-sided estimate holds and $k s_k\to0$. The implication gives a quantity to estimate independently. The [converse tests](descent/controls.md#two-converse-tests) explain why assuming that quantity decays would simply move the problem.

## Why the estimate might be accessible

A skew insertion $A$ between identical real transfer factors has the signed kernel

$$
2(FAF^\top)_{ac}=\sum_{b,d}A_{bd}
  (F_{ab}F_{cd}-F_{ad}F_{cb}).
$$

The rank-one term cancels exactly. Taking absolute values before the subtraction destroys this effect. The [next test](descent/controls.md#what-to-try-in-yangmills) is to control the signed sum against the actual gauge-invariant current. Assuming $F$ itself is uniformly close to rank one would already spend much of the gap we seek.

## Lineage and checks

We reuse the [helix](../../ym/lean/ym_mass_gap/bending/helix.lean), the [flat constraint inverse](../../ym/lean/ym_mass_gap/bending/correction.lean) and the [support calculation](bending/prior-art.md). The analytic input comes from [Bros, Messiah and Stora (1961)](https://doi.org/10.1063/1.1703750). The idea of using a stress derivative to generate translations and iterating a commutator on shrinking bands is indebted to [Kai Xu, `6 and Appendix E](https://arxiv.org/pdf/2612.20720#page=8), a conditional supersymmetric argument whose acknowledgments describe GPT assistance. Our version uses a second finite difference of ordinary momentum density, a discrete interpolation estimate and a separate norm target. It imports no OpenAI Yang–Mills construction or supersymmetric chiral-ring identity. We make no priority claim.

Run from the math directory.

```sh
./verify.sh descent
uv run python ym/experiments/descent/checks.py
```

The [statement audit](../../ym/lean/ym_mass_gap/descent/statement_audit.lean) restates the key implications. The [axiom audit](../../ym/lean/ym_mass_gap/descent/audit.lean) enumerates the proof roots. [Finite checks](../../ym/data/descent/checks.txt) cover a massless control, a hidden light mode, the constants and time filtering. An accepted proof of an implication leaves its physical hypotheses open.
