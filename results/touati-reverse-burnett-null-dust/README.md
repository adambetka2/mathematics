# 43. Touati, reverse Burnett for null dusts

**Partial Lean result.** [Touati, The reverse Burnett conjecture for null dusts, v2](https://arxiv.org/abs/2402.17530v2) proves the finite-dust theorem. The task here starts with the initial constraints. A GitHub repository search found the [forward Burnett project](https://github.com/Oho1e/Burnett-Conjecture-Lean). Searches for the reverse direction and file paths containing Burnett, NullDust or Touati in the Analysis, Geometry and MathematicalPhysics subtrees of [openai/math](https://github.com/openai/math/tree/main/lean/OAI) identified no public Lean solution. These checks cannot establish absence.

## Target and scope

[Proposition 3.1 and Appendix B](https://arxiv.org/pdf/2402.17530v2#page=55) construct exact vacuum constraint data with prescribed oscillatory expansion and weighted estimates. On a spatial slice one must obtain
\[
 R(g)-|k|_g^2+(\operatorname{tr}_g k)^2=0,\qquad
 \operatorname{div}_g k-d\operatorname{tr}_g k=0.
\]
The conformal substitution in (B.1) gives scalar and vector equations with left sides \(8\Delta_\gamma\phi\) and \((\Delta_\gamma+\mathrm{Ric}_\gamma)X\). The proof below treats the oscillatory scalar principal operator in each of the four channels, then applies the project's flat linearized Einstein solver to the resulting error. It establishes a local weak repair for that model. The full proposition and the spacetime theorem remain unformalized here.

## Verified results

- [statement.lean](lean/null_dust/statement.lean) defines the scalar operator \(L=\sum A^{ij}(x)\partial_i\partial_j+\sum B^i(x)\partial_i\), its phase energy \(E(v)=\sum A^{ij}\partial_i v\partial_j v\), and the precise two-term approximation target. The test in [audit.lean](lean/null_dust/audit.lean) expands the energy against the actual coordinate derivatives.
- [calculus.lean](lean/null_dust/calculus.lean) and [expansion.lean](lean/null_dust/expansion.lean) use the coordinate derivatives from [free_tori](../de-leo-gromov-22-free-tori/lean/free_tori/pull.lean). Writing \(\theta=v/\lambda+\delta\) and \(T_v a=aLv+\sum A^{ij}(\partial_i v\partial_j a+\partial_j v\partial_i a)\), the expansion is exact.
  \[
  L(\lambda^2 a\cos\theta+\lambda^3 b\sin\theta)
  =-Ea\cos\theta-\lambda(T_v a+Eb)\sin\theta
   +\lambda^2[(La+T_v b)\cos\theta+\lambda Lb\sin\theta].
  \]
  [proof.lean](lean/null_dust/proof.lean) takes \(a=-q/E\), \(b=-T_v a/E\). For any finite family of smooth phases with nonzero energy, the error from the sum of \(q\cos\theta\) is bounded by \(\lambda^2 C(x)\) with continuous \(C\), for \(0<\lambda\le1\).
- [beams.lean](lean/null_dust/beams.lean) handles the sine fundamental, cosine double and both signed pair phases of (B.11)–(B.12), including the scalar factor \(1/8\) and negative momentum sign from (B.49) and (B.52). The extra vector source in (B.63) has leading amplitude \(P Y\) as in (B.64), checked separately by `reactive` for smooth seed and remainder.
- [defect.lean](lean/null_dust/defect.lean) bounds the four residuals in \(L^2(B)\) uniformly in wavelength. [flat.lean](lean/null_dust/flat.lean) proves `patch_beams` using [the flat solver](../../constraints/lean/gromov/physics/einstein/flat_correction/solver.lean). The patch is bounded by \(C\lambda^2\) in \(H^2_0(B)\times H^1_0(B)\) and solves the weak flat linearized Hamiltonian and momentum equations for that residual almost everywhere on \(1/2<|x|<1\). The ten projected Killing initial data modes are supported in the inner closed half-ball. If their coefficients vanish, the zero-extended equation holds globally. The separate `nonlinear` lemma uses the project's [half-contraction theorem](../../constraints/lean/gromov/physics/einstein/sharp_cost/nonlinear.lean) under its displayed smallness and local Lipschitz bounds.

The constants can depend on the phases, amplitudes, coefficient fields, inverse phase energies and number of modes. The calculation takes smooth fixed coefficients and supplied oscillatory sources. It does not derive them from null dust data, justify a wavelength-uniform estimate for the actual coupled oscillating metric, eliminate the ten moments, or establish the nonlinear bounds for the Einstein operators. The weighted remainder problem (B.51), (B.54), (B.65) and subsequent evolution require separate estimates.

Run `lake build +null_dust.audit` for the checks and axiom reports.
