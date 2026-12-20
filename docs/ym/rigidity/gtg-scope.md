# What GTG detects in Yang–Mills

[Quantum rigidity](../quantum-rigidity.md) · [Dynamical GTG](../../quantum/gtg.md) · [Lean checks](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_scope.lean) · [Reproduction](../../../ym/experiments/gtg_scope.py)

**Verdict.** Keep the commutator as a local diagnostic. The same one-site distribution admits correlations with very different spectral edges. For the gap argument the quantity to control is the time dependence on the actual Wilson refinement. A large one-site ratio alone cannot supply that input.

## What changes if the third face can bend?

In SU(2) identify imaginary unit quaternions with unit vectors. Put X=i and Y=i cos θ+j sin θ. Use three straight paths with velocities X,Y,−X−Y. The product U has zero first derivative and leading vector part t²[X,Y]/2. Since [X,Y]=2k sin θ and 1−Re U=|U−1|²/2, the predicted defect divided by t⁴ tends to sin²(θ)/2. Here are the numerical values at t=0.001 from direct quaternion multiplication.

| Angle | Limit | Measured | With exact closing third leg |
|---|---:|---:|---:|
| 0 | 0 | 0 | < 10⁻¹⁸ |
| 0.1 | 0.004983356 | 0.004983352 | < 10⁻¹⁸ |
| π/2 | 0.5 | 0.499999778 | < 10⁻¹⁸ |

Replace the last leg by the inverse of the first two multiplied together. Its initial velocity is unchanged and the product stays identity exactly. The straight-path obstruction detects the second-order correction needed to close the loop. To infer an energy cost one must also price that correction or show that shared links forbid it. This test permits a free third face and makes no claim that all faces of a lattice can be corrected independently.

The repository's [quartic result](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_rigidity_flexibility.lean#L225) is existential on SU(N). The new lemma `parallel_triple` supplies the complementary case X,X,−2X with all three legs nonzero and zero obstruction. The two results are compatible.

## A control for the reported enhancement

Take the [reported SU(2) values](gtg-rigidity-flexibility.md) at β=2.25 and flow time 0.80, D≈0.0201 and C/D²≈6.9334. The estimator in [the original probe](../../../ym/experiments/gtg_rigidity_flexibility_probe.py#L299) uses C=2 E|Im P × Im Q|². Construct a pair of unit quaternions as follows.

* With probability 1−p set both to identity.
* Otherwise give both real part 1−d and imaginary lengths √(d(2−d)). Draw their directions independently and uniformly on the sphere.

Rotational invariance gives E sin² θ=2/3. Consequently

$$D=pd,\qquad C=\tfrac43 p d^2(2-d)^2,\qquad C/D^2=\frac{4(2-d)^2}{3p}.$$

At p=0.748711301 and d=0.026846129 this matches both displayed local readings. These parameters were fitted, not predicted. Even p=3/4 and d=1/40 give a ratio above 16/3. The common on/off variable alone suffices. The two directions remain conditionally independent. The script integrates the angular second moment exactly using the three coordinate axes and evaluates the group commutator directly.

For the same marginal law choose a persistence x in [0,1). At each discrete time retain the pair with probability x, otherwise redraw independently. For a centered observable of nonzero finite variance, conditioning on whether any refresh occurred gives normalized covariance xⁿ. Fix x=1/2 for exponential decay. Alternatively sample x uniformly once per trajectory, independent of the starting pair. Averaging gives

$$\int_0^1 x^n\,dx=\frac1{n+1}.$$

The second model has a hidden time-independent parameter. It is a control for what one-point measurements can identify, not a candidate Yang–Mills vacuum. It has no common late one-step attenuation below one. Lean checks the ratio algebra, the strict numerical comparison, the integral, and failure of eventual attenuation. The probability model is explained here on paper.

## Where the gap assumption enters

In [the cooled detector bridge](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_rigidity_flexibility.lean#L552) the last step invokes `reciprocal_family_mass_gap` directly. For an excited detector S and δ>0, the new Lean theorem `cooled_iff` proves that its entire per-detector premise is equivalent to δ ≤ S.edge. The reverse implication takes any T past the cutoff and I=1/S.edge−1/S.M(T). The [reciprocal identity](../../../ym/lean/ym_mass_gap/quantum_rigidity/reciprocal_rigidity.lean#L214) gives the bound for every later time. This is a useful change of observable if the integral can be estimated independently from the dynamics. It cannot itself establish the missing uniform estimate.

A second control uses the free lattice heat calculation in [gtg_heat_kernel.py](../../../ym/experiments/gtg_heat_kernel.py). On doubling the smoothing length at s=1 the raw scaled ratio is 0.793046456 and the clover ratio is 1.070763552. At s=1024 these become 0.999816883 and 1.000061042. The sign of this finite-spacing effect depends on the observable. [The Lean sign test](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_heat_kernel.lean#L309) requires explicit error bars to transfer to the Wilson quantities.

A useful next test is to fix a physical radius, compare the two discretizations along a common refinement and measure the normalized **time-separated** signal at increasing physical separations. The [curl comparison](../wightman/gtg-curl-competition.md) states the distinction between an estimate of order 1/t² and the positive lower bound needed at arbitrarily late times.

## Replay

From the repository root with the Yang–Mills dependencies built, run

```sh
lake env lean -DwarningAsError=true ym/lean/ym_mass_gap/quantum_rigidity/gtg_scope.lean
uv run python -B ym/experiments/gtg_scope.py
uv run python -B ym/experiments/gtg_heat_kernel.py
sh checks/gtg_direct.sh
```

The six new results have standard Lean axiom reports. The separate direct audit checked 269 existing roots. That audit concerns the statements with their listed hypotheses.
