# From local geometry to gravitational collapse

15 December 2026 · [Lean results](../../README.md) · [Methods](roadmap.md) · [Vacuum family](../constraints/vacuum.md)

**Start with 1, 5 and 6.** How much does it cost to fix the Einstein constraints inside a ball as that ball shrinks? We have an exact family on which one rank test fails and a stronger one succeeds. We can now ask whether we have also identified the correct cost of the repair.

**Longer term, aim at 9.** Can the gravitational effect of a continuum of massless particles emerge, at coarse resolution, from a sequence of exact vacuum gravitational waves? This is a version of the reverse Burnett problem. It takes our original question about hidden geometry to a setting with a specified equation, a convergence test and a way to rule out wrong answers.

We give each problem a test that can fail. The numbering groups the work by subject. The main sequence is **1 → 5 → 6 → 8 → 9**, with a separate evolution problem at 8. The embedding and gauge-field questions can proceed independently. These are research targets, including formalization goals and stronger variants of existing results. We make no claim of priority.

## I. Differential geometry and PDEs

| # | Target | First decisive test |
| --- | --- | --- |
| 1 | **Recover only the value of an adjoint field.** Let $A$ send a jet of the field to the differentiated adjoint equations and $P$ extract the field value. Find a smooth $B$ of common finite order satisfying $BA=P$. | On a constant-rank patch, $\ker A\subseteq\ker P$ suffices. At a rank change this can fail to give smooth coefficients. Try adding differentiated rows. Test on 5 and the [higher-order pencil](../../results/gromov-higher-order-pde/lean/higher_order_pde/engine/poly_pencil.lean#L32). |
| 2 | **Certify a regular Lorentzian germ in eleven dimensions.** Prove [`RegularPseudoFlatGerm 3 1 10 1`](../../results/gromov-local-embeddings/lean/gromov/local_decomp/statement.lean#L127) for the seven bends (archived `output/projected-gravity/quotient/Proof.md`). | Verify a rank-5364 minor at order 12 and a matching rank ceiling for nearby arbitrary map jets. Prove the 96 invisible directions have zero value. Build the [smooth inverse](../../results/de-leo-smooth-openness/lean/gromov/machine.lean#L25) and check which estimates survive rescaling. |
| 3 | **Extend Gromov 42 to arbitrary curved targets.** Start at $12\to80$. | The [moving component is excluded](../../results/gromov-42-smooth-targets/lean/gromov/curved_nonlinear/moving_ten_fifty_six.lean#L116) there. Test the persistent obstruction against the $10\to56$ construction. At $11\to67$ the same inequality fails. A general theorem needs control of both alternatives. |
| 4 | **Move from one point to a whole source for 73–74.** Try a surface in $\mathbb R^9$ first. | Three metric components and five quartic components leave one extra unknown. Construct a [finite codimension-three cover](../../results/gromov-higher-order-pde/lean/higher_order_pde/higher_isometric/skip_result.lean#L272) of the exceptional jets for a suitable multiplier. Pointwise genericity alone leaves a gap. |

**Why regularity matters in 2.** [Long’s four-dimensional preprint, Theorem 1.1](https://arxiv.org/pdf/2611.10598#page=1) claims local Riemannian embedding into $\mathbb R^{10}$. If that result holds, choose a local coordinate $T$ with timelike differential and scale it so $g+dT\otimes dT$ is positive definite near the point. An embedding $F$ of that metric gives $(F,T)^*\eta=g$ in $\mathbb R^{10,1}$. This argument leaves open our specific need for one differential rule that works throughout a neighborhood of maps. The [Lean implication from a regular germ](../../results/gromov-local-embeddings/lean/gromov/local_decomp/pseudo_embed.lean#L322) concludes local existence. We would separately track regularity of the resulting embeddings.

## II. Mathematical physics

| # | Target | First decisive test |
| --- | --- | --- |
| 5 | **Extend the Einstein correction across a loss of rank.** For the adjoint state $W$, write $\partial_i W=M_iW+S_i$ and $FW=B$. | Append $(\partial_x F+FM_x)W=\partial_x B-FS_x$. At the central member of our [vacuum family](../constraints/vacuum.md), this restores rank 10 from 6. Verify the inhomogeneous formula in Lean, transpose it and extend the [nonlinear theorem](../../constraints/lean/gromov/physics/einstein/nonlinear.lean#L1556). [Tod](https://arxiv.org/pdf/1702.00324#page=3) discusses the underlying differentiation test for symmetries. |
| 6 | **Prove the sharp cost of a localized repair.** First work with the linearized vacuum constraints. | Test the [two-parameter estimate below](#the-first-quantitative-test). Then ask for a nonlinear smallness radius in the same scaled norms. A poor determinant bound might measure the choice of inverse more than the equation. |
| 7 | **Localize Yang–Mills data at the energy scale.** Start with a shrinking annulus in four spatial dimensions and a connection tending to a pure gauge after rescaling. | For $D_A^*e=\rho$, seek a scale-independent $L^2$ bound for $e$ in terms of $\dot H^{-1}$ data in a controlled gauge, after separating charge modes. Test the constant modes at $A=0$ and the small singular values near it. Compare [existing excision and extension](https://arxiv.org/abs/1709.08604) with the [local Lean correction](../../constraints/lean/gromov/physics/yang_mills/nonlinear.lean#L78). |
| 8 | **Prepare many gravitational wave packets and evolve them on a common time interval.** Start with two nearly parallel beams. | Measure the constraint error before and after repair. Require the added correction to carry vanishing first-derivative energy. Then prove spacetime estimates that survive decreasing angular separation. A fixed number of beams already has a [construction by Touati](https://arxiv.org/pdf/2402.17530#page=4). The lifespan as the number grows is a separate obstacle. |

At 8 the relevant background may itself oscillate. Step 6 concerns smooth coefficients in a fixed family. First put the correction in a collar with uniform coefficient bounds. If the error reaches into the oscillatory region, quantify the resulting losses before shrinking the wavelength. The constraints govern one time slice. Evolution requires wave estimates, gauge control and a lifespan independent of the approximation.

## III. Dynamics and theoretical physics

| # | Target | What would count as success |
| --- | --- | --- |
| 9 | **Reverse Burnett without a symmetry assumption.** Start with small, smooth, localized Einstein–massless-Vlasov data in $3+1$ dimensions on a regular time slab. | Construct exact vacuum metrics converging locally uniformly to the prescribed metric in a common gauge, with weakly convergent first derivatives and the prescribed limiting stress. Track the angular distribution as a stronger test. [Huneau and Luk](https://arxiv.org/abs/2506.21779) reach a continuum of directions under $U(1)$ symmetry. Their [forward theorem](https://arxiv.org/abs/2403.03470) has gauge and convergence assumptions. |
| 10 | **Does gravitational focusing survive the limit?** Extend 9 to a regime with a strictly trapped surface. | Construct corresponding surfaces in the vacuum sequence on which both future null expansions are negative. Along each affinely parametrized, hypersurface-orthogonal null congruence, test convergence of the integrated shear energy up to the cut, uniformly across generators. Weak convergence in the bulk alone gives no such trace control. Compare [Luk and Rodnianski](https://arxiv.org/abs/2009.08968) and [anisotropic vacuum trapping](https://arxiv.org/abs/1302.5951). |
| 11 | **Classify critical collapse of vacuum gravitational waves.** Start with two axisymmetric families passing from dispersion to trapping. | Match exterior data where the constraints allow it. Compare rescaled curvature invariants at the threshold. Establish a common limiting profile or give two inequivalent limits. [Recent simulations](https://arxiv.org/abs/2606.27431) give reason to test uniqueness. This requires nonlinear evolution and concentration estimates beyond 10. |
| 12 | **Resolve bubbling in energy-critical Yang–Mills without equivariance.** This is the independent route from 7. | Begin with two separated scales. Prove that the energy between the scales vanishes after extracting radiation and the two profiles. The longer goal is a decomposition along the full evolution into solitons and radiation, beyond the [scattering or bubbling dichotomy](https://annals.math.princeton.edu/2021/194-2/p01). |

**A physical prediction with limits.** In 9 the effective stress has the form $T_{\mu\nu}=\int p_\mu p_\nu\,d\mu_x(p)$ on the null cone. Its trace vanishes because $g^{\mu\nu}p_\mu p_\nu=0$. In an isotropic rest frame this gives $p=\rho/3$. It cannot supply a nonzero cosmological constant or the stress tensor of cold dust on its own. [Green and Wald](https://arxiv.org/abs/1011.4920) derive a related restriction in their averaging framework. This question uses Einstein’s equations as a hypothesis. Deriving gravity from the higher-dimensional model remains independent.

**Scope check.** We checked the [OpenAI manuscript catalogue](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/CONTENTS.md) and [Lean index](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/formalization.yaml). For instance, item 264 already claims a result about generic future inextendibility near a two-ended Kerr bridge. Item 11 concerns the threshold of dynamical collapse. The catalogue check does not establish worldwide novelty.

## The first quantitative test

**Proposed estimate, outside Lean.** Let $L_t=D\Phi_{(I,K_t)}$ be the [linearized Einstein constraint operator](../../constraints/lean/gromov/physics/einstein/defs.lean#L64) on the [vacuum family](../constraints/vacuum.md), with $t$ indexing the family of initial data. For $0<r\ll1$ and $-1\le t\le1$, let $C(t,r)$ be the worst, over smooth sources $f=(\rho,J)$ supported in $B_{r/2}(0)$ with unit $L^2$ norm, of the infimum of

$$
\|\nabla^2 h\|_{L^2(B_r)}+\|\nabla k\|_{L^2(B_r)}
$$

over symmetric $(h,k)\in H_0^2(B_r)\times H_0^1(B_r)$ satisfying $L_t(h,k)=f$. We extend both tensors by zero. Our target, with constants independent of both parameters, is

$$
\boxed{ C(t,r)\asymp \frac{1}{r^3(\lvert t\rvert+r)}. }
$$

It predicts a cost of order $r^{-3}$ at a fixed nonzero $t$ and $r^{-4}$ at $t=0$. Both backgrounds have no local Killing initial data near the origin. Shrinking the allowed support tests how accurately a symmetry can be imitated on that scale.

### Evidence for the lower bound

Use coordinates $X=(x,y,z)$ and put $u=2y-z$, $Q=x^2-y^2-z^2$. Test the adjoint with the lapse and shift

$$
N_t=xu+\tfrac12(z+3t)Q,\qquad
Y=\left(\tfrac y2-\tfrac{u^3}{12},\ \tfrac{x(u^2-1)}2-\tfrac32,\ -\tfrac{xu^2}4-3\right).
$$

For $(\alpha,\beta)=L_t^*(N_t,Y)$, the [exact Taylor calculation](../../constraints/experiments/constraint_cost.py) gives zero constant terms and zero linear term in $\beta$. The linear part of $\alpha$ and quadratic part of $\beta$ are

$$
tz\begin{pmatrix}-3t&1&0\\1&-3t&0\\0&0&0\end{pmatrix},
\qquad -\frac{3tQ}{2}\begin{pmatrix}5&0&0\\0&1&2\\0&2&4\end{pmatrix}.
$$

Smoothness on a fixed compact patch makes the remainders uniform. On $B_r$ the two sup norms are bounded respectively by $Cr(\lvert t\rvert+r)$ and $Cr^2(\lvert t\rvert+r)$. Choose $\rho=0$ and $J=r^{-3/2}\psi(X/r)Y(0)/\|Y(0)\|$, where $\psi$ is a fixed nonnegative smooth bump of unit $L^2$ norm supported inside $B_{1/2}$. The pairing with $Y$ is at least $cr^{3/2}$ for small $r$. Integration by parts and the scaled Poincaré inequalities give

$$
cr^{3/2}\le\left|\int_{B_r}(\alpha:h+\beta:k)\,dX\right|
\le C r^{9/2}(\lvert t\rvert+r)
\left(\|\nabla^2 h\|_2+\|\nabla k\|_2\right).
$$

This yields the proposed lower bound. Run `uv run python constraints/experiments/constraint_cost.py` and `uv run python constraints/experiments/vacuum_witness.py` from `spacelab/math`. The scripts check the identities in SymPy. The norm argument above is a mathematical derivation.

### How to attack the upper bound

1. **Separate ten smooth error modes.** Rescale $X=r\xi$, $h=r^2 H(\xi)$, $k=r P(\xi)$. On the unit ball the operator is the flat constraint operator plus an $O(r)$ perturbation from $H_0^2\times H_0^1$ to $L^2$. Use a supported flat solution operator $S_0$ up to a smooth finite-rank remainder $\Pi$, dual to the four affine lapses and six Euclidean Killing shifts. Check the function spaces in [Isett, Mao, Oh and Tao, Theorems 1.2 and 1.14](https://arxiv.org/pdf/2509.04617#page=5).
2. **Keep the expensive differentiation off the rough source.** If the rescaled operator satisfies $L_{t,r}S_0=I-\Pi+E$ with $\|E\|<1/2$, then $S_0(I+E)^{-1}$ leaves only $\Pi(I+E)^{-1}f$. This has a fixed smooth range. Apply the differential inverse to these modes. Check that the [first derivative of the adjoint source](../../constraints/lean/gromov/physics/einstein/inverse.lean#L654-L658) hits only $\beta$. After one commutation and one extra derivative, the expected orders in $(\alpha,\beta)$ are $(2,3)$. Including the two output norms gives four powers of $1/r$.
3. **Recover one power away from zero.** For $\lvert t\rvert\le r$ use the augmented matrix. For $\lvert t\rvert>r$ let $A_t(X)W=b$ denote the ten original rows selected in [the calculation](../constraints/vacuum.md), and $P_0W=(N,Y)$. Use
   $$
   P_0 W=P_0 A_t(0)^{-1}\left[b+(A_t(0)-A_t(X))W\right].
   $$
   The selected rows of the inverse grow at most as $1/\lvert t\rvert$. The difference of matrices gives a factor $r$ in rescaled smooth norms. Use the augmented formula for the remaining $W$. This suggests the desired $r^{-3}/\lvert t\rvert$ bound. Audit the transposed coefficients, uniform estimates and boundary spaces before treating this as a theorem.

The central question for the next stage is whether the same separation of rough data and smooth error modes survives nonlinear iteration. High-frequency families would require further bounds on the background coefficients.

## Connections between the embedding and constraint results

The following proposals predate the [spacetime germ](../../results/gromov-local-embeddings/lean/gromov/local_decomp/spacetime_germ.lean) and [all-points result](../../results/gromov-higher-order-pde/lean/higher_order_pde/higher_isometric/all_points.lean). They explain why the constructions were chosen.

**Our first embedding target should be the flat spacetime we already wrote down.** PR #4 now supplies the implication from a regular flat germ to arbitrary smooth local metric germs. The numerical example from the gravity project was trying to establish precisely the missing hypothesis. For PDEs we can often recover only the value of the adjoint field. We also [found a vacuum family](../constraints/vacuum.md) where adding one derivative restores rank across a failure of the original test. We checked the calculation symbolically outside Lean.

## Where the proofs connect

| PR | What carries over | What still needs work |
| --- | --- | --- |
| [#1 · Curved targets](https://github.com/adambetka2/gromov-conjectures/pull/1) | [Two separate exclusions](../../results/gromov-42-smooth-targets/lean/gromov/curved_nonlinear/ten_fifty_six_full.lean#L33) close $10\to56$. The [nonlinear argument](../../results/gromov-42-smooth-targets/lean/gromov/curved_nonlinear/cases_result.lean#L45) accepts any proof of `Case42`, so each new dimension gets openness and short lifting too. | The moving-component argument already applies at $12\to80$. The persistent-component proof uses special algebra at $10\to56$. |
| [#2 · Lifting and equal metrics](https://github.com/adambetka2/gromov-conjectures/pull/2) | Polarization turns an exact quadratic difference into a linear equation. [Split embeddings](../../results/gromov-lorentzian-lifting/lean/gromov/lorentz/algebraic.lean#L100) and [equal-metric pairs](../../results/gromov-78-equal-metrics/lean/gromov/equal_metrics/gromov78.lean#L2011) use this in different ways. | Pair approximation above $s=n(n+1)/2$ on tori and compact subsets of Euclidean space leaves simultaneous tuples on arbitrary sources. |
| [#3 · Geometric constraints](https://github.com/adambetka2/gromov-conjectures/pull/3) | We prolong an adjoint equation to a connection, then use curvature to recover the unknown. The same calculation appears for [scalar curvature](../../constraints/lean/gromov/physics/scalar_curvature/inverse.lean#L360) and [Einstein constraints](../../constraints/lean/gromov/physics/einstein/inverse.lean#L971). | A symmetry obstructs arbitrary corrections. The positive Gram test is sufficient. There is a gap between those statements. |
| [#4 · Embeddings and decomposition](https://github.com/adambetka2/gromov-conjectures/pull/4) | A regular flat germ, rescaling and local correction give [smooth local embeddings](../../results/gromov-local-embeddings/lean/gromov/local_decomp/local_embed.lean#L472). For Riemannian metrics the same input gives [global weighted decompositions](../../results/gromov-local-embeddings/lean/gromov/local_decomp/decomp75.lean#L417). | A generic immersion need not meet the prescribed flat fibre. The [conformal threshold](../../results/gromov-local-embeddings/lean/gromov/local_decomp/conf_open.lean#L2109) allows a scalar factor. Fixing that factor changes the problem. |
| [#5 · Higher-order PDEs](https://github.com/adambetka2/gromov-conjectures/pull/5) | [Rank variation](../../results/gromov-higher-order-pde/lean/higher_order_pde/engine/poly_pencil.lean#L32) tolerates missing rows, [multiplier powers](../../results/gromov-higher-order-pde/lean/higher_order_pde/engine/higher_multiplier.lean#L117) reach second derivatives, and [localized correction](../../results/gromov-higher-order-pde/lean/higher_order_pde/engine/generalized_nash.lean#L620) handles arbitrary finite order under explicit assumptions. | The generic class can depend on the chosen point. A [uniform cover of failures](../../results/gromov-higher-order-pde/lean/higher_order_pde/higher_isometric/skip_result.lean#L272) would let one class work everywhere. |

## The part we can abstract

Let $L=D\Phi_X$, and at one point let $A_X:E\to W$ take a finite jet of a dual field to the differentiated equations for $L^*$. Write $e$ for evaluation of the undifferentiated field. Our obstruction at that order is

$$
\mathcal O_X=e(\ker A_X).
$$

If it vanishes, the equation $BA_X=e$ is solvable by linear algebra. To transpose this to $LR=I$, we need coefficients that vary smoothly on an open set of jets and a common derivative order. A successful test at one point alone gives neither.

**What changed in #5.** At maximal rank, if $A_X z=0$, then $(D A_X[V])z$ lies in $\operatorname{im}A_X$ for every variation $V$. For a linear family, it therefore suffices that, whenever $e(z)\ne0$,

$$
\dim\operatorname{im}(V\mapsto A_V z)>\dim E.
$$

This can still work when compatibility conditions remove some rows. The [smooth-family version](../../results/gromov-higher-order-pde/lean/higher_order_pde/engine/poly_pencil.lean#L161) uses tangent variations. For a new operator we should first count how many rows remain **after** imposing its identities.

**What changed in #3.** In a finite system $\nabla W=S(L^*u)$, commute derivatives to obtain $C_i W=B_i(L^*u)$. If $G=\sum_i C_i^\top C_i$ is invertible, then $W=G^{-1}\sum_i C_i^\top B_i(L^*u)$. The [Yang–Mills test](../../constraints/lean/gromov/physics/yang_mills/defs.lean#L244) includes derivatives of curvature. This suggests adding rows in stages and asking which components of $W$ can remain invisible while still recovering $u$. Recovering the whole prolonged vector can be more than we need.

The two nonlinear libraries also overlap. [Physics](../../constraints/lean/gromov/physics/core/nash_moser.lean) handles smooth functions of jets with linear restrictions on the state. [Higher-order PDEs](../../results/gromov-higher-order-pde/lean/higher_order_pde/engine/generalized_nash.lean#L32) allows a restricted target and takes analytic estimates as inputs. A useful common theorem would keep both restrictions and derive the estimates once for smooth jet functions. Test that interface against one existing theorem from each library before changing either proof.

## What we would attack, in order

### 1. A four-dimensional spacetime inside eleven dimensions

Our exact target is [`RegularPseudoFlatGerm 3 1 10 1`](../../results/gromov-local-embeddings/lean/gromov/local_decomp/statement.lean#L127). The [conditional theorem](../../results/gromov-local-embeddings/lean/gromov/local_decomp/pseudo_embed.lean#L322) would then give a smooth local isometric embedding of every smooth Lorentzian four-metric germ into $\mathbb R^{10,1}$.

The original construction (archived `output/projected-gravity/quotient/Proof.md`) starts with Minkowski space and appends one spatial coordinate seven times. For a null covector $\ell$ and $z=\ell(X)$ the replacement is

$$
X\longmapsto\left(X-\frac{z^3}{6}\ell^\sharp,\frac{z^2}{2}\right).
$$

The first block loses $z^2\,dz^2$ in its metric and the last coordinate restores it. We can permute the original time-first convention to Lean's time-last convention.

We reran both archived calculations. Python (`output/projected-gravity/quotient/jets.py`) modulo 1009 gives reduced rank 5364 of 5460 at order 12. C++ (`output/projected-gravity/quotient/audit.cpp`) modulo 10007 gives nullity 96 in the unreduced system. Both first see a surviving coefficient at degree 11. At order 11 an invisible value still survives in the first calculation.

**Decisive test.** Certify the rank lower bound, check the matching upper bound (archived `output/projected-gravity/quotient/Proof.md`) on the required open jet domain and turn the recovered rows into a [smooth inverse rule](../../results/de-leo-smooth-openness/lean/gromov/machine.lean#L25). We need that rule for nearby maps, including those outside the flat family. The modular results alone do not prove the real neighborhood statement.

Keep three conclusions distinct. [PR #2](../../results/gromov-lorentzian-lifting/lean/gromov/lorentz/statement.lean#L318) lifts short supported changes starting at a regular immersion. Its [global construction](../../results/gromov-lorentzian-lifting/lean/gromov/lorentz/statement.lean#L209) uses 22 dimensions of split signature and assumes a proper starting embedding. The proposed 11-dimensional existence theorem is local. None chooses a gravitational action.

### 2. Two tests of the curved-target proof

The first open pair here is $11\to67$. We should try $12\to80$ first. For $r=q-s$ the [moving-component exclusion](../../results/gromov-42-smooth-targets/lean/gromov/curved_nonlinear/moving_ten_fifty_six.lean#L116) requires $n\ge10$ and $n\le2r+8$ with $r>0$.

| Pair | $r$ | Test | Work left |
| --- | ---: | --- | --- |
| $10\to56$ | 1 | $10\le10$ | [Persistent obstruction excluded too](../../results/gromov-42-smooth-targets/lean/gromov/curved_nonlinear/persist_10_56.lean#L1612). |
| $11\to67$ | 1 | $11>10$ | Both branches need attention. |
| $12\to80$ | 2 | $12\le12$ | Only persistence can still obstruct inversion. |

We checked this last implication in Lean. Compare the dimensions of the surviving symbol kernels at $12\to80$ with the [explicit skew-matrix certificates](../../results/gromov-42-smooth-targets/lean/gromov/curved_nonlinear/branch_pcert.lean) before attempting to reuse them. A different residual rank means the same minors may no longer suffice.

### 3. A regular flat three-dimensional germ in seven dimensions

The [surface argument](../../results/gromov-local-embeddings/lean/gromov/local_decomp/flat_germ_two.lean) finds a nonvanishing multiplier on a flat Hopf surface. In dimension three we should search for a flat local example with varying normal directions. The [Clifford cylinder obstruction](../../results/gromov-local-embeddings/lean/gromov/local_decomp/torus_obstruct.lean#L467) rules out an attractive periodic family. Start without periodicity. A regular germ would give local embeddings in seven dimensions and four weighted pullbacks globally. The torus problem would still require a periodic construction.

### 4. Move from one point to every point in a higher-order PDE

At $n=2$ the [second-order operator](../../results/gromov-higher-order-pde/lean/higher_order_pde/defs/higher_isometric.lean#L48) has three metric slots and five symmetric quartic slots. At $q=9$ we have [local openness near a prescribed point](../../results/gromov-higher-order-pde/lean/higher_order_pde/higher_isometric/openness.lean#L523). The next target is three independent failure conditions on actual map jets. That would put the failure set above source dimension two. The [second-order multiplier identity](../../results/gromov-higher-order-pde/lean/higher_order_pde/higher_isometric/skip_result.lean#L199) is already available.

For [Monge–Ampère](../../results/gromov-higher-order-pde/lean/higher_order_pde/monge_ampere/openness.lean#L518), the unknown in the existing correction is a strain potential $e$, and the curvature change is $-C_2 e$. Ask for a support-controlled construction of $e$ from prescribed curvature data with the requisite moment and differential conditions. That separates compatibility from the nonlinear step.

### 5. Extend the Einstein inverse across a loss of rank

The [Einstein theorem](../../constraints/lean/gromov/physics/einstein/nonlinear.lean#L1556) requires a positive curvature Gram determinant throughout a compact patch. The [explicit example](../../constraints/lean/gromov/physics/einstein/inverse.lean#L2349) has $g=I$, $K(0)=\operatorname{diag}(1,2,4)$, so its [Hamiltonian constraint](../../constraints/lean/gromov/physics/einstein/defs.lean#L26) equals $49-21=28$ at the origin. It proves that the determinant can be positive on unrestricted data.

The [vacuum calculation](../constraints/vacuum.md) gives a family of actual solutions with positive determinant near the origin for $t\ne0$. At $t=0$ the curvature stack has rank six. Adding the derivative in one spatial direction gives a nonzero ten-row minor even there. The next step is to extend the inhomogeneous recovery formula by one derivative and check its analytic cost. The [Yang–Mills argument](../../constraints/lean/gromov/physics/yang_mills/defs.lean#L244) suggests how to organize the additional rows.

For stability, the [lower bound](../../constraints/lean/gromov/physics/einstein/blowup.lean#L659) needs a nonzero pairing with a limiting symmetry. The [upper bound](../../constraints/lean/gromov/physics/einstein/blowup.lean#L1581) involves an inverse cube of a determinant. To compare rates we need the same norm, the same source and a family relating distance to symmetry to the smallest singular value.
