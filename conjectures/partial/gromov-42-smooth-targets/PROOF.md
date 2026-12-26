# Local openness and lifting for curved targets

[Gromov, item 42, pp. 41–42](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=42) asks whether, for $q>s_n=n(n+1)/2$ and any metric $h$ on the target $N^q$, the operator $X\mapsto X^*h$ is infinitesimally invertible on a generic set of maps $M^n\to N^q$, and what follows for the nonlinear operator.

Throughout, $M$ and $N$ are nonempty smooth Hausdorff second-countable manifolds of dimensions $n\ge1$ and $q>s_n$, and $h$ is a smooth nondegenerate symmetric tensor on $N$ of any signature. Write $\mathrm{Case}(n,q)$ for the statement proved in the [curved targets result](../gromov-42-curved-targets/): for all such $M$, $N$, $h$ there is a set $U$ of smooth maps $M\to N$, open and dense in the strong Whitney topology, and a differential operator of finite order, smooth in a jet of $X$ and linear in a jet of $g$, which inverts the linearization of $X\mapsto X^*h$ at every $X\in U$.

**Theorem 1 (openness and lifting).** If $\mathrm{Case}(n,q)$ holds, then for all $M$, $N$, $h$ as above there is such a set $U$ on which, in addition:

1. the map $X\mapsto X^*h$ is locally open: for $X\in U$ and every neighborhood $V$ of $X$ there is a neighborhood $W$ of $X^*h$ such that every smooth symmetric tensor $g\in W$ equals $Y^*h$ for some $Y\in U\cap V$;
2. short parametric homotopies lift: for a compact Hausdorff parameter space $P$, a family $X_p\in U$ solving $X_p^*h=g$, and a homotopy $H_{t,p}$ solving the equation on an open $V\supset K$ with $K$ compact and $H_{0,p}=X_p$ on $V$, there are $\varepsilon>0$, an open $W$ with $K\subset W\subset V$, a compact $D\subset V$ and a family $Y_{t,p}\in U$ solving $Y_{t,p}^*h=g$ on all of $M$ with $Y_{0,p}=X_p$, $Y_{t,p}=X_p$ outside $D$, and $Y_{t,p}=H_{t,p}$ on $W$ for $t\le\varepsilon$. A constant homotopy lifts to the constant family.

**Theorem 2 (dimension pairs).** Put $r=q-s_n$. For every $r>0$ and $0<n<3(r+3)$ the linear and nonlinear conclusions hold. This includes $(11,67)$ at the first positive excess. (`case42_nullity_two`, `nonlinear_case42_nullity_two`)

**Theorem 3 (what remains).** Gromov's statement holds for all $n\ge1$, $q>s_n$ if and only if $\mathrm{Case}(n,q)$ holds for every $r>0$ and $3(r+3)\le n$. The first such pair is $(12,79)$. (`conjecture42_iff_higher_nullity`)

**Theorem 4 (compact analytic targets).** If $N$ is compact and every point of $N$ has a chart in which $h$ is real analytic at that point, the conclusion of Theorem 1 holds for every $n\ge1$ and $q>s_n$.

## Proof

### Theorem 1

**Step 1. Quadratic remainder.** For a smooth target metric $h$ of any signature,
```math
\|\Phi_h(X+Y)-\Phi_h(X)-d\Phi_h(X)Y\|_{C^k}\le C\,\|Y\|_{C^{k+1}}^2
```
on compact sets, with $C$ depending on bounds for $h$ and $X$. (`curvedRemainder_bound`, `curved_step_bound`)

**Step 2. A localized Nash–Moser solver.** In a chart, let the linearization have a right inverse of order $k$ on an open set of jets. For compact $K\subset\mathop{\mathrm{int}}L$ and $X$ close to a regular $Y$ in $C^{\ell}$ with $\ell=\mathrm{sharpLoss}(k,m)$, every smooth symmetric correction supported in $K$ and small enough is realized by a smooth $u$ supported near $K$ and small in $C^m$. (`sharp_compact_inversion`, `curved_localized`, `flat_localized_sharp`) The loss is smaller than that of the flat solver and satisfies
```math
3\,\mathrm{sharpLoss}(k,m)\le\max(7m+24k+105,\ 72k+239).
```
(`sharpLoss_lt_nashLoss`, `sharpLoss_asymptotic`, `sharpLoss_le_linear`) When the inverse has denominators $b$, the operator norm, the cost of one correction and the admissible radius are bounded by explicit polynomials in $1/|b|$. (`recipe_opNorm_bound`, `linearized_correction_cost`, `safe_jet_radius`, `quantitative_curved_inversion`, `quantitative_plan_inversion`)

**Step 3. Local openness on the manifold.** Correct the metric chart by chart over a locally finite cover, in finitely many rounds of disjoint patches, keeping each new map inside the prescribed Whitney neighborhood. (`curved_one_patch`, `curved_rounds`, `curved_locally_open`)

**Step 4. Parametric lifting.** The same solver, run with parameters over boxes of a cover of $M$, repairs a homotopy one box at a time while keeping it fixed outside a compact set. (`curved_local_inverse`, `curved_single_box_repair`, `curved_box_step`, `curved_carried_all`, `curved_lifts_localClass`, `curved_lifts_compact`)

**Step 5. Conclusion.** Enlarging $U$ keeps it generic and invertible and gives both properties. $\qquad\blacksquare$ (`curved_open_and_lifts_of_generic_inverts`, `case42_nonlinear`, `case42_nonlinear_compact`)

### Theorem 2

The curved targets result reduces a failure of $\mathrm{Case}(n,q)$ to a moving or persistent obstruction in the graded jet ring. The earlier cases give the starting range. (`curved_nonlinear_n_le_9`, `curved_nonlinear_reorder`, `curved_nonlinear_free`)

**Step 6. Moving components at $(10,56)$.** Prescribing four jet entries shows that a moving component is planar. (`prescribe4`, `ten_fifty_six_moving_planar`) Varying ratios are excluded by a universal fourth-order identity. (`no_moving_ten_fifty_six`) Stationary ratios are put in one of finitely many normal forms under $GL_3$, and each normal form is excluded by a finite certificate evaluated by the Lean kernel. (`hidden_B1b_zero`, `hidden_B2b_zero`, `hidden_Brk2_zero`, `hidden_B4c_R3_zero`, `no_stationary_ten_fifty_six`) So a failure at $(10,56)$ is persistent. (`no_displacement_ten_fifty_six`, `ten_fifty_six_persistent_only`)

**Step 7. Persistent components at $(10,56)$.** The symbol pairs are classified up to equivalence, and in each class a residual point has kernel of dimension at most three, which contradicts persistence. (`symbolPair_classification`, `branchP_no_dimKerGe4`, `no_residualPoint4`, `no_persistent_ten_fifty_six`) (`ten_fifty_six`)

**Step 8. The loss-four region.** For $n<3(r+3)$ the cost count forces the symbol kernel to have nullity at most two, and in the region $n\le2r+8$ exactly two. The arguments of Steps 6 and 7 do not use $r=1$ and apply on the whole region. (`cost_forces_nullity_le_two`, `loss4_nullity_eq_two`, `loss4_persistent_only`, `no_persistent_loss4`, `case42_loss4`, `case42_12_80`)

**Step 9. The reordered region.** Using the budget $n-1$ for a persistent component extends the third-order exclusion from $n\le4r+3$ to $n\le4r+4$. (`can_move_budget`, `no_persistent_reorder_4r4`) Moving components there are excluded by a quotient of dimension at most two and a kernel of dimension at most four, with a further kernel certificate when $n\le2r+10$. (`algIndep_of_first_steer`, `hidden4_B1b_Cs5_zero`, `case42_4r4_loss6`, `case42_16_139`, `no_displacement_4r4`, `case42_4r4`, `case42_19_194`, `case42_20_214`)

**Step 10. Reduction to $(11,67)$.** Combining the persistent and moving exclusions on $10\le n$, $r\ge2$, $n<3(r+3)$ with the earlier ranges leaves just $(11,67)$ in Theorem 2. (`no_persistent_nullity_two_r2`, `no_displacement_nullity_two_r2`, `case42_nullity_two_except_11_67`)

**Step 11. The pair $(11,67)$.** Here the loss-five moving argument leaves only a persistent component. Its residual module is generated by two elements with three rows of relations. The minor Hamiltonians force the six entries of these rows to vanish at each minimal prime under the residual point. At such a prime the two discriminants of every two-row matrix vanish together, by the [determinant and weight argument](docs/determinant_flow.md). This forces a scalar matrix identity, which descends to the residual point. There the fifteen independent positions of the bracket matrix admit at least eleven independent variations, whereas the identity allows at most ten. This excludes the persistent component and proves both conclusions. $\qquad\blacksquare$ (`no_residual5`, `no_persistent_loss5`, `case42_11_67`, `nonlinear_case42_11_67`)

### Theorem 3

**Step 12. Reduction.** Split at $n=3(r+3)$ and use Theorem 2 below this threshold. $\qquad\blacksquare$ (`conjecture42_iff_higher_nullity`)

### Theorem 4

**Step 13.** For compact analytic targets the curved targets result gives a generic invertible set for every $q>s_n$, and Steps 1 to 5 apply. $\qquad\blacksquare$ (`analytic_target`)

## Further results

For $q\ge s_n+n$ there is a universal syzygy that survives flattening, so no persistent component exists. At $2\to4$, the first case with $q=s_n+1$, a surviving syzygy is checked explicitly. The homogeneous cubic flat adjoint is injective for all $n$. (`symbolAt_zeroPrime_of_ge_slots_add_n`, `no_persistent_of_ge_slots_add_n`, `symbolAt_zeroPrime_two_four`, `no_persistent_two_four`, `cubic_flat_adjoint_injective`)

Theorem 1 also holds for targets $\mathbb R^q$ whose metric coefficients lie in a finitely generated differential algebra, such as periodic metrics, in every $q>s_n$. (`curved_nonlinear_finiteAlgebra`, `curved_nonlinear_finiteMetric`, `curved_nonlinear_periodic`)

## Lean

| File | Content |
|---|---|
| [CurvedNonlinear.lean](lean/Gromov/CurvedNonlinear.lean) | Library root |
| [Statement.lean](lean/Gromov/CurvedNonlinear/Statement.lean) | Local openness, lifting, remainder and loss |
| [StatementAudit.lean](lean/Gromov/CurvedNonlinear/StatementAudit.lean) | Checks of the definitions against Mathlib |
| [Taylor.lean](lean/Gromov/CurvedNonlinear/Taylor.lean) | Quadratic remainder for curved targets |
| [SharpClock.lean](lean/Gromov/CurvedNonlinear/SharpClock.lean) | Frequency schedule for the solver |
| [CurvedMachine.lean](lean/Gromov/CurvedNonlinear/CurvedMachine.lean) | Localized Nash–Moser solver |
| [Quantitative.lean](lean/Gromov/CurvedNonlinear/Quantitative.lean) | Loss bounds and pole control |
| [CurvedOpen.lean](lean/Gromov/CurvedNonlinear/CurvedOpen.lean) | Local openness on manifolds |
| [CurvedLifting.lean](lean/Gromov/CurvedNonlinear/CurvedLifting.lean) | Parametric lifting |
| [CasesResult.lean](lean/Gromov/CurvedNonlinear/CasesResult.lean) | Theorem 1 and the earlier ranges |
| [Analytic.lean](lean/Gromov/CurvedNonlinear/Analytic.lean) | Compact analytic targets |
| [SyzygyFlat.lean](lean/Gromov/CurvedNonlinear/SyzygyFlat.lean) | Syzygies surviving flattening |
| [TenFiftySix.lean](lean/Gromov/CurvedNonlinear/TenFiftySix.lean) | Prescribing four entries at $(10,56)$ |
| [SymbolPairEquiv.lean](lean/Gromov/CurvedNonlinear/SymbolPairEquiv.lean) | Equivalence of symbol pairs |
| [SymbolPairClass.lean](lean/Gromov/CurvedNonlinear/SymbolPairClass.lean) | Classification of symbol pairs |
| [BranchPcert.lean](lean/Gromov/CurvedNonlinear/BranchPcert.lean) | Kernel bound on one branch |
| [Persist1056.lean](lean/Gromov/CurvedNonlinear/Persist1056.lean) | No persistent component at $(10,56)$ |
| [MovingM1.lean](lean/Gromov/CurvedNonlinear/MovingM1.lean) | No varying ratio at $(10,56)$ |
| [MovingM2Cert.lean](lean/Gromov/CurvedNonlinear/MovingM2Cert.lean) | Normal form certificates |
| [MovingM2R3.lean](lean/Gromov/CurvedNonlinear/MovingM2R3.lean) | $GL_3$-covariant certificate |
| [MovingM2.lean](lean/Gromov/CurvedNonlinear/MovingM2.lean) | No stationary ratio at $(10,56)$ |
| [MovingCase1056.lean](lean/Gromov/CurvedNonlinear/MovingCase1056.lean) | Failures at loss four are persistent |
| [Case1056.lean](lean/Gromov/CurvedNonlinear/Case1056.lean) | The case $(10,56)$ |
| [Next42.lean](lean/Gromov/CurvedNonlinear/Next42.lean) | Reduction after the loss-four and reordered regions |
| [Next42/Statement.lean](lean/Gromov/CurvedNonlinear/Next42/Statement.lean) | Regions and remaining condition |
| [Next42/StatementAudit.lean](lean/Gromov/CurvedNonlinear/Next42/StatementAudit.lean) | Checks of the region definitions |
| [Next42/Loss4Boundary.lean](lean/Gromov/CurvedNonlinear/Next42/Loss4Boundary.lean) | Loss-four region and $(12,80)$ |
| [Next42/ReorderPersistent.lean](lean/Gromov/CurvedNonlinear/Next42/ReorderPersistent.lean) | Persistent exclusion for $n\le4r+4$ |
| [Next42/Hidden4Cert.lean](lean/Gromov/CurvedNonlinear/Next42/Hidden4Cert.lean) | Kernel certificate for the loss-six subregion |
| [Next42/Case16139.lean](lean/Gromov/CurvedNonlinear/Next42/Case16139.lean) | Loss-six subregion and $(16,139)$ |
| [Next42/Audit.lean](lean/Gromov/CurvedNonlinear/Next42/Audit.lean) | Axiom reports for the regions |
| [Eleven.lean](lean/Gromov/CurvedNonlinear/Eleven.lean) | Reduction of $(11,67)$ to the flat multiplier lift |
| [Eleven/Statement.lean](lean/Gromov/CurvedNonlinear/Eleven/Statement.lean) | Loss-five region |
| [Eleven/StatementAudit.lean](lean/Gromov/CurvedNonlinear/Eleven/StatementAudit.lean) | Checks of the loss-five definitions |
| [Eleven/Prescribe5.lean](lean/Gromov/CurvedNonlinear/Eleven/Prescribe5.lean) | Prescribing five entries |
| [Eleven/MovingM1.lean](lean/Gromov/CurvedNonlinear/Eleven/MovingM1.lean) | No varying ratio at loss five |
| [Eleven/Hidden21L.lean](lean/Gromov/CurvedNonlinear/Eleven/Hidden21L.lean) | Certificates for one normal form |
| [Eleven/MovingM2Cert.lean](lean/Gromov/CurvedNonlinear/Eleven/MovingM2Cert.lean) | Normal form certificates at loss five |
| [Eleven/MovingM2.lean](lean/Gromov/CurvedNonlinear/Eleven/MovingM2.lean) | Failures at loss five are persistent |
| [Eleven/PersistBlock.lean](lean/Gromov/CurvedNonlinear/Eleven/PersistBlock.lean) | Residual blocks at loss five |
| [Eleven/Audit.lean](lean/Gromov/CurvedNonlinear/Eleven/Audit.lean) | Axiom reports for $(11,67)$ |
| [Remaining/Reorder4r4.lean](lean/Gromov/CurvedNonlinear/Remaining/Reorder4r4.lean) | Reordered region, $(19,194)$ and $(20,214)$ |
| [Remaining/NullityTwoR2.lean](lean/Gromov/CurvedNonlinear/Remaining/NullityTwoR2.lean) | All pairs with $n<3(r+3)$ except $(11,67)$ |
| [Remaining/Loss5Saving.lean](lean/Gromov/CurvedNonlinear/Remaining/Loss5Saving.lean) | Rigidity at loss five |
| [Remaining/NoetherianGabber.lean](lean/Gromov/CurvedNonlinear/Remaining/NoetherianGabber.lean) | Noetherian Gabber theorem |
| [Remaining/ElevenAmbient.lean](lean/Gromov/CurvedNonlinear/Remaining/ElevenAmbient.lean) | $I(11,67)\ne0$ and the reduction to residual points |
| [Remaining/SquareBracket.lean](lean/Gromov/CurvedNonlinear/Remaining/SquareBracket.lean) | A square-zero criterion for the bracket |
| [Remaining/NilpotentSymbol.lean](lean/Gromov/CurvedNonlinear/Remaining/NilpotentSymbol.lean) | Nilpotence at residual points |
| [Remaining/IntegralWeights.lean](lean/Gromov/CurvedNonlinear/Remaining/IntegralWeights.lean) | Integral generalized weights |
| [Remaining/WeightFiltration.lean](lean/Gromov/CurvedNonlinear/Remaining/WeightFiltration.lean) | Weights along powers of an ideal |
| [Remaining/ExtremeWeights.lean](lean/Gromov/CurvedNonlinear/Remaining/ExtremeWeights.lean) | Action at the largest and smallest weights |
| [Remaining/DeterminantForm.lean](lean/Gromov/CurvedNonlinear/Remaining/DeterminantForm.lean) | Hamiltonian of a normalized determinant |
| [Remaining/OrderedDeterminant.lean](lean/Gromov/CurvedNonlinear/Remaining/OrderedDeterminant.lean) | Ordering products and computing scalar corrections |
| [Remaining/LiftedAction.lean](lean/Gromov/CurvedNonlinear/Remaining/LiftedAction.lean) | The induced operator on the undeformed module |
| [Remaining/DeterminantExclusion.lean](lean/Gromov/CurvedNonlinear/Remaining/DeterminantExclusion.lean) | Exclusion of a normalized two-row matrix |
| [Remaining/GramFreedom.lean](lean/Gromov/CurvedNonlinear/Remaining/GramFreedom.lean) | Scalar matrix identities and derivations |
| [Remaining/BracketFreedom.lean](lean/Gromov/CurvedNonlinear/Remaining/BracketFreedom.lean) | At least eleven variations of the bracket data |
| [Remaining/FreePair.lean](lean/Gromov/CurvedNonlinear/Remaining/FreePair.lean) | A free right basis of size two |
| [Remaining/FreeDeformation.lean](lean/Gromov/CurvedNonlinear/Remaining/FreeDeformation.lean) | Extension of deformed modules |
| [Remaining/QuadraticExtension.lean](lean/Gromov/CurvedNonlinear/Remaining/QuadraticExtension.lean) | Adjoining a square root in the residue field |
| [Remaining/BinaryForms.lean](lean/Gromov/CurvedNonlinear/Remaining/BinaryForms.lean) | Changes of coordinates for binary forms |
| [Remaining/MinorTransform.lean](lean/Gromov/CurvedNonlinear/Remaining/MinorTransform.lean) | Common vanishing of the discriminants |
| [Remaining/CommonQuadrics.lean](lean/Gromov/CurvedNonlinear/Remaining/CommonQuadrics.lean) | Proportionality of quadratic forms |
| [Remaining/PlaneForms.lean](lean/Gromov/CurvedNonlinear/Remaining/PlaneForms.lean) | Discriminants on row planes |
| [Remaining/SymbolRows.lean](lean/Gromov/CurvedNonlinear/Remaining/SymbolRows.lean) | Scalar identity for three rows |
| [Remaining/PrimeSymbol.lean](lean/Gromov/CurvedNonlinear/Remaining/PrimeSymbol.lean) | Localization at a minimal prime |
| [Remaining/ResidualExclusion.lean](lean/Gromov/CurvedNonlinear/Remaining/ResidualExclusion.lean) | Contradiction at a residual point |
| [Remaining/NullityTwo.lean](lean/Gromov/CurvedNonlinear/Remaining/NullityTwo.lean) | The pair $(11,67)$ and Theorems 2 and 3 |
| [Remaining/Audit.lean](lean/Gromov/CurvedNonlinear/Remaining/Audit.lean) | Axiom reports for the final reduction |
| [Audit.lean](lean/Gromov/CurvedNonlinear/Audit.lean) | Axiom reports for Theorem 1 and $(10,56)$ |
