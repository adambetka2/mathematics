# Estimates for blocks of twelve links

This folder proves no mass gap and no statement about the Wilson measure. It proves three separate facts: how the unit 3-cubes of a periodic lattice cover its links, a bound on an explicit function of $\beta$, and a Poincaré inequality for an abstract system of blocks. The proved gap for four-dimensional $SU(2)$ lattice gauge theory is $\beta\le0.34$, in the [cube gap](../cube-gap/).

**Result.**

1. Cover. On the torus $(\mathbb Z/L)^3\times\mathbb Z/T$ with $L,T\ge2$, every unit 3-cube has exactly $12$ links, every link lies in exactly $12$ unit 3-cubes, and every spatial link lies in exactly $4$ unit 3-cubes orthogonal to the time direction.
2. Influence bound. An explicit function $\mathrm{load}(\beta,d)$, built from moment bounds of the $SU(2)$ one-link measure and a sum over the $729$ face states of a cube, satisfies

   $`\displaystyle 0\le\mathrm{load}(\beta,12)\le0.985\quad(0<\beta\le59/200),\qquad 0\le\mathrm{load}(\beta,8)\le0.999\quad(0<\beta\le37/100).`$
3. Block Poincaré inequality. For any overlapping system of blocks with symmetric idempotent block conditional expectations fixing the vacuum, block Poincaré constant $\rho_B$, and influence coefficients with $`\sum_dC(e,d)\,v_d\le\gamma\,v_e`$ for some positive weights $v$ and $\gamma<1$,

   $`\displaystyle \mathrm{Var}(x)\le\frac1{\rho_B(1-\gamma)}\sum_e|\nabla_ex|^2 .`$

**Not proved.** That $\mathrm{load}$ bounds the influence between cubes under the Wilson measure, or that the Wilson measure gives a system as in item 3. Without this the numbers $59/200$ and $37/100$ say nothing about a gap.

## Proof

**Step 1. One-link moments.** For the one-link $SU(2)$ measure in an external field of strength $\kappa$, the anisotropy $M_2(\kappa)=1-4c_\perp(\kappa)$ satisfies
```math
0\lt M_2(\kappa)\le1-\frac4{2+\sqrt{4+\kappa^2}}\le\frac{\kappa^2}{16},
```
and the mean of $\cos\theta$ is bounded by $\kappa/(1+\sqrt{9+\kappa^2})$. Both bounds are monotone in $\kappa$. (`su2Aniso2_bounds`, `su2MeanCosUB_mono`, `su2Aniso2UB_mono`)

**Step 2. The cube.** A unit 3-cube has $12$ edges and $6$ faces, each edge on two faces (`cube3D_incidence_facts`). Each face carries one of three states, giving $729$ states. In every state each face has at most $4$ isolated edges, and a fixed greedy order pairs at most $3$ faces (`stateIsoCount_le_four`, `stateMatch_le_three`). Each state contributes a product of face factors and a factor $\big(\tfrac14+\tfrac34M_2(4\beta)\big)$ per matched pair; the states split into background and remainder sums. (`cubeStateVal`, `cubeBgErr`, `cubeU0Rem`)

**Step 3. The load.** From these sums, $\mathrm{load}(\beta,d)$ combines a direct term $`d\,\beta\,w`$ with an indirect term from the derivatives of the background and remainder, where $d$ is the number of external links seen by a link of the cube. (`cubeBlockLoad`)

**Step 4. Integer certificates.** Scaled integer upper bounds for all face factors, with scale $10^4$, are valid on the whole interval of $\beta$ by monotonicity of each coefficient (`cubeA1_mono`, `cubeQ2_mono`, `cubeR4_mono`, `cubeQ34_mono`). The four sums over the $729$ states of these integer bounds are evaluated by the Lean kernel (`isoCert_nat_sums`, `tempCert_nat_sums`) and dominate the real sums (`cube_real_sums_le_nat`). This gives item 2. (`cubeBlockLoad_lt_one_isotropic`, `cubeBlockLoad_lt_one_temporal`)

**Step 5. Block Poincaré inequality.** Let $P$ be the average of the block conditional expectations. It is symmetric and fixes the vacuum. The influence hypothesis makes each application of $P$ contract the weighted Lipschitz seminorm by $1-\frac{m}{|\iota|}(1-\gamma)$, where $m$ is the cover multiplicity and $|\iota|$ the number of blocks. Summing the block Poincaré inequalities along the iterates of $P$ gives item 3. (`norm_op_pow_two_le`, `op_weighted_lip_le`, `block_glauber_w1_poincare_uniform`)

**Step 6. Cover.** The links of the cube at $x$ orthogonal to $\nu$ are the four parallel translates of each of the three other directions. Counting gives item 1. $\qquad\blacksquare$ (`cubeLinks4Explicit_card`, `cubeLinks4Explicit_cover_mult_12`, `cubeLinks4Explicit_spatial_mult_4`)

## Check

[verify.py](experiments/verify.py) recomputes the integer certificate sums exactly and evaluates the loads in floating point at $\beta=59/200$ and $\beta=37/100$, where it finds about $0.962$ and $0.941$. Its formulas for the one-link coefficients $c_0,c_1$ and for the mean-cosine bound differ from the Lean definitions; the Lean certificate is the reference.

## Lean

| File | Content |
|---|---|
| [CubeDobrushin.lean](lean/CubeDobrushin.lean) | Moment bounds, the cube states and load, integer certificates, the block Poincaré theorem and the cube cover |
