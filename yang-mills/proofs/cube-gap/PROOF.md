# Transfer matrix gap for SU(2) lattice gauge theory up to β = 0.34

The question is whether four-dimensional lattice Yang–Mills theory with gauge group SU(2) and the Wilson action has a spectral gap uniform in the volume. This folder treats the strong coupling range $0\le\beta\le17/50$, extending the range $\beta\le31/100$ of the [strong coupling gap](../strong-coupling-gap/).

Let $\Lambda_n=(\mathbb Z/n)^3$ be the spatial torus and $T_\beta$ the transfer operator of the Wilson action $\beta\sum_p\tfrac12\mathop{\mathrm{tr}}U_p$ on gauge invariant functions in $L^2(SU(2)^{\text{links of }\Lambda_n})$, with temporal links integrated out. $T_\beta$ is self-adjoint and positive, with top eigenvalue $\lambda_0>0$ and a unit vacuum $\Omega$.

**Theorem.** Let $0\le\beta\le17/50$ and $a>0$. There are $n_0\ge3$ and $m>0$ such that for every $n\ge n_0$
```math
\big\|T_\beta/\lambda_0\ \text{restricted to}\ \Omega^\perp\big\|\le e^{-am}.
```
The same bound holds on each of the seven nontrivial $\mathbb Z_2^3$ electric flux sectors. Here $m=\log(125/98)/(t_0a)$ for an integer $t_0$ depending on $\beta$, so the gap in lattice units is $\log(125/98)/t_0$.

## Proof

**Step 1. Gap from a thermal defect.** For an integer $t\ge3$ let
```math
D(t,\beta)=2\log Z_\beta(3t,3t,3t,t)-\log Z_\beta(3t,3t,3t,2t),
```
with $Z_\beta(a,b,c,d)$ the Wilson partition function on the periodic lattice of that shape. If $D(t,\beta)\le1/1000$, the transfer gap holds for all $n\ge3t$ with $`am\,t=\log(125/98)`$, and on the flux sectors. (`wilson_transferGap_of_defect`, `wilson_fluxSectorGap_of_defect`, in [TransferOperator.lean](../../lean/MassGap/VolumeGap/TransferOperator.lean))

**Step 2. Defect as an integral.** $`D(t,\beta)=324\,t^4\int_0^\beta\big(P(3t,t,x)-P(3t,2t,x)\big)\,dx`$, where $P(L,T,x)$ is the mean plaquette at coupling $x$ on the lattice $L^3\times T$. (`rectDefect_identity`)

**Step 3. Single link estimate.** For the SU(2) measure tilted by a field $V\in\mathbb R^4$ and an $L$-Lipschitz function $f$ in the chordal distance,
```math
|E_{V'}f-E_Vf|\le\tfrac14\,L\,|V'-V| .
```
(`su2_w1_quarter_c12`)

**Step 4. Cube blocks.** On an even spatial torus the spatial links are partitioned into disjoint unit cubes of twelve links in a body-centred checkerboard pattern. (`bccCube12_disjoint_partition`) For $\beta\le17/50$, the conditional expectation on one cube given the rest is chordal-Lipschitz in the boundary links, with influence coefficients given by explicit rational constants for the five orbits of edge pairs in a cube. (`cube12_cond_chordalLip`, `cube12PiExpect_shift_all_le`, `blockCond_wilsonTempAction4_cube12_chordalLip`) The constants are verified by exact rational inequalities. (`cube12_regime_17_50_certs`, `cube12_rational_witness_certs`) Each external plaquette meets at most one link of a cube, each link lies in a bounded number of cubes, and the resulting block Dobrushin matrix has row sums at most $99/100$. (`no_two_spatialCubeLinks_in_ext_plaq`, `card_spatialCubes_containing_link`, `cubeBlockAggMatrix_row_sum_le_99_100`)

**Step 5. Insensitivity to the time extent.** By the block Dobrushin comparison, the mean plaquette on $L^3\times T$ with $T\ge2K+4$ differs from that of a fixed temporal slab of half-width $K$ by at most $`8\,(99/100)^{K-1}`$. (`block_dobrushin_chordal_boundary_comparison`, `wilsonPeriodic_tempSlab_comparison_17_50`) Hence two time extents give mean plaquettes within $`16\,(99/100)^{K-1}`$. (`meanRect_diff_17_50`)

**Step 6. Small defect.** With $K=\lfloor(t-4)/2\rfloor$, Steps 2 and 5 give
```math
D(t,\beta)\le 324\,t^4\cdot16\,\beta\,(99/100)^{(t-4)/2-1},
```
which tends to zero. (`rectDefect_le_17_50`) So $D(t,\beta)\le1/1000$ for all $t\ge t_0$. (`wilson_strong_coupling_defect_17_50`) Step 1 gives the theorem. $\qquad\blacksquare$ (`wilson_volume_gap_17_50`, `wilson_fluxSector_gap_17_50`)

## Control

The influence sum at $\beta=17/50$ satisfies $`8\beta\,w\,(c_0+4c_1+2c_2+4c_3+c_4)\le99/100`$ with the certified constants, while the corresponding count $8\cdot\beta/2$ with the U(1) single link constant $1/2$ in place of the SU(2) constant equals $1.36>1$. The Lean statement checks only this arithmetic; it does not prove that the same argument fails for U(1). (`cube12_u1_separation`)

## Lean

| File | Content |
|---|---|
| [CubeGap.lean](lean/CubeGap.lean) | Single link and cube estimates, the cube partition, the Dobrushin comparison and the gap |
