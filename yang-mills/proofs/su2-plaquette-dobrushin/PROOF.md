# Plaquette block Dobrushin bounds for SU(2)

This folder proves the single-plaquette estimates of a block Dobrushin argument for four-dimensional SU(2) lattice gauge theory with the Wilson action $\beta\sum_p\tfrac12\mathop{\mathrm{tr}}U_p$, together with a Poincaré inequality and covariance decay for an abstract system of block conditional expectations. It proves no gap by itself. Gap theorems for the Wilson transfer operator, which use the one-plaquette bounds of Result 1 but not the loads of Result 2, are in the [strong coupling gap](../strong-coupling-gap/) and the [cube gap](../cube-gap/).

**Result 1 (one plaquette).** Let $W=(1+t+R_2+R_3+R_4)e^{-t}$ be a weight on a probability space with $|t|\le s_1(\beta,M)$, $|R_k|\le s_k(\beta,M)$ for explicit functions $s_1,s_2,s_3,s_4$ of the coupling $\beta$ and a field bound $M$, and suppose $\delta(\beta,M)=s_1^2+(s_2+s_3+s_4)e^{s_1}<1$. Then the normalized density $W/\int W$ is positive and
```math
\Big|\frac{W}{\int W}-1\Big|\le\varepsilon(\beta,M)=\frac{2\delta}{1-\delta}.
```
For the von Mises–Fisher measure on $S^3=SU(2)$ with concentration $\kappa$, the quadrupole anisotropy $1-4m(\kappa)/\kappa$ lies in $(0,\kappa^2/16]$, and covariances are stable under a density $r$ with $|r-1|\le\varepsilon$: if $|\mathop{\mathrm{Cov}}(f,g)|\le v/4$, $\mathop{\mathrm{Var}}f\le1/3$ and $\mathop{\mathrm{Var}}g\le v^2/4$, then
```math
|\mathop{\mathrm{Cov}}\nolimits_r(f,g)|\le\Big(\tfrac14+\tfrac{\varepsilon(1+\varepsilon)}{2\sqrt3}\Big)v ,\qquad |\mathop{\mathrm{Cov}}\nolimits_r(f,h)|\le\sqrt{(1+\varepsilon)/3}\,B\ \text{ for }|h|\le B.
```

**Result 2 (loads).** With $D=\beta w$ the direct and $I$ the indirect influence of one external link, the load $`d\,D+3d\,I`$ with $M=5$ is below $99/100$ for $d=15$ and $0<\beta\le51/200$, below $1$ for $d=11$ and $0<\beta\le17/50$, and the corresponding mixed loads are below $1$ for $0<\beta\le7/25$.

**Result 3 (abstract block system).** Let conditional expectations $P_i$ on blocks of links be self-adjoint projections fixing the vacuum, with block Poincaré constant $\rho$, Dobrushin coefficients $C_i(e,d)$, every link covered by between $c_{\min}>0$ and $c_{\max}$ blocks, and $\sum_dC(e,d)v_d\le\gamma v_e$ with $\gamma<1$ for some positive weights $v$. Then
```math
\mathop{\mathrm{Var}}(x)\le\frac{c_{\max}}{c_{\min}\,\rho\,(1-\gamma)}\sum_e|\nabla_ex|^2 ,
```
uniformly in the number of links, and covariances decay exponentially in the distance between supports.

**Result 4 (counts).** On $L^3\times T$ with $L,T\ge3$ a plaquette has $4$ links, every link lies in $6$ plaquettes, and every spatial link lies in $4$ spatial plaquettes.

## Proof

**Step 1. Expansion of one plaquette.** Elementary Taylor bounds with Chebyshev orthogonalization control the exponential of one plaquette term without Bessel functions. (`chebyshev_taylor4_id`, `exp_sub_taylor3_bounds`, `exp_mul_taylor4_remainder`, `vmf_absorption_bounds`, `vmf_absorption_perturbation_le`) This gives the density bound of Result 1. (`normalized_density_ratio_le`, `plaq_marginal_density_ratio_le`)

**Step 2. Moments on $S^3$.** The mean cosine and anisotropy of the von Mises–Fisher measure are bounded by explicit algebraic functions. (`su2Aniso2_eq_quadrupole`, `su2Aniso2_pos`, `su2Aniso2_le_sqrt_bound`, `su2Aniso2_le_sq_div_sixteen`) Writing a perturbed covariance as the unperturbed one plus a correction gives the covariance bound. (`pertCov_eq_cov_add`, `perturbed_vmf_cov_stability`)

**Step 3. Certificates.** The loads are monotone in $\beta$, and at each endpoint they are bounded by exact rational inequalities with rational enclosures of $e^\beta$ and square roots. (`plaq_endpoint_cert`, `plaqBlockLoad_isotropic_lt`, `plaqBlockLoad_temporal_gauge_lt`, `plaqBlockLoad_periodic_temporal_axial_lt`) This proves Result 2.

**Step 4. Block factorization.** For self-adjoint projections, the product of the block operators has norm controlled by the aggregated Dobrushin matrix on the orthogonal complement of the vacuum; summing the block Poincaré inequalities over the cover gives Result 3. A partial sweep of block updates moves influence by a bounded distance, which gives the covariance profile. (`block_glauber_w1_block_factorization_general`, `block_glauber_w1_poincare_uniform_general`, `block_glauber_w1_cov_profile_general`)

**Step 5. Holley–Stroock.** A density $e^{S}/Z$ with $|S|\le\beta$ changes a Poincaré constant by at most $e^{2\beta}$. (`holley_stroock_poincare_perturbation`, `plaq_block_poincare_floor`)

**Step 6. Lattice counts.** The incidence numbers are counted on the periodic lattice. $\qquad\blacksquare$ (`card_plaqBlock4`, `card_plaqs4_containing_link`, `card_spatial_plaqs4_containing_spatialLink`)

On $U(1)=S^1$ the zero-field chordal susceptibility $`\frac1{2\pi}\int_0^{2\pi}\cos^2\theta\,d\theta`$ equals $1/2$, twice the SU(2) value $1/4$. (`u1_zero_field_susceptibility`)

## Lean

| File | Content |
|---|---|
| [PlaquetteDobrushin.lean](lean/PlaquetteDobrushin.lean) | One-plaquette bounds, load certificates, the abstract block system, Holley–Stroock and lattice counts |
