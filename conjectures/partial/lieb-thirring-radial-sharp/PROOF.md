# Sharp Lieb–Thirring constants for radial potentials

The [Lieb–Thirring sharp constant conjecture](https://www.proofatlas.ai/open-problems/) asks whether
```math
\mathop{\mathrm{Tr}}\big((-\Delta-V)_-^\gamma\big)\le L_{\gamma,d}^{\mathrm{cl}}\int_{\mathbb R^d}V^{\gamma+d/2}\,dx,\qquad L^{\mathrm{cl}}_{\gamma,d}=\frac{\Gamma(\gamma+1)}{(4\pi)^{d/2}\,\Gamma(\gamma+d/2+1)},
```
holds for $\gamma=1$, $d\ge3$; see [Frank, Laptev and Weidl](https://www.cambridge.org/core/books/schrodinger-operators-eigenvalues-and-liebthirring-inequalities/8B25D9574B06458AA7A96D365A168B4C) and [Read and Schulz](https://arxiv.org/abs/2609.10478). For $\gamma\ge3/2$ the classical constant is sharp (Laptev–Weidl). This folder treats radial potentials by separating angular momenta.

For $d\ge3$ write $m_d(\ell)$ for the dimension of spherical harmonics of degree $\ell$ on $S^{d-1}$ and $c_d(\ell)=\ell(\ell+d-2)+\frac{(d-1)(d-3)}4$ for the centrifugal constant of the radial operator $-\partial_r^2+c/r^2-V(r)$.

**Proved.**

1. *Multiplicities.* With $Y=L+\frac{d-1}2$ and $M_d(L)=\sum_{\ell\le L}m_d(\ell)$,

   $`\displaystyle \tfrac{(d-1)!}2M_d(L)=Y\prod_{j=1}^{d-2}(L+j),\qquad \sum_{\ell\le L}m_d(\ell)c_d(\ell)=\tfrac{d-1}{d+1}(Y^2-1)M_d(L),`$

   and $\big(\tfrac{(d-1)!}2M_d(L)\big)^2\le(Y^2-1)^{d-1}$ for $d\ge6$.
2. *Angular sums.* Let $g$ be convex, nonincreasing and continuous on $[0,\infty)$ with $g=0$ on $[R,\infty)$. For $d\ge6$,

   $`\displaystyle \sum_{\ell}m_d(\ell)\,g(c_d(\ell))\le\frac1{(d-2)!}\int_0^Rc^{\frac{d-3}2}g(c)\,dc ,`$

   and for $d=3$, $`\sum_{\ell\ge1}(2\ell+1)\,g(\ell(\ell+1))\le\int_0^Rg(c)\,dc`$.
3. *Liouville transform.* With $w_s(t)=1+e^{2(t-s)}$, $u=w_s^{-1/4}v(\xi)$ and $\xi'=\sqrt{w_s}$, the quadratic form of $-\partial_t^2+\tfrac14+\lambda w_s-U$ is bounded below by that of $-\partial_\xi^2+\lambda-U/w_s$, the dropped term being $\frac{1+6e^{2(t-s)}}{4(1+e^{2(t-s)})^3}>0$.
4. *Constants.* $\int_{\mathbb R}e^{-2\gamma s}(1+e^{2(t-s)})^{-\gamma-\alpha}ds=\tfrac12B(\gamma,\alpha)e^{-2\gamma t}$; $\frac1{(d-2)!}$ times the right side of the foliation bound in part 5 equals $`L^{\mathrm{cl}}_{\gamma,d}|S^{d-1}|\int_0^\infty r^{d-1}V^{\gamma+d/2}dr`$; $`L^{\mathrm{cl}}_{\gamma+d_2/2,d_1}L^{\mathrm{cl}}_{\gamma,d_2}=L^{\mathrm{cl}}_{\gamma,d_1+d_2}`$; and $L^{\mathrm{cl}}_{1,3}=1/(15\pi^2)$.
5. *Conditional sharp bounds.* Let $g$ be as in part 2 and assume the foliation bound

   $`\displaystyle \int_0^Rc^{\frac{d-3}2}g(c)\,dc\le\frac{2\gamma}{\gamma+\frac{d-1}2}\,L^{\mathrm{cl}}_{\gamma+\frac{d-1}2,1}\int_{\mathbb R}e^{-2\gamma s}\int_{\mathbb R}\frac{(e^{2t}V(e^t))^{\gamma+d/2}}{w_s(t)^{\gamma+\frac{d-1}2}}\,dt\,ds .`$

   Then $`\sum_\ell m_d(\ell)\,g(c_d(\ell))\le L^{\mathrm{cl}}_{\gamma,d}\int_{\mathbb R^d}V(|x|)^{\gamma+d/2}dx`$ for $d\ge6$, and the same holds for $d=3$ with $\ell\ge1$. Given in addition a transverse bound with the classical constant at exponent $\gamma+d_1/2$, the same conclusion holds for $SO(d_1)$-invariant potentials on $\mathbb R^{d_1}\times\mathbb R^{d_2}$, $d_1\ge6$.

**Open.** The conjecture, including the radial case. Lean does not define the Schrödinger operator or its eigenvalue sums. Part 5 becomes the radial Lieb–Thirring inequality when $g(c)=\mathop{\mathrm{Tr}}(-\partial_r^2+c/r^2-V)_-^\gamma$; that this $g$ is convex, nonincreasing and eventually zero, and that it satisfies the foliation bound (which would come from part 3 and the sharp one-dimensional inequality at exponent $\gamma+\frac{d-1}2\ge\frac32$), are not proved here. The $s$-wave channel in $d=3$ and the dimensions $3\le d\le5$ are not covered by part 2.

## Proof

**Step 1. Closed formulas.** Induction on $L$ gives the formulas for $M_d(L)$ and the centrifugal sum. Reversing $j\mapsto d-1-j$ pairs the factors into $Y^2\prod_j\big(Y^2-(\tfrac{d-1}2-j)^2\big)$. (`cumDim_formula`, `cumCentrifugal_eq`, `cumDim_sq_eq_paired_prod`)

**Step 2. AM–GM.** By AM–GM and $\sum_{j=1}^{d-2}(\frac{d-1}2-j)^2=\frac{(d-1)(d-2)(d-3)}{12}$, the product is at most $(Y^2-1)^{d-1}$ once $\frac{(d-2)(d-3)}{12}\ge1$, that is $d\ge6$. (`centered_sq_sum`, `cumDim_sq_le_pow`)

**Step 3. Extreme rays.** For $`g(c)=(a-c)_+`$ part 2 reads $`\sum_\ell m_d(\ell)(a-c_d(\ell))_+\le\frac{4}{(d-2)!(d-1)(d+1)}a^{\frac{d+1}2}`$, which follows from Step 2. For $d=3$, $\ell\ge1$,
```math
\tfrac12a^2-\sum_{\ell=1}^L(2\ell+1)(a-\ell(\ell+1))=\tfrac12\big(a-L(L+2)\big)^2+\tfrac12L(L+2)\ge0 .
```
(`extreme_ray_le_d_ge_6`, `extreme_ray_le_3d_non_swave`) A convex nonincreasing $g$ vanishing beyond $R$ is approximated by piecewise linear secants, which are nonnegative combinations of extreme rays. (`choquet_lift`, `harmonic_choquet_bound_d_ge_6`, `harmonic_choquet_bound_3d_non_swave`)

**Step 4. Liouville.** A direct computation of the quadratic form, with boundary terms vanishing, gives part 3. (`liouvillePotential_pos`, `liouville_pointwise_form_identity`, `liouville_quadratic_form_lower_bound`)

**Step 5. Constants.** The substitution $r=e^t$, the Beta integral in $s$, Fubini and the Gamma duplication formula collapse the foliation integral to the classical constant. (`langer_radial_integral`, `hyperbolic_beta_integral`, `semiclassical_constant_identity`, `hyperbolic_foliation_eval`, `L_cl_one_three`, `L_cl_lifting_identity`)

**Step 6. Assembly.** Parts 2 and 4 with the foliation bound give part 5; the $SO(d_1)$ case applies it to the effective potential $T^{1/(\gamma+d_1/2)}$ of the transverse traces and uses the lifting identity. $\qquad\blacksquare$ (`continuous_angular_momentum_lt_sharp`, `radial_lieb_thirring_sharp_d_ge_6`, `radial_lieb_thirring_3d_non_swave_sharp`, `radial_lieb_thirring_3d_non_swave_gamma_one`, `block_radial_so_d1_lifting_sharp`)

## Further identities

[Nonradial.lean](lean/RadialLT/Nonradial.lean) proves algebraic facts used to locate obstacles; each physical input is a hypothesis.

- $\frac43-9\alpha(1-\alpha)^2=\frac13(1-3\alpha)^2(4-3\alpha)$, so $3\sqrt\alpha(1-\alpha)<2/\sqrt3$ for $\alpha\ne\frac13$. If a kinetic energy split $T=T_\omega+T_\perp$ satisfies $\lambda T_\omega+T_\perp\ge(\frac34)^{1/3}\lambda^{1/3}K I$ for all $\lambda>0$, then $T\ge KI$ whenever $9\alpha(1-\alpha)^2\le1$, $\alpha=T_\omega/T$, in particular for $\alpha\le0.149$ or $\alpha\ge0.563$; in $d=2$ the same holds for $\alpha\notin(\frac14,\frac34)$. (`anisotropy_3d_cubic_identity`, `anisotropy_3d_beats_read_schulz`, `anisotropy_kinetic_rigidity_d`, `anisotropy_3d_exact_semiclassical`, `anisotropy_3d_explicit_thresholds`, `anisotropy_2d_exact_semiclassical`)
- In transport coordinates with $\det DT=\rho=w^d$ the cross term cancels and both energies are quadratic in $w$; AM–GM gives a determinant lower bound, and unit-determinant diagonal metrics can make one direction arbitrarily small, which blocks a naive lift from $d=1$. (`transport_exact_cross_cancellation`, `transport_quadratic_collapse_d`, `transport_amgm_determinant_lower_bound`, `transport_sl_degeneration_obstruction`)
- In $d=3$ the $\ell\ge1$ surplus is at least $\frac a2-\frac18$, and $\sum_{\ell<M}(2\ell+1)\big(M^2-(\ell+\frac12)^2\big)=\frac{M^4}2+\frac{M^2}4$, an excess $M^2/4$ over the continuous count. Among the curvature terms $\frac{(1-4\alpha)+(6-8\alpha)y-4\alpha y^2}{4(1+y)^3}$, nonnegativity for all $y\ge0$ holds exactly when $\alpha\le0$, and $\frac{y(4-y)}{4(1+y)^3}\ge-\frac3{250}$. An alternating sum of $(a\pm h_1\pm h_2\pm h_3)^3$ over the vertices of a cube equals $-48h_1h_2h_3$. (`radial_3d_surplus_linear_lower_bound`, `radial_3d_langer_midpoint_obstruction`, `liouville_schwarzian_criticality_and_floor`, `witten_3d_hypercube_alternating_identity`, `inv_L_cl_one_three`)

## Computations

The scripts in [experiments](experiments/) are numerical and not part of the proof. [verify_radial.py](experiments/verify_radial.py) checks the extreme-ray ratios of Step 3 for $3\le d\le12$: at most $1$ for $d\ge6$ and for $d=3$ with $\ell\ge1$, but about $1.33$, $2.15$, $1.33$ for $d=3,4,5$ when $\ell=0$ is included. It also computes radial eigenvalue sums at $\gamma=1$ for four test potentials, all below the classical bound. [verify_theorems.py](experiments/verify_theorems.py) compares the bound obtained by keeping the Liouville curvature term with the full trace in $d=3$. [lt_3d.py](experiments/lt_3d.py), [spectral_3d.py](experiments/spectral_3d.py) and [squashed_nonradial.py](../plurality-is-stablest/experiments/squashed_nonradial.py) search radial and nonradial trial potentials in $d=3$, by finite differences and on a $32^3$ Fourier grid; the recorded runs give Lieb–Thirring ratios below $1$ (largest about $0.993$ radial and $0.970$ nonradial), and the peeling script finds that the supersymmetric inequality $`\lambda_0+L^{\mathrm{cl}}_{1,3}\int\widetilde V_+^{5/2}\le L^{\mathrm{cl}}_{1,3}\int V^{5/2}`$ fails for Lane–Emden, Gaussian and Yukawa potentials.

## Lean

Run `sh conjectures/partial/lieb-thirring-radial-sharp/verify.sh` from the repository root to replay the main file.

| File | Content |
|---|---|
| [HarmonicSums.lean](lean/RadialLT/HarmonicSums.lean) | Multiplicities and centrifugal sums |
| [ChoquetBound.lean](lean/RadialLT/ChoquetBound.lean) | Extreme rays and the angular sum bounds |
| [Liouville.lean](lean/RadialLT/Liouville.lean) | Liouville transform, Beta integral and constants |
| [Main.lean](lean/RadialLT/Main.lean) | Foliation identity and the conditional sharp bounds |
| [Nonradial.lean](lean/RadialLT/Nonradial.lean) | Anisotropy, transport and three-dimensional identities |
| [Audit.lean](lean/RadialLT/Audit.lean) | Selected statements in full, with axiom reports |
