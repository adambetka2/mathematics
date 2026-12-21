# Local Isometric Embeddings, Flat Torus Perturbations, Sharp Conformal Openness, and Gromov 75 Decompositions

The local construction uses [microflexibility](../gromov-77-microflexibility/README.md) and [smooth openness](../de-leo-smooth-openness/README.md). Write $s_n = n(n+1)/2$. **Literature note:** local smooth isometric embeddings into $\mathbb{R}^{s_n+n}$ are classical (Nash/Greene), optimal $\mathbb{R}^{10}$ in $n=4$ (implying 4D Lorentzian $\mathbb{R}^{10,1}$) is proved by Zhouyu Long ([`arXiv:2611.10598`](https://arxiv.org/abs/2611.10598), Nov 2026), and optimal $\mathbb{R}^{s_n}$ / conformal $\mathbb{R}^{s_n-1}$ for $n \ge 5$ by Yang–Wang ([`hexagon:2610.00378`](https://hexagonmath.org/2610.00378v4), Oct 2026). The Lean theorems here formalize our regular-flat-germ neighborhood-inverse method alongside the flat-torus $T^3 \to \mathbb{R}^7$ obstruction, sharp conformal differential-inverse threshold, and Gromov 75 weighted decompositions.

## Summary of Formalized Results

### 1. Regular Flat Germs & Local $C^\infty$ Isometric / Pseudo-Riemannian Embeddings (Gromov p. 47)

- **Regular flat germs avoiding $\{b(j^L f_0) = 0\}$**:
  - $n = 1$ in $\mathbb{R}^2 = \mathbb{R}^{s_1+1}$: [`Gromov.LocalDecomp.universalRegularFlatGerm_one`](lean/gromov/local_decomp/flat_germ_one.lean), [`Gromov.LocalDecomp.regularFlatGerm_one`](lean/gromov/local_decomp/flat_germ_one.lean).
  - $n = 2$ in $\mathbb{R}^4 = \mathbb{R}^{s_2+1}$: explicit order-5 multiplier [`hopfMultiplier24`](lean/gromov/local_decomp/multiplier24.lean) in `ideal 2 4`, verified nonvanishing on a flat Hopf surface in $S^3 \subset \mathbb{R}^4$, proving [`universalRegularFlatGerm_two`](lean/gromov/local_decomp/flat_germ_two.lean) and [`regularFlatGerm_two`](lean/gromov/local_decomp/flat_germ_two.lean).
  - **$n = 3$ in $\mathbb{R}^7 = \mathbb{R}^{s_3+1}$ (UNCONDITIONAL!):** pure-kernel `ZMod 11` lifted to $\mathbb{R}$ (zero `native_decide`) in [`multiplier37.lean`](lean/gromov/local_decomp/multiplier37.lean), [`flat_germ_three_data.lean`](lean/gromov/local_decomp/flat_germ_three_data.lean), [`flat_germ_three_cert.lean`](lean/gromov/local_decomp/flat_germ_three_cert.lean), and [`flat_germ_three.lean`](lean/gromov/local_decomp/flat_germ_three.lean), proving [`universalRegularFlatGerm_three`](lean/gromov/local_decomp/flat_germ_three.lean), [`regularFlatGerm_three`](lean/gromov/local_decomp/flat_germ_three.lean), **`local_isometric_embedding_three`** (every smooth 3D Riemannian metric germ embeds locally isometrically $C^\infty$ into $\mathbb{R}^7$, with **no curvature nondegeneracy hypothesis**!), and **`decomp75_three`** (global 4-term Gromov 75 pullback decomposition into $\mathbb{R}^7$ on every smooth 3-manifold!).
  - General $n$ at the free dimension $\mathbb{R}^{s_n + n}$: [`regularFlatGerm_free`](lean/gromov/local_decomp/free_flat_germ.lean).
- **Local $C^\infty$ Euclidean isometric embeddings** ([`local_embed.lean`](lean/gromov/local_decomp/local_embed.lean)):
  - [`local_isometric_embedding_of_flat_germ`](lean/gromov/local_decomp/local_embed.lean): given any `RegularFlatGerm n q`, spectral diagonalization + parabolic rescaling + `openness`'s `localized.lean` embeds every smooth Riemannian metric germ (including degenerate, vanishing, or sign-changing curvature) locally and smoothly into $\mathbb{R}^q$.
  - Unconditional corollaries: [`local_isometric_embedding_one`](lean/gromov/local_decomp/local_embed.lean) ($\mathbb{R}^2$), [`local_isometric_embedding_two`](lean/gromov/local_decomp/local_embed.lean) ($\mathbb{R}^4 = \mathbb{R}^{s_2+1}$), and [`local_isometric_embedding_free`](lean/gromov/local_decomp/local_embed.lean) ($\mathbb{R}^{s_n+n}$).
- **Pseudo-Riemannian embeddings & immersions** ([`gen_localized.lean`](lean/gromov/local_decomp/gen_localized.lean), [`pseudo_embed.lean`](lean/gromov/local_decomp/pseudo_embed.lean)):
  - [`no_euclidean_indefinite`](lean/gromov/local_decomp/pseudo_embed.lean): exact obstruction against Euclidean embeddings when signature $(p, m)$ has $m > 0$.
  - [`local_pseudo_embedding_of_flat_germ`](lean/gromov/local_decomp/pseudo_embed.lean): signature-sharp local $C^\infty$ embedding from any `RegularPseudoFlatGerm p m q_+ q_-` via the abstract Nash–Moser engine [`gen_localized.lean`](lean/gromov/local_decomp/gen_localized.lean).
  - [`spacetimeLocalEmbed`](lean/gromov/local_decomp/spacetime_germ/machine.lean) applies the preceding theorem to the regular flat germ constructed by seven null bends. Every smooth Lorentzian four-metric germ of that signature admits a local smooth isometric embedding into $\mathbb R^{10,1}$. Run `./verify.sh spacetime-germ` from the math directory.
  - [`local_pseudo_embedding_doubling`](lean/gromov/local_decomp/pseudo_embed.lean) & [`global_pseudo_immersion_doubling`](lean/gromov/local_decomp/pseudo_embed.lean): unconditional local embeddings and compact-manifold global immersions of arbitrary smooth symmetric 2-tensors (indefinite or degenerate) into $\mathbb{R}^{s_n+1, s_n+1}$ for all $n \ge 1$.

### 2. Gromov's $T^3 \subset \mathbb{R}^6 \subset \mathbb{R}^7$ Flat Torus Perturbation Problem (Gromov Item 4, p. 5)

- **Obstructions & 7-dimensional flat approximations** ([`torus_obstruct.lean`](lean/gromov/local_decomp/torus_obstruct.lean)):
  - [`clifford_obstructed`](lean/gromov/local_decomp/torus_obstruct.lean): for all $n \ge 2$ and $q \ge 2n$, the standard Clifford torus $T^n \subset \mathbb{R}^{2n} \subset \mathbb{R}^q$ admits nontrivial $2\pi$-periodic symmetric kernel elements of $L_f^*$.
  - [`clifford_cylinder_obstructed`](lean/gromov/local_decomp/torus_obstruct.lean): every cylindrical isometric bending $T^3 \subset \mathbb{R}^6 \to \mathbb{R}^7$ remains obstructed with a nontrivial periodic adjoint kernel.
  - [`clifford_approx_flat_embedding`](lean/gromov/local_decomp/torus_obstruct.lean): genuinely 7-dimensional global smooth flat embeddings $T^3 \to \mathbb{R}^7$ exist arbitrarily $C^\infty$-close to the Clifford torus.
- **Perturbation realization theorems** ([`torus_perturb.lean`](lean/gromov/local_decomp/torus_perturb.lean)):
  - [`torus_perturbation_of_regular`](lean/gromov/local_decomp/torus_perturb.lean): any `RegularFlatTorusImmersion n q f₀` (including any `UniversalRegularFlatTorus`) satisfies [`TorusPerturbationProperty`](lean/gromov/local_decomp/statement.lean) — every sufficiently $C^\infty$-small metric perturbation on $T^n$ is smoothly induced near $f_0$.
  - Unconditional realizations: [`torus_one_regular_and_perturb`](lean/gromov/local_decomp/torus_perturb.lean) ($T^1 \to \mathbb{R}^2$), [`torus_two_hopf_regular_and_perturb`](lean/gromov/local_decomp/torus_perturb.lean) (closed flat Hopf torus $T^2 \to S^3 \subset \mathbb{R}^4 = \mathbb{R}^{s_2+1}$ constructed via IVT), [`torus_three_free_perturb`](lean/gromov/local_decomp/torus_perturb.lean) ($T^3 \to \mathbb{R}^{12}$), and [`torus_free_flat_perturb`](lean/gromov/local_decomp/torus_perturb.lean) ($T^n \to \mathbb{R}^{2n^2}$ for all $n \ge 1$).

### 3. Sharp Conformal Threshold ($q \ge s_n$) & Gromov 75 Metric Decompositions (p. 68)

- **Sharp conformal inversion & local openness threshold (unconditional for all $n \ge 1$)** ([`conf_lower.lean`](lean/gromov/local_decomp/conf_lower.lean), [`conf_plan.lean`](lean/gromov/local_decomp/conf_plan.lean), [`conf_cov.lean`](lean/gromov/local_decomp/conf_cov.lean), [`conf_seed_aux.lean`](lean/gromov/local_decomp/conf_seed_aux.lean), [`conf_graph.lean`](lean/gromov/local_decomp/conf_graph.lean), [`conf_seed.lean`](lean/gromov/local_decomp/conf_seed.lean), [`conf_algebra.lean`](lean/gromov/local_decomp/conf_algebra.lean), [`conf_rule.lean`](lean/gromov/local_decomp/conf_rule.lean), [`conf_open.lean`](lean/gromov/local_decomp/conf_open.lean)):
  - [`conformal_sharp_domain`](lean/gromov/local_decomp/conf_open.lean): chartwise conformal right inverse exists iff $q \ge s_n$.
  - [`conformal_sharp_nonempty`](lean/gromov/local_decomp/conf_open.lean): nonempty `ConformalInfinitesimal` family on $\mathbb{R}^n$ exists iff $q \ge s_n$.
  - [`conformal_sharp_threshold`](lean/gromov/local_decomp/conf_open.lean): for all $1 \le n \le q$, `GenericConformalInversionAndOpenness n q ↔ slots n ≤ q` across every smooth $n$-manifold.
  - [`conformal_goodSet_of_two_mul_le`](lean/gromov/local_decomp/conf_open.lean): full Whitney `GoodSet` (open and dense in all smooth maps) with `ConformalInfinitesimal` and `ConformalLocallyOpen` whenever $q \ge \max(s_n, 2n)$ (including $q = s_n$ for all $n \ge 3$).
- **Gromov 75 weighted pullback decompositions $g = \sum \psi_\nu^2 f_\nu^*\delta$** ([`decomp75.lean`](lean/gromov/local_decomp/decomp75.lean)):
  - [`decomp75_of_flat_germ`](lean/gromov/local_decomp/decomp75.lean): any `RegularFlatGerm n q` yields an $(n+1)$-term global decomposition in $\mathbb{R}^q$ via colored cover refinement and normalized squared weights $\tau_i = \rho_i / \sqrt{\sum_k \rho_k^2}$, giving unconditional corollaries [`decomp75_one`](lean/gromov/local_decomp/decomp75.lean) (2 terms in $\mathbb{R}^2$), [`decomp75_two`](lean/gromov/local_decomp/decomp75.lean) (3 terms in $\mathbb{R}^4$), [`decomp75_free`](lean/gromov/local_decomp/decomp75.lean) ($n+1$ terms in $\mathbb{R}^{s_n+n}$), and conditional [`decomp75_of_sharp_flat_germ`](lean/gromov/local_decomp/decomp75.lean) ($n+1$ terms in $\mathbb{R}^{s_n+1}$).
  - [`decomp75_conformal_open`](lean/gromov/local_decomp/decomp75.lean) & [`decomp75_conformal_open_goodSet`](lean/gromov/local_decomp/decomp75.lean): 1-term global decompositions in $\mathbb{R}^{s_n}$ on strong Whitney open cones around generic conformal pullbacks for all $n \ge 1$.
  - [`local_decomp75_rank_one`](lean/gromov/local_decomp/decomp75.lean) & [`decomp75_rank_one`](lean/gromov/local_decomp/decomp75.lean): unconditional explicit rank-1 ($q_\nu = 1$) decompositions for all $n \ge 1$ ($n^2$ terms locally, $(n+1)n^2$ terms globally on any smooth $n$-manifold).

- **Global $T^3 \to \mathbb{R}^7$ sharp obstructions & $S^1$-equivariant flat torus breakthrough** ([`torus_three_seven.lean`](lean/gromov/local_decomp/torus_three_seven.lean), [`audit_three_seven.lean`](lean/gromov/local_decomp/audit_three_seven.lean)):
  - Sharp obstructions ruling out ALL split/product flat tori AND ALL $T^2$-equivariant flat tori $T^3 \to \mathbb{R}^7$;
  - Explicit global $S^1$-equivariant flat torus immersion `coneTorus37 : Torus 3 → R 7` with zero smooth/periodic adjoint kernel and open-dense universal regularity (all 22 roots in `audit_three_seven.lean` depend solely on `[propext, Classical.choice, Quot.sound]`).

## Open Cases Left Here

- Constructing a regular flat germ $(B^n, \delta) \to \mathbb{R}^{s_n+1}$ (or proving a flat Gauss obstruction) for $n \ge 4$ ($n = 3$ in $\mathbb{R}^7$ is now completely solved above!).
- Constructing a globally regular flat torus immersion $T^3 \to \mathbb{R}^7$ satisfying `TorusPerturbationProperty 3 7` (on `coneTorus37`, the second fundamental form rank drops from 4 to 3 along 1-dimensional $S^1$-invariant orbits, so `coneTorus37` achieves open-dense regularity rather than global regularity on all of $T^3$) and generalizing to $T^n \to \mathbb{R}^{s_n+1}$ for $n \ge 4$.

## Verification

Run from `math/`.

```sh
lake build LocalDecomp
lake env lean -DwarningAsError=true --root=results/gromov-local-embeddings/lean results/gromov-local-embeddings/lean/statement_audit.lean
lake env lean -DwarningAsError=true --root=results/gromov-local-embeddings/lean results/gromov-local-embeddings/lean/audit.lean
```

- [`lean/statement_audit.lean`](lean/statement_audit.lean) validates all 28 new statement definitions against Mathlib (`ContMDiff`, `fderiv`, `IsOpenMap`, strong Whitney topology, `Circle` / `Torus`, Green's identity, isometric cylindrical bendings, conformal first variation, bilinear weighted pullback sums).
- [`lean/audit.lean`](lean/audit.lean) checks `#print axioms` on all 58 main theorems — all depend only on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).

Run `./verify.sh local` to replay the exported roots.
