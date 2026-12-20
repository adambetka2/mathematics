# Differential geometry, nonlinear PDEs, and Yang–Mills

[Module index](docs/index.md) · [Dead ends & controls](docs/controls.md) · [Yang–Mills hub](ym/main/) · [Full catalogue](conjectures/)

Having some time during Christmas break, I've decided to pursue some open conjectures in differential geometry, non linear PDEs, gromov (hehe) and well, see if I can be smart enough to challenge the mother of all physical mysteries in mathematics - YM mass gap. Search is heavily guided by me, a human in a human pants, but most of the proving is of course done by the models: astra 6.3, neon, and fable. Whatever SoTa is available for a mere peasant like me.

✅ Fully Lean-verified · 🟢 Lean-verified core + symbolic check · 🟡 Partial or conditional Lean proof

## Results

Unproven problems from the published literature only (formalizations of already-published theorems are indexed separately in [conjectures/](conjectures/) and [docs/index.md](docs/index.md)). Read down the left half, then the right.

| Topic | Lean | Topic | Lean |
| :--- | :---: | :--- | :---: |
| [Kaul–Mudrock Q7 · DP coloring disproof](conjectures/coloring/) | 🟢 | [Gromov 45 · Entire differential powers (p ≥ 2)](conjectures/differential_powers/) | ✅ |
| [Gromov 42 · Curved analytic & algebraic targets (q > s)](conjectures/42-curved/) | ✅ | [Gromov 60 · Entire polynomial Nash twist (p ≥ 2)](conjectures/nash_twist/) | ✅ |
| [Gromov 42 · Cocompact locally analytic targets](conjectures/analytic_targets/) | ✅ | [Gromov 59 · Weighted differential powers](conjectures/weighted_powers/) | ✅ |
| [Gromov 42 · Smooth curved targets (n ≤ 10, 12→80, 16→139)](conjectures/42-nonlinear/) | 🟡 | [Gromov 46 · Stein-source differential powers](conjectures/stein_sources/) | ✅ |
| [Gromov 55 · Elliptic surfaces (disproved on Bolza)](conjectures/elliptic_surfaces/) | ✅ | [Gromov 13 & 28 · Differential Waring & exact cubes](conjectures/differential_waring/) | 🟡 |
| [De Leo · k-free maps on T² (all k ≥ 7)](conjectures/higher_freeness/) | ✅ | [Gromov 15, 24, 25 · Odd-power topology & realizations](conjectures/representation_topology/) | ✅ |
| [De Leo · Formal homotopy classes on Tⁿ (all n ≥ 3)](conjectures/homotopy_classes/) | ✅ | [Gromov 73–74 · Higher metric Ψ₂ openness](conjectures/higher-pde/) | ✅ |
| [De Leo · Cross-free maps (2,3) & (3,3)](conjectures/mixed_hessian/) | ✅ | [Gromov 33 · Local ambient diffeomorphisms](conjectures/ambient_diffeomorphisms/) | ✅ |
| [Gromov 77 · Hilbert-cube multiplicity (q > s)](conjectures/77-multiplicity/) | ✅ | [Gromov 38, 39, 58, 75 · Split signature, quadrics & bounds](conjectures/split_signature/) | 🟡 |
| [Gromov 78 · Equal induced metrics on m-tuples](conjectures/78-metrics/) | 🟡 | [Chatterjee 5.1 · 4D SU(2) radial-limit refutation](ym/lean/ym_mass_gap/plaquette_decay/) | ✅ |
| [Duhamel–Cazenave spectral corpus (13 inequalities)](conjectures/spectral/) | 🟡 | [Gromov 44 & 54 · Minimum width & globalization](conjectures/minimum_width/) | 🟡 |

## Methods & Yang–Mills program

| Framework / route | Lean | Framework / route | Lean |
| :--- | :---: | :--- | :---: |
| [Yang–Mills · Pinned Wightman & Clay reductions](ym/main/) | 🟡 | [Quantum rigidity, flexibility & dynamical GTG (dGTG)](quantum/) | ✅ |
| [Yang–Mills · Coupling-flow strain & SU(2) Wilson flow](ym/lean/ym_mass_gap/compensation/) | 🟡 | [Formal-adjoint multiplier skip & Nash–Moser engine](methods/) | ✅ |
| [Yang–Mills · B₄ clover shear & IR-CFT obstructions](ym/lean/ym_mass_gap/rotation_shear/) | 🟡 | [Smooth all-points von Kármán / Monge–Ampère](conjectures/higher-pde/) | ✅ |
| [Yang–Mills · Scale-anomaly shield & integrated Wilson flow](ym/lean/ym_mass_gap/scale_anomaly/) | 🟡 | [Einstein shrinking-ball cost & Borsuk–Ulam obstruction](constraints/) | ✅ |
| [Yang–Mills · Odd-slab dGTG, Balaban & all-group track](ym/lean/ym_mass_gap/quantum_rigidity/) | 🟡 | [Reverse Burnett beyond U(1) & flat torus T³ → ℝ⁷](conjectures/reverse_burnett/) | 🟡 |

---

## License & citation

Licensed under the **MIT License** ([LICENSE](LICENSE)). Third-party Apache-2.0 specification modules under [ym/main/v2](ym/main/v2/) retain their original `LICENSE` and `NOTICE`.

**Citation requirement:** If you reuse mathematical results, formalizations, frameworks, or theory building from this repository (including Gauge Tensor Geometry / dGTG, quantum rigidity & flexibility, coupling-flow strain, or formalized Gromov / De Leo / Yang–Mills proofs), cite this repository as:

```bibtex
@misc{betka2026mathematics,
  author       = {Adam Betka},
  title        = {mathematics: Formalized Differential Geometry, Nonlinear PDEs, and Yang--Mills Mass Gap},
  year         = {2026},
  howpublished = {\url{https://github.com/adambetka2/mathematics}},
  note         = {Lean 4 formalizations and research notes}
}
```
