# Differential geometry, nonlinear PDEs, and Yang–Mills

[Module index](docs/index.md) · [Dead ends & controls](docs/controls.md) · [Yang–Mills hub](ym/main/) · [Full catalogue](results/)

Having some time during Christmas break, I've decided to pursue some open conjectures in differential geometry, non linear PDEs, gromov (hehe) and well, see if I can be smart enough to challenge the mother of all physical mysteries in mathematics - YM mass gap. Search is heavily guided by me, a human in a human pants, but most of the proving is of course done by the models: astra 6.3, neon, and fable. Whatever SoTa is available for a mere peasant like me.

✅ Fully Lean-verified · 🟢 Lean-verified core + symbolic check · 🟡 Partial or conditional Lean proof

## Results

Unproven problems from the published literature only (formalizations of already-published theorems are indexed separately in [results/](results/) and [docs/index.md](docs/index.md)). Read down the left half, then the right.

| Topic | Lean | Topic | Lean |
| :--- | :---: | :--- | :---: |
| [Kaul–Mudrock Q7 · DP coloring disproof](results/kaul-mudrock-dp-coloring/) | 🟢 | [Gromov 45 · Entire differential powers (p ≥ 2)](results/gromov-45-entire-differential-powers/) | ✅ |
| [Gromov 42 · Curved analytic & algebraic targets (q > s)](results/gromov-42-curved-targets/) | ✅ | [Gromov 60 · Entire polynomial Nash twist (p ≥ 2)](results/gromov-60-entire-nash-twist/) | ✅ |
| [Gromov 42 · Cocompact locally analytic targets](results/gromov-42-cocompact-analytic-targets/) | ✅ | [Gromov 59 · Weighted differential powers](results/gromov-59-weighted-differential-powers/) | ✅ |
| [Gromov 42 · Smooth curved targets (n ≤ 10, 12→80, 16→139)](results/gromov-42-smooth-targets/) | 🟡 | [Gromov 46 · Stein-source differential powers](results/gromov-46-stein-differential-powers/) | ✅ |
| [Gromov 55 · Elliptic surfaces (disproved on Bolza)](results/gromov-55-elliptic-surfaces-bolza/) | ✅ | [Gromov 13 & 28 · Differential Waring & exact cubes](results/gromov-13-differential-waring/) | 🟡 |
| [De Leo · k-free maps on T² (all k ≥ 7)](results/de-leo-k-free-tori/) | ✅ | [Gromov 15, 24, 25 · Odd-power topology & realizations](results/gromov-15-power-representation-topology/) | ✅ |
| [De Leo · Formal homotopy classes on Tⁿ (all n ≥ 3)](results/de-leo-formal-homotopy-classes/) | ✅ | [Gromov 73–74 · Higher metric Ψ₂ openness](results/gromov-higher-order-pde/) | ✅ |
| [De Leo · Cross-free maps (2,3) & (3,3)](results/de-leo-cross-free-odd-tori/) | ✅ | [Gromov 33 · Local ambient diffeomorphisms](results/gromov-33-ambient-diffeomorphisms/) | ✅ |
| [Gromov 77 · Hilbert-cube multiplicity (q > s)](results/gromov-77-multiplicity/) | ✅ | [Gromov 38, 39, 58, 75 · Split signature, quadrics & bounds](results/gromov-38-split-signature-formulas/) | 🟡 |
| [Gromov 78 · Equal induced metrics on m-tuples](results/gromov-78-equal-metrics/) | 🟡 | [Chatterjee 5.1 · 4D SU(2) radial-limit refutation](ym/lean/ym_mass_gap/plaquette_decay/) | ✅ |
| [Duhamel–Cazenave spectral corpus (13 inequalities)](results/duhamel-cazenave-spectral-graphs/) | 🟡 | [Gromov 44 & 54 · Minimum width & globalization](results/gromov-44-minimum-power-width/) | 🟡 |
| [Haldane #056 · Spin-2 Large-D (D ≥ 7.8) & 4-Corner RG](results/haldane-full-conjecture/) | 🟡 | [Peres #455 · Weakly symmetric & product expander cutoff](results/vertex-transitive-expander-cutoff/) | 🟡 |
| [Plurality #396 · q = 3 pure-Lean (ρ ≤ 0.45) & gauge (0.738)](results/plurality-is-stablest/) | 🟡 | [Lieb–Thirring #263 · Sharp radial d ≥ 6, 3D ℓ ≥ 1 & aniso](results/lieb-thirring-radial-sharp/) | 🟡 |

## Methods & Yang–Mills program

| Framework / route | Lean | Framework / route | Lean |
| :--- | :---: | :--- | :---: |
| [Yang–Mills · Pinned Wightman & Clay reductions](ym/main/) | 🟡 | [Quantum rigidity, flexibility & dynamical GTG (dGTG)](quantum/) | ✅ |
| [Yang–Mills · Coupling-flow strain & SU(2) Wilson flow](ym/lean/ym_mass_gap/compensation/) | 🟡 | [Formal-adjoint multiplier skip & Nash–Moser engine](methods/) | ✅ |
| [Yang–Mills · B₄ clover shear & IR-CFT obstructions](ym/lean/ym_mass_gap/rotation_shear/) | 🟡 | [Smooth all-points von Kármán / Monge–Ampère](results/gromov-higher-order-pde/) | ✅ |
| [Yang–Mills · Scale-anomaly shield & integrated Wilson flow](ym/lean/ym_mass_gap/scale_anomaly/) | 🟡 | [Einstein shrinking-ball cost & Borsuk–Ulam obstruction](constraints/) | ✅ |
| [Yang–Mills · Odd-slab dGTG, Balaban & all-group track](ym/lean/ym_mass_gap/quantum_rigidity/) | 🟡 | [Reverse Burnett beyond U(1) & flat torus T³ → ℝ⁷](results/huneau-luk-reverse-burnett/) | 🟡 |

---

## License & citation

Licensed under the **MIT License** ([LICENSE](LICENSE)). Third-party Apache-2.0 specification modules under [ym/main/v2](ym/main/v2/) retain their original `LICENSE` and `NOTICE`.

If you reuse mathematical results, formalizations, frameworks, or theory building from this repository (including dGTG, quantum rigidity & flexibility, coupling-flow strain, or formalized proofs), please credit **Adam Betka** ([adambetka.com](https://adambetka.com/) · [X @lowgmath](https://x.com/lowgmath)) and cite via [CITATION.cff](CITATION.cff) (or GitHub's **Cite this repository**).
