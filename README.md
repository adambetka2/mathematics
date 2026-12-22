# Differential geometry, nonlinear PDEs, and Yang–Mills

[Module index](docs/index.md) · [Dead ends & controls](docs/controls.md) · [Yang–Mills hub](ym/main/) · [`ymcore` native engine](ymcore/) · [Full catalogue](results/)

Having some time during Christmas break, I've decided to pursue some open conjectures in differential geometry, non linear PDEs, gromov (hehe) and well, see if I can be smart enough to challenge the mother of all physical mysteries in mathematics - YM mass gap. Search is heavily guided by me, a human in a human pants, but most of the proving is of course done by the models: astra 6.3, neon, and fable. Whatever SoTa is available for a mere peasant like me.

✅ Fully Lean-verified · 🟡 Partial or conditional Lean proof

## Results

Fully verified resolutions of previously open problems from the published literature only (partial results and formalizations of already-published theorems are indexed separately in [results/](results/), [results/partial/](results/partial/), and [docs/index.md](docs/index.md)). Read down the left half, then the right.

| Topic | Lean | Topic | Lean |
| :--- | :---: | :--- | :---: |
| [Kaul–Mudrock Q7 · DP coloring disproof](results/kaul-mudrock-dp-coloring/) | ✅ | [Gromov 45 · Entire differential powers (p ≥ 2)](results/gromov-45-entire-differential-powers/) | ✅ |
| [Dong–Yang Problem 2 · DP undecidability reduction & 248-v Q₈](results/dong-yang-dp-undecidability/) | ✅ | [Gromov 60 · Entire polynomial Nash twist (p ≥ 2)](results/gromov-60-entire-nash-twist/) | ✅ |
| [DP threshold N(G) complexity & #P-hardness reductions](results/dp-threshold-complexity/) | ✅ | [Gromov 59 · Weighted differential powers](results/gromov-59-weighted-differential-powers/) | ✅ |
| [k-Fold](results/dp-kfold-color-functions/) & [Hypergraph](results/dp-hypergraph-color-functions/) DP color functions (k ≥ 1, r ≥ 3 non-poly) | ✅ | [Gromov 46 · Stein-source differential powers](results/gromov-46-stein-differential-powers/) | ✅ |
| [Duhamel–Cazenave spectral corpus (31/31 inequalities & controls)](results/duhamel-cazenave-spectral-graphs/) | ✅ | [Gromov 15, 24, 25 · Odd-power topology & realizations](results/gromov-15-power-representation-topology/) | ✅ |
| [Gromov 42 · Curved analytic & algebraic targets (q > s)](results/gromov-42-curved-targets/) | ✅ | [Gromov 73–74 · Higher metric Ψ₂ openness](results/gromov-higher-order-pde/) | ✅ |
| [Gromov 42 · Cocompact locally analytic targets](results/gromov-42-cocompact-analytic-targets/) | ✅ | [Gromov 33 · Local ambient diffeomorphisms](results/gromov-33-ambient-diffeomorphisms/) | ✅ |
| [Gromov 55 · Elliptic surfaces (disproved on Bolza)](results/gromov-55-elliptic-surfaces-bolza/) | ✅ | [Gromov 44 · Minimum power width on ℝ² (p = 3, exact l = 5)](results/gromov-44-minimum-power-width/) | ✅ |
| [De Leo · k-free maps on T² (all k ≥ 7)](results/de-leo-k-free-tori/) | ✅ | [Gromov p. 47 · Local smooth isometric embedding (n = 3 → ℝ⁷)](results/gromov-local-embeddings/) | ✅ |
| [De Leo · Formal homotopy classes on Tⁿ (all n ≥ 3)](results/de-leo-formal-homotopy-classes/) | ✅ | [Chatterjee 5.1 · 4D SU(2) radial-limit refutation](ym/lean/MassGap/PlaquetteDecay/) | ✅ |
| [De Leo · Cross-free maps (2,3) & (3,3)](results/de-leo-cross-free-odd-tori/) | ✅ | [Gromov 77 · Hilbert-cube multiplicity (q > s)](results/gromov-77-multiplicity/) | ✅ |

## Methods & Yang–Mills program

| Framework / route | Lean | Framework / route | Lean |
| :--- | :---: | :--- | :---: |
| [Yang–Mills · Pinned Wightman & Clay reductions](ym/main/) | 🟡 | [Quantum rigidity, flexibility & dynamical GTG (dGTG)](quantum/) | ✅ |
| [Yang–Mills · Coupling-flow strain & SU(2) Wilson flow](ym/lean/MassGap/Compensation/) | 🟡 | [Formal-adjoint multiplier skip & Nash–Moser engine](methods/) | ✅ |
| [Yang–Mills · B₄ clover shear & IR-CFT obstructions](ym/lean/MassGap/RotationShear/) | 🟡 | [Smooth all-points von Kármán / Monge–Ampère](results/gromov-higher-order-pde/) | ✅ |
| [Yang–Mills · Scale-anomaly shield & integrated Wilson flow](ym/lean/MassGap/ScaleAnomaly/) | 🟡 | [Einstein shrinking-ball cost & Borsuk–Ulam obstruction](constraints/) | ✅ |
| [Yang–Mills · Odd-slab dGTG, Balaban & all-group track](ym/lean/MassGap/QuantumRigidity/) | 🟡 | [Reverse Burnett beyond U(1) · Linearized TT & separation](results/huneau-luk-reverse-burnett/) | 🟡 |
| Yang–Mills · [Literal 4D SU(2) mass gap (β ≤ 31/100, 22.3× past 1/72)](results/ym-strong-coupling-gap/) | ✅ | Yang–Mills · [DP holonomy](results/ym-dp-holonomy/), [2nd-order Dual-Thomson AF](results/ym-dual-thomson-one-loop/) & [Peierls UV gap](results/ym-small-field-peierls/) | 🟡 |
| Yang–Mills · 4D SU(2) [3D-cube](results/ym-su2-cube-dobrushin/) & [plaquette](results/ym-su2-plaquette-dobrushin/) block Dobrushin (abstract) | 🟡 | | |

---

## License & citation

Licensed under the **MIT License** ([LICENSE](LICENSE)). Third-party Apache-2.0 specification modules under [ym/main/ClayStatement](ym/main/ClayStatement/) retain their original `LICENSE` and `NOTICE`.

If you reuse mathematical results, formalizations, frameworks, or theory building from this repository (including dGTG, quantum rigidity & flexibility, coupling-flow strain, or formalized proofs), please credit **Adam Betka** ([adambetka.com](https://adambetka.com/) · [X @lowgmath](https://x.com/lowgmath)) and cite via [CITATION.cff](CITATION.cff) (or GitHub's **Cite this repository**).
