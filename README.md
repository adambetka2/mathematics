# Differential geometry, nonlinear PDEs, and Yang–Mills

Having some time during Christmas break, I've decided to pursue some open conjectures in differential geometry, non linear PDEs, gromov (hehe) and well, see if I can be smart enough to challenge the mother of all physical mysteries in mathematics - YM mass gap. Search is heavily guided by me, a human in a human pants, but most of the ideas and proving is of course done by the models: astra 6.3, neon, and fable. Whatever SoTa is available for a mere peasant like me.

## Results

Fully verified resolutions of previously open problems from the published literature. Read down the left half, then the right.

| Topic | Lean | Topic | Lean |
| :--- | :---: | :--- | :---: |
| [Kaul–Mudrock Q7 · DP coloring disproof](conjectures/solved/kaul-mudrock-dp-coloring/) | ✅ | [Chatterjee 5.1 · 4D SU(2) radial-limit refutation](yang-mills/lean/MassGap/PlaquetteDecay/) | ✅ |
| [Gromov 55 · Elliptic surfaces (disproved on Bolza)](conjectures/solved/gromov-55-elliptic-surfaces-bolza/) | ✅ | [Gromov 60 · Entire polynomial Nash twist (p ≥ 2)](conjectures/solved/gromov-60-entire-nash-twist/) | ✅ |
| [De Leo · k-free maps on T² (all k ≥ 7)](conjectures/solved/de-leo-k-free-tori/) | ✅ | [k-Fold](conjectures/solved/dp-kfold-color-functions/) & [Hypergraph](conjectures/solved/dp-hypergraph-color-functions/) DP color functions (k ≥ 1, r ≥ 3 non-poly) | ✅ |
| [Gromov 45 · Entire differential powers (p ≥ 2)](conjectures/solved/gromov-45-entire-differential-powers/) | ✅ | [Duhamel–Cazenave spectral corpus (31/31 inequalities & controls)](conjectures/solved/duhamel-cazenave-spectral-graphs/) | ✅ |
| [De Leo · Formal homotopy classes on Tⁿ (all n ≥ 3)](conjectures/solved/de-leo-formal-homotopy-classes/) | ✅ | [De Leo · Cross-free maps (2,3) & (3,3)](conjectures/solved/de-leo-cross-free-odd-tori/) | ✅ |
| [Gromov 44 · Smooth and analytic minimum on the plane](conjectures/solved/gromov-44-minimum-power-width/PROOF.md) | ✅ | [Gromov 59 · Polynomial and entire weighted powers (p ≥ 3)](conjectures/solved/gromov-59-weighted-differential-powers/PROOF.md) | ✅ |

## Methods & Yang–Mills program

| Framework / route | Lean | Framework / route | Lean |
| :--- | :---: | :--- | :---: |
| Yang–Mills · [4D SU(2) lattice gap, uniform in the volume, for β ≤ 0.34](yang-mills/proofs/cube-gap/) | ✅ | [Einstein shrinking-ball cost & Borsuk–Ulam obstruction](frameworks/constraints/) | ✅ |
| [Formal-adjoint multiplier skip & Nash–Moser engine](frameworks/methods/) | ✅ | | |

---

## License & citation

Licensed under the **MIT License** ([LICENSE](LICENSE)). Third-party Apache-2.0 specification modules under [yang-mills/statement/clay-statement](yang-mills/statement/clay-statement/) retain their original `LICENSE` and `NOTICE`.

If you reuse mathematical results, formalizations, frameworks, or theory building from this repository (including dGTG, quantum rigidity & flexibility, coupling-flow strain, or formalized proofs), please credit **Adam Betka** ([adambetka.com](https://adambetka.com/) · [X @lowgmath](https://x.com/lowgmath)) and cite via [CITATION.cff](CITATION.cff) (or GitHub's **Cite this repository**).
