# Differential geometry, nonlinear PDEs, and Yang–Mills

Having some time during Christmas break, I've decided to pursue some open conjectures in differential geometry, non linear PDEs, gromov (hehe) and well, see if I can be smart enough to challenge the mother of all physical mysteries in mathematics - YM mass gap. Search is heavily guided by me, a human in a human pants, but most of the proving is of course done by the models: astra 6.3, neon, and fable. Whatever SoTa is available for a mere peasant like me.

✅ Fully Lean-verified

| Folder | What is in it |
| --- | --- |
| [yang-mills](yang-mills/) | Everything on Yang–Mills: the Lean library, the [proofs](yang-mills/proofs/), experiments, data and the compute engine |
| [conjectures/solved](conjectures/solved/) | Published problems settled in full |
| [conjectures/partial](conjectures/partial/) | Partial results, and Lean proofs of theorems that others published first |
| [frameworks](frameworks/) | Methods used in several proofs |
| [lean](lean/) | The list of everything the build checks |
| [scripts](scripts/) | Tools that run and verify the checks |

## Results

Fully verified resolutions of previously open problems from the published literature. Read down the left half, then the right.

| Topic | Lean | Topic | Lean |
| :--- | :---: | :--- | :---: |
| [Kaul–Mudrock Q7 · DP coloring disproof](conjectures/solved/kaul-mudrock-dp-coloring/) | ✅ | [Chatterjee 5.1 · 4D SU(2) radial-limit refutation](yang-mills/lean/MassGap/PlaquetteDecay/) | ✅ |
| [Gromov 55 · Elliptic surfaces (disproved on Bolza)](conjectures/solved/gromov-55-elliptic-surfaces-bolza/) | ✅ | [Gromov 60 · Entire polynomial Nash twist (p ≥ 2)](conjectures/solved/gromov-60-entire-nash-twist/) | ✅ |
| [De Leo · k-free maps on T² (all k ≥ 7)](conjectures/solved/de-leo-k-free-tori/) | ✅ | [k-Fold](conjectures/solved/dp-kfold-color-functions/) & [Hypergraph](conjectures/solved/dp-hypergraph-color-functions/) DP color functions (k ≥ 1, r ≥ 3 non-poly) | ✅ |
| [Gromov 45 · Entire differential powers (p ≥ 2)](conjectures/solved/gromov-45-entire-differential-powers/) | ✅ | [Duhamel–Cazenave spectral corpus (31/31 inequalities & controls)](conjectures/solved/duhamel-cazenave-spectral-graphs/) | ✅ |
| [De Leo · Formal homotopy classes on Tⁿ (all n ≥ 3)](conjectures/solved/de-leo-formal-homotopy-classes/) | ✅ | [De Leo · Cross-free maps (2,3) & (3,3)](conjectures/solved/de-leo-cross-free-odd-tori/) | ✅ |

## Methods & Yang–Mills program

| Framework / route | Lean | Framework / route | Lean |
| :--- | :---: | :--- | :---: |
| Yang–Mills · [4D SU(2) lattice gap, uniform in the volume, for β ≤ 0.34](yang-mills/proofs/cube-gap/) | ✅ | [Einstein shrinking-ball cost & Borsuk–Ulam obstruction](frameworks/constraints/) | ✅ |
| [Formal-adjoint multiplier skip & Nash–Moser engine](frameworks/methods/) | ✅ | | |

## Catalogue

Every project folder has a `PROOF.md` that explains the result and a `lean` folder with the proof. `lake build Results` builds the libraries that [All.lean](lean/All.lean) imports, and folders with a `verify.sh` replay their kernel check with `sh <folder>/verify.sh`.

| Proof | Folder |
| --- | --- |
| [A DP color function that is not eventually polynomial](conjectures/solved/kaul-mudrock-dp-coloring/PROOF.md) | [kaul-mudrock-dp-coloring](conjectures/solved/kaul-mudrock-dp-coloring/) |
| [No elliptic immersion of the Bolza surface in four-space](conjectures/solved/gromov-55-elliptic-surfaces-bolza/PROOF.md) | [gromov-55-elliptic-surfaces-bolza](conjectures/solved/gromov-55-elliptic-surfaces-bolza/) |
| [Critical k-free maps of the two-torus](conjectures/solved/de-leo-k-free-tori/PROOF.md) | [de-leo-k-free-tori](conjectures/solved/de-leo-k-free-tori/) |
| [Entire differential powers](conjectures/solved/gromov-45-entire-differential-powers/PROOF.md) | [gromov-45-entire-differential-powers](conjectures/solved/gromov-45-entire-differential-powers/) |
| [Formal homotopy classes of free maps on tori](conjectures/solved/de-leo-formal-homotopy-classes/PROOF.md) | [de-leo-formal-homotopy-classes](conjectures/solved/de-leo-formal-homotopy-classes/) |
| [Strong-coupling mass gap for four-dimensional SU(2) lattice gauge theory](yang-mills/proofs/strong-coupling-gap/PROOF.md) | [strong-coupling-gap](yang-mills/proofs/strong-coupling-gap/) |
| [Transfer matrix gap for SU(2) lattice gauge theory up to β = 0.34](yang-mills/proofs/cube-gap/PROOF.md) | [cube-gap](yang-mills/proofs/cube-gap/) |
| [Entire Nash twists for diagonal forms](conjectures/solved/gromov-60-entire-nash-twist/PROOF.md) | [gromov-60-entire-nash-twist](conjectures/solved/gromov-60-entire-nash-twist/) |
| [Multifold DP color functions](conjectures/solved/dp-kfold-color-functions/PROOF.md) | [dp-kfold-color-functions](conjectures/solved/dp-kfold-color-functions/) |
| [DP color functions of uniform hypergraphs](conjectures/solved/dp-hypergraph-color-functions/PROOF.md) | [dp-hypergraph-color-functions](conjectures/solved/dp-hypergraph-color-functions/) |
| [Smooth correction of von Kármán strains on compact regions](conjectures/solved/lewicka-von-karman-strain-flexibility/PROOF.md) | [lewicka-von-karman-strain-flexibility](conjectures/solved/lewicka-von-karman-strain-flexibility/) |
| [Adjacency rank, Randić index and spectral radius](conjectures/solved/duhamel-cazenave-spectral-graphs/PROOF.md) | [duhamel-cazenave-spectral-graphs](conjectures/solved/duhamel-cazenave-spectral-graphs/) |
| [Cross-free maps on two three-tori](conjectures/solved/de-leo-cross-free-odd-tori/PROOF.md) | [de-leo-cross-free-odd-tori](conjectures/solved/de-leo-cross-free-odd-tori/) |

---

## License & citation

Licensed under the **MIT License** ([LICENSE](LICENSE)). Third-party Apache-2.0 specification modules under [yang-mills/statement/clay-statement](yang-mills/statement/clay-statement/) retain their original `LICENSE` and `NOTICE`.

If you reuse mathematical results, formalizations, frameworks, or theory building from this repository (including dGTG, quantum rigidity & flexibility, coupling-flow strain, or formalized proofs), please credit **Adam Betka** ([adambetka.com](https://adambetka.com/) · [X @lowgmath](https://x.com/lowgmath)) and cite via [CITATION.cff](CITATION.cff) (or GitHub's **Cite this repository**).
