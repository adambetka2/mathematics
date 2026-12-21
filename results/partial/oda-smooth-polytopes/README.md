# ProofAtlas #164 — Oda's Conjecture for Smooth Lattice Polytopes (Reconstructed Partial Attack)

- **ProofAtlas ID:** `#164` — Every smooth lattice polytope $P \subset \mathbb{R}^d$ has the integer decomposition property (IDP: every lattice point in $kP$ is a sum of $k$ lattice points in $P$).
- **Origin & Status:** Reconstructed verbatim from Neon's deleted `.scratch/oda164/` directory in `b73579f6` (steps 2499–2540). **Partial** (smooth fan + Bott-tower + blowup + flop/flip + Cayley pair IDP search in $d = 3..6$).

## Key Results
- Positive control: Reeve 3D simplex ($r=2$, non-smooth) cleanly caught missing point `(1,1,1) ∈ 2P \ (P+P)`.
- Smooth minimal-ample polytopes tested via flips: `176` in $d=3$ (`735` flips), `154` in $d=4$ (`417` flips), `104` in $d=5$ (`158` flips) — **100% IDP**.
- Smooth resolutions of Reeve 3D simplices ($r=2..5$) + Cayley ample pairs $(P_0, P_1)$ sharing the same smooth normal fan (base $d=3$: `89` pairs across `150` fans; base $d=4$: `30` pairs across `100` fans) + small-twist Bott+blowup+flip towers (`36` pairs + `1` triple across `2,752` flips) — **100% IDP**.

## Reconstructed Code (`experiments/`)
`oda_hunt.py`, `cayley_pair_hunt.py`, `oda_deep_456.py`, `oda_slice_45.py`, `small_twist_bott_flip.sh`.
