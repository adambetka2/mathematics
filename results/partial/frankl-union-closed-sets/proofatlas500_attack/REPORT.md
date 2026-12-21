# Reconstructed ProofAtlas500 Full-Resolution Follow-Up — Frankl Union-Closed Sets (#301)

Reconstructed verbatim from Neon's ProofAtlas500 campaign (`b73579f6` + subagent `1eb37da8`).

## Key Findings (Beyond Existing Literature Formalization in `lean/frankl_union_closed/`)

1. **Dual-Horn Cylinder Carving Formulation:**
   Every finite union-closed family $\mathcal{F} \subseteq 2^{[n]}$ ($\emptyset \in \mathcal{F}$) has complement $D = 2^{[n]} \setminus \mathcal{F} = \bigcup_{(b,A) \in \mathcal{C}} C(b,A)$ where $C(b,A) = \{S : b \in S,\, S \cap A = \emptyset\}$ ($A \neq \emptyset$). Frankl's conjecture ($p=1/2$) is equivalent to $\exists x \in \bigcup \mathcal{F}$ with $\sum_{S \in D} (2\cdot\mathbf{1}_{x \in S} - 1) \le 0$.
   - Every single cylinder has average size $(n+1-|A|)/2 \le n/2$, forcing counterexamples to overlap many cylinders sharing the same head $b$ without triggering cyclic implications that delete small sets.
2. **C++ Adversarial & Algebraic Search ($|U| = 13\dots 21$, beyond Vučković–Živković $|U| \le 12$):**
   - Tested $PG(2,q)$ ($q=2,3,4$), $STS(13)$ (`0.5977`), $AG(2,4)$, $\mathbb{F}_2^4$, Paley QR ($p=13,17,19$), cyclic single-orbit families ($n=13..19$, min `0.5882`), cyclic dual-Horn families ($n=13..16$, `0.5386..0.5422`), and multi-million-step SA (general dual-Horn hit `0.500000` / `0.500244`; separating `min_sz >= 3` stayed at `0.6804..0.7021`). Zero violations below `0.500`.

## Reconstructed C++ Engines
- `frankl_hunt.cpp`, `frankl_dual_horn.cpp`, `frankl_deep.cpp`
