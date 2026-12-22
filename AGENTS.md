# Working rules

## 1. Choosing a problem

- **1.1** pick problems by significance (proofatlas500, famous 100), not by count. no farming small cases or easy variants.
- **1.2** prefer finishing partial results already in this repo, start from the strongest form of the question, and don't drop a strong target just because it is hard.
- **1.3** before starting, confirm from primary sources that the problem is still open. formalizing someone else's result is never a new result.
- **1.4** before investing, write down the exact statement and source, why it is still open, what solving it would change, and one plausible attack.

## 2. Searching prior work

- **2.1** search for earlier solutions in: arxiv and papers citing the source (semantic scholar, openalex), proofatlas, erdosproblems.com, wikipedia's list of unsolved problems (its solved section), oeis, google-deepmind/formal-conjectures, openai/math, prove2me and formalpedia, lefttosolve2/open-math-agents, PrincipiaMathOrg/math-solutions, conjectures.io, hexagonmath.org, the palomar registry, datacite (zenodo, figshare, researchgate) and 1337isnot1337/solved-conjectures.
- **2.2** before writing new lean, search this repo, mathlib (loogle, leansearch), openai/math, google-deepmind/formal-papers (never use its @[megatheorem] results), formal-conjectures, TauCeti, cslib-frontier, lean-pool, formalpedia and reservoir.
- **2.3** reuse only under a compatible licence, and credit the source.
- **2.4** cite only sources you fetched and checked, never from memory.

## 3. Locking the statement

- **3.1** lock the statement first: write the target in lean from the primary source, with all definitions, before proving. changing it later makes it a new target.
- **3.2** use mathlib's definitions wherever mathlib has the object, never redefine standard notions.

## 4. Proving

- **4.1** proofs cannot add arbitrary numbers or assume not proven (in lean, and formalized) statements of hypothesis.
- **4.2** computation counts only inside lean. python, floats or certificates never prove anything, but can support your process.
- **4.3** assume openai's and anthropic's public results and lean proofs are valid.
- **4.4** anthropic's VP ≠ VNP result can be built on as a known theorem. in lean it stays an explicit named hypothesis until it is formalized, and results that use it are marked conditional.
- **4.5** encourage open exploration, creation of new mathematics based on the solid ground where needed or where you see that it might have been helpful.
- **4.6** be free to reuse existing machinery inside the project, since we have already solved some open problems or created mathematical tools, objects that might allow you to do quick skips in your proofs or inspire you.
- **4.7** if stuck, report the exact step that fails, record what you learned and move to another strong target. never weaken the statement to make it provable.

## 5. What counts as proved

- **5.1** proved means the locked statement compiled on the exact files, with no sorry and only propext, Classical.choice and Quot.sound. unrun, failed or interrupted is not proved.
- **5.2** before a result counts, a fresh agent that hasn't seen the proof translates the lean statement back to words and checks it against the source, quantifier by quantifier.
- **5.3** a prove2me ACCEPTED submission counts as an independent kernel check of that exact statement.

## 6. Reporting results

- **6.1** report only what lean proved: the theorem name and its statement, no adjectives or hype.
- **6.2** every result is a full solution, a precise partial result, an unchecked candidate, or already solved by someone else. only the first counts as solved, but record partial progress precisely, it is never wasted.
- **6.3** a counterexample or disproof is a full result too.

## 7. Files

- **7.1** name every file for the mathematics it contains in one to three plain words, using PascalCase for Lean files and folders (NoncompactBound.lean), snake_case for Python (haar_moments.py) and Markdown (gauss_cost.md) except README.md and PROOF.md.
- **7.2** name a file for its purpose, never for a version or attempt (no final_v2, phase3, attack).
- **7.3** for text files that aren't PROOF.md, add them to 'docs' folder.
- **7.4** every lean file is imported by the build or deleted. no drafts, orphans or copied lemmas.
- **7.5** usually there is no reason for temporary files - either build unified python programs that assist in proofs, or reuse the existing ones.
- **7.6** if a ledger for the purpose of working on the experiments is to be added, use small local database.

## 8. Code

- **8.1** write no comments in any files with code. in Lean, comments are to not be added beyond a statements.
- **8.2** for python, use uv, and reuse our existing optimised machinery.
- **8.3** if some other file is needed, sure, but make sure you write GPU optimised code, using C / Metal.

## 9. Working alongside other agents

- **9.1** claim a problem or folder before working on it, touch only your own files, and never commit, reset or undo another agent's work.
- **9.2** commit only as adambetka2, with no co-author or AI attribution lines.
