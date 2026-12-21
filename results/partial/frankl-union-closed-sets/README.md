# Frankl's Union-Closed Sets Conjecture (ProofAtlas Open Problem #301)

**Target Problem (`problem.frankl-union-closed-sets-conjecture`, Frankl 1979 — OPEN):**
For every finite union-closed family $\mathcal{F}$ of finite sets containing at least one nonempty set ($\mathcal{F} \neq \emptyset$ and $\mathcal{F} \neq \{\emptyset\}$), does there exist an element $a$ belonging to at least $\frac{1}{2}|\mathcal{F}|$ sets of $\mathcal{F}$?

This package provides a self-contained, 100% formally verified Lean 4 formalization of:
1. The **exact golden-ratio binary entropy inequality** of Alweiss–Huang–Sellke (2022) and Boppana (2023) via a pure 1-variable analytic proof (zero numerical grids),
2. A reusable **finite Shannon entropy toolkit** over `Fintype` probability distributions (chain rule, support upper bound, conditioning reduces entropy / data processing, binary coordinate chain rule),
3. The unconditional **Gilmer–Alweiss–Huang–Sellke–Chase–Lovett–Sawin–Boppana breakthrough theorem** proving the abundance threshold
   $$p \ge \frac{3 - \sqrt{5}}{2} = 1 - \frac{1}{\varphi} \approx 0.381966$$
   for *all* nontrivial finite union-closed families, and
4. The **exact $p = \frac{1}{2}$ conjecture** across classical structural classes (singletons, pairs, small universes $|U| \le 5$, small families $|\mathcal{F}| \le 4$, chains, ideals, filters, complement-closed families, powersets) together with **exact sharpness** of $\frac{1}{2}$.

---

## Formally Verified Theorems (Lean 4)

All results are proved unconditionally under `-DwarningAsError=true` with zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

| Module | Main Exported Theorems | Mathematical Statement |
| --- | --- | --- |
| `statement.lean` | `UnionClosed`, `NontrivialUnionClosed`, `HasAbundantElement`, `FranklConjecture`, `nontrivialUnionClosed_iff_ne_singleton_empty`, `sum_countElem_eq_sum_card`, `biUnion_mem_of_unionClosed`, `hasAbundantElement_one_of_card_eq_one` | Problem definitions, equivalence $\mathcal{F} \neq \emptyset, \{\emptyset\}$, double counting $\sum_{a \in U}\operatorname{count}(a) = \sum_{S \in \mathcal{F}}|S|$, full universe union $U \in \mathcal{F}$, and $|\mathcal{F}| = 1$ base case. |
| `boppana.lean` | `boppana_ineq` | For all $u, v \in [0, 1]$, $\frac{\varphi}{2}\big(u\,h(v) + v\,h(u)\big) \le h(uv)$, where $\varphi = \frac{1+\sqrt{5}}{2}$ and $h(x) = -x\ln x - (1-x)\ln(1-x)$. |
| `entropy.lean` | `ent_nonneg`, `ent_le_log_card`, `ent_uniformDist`, `rvEnt_pair_eq_add_condEnt`, `condEnt_le_condEnt_comp`, `rvEnt_fin_bool_eq_sum_condEnt`, `rvEnt_or_ge_sum_phi_condEnt`, **`frankl_golden_ratio_bound`**, `frankl_bound_38_percent`, `frankl_bound_3819` | Finite Shannon entropy library, i.i.d. union entropy bound $\sum_i \varphi(1 - \mathbb{P}(A_i=1))H(A_i\mid A_{<i}) \le H(A\vee B)$, and **unconditional threshold $\frac{3-\sqrt{5}}{2}$** (with rational corollaries $38/100$ and $3819/10000$) for every nontrivial finite union-closed family. |
| `exact_half.lean` | `frankl_singleton_bound`, `frankl_of_mem_singleton`, `frankl_pair_sum_bound`, `frankl_of_mem_pair`, `frankl_of_average_size`, `frankl_of_card_univ_le_five`, `frankl_of_card_univ_le_four`, `frankl_of_card_le_four`, `frankl_chain_count_bound`, `frankl_of_chain`, `frankl_of_downward_closed`, `frankl_of_upward_closed`, `frankl_of_closed_under_compl`, `frankl_of_powerset`, `frankl_half_is_sharp`, `nontrivialUnionClosed_insert_empty`, `hasAbundantElement_of_insert_empty` | Exact $p = \frac{1}{2}$ Frankl conjecture for singletons, 2-sets (Sarvate–Renaud / Poonen bound $|F| \le \operatorname{count}(a) + \operatorname{count}(b)$), universes $|U| \le 5$ (and $|U| \le 4$), families $|\mathcal{F}| \le 4$, chains, ideals, filters, complement-closed families, powersets, empty-set insertion reduction, and sharpness of $p = \frac{1}{2}$ witnessed by $\{\emptyset, \{0\}\}$. |
| `audit.lean` | Axiom audit & public signature checks | Asserts clean types of the exported theorems and runs `#print axioms` on every exported theorem. |

---

## Proof Architecture Highlights

### 1. Exact Zero-Grid Analytic Proof of `boppana_ineq` (`boppana.lean`)
- Boundary cases $u \in \{0, 1\}$ or $v \in \{0, 1\}$ follow immediately from $h(0) = h(1) = 0$ and $\frac{\varphi}{2} < 1$.
- On $(0, 1)^2$, changing variables to $x = -\ln u > 0$, $y = -\ln v > 0$ and defining $f(x) = e^x h(e^{-x}) = x - (e^x - 1)\ln(1 - e^{-x})$ transforms the inequality into $\frac{\varphi}{2}(f(x) + f(y)) \le f(x + y)$.
- Direct differentiation gives $f'(x) = -e^x \ln(1 - e^{-x})$ and $f''(x) = -e^x\ln(1 - e^{-x}) - \frac{1}{1 - e^{-x}} \le 0$ (from $\ln w \le w - 1$ at $w = (1 - e^{-x})^{-1}$), so $f$ is concave on $(0, \infty)$ and $f(x) + f(y) \le 2 f(\frac{x+y}{2})$.
- This reduces the 2-variable inequality to $g(z) := f(2z) - \varphi f(z) \ge 0$ for $z > 0$, with $g(\ln\varphi) = 0$, $\lim_{z\to 0^+} g(z) = 0$, and $g'(z) = e^{2z}\psi(e^{-z})$ where $\psi(t) = (\varphi t - 2)\ln(1 - t) - 2\ln(1 + t)$.
- The exact derivative identity $\psi'(1/\varphi) = -2\varphi\ln\varphi + (3 - \varphi)$ is proved strictly negative via the elementary Padé bound $\frac{2(u-1)}{u+1} \le \ln u$ ($u \ge 1$), giving $\psi'(1/\varphi) \le -\frac{\sqrt{5}-2}{\varphi} < 0$ with zero numerical approximation.
- The cubic numerator $P(t) = (4 - 2\varphi) - 3\varphi t + 4t^2 + \varphi t^3$ of $\psi''(t)$ is strictly convex on $[0, 1]$ with $P(0) > 0$, $P(1/2) < 0$, $P(1/\varphi) < 0$, $P(1) > 0$, determining the exact sign profile of $\psi$ on $(0, 1)$ and proving $g(z) \ge 0$ everywhere on $(0, \infty)$.

### 2. Entropy Amplification Proof of `frankl_golden_ratio_bound` (`entropy.lean`)
- Embed $\mathcal{F}$ (for $|\mathcal{F}| \ge 2$) injectively into $\{0, 1\}^n$ where $n = |\bigcup \mathcal{F}|$, obtaining an OR-closed family $G$ with $|G| = |\mathcal{F}|$.
- For independent uniform draws $A, B \sim \operatorname{Unif}(G)$, $A \vee B$ is supported on $G$, so $H(A \vee B) \le \ln|G| = H(A)$.
- By the binary coordinate chain rule, data processing ($H((A \vee B)_i \mid (A \vee B)_{<i}) \ge H((A \vee B)_i \mid A_{<i}, B_{<i})$), independence factorization, and `boppana_ineq`,
  $$\ln|G| \ge H(A \vee B) \ge \sum_{i=1}^n \varphi(1 - p_i) H(A_i \mid A_{<i}) \ge \varphi(1 - p_{\max}) \ln|G|.$$
- Dividing by $\ln|G| > 0$ yields $p_{\max} \ge 1 - \frac{1}{\varphi} = \frac{3 - \sqrt{5}}{2}$.

---

## Literature References

- **P. Frankl (1979):** Conjecture on union-closed families of sets (ProofAtlas Open Problem #301).
- **D. G. Sarvate and J.-C. Renaud (1989):** *On the union-closed sets conjecture*, Ars Combinatoria 27, 149–153.
- **B. Poonen (1992):** *Union-closed families*, J. Combin. Theory Ser. A 59(2), 253–268.
- **J. Gilmer (2022):** *A constant lower bound for the union-closed sets conjecture*, arXiv:2211.09055.
- **R. Alweiss, B. Huang, and M. Sellke (2022):** *Improved lower bound for the union-closed sets conjecture*, arXiv:2211.11731.
- **Z. Chase and S. Lovett (2022):** *Approximate union closed conjecture*, arXiv:2211.11689.
- **W. Sawin (2022):** *An improved lower bound for the union-closed sets conjecture*, arXiv:2211.11504.
- **R. B. Boppana (2023):** *A useful inequality for the union-closed sets conjecture*, arXiv:2301.09664.
