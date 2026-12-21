# Sample Compression Conjecture (#212): Unordered-Multiset Hedge Lemma & Product-Class Constant-Slack Obstruction

**ProofAtlas target:** `#212` — Sample Compression Conjecture (Littlestone–Warmuth 1986): every concept class of VC dimension $d$ admits a sample compression scheme of size $O(d)$.

**Status:** Partial results (two new structural improvements + one sharp obstruction to recursive constant-slack amplification). Does **not** resolve the full $O(d)$ conjecture; in fact, together with Hanneke–Shaeiri (`arXiv:2612.23478v1`, Dec 15, 2026), our obstruction clarifies why preference-based `Pool(W)` schemes of the Cai–Cogentic type (`arXiv:2611.25011v1`, Nov 18, 2026) cannot reach $O(d)$ without a non-stable / non-preference reconstruction mechanism.

---

## 1. Theorem 1 — Unordered-Multiset Exponential-Weights (Greedy Hedge) Reconstruction Lemma

### Statement
Let $\mathcal{P}$ be a finite concept pool on a domain $X$, let $c^* \in \mathcal{P}$ be the target concept, and fix a decay factor $\beta \in (0, 1)$ and error threshold $\delta \in (0, 1)$ with $(1-\beta)\delta < 1$. For any **unordered multiset** $U$ of points in $X$, define the mistake count and unnormalized exponential weight
$$E_U(c) := \sum_{x \in U} \mathbf{1}[c(x) \neq c^*(x)], \qquad w_U(c) := \beta^{E_U(c)}, \qquad Z(U) := \sum_{c \in \mathcal{P}} w_U(c),$$
and the normalized distribution $p_U(c) := w_U(c) / Z(U)$.

Suppose $x_0, x_1, \dots, x_{T-1} \in X$ is any sequence of points such that, letting $U_t := \{x_0, \dots, x_{t-1}\}$ (as a multiset), every chosen point $x_t$ satisfies
$$\mathbb{P}_{c \sim p_{U_t}}[c(x_t) \neq c^*(x_t)] \ge \delta.$$
Then:
1. **Exponential potential bound:**
   $$1 \le \bigl(1 - (1 - \beta)\delta\bigr)^T |\mathcal{P}|.$$
2. **Logarithmic sample bound:**
   $$T \le \frac{\ln |\mathcal{P}|}{-\ln\bigl(1 - (1 - \beta)\delta\bigr)}.$$
   In particular, for $\beta = 1/3$ and $\delta = 1/6$ (constant-slack regime), $-\ln(8/9) > 0.1177$, giving $T \le 8.5 \ln |\mathcal{P}|$; for $\beta = 1/3$ and $\delta = 1/4$, $-\ln(5/6) > 0.1823$, giving $T \le 5.49 \ln |\mathcal{P}|$.
3. **Zero ordering / zero side-bit overhead:** Because $w_U(c)$ depends strictly on the unordered multiset $U$ (invariant under every permutation of $(x_0, \dots, x_{T-1})$), reconstruction requires **no sequence ordering and no $\log d$ side bits** whenever $|\mathcal{P}| \le 2^{O(d)}$.
4. **Zero-error deterministic weighted majority (for $\delta \le 1/2$):** Once no point $x \in W$ satisfies $\mathbb{P}_{c \sim p_U}[c(x) \neq c^*(x)] \ge \delta$ with $\delta \le 1/2$, the deterministic order-independent weighted majority
   $$\widehat{c}_U(x) := \mathbf{1}\!\left[\sum_{c \in \mathcal{P} : c(x)=1} w_U(c) > \sum_{c \in \mathcal{P} : c(x)=0} w_U(c)\right]$$
   satisfies $\widehat{c}_U(x) = c^*(x)$ for **every** $x \in W$.

### Proof
Since $c^* \in \mathcal{P}$ makes zero mistakes on every multiset $U$, we have $E_U(c^*) = 0$ and $w_U(c^*) = \beta^0 = 1$. Every weight is nonnegative ($\beta > 0$), so $Z(U) \ge w_U(c^*) = 1$ for all $U$, while $Z(\emptyset) = |\mathcal{P}|$.

At step $t$, inserting $x_t$ into $U_t$ increments $E(c)$ by $1$ if $c(x_t) \neq c^*(x_t)$ (multiplying $w_{U_t}(c)$ by $\beta$, a drop of $(1-\beta) w_{U_t}(c)$) and leaves $E(c)$ unchanged otherwise. Summing over $c \in \mathcal{P}$ yields the exact drop identity
$$Z(U_{t+1}) = Z(U_t) - (1 - \beta) \sum_{c \in \mathcal{P} : c(x_t) \neq c^*(x_t)} w_{U_t}(c) = Z(U_t)\Bigl(1 - (1-\beta)\,\mathbb{P}_{c \sim p_{U_t}}[c(x_t) \neq c^*(x_t)]\Bigr).$$
By hypothesis $\mathbb{P}_{c \sim p_{U_t}}[c(x_t) \neq c^*(x_t)] \ge \delta$, so $Z(U_{t+1}) \le (1 - (1-\beta)\delta) Z(U_t)$. Inducting from $t = 0$ to $T$ gives
$$1 \le Z(U_T) \le (1 - (1-\beta)\delta)^T Z(\emptyset) = (1 - (1-\beta)\delta)^T |\mathcal{P}|.$$
Taking logarithms and dividing by $-\ln(1 - (1-\beta)\delta) > 0$ yields $T \le \frac{\ln |\mathcal{P}|}{-\ln(1-(1-\beta)\delta)}$.

Permutation invariance is immediate because $E_U(c)$ is a sum over the multiset $U$. Finally, if at termination $\sum_{c : c(x) \neq c^*(x)} w_U(c) < \frac{1}{2} Z(U)$, then since $\sum_{c : c(x) = c^*(x)} w_U(c) + \sum_{c : c(x) \neq c^*(x)} w_U(c) = Z(U)$, the weight supporting $c^*(x)$ strictly exceeds the weight supporting $\neg c^*(x)$, so $\widehat{c}_U(x) = c^*(x)$. $\square$

### Consequence for Constant-Slack Termination
In the Cai–Cogentic framework (`arXiv:2611.25011v1`), running the termination test at a fixed constant slack (e.g. $\delta_{\mathrm{term}} = 1/24$) replaces the final $(\delta/2)$-net of size $O(d^2 \log^2 d)$ by a constant-slack net of size $O(d)$, and replaces ordered MWU averaging by the unordered-multiset Hedge rule above whenever $|\mathcal{P}(W)| \le 2^{O(d)}$.

---

## 2. Theorem 2 — Exact VC-3 Product-Class Obstruction to Constant-Slack Recursion

A natural attempt to push `arXiv:2611.25011v1` from $O(d^2 \log^2 d)$ down to $O(d)$ is to maintain a constant error slack $\delta = O(1)$ (e.g., $\delta = 1/16$) across recursive rounds of cell-splitting on `Pool(W)`. We prove by an explicit VC-3 finite product class that constant slack is **not** preserved even across a single split: the conditional disagreement jumps discontinuously from $\delta$ to $1/2$ regardless of how small $\delta > 0$ is.

### Statement
Let $X = \mathrm{Fin}\,3 \times \mathrm{Fin}\,2$ (three disjoint blocks of two points each), and let
$$\mathcal{C} := \{\emptyset\} \cup \bigl(\mathrm{Fin}\,2 \times \mathrm{Fin}\,2 \times \mathrm{Fin}\,2\bigr)$$
where `none` evaluates to `false` everywhere, and `some (a, b, c)` evaluates to `true` on `(0, j)` iff $j = a$, on `(1, j)` iff $j = b$, and on `(2, j)` iff $j = c$.

1. **VC dimension $\le 3$:** No 4-element subset $S \subseteq X$ is shattered by $\mathcal{C}$.
2. **Exact global $\delta$-error:** For every $\delta \in (0, 1/2)$, the probability distribution $\mu_\delta$ assigning mass $1 - 2\delta$ to $\emptyset$ and mass $\delta/4$ to each of the $8$ nonzero concepts in $\mathcal{C}$ satisfies
   $$\sum_{c \in \mathcal{C}} \mu_\delta(c) = 1 \qquad\text{and}\qquad \mathbb{P}_{c \sim \mu_\delta}[c(x) \neq \emptyset(x)] = \delta \quad \forall x \in X.$$
3. **Discontinuous single-split jump $\delta \mapsto 1/2$:** Conditioning $\mu_\delta$ on **any** single witness $w = (b, j) \in X$ taking value `true` yields a cell $C_w = \{c \in \mathcal{C} : c(w) = \mathrm{true}\}$ of mass $\mu_\delta(C_w) = \delta$ such that for **every** point $x = (b', j')$ in any other block $b' \neq b$,
   $$\mathbb{P}_{c \sim \mu_\delta}\bigl[c(x) = \mathrm{true} \mid c(w) = \mathrm{true}\bigr] = \frac{\delta/2}{\delta} = \frac{1}{2}.$$

### Proof
1. Any $S \subseteq \mathrm{Fin}\,3 \times \mathrm{Fin}\,2$ with $|S| \ge 4$ must, by the pigeonhole principle on the first coordinate $\mathrm{Fin}\,3$, contain two distinct points $(b, j_1), (b, j_2)$ in the same block $b$. Every concept in $\mathcal{C}$ evaluates to `true` on at most one point per block, so the all-`true` labeling on $S$ cannot be realized; hence $S$ is not shattered.
2. Total mass is $(1 - 2\delta) + 8 \cdot (\delta/4) = 1$. For any $x = (b, j)$, exactly $4$ of the $8$ nonzero concepts have coordinate $b$ equal to $j$, so $\mathbb{P}_{c \sim \mu_\delta}[c(x) = \mathrm{true}] = 4 \cdot (\delta/4) = \delta$.
3. For any $w = (b, j)$ and $x = (b', j')$ with $b' \neq b$, the empty concept $\emptyset$ does not belong to $C_w$, and exactly $2$ of the $8$ nonzero concepts match both coordinate $b$ to $j$ and coordinate $b'$ to $j'$. Hence $\mu_\delta(C_w \cap \{c(x)=\mathrm{true}\}) = 2 \cdot (\delta/4) = \delta/2$, giving conditional probability $(\delta/2)/\delta = 1/2$. $\square$

### Relation to the Dec 2026 $\Omega(d^2)$ Preference-Based Barrier
This elementary 1-step amplification mechanism aligns with the general theorem of Hanneke & Shaeiri (`arXiv:2612.23478v1`, Dec 15, 2026), who constructed VC-$d$ classes with fractional teaching dimension $\tilde\Omega(d^2)$ and proved that preference-based reconstruction (`min_< C_tau`) requires $2^{\Omega(d^2)}$ orderings to achieve $O(d)$ size. Overcoming $\Omega(d^2)$ therefore requires fundamentally **non-stable / non-preference** compression schemes.
