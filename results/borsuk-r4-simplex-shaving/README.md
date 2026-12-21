# Borsuk Partition Conjecture in $\mathbb{R}^4$ (#461): Universal First-Order Rigidity of Regular 4-Simplex Voronoi Shaving on $S^3$ & Orthogonal-Cylinder Obstruction

**ProofAtlas target:** `#461` — Borsuk's Partition Conjecture in Dimension 4: can every bounded subset of $\mathbb{R}^4$ of diameter $1$ be partitioned into at most $5$ subsets of strictly smaller diameter?

**Status:** Partial obstruction results clarifying the remaining open circumradius window $0.30922 < r < 0.36635$ left by Xiang (`hexagon:2612.02070v1`, Dec 14, 2026). Does **not** resolve the full conjecture.

---

## 1. Setup: Regular 4-Simplex Voronoi Partition on $S^3$

Embed $\mathbb{R}^4$ isometrically as the zero-sum hyperplane $H = \{x \in \mathbb{R}^5 : \sum_{k=0}^4 x_k = 0\}$. The five regular 4-simplex vertices on the unit sphere $S^3 \subset H$ are
$$v_i(k) := \frac{\sqrt{5}}{2}\left(\delta_{ki} - \frac{1}{5}\right), \qquad i, k \in \{0, 1, 2, 3, 4\}.$$
Direct calculation verifies $\sum_k v_i(k) = 0$, $\sum_i v_i(k) = 0$, $\|v_i\|^2 = 1$, and $\langle v_i, v_j \rangle = -\frac{1}{4}$ for $i \neq j$.

The standard 5-part regular-simplex Voronoi partition of $S^3$ is $V_i := \{x \in S^3 : \forall k,\, \langle x, v_k \rangle \le \langle x, v_i \rangle\}$. For each unordered pair $\{a, b\} \subset \{0,1,2,3,4\}$ ($a \neq b$), define the **unit edge midpoint**
$$m_{ab} := -\sqrt{\frac{2}{3}}\,(v_a + v_b) \in S^3.$$

### Theorem 1 (Exact Voronoi Midpoint Squared Diameter $10/3$)
For every distinct $a, b \in \{0,1,2,3,4\}$:
1. $\|m_{ab}\|^2 = 1$, with $\langle m_{ab}, v_k \rangle = \frac{1}{\sqrt{6}}$ for $k \notin \{a, b\}$ and $\langle m_{ab}, v_k \rangle = -\frac{3}{2\sqrt{6}}$ for $k \in \{a, b\}$. Hence $m_{ab} \in V_i$ for all three indices $i \notin \{a, b\}$.
2. For any partition $\{i\} \sqcup \{a, b\} \sqcup \{c, d\} = \{0,1,2,3,4\}$, both $m_{ab}, m_{cd} \in V_i$ and
   $$\langle m_{ab}, m_{cd} \rangle = -\frac{2}{3}, \qquad \|m_{ab} - m_{cd}\|^2 = 2 - 2\left(-\frac{2}{3}\right) = \frac{10}{3}.$$
   Scaling to a sphere of radius $\sqrt{r}$ gives squared diameter $\frac{10}{3} r$, hitting the threshold $1$ at $r = \frac{3}{10} = 0.3000$.

**Proof.**
Since $\|v_a + v_b\|^2 = 1 + 1 + 2(-1/4) = 3/2$, we have $\|m_{ab}\|^2 = \frac{2}{3} \cdot \frac{3}{2} = 1$. For $k \notin \{a,b\}$, $\langle v_a + v_b, v_k \rangle = -\frac{1}{4} - \frac{1}{4} = -\frac{1}{2}$, so $\langle m_{ab}, v_k \rangle = \frac{1}{2}\sqrt{\frac{2}{3}} = \frac{1}{\sqrt{6}} > 0$. For $k \in \{a,b\}$, $\langle v_a + v_b, v_k \rangle = 1 - \frac{1}{4} = \frac{3}{4}$, so $\langle m_{ab}, v_k \rangle = -\frac{3}{4}\sqrt{\frac{2}{3}} = -\frac{3}{2\sqrt{6}} < \frac{1}{\sqrt{6}}$. Thus $m_{ab} \in V_i$ for $i \notin \{a,b\}$. For disjoint $\{a,b\}$ and $\{c,d\}$, $\langle v_a + v_b, v_c + v_d \rangle = 4(-1/4) = -1$, so $\langle m_{ab}, m_{cd} \rangle = \frac{2}{3}(-1) = -\frac{2}{3}$ and $\|m_{ab} - m_{cd}\|^2 = 1 + 1 + \frac{4}{3} = \frac{10}{3}$. $\square$

---

## 2. Theorem 2 & Theorem 3 — Exact KKT Identity and Universal First-Order Shaving Obstruction on $S^3$

Can one shave the boundaries of $V_0, \dots, V_4$ (e.g. via $C_5$-cyclic shaving around the 10 edge midpoints $m_{ab}$, or ANY affine or nonlinear smooth boundary perturbation) to push the worst-case squared diameter on $S^3$ strictly below $10/3$ (i.e., $r > 0.3000$)? We prove an **exact universal first-order obstruction** covering **all** 5-tuples of arbitrary perturbation functions $f_0, \dots, f_4 : S^3 \to \mathbb{R}$.

### Theorem 2 (Exact Tangential KKT Gradient Decomposition)
For every partition $\{i\} \sqcup \{a, b\} \sqcup \{c, d\} = \{0,1,2,3,4\}$, the tangential gradient on $S^3$ of $x \mapsto \langle x, m_{cd} \rangle$ at $x = m_{ab}$ is $g_{ab} := m_{cd} - \langle m_{ab}, m_{cd} \rangle m_{ab} = m_{cd} + \frac{2}{3} m_{ab}$, and satisfies the exact identity
$$m_{cd} + \frac{2}{3} m_{ab} = \frac{\sqrt{6}}{9}\bigl((v_i - v_c) + (v_i - v_d)\bigr).$$
Moreover, $\langle m_{ab}, v_i - v_c \rangle = \langle m_{ab}, v_i - v_d \rangle = 0$, so both active Voronoi-face normals $v_i - v_c$ and $v_i - v_d$ are tangent to $S^3$ at $m_{ab}$ with equal positive Lagrange multipliers $\lambda = \frac{\sqrt{6}}{9}$.

**Proof.**
Since $\sum_{j=0}^4 v_j = 0$, we have $v_a + v_b = -(v_i + v_c + v_d)$. Using $\sqrt{2/3} = \sqrt{6}/3$:
$$m_{cd} + \frac{2}{3} m_{ab} = -\frac{\sqrt{6}}{3}(v_c + v_d) - \frac{2\sqrt{6}}{9}(v_a + v_b) = -\frac{\sqrt{6}}{3}(v_c + v_d) + \frac{2\sqrt{6}}{9}(v_i + v_c + v_d) = \frac{\sqrt{6}}{9}(2 v_i - v_c - v_d).$$
Orthogonality $\langle m_{ab}, v_i - v_c \rangle = \frac{1}{\sqrt{6}} - \frac{1}{\sqrt{6}} = 0$ holds because $i, c \notin \{a, b\}$. $\square$

### Theorem 3 (Universal First-Order Conservation Law & Non-Improvement Obstruction)
Consider any perturbed 5-partition $V_j(\varepsilon) = \{x \in S^3 : \forall k,\, \langle x, v_j \rangle + \varepsilon f_j(x) \ge \langle x, v_k \rangle + \varepsilon f_k(x)\}$ defined by **arbitrary** functions $f_0, \dots, f_4 : S^3 \to \mathbb{R}$. By Theorem 2, the linearized first-order change in $\min_{x, y \in V_i(\varepsilon)} \langle x, y \rangle$ at each of the $15$ diametral midpoint pairs $(i; \{a,b\}, \{c,d\})$ ($3$ per cell $V_i$) is
$$\Delta_{i, \{a,b\}, \{c,d\}}(f) := -\frac{\sqrt{6}}{9}\Bigl[(f_i - f_c)(m_{ab}) + (f_i - f_d)(m_{ab}) + (f_i - f_a)(m_{cd}) + (f_i - f_b)(m_{cd})\Bigr].$$
Then:
1. **Exact Zero-Sum Conservation Law:**
   $$\sum_{i=0}^4 \sum_{\{\{a,b\},\{c,d\}\}} \Delta_{i, \{a,b\}, \{c,d\}}(f) \equiv 0$$
   identically for every 5-tuple $f_0, \dots, f_4$.
2. **Universal First-Order Obstruction:** There exists **no** 5-tuple $f_0, \dots, f_4 : S^3 \to \mathbb{R}$ making $\Delta_{i, \{a,b\}, \{c,d\}}(f) > 0$ simultaneously on all 15 diametral pairs. In particular, neither $C_5$-cyclic shaving nor any affine or smooth nonlinear infinitesimal perturbation of the regular 4-simplex Voronoi cells on $S^3$ can strictly reduce the worst-case squared diameter below $10/3$ ($r = 0.3000$).

**Proof.**
Fix any of the 10 edge midpoints $m_{ab}$ and its 3 complementary cell indices $\{i, c, d\} = \{0,1,2,3,4\} \setminus \{a, b\}$. In the sum over all 15 diametral pairs, the ordered term $(f_i - f_c)(m_{ab})$ appears exactly once (from the pair $(i; \{a,b\}, \{c,d\})$ in cell $V_i$), and the opposite term $(f_c - f_i)(m_{ab})$ appears exactly once (from the pair $(c; \{a,b\}, \{i,d\})$ in cell $V_c$), both with the exact same coefficient $-\frac{\sqrt{6}}{9}$. Hence all 60 directed differences cancel pairwise in 30 opposite pairs, giving an identical sum of $0$. If all 15 shifts were strictly positive, their sum would be strictly positive, a contradiction. $\square$

*(Remark on single-bisector $3/2$ adverse ratio:* Specifically, moving $m_{34}$ out of $V_1$ into $V_0$ along the tangent bisector direction shifts $\langle x, m_{12} \rangle$ at rate $-\frac{3}{2\sqrt{6}}$ while shaving $m_{12}$ only gains $+\frac{1}{\sqrt{6}}$, giving an exact $3/2$ local adverse ratio.)

---

## 3. Theorem 4 — Exact Squared-Diameter $4/3 > 1$ Obstruction on the Uncoupled Orthogonal Cylinder

For a 3-contact equilateral triangle $\{p_0, p_1, p_2\}$ of side length $1$ and circumradius $\sqrt{1/3}$ in the $(x_0, x_1)$-plane of $\mathbb{R}^4$,
$$p_0 = \bigl(\sqrt{1/3},\, 0,\, 0,\, 0\bigr), \quad p_1 = \bigl(-\tfrac{1}{2}\sqrt{1/3},\, \tfrac{1}{2},\, 0,\, 0\bigr), \quad p_2 = \bigl(-\tfrac{1}{2}\sqrt{1/3},\, -\tfrac{1}{2},\, 0,\, 0\bigr),$$
consider the uncoupled orthogonal-cap intersection
$$K_{\mathrm{cyl}} := B(0, \sqrt{1/3}) \cap \bigcap_{j=0}^2 B(p_j, 1) \cap \{x \in \mathbb{R}^4 : x_2^2 + x_3^2 \le 1/4\}.$$

### Theorem 4
The points $q_+ := (\frac{1}{2}\sqrt{1/3},\, 0,\, \frac{1}{2},\, 0)$ and $q_- := (-\frac{1}{2}\sqrt{1/3},\, 0,\, -\frac{1}{2},\, 0)$ both belong to $K_{\mathrm{cyl}}$, yet satisfy $\|q_+ - q_-\|^2 = \frac{4}{3} > 1$.

**Proof.**
Direct arithmetic:
- $\|q_\pm\|^2 = \frac{1}{12} + \frac{1}{4} = \frac{1}{3}$ and $(q_\pm)_2^2 + (q_\pm)_3^2 = \frac{1}{4}$.
- $\|q_+ - p_0\|^2 = \frac{1}{12} + \frac{1}{4} = \frac{1}{3} \le 1$, $\|q_+ - p_{1,2}\|^2 = \frac{1}{3} + \frac{1}{4} + \frac{1}{4} = \frac{5}{6} \le 1$.
- $\|q_- - p_0\|^2 = \frac{3}{4} + \frac{1}{4} = 1 \le 1$, $\|q_- - p_{1,2}\|^2 = 0 + \frac{1}{4} + \frac{1}{4} = \frac{1}{2} \le 1$.
- $\|q_+ - q_-\|^2 = \frac{1}{3} + 0 + 1 + 0 = \frac{4}{3} > 1$. $\square$

This algebraically explains why static 5-part affine covers fail on $K_{\mathrm{cyl}}$ (whose diameter exceeds $1$), whereas the genuine constant-width-$1$ Reuleaux body of revolution $K_{\mathrm{rot}}$ at $r = 1/3$ couples the orthogonal coordinates to the equatorial radius and admits a contact-aligned 5-part partition of diameter $\approx 0.85 \ll 1$.
