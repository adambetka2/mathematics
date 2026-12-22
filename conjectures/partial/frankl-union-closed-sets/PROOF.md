# Union-closed families

Frankl's union-closed sets conjecture (1979) asks whether every finite union-closed family $\mathcal F$ with at least one nonempty member has an element that lies in at least half of the sets of $\mathcal F$.

**Proved.** Let $\mathcal F$ be a finite union-closed family of finite sets with a nonempty member.

1. Some element lies in at least $`\frac{3-\sqrt5}{2}|\mathcal F|\approx0.382\,|\mathcal F|`$ sets of $\mathcal F$.
2. Some element lies in at least $\frac12|\mathcal F|$ sets of $\mathcal F$ if any of the following holds: $\mathcal F$ contains a set of size one or two; the union $U$ of $\mathcal F$ has at most five elements; $|\mathcal F|\le4$; $\mathcal F$ is a chain; $\mathcal F$ is closed under taking subsets; $\mathcal F$ is closed under taking supersets inside $U$; $\mathcal F$ is closed under complements in $U$; $\mathcal F$ is a power set.
3. The constant $\frac12$ cannot be raised: for $p>\frac12$ the family $`\{\emptyset,\{0\}\}`$ has no element in a fraction $p$ of its sets.

**Open.** The conjecture with constant $\frac12$ for all union-closed families.

## Proof

**Step 1. Basic facts.** $\mathcal F$ has a nonempty member if and only if $`\mathcal F\ne\emptyset,\{\emptyset\}`$. The union $U$ of all members belongs to $\mathcal F$, and $`\sum_{a\in U}\#\{S\in\mathcal F:a\in S\}=\sum_{S\in\mathcal F}|S|`$. If $|\mathcal F|=1$ the single member is nonempty and any of its elements works. (`nontrivialUnionClosed_iff_ne_singleton_empty`, `biUnion_mem_of_unionClosed`, `sum_countElem_eq_sum_card`, `hasAbundantElement_one_of_card_eq_one`)

**Step 2. Boppana's inequality.** Let $h(x)=-x\ln x-(1-x)\ln(1-x)$ and $\varphi=\frac{1+\sqrt5}{2}$. For $u,v\in[0,1]$,
```math
\frac\varphi2\big(u\,h(v)+v\,h(u)\big)\le h(uv).
```
The boundary cases follow from $h(0)=h(1)=0$. Inside, put $u=e^{-x}$, $v=e^{-y}$ and $f(x)=e^xh(e^{-x})$; the inequality becomes $\frac\varphi2(f(x)+f(y))\le f(x+y)$. The function $f$ is concave on $(0,\infty)$, so it suffices to show $g(z)=f(2z)-\varphi f(z)\ge0$. One has $g\to0$ at $0$, $g(\ln\varphi)=0$, and $g'(z)=e^{2z}\psi(e^{-z})$ with $\psi(t)=(\varphi t-2)\ln(1-t)-2\ln(1+t)$. The sign of $\psi$ on $(0,1)$ is fixed by a cubic $P$ in the numerator of $\psi''$: $P$ is strictly convex on $[0,1]$ with $P(0)>0$, $P(\frac12)<0$, $P(1/\varphi)<0$, $P(1)>0$, and $\psi'(1/\varphi)<0$ by the bound $\ln u\ge 2(u-1)/(u+1)$ for $u\ge1$. No numerical approximation is used. (`boppana_ineq`)

**Step 3. Finite entropy.** For probability vectors on finite types: entropy is nonnegative and at most $\ln$ of the support size, with equality for the uniform law; the chain rule $H(X,Y)=H(X)+H(Y\mid X)$; conditioning on less information does not decrease conditional entropy; and the chain rule over the coordinates of a vector in $`\{0,1\}^n`$. (`ent_nonneg`, `ent_le_log_card`, `ent_uniformDist`, `rvEnt_pair_eq_add_condEnt`, `condEnt_le_condEnt_comp`, `rvEnt_fin_bool_eq_sum_condEnt`)

**Step 4. The golden ratio bound.** For any law of $A$ on $`\{0,1\}^n`$ and an independent copy $B$, with $p_i=\mathbb P(A_i=1)$,
```math
\sum_{i}\varphi\,(1-p_i)\,H(A_i\mid A_{\lt i})\le H(A\vee B),
```
by the coordinate chain rule, Step 3, independence and Step 2. (`rvEnt_or_ge_sum_phi_condEnt`)

Now let $|\mathcal F|\ge2$, enumerate $U$ and encode each member as a vector in $`\{0,1\}^{|U|}`$. This is injective and turns unions into coordinatewise OR, so the image $G$ is OR-closed and $|G|=|\mathcal F|$. Let $A$ be uniform on $G$. Then $A\vee B\in G$, so $H(A\vee B)\le\ln|G|=\sum_iH(A_i\mid A_{<i})$. If every $p_i$ were below $\frac{3-\sqrt5}{2}=1-1/\varphi$, then $\varphi(1-p_i)>1$ for all $i$ and the display would give $\ln|G|>\ln|G|$, since $\ln|G|>0$. So some $p_i\ge\frac{3-\sqrt5}{2}$, and $p_i$ is the frequency of the $i$-th element of $U$. The rational bounds $0.38$ and $0.3819$ follow. (`frankl_golden_ratio_bound`, `frankl_bound_38_percent`, `frankl_bound_3819`)

**Step 5. Sets of size one or two.** If $`\{a\}\in\mathcal F`$, then $`S\mapsto S\cup\{a\}`$ maps the members without $a$ injectively into the members with $a$, so $`|\mathcal F|\le2\#\{S:a\in S\}`$. If $`\{a,b\}\in\mathcal F`$, then $`|\mathcal F|\le\#\{S:a\in S\}+\#\{S:b\in S\}`$, as in Sarvate–Renaud and Poonen, so one of $a,b$ works. (`frankl_singleton_bound`, `frankl_of_mem_singleton`, `frankl_pair_sum_bound`, `frankl_of_mem_pair`)

**Step 6. Average size.** If $`|U|\,|\mathcal F|\le2\sum_{S\in\mathcal F}|S|`$, then by Step 1 some element of $U$ lies in at least half the sets. When $|U|\le5$ and no member has size one or two, every nonempty member has size at least three and this criterion applies. Families with $|\mathcal F|\le4$ are handled directly. (`frankl_of_average_size`, `frankl_of_card_univ_le_five`, `frankl_of_card_univ_le_four`, `frankl_of_card_le_four`)

**Step 7. Structured families.** A chain is union-closed, and an element of its smallest nonempty member lies in every nonempty member, so in all members but at most one. A family closed under subsets contains a singleton, so Step 5 applies. In a family closed under supersets inside $U$, every element of $U$ lies in at least half the members. In a family closed under complements in $U$, every element of $U$ lies in exactly half; power sets are a special case. (`unionClosed_of_chain`, `frankl_chain_count_bound`, `frankl_of_chain`, `frankl_of_downward_closed`, `frankl_upward_closed_bound`, `frankl_of_upward_closed`, `frankl_closed_under_compl_exact`, `frankl_of_closed_under_compl`, `frankl_of_powerset`)

**Step 8. Sharpness and the empty set.** In $`\{\emptyset,\{0\}\}`$ the element $0$ has frequency exactly $\frac12$. Adding $\emptyset$ to $\mathcal F$ keeps it union-closed, and an element that is frequent in $`\mathcal F\cup\{\emptyset\}`$ is frequent in $\mathcal F$. $\qquad\blacksquare$ (`frankl_half_is_sharp`, `nontrivialUnionClosed_insert_empty`, `hasAbundantElement_of_insert_empty`)

## Computer searches

These are numerical searches, not proofs. They look for union-closed families on universes of 13 to 20 elements in which every element has frequency below $\frac12$. The conjecture is known for universes of at most 12 elements (Vučković–Živković).

A useful reformulation: if $\emptyset\in\mathcal F\subseteq2^{[n]}$ is union-closed, its complement $D=2^{[n]}\setminus\mathcal F$ is a union of cylinders $`C(b,A)=\{S:b\in S,\ S\cap A=\emptyset\}`$ with $A\ne\emptyset$. Indeed, if $S\notin\mathcal F$, some $b\in S$ lies in no member of $\mathcal F$ contained in $S$, and then $C(b,[n]\setminus S)\subseteq D$. The conjecture for $\mathcal F$ says that some element of $U$ lies in at most half of the sets of $D$.

| Script | What it searches | Smallest maximal frequency found |
|---|---|---|
| [bitmask_search.cpp](experiments/bitmask_search.cpp) | Families generated by projective planes, single-orbit cyclic families, annealing for $n=13,\dots,20$ | cyclic families $0.5882$ |
| [dual_horn.cpp](experiments/dual_horn.cpp) | Complements of unions of cylinders: cyclic for $n=13,\dots,16$, annealing for $n=13,14,15$ | cyclic $0.5386$; annealing $0.5000$ |
| [half_probe.cpp](experiments/half_probe.cpp) | Steiner triple system on 13 points, affine plane of order 4, subspaces of $\mathbb F_2^4$, Paley families, annealing with all members of size at least 3 | $0.5977$ for the Steiner system; $0.6804$ with members of size at least 3 |

No family with maximal frequency below $\frac12$ was found.

## References

P. Frankl (1979). D. G. Sarvate and J.-C. Renaud, Ars Combinatoria 27 (1989). B. Poonen, J. Combin. Theory Ser. A 59 (1992). J. Gilmer, arXiv:2211.09055. R. Alweiss, B. Huang and M. Sellke, arXiv:2211.11731. Z. Chase and S. Lovett, arXiv:2211.11689. W. Sawin, arXiv:2211.11504. R. B. Boppana, arXiv:2301.09664.

## Lean

| File | Content |
|---|---|
| [FranklUnionClosed.lean](lean/FranklUnionClosed.lean) | Imports the library |
| [Statement.lean](lean/FranklUnionClosed/Statement.lean) | Definitions, the conjecture and basic counting facts |
| [Boppana.lean](lean/FranklUnionClosed/Boppana.lean) | Boppana's entropy inequality |
| [Entropy.lean](lean/FranklUnionClosed/Entropy.lean) | Finite entropy and the bound $\frac{3-\sqrt5}{2}$ |
| [ExactHalf.lean](lean/FranklUnionClosed/ExactHalf.lean) | The bound $\frac12$ for special families and its sharpness |
| [Audit.lean](lean/FranklUnionClosed/Audit.lean) | Main statements in full, with axiom reports |
