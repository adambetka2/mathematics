# Stable contractibility of formal power representations

[Gromov, questions 25 and 26](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=34) ask about the topology of spaces of continuous formal solutions. This folder proves the stable statement for sums of $p$-th powers of covectors over a whole base, once one auxiliary solution with $S_p+n$ terms is given.

**Theorem.** Let $X$ be a locally compact space, $n\ge0$, $p\ge1$, and let $S_p=\binom{n+p-1}{p}$ be the dimension of symmetric $p$-tensors on $\mathbb R^n$. Fix a function $\sigma$ from $X$ to symmetric $p$-tensors and a compatibility relation $G(x,y,T)$ with $T$ linear on $\mathbb R^n$. For a finite set $I$ let $\mathrm{Sol}(I)$ be the space, with the compact-open topology, of continuous maps $A\colon X\to(\mathbb R^n)^I$ with
$$
\sum_{i\in I}A_i(x)^{\otimes p}=\sigma(x)\quad\text{for all }x,\qquad T\,A_i(x)=A_i(y)\ \text{whenever }G(x,y,T),
$$
and let $\mathrm{Sol}^{\mathrm{reg}}(I)$ be the subspace where in addition the differential of $A\mapsto\sum_iA_i^{\otimes p}$ at $A(x)$ is onto for every $x$. Let $J$ have $S_p+n$ elements and let $B\in\mathrm{Sol}(J)$, respectively $B\in\mathrm{Sol}^{\mathrm{reg}}(J)$. Then there is a homotopy
$$
H\colon[0,1]\times\mathrm{Sol}(I)\to\mathrm{Sol}(I\sqcup J),\qquad H(0,A)=(A,0),\quad H(1,A)=(0,B),
$$
and the same in the regular case. So the padding map $A\mapsto(A,0)$ is homotopic to a constant map.

The theorem does not construct the auxiliary solution $B$. Its existence with $S_p+n$ terms is the [representation question](../gromov-15-power-representation-topology/) on the base. The unpadded spaces are not classified.

## Proof

**Step 1. Blocks and scaling.** For $A$ indexed by $I$ and $B$ indexed by $J$,
$$
\sum_{I\sqcup J}(A,B)^{\otimes p}=\sum_IA_i^{\otimes p}+\sum_JB_j^{\otimes p},\qquad \sum_I(cA_i)^{\otimes p}=c^p\sum_IA_i^{\otimes p}.
$$
Regularity of one block implies regularity of $(A,B)$, and regularity is preserved by a nonzero scalar. (`blocks`, `scale`, `Regular.left`, `Regular.right`, `Regular.scaleBy`)

**Step 2. The homotopy.** Put
$$
H(t,A)(x)=\Big((1-t)^{1/p}A(x),\ t^{1/p}B(x)\Big).
$$
By Step 1 its $p$-th power sum is $(1-t)\sigma(x)+t\sigma(x)=\sigma(x)$. In the regular case it is regular at $t=0$ because $A$ is, and at $t>0$ because $t^{1/p}B$ is. The compatibility relation is linear, so it is preserved. The map is continuous on $[0,1]\times\mathrm{Sol}(I)\times X$, and since $X$ is locally compact it is continuous into the compact-open topology. At $t=0$ and $t=1$ it is $(A,0)$ and $(0,B)$. (`contract`)

**Step 3. Conclusion.** Step 2 applies for every finite $I$, both values of the regularity flag, and every auxiliary $B$ with $S_p+n$ terms. $\qquad\blacksquare$ (`gromov25_stable`)

**Remark.** The argument uses only $p\ge1$ and the existence of $B$; it works for any number of auxiliary terms. Sections over a manifold are modelled as maps on the disjoint union of chart domains, with $G$ recording the linear changes of coordinates on overlaps.

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/SectionTopology/Statement.lean) | Solution spaces, the contraction property and `StableSections` |
| [Proof.lean](lean/SectionTopology/Proof.lean) | The homotopy and the theorem |
| [Audit.lean](lean/SectionTopology/Audit.lean) | The statement in full, with axiom report |
