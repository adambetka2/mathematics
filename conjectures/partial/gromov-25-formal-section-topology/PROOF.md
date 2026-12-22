# Stable contractibility of formal power representations

[Gromov, questions 25 and 26](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=34) ask about the topology of spaces of continuous formal solutions. This folder proves the stable statement for sums of $p$-th powers of covectors over a whole base, given one auxiliary solution with $S_p+n$ terms, and constructs that solution on manifolds when $p$ is odd.

**Theorem.** Let $X$ be a locally compact space, $n\ge0$, $p\ge1$, and let $S_p=\binom{n+p-1}{p}$ be the dimension of symmetric $p$-tensors on $\mathbb R^n$. Fix a function $\sigma$ from $X$ to symmetric $p$-tensors and a compatibility relation $G(x,y,T)$ with $T$ linear on $\mathbb R^n$. For a finite set $I$ let $\mathrm{Sol}(I)$ be the space, with the compact-open topology, of continuous maps $A\colon X\to(\mathbb R^n)^I$ with
```math
\sum_{i\in I}A_i(x)^{\otimes p}=\sigma(x)\quad\text{for all }x,\qquad T\,A_i(x)=A_i(y)\ \text{whenever }G(x,y,T),
```
and let $\mathrm{Sol}^{\mathrm{reg}}(I)$ be the subspace where in addition the differential of $A\mapsto\sum_iA_i^{\otimes p}$ at $A(x)$ is onto for every $x$. Let $J$ have $S_p+n$ elements and let $B\in\mathrm{Sol}(J)$, respectively $B\in\mathrm{Sol}^{\mathrm{reg}}(J)$. Then there is a homotopy
```math
H\colon[0,1]\times\mathrm{Sol}(I)\to\mathrm{Sol}(I\sqcup J),\qquad H(0,A)=(A,0),\quad H(1,A)=(0,B),
```
and the same in the regular case. So the padding map $A\mapsto(A,0)$ is homotopic to a constant map.

**Corollary (manifolds, odd $p$).** Let $M$ be a smooth, Hausdorff, second countable manifold of dimension $n\ge1$, let $p$ be odd, and let $\sigma$ be a continuous field of symmetric $p$-tensors on $M$. Then the hypothesis on $B$ holds: there are $B\in\mathrm{Sol}(J)$ with $S_p+n$ terms and $B'\in\mathrm{Sol}^{\mathrm{reg}}(J\sqcup J)$ with $2(S_p+n)$ terms, and the padding maps by $B$ and by $B'$ are homotopic to constant maps for every $I$.

For even $p$ a solution need not exist, since a sum of even powers is nonnegative. The unpadded spaces are not classified.

## Proof

**Step 1. Blocks and scaling.** For $A$ indexed by $I$ and $B$ indexed by $J$,
```math
\sum_{I\sqcup J}(A,B)^{\otimes p}=\sum_IA_i^{\otimes p}+\sum_JB_j^{\otimes p},\qquad \sum_I(cA_i)^{\otimes p}=c^p\sum_IA_i^{\otimes p}.
```
Regularity of one block implies regularity of $(A,B)$, and regularity is preserved by a nonzero scalar. (`blocks`, `scale`, `Regular.left`, `Regular.right`, `Regular.scaleBy`)

**Step 2. The homotopy.** Put
```math
H(t,A)(x)=\Big((1-t)^{1/p}A(x),\ t^{1/p}B(x)\Big).
```
By Step 1 its $p$-th power sum is $(1-t)\sigma(x)+t\sigma(x)=\sigma(x)$. In the regular case it is regular at $t=0$ because $A$ is, and at $t>0$ because $t^{1/p}B$ is. The compatibility relation is linear, so it is preserved. The map is continuous on $[0,1]\times\mathrm{Sol}(I)\times X$, and since $X$ is locally compact it is continuous into the compact-open topology. At $t=0$ and $t=1$ it is $(A,0)$ and $(0,B)$. (`contract`)

**Step 3. Conclusion.** Step 2 applies for every finite $I$, both values of the regularity flag, and every auxiliary $B$ with $S_p+n$ terms. $\qquad\blacksquare$ (`gromov25_stable`)

**Step 4. The auxiliary solution on a manifold.** The [differential Waring](../gromov-13-differential-waring/) construction gives smooth maps whose differentials form a global frame $\ell_1,\dots,\ell_{S_p+n}$ of covector fields with the property that the powers $\ell_a^{\otimes p}(x)$ span the symmetric $p$-tensors at every $x$. (`frame`, `frame_spans`) Hence $\sigma=\sum_ac_a\ell_a^{\otimes p}$ with continuous coefficients $c_a$, and for odd $p$ the covector fields $B_a=c_a^{1/p}\ell_a$ are continuous and solve the equation. They are compatible because $\ell_a$ and $c_a$ are globally defined. (`compatible_of_covariant`, `stable_of_frame`) For the regular case apply the same construction to $\sigma-\sum_a\ell_a^{\otimes p}$ to get $C$, and take $B'=(\ell,C)$. The differential is onto because the powers of the $\ell_a$ alone already span. $\qquad\blacksquare$ (`regular_of_span`, `manifold_stable`)

**Remark.** The argument of Steps 1 to 3 uses only $p\ge1$ and the existence of $B$; it works for any number of auxiliary terms. Sections over a manifold are modelled as maps on the disjoint union of chart domains, with $G$ recording the linear changes of coordinates on overlaps.

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/SectionTopology/Statement.lean) | Solution spaces, the contraction property and `StableSections` |
| [Proof.lean](lean/SectionTopology/Proof.lean) | The homotopy and the theorem |
| [Manifold.lean](lean/SectionTopology/Manifold.lean) | The auxiliary solution and the corollary for manifolds |
| [Audit.lean](lean/SectionTopology/Audit.lean) | The statements in full, with axiom reports |
