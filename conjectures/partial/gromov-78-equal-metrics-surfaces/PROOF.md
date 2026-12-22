# Equal induced metrics on embedded surfaces

[Gromov, question 78](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69) asks whether arbitrary tuples of continuous maps can be approximated by immersions that all induce the same metric. This folder transfers the Euclidean answer of [equal metrics](../gromov-78-equal-metrics/) to compact manifolds embedded in a Euclidean space, in particular to closed surfaces in $\mathbb R^3$.

**Theorem.** Let $M$ be a compact smooth $n$-manifold with an injective immersion $e\colon M\to\mathbb R^d$, $d\ge1$, and let $q>d(d+1)/2$. For all continuous $f_1,\dots,f_m\colon M\to\mathbb R^q$ and $\varepsilon>0$ there are immersions $g_1,\dots,g_m\colon M\to\mathbb R^q$ that all induce the same metric and satisfy $`\|g_i(x)-f_i(x)\|<\varepsilon`$ for all $i$ and $x$, in the maximum norm.

In particular, for a compact smooth surface with an injective immersion into $\mathbb R^3$ this holds with $q=7$. For every $g\ge0$ the surface
```math
\Sigma_g=\Big\{(x,y,z)\in\mathbb R^3:\ z^2+\big(x^2+y^2-(4g+2)^2\big)\prod_{k=0}^{g-1}\big((x-4k)^2+y^2-1\big)=0\Big\}
```
is a compact, connected smooth surface with a smooth unit normal field, and the statement holds for it with $q=7$.

## Proof

**Step 1. Extension.** Since $M$ is compact and $e$ is continuous and injective, $e$ is a closed embedding. By the Tietze extension theorem each $f_i\circ e^{-1}$ on $e(M)$ extends to a continuous map $A_i\colon\mathbb R^d\to\mathbb R^q$. (`continuous_of_smooth`)

**Step 2. The Euclidean theorem.** For $q>d(d+1)/2$, a compact set $K\subset\mathbb R^d$ and continuous $A_1,\dots,A_m$, there are smooth immersions $B_i\colon\mathbb R^d\to\mathbb R^q$ that induce the same metric and are $\varepsilon$-close to $A_i$ on $K$. Apply it with $K=e(M)$. (`gromov78_tuples_above_sn`, in [Gromov78Tuples.lean](../gromov-78-equal-metrics/lean/Gromov/EqualMetrics/Gromov78Tuples.lean))

**Step 3. Restriction.** Put $g_i=B_i\circ e$. By the chain rule $dg_i=dB_i\circ de$ is injective. Equal metrics on $\mathbb R^d$ mean $\langle dB_iv,dB_iw\rangle=\langle dB_jv,dB_jw\rangle$ for all $v,w$, and this pulls back along $de$. Finally $`\|g_i(x)-f_i(x)\|=\|B_i(e(x))-A_i(e(x))\|<\varepsilon`$. $\qquad\blacksquare$ (`restrict_immersion`, `all_vectors`, `restrict_metric`, `embedded`)

With $d=3$ and $3\cdot4/2=6<7$ this gives the surface case. (`gromov78_embedded_surfaces`)

**Step 4. The surfaces $\Sigma_g$.** Let $F$ be the defining polynomial. On $\Sigma_g$ the gradient of $F$ never vanishes, so slices of $F$ give smooth charts and the inclusion is an immersion. $\Sigma_g$ is closed and bounded, hence compact, and it is path-connected. The normalized gradient is a smooth unit normal. Its intersection with $`\{z=0\}`$ is the circle of radius $4g+2$ and the $g$ unit circles centred at $(4k,0)$. Step 3 then applies. (`surfaceEq_regular`, `surfaceChart`, `surfaceEmbed_immersion`, `surfaceSet_isCompact`, `surfaceUnitNormal_smooth`, `surfaceUnitNormal_ortho`, `surface_equator_circles`, `gromov78_surface_genus`)

**Remark.** Two inputs stay outside Lean: that every closed orientable smooth surface embeds in $\mathbb R^3$ (equivalently, is diffeomorphic to some $\Sigma_g$), and that $\Sigma_g$ has genus $g$. Lean describes the equator of $\Sigma_g$ but does not compute its genus.

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/EqualMetrics/Statement.lean) | The density property and the surface statement |
| [Proof.lean](lean/EqualMetrics/Proof.lean) | Extension, restriction and the theorem |
| [GenusSurfaces.lean](lean/EqualMetrics/GenusSurfaces.lean) | The surfaces $\Sigma_g$, their charts, normal and the theorem on them |
| [Audit.lean](lean/EqualMetrics/Audit.lean) | The surface statement in full, with axiom reports |
| [GenusAudit.lean](lean/EqualMetrics/GenusAudit.lean) | The properties of $\Sigma_g$ in full, with axiom reports |
