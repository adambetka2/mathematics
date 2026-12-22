# Holomorphic symmetric forms on Stein manifolds as sums of differential powers

[Gromov's question 46](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=43) asks which structures on a Stein manifold are induced from model targets. Here the target is the diagonal form $\sum_i dz_i^p$ with $p\ge2$, as in question 45.

**Setting.** A complex manifold $M$ is a holomorphic retract if there are $n$, a holomorphic map $e\colon M\to\mathbb C^n$ and a map $r\colon\mathbb C^n\to M$, holomorphic near $e(M)$, with $r\circ e=\mathrm{id}$. Every finite-dimensional Stein manifold has this property: it embeds properly in some $\mathbb C^n$, and the image has a holomorphic neighborhood retraction by [Docquier–Grauert](https://www.math.ens.psl.eu/~benoist/refs/Siu.pdf#page=12). These classical facts are not formalized. A field $g$ of $p$-linear forms on the tangent spaces is holomorphic if $z\mapsto g\big(u(z)\big)\big(du_z b_1,\dots,du_z b_p\big)$ is holomorphic for every local holomorphic map $u$ from some $\mathbb C^k$ and all constant vectors $b_j$.

**Theorem.** Let $M$ be a holomorphic retract, $p\ge2$, and $g$ a holomorphic field of $p$-linear forms on $M$. There are finitely many holomorphic functions $f_1,\dots,f_m$ on $M$ with
```math
\sum_{i=1}^m (df_i)_x(v)^p=g_x(v,\dots,v)\qquad\text{for all }x\in M,\ v\in T_xM .
```
$\qquad$(`gromov46`)

Only the symmetric part of $g$ is seen. Degree one is excluded because it would force $g$ to be exact.

**Unconditional cases.** The retract hypothesis is proved in Lean, so the theorem holds without Docquier–Grauert, for

* $\mathbb C^n$ (`affine`) and every open subset of $\mathbb C^n$, including $(\mathbb C^*)^n$ (`induced_openDomain`, `induced_complexTorus`),
* finite products of retracts (`retract_prod`, `induced_prod`), open subsets of retracts and retracts of retracts (`retract_open_subset`, `retract_trans`),
* every level set $`\{P=1\}\subset\mathbb C^{n+1}`$ of a holomorphic function $P$ homogeneous of degree $d\ge1$ (`induced_homogLevelSet`), in particular the Fermat hypersurfaces $\sum z_i^d=1$, the complex spheres $\sum z_i^2=1$ and $\mathrm{SL}(m,\mathbb C)$ (`induced_fermatHypersurface`, `induced_complexSphere`, `induced_SL`).

## Proof

**Step 1. Expansion in ambient coordinates.** Let $`z_i=\mathrm{pr}_i\circ e`$. Differentiating $`r\circ e=\mathrm{id}`$ gives $`v=dr_{e(x)}(de_xv)`$. Expanding $`de_xv=\sum_i dz_i(v)\,e_i`$ and using multilinearity,
```math
g_x(v,\dots,v)=\sum_{\sigma\colon\{1..p\}\to\{1..n\}} a_\sigma(x)\prod_{j=1}^p dz_{\sigma(j)}(v),
\qquad a_\sigma(x)=g_{r(e(x))}\big(dr\,e_{\sigma(1)},\dots,dr\,e_{\sigma(p)}\big).
```
Each $a_\sigma$ is holomorphic by the holomorphy test applied to $r$ near $e(x)$. (`expand`, `gromov46`)

**Step 2. Products of differentials are sums of powers.** Let $\mathcal F$ be the space of differentials $df$ of holomorphic functions and $\mathcal P_p$ the span of $p$-th powers of elements of $\mathcal F$. By polarization a product $\prod_{j=1}^p dz_{\sigma(j)}$ lies in $\mathcal P_p$. (`monomial`)

**Step 3. Holomorphic coefficients are absorbed.** For holomorphic $a$ and $z$ and $p=2+k$,
```math
a\,(dz)^p=\Big(d(az)\,dz-\tfrac12\,da\,d(z^2)\Big)(dz)^k ,
```
because $`d(az)\,dz-\frac12 da\,d(z^2)=a\,(dz)^2`$. The right side lies in $\mathcal P_p$ by polarization, so $`a\,\mathcal P_p\subset\mathcal P_p`$. This is where $p\ge2$ is used. (`weighted`, `module_mul`)

**Step 4. Roots.** By Steps 1–3, $v\mapsto g_x(v,\dots,v)$ is a finite linear combination $\sum c_i(df_i)^p$. Every complex number has a $p$-th root, so $c_i(df_i)^p=(d(c_i^{1/p}f_i))^p$. The resulting list is finite and does not depend on the base point. $\qquad\blacksquare$ (`unpack`, `gromov46`)

**Step 5. Retracts in the unconditional cases.** For an open set $U\subset\mathbb C^n$, take $e$ the inclusion and $r$ the identity on $U$, extended by a fixed point of $U$ elsewhere. For products take products of the maps. For a homogeneous level set, Euler's identity $dP_w(w)=d\cdot P(w)=d$ on $`\{P=1\}`$ shows that the level set is a complex manifold, with charts from the holomorphic inverse function theorem (`homogChartedSpace`, `homogIsManifold`). The map
```math
r(w)=\exp\big(-\tfrac1d\log P(w)\big)\,w
```
is holomorphic on $`\{\mathop{\mathrm{Re}}P>0\}`$ and satisfies $P(r(w))=1$ and $r=\mathrm{id}$ on the level set. (`retract_homogLevelSet`) For $\mathrm{SL}(m,\mathbb C)$ take $P=\det$, homogeneous of degree $m$. (`induced_SL`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/SteinSources/Statement.lean) | Holomorphic retracts, fields of multilinear forms, the holomorphy test, induced forms |
| [Algebra.lean](lean/SteinSources/Algebra.lean) | The space of holomorphic differentials, absorption of coefficients, products of differentials |
| [Proof.lean](lean/SteinSources/Proof.lean) | The theorem `gromov46` and the affine case |
| [Models.lean](lean/SteinSources/Models.lean) | Retracts for open domains, products, homogeneous level sets, Fermat hypersurfaces, complex spheres and $\mathrm{SL}(m,\mathbb C)$ |
| [Audit.lean](lean/SteinSources/Audit.lean) | The input and conclusion written out, with axiom reports |

Polarization and root extraction come from [Polarization.lean](../../solved/gromov-45-entire-differential-powers/lean/DifferentialPowers/Polarization.lean).
