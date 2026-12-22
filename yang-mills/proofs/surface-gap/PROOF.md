# A bound on closed surfaces gives the transfer matrix gap of SU(2) lattice gauge theory

The question is whether four-dimensional lattice Yang–Mills theory with gauge group SU(2) and the Wilson action has a spectral gap uniform in the volume. This folder reduces the question at coupling $\beta$ to a bound on a sum over closed connected sets of plaquettes. The bound itself is not proved here, so this folder does not extend the proved range $\beta\le0.34$ of the [cube argument](../cube-gap/).

An expansion in boxes of side 3 that share their faces does not reach this range. Every plaquette in a shared face gives a polymer made of two or four boxes. With the weights of a single plaquette, these polymers alone violate the Kotecký–Preiss contraction condition above $\beta\approx0.27$ for every choice of nonnegative credits. This is an estimate, not a theorem.

Let $\tau_p(U)=\tfrac12\mathop{\mathrm{tr}}U_p$ for a plaquette $p$ of a periodic box, let $c(x)=\int_{SU(2)}e^{x\tau}$, and put $f_p=e^{x\tau_p}/c(x)-1$. For a set $X$ of plaquettes and a function $G$ of the links of $p$ let $w(G,X)=\int G\prod_{q\in X}f_q$ over Haar measure on every link. Call $X$ linked to $p$ if every plaquette of $X$ is reached from $p$ through plaquettes of $X$ that share links. Let $n(p,X)$ be the number of plaquettes that share a link with $p$ or with $X$, and $\theta=1/(1-\varepsilon)$.

**Surface bound.** $S(\beta,\varepsilon,a,C)$ with $0\le\varepsilon<1<a$ states that for all $0\le x\le\beta$, all boxes with sides at least 3 and every plaquette $p$, summing over sets $X$ linked to $p$,
```math
\sum_{X\not\ni p}|w(f_p,X)|\,\theta^{n}\le\varepsilon,\qquad
\sum_{X\not\ni p}|w(f_p,X)|\,n\,\theta^{n+1}a^{|X|+1}\le1,\qquad
\sum_{X}|w(\tau_p,X)|\,n\,\theta^{n+1}a^{|X|+1}\le C .
```

**Theorem.** If $\beta\ge0$ and $S(\beta,\varepsilon,a,C)$ holds, then for every time spacing $a_t>0$ there are $n_0\ge3$ and $m>0$ such that the transfer matrix on $(\mathbb Z/n)^3$ has gap $m$ for all $n\ge n_0$. (`volume_gap_of_surface_bound`)

A link that lies in exactly one plaquette of $`X\cup\{p\}`$ makes $w(f_p,X)$ vanish, so only closed surfaces contribute.

## Proof

For a finite set $A$ of plaquettes let $Z(A)=\int\prod_{q\in A}(1+f_q)>0$ and $\langle G\rangle_A=Z(A)^{-1}\int G\prod_{q\in A}(1+f_q)$.

**Step 1. Expansion.** Expand the product and group the subsets of $A$ by the part $X$ linked to $p$. The other plaquettes share no link with $p$ or $X$, so the integral factorizes:
```math
\langle G\rangle_A=\sum_{X\subset A}w(G,X)\,\frac{Z(A\setminus N)}{Z(A)},\qquad N=\{q\in A:\ q\text{ shares a link with }p\text{ or }X\}.
```
(`haar_mul`, `expansion`, `mean_eq`)

**Step 2. Small means.** For $p\notin A$, $|\langle f_p\rangle_A|\le\varepsilon$. This is an induction on $|A|$. Removing the plaquettes of $N$ one at a time gives $Z(A\setminus N)/Z(A)=\prod(1+\langle f_q\rangle)^{-1}\le\theta^{|N|}$, where each mean is over a smaller set. The first bound closes the induction. (`ratio_le`, `mean_le`)

**Step 3. Distant plaquettes hardly matter.** Let $h$ change by at most 1 between plaquettes that share a link, and let $A,B$ agree wherever $h>0$. Then $|\langle f_p\rangle_A-\langle f_p\rangle_B|\le2a^{-h(p)}$ for $p\notin A\cup B$. This is an induction on $|A|+|B|$. A term with $|X|+1<h(p)$ sees no difference between $A$ and $B$ except through the ratios, and these are compared one plaquette at a time. The remaining terms are paid for by $a^{|X|+1}$. The second bound closes the induction. (`linked_reach`, `ratio_diff`, `mean_diff_of`, `mean_diff`)

**Step 4. The gap.** Apply Step 3 with $G=\tau_p$ to a periodic box and to a cube around $p$. The mean plaquettes differ by at most $2Ca\cdot a^{-(K-1)}$ when the cube has half-width $K$. (`expect_eq`, `near_cube_of_surface`) Two boxes of different time extent therefore have nearly equal mean plaquettes, the thermal defect is below $1/1000$ for a long enough box, and the defect criterion gives the gap. $\qquad\blacksquare$ (`defect_of_near_cube`, `volume_gap_of_near_cube`, `volume_gap_of_surface_bound`)

## The assumption at $\beta=1.02$

Counting closed surfaces with up to 24 plaquettes, with the weight $\sum_jd_j^2u_j^{|X|+1}$ of a sphere for each, $u_j=I_{2j+1}(\beta)/I_1(\beta)$, and $n\le9(|X|+1)$, the first sum is $`0.57\,\varepsilon`$ and the second is $0.81$ at $\varepsilon=0.0167$, $a=1.05$. With the same count the second sum passes 1 just above $\beta=1.05$. This is a floating point estimate. It leaves out larger surfaces, surfaces that branch along a link, and the third sum.

**Missing.** A bound on the infinitely many larger surfaces, uniform in the box.

## Lean

| File | Content |
|---|---|
| [SurfaceGap.lean](lean/SurfaceGap.lean) | The expansion, both inductions and the theorem |
| [PlaquetteGap.lean](../plaquette-gap/lean/PlaquetteGap.lean) | Comparison of a box with a cube, and the defect criterion |
