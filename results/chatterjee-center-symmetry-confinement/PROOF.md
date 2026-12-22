# Unbroken center symmetry implies confinement for SU(2)

[Chatterjee, Definition 2.1 and Theorem 2.2](https://arxiv.org/pdf/2006.16229#page=6) ([arXiv](https://arxiv.org/abs/2006.16229)) shows that unbroken center symmetry in a slab implies decay of Wilson loops; here the implication is checked for the fundamental SU(2) Wilson loop on $\mathbb Z^4$.

Setting. A configuration is a map $U$ from the links of $\mathbb Z^4$ to SU(2). Fix a thickness $N\ge1$. For $R\in\mathbb N$ the box $B_R$ is the finite set of links in the slab $0\le t\le N$ with time strictly inside the slab (vertical links may start at $t=0$) and both endpoints satisfying $|x_1|,|x_2|,|x_3|<R$. A slab specification of thickness $N$ is a family of probability kernels $K_R(U,\cdot)$ that is continuous in $U$, fixes every continuous observable not depending on the links of $B_R$, satisfies $K_RK_r=K_R$ for $r\le R$, and maps observables of the closed slab to observables of the closed slab. A slab Gibbs law with boundary $\delta$ is a probability $\mu$ that agrees with $\delta$ on observables depending only on links outside the slab interior and satisfies $\mu K_R=\mu$ for every $R$. The center flip multiplies every vertical link at time $0$ by $-1$. The specification has unbroken center symmetry if every slab Gibbs law, for every boundary, is invariant under the flip. A probability $\mu$ is a bulk law if for every time translate $t$ and every $R$, the kernel $K_R$ applied in the translated slab $[t,t+N]$ is a conditional expectation of $\mu$, tested against continuous observables that do not depend on the translated box.

**Theorem.** Let $N\ge1$ and let $K$ be a slab specification of thickness $N$ with unbroken center symmetry. There is $V\colon\mathbb N\to\mathbb R$ with $V(R)\to\infty$ such that for every bulk law $\mu$ and all $1\le R\le T$,
$$
\big|\mathbb E_\mu \operatorname{tr} W_{R\times T}\big|\le e^{-V(R)\,T},
$$
where $W_{R\times T}$ is the holonomy of the $R\times T$ rectangle in the plane of $x_1$ and time and $\operatorname{tr}$ is the full trace. This applies to the Wilson kernel at every real coupling $\beta$: the kernel resamples the links of $B_R$ from product Haar measure with weight $\exp\big(\beta\sum_p \tfrac12\operatorname{tr}U_p\big)$ over the plaquettes touching $B_R$. Every probability satisfying the usual finite-volume DLR equations for this action is a bulk law.

The theorem takes unbroken center symmetry as a hypothesis. It does not prove that hypothesis at any coupling and does not construct a bulk Gibbs state.

## Proof

**Step 1. Odd coordinates have mean zero in every slab Gibbs law.** Let $L$ be the vertical line of $N$ links from time $0$ to time $N$ at the origin. The flip sends $L$ to $-L$, so each of the four quaternion coordinates of $L$ changes sign. Unbroken symmetry then gives $\mathbb E_\mu L_i=0$ for every slab Gibbs law $\mu$. (`odd_component`, `symmetric_zero`)

**Step 2. Uniform smallness.** There are $b(R)\ge0$ with $b(R)\to0$ such that $|\mathbb E_{K_R(U,\cdot)}L_i|\le b(R)$ for all boundaries $U$ and all $i$. Configurations and probability laws on the compact configuration space form compact spaces. If the bound failed for some $\varepsilon>0$ along a sequence $R\to\infty$, a limit point of the pairs $(U,K_R(U,\cdot))$ would be a slab Gibbs law with $|\mathbb E L_i|\ge\varepsilon$, against Step 1. The same compactness gives a slab Gibbs law for every boundary. (`batch_gibbs`, `uniform_small`, `uniform`, `slab_exists`)

**Step 3. The rectangle as an inner product.** The trace of the rectangle is $2\langle X,Y\rangle$, where $Y$ is the vertical line of length $T$ at the origin and $X$ is the product of the other three sides, read as quaternions. The far side lies at $|x_1|=R$, outside every box $B_R$, and the two horizontal sides lie at times $0$ and $T$. (`rectangle`, `rest_out`, `line_out`)

**Step 4. Peeling off one slab.** Split $Y$ into its first $N$ links and the rest. For a quaternion product, each coordinate of $XY$ is a signed sum of four products of coordinates. In a bulk law, the first $N$ links can be replaced by their conditional expectation under $K_R$, which is at most $b(R)$ in absolute value by Step 2. Each peeled slab therefore multiplies the bound by $4b(R)$. Induction on the number of whole slabs gives
$$
\big|\mathbb E_\mu \operatorname{tr} W_{R\times T}\big|\le 8\,\big(4b(R)\big)^{\lfloor T/N\rfloor}.
$$
(`mul_bound`, `inner_bound`, `chain`)

**Step 5. The rate.** The trace is at most $2$ in absolute value. Let $m(R)$ be the largest $k\le R$ with $4b(R)\le e^{-2Nk}$ when $R\ge N$, and $0$ otherwise. Set $V(R)=m(R)-\log 8$. Since $b(R)\to0$, $V(R)\to\infty$. Using $T\le 2N\lfloor T/N\rfloor$ for $T\ge N$, the bound of Step 4 is at most $e^{-V(R)T}$, and the trivial bound covers $m(R)=0$. (`rate`, `chatterjee`)

**Step 6. The Wilson kernel.** The Wilson kernel is the normalized Haar integral
$$
\mathbb E_{K_R(U,\cdot)}f=\frac{\int f(U\vert_X)\,e^{S_{\beta,R}(U\vert_X)}\,dX}{\int e^{S_{\beta,R}(U\vert_X)}\,dX}
$$
over the links $X$ of $B_R$. The denominator is positive. The tower property follows from Fubini for product Haar measure, because $S_{\beta,R}-S_{\beta,r}$ does not depend on the links of $B_r$. Locality holds because every plaquette touching $B_R$ lies in the closed slab. So the Wilson kernel is a slab specification at every $\beta$, and the theorem applies. $\qquad\blacksquare$ (`wilson_mean`, `wilson_partition_pos`, `Box.avg_tower`, `Box.gibbsSpec`, `wilson`, `fundamental`)

**Step 7. DLR laws are bulk laws.** If $\mu$ satisfies the finite-volume DLR equation for the Wilson action on every finite set of links, then translating the box $B_R$ in time, and the product Haar law with it, gives the bulk condition. (`DLR.bulk`)

## Remarks

The bound $e^{-V(R)T}$ with $V(R)\to\infty$ is a perimeter-type statement. It does not give a positive linear lower bound $V(R)\ge cR$, which is what an area law for the fundamental loop needs; see [fundamental SU(2) confinement](../wilson-su2-fundamental-confinement/). The periodic flux estimate of [the confinement report](../../docs/ym/reports/confinement.md) gives none of the arbitrary-boundary slab invariance assumed here.

## Lean

| File | Content |
|---|---|
| [Lattice.lean](lean/CenterSymmetry/Lattice.lean) | Slabs, boxes, vertical lines, locality |
| [Statement.lean](lean/CenterSymmetry/Statement.lean) | Slab specifications, slab Gibbs laws, center flip, bulk laws, the confinement statement |
| [Geometry.lean](lean/CenterSymmetry/Geometry.lean) | The rectangle as an inner product of two holonomies |
| [Line.lean](lean/CenterSymmetry/Line.lean) | The flip negates the vertical line; mean zero under unbroken symmetry |
| [Compact.lean](lean/CenterSymmetry/Compact.lean) | Uniform smallness by compactness |
| [Quaternion.lean](lean/CenterSymmetry/Quaternion.lean) | Coordinate bounds for quaternion products |
| [Chain.lean](lean/CenterSymmetry/Chain.lean) | Peeling slabs: the bound $8(4b)^{\lfloor T/N\rfloor}$ |
| [Rate.lean](lean/CenterSymmetry/Rate.lean) | From the slab bound to $e^{-V(R)T}$ |
| [Box.lean](lean/CenterSymmetry/Box.lean) | Filling a box and averaging over product Haar measure |
| [HaarTower.lean](lean/CenterSymmetry/HaarTower.lean) | Tower property of nested Haar averages |
| [Weighted.lean](lean/CenterSymmetry/Weighted.lean) | Weighted resampling kernels |
| [Gibbs.lean](lean/CenterSymmetry/Gibbs.lean) | Gibbs specifications from local actions |
| [Action.lean](lean/CenterSymmetry/Action.lean) | The Wilson action on plaquettes touching a box |
| [Wilson.lean](lean/CenterSymmetry/Wilson.lean) | The Wilson kernel and its partition function |
| [Proof.lean](lean/CenterSymmetry/Proof.lean) | The theorem, existence of slab Gibbs laws, the Wilson case |
| [DLR.lean](lean/CenterSymmetry/DLR.lean) | Finite-volume DLR equations imply the bulk condition |
| [Audit.lean](lean/CenterSymmetry/Audit.lean) | The statements in full, with axiom reports |
