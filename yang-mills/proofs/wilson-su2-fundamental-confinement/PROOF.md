# Decay of fundamental SU(2) Wilson loops in the time extent

[Chatterjee, Problem 4.1](https://arxiv.org/pdf/1803.01950#page=8) asks for exponential decay in the area of rectangular Wilson loops in four-dimensional SU(2) lattice gauge theory with the fundamental representation, at every coupling; this folder proves decay in the time extent, uniformly in the width, and reduces the area law to one screening estimate.

Configurations assign an element of $SU(2)$, viewed as a unit quaternion, to every link of $\mathbb Z^4$. A DLR law at coupling $\beta$ is a probability measure whose conditional expectations on every finite set of links are given by the Wilson Gibbs specification (`DLR`, from [center symmetry](../chatterjee-center-symmetry-confinement/)). Let $W_{R,T}$ be the normalized trace of the $R\times T$ rectangular Wilson loop (`rectWilsonLoopZ4`). For a thickness-one box of width $R$ and boundary data $U$, let $m_R(U)\in\mathbb R^4$ be the conditional mean of one time link, read as a quaternion (`bias`).

**Theorem.** Let $\beta\in\mathbb R$.

1. There is $b=b(\beta)\in[0,1)$ such that for every DLR law $\mu$ at coupling $\beta$, every $R\ge1$ and every $T\ge0$,

   $`\displaystyle \big|\mathbb E_\mu W_{R,T}\big|\le b^{\,T}.`$

   (`time_decay`)
2. If there is $a>0$ with $\sup_U|m_R(U)|\le e^{-aR}$ for all large $R$ (`Screening`), then there is $c>0$ with $|\mathbb E_\mu W_{R,T}|\le e^{-cRT}$ for every DLR law $\mu$ and all $R,T\ge1$ (`AreaLaw`). (`screening_area`)

The screening estimate of item 2 is not proved. The precise target, which concerns all periodic subsequential infinite-volume limits (`WilsonConfinementSU2`), also needs each such limit to be identified with a DLR law; existence of DLR laws is not used or proved here. Item 1 alone gives decay in $T$ only, not in the area.

## Proof

**Step 1. Transfer along the time side.** Write $W_{R,T}=\langle P,L_T\rangle$, where $L_T$ is the ordered product of the $T$ time links on one side of the rectangle, $P$ is the product of the remaining links, and $\langle\cdot,\cdot\rangle$ is the Euclidean pairing of quaternions. Replace the links of $L_T$ one at a time by their conditional means given the outside of a thickness-one box of width $R$, which is allowed by the DLR property since the rest of the loop lies outside that box. (`replace_link`) The pairing identities $\langle p,qr\rangle=\langle q,p\bar r\rangle$ move each conditional mean into the exterior factor as a quaternion product, and the quaternion norm is multiplicative, so there is no loss from the four coordinates. If $|m_R(U)|\le b$ for all $U$, induction on $T$ gives $|\mathbb E_\mu W_{R,T}|\le b^T$. (`left`, `right`, `iterate`, `power_bound`)

**Step 2. A strict bound in the smallest box.** For $R=1$ each coordinate of the link has positive conditional variance under the Gibbs kernel, because the kernel has a positive density with respect to Haar measure. Since the squared coordinates sum to one, $|m_1(U)|<1$. (`variance`, `bias_lt`) The map $U\mapsto|m_1(U)|$ is continuous on the compact configuration space, so its maximum $b$ is less than $1$. (`strict`)

**Step 3. Larger boxes.** By the tower property, $m_R(U)$ is the average over the box kernel of $m_1$, so $m_R(U)_i^2\le\mathbb E[m_1(V)_i^2]$ for each coordinate and $|m_R(U)|\le b$ for all $R\ge1$. (`tower_norm`, `uniform_contraction`) With Step 1 this proves item 1. (`time_decay`)

**Step 4. Screening.** Suppose $\sup_U|m_R(U)|\le e^{-aR}$ for $R\ge K$, and put $c=\min\big(a,(1-b)/(K+1)\big)$. For $R\ge K$, $e^{-aR}\le e^{-cR}$. For $R<K$, $b\le1-cR\le e^{-cR}$. So $\sup_U|m_R(U)|\le e^{-cR}$ for all $R\ge1$, and Step 1 gives $|\mathbb E_\mu W_{R,T}|\le e^{-cRT}$. $\qquad\blacksquare$ (`screening_area`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/FundamentalConfinement/Statement.lean) | Conditional link means, the screening hypothesis and the area law |
| [Transfer.lean](lean/FundamentalConfinement/Transfer.lean) | Quaternion pairings and the transfer bound $b^T$ |
| [Strict.lean](lean/FundamentalConfinement/Strict.lean) | Positive conditional variance and the uniform strict bound |
| [Proof.lean](lean/FundamentalConfinement/Proof.lean) | Tower property, time decay and the conditional area law |
| [Audit.lean](lean/FundamentalConfinement/Audit.lean) | The statements, with axiom reports |
