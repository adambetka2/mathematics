# Stable topology of power representations

[Gromov, question 15](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=11) asks about the topology of the space of representations of a form as a sum of powers of linear forms, both for the full fibre and for its nonsingular part; this folder proves that the fibre becomes contractible in itself after adding enough zero terms.

Let $n\ge1$, let $p$ be odd and let $S_p=\binom{n+p-1}{p}$ be the dimension of the space of symmetric $p$-tensors on $\mathbb R^n$. For a symmetric $p$-tensor $\sigma$ and a finite index set $I$ put
```math
\Phi(A)=\sum_{i\in I}a_i^{\otimes p},\qquad \mathcal F_I(\sigma)=\{A\in(\mathbb R^n)^I:\ \Phi(A)=\sigma\}
```
(`tensor`, `Fibre`). A point $A$ is regular if $d\Phi_A$ is onto, that is, every symmetric tensor is the derivative of $\Phi$ along some line through $A$ (`Regular`). Write $\mathcal F^{\mathrm{reg}}_I(\sigma)$ for the regular points of the fibre.

**Theorem.** For every symmetric $p$-tensor $\sigma$ and every $q\ge0$:

1. the map $\mathcal F_q(\sigma)\to\mathcal F_{q+S_p}(\sigma)$ that appends $S_p$ zero vectors is homotopic, inside $\mathcal F_{q+S_p}(\sigma)$, to a constant map;
2. the map $`\mathcal F^{\mathrm{reg}}_q(\sigma)\to\mathcal F^{\mathrm{reg}}_{q+2S_p}(\sigma)`$ that appends $2S_p$ zero vectors is homotopic, inside $\mathcal F^{\mathrm{reg}}_{q+2S_p}(\sigma)$, to a constant map. (`gromov15_stable`)

The homotopies are continuous on $[0,1]\times\mathcal F$ with the subspace topology. Only this stabilization is proved; the topology of the fibres themselves is not studied.

## Proof

**Step 1. A Veronese basis.** There are $S_p$ vectors $v_1,\dots,v_{S_p}\in\mathbb R^n$ whose powers $v_i^{\otimes p}$ form a basis of the symmetric $p$-tensors. (`frame_exists`, from [higher order PDE](../gromov-higher-order-pde/))

**Step 2. Representing a tensor.** Write $`\sigma=\sum_ic_i\,v_i^{\otimes p}`$. Since $p$ is odd, every real $c_i$ has a real $p$-th root, and $B_i=c_i^{1/p}v_i$ gives $\Phi(B)=\sigma$ with $S_p$ terms. (`represent`)

**Step 3. The basis is regular.** Moving $v_i$ along $v_i$ itself changes $\Phi$ by a multiple of $v_i^{\otimes p}$, and these span. So $(v_1,\dots,v_{S_p})$ is a regular point, and any tuple containing a regular block is regular. (`frame_regular`, `Regular.left`, `Regular.right`) Scaling a regular block by a nonzero constant keeps it regular. (`Regular.scaleBy`)

**Step 4. The homotopy.** Given $B$ with $\Phi(B)=\sigma$, put
```math
H(t,A)=\big((1-t)^{1/p}A,\ t^{1/p}B\big),\qquad t\in[0,1].
```
Since $\Phi$ is homogeneous of degree $p$ and additive over blocks, $\Phi(H(t,A))=(1-t)\sigma+t\sigma=\sigma$. (`scale`, `blocks`) $H$ is continuous, $H(0,A)=(A,0)$ and $H(1,A)=(0,B)$ does not depend on $A$. If $A$ is regular, $H(0,A)$ is regular by Step 3; for $t>0$ the block $t^{1/p}B$ is regular whenever $B$ is. (`join`)

**Step 5. Conclusion.** For item 1 take $B$ from Step 2. For item 2 take $B=(v,C)$, where $v$ is the Veronese basis and $C$ represents $\sigma-\Phi(v)$ by Step 2; then $\Phi(B)=\sigma$ and $B$ is regular by Step 3. $\qquad\blacksquare$ (`gromov15_stable`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/RepresentationTopology/Statement.lean) | Power map, fibres, regular points and the statement |
| [Regular.lean](lean/RepresentationTopology/Regular.lean) | Homogeneity, block additivity, regular blocks, representation of a tensor |
| [Proof.lean](lean/RepresentationTopology/Proof.lean) | The homotopy and the theorem |
| [Audit.lean](lean/RepresentationTopology/Audit.lean) | The statement in full, with axiom report |
