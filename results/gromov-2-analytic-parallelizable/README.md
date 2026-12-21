# 28. G2, real analytic parallelizable manifolds

Source — [G2, real analytic parallelizable manifolds](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=4)

## Target from the shortlist

**Hard.** Seek real analytic isometric immersions at s+1 for real analytic metrics and frames. Exclude the [public smooth closed parallelizable result](https://github.com/yang-wc25/global-embedding-lean/blob/main/MainTheorem.lean).

## Statement check

Gromov's question on page 4 requires the **real analytic** category,
including the immersion. The smooth theorem alone does not supply it.
I found no public Lean solution in the parallelizable or analytic
immersion searches. The restricted case below is a construction for
a class of metrics, with no claim of novelty.

Take a torus of dimension n = m + 1 in periodic coordinates (t,x).
Use the metric a(t)² dt² + Σ fᵢ(t)² dxᵢ² for arbitrary positive real
analytic periodic a and fᵢ. The statement tests the differential in
every direction on the cover. The target consists of n coordinate
pairs with their Euclidean squared lengths, and 2n ≤ n(n+1)/2 + 1.
Periodicity under all integer translations gives descent.

## Partial result

[warped](lean/analytic_immersions/proof.lean) checks this entire metric family. Choose a common
integer frequency N and use radius fᵢ/N with angle Nxᵢ for circle i.
The extra squared speed in t is Σ(fᵢ′)²/N². Periodicity and compactness
let us choose N so this is strictly less than a² everywhere. Integrate
the positive square root of the difference and wrap that arclength
once around the last circle. [primitive](lean/analytic_immersions/primitive.lean) verifies real
analyticity of this integral by local power series. The positive metric
identity gives injectivity of the differential. The construction allows
multiple covering and does not settle general analytic metrics.

## Extended Real-Analytic Torus Realizations (`general.lean`)

[General real-analytic torus immersions](lean/analytic_immersions/general.lean) extend
`warped` far beyond single-base warped products on arbitrary $n$-tori $T^n = \mathbb{R}^n/(2\pi\mathbb{Z})^n$:

1. **`analytic_plane_waves`**: Every finite sum of $K$ real-analytic $2\pi$-periodic
   plane-wave metrics $\sum_{\alpha=1}^K a_\alpha(\langle k_\alpha, x\rangle)^2 \langle k_\alpha, v\rangle^2$
   along arbitrary integer covectors $k_\alpha \in \mathbb{Z}^n$ embeds real-analytically
   and isometrically into $\mathbb{R}^{2K}$.
2. **`analytic_twisted_warped_block` & `analytic_twisted_warped_sum`**: Arbitrary finite
   sums of twisted warped blocks along arbitrary integer base and fiber covectors
   $(k_\alpha, l_{\alpha,j}) \in \mathbb{Z}^n \times \mathbb{Z}^n$ (in particular, all
   products of warped tori $T^{m_1+1}\times\cdots\times T^{m_r+1}$ in $\mathbb{R}^{2n}$ with
   $2n \le n(n+1)/2 + 1$).
3. **`analytic_arbitrary_flat_torus` & `analytic_flat_plus_waves`**: **Every** flat torus
   $(T^n, Q)$ for an **arbitrary** positive-definite real symmetric $n\times n$ matrix $Q$
   (including arbitrary irrational off-diagonal entries!) — and any perturbation of $Q$ by
   finitely many positive real-analytic periodic plane waves — admits an explicit global
   real-analytic isometric immersion on $T^n$ (into $\mathbb{R}^{n(n+3)}$ for $(T^n, Q)$),
   proved via spectral decomposition, floor-scaled rational covector approximation, and
   strict diagonal dominance.

All 8 audited theorems in [audit.lean](lean/analytic_immersions/audit.lean) depend solely on
`[propext, Classical.choice, Quot.sound]`.
