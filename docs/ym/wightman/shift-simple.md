# A shorter continuum argument for a positive gap

[Lean proof](../../../ym/lean/wightman/shift_simple.lean) · [Shifted boundary and full rate](shift.md) · [Positive-time vectors](positive-time.md)

Use this version when the goal is **some positive gap**. It yields $m\ge\gamma/2$ from the same shifted-boundary test with exponent $\gamma>0$. The full argument can recover $m\ge\gamma$ using higher moments. No phase uniqueness is required.

## Inputs on a single refinement

Start with a construction satisfying the pinned existence specification. The shifted-boundary test selects periods. Use the construction's own refinement of those periods. For a family of vectors $u$ whose complex span is dense, supply the following data for each vector.

1. Choose a padded word with the [finite gluing identities](../../../ym/lean/wightman/shift_local.lean) at order $k=1$. The ordinary endpoint estimates use two and four copies. The word can depend on $u$. Its readings $f_\alpha(n)$ use integer separations $n\ge0$ in phase $\alpha$.
2. Check two scalar reflection inequalities in the phases. For $c\ge0$ require
   $$
   f_\alpha(n)\ge0,\qquad
   f_\alpha(n)-2c f_\alpha(n+1)+c^2 f_\alpha(n+2)\ge0.
   $$
   These are the diagonal and the square of a word minus $c$ times its unit time translate.
3. In the **selected phase only**, let $\rho_u$ be the time marginal of the spectral measure of $(U(e_1)-1)u$. For some finite $C_u\ge0$ require
   $$
   \int e^{-nE}\,d\rho_u(E)\le C_u f_{\rm selected}(n)\qquad(n\ge0).
   $$
   Equality works with $C_u=1$. The old order-one identification implies all three requirements by `Identified.simple`.

## Proof

Write $d=\gamma/2$. The [finite transfer estimate](../../../ym/lean/ym_mass_gap/shift/run.lean) bounds the phase average of $v_\alpha(n)=e^{dn}f_\alpha(n)$ uniformly in $n$. The second reflection inequality with $c=e^d$ makes $v_\alpha$ convex in the integer index. A positive first difference at any index would persist, by convexity, at every later index. Continuity would give a fixed positive slope throughout an open set of phases of positive measure. Nonnegativity elsewhere then contradicts the bounded average.

Thus $v_\alpha(n)\le v_\alpha(0)$ in every phase. The selected comparison excludes all spectral weight of the translated differences below $d$. Density and the [boost argument](../../../ym/lean/wightman/shift_boost.lean) remove the spatial difference, giving $E_H((0,d))=0$. The trace test supplies a finite nonzero excitation.

## Optional check using averages

For either scalar expression $g(\alpha)$ in item 2 it suffices to show
$$
\int g(1-tg)^{2r}\,d\nu\ge0\qquad (t>0,\ r=0,1,\ldots).
$$
Choose $t$ small enough that $tg\le1$ everywhere. On $g\ge0$ the integrand is at most $g$. On $g<0$, Bernoulli's inequality bounds it above by $g-2rtg^2$. Sending $r$ to infinity forces the negative part of $g$ to vanish in mean square. Continuity and full support give the pointwise claim. This optional test uses arbitrarily high polynomial moments of the phase readings. It does not increase the two- and four-copy endpoint requirements.

### Obtaining the averages from reflected words (paper argument)

Suppose the reading comes from an actual separated positive-time polynomial $P$. Write $\Theta$ for time reflection with conjugation, and $\tau_s$ for time translation. If the two terms in the cross product use the same physical time translation, the central expressions in item 2 are the real readings of $H=(\Theta Q)Q$ with
$$
Q=\tau_{n/2}P\quad\text{or}\quad Q=\tau_{n/2}(P-c\tau_1 P).
$$
Here the one-unit shift inside $Q$ is in **time**. The spatial difference used in the gap test is already part of $P$. One must check these identities for the intended words. The abstract finite gluing input alone does not impose them.

Let $G=(H+\Theta H)/2$, interpreted as a finite combination of whole words. Fix $r,t$ and take a large integer $s$ so that distinct copies stay separated. Use the positive-time insertion
$$
B_s=Q\prod_{j=1}^r(1-t\,\tau_{js}G).
$$
The unselected reading of $(\Theta B_s)B_s$ is nonnegative by reflection positivity. At finite cutoff this is the integral of a squared conditional amplitude given the two separating slices. For each fixed $s$, positive padding and finite stencils keep the insertions off those slices on large enough periods and sufficiently fine meshes. Pass to the mesh limit first and then to the chosen volume limit.

Finally send $s$ to infinity. In the [published train law](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Phases.lean), an adjointed whole word contributes the conjugate of its signature. Thus each outer factor contributes $1-tg$ and the real part of the central factor contributes $g$. Expand before applying the law, translating the train to start at zero and inserting empty words for skipped positions. The empty signature is one almost everywhere by the one- and two-empty-word identities and normalization. This gives exactly the weighted average above. This step uses only the unselected Wilson reflection inequality and the train law. The Lean lemma starts at the weighted averages.

## Scope

The proof assumes the shifted-boundary decay test, the finite gluing identities, and the scalar matching conditions above. Deriving these for the published insertions remains open. The interface check imports the pinned definitions with the existing Mathlib compatibility edits. It does not replay the external existence proof.

Run `CHECK_SHIFT=simple sh checks/openai_continuum.sh` from the repository root.
