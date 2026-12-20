# Can small exchanges detect a spread-out excitation?

[Summary](../feedback.md) · [Short-time argument](infinitesimal.md) · [Lean criterion](../../../ym/lean/ym_mass_gap/feedback/route.lean)

The full exchange estimate contains $\exp(-2h\operatorname{osc}V)$. In a large box an estimate for $\operatorname{osc}V$ obtained by adding up all plaquettes grows with volume. This can destroy the usefulness of the estimate at any fixed $h$. We can remove this particular volume cost.

## One active group of links

Use the finite Hamiltonian model of the [derivation](infinitesimal.md). Write the potential as $\sum_p V_p$ over local terms. Pick a set of links $S$. Freeze both endpoints and the exterior data. Only terms meeting $S$ can change. Let

$$
w_S=\sum_{p:\,p\cap S\ne\varnothing}\operatorname{osc}V_p.
$$

For example, with $V_p=\lambda(1-\operatorname{Re}\operatorname{tr}U_p/N)$, $\lambda\ge0$, each term costs at most $2\lambda$. In three spatial dimensions a single link touches at most four elementary plaquettes, so $w_S\le8\lambda$ for one link. This bound is independent of box size at fixed coupling and spatial spacing.

To see the cancellation, subtract the minima of the touching terms into the exterior potential. Without the touching terms, the active heat kernel factors out of each half of the bridge. Equivalently, condition on the complete exterior path in the Feynman–Kac representation. The free active increments are independent of that path before reweighting. The total additional action over the two time intervals lies in $[0,2hw_S]$. For active endpoints $x,z$ and active middle $y$, the unnormalized density satisfies

$$
e^{-2hw_S} W_0(y)\le W(y)\le W_0(y),\qquad
W_0(y)=s\,p_h(x^{-1}y)p_h(y^{-1}z),
$$

where $s$ is independent of $y$. It can include any common normalization. The argument still works after integrating exterior paths with fixed exterior middle, because the comparison is pointwise in those paths. Since $W_0(xy^{-1}z)=W_0(y)$, the common weight is at least $e^{-2hw_S}W(y)$. The [local integral theorem](../../../ym/lean/ym_mass_gap/feedback/localized.lean) gives, for any predictor $c$ independent of $y$,

$$
e^{-2hw_S}\int W(y)\,[u(xy^{-1}z)-u(y)]^2\,dy
\le4\int W(y)[u(y)-c]^2\,dy.
$$

## Many disjoint tests

Pick disjoint active blocks $S_i$ so that no potential term touches two of them. Let $\mathcal B$ contain the complete endpoints and the full exterior path outside their union. Here it matters that the exterior **path** is kept. Given $\mathcal B$, independent free bridges are reweighted by a product of one-block factors. Thus the active middles $Y_i$ are conditionally independent. The endpoint vacuum wavefunctions are fixed by the conditioning.

For the centered normalized middle reading $f_t$, define

$$
u_i(y)=\mathbb E[f_t\mid\mathcal B,Y_i=y],\quad
g_i=u_i(Y_i)-\mathbb E[f_t\mid\mathcal B],\quad
D_i=\mathbb E[(u_i(x_iY_i^{-1}z_i)-u_i(Y_i))^2].
$$

The exchange uses the same exterior and the same conditional predictor. Each $g_i$ is orthogonal to the endpoint functions. Conditional independence gives $\langle g_i,g_j\rangle=0$ for $i\ne j$. The tower property gives $\langle f_t,g_i\rangle=\|g_i\|^2$. Expanding the nonnegative square of $(I-P)f_t-\sum_i g_i$ and applying the one-block inequality gives

$$
\boxed{\displaystyle
\sum_i e^{-2h w_i}D_i\ \le\ 4\sum_i\|g_i\|^2\ \le\ 4 F_h(f_t)
\ \le\ 4h M(t).}
$$

The [Hilbert space sum](../../../ym/lean/ym_mass_gap/feedback/channels.lean) and [consequence for the detector](../../../ym/lean/ym_mass_gap/feedback/route.lean) are checked in Lean. Conditional independence for this Hamiltonian path law is a paper argument. Lean's abstract `Blocks` takes the orthogonality and individual estimates as inputs. We cannot supply arbitrary invented test data and infer anything about Yang–Mills without proving that they come from its physical law.

## What could break this attack?

Consider independent fair signs $Y_1,\ldots,Y_n$ with no information at the boundary. For $f=n^{-1/2}\sum_i Y_i$, each block has variance $1/n$ and together the projected changes recover the entire unit variance. For $f=\prod_i Y_i$ and $n>1$, every $g_i$ vanishes. Flipping any one raw input changes $f$ by magnitude two. Adding those raw squared changes would give $4n$ for a unit-variance test. The projection avoids that false bound. It also exposes a genuine risk for loop observables whose response may only be visible in joint changes.

A particularly concrete sufficient test is to fix a finite block shape and a positive physical length $h_*$, use one admissible color of blocks at a time, and estimate the sum directly at arbitrarily late tilts. If $w_i\le w_*$ and $\sum_i D_i\ge d_*>0$ there, then

$$
\Gamma\ \ge\ e^{-2h_*w_*}\,d_*/(4h_*).
$$

For a uniform bound when removing the cutoff we would have to control the actual local weights or permit a varying $h$. The bare $w_*$ may diverge. In that case it is preferable to retain the observed minimum density in the [overlap inequality](../../../ym/lean/ym_mass_gap/feedback/overlap.lean). The displacements must also survive heat filtering, gauge averaging and the volume limit. A test that vanishes for every affordable block or one that depends on a nonphysical gauge direction fails. No positive lower bound of this kind has been proved here for continuum Yang–Mills.
